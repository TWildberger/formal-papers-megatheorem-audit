"""Deterministic + ScaleDown-Assisted `@[megatheorem]` Specification & Dependency Auditor for DeepMind `PaperLib`.

Implements the `mumo`-vetted C1 specification-audit protocol over a pinned `google-deepmind/formal-papers`
checkout:
1. Separates declaration-level `@[megatheorem]` -> `@[megatheorem_corollary]` dependency reachability
   (same-module corollaries, external `PaperLib.*` module dependents, and transitive corollary closure)
   from package-wide `formalization.yaml` `status.axioms` unions.
2. Applies a 7-flag TCC & semantic review rubric (`Nat.sub` truncation, `sSup`/`sInf` conditionally
   complete lattice default `0`, totalized division/inversion, lossy `.toNat` coercion, `Type 0`
   universe pins, extra set-theoretic/model premises, and contradictory numeric bound antecedents),
   treating syntactic matches strictly as **review flags** rather than automatic defects.
3. Enforces a sound witness classification taxonomy:
   - `COUNTEREXAMPLE_REFUTATION`: Lean proof of `¬ stmt` without importing the suspect megatheorem axiom.
   - `VACUOUS_ANTECEDENT`: Lean proof of `∀ x, ¬ Antecedent(x)` in the intended domain (never `stmt ↔ True`,
     which holds for every provable theorem and does not diagnose vacuity).
   - `EXACT_STOCK_MATHLIB_DISCHARGE`: Lean proof of `stmt` from `[propext, Classical.choice, Quot.sound]` only.
4. Supports optional live ScaleDown `POST /classify` screening (`chunks <= 36`, `$0.05/1M` input tokens,
   `0.0 GB` M2 VRAM) via the canonical 8-breaker `HardenedScaleDownClient`, with `--offline` fallback.
"""

from __future__ import annotations

import argparse
import asyncio
from collections import Counter, defaultdict, deque
from dataclasses import asdict, dataclass, field
import json
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import Any, Dict, List, Mapping, Sequence, Set


WITNESS_TAXONOMY: Dict[str, str] = {
    "COUNTEREXAMPLE_REFUTATION": (
        "Kernel-checked proof of `¬ stmt` (with zero dependency on the suspect `.megatheoremAx`)."
    ),
    "VACUOUS_ANTECEDENT": (
        "Kernel-checked proof of `∀ params, ¬ Antecedent(params)` showing the hypothesis domain is empty "
        "(explicitly rejecting `stmt ↔ True` as an invalid vacuity test)."
    ),
    "EXACT_STOCK_MATHLIB_DISCHARGE": (
        "Kernel-checked proof of the exact megatheorem signature using only `[propext, Classical.choice, Quot.sound]`."
    ),
}


SCALEDOWN_MEGATHEOREM_LABELS: List[Dict[str, str]] = [
    {
        "name": "HIGH_SPEC_HAZARD",
        "rubric": (
            "The Lean 4 megatheorem signature exhibits a concrete informal-to-formal semantic translation "
            "hazard: unguarded natural-number truncated subtraction (`a - b` on `ℕ` without `b ≤ a`), "
            "`Real.sSup` / `sInf` / `⨆` / `⨅` without boundedness or nonemptiness hypotheses, division or "
            "inversion without nonzero denominator guards, `.toNat` truncation on `ℕ∞`/`ENat`/`Int`, "
            "contradictory hypotheses making the antecedent vacuous, or an overly specialized universe-0 "
            "or finite-type pin that diverges from the cited literature theorem."
        ),
    },
    {
        "name": "WELL_GUARDED_PILLAR",
        "rubric": (
            "The Lean 4 megatheorem signature includes explicit domain, positivity, regularity, boundedness, "
            "and typeclass hypotheses appropriate for the cited mathematical pillar theorem, with no obvious "
            "totalization junk-value collapse or vacuous premise trap."
        ),
    },
]


@dataclass
class MegatheoremRecord:
    name: str
    short_name: str
    namespace_prefix: str
    module: str
    file: str
    line: int
    is_public: bool
    signature: str
    docstring: str
    enclosing_variables: List[str]
    paired_annotation_file: str | None
    has_paired_annotation: bool
    same_module_corollary_count: int = 0
    same_module_corollaries: List[str] = field(default_factory=list)
    external_module_ref_count: int = 0
    external_referencing_modules: List[str] = field(default_factory=list)
    direct_corollary_dependents: int = 0
    transitive_corollary_reach: int = 0
    review_flags: List[str] = field(default_factory=list)
    scaledown_hazard_prob: float | None = None
    scaledown_label: str | None = None

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


_MEGA_LINE_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)*(public\s+)?megatheorem\s+([A-Za-z0-9_.'`]+)")
_COR_DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:public\s+|private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|instance)\s+([A-Za-z0-9_.'`]+)"
)
_NAMESPACE_RE = re.compile(r"^namespace\s+([A-Za-z0-9_.']+)")
_END_RE = re.compile(r"^end(?:\s+([A-Za-z0-9_.']+))?\s*$")
_VARIABLE_RE = re.compile(r"^(?:public\s+)?variable\s+(.+)$")
_DECL_BOUNDARY_RE = re.compile(
    r"^(?:/--|-\/|@\[|(?:public\s+|private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev|megatheorem|structure|class|inductive|instance| opaque|axiom|end|section|namespace)\b)"
)
_IDENT_TOKEN_RE = re.compile(r"[A-Za-z0-9_']+")


def evaluate_tcc_review_flags(signature: str, enclosing_vars: Sequence[str]) -> List[str]:
    """Deterministically compute review flags on a Lean 4 `megatheorem` signature (not automatic defects)."""
    ctx = "\n".join(enclosing_vars) + "\n" + signature
    flags: List[str] = []

    # 1. Potential Nat subtraction truncation: `ℕ` / `Nat` present and ` - ` used without `ℤ`/`ℝ`/`ℂ` dominance or `≤` guard
    has_nat = ("ℕ" in ctx) or bool(re.search(r"\bNat\b", ctx))
    if has_nat and re.search(r"\b[A-Za-z0-9_']+\s*-\s*[1-9A-Za-z0-9_']+", signature):
        # Check whether signature involves Nat index arithmetic like `n - 1`, `k - m`, `d - 1`
        if re.search(r"\b(?:n|m|k|d|i|j|r|p|q)\s*-\s*(?:1|2|n|m|k|d|i|j)\b", signature):
            if "≤" not in signature and "<" not in signature and "NeZero" not in ctx:
                flags.append("FLAG_NAT_SUB_UNCHECKED")

    # 2. Conditionally complete lattice default `0` (`sSup`, `sInf`, `⨆`, `⨅`, `iSup`, `iInf`) without `ℝ≥0∞`/`ENNReal` or `BddAbove`/`BddBelow`
    if any(tok in signature for tok in ("sSup", "sInf", "⨆", "⨅", "iSup", "iInf")):
        if not any(g in ctx for g in ("BddAbove", "BddBelow", "ℝ≥0∞", "ENNReal", "EReal", "Compact", "IsCompact", "Finite", "Finset")):
            flags.append("FLAG_CONDITIONALLY_COMPLETE_LATTICE_DEFAULT")

    # 3. Totalized division or inversion without explicit nonzero / positivity guard
    if (" / " in signature or "⁻¹" in signature):
        if not any(g in ctx for g in ("0 <", "< 0", "≠ 0", "NeZero", "IsUnit", "Pos", "0 ≤", "1 ≤", "2 ≤")):
            flags.append("FLAG_TOTALIZED_DIVISION_OR_INV")

    # 4. Lossy `.toNat` coercion
    if ".toNat" in signature:
        flags.append("FLAG_LOSSY_TONAT_COERCION")

    # 5. Universe-0 pin (`: Type)` or `: Type 0` or `.{0}`)
    if re.search(r":\s*Type(?:\s+0)?\s*[\)\]\}]", ctx) or ".{0}" in signature:
        flags.append("FLAG_UNIVERSE_ZERO_PIN")

    # 6. Extra set-theoretic or external model hypotheses
    if any(
        ax in ctx
        for ax in (
            "ProperForcingAxiom",
            "MartinsAxiom",
            "ContinuumHypothesis",
            "GeneralizedContinuumHypothesis",
            "DiamondPrinciple",
            "SuslinHypothesis",
        )
    ):
        flags.append("FLAG_EXTRA_AXIOMATIC_HYPOTHESIS")

    # 7. Contradictory simple numeric bounds on the same variable (e.g. `n < 2` and `3 ≤ n`)
    ub_matches = re.findall(r"\b([a-z])\s*<\s*(\d+)\b", signature)
    lb_matches = re.findall(r"\b(\d+)\s*≤\s*([a-z])\b", signature)
    ub_map = {v: int(val) for v, val in ub_matches}
    for val_s, v in lb_matches:
        if v in ub_map and int(val_s) >= ub_map[v]:
            flags.append("FLAG_POTENTIAL_VACUOUS_ANTECEDENT")
            break

    return flags


def validate_witness_kind(kind: str, theorem_statement: str, used_axioms: Sequence[str], suspect_axiom_substr: str) -> Dict[str, Any]:
    """Validate that a candidate defect/discharge witness satisfies the `mumo` soundness rules."""
    if kind not in WITNESS_TAXONOMY:
        return {"valid": False, "reason": f"unknown witness kind {kind!r}"}
    for ax in used_axioms:
        if suspect_axiom_substr and suspect_axiom_substr in ax:
            return {"valid": False, "reason": f"witness circularly depends on suspect axiom {ax!r}"}
        if ax not in ("propext", "Classical.choice", "Quot.sound"):
            return {"valid": False, "reason": f"witness uses non-standard axiom {ax!r}"}
    norm_stmt = " ".join(theorem_statement.split())
    if kind == "VACUOUS_ANTECEDENT" and ("↔ True" in norm_stmt or "= True" in norm_stmt):
        return {
            "valid": False,
            "reason": "rejected `stmt ↔ True` pseudo-vacuity witness; prove `∀ params, ¬ Antecedent(params)` instead",
        }
    return {"valid": True, "reason": "ok"}


def _extract_preceding_docstring(lines: Sequence[str], decl_idx: int) -> str:
    j = decl_idx - 1
    while j >= 0 and (not lines[j].strip() or lines[j].strip().startswith("@[")):
        j -= 1
    if j < 0 or not lines[j].rstrip().endswith("-/"):
        return ""
    end_j = j
    while j >= 0 and "/--" not in lines[j]:
        j -= 1
    if j < 0:
        return ""
    return "\n".join(lines[j : end_j + 1]).strip()


def _path_to_module(rel_path: Path) -> str:
    return ".".join(rel_path.with_suffix("").parts)


def scan_paperlib_repository(formal_papers_root: Path) -> Dict[str, Any]:
    """Deterministically scan `PaperLib/` for all `megatheorem` pillars and `@[megatheorem_corollary]` edges."""
    t0 = time.perf_counter()
    paperlib_dir = formal_papers_root / "PaperLib"
    annotations_dir = formal_papers_root / "annotations" / "PaperLib"
    if not paperlib_dir.is_dir():
        raise FileNotFoundError(f"PaperLib directory not found under {formal_papers_root}")

    git_head = "unknown"
    git_head_file = formal_papers_root / ".git" / "HEAD"
    if git_head_file.is_file():
        head_raw = git_head_file.read_text(encoding="utf-8", errors="replace").strip()
        if head_raw.startswith("ref: "):
            ref_path = formal_papers_root / ".git" / head_raw[5:].strip()
            if ref_path.is_file():
                git_head = ref_path.read_text(encoding="utf-8", errors="replace").strip()
        elif len(head_raw) == 40:
            git_head = head_raw

    lean_files = sorted(paperlib_dir.rglob("*.lean"))
    total_lean_files = len(lean_files)
    megatheorems: List[MegatheoremRecord] = []

    # Fast candidate pre-filter: only files mentioning `megatheorem` can declare `megatheorem`
    # or `@[megatheorem_corollary]` (enforced by `PaperLib/Meta/Megatheorem.lean`).
    candidate_files: List[Path] = lean_files
    if len(lean_files) > 500:
        try:
            g_res = subprocess.run(
                ["grep", "-rl", "megatheorem", str(paperlib_dir)],
                capture_output=True,
                text=True,
                check=False,
            )
            if g_res.returncode in (0, 1):
                matched = [Path(line) for line in g_res.stdout.splitlines() if line.endswith(".lean")]
                candidate_files = sorted(matched)
        except Exception:
            candidate_files = lean_files

    # Track all `@[megatheorem_corollary]` declarations: full_key -> (module, short_name, body_tokens)
    corollary_nodes: Dict[str, tuple[str, str, Set[str]]] = {}
    corollary_files_count = 0
    total_corollary_attr_occurrences = 0
    candidate_texts: Dict[str, str] = {}

    for f in candidate_files:
        txt = f.read_text(encoding="utf-8", errors="replace")
        has_mega = "megatheorem " in txt
        has_cor = "megatheorem_corollary" in txt
        if not has_mega and not has_cor:
            continue

        rel = f.relative_to(formal_papers_root)
        mod_name = _path_to_module(rel)
        if mod_name == "PaperLib.Meta.Megatheorem":
            continue
        candidate_texts[mod_name] = txt

        if has_cor:
            corollary_files_count += 1

        lines = txt.splitlines()
        ns_stack: List[str] = []
        active_vars: List[str] = []
        pending_cor_attr = False
        block_comment_depth = 0

        idx = 0
        n_lines = len(lines)
        while idx < n_lines:
            raw_line = lines[idx]
            s = raw_line.strip()

            # Track nested Lean block comments `/- ... -/` so docstring prose is never parsed as code
            opens = raw_line.count("/-")
            closes = raw_line.count("-/")
            if block_comment_depth > 0:
                block_comment_depth = max(0, block_comment_depth + opens - closes)
                idx += 1
                continue
            if opens > closes and (s.startswith("/-") or "/--" in s):
                block_comment_depth += opens - closes
                idx += 1
                continue

            ns_m = _NAMESPACE_RE.match(s)
            if ns_m:
                ns_stack.append(ns_m.group(1))
                idx += 1
                continue
            if _END_RE.match(s):
                if ns_stack:
                    ns_stack.pop()
                idx += 1
                continue
            var_m = _VARIABLE_RE.match(s)
            if var_m:
                active_vars.append(s)
                if len(active_vars) > 12:
                    active_vars = active_vars[-12:]
                idx += 1
                continue

            if "megatheorem_corollary" in s and s.startswith("@["):
                total_corollary_attr_occurrences += s.count("megatheorem_corollary")
                # Check if declaration is on the same line after `]`
                after_bracket = re.sub(r"^@\[[^\]]*\]\s*", "", s)
                decl_m = _COR_DECL_RE.match(after_bracket) if after_bracket else None
                if decl_m:
                    cname = decl_m.group(1)
                    end_blk = min(n_lines, idx + 45)
                    for k in range(idx + 1, end_blk):
                        sk = lines[k].strip()
                        if sk and _DECL_BOUNDARY_RE.match(sk) and not sk.startswith("@["):
                            end_blk = k
                            break
                    blk_txt = "\n".join(lines[idx:end_blk])
                    toks = set(_IDENT_TOKEN_RE.findall(blk_txt))
                    toks.discard(cname.split(".")[-1])
                    ns_pref = ".".join(ns_stack)
                    full_c = f"{mod_name}::{ns_pref + '.' if ns_pref else ''}{cname}"
                    corollary_nodes[full_c] = (mod_name, cname.split(".")[-1], toks)
                    pending_cor_attr = False
                else:
                    pending_cor_attr = True
                idx += 1
                continue

            if pending_cor_attr and s and not s.startswith("--"):
                if s.startswith("@["):
                    idx += 1
                    continue
                decl_m = _COR_DECL_RE.match(s)
                pending_cor_attr = False
                if decl_m:
                    cname = decl_m.group(1)
                    end_blk = min(n_lines, idx + 45)
                    for k in range(idx + 1, end_blk):
                        sk = lines[k].strip()
                        if sk and _DECL_BOUNDARY_RE.match(sk) and not sk.startswith("@["):
                            end_blk = k
                            break
                    blk_txt = "\n".join(lines[idx:end_blk])
                    toks = set(_IDENT_TOKEN_RE.findall(blk_txt))
                    toks.discard(cname.split(".")[-1])
                    ns_pref = ".".join(ns_stack)
                    full_c = f"{mod_name}::{ns_pref + '.' if ns_pref else ''}{cname}"
                    corollary_nodes[full_c] = (mod_name, cname.split(".")[-1], toks)
                idx += 1
                continue

            if has_mega and "megatheorem " in s and not s.startswith("--") and "elab " not in s:
                mm = _MEGA_LINE_RE.match(s)
                if mm:
                    is_pub = bool(mm.group(1))
                    raw_name = mm.group(2).rstrip(".")
                    doc = _extract_preceding_docstring(lines, idx)
                    end_sig = min(n_lines, idx + 40)
                    for k in range(idx + 1, end_sig):
                        sk = lines[k].strip()
                        if sk and _DECL_BOUNDARY_RE.match(sk):
                            end_sig = k
                            break
                    sig = "\n".join(lines[idx:end_sig]).strip()
                    ns_pref = ".".join(ns_stack)
                    qual_name = f"{ns_pref}.{raw_name}" if ns_pref else raw_name
                    short = raw_name.split(".")[-1]

                    rel_under_pl = f.relative_to(paperlib_dir)
                    ann_candidate = annotations_dir / rel_under_pl.with_suffix(".jsonl")
                    if not ann_candidate.exists():
                        ann_candidate = annotations_dir / rel_under_pl.with_suffix(".yaml")
                    if not ann_candidate.exists():
                        ann_candidate = annotations_dir / rel_under_pl.with_suffix(".yml")
                    has_ann = ann_candidate.exists()
                    ann_rel = (
                        str(ann_candidate.relative_to(formal_papers_root))
                        if has_ann
                        else None
                    )

                    flags = evaluate_tcc_review_flags(sig, active_vars)
                    megatheorems.append(
                        MegatheoremRecord(
                            name=qual_name,
                            short_name=short,
                            namespace_prefix=ns_pref,
                            module=mod_name,
                            file=str(rel),
                            line=idx + 1,
                            is_public=is_pub,
                            signature=sig,
                            docstring=doc,
                            enclosing_variables=list(active_vars),
                            paired_annotation_file=ann_rel,
                            has_paired_annotation=has_ann,
                            review_flags=flags,
                        )
                    )
                    idx = end_sig
                    continue

            idx += 1

    # Pass 2: Build declaration-level dependency graph from megatheorems -> `@[megatheorem_corollary]` nodes
    # Map short_name -> list of megatheorem indices, and corollary short_name -> list of corollary keys
    mega_by_short: Dict[str, List[int]] = defaultdict(list)
    for i, m in enumerate(megatheorems):
        mega_by_short[m.short_name].append(i)

    cor_by_short: Dict[str, List[str]] = defaultdict(list)
    for ckey, (_, cshort, _) in corollary_nodes.items():
        cor_by_short[cshort].append(ckey)

    # Adjacency: node -> downstream corollary keys
    mega_direct_cors: Dict[int, Set[str]] = defaultdict(set)
    cor_adj: Dict[str, Set[str]] = defaultdict(set)

    for ckey, (cmod, cshort, toks) in corollary_nodes.items():
        for tok in toks:
            if tok in mega_by_short:
                for mi in mega_by_short[tok]:
                    # Prefer same-module or unique short name match
                    if len(mega_by_short[tok]) == 1 or megatheorems[mi].module == cmod:
                        mega_direct_cors[mi].add(ckey)
            if tok in cor_by_short and tok != cshort:
                for parent_ckey in cor_by_short[tok]:
                    p_mod, _, _ = corollary_nodes[parent_ckey]
                    if len(cor_by_short[tok]) == 1 or p_mod == cmod:
                        cor_adj[parent_ckey].add(ckey)

    # Also scan external module-level references across candidate megatheorem/corollary modules
    all_mega_shorts = set(mega_by_short.keys())
    ext_mod_refs: Dict[int, Set[str]] = defaultdict(set)
    for mod_name, txt in candidate_texts.items():
        toks = set(_IDENT_TOKEN_RE.findall(txt))
        for sn in toks & all_mega_shorts:
            for mi in mega_by_short[sn]:
                if megatheorems[mi].module != mod_name:
                    if len(mega_by_short[sn]) == 1 or megatheorems[mi].module in txt:
                        ext_mod_refs[mi].add(mod_name)

    # Compute BFS transitive corollary closure for each megatheorem
    for i, m in enumerate(megatheorems):
        direct = mega_direct_cors.get(i, set())
        same_mod = sorted(
            ckey.split("::", 1)[1]
            for ckey in direct
            if corollary_nodes[ckey][0] == m.module
        )
        visited: Set[str] = set(direct)
        q: deque[str] = deque(direct)
        while q:
            cur = q.popleft()
            for nxt in cor_adj.get(cur, ()):
                if nxt not in visited:
                    visited.add(nxt)
                    q.append(nxt)
        m.same_module_corollary_count = len(same_mod)
        m.same_module_corollaries = same_mod[:15]
        m.direct_corollary_dependents = len(direct)
        m.transitive_corollary_reach = len(visited)
        ext_mods = sorted(ext_mod_refs.get(i, set()))
        m.external_module_ref_count = len(ext_mods)
        m.external_referencing_modules = ext_mods[:20]

    # Aggregate domain & flag distributions
    domain_counts = Counter(m.module.split(".")[1] if "." in m.module else m.module for m in megatheorems)
    flag_counts = Counter(fl for m in megatheorems for fl in m.review_flags)

    ranked = sorted(
        megatheorems,
        key=lambda x: (
            -x.transitive_corollary_reach,
            -x.external_module_ref_count,
            -x.direct_corollary_dependents,
            -len(x.review_flags),
            x.module,
            x.line,
        ),
    )

    wall_s = round(time.perf_counter() - t0, 3)
    return {
        "repository": "https://github.com/google-deepmind/formal-papers",
        "pinned_head_commit": git_head,
        "scan_wall_seconds": wall_s,
        "total_paperlib_lean_files": total_lean_files,
        "total_megatheorems": len(megatheorems),
        "total_corollary_attr_occurrences": total_corollary_attr_occurrences,
        "total_parsed_corollary_declarations": len(corollary_nodes),
        "files_with_corollaries": corollary_files_count,
        "megatheorems_with_paired_annotations": sum(1 for m in megatheorems if m.has_paired_annotation),
        "megatheorems_with_any_review_flag": sum(1 for m in megatheorems if m.review_flags),
        "domain_distribution": dict(domain_counts.most_common()),
        "review_flag_distribution": dict(flag_counts.most_common()),
        "witness_taxonomy": WITNESS_TAXONOMY,
        "ranked_megatheorems": [m.to_dict() for m in ranked],
    }


async def run_scaledown_megatheorem_screening(
    records: List[Dict[str, Any]],
    scaledown_client_module_path: Path,
    max_items: int = 190,
) -> Dict[str, Any]:
    """Screen `megatheorem` signatures via `HardenedScaleDownClient.classify` (`chunks <= 36`)."""
    sys.path.insert(0, str(scaledown_client_module_path.parent))
    import scaledown_recursion_client as sdc  # type: ignore

    client = sdc.HardenedScaleDownClient(hard_opex_cap_usd=0.025)
    subset = records[:max_items]
    chunks: List[Dict[str, str]] = []
    for idx, rec in enumerate(subset):
        raw_snippet = (
            f"Module: {rec['module']}\n"
            f"Megatheorem: {rec['name']}\n"
            f"Enclosing variables: {' '.join(rec.get('enclosing_variables') or [])}\n"
            f"Signature:\n{rec['signature']}"
        )
        chunks.append({"id": f"mega_{idx}", "text": sdc.scrub_outbound(raw_snippet)})

    res = await client.classify(
        labels=SCALEDOWN_MEGATHEOREM_LABELS,
        chunks=chunks,
        multi_label=False,
        max_batch_size=36,
    )
    if not res.get("ok"):
        return {
            "mode": "offline_fallback_after_error",
            "status": res.get("status"),
            "billed_tokens": client.total_billed_tokens,
            "opex_usd": round(client.total_billed_tokens * 0.05 / 1_000_000, 6),
        }

    items = (res.get("data") or {}).get("results") or []
    by_id: Dict[str, Dict[str, Any]] = {}
    for pos, item in enumerate(items):
        if isinstance(item, dict):
            cid = str(item.get("id") or f"mega_{pos}")
            by_id[cid] = item

    flagged_count = 0
    for idx in range(len(subset)):
        item = by_id.get(f"mega_{idx}")
        if item is None and idx < len(items) and isinstance(items[idx], dict):
            item = items[idx]
        if item is None:
            continue
        scores = item.get("scores") if isinstance(item.get("scores"), dict) else item
        top_lbl = item.get("label") or item.get("top_label")
        p_haz = float(scores.get("HIGH_SPEC_HAZARD", 1.0 if top_lbl == "HIGH_SPEC_HAZARD" else 0.0))
        lbl = "HIGH_SPEC_HAZARD" if p_haz >= 0.30 else "WELL_GUARDED_PILLAR"
        subset[idx]["scaledown_hazard_prob"] = round(p_haz, 4)
        subset[idx]["scaledown_label"] = str(top_lbl or lbl)
        if p_haz >= 0.30 or top_lbl == "HIGH_SPEC_HAZARD":
            flagged_count += 1

    return {
        "mode": "live_scaledown_classify",
        "items_screened": len(subset),
        "flagged_at_tau_0_30": flagged_count,
        "billed_input_tokens": client.total_billed_tokens,
        "opex_usd": round(client.total_billed_tokens * 0.05 / 1_000_000, 6),
        "wall_ms": res.get("wall_ms"),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Audit DeepMind formal-papers PaperLib megatheorems.")
    parser.add_argument(
        "--formal-papers-root",
        type=Path,
        required=False,
        help="Path to pinned google-deepmind/formal-papers checkout.",
    )
    parser.add_argument(
        "--output-json",
        type=Path,
        required=True,
        help="Path to write JSON audit report.",
    )
    parser.add_argument(
        "--scaledown",
        action="store_true",
        help="Run Stage-0 ScaleDown POST /classify screening over all megatheorem signatures.",
    )
    parser.add_argument(
        "--screen-existing-json",
        action="store_true",
        help="Attach live ScaleDown POST /classify screening onto an existing --output-json report.",
    )
    args = parser.parse_args()

    if args.screen_existing_json:
        report = json.loads(args.output_json.read_text(encoding="utf-8"))
    else:
        if args.formal_papers_root is None:
            parser.error("--formal-papers-root is required unless --screen-existing-json is set.")
        report = scan_paperlib_repository(args.formal_papers_root)

    if args.scaledown or args.screen_existing_json:
        sd_client_path = (
            Path(__file__).resolve().parents[5]
            / "recursion-metaanalysis"
            / "scripts"
            / "scaledown_recursion_client.py"
        )
        try:
            sd_meta = asyncio.run(
                run_scaledown_megatheorem_screening(
                    report["ranked_megatheorems"], sd_client_path
                )
            )
        except Exception as exc:
            sd_meta = {"mode": "offline_fallback", "reason": type(exc).__name__}
        report["scaledown_screening"] = sd_meta
    else:
        report["scaledown_screening"] = {"mode": "offline_deterministic"}

    args.output_json.parent.mkdir(parents=True, exist_ok=True)
    args.output_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(
        f"Scanned {report['total_paperlib_lean_files']} PaperLib files @ {report['pinned_head_commit'][:12]} "
        f"in {report['scan_wall_seconds']}s: {report['total_megatheorems']} megatheorems, "
        f"{report['total_parsed_corollary_declarations']} corollaries "
        f"(scaledown={report['scaledown_screening'].get('mode')})."
    )


if __name__ == "__main__":
    main()

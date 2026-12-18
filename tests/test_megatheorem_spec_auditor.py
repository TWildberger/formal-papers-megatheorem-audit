"""Unit tests for `megatheorem_spec_auditor` (`PaperLib` dependency graph, TCC flags, witness gate)."""

from __future__ import annotations

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from megatheorem_spec_auditor import (  # noqa: E402
    evaluate_tcc_review_flags,
    scan_paperlib_repository,
    validate_witness_kind,
)


def test_witness_validator_rejects_iff_true_pseudo_vacuity_and_circular_axioms() -> None:
    # `gpt-6.2-sol` CHALLENGE fix (`claim 2cb75ea7`): `stmt ↔ True` is NOT a valid vacuity witness!
    bad_vac = validate_witness_kind(
        "VACUOUS_ANTECEDENT",
        "theorem foo_vac : FooStmt ↔ True",
        ["propext", "Classical.choice", "Quot.sound"],
        "FooStmt.megatheoremAx",
    )
    assert not bad_vac["valid"]
    assert "stmt ↔ True" in bad_vac["reason"]

    good_vac = validate_witness_kind(
        "VACUOUS_ANTECEDENT",
        "theorem foo_prem_empty : ∀ n : ℕ, ¬ (3 ≤ n ∧ n < 2)",
        ["propext"],
        "FooStmt.megatheoremAx",
    )
    assert good_vac["valid"]

    circular = validate_witness_kind(
        "EXACT_STOCK_MATHLIB_DISCHARGE",
        "theorem foo_proved : FooStmt",
        ["propext", "_private.PaperLib.Mod.0.FooStmt.megatheoremAx"],
        "FooStmt.megatheoremAx",
    )
    assert not circular["valid"]


def test_tcc_review_flags_detect_synthetic_hazards() -> None:
    sig = (
        "megatheorem bad_bound (H : Type) (n : ℕ) (h1 : 5 ≤ n) (h2 : n < 3) :\n"
        "    sSup {x : ℝ | x > (1 : ℝ) / (n - 1 : ℕ).toNat} = 0"
    )
    flags = evaluate_tcc_review_flags(sig, [])
    assert "FLAG_UNIVERSE_ZERO_PIN" in flags
    assert "FLAG_CONDITIONALLY_COMPLETE_LATTICE_DEFAULT" in flags
    assert "FLAG_POTENTIAL_VACUOUS_ANTECEDENT" in flags


def test_synthetic_mini_paperlib_dependency_separation(tmp_path: Path) -> None:
    pl = tmp_path / "PaperLib" / "Algebra"
    pl.mkdir(parents=True)
    (tmp_path / "annotations" / "PaperLib" / "Algebra").mkdir(parents=True)
    (tmp_path / "annotations" / "PaperLib" / "Algebra" / "Base.yaml").write_text("sources: []\n")

    (pl / "Base.lean").write_text(
        "namespace PaperLib.Algebra\n"
        "/-- Canonical external pillar. -/\n"
        "public megatheorem main_pillar (n : ℕ) (hn : 1 ≤ n) : n ≥ 1\n\n"
        "@[megatheorem_corollary]\n"
        "public theorem cor_one (n : ℕ) (hn : 1 ≤ n) : n ≥ 1 := main_pillar n hn\n\n"
        "@[megatheorem_corollary]\n"
        "public theorem cor_two (n : ℕ) (hn : 1 ≤ n) : n ≥ 1 := cor_one n hn\n"
        "end PaperLib.Algebra\n",
        encoding="utf-8",
    )
    (pl / "Downstream.lean").write_text(
        "import PaperLib.Algebra.Base\n"
        "namespace PaperLib.Algebra\n"
        "@[megatheorem_corollary]\n"
        "public theorem cor_ext (n : ℕ) (hn : 1 ≤ n) : n ≥ 1 := cor_two n hn\n"
        "end PaperLib.Algebra\n",
        encoding="utf-8",
    )

    rep = scan_paperlib_repository(tmp_path)
    assert rep["total_megatheorems"] == 1
    m = rep["ranked_megatheorems"][0]
    assert m["short_name"] == "main_pillar"
    assert m["has_paired_annotation"] is True
    assert m["direct_corollary_dependents"] == 1
    assert m["transitive_corollary_reach"] == 3


def test_universe_param_stripping_and_docstring_exclusion(tmp_path: Path) -> None:
    pl = tmp_path / "PaperLib" / "Probability"
    pl.mkdir(parents=True)
    (tmp_path / "annotations" / "PaperLib" / "Probability").mkdir(parents=True)
    (tmp_path / "annotations" / "PaperLib" / "Probability" / "Scaling.jsonl").write_text("{}\n")

    (pl / "Scaling.lean").write_text(
        "/-!\n"
        "megatheorem fake_docstring_mention : True\n"
        "-/\n"
        "megatheorem smirnov_sle6.{u} : ∃ (Ω : Type), Nonempty (ULift.{u} Ω)\n",
        encoding="utf-8",
    )
    rep = scan_paperlib_repository(tmp_path)
    assert rep["total_megatheorems"] == 1
    m = rep["ranked_megatheorems"][0]
    assert m["name"] == "smirnov_sle6"
    assert m["has_paired_annotation"] is True
    assert "FLAG_UNIVERSE_ZERO_PIN" in m["review_flags"]


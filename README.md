# `formal-papers-megatheorem-audit`

Deterministic + ScaleDown-assisted `@[megatheorem]` dependency and specification auditor for Google DeepMind's `google-deepmind/formal-papers` (`PaperLib`), paired with Lean `4.36.0` kernel-verified specification witnesses (`PaperLibSpecWitnesses.lean`).

## Layout

- `src/megatheorem_spec_auditor.py` — Full-repository `PaperLib` `@[megatheorem]` & `@[megatheorem_corollary]` DAG scanner, 7-flag TCC review heuristic engine, non-circular witness taxonomy, and optional Stage-0 ScaleDown `POST /classify` screening (`chunks <= 36`, `0.0 GB` M2 VRAM).
- `tests/test_megatheorem_spec_auditor.py` — Offline deterministic `pytest` unit test suite.
- `PaperLibSpecWitnesses.lean` — Standalone Lean `4.36.0` + Mathlib `v4.36.0` (`fc4f59e577fe`) kernel witness module (`0` `sorry`, `0` `native_decide`, standard axioms only).
- `results/megatheorem_audit_summary.json` — Complete JSON census over `43,521` `PaperLib` `.lean` files at commit `6fbdced1be1cb1154052f19f5ca64052e32dc819` (`184` megatheorems, `1,214` corollaries).
- `MEGATHEOREM_SPECIFICATION_AUDIT_REPORT.md` — Full technical report and top-15 hub dossier.

## Reproduction

```bash
# 1. Run deterministic unit tests
pytest tests/

# 2. Scan a local google-deepmind/formal-papers checkout
python3 src/megatheorem_spec_auditor.py \
  --formal-papers-root upstream/formal-papers \
  --output-json results/megatheorem_audit_summary.json

# 3. Verify Lean 4.36.0 kernel witnesses
lake build PaperLibSpecWitnesses
```

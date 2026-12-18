# Specification & Dependency Audit of Google DeepMind `formal-papers` (`PaperLib`) `@[megatheorem]` Pillars

## Executive Summary

- **Pinned Upstream Snapshot:** `https://github.com/google-deepmind/formal-papers` at commit `6fbdced1be1cb1154052f19f5ca64052e32dc819` (`leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- **Full `PaperLib` Census (`43,521` `.lean` files scanned in `29.97s`):**
  - **`184` `megatheorem` pillars** across `19` top-level `PaperLib.*` mathematical domains (`184/184` paired with `annotations/PaperLib/*.jsonl` bibliographic sidecars).
  - **`1,214` `@[megatheorem_corollary]` declarations** (`1,217` attribute occurrences across `232` `.lean` files).
- **Stage-0 ScaleDown `POST /classify` Screening (`0.0 GB` M2 VRAM):**
  - Screened all `184` megatheorem signatures + enclosing `variable` contexts (`chunks <= 36`, `55,860` billed input tokens, `\$0.002793` total OPEX, `12.00s` wall latency), flagging `45` high-complexity signatures at binary threshold $\tau = 0.30$ alongside `19` deterministic 7-flag TCC review matches.
- **Audit Outcome & Kernel-Verified Witnesses (`PaperLibSpecWitnesses.lean`):**
  - **Zero unsound/false pillars (`COUNTEREXAMPLE_REFUTATION = 0`) and zero vacuous-antecedent pillars (`VACUOUS_ANTECEDENT = 0`)** were found among the inspected top hubs and review-flagged `megatheorem` declarations (`PaperLib`'s `megatheorem` macro enforces monomorphic `private axiom <name>.megatheoremAx`, bans global `simp`/`aesop`/`grind`/`instance` attributes, and pairs major pillars with explicit sharpness counterexamples).
  - **Cross-Pillar `GRH -> RH` Axiom-Cone Subsumption Certified:** `PaperLib` intentionally keeps `PaperLib.RiemannZeta.re_eq_half_of_eq_zero : _root_.RiemannHypothesis` (`14` transitive corollaries) independent of `PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero : _root_.GeneralizedRiemannHypothesis` (`27` transitive corollaries) so `#print axioms` distinguishes theorems requiring only classical `RH` from those requiring Dirichlet `GRH` (`RiemannHypothesis.lean:27-30`). In `PaperLibSpecWitnesses.lean` (`dirichlet_grh_discharges_paperlib_rh_megatheorem`), we prove unconditionally in stock Mathlib `v4.36.0` (`[propext, Classical.choice, Quot.sound]`) that `PaperLib`'s Dirichlet `GRH` signature discharges `_root_.RiemannHypothesis` at modulus `N = 1`, certifying `2 -> 1` axiom-cone subsumption for any formalization that already imports `GRH`.
  - **All `5/5` `FLAG_UNIVERSE_ZERO_PIN` Pillars Formally Resolved:**
    1. **Rank-#4 Hub `torunczyk_polish_ar_homeomorph` (`30` transitive corollaries, `TorunczykCharacterization.lean:620`):** Pins `hDisc : ∀ (ι : Type 0), HasClosedDiscreteEmbedding ι X ↔ HasClosedDiscreteEmbedding ι Y` on `[PolishSpace X] [PolishSpace Y]`. We prove in `PaperLibSpecWitnesses.lean` (`countable_of_hasClosedDiscreteEmbedding` and `torunczyk_closedDiscrete_spectrum_univ_iff_type0`) that every closed discrete embedding into a second-countable space forces `Countable ι`, bijecting `ι : Type w` onto a subtype of `ℕ : Type 0` with zero loss of generality.
    2. **Positive Existential `Type 0` Strengthening (`4/5` pillars: `kmrr_exists_folner_progressive_system`, `ikeda_watanabe_divForm_diffusion_realization`, `smirnov_ising_sle3`, `smirnov_percolation_sle6`):** Each places `Type 0` in positive existential position (`∃ Ω : Type 0, ...`), which is *stronger* than `∃ Ω : Type u, ...` across universes via `ULift.{u, 0}` (`exists_type0_strengthens_exists_univ`), dual to negative universal `∀ H : Type 0` pins (`JSP-000024`).

---

## 1. Architectural Distinction: Declaration-Level Reachability vs. Package `formalization.yaml` Unions

Following the multi-model `mumo` panel protocol, our auditor (`src/megatheorem_spec_auditor.py`) strictly separates:

1. **Package-Wide `formalization.yaml` `status.axioms` Unions:** List every `.megatheoremAx` transitively imported anywhere in an arXiv paper formalization target, which over-approximates declaration-level reliance when helper modules are co-imported.
2. **Declaration-Level `@[megatheorem]` -> `@[megatheorem_corollary]` Reachability:** Tracks same-module `@[megatheorem_corollary]` references, external `PaperLib.*` module imports + identifier references, and the transitive BFS closure across the `1,214`-node `@[megatheorem_corollary]` DAG.

---

## 2. Domain & Review-Flag Census (`6fbdced1be1c`)

### 2.1 Top-Level `PaperLib.*` Domain Distribution (`184` Pillars)

| Domain | Pillars | Domain | Pillars |
| :--- | :---: | :--- | :---: |
| `NumberTheory` | `46` | `RingTheory` | `4` |
| `Analysis` | `25` | `Algebra` | `3` |
| `GroupTheory` | `23` | `AlgebraicTopology` | `3` |
| `Combinatorics` | `18` | `KnotTheory` | `3` |
| `Geometry` | `13` | `RepresentationTheory` | `3` |
| `Probability` | `11` | `FieldTheory` | `2` |
| `Topology` | `9` | `MeasureTheory` | `2` |
| `AlgebraicGeometry` | `6` | `LowDimTopology` | `1` |
| `Dynamics` | `6` | `Optimization` | `1` |
| `Computability` | `5` | **Total** | **`184`** |

### 2.2 Deterministic 7-Flag TCC Review Distribution (`19` Flagged Signatures)

| Review Flag | Count | Audit Disposition |
| :--- | :---: | :--- |
| `FLAG_TOTALIZED_DIVISION_OR_INV` | `13` | All `13` carry explicit positivity/domain guards (`1 < n`, `396738 ≤ x`, `1 < m * n`, `Tendsto V atTop atTop` in `∃ x ≥ X`, or rational numeric constants such as `1 / 7000`, `2 / 3`, `1 / 4`). |
| `FLAG_UNIVERSE_ZERO_PIN` | `5` | `1/5` (`torunczyk_polish_ar_homeomorph`) proved universe-invariant via second-countable discrete-spectrum collapse; `4/5` are positive existential `∃ Ω : Type 0` strengthenings. |
| `FLAG_CONDITIONALLY_COMPLETE_LATTICE_DEFAULT` | `1` | `hilario_sa_sanchis_teixeira_geometric_defects` (`Pillars.lean:93`) uses measure evaluation `.real`, bounded by finite quenched bond probability measure. |

---

## 3. Top 15 High-Leverage `megatheorem` Hubs by Transitive `@[megatheorem_corollary]` Reach

| Rank | Megatheorem | `PaperLib` Location | Same-Mod Cor. | Ext-Mod Refs | Direct Cor. | Transitive Reach | Review Flags | ScaleDown $P(\text{hazard})$ |
| :---: | :--- | :--- | :---: | :---: | :---: | :---: | :--- | :---: |
| 1 | `exists_canonical_motivicEulerSumRing` | `NumberTheory/MultipleZeta/MotivicDescent.lean:607` | 2 | 0 | 2 | **73** | `[]` | `0.1561` |
| 2 | `PaperLib.GroupTheory.FiniteSimpleGroup.finite_isSimpleGroup_and_natCard_eq_iff` | `GroupTheory/FiniteSimpleGroup/Classification/OrderClassification.lean:62` | 0 | 1 | 2 | **59** | `[]` | `0.2568` |
| 3 | `IsBerge.isPerfect_of_finite` | `Combinatorics/StructuralDecomposition/PerfectGraph.lean:585` | 2 | 3 | 2 | **47** | `[]` | `0.3486` |
| 4 | `PaperLib.TopologicalSpace.torunczyk_polish_ar_homeomorph` | `Topology/Manifold/TorunczykCharacterization.lean:620` | 2 | 0 | 2 | **30** | `['FLAG_UNIVERSE_ZERO_PIN']` | `0.0637` |
| 5 | `perelman_prime_jsj_geometrization` | `Topology/Manifold/GeometrizationDecomposition.lean:1029` | 0 | 1 | 1 | **29** | `[]` | `0.0675` |
| 6 | `PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero` | `NumberTheory/LSeries/GeneralizedRiemannHypothesis.lean:272` | 8 | 0 | 8 | **27** | `[]` | `0.2689` |
| 7 | `wolpert_abikoff_fenchelNielsen_multicurve` | `LowDimTopology/MappingClassGroup/FenchelNielsenCoordinates.lean:969` | 2 | 0 | 2 | **27** | `[]` | `0.3074` |
| 8 | `PaperLib.TopologicalGroup.malcev_iwasawa_connected_locallyCompact` | `Topology/TopologicalGroup/MalcevIwasawaStructure.lean:92` | 1 | 1 | 3 | **25** | `[]` | `0.0901` |
| 9 | `moise_munkres_smooth_uniqueness` | `Topology/ManifoldStabilization/MoiseMunkresUniqueness.lean:328` | 2 | 0 | 2 | **25** | `[]` | `0.4688` |
| 10 | `IsWagnerPlanar.colorable_four` | `Combinatorics/StructuralDecomposition/FourColor.lean:312` | 2 | 3 | 6 | **24** | `[]` | `0.4225` |
| 11 | `hiroseOhta_harmonicSchrodinger_unique_positive` | `Analysis/FractionalSobolev/HarmonicTrappingPillars.lean:821` | 3 | 0 | 3 | **23** | `[]` | `0.3074` |
| 12 | `exists_chuzhoyTan_treewidth_bound_of_not_isMinor_rectGridGraph` | `Combinatorics/GraphMinor/GridForcing.lean:320` | 1 | 1 | 2 | **20** | `[]` | `0.2942` |
| 13 | `PaperLib.YoungDiagram.garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH` | `RepresentationTheory/GarsiaHaiman/FrobeniusPillar.lean:142` | 2 | 1 | 2 | **19** | `[]` | `0.2814` |
| 14 | `nielsenOddPerfectPrimeFactorBound` | `NumberTheory/ExplicitPrimeAbundancy/NielsenOddPerfect.lean:210` | 18 | 0 | 18 | **18** | `[]` | `0.3923` |
| 15 | `stanislavovaStefanov_harmonicFracSchrodinger_nondegenerate` | `Analysis/FractionalSobolev/HarmonicTrappingPillars.lean:862` | 4 | 0 | 4 | **18** | `[]` | `0.2942` |

### Deep-Dive Verification of Top ScaleDown-Flagged Signatures

- **`yamanoi_higher_deriv_zeros` (`P = 0.7879`, `Yamanoi.lean:498`, `6` corollaries):** Flagged by ScaleDown for real-valued Nevanlinna counting differences `logCounting f a r - truncatedLogCounting f a r`. Verified sound: subtraction is over `ℝ` (not `ℕ`), `r > e > 1`, and `logCounting ≥ truncatedLogCounting` termwise.
- **`exists_poor_rinot_shelah_group` (`P = 0.5622`, `Shelah.lean:360`, `1` corollary):** Quantifies `∃ (G : Type u) (_ : Group G), #G = Cardinal.aleph 1 ∧ ...`. Verified sound in every Lean universe `u ≥ 0` because `Cardinal.aleph 1 : Cardinal.{u}` has a carrier in `Type u` (`ℵ₁ ≤ 2^{ℵ₀} = #(ULift.{u} (ℕ → Bool))` under `Classical.choice`).
- **`WeierstrassCurve.gross_zagier_kolyvagin` (`P = 0.5467`, `EllipticModularityCorollaries.lean:594`, `2` corollaries):** Quantifies over `{F : ℂ → ℂ} {U : Set ℂ} (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U)`. Verified sound: `TauCeti`'s `LSeries.IsContinuationOn` enforces connected open domain intersection with the half-plane of convergence (`eqOn_of_subset`), preventing disconnected local-ball spoofing around `s = 1`, and line `740` includes an explicit sharpness counterexample (`not_analyticOrderAt_eq_finrank_without_isContinuationOn`).
- **`exists_threshold_isTGDD_fin` (`P = 0.5156`, `KeevashExistence.lean:434`, `17` corollaries):** Flagged for `ℕ` subtractions `(L - i).choose (t - i)` and `(m - i).choose (t - i)`. Verified guarded by explicit antecedents `i < t`, `t < L`, and `L ≤ m` (`i < t < L ≤ m`).

---

## 4. Non-Circular Kernel Witness Module (`PaperLibSpecWitnesses.lean`)

All theorems in `PaperLibSpecWitnesses.lean` compile cleanly under Lean `4.36.0` (`0` `sorry`, `0` `native_decide`, `0` custom axioms):

| Theorem | Witness Role | Kernel Axiom Footprint |
| :--- | :--- | :--- |
| `dirichlet_grh_discharges_paperlib_rh_megatheorem` | Discharges `_root_.RiemannHypothesis` (`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`, `14` corollaries) from `PaperLibGeneralizedRiemannHypothesis` at `N = 1`. | `[propext, Classical.choice, Quot.sound]` |
| `countable_of_hasClosedDiscreteEmbedding` | Proves any discrete closed embedding `e : ι → X` into `[SecondCountableTopology X]` has `Countable ι`. | `[propext, Classical.choice, Quot.sound]` |
| `torunczyk_closedDiscrete_spectrum_univ_iff_type0` | Discharges `FLAG_UNIVERSE_ZERO_PIN` on Rank-#4 hub `torunczyk_polish_ar_homeomorph` (`30` corollaries) across all universes `Type w`. | `[propext, Classical.choice, Quot.sound]` |
| `exists_type0_strengthens_exists_univ` | Certifies positive existential `∃ Ω : Type 0` strengthening (`4/5` `PaperLib` `Type 0` pins). | `[]` (zero axioms) |
| `provable_iff_true_is_not_vacuity_test` | Proves `P → (P ↔ True)` to demonstrate why `stmt ↔ True` is never a valid vacuity diagnostic. | `[]` (zero axioms) |
| `counterexample_totalized_nat_sub_refutation` | Non-circular `COUNTEREXAMPLE_REFUTATION` (`¬ stmt`) template for unguarded `Nat.sub`. | `[propext, Quot.sound]` |
| `ssup_unbounded_default_zero_collapse` | Proves `sSup (Set.Ioi (0 : ℝ)) = 0` and refutes upper-bound validity when `BddAbove` is omitted. | `[propext, Classical.choice, Quot.sound]` |

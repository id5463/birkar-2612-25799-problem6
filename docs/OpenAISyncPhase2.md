# Dec 2026 External Repo Sync — Phase 2

**Date:** 2026-12-21  
**Local toolchain:** Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`  
**New files created (Phase 1 files untouched):**
- `BirkarProblem6/UsageB/OpenAISyncPhase2.lean` (**767 lines**, 24 exported theorems)
- `docs/OpenAISyncPhase2.md` (this file)

**External commits referenced (from `/tmp/{oai,mmp,atlas}_sync_2026`):**
- `openai/math`: `25d68c071b4859f800ddbe07a3d51f37830104d2` (Lean `v4.34.1`, Mathlib `d13f23b7`, Apache 2.0)
- `AxiomMath/MMP`: `53e5ba1a99cff54a19cae10b910942ef991710e2` (Lean `v4.36.0`, Apache 2.0)
- `facebookresearch/atlas-lean`: `696b1189bef69016b9ea711fa068979f635f58c8` (Lean `v4.36.0`, Apache 2.0)

## 1. General `B = ℙ^n_ℂ` Elliptic CY `(n+1)`-Fold Table (`D_c = σ + c π^* Δ`)

For a minimal Weierstrass elliptic CY `(n+1)`-fold over `ℙ^n_ℂ` (`d = n + 1`, `L = -K_{ℙ^n} = 𝒪(n + 1)`, `Δ ~ 12(n + 1) H`, `D_c ~ σ + 12c π^* L`, `σ|_σ = -(n + 1) H`):
- `D_c · F = 1`
- `D_c · σ(ℓ) = (12c - 1)(n + 1)` for a line `ℓ ⊂ ℙ^n`
- `σ · D_c^n = (12c - 1)^n (n + 1)^n`
- `D_c^{n+1} = ((12c)^{n+1} - (12c - 1)^{n+1})(n + 1)^n`
- Crossover `c_n := (n + 2) / (12(n + 1))` where `D_c · σ(ℓ) = 1`: strictly decreasing in `n` with `c_n → 1/12⁺` as `n → ∞`.

| `n` | Manifold (`d = n + 1`) | `L · ℓ` | `Δ / H` | `D_c · σ(ℓ)` | `D_c^{n+1}` | Crossover `c_n` | At `c = 1/6`: `D · σ(ℓ)` / `D^{n+1}` | Submaximal `r` (`mF = 1`, `c = 1/6`) |
| ---: | --- | ---: | ---: | --- | --- | --- | --- | --- |
| 1 | Elliptic K3 / `ℙ¹` (`d = 2`) | 2 | 24 | `24c - 2` | `48c - 2` | `1/8` | `2` / `6` | `1 ≤ r ≤ 5` (need `r ≥ 6`) |
| 2 | Elliptic CY3 / `ℙ²` (`d = 3`) | 3 | 36 | `36c - 3` | `9(432c² - 36c + 1)` | `1/9` | `3` / `63` | `1 ≤ r ≤ 62` (need `r ≥ 63`) |
| 3 | Elliptic CY4 / `ℙ³` (`d = 4`) | 4 | 48 | `48c - 4` | `64(6912c³ - 864c² + 48c - 1)` | `5/48` | `4` / `960` | `1 ≤ r ≤ 959` (need `r ≥ 960`) |
| `n` | Elliptic CY `(n+1)` / `ℙ^n` | `n + 1` | `12(n+1)` | `(12c-1)(n+1)` | `((12c)^{n+1}-(12c-1)^{n+1})(n+1)^n` | `(n+2)/(12(n+1))` | `(n+1)` / `(2^{n+1}-1)(n+1)^n` | `1 ≤ r < (n+1)^n · ((12c)^{n+1}-(12c-1)^{n+1})` |

For every `n ≥ 1` and `c > 1/12`, `D_c^{n+1} > (n + 1)^n ≥ 2 > 1`, so `r = 1` is strictly submaximal in every dimension (`1 < (D_c^{n+1})^{1/(n+1)}`). On `σ` with `N_1(X) = ℤ σ(ℓ) ⊕ ℤ F` (irreducible fibers), splitting curves into `C ⊄ π^{-1}(H)` (Bézout `mC ≤ a` gives ratio `≥ (12c-1)(n+1)`) and `C ⊂ π^{-1}(ℓ)` (`b ≥ (n+1)a`, Bézout `mC · mF ≤ a` gives ratio `> 1/mF`) yields the exact 1-point Seshadri constant `min(1, (12c - 1)(n + 1))` (for CY3: `min(1, 36c - 3)`, crossing `1` at `c = 1/9`).

## 2. Upstream Porting Audit (`v4.34.1` Clean Ports vs Blocked)

### Ported cleanly in Phase 2 (`OpenAISyncPhase2.lean`, zero `Vendor/` or `v4.36` deps)

| Upstream Source | Commit / Lines | Ported Declarations | Notes |
| --- | --- | --- | --- |
| `atlas-lean` `library/MathlibExt/AlgebraicGeometry/LogPairDiscrepancyDiscrepancyAdjointIndependence.lean` | `696b1189` lines 311–363 | `weilRealCast`, `real_relations_of_int_relations`, `pulled_sum_eq_of_divisor_eq` | Uses `Module.Baer.of_divisible ℝ`; replaced v4.36 `LinearMap.liftOfSurjective` with v4.34.1 `LinearMap.quotKerEquivOfSurjective` + `Submodule.liftQ`. Generalized from `PrimePoint V` to arbitrary `α`. |
| `openai/math` `#039` `lean/OAI/AlgebraicGeometry/Seshadri/Blowup/UnequalNefNumerics.lean` | `25d68c07` lines 12–112 | `exists_bounded_rational_perturbation`, `rational_positive_common_scale`, `exists_integral_unequal_perturbation` | Verbatim v4.34.1 port (zero edits). Supports unequal-multiplicity multipoint Seshadri bounds. |
| `openai/math` `#039` `lean/OAI/AlgebraicGeometry/Seshadri/Intersection/QuadraticSequence.lean` | `25d68c07` lines 12–59 | `periodic_nat_gcd`, `periodic_nat_coprime_constant`, `quadratic_of_coprime_differences` | Verbatim v4.34.1 port (zero edits). |
| `openai/math` `#039` `lean/OAI/AlgebraicGeometry/Seshadri/Geometry/GeneralQuadraticNumerics.lean` | `25d68c07` lines 11–42 | `Quadratic`, `Quadratic.reindex`, `quadratic_of_twisted` | Verbatim v4.34.1 port (zero edits). |

### Not ported (exact blockers documented honestly)

| Upstream Result | Exact Blocker |
| --- | --- |
| `atlas-lean` `CartierAtlas.coefficient_eq` (`LogPairs.lean:206-219`) | Easy v4.34.1 port (`ord_of_isUnit` + `ord_mul` exist), but belongs inside `BirkarProblem6/Vendor/LogPairs.lean` (not owned here; `Vendor/` is not prebuilt in `.lake/`). |
| `atlas-lean` `canonical_frame_independence` (full scheme statement, 107 lines) | Algebraic core already ported in `OpenAISync2026.unit_change_of_rank_one_frames`; full scheme statement needs `Vendor/LogPairs` `.olean` + v4.34.1 replacements for `ord_algebraMap_eq_zero_of_isUnit` and `algebraMap_functionField_ne_zero`. |
| `atlas-lean` `discrepancy_adjoint_independence` (full scheme statement, 403 lines) | Baer real-relations core now ported above (`real_relations_of_int_relations`, `pulled_sum_eq_of_divisor_eq`); full scheme statement needs `CartierAtlas.coefficient_eq`, `local_unit_of_ord_eq_zero`, and `Vendor/LogPairs` `.olean`. |
| `atlas-lean` `discrepancy_model_independence` (344 lines) | Uses `OrderOfVanishing.DVR`, `ExteriorAlgebra.powMapₛₗ`, `Scheme.exists_algebraMap_eq_iff_ord_nonneg`, `Vendor/LogPairs` `.olean`, and transitive `v4.36` deps (`RingTheory/Depth/Basic`). |
| `AxiomMath/MMP` `isRelativelySemiample_of_isKltPair_of_isRelativelyNef` (`MMP/AlgebraicGeometry/FiberSpace/LogEllipticRelativeSemiample.lean`, `v4.36.0`) | Imports 40+ `MMP` and `StacksFrontier` modules (`module`, `public import`, `MMP.Mori.IsKltPair`, `MMP.Fourfold.IsContraction`, `GlobalGenerationNearFibre`, etc.); requires a v4.36 toolchain upgrade or full MMP port. Same applies to `NefThresholdConvexity.lean` (KM 3.4) and `PointBlowupLogDiscrepancy.lean` (KM 3.1.4/3.1.5). |

### Connections to `Weierstrass7Brane` and `FunctionFieldHeight`

- **`openai/math` `#033` `LogKodaira/FiberNegative.lean` (`25d68c07`, lines 53–73):** Defines `SmoothProjectiveVariety` over `ℂ` (`Proj (homogeneousSubmodule (Fin (N + 1)) ℂ)`) and proves `veryGenerally_fiber_negative_branch` for the `κ̄(F) = -∞` branch. For a minimal Weierstrass elliptic fibration (`Weierstrass7Brane.lean`), smooth fibers have `κ(F) = 0`, so `#033` does **not** apply to the elliptic CY total space; it applies to the ambient `ℙ¹`-bundle `ℙ(E) → B` (`κ(ℙ¹) = -∞`, so every positive logarithmic pluricanonical section vanishes). No standalone pure-algebra lemma extracts cleanly from `FiberNegative.lean` (its proof delegates directly to `NonzeroFiber.lean` / `RelativeCanonical.lean`).
- **`openai/math` `#386` `FunctionFieldBSD.lean` (`25d68c07`, lines 721–748):** States `Comparator.birch_swinnerton_dyer` for abelian varieties over global function fields (curves over finite fields `𝔽_q`), with `Neron A`, local Tamagawa numbers `M.c v`, `Sha A R`, and `L B num den`. This is complementary to `BirkarProblem6/Rules/FunctionFieldHeight.lean` (which proves Hadamard-free ultrametric determinant degree bounds and intrinsic SNF simultaneous comparison over `k[t]` for arbitrary field `k`); its `Neron` / Kodaira–Néron local fiber factor `M.c v` is the arithmetic analogue of the Kodaira fiber classification in `Weierstrass7Brane.lean` / `BlowupLogDiscrepancy.lean`.

## 3. Verification & Exported Theorems (`OpenAISyncPhase2.lean`)

- **Check command:** `lake env lean BirkarProblem6/UsageB/OpenAISyncPhase2.lean 2>&1` → **exit code `0`**, zero errors, zero warnings, **767 lines**.
- **Axiom check:** `#print axioms` via `lake env lean --stdin` → **exit code `0`**; all **24 exported theorems** depend strictly on `[propext, Classical.choice, Quot.sound]` (`periodic_nat_gcd` and `periodic_nat_coprime_constant` use only `[propext, Quot.sound]`). Zero `sorry`, zero `admit`, zero custom `axiom`.

| § | Theorem | Summary |
| --- | --- | --- |
| 1 | `ellipticPn_selfInt_closed_form` | Closed-form `((12c)^{n+1}-(12c-1)^{n+1})(n+1)^n` & recursive decomposition on `ℙ^n`. |
| 1 | `ellipticPn_crossover_exact` | `D_c · σ(ℓ) = 1 ↔ c = c_n = (n+2)/(12(n+1))`, with `1/12 < c_n ≤ 1/8` (`n ≥ 1`). |
| 1 | `ellipticPn_crossover_strictAnti_and_tendsto` | `StrictAnti ellipticPnCrossover` and `c_n → 1/12⁺` as `n → ∞`. |
| 1 | `weierstrassVolCoeff_eq_geom_sum` | `weierstrassVolCoeff (n+1) c = ∑_{j=0}^n (12c)^j (12c-1)^{n-j}`. |
| 1 | `ellipticPn_selfInt_gt_Ltop` | `1 < weierstrassVolCoeff (n+1) c`, `(n+1)^n < D_c^{n+1}`, `1 < D_c^{n+1}` (`n ≥ 1, c > 1/12`). |
| 1 | `ellipticPn_selfInt_strictMono_c` | Strict monotonicity of `D_c^{n+1}` in `c > 1/12` (`n ≥ 1`). |
| 1 | `ellipticPn_nakai_moishezon_positive` | Numerical positivity of `D_c + ε π^* H = D_{c'}` on fibers, `σ`-subvarieties, and `D_{c'}^{n+1}`. |
| 1 | `ellipticPn_table_n1_n2_n3` | Explicit table for `n = 1` (K3), `n = 2` (CY3/`ℙ²`), `n = 3` (CY4/`ℙ³`). |
| 2 | `ellipticPn_curve_outside_hyperplane_ratio_ge` | `C ⊄ π^{-1}(H)` (`mC ≤ a`) ⇒ `D_c · C / mC ≥ min 1 ((12c-1)(n+1))`. |
| 2 | `ellipticPn_curve_inside_surface_ratio_gt` | `C ⊂ π^{-1}(ℓ)` (`(n+1)a ≤ b`, `mC · mF ≤ a`) ⇒ `D_c · C / mC > 1 / mF`. |
| 2 | `ellipticPn_seshadri_exact_on_sigma` | Exact `sInf R = min 1 ((12c-1)(n+1))` on `σ` (`N_1(X) = ℤ σ(ℓ) ⊕ ℤ F`). |
| 2 | `cy3_seshadri_exact_on_sigma` | CY3 specialization: `sInf R = min 1 (36c - 3)` (crossing `1` at `c = 1/9`). |
| 2 | `ellipticPn_submaximal` | Strict submaximality `ε < (D_c^{n+1}/r)^{1/(n+1)}` for `r < mF^{n+1} · D_c^{n+1}`. |
| 2 | `ellipticPn_submaximal_corollaries` | `r = 1` submaximal for all `n ≥ 1, c > 1/12`; at `c = 1/6`: `r ≤ 62` (CY3), `r ≤ 959` (CY4). |
| 3 | `real_relations_of_int_relations` | `atlas-lean` Baer-extension real-relations core of `discrepancy_adjoint_independence`. |
| 3 | `pulled_sum_eq_of_divisor_eq` | Pulled-back coefficient equality for two real Weil-equivalent Cartier combinations. |
| 4 | `exists_bounded_rational_perturbation` | `openai/math` `#039` `UnequalNefNumerics.lean:13-41`. |
| 4 | `rational_positive_common_scale` | `openai/math` `#039` `UnequalNefNumerics.lean:43-60`. |
| 4 | `exists_integral_unequal_perturbation` | `openai/math` `#039` `UnequalNefNumerics.lean:62-112`. |
| 4 | `periodic_nat_gcd` | `openai/math` `#039` `QuadraticSequence.lean:12-24` (no `Classical.choice`). |
| 4 | `periodic_nat_coprime_constant` | `openai/math` `#039` `QuadraticSequence.lean:26-31` (no `Classical.choice`). |
| 4 | `quadratic_of_coprime_differences` | `openai/math` `#039` `QuadraticSequence.lean:33-59`. |
| 4 | `Quadratic.reindex` | `openai/math` `#039` `GeneralQuadraticNumerics.lean:15-28`. |
| 4 | `quadratic_of_twisted` | `openai/math` `#039` `GeneralQuadraticNumerics.lean:30-42`. |

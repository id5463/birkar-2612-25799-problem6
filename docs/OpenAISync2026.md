# Dec 2026 External Repo Sync (`openai/math`, `AxiomMath/MMP`, `facebookresearch/atlas-lean`)

**Inspection date:** 2026-12-21  
**Local toolchain:** Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` (`BirkarProblem6`)  
**Clones used (read-only, `/tmp/`):** `/tmp/oai_sync_2026`, `/tmp/mmp_sync_2026`, `/tmp/atlas_sync_2026`

## 1. Inspected Repository Heads

| Repository | HEAD Commit SHA | Commit Date / Subject | Toolchain / Mathlib | License | Size (checked) |
| --- | --- | --- | --- | --- | --- |
| `openai/math` | `25d68c071b4859f800ddbe07a3d51f37830104d2` | `2026-12-19 17:19:35 -0800` (`Merge pull request #10 from openai/codex/update-12-19`) | Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` (**exact match**) | Apache 2.0 | 756 manuscripts, 381 families (`CONTENTS.md`) |
| `AxiomMath/MMP` | `53e5ba1a99cff54a19cae10b910942ef991710e2` | `2026-12-02 12:24:45 +0000` (`Merge pull request #4 from AxiomMath/bump-v4.36.0`) | Lean `v4.36.0` (**v4.36 port needed**) | Apache 2.0 | 2,276 files |
| `facebookresearch/atlas-lean` | `696b1189bef69016b9ea711fa068979f635f58c8` | `2026-12-20 17:57:35 +0000` (`Merge: speed up the taxonomy folder checks on be34b1e3 (tip bcc030ba)`) | Lean `v4.36.0` (**v4.36 port needed**) | Apache 2.0 | 63,797 `.lean` files |

> No Dec 20–21, 2026 additions exist in `openai/math` as of `25d68c07`; the latest merge is the Dec 19, 2026 `#386` update.

## 2. `openai/math` Relevance Audit: Lean-Verified vs PDF-Only

| Family | Topic | Status | Exact Lean Path(s) & Notes |
| --- | --- | --- | --- |
| `#033` | Iitaka subadditivity / reverse log Kodaira inequality (negative-fiber branch) | **Lean-verified (v4.34.1, exact match)** | `lean/docs/033.md`; `lean/ComparatorChallenges/LogKodairaFiberNegative.{lean,json}`; proof: `lean/OAI/AlgebraicGeometry/LogKodaira/FiberNegative.lean` (lines 14, 33, 53; imported in `lean/OAI.lean`; permitted axioms: `propext`, `Quot.sound`, `Classical.choice`). Applies when `κ̄(F) = -∞` (so covers the ambient `ℙ¹`-bundle `ℙ(E) → B`, **not** smooth elliptic fibers where `κ(F) = 0`). Finite-dim and negative-base branches are PDF-only. |
| `#034` | Log abundance (compact Kähler / char-0 projective), **Birkar's Stein-degree conjecture for ordinary ℚ-pairs**, log CY fibration denominator/effective bounds (`dim ≤ 4`), slc log CY index conjecture | **PDF-only** | No `lean/docs/034.md`. (`CONTENTS.md` lines 859, 958–985.) |
| `#035` | LC threefold abundance in numerical dimension 1 (`char p > 3`) | **PDF-only** | No `lean/docs/035.md`. (`CONTENTS.md` line 992.) |
| `#036` | Generalized abundance & minimal models / Mori fibre spaces for generalized lc ℚ-pairs | **PDF-only** | No `lean/docs/036.md`. (`CONTENTS.md` lines 1017, 1042, 1051.) |
| `#037` | Ordinary-double-point normalized-volume gap (`≤ 2(n-1)^n`, `162` in dim 4) | **PDF-only** | No `lean/docs/037.md`. (`CONTENTS.md` lines 1060, 1076.) |
| `#038` | Fujita's freeness conjecture (`K_X + mL`, `m ≥ n+1`) | **PDF-only** | No `lean/docs/038.md`. (`CONTENTS.md` line 1085.) |
| `#039` | Nagata's conjecture & maximal multipoint Seshadri constants | **Lean-verified (v4.34.1, exact match) for dim 2, char 0**; higher-dim & char-`p` PDF-only | `lean/docs/039.md`; `lean/ComparatorChallenges/Nagata.{lean,json}` (`OAI/AlgebraicGeometry/PlaneCurves/Nagata.lean`); `lean/ComparatorChallenges/MaximalSeshadriConstants.{lean,json}` (lines 274–408; proof: `OAI/AlgebraicGeometry/Seshadri/Main.lean`, imported in `lean/OAI.lean`). Pure-Mathlib lemmas `exists_homogeneous_surplus` (`Seshadri/Interpolation/SeshadriUpperNumerics.lean:12-53`) and `negative_boundary_perturbation` (`Seshadri/Blowup/NefPerturbation.lean:12-98`) **ported verbatim** into `BirkarProblem6/UsageB/OpenAISync2026.lean`. |
| `#041` | Hyperkähler SYZ & projective-space bases of Lagrangian fibrations | **PDF-only** | No `lean/docs/041.md`. (`CONTENTS.md` line 1160.) |
| `#055` | Gepner symmetry & large-volume Bridgeland stability on CY3 | **PDF-only** | No `lean/docs/055.md`. (`CONTENTS.md` line 1404.) |
| `#056` | Termination of projective & Kähler fourfold MMPs | **PDF-only** | No `lean/docs/056.md`. (`CONTENTS.md` lines 1429–1454.) |
| `#194` | Lech's multiplicity conjecture (complete-domain Dutta multiplicity comparison only) | **Lean-verified (v4.34.1)** (partial) | `lean/docs/194.md`; `lean/ComparatorChallenges/DuttaDomain.{lean,json}`. Full arbitrary-characteristic flat-local Lech theorem is PDF-only. |
| `#385` | Dec 14, 2026: Beal's conjecture & FLT; *Simultaneous adelic comparison* / Erdős–Mollin–Walsh / absolute spectral height | Beal/FLT **Lean-verified**; other 3 papers **PDF-only** | `lean/docs/385.md`; `lean/ComparatorChallenges/{Beal,FermatLastTheorem}.lean`. (Earlier `ColdPrice.ProductFormulaAt` lives in `OAI/NumberTheory/ExtendedRiemannHypothesis/Price/`.) |
| `#386` | Dec 19, 2026: BSD rank over `ℚ`, `Sha` finiteness (`E/ℚ` and `AV/K`), full function-field BSD, Tate conjecture for divisors (`dim ≤ 2`, `ℚ_ℓ` and `ℤ_ℓ`) | **Lean-verified (v4.34.1, exact match)** | `lean/docs/386.md`; `BSD.lean:56` (`weakBSD`), `ShaFiniteness.lean:74`, `ShaAV.lean:126`, `FunctionFieldBSD.lean:721`, `TateDivisorsSurface.lean:327,339`. Sym^m RH and arbitrary-dim/f.g. Tate conjecture extensions are PDF-only. |

> Note on `openai/math`'s `LogKodaira/FiberNegative.lean`: it is imported in `lean/OAI.lean` and paired with `ComparatorChallenges/LogKodairaFiberNegative.json` (permitted axioms `propext`, `Quot.sound`, `Classical.choice`), even though `lean/formalization.yaml` omits a `LogKodaira` entry.

## 3. `AxiomMath/MMP` (`v4.36.0`) vs `BirkarProblem6/Vendor/LogPairs.lean` (`v4.34.1`)

`AxiomMath/MMP` contains **no** `LogCanonicalThreshold` / `lct` module (its `*Threshold*` files cover nef thresholds and boundary-removal thresholds: `NefThresholdConvexity.lean`, `BelowNefThreshold.lean`, `NefThresholdRational.lean`, `RealLcNefThreshold.lean`, `BoundaryRemovalThreshold.lean`, `NefThresholdRay.lean`). It does contain a rich v4.36.0 singularity/discrepancy library:

| Concept | `AxiomMath/MMP` (`53e5ba1a`, Lean `v4.36.0`) | `Vendor/LogPairs.lean` (Lean `v4.34.1`, trimmed `atlas-lean` port) | Key Differences / Next-Port Guidance |
| --- | --- | --- | --- |
| Log discrepancy | `MMP.Intersection.IsLogDiscrepancy` (`Singularities/LogDiscrepancy.lean:76`) — relational predicate `a = 1 + ordPullback ω - ∑ rᵢ coeff_E(C'ᵢ)` over `DivisorOver k sX` (proper `f : Y ⟶ X`); also `MMP.Flips.IsDiscrepancyWith` / `discrep : EReal` (`DiscrepancyDefs.lean`, `PairClasses.lean:58,74`). | `logDiscrepancy M p : ℝ` (`Vendor/LogPairs.lean:339`) — functional definition `1 + canonicalDivisor M.data.canonical p - pulledCombinationCoefficient M P.adjoint p` over `BirationalModel P`. | `MMP` avoids `Classical.choose` via relational predicates and works over arbitrary base fields (not just `[PerfectField k]`), but requires v4.36 APIs (`module`, `public import`, `StacksFrontier`). |
| Log canonical | `MMP.Intersection.IsLogCanonicalPair Δ` (`LogDiscrepancy.lean:92`, effective `ℚ`-divisor, `A ≥ 0`); `MMP.Flips.IsLogCanonical n K D` (`PairClasses.lean:100`, `ℝ`-boundary, `a ≥ -1`, proved iff `a_ℓ ≥ 0` at line 109). | `IsLogCanonical P` (`Vendor/LogPairs.lean:349`, `HasModelCalculus P ∧ ∀ M p, 0 ≤ logDiscrepancy M p`). | `MMP` additionally has `isLogCanonical_iff_logDiscrepancy` linking discrepancy and log discrepancy; clean pattern to port once `HasModelCalculus` is instantiated. |
| dlt | `MMP.Intersection.IsDltPair B` (`LogDiscrepancy.lean:102`) — lc + `B ≤ 1` + closed `Z ⊆ X` with `X \ Z` smooth, `B|_{X \ Z}` snc, and `a(E, X, B) > 0` for centers `⊆ Z`. | **Absent** | High-value definition to port for Track 4 (depends on `IsSNC` and `inverseTransformDivisor`). |
| klt / lt | `MMP.Flips.IsKawamataLogTerminal` (`PairClasses.lean:138`), `MMP.Flips.IsLogTerminal` (`PairClasses.lean:125`), `MMP.Flips.IsTerminalPair` / `IsCanonicalPair` (`PairClasses.lean:81,89`). | `IsKlt P` (`Vendor/LogPairs.lean:344`); `IsKlt.isLogCanonical` (line 353). | `MMP` also has `KltDiscrepancyBasics.lean` (proving positive log discrepancy ↔ `discrep > -1 ∧ ⌊B⌋ ≤ 0`), `LogDiscrepancyComparison.lean` (valuation-only uniqueness, `eq_of_valuation_eq`), and `FiberSpace/LogEllipticRelativeSemiample.lean` (klt elliptic 3-fold abundance, v4.36). |
| `lct` / thresholds | **No `lct` file**; nef/scaling thresholds only (`Positivity/NefThresholdConvexity.lean`, etc.). | `Vendor/AffineLogThresholds.lean` (analytic Lebesgue `localThreshold`, `orderAt`). | Keep `Vendor/AffineLogThresholds.lean` (from `atlas-lean`); use `AxiomMath/MMP` only for nef-threshold convexity and dlt/discrepancy bridges. |

## 4. `facebookresearch/atlas-lean` (`696b1189`, `v4.36.0`) Missing Lemmas vs `Vendor/`

| Upstream File | Lines | Status | Missing from `Vendor/`? |
| --- | --- | --- | --- |
| `library/MathlibExt/AlgebraicGeometry/AffineLogThresholds.lean` | 72 | Definitions only (`density`, `IntegrableNear`, `localThreshold`, `translated`, `orderAt`) | Already vendored in `BirkarProblem6/Vendor/AffineLogThresholds.lean`. |
| `library/WantedExt/AlgebraicGeometry/AffineLogThresholdsWanted.lean` | — | `theorem_wanted` only (`localThreshold_lower_order`, `localThreshold_upper_order`) | **Unproved target**, not a proof. |
| `library/WantedExt/AlgebraicGeometry/LogCanonicalThresholdACCOWR3472Problem008Wanted.lean` | — | `theorem_wanted` only (`lctAscendingChainCondition_holds`) | **Unproved target**, not a proof. |
| `library/MathlibExt/AlgebraicGeometry/LogPairs.lean` lines 206–219 (`CartierAtlas.coefficient_eq`) | 14 | **Proved** (uses only `ord_of_isUnit` and `ord_mul`, both present in Mathlib `v4.34.1` `OrderOfVanishing.lean`) | **Missing** from `Vendor/LogPairs.lean` — easy immediate port! |
| `library/MathlibExt/AlgebraicGeometry/LogPairDiscrepancyCanonicalFrameIndependence.lean` (`canonical_frame_independence`) | 107 | **Proved** (`v4.36.0`; algebraic core ported to `v4.34.1` in `OpenAISync2026.unit_change_of_rank_one_frames`) | **Missing** from `Vendor/LogPairs.lean` (needs `ord_algebraMap_eq_zero_of_isUnit` adaptation in v4.34.1). |
| `library/MathlibExt/AlgebraicGeometry/LogPairDiscrepancyDiscrepancyAdjointIndependence.lean` (`discrepancy_adjoint_independence`) | 403 | **Proved** (`v4.36.0`) | **Missing** from `Vendor/LogPairs.lean` — top Track 4 port candidate (needs `CartierAtlas.coefficient_eq` + local unit lemma). |
| `library/MathlibExt/AlgebraicGeometry/LogPairDiscrepancyDiscrepancyModelIndependence.lean` (`discrepancy_model_independence`) | 344 | **Proved** (`v4.36.0`) | **Missing** from `Vendor/LogPairs.lean` — proves valuation-invariance of `logDiscrepancy`. |
| `library/MathlibExt/AlgebraicGeometry/SeshadriConstant.lean` & `SeshadriConstantSubmaximalUpperBoundWanted.lean` | — | **Proved** affine 10-point `ℙ²` Seshadri constant `≤ 1/√10` | Complementary to `openai/math` `#039` (which covers all polarized surfaces and `r ≫ 0`). |

> Note: `BirkarProblem6/Vendor/` is not prebuilt in `.lake/build/lib/lean/BirkarProblem6/`, so `OpenAISync2026.lean` ports the pure-algebra core `unit_change_of_rank_one_frames` without importing `BirkarProblem6.Vendor.LogPairs`.

## 5. Mathematical Note: Elliptic K3 Intersection Factor-of-2 Correction

On a minimal Weierstrass elliptic K3 (`B = ℙ¹`, `L = -K_{ℙ¹} = 𝒪_{ℙ¹}(2)`, `deg L = 2`, `Δ ~ 12 L ~ 24 F`, `σ² = -2`, `σ · F = 1`):
- `D_c = σ + c π^* Δ ~ σ + 24c F`, so **`D_c · σ = 24c - 2`** (not `12c - 2`), `D_c · F = 1`, `D_c² = 48c - 2`, and `D_c · σ` crosses `1` at **`c = 1/8`** (not `1/4`).
- By contrast, on a rational elliptic surface (`L = 1`, `σ² = -1`, `Δ ~ 12 F`), `D_c · σ = 12c - 1`, `D_c² = 24c - 1`, crossing `1` at `c = 1/6`.
- In general dimension `d ≥ 1` (`L = -K_B`, `dim B = d - 1`): `D_c|_σ = (12c - 1) L`, `D_c · σ(C) = (12c - 1)(L · C)`, `σ · D_c^{d-1} = (12c - 1)^{d-1} L^{d-1}`, and `12c · weierstrassVolCoeff (d - 1) c + (12c - 1)^{d-1} = weierstrassVolCoeff d c`.

## 6. `BirkarProblem6/UsageB/OpenAISync2026.lean` Summary & Verification

- **File length:** 613 lines
- **Imports:** `Mathlib`, `BirkarProblem6.StringTheory.Weierstrass7Brane`, `BirkarProblem6.UsageB.AdelicBoundsAndThresholds`
- **Verification:** `lake env lean BirkarProblem6/UsageB/OpenAISync2026.lean 2>&1` → **exit code `0`**, zero errors, zero warnings.
- **Axiom check:** `#print axioms` via `lake env lean --stdin` → **exit code `0`**; all 20 theorems below depend strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero custom `axiom`).

### Exported Theorems (20)

| § | Theorem | Statement Summary |
| --- | --- | --- |
| 1 | `ellipticCY_base_L_times_Dc_pow` | Binomial sum for `(π^* L) · D_c^{d-1} / L^{d-1} = weierstrassVolCoeff (d - 1) c` (`d ≥ 1`). |
| 1 | `ellipticCY_volume_recursion` | `12c · weierstrassVolCoeff (d - 1) c + (12c - 1)^{d-1} = weierstrassVolCoeff d c`. |
| 1 | `ellipticCY_volume_decomposition` | `Lpow`-normalized decomposition `12c · (π^* L · D_c^{d-1}) + σ · D_c^{d-1} = D_c^d`. |
| 1 | `ellipticCY_intersection_table_pos` | Strict positivity of the `D_c` table for `d ≥ 1`, `c > 1/12`, plus `σ · D_c^{d-1} ≤ D_c^d` (`<` for `d ≥ 2`). |
| 1 | `ellipticCY_table_specializations` | Exact formulas for rational elliptic surface, elliptic K3 (`24c - 2`, `48c - 2`, crossover `1/8`), CY3/`ℙ²` (`63` at `1/6`), CY4/`ℙ³` (`960` at `1/6`). |
| 2 | `k3_Dc_intersections` | Exact values `k3Int c 1 0 = 24c - 2`, `k3Int c 0 1 = 1`, `k3SelfInt 1 (24c) = 48c - 2 = 2 · weierstrassVolCoeff 2 c`. |
| 2 | `k3_Dc_ample_iff` | Positivity on `σ`, `F`, `D_c²` iff `1/12 < c`. |
| 2 | `k3_nonbasic_curve_deg_ge` | `2a ≤ b → 24c · a ≤ k3Int c a b`. |
| 2 | `k3_nonbasic_seshadri_ratio_gt` | `1/mF < D_c · C / mC` from Bézout `mC · mF ≤ a` and `c > 1/12`. |
| 2 | `k3_seshadri_exact_on_sigma` | Exact `sInf R = min 1 (24c - 2)` on `σ` (irreducible-fiber case). |
| 2 | `k3_seshadri_exact_off_sigma` | Exact `sInf R = 1 / mF` off `σ` (`1` smooth, `1/2` at `I_1`/`II` double point). |
| 2 | `k3_and_res_sigma_crossover` | Piecewise evaluations crossing `1` at `c = 1/8` (K3) and `c = 1/6` (RES). |
| 2 | `k3_submaximal_vs_oai_039` | Strict submaximality `ε < √(D_c² / r)` whenever `r < mF² (48c - 2)`. |
| 2 | `k3_c16_submaximal_for_r_le_5` | At `c = 1/6` (`D_{1/6}² = 6`), strictly submaximal for `1 ≤ r ≤ 5`. |
| 2 | `k3_oai_039_threshold_lower_bound` | Necessary bound `mF² (48c - 2) ≤ r` for `#039` maximality. |
| 3 | `exists_homogeneous_surplus` | Verbatim v4.34.1 port from `openai/math` `#039` (`SeshadriUpperNumerics.lean:12-53`). |
| 3 | `negative_boundary_perturbation` | Verbatim v4.34.1 port from `openai/math` `#039` (`NefPerturbation.lean:12-98`). |
| 3 | `k3_c16_homogeneous_surplus` | Instantiation of `exists_homogeneous_surplus` on `c = 1/6` elliptic K3 (`H = 6`). |
| 4 | `unit_change_of_rank_one_frames` | Pure-algebra core of `atlas-lean` `canonical_frame_independence` (`LogPairDiscrepancyCanonicalFrameIndependence.lean:32-74`). |
| 5 | `k3_adelic_vs_kodaira_threshold` | Bridge via `total_mult_le_of_simultaneous_comparison` & `birkar_klt_threshold_bound` comparing `1/(60c) < 1/(24c)`. |

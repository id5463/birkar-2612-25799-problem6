# Phase 4 Synthesis: `sylvesterCubic` × `FunctionFieldHeight` × `PrincipalPartsAndForms` × `Core.DivisorRule`

**Date:** 2026-12-21  
**Local toolchain:** Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`  
**New files created (no shared/existing files modified):**
- `BirkarProblem6/UsageB/BirkarProblem6Synthesis.lean` (**472 lines**, 12 exported theorems)
- `docs/BirkarProblem6Synthesis.md` (this file)

**Imports used (all prebuilt `.olean` modules in `.lake/build/lib/lean/BirkarProblem6/`):**
`Mathlib`, `BirkarProblem6.Core.NumericalData`, `BirkarProblem6.Core.DivisorRule`, `BirkarProblem6.Rules.FunctionFieldHeight`, `BirkarProblem6.Rules.PrincipalPartsAndForms`, `BirkarProblem6.StringTheory.Weierstrass7Brane`, `BirkarProblem6.UsageB.AdelicBoundsAndThresholds`.

> **Provenance & scope note:** External repositories (`openai/math`, `facebookresearch/atlas-lean`, `AxiomMath/MMP`) are **not** Lake dependencies of this repo. All results in `BirkarProblem6Synthesis.lean` derive strictly from prebuilt local `BirkarProblem6` modules and `Mathlib` `v4.34.1`. The CY3 threshold constant `1/564` referenced in docstrings comes from `WeierstrassFermatAllDim.explicit_cy3_P2_tangent_m7` and is passed explicitly as a rational parameter `M` rather than importing that unbuilt module.

## 1. Unconditional Usage B Comparison for Weierstrass Elliptic Surfaces over `ℙ¹_k`

For any field `k`, any `H : ℕ`, and any `f, g : k[X]` with `deg f ≤ 4H`, `deg g ≤ 6H`, and `Δ := weierstrassDiscriminant f g = 4 f³ + 27 g² ≠ 0`:

1. **Sharp discriminant degree bound (`weierstrassDiscriminant_natDegree_le`):** `deg(Δ) ≤ 12 H`.
2. **Unconditional closed-point simultaneous comparison (`weierstrass_sharp_closed_point_comparison`):**
   Over any finite set `S : Finset k[X]` of pairwise non-associated irreducible polynomials:
   - `∑ p ∈ S, ord_p(Δ) · deg(p) ≤ 12 H` (via `FunctionFieldHeight.sum_irreducible_ord_deg_le`);
   - `∑ p ∈ S, diagLoss 1 (fun _ : Fin 1 => ord_p(Δ) · deg(p)) λ ≤ λ · (12 H)` for all `λ > 0`;
   - weighted singular-fiber count `∑ p ∈ S, 1 ≤ ord_p(Δ), deg(p) ≤ 12 H` (`≤ 12` for rational elliptic surface `H = 1`, `≤ 24` for elliptic K3 `H = 2`, `≤ 12(n+1)` over a line in `ℙ^n`), with `1 ≤ (emultiplicity p Δ).toNat ↔ p ∣ Δ` for every `p ∈ S` (filtering on `1 ≤ (emultiplicity p Δ).toNat` avoids needing a `DecidablePred (· ∣ Δ)` instance);
   - codimension-1 klt threshold directly from `AdelicBoundsAndThresholds.birkar_klt_threshold_bound`: for `multB p ≤ β < 1`, `b ≥ 0`, `0 ≤ t < (1 - β) / (b β + 12 H)`, every `p ∈ S` satisfies `multB p + t · (ord_p(Δ) · deg(p) + b · multB p) < 1`.
3. **`5 × 5` Sylvester matrix comparison & exact gap (`sylvesterCubic_entry_natDegree_le`, `weierstrass_sylvester_snf_comparison`):**
   - Every entry of `sylvesterCubic f g` lies in `{0, 1, 3, f, g}`, hence has `natDegree ≤ 6 H` (proved cleanly without `dsimp` to avoid a Lean `v4.34.1` `dsimp` panic on `5 × 5` `Matrix` literals).
   - Chaining `det_sylvesterCubic` + `maxMinorIdeal_sylvesterCubic` + `functionField_closed_point_comparison` (`q = 5`, `d₀ = ![1, 1, 1, 1, Δ]`) yields `Fitt_0(coker sylvesterCubic f g) = ⟨Δ⟩` and simultaneous comparison with height `6 H` (total multiplicity bound `5 · 6 H = 30 H`).
   - Also applies `functionField_snf_closed_point_comparison` to extract intrinsic SNF factors `d : Fin 5 → k[X]` with `maxMinorIdeal = ⟨∏ d_j⟩` and weighted bad-locus sum `≤ 30 H`.
   - **Exact gap:** the direct discriminant bound `12 H` strictly beats the generic `5 × 5` Sylvester bound `30 H` by a factor of `5 / 2` for every `H ≥ 1`.
4. **Exact `ℙ¹` Euler-characteristic balance including `∞` (`weierstrass_P1_euler_balance`, `explicit_k3_2IIstar_4I1_euler_exact`):**
   - Setting `ord_∞(Δ) := 12 H - deg Δ`, we have `deg Δ + ord_∞(Δ) = 12 H` and `∑_{p ∈ S} ord_p(Δ) deg(p) + ord_∞(Δ) ≤ 12 H`.
   - Concrete sharpness witness over `ℚ[X]` (`H = 2`, `2 II^* + 4 I_1` K3): `f = -3 X⁴`, `g = X⁵(X² + 2)` yields
     `Δ = 27 X¹⁰ (X⁴ + 4) = 27 X¹⁰ (X² - 2X + 2)(X² + 2X + 2)` (Sophie Germain factorization),
     `deg Δ = 14`, `ord_0(Δ) = 10` (`II^*`), `ord_∞(Δ) = 24 - 14 = 10` (`II^*`), and `10 + 4 + 10 = 24 = 12 · 2`.

## 2. Combining `D_c = σ + c π^* Δ` with `m`-Jet Rules & `Core.lc_sum_rule_interval`

- **Pascal identity (`jet_r_add_c_eq_r_succ`):** `r d m + c d m = r (d + 1) m` (`C(d+m, d) + C(d+m, d+1) = C(d+1+m, d+1)`), proved with zero axioms.
- **`jetTargetData` on elliptic CY `(n+1)`-folds (`ellipticPnPolData`, `ellipticPn_jetTargetData_sigma_eval`):**
  For `Ξ = ellipticPnPolData n c hc` (`d = n + 1`, `v₀ = weierstrassVolCoeff (n+1) c · (n+1)^n`, `σ(s) = v₀(1+s)^{n+1}`), applying `Rules.jetTargetData Ξ m` yields:
  `(jetTargetData Ξ m).σ(t) = v₀ · (1 + r (n + 2) m · t)^{n + 1}` whenever `1 + c (n + 1) m · t ≠ 0`.
- **CY jet reconstruction (`cy_jet_reconstruct_Dc`):** On `K_X = 0`, `R_m(D_c) = r d m • D_c`, and `Rules.jet_reconstruct_polarisation` uniquely recovers `D_c` in the torsion-free group `ℚ × ℚ`.
- **Explicit `c = 1/6` jet table (`cy_jetTargetData_table`):**

| Manifold | `d` | `m` | `r_{d,m}` | `c_{d,m}` | `r_{d+1,m} = r + c` | `v₀ = D_{1/6}^d` | `(jetTargetData).σ(t)` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| K3 / `ℙ¹` | 2 | 1 | 3 | 1 | 4 | 6 | `6 (1 + 4 t)²` |
| CY3 / `ℙ²` | 3 | 1 | 4 | 1 | 5 | 63 | `63 (1 + 5 t)³` |
| CY3 / `ℙ²` | 3 | 2 | 10 | 5 | 15 | 63 | `63 (1 + 15 t)³` |
| CY4 / `ℙ³` | 4 | 1 | 5 | 1 | 6 | 960 | `960 (1 + 6 t)⁴` |

- **Harmonic lc threshold interval (`harmonic_lc_sum_rule_inv`, `weierstrass_plus_jet_harmonic_threshold`):**
  For any convex `isLC` predicate, combining `D₁` with lc threshold `1 / M` (e.g., `M = 60` on K3 or `M = 564` on CY3, or scaled `10` / `94` for `(1/6) π^* Δ`) and `D₂ = R_m` with threshold `1 / (r_{d,m} · h)` from `jet_rule_uniform_klt_threshold` yields:
  - codimension-1 klt `< 1` for `R_m` on `[0, 1 / (r_{d,m} · h))`, and
  - `isLC (B + t • (D₁ + D₂))` on the entire harmonic interval `[0, 1 / (M + r_{d,m} · h)]` (via `Core.lc_sum_rule_interval`).

## 3. Verification & Exported Theorems (12)

- **Check command:** `lake env lean BirkarProblem6/UsageB/BirkarProblem6Synthesis.lean 2>&1` → **exit code `0`**, **0 errors, 0 warnings, 0 panics**, **472 lines**.
- **Axiom check:** `#print axioms` via `lake env lean --stdin` → **exit code `0`**; `jet_r_add_c_eq_r_succ` depends on **no axioms**, and all other **11 theorems** depend strictly on `[propext, Classical.choice, Quot.sound]`. Zero `sorry`, zero `admit`, zero custom `axiom`, zero proxy predicates.

| § | Theorem | Axioms | Summary |
| --- | --- | --- | --- |
| 1 | `weierstrassDiscriminant_natDegree_le` | `propext, Classical.choice, Quot.sound` | `deg f ≤ 4H, deg g ≤ 6H → deg(Δ) ≤ 12H`. |
| 1 | `sylvesterCubic_entry_natDegree_le` | `propext, Classical.choice, Quot.sound` | Every entry of `sylvesterCubic f g` has `natDegree ≤ 6H`. |
| 1 | `weierstrass_sharp_closed_point_comparison` | `propext, Classical.choice, Quot.sound` | Sharp `12H` closed-point comparison, `ord_p ≥ 1 ↔ p ∣ Δ`, weighted singular-fiber count, & `birkar_klt_threshold_bound`. |
| 1 | `weierstrass_sylvester_snf_comparison` | `propext, Classical.choice, Quot.sound` | Direct `5 × 5` Sylvester & intrinsic SNF comparison (`30H`) vs sharp `12H` (`12H ≤ 30H`, strict for `H ≥ 1`). |
| 1 | `weierstrass_P1_euler_balance` | `propext, Classical.choice, Quot.sound` | `ℙ¹` balance with `ord_∞(Δ) = 12H - deg Δ`. |
| 1 | `explicit_k3_2IIstar_4I1_euler_exact` | `propext, Classical.choice, Quot.sound` | `ℚ[X]` sharpness witness `2 II^* + 4 I_1` K3 (`10 + 4 + 10 = 24 = 12 · 2`) + Sophie Germain factorization. |
| 2 | `jet_r_add_c_eq_r_succ` | *(none)* | Pascal identity `r d m + c d m = r (d + 1) m`. |
| 2 | `ellipticPn_jetTargetData_sigma_eval` | `propext, Classical.choice, Quot.sound` | `(jetTargetData Ξ_pol m).σ(t) = v₀ · (1 + r(n+2, m) · t)^{n+1}`. |
| 2 | `cy_jet_reconstruct_Dc` | `propext, Classical.choice, Quot.sound` | Unique recovery of `D_c` from `r d m • D_c` on CY `d`-folds (`K_X = 0`). |
| 2 | `cy_jetTargetData_table` | `propext, Classical.choice, Quot.sound` | Explicit `c = 1/6` table for K3 `(3,1,4,6)`, CY3 `(4,1,5,63)` / `(10,5,15)`, CY4 `(5,1,6,960)`. |
| 2 | `harmonic_lc_sum_rule_inv` | `propext, Classical.choice, Quot.sound` | `Core.lc_sum_rule_interval` in reciprocal form `0 ≤ t ≤ 1 / (M + N)`. |
| 2 | `weierstrass_plus_jet_harmonic_threshold` | `propext, Classical.choice, Quot.sound` | Chains `jet_rule_uniform_klt_threshold` and `harmonic_lc_sum_rule_inv` into `[0, 1 / (M + r_{d,m} · h)]`. |

## 4. Cumulative Status Across Our Four Owned Modules

| Module | Lines | Theorems | `lake env lean` | Warnings / Errors | Axioms |
| --- | ---: | ---: | --- | --- | --- |
| `BirkarProblem6/UsageB/OpenAISync2026.lean` | 613 | 20 | `EXIT=0` | 0 / 0 | `⊆ {propext, Classical.choice, Quot.sound}` |
| `BirkarProblem6/UsageB/OpenAISyncPhase2.lean` | 767 | 24 | `EXIT=0` | 0 / 0 | `⊆ {propext, Classical.choice, Quot.sound}` |
| `BirkarProblem6/UsageB/EllipticPnBirkarCore.lean` | 490 | 17 | `EXIT=0` | 0 / 0 (1 `ring_nf` info) | `⊆ {propext, Classical.choice, Quot.sound}` |
| `BirkarProblem6/UsageB/BirkarProblem6Synthesis.lean` | 472 | 12 | `EXIT=0` | 0 / 0 | `⊆ {propext, Classical.choice, Quot.sound}` |
| **Total** | **2,342** | **73** | **All `0`** | **0 / 0** | **All standard (0 `sorry`/custom)** |

# Phase 3: Connecting `ℙ^n_ℂ` Elliptic CY `(n+1)`-Folds to Birkar's `Core/NumericalData` and `Core/DivisorRule`

**Date:** 2026-12-21  
**Local toolchain:** Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`  
**New files created (no existing files modified):**
- `BirkarProblem6/UsageB/EllipticPnBirkarCore.lean` (**490 lines**, 17 exported theorems)
- `docs/EllipticPnBirkarCore.md` (this file)

**Imports used (all prebuilt in `.lake/`):**
`Mathlib`, `BirkarProblem6.Core.NumericalData`, `BirkarProblem6.Core.DivisorRule`, `BirkarProblem6.StringTheory.Weierstrass7Brane`.

## 1. Exact Birkar §3.2 Volume Polynomials (`targetVolumePoly`, `targetGamma`, `v₀`, `c' = 1 / v₀`)

For a minimal Weierstrass elliptic CY `(n+1)`-fold `X → ℙ^n_ℂ` (`d = n + 1`, `K_X = 0`, `A = D_c = σ + c π^* Δ ~ σ + 12c(n+1) π^* H`, `c > 1/12`):
- **7-brane direction (`D = π^* Δ`, `(π^* Δ)^{n+1} = 0`):**
  `σ_Δ(t) = (D_c + t π^* Δ)^{n+1} = D_{c+t}^{n+1} = ((12(c+t))^{n+1} - (12(c+t)-1)^{n+1})(n+1)^n`.
  The `(12t)^{n+1}` leading terms cancel identically, so `natDegree σ_Δ ≤ n < n + 1 = d`.
- **Polarization direction (`D = D_c`):**
  `σ_pol(t) = (D_c + t D_c)^{n+1} = v₀ (1 + t)^{n+1} = targetVolumePoly (n + 1) 1 1 (C v₀)`, where `v₀ = D_c^{n+1}`.
- **Exact `Core.targetVolumePoly` functoriality:**
  `targetVolumePoly (n + 1) a 0 σ_Δ` evaluates at `t` to `D_{c + a t}^{n+1}`; `targetVolumePoly (n + 1) a b σ_Δ` evaluates to `(1 + b t)^{n+1} D_{c + a t / (1 + b t)}^{n+1}`; composition satisfies `(a₁, b₁)` then `(a₂, b₂)` `↦ (a₁ a₂, b₁ a₂ + b₂)` as exact polynomial equality in `ℚ[X]`.

| `n` | Manifold (`d`) | `c` | `v₀ = D_c^d` | `c' = 1 / v₀` | `σ_Δ(t) = (D_c + t π^* Δ)^d` | `σ_pol(t) = (D_c + t D_c)^d` | `PhiSet` refinement (`c = 1/6`) |
| ---: | --- | --- | ---: | --- | --- | --- | --- |
| 1 | K3 / `ℙ¹` (`2`) | `1/6` | `6` | `1/6` | `48 t + 6` | `6(1 + t)²` | `lcm(6, 10) = 30` (`Φ_{1/6}, Φ_{1/10} ⊆ Φ_{1/30}`) |
| 2 | CY3 / `ℙ²` (`3`) | `1/6` | `63` | `1/63` | `3888 t² + 972 t + 63` | `63(1 + t)³` | `lcm(6, 63) = 126`, `lcm(6, 94) = 282` |
| 3 | CY4 / `ℙ³` (`4`) | `1/6` | `960` | `1/960` | `442368 t³ + 165888 t² + 21504 t + 960` | `960(1 + t)⁴` | `lcm(6, 960) = 960` (`Φ_{1/6} ⊆ Φ_{1/960}`) |

Notice that for small `t > 0`, `σ_Δ(t) > σ_pol(t)`:
- K3 (`c = 1/6`): `σ_Δ(t) - σ_pol(t) = 6 t (6 - t)` (at `t = 1/10`: `54/5 > 363/50`).
- CY3 (`c = 1/6`): `σ_Δ(t) - σ_pol(t) = 9 t (87 + 411 t - 7 t²)` (strictly positive at `t = 1/94`).

## 2. Birkar §3.3 / §4.4 `reconstruction_criterion`, `boundary_adjusted_class`, and Basis Recovery

Working in `N¹(X)_ℚ = ℚ σ ⊕ ℚ π^* H ≅ ℚ × ℚ` (`sigmaClass = (1, 0)`, `hyperplaneClass = (0, 1)`, `deltaClass n = (0, 12(n+1))`, `dcClass n c = (1, 12c(n+1))`):
- `ellipticPn_boundary_adjusted_class`: directly instantiates `Core.boundary_adjusted_class` with `K_X = 0`, `B = σ`, `D_Φ = a • D_c`, `D = D_Φ + b • σ`.
- `ellipticPn_dcClass_injective`: `dcClass n c = dcClass n c' ↔ c = c'`, and equivalently `D_c · σ(ℓ) = D_{c'} · σ(ℓ) ↔ c = c'`.
- `ellipticPn_reconstruction_reflects`: directly instantiates `Core.reconstruction_criterion` (Birkar Proposition 3.8) to prove any equivariant map carrying `c ↦ D_c` reflects equality of the polarization parameter `c`.
- `ellipticPn_two_divisor_recovery` & `ellipticPn_two_divisor_span`: for any `c₁ ≠ c₂`, `{D_{c₁}, D_{c₂}}` has determinant `12(n + 1)(c₂ - c₁) ≠ 0` and recovers `π^* Δ`, `σ`, `π^* H`, and any `u σ + v π^* H` by an explicit closed-form `2 × 2` inverse.

## 3. Birkar §3.3 `slc_threshold_scale_equiv` (K3 vs CY3)

- `ellipticPn_slc_threshold_scale_equiv`: directly instantiates `Core.slc_threshold_scale_equiv` on `ℚ × ℚ`:
  - General: `isSLC (σ + t₁ π^* Δ) ↔ isSLC (σ + (t₁ / c) (c π^* Δ))`.
  - K3 (`n = 1, c = 1/6, t₁ = 1/60`): `isSLC (σ + (1/60) π^* Δ) ↔ isSLC (σ + (1/10) ((1/6) π^* Δ))` (sharp bound `1/60` from `BlowupLogDiscrepancy.lean`).
  - CY3 (`n = 2, c = 1/6, t₁ = 1/564`): `isSLC (σ + (1/564) π^* Δ) ↔ isSLC (σ + (1/94) ((1/6) π^* Δ))` (using the tangent `m = 7` upper bound `1/564` from `WeierstrassFermatAllDim.explicit_cy3_P2_tangent_m7`, passed as an explicit rational constant without importing that unbuilt file).
- `k3_vs_cy3_scaled_thresholds`: proves `1/(564c) < 1/(60c)` for all `c > 1/12` (exact tightening ratio `564 / 60 = 47 / 5`), and `1/94 < 1/10` at `c = 1/6`.

## 4. Verification & Exported Theorems (17)

- **Check command:** `lake env lean BirkarProblem6/UsageB/EllipticPnBirkarCore.lean 2>&1` → **exit code `0`**, zero errors, zero warnings, **490 lines**. (One non-warning `Try this: ring_nf` info message is emitted by `ring`.)
- **Axiom check:** `#print axioms` via `lake env lean --stdin` → **exit code `0`**; all **17 exported theorems** depend strictly on `[propext, Classical.choice, Quot.sound]`. Zero `sorry`, zero `admit`, zero custom `axiom`, zero proxy predicates.

| § | Theorem | Summary |
| --- | --- | --- |
| 1 | `eval_ellipticPnVolPolyDelta` | `σ_Δ(t) = weierstrassVolCoeff (n+1) (c+t) * (n+1)^n`. |
| 1 | `eval_ellipticPnVolPolyPol` | `σ_pol(t) = (1+t)^{n+1} * D_c^{n+1}`. |
| 1 | `natDegree_ellipticPnVolPolyDelta_le` | `natDegree σ_Δ ≤ n < n + 1` (cancellation of `(12t)^{n+1}`). |
| 1 | `natDegree_ellipticPnVolPolyPol_le` | `natDegree σ_pol ≤ n + 1`. |
| 1 | `ellipticPn_targetVolumePoly_identities` | Exact `Core.targetVolumePoly` transform, equality `σ_pol = targetVolumePoly (n+1) 1 1 (C v₀)`, and composition identities. |
| 1 | `ellipticPnNumericalDataDelta_transform_spec` | Exact `Core.NumericalData.transform` & `targetGamma` specification for `D = π^* Δ`. |
| 1 | `ellipticPn_c16_volume_poly_specializations` | Explicit `σ_Δ`, `σ_pol`, and `v₀` for K3 (`6`), CY3 (`63`), CY4 (`960`) at `c = 1/6`. |
| 2 | `dcClass_eq_sigma_add_delta` | `dcClass n c = sigmaClass + c • deltaClass n`. |
| 2 | `ellipticPn_boundary_adjusted_class` | Direct instantiation of `Core.boundary_adjusted_class` (`K = 0, B = σ`). |
| 2 | `ellipticPn_dcClass_injective` | `dcClass n c = dcClass n c' ↔ c = c'` and via `D_c · σ(ℓ)`. |
| 2 | `ellipticPn_reconstruction_reflects` | Direct instantiation of `Core.reconstruction_criterion` (Birkar Prop. 3.8). |
| 2 | `ellipticPn_two_divisor_recovery` | Nonzero `2 × 2` det `12(n+1)(c₂-c₁)` & explicit recovery of `π^* Δ`, `σ`, `π^* H`. |
| 2 | `ellipticPn_two_divisor_span` | Explicit basis coordinates recovering any `u σ + v π^* H` from `{D_{c₁}, D_{c₂}}`. |
| 3 | `ellipticPn_slc_threshold_scale_equiv` | Direct instantiation of `Core.slc_threshold_scale_equiv` (general, K3 `1/60 ↔ 1/10`, CY3 `1/564 ↔ 1/94`). |
| 3 | `k3_vs_cy3_scaled_thresholds` | `1/(564c) < 1/(60c)` (ratio `47/5`), `1/94 < 1/10` at `c = 1/6`. |
| 3 | `c16_vol_delta_vs_pol` | Exact `σ_Δ(t) - σ_pol(t)` for K3 (`6t(6-t)`) and CY3 (`9t(87 + 411t - 7t²)`); `σ_pol < σ_Δ` at `1/10`, `1/94`. |
| 3 | `ellipticPn_c16_phiSet_refinements` | `PhiSet` refinements via `Core.phiSet_subset_inv_lcm_left/right` (`30`, `126`, `282`, `960`). |

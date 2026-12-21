# Weighted Valuation, Explicit Blow-up Charts, and Analytic Threshold Bounds for CY3 Models

Formalization module: [`BirkarProblem6/StringTheory/Cy3WeightedBlowupLct.lean`](../BirkarProblem6/StringTheory/Cy3WeightedBlowupLct.lean) (`1878` lines per `wc -l`, `102,130` bytes; imports `Mathlib`, `BirkarProblem6.StringTheory.WeierstrassHigherDim`, `BirkarProblem6.StringTheory.Cy3LctSharp`, and `BirkarProblem6.Vendor.AffineLogThresholds`).

Verification:
- `lake env lean BirkarProblem6/StringTheory/Cy3WeightedBlowupLct.lean 2>&1` exited with code **`0`** and zero output (0 errors, 0 warnings).
- Forbidden-token scan found zero occurrences of `sorry`, `admit`, `axiom`, `implemented_by`, `extern`, `unsafe`, `partial` (outside prose doc comments mentioning "partial derivative(s)"), `native_decide`, or `decide!`.
- `#print axioms` check via `lake env lean --stdin` verified all **105** exported declarations (`17` `def`s and `88` `theorem`s) depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`.
- No `lake build` was run, `.lake/build` was not modified, and no shared repository files were edited.

---

## 1. Lookup & Reuse Record

- **Mathlib APIs reused:** `MvPowerSeries.weightedOrder` (via `MvPolynomial.toMvPowerSeries`), `MvPolynomial.weightedHomogeneousComponent` and `MvPolynomial.IsWeightedHomogeneous`, `AddValuation.of`, `Finsupp.weight`, `UniqueFactorizationMonoid`, `MvPolynomial.finSuccEquiv`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `Measure.map_addHaar_smul`, and `Measure.pi_eq`.
- **From [`BirkarProblem6/StringTheory/WeierstrassHigherDim.lean`](../BirkarProblem6/StringTheory/WeierstrassHigherDim.lean):** `baseLift`, `weierstrassTotalEq`, `weierstrassDiscriminant`, `weierstrass_additive_singular_iff_dg_zero`, and `cy3_IIstar_IIstar_I2_beats_K3_bound`.
- **From [`BirkarProblem6/StringTheory/Cy3LctSharp.lean`](../BirkarProblem6/StringTheory/Cy3LctSharp.lean):** `wOrder`, `wDisc`, `cy3_IIstar_IIstar_I2_eq_three_line`, `cy3_IIstar_IIstar_I2_ratio_ge`, `weight_bound_13_11_via_pair`, `cy3_s13_t11_beats_132`, `three_line_family_le`, and `weight_bound_of_le`.
- **From [`BirkarProblem6/Vendor/AffineLogThresholds.lean`](../BirkarProblem6/Vendor/AffineLogThresholds.lean):** `density`, `IntegrableNear`, and `localThreshold`.

---

## 2. Module Contents & Exported Declarations

All declarations live in namespace `BirkarProblem6.StringTheory`.

### Section 1: Weighted Vanishing Order, `AddValuation`, and Initial Form

Defines `weightedOrd w p : ℕ∞ := MvPowerSeries.weightedOrder w p.toMvPowerSeries`, `initialForm w p := MvPolynomial.weightedHomogeneousComponent w (weightedOrd w p).toNat p`, and `weightedAddValuation w : AddValuation (MvPolynomial σ R) ℕ∞`.

Key theorems:
- Basic API: `weightedOrd_zero`, `weightedOrd_eq_top_iff`, `weightedOrd_le_of_coeff_ne_zero`, `weightedOrd_le_of_mem_support`, `coeff_eq_zero_of_lt_weightedOrd`, `le_weightedOrd_iff`, `weightedOrd_eq_finset_inf`, `weightedOrd_eq_nat_iff`, `weightedOrd_monomial`, `weightedOrd_monomial_of_ne_zero`, `weightedOrd_C`, `weightedOrd_C_of_ne_zero`, `weightedOrd_one`, `weightedOrd_X`, `weightedOrd_add_ge`, `weightedOrd_add_eq_of_ne`, `weightedOrd_neg`, `weightedOrd_sub_ge`, `weightedOrd_mul_ge`, `weightedOrd_pow_ge`, `weightedOrd_eq_of_isWeightedHomogeneous`.
- Initial forms: `initialForm_zero`, `initialForm_isWeightedHomogeneous`, `initialForm_eq_sum_support_filter`, `coeff_initialForm`, `initialForm_ne_zero`, `initialForm_eq_self_of_isWeightedHomogeneous`, `weightedHomogeneousComponent_mul_of_le_weightedOrd_mvPoly`, `initialForm_mul`.
- Strict multiplicativity over any `[CommRing R] [IsDomain R]` (for **all** `w : σ → ℕ`, including weights with zero entries): `weightedOrd_mul_eq`, `weightedOrd_pow_eq`, `weightedOrd_prod_eq`, `weightedAddValuation_apply`.
- Disjoint-support & Weierstrass evaluation: `weightedOrd_add_of_disjoint_support`, `weightedOrd_sum_monomial_of_injOn`, `weightedOrd_baseLift`, `weightedOrd_weierstrass_eq_min`, `weightedOrd_disc_of_f_zero`.

### Section 2: Exact Polynomial Bridge for `II* + II* + I_2` (`g = s⁵ t⁵ (s + t)`)

Definitions: `gIIstarI2Base`, `gIIstarI2`, `PIIstarI2`, `ΔIIstarI2` (over `ℚ`).

Theorems:
- Identification with `WeierstrassHigherDim`: `baseLift_gIIstarI2Base`, `PIIstarI2_eq_weierstrassTotalEq`, `ΔIIstarI2_eq_weierstrassDiscriminant`.
- Exact weighted orders for all `a b c d : ℕ`: `weightedOrd_X2_add_X3`, `weightedOrd_gIIstarI2Base`, `weightedOrd_gIIstarI2`, `weightedOrd_ΔIIstarI2`, `weightedOrd_PIIstarI2`, `wDisc_eq_sum_sub_weightedOrd_PIIstarI2`.
- Bound & sharpness:
  - `cy3_IIstar_IIstar_I2_weightedOrd_ratio_ge`: for all `a b c d : ℕ` with `0 < (weightedOrd ![a, b, c, d] gIIstarI2).toNat` and `1 ≤ (∑ i, w i) - (weightedOrd w PIIstarI2).toNat`, the ratio `((∑ i, w i) - ord_w(PIIstarI2)) / ord_w(ΔIIstarI2)` is `≥ 1/132`.
  - `cy3_IIstar_IIstar_I2_weightedOrd_sharp`: at `w = ![22, 33, 6, 6]`, `ord g = 66`, `ord P = 66`, `ord Δ = 132`, `(∑ w) - ord P = 1`, ratio `= 1/132`, `initialForm w PIIstarI2 = PIIstarI2`, and `initialForm w ΔIIstarI2 = ΔIIstarI2`.

### Section 3: Exact Polynomial Bridge & Isolated Singularity for `g_{13,11} = s¹³ + t¹¹`

Definitions: `g13_11Base`, `g13_11`, `P13_11`, `Δ13_11` (over `ℚ`).

Theorems:
- Identification with `WeierstrassHigherDim`: `baseLift_g13_11Base`, `P13_11_eq_weierstrassTotalEq`, `Δ13_11_eq_weierstrassDiscriminant`.
- Exact weighted orders for all `a b c d : ℕ`: `weightedOrd_g13_11Base`, `weightedOrd_g13_11`, `weightedOrd_Δ13_11`, `weightedOrd_P13_11`.
- Bound & sharpness:
  - `cy3_s13_t11_weightedOrd_ratio_ge`: for all `a b c d : ℕ` with `0 < (weightedOrd ![a, b, c, d] g13_11).toNat` and `1 ≤ (∑ i, w i) - (weightedOrd w P13_11).toNat`, the ratio is `≥ 1/1716`.
  - `cy3_s13_t11_weightedOrd_sharp`: at `w = ![286, 429, 66, 78]`, `ord g = 858`, `ord P = 858`, `ord Δ = 1716`, `(∑ w) - ord P = 1`, ratio `= 1/1716`, `initialForm w P13_11 = P13_11`, and `initialForm w Δ13_11 = Δ13_11`.
- Squarefreeness & isolated singularity:
  - `g13_11Base_pderiv`: `∂₀ g13_11Base = 13 s¹²` and `∂₁ g13_11Base = 11 t¹⁰`.
  - `g13_11Base_squarefree`: `Squarefree g13_11Base` in `ℚ[s, t]`.
  - `g13_11Base_not_dvd_sixth`: no non-unit `p : MvPolynomial (Fin 2) ℚ` satisfies `p ^ 6 ∣ g13_11Base` (no `(4, 6)`-divisor in `𝔸²_ℚ`).
  - `not_X_pow_six_dvd_g13_11`: `¬ (X i ^ 6 ∣ g13_11)` for all `i : Fin 4`.
  - `P13_11_singular_iff_origin`: over `ℚ`, the unique Jacobian-singular point of `P13_11 = 0` in `𝔸⁴_ℚ` is `(0, 0, 0, 0)`.

### Section 4: General Three-Line Family `g = s^{e₁} t^{e₂} (s + t)^{e₃}`

Definitions: `gThreeLineBase`, `gThreeLine`, `PThreeLine`, `ΔThreeLine`.

Theorems:
- `baseLift_gThreeLineBase`, `gIIstarI2_eq_gThreeLine` (identifies `gIIstarI2 = gThreeLine 5 5 1`).
- `weightedOrd_gThreeLineBase`, `weightedOrd_gThreeLine`, `weightedOrd_ΔThreeLine`, `weightedOrd_PThreeLine`.
- `three_line_family_weightedOrd_le`: for `e₁ ≤ 5`, `e₂ ≤ 5`, `e₁ + e₂ + e₃ ≤ 11`, bounds `ord_w(gThreeLine)` by `6c + 5d` and `5c + 6d`.
- `three_line_family_weightedOrd_ratio_ge`: yields `1/132 ≤ ((∑ w) - ord_w(PThreeLine)) / ord_w(ΔThreeLine)` for every canonical weight with positive `gThreeLine` order.

### Section 5: Explicit 4D Weighted Blow-up Coordinate Charts

Definition: `weightedChartAlgHom w k` on `MvPolynomial (Fin 4) R`, sending `X k ↦ X k ^ (w k)` and `X i ↦ X k ^ (w i) * X i` for `i ≠ k`.

Theorems:
- `weightedChartJacobianDet`: exact Jacobian determinant `C (w k : R) * X k ^ ((∑ i, w i) - 1)` whenever `1 ≤ w k`.
- `weightedChartAlgHom_monomial`: action on a single monomial.
- `weightedChartAlgHom_factor_initialForm`: if `weightedOrd w p = d`, then `weightedChartAlgHom w k p = X k ^ d * p_st` with `p_st|_{X k = 0} = (initialForm w p)|_{X k = 1}`.
- `PIIstarI2_charts_at_22_33_6_6`: explicit `t`, `s`, `x`, `y`-chart pullbacks of `PIIstarI2`, `ΔIIstarI2`, and Jacobian determinants at `![22, 33, 6, 6]`, plus `((∑ w) - 1) - 66 + 1 - 132 t = 1 - 132 t`.
- `P13_11_charts_at_286_429_66_78`: explicit `t`, `s`, `x`, `y`-chart pullbacks of `P13_11`, `Δ13_11`, and Jacobian determinants at `![286, 429, 66, 78]`, plus `((∑ w) - 1) - 858 + 1 - 1716 t = 1 - 1716 t`.

### Section 6: Analytic Bridge to `Vendor.AffineLogThresholds`

Definition: `weightedScaleℂ w t z := fun i => t ^ w i * z i`.

Theorems:
- Scaling & upper bounds: `eval_weightedScaleℂ_monomial`, `eval_weightedScaleℂ_of_isWeightedHomogeneous`, `density_weightedScaleℂ_of_isWeightedHomogeneous`, `norm_eval_weightedScaleℂ_le`, `weightedOrd_map_rat_complex`.
- Nullity: `volume_zeroSet_mvPoly_eq_zero` proves the zero set in `ℂⁿ` of any nonzero `MvPolynomial (Fin n) ℂ` has Lebesgue measure zero (by induction on `n` and Fubini).
- Integrability bounds:
  - `weighted_pair_integrableNear_bound`: for `n > 0`, strictly positive `w : Fin n → ℕ`, nonzero `P, Δ ∈ ℂ[z₀, …, z_{n-1}]`, and `t ≥ 0`, if `‖eval z P‖⁻² · ‖eval z Δ‖⁻²ᵗ` is Lebesgue integrable on some neighborhood of `0 ∈ ℂⁿ`, then `(weightedOrd w P).toNat + t * (weightedOrd w Δ).toNat < ∑ w_i`.
  - `localThreshold_le_sum_div_weightedOrd`: specializing `P = 1` gives `localThreshold f 0 ≤ ENNReal.ofReal ((∑ w_i) / (weightedOrd w f).toNat)` whenever `f ≠ 0` and `0 < (weightedOrd w f).toNat`.
- Concrete corollaries:
  - `cy3_IIstar_IIstar_I2_analytic_pair_bound` (`t < 1/132`).
  - `cy3_s13_t11_analytic_pair_bound` (`t < 1/1716`).
  - `localThreshold_ΔIIstarI2_le_67_div_132` (`localThreshold (map ΔIIstarI2) 0 ≤ ENNReal.ofReal (67 / 132)` on `𝔸⁴_ℂ`).
  - `localThreshold_ΔIIstarI2Base_le_1_div_11` (`localThreshold (map (27 * gIIstarI2Base ^ 2)) 0 ≤ ENNReal.ofReal (1 / 11)` on `𝔸²_ℂ`).

---

## 3. Links to `Cy3LctSharp.lean` and `Vendor/AffineLogThresholds.lean`

| Module | Reused symbol | Bridge theorem in `Cy3WeightedBlowupLct.lean` |
|---|---|---|
| `Cy3LctSharp.lean` | `wOrder`, `cy3_IIstar_IIstar_I2_eq_three_line` | `weightedOrd_gIIstarI2Base`, `weightedOrd_gIIstarI2`, `weightedOrd_ΔIIstarI2` |
| `Cy3LctSharp.lean` | `wDisc`, `cy3_IIstar_IIstar_I2_ratio_ge` | `wDisc_eq_sum_sub_weightedOrd_PIIstarI2`, `cy3_IIstar_IIstar_I2_weightedOrd_ratio_ge` |
| `Cy3LctSharp.lean` | `weight_bound_13_11_via_pair`, `cy3_s13_t11_beats_132` | `cy3_s13_t11_weightedOrd_ratio_ge`, `cy3_s13_t11_weightedOrd_sharp` |
| `Cy3LctSharp.lean` | `three_line_family_le`, `weight_bound_of_le` | `three_line_family_weightedOrd_le`, `three_line_family_weightedOrd_ratio_ge` |
| `Vendor/AffineLogThresholds.lean` | `density` | `density_weightedScaleℂ_of_isWeightedHomogeneous` |
| `Vendor/AffineLogThresholds.lean` | `localThreshold` | `localThreshold_le_sum_div_weightedOrd`, `localThreshold_ΔIIstarI2_le_67_div_132`, `localThreshold_ΔIIstarI2Base_le_1_div_11` |

This lifts the pure `ℕ`-arithmetic bounds of `Cy3LctSharp.lean` (previously stated directly on `wOrder`, `wDisc`, and integer inequalities) to genuine `MvPolynomial` valuations (`weightedOrd` / `AddValuation`), explicit coordinate-chart pullbacks, and `Vendor.AffineLogThresholds` analytic densities/thresholds.

---

## 4. Honest Scope Boundaries

- **Weighted monomial valuations vs. all divisorial valuations:** The `1/132` and `1/1716` lower bounds (`cy3_IIstar_IIstar_I2_weightedOrd_ratio_ge`, `three_line_family_weightedOrd_ratio_ge`, `cy3_s13_t11_weightedOrd_ratio_ge`) range over **all** weight vectors `w = ![a, b, c, d] : Fin 4 → ℕ` in the fixed coordinates `(x, y, s, t)`. They do **not** range over non-monomial valuations, valuations centered after analytic/étale coordinate changes, or all exceptional divisors over every log resolution — so full all-divisor lower bounds on `lct(X, π^* Δ)` remain open.
- **Canonicality / terminality of `P13_11`:** We prove `g13_11Base_squarefree`, `g13_11Base_not_dvd_sixth`, `not_X_pow_six_dvd_g13_11`, and `P13_11_singular_iff_origin` (isolated Jacobian singularity at `0 ∈ 𝔸⁴_ℚ`). We do **not** formalize Reid/Varchenko's theorem that `y² = x³ + s¹³ + t¹¹` is globally canonical or terminal across all exceptional divisors.
- **Single weighted blow-up charts vs. full log resolution:** `weightedChartAlgHom`, `weightedChartJacobianDet`, `weightedChartAlgHom_factor_initialForm`, `PIIstarI2_charts_at_22_33_6_6`, and `P13_11_charts_at_286_429_66_78` cover the four affine chart pullbacks of one weighted blow-up (and their Jacobians and strict transforms). Orbifold quotient gluing (`ℤ/w_kℤ`), resolution of residual singularities on the strict transform, and construction of a complete log resolution remain outside this module.
- **Ambient `‖P‖⁻² ‖Δ‖⁻²ᵗ` vs. Poincaré-residue measure on `{P = 0}`:** `weighted_pair_integrableNear_bound` is a mathematically true, unconditional theorem on `ℂⁿ` for all nonzero `P, Δ` and `t ≥ 0`. However, whenever `P(0) = 0` (even at a smooth point of `{P = 0}`), the ambient factor `‖P‖⁻²` is non-integrable in `ℂⁿ` (since `∫_{|u|<ε} |u|⁻² dA(u) = ∞`), so the integrability hypothesis in `cy3_IIstar_IIstar_I2_analytic_pair_bound` and `cy3_s13_t11_analytic_pair_bound` cannot be satisfied near `0 ∈ ℂ⁴` and does not capture the hypersurface pair `(X, t · Δ|_X)`. A faithful analytic formulation on `X = {P = 0}` requires the Poincaré-residue / Gelfand–Leray volume form on `X` (or inversion of adjunction). By contrast, `localThreshold_le_sum_div_weightedOrd` (taking `P = 1`), `localThreshold_ΔIIstarI2_le_67_div_132`, and `localThreshold_ΔIIstarI2Base_le_1_div_11` use the genuine, non-vacuous affine density `‖f‖⁻²ʳ` of `Vendor.AffineLogThresholds`.
- **Upper bounds vs. exact `localThreshold`:** `localThreshold_le_sum_div_weightedOrd` establishes only the upper bound `lct_0(ℂⁿ, f) ≤ (∑ w_i) / ord_w(f)`. Matching analytic lower bounds (e.g., proving `localThreshold (map (27 * gIIstarI2Base ^ 2)) 0 = ENNReal.ofReal (1 / 11)`) require proving actual `IntegrableNear` and remain open.

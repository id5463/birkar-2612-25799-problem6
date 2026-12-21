# Higher-Dimensional Minimal Tangent `II*` Weierstrass Families & 3-Chart Smoothness

Phase 2 formalization module: [`BirkarProblem6/StringTheory/WeierstrassHigherDimTangent.lean`](../BirkarProblem6/StringTheory/WeierstrassHigherDimTangent.lean) (1429 lines, imports `Mathlib`, `BirkarProblem6.StringTheory.Weierstrass7Brane`, `BirkarProblem6.StringTheory.WeierstrassHigherDim`, and `BirkarProblem6.StringTheory.WeierstrassFermatAllDim`).

Verification:
- `WeierstrassHigherDimTangent.lean` compiled with exit code **`0`** and zero output (zero errors, zero warnings, zero `sorry`, zero `admit`, zero custom `axiom`) using `lean` with an isolated scratch `LEAN_PATH` containing `WeierstrassFermatAllDim.olean` (no `lake build` run and no edits to `.lake/build`).
- All exported theorems verified by `#print axioms` to depend only on subsets of `[propext, Classical.choice, Quot.sound]`.

---

## 1. Lookup Check (`docs/LookupBeforeWrite.md`)

- Reused `HasMinWeight` and its closure lemmas, `fermatF`, `fermatG`, `fermat_weierstrass_cy_over_Pn_smooth`, `weierstrassHomPoly`, `weierstrassHomPoly_infinity_unique`, `weierstrassTotalInfEq`, `cy3P2TangentM7G`, `cy3P2TangentM7G_no_sixth_power_dvd`, and `explicit_cy3_P2_tangent_m7` directly from `WeierstrassFermatAllDim.lean`.
- Reused `weierstrassDiscriminant` from `Weierstrass7Brane.lean` and `baseLift`, `weierstrassTotalEq` from `WeierstrassHigherDim.lean`.
- Reused Mathlib v4.34.1 APIs (`MvPolynomial.IsHomogeneous`, `MvPolynomial.IsWeightedHomogeneous`, `MvPolynomial.pderiv`, `MvPolynomial.aeval`, `AddMonoidAlgebra.coeff_add`, `AddMonoidAlgebra.coeff_neg`, `Finsupp.weight`, `UniqueFactorizationMonoid`).
- All new Phase 2 declarations (`HasLeadTerm`, `polyShift`, `cy3P2TangentM7G_all_points_ord_lt_12`, `fermat_weierstrass_cy_three_chart_smooth`, `cy4P3TangentG`, `explicit_cy4_P3_tangent_708`, `rFoldIIstarG`, etc.) had no prior counterparts in the repository.

---

## 2. Leading Weighted-Term API & Taylor Shifts

Definitions:
- `HasLeadTerm w p d`: `∃ lead rest, p = lead + rest ∧ IsWeightedHomogeneous w lead d ∧ lead ≠ 0 ∧ HasMinWeight w rest (d + 1)`.
- `polyShift v p := aeval (fun i => X i + C (v i)) p`.

Proved theorems:
- `HasLeadTerm.of_isWeightedHomogeneous`, `HasLeadTerm.exists_support_eq`, `HasLeadTerm.hasMinWeight`, `HasLeadTerm.not_hasMinWeight_succ`, `HasLeadTerm.mul`, `HasLeadTerm.pow` (exact multiplicativity over any domain).
- `eval_zero_eq_coeff_zero`, `eval_zero_polyShift`, `coeff_zero_polyShift`, `eval_zero_pderiv_eq_coeff_single`, `pderiv_polyShift`, `coeff_single_polyShift`.
- `HasLeadTerm.of_eval_ne_zero`, `HasLeadTerm.of_eval_zero_of_pderiv_ne_zero`, `HasLeadTerm.exists_le_one_of_pderiv_ne_zero`, `HasLeadTerm.shift_X_of_ne`, `HasLeadTerm.shift_X_of_eq`.

---

## 3. Global Minimal Verification of `cy3P2TangentM7G` on ALL of `ℂ³ \ {0}`

`cy3P2TangentM7G = s⁵ t⁵ (s u⁶ + t⁷) (s + t + u)` over `ℙ²_ℂ`:
- `cy3P2TangentM7G_factors_no_sixth_power_dvd`: explicitly establishes `¬ (p ^ 6 ∣ g)` for each of the four irreducible factors `s`, `t`, `s u⁶ + t⁷`, `s + t + u`, together with `∀ p, ¬ IsUnit p → ¬ (p ^ 6 ∣ g)`.
- `cy3P2TangentM7G_all_points_ord_lt_12`: for **every** `v ∈ ℂ³ \ {0}`, `polyShift v cy3P2TangentM7G` has an exact leading term of total degree `d < 12` (exact order `11` at `[0:0:1]` and `[1:0:0]`, and `≤ 7` at all remaining points — hence `¬ HasMinWeight (fun _ => 1) (polyShift v cy3P2TangentM7G) 12` everywhere).
- `cy3P2TangentM7G_global_minimal_and_lct`: packages degree `(18, 36)`, `Δ(1, 1, 1) = 972`, zero `(4, 6)`-divisor, all-point `< 12` vanishing order, and `0 < 1 - 564 * t ↔ t < 1 / 564`.

---

## 4. Full 3-Chart (`z = 1`, `y = 1`, `x = 1`) Smoothness of Fermat CY `(n + 1)`-Folds

- `weierstrassHomPoly_x_one_z_zero`: `weierstrassHomPoly f g 1 y 0 = -1`.
- `weierstrass_x_chart_no_infinity_points`: over any nontrivial commutative ring, `weierstrassHomPoly f g 1 y 0 ≠ 0`.
- `fermat_weierstrass_cy_three_chart_smooth`: for every `n : ℕ`, combines:
  1. Jacobian smoothness of the `z = 1` affine chart over every `b ∈ ℂ^{n+1} \ {0}`;
  2. Smoothness of the zero section `(0, 0)` on the `y = 1` chart (`W_inf = 0`, `∂W_inf/∂z = 1`) over every `b ∈ ℂ^{n+1}`;
  3. Emptiness of the `x = 1`, `z = 0` locus (`-1 ≠ 0`);
  4. Exhaustive coverage: every nonzero `(x, y, z)` solving `weierstrassHomPoly = 0` either rescales to `z = 1` (via `z⁻¹`) or satisfies `z = 0 ∧ x = 0 ∧ y ≠ 0`.

---

## 5. Explicit Global Minimal `CY4` over `ℙ³_ℂ` (`cy4P3TangentG`, `a = 1`, `w(Δ) = 708`)

`cy4P3TangentG := b₀⁵ b₁⁵ b₂⁵ (b₀ b₁ b₃⁷ + b₀⁹ + b₁⁹ + b₂⁹)` (`f = 0`):
- `isHomogeneous_cy4P3TangentG` (`deg = 24`), `isHomogeneous_cy4P3TangentDiscriminant` (`deg = 48`), `eval ![1, 1, 1, 1] Δ = 432`.
- `cy4P3TangentG_no_sixth_power_dvd`: `∀ p, ¬ IsUnit p → ¬ (p ^ 6 ∣ cy4P3TangentG)` (zero `(4, 6)`-divisors, proved via `∂₂ h = 9 b₂⁸` so `h` is squarefree and coprime to `b₀, b₁, b₂`).
- `cy4P3TangentG_all_points_minimal`:
  - Every `v ∈ ℂ⁴ \ {0}` with `¬ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0)` has exact total-degree vanishing order `d ≤ 10 < 12` (so `[0:0:0:1]` is the unique point of `ℙ³_ℂ` with multiplicity `≥ 12` — zero `(8, 12)`-curve!).
  - Every `v ∈ ℂ⁴ \ {0}` with `v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0` has exact total-degree vanishing order `17 < 18` (zero `(12, 18)`-point!).
- `cy4P3TangentG_all_toric_weights_canonical_and_sharp`: for ALL positive base weights `w₀, w₁, w₂ ≥ 1`, the toric discrepancy satisfies `1 ≤ a` and `12 * ordG ≤ 708 * a` (exact global sharp maximum `w(Δ) / a = 708`, attained at `wb = ![42, 12, 6]`).
- `cy4P3TangentG_crepant_blowup_b2`: the `b₂`-chart codimension-3 blow-up `(b₀, b₁, b₂, b₃) ↦ (b₀ b₂, b₁ b₂, b₂, b₃)` factors out `b₂¹²` and reduces `m = 9 → 7`.
- `explicit_cy4_P3_tangent_708`: headline theorem bundling all properties above plus exact minimal weighted orders `354` (for `g(b₀, b₁, b₂, 1)`) and `708` (for `Δ(b₀, b₁, b₂, 1)`) under `wb = ![42, 12, 6]`, `w = ![118, 177, 42, 12, 6]`, `a = 1`, `a(E_w, X, t · π^* Δ) = 1 - 708 * t`, `1/708 < 1/564`, and `CY4` polarization volume `960` at `c = 1/6`.

(Note on candidate screening: the naive candidate `b₀⁵ b₁⁵ b₂⁵ (b₀ b₁ b₃⁷ + b₂⁹)` has an `(8, 12)`-curve along `{b₂ = b₃ = 0}`, and `b₀⁵ b₁⁵ b₂⁵ (b₀² b₃⁷ + b₀⁹ + b₁⁹ + b₂⁹)` is non-canonical under `w = (9, 2, 2)`; adding `b₀⁹ + b₁⁹` to `b₀ b₁ b₃⁷ + b₂⁹` removes both issues simultaneously while preserving `a = 1` and `w(Δ) = 708`.)

---

## 6. Arbitrary-Dimension `r`-Fold `m`-Parameter `II*` Collision Family

For all `r ≥ 2` and `m ≥ r - 1`:
`rFoldIIstarG r m hr := (∏ i : Fin r, X i ^ 5) * ((∏ i ∈ univ.erase last, X i) + X last ^ m)`
(specializing to `tangentIIstarG m` at `r = 2` and the leading term of `cy4P3TangentG` at `(r, m) = (3, 9)`).

Proved theorems:
- `rFoldIIstar_weighted_and_discrepancy`: exact weighted homogeneity of `weierstrassTotalEq 0 (rFoldIIstarG r m hr)` of degree `6 * (6 * m + 5)` and of `Δ` of degree `72 * m + 60` under `rFoldIIstarWeight r m`, Reid discrepancy `a = 1`, log discrepancy `1 - (72 * m + 60) * t`, positive iff `t < 1 / (72 * m + 60)`.
- `rFoldIIstar_all_toric_weights_canonical_and_sharp`: for ALL `r ≥ 2`, `m ≥ 1`, and ALL positive base weights `w : Fin r → ℕ`, `1 ≤ a` and `12 * ordG ≤ (72 * m + 60) * a`.
- `rFoldIIstar_proper_subset_minimal`: for ALL `r ≥ 2`, `m ≥ r - 1`, and every proper nonempty subset `S ⊊ Fin r`, `rFoldIIstarG r m hr` has exact leading weighted term of order `ordS = 5 * S.card + (if last ∈ S then S.card - 1 else 0) < 6 * S.card`.
- `rFoldIIstar_crepant_blowup_last_chart`: the `b_{last}`-chart codimension-`r` blow-up pulls back `rFoldIIstarG r m hr` to `X last ^ (6 * (r - 1)) * rFoldIIstarG r (m - (r - 1)) hr`.
- `rFoldIIstar_no_uniform_lct_bound`: for every `r` and every `ε > 0`, `∃ m ≥ r - 1, 1 / (72 * m + 60) < ε`.

---

## 7. Exact Scope & Boundaries

- Every statement is purely algebraic / polynomial / intersection-formula exact with zero proxy predicates.
- All-point minimality for `cy3P2TangentM7G` and `cy4P3TangentG` is proved over ALL of `ℂ³ \ {0}` and `ℂ⁴ \ {0}` via exact `HasLeadTerm` decompositions of `polyShift v g`.
- Linking the exact toric/weighted-blow-up Reid discrepancy calculations (`1 - 564t`, `1 - 708t`, `1 - (72m+60)t`) to a scheme-theoretic valuation / `lct` API, and global relative gluing of the 3-chart Weierstrass projective model over `ℙ^n_ℂ`, remain outside this module.

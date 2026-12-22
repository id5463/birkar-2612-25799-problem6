import BirkarProblem6.StringTheory.WeierstrassPsiSeparable

/-!
# Tangent contact order with a plane cubic equals 3 at flex and 2 elsewhere

Let `E : y² = x³ + fx + g` and `(x, y)` a curve point with tangent slope parameter `m`
satisfying `2ym = 3x² + f`. Write the tangent line as `y = mX + (y − mx)` and form the
cubic intersection residual `L(X)² − P(X)` where `P(X) = X³ + fX + g` and `r = m² − 2x`
(the third intersection x-coordinate, i.e. the x-coordinate of `2P` in the group law).

Over **any commutative ring `R`** we prove the exact decomposition identity with two
explicit remainder coefficients `K₁ = 2ym − (3x²+f)` and `K₀ = y² − (x³+fx+g)`:

    L(X)² − P(X) = −(X − x)² (X − r) + K₁·X + (K₀ − x·K₁).

Hence under `y² = P(x)` and `2ym = 3x² + f`:

1. `L(X)² − P(X) = −(X − x)² (X − r)`;
2. `4y²(r − x) + Ψ₃(x) = 0`, so when `y ≠ 0` and `12 ≠ 0` (field `k`),
   **`r = x ↔ Ψ₃.eval x = 0`** (the tangent is a flex tangent iff `x` is a 3-division root);
3. at a flex point (`Ψ₃(x)=0`), `L² − P = −(X − x)³` — tangent contact order `3`
   (vanishing order `n = 3` in the linear series, giving `mult R₂ = n − 2 = 1`);
4. at a non-flex point (`Ψ₃(x) ≠ 0`), `(X − x)² ∣ (L² − P)` and
   `¬ (X − x)³ ∣ (L² − P)` — exact tangent contact order `2` (`n = 2`, `mult R₂ = 0`).

Concrete pair on the smooth curve `y² = x³ + 1` (`Δ = 27 ≠ 0`): flex point `(0,1)` with
horizontal tangent `y = 1` (contact residual `−X³`), and non-flex point `(2,3)` with
tangent `y = 2X − 1` (third intersection at `r = 0`, exact contact order `2`).

This gives an elementary algebraic realization of the `n ∈ {2,3}` vanishing sequence
calculation used in `PolarizedFlexLevel.lean` and the paper's `lem-wronskian` interface.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

open Polynomial

universe u

/-- Third intersection x-coordinate on the tangent line (`m² − 2x`). -/
def tangentThirdX {R : Type u} [CommRing R] (m x : R) : R :=
  m ^ 2 - 2 * x

/-- Tangent line polynomial `mX + (y − mx)` as a polynomial in `X`. -/
def tangentLinePoly {R : Type u} [CommRing R] (m x y : R) : R[X] :=
  C m * X + C (y - m * x)

/-- Exact ring-level decomposition with explicit remainder coefficients (no hypotheses). -/
theorem tangent_line_sq_sub_cubic_decomp {R : Type u} [CommRing R] (m x y f g : R) :
    (tangentLinePoly m x y) ^ 2 - cubicRightPoly f g -
        (-((X - C x) ^ 2 * (X - C (tangentThirdX m x)))) =
      C (2 * y * m - (3 * x ^ 2 + f)) * X +
        C (y ^ 2 - (x ^ 3 + f * x + g) - x * (2 * y * m - (3 * x ^ 2 + f))) := by
  unfold tangentLinePoly cubicRightPoly tangentThirdX
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

/-- On a curve point with tangent slope relation `2ym = 3x²+f`, the cubic intersection
residual factors exactly as `−(X − x)² (X − r)`. -/
theorem tangent_line_sq_sub_cubic_factor {R : Type u} [CommRing R] (m x y f g : R)
    (hcurve : y ^ 2 = x ^ 3 + f * x + g) (h2ym : 2 * y * m = 3 * x ^ 2 + f) :
    (tangentLinePoly m x y) ^ 2 - cubicRightPoly f g =
      -((X - C x) ^ 2 * (X - C (tangentThirdX m x))) := by
  have hK1 : 2 * y * m - (3 * x ^ 2 + f) = 0 := by linear_combination h2ym
  have hK0 : y ^ 2 - (x ^ 3 + f * x + g) - x * (2 * y * m - (3 * x ^ 2 + f)) = 0 := by
    linear_combination hcurve - x * h2ym
  have h := tangent_line_sq_sub_cubic_decomp m x y f g
  rw [hK0, hK1] at h
  simp only [map_zero, zero_mul, add_zero] at h
  exact sub_eq_zero.mp h

/-- Relation linking the third intersection coordinate to `Ψ₃(x)` on the curve. -/
theorem four_y_sq_tangentThirdX_sub_x_add_psi {R : Type u} [CommRing R] (m x y f g : R)
    (hcurve : y ^ 2 = x ^ 3 + f * x + g) (h2ym : 2 * y * m = 3 * x ^ 2 + f) :
    4 * y ^ 2 * (tangentThirdX m x - x) + (shortWeierstrassCurve f g).Ψ₃.eval x = 0 := by
  rw [eval_Ψ₃_shortWeierstrassCurve]
  unfold tangentThirdX
  linear_combination (-12 * x) * hcurve + (3 * x ^ 2 + f + 2 * y * m) * h2ym

/-- Flex criterion in terms of the third intersection coordinate of the tangent line. -/
theorem tangentThirdX_eq_x_iff_psi {k : Type u} [Field k] (m x y f g : k)
    (hcurve : y ^ 2 = x ^ 3 + f * x + g) (h2ym : 2 * y * m = 3 * x ^ 2 + f)
    (hy : y ≠ 0) (h12 : (12 : k) ≠ 0) :
    tangentThirdX m x = x ↔ (shortWeierstrassCurve f g).Ψ₃.eval x = 0 := by
  have h4 : (4 : k) ≠ 0 := by
    intro h
    apply h12
    calc (12 : k) = 3 * (4 : k) := by norm_num
      _ = 0 := by rw [h, mul_zero]
  have hsum := four_y_sq_tangentThirdX_sub_x_add_psi m x y f g hcurve h2ym
  constructor
  · intro hrx
    have hrx0 : tangentThirdX m x - x = 0 := sub_eq_zero.mpr hrx
    rw [hrx0, mul_zero, zero_add] at hsum
    exact hsum
  · intro hΨ
    have hprod : (4 * y ^ 2) * (tangentThirdX m x - x) = 0 := by
      linear_combination hsum - hΨ
    have h4y : (4 * y ^ 2 : k) ≠ 0 := mul_ne_zero h4 (pow_ne_zero 2 hy)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left h4y)

/-- At a flex point (`Ψ₃(x)=0`), the tangent meets the cubic with contact order `3`:
the intersection residual is exactly `−(X − x)³`. -/
theorem flex_tangent_residual_eq_cube {k : Type u} [Field k] (m x y f g : k)
    (hcurve : y ^ 2 = x ^ 3 + f * x + g) (h2ym : 2 * y * m = 3 * x ^ 2 + f)
    (hy : y ≠ 0) (h12 : (12 : k) ≠ 0)
    (hflex : (shortWeierstrassCurve f g).Ψ₃.eval x = 0) :
    (tangentLinePoly m x y) ^ 2 - cubicRightPoly f g = -((X - C x) ^ 3) := by
  have hfac := tangent_line_sq_sub_cubic_factor m x y f g hcurve h2ym
  have hrx : tangentThirdX m x = x :=
    (tangentThirdX_eq_x_iff_psi m x y f g hcurve h2ym hy h12).mpr hflex
  rw [hrx] at hfac
  rw [hfac]
  ring

/-- At a non-flex point (`Ψ₃(x) ≠ 0`), the tangent has exact contact order `2`:
`(X − x)²` divides the residual while `(X − x)³` does not. -/
theorem nonflex_tangent_contact_order_two {k : Type u} [Field k] (m x y f g : k)
    (hcurve : y ^ 2 = x ^ 3 + f * x + g) (h2ym : 2 * y * m = 3 * x ^ 2 + f)
    (hy : y ≠ 0) (h12 : (12 : k) ≠ 0)
    (hnon : (shortWeierstrassCurve f g).Ψ₃.eval x ≠ 0) :
    ((X - C x) ^ 2 ∣ ((tangentLinePoly m x y) ^ 2 - cubicRightPoly f g)) ∧
      ¬ ((X - C x) ^ 3 ∣ ((tangentLinePoly m x y) ^ 2 - cubicRightPoly f g)) := by
  have hfac := tangent_line_sq_sub_cubic_factor m x y f g hcurve h2ym
  have hr_ne : tangentThirdX m x ≠ x :=
    mt (tangentThirdX_eq_x_iff_psi m x y f g hcurve h2ym hy h12).mp hnon
  constructor
  · refine ⟨-(X - C (tangentThirdX m x)), ?_⟩
    rw [hfac] <;> ring
  · intro hd3
    have hu2 : (X - C x) ^ 2 ≠ (0 : k[X]) := pow_ne_zero 2 (X_sub_C_ne_zero x)
    have hfacD : (tangentLinePoly m x y) ^ 2 - cubicRightPoly f g =
        (X - C x) ^ 2 * (-(X - C (tangentThirdX m x))) := by
      rw [hfac] <;> ring
    rw [hfacD] at hd3
    have hcube : (X - C x) ^ 3 = (X - C x) ^ 2 * (X - C x) := by ring
    rw [hcube, mul_dvd_mul_iff_left hu2] at hd3
    have hroot := Polynomial.dvd_iff_isRoot.mp hd3
    rw [Polynomial.IsRoot.def] at hroot
    simp only [eval_neg, eval_sub, eval_X, eval_C, neg_eq_zero] at hroot
    exact hr_ne (sub_eq_zero.mp hroot).symm

/-- Concrete smooth curve `y² = x³ + 1`: at flex `(0,1)` with tangent slope `m = 0` the residual
is `−X³` (triple contact), and at non-flex `(2,3)` with tangent slope `m = 2` (`r = 0 ≠ 2`)
the contact order is exactly `2`. -/
theorem tangent_contact_concrete_flex_and_nonflex :
    ((tangentLinePoly (0 : ℚ) 0 1) ^ 2 - cubicRightPoly (0 : ℚ) 1 = -((X - C (0 : ℚ)) ^ 3)) ∧
      ((X - C (2 : ℚ)) ^ 2 ∣ ((tangentLinePoly (2 : ℚ) 2 3) ^ 2 - cubicRightPoly (0 : ℚ) 1)) ∧
      (¬ ((X - C (2 : ℚ)) ^ 3 ∣ ((tangentLinePoly (2 : ℚ) 2 3) ^ 2 - cubicRightPoly (0 : ℚ) 1))) ∧
      tangentThirdX (2 : ℚ) 2 = 0 := by
  have h12 : (12 : ℚ) ≠ 0 := by norm_num
  have hfl := flex_tangent_residual_eq_cube (0 : ℚ) 0 1 (0 : ℚ) 1
    (by norm_num) (by norm_num) (by norm_num) h12 (by rw [eval_Ψ₃_shortWeierstrassCurve]; norm_num)
  have hnfl := nonflex_tangent_contact_order_two (2 : ℚ) 2 3 (0 : ℚ) 1
    (by norm_num) (by norm_num) (by norm_num) h12
    (by rw [eval_Ψ₃_shortWeierstrassCurve]; norm_num)
  exact ⟨by simpa using hfl, hnfl.1, hnfl.2, by norm_num [tangentThirdX]⟩

end BirkarProblem6.StringTheory

end

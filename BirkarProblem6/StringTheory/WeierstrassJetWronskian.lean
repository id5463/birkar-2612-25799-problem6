import BirkarProblem6.StringTheory.WeierstrassFlex

/-!
# Second-jet Wronskian determinant of `{1, x, y}` on a short Weierstrass curve

For a short Weierstrass model `y² = x³ + fx + g` and regular differential `ω = dx/y`,
the derivation relative to `ω` satisfies `D(x) = y` and `D(y) = (3x²+f)/2`.
Thus the second-jet Wronskian matrix of the basis `{1, x, y}` is

```
[ 1   0          0       ]
[ x   y          (3x²+f)/2 ]
[ y   (3x²+f)/2  3xy     ]
```

Multiplying every row by `2` removes all denominators and produces a matrix `M₂` with
integer coefficients whose determinant is a polynomial over any commutative ring.
This file proves, with zero inversions:

1. `det M₂ = 24xy² - 18x⁴ - 12fx² - 2f²` as an exact closed form;
2. `det M₂ = 2 Ψ₃(x) + 24x (y² - (x³+fx+g))` identically over every commutative ring;
3. on the curve (`y² = x³+fx+g`), `det M₂ = 2 Ψ₃(x)`; hence when `2` is a unit
   (in particular over every field with `2 ≠ 0`) the principal ideals coincide, so the
   jet Wronskian cuts out the same affine zero divisor as `W.Ψ₃` (the affine z-chart
   of our projective Hessian–flex divisor), not merely the same numerical degree.

It also gives an explicit smooth non-degeneracy pair on `y² = x³ + 1` (`Δ = 27 ≠ 0`):
the flex point `(0,1)` has determinant `0`, while the ordinary tangent point `(2,3)`
(tangent contact order `2`, not flex) has determinant `144` and `Ψ₃(2) = 72`.

This is the explicit Weierstrass special case (`L = O_E(3O)`) of the origin-free
second jet rule `R_2` used in `PolarizedFlexLevel.lean`; general polarizations `L`
are handled functorially via line-bundle jet evaluation rather than fixed `x,y`.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

open scoped Matrix Polynomial
open Polynomial BirkarProblem6.Rules

universe u v

/-- Twice-row-scaled second Wronskian matrix of `(1, x, y)` for the curve `y² = x³+fx+g`. -/
def scaledSecondJetMatrix {R : Type u} [CommRing R] (f g x y : R) :
    Matrix (Fin 3) (Fin 3) R :=
  ![![2, 0, 0],
    ![2 * x, 2 * y, 3 * x ^ 2 + f],
    ![2 * y, 3 * x ^ 2 + f, 6 * x * y]]

/-- Exact determinant polynomial before imposing the curve equation. -/
theorem det_scaledSecondJetMatrix {R : Type u} [CommRing R] (f g x y : R) :
    (scaledSecondJetMatrix f g x y).det =
      24 * x * y ^ 2 - 18 * x ^ 4 - 12 * f * x ^ 2 - 2 * f ^ 2 := by
  rw [Matrix.det_fin_three]
  simp [scaledSecondJetMatrix] <;> ring

/-- Functoriality of the scaled jet matrix under every ring homomorphism. -/
theorem map_scaledSecondJetMatrix {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g x y : R) :
    (scaledSecondJetMatrix f g x y).map φ =
      scaledSecondJetMatrix (φ f) (φ g) (φ x) (φ y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.map, scaledSecondJetMatrix, map_ofNat] <;> norm_num

/-- Exact remainder identity over every commutative ring, linking the determinant to Mathlib's
short-form third division polynomial `Ψ₃`. -/
theorem det_scaledSecondJetMatrix_eq_psi_add_curve {R : Type u} [CommRing R] (f g x y : R) :
    (scaledSecondJetMatrix f g x y).det =
      2 * (shortWeierstrassCurve f g).Ψ₃.eval x +
        24 * x * (y ^ 2 - (x ^ 3 + f * x + g)) := by
  rw [det_scaledSecondJetMatrix, eval_Ψ₃_shortWeierstrassCurve]
  ring

/-- On a point of the affine curve, the twice-scaled second Wronskian determinant is exactly
`2 Ψ₃(x)`. -/
theorem det_scaledSecondJetMatrix_on_curve {R : Type u} [CommRing R] (f g x y : R)
    (hcurve : y ^ 2 = x ^ 3 + f * x + g) :
    (scaledSecondJetMatrix f g x y).det = 2 * (shortWeierstrassCurve f g).Ψ₃.eval x := by
  rw [det_scaledSecondJetMatrix_eq_psi_add_curve, hcurve]
  ring

/-- When `2` is a unit and `(x,y)` lies on the curve, the jet determinant and `Ψ₃(x)` generate
the exact same principal ideal, so their zero schemes and Cartier divisors agree on the chart. -/
theorem span_det_scaledSecondJet_eq_span_psi_on_curve {R : Type u} [CommRing R]
    (hu2 : IsUnit (2 : R)) (f g x y : R)
    (hcurve : y ^ 2 = x ^ 3 + f * x + g) :
    Ideal.span ({(scaledSecondJetMatrix f g x y).det} : Set R) =
      Ideal.span ({(shortWeierstrassCurve f g).Ψ₃.eval x} : Set R) := by
  rw [det_scaledSecondJetMatrix_on_curve f g x y hcurve]
  exact Ideal.span_singleton_mul_left_unit hu2 _

/-- Ring-map compatibility of the curve-membership identity for the determinant. -/
theorem det_scaledSecondJetMatrix_map_on_curve {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (φ : R →+* S) (f g x y : R)
    (hcurve : y ^ 2 = x ^ 3 + f * x + g) :
    φ ((scaledSecondJetMatrix f g x y).det) =
      2 * (shortWeierstrassCurve (φ f) (φ g)).Ψ₃.eval (φ x) := by
  have hmapdet : φ ((scaledSecondJetMatrix f g x y).det) =
      (scaledSecondJetMatrix (φ f) (φ g) (φ x) (φ y)).det := by
    rw [det_scaledSecondJetMatrix, det_scaledSecondJetMatrix]
    simp [map_ofNat] <;> ring <;> norm_num
  rw [hmapdet]
  apply det_scaledSecondJetMatrix_on_curve
  simpa using congrArg φ hcurve

/-- Concrete smooth curve `y² = x³ + 1` (`f=0`, `g=1`, `Δ=27≠0`): `(0,1)` is a flex point
and `(2,3)` is a point whose tangent has contact order `2`, not `3`. Their determinants are
`0` and `144`, matching `Ψ₃` values `0` and `72`. -/
theorem jetTwo_concrete_flex_and_nonflex :
    weierstrassDiscriminant (0 : ℚ) 1 = 27 ∧
      (1 : ℚ) ^ 2 = (0 : ℚ) ^ 3 + (0 : ℚ) * 0 + 1 ∧
      (3 : ℚ) ^ 2 = (2 : ℚ) ^ 3 + (0 : ℚ) * 2 + 1 ∧
      (scaledSecondJetMatrix (0 : ℚ) 1 0 1).det = 0 ∧
      (scaledSecondJetMatrix (0 : ℚ) 1 2 3).det = 144 ∧
      (shortWeierstrassCurve (0 : ℚ) 1).Ψ₃.eval 0 = 0 ∧
      (shortWeierstrassCurve (0 : ℚ) 1).Ψ₃.eval 2 = 72 := by
  refine ⟨by norm_num [weierstrassDiscriminant], by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [det_scaledSecondJetMatrix]; norm_num
  · rw [det_scaledSecondJetMatrix]; norm_num
  · rw [eval_Ψ₃_shortWeierstrassCurve]; norm_num
  · rw [eval_Ψ₃_shortWeierstrassCurve]; norm_num

/-- The specific non-flex point `(2,3)` separates the jet divisor from the whole curve: its
principal ideal in `ℚ` is not the zero ideal, while the flex point `(0,1)` lies in the zero scheme. -/
theorem jetTwo_concrete_principal_ideals_differ :
    Ideal.span ({(scaledSecondJetMatrix (0 : ℚ) 1 0 1).det} : Set ℚ) ≠
      Ideal.span ({(scaledSecondJetMatrix (0 : ℚ) 1 2 3).det} : Set ℚ) := by
  obtain ⟨_, _, _, h1, h2, _, _⟩ := jetTwo_concrete_flex_and_nonflex
  rw [h1, h2]
  intro hEq
  have hmem : (144 : ℚ) ∈ Ideal.span ({0} : Set ℚ) := by
    rw [hEq]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [Ideal.span_singleton_zero] at hmem
  simp at hmem

end BirkarProblem6.StringTheory

end

import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import BirkarProblem6.Rules.CartierDivisorRuleInstance
import BirkarProblem6.StringTheory.Weierstrass7Brane

/-!
# Hessian flexes and the affine Weierstrass 3-division divisor

For `F = y²z - x³ - fxz² - gz³`, this module computes the determinant of the
Hessian matrix and identifies the flex locus with Mathlib's third division
polynomial `WeierstrassCurve.Ψ₃`.  No division polynomial is redefined here.

The geometric conclusion is a genuine relative effective Cartier zero-locus on
`Spec W.toAffine.CoordinateRing`: its generator is the coordinate-ring class of
`C W.Ψ₃`, not the `x`-coordinate divisor on an affine line.  Over every field
with `3 ≠ 0`, the generator is regular and every quotient module is flat.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

open scoped Matrix Polynomial Polynomial.Bivariate
open Polynomial
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Hom
open BirkarProblem6.Rules

universe u v w

/-- The short Weierstrass curve `y² = x³ + fx + g`. -/
def shortWeierstrassCurve {R : Type u} [CommRing R] (f g : R) : WeierstrassCurve R :=
  .mk 0 0 0 f g

/-- The homogeneous short Weierstrass cubic `y²z - x³ - fxz² - gz³`. -/
def weierstrassCubicForm {R : Type u} [CommRing R] (f g x y z : R) : R :=
  y ^ 2 * z - x ^ 3 - f * x * z ^ 2 - g * z ^ 3

/-- The explicit Hessian matrix of `weierstrassCubicForm`. -/
def weierstrassHessianMatrix {R : Type u} [CommRing R] (f g x y z : R) :
    Matrix (Fin 3) (Fin 3) R :=
  ![![-6 * x, 0, -2 * f * z],
    ![0, 2 * z, 2 * y],
    ![-2 * f * z, 2 * y, -2 * f * x - 6 * g * z]]

/-- The closed form of the Hessian determinant. -/
def weierstrassHessianForm {R : Type u} [CommRing R] (f g x y z : R) : R :=
  8 * (3 * x * y ^ 2 + 3 * f * x ^ 2 * z + 9 * g * x * z ^ 2 - f ^ 2 * z ^ 3)

/-- The homogeneous 3-division flex form
`3x⁴ + 6fx²z² + 12gxz³ - f²z⁴`. -/
def weierstrassFlexForm {R : Type u} [CommRing R] (f g x z : R) : R :=
  3 * x ^ 4 + 6 * f * x ^ 2 * z ^ 2 + 12 * g * x * z ^ 3 - f ^ 2 * z ^ 4

/-- The determinant of the explicit Hessian matrix is the displayed closed form. -/
theorem det_weierstrassHessianMatrix {R : Type u} [CommRing R] (f g x y z : R) :
    (weierstrassHessianMatrix f g x y z).det = weierstrassHessianForm f g x y z := by
  rw [Matrix.det_fin_three]
  simp [weierstrassHessianMatrix, weierstrassHessianForm] <;> ring

/-- Multiplication by `z` relates the Hessian, the flex form, and the curve equation:
`zH = 8 flexForm + 24xF`. -/
theorem z_mul_weierstrassHessianForm {R : Type u} [CommRing R] (f g x y z : R) :
    z * weierstrassHessianForm f g x y z =
      8 * weierstrassFlexForm f g x z + 24 * x * weierstrassCubicForm f g x y z := by
  unfold weierstrassHessianForm weierstrassFlexForm weierstrassCubicForm
  ring

/-- Mathlib's `Ψ₃` for a short Weierstrass curve is exactly
`3X⁴ + 6fX² + 12gX - f²`; this is a computation of `W.Ψ₃`, not a new definition. -/
theorem Ψ₃_shortWeierstrassCurve {R : Type u} [CommRing R] (f g : R) :
    (shortWeierstrassCurve f g).Ψ₃ =
      3 * X ^ 4 + C (6 * f) * X ^ 2 + C (12 * g) * X - C (f ^ 2) := by
  simp [shortWeierstrassCurve, WeierstrassCurve.Ψ₃, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, map_mul, map_ofNat]
  ring

/-- Evaluating the short-form `Ψ₃` gives the dehomogenized flex form. -/
theorem eval_Ψ₃_shortWeierstrassCurve {R : Type u} [CommRing R] (f g x : R) :
    (shortWeierstrassCurve f g).Ψ₃.eval x =
      3 * x ^ 4 + 6 * f * x ^ 2 + 12 * g * x - f ^ 2 := by
  rw [Ψ₃_shortWeierstrassCurve]
  simp

/-- At `z = 1`, the flex form is exactly the value of Mathlib's short `Ψ₃`. -/
theorem weierstrassFlexForm_affine_eq_eval_Ψ₃ {R : Type u} [CommRing R] (f g x : R) :
    weierstrassFlexForm f g x 1 = (shortWeierstrassCurve f g).Ψ₃.eval x := by
  rw [eval_Ψ₃_shortWeierstrassCurve]
  simp [weierstrassFlexForm]

/-- On the affine curve (`z = 1` and `F = 0`), the Hessian is `8Ψ₃(x)`. -/
theorem weierstrassHessianForm_affine_on_curve {R : Type u} [CommRing R]
    (f g x y : R) (hF : weierstrassCubicForm f g x y 1 = 0) :
    weierstrassHessianForm f g x y 1 =
      8 * (shortWeierstrassCurve f g).Ψ₃.eval x := by
  have hz := z_mul_weierstrassHessianForm f g x y 1
  simp only [one_mul] at hz
  rw [hz, hF, weierstrassFlexForm_affine_eq_eval_Ψ₃]
  ring

/-- The flex form has weight `8` under `(f,g,x,z) ↦ (u⁴f,u⁶g,u²x,z)`. -/
theorem weierstrassFlexForm_rescale {R : Type u} [CommRing R] (u f g x z : R) :
    weierstrassFlexForm (u ^ 4 * f) (u ^ 6 * g) (u ^ 2 * x) z =
      u ^ 8 * weierstrassFlexForm f g x z := by
  unfold weierstrassFlexForm
  ring

/-- The Hessian determinant has weight `8` under the full Weierstrass rescaling. -/
theorem weierstrassHessianForm_rescale {R : Type u} [CommRing R] (u f g x y z : R) :
    weierstrassHessianForm (u ^ 4 * f) (u ^ 6 * g) (u ^ 2 * x) (u ^ 3 * y) z =
      u ^ 8 * weierstrassHessianForm f g x y z := by
  unfold weierstrassHessianForm
  ring

/-- Unit rescaling leaves the principal flex ideal unchanged. -/
theorem span_weierstrassFlexForm_rescale {R : Type u} [CommRing R]
    {u : R} (hu : IsUnit u) (f g x z : R) :
    Ideal.span ({weierstrassFlexForm (u ^ 4 * f) (u ^ 6 * g) (u ^ 2 * x) z} : Set R) =
      Ideal.span ({weierstrassFlexForm f g x z} : Set R) := by
  rw [weierstrassFlexForm_rescale]
  exact Ideal.span_singleton_mul_left_unit (hu.pow 8) (weierstrassFlexForm f g x z)

/-- Unit rescaling leaves the principal Hessian ideal unchanged. -/
theorem span_weierstrassHessianForm_rescale {R : Type u} [CommRing R]
    {u : R} (hu : IsUnit u) (f g x y z : R) :
    Ideal.span ({weierstrassHessianForm (u ^ 4 * f) (u ^ 6 * g)
      (u ^ 2 * x) (u ^ 3 * y) z} : Set R) =
      Ideal.span ({weierstrassHessianForm f g x y z} : Set R) := by
  rw [weierstrassHessianForm_rescale]
  exact Ideal.span_singleton_mul_left_unit (hu.pow 8) (weierstrassHessianForm f g x y z)

/-- The cubic equation is strictly functorial under every ring homomorphism. -/
theorem map_weierstrassCubicForm {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g x y z : R) :
    φ (weierstrassCubicForm f g x y z) =
      weierstrassCubicForm (φ f) (φ g) (φ x) (φ y) (φ z) := by
  simp [weierstrassCubicForm, map_sub, map_mul, map_pow]

/-- The Hessian matrix is strictly functorial under every ring homomorphism. -/
theorem map_weierstrassHessianMatrix {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g x y z : R) :
    (weierstrassHessianMatrix f g x y z).map φ =
      weierstrassHessianMatrix (φ f) (φ g) (φ x) (φ y) (φ z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weierstrassHessianMatrix, Matrix.map, map_ofNat]

/-- The Hessian determinant is strictly functorial under every ring homomorphism. -/
theorem map_weierstrassHessianForm {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g x y z : R) :
    φ (weierstrassHessianForm f g x y z) =
      weierstrassHessianForm (φ f) (φ g) (φ x) (φ y) (φ z) := by
  simp [weierstrassHessianForm, map_add, map_sub, map_mul, map_pow, map_ofNat]

/-- The flex form is strictly functorial under every ring homomorphism. -/
theorem map_weierstrassFlexForm {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g x z : R) :
    φ (weierstrassFlexForm f g x z) =
      weierstrassFlexForm (φ f) (φ g) (φ x) (φ z) := by
  simp [weierstrassFlexForm, map_add, map_sub, map_mul, map_pow, map_ofNat]

/-- Base change of the short curve commutes with `shortWeierstrassCurve`. -/
theorem map_shortWeierstrassCurve {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g : R) :
    (shortWeierstrassCurve f g).map φ = shortWeierstrassCurve (φ f) (φ g) := by
  ext <;> simp [shortWeierstrassCurve, WeierstrassCurve.map]

/-- The short-form identification is compatible with Mathlib's `map_Ψ₃`. -/
theorem map_Ψ₃_shortWeierstrassCurve {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g : R) :
    (shortWeierstrassCurve (φ f) (φ g)).Ψ₃ =
      ((shortWeierstrassCurve f g).Ψ₃).map φ := by
  rw [← map_shortWeierstrassCurve]
  exact WeierstrassCurve.map_Ψ₃ _ φ

/-- Reusing Mathlib's degree theorem for the short flex polynomial. -/
theorem natDegree_Ψ₃_shortWeierstrassCurve {R : Type u} [CommRing R]
    (f g : R) (h3 : (3 : R) ≠ 0) :
    (shortWeierstrassCurve f g).Ψ₃.natDegree = 4 :=
  (shortWeierstrassCurve f g).natDegree_Ψ₃ h3

/-- Reusing Mathlib's nonvanishing theorem for the short flex polynomial. -/
theorem Ψ₃_shortWeierstrassCurve_ne_zero {R : Type u} [CommRing R]
    (f g : R) (h3 : (3 : R) ≠ 0) :
    (shortWeierstrassCurve f g).Ψ₃ ≠ 0 :=
  (shortWeierstrassCurve f g).Ψ₃_ne_zero h3

/-- A concrete nonzero instance: for `f = 0`, `g = 1` over `ℤ`,
`Ψ₃ = 3X⁴ + 12X = 3X(X³ + 4)`. -/
theorem Ψ₃_zero_one :
    (shortWeierstrassCurve (0 : ℤ) 1).Ψ₃ = 3 * X * (X ^ 3 + 4) := by
  rw [Ψ₃_shortWeierstrassCurve]
  norm_num
  ring

/-- For the same concrete curve, the repository's short discriminant
`4f³ + 27g²` is `27` (Mathlib's `WeierstrassCurve.Δ` is `-16` times this). -/
theorem weierstrassDiscriminant_zero_one :
    weierstrassDiscriminant (0 : ℤ) 1 = 27 := by
  norm_num [weierstrassDiscriminant]

/-! ## The actual affine-curve Cartier divisor -/

/-- The 3-division section in the affine Weierstrass coordinate ring. -/
def weierstrassFlexSection {R : Type u} [CommRing R] (W : WeierstrassCurve R) :
    W.toAffine.CoordinateRing :=
  WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C W.Ψ₃)

/-- Coordinate-ring base change sends the flex section to the flex section. -/
theorem map_weierstrassFlexSection {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (W : WeierstrassCurve R) :
    WeierstrassCurve.Affine.CoordinateRing.map W.toAffine φ (weierstrassFlexSection W) =
      weierstrassFlexSection (W.map φ) := by
  unfold weierstrassFlexSection
  rw [WeierstrassCurve.Affine.CoordinateRing.map_mk]
  simp

/-- The flex section is nonzero whenever `3 ≠ 0`, using the coordinate ring's
monic degree-two presentation and Mathlib's `Ψ₃_ne_zero`. -/
theorem weierstrassFlexSection_ne_zero {k : Type u} [Field k]
    (W : WeierstrassCurve k) (h3 : (3 : k) ≠ 0) :
    weierstrassFlexSection W ≠ 0 := by
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt W.toAffine.monic_polynomial
    (C_ne_zero.mpr (W.Ψ₃_ne_zero h3))
    (by rw [W.toAffine.natDegree_polynomial, natDegree_C]; norm_num)

/-- Over a field with `3 ≠ 0`, the flex section is a non-zerodivisor in the
integral affine Weierstrass coordinate ring. -/
theorem weierstrassFlexSection_isSMulRegular {k : Type u} [Field k]
    (W : WeierstrassCurve k) (h3 : (3 : k) ≠ 0) :
    IsSMulRegular W.toAffine.CoordinateRing (weierstrassFlexSection W) :=
  IsSMulRegular.of_ne_zero (weierstrassFlexSection_ne_zero W h3)

/-- The quotient by the flex section is flat over the base field: every module
over a field is free, hence flat. -/
theorem weierstrassFlexQuotient_flat {k : Type u} [Field k] (W : WeierstrassCurve k) :
    RingHom.Flat
      ((Ideal.Quotient.mk (Ideal.span ({weierstrassFlexSection W} :
        Set W.toAffine.CoordinateRing))).comp
        (algebraMap k W.toAffine.CoordinateRing)) := by
  let I : Ideal W.toAffine.CoordinateRing := Ideal.span {weierstrassFlexSection W}
  let Q : Type u := W.toAffine.CoordinateRing ⧸ I
  have hflat : Module.Flat k Q := inferInstance
  have heq :
      ((Ideal.Quotient.mk (Ideal.span ({weierstrassFlexSection W} :
        Set W.toAffine.CoordinateRing))).comp
        (algebraMap k W.toAffine.CoordinateRing)) = algebraMap k Q := by
    ext a
    rfl
  rw [heq]
  exact RingHom.flat_algebraMap_iff.mpr hflat

/-- The closed subscheme cut out by `C W.Ψ₃` inside the actual affine
Weierstrass curve is a relative effective Cartier divisor over `Spec k`. -/
theorem weierstrassFlex_isRelativeEffectiveCartier {k : Type u} [Field k]
    (W : WeierstrassCurve k) (h3 : (3 : k) ≠ 0) :
    IsRelativeEffectiveCartier
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span ({weierstrassFlexSection W} : Set W.toAffine.CoordinateRing)))))
      (Spec.map (CommRingCat.ofHom (algebraMap k W.toAffine.CoordinateRing))) :=
  isRelativeEffectiveCartier_principalQuotient
    (CommRingCat.ofHom (algebraMap k W.toAffine.CoordinateRing))
    (weierstrassFlexSection W)
    (weierstrassFlexSection_isSMulRegular W h3)
    (weierstrassFlexQuotient_flat W)

/-- The genuine 3-division Cartier zero-locus on
`X = Spec (shortWeierstrassCurve f g).toAffine.CoordinateRing`, over `Spec k`.
Its defining principal quotient has generator `Affine.CoordinateRing.mk W.toAffine (C W.Ψ₃)`. -/
def weierstrassFlexDivisorObj {k : Type u} [Field k]
    (f g : k) (h3 : (3 : k) ≠ 0) : CartierZeroDivisorObj (Spec (CommRingCat.of k)) :=
  let W := shortWeierstrassCurve f g
  CartierZeroDivisorObj.ofIsRelativeEffectiveCartier
    (Spec.map (CommRingCat.ofHom (algebraMap k W.toAffine.CoordinateRing)))
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span ({weierstrassFlexSection W} : Set W.toAffine.CoordinateRing)))))
    (weierstrassFlex_isRelativeEffectiveCartier W h3)

/-- The ambient scheme of `weierstrassFlexDivisorObj` is definitionally the
affine short Weierstrass curve, not an affine line. -/
theorem weierstrassFlexDivisorObj_X {k : Type u} [Field k]
    (f g : k) (h3 : (3 : k) ≠ 0) :
    (weierstrassFlexDivisorObj f g h3).X =
      Spec (CommRingCat.of (shortWeierstrassCurve f g).toAffine.CoordinateRing) :=
  rfl

end BirkarProblem6.StringTheory

end

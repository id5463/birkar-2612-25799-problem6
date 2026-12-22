import Mathlib
import Mathlib.FieldTheory.Separable
import BirkarProblem6.StringTheory.WeierstrassFlex

/-!
# Separability of the Weierstrass third division polynomial via an explicit Bézout identity

For `P(x) = x³ + fx + g`, `Q(x) = Ψ₃(x) = 3x⁴ + 6fx² + 12gx − f²` and
`Δ(f,g) = 4f³ + 27g²`, we have the exact polynomial Bezout identity over **every**
commutative ring `R` (no inversions, no characteristic assumption):

    (9x³ + 21fx + 27g) · P(x) − (3x² + 4f) · Q(x) = Δ(f,g).

Also `Q'(x) = 12 P(x)` as an exact polynomial derivative. Consequences:

1. For every field `k` and any characteristic, `Δ(f,g) ≠ 0` implies `P` and `Ψ₃` share
   no root in `k`. On the curve `y² = P(x)`, any flex point (`Ψ₃(x)=0`) therefore has
   `y ≠ 0` (it never coincides with an affine 2-torsion point).
2. For a field with `12 ≠ 0` and `Δ(f,g) ≠ 0`, `IsCoprime Ψ₃ Ψ₃'`, hence
   `Polynomial.Separable Ψ₃` and `Polynomial.Squarefree Ψ₃` (`Separable.squarefree`).

Scope: these are exact polynomial separation facts (the algebraic separability input
for simple 3-torsion/flex points on smooth elliptic curves with `2,3 ≠ 0`). The explicit
closed-subscheme reducedness statement for the quotient in `CoordinateRing` additionally
uses localization at the simple roots; it is not replaced by naming here.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

open Polynomial

universe u

/-- Polynomial `P(x) = x³ + fx + g`. -/
def cubicRightPoly {R : Type u} [CommRing R] (f g : R) : R[X] :=
  X ^ 3 + C f * X + C g

/-- Explicit polynomial `Q(x) = 3x⁴ + 6fx² + 12gx − f²`. -/
def psiThreeExplicit {R : Type u} [CommRing R] (f g : R) : R[X] :=
  C (3 : R) * X ^ 4 + C (6 * f) * X ^ 2 + C (12 * g) * X - C (f ^ 2)

/-- Bézout polynomial multiplying `P` on the left (`9x³ + 21fx + 27g`). -/
def bezCubic {R : Type u} [CommRing R] (f g : R) : R[X] :=
  C (9 : R) * X ^ 3 + C (21 * f) * X + C (27 * g)

/-- Bézout polynomial multiplying `Q` with minus sign (`3x² + 4f`). -/
def bezQuad {R : Type u} [CommRing R] (f g : R) : R[X] :=
  C (3 : R) * X ^ 2 + C (4 * f)

theorem psi_eq_psiThreeExplicit {R : Type u} [CommRing R] (f g : R) :
    (shortWeierstrassCurve f g).Ψ₃ = psiThreeExplicit f g := by
  rw [Ψ₃_shortWeierstrassCurve]
  unfold psiThreeExplicit
  simp only [map_ofNat]

/-- **Explicit ring-level Bézout identity**:
`(9x³+21fx+27g) P(x) − (3x²+4f) Ψ₃(x) = C Δ(f,g)` over every commutative ring. -/
theorem bezout_cubic_psiThree {R : Type u} [CommRing R] (f g : R) :
    bezCubic f g * cubicRightPoly f g - bezQuad f g * (shortWeierstrassCurve f g).Ψ₃ =
      C (weierstrassDiscriminant f g) := by
  rw [psi_eq_psiThreeExplicit]
  unfold bezCubic bezQuad cubicRightPoly psiThreeExplicit weierstrassDiscriminant
  simp only [map_add, map_sub, map_mul, map_ofNat, map_pow, map_natCast]
  ring

/-- Exact derivative formula `Ψ₃' = 12 P(x)` over every commutative ring. -/
theorem derivative_psiThreeExplicit {R : Type u} [CommRing R] (f g : R) :
    (psiThreeExplicit f g).derivative = C (12 : R) * cubicRightPoly f g := by
  unfold psiThreeExplicit cubicRightPoly
  simp only [derivative_sub, derivative_add, derivative_C_mul, derivative_X_pow,
    derivative_C, derivative_X]
  simp only [map_mul, map_ofNat, map_natCast, Nat.reduceSub, mul_zero, zero_mul,
    mul_one, one_mul, pow_one, pow_zero, zero_add, add_zero, sub_zero]
  ring

theorem derivative_short_psiThree {R : Type u} [CommRing R] (f g : R) :
    (shortWeierstrassCurve f g).Ψ₃.derivative =
      C (12 : R) * cubicRightPoly f g := by
  rw [psi_eq_psiThreeExplicit]
  exact derivative_psiThreeExplicit f g

/-- Over any field and in any characteristic, `Δ(f,g) ≠ 0` forbids a common root of `P` and `Ψ₃`. -/
theorem no_common_root_cubic_psiThree {k : Type u} [Field k] (f g x : k)
    (hΔ : weierstrassDiscriminant f g ≠ 0)
    (hP : (cubicRightPoly f g).eval x = 0)
    (hQ : (shortWeierstrassCurve f g).Ψ₃.eval x = 0) : False := by
  have hev := congrArg (fun p : k[X] => p.eval x) (bezout_cubic_psiThree f g)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hP, hQ,
    mul_zero, zero_mul, sub_self, sub_zero] at hev
  exact hΔ hev.symm

/-- Equivalently, when `Δ ≠ 0`, a point on `y² = P(x)` with `Ψ₃(x)=0` cannot have `y = 0`
(so it is never a 2-torsion point lying on the cubic's real axis). -/
theorem y_ne_zero_of_flex_on_smooth_curve {k : Type u} [Field k] (f g x y : k)
    (hcurve : y ^ 2 = x ^ 3 + f * x + g)
    (hflex : (shortWeierstrassCurve f g).Ψ₃.eval x = 0)
    (hΔ : weierstrassDiscriminant f g ≠ 0) : y ≠ 0 := by
  intro hy
  apply no_common_root_cubic_psiThree f g x hΔ _ hflex
  have hy2 : y ^ 2 = 0 := by rw [hy]; ring
  have hPx : x ^ 3 + f * x + g = 0 := by
    rw [← hcurve]
    exact hy2
  simp only [cubicRightPoly, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  exact hPx

/-- From the Bézout identity and `IsUnit Δ` on a field, obtain an explicit `IsCoprime Ψ₃ P` witness. -/
theorem isCoprime_psiThree_cubicRight_of_disc_ne_zero {k : Type u} [Field k] (f g : k)
    (hΔ : weierstrassDiscriminant f g ≠ 0) :
    IsCoprime (shortWeierstrassCurve f g).Ψ₃ (cubicRightPoly f g) := by
  have hinv : (weierstrassDiscriminant f g)⁻¹ * weierstrassDiscriminant f g = 1 :=
    inv_mul_cancel₀ hΔ
  refine ⟨-(C ((weierstrassDiscriminant f g)⁻¹) * bezQuad f g),
    C ((weierstrassDiscriminant f g)⁻¹) * bezCubic f g, ?_⟩
  calc
    -(C ((weierstrassDiscriminant f g)⁻¹) * bezQuad f g) * (shortWeierstrassCurve f g).Ψ₃ +
          (C ((weierstrassDiscriminant f g)⁻¹) * bezCubic f g) * cubicRightPoly f g =
        C ((weierstrassDiscriminant f g)⁻¹) *
          (bezCubic f g * cubicRightPoly f g -
            bezQuad f g * (shortWeierstrassCurve f g).Ψ₃) := by ring
    _ = C ((weierstrassDiscriminant f g)⁻¹) * C (weierstrassDiscriminant f g) := by
        rw [bezout_cubic_psiThree]
    _ = 1 := by rw [← map_mul, hinv, map_one]

/-- When `12 ≠ 0` and `Δ ≠ 0`, `Ψ₃` is coprime to its formal derivative (`Ψ₃' = 12 P`). -/
theorem isCoprime_psiThree_derivative {k : Type u} [Field k] (f g : k)
    (h12 : (12 : k) ≠ 0) (hΔ : weierstrassDiscriminant f g ≠ 0) :
    IsCoprime (shortWeierstrassCurve f g).Ψ₃
      (shortWeierstrassCurve f g).Ψ₃.derivative := by
  obtain ⟨u, v, huv⟩ := isCoprime_psiThree_cubicRight_of_disc_ne_zero f g hΔ
  have h12poly : C ((12 : k)⁻¹) * C (12 : k) = (1 : k[X]) := by
    rw [← map_mul, inv_mul_cancel₀ h12, map_one]
  refine ⟨u, v * C ((12 : k)⁻¹), ?_⟩
  rw [derivative_short_psiThree]
  calc
    u * (shortWeierstrassCurve f g).Ψ₃ + (v * C ((12 : k)⁻¹)) * (C (12 : k) * cubicRightPoly f g) =
        u * (shortWeierstrassCurve f g).Ψ₃ + (v * cubicRightPoly f g) *
          (C ((12 : k)⁻¹) * C (12 : k)) := by ring
    _ = u * (shortWeierstrassCurve f g).Ψ₃ + v * cubicRightPoly f g := by rw [h12poly, mul_one]
    _ = 1 := huv

/-- **Separability of `Ψ₃`**: under `12 ≠ 0` and `Δ ≠ 0`, Mathlib's `Separable` holds. -/
theorem separable_short_psiThree {k : Type u} [Field k] (f g : k)
    (h12 : (12 : k) ≠ 0) (hΔ : weierstrassDiscriminant f g ≠ 0) :
    (shortWeierstrassCurve f g).Ψ₃.Separable := by
  rw [Polynomial.separable_def]
  exact isCoprime_psiThree_derivative f g h12 hΔ

/-- **Squarefreeness of `Ψ₃`** via Mathlib's `Separable.squarefree`. -/
theorem squarefree_short_psiThree {k : Type u} [Field k] (f g : k)
    (h12 : (12 : k) ≠ 0) (hΔ : weierstrassDiscriminant f g ≠ 0) :
    Squarefree (shortWeierstrassCurve f g).Ψ₃ :=
  (separable_short_psiThree f g h12 hΔ).squarefree

/-- Explicit integer/quadratic certificate on the smooth curve `y² = x³ + 1` (`Δ = 27 ≠ 0`). -/
theorem psiThree_bezout_certificate_example :
    (9 * (2 : ℚ) ^ 3 + 21 * 0 * (2 : ℚ) + 27 * 1) * ((2 : ℚ) ^ 3 + 0 * 2 + 1) -
        (3 * (2 : ℚ) ^ 2 + 4 * 0) * ((shortWeierstrassCurve (0 : ℚ) 1).Ψ₃.eval 2) = 27 := by
  rw [eval_Ψ₃_shortWeierstrassCurve]
  norm_num

end BirkarProblem6.StringTheory

end

import Mathlib
import BirkarProblem6.Core.AffineRuleFamily

/-!
# Rigidity of affine divisor rules: nothing can be supported on the discriminant locus

`Core.AffineRuleFamily` proved that every polynomial `P ∈ ℤ[X₀, X₁]` gives a divisor rule
`affinePolyRule P` on the affine Weierstrass class, and that the map `P ↦ affinePolyRule P`
is injective.  This module proves the **rigidity / impossibility** statement (B-type):

> a rule that assigns the zero divisor on every smooth fibre (in fact, even on the single
> generic smooth elliptic curve over `Frac(ℤ[X₀, X₁])`, hence whenever `IsUnit Δ` or
> `Δ ≠ 0`) is the **zero rule** `affinePolyRule 0` (`P = 0`).

Two levels are formalised:

1. **Universal smooth locus `smoothUnivRing = Localization.Away discPoly`** (`ℤ[X₀, X₁][Δ⁻¹]`)
   and generic point `FractionRing (MvPolynomial (Fin 2) ℤ)`:
   the discriminant of the universal pair `(X₀, X₁)` is a unit in `smoothUnivRing` and nonzero
   (hence a unit) in `FractionRing (MvPolynomial (Fin 2) ℤ)`.  The canonical map from
   `ℤ[X₀, X₁]` to each is injective (since `ℤ[X₀, X₁]` is an integral domain and `discPoly ≠ 0`).
2. **Rigidity & visibility theorems**:
   * `poly_eq_zero_of_vanishes_on_smooth_field` (strongest): vanishing at every `(f, g)` over
     every field `K : Type` with `Δ(f, g) ≠ 0` implies `P = 0`;
   * `poly_eq_zero_of_vanishes_on_unit_discriminant`: vanishing whenever `IsUnit Δ(f, g)` over
     commutative rings `R : Type` implies `P = 0`;
   * `rule_vanishes_on_unit_discriminant_eq_zero`: rule-level implication (hypothesis directly
     on `(affinePolyRule P).assign`) yielding `P = 0 ∧ affinePolyRule P = affinePolyRule 0`;
   * `rule_visible_on_smooth_locus`: every nonzero `P` produces a nonzero value of
     `affinePolyRule P` at a pair over `smoothUnivRing` where `IsUnit Δ(f, g)`;
   * `rule_visible_on_smooth_field`: every nonzero `P` produces a nonzero value of
     `affinePolyRule P` at a pair over a field where `Δ(f, g) ≠ 0`;
   * weaker `Δ ≠ 0` corollaries (`poly_eq_zero_of_vanishes_off_discriminant`,
     `affinePolyRule_vanishing_off_discriminant_eq_zero`,
     `nonzero_poly_visible_off_discriminant`, `rule_visible_off_discriminant`).

## Honest scope

Affine ring model (`Div S = ringAt S`, `Problem6Instance.BaseCat`).  This is a rigidity result
about **what an affine rule can see**: no nonzero rule of the form `affinePolyRule P` is
supported on the discriminant locus `Δ = 0`.  It does not rule out scheme-level rules valued in
`CartierZeroDivisorObj` or assert a geometric construction beyond `affinePolyRule`.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Core.AffineRuleRigidity

open CategoryTheory
open BirkarProblem6.Problem6Instance
open BirkarProblem6.StringTheory
open BirkarProblem6.Core.AffineRuleYoneda
open BirkarProblem6.Core.AffineRuleFamily

/-! ## 1. The discriminant on the universal pair, smooth locus, and generic point -/

/-- The coordinate ring `ℤ[X₀, X₁][Δ⁻¹]` of the universal smooth Weierstrass locus `D(Δ) ⊂ 𝔸²_ℤ`. -/
abbrev smoothUnivRing : Type := Localization.Away discPoly

/-- The Weierstrass discriminant of the universal pair `(X₀, X₁)` over `ℤ[X₀, X₁]` is
non-zero (it is the discriminant polynomial `4X₀³ + 27X₁² ≠ 0`). -/
theorem weierstrassDiscriminant_vars_ne_zero :
    weierstrassDiscriminant (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ)
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
  rw [← eval_discPoly (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2))]
  rw [vars_eval₂_eq_self]
  exact discPoly_ne_zero

/-- The canonical map `ℤ[X₀, X₁] → ℤ[X₀, X₁][Δ⁻¹]` is injective. -/
theorem algebraMap_smoothUnivRing_injective :
    Function.Injective (algebraMap (MvPolynomial (Fin 2) ℤ) smoothUnivRing) := by
  let F := FractionRing (MvPolynomial (Fin 2) ℤ)
  have hF_inj : Function.Injective (algebraMap (MvPolynomial (Fin 2) ℤ) F) :=
    IsFractionRing.injective (MvPolynomial (Fin 2) ℤ) F
  have hunit : IsUnit (algebraMap (MvPolynomial (Fin 2) ℤ) F discPoly) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hF_inj).mpr discPoly_ne_zero)
  intro p q h
  apply hF_inj
  calc algebraMap (MvPolynomial (Fin 2) ℤ) F p
      = Localization.awayLift (algebraMap (MvPolynomial (Fin 2) ℤ) F) discPoly hunit
          (algebraMap (MvPolynomial (Fin 2) ℤ) smoothUnivRing p) :=
          (IsLocalization.Away.lift_eq discPoly hunit p).symm
    _ = Localization.awayLift (algebraMap (MvPolynomial (Fin 2) ℤ) F) discPoly hunit
          (algebraMap (MvPolynomial (Fin 2) ℤ) smoothUnivRing q) := by rw [h]
    _ = algebraMap (MvPolynomial (Fin 2) ℤ) F q :=
          IsLocalization.Away.lift_eq discPoly hunit q

/-- The Weierstrass discriminant of the universal pair `(X₀, X₁)` in `ℤ[X₀, X₁][Δ⁻¹]` is a unit
(so the universal family over `Spec smoothUnivRing` is smooth everywhere). -/
theorem weierstrassDiscriminant_smoothUniv_isUnit :
    IsUnit (weierstrassDiscriminant
      (algebraMap (MvPolynomial (Fin 2) ℤ) smoothUnivRing (MvPolynomial.X 0))
      (algebraMap (MvPolynomial (Fin 2) ℤ) smoothUnivRing (MvPolynomial.X 1))) := by
  let φ := algebraMap (MvPolynomial (Fin 2) ℤ) smoothUnivRing
  rw [← eval_discPoly (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1))]
  rw [← map_eval₂_poly φ discPoly (MvPolynomial.X 0) (MvPolynomial.X 1)]
  rw [vars_eval₂_eq_self discPoly]
  exact IsLocalization.Away.algebraMap_isUnit (S := smoothUnivRing) discPoly

/-- The Weierstrass discriminant of the universal pair `(X₀, X₁)` in
`FractionRing (MvPolynomial (Fin 2) ℤ)` is non-zero. -/
theorem weierstrassDiscriminant_frac_ne_zero :
    weierstrassDiscriminant
      (algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ)) (MvPolynomial.X 0))
      (algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ)) (MvPolynomial.X 1)) ≠ 0 := by
  let φ := algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
  rw [← eval_discPoly (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1))]
  rw [← map_eval₂_poly φ discPoly (MvPolynomial.X 0) (MvPolynomial.X 1)]
  rw [vars_eval₂_eq_self discPoly]
  exact (map_ne_zero_iff φ (IsFractionRing.injective (MvPolynomial (Fin 2) ℤ) _)).mpr discPoly_ne_zero

/-! ## 2. Strong rigidity: vanishing on smooth fibres forces `P = 0` -/

/-- **Strongest rigidity**: if `P` vanishes at every smooth Weierstrass curve over a field
(`Δ(f, g) ≠ 0`), then `P = 0`. -/
theorem poly_eq_zero_of_vanishes_on_smooth_field (P : MvPolynomial (Fin 2) ℤ)
    (h : ∀ {K : Type} [Field K] (f g : K),
      weierstrassDiscriminant f g ≠ 0 →
        MvPolynomial.eval₂ (Int.castRingHom K) ![f, g] P = 0) :
    P = 0 := by
  let φ := algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
  have h0 := h (K := FractionRing (MvPolynomial (Fin 2) ℤ))
    (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1)) weierstrassDiscriminant_frac_ne_zero
  rw [← map_eval₂_poly φ P (MvPolynomial.X 0) (MvPolynomial.X 1), vars_eval₂_eq_self P] at h0
  exact IsFractionRing.injective (MvPolynomial (Fin 2) ℤ) _ (by simpa [map_zero] using h0)

/-- **Smooth-locus rigidity (`IsUnit Δ`)**: if `P` vanishes at every `(f, g)` over every
commutative ring `R : Type` where `weierstrassDiscriminant f g` is a unit, then `P = 0`. -/
theorem poly_eq_zero_of_vanishes_on_unit_discriminant (P : MvPolynomial (Fin 2) ℤ)
    (h : ∀ {R : Type} [CommRing R] (f g : R),
      IsUnit (weierstrassDiscriminant f g) →
        MvPolynomial.eval₂ (Int.castRingHom R) ![f, g] P = 0) :
    P = 0 :=
  poly_eq_zero_of_vanishes_on_smooth_field P (fun f g hΔ => h f g (isUnit_iff_ne_zero.mpr hΔ))

/-- **Rule-level smooth-locus rigidity**: if `affinePolyRule P` assigns the zero divisor at
every `(f, g)` where `Δ(f, g)` is a unit, then `P = 0` and `affinePolyRule P = affinePolyRule 0`. -/
theorem rule_vanishes_on_unit_discriminant_eq_zero (P : MvPolynomial (Fin 2) ℤ)
    (h : ∀ {R : Type} [CommRing R] (f g : R),
      IsUnit (weierstrassDiscriminant f g) →
        (affinePolyRule P).assign (Opposite.op (CommRingCat.of R)) (f, g) = 0) :
    P = 0 ∧ affinePolyRule P = affinePolyRule 0 := by
  have hP : P = 0 := poly_eq_zero_of_vanishes_on_unit_discriminant P (fun f g hΔ => by
    have := h f g hΔ
    rwa [affinePolyRule_assign] at this)
  exact ⟨hP, by rw [hP]⟩

/-- **Smooth-locus visibility (`IsUnit Δ`)**: every non-zero `affinePolyRule P` is non-zero at a
point over `smoothUnivRing = ℤ[X₀, X₁][Δ⁻¹]` where `Δ(f, g)` is a unit. -/
theorem rule_visible_on_smooth_locus (P : MvPolynomial (Fin 2) ℤ) (hP : P ≠ 0) :
    ∃ (R : Type) (_ : CommRing R) (f g : R),
      IsUnit (weierstrassDiscriminant f g) ∧
        (affinePolyRule P).assign (Opposite.op (CommRingCat.of R)) (f, g) ≠ 0 := by
  let φ := algebraMap (MvPolynomial (Fin 2) ℤ) smoothUnivRing
  refine ⟨smoothUnivRing, inferInstance, φ (MvPolynomial.X 0), φ (MvPolynomial.X 1),
    weierstrassDiscriminant_smoothUniv_isUnit, ?_⟩
  rw [affinePolyRule_assign]
  change MvPolynomial.eval₂ (Int.castRingHom smoothUnivRing)
    ![φ (MvPolynomial.X 0), φ (MvPolynomial.X 1)] P ≠ 0
  rw [← map_eval₂_poly φ P (MvPolynomial.X 0) (MvPolynomial.X 1), vars_eval₂_eq_self P]
  exact (map_ne_zero_iff φ algebraMap_smoothUnivRing_injective).mpr hP

/-- **Smooth-field visibility**: every non-zero `affinePolyRule P` is non-zero at some smooth
Weierstrass curve over a field (`Δ(f, g) ≠ 0`). -/
theorem rule_visible_on_smooth_field (P : MvPolynomial (Fin 2) ℤ) (hP : P ≠ 0) :
    ∃ (K : Type) (_ : Field K) (f g : K),
      weierstrassDiscriminant f g ≠ 0 ∧
        (affinePolyRule P).assign (Opposite.op (CommRingCat.of K)) (f, g) ≠ 0 := by
  let φ := algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
  refine ⟨FractionRing (MvPolynomial (Fin 2) ℤ), inferInstance,
    φ (MvPolynomial.X 0), φ (MvPolynomial.X 1), weierstrassDiscriminant_frac_ne_zero, ?_⟩
  rw [affinePolyRule_assign]
  change MvPolynomial.eval₂ (Int.castRingHom (FractionRing (MvPolynomial (Fin 2) ℤ)))
    ![φ (MvPolynomial.X 0), φ (MvPolynomial.X 1)] P ≠ 0
  rw [← map_eval₂_poly φ P (MvPolynomial.X 0) (MvPolynomial.X 1), vars_eval₂_eq_self P]
  exact (map_ne_zero_iff φ (IsFractionRing.injective (MvPolynomial (Fin 2) ℤ) _)).mpr hP

/-! ## 3. Weak (`Δ ≠ 0`) corollaries -/

/-- A polynomial rule that vanishes wherever `Δ ≠ 0` is the zero polynomial. -/
theorem poly_eq_zero_of_vanishes_off_discriminant (P : MvPolynomial (Fin 2) ℤ)
    (h : ∀ {R : Type} [CommRing R] (f g : R),
      weierstrassDiscriminant f g ≠ 0 →
        MvPolynomial.eval₂ (Int.castRingHom R) ![f, g] P = 0) :
    P = 0 := by
  have h0 := h (R := MvPolynomial (Fin 2) ℤ) (MvPolynomial.X (0 : Fin 2))
    (MvPolynomial.X (1 : Fin 2)) weierstrassDiscriminant_vars_ne_zero
  rwa [vars_eval₂_eq_self P] at h0

/-- If `eval₂ P (f, g) = 0` at every `(f, g)` with `Δ ≠ 0`, then `affinePolyRule P = affinePolyRule 0`. -/
theorem affinePolyRule_vanishing_off_discriminant_eq_zero (P : MvPolynomial (Fin 2) ℤ)
    (h : ∀ {R : Type} [CommRing R] (f g : R),
      weierstrassDiscriminant f g ≠ 0 →
        MvPolynomial.eval₂ (Int.castRingHom R) ![f, g] P = 0) :
    affinePolyRule P = affinePolyRule 0 := by
  rw [poly_eq_zero_of_vanishes_off_discriminant P h]

/-- Contrapositive (polynomial form): a non-zero `P` is non-zero at some pair with `Δ ≠ 0`. -/
theorem nonzero_poly_visible_off_discriminant (P : MvPolynomial (Fin 2) ℤ) (hP : P ≠ 0) :
    ∃ (R : Type) (_ : CommRing R) (f g : R),
      weierstrassDiscriminant f g ≠ 0 ∧ MvPolynomial.eval₂ (Int.castRingHom R) ![f, g] P ≠ 0 := by
  refine ⟨MvPolynomial (Fin 2) ℤ, inferInstance, MvPolynomial.X (0 : Fin 2),
    MvPolynomial.X (1 : Fin 2), weierstrassDiscriminant_vars_ne_zero, ?_⟩
  rwa [vars_eval₂_eq_self P]

/-- Rule-level visibility (`Δ ≠ 0`): a non-zero rule `affinePolyRule P` is non-zero at some point
with `Δ ≠ 0`. -/
theorem rule_visible_off_discriminant (P : MvPolynomial (Fin 2) ℤ) (hP : P ≠ 0) :
    ∃ (R : Type) (_ : CommRing R) (f g : R),
      weierstrassDiscriminant f g ≠ 0 ∧
        (affinePolyRule P).assign (Opposite.op (CommRingCat.of R)) (f, g) ≠ 0 := by
  obtain ⟨R, inst, f, g, hΔ, hne⟩ := nonzero_poly_visible_off_discriminant P hP
  refine ⟨R, inst, f, g, hΔ, ?_⟩
  rw [affinePolyRule_assign]
  exact hne

end BirkarProblem6.Core.AffineRuleRigidity

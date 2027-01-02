import BirkarProblem6.Core.AffineRuleFamily
import BirkarProblem6.Core.DiscriminantVsJet

/-!
# Rigidity of affine divisor rules: nothing can be supported on the discriminant locus

`Core.AffineRuleFamily` proved that every polynomial `P ∈ ℤ[X₀,X₁]` gives a divisor rule
`affinePolyRule P` on the affine Weierstrass class, and that the map `P ↦ affinePolyRule P`
is injective.  This module adds the **impossibility** statement (B-type):

> a rule which assigns the zero divisor on every fibre with **non-vanishing discriminant**
> (i.e. a rule whose support is contained in the discriminant locus `Δ = 0`) is the
> **zero rule**.

Proof (one line, no analysis): evaluate `P` at the universal pair
`(f, g) = (X₀, X₁)` over `ℤ[X₀, X₁]`.  There `Δ(X₀, X₁) = discPoly` is **not** zero
(`Core.AffineRuleYoneda.discPoly_ne_zero`), so the vanishing hypothesis applies and
`eval₂ P (X₀, X₁) = 0`; by `vars_eval₂_eq_self` this is `P = 0`.

Consequences:

* `affinePolyRule_vanishing_off_discriminant_eq_zero`: `affinePolyRule P` assigns zero
  whenever `Δ ≠ 0` ⟺ `P = 0` ⟺ the rule is `affinePolyRule 0`;
* `nonzero_poly_visible_off_discriminant`: contrapositive — every **non-zero** rule is
  non-zero at some point with `Δ ≠ 0` (`∃ R f g, Δ(f,g) ≠ 0 ∧ eval ≠ 0`);
* `poly_eq_zero_of_vanishes_off_discriminant`: the polynomial form.

## Honest scope

Affine ring model (`Div S = ringAt S`, `Problem6Instance.BaseCat`).  The statement is a
rigidity/содержание result about **what a rule can see**: the smooth locus is
Zariski-dense in the sense that a rule vanishing there is trivial.  It does not assert
existence of a geometric construction beyond `affinePolyRule`.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Core.AffineRuleRigidity

open CategoryTheory
open BirkarProblem6.Problem6Instance
open BirkarProblem6.Core.AffineRuleYoneda
open BirkarProblem6.Core.AffineRuleFamily

/-! ## 1. The discriminant does not vanish at the universal pair -/

/-- The Weierstrass discriminant of the universal pair `(X₀, X₁)` over `ℤ[X₀, X₁]` is
non-zero (it is the discriminant polynomial `4X₀³ + 27X₁² ≠ 0`). -/
theorem weierstrassDiscriminant_vars_ne_zero :
    weierstrassDiscriminant (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ)
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
  rw [← eval_discPoly (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2))]
  rw [vars_eval₂_eq_self]
  exact discPoly_ne_zero

/-! ## 2. The rigidity statement -/

/-- **Impossibility**: a polynomial rule that vanishes wherever `Δ ≠ 0` is the zero rule. -/
theorem poly_eq_zero_of_vanishes_off_discriminant (P : MvPolynomial (Fin 2) ℤ)
    (h : ∀ {R : Type} [CommRing R] (f g : R),
      weierstrassDiscriminant f g ≠ 0 →
        MvPolynomial.eval₂ (Int.castRingHom R) ![f, g] P = 0) :
    P = 0 := by
  have h0 := h (R := MvPolynomial (Fin 2) ℤ) (MvPolynomial.X (0 : Fin 2))
    (MvPolynomial.X (1 : Fin 2)) weierstrassDiscriminant_vars_ne_zero
  rwa [vars_eval₂_eq_self P] at h0

/-- **Rule-level form**: if `affinePolyRule P` assigns the zero divisor at every `(f, g)`
with non-vanishing discriminant, then `P = 0`. -/
theorem affinePolyRule_vanishing_off_discriminant_eq_zero (P : MvPolynomial (Fin 2) ℤ)
    (h : ∀ {R : Type} [CommRing R] (f g : R),
      weierstrassDiscriminant f g ≠ 0 →
        MvPolynomial.eval₂ (Int.castRingHom R) ![f, g] P = 0) :
    affinePolyRule P = affinePolyRule 0 := by
  rw [poly_eq_zero_of_vanishes_off_discriminant P h, map_zero]

/-- **Contrapositive (visibility)**: a non-zero rule is non-zero at some point with
non-vanishing discriminant.  (There is no non-trivial rule supported on `Δ = 0`.) -/
theorem nonzero_poly_visible_off_discriminant (P : MvPolynomial (Fin 2) ℤ) (hP : P ≠ 0) :
    ∃ (R : Type) (_ : CommRing R) (f g : R),
      weierstrassDiscriminant f g ≠ 0 ∧ MvPolynomial.eval₂ (Int.castRingHom R) ![f, g] P ≠ 0 := by
  -- the test ring is `ℤ[X₀, X₁]` itself, at the universal pair
  refine ⟨MvPolynomial (Fin 2) ℤ, inferInstance, MvPolynomial.X (0 : Fin 2),
    MvPolynomial.X (1 : Fin 2), weierstrassDiscriminant_vars_ne_zero, ?_⟩
  rwa [vars_eval₂_eq_self P]

/-- Rule-level visibility: a non-zero rule (`affinePolyRule P` with `P ≠ 0`) is non-zero at
some point with `Δ ≠ 0`. -/
theorem rule_visible_off_discriminant (P : MvPolynomial (Fin 2) ℤ) (hP : P ≠ 0) :
    ∃ (R : Type) (_ : CommRing R) (f g : R),
      weierstrassDiscriminant f g ≠ 0 ∧
        (affinePolyRule P).assign (Opposite.op (CommRingCat.of R)) (f, g) ≠ 0 := by
  obtain ⟨R, _, f, g, hΔ, hne⟩ := nonzero_poly_visible_off_discriminant P hP
  refine ⟨R, (inferInstance : CommRing R), f, g, hΔ, ?_⟩
  rw [affinePolyRule_assign]
  exact hne

end BirkarProblem6.Core.AffineRuleRigidity

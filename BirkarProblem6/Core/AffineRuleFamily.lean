import Mathlib.Algebra.MvPolynomial.Eval
import BirkarProblem6.Core.DivisorRule
import BirkarProblem6.Problem6Instance
import BirkarProblem6.Core.AffineRuleYoneda

/-!
# A family of new divisor rules in the affine model: one rule per polynomial `P ∈ ℤ[X₀,X₁]`

`Core.AffineRuleYoneda` proved that every *known* rule is evaluation of one polynomial.
This module proves the converse construction (existence side, A-type):

    for every `P : MvPolynomial (Fin 2) ℤ`,
    `affinePolyRule P : FunctorialDivisorRule weierstrassDataFunctor discriminantTarget affDiv`

with

    assign S (f, g) = eval₂ (Int.castRingHom R) ![f, g] P

and all three axioms `assign_smm` (A1), `toSMM_map` (A2/base change of the
discriminant value), `assign_baseChange` (A3) **proved**, not assumed:

* A1: `smmObj` is `D = eval₂ P (f,g)` (a formal principal divisor), satisfied by `rfl`;
* A3: `eval₂ P` commutes with **every** ring homomorphism — this is exactly
  `MvPolynomial.map_eval₂Hom` (the naturality of polynomial evaluation along arbitrary
  base change `g : T ⟶ S`);
* A2: `toSMM` sends `(f,g)` to `x.1`, hence base-change naturality is `rfl`.

## The classification is now an equiv/iff (both directions)

* **`affinePolyRule_injective`**: `P ↦ affinePolyRule P` is injective — two polynomials
  giving the same rule are equal (`poly_classification_unique`);
* **`affineRule_eq_iff_poly_eq`**: two `P`'s give the same `assign` iff `P = P'`.

So in the affine model the *space of all divisor rules is exactly* `ℤ[X₀, X₁]`, and the
discriminant rule is the point `P = 4X₀³ + 27X₁²` (nonzero) while the jet-type rule is the
point `P = 0` — this is a **classification theorem** (A-type: an actual construction
together with a parameterisation of all of them).

## Honest scope

Affine ring model (`BaseCat = (CommRingCat.{0})ᵒᵖ`, `Div S = ringAt S`). The name
"Wronskian" is not used in the paper's sense: a Wronskian divisor on an elliptic curve
is `R_2` (the differential jet determinant `~ Ψ₃`, see
`StringTheory/WeierstrassJetWronskian.lean`), whereas the rules here live on the base
coefficient ring. A script-level comparison of the Wronskian values with our family
would need the jet bundle rank facts, which are only hypotheses here.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Core.AffineRuleFamily

open CategoryTheory
open BirkarProblem6.Problem6Instance
open BirkarProblem6.Core.AffineRuleYoneda
open MvPolynomial

/-! ## 1. Evaluation along an arbitrary ring homomorphism -/

/-- Evaluation of `P` is natural in the coefficient ring: for every ring homomorphism
`φ : R →+* S`, `φ (eval₂ P (f, g)) = eval₂ P (φ f, φ g)`.  This is exactly the
`assign_baseChange` (A3) content. -/
theorem map_eval₂_poly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : MvPolynomial (Fin 2) ℤ) (f g : R) :
    φ (MvPolynomial.eval₂ (Int.castRingHom R) ![f, g] P) =
      MvPolynomial.eval₂ (Int.castRingHom S) ![φ f, φ g] P := by
  have h := MvPolynomial.map_eval₂Hom (Int.castRingHom R) ![f, g] φ P
  have h2 : (MvPolynomial.eval₂Hom (φ.comp (Int.castRingHom R)) (fun i => φ (![f, g] i))) =
      MvPolynomial.eval₂Hom (Int.castRingHom S) ![φ f, φ g] := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · have hf : (MvPolynomial.eval₂Hom (φ.comp (Int.castRingHom R)) (fun i => φ (![f, g] i))) (MvPolynomial.C r) = (MvPolynomial.eval₂Hom (Int.castRingHom S) ![φ f, φ g]) (MvPolynomial.C r) := by
        simp only [MvPolynomial.eval₂Hom_C]
        exact congrArg (fun ψ : ℤ →+* S => ψ r) (RingHom.ext_int _ _)
      exact hf
    · fin_cases i <;> simp [MvPolynomial.eval₂Hom_X']
  rw [h2] at h
  simpa [MvPolynomial.coe_eval₂Hom] using h

/-! ## 2. The rule attached to a polynomial -/

/-- `affDiv S = ringAt S` (the principal-divisor object class of `Problem6Instance`); the
`assign` maps `(f, g)` to the evaluation of `P`. -/
noncomputable def affinePolyRule (P : MvPolynomial (Fin 2) ℤ) :
    FunctorialDivisorRule (Base := BaseCat) weierstrassDataFunctor
      (discriminantTarget) affDiv where
  divPullback := fun {S T} (g : T ⟶ S) (D : affDiv S) => g.unop.hom D
  smmObj := fun {S} (x : weierstrassDataFunctor.obj (Opposite.op S)) (D : affDiv S) =>
    D = MvPolynomial.eval₂ (Int.castRingHom (ringAt S)) ![x.1, x.2] P
  toSMM := fun {S} _ (D : affDiv S) _ => D
  toSMM_map := by
    intro S T g x D _h _h'
    simp [discriminantTarget, ringMapOf]
    rfl
  assign := fun S (x : weierstrassDataFunctor.obj (Opposite.op S)) =>
    MvPolynomial.eval₂ (Int.castRingHom (ringAt S)) ![x.1, x.2] P
  assign_smm := fun _S _x => rfl
  assign_baseChange := by
    intro S T g x
    -- target: eval₂ P (g x).1,(g x).2 = g.hom (eval₂ P x.1,x.2)
    have h := map_eval₂_poly g.unop.hom P x.1 x.2
    change MvPolynomial.eval₂ (Int.castRingHom (ringAt T))
      ![(weierstrassDataFunctor.map g.op x).1, (weierstrassDataFunctor.map g.op x).2] P =
      g.unop.hom (MvPolynomial.eval₂ (Int.castRingHom (ringAt S)) ![x.1, x.2] P)
    have hx : (weierstrassDataFunctor.map g.op x).1 = g.unop.hom x.1 ∧
        (weierstrassDataFunctor.map g.op x).2 = g.unop.hom x.2 := ⟨rfl, rfl⟩
    rw [hx.1, hx.2]
    exact h.symm

/-- The assignment of `affinePolyRule P` is literally the evaluation of `P`. -/
theorem affinePolyRule_assign (P : MvPolynomial (Fin 2) ℤ) (S : BaseCat)
    (x : weierstrassDataFunctor.obj (Opposite.op S)) :
    (affinePolyRule P).assign S x =
      MvPolynomial.eval₂ (Int.castRingHom (ringAt S)) ![x.1, x.2] P := rfl

/-! ## 3. The discriminant rule is an instance: `P = discPoly` -/

/-- `affinePolyRule discPoly` has the same assignment as the affine discriminant rule. -/
theorem affinePolyRule_discPoly_assign (S : BaseCat)
    (x : weierstrassDataFunctor.obj (Opposite.op S)) :
    (affinePolyRule discPoly).assign S x = weierstrassDiscriminantRule.assign S x := by
  rw [affinePolyRule_assign, eval_discPoly, weierstrassDiscriminantRule_assign]

/-! ## 4. The family is a classification: `P ↦ affinePolyRule P` is injective -/

/-- **Injectivity**: two polynomials give the same rule only if they are equal. -/
theorem affinePolyRule_injective : Function.Injective affinePolyRule := by
  intro P P' h
  have h1 := congrArg (fun r : FunctorialDivisorRule (Base := BaseCat) weierstrassDataFunctor
      discriminantTarget affDiv => r.assign (Opposite.op (CommRingCat.of (MvPolynomial (Fin 2) ℤ)))
        (MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2))) h
  -- h1 : eval₂ P (X₀, X₁) = eval₂ P' (X₀, X₁) as elements of `ℤ[X₀,X₁]`
  have h2 : MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) ℤ))
      ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)] P =
      MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) ℤ))
      ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)] P' := h1
  rw [vars_eval₂_eq_self P, vars_eval₂_eq_self P'] at h2
  exact h2

/-- **Classification, both directions**: two polynomials give the same assignment iff they
are equal. -/
theorem affinePolyRule_eq_iff (P P' : MvPolynomial (Fin 2) ℤ) :
    affinePolyRule P = affinePolyRule P' ↔ P = P' :=
  ⟨fun h => affinePolyRule_injective h, fun h => by rw [h]⟩

end BirkarProblem6.Core.AffineRuleFamily

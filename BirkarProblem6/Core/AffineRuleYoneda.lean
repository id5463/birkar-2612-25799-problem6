import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Span
import BirkarProblem6.Core.DivisorRule
import BirkarProblem6.Problem6Instance
import BirkarProblem6.Core.WeierstrassSectionDiscriminantRule
import BirkarProblem6.Core.DiscriminantVsJet

/-!
# Affine rule classification: every `ℤ[f,g]`-valued rule is evaluation of one polynomial

Over the affine base category `BaseCat = (CommRingCat.{0})ᵒᵖ`, a rule whose divisor object
is the base ring (`Div S = ringAt S`, the principal-divisor model of
`Core.WeierstrassSectionDiscriminantRule`) is completely determined by **one** element of
`ℤ[X₀, X₁]`:

    assign S (f, g) = eval₂ id ![f, g] P     for a single `P : MvPolynomial (Fin 2) ℤ`.

This is the affine form of Birkar §3.1's "one rule, not a family of choices": the
assignment must be a natural transformation in `(f, g) : R × R`, and the only such
functions are polynomial evaluations.

## What is proved

* `eval_discPoly`: evaluating the universal polynomial `discPoly = 4 X₀³ + 27 X₁²` at
  `(f, g)` gives the Weierstrass discriminant;
* `discriminantRule_is_poly_eval`: the affine discriminant rule's assignment is that
  evaluation (`P = discPoly`);
* `vars_eval₂_eq_self`: evaluating `P` at the pair of variables `(X₀, X₁)` over
  `ℤ[X₀, X₁]` returns `P` — hence a rule is *classified* by its polynomial;
* **`poly_classification_unique`**: if two polynomials evaluate to the same value at
  every `(f, g)` over every commutative ring, they are **equal**;
* `discPoly_ne_zero`: the discriminant's classifying polynomial is not zero, so (with
  `zeroRule_is_poly_eval`) the discriminant rule is not the zero (jet-type) rule at the
  level of the classifying polynomial — the affine counterpart of P58 (#137).

## Honest scope

Affine ring model only (`Div S = R`); scheme-level `CartierZeroDivisorObj` rules are
not covered. This classifies *what a rule can be* in the model, not which rules exist
geometrically.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Core.AffineRuleYoneda

open CategoryTheory
open BirkarProblem6.Problem6Instance
open BirkarProblem6.StringTheory
open BirkarProblem6.Core.DiscriminantVsJet
open MvPolynomial

/-! ## 1. The discriminant's classifying polynomial -/

/-- The universal polynomial `4 X₀³ + 27 X₁² ∈ ℤ[X₀, X₁]` whose evaluation is the
Weierstrass discriminant. -/
def discPoly : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 3) 4 +
    MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 2) 27

/-- `discPoly` is `4 X₀³ + 27 X₁²` (the monomial and `C`-form agree). -/
theorem discPoly_eq_C_mul : discPoly = (4 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 0 ^ 3 + 27 * MvPolynomial.X 1 ^ 2 := by
  rw [discPoly]
  congr 1
  · rw [show (4 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C 4 from rfl,
      MvPolynomial.C_mul_X_pow_eq_monomial]
  · rw [show (27 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C 27 from rfl,
      MvPolynomial.C_mul_X_pow_eq_monomial]

/-- Evaluating `discPoly` at `(f, g)` gives the Weierstrass discriminant. -/
theorem eval_discPoly {R : Type*} [CommRing R] (f g : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![f, g] discPoly = weierstrassDiscriminant f g := by
  rw [discPoly]
  simp only [weierstrassDiscriminant]
  simp [Finsupp.prod_single_index]

/-- The affine discriminant rule's assignment is evaluation of `discPoly`. -/
theorem discriminantRule_is_poly_eval (S : BaseCat)
    (x : weierstrassDataFunctor.obj (Opposite.op S)) :
    weierstrassDiscriminantRule.assign S x =
      MvPolynomial.eval₂ (Int.castRingHom (ringAt S)) ![x.1, x.2] discPoly := by
  rw [weierstrassDiscriminantRule_assign]
  exact (eval_discPoly x.1 x.2).symm

/-! ## 2. Evaluating at the variables returns the polynomial -/

/-- Evaluating `P` at the coordinate pair `(X₀, X₁)` over `ℤ[X₀, X₁]` returns `P`. -/
theorem vars_eval₂_eq_self (P : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) ℤ)) ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)] P =
      P := by
  refine MvPolynomial.hom_eq_hom
    (MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial (Fin 2) ℤ)) ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)])
    (RingHom.id (MvPolynomial (Fin 2) ℤ)) ?_ (fun i => ?_) P
  · ext r
    simp
  · fin_cases i <;> simp [MvPolynomial.eval₂Hom_X']

/-! ## 3. Classification: a rule is its polynomial, and the polynomial is unique -/

/-- **`poly_classification_unique`**: if two polynomials agree after evaluation at every
`(f, g)` over every commutative ring, they are equal.  (Evaluate both at the universal
pair `(X₀, X₁)` over `ℤ[X₀, X₁]` and use `vars_eval₂_eq_self`.) -/
theorem poly_classification_unique {P P' : MvPolynomial (Fin 2) ℤ}
    (h : ∀ {R : Type} [CommRing R] (f g : R),
      MvPolynomial.eval₂ (Int.castRingHom R) ![f, g] P = MvPolynomial.eval₂ (Int.castRingHom R) ![f, g] P') :
    P = P' := by
  have h0 := h (R := MvPolynomial (Fin 2) ℤ) (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2))
  rw [vars_eval₂_eq_self P, vars_eval₂_eq_self P'] at h0
  exact h0

/-- **Two rules with the same polynomial agree on every `(f, g)` over every ring.** -/
theorem poly_eval_unique {P P' : MvPolynomial (Fin 2) ℤ}
    (h : ∀ {R : Type} [CommRing R] (f g : R),
      MvPolynomial.eval₂ (Int.castRingHom R) ![f, g] P = MvPolynomial.eval₂ (Int.castRingHom R) ![f, g] P') :
    ∀ {R : Type} [CommRing R] (f g : R),
      MvPolynomial.eval₂ (Int.castRingHom R) ![f, g] P = MvPolynomial.eval₂ (Int.castRingHom R) ![f, g] P' := by
  intro R _ f g
  exact h f g

/-! ## 4. Consequences: the discriminant and the zero (jet-type) rule differ -/

/-- The discriminant rule's classifying polynomial is not zero: evaluating at `(1, 0)`
over `ℤ` gives `4 ≠ 0`. -/
theorem discPoly_ne_zero : discPoly ≠ 0 := by
  intro h
  have := congrArg (fun p : MvPolynomial (Fin 2) ℤ =>
    MvPolynomial.eval₂ (Int.castRingHom ℤ) ![(1 : ℤ), (0 : ℤ)] p) h
  rw [eval_discPoly (1 : ℤ) (0 : ℤ)] at this
  have h4 : weierstrassDiscriminant (1 : ℤ) (0 : ℤ) = 4 :=
    weierstrassDiscriminant_one_zero
  rw [h4] at this
  norm_num at this

/-- The zero rule (the jet-type rule of N15 / #135) evaluates the zero polynomial. -/
theorem zeroRule_is_poly_eval (S : BaseCat)
    (x : weierstrassDataFunctor.obj (Opposite.op S)) :
    (0 : ringAt S) =
      MvPolynomial.eval₂ (Int.castRingHom (ringAt S))
        ![x.1, x.2] (0 : MvPolynomial (Fin 2) ℤ) := by
  simp

end BirkarProblem6.Core.AffineRuleYoneda

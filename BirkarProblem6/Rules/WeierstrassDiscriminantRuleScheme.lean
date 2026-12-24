import Mathlib
import BirkarProblem6.Rules.CartierDivisorRuleInstance

/-!
# The scheme-level universal discriminant rule

`weierstrassDiscriminantDivisorObj` (`Rules/CartierDivisorRuleInstance.lean`) is the
Cartier zero-locus divisor `Z(4 f³ + 27 g²) ↪ Spec ℤ[f, g] ⟶ Spec ℤ`, proven to be a
genuine Aglib `IsRelativeEffectiveCartier` divisor over `Spec ℤ`.

Feeding it to `cartierZeroRuleOfUniversal` turns it into a scheme-level
`PseudoFunctorialDivisorRule` on the full category `Scheme.{u}`, whose base functors are
`F = S' = yoneda.obj (Spec ℤ)`:

* `divPullback g D = D.pullback g` (pullback of the divisor along any `g : T ⟶ S`),
* `assign S x = weierstrassDiscriminantDivisorObj.pullback x` for any `x : S ⟶ Spec ℤ`,
* `assign_baseChange` is `CartierZeroDivisorObj.pullbackCompIso`,
* `toNatTrans = 𝟙 (yoneda.obj (Spec ℤ))`.

This is the scheme-level counterpart of the affine rule `Problem6Instance.
weierstrassDiscriminantRule` (`assign (f, g) = Δ(f, g)`): there the discriminant is a
ring element, here it is a relative effective Cartier divisor object in
`CartierZeroDivisorObj : Scheme.{u} → Type (u + 1)`.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Rules

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme
open BirkarProblem6.Core

universe u

/-- The scheme-level `PseudoFunctorialDivisorRule` given by the universal Weierstrass
discriminant divisor `Z(4 f³ + 27 g²)`, over the base `Spec ℤ` of its universal family. -/
noncomputable def weierstrassDiscriminantRuleScheme :
    PseudoFunctorialDivisorRule.{u + 1, u, u, u + 1, u}
      (yoneda.obj (Spec (CommRingCat.of ZUniv.{u})))
      (yoneda.obj (Spec (CommRingCat.of ZUniv.{u})))
      CartierZeroDivisorObj :=
  cartierZeroRuleOfUniversal weierstrassDiscriminantDivisorObj.{u}

/-- Its induced natural transformation is the identity on `yoneda.obj (Spec ℤ)`. -/
theorem weierstrassDiscriminantRuleScheme_toNatTrans :
    (weierstrassDiscriminantRuleScheme.{u}).toNatTrans =
      𝟙 (yoneda.obj (Spec (CommRingCat.of ZUniv.{u}))) :=
  cartierZeroRuleOfUniversal_toNatTrans weierstrassDiscriminantDivisorObj.{u}

/-- The assignment of `weierstrassDiscriminantRuleScheme` is the pullback of the universal
discriminant divisor along `x : S ⟶ Spec ℤ`. -/
theorem weierstrassDiscriminantRuleScheme_assign (S : Scheme.{u})
    (x : (yoneda.obj (Spec (CommRingCat.of ZUniv.{u}))).obj (Opposite.op S)) :
    (weierstrassDiscriminantRuleScheme.{u}).assign S x =
      weierstrassDiscriminantDivisorObj.{u}.pullback x := rfl

/-- Base-change compatibility of the scheme-level discriminant rule, spelled out through
the rule's own `divPullback` (which is the pullback of the discriminant divisor object):
the transported divisor is canonically isomorphic to the pulled-back one. -/
theorem weierstrassDiscriminantRuleScheme_baseChange {S T : Scheme.{u}}
    (g : T ⟶ S) (x : (yoneda.obj (Spec (CommRingCat.of ZUniv.{u}))).obj (Opposite.op S)) :
    (weierstrassDiscriminantRuleScheme.{u}).DivIso
      ((weierstrassDiscriminantRuleScheme.{u}).assign T
        ((yoneda.obj (Spec (CommRingCat.of ZUniv.{u}))).map g.op x))
      ((weierstrassDiscriminantRuleScheme.{u}).divPullback g
        ((weierstrassDiscriminantRuleScheme.{u}).assign S x)) :=
  (weierstrassDiscriminantRuleScheme.{u}).assign_baseChange g x

end BirkarProblem6.Rules

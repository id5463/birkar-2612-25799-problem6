import Mathlib
import Aglib.AlgebraicGeometry.IdealSheaf.Cartier.Product
import BirkarProblem6.Rules.WeierstrassInfinitySectionRankOne
import BirkarProblem6.Rules.WeierstrassInfinitySectionRule
import BirkarProblem6.Rules.WeierstrassSectionDiscriminantRuleScheme

/-!
# The section rules with the input discharged

`Rules.WeierstrassInfinitySectionRule.weierstrassInfinitySectionRule` and
`Rules.WeierstrassSectionDiscriminantRuleScheme.weierstrassWeightedSectionRule` take the
property `InfinitySectionCartierInput` as an input.  That input is now a theorem
(`Rules.infinitySectionCartierInput_of_std`, PR #38), so these two rules become
unconditional modulo Aglib's standard `Scheme.Hom.SmoothRelativeDivisorIdeal` (Stacks 0B9D):
see `weierstrassInfinitySectionRuleOfStd` and `weierstrassWeightedSectionRuleOfStd`.

Remaining interface: a *general* addition of two `CartierZeroDivisorObj` on a common ambient
scheme.  Aglib supplies the ingredients: `Cartier.cartierIdealTensorProduct` identifies the
tensor of two actual Cartier ideal modules with the ideal module of the product
`i.ker * j.ker` of the kernel ideal-sheaf data, and `Cartier.cartierSumIdealEqualsUnion`
identifies the product with the intersection when the intersection is Cartier.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Rules

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom
open BirkarProblem6.Core
open WeierstrassCurve.Projective

universe u

/-! ## The section rules with `InfinitySectionCartierInput` discharged -/

/-- The scheme-level zero-section rule, conditional only on Aglib's
`SmoothRelativeDivisorIdeal`. -/
noncomputable def weierstrassInfinitySectionRuleOfStd
    (hstd : Scheme.Hom.SmoothRelativeDivisorIdeal.{u})
    [(idealModule (infinitySection weierstrassUniversalCurve)).IsQuasicoherent] :
    PseudoFunctorialDivisorRule.{u + 1, u, u, u + 1, u}
      (yoneda.obj weierstrassParamScheme.{u})
      (yoneda.obj discriminantParamScheme.{u})
      CartierZeroDivisorObj :=
  weierstrassInfinitySectionRule (infinitySectionCartierInput_of_std hstd)

/-- The weighted `k σ` rule, conditional only on Aglib's `SmoothRelativeDivisorIdeal`. -/
noncomputable def weierstrassWeightedSectionRuleOfStd
    (hstd : Scheme.Hom.SmoothRelativeDivisorIdeal.{u}) (k : ℤ)
    [(idealModule (infinitySection weierstrassUniversalCurve)).IsQuasicoherent] :
    PseudoFunctorialDivisorRule.{u + 1, u, u, u + 1, u}
      (yoneda.obj weierstrassParamScheme.{u})
      (yoneda.obj discriminantParamScheme.{u})
      SecDiscDiv :=
  weierstrassWeightedSectionRule (infinitySectionCartierInput_of_std hstd) k

/-- The induced natural transformation of the discharged zero-section rule is
`yoneda.map weierstrassDiscriminantHom`. -/
theorem weierstrassInfinitySectionRuleOfStd_toNatTrans
    (hstd : Scheme.Hom.SmoothRelativeDivisorIdeal.{u})
    [(idealModule (infinitySection weierstrassUniversalCurve)).IsQuasicoherent] :
    (weierstrassInfinitySectionRuleOfStd hstd).toNatTrans =
      yoneda.map weierstrassDiscriminantHom.{u} :=
  rfl

/-- The induced natural transformation of the discharged weighted rule is
`yoneda.map weierstrassDiscriminantHom`. -/
theorem weierstrassWeightedSectionRuleOfStd_toNatTrans
    (hstd : Scheme.Hom.SmoothRelativeDivisorIdeal.{u}) (k : ℤ)
    [(idealModule (infinitySection weierstrassUniversalCurve)).IsQuasicoherent] :
    (weierstrassWeightedSectionRuleOfStd hstd k).toNatTrans =
      yoneda.map weierstrassDiscriminantHom.{u} :=
  rfl

end BirkarProblem6.Rules

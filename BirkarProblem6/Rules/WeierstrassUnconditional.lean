import Mathlib
import Aglib.AlgebraicGeometry.EffectiveCartierDivisor.Smooth.Ideal
import BirkarProblem6.Rules.WeierstrassInfinitySectionCartier
import BirkarProblem6.Rules.WeierstrassInfinitySectionRankOne
import BirkarProblem6.Rules.WeierstrassInfinitySectionRule
import BirkarProblem6.Rules.WeierstrassSectionDiscriminantRuleFull
import BirkarProblem6.Rules.WeierstrassSectionRuleOfStd

/-!
# The unconditional section–discriminant rule

Aglib's `Scheme.Hom.idealModule_isLocallyRankOne_of_smooth_of_finite_flat` proves, for every
smooth relative curve `p` and every closed immersion `i` with finite flat finitely presented
composite, that `idealModule i` is locally free of rank one.  That statement has exactly the
shape of the input proposition `Scheme.Hom.SmoothRelativeDivisorIdeal`, so it supplies that
input unconditionally:

`theorem smoothRelativeDivisorIdeal : Scheme.Hom.SmoothRelativeDivisorIdeal.{u}`.

Consequently every conditional result of layer 2 becomes unconditional:

* `infinitySection_idealModule_isLocallyRankOneNoInput` — the zero section of a Weierstrass
  cubic has locally free rank-one ideal module on all of `scheme W`;
* `infinitySectionCartierInput` — the (former) input `InfinitySectionCartierInput` is proved;
* `infinitySmoothSection_isRelativeEffectiveCartierNoInput` — the lifted zero section is a
  relative effective Cartier divisor on the smooth infinity chart;
* `weierstrassInfinitySectionRuleNoInput`, `weierstrassWeightedSectionRuleNoInput`,
  `weierstrassChartSectionRuleNoInput`, `weierstrassSectionDiscriminantRuleFullNoInput` —
  the scheme-level `σ`, `k σ`, chart-`σ` and full `k σ + p π^* Δ` rules without any
  Cartier-property hypothesis.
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

variable {R : Type u} [CommRing R]

/-! ## The Aglib input, discharged -/

/-- Aglib's smooth-relative-curve ideal theorem supplies the input
`Scheme.Hom.SmoothRelativeDivisorIdeal` unconditionally. -/
theorem smoothRelativeDivisorIdeal : Scheme.Hom.SmoothRelativeDivisorIdeal.{u} :=
  Scheme.Hom.idealModule_isLocallyRankOne_of_smooth_of_finite_flat.{u}

/-- The former input `InfinitySectionCartierInput` holds unconditionally. -/
theorem infinitySectionCartierInput : InfinitySectionCartierInput.{u} :=
  infinitySectionCartierInput_of_std smoothRelativeDivisorIdeal

/-- The zero-section ideal module of a Weierstrass cubic is locally free of rank one on all of
`scheme W`, unconditionally. -/
theorem infinitySection_idealModule_isLocallyRankOneNoInput (W : WeierstrassCurve R) :
    Scheme.Modules.Invertible.IsLocallyRankOne (scheme W) (idealModule (infinitySection W)) :=
  infinitySection_idealModule_isLocallyRankOne smoothRelativeDivisorIdeal W

/-- The lifted zero section is a relative effective Cartier divisor on the smooth infinity
chart, unconditionally. -/
theorem infinitySmoothSection_isRelativeEffectiveCartierNoInput (W : WeierstrassCurve R) :
    Scheme.Hom.IsRelativeEffectiveCartier (infinitySmoothSection W)
      (infinitySmoothChart W ≫ structureMap W) :=
  infinitySmoothSection_isRelativeEffectiveCartier smoothRelativeDivisorIdeal W

/-! ## The rules without any Cartier-property hypothesis -/

/-- The scheme-level zero-section rule, unconditional. -/
noncomputable def weierstrassInfinitySectionRuleNoInput
    [(idealModule (infinitySection weierstrassUniversalCurve)).IsQuasicoherent] :
    PseudoFunctorialDivisorRule.{u + 1, u, u, u + 1, u}
      (yoneda.obj weierstrassParamScheme.{u})
      (yoneda.obj discriminantParamScheme.{u})
      CartierZeroDivisorObj :=
  weierstrassInfinitySectionRule infinitySectionCartierInput

/-- The weighted `k σ` rule, unconditional. -/
noncomputable def weierstrassWeightedSectionRuleNoInput (k : ℤ)
    [(idealModule (infinitySection weierstrassUniversalCurve)).IsQuasicoherent] :
    PseudoFunctorialDivisorRule.{u + 1, u, u, u + 1, u}
      (yoneda.obj weierstrassParamScheme.{u})
      (yoneda.obj discriminantParamScheme.{u})
      SecDiscDiv :=
  weierstrassWeightedSectionRule infinitySectionCartierInput k

/-- The chart zero-section rule, unconditional. -/
noncomputable def weierstrassChartSectionRuleNoInput
    [(idealModule (infinitySmoothSection weierstrassUniversalCurve)).IsQuasicoherent] :
    PseudoFunctorialDivisorRule.{u + 1, u, u, u + 1, u}
      (yoneda.obj weierstrassParamScheme.{u})
      (yoneda.obj discriminantParamScheme.{u})
      CartierZeroDivisorObj :=
  weierstrassChartSectionRule smoothRelativeDivisorIdeal

/-- The full scheme-level rule `k σ + p π^* Δ`, unconditional. -/
noncomputable def weierstrassSectionDiscriminantRuleFullNoInput (k p : ℤ)
    [(idealModule (infinitySmoothSection weierstrassUniversalCurve)).IsQuasicoherent] :
    PseudoFunctorialDivisorRule.{u + 1, u, u, u + 1, u}
      (yoneda.obj weierstrassParamScheme.{u})
      (yoneda.obj discriminantParamScheme.{u})
      SecDiscPair :=
  weierstrassSectionDiscriminantRuleFull smoothRelativeDivisorIdeal k p

/-- The induced natural transformation of the unconditional zero-section rule is
`yoneda.map weierstrassDiscriminantHom`. -/
theorem weierstrassInfinitySectionRuleNoInput_toNatTrans
    [(idealModule (infinitySection weierstrassUniversalCurve)).IsQuasicoherent] :
    (weierstrassInfinitySectionRuleNoInput).toNatTrans =
      yoneda.map weierstrassDiscriminantHom.{u} :=
  rfl

/-- The induced natural transformation of the unconditional full rule is
`yoneda.map weierstrassDiscriminantHom`. -/
theorem weierstrassSectionDiscriminantRuleFullNoInput_toNatTrans (k p : ℤ)
    [(idealModule (infinitySmoothSection weierstrassUniversalCurve)).IsQuasicoherent] :
    (weierstrassSectionDiscriminantRuleFullNoInput k p).toNatTrans =
      yoneda.map weierstrassDiscriminantHom.{u} :=
  rfl

end BirkarProblem6.Rules

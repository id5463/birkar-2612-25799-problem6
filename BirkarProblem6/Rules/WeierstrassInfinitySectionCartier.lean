import Mathlib
import Aglib.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
import Aglib.AlgebraicGeometry.EffectiveCartierDivisor.Relative.GraphIdeal
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.SmoothLoci
import BirkarProblem6.Rules.CartierDivisorRuleInstance
import BirkarProblem6.Rules.WeierstrassInfinitySectionChartInput
import BirkarProblem6.Rules.WeierstrassInfinitySectionRule

/-!
# The zero section on the smooth infinity chart as a relative effective Cartier divisor

This module discharges the *assumed* input `Rules.InfinitySectionCartierInput` at the level
of the smooth infinity chart `infinitySmoothChart W`, using only Aglib's standard `Prop`
input `Scheme.Hom.SmoothRelativeDivisorIdeal` (Stacks Project 0B9D):

* `infinitySmoothSection_isClosedImmersion` — the lifted zero section
  `infinitySmoothSection W : Spec R ⟶ Spec (infinitySmoothRing W)` is a closed immersion
  (it is a section of `infinitySmoothChart W ≫ structureMap W`, so its composite with that
  morphism is the identity; `IsClosedImmersion.of_comp`);
* `infinitySmoothSection_isRelativeEffectiveCartier` — it is a *relative effective Cartier*
  divisor for `infinitySmoothChart W ≫ structureMap W`: closed immersion (proved above),
  ideal module locally rank one (`chartSectionInput_of_std hstd`), and flatness for free
  because the composite is the identity;
* `weierstrassChartSectionDivisorObj` / `...ObjUniv` — the corresponding
  `CartierZeroDivisorObj` (over `Spec R`, and over `weierstrassParamScheme` for the
  universal Weierstrass curve);
* `weierstrassChartSectionRule` — the scheme-level `PseudoFunctorialDivisorRule` with the
  zero-section divisor as assignment, now conditional only on Aglib's
  `SmoothRelativeDivisorIdeal`.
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

/-! ## Closed immersion and relative effective Cartier property on the chart -/

/-- The lifted zero section on the smooth infinity chart is a closed immersion. -/
theorem infinitySmoothSection_isClosedImmersion (W : WeierstrassCurve R) :
    IsClosedImmersion (infinitySmoothSection W) := by
  haveI : IsClosedImmersion
      (infinitySmoothSection W ≫ infinitySmoothChart W ≫ structureMap W) := by
    rw [infinitySmoothSection_structure (W := W)]
    infer_instance
  exact IsClosedImmersion.of_comp (infinitySmoothSection W)
    (infinitySmoothChart W ≫ structureMap W)

/-- The lifted zero section is a relative effective Cartier divisor for
`infinitySmoothChart W ≫ structureMap W`, granted Aglib's smooth-relative-curve section
ideal input `SmoothRelativeDivisorIdeal`. -/
theorem infinitySmoothSection_isRelativeEffectiveCartier
    (hstd : Scheme.Hom.SmoothRelativeDivisorIdeal.{u}) (W : WeierstrassCurve R) :
    Scheme.Hom.IsRelativeEffectiveCartier (infinitySmoothSection W)
      (infinitySmoothChart W ≫ structureMap W) where
  isClosedImmersion := infinitySmoothSection_isClosedImmersion W
  isLocallyRankOne := (chartSectionInput_of_std hstd) R W
  flat := by
    rw [infinitySmoothSection_structure (W := W)]
    infer_instance

/-! ## The chart zero-section divisor object -/

/-- The zero-section divisor on the smooth infinity chart, as a `CartierZeroDivisorObj`
over `Spec R`. -/
noncomputable def weierstrassChartSectionDivisorObj
    (hstd : Scheme.Hom.SmoothRelativeDivisorIdeal.{u}) (W : WeierstrassCurve R)
    [(idealModule (infinitySmoothSection W)).IsQuasicoherent] :
    CartierZeroDivisorObj (Spec (.of R)) :=
  CartierZeroDivisorObj.ofIsRelativeEffectiveCartier
    (infinitySmoothChart W ≫ structureMap W) (infinitySmoothSection W)
    (infinitySmoothSection_isRelativeEffectiveCartier hstd W)

/-- The chart zero-section divisor of the universal Weierstrass cubic, over the parameter
scheme `Spec ℤ[f, g]`. -/
noncomputable def weierstrassChartSectionDivisorObjUniv
    (hstd : Scheme.Hom.SmoothRelativeDivisorIdeal.{u})
    [(idealModule (infinitySmoothSection weierstrassUniversalCurve)).IsQuasicoherent] :
    CartierZeroDivisorObj weierstrassParamScheme.{u} :=
  weierstrassChartSectionDivisorObj hstd (R := weierstrassCoeffRing.{u})
    weierstrassUniversalCurve

/-! ## The scheme-level chart zero-section rule -/

/-- The scheme-level `PseudoFunctorialDivisorRule` assigning the pulled-back chart
zero-section divisor, conditional only on Aglib's `SmoothRelativeDivisorIdeal`. -/
noncomputable def weierstrassChartSectionRule
    (hstd : Scheme.Hom.SmoothRelativeDivisorIdeal.{u})
    [(idealModule (infinitySmoothSection weierstrassUniversalCurve)).IsQuasicoherent] :
    PseudoFunctorialDivisorRule.{u + 1, u, u, u + 1, u}
      (yoneda.obj weierstrassParamScheme.{u})
      (yoneda.obj discriminantParamScheme.{u})
      CartierZeroDivisorObj where
  DivIso := CartierZeroDivisorIso
  divIsoRefl := CartierZeroDivisorIso.refl
  divIsoSymm := CartierZeroDivisorIso.symm
  divIsoTrans := CartierZeroDivisorIso.trans
  divPullback g D := D.pullback g
  divPullbackId := CartierZeroDivisorObj.pullbackIdIso
  divPullbackComp := CartierZeroDivisorObj.pullbackCompIso
  divPullbackMapIso := by
    intro S T g D₁ D₂ α
    exact CartierZeroDivisorObj.pullbackMapIso g α
  smmObj x D :=
    Nonempty (CartierZeroDivisorIso D ((weierstrassChartSectionDivisorObjUniv hstd).pullback x))
  smmObj_of_iso := by
    intro S x D₁ D₂ α ⟨β⟩
    exact ⟨α.symm.trans β⟩
  toSMM x _ _ := x ≫ weierstrassDiscriminantHom.{u}
  toSMM_congr := by
    intro S x D₁ D₂ _ _ _
    rfl
  toSMM_map := by
    intro S T g x D _ _
    change g ≫ (x ≫ weierstrassDiscriminantHom.{u}) =
      (g ≫ x) ≫ weierstrassDiscriminantHom.{u}
    exact (Category.assoc _ _ _).symm
  assign S x := (weierstrassChartSectionDivisorObjUniv hstd).pullback x
  assign_smm S x := ⟨CartierZeroDivisorIso.refl _⟩
  assign_baseChange g x := (weierstrassChartSectionDivisorObjUniv hstd).pullbackCompIso g x

/-- The induced natural transformation of the chart zero-section rule is
`yoneda.map weierstrassDiscriminantHom`. -/
theorem weierstrassChartSectionRule_toNatTrans
    (hstd : Scheme.Hom.SmoothRelativeDivisorIdeal.{u})
    [(idealModule (infinitySmoothSection weierstrassUniversalCurve)).IsQuasicoherent] :
    (weierstrassChartSectionRule hstd).toNatTrans =
      yoneda.map weierstrassDiscriminantHom.{u} :=
  rfl

end BirkarProblem6.Rules

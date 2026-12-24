import Mathlib
import Aglib.AlgebraicGeometry.IdealSheaf.BaseChange.FlatMorphism
import Aglib.AlgebraicGeometry.Modules.Invertible.Locus
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.SmoothLoci
import BirkarProblem6.Rules.WeierstrassInfinitySectionCartier
import BirkarProblem6.Rules.WeierstrassInfinitySectionChartInput

/-!
# Pulling the zero-section ideal back to the smooth infinity chart

The zero section `σ = infinitySection W` of a Weierstrass cubic is the composite
`infinitySmoothSection W ≫ infinitySmoothChart W` of its lift to the smooth infinity chart
and the chart open immersion.  Because `infinitySmoothChart W` is an open immersion (hence
mono and flat) and `infinitySection W` is a closed immersion (hence affine), the cartesian
square

    Spec R  --infinitySmoothSection W-->  Spec (infinitySmoothRing W)
      | 𝟙                                            | infinitySmoothChart W
    Spec R  ---- infinitySection W ---->  scheme W

has a pullback map on ideal modules which is an isomorphism:

`(infinitySmoothChart W) * (idealModule (infinitySection W)) ≅ idealModule (infinitySmoothSection W)`.

This yields the pointwise rank-one statement `IsLocallyRankOneAt` for points in the image of
the chart, starting from the chart input `ChartSectionInput` (Aglib's
`SmoothRelativeDivisorIdeal`).
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Rules

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom
open WeierstrassCurve.Projective
open AlgebraicGeometry.Scheme.Modules.Invertible

universe u

variable {R : Type u} [CommRing R]

/-- The zero section is an affine morphism (it is a closed immersion). -/
theorem infinitySection_isAffineHom (W : WeierstrassCurve R) :
    IsAffineHom (infinitySection W) := by
  haveI : IsClosedImmersion (infinitySection W) :=
    weierstrassInfinitySection_isClosedImmersion W
  infer_instance

/-- The square of the zero section and its lift to the smooth infinity chart is cartesian:
the top horizontal arrow is an identity and the bottom arrow is an open immersion (mono). -/
theorem infinitySection_chart_isPullback (W : WeierstrassCurve R) :
    IsPullback (𝟙 (Spec (.of R))) (infinitySmoothSection W) (infinitySection W)
      (infinitySmoothChart W) := by
  haveI : Mono (infinitySmoothChart W) := inferInstance
  refine IsPullback.of_horiz_isIso_mono ⟨?_⟩
  rw [Category.id_comp, infinitySmoothSection_chart]

/-- **Pullback of the zero-section ideal module to the chart.** The pullback of
`idealModule (infinitySection W)` along the chart open immersion is canonically isomorphic to
`idealModule (infinitySmoothSection W)`. -/
def infinitySection_chart_pullback_idealModule_iso (W : WeierstrassCurve R) :
    (Scheme.Modules.pullback (infinitySmoothChart W)).obj (idealModule (infinitySection W))
      ≅ idealModule (infinitySmoothSection W) := by
  haveI : IsAffineHom (infinitySection W) := infinitySection_isAffineHom W
  haveI : Flat (infinitySmoothChart W) := inferInstance
  have h : (𝟙 (Spec (.of R))) ≫ infinitySection W =
      infinitySmoothSection W ≫ infinitySmoothChart W := by
    rw [Category.id_comp, infinitySmoothSection_chart]
  have H : IsPullback (𝟙 (Spec (.of R))) (infinitySmoothSection W) (infinitySection W)
      (infinitySmoothChart W) := infinitySection_chart_isPullback W
  haveI : IsIso (Scheme.Hom.idealPullbackMap (infinitySection W) (infinitySmoothSection W)
      (infinitySmoothChart W) (𝟙 (Spec (.of R))) h) :=
    Scheme.Hom.idealPullbackMap_isIso_of_flat (i := infinitySection W)
      (b := infinitySmoothChart W) (infinitySmoothSection W) (𝟙 (Spec (.of R))) h H
  exact asIso (Scheme.Hom.idealPullbackMap (infinitySection W) (infinitySmoothSection W)
    (infinitySmoothChart W) (𝟙 (Spec (.of R))) h)

/-- **Pointwise rank one inside the chart.** Every point in the image of the smooth infinity
chart is a rank-one point of `idealModule (infinitySection W)`, granted Aglib's
`SmoothRelativeDivisorIdeal`. -/
theorem infinitySection_isLocallyRankOneAt_of_mem_chartRange
    (hstd : Scheme.Hom.SmoothRelativeDivisorIdeal.{u}) (W : WeierstrassCurve R)
    (x : scheme W) (hx : x ∈ Set.range (infinitySmoothChart W)) :
    Scheme.Modules.Invertible.IsLocallyRankOneAt (idealModule (infinitySection W)) x := by
  obtain ⟨y, rfl⟩ := hx
  have : IsOpenImmersion (infinitySmoothChart W) := inferInstance
  refine ⟨Spec (.of (infinitySmoothRing W)), infinitySmoothChart W, inferInstance, ?_, ?_⟩
  · exact ⟨y, rfl⟩
  · have e := infinitySection_chart_pullback_idealModule_iso W
    exact isLocallyRankOne_of_iso _ e.symm ((chartSectionInput_of_std hstd) R W)

end BirkarProblem6.Rules

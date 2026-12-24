import Mathlib
import Aglib.AlgebraicGeometry.EffectiveCartierDivisor.Relative.GraphIdeal
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.SmoothLoci

/-!
# The chart input for the zero-section Cartier property

Reduction of `Rules.InfinitySectionCartierInput` (the ideal module of the zero section
`σ = infinitySection W` is locally free of rank one) to Aglib's smooth-relative-curve
section theorem `Scheme.Hom.sectionIdeal_isLocallyRankOne` applied on the smooth
infinity chart `infinitySmoothChart W` (Aglib `Weierstrass/SmoothLoci.lean`).

* `ChartSectionInput` — the rank-one statement on the chart
  `Spec (infinitySmoothRing W) ⟶ scheme W`, for every Weierstrass curve `W : WeierstrassCurve R`.
* `chartSectionInput_of_std` — that statement follows from Aglib's standard input
  `SmoothRelativeDivisorIdeal` (Stacks 0B9D) via `sectionIdeal_isLocallyRankOne`, using the
  chart smoothness instance `SmoothOfRelativeDimension 1 (infinitySmoothChart W ≫ structureMap W)`
  and the chart-section identity `infinitySmoothSection_structure`.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Rules

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom
open WeierstrassCurve.Projective

universe u

/-- **Chart input.** On the smooth infinity chart `Spec (infinitySmoothRing W)`, the ideal
module of the lifted zero section `infinitySmoothSection W` is locally free of rank one. -/
def ChartSectionInput : Prop :=
  ∀ (R : Type u) [CommRing R] (W : WeierstrassCurve R),
    Scheme.Modules.Invertible.IsLocallyRankOne
      (Spec (.of (infinitySmoothRing W))) (idealModule (infinitySmoothSection W))

/-- **Reduction.** Aglib's `SmoothRelativeDivisorIdeal` (Stacks Project 0B9D, kept there as a
`Prop` input) implies the chart-level rank-one statement: apply
`sectionIdeal_isLocallyRankOne` to the smooth relative curve
`infinitySmoothChart W ≫ structureMap W : Spec (infinitySmoothRing W) ⟶ Spec R`
with the section `infinitySmoothSection W`. -/
theorem chartSectionInput_of_std (hstd : Scheme.Hom.SmoothRelativeDivisorIdeal.{u}) :
    ChartSectionInput.{u} := by
  intro R _ W
  haveI : SmoothOfRelativeDimension 1 (infinitySmoothChart W ≫ structureMap W) := inferInstance
  haveI : IsSeparated (infinitySmoothChart W ≫ structureMap W) := inferInstance
  exact Scheme.Hom.sectionIdeal_isLocallyRankOne hstd
    (infinitySmoothChart W ≫ structureMap W) (infinitySmoothSection W)
    (infinitySmoothSection_structure W)

end BirkarProblem6.Rules

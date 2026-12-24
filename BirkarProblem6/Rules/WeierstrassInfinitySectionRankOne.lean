import Mathlib
import Aglib.AlgebraicGeometry.IdealSheaf.Cartier.Clopen
import BirkarProblem6.Rules.WeierstrassInfinitySectionCartier
import BirkarProblem6.Rules.WeierstrassInfinitySectionChartInput
import BirkarProblem6.Rules.WeierstrassInfinitySectionDivisor
import BirkarProblem6.Rules.WeierstrassInfinitySectionPullback

/-!
# The zero-section ideal module is locally free of rank one (on all of `scheme W`)

This closes the last gap of layer 2: `Rules.InfinitySectionCartierInput` is proved from
Aglib's standard input `Scheme.Hom.SmoothRelativeDivisorIdeal`.

The proof follows the pattern of Aglib's `isEffectiveCartier_comp_clopen`: cover
`scheme W` by the two opens

* `infinitySmoothOpen W` (the smooth infinity chart `(infinitySmoothChart W).opensRange`),
  where the ideal module is locally rank one by `chartSectionInput_of_std`, pulled back
  along the chart (`idealModulePullbackFactor`, `restrictOpensRangeIso`);
* the complement of the zero section, where the ideal module is the unit ideal, hence a
  unit line bundle (`idealModulePullbackIsoOfDisjoint`, `UnitPower.unitLineBundle`).

Then `isLocallyRankOne_of_cover_restrict` assembles the two pieces.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Rules

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.Invertible
open WeierstrassCurve.Projective

universe u

variable {R : Type u} [CommRing R]

/-- **The zero-section ideal module is locally free of rank one.** -/
theorem infinitySection_idealModule_isLocallyRankOne
    (hstd : Scheme.Hom.SmoothRelativeDivisorIdeal.{u}) (W : WeierstrassCurve R) :
    Scheme.Modules.Invertible.IsLocallyRankOne (scheme W) (idealModule (infinitySection W)) := by
  haveI : IsClosedImmersion (infinitySection W) :=
    weierstrassInfinitySection_isClosedImmersion W
  let M := idealModule (infinitySection W)
  let C : (scheme W).Opens :=
    ⟨(Set.range (infinitySection W))ᶜ,
      (infinitySection W).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let V : ULift.{u} Bool → (scheme W).Opens := fun b =>
    if b.down then infinitySmoothOpen W else C
  have hV : TopologicalSpace.IsOpenCover V := by
    apply top_le_iff.mp
    intro x _
    by_cases hx : x ∈ Set.range (infinitySmoothChart W)
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨true⟩, by simpa [V] using hx⟩
    · have hsub := infinitySection_range_subset_smoothOpen W
      have hx' : x ∉ Set.range (infinitySection W) := fun h => hx (hsub h)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨false⟩, by simpa [V, C] using hx'⟩
  refine isLocallyRankOne_of_cover_restrict M V hV ?_
  rintro ⟨b⟩
  cases b with
  | false =>
    -- complement of the zero section: the ideal module is the unit ideal
    change IsLocallyRankOne C.toScheme (M.restrict C.ι)
    have hd : Disjoint (Set.range (infinitySection W)) (Set.range C.ι) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨d, rfl⟩ hd
      rw [Scheme.Opens.range_ι] at hd
      exact hd ⟨d, rfl⟩
    have hW := isLocallyRankOne_of_iso C.toScheme
      (idealModulePullbackIsoOfDisjoint (infinitySection W) C.ι hd).symm
      (UnitPower.unitLineBundle C.toScheme).property
    exact isLocallyRankOne_of_iso _ ((restrictFunctorIsoPullback C.ι).app M).symm hW
  | true =>
    -- the smooth infinity chart: rank one by the chart input
    change IsLocallyRankOne (infinitySmoothChart W).opensRange.toScheme
      (M.restrict (infinitySmoothChart W).opensRange.ι)
    have he := idealModulePullbackFactor (infinitySmoothSection W) (infinitySmoothChart W)
    rw [infinitySmoothSection_chart] at he
    have hU := isLocallyRankOne_of_iso (Spec (.of (infinitySmoothRing W))) he.symm
      ((chartSectionInput_of_std hstd) R W)
    exact isLocallyRankOne_of_iso _
      (restrictOpensRangeIso (infinitySmoothChart W) M).symm
      (pullback_locallyRankOne (infinitySmoothChart W).isoOpensRange.inv _ hU)

/-- **The assumed input, now a theorem.** `InfinitySectionCartierInput` holds, granted Aglib's
`SmoothRelativeDivisorIdeal`. -/
theorem infinitySectionCartierInput_of_std (hstd : Scheme.Hom.SmoothRelativeDivisorIdeal.{u}) :
    InfinitySectionCartierInput.{u} := fun R _ W =>
  infinitySection_idealModule_isLocallyRankOne hstd W

end BirkarProblem6.Rules

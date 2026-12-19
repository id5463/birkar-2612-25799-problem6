import Mathlib
import BirkarProblem6.Vendor.LogPairs

/-!
# A concrete `NormalVariety` witness: `Spec ℂ` (n = 0)

To show the ported `LogPairs` definitions (`NormalVariety`, `LogPair`, `IsKlt`,
...) are not vacuous, we build the 0-dimensional normal variety `Spec ℂ`.

We use the general principle that on a scheme over a field every point is
generic for its closure component (here: `Spec ℂ` is a one-point space).
-/

namespace BirkarProblem6.Vendor.LogPairsWitness

open BirkarProblem6.Vendor.LogPairs
open _root_.CategoryTheory _root_.AlgebraicGeometry

noncomputable section

/-- The base scheme `Spec ℂ` as an object of `Over (Spec ℂ)` via the identity. -/
abbrev specC : Over (Spec (CommRingCat.of (ℂ))) :=
  Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))

/-- `Spec ℂ` is integral. -/
instance isIntegral_specC : IsIntegral specC.left := by
  change IsIntegral (Spec (CommRingCat.of ℂ))
  infer_instance

/-- `Spec ℂ` is a one-point space. -/
instance subsingleton_specC : Subsingleton (specC.left : Type) := by
  change Subsingleton (PrimeSpectrum ℂ)
  haveI : Nontrivial ℂ := inferInstance
  haveI : IsDomain ℂ := inferInstance
  haveI : Ring.KrullDimLE 0 ℂ := ⟨le_of_eq (ringKrullDim_eq_zero_of_field ℂ)⟩
  haveI : IsLocalRing ℂ := inferInstance
  haveI : Unique (PrimeSpectrum ℂ) := PrimeSpectrum.unique_of_ringKrullDimLE_zero
  infer_instance

/-- On `Spec ℂ` (a one-point space), every point's closure is everything, so
its stalk is a field. -/
theorem isField_stalk_specC (x : specC.left) :
    IsField (specC.left.presheaf.stalk x) := by
  haveI : Subsingleton (specC.left : Type) := subsingleton_specC
  refine isField_stalk_of_closure_mem_irreducibleComponents (X := specC.left) x ?_
  have h : ({x} : Set (specC.left : Type)) = Set.univ :=
    Subsingleton.eq_univ_of_nonempty ⟨x, rfl⟩
  rw [h, closure_univ, irreducibleComponents_eq_singleton]
  exact Set.mem_singleton _

/-- `Spec ℂ` is a `NormalVariety ℂ 0`. -/
noncomputable def normalVarietyC : NormalVariety ℂ 0 where
  X := specC
  finiteType := by
    change LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of ℂ)))
    infer_instance
  normal := by
    intro x
    haveI hx : Field (specC.left.presheaf.stalk x) := (isField_stalk_specC x).toField
    exact @Field.instIsIntegrallyClosed _ hx.toCommRing
  dimension := by
    change topologicalKrullDim (PrimeSpectrum ℂ) = (0 : ℕ)
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact ringKrullDim_eq_zero_of_field ℂ

end

end BirkarProblem6.Vendor.LogPairsWitness

import Mathlib
import BirkarProblem6.Vendor.LogPairs

/-!
# A concrete `NormalVariety` witness: `Spec ℂ` (n = 0)

To show the ported `LogPairs` definitions (`NormalVariety`, `LogPair`, `IsKlt`,
...) are not vacuous, we build the 0-dimensional normal variety `Spec ℂ`.
-/

namespace BirkarProblem6.Vendor.LogPairsWitness

open BirkarProblem6.Vendor.LogPairs
open _root_.CategoryTheory _root_.AlgebraicGeometry

noncomputable section

/-- The base scheme `Spec ℂ` as an object of `Over (Spec ℂ)` via the identity. -/
abbrev specC : Over (Spec (CommRingCat.of (ℂ))) :=
  Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))

/-- `Spec ℂ` is integral as a scheme (it is the spectrum of a domain). -/
instance isIntegral_specC : IsIntegral specC.left := by
  change IsIntegral (Spec (CommRingCat.of ℂ))
  infer_instance

/-- Every stalk of `Spec ℂ` is the field `ℂ` (integrally closed in its fraction field). -/
instance equilibration_placeholder : True := trivial

/-- `Spec ℂ` is a `NormalVariety ℂ 0`. -/
noncomputable def normalVarietyC : NormalVariety ℂ 0 where
  X := specC
  normal := by
    intro x
    -- the stalk at any point of Spec ℂ is a field, hence integrally closed
    haveI : Field (specC.left.presheaf.stalk x) := by
      change Field ((Spec (CommRingCat.of ℂ)).presheaf.stalk x)
      infer_instance
    exact Field.instIsIntegrallyClosed _
  dimension := by
    change topologicalKrullDim (Spec (CommRingCat.of ℂ)) = (0 : ℕ)
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact ringKrullDim_eq_zero_of_field ℂ

end

end BirkarProblem6.Vendor.LogPairsWitness

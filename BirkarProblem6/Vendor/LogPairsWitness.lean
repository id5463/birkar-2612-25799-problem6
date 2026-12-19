import Mathlib
import BirkarProblem6.Vendor.LogPairs

/-!
# A concrete `NormalVariety` witness: `Spec ℂ` (n = 0)

To show the ported `LogPairs` definitions (`NormalVariety`, `LogPair`, `IsKlt`,
...) are not vacuous, we assemble the 0-dimensional normal variety `Spec ℂ`.
-/

namespace BirkarProblem6.Vendor.LogPairsWitness

open BirkarProblem6.Vendor.LogPairs
open _root_.CategoryTheory _root_.AlgebraicGeometry

noncomputable section

/-- The base scheme `Spec ℂ` as an object of `Over (Spec ℂ)` via the identity. -/
abbrev specC : Over (Spec (CommRingCat.of (ℂ))) :=
  Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))

/-- `Spec ℂ` is a `NormalVariety ℂ 0`. -/
noncomputable def normalVarietyC : NormalVariety ℂ 0 where
  X := specC
  normal := by
    intro x
    -- every stalk of Spec ℂ is ℂ (a field): integrally closed
    exact inferInstance
  dimension := by
    -- topologicalKrullDim (Spec ℂ) = ringKrullDim ℂ = 0
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact ringKrullDim_eq_zero_of_field ℂ

end

end BirkarProblem6.Vendor.LogPairsWitness

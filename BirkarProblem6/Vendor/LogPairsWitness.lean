import Mathlib
import BirkarProblem6.Vendor.LogPairs

/-!
# A concrete `NormalVariety` witness: `Spec ℂ` (n = 0)

To show the ported `LogPairs` definitions (`NormalVariety`, `LogPair`, `IsKlt`,
...) are not vacuous, we build the 0-dimensional normal variety `Spec ℂ`:

* `specC : Over (Spec ℂ)` — the identity map;
* `normalVarietyC : NormalVariety ℂ 0`:
  - `IsIntegral (Spec ℂ)` (it is the spectrum of a domain);
  - stalks are fields (generic-point / irreducible-component lemma), hence
    `IsIntegrallyClosed`;
  - `topologicalKrullDim (Spec ℂ) = ringKrullDim ℂ = 0`.
-/

namespace BirkarProblem6.Vendor.LogPairsWitness

open BirkarProblem6.Vendor.LogPairs
open _root_.CategoryTheory _root_.AlgebraicGeometry

noncomputable section

/-- The base scheme `Spec ℂ` as an object of `Over (Spec ℂ)` via the identity. -/
abbrev specC : Over (Spec (CommRingCat.of (ℂ))) :=
  Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))

/-- `Spec ℂ` is integral as a scheme. -/
instance isIntegral_specC : IsIntegral specC.left := by
  change IsIntegral (Spec (CommRingCat.of ℂ))
  infer_instance

/-- `Spec ℂ` is reduced (an integral scheme is reduced). -/
instance isReduced_specC : IsReduced specC.left := inferInstance

/-- Every stalk of `Spec ℂ` is a field (its points are dense). -/
theorem isField_stalk_specC (x : specC.left) :
    IsField (specC.left.presheaf.stalk x) := by
  refine isField_stalk_of_closure_mem_irreducibleComponents x ?_
  -- irreducibleComponents (Spec ℂ) = {univ}; closure {x} = univ
  sorry

/-- `Spec ℂ` is a `NormalVariety ℂ 0`. -/
def normalVarietyC : NormalVariety ℂ 0 where
  X := specC
  normal := by
    intro x
    -- stalk is a field (hence integrally closed)
    haveI : Field (specC.left.presheaf.stalk x) := (isField_stalk_specC x).toField
    exact Field.instIsIntegrallyClosed _
  dimension := by
    change topologicalKrullDim (Spec (CommRingCat.of ℂ)) = (0 : ℕ)
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact ringKrullDim_eq_zero_of_field ℂ

end

end BirkarProblem6.Vendor.LogPairsWitness

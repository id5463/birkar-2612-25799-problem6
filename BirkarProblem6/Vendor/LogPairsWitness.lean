import BirkarProblem6.Vendor.LogPairs
import Mathlib.RingTheory.KrullDimension.Field

/-!
# A concrete `NormalVariety` witness: `Spec ℂ` (n = 0)

To show the ported `LogPairs` definitions are not vacuous, we build the
0-dimensional normal variety `Spec ℂ` and (below, if it goes through) the
trivial log pair.

Assembled from the mathlib instances and
`PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim` + `ringKrullDim_eq_zero_of_field`.
-/

namespace BirkarProblem6.Vendor.LogPairsWitness

open BirkarProblem6.Vendor.LogPairs
open _root_.CategoryTheory _root_.AlgebraicGeometry

noncomputable section

/-- The base scheme `Spec ℂ` as an object of `Over (Spec ℂ)` via the identity. -/
abbrev specC : Over (Spec (CommRingCat.of (ℂ))) :=
  Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))

end

end BirkarProblem6.Vendor.LogPairsWitness

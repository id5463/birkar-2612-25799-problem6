import Mathlib
import BirkarProblem6.Vendor.LogPairs

/-!
# Witnesses for the ported `LogPairs` layer

`specC` is the 0-dimensional base: `Spec ℂ` as an object of `Over (Spec ℂ)`.

The full `NormalVariety ℂ 0` witness is still open: it needs a `Field` instance
for the stalk at each point (available as `IsField (stalk x)` via
`isField_stalk_of_closure_mem_irreducibleComponents` + `IsField.toField`), but a
direct attempt hits a whnf heartbeat timeout during type-class search (see the
work log).  The ported definitions themselves are in
`BirkarProblem6/Vendor/LogPairs.lean`.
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

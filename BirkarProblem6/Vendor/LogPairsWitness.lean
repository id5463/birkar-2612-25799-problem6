import Mathlib
import BirkarProblem6.Vendor.LogPairs

/-!
# Witnesses for the ported `LogPairs` layer

`specC` is the 0-dimensional base: `Spec ℂ` as an object of `Over (Spec ℂ)`.
The full `NormalVariety ℂ 0` witness is left for later: it still needs
explicit stalks-Field instances (`Field (Spec ℂ |>.presheaf.stalk x)`) and
`IsNoetherian (Spec ℂ)` plumbing (see the work log).

The ported definitions themselves (`NormalVariety`, `LogPair`, `logDiscrepancy`,
`IsKlt`, `IsLogCanonical`) are in `BirkarProblem6/Vendor/LogPairs.lean`; this
file only records the first scheme-level ingredient.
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

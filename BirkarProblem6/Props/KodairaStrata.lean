import BirkarProblem6.Rules.WeierstrassA3Loci
import BirkarProblem6.Rules.WeierstrassA3Maximality
import BirkarProblem6.Rules.WeierstrassFamilySlcAndLiteralA3
import BirkarProblem6.Rules.WeierstrassKodairaStrata
import BirkarProblem6.Rules.WeierstrassKodairaStratifiedBridge
import BirkarProblem6.Rules.KodairaExactDiscValuation
import BirkarProblem6.Rules.KodairaExactDiscAll
import BirkarProblem6.Rules.WeierstrassMultStratification
import BirkarProblem6.Rules.WeierstrassNodalSLC
import BirkarProblem6.Rules.WeierstrassOpenSubfunctorA3

/-!
# Proposition group: A3 open locus, Kodaira-type strata and `slc` certificates

The `A3OpenLocus` contract and `(4n, 6n)` lifts, openness = maximality of the open subfunctor,
characteristic-free Kodaira-type strata for the remaining types on `P^m_R`, the multiplicity
stratification with bounded-family `delta_3` bounds, and the nodal `I_1` `slc` certificate.

Additive build root for the Kodaira strata / A3-open-locus proposition group; not imported by
`BirkarProblem6.lean`. Layering: sits on `AxiomsA3` (the Cartier/section rules), and its
members also pull in `Ports.GlnLocallyClosedLocus`, `Thresholds` (`Cy3CodimTwoCollision`) and
`CY3Geometry` (`WeierstrassFermatAllDim`, `Weierstrass7Brane`).
-/

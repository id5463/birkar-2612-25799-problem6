import BirkarProblem6.Ports.Adjunction
import BirkarProblem6.Ports.Gln.FibreSections.FiniteH1
import BirkarProblem6.Ports.Gln.FibreSections.GlobalSectionsH0
import BirkarProblem6.Ports.Gln.FibreSections.ResidueSurjectiveLocusOpen
import BirkarProblem6.Ports.Gln.FibreSections.ResidueUpperSemicontinuity
import BirkarProblem6.Ports.Gln.FibreSections.TwoAffineOpenCover
import BirkarProblem6.Ports.Gln.FibreSections.TwoChartCech
import BirkarProblem6.Ports.Gln.FibreSections.TwoChartCechSections
import BirkarProblem6.Ports.Gln.FibreSections.TwoTermComplex
import BirkarProblem6.Ports.Gln.Kodaira.CoordinateScaling
import BirkarProblem6.Ports.Gln.Kodaira.Defs
import BirkarProblem6.Ports.Gln.Kodaira.ExtensionFieldPoints
import BirkarProblem6.Ports.Gln.Kodaira.FiberBridge
import BirkarProblem6.Ports.Gln.Kodaira.ThresholdBridge
import BirkarProblem6.Ports.Gln.Kodaira.LiouvilleTheorem
import BirkarProblem6.Ports.Gln.Kodaira.Reduction
import BirkarProblem6.Ports.Gln.Kodaira.TateAdditiveIndex
import BirkarProblem6.Ports.Gln.Kodaira.TateAlgorithmTermination
import BirkarProblem6.Ports.Gln.Kodaira.TateBadReductionPoints
import BirkarProblem6.Ports.Gln.Kodaira.TateComponentLabels
import BirkarProblem6.Ports.Gln.Kodaira.TateKodairaType
import BirkarProblem6.Ports.Gln.Kodaira.TateMultiplicativeIndex
import BirkarProblem6.Ports.Gln.Resolution.Blowup.AffineBlowup
import BirkarProblem6.Ports.Gln.Resolution.Blowup.AffineBlowupProper
import BirkarProblem6.Ports.Gln.Resolution.Blowup.BlowupAffineUniversal
import BirkarProblem6.Ports.Gln.Resolution.Blowup.BlowupBasic
import BirkarProblem6.Ports.Gln.Resolution.Blowup.BlowupCartier
import BirkarProblem6.Ports.Gln.Resolution.Blowup.BlowupExistence
import BirkarProblem6.Ports.Gln.Resolution.Blowup.BlowupGlobal
import BirkarProblem6.Ports.Gln.Resolution.Blowup.BlowupLocal
import BirkarProblem6.Ports.Gln.Resolution.Blowup.BlowupProper
import BirkarProblem6.Ports.Gln.Resolution.Blowup.BlowupProperties
import BirkarProblem6.Ports.Gln.Resolution.Blowup.BlowupUnique
import BirkarProblem6.Ports.Gln.Resolution.Blowup.ReesGrading
import BirkarProblem6.Ports.Gln.Resolution.Blowup.Transforms
import BirkarProblem6.Ports.Gln.Resolution.BlowupBridge
import BirkarProblem6.Ports.Gln.Resolution.Coordinates.SNC
import BirkarProblem6.Ports.Gln.Resolution.ForMathlib.AffineOpens
import BirkarProblem6.Ports.Gln.Resolution.ForMathlib.IdealSheafData
import BirkarProblem6.Ports.Gln.Resolution.ForMathlib.SchemeLemmas
import BirkarProblem6.Ports.Gln.Resolution.Statement
import BirkarProblem6.Ports.GlnGlobalSections
import BirkarProblem6.Ports.GlnLocallyClosedLocus
import BirkarProblem6.Ports.Intersection
import BirkarProblem6.Ports.Kodaira

/-!
# Proposition group: ported upstream libraries (gln, Alpoege, MMP adjunction)

The `constantterm/gln` ports: the Tate algorithm and Kodaira type vocabulary, the resolution
of surfaces via blow-ups (`AffineBlowup`, `ReesGrading`, `BlowupGlobal`, `BlowupProper`),
the two-chart Cech / fibre-section `H^0` and upper-semicontinuity layer, the affine-basis
descent for `p.app` and the functor-of-points open/locally closed loci, plus the ported
adjunction, intersection and Kodaira vanishing/Serre duality results.

Additive build root for the ported proposition group; not imported by
`BirkarProblem6.lean`. Layering: almost bottom, but two bridge modules import project
results (`Ports.Gln.Kodaira.FiberBridge` uses `Thresholds.BlowupLogDiscrepancy` and
`Ports.Kodaira` uses `DeMarking.WeierstrassDemarkingDischarge`).
-/

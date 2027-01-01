import BirkarProblem6.TensorGeometry.ATGFiveGaps
import BirkarProblem6.TensorGeometry.Codim2WeightedPrice
import BirkarProblem6.TensorGeometry.ColdPriceArchBridge
import BirkarProblem6.TensorGeometry.ColdPriceResidueBridge
import BirkarProblem6.TensorGeometry.ColdPriceWeierstrassBridge
import BirkarProblem6.TensorGeometry.FunctionFieldKTPrice
import BirkarProblem6.TensorGeometry.GaussianIntSplitting
import BirkarProblem6.TensorGeometry.GeneralHMTCBridge
import BirkarProblem6.TensorGeometry.HMTCNumberFieldInstances
import BirkarProblem6.TensorGeometry.HMTCSharpness
import BirkarProblem6.TensorGeometry.MatrixAndHeightProof
import BirkarProblem6.TensorGeometry.PlacedTensor3D
import BirkarProblem6.TensorGeometry.PlacedTensorPrice
import BirkarProblem6.UsageB.AdelicBoundsAndThresholds
import BirkarProblem6.UsageB.AlpogeVerifiedBridges
import BirkarProblem6.UsageB.BirkarProblem6Synthesis
import BirkarProblem6.UsageB.CurveFamilyAndTensorExamples
import BirkarProblem6.UsageB.EllipticPnBirkarCore
import BirkarProblem6.UsageB.ExamplesAndSmithBridge
import BirkarProblem6.UsageB.OpenAISync2026
import BirkarProblem6.UsageB.OpenAISyncPhase2
import BirkarProblem6.UsageB.UnifiedPipeline
import BirkarProblem6.UsageB.WeierstrassFlexUsageB

/-!
# Proposition group: arithmetic tensor geometry (Price/HMTC) and Usage B

Arithmetic tensor geometry axioms and local loss calculus, the `ColdPrice` archimedean
and residue bridges, the general DVR HMTC bridge and its number-field / function-field
instances, plus the Usage B layer: simultaneous adelic comparison, worked function-field
families, the Smith-factor bridge, the unified pipeline and the verified-shape bridges.

Additive build root for the Price / Usage B proposition group; not imported by
`BirkarProblem6.lean`. This is the top layer: it uses `AxiomsA3` (Core data and the rule
arguments), `CY3Geometry` (`Weierstrass7Brane`, `WeierstrassHigherDimTangent`), `Thresholds`
(`Cy3CodimTwoCollision`) and the vendored `Vendor.OAI...Price` modules in `External`.
-/

import BirkarProblem6.StringTheory.BlowupLogDiscrepancy
import BirkarProblem6.StringTheory.Cy3CodimTwoCollision
import BirkarProblem6.StringTheory.Cy3Delta3Value
import BirkarProblem6.StringTheory.Cy3Delta3Global
import BirkarProblem6.StringTheory.Cy3Delta3L6
import BirkarProblem6.StringTheory.Cy3Delta3GlobalScheme
import BirkarProblem6.StringTheory.Cy3Lct3444Scheme
import BirkarProblem6.StringTheory.Cy3LctExhaustive3444
import BirkarProblem6.StringTheory.Cy3LctFNeZeroCancellation
import BirkarProblem6.StringTheory.Cy3LctFNeZeroFamilies
import BirkarProblem6.StringTheory.Cy3LctSharp
import BirkarProblem6.StringTheory.Cy3SingularLocus
import BirkarProblem6.StringTheory.Cy3WeightedBlowupLct

/-!
# Proposition group: CY3 log-canonical thresholds and weighted blow-ups

Explicit 2D/weighted blow-ups and sharp Kodaira/f-theory KLT thresholds, the exhaustive
`1/3444` weighted-blow-up bound, the `f != 0` cancellation and family bounds,
sharpness of `lct <= 1/132`, the codimension-2 `(4, 6)` collision, and the singular locus
of the explicit elliptic CY3 over `P^2`.

Additive build root for the threshold proposition group; not imported by
`BirkarProblem6.lean`. Layering: needs the `Ports.Gln.Resolution.Blowup.*` port, the
`CY3Geometry` higher-dimensional Weierstrass models, and `Vendor.AffineLogThresholds`.
-/

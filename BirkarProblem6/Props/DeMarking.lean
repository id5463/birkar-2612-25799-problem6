import BirkarProblem6.StringTheory.MathQ1Q2Q3Certificates
import BirkarProblem6.StringTheory.WeierstrassCY3DemarkingResidual2
import BirkarProblem6.StringTheory.WeierstrassCY3DemarkingResidual3
import BirkarProblem6.StringTheory.WeierstrassCY3DemarkingResidual4
import BirkarProblem6.StringTheory.WeierstrassCY3DemarkingResidual5
import BirkarProblem6.StringTheory.WeierstrassDemarking
import BirkarProblem6.StringTheory.WeierstrassDemarkingCore
import BirkarProblem6.StringTheory.WeierstrassDemarkingDischarge
import BirkarProblem6.StringTheory.WeierstrassDemarkingDischarge2
import BirkarProblem6.StringTheory.WeierstrassDemarkingGen
import BirkarProblem6.StringTheory.WeierstrassDemarkingHdeg
import BirkarProblem6.StringTheory.WeierstrassResidual3Minimality
import BirkarProblem6.StringTheory.WeierstrassResidualGeometricBridge
import BirkarProblem6.StringTheory.WeierstrassSchemeDemarkingModel

/-!
# Proposition group: de-marking the zero section on `(1, b)`-polarised Weierstrass CY3s

The de-marking hypothesis chain (`Demarking` / `DemarkingCore` / discharge passes on `P^2_k`),
the scheme-level `Residual2 -> Residual5` reduced-residual chain on the genuine Weierstrass
scheme threefold, `Residual3` minimality with `Z^2` Snapper-Kleiman uniqueness, and the
`Math Q1-Q3` conditional certificates.

Additive build root for the de-marking proposition group; not imported by
`BirkarProblem6.lean`. Layering: mutually recursive with `CY3Geometry` (the Residual chain
uses `SnapperNS`, `LineBundles`, `PushforwardIso`, `FibreIrreducible`, `7Brane`, and
`CY3Geometry` imports `SchemeDemarkingModel` / `Residual2-3`), and it also uses
`Ports.Adjunction`, `Ports.Intersection`, `Ports.Kodaira`.
-/

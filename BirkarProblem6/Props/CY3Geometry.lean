import BirkarProblem6.StringTheory.Bl1LineBundleH0
import BirkarProblem6.StringTheory.Bl1SchemeGlued
import BirkarProblem6.StringTheory.BlrScheme
import BirkarProblem6.StringTheory.BridgelandAndFourierMukai
import BirkarProblem6.StringTheory.P1xP1LineBundleH0
import BirkarProblem6.StringTheory.P1xP1Scheme
import BirkarProblem6.StringTheory.WallCY3Intersection
import BirkarProblem6.StringTheory.Weierstrass7Brane
import BirkarProblem6.StringTheory.WeierstrassAffPoleBound
import BirkarProblem6.StringTheory.WeierstrassBridge
import BirkarProblem6.StringTheory.WeierstrassCoefficientDivisor
import BirkarProblem6.StringTheory.WeierstrassFamilyBaseFlat
import BirkarProblem6.StringTheory.WeierstrassFermatAllDim
import BirkarProblem6.StringTheory.WeierstrassFibreGluedIrred
import BirkarProblem6.StringTheory.WeierstrassFibreIrreducible
import BirkarProblem6.StringTheory.WeierstrassHigherDim
import BirkarProblem6.StringTheory.WeierstrassHigherDimTangent
import BirkarProblem6.StringTheory.WeierstrassLerayPicSketch
import BirkarProblem6.StringTheory.WeierstrassLineBundles
import BirkarProblem6.StringTheory.WeierstrassPicRetractionP1
import BirkarProblem6.StringTheory.WeierstrassModuliAndHigherDim
import BirkarProblem6.StringTheory.JetRankDefect
import BirkarProblem6.StringTheory.WeierstrassProjective
import BirkarProblem6.StringTheory.WeierstrassPushforwardIso
import BirkarProblem6.StringTheory.WeierstrassPushforwardZero
import BirkarProblem6.StringTheory.WeierstrassQuasiFinite
import BirkarProblem6.StringTheory.WeierstrassReconstructibility
import BirkarProblem6.StringTheory.WeierstrassRelativeCanonicalGlobal
import BirkarProblem6.StringTheory.WeierstrassRelativeCanonicalSmooth
import BirkarProblem6.StringTheory.WeierstrassRelativeStructure
import BirkarProblem6.StringTheory.WeierstrassScalarDiscFamily
import BirkarProblem6.StringTheory.WeierstrassSigmaH0Sheaf
import BirkarProblem6.StringTheory.WeierstrassSnapperNS

/-!
# Proposition group: Weierstrass CY3 geometry, line bundles, pushforward and Snapper-Kleiman

The f-theory Weierstrass 7-brane discriminant and Calabi-Yau intersection geometry, the
higher-dimensional Weierstrass `d`-folds and fibre irreducibility, the glued `Bl_1 P^2 = F_1`
and `P^1 x P^1` schemes with their line bundles and `H^0`, the pushforward / `h^0` and
relative-canonical sheaf computations, the general `N^1(X)` / Snapper-Kleiman lattice, and
the Leray/Pic, Wall intersection and Bridgeland/Fourier-Mukai rules.

Additive build root for the CY3 geometry proposition group; not imported by
`BirkarProblem6.lean`. Layering: on `AxiomsA3` (`Rules.CokernelAndMinors`, `Core.*`, the
section-discriminant rules) and `Ports.Adjunction`/`Ports.Intersection`/`Ports.Kodaira`,
with a back-and-forth with `DeMarking` (`CY3DemarkingResidual2-3`, `SchemeDemarkingModel`).
-/

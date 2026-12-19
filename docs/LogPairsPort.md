# Log Pairs / klt in Lean v4.34.1: a Vendored Port of `atlas-lean`

This note records the vendored port of the log-pair layer of
`facebookresearch/atlas-lean` (`library/MathlibExt/AlgebraicGeometry/LogPairs.lean`,
Meta Platforms, Inc. and affiliates) to this repository's pinned Lean **v4.34.1**.

## Why

The repository's `FunctorialDivisorRule` instance (`BirkarProblem6/Problem6Instance.lean`)
has an `smmObj` predicate with content (discriminant + membership in the maximal-minor
ideal), but not Birkar's scheme-theoretic "target membership in `S_Ξ'`".  Scheme-level
`IsKlt` / `IsLogCanonical` exist in the Lean ecosystem (Dec 2026) — in `atlas-lean`
and `AxiomMath/MMP` — but both pin Lean v4.36.0, while this repo pins v4.34.1 to
match `openai/math` and the Alpöge archive.  Porting the definitions (not upgrading
the toolchain) is the way to get them here.

## Files

| file | contents |
|---|---|
| `BirkarProblem6/Vendor/ExteriorPowerSemilinear.lean` | `ExteriorAlgebra.mapₛₗ`, `powMapₛₗ` (semilinear base change of exterior powers) — needed by `localTopMap` / `rationalTopMap` |
| `BirkarProblem6/Vendor/LogPairs.lean` | `NormalVariety`, `PrimePoint`, `CanonicalFrame`, `CanonicalData`, `CartierAtlas`, `CartierLine`, `CartierCombination`, `LogPair`, `BirationalData`, `BirationalModel`, `HasModelCalculus`, `logDiscrepancy`, `IsKlt`, `IsLogCanonical`, `IsKlt.isLogCanonical`, `IsQFactorial` |

## Key definitions (same shape as atlas-lean)

- `logDiscrepancy M p = 1 + canonicalDivisor M.canonical p − pulledCombinationCoeff M P.adjoint p`
- `IsKlt P := HasModelCalculus P ∧ ∀ M : BirationalModel P, ∀ p : PrimePoint M.variety, 0 < logDiscrepancy M p`
- `IsLogCanonical P` likewise with `0 ≤ logDiscrepancy M p`
- `IsKlt.isLogCanonical : IsKlt P → IsLogCanonical P`

## Documented deviations from the atlas-lean source

1. **`OrderOfVanishing` not vendored** — Lean v4.34.1 already has
   `Mathlib/AlgebraicGeometry/OrderOfVanishing.lean` (135 lines: `Scheme.ord`,
   `Scheme.ordHom`); a first attempt to vendor it was deleted after CI reported
   "environment already contains 'AlgebraicGeometry.Scheme.ord'".
2. **`IsLineBundle`/`LineBundle` dropped** — the atlas `CartierLine.line` field is a
   line bundle from `CurveVectorBundles` / `ProjectiveLineSystems` /
   `CoherentCurveLinearSeries`, whose mathlib v4.36 dependencies include
   `Mathlib.RingTheory.Depth.Basic` (absent in v4.34.1).  The port keeps only the
   divisor *coefficient* data of a Cartier line (`CartierAtlas.coefficient`,
   `Scheme.ord` values of the function-field functions).
3. **`IsBirationalMorphism`** is defined as `f (genericPoint Y) = genericPoint X`
   (atlas uses `Scheme.BirationalOver f 𝟙 X`, itself absent in v4.34.1).
4. **`IsNormalIntegral X`** is the one-line `∀ x, IsIntegrallyClosed (stalk x)`
   (atlas imports it from its `RationalResolution` module, which needs
   `RingTheory/Depth/Basic`).
5. `differentialMap` uses `KaehlerDifferential.map k k R S` (v4.34.1 signature).

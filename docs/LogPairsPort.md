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

## 5. A concrete witness: `Spec ℂ` is a `NormalVariety ℂ 0`, with a trivial `LogPair ℂ 0`

`BirkarProblem6/Vendor/LogPairsWitness.lean` shows the layer is not vacuous:

| declaration | statement |
|---|---|
| `specC` | `Spec ℂ` as an object of `Over (Spec ℂ)` via the identity |
| `isIntegral_specC` | `IsIntegral (Spec ℂ)` |
| `subsingleton_specC` | `Spec ℂ` is a one-point space (`PrimeSpectrum ℂ` unique, from `Ring.KrullDimLE 0 ℂ` + `PrimeSpectrum.unique_of_ringKrullDimLE_zero`) |
| `isField_stalk_specC` | every stalk of `Spec ℂ` is a field: `isField_stalk_of_closure_mem_irreducibleComponents` with `closure {x} = univ` (`Subsingleton.eq_univ_of_nonempty`) and `irreducibleComponents_eq_singleton` |
| `normalVarietyC : NormalVariety ℂ 0` | `dimension` from `PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim` + `ringKrullDim_eq_zero_of_field`; `normal` from the stalk field via `Field.instIsIntegrallyClosed`; `finiteType` from `LocallyOfFiniteType (𝟙 _)` |
| `coheight_specC_le_zero`, `coheight_specC_ne_one` | `coheight x ≤ 0` (`coheight_le_krullDim` + `krullDim_nonpos_of_subsingleton`) |
| `primePoint_specC_isEmpty` | `IsEmpty (PrimePoint normalVarietyC)` — no codimension-one points |
| `canonFormC` | `1 ∈ ⋀[K]^0 Ω = RationalTopForms` (`ExteriorAlgebra.one_mem_exteriorPower`) |
| `canonicalDataC` | `CanonicalData normalVarietyC` (form `1`, vacuous frames) |
| `emptyCombinationC`, `zeroBoundaryC` | the empty Cartier combination and zero boundary |
| **`trivialLogPairC : LogPair ℂ 0`** | the trivial log pair over `Spec ℂ` |

The `IsKlt`/`IsLogCanonical` predicates of §2 apply to `trivialLogPairC`;
evaluating them needs the `HasModelCalculus` instance, which is not built here.

## 6. Disposition of the unimported `LogPairsAglib.lean` draft (P0 cleanup)

As of the Master Plan P0 cleanup (baseline `main` commit
`f49c044fafffecfbf6196f8939f100edd4d3e441`), the unimported WIP file
`BirkarProblem6/Vendor/LogPairsAglib.lean` has been **moved out of `BirkarProblem6/` and
archived verbatim** to [`docs/archive/LogPairsAglibDraft.lean.txt`](archive/LogPairsAglibDraft.lean.txt).

### Provenance and integrity

| field | value |
|---|---|
| Original repository path | `BirkarProblem6/Vendor/LogPairsAglib.lean` |
| Introduced in commit | `2d24f2ae955cbeae3b754dfbe9e59465d224bd8e` (`feat: integrate 9 subagent-verified modules, save LogPairsAglib WIP, and add docs + external lookup report`) |
| Last baseline commit containing it | `f49c044fafffecfbf6196f8939f100edd4d3e441` |
| Original Git blob SHA-1 | `80610d32297d60f740edc9184c0bac2cfa7000fb` |
| Byte size / line count | 81,056 bytes / 1,518 lines |
| Archived path | `docs/archive/LogPairsAglibDraft.lean.txt` (byte-identical; `git hash-object` equals `80610d32297d60f740edc9184c0bac2cfa7000fb`) |

Because the archived copy is named `*.lean.txt` and lives under `docs/archive/` (outside
`BirkarProblem6/`), it is not a Lean module, is not compiled by Lake, and is not scanned by
`gate.sh`. Every other `.lean` file remaining under `BirkarProblem6/` (49 modules) is directly
imported by `BirkarProblem6.lean`, which is unchanged.

### Content summary and overlap analysis

The draft contains four sections built on the coefficient-only types of `LogPairs.lean`
(`NormalVariety`, `PrimePoint`, `CartierAtlas`, `CartierLine`, `CartierCombination`,
`CanonicalData`, `LogPair`) and on `LogPairsWitness.lean`:

1. **Normal-stalks bridge (§1):** `isNormalIntegral_of_normalStalks`,
   `normalStalks_iff_isNormalIntegral`, `normalStalks_Spec_of_isIntegrallyClosed`. These wrap
   Aglib's `Scheme.NormalStalks` into `LogPairs.IsNormalIntegral` (`∀ x, IsIntegrallyClosed (stalk x)`),
   overlapping the existing `LogPairs.lean` predicate; the draft's own docstring notes Aglib's
   `Properties.Normal.Affine` already proves the affine stalk criterion
   (`Scheme.isIntegrallyClosed_and_isDomain_stalk_Spec`).
2. **Aglib Cartier wrapper and forgetful bridge to `CartierAtlas` (§2):** `AglibCartierDivisor`
   wraps Aglib's `Scheme.Hom.IsRelativeEffectiveCartier`, and `toCartierAtlas` / `toCartierLine`
   convert it back into the coefficient-only `CartierAtlas` / `CartierLine` encoding, with
   principal-divisor and `Spec (B ⧸ span {f})` quotient constructions.
3. **1D witness (§3):** `affineLineC : NormalVariety ℂ 1` (`Spec ℂ[t]`), `originPrimePoint`,
   `originDivisor` (`V(t)`), `canonicalDataAffineLineC` (`dt`), `affineLineLogPair` (`c • [0]`).
4. **2D witness (§4):** `affinePlaneC : NormalVariety ℂ 2` (`Spec ℂ[x, y]`), `xAxisPrimePoint`,
   `xAxisDivisor` (`V(x)`), `canonicalDataAffinePlaneC` (`dx ∧ dy`), `affinePlaneLogPair`.

### Why archived rather than promoted into an imported module

- **Unverified WIP, not kernel-checked content:** commit `2d24f2ae` explicitly separated the
  "9 subagent-verified modules" (all added to `BirkarProblem6.lean` and `Audit.lean`, with companion
  docs, and merged green) from "save LogPairsAglib WIP". `LogPairsAglib.lean` was deliberately left
  out of `BirkarProblem6.lean` and `Audit.lean` and labelled WIP in `README.md`. Because
  `lakefile.toml` sets `defaultTargets = ["BirkarProblem6"]` (the root import closure), **none of its
  1,518 lines have ever been elaborated by Lean in CI**. Absence of `sorry` tokens in draft source is
  not a proof; none of its declarations are audited, kernel-verified results available to promote.
- **Bridge direction overlaps legacy `CartierAtlas` machinery:** `docs/LookupBeforeWrite.md`
  (§"Why this rule exists", lines 56–58 and 66–67) records that the hand-written coefficient-only
  `CartierAtlas` / `CartierLine` in `Vendor/LogPairs.lean` are to be replaced by Aglib's native
  `Scheme.Hom.IsRelativeEffectiveCartier` and `LineBundle`. The draft's central §2 construction goes
  in the opposite direction (building a `CartierAtlas` out of an Aglib Cartier divisor), whereas native
  Aglib `IsRelativeEffectiveCartier` divisor rules are already formalized and audited in the imported
  module `BirkarProblem6/Rules/CartierDivisorRuleInstance.lean`. Its §3–§4 witnesses extend the
  `LogPairs.lean`/`LogPairsWitness.lean` `NormalVariety`/`CanonicalData`/`LogPair` witness family
  rather than the current `d = 1` flex / `R₂(L)` mainline (`WeierstrassFlex*`).
- **Isolation from parallel work and bounded scope:** promoting 90 unverified declarations would
  require editing `BirkarProblem6.lean` and `Audit.lean` (concurrently modified by PR #14) and could
  entail many rounds of unbounded CI repair on unelaborated `germToFunctionField`, `KaehlerDifferential`,
  and ideal-base-change proofs. Archiving preserves the complete draft losslessly for future reference
  while immediately removing the repository's only unimported `.lean` file under `BirkarProblem6/`.

### Future revival guidance

If Aglib-backed log-pair divisors are revisited later (e.g., after `LogPairs.lean` migrates away
from coefficient-only `CartierAtlas`), start from a fresh small PR built directly on native Aglib
`Scheme.Hom.IsRelativeEffectiveCartier` and `LineBundle` (following `Rules/CartierDivisorRuleInstance.lean`),
and mine the archived draft only for lemma ideas, verifying each snippet through normal CI before
importing.

# Port: `IdealCoefficientBaseChange` Bundle (`openai/math` → `BirkarProblem6/Vendor/OAI`)

## 1. Overview and Provenance

- **Upstream repository:** [`https://github.com/openai/math`](https://github.com/openai/math)
- **Exact upstream commit:** `25d68c071b4859f800ddbe07a3d51f37830104d2`
- **Upstream license:** Apache License 2.0 (`Copyright (c) 2026 OpenAI. All rights reserved.`, `Authors: OpenAI`); full license text in [`LICENSES/Apache-2.0.txt`](../LICENSES/Apache-2.0.txt) and bundle notice in [`NOTICE`](../NOTICE).
- **Toolchain / Mathlib alignment:** Lean toolchain `leanprover/lean4:v4.34.1` and Mathlib pin `d13f23b723b8a846827a245b89c10fc7d3f11612` are **identical** between `openai/math` at `25d68c07` and this repository (`lean-toolchain`, `lake-manifest.json`).
- **Module count:** 11 upstream `OAI.*` modules forming a transitive closure: all 10 non-root `OAI.*` imports in the bundle resolve to modules inside this 11-module set, and every remaining import is a `Mathlib.*` module. The bundle is therefore a self-contained import-closed subgraph apart from Mathlib.
- **Bundle root module:** `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientBaseChange` (local Lake module `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientBaseChange`).
- **Transformation fidelity:** Only `import OAI.*` lines were rewritten to `import BirkarProblem6.Vendor.OAI.*` (plus an added top-of-file provenance comment block `/- ... -/` recording source commit, original path, copyright, and Apache-2.0 license). **No `namespace`, theorem, lemma, `def`, `structure`, `instance`, or proof text was modified.** Consequently every public declaration keeps its upstream full name `OAI....` (not prefixed by `BirkarProblem6`).
- **Cached filename note:** The local offline cache directory flattened `.` to `_` in file names (e.g. cache `OAI_..._Closed_Families.lean` = upstream module `OAI...Closed.Families` imported as `...Closed.Families`). Module names and paths below were verified by matching each file against the exact `OAI.*` import strings used by its dependents in the closure and by its internal `namespace` declarations — in particular distinguishing `...Closed.Families` (path `Closed/Families.lean`) from `...ClosedFamily.BaseChange` (path `ClosedFamily/BaseChange.lean`).

## 2. Module Mapping Table (all 11 modules)

| # | Upstream module `M` | Upstream path | Local repo path | Local Lake module |
| --- | --- | --- | --- | --- |
| 1 | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.IdealFunctoriality` | `lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Affine/IdealFunctoriality.lean` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Affine/IdealFunctoriality.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.IdealFunctoriality` |
| 2 | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families` | `lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Closed/Families.lean` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Closed/Families.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families` |
| 3 | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.BaseChange` | `lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/ClosedFamily/BaseChange.lean` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/ClosedFamily/BaseChange.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.BaseChange` |
| 4 | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.Transport` | `lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/ClosedFamily/Transport.lean` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/ClosedFamily/Transport.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.Transport` |
| 5 | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations` | `lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Projective/ProjectivePresentations.lean` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Projective/ProjectivePresentations.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations` |
| 6 | `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientBaseChange` | `lean/OAI/AlgebraicGeometry/HilbertScheme/Presentations/Affine/IdealCoefficientBaseChange.lean` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/HilbertScheme/Presentations/Affine/IdealCoefficientBaseChange.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientBaseChange` |
| 7 | `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientTests` | `lean/OAI/AlgebraicGeometry/HilbertScheme/Presentations/Affine/IdealCoefficientTests.lean` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/HilbertScheme/Presentations/Affine/IdealCoefficientTests.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientTests` |
| 8 | `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Closed.ImmersionIdealEmbedding` | `lean/OAI/AlgebraicGeometry/HilbertScheme/Presentations/Closed/ImmersionIdealEmbedding.lean` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/HilbertScheme/Presentations/Closed/ImmersionIdealEmbedding.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.HilbertScheme.Presentations.Closed.ImmersionIdealEmbedding` |
| 9 | `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Ideal.PullbackVanishing` | `lean/OAI/AlgebraicGeometry/HilbertScheme/Presentations/Ideal/PullbackVanishing.lean` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/HilbertScheme/Presentations/Ideal/PullbackVanishing.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.HilbertScheme.Presentations.Ideal.PullbackVanishing` |
| 10 | `OAI.AlgebraicGeometry.HilbertScheme.Presentations.KernelFlatBaseChange` | `lean/OAI/AlgebraicGeometry/HilbertScheme/Presentations/KernelFlatBaseChange.lean` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/HilbertScheme/Presentations/KernelFlatBaseChange.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.HilbertScheme.Presentations.KernelFlatBaseChange` |
| 11 | `OAI.AlgebraicGeometry.HilbertScheme.Presentations.SpectrumIdealCoordinates` | `lean/OAI/AlgebraicGeometry/HilbertScheme/Presentations/SpectrumIdealCoordinates.lean` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/HilbertScheme/Presentations/SpectrumIdealCoordinates.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.HilbertScheme.Presentations.SpectrumIdealCoordinates` |

All 11 local modules are directly imported in the repository root `BirkarProblem6.lean` and all 26 public `theorem`s (no private theorems exist in the bundle) are listed with `#print axioms` in `Audit.lean`.

## 3. Source Hashes, Dependencies, and Ported File Hashes

Hashes below are SHA-256 hex digests of UTF-8 bytes. `source LF` is the cached source normalized to LF line endings (the cache files had CRLF line endings; Git blobs in this repository store LF); `ported LF` is the committed local file content (provenance header + rewritten imports).

| Upstream module | Source SHA-256 (LF) | Ported SHA-256 (LF) | Internal `OAI.*` imports (upstream names) |
| --- | --- | --- | --- |
| `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.IdealFunctoriality` | `6456d2710bfd7b4a641e88bd145ff701f3e759c8e0b64179829cf7e9eac1bae9` | `c034bd599882b90a3855fbb6d6ad0c99378d2383c7ccd166ff8b9e81b1c3fea4` | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.Transport` |
| `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families` | `e98bdd959bd88f2f3cfd856dc6291b7853bc7138aa2a6d5e3441ed43f37077ca` | `db3219d30f8f34415e612bccff6f14d8eb2a95e88950d3d6226d2468bf0e6233` | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations` |
| `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.BaseChange` | `b3565c247f04241310ad735ed4ac16daa84aa611b4c0825e1df354d0fad485ce` | `01651de0adbde614149f1168290ac71a29d9afc1fdc305245fdbf6608abb0d92` | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families` |
| `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.Transport` | `1bc8089900e8d5dcaad514e9646fc91207e2672604b8d8144f44f0cddb068064` | `ce6ef1a0ed7d10bcd84fcdfe0d4ba932a3a18701d665ec6a3338fdd6fdc42947` | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.BaseChange` |
| `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations` | `0900721e06f3928246c50157e62e3a4e356f22387ce045011277d6e3bf70c0cb` | `29e450df55d5aa9f8205d2870fb349f5a8fca4bac2053f924511fcb9943336f8` | — (Mathlib only) |
| `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientBaseChange` | `479c4ded1d8e1e441914b2f3991a863590a5473d947334eba9dcaacbbcbe61f2` | `0ff1ba97dfa9fd070a98f172d3ac7eaeae3a787995e003c89ff2d6ca668dca3b` | `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientTests`<br>`OAI.AlgebraicGeometry.HilbertScheme.Presentations.Ideal.PullbackVanishing` |
| `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientTests` | `bf54fe9123520a0738a9565ea8e992f6361a8d67a87ffae011dc2033d870cf15` | `ff35f6fd327c37fbad2fbfeb3c14c117c22c66de02fda09aa9c29804835a70bc` | `OAI.AlgebraicGeometry.HilbertScheme.Presentations.KernelFlatBaseChange`<br>`OAI.AlgebraicGeometry.HilbertScheme.Presentations.SpectrumIdealCoordinates` |
| `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Closed.ImmersionIdealEmbedding` | `374e717507ca9e55353cccb992cbccb07a5a49d7505d24e86ccf803cc0020208` | `4adf5088df9f81195dcba55db3f48f69a6b143839209eba95b02016ace289535` | — (Mathlib only) |
| `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Ideal.PullbackVanishing` | `a3e8ecebab056ae20fda15689fcebf950db5d2f20c9d13590b3416af4fc0aa4d` | `e5905083c97efd3e5e9ef4489e683d3529600778675300fbb5862c5ebccd0471` | — (Mathlib only) |
| `OAI.AlgebraicGeometry.HilbertScheme.Presentations.KernelFlatBaseChange` | `e96b2e47aa2b83a830e0d85424a455f85d9398186f844f6853af98bd91e5cb09` | `0a1339471189e96d4fd10e308290970d033568a6415c32e69e92fed7657fb8f3` | `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Closed.ImmersionIdealEmbedding` |
| `OAI.AlgebraicGeometry.HilbertScheme.Presentations.SpectrumIdealCoordinates` | `11dae56466a325b34650079074f0ae35ac571654f68039dd3e899eb34a85b012` | `e7fe0b2d39545d93a2b0a1a3640edb1741bd12ecf2e3548af1bef2f29ba27630` | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.IdealFunctoriality` |

Direct `Mathlib.*` imports per module:

- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.IdealFunctoriality`: — (inherits Mathlib via internal imports)
- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families`: `Mathlib.AlgebraicGeometry.IdealSheaf.Functorial`, `Mathlib.AlgebraicGeometry.Morphisms.Flat`, `Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation`
- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.BaseChange`: — (inherits Mathlib via internal imports)
- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.Transport`: — (inherits Mathlib via internal imports)
- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations`: `Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper`, `Mathlib.AlgebraicGeometry.Morphisms.Immersion`, `Mathlib.RingTheory.MvPolynomial.Homogeneous`, `Mathlib.RingTheory.FiniteType`
- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientBaseChange`: — (inherits Mathlib via internal imports)
- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientTests`: — (inherits Mathlib via internal imports)
- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Closed.ImmersionIdealEmbedding`: `Mathlib.AlgebraicGeometry.IdealSheaf.Functorial`
- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Ideal.PullbackVanishing`: `Mathlib.AlgebraicGeometry.IdealSheaf.Functorial`
- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.KernelFlatBaseChange`: `Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant`
- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.SpectrumIdealCoordinates`: — (inherits Mathlib via internal imports)

## 4. Public Theorem Full Names (all 26, all audited in `Audit.lean`)

Every name below was computed from the `namespace` stack and non-private `theorem` declarations of its source file and verified by `#print axioms <full_name>` during `gate.sh` in GitHub Actions CI. Because `namespace` names were left untouched, these are also the names downstream P3/P4 code uses directly.

### `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientBaseChange`

- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientBaseChange.affineIdealCoefficient_baseChange`

### `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.IdealFunctoriality`

- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.IdealFunctoriality.affine_kernel_ideal`
- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.IdealFunctoriality.affine_subscheme_kernel`
- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.IdealFunctoriality.affine_ideal_map`
- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.IdealFunctoriality.affine_ideal_comap`

### `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families`

- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families.FlatClosedFamily.proper`

Other public declarations in this module (not modified, available under the same names):

- `structure OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families.FlatClosedFamily`
- `def OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families.FlatClosedFamily.scheme`
- `def OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families.FlatClosedFamily.inclusion`
- `instance OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families.FlatClosedFamily.inclusion_closedImmersion`
- `def OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families.FlatClosedFamily.ofEmbedding`
- `def OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families.FlatClosedFamily.ofEmbeddingIso`

### `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.BaseChange`

- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.BaseChange.closedFamilyBaseChange_isPullback`

Other public declarations in this module (not modified, available under the same names):

- `def OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.BaseChange.closedFamilyBaseChangeMap`
- `def OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families.FlatClosedFamily.baseChange`
- `def OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families.FlatClosedFamily.baseChangeIso`

### `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.Transport`

- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.Transport.closedFamilyTransport_isPullback`
- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families.FlatClosedFamily.ext`

Other public declarations in this module (not modified, available under the same names):

- `def OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families.FlatClosedFamily.pullbackAlong`

### `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations`

- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations.ProjectivePresentation.proper`
- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations.QuasiProjectivePresentation.separated`

Other public declarations in this module (not modified, available under the same names):

- `abbrev OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations.coordinateRing`
- `abbrev OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations.coordinateGrading`
- `instance OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations.coordinateGradedAlgebra`
- `def OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations.degreeZeroConstants`
- `instance OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations.coordinateRing_finiteType_over_zero`
- `def OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations.affineProjectiveSpace`
- `instance OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations.affineProjectiveSpace_proper`
- `def OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations.projectiveSpaceOver`
- `instance OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations.projectiveSpaceOver_proper`
- `structure OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations.ProjectivePresentation`
- `structure OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations.QuasiProjectivePresentation`

### `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientTests`

- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientTests.affineIdealCoefficient_unique`
- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientTests.affineIdealCoefficient_test`
- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientTests.affineIdealCoefficient_of_tests`

Other public declarations in this module (not modified, available under the same names):

- `def OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientTests.IsAffineIdealCoefficient`

### `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Closed.ImmersionIdealEmbedding`

- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Closed.ImmersionIdealEmbedding.ideal_comap_map_closed`
- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Closed.ImmersionIdealEmbedding.ideal_map_closed_injective`
- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Closed.ImmersionIdealEmbedding.ideal_map_comap_closed`
- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Closed.ImmersionIdealEmbedding.ideal_map_closed_range`

### `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Ideal.PullbackVanishing`

- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Ideal.PullbackVanishing.ideal_comap_iso_eq_bot_iff`
- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.Ideal.PullbackVanishing.pullback_ideal_vanishing_comp`

### `OAI.AlgebraicGeometry.HilbertScheme.Presentations.KernelFlatBaseChange`

- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.KernelFlatBaseChange.toImage_schemeTheoreticallyDominant`
- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.KernelFlatBaseChange.kernel_flat_baseChange`
- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.KernelFlatBaseChange.ideal_vanishing_flat_baseChange`

### `OAI.AlgebraicGeometry.HilbertScheme.Presentations.SpectrumIdealCoordinates`

- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.SpectrumIdealCoordinates.spectrumIdealCoordinates_map`
- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.SpectrumIdealCoordinates.spectrumIdealCoordinates_comap`
- `OAI.AlgebraicGeometry.HilbertScheme.Presentations.SpectrumIdealCoordinates.spectrumIdealCoordinates_kernel`

Other public declarations in this module (not modified, available under the same names):

- `def OAI.AlgebraicGeometry.HilbertScheme.Presentations.SpectrumIdealCoordinates.spectrumIdealCoordinates`

## 5. License Boundary

- The 11 files under `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/...` are verbatim Apache-2.0 ports (modulo import path prefixes and the added provenance comment block) from `openai/math` at commit `25d68c071b4859f800ddbe07a3d51f37830104d2` and remain licensed under the **Apache License 2.0**, retaining `Copyright (c) 2026 OpenAI. All rights reserved.`
- Their provenance comment blocks cite `LICENSES/Apache-2.0.txt` (already present on `main` from PR #17; untouched by this port) and `NOTICE`. `NOTICE` contains a dedicated block `Additional third-party notice: OpenAI math IdealCoefficientBaseChange bundle port (Apache License 2.0)` listing all 11 upstream paths, local paths, commit, and copyright.
- **MITNC-1.0 boundary is unchanged:** This repository's MIT + NO CLAUDE License (`MITNC-1.0`, see `LICENSE`) applies only to original project contributions of this repository (such as this documentation file and edits to original project files). It does **not** relicense the 11 Apache-2.0 ported files or any portion of upstream Apache-2.0 code they contain.

## 6. Role in P2 and P4 (and downstream P3 Track B)

This bundle implements item **P2.1** of `docs/HigherDimRuleRoadmap2026.md` (`IdealCoefficientBaseChange.lean`, `Scheme.{u}`) and provides the upstream `HilbertConstruction` / `HilbertScheme.Presentations` dependency closure needed for it to compile self-contained on `v4.34.1`:

1. **P2 thin `v4.34.1` infrastructure reuse layer:** Provides universe-polymorphic `Scheme.{u}` affine ideal coefficient base-change machinery (`affineIdealCoefficient_baseChange`) without universe lifting — ideal coefficients for flat sources commute with every affine base change, including non-Noetherian test algebras.
2. **Relative Cartier / closed subscheme infrastructure:**
   - `Closed.Families` defines `FlatClosedFamily` (flat, locally finitely presented closed subfamilies over an arbitrary `Scheme.{u}` base) with `proper`, `ofEmbedding`, and `ofEmbeddingIso`;
   - `ClosedFamily.BaseChange` and `ClosedFamily.Transport` establish pullback squares (`closedFamilyBaseChange_isPullback`, `closedFamilyTransport_isPullback`), functorial transport, and pullback compatibility of flat closed families;
   - `Projective.ProjectivePresentations` constructs `projectiveSpaceOver` / `affineProjectiveSpace` over `Scheme.{u}` with properness proofs and `ProjectivePresentation` / `QuasiProjectivePresentation` (properness and separatedness lemmas), supporting Hilbert scheme / Quot-style presentations of relative Cartier divisors.
3. **Affine ideal / kernel base-change calculus:** `KernelFlatBaseChange` (`kernel_flat_baseChange`, `ideal_vanishing_flat_baseChange`, `toImage_schemeTheoreticallyDominant`), `ImmersionIdealEmbedding` (ideal sheaf map/comap along closed immersions), `PullbackVanishing` (`pullback_ideal_vanishing_comp`), `SpectrumIdealCoordinates` (equivalence between scheme ideal sheaves on `Spec R` and `Ideal R`), and `IdealCoefficientTests` (uniqueness and test-algebra characterization `affineIdealCoefficient_test` / `affineIdealCoefficient_of_tests`) give reusable `Scheme.{u}` lemmas for comparing ideal sheaves and coefficient ideals under flat base change.
4. **P3 Track B and P4 usage:** Track B (weighted initial-order / `Fitt₀` / ideal-coefficient functorial divisor rules) uses `IsAffineIdealCoefficient` and `affineIdealCoefficient_baseChange` to state and prove strict flat base-change preservation of ideal-coefficient conditions over arbitrary `Scheme.{u}` test bases. In P4 (scheme-level `R₂(L)` §3.1 closure, relative Cartier divisor rules, and representative independence under `L ↦ L ⊗ p^* N`), these closed-family base-change/pullback and flat-kernel lemmas supply the `Scheme.{u}` ideal-sheaf transport infrastructure without introducing any non-standard axioms or placeholders.

## 7. Verification

- Cloud-only verification in GitHub Actions (`Lean Action CI`, `.github/workflows/lean_action_ci.yml`): `leanprover/lean-action@v1` builds the `BirkarProblem6` target (including all 11 root-imported vendor modules), then `bash gate.sh` verifies:
  1. zero forbidden placeholder/custom-assumption tokens in code comments-stripped scan across `BirkarProblem6/**/*.lean` and `BirkarProblem6.lean` (which covers all 11 ported files);
  2. `lake env lean Audit.lean` output only uses subsets of `{propext, Classical.choice, Quot.sound}` for every listed declaration (including the 26 ported public theorems above), with zero `sorryAx` (checked by `gate.sh` on build output).

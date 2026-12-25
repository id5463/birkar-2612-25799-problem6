/-!
# External Citations and Verified Provenance Registry

This module records the exact upstream declarations and preprints referenced
by this project, without introducing any `axiom` or `sorry` into the Lean
environment. All theorems in `BirkarProblem6` take external comparison bounds
as explicit structure hypotheses so that `#print axioms` reports only standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 1. Birkar `arXiv:2612.25799v1`
- Title: *Functorial divisor rules and moduli of polarised varieties*
- Author: Caucher Birkar (published 2026-12-16, 80 pages)
- Key sections aligned in this repository:
  - §2.3, §2.6 (`NumericalData`, `PhiSet`, stable minimal models)
  - §3.1 (`prop-rule-natural-transformation`, `lem-mumford-divisors-fibrewise`)
  - §3.2 (`prop-rule-numerical-data`, `targetVolumePoly`, `targetGamma`)
  - §3.3 (`prop-rule-moduli-morphism`, `prop-reconstruction-criterion`, torsion bound)
  - §4.3–4.4 (`thm-relative-cokernel-div-with-boundary`, `thm-cokernel-functorial-div-rules`)
  - §5.1–5.2 (`prop-relative-jet-divisors`, Theorem 1.3)
  - §6.10 (`subsec-evaluation`, snake lemma `ker γ_A ≃ ker j_A¹`, `coker γ_A ≃ coker j_A¹`)
  - Introduction Problems (5) and (6)

## 2. OpenAI `openai/math` repository
- Inspected commits: `d8a83e95f2784780115951f4e26343f0de305676` (2026-12-15) and
  `main` commit `25d68c071b4859f800ddbe07a3d51f37830104d2` (2026-12-20 UTC)
- Lean toolchain (`lean/lean-toolchain`): `leanprover/lean4:v4.34.1` at both commits
  (Lean `v4.36.0` belongs to `facebookresearch/atlas-lean` and `AxiomMath/MMP`,
  not to `openai/math`)
- Mathlib commit (`lean/lake-manifest.json`): `d13f23b723b8a846827a245b89c10fc7d3f11612`
  (`v4.34.1`, identical to this repository)

### Unconditional theorem inside Comparator-checked closures (not itself a `formalization.yaml` entry):
- `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.exists_pf`
  (`lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Global.lean:20`) —
  establishes `ColdPrice.ProductFormula` over any algebraic extension of `ℚ`,
  abstracted as an explicit hypothesis structure by `BirkarProblem6.UsageB.ColdPriceSamplePF`.
  `ColdPrice.exists_pf` is **not itself** a named `formalization.yaml` entry; it is an
  unconditional `public theorem` inside the Comparator-checked dependency closure
  (`permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`) of the catalogued
  `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis`
  (`ComparatorChallenges/ExtendedRiemannHypothesis.json`) and is likewise used in the
  proof of `BealConjecture.beal_conjecture` (`Beal/Gauss/ConstantTensors.lean`;
  `ComparatorChallenges/Beal.json`, same `permitted_axioms`). Its full 242-module
  transitive `OAI` import closure was statically verified to have zero
  `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`extern` tokens (comments
  and strings stripped) and to import only `OAI` and `Mathlib` modules.

### Verified cataloged declarations in `lean/formalization.yaml`:
- `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis`
  (`lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean`,
   `ComparatorChallenges/ExtendedRiemannHypothesis.json`)
- `OAI.NumberTheory.ABC.abc`
  (`lean/OAI/NumberTheory/ABC/Main.lean`, `ComparatorChallenges/ClassicalABC.json`)
- `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`
  (`lean/OAI/NumberTheory/ABC/Effective/Main.lean`, `ComparatorChallenges/EffectiveABC.json`)
- `BealConjecture.beal_conjecture`
  (`lean/OAI/NumberTheory/Beal/GCD.lean`, `ComparatorChallenges/Beal.json`)
- `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`
  (`lean/OAI/NumberTheory/EffectiveVojta/SolverTheorems.lean`,
   `ComparatorChallenges/EffectiveVojta.json`)

### Preprints modeled via explicit hypothesis structures (no standalone Lean file verified in `openai/math/lean` at commit `d8a83e95`):
- OpenAI (Dec 14, 2026), *Simultaneous adelic comparison and arithmetic tensor geometry*,
  Theorem 1.3 (`thm:A3`), Definitions `def:restriction`, `def:A-price`, eq. `eq:A-scale`.
  Modeled by `BirkarProblem6.TensorGeometry.PlacedPrice` and
  `BirkarProblem6.UsageB.SimultaneousComparisonBound`.
- OpenAI (Dec 11, 2026), *Adelic comparison for tensors and Hodge filtrations*,
  Theorem A.1 (`thm:Aprices`) and §H1 (`sec:H1`).
  Modeled by `BirkarProblem6.UsageB.arch_width_shift_penalty`,
  `BirkarProblem6.UsageB.dec11_implies_dec14_gap_sum`, and
  `BirkarProblem6.Rules.VHSCertificate`.

### Unconditional matrix realizations proved directly in this repository:
- `BirkarProblem6.TensorGeometry.int_matrix_simultaneous_comparison`
  (OpenAI Dec 14 §1 opening theorem over `ℤ`, sharpened by `-(λ/2) log q` via Hadamard + AM–GM).
- `BirkarProblem6.Rules.functionField_simultaneous_comparison`
  (exact `k[t]` function-field analogue over any field `k`, including `ℂ`, with zero Hadamard loss).

## 3. Alpöge–Anonymous–Claude (Dec 14/16, 2026 Readable Edition)
- Repository: `github.com/AndrewVSutherland/alpoge-anon-claude`
  (commit `91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14`, mirrored/annotated also in
  `github.com/1337isnot1337/alpoge-lean-deobfuscated`)
- Toolchain: Lean `v4.34.1`, Mathlib `d13f23b` (identical to this repository)
- Verification (`VERIFICATION.md`): 41/41 published statements, 448/448 target checks,
  50/50 whole-closure replays, 480/480 further-theorem checks (standard axioms only)
- Modeled as explicit hypothesis structures (NOT a Lake dependency and NOT
  checked via `lake comparator`) in `BirkarProblem6/UsageB/AlpogeVerifiedBridges.lean`:
  `TensorRestriction`, `VojtaConjecture`, `BogomolovMiyaokaYau`, `ManyTermAbc`.
-/

namespace BirkarProblem6.ExternalCitations

/-- Provenance metadata entry for an external formalized declaration or preprint. -/
structure CitationRecord where
  label : String
  repoOrPaper : String
  commitOrDate : String
  declaration : String
  status : String

def birkar2026 : CitationRecord where
  label := "Birkar2026"
  repoOrPaper := "arXiv:2612.25799v1"
  commitOrDate := "2026-12-16"
  declaration := "§§2.3, 2.6, 3.1-3.3, 4.3-4.4, 5.1-5.2, 6.10, Problems (5)-(6)"
  status := "source preprint aligned directly from LaTeX"

def oaiColdPricePF : CitationRecord where
  label := "OAI-ColdPrice-PF"
  repoOrPaper := "github.com/openai/math"
  commitOrDate := "d8a83e95f2784780115951f4e26343f0de305676"
  declaration := "OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.exists_pf"
  status := "unconditional theorem in Price/Global.lean (not itself in formalization.yaml); inside Comparator-checked closure of riemannHypothesis and used by Beal (standard axioms only)"

def oaiDec14Simultaneous : CitationRecord where
  label := "OAI-Dec14-Simultaneous"
  repoOrPaper := "github.com/openai/math/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026"
  commitOrDate := "2026-12-14"
  declaration := "Theorem 1.3 (thm:A3), Definitions def:restriction / def:A-price, eq:A-scale"
  status := "modeled as explicit structure hypothesis (SimultaneousComparisonBound)"

def oaiDec11Hodge : CitationRecord where
  label := "OAI-Dec11-Hodge"
  repoOrPaper := "github.com/openai/math/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026"
  commitOrDate := "2026-12-11"
  declaration := "Theorem A.1 (thm:Aprices), §H1 (sec:H1)"
  status := "modeled as explicit structure hypothesis (VHSCertificate / dec11_implies_dec14_gap_sum)"

def oaiCatalogedResults : List CitationRecord :=
  [ birkar2026, oaiColdPricePF, oaiDec14Simultaneous, oaiDec11Hodge
  , { label := "OAI-ABC"
    , repoOrPaper := "github.com/openai/math"
    , commitOrDate := "d8a83e95f2784780115951f4e26343f0de305676"
    , declaration := "OAI.NumberTheory.ABC.abc (ComparatorChallenges/ClassicalABC.json)"
    , status := "cataloged in lean/formalization.yaml" }
  , { label := "OAI-EffectiveABC"
    , repoOrPaper := "github.com/openai/math"
    , commitOrDate := "d8a83e95f2784780115951f4e26343f0de305676"
    , declaration := "OAI.NumberTheory.ABC.Effective.explicit_abc_bound (ComparatorChallenges/EffectiveABC.json)"
    , status := "cataloged in lean/formalization.yaml" }
  , { label := "OAI-Beal"
    , repoOrPaper := "github.com/openai/math"
    , commitOrDate := "d8a83e95f2784780115951f4e26343f0de305676"
    , declaration := "BealConjecture.beal_conjecture (ComparatorChallenges/Beal.json)"
    , status := "cataloged in lean/formalization.yaml" }
  , { label := "OAI-EffectiveVojta"
    , repoOrPaper := "github.com/openai/math"
    , commitOrDate := "d8a83e95f2784780115951f4e26343f0de305676"
    , declaration := "OAI.NumberTheory.EffectiveVojta.Solvers.coverage (ComparatorChallenges/EffectiveVojta.json)"
    , status := "cataloged in lean/formalization.yaml" }
  , { label := "Alpoge-TensorRestriction"
    , repoOrPaper := "github.com/AndrewVSutherland/alpoge-anon-claude"
    , commitOrDate := "91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14"
    , declaration := "MulUnusedSectionVarsTheory.MeasureSubgroupEquivCondition (projects/06-vojta/src/Q/WittVectorsAndTensors/TensorValuationMetrics/Matrix.lean)"
    , status := "readable edition verified (448/448 target checks, 50/50 replays, 480/480 further checks; Lean v4.34.1)" }
  , { label := "Alpoge-Vojta"
    , repoOrPaper := "github.com/AndrewVSutherland/alpoge-anon-claude"
    , commitOrDate := "91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14"
    , declaration := "VojtaConjecture.Statement (projects/06-vojta/src/Statements/VojtaConjectureProved.lean)"
    , status := "verified by 8 independent checkers (con-leche, con-ron, nanoda, Lean default/paranoid, lake comparator, lean4lean)" }
  , { label := "Alpoge-BMY"
    , repoOrPaper := "github.com/AndrewVSutherland/alpoge-anon-claude"
    , commitOrDate := "91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14"
    , declaration := "BogomolovMiyaokaYau.Statement (projects/02-sharp-mordell-faltings-bmy/src/Statements/BogomolovMiyaokaYauProved.lean)"
    , status := "verified by 8 independent checkers (Lean v4.34.1, Mathlib d13f23b)" }
  , { label := "Alpoge-ManyTermAbc"
    , repoOrPaper := "github.com/AndrewVSutherland/alpoge-anon-claude"
    , commitOrDate := "91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14"
    , declaration := "ExplicitBounds.SubspaceTheorem.manyTermAbc_computable (further/statements/ManyTermAbc.lean)"
    , status := "verified among 60 standalone further theorems (480/480 checks)" }
  , { label := "Makela2026"
    , repoOrPaper := "arXiv:2608.26080v1"
    , commitOrDate := "2026-08-26"
    , declaration := "Theorem 1.1, Remark 1.2, Corollaries 1.3-1.5, Lemma 3.1, Example 3.2"
    , status := "PDF/HTML preprint verified directly; algebraic/sign core proved in StringTheory/BridgelandAndFourierMukai.lean" }
  , { label := "OAI-033-Iitaka"
    , repoOrPaper := "github.com/openai/math (CONTENTS.md #033)"
    , commitOrDate := "2026-09-26"
    , declaration := "lean/docs/033.md (LogKodairaFiberNegative.lean)"
    , status := "Lean doc verified: negative-fiber branch only formalized in Lean; finite/negative-base branches PDF-only" }
  , { label := "OAI-039-MaxSeshadri"
    , repoOrPaper := "github.com/openai/math (CONTENTS.md #039)"
    , commitOrDate := "2026-09-23"
    , declaration := "lean/docs/039.md (Nagata.lean, MaximalSeshadriConstants.lean)"
    , status := "Lean comparator statement inspected directly (Scheme-level AlgebraicGeometry in Mathlib)" }
  , { label := "OAI-034-037-038-041-055"
    , repoOrPaper := "github.com/openai/math (CONTENTS.md #034, #037, #038, #041, #055)"
    , commitOrDate := "2026-09 to 2026-10"
    , declaration := "slc log CY index (#034), ODP volume gap (#037), Fujita freeness (#038), hyperkahler SYZ (#041), CY3 Bridgeland/Gepner (#055)"
    , status := "cataloged PDF preprints only (no Lean comparator doc verified)" }
  ]

end BirkarProblem6.ExternalCitations

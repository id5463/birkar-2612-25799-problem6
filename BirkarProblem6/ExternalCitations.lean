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
- Inspected commit: `d8a83e95f2784780115951f4e26343f0de305676` (2026-12-15)
- Lean toolchain: `leanprover/lean4:v4.34.1`
- Mathlib commit: `d13f23b723b8a846827a245b89c10fc7d3f11612` (`v4.34.1`)

### Verified cataloged declarations in `lean/formalization.yaml`:
- `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.exists_pf`
  (`lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Global.lean`) —
  establishes `ColdPrice.ProductFormula` over any algebraic extension of `ℚ`,
  mirrored verbatim by `BirkarProblem6.UsageB.ColdPriceSamplePF`.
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
  status := "present in lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Global.lean (0 sorry matches in Price/ via gh search)"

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
  ]

end BirkarProblem6.ExternalCitations

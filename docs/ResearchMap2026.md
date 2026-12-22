# Research Map 2026: Direction → Carrier

**Status (2026 edition), 截至 `2026-12-22T15:25Z`:** the routing table for `id5463/birkar-2612-25799-problem6`. It maps every
research direction — the four formal threads, the extension lines, the master-plan phases, and the
companion repositories — onto the place where that direction is actually carried: Lean modules on
`main`, repository documents, the paper sections of the unified framework, and the artefacts a
reader can re-run.

**Companions:**
- Framework and paper outline: [`docs/UnifiedFramework2026.md`](UnifiedFramework2026.md).
- Current state, PR and CI evidence: [`docs/NEXT.md`](NEXT.md).
- Phased plan beyond `d = 1`: [`docs/HigherDimRuleRoadmap2026.md`](HigherDimRuleRoadmap2026.md).

This file carries no Lean statement. Everything below is a pointer; module names, file counts and
CI numbers were read from `main` when this file was committed, and anything that can move (open
PRs, CI runs, metrics) is stated with "以 PR / 仓库页为准" where it is not stable.

---

## 1. Paper section plan (working 9-section edition)

[`UnifiedFramework2026.md`](UnifiedFramework2026.md) §4 sketches the paper in 8 sections. For the
carrier map below, the formalization section and the closing section are split, so the working
outline is:

| § | Content | Primary carriers |
| --- | --- | --- |
| 1 | Introduction: Birkar Problem (6), the four threads, the dictionary, the main theorem | `UnifiedFramework2026.md` §1–§3, this file |
| 2 | Polarised varieties, functorial divisor rules, numerical data `(c', Γ', σ')`, coarse-moduli natural transformations | `Core/NumericalData`, `Core/DivisorRule`, `Core/FunctorialDivisorRulePoly` |
| 3 | From presentations to canonical divisors: `Fitt_0`, maximal minors, base change, intrinsic Smith normal form, jet divisors `R_m`, §6.10 snake lemma | `Rules/CokernelAndMinors`, `Rules/SmithNormalForm`, `Rules/PrincipalPartsAndForms` |
| 4 | Arithmetic tensor-geometry loss `Δ_{E,λ}`, derivatives, tensor additivity, global comparison over `ℤ` and `k[t]`, threshold bounds | `TensorGeometry/*`, `Rules/FunctionFieldHeight`, `UsageB/AdelicBoundsAndThresholds` |
| 5 | The HMTC theorem: proved cases, conditional geometric form, and the Alpöge premise layer | `UsageB/UnifiedPipeline`, `UsageB/AlpogeVerifiedBridges`, `Problem6Instance` |
| 6 | Sharp Weierstrass models: discriminant, 7-brane `D_c`, K3/CY3/CY4 thresholds, `R₂(ℒ)`, `D_{α,β}`, unbounded collisions (+ geometric appendix) | `StringTheory/*` |
| 7 | Lean 4 formalization: architecture, zero custom axioms, CI gate, audited inventory, reproducibility; the `d = 1` flex chain in detail | `BirkarProblem6.lean`, `Audit.lean`, `gate.sh`, flex modules |
| 8 | Artefacts: this repository and the companion full-paper repository | both repositories, `NOTICE`, `LICENSES` |
| 9 | Outlook: open Problem (6) directions and the `d ≥ 2` tracks | `HigherDimRuleRoadmap2026.md` §4 P3 |

---

## 2. Direction → carrier map

Notation: `m` = Lean module under `BirkarProblem6/` on `main`; `d` = document under `docs/` on
`main`. Module names are relative to `BirkarProblem6/`.

| Direction | Lean carriers on `main` | Document carriers | Paper section | Status |
| --- | --- | --- | --- | --- |
| **Direction 1 — Birkar Problem (6) rule engine** (functorial divisor rules, moduli of polarised varieties) | `Core/NumericalData`, `Core/DivisorRule`, `Core/FunctorialDivisorRulePoly`, `Rules/CokernelAndMinors` (`Fitt_0`, `maxMinorIdeal_*`), `Rules/SmithNormalForm`, `Rules/PrincipalPartsAndForms` (jets, §6.10 snake lemma), `Rules/CartierZeroRule`, `Rules/RuleComparisonAndHigherDiag`, `Problem6Instance`, `Rules/CartierDivisorRuleInstance` | `d/Problem6Instance.md`, `d/CartierDivisorRuleInstance.md`, `d/BirkarProblem6Synthesis.md`, `d/LookupBeforeWrite.md` | §2–3 | Landed (PRs #1–#13 range, continuously audited) |
| **Direction 2 — Usage B** (arithmetic tensor geometry, height/multiplicity bounds) | `TensorGeometry/PlacedTensorPrice`, `TensorGeometry/MatrixAndHeightProof`, `TensorGeometry/PlacedTensor3D`, `Rules/FunctionFieldHeight`, `UsageB/AdelicBoundsAndThresholds`, `UsageB/ExamplesAndSmithBridge`, `UsageB/UnifiedPipeline`, `UsageB/CurveFamilyAndTensorExamples`, `UsageB/WeierstrassFlexUsageB`, `UsageB/EllipticPnBirkarCore`, `UsageB/BirkarProblem6Synthesis`, `UsageB/OpenAISync2026`, `UsageB/OpenAISyncPhase2` | `d/WeierstrassFlexUsageB.md`, `d/EllipticPnBirkarCore.md`, `d/OpenAISync2026.md`, `d/OpenAISyncPhase2.md`, `d/BirkarProblem6Synthesis.md` | §4–5 | Landed (PR #2 plus the Usage B core) |
| **Direction 3 — Alpöge premise layer** (comparison hypotheses feeding the threshold bounds) | `UsageB/AlpogeVerifiedBridges` (`TensorRestriction`, `VojtaInequalitySample`, `BMYCurveSample`, `ManyTermAbcSample`), `ExternalCitations` | `d/ExternalLean4LookupReport2026.md`, `d/LookupBeforeWrite.md` | §5 (hypotheses) | Explicit-hypothesis layer only; no upstream proof wired in |
| **Direction 4 — F-theory / CY3 / log pairs / blow-ups** (models, sharp constants, witnesses) | `StringTheory/Weierstrass7Brane`, `StringTheory/WeierstrassHigherDim`, `StringTheory/WeierstrassHigherDimTangent`, `StringTheory/WeierstrassFermatAllDim`, `StringTheory/WeierstrassProjective`, `StringTheory/Cy3LctSharp`, `StringTheory/Cy3SingularLocus`, `StringTheory/Cy3WeightedBlowupLct`, `StringTheory/BlowupLogDiscrepancy`, `StringTheory/BridgelandAndFourierMukai`, `Vendor/LogPairs`, `Vendor/LogPairsWitness`, `Vendor/AffineLogThresholds`, `Vendor/ExteriorPowerGrading` | `d/StringTheoryDivisorRules.md`, `d/Cy3SingularLocus.md`, `d/Cy3WeightedBlowupLct.md`, `d/WeierstrassHigherDim.md`, `d/WeierstrassHigherDimTangent.md`, `d/WeierstrassFermatAllDim.md`, `d/LogPairsPort.md`, `d/archive/LogPairsAglibDraft.lean.txt` | §6 + geometric appendix | Landed; sharpness/obstruction evidence for §5(D) |
| **Extension line — `d = 1` flex / `R₂(ℒ)`** (origin-fixed and origin-free elliptic flex rules, reduced quotients, tangent contact, coefficient candidate) | `StringTheory/WeierstrassFlex`, `StringTheory/WeierstrassFlexProjective`, `StringTheory/WeierstrassFlexReducedQuotient`, `StringTheory/WeierstrassFlexProjectiveReduced`, `StringTheory/WeierstrassFlexPointSet`, `StringTheory/WeierstrassFlexSupportPoints`, `StringTheory/WeierstrassJetCartierBridge`, `StringTheory/WeierstrassJetWronskian`, `StringTheory/WeierstrassPsiSeparable`, `StringTheory/WeierstrassTangentContact`, `StringTheory/PolarizedFlexLevel`, `StringTheory/RelativePicLevelBridge`, `StringTheory/WeierstrassCoefficientDivisor` | `d/WeierstrassFlex.md`, `d/WeierstrassFlexProjective.md`, `d/WeierstrassFlexReducedQuotient.md`, `d/WeierstrassFlexProjectiveReduced.md`, `d/WeierstrassFlexPointSet.md`, `d/WeierstrassFlexSupportPoints.md`, `d/WeierstrassJetCartierBridge.md`, `d/WeierstrassJetWronskian.md`, `d/WeierstrassPsiSeparable.md`, `d/WeierstrassTangentContact.md`, `d/PolarizedFlexLevel.md`, `d/RelativePicLevelBridge.md`, `d/WeierstrassCoefficientDivisor.md`, `d/OriginFreeR2RuleSpec.md` | §6–7 | Landed (PRs #1, #3–#8, #10–#14, #16, #23; the `R₂` spec is PR #9). Follow-on line-contact PR #25 (`agent/line-contact-vanishing`, head `95a614c6`) is open, not merged, 截至 `2026-12-22T15:25Z` |
| **P1.2 — universal singular-inclusive flex family** (`Δ = 0`, no `[W.IsElliptic]`, over `Spec ℤ[1/3][f,g]`) | Target module `StringTheory/WeierstrassFlexUniversal.lean` — **not on `main`**; PR #18 (`agent/flex-universal`) is open and its CI is still being repaired | `d/NEXT.md` (P1.2), `d/HigherDimRuleRoadmap2026.md` §4 P1 | §7 / future work | In progress — 截至 `2026-12-22T15:25Z` head `b449b763`, head run `51089630731` `failure`; 以 PR 页为准 |
| **P2 — `v4.34.1` infrastructure reuse** (`openai/math` ports, Apache-2.0) | `Vendor/OpenAILocalMultiplier` (PR #17), plus 31 `Vendor/OAI` module files: 6 under `Vendor/OAI/AlgebraicGeometry/Quotients/FiniteDescent/` (PR #20 `Seesaw` bundle), 6 under `.../HilbertScheme/Presentations/` and 19 under `.../AbelianModuli/HilbertConstruction/` (PR #22 `IdealCoefficientBaseChange` bundle) | `d/PortLocalMultiplier.md`, `d/PortSeesaw.md`, `d/PortIdealCoeffBaseChange.md`, `d/OpenAISync2026.md`, `d/OpenAISyncPhase2.md`; licensing in `NOTICE`, `LICENSES/Apache-2.0.txt` | §8 (artefact / provenance) | 3 bundles merged; `CartierSections/WeightIdeals.lean` still to port (delegated — 以 PR 页为准) |
| **P3 — `d ≥ 2` tracks** (Track B weighted initial-order / `Fitt₀` / ideal-coefficient rule; Track A Seshadri-boundary; Track C Fano-contraction uniform Cartier sections) | Reusable assets already on `main`: `Rules/CokernelAndMinors`, `Rules/SmithNormalForm`, `Rules/FunctionFieldHeight`, `StringTheory/WeierstrassHigherDim`, `StringTheory/Cy3WeightedBlowupLct`, plus the P2 ports above | `d/HigherDimRuleRoadmap2026.md` §3–§4 P3 (Track B primary, A secondary, C long-term) | §9 (outlook) | Not implemented — no `d ≥ 2` rule module exists |
| **P4 — scheme-level `R₂(L)` §3.1 closure** (`S_{Ξ'}` target membership, representative independence, `Pic(X/S) ↪ MCl(X/S)`, curve `IsSLC`/`IsKlt` + `vol`) | Open contract items in `d/OriginFreeR2RuleSpec.md`; landing zone is `StringTheory/PolarizedFlexLevel`, `StringTheory/RelativePicLevelBridge`, `Rules/CartierDivisorRuleInstance`, with Aglib curve-Picard material | `d/OriginFreeR2RuleSpec.md` (proof/interface contract) | §7 (formalization) / §9 (outlook) | Not closed |
| **Companion full-paper repository** (`id5463/birkar-2026-functorial-divisor-rules`, PaperLib `v4.37.0`, `paper-map.json` schema `2.0.0` line-partition ledger) | — (separate repository; `smmObj` proxies here are explicitly not Birkar's `S_{Ξ'}`) | Its own `README.md` and `docs/NEXT.md` hold the machine-verified metrics; `d/NEXT.md` records only a snapshot | §8 (companion artefact) | 截至 `2026-12-22T15:25Z` that repo's `main` is `65e6ae988c5758cee711e35c59291527444e1ef6` (merge of its PR #12, the Weierstrass 2-jet Wronskian & Ψ₃ bridge lemmas) with `main` CI green; its README reported theorems proved `0 / 61`, definitions `2 / 134`, equations `3 / 403`, connective prose `0` — 见全文仓 README 最新指标 |
| **Unified framework + paper (Paper I)** | — | `d/UnifiedFramework2026.md` (framework, HMTC statement, paper plan), `d/ResearchMap2026.md` (this map) | Paper I itself | Framework documents landed; no `paper/` directory exists on `main` yet |

---

## 3. Repository artefacts (what a reader re-runs)

| Artefact | Role |
| --- | --- |
| `BirkarProblem6.lean` | Root import file; imports 84 modules under `BirkarProblem6/` |
| `Audit.lean` | Headline-declaration audit (`#print axioms` inventory) |
| `gate.sh` | Scans `BirkarProblem6/**/*.lean` plus `BirkarProblem6.lean` (85 files) for `sorry`/`admit`/`axiom`/`implemented_by`/`extern`, then runs the audit gate |
| `.github/workflows/lean_action_ci.yml` | `Lean Action CI`: `Build Lean project` + `Run gate verification`; the only place Lean is built (never locally) |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Build configuration, pins, `leanprover/lean4:v4.34.1` |
| `NOTICE`, `LICENSE`, `LICENSES/Apache-2.0.txt` | MITNC-1.0 for original contributions; Apache-2.0 boundaries for vendored ports |
| `docs/NEXT.md` | Single current progress record: status, PR/CI evidence, P0–P4 phases |

---

## 4. Reading the map

1. Start at [`docs/NEXT.md`](NEXT.md) for *what is true right now* (open PRs, CI runs, phases).
2. Use this file to find the module and document that carries a given direction.
3. Use [`docs/UnifiedFramework2026.md`](UnifiedFramework2026.md) for how the directions fit into one
   theorem and how the paper is organised.
4. Treat every "in progress" row as a claim about a PR, not about `main`; read the PR page.

## 5. Maintenance rule

Update this file when a direction changes carrier — a new module becomes the primary carrier of a
direction, a PR merges into a phase row, or a paper section is renamed. Do not restate CI run
numbers here: those belong to `docs/NEXT.md`. Do not restate the companion repository's metrics:
point at its README.

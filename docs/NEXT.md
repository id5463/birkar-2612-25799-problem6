# Current work and handoff

This is the single current progress record for the repository. Replace the
status and evidence below at each stable checkpoint; do not create competing
progress files.

Every state claim below is **截至核实时点** (as of one verification timestamp, given in each
section) and is read from the GitHub API and from GitHub Actions job logs. Anything that can move
between reads — open PRs, PR CI, the companion repository's metrics — is explicitly marked
"以 PR 页 / 仓库页为准" instead of being frozen here.

## Active status (`main` after PR #24 docs sync) — 截至 `2026-12-22T15:25Z`

- `main` HEAD: `4f2fbc5efe41b2c959c70dead4a911a35add9545` (merge commit of PR #24; docs only).
- Latest `main` push CI: `Lean Action CI` run
  [51092581496](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/51092581496)
  — `completed` / `success` (created `2026-12-22T15:13:31Z`, finished `15:15:55Z`); steps
  `Build Lean project` and `Run gate verification` both `success`.
- Gate output from that run's job log:
  - `OK: Scanned 85 Lean files; zero sorry/admit/axiom/implemented_by/extern in code.`
  - `OK: Audited 605 declarations (11 axiom-free, 594 using only subsets of ['Classical.choice', 'Quot.sound', 'propext']).`
- Those numbers are unchanged across the docs-only merge: the PR #24 head run
  [51091708699](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/51091708699)
  (sha `58de69bf`) logged the same `Scanned 85` / `Audited 605`, and the previous `main` push run
  [51056942523](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/51056942523)
  (sha `7475e44`, PR #23) did too. A docs change cannot move them: `gate.sh` scans exactly
  `BirkarProblem6/**/*.lean` + `BirkarProblem6.lean`.
- The 85 files are the 84 modules imported by `BirkarProblem6.lean` plus `BirkarProblem6.lean`
  itself.
- Toolchain: `leanprover/lean4:v4.34.1` (`lean-toolchain`).

Recent consecutive `main` push CI successes (`Lean Action CI`, all `completed` / `success`; listed
in merge order, one row per merged PR):

| PR | merge commit | `main` push run |
| --- | --- | --- |
| #14 reduced affine flex quotient | `d6cdbd46c68edeeae71e2155470cea7025465d2c` | [51039016019](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/51039016019) |
| #15 P0 cleanup + archive unimported WIP | `2bf67faa8e83974e1af4c93890b8f20b7b0832c0` | [51039122981](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/51039122981) |
| #17 P2 `LocalMultiplier` port | `aed0f9bd6c19a7e50c867845a2a7b744d9bef662` | [51042939548](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/51042939548) |
| #16 P1.1 reduced projective flex section ring | `4b8451445db19b19e130b2682f55b1d717cd3a0b` | [51044410481](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/51044410481) |
| #19 P0 closeout: NEXT sync + PR14 binder warnings | `3f4c90d876dd54aaf658ba4b070c79a4de9c8fdf` | [51048648470](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/51048648470) |
| #20 P2 `Seesaw` bundle port | `d2d4f8e790309816bc93fe74a91bdb5e4eca19fe` | [51050047112](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/51050047112) |
| #22 P2 `IdealCoefficientBaseChange` bundle port | `e98f0e3fe27d5278202608ebe916664fee690b4d` | [51052124810](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/51052124810) |
| #23 tangent contact order 3 at flex / 2 elsewhere | `7475e440e7d680649a24ecef85d63812db657ed8` | [51056942523](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/51056942523) |
| #24 docs: unified framework + research map + NEXT sync | `4f2fbc5efe41b2c959c70dead4a911a35add9545` | [51092581496](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/51092581496) |

## Open PR and known maintenance items — 截至 `2026-12-22T15:25Z`

Checked via the GitHub API together with the table above; anything that can move is "以 PR 页为准".

- **Open PR #18 — P1.2** (`WeierstrassFlexUniversal.lean`, branch `agent/flex-universal`): the
  universal singular-inclusive projective Hessian–flex `IsRelativeEffectiveCartier` divisor over
  `Spec` of the `3`-inverted polynomial parameter ring. CI is **still being repaired**: head
  `b449b763` (updated `15:00:36Z`) and its head run
  [51089630731](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/51089630731)
  finished `completed` / `failure` (`15:03:07Z`); earlier heads failed too. Do **not** record
  P1.2 as done.
- **Open PR #25 — line vanishing orders 0, 1, n on smooth cubic points** (branch
  `agent/line-contact-vanishing`, head `95a614c66c27fbadd5e695690aeefe4b4944b062`, 5 files, +298):
  a new open PR; its head run
  [51093077834](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/51093077834)
  finished `completed` / `failure` (`15:15:37Z` → `15:17:44Z`). So the branch and PR **do** exist
  now (an earlier revision of this file said they did not — that statement was correct at its own
  check time and is superseded here), but the line-contact result is **not merged**. The merged
  tangent-contact work remains PR #23 (`StringTheory/WeierstrassTangentContact.lean`).
- **PR #21** carries the same title as #23 and is closed **unmerged** — #23 is the merged one.
- **Warnings on `main`**: the only remaining warnings are the 4 intentional ones documented in
  `docs/P0CleanupReport.md` (2 `IsAlgClosed` section-variable hypotheses kept to preserve theorem
  types, 2 pre-existing `classDefReducibility` warnings in `Vendor/LogPairs.lean`). The latest
  `main` CI log still prints the `consider restructuring your variable declarations ...` notes for
  the kept hypotheses; they are not failures.
- **Branch protection**: `main` is currently **unprotected** (`protected: false` via API), so merges
  are gated by convention — green `Lean Action CI` and zero `sorry` — not by GitHub rules.
- **No local Lean builds**: Lean is only built in GitHub Actions CI; never run `lake`/`lean`
  locally.

## Master Plan P0 → P4 status

### P0 — Stabilize & sync: COMPLETE

1. **PR #14 (`WeierstrassFlexReducedQuotient.lean`) merged**: proves general CRT + dimension
   criterion `isReduced_of_distinct_maximal_finrank` and `IsReduced` of the affine flex quotient on
   smooth models over algebraically closed `k` (`12 ≠ 0`, `Δ ≠ 0`). Merge `d6cdbd4`, `main` run
   `51039016019` success.
2. **PR #15 (`agent/p0-cleanup`) merged** (merge `2bf67fa`, `main` run `51039122981` success):
   - Cleaned **49 of 53** measured Lean warnings from CI logs (PR #5–#13 modules `40 → 2` warnings),
     with public declaration names/types and `Audit.lean` unchanged (`docs/P0CleanupReport.md`).
   - Archived the never-imported, never-compiled WIP draft `Vendor/LogPairsAglib.lean` verbatim (git
     blob `80610d32...`) to `docs/archive/LogPairsAglibDraft.lean.txt` (reasoning in
     `docs/LogPairsPort.md` §6). Every `.lean` module under `BirkarProblem6/` is now imported in
     `BirkarProblem6.lean`.
3. **PR #19 (`docs/p0-next-and-warning-closeout`) merged** (merge `3f4c90d`, `main` run
   `51048648470` success): synced this file with the master plan and converted the 8 Prop/data
   instance binder forms flagged by `haveILetI` in `WeierstrassFlexReducedQuotient.lean` to named
   `have`/`let` (types and proofs unchanged).
4. **Docs syncs (PR #24 and its follow-up)** keep P0 closed: docs-only changes — `docs/NEXT.md`,
   `docs/UnifiedFramework2026.md`, `docs/ResearchMap2026.md` — with no Lean file touched.

### P1 — Close the universal `d = 1` milestone

- **P1.1 COMPLETE — PR #16 merged** (`WeierstrassFlexProjectiveReduced.lean`, merge `4b84514`,
  `main` run `51044410481` success): combines `IsReduced Q_Z` with `Q_Z × k` via
  `projectiveFlex_globalSections_algEquiv` to prove `IsReduced Γ(zeroScheme (flexSheafMap f g), ⊤)`
  on smooth short curves over algebraically closed `k` with `12 ≠ 0`, `Δ ≠ 0`, together with
  `finrank = 9` and the 8 distinct affine maximal-ideal support points
  (`projectiveFlex_globalSections_isReduced`,
  `projectiveFlex_smooth_reduced_rank_nine_and_support`), plus the concrete `AlgebraicClosure ℚ`
  witness.
- **P1.2 IN PR — PR #18** (`WeierstrassFlexUniversal.lean`, branch `agent/flex-universal`): see
  "Open PR and known maintenance items" for its 截至 `2026-12-22T15:25Z` state (head `b449b763`,
  head run `51089630731` `completed` / `failure`); 以 PR 页为准. The target was confirmed open
  across all indexed external Lean repos (`docs/ExternalLean4LookupReport2026.md` §6).

### P2 — Thin `v4.34.1` infrastructure reuse layer (3 bundles merged, 1 remaining)

Merged so far (all `Vendor/OAI` provenance recorded in `NOTICE`, upstream headers kept, Apache-2.0
licence boundary in `LICENSES/Apache-2.0.txt`):

1. **PR #17 — `CartierSections/LocalMultiplier`** (`Vendor/OpenAILocalMultiplier.lean`, merge
   `aed0f9b`, `main` run `51042939548` success): verbatim port (only a provenance docstring added) of
   `openai/math` `LocalMultiplier.lean` at commit `25d68c071b4859f800ddbe07a3d51f37830104d2`; all 8
   public theorems audited (`rounding_criterion`, `admittingExponents_convex`, …) with only standard
   axioms. `docs/PortLocalMultiplier.md`.
2. **PR #20 — `FiniteDescent/Seesaw` bundle** (merge `d2d4f8e`, `main` run `51050047112` success);
   `docs/PortSeesaw.md` records provenance and the upstream bundle scope.
3. **PR #22 — `IdealCoefficientBaseChange` bundle** (merge `e98f0e3`, `main` run `51052124810`
   success); `docs/PortIdealCoeffBaseChange.md` records provenance and the upstream bundle scope.

Landed `Vendor/OAI` files on `main` 截至 `2026-12-22T15:25Z`: **31** module files — 6 under
`Vendor/OAI/AlgebraicGeometry/Quotients/FiniteDescent/`, 6 under
`Vendor/OAI/AlgebraicGeometry/HilbertScheme/Presentations/`, 19 under
`Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/`. Bundle sizes quoted on the PR
pages (20 and 11 modules) and the landed file counts here are different measures; take the PR page
as the authority for a bundle's scope.

Still open in this phase:

- **`CartierSections/WeightIdeals.lean`** (roadmap §4 P2 item 2) — delegated; 截至
  `2026-12-22T15:25Z` no open PR exists for it; 以 PR 页为准.
- **`CartierBaseChange.lean` / `CartierDegreeBaseChange.lean`** (`Scheme.{0}` pin, roadmap §4 P2
  item 3) — not started; needs a universe lift or a `Scheme.{0}` wrapper.

### P3 — Primary `d ≥ 2` track: NOT IMPLEMENTED

No `d ≥ 2` functorial divisor rule module exists on `main` yet. Primary **Track B** (weighted
initial-order / `Fitt₀` / ideal-coefficient rule on flat families), **Track A** (Seshadri-boundary /
point-blowup rule) secondary, **Track C** (Fano-contraction uniform Cartier section rule) long-term;
the phase plan and its external evidence are in `docs/HigherDimRuleRoadmap2026.md` §3–§4 P3.
Existing assets a Track B start can lean on: `Rules/CokernelAndMinors` (`Fitt_0` base change
`maxMinorIdeal_map`), `Rules/SmithNormalForm`, `Rules/FunctionFieldHeight`,
`StringTheory/WeierstrassHigherDim` (`weierstrassScheme_isPullback`,
`weierstrassDiscLocus_isPullback` for arbitrary commutative rings), `StringTheory/Weierstrass7Brane`
(`D_c` volume polynomial), and the sharp Kodaira / CY3 collision bounds in
`StringTheory/BlowupLogDiscrepancy.lean` / `StringTheory/Cy3LctSharp.lean` showing why unbounded
collision families must be excluded to get uniform small-`t` bounds. Track C's full theorem is
preprint-only upstream and must stay an external working premise, never mixed into the zero-axiom
core.

### P4 — Scheme-level `R₂(L)` §3.1 closure & full-paper link: NOT CLOSED

- Proof/interface contract: `docs/OriginFreeR2RuleSpec.md`. Outstanding items: the relative jet
  divisor proposition, the Wronskian lemma and corollary, representative independence
  `L ↦ L ⊗ p^* N`, `Pic(X/S) ↪ MCl(X/S)`, and curve `IsSLC`/`IsKlt` + `vol`. Target membership in
  `S_{Ξ'}` is therefore **not** established scheme-theoretically on `main`.
- Sister full-paper repository: `https://github.com/id5463/birkar-2026-functorial-divisor-rules`
  (PaperLib `v4.37.0`, `paper-map.json` schema `2.0.0` strict line-partition ledger). 截至
  `2026-12-22T15:25Z` its `main` is `65e6ae988c5758cee711e35c59291527444e1ef6` — the merge of
  PR #12 "Weierstrass 2-jet Wronskian & Ψ₃ bridge lemmas (ported MITNC-1.0, strict)" (merged
  `12:34:12Z`), whose `main` CI run `51058638817` is `completed` / `success`
  (`12:34:15Z` → `12:40:09Z`). Earlier merged PRs there: #3 CokernelAlgebra (worker), #9
  JetNumerics wave 1 (worker #4), #10 TargetCore wave 1 (worker #5), #13 JetNumerics wave-2
  supplement (worker #11). Its README — the authority for any metric — reported 截至 then:
  `theorems_proved` **0/61**, `definitions_formalized` **2/134**, `equations_proved` **3/403**,
  connective prose reviewed **0**, with preliminary `Φ_c` / `v t^d` helper lemmas in `Basic.lean`.
  **见全文仓 README 最新指标** rather than copying numbers here.
- `BirkarProblem6` source/Problem (6) rules motivate that project, but `smmObj` proxies in this
  repository are explicitly **not** treated as Birkar's `S_{Ξ'}` definition.

## Four threads map

The four formal research threads — (1) Birkar Problem (6) rule engine, (2) Usage B arithmetic tensor
geometry, (3) the Alpöge premise layer, (4) F-theory / CY3 / log pairs — plus the extension lines
(`d = 1` flex / `R₂(ℒ)`, P1.2 universal family, P2 ports, P3 `d ≥ 2`, the companion full-paper
repository) are mapped to their Lean carriers, documents and paper sections in
[`docs/ResearchMap2026.md`](ResearchMap2026.md). As recorded in
`docs/ExternalLean4LookupReport2026.md` lines 20–32, thread 3 is not a separate topic but the
hypothesis layer that feeds thread 2.

## Unified framework and paper

- [`docs/UnifiedFramework2026.md`](UnifiedFramework2026.md) is the 2026 framework draft: it contracts
  the four threads into three dictionary layers plus a model/sharpness layer, states the
  **Height–Multiplicity–Threshold Correspondence (HMTC)**, marks honestly which parts are proved in
  the Lean model and which remain conditional, and lays out the paper (working title, 8-section
  outline, Q4 target to be re-verified at submission).
- Its standing caveats are part of the record: the `d = 1` rule `R₂(ℒ)` is a specialization of
  Birkar's own jet rule `R_m`, so the paper's novelty must be located in the
  Fitting/height/threshold dictionary, the base-change failure classification, the intrinsic Smith
  normal form comparison, and the sharpness/obstruction examples — not in claiming a new divisor
  rule; and no journal quartile claim is made before checking the current year's partition.
- No `paper/` directory exists in this repository yet; the LaTeX draft is not started. `docs/NEXT.md`,
  `docs/ResearchMap2026.md` and `docs/UnifiedFramework2026.md` are the current written record.

## Verified checkpoints (PRs #1–#24)

- Baseline after removing duplicate `IsCartierZeroDivisor`: `f3b1034`, run `50860113052`.
- PRs #1–#13 merged (affine & projective Weierstrass flex, coefficient core, `PolarizedFlexLevel`,
  Wronskian `2Ψ₃`, Bézout separability, `R₂` spec, seesaw bridge, jet=Cartier ideal, 8-point sets and
  maximal-ideal support). Full list and run links are retained in the git history of `docs/NEXT.md`
  and on the PR pages.
- PR #14 (`d6cdbd4`, run `51039016019`), #15 (`2bf67fa`, run `51039122981`), #17 (`aed0f9b`, run
  `51042939548`), #16 (`4b84514`, run `51044410481`), #19 (`3f4c90d`, run `51048648470`), #20
  (`d2d4f8e`, run `51050047112`), #22 (`e98f0e3`, run `51052124810`), #23 (`7475e44`, run
  `51056942523`) — all `main` push CI `completed` / `success`.
- PR #24 (merge `4f2fbc5`, run `51092581496`) added `docs/UnifiedFramework2026.md` and
  `docs/ResearchMap2026.md` and rewrote this file; this follow-up docs-only sync refreshes the
  "截至" markers, the PR #18 / #25 status and the companion-repository snapshot. Neither touches
  Lean source, so the audited inventory and `gate.sh` scan count stay at `605 declarations` /
  `85 files`.

## Repository conventions

Use `gh` / GitHub source evidence, GitHub Actions CI only for Lean (no local `lake`/`lean` builds),
zero `sorry` / `admit` / custom axioms, import every new module in `BirkarProblem6.lean`, and audit
headline declarations in `Audit.lean` (`gate.sh` permits only `propext`, `Classical.choice`,
`Quot.sound`). Original contributions use MITNC-1.0 (`LICENSE`, `NOTICE`); vendored Apache-2.0 ports
retain their upstream headers and Apache-2.0 (`NOTICE`, `LICENSES/Apache-2.0.txt`). Documentation
changes stay docs-only so they cannot collide with the open Lean PRs.

- Unified framework and paper plan: [`docs/UnifiedFramework2026.md`](UnifiedFramework2026.md).
- Direction → carrier map: [`docs/ResearchMap2026.md`](ResearchMap2026.md).
- Proof spec for origin-free `R₂(L)`: [`docs/OriginFreeR2RuleSpec.md`](OriginFreeR2RuleSpec.md).
- Higher-dimensional roadmap (P0–P4): [`docs/HigherDimRuleRoadmap2026.md`](HigherDimRuleRoadmap2026.md)
  (its §1 baseline still describes the pre-P0 state; this file is the current status).
- External Lean lookup audit: [`docs/ExternalLean4LookupReport2026.md`](ExternalLean4LookupReport2026.md).
- P0 cleanup evidence: [`docs/P0CleanupReport.md`](P0CleanupReport.md).

# Current work and handoff

This is the single current progress record for the repository. Replace the
status and evidence below at each stable checkpoint; do not create competing
progress files.

## Active status (`main` after PR #16, plus this P0 closeout)

Baseline `main` verified green before this closeout:
- Merge commit `4b8451445db19b19e130b2682f55b1d717cd3a0b` (PR #16): GitHub Actions run
  [51044410481](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/51044410481) **success**
  (`lake build` + `gate.sh` with zero `sorry`/`admit`/custom axioms).
- Recent consecutive `main` push CI successes: `51039016019` (`d6cdbd4`, PR #14), `51039122981`
  (`2bf67fa`, PR #15), `51042939548` (`aed0f9b`, PR #17, `Audited 528 declarations`), `51044410481` (`4b84514`, PR #16).

## Master Plan P0 → P4 status

### P0 — Stabilize & sync: COMPLETE (after this PR merges)

1. **PR #14 (`WeierstrassFlexReducedQuotient.lean`) merged**: proves general CRT + dimension criterion
   `isReduced_of_distinct_maximal_finrank` and `IsReduced` of the affine flex quotient on smooth models
   over algebraically closed `k` (`12 ≠ 0`, `Δ ≠ 0`). PR head CI run `51037587137` success, merge `d6cdbd4`, `main` run `51039016019` success.
2. **PR #15 (`agent/p0-cleanup`) merged** (merge `2bf67fa`, `main` run `51039122981` success):
   - Cleaned **49 of 53** measured Lean warnings from CI logs (PR #5–#13 modules `40 → 2` warnings), with
     public declaration names/types and `Audit.lean` unchanged (`docs/P0CleanupReport.md`).
   - Archived the never-imported, never-compiled WIP draft `Vendor/LogPairsAglib.lean` verbatim (git blob
     `80610d32...`) to `docs/archive/LogPairsAglibDraft.lean.txt` (reasoning in `docs/LogPairsPort.md` §6).
     Every `.lean` module under `BirkarProblem6/` is now imported in `BirkarProblem6.lean`.
3. **This closeout PR**: converts the 8 Prop/data-instance binder forms flagged by `haveILetI` in
   `WeierstrassFlexReducedQuotient.lean` to named `have`/`let` (types and proofs unchanged) and updates
   this `docs/NEXT.md`. Remaining warnings on main are only the 4 intentional ones documented in
   `docs/P0CleanupReport.md` (2 `IsAlgClosed` section-variable hypotheses kept to preserve theorem types,
   and 2 pre-existing `classDefReducibility` warnings in `Vendor/LogPairs.lean`).

### P1 — Close the universal `d = 1` milestone

- **P1.1 COMPLETE — PR #16 merged** (`WeierstrassFlexProjectiveReduced.lean`, merge commit `4b84514`):
  combines `IsReduced Q_Z` with `Q_Z × k` via `projectiveFlex_globalSections_algEquiv` to prove
  `IsReduced Γ(zeroScheme (flexSheafMap f g), ⊤)` on smooth short curves over algebraically closed `k`
  with `12 ≠ 0`, `Δ ≠ 0`, together with `finrank = 9` and the 8 distinct affine maximal-ideal support
  points (`projectiveFlex_globalSections_isReduced`, `projectiveFlex_smooth_reduced_rank_nine_and_support`),
  plus concrete `AlgebraicClosure ℚ` witness. CI run `51043810650` / `main` run `51044410481` success.
- **P1.2 IN PR — PR #18** (`WeierstrassFlexUniversal.lean`, branch `agent/flex-universal`): universal
  singular-inclusive (`Δ = 0`, no `[W.IsElliptic]`) projective Hessian–flex `IsRelativeEffectiveCartier`
  divisor over the `3`-inverted polynomial parameter ring (`Spec` of base ring with `f,g`). This target
  was confirmed open across all indexed external Lean repos (`docs/ExternalLean4LookupReport2026.md` §6).

### P2 — Thin `v4.34.1` infrastructure reuse layer (in progress)

- **Merged — PR #17** (`BirkarProblem6/Vendor/OpenAILocalMultiplier.lean`): verbatim port (only provenance
  docstring added) of `openai/math` `LocalMultiplier.lean` at commit `25d68c071b4859f800ddbe07a3d51f37830104d2`
  (Apache-2.0), all 8 public theorems audited (`rounding_criterion`, `admittingExponents_convex`, etc., only
  standard axioms). Merge `aed0f9b`, `main` run `51042939548` success (`528` audited declarations).
  License hygiene: upstream OpenAI header verbatim, `LICENSES/Apache-2.0.txt` byte-identical to upstream
  license blob, `NOTICE` appended with explicit Apache-2.0 vs MITNC-1.0 boundary.
- **In progress (parallel port PRs)**:
  - `IdealCoefficientBaseChange` closure (**11** OAI modules, all transitive OAI deps, `Scheme.{u}`) — local cache and port branch `agent/port-ideal-coeff-bc`;
  - `Seesaw` closure (**20** OAI modules, `FiniteDescent/Seesaw`) — port branch `agent/port-seesaw`.

### P3 — Primary `d ≥ 2` track

Primary Track B (weighted initial-order / `Fitt₀` / ideal-coefficient rule on flat families), after P1/P2
land. Existing relevant assets on main: `CokernelAndMinors` (`Fitt_0` base change `maxMinorIdeal_map`),
`SmithNormalForm`, `WeierstrassHigherDim` (`weierstrassScheme_isPullback`, `weierstrassDiscLocus_isPullback`
for arbitrary commutative rings), `Weierstrass7Brane` (`D_c` volume polynomial), and sharp Kodaira / CY3
collision bounds in `BlowupLogDiscrepancy.lean` / `Cy3LctSharp.lean` showing why unbounded collision families
must be excluded to get uniform small-`t` bounds.

### P4 — Scheme-level `R₂(L)` §3.1 closure & bidirectional link with full-paper repository

Proof/interface contract: `docs/OriginFreeR2RuleSpec.md`. Sister PaperLib-ledger full-paper repository:
`https://github.com/id5463/birkar-2026-functorial-divisor-rules` (PaperLib `v4.37.0`, strict schema-v2
line-partition ledger and non-writer review gate `reviewer != worker` enforced in CI).

Current paper-repo status (independently verified via `gh` on paper `main` around `bb52af6`):
- Merged with strict three axioms and `main` CI green: CokernelAlgebra wave 1 (77 declarations) and
  JetNumerics wave 1 (126 declarations); TargetCore integration PR #10 merging; non-writer faithfulness
  gate on `main`.
- Honest v2 metrics at that snapshot: `theorems_proved` **0/61** (`theorems_in_progress` 8 — partial work is
  never labeled `proved`), `definitions_formalized` **2/134** (real `r_{d,m}` and `c_{d,m}` binomial `def`s),
  `equations_proved` **3/403** (3 reviewed formula units).
- Already proved on paper `main` and directly reusable for `R₂` statements (names verified in
  `JetNumerics*.lean`): `Papers.arxiv_2612_25799.JetNumerics.curve_R2_coeff_and_degree`,
  `genus_one_ell_three_R2_degree`, `planeCubic_multiplicity_flex`, `planeCubic_multiplicity_nonflex`,
  `wronskian_genus_one_ell_three_rat`, `det_binomMat_ne_zero_of_strictMono`,
  `det_jetMat_ne_zero_iff_det_wronskianMat`. Next jet paper targets: `prop-relative-jet-divisors`
  (`prop:2968`, wave 2 running), `lem-wronskian` (`lem:6725`), `cor-relative-wronskians` (`cor:6858`).

## Verified checkpoints (PRs #1–#16)

- Baseline after removing duplicate `IsCartierZeroDivisor`: `f3b1034`, run `50860113052`.
- PR #1–#13 merged (affine & projective Weierstrass flex, coefficient core, `PolarizedFlexLevel`,
  Wronskian `2Ψ₃`, Bézout separability, R2 spec, seesaw bridge, jet=Cartier ideal, 8-point sets and
  maximal-ideal support). Full list and run links are retained in git history of `docs/NEXT.md` and PR pages.
- PR #14 merged (`d6cdbd4`, CI `51039016019`); PR #15 merged (`2bf67fa`, CI `51039122981`);
  PR #16 merged (`4b84514`, CI `51044410481`); PR #17 merged (`aed0f9b`, CI `51042939548`).

## Repository conventions

Use `gh` / GitHub source evidence, GitHub Actions CI only for Lean (no local `lake`/`lean` builds),
zero `sorry` / `admit` / custom axioms, import every new module in `BirkarProblem6.lean`, and audit
headline declarations in `Audit.lean` (`gate.sh` permits only `propext`, `Classical.choice`, `Quot.sound`).
Original contributions use MITNC-1.0 (`LICENSE`, `NOTICE`); vendored Apache-2.0 ports retain their
upstream headers and Apache-2.0 (`NOTICE`, `LICENSES/Apache-2.0.txt`).

- Proof spec for origin-free `R₂(L)`: [`docs/OriginFreeR2RuleSpec.md`](OriginFreeR2RuleSpec.md).
- Higher-dimensional roadmap (P0–P4): [`docs/HigherDimRuleRoadmap2026.md`](HigherDimRuleRoadmap2026.md).
- External Lean lookup audit: [`docs/ExternalLean4LookupReport2026.md`](ExternalLean4LookupReport2026.md).
- P0 cleanup evidence: [`docs/P0CleanupReport.md`](P0CleanupReport.md).

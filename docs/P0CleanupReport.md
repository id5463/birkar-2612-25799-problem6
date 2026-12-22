# P0 Cleanup Report (Master Plan P0 Items 2 & 3)

## 1. Scope and pull request

- **Pull request:** [#15](https://github.com/id5463/birkar-2612-25799-problem6/pull/15)
- **Branch:** `agent/p0-cleanup`
- **Baseline `main`:** `f49c044fafffecfbf6196f8939f100edd4d3e441`
- **Initial cleanup commit:** `906c09025ee745b70b9f5bcbb35fd5c3af4980e6`
- **Cloud CI measurement run (post-cleanup):** [51036417137](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/51036417137)
- **Master Plan items covered:**
  1. Clean non-blocking Lean linter warnings introduced across PRs #5–#13 (`docs/HigherDimRuleRoadmap2026.md` §4 P0).
  2. Decide and execute the disposition of unimported WIP draft `BirkarProblem6/Vendor/LogPairsAglib.lean` (archive so `BirkarProblem6/` has no unimported WIP `.lean` files).

`docs/NEXT.md` was intentionally **not** edited (per task instructions, the main agent performs the unified `NEXT.md` sync). `Audit.lean` and `BirkarProblem6.lean` were also left byte-identical.

---

## 2. Baseline warning measurement (cloud log ground truth)

Baseline numbers come from the completed, successful GitHub Actions CI run on `main` at exact commit `f49c044fafffecfbf6196f8939f100edd4d3e441`:
[Run 51010754994](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/51010754994) (`Lean Action CI`, `lake build` + `gate.sh`, both green). As a cross-check, earlier `main` run [50993302766](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/50993302766) (`d5232280ad`) was also downloaded and parsed: it likewise has **53 Lean `warning:` lines at 47 distinct positions** with the **identical per-file breakdown** (`by_file` identical). `51010754994` is the exact baseline on `f49c044`.

Extraction command and rule:
- `gh run view 51010754994 --repo id5463/birkar-2612-25799-problem6 --log`
- Match actual Lean diagnostics `warning: BirkarProblem6/...:<line>:<col>:` (timestamp-delimited `Z warning: `).
- **Not** counted as Lean warnings:
  - 6 continuation `Hint:` lines (`... to silence this warning:`) — they contain the substring `warning:` inside the hint text but are not separate diagnostics;
  - `info:` lines (e.g. `EllipticPnBirkarCore.lean:95:20: Try this:` is `info:`, not `warning:`);
  - GitHub's runner-level `##[warning]Node.js 20 is deprecated` annotation (not a Lean compiler/linter warning).

Baseline totals measured from the log:
- **53 Lean `warning:` lines** across **47 distinct `(file, line, col)` positions**.
- The difference `53 − 47 = 6` comes from **6 source positions** where Lean emits **both** `this tactic is never executed` and `Unused tactic linter: ... does nothing` at the same column. All 6 of these paired positions are inside PR #5–#13 modules:
  - `PolarizedFlexLevel.lean:253:28` (`ring`)
  - `RelativePicLevelBridge.lean:51:44` (`rfl`)
  - `WeierstrassJetWronskian.lean:67:90` (`norm_num`)
  - `WeierstrassJetWronskian.lean:105:25` (`ring`) and `WeierstrassJetWronskian.lean:105:34` (`norm_num`) — two distinct columns on line 105
  - `WeierstrassJetCartierBridge.lean:97:50` (`rfl`)
- PR #5–#13 modules (8 files): **40 warning lines** at **34 distinct positions** (`40 − 6 = 34`).
- Pre-existing files outside PR #5–#13: **13 warning lines** at **13 distinct positions** (`Vendor/LogPairs.lean` 2, `WeierstrassFlex.lean` 1, `WeierstrassFlexUsageB.lean` 1, `Vendor/LogPairsWitness.lean` 9).

---

## 3. Before / after warning comparison (both measured from cloud CI logs)

| File | Group | Baseline warnings (`main` `f49c044`) | Post-cleanup warnings (CI run `51036417137`) | Delta |
|---|---|---:|---:|---:|
| `BirkarProblem6/StringTheory/PolarizedFlexLevel.lean` | PR #5–#13 module | 2 | 0 | 2 |
| `BirkarProblem6/StringTheory/RelativePicLevelBridge.lean` | PR #5–#13 module | 3 | 0 | 3 |
| `BirkarProblem6/StringTheory/WeierstrassCoefficientDivisor.lean` | PR #5–#13 module | 3 | 0 | 3 |
| `BirkarProblem6/StringTheory/WeierstrassFlex.lean` | pre-existing file (style cleaned) | 1 | 0 | 1 |
| `BirkarProblem6/StringTheory/WeierstrassFlexPointSet.lean` | PR #5–#13 module | 5 | 2 | 3 |
| `BirkarProblem6/StringTheory/WeierstrassFlexSupportPoints.lean` | PR #5–#13 module | 2 | 0 | 2 |
| `BirkarProblem6/StringTheory/WeierstrassJetCartierBridge.lean` | PR #5–#13 module | 6 | 0 | 6 |
| `BirkarProblem6/StringTheory/WeierstrassJetWronskian.lean` | PR #5–#13 module | 8 | 0 | 8 |
| `BirkarProblem6/StringTheory/WeierstrassPsiSeparable.lean` | PR #5–#13 module | 11 | 0 | 11 |
| `BirkarProblem6/UsageB/WeierstrassFlexUsageB.lean` | pre-existing file (style cleaned) | 1 | 0 | 1 |
| `BirkarProblem6/Vendor/LogPairs.lean` | pre-existing file (2 warnings retained) | 2 | 2 | 0 |
| `BirkarProblem6/Vendor/LogPairsWitness.lean` | pre-existing file (style cleaned) | 9 | 0 | 9 |
| **Total Lean `warning:` lines** | **all modules** | **53** | **4** | **49** |

**Summary of measured reduction:**
- Total Lean `warning:` lines: **53 → 4** (eliminated **49** of 53).
- PR #5–#13 module `warning:` lines: **40 → 2** (eliminated **38** of 40).
- Distinct warning positions: **47 → 4**.

### By warning category (warning-line counts)

| Category | Baseline | Post-cleanup |
|---|---:|---:|
| <;> -> ; | 8 | 0 |
| Unused tactic linter | 6 | 0 |
| classDefReducibility | 2 | 2 |
| deprecated | 1 | 0 |
| haveI/letI style | 9 | 0 |
| never executed | 6 | 0 |
| unused section var | 2 | 2 |
| unused simp arg | 13 | 0 |
| unused variable name | 6 | 0 |

### Remaining 4 warnings (intentionally retained)

1. `BirkarProblem6/Vendor/LogPairs.lean:116:0` — `localAlgebra` class-type `def` `warn.classDefReducibility` (pre-existing).
2. `BirkarProblem6/Vendor/LogPairs.lean:119:0` — `fractionAlgebra` class-type `def` `warn.classDefReducibility` (pre-existing).
   - *Reason:* changing reducibility attributes or disabling the option could alter type-class synthesis/unfolding behavior in `LogPairs.lean` and dependents. Both pre-date PR #5–#13 and are outside the requested cleanup scope.
3. `BirkarProblem6/StringTheory/WeierstrassFlexPointSet.lean:52:0` — `y_ne_zero_mem_affineFlexPoints` `unusedSectionVars` (`[IsAlgClosed k]`).
4. `BirkarProblem6/StringTheory/WeierstrassFlexPointSet.lean:57:0` — `negY_mem_affineFlexPoints` `unusedSectionVars` (`[IsAlgClosed k]`).
   - *Reason:* `[IsAlgClosed k]` is auto-included from the section `variable {k : Type u} [Field k] [IsAlgClosed k]` and currently **is part of the theorem's signature**. Silencing `linter.unusedSectionVars` here via `omit [IsAlgClosed k] in` would remove `[IsAlgClosed k]` from the theorem's parameters and **change its type/signature**, which the task hard constraint (`类型不能变`) forbids. (Other PR #5–#13 warnings in `WeierstrassFlexPointSet.lean` — `_h12`, `_hΔ`, and `Set.mem_ofPred_eq` — were cleaned.)

---

## 4. Exact cleanup edits performed (no blind changes)

Every edit was mapped to its exact 0-based column from CI run `51010754994` (verified by Python substring slicing at the reported column before applying) and checked against Lean linter semantics:

| File | Baseline line(s) | Change | Warning lines removed |
|---|---|---|---|
| `WeierstrassCoefficientDivisor.lean` | L217 | Remove unused `simp only` arg `zero_add` (`217:59`; kept `add_zero`) | 1 |
| | L228 | Rename unused hypothesis binders `(hp : 0 < p)` → `(_hp : 0 < p)` and `(hq : 0 < q)` → `(_hq : 0 < q)` | 2 |
| `PolarizedFlexLevel.lean` | L253 | `rw [← mul_assoc, hC2] <;> ring` → `rw [← mul_assoc, hC2]` (`ring` never executed at `253:28`) | 2 |
| `RelativePicLevelBridge.lean` | L51 | Remove never-executed ` <;> rfl` at `51:44` | 2 |
| | L89 | `simp [nsmul_eq_mul] <;> ring` → `simp [nsmul_eq_mul]; ring` | 1 |
| `WeierstrassJetWronskian.lean` | L48 | `scaledSecondJetMatrix` binder `(f g x y : R)` → `(f _g x y : R)` (`g` unused in body at `48:55`) | 1 |
| | L59 | `simp [scaledSecondJetMatrix] <;> ring` → `simp [scaledSecondJetMatrix]; ring` | 1 |
| | L67 | Remove never-executed ` <;> norm_num` at `67:90` (all 9 `fin_cases` goals closed by `simp`) | 2 |
| | L105 | `simp [map_ofNat] <;> ring <;> norm_num` → `simp [map_ofNat]` (`ring` at `105:25` and `norm_num` at `105:34` never executed) | 4 |
| `WeierstrassJetCartierBridge.lean` | L56 | `<;> simp` → `; simp` at `56:90` | 1 |
| | L72 | Remove unused `map_sub` (`72:40`) and trailing unused `zero_add` (`72:87`) from `simp only` | 2 |
| | L97 | `rw [curveMk_scalar, Polynomial.eval₂_C] <;> rfl` → `rw [curveMk_scalar, Polynomial.eval₂_C]` (`rfl` never executed at `97:50`) | 2 |
| | L100 | `rw [Polynomial.eval₂_X] <;> rfl` → `rw [Polynomial.eval₂_X]; rfl` (`<;>` warning at `100:30`) | 1 |
| `WeierstrassPsiSeparable.lean` | L51 | `bezQuad` binder `(f g : R)` → `(f _g : R)` (`g` unused in body at `51:41`) | 1 |
| | L67 | Remove unused `map_sub` and `map_natCast` from `simp only` | 2 |
| | L76–77 | Remove unused `mul_zero`, `zero_mul`, `one_mul`, `pow_zero`, `zero_add`, `add_zero` (keep `map_mul`, `map_ofNat`, `map_natCast`, `Nat.reduceSub`, `mul_one`, `pow_one`, `sub_zero`) | 6 |
| | L93 | Remove unused `zero_mul` and `sub_zero` (keep `mul_zero`, `sub_self`) | 2 |
| `WeierstrassFlexPointSet.lean` | L57–58 | `negY_mem_affineFlexPoints` unused binders `h12` → `_h12`, `hΔ` → `_hΔ` | 2 |
| | L156 | Deprecated `Set.mem_setOf_eq` → `Set.mem_ofPred_eq` (`156:49`, per Mathlib deprecation message) | 1 |
| `WeierstrassFlexSupportPoints.lean` | L50, L60 | `rw [curveMk_scalar] <;> rfl` → `rw [curveMk_scalar]; rfl` | 2 |
| `WeierstrassFlex.lean` (pre-existing) | L60 | `simp [...] <;> ring` → `simp [...]; ring` (`60:58`) | 1 |
| `WeierstrassFlexUsageB.lean` (pre-existing) | L164 | `norm_num [flexValue_eq] <;> ring` → `norm_num [flexValue_eq]; ring` (`164:26`) | 1 |
| `Vendor/LogPairsWitness.lean` (pre-existing) | L34–38, L45, L73 | `haveI :` → `have :` (exact `linter.style.haveILetI` suggestion: drop `I`) | 7 |
| | L60, L105 | `letI` → `let` (exact `linter.style.haveILetI` suggestion) | 2 |

Total eliminated warning lines = 3 + 2 + 3 + 8 + 6 + 11 + 3 + 2 + 1 + 1 + 9 = **49** (predicted 53 → 4; measured post-cleanup value is **4** in Section 3).

Why these edits are proof-preserving:
- Removing `<;> tac` at `this tactic is never executed` sites only drops a tactic block that ran on **0 goals**, so the proof term is unchanged.
- `<;>` → `;` only at `linter.unnecessarySeqFocus` sites ("Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice") — Lean's linter guarantees `tac1` leaves at most one goal, where `;` and `<;>` sequencing are equivalent.
- Removing `unusedSimpArgs` arguments cannot change `simp` output because the removed lemmas never fired; hence downstream `ring` / `exact` tactics see identical goals/hypotheses.
- `haveI`/`letI` → `have`/`let` follows Lean 4's built-in `linter.style.haveILetI` exact code action (class-typed local `have`/`let` hypotheses are automatically local instances in Lean v4.34.1).

---

## 5. Signature, gate, and license compliance

- **No deleted/renamed declarations among active modules, no new declarations:** all 11 edited `.lean` files were checked by regex over top-level `theorem`/`lemma`/`def`/`abbrev`/`instance`/`structure`/`inductive` declarations — names and order identical in every file (decl counts: 26, 5, 33, 33, 6, 19, 9, 9, 15, 9, 20). Only the unimported WIP draft `LogPairsAglib.lean` (never in `BirkarProblem6.lean` or `Audit.lean`) was removed from `BirkarProblem6/`.
- **No statement/type changes:** the only signature-text diffs are the **6 unused binder label renames across 4 declarations** (`_hp`+`_hq` on `coefficientSncInput_disc_ne_zero_at_generator_root`, `_g` on `scaledSecondJetMatrix` and `bezQuad`, `_h12`+`_hΔ` on `negY_mem_affineFlexPoints`). Binder types, binder order, implicit/instance binders (including `[IsAlgClosed k]`), and result types are byte-identical. In Lean, user binder names do not affect definitional type equality. All call sites across all repository `.lean` files at `f49c044` (and PR #14 head file `WeierstrassFlexReducedQuotient.lean`) were grepped and use positional application or `#print axioms`; the `hp :=` occurrences in `CartierDivisorRuleInstance.lean` are unrelated structure field names.
- **`Audit.lean` unchanged:** byte-identical to `main` `f49c044`; every existing `#print axioms` entry remains and audits the same declarations with only `propext`, `Classical.choice`, `Quot.sound`.
- **`BirkarProblem6.lean` unchanged:** byte-identical. `docs/NEXT.md` unchanged.
- **Gate token check:** ran `gate.sh`'s exact Python comment/string-stripping token regex locally over all 50 remaining `.lean` files (`49` modules under `BirkarProblem6/` + `BirkarProblem6.lean`): 0 occurrences of `sorry`, `admit`, `axiom`, `implemented_by`, `extern`. No `native_decide` introduced.
- **Import completeness:** `BirkarProblem6/Vendor/LogPairsAglib.lean` was the **only** `.lean` file under `BirkarProblem6/` not imported by `BirkarProblem6.lean` (49 imported vs 50 present). After moving it out of `BirkarProblem6/` (and naming the archive `*.lean.txt` under `docs/archive/`), **49/49** `.lean` modules under `BirkarProblem6/` are directly imported by `BirkarProblem6.lean` (and 0 unimported in transitive closure).
- **License & headers:** `MITNC-1.0` license, badge, `LICENSE`, `NOTICE`, and `MITNC` README notice are untouched. Module imports, docstrings, and code style follow existing repository conventions.
- **Cloud CI gate (`lake build` + `gate.sh`):** run [51036417137](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/51036417137) conclusion = `success`. Measured gate output: `OK: Scanned 50 Lean files; zero sorry/admit/axiom/implemented_by/extern in code.` (51 → 50 because the unimported draft `LogPairsAglib.lean` was moved to `docs/archive/`) and `OK: Audited 517 declarations (11 axiom-free, 506 using only subsets of ['Classical.choice', 'Quot.sound', 'propext']).` — identical to the baseline `main` `f49c044` audit summary `OK: Audited 517 declarations (11 axiom-free, 506 ...)`. This report file itself is added in the immediately following commit on this branch (Markdown-only change; no `.lean` file changes).

---

## 6. Disposition of `BirkarProblem6/Vendor/LogPairsAglib.lean` (archive)

### Decision
**Archived out of `BirkarProblem6/`** to `docs/archive/LogPairsAglibDraft.lean.txt` (removed from `BirkarProblem6/Vendor/LogPairsAglib.lean`), byte-for-byte verbatim.

### Provenance and cryptographic verification
- **Original path:** `BirkarProblem6/Vendor/LogPairsAglib.lean`
- **Introducing commit:** `2d24f2ae955cbeae3b754dfbe9e59465d224bd8e` (`feat: integrate 9 subagent-verified modules, save LogPairsAglib WIP, and add docs + external lookup report`, 2026-12-21)
- **Last `main` commit before cleanup:** `f49c044fafffecfbf6196f8939f100edd4d3e441`
- **Original Git blob SHA-1:** `80610d32297d60f740edc9184c0bac2cfa7000fb`
- **Size:** 81,056 bytes, 1,518 lines (fetched via `GET /repos/.../git/blobs/80610d32...`, base64-decoded and hash-verified: `sha1("blob 81056" + NUL + bytes) = 80610d32297d60f740edc9184c0bac2cfa7000fb`).
- **Archive path:** `docs/archive/LogPairsAglibDraft.lean.txt` — exact same bytes (`git hash-object docs/archive/LogPairsAglibDraft.lean.txt` = `80610d32297d60f740edc9184c0bac2cfa7000fb`). It is outside `BirkarProblem6/`, has extension `.lean.txt` (not `.lean`), and is neither built by Lake nor scanned by `gate.sh`.

### What the draft contains (overlap analysis)
1. **§1 Normal-stalks bridge (3 lemmas):** wraps Aglib `Scheme.NormalStalks` into `LogPairs.IsNormalIntegral` — directly overlaps the existing `LogPairs.lean` `IsNormalIntegral` predicate and Aglib's existing affine normal-stalk theorem (acknowledged in the draft's own docstring).
2. **§2 `AglibCartierDivisor` and forgetful bridge to `CartierAtlas` / `CartierLine`:** wraps Aglib `Scheme.Hom.IsRelativeEffectiveCartier` and converts it back to the hand-written coefficient-only `CartierAtlas`/`CartierLine` types from `LogPairs.lean`, plus principal and affine-quotient divisor builders. This overlaps `LogPairs.lean`'s `CartierAtlas`/`CartierLine` framework and runs **opposite** to `docs/LookupBeforeWrite.md` (lines 56–58, 66–67), which states coefficient-only `CartierAtlas`/`CartierLine` are to be replaced by Aglib's native `IsRelativeEffectiveCartier` and `LineBundle` — a direction already implemented in the imported, audited module `BirkarProblem6/Rules/CartierDivisorRuleInstance.lean`.
3. **§3 `affineLineC : NormalVariety ℂ 1` and §4 `affinePlaneC : NormalVariety ℂ 2` witnesses:** concrete `𝔸¹_ℂ` / `𝔸²_ℂ` `NormalVariety` + `CanonicalData` + `LogPair` witnesses, extending the same `LogPairs.lean`/`LogPairsWitness.lean` witness family (`LogPairsWitness` already provides `Spec ℂ` / `trivialLogPairC`) rather than the repository's active `WeierstrassFlex` / `R₂(L)` mainline.

### Why archive instead of promoting into an imported, audited module
- **It has no kernel-verified ("已证") content.** The introducing commit `2d24f2ae` explicitly contrasts the "9 subagent-verified modules" — all of which were added to `BirkarProblem6.lean`, added to `Audit.lean`, given docs pages, and compiled green in CI — with "save LogPairsAglib WIP". `LogPairsAglib.lean` alone was left out of `BirkarProblem6.lean` and `Audit.lean` and marked WIP in `README.md`. Since `lakefile.toml` declares `defaultTargets = ["BirkarProblem6"]`, Lake only builds the root import closure; therefore **Lean has never elaborated or type-checked any of these 1,518 lines in CI**. Having zero `sorry` strings in source text does not make unelaborated proof scripts "proved": heavy proofs over `germToFunctionField`, `Ideal.map_ideal`, `KaehlerDifferential` bases, `CanonicalData` normalization, and `AglibCartierCombination` are untested drafts.
- **Overlapping draft rather than unique missing building block:** its core `CartierAtlas` bridge targets the legacy coefficient-only API marked for replacement, its normal-stalks lemmas duplicate existing predicates/APIs, and its 1D/2D witnesses extend `LogPairs`/`LogPairsWitness` rather than filling an active P1–P4 roadmap gap. Native Aglib Cartier divisor integration already exists in `Rules/CartierDivisorRuleInstance.lean`.
- **Scope and conflict safety:** promoting 90 untested declarations would require editing `BirkarProblem6.lean` and `Audit.lean` (concurrently modified by PR #14) and could consume many CI cycles fixing unbounded compiler errors in a file unrelated to the current flex mainline. Archiving preserves 100% of the draft text with verifiable provenance and leaves zero unimported WIP `.lean` files in `BirkarProblem6/`.
- Documentation updated in `docs/LogPairsPort.md` §6 and `README.md` (WIP row removed from the active module table and replaced by a pointer note to the archive and these two docs).

---

## 7. Coordination with PR #14 and other parallel work

- **Never touched or created PR #14's dedicated files:**
  - `BirkarProblem6/StringTheory/WeierstrassFlexReducedQuotient.lean` — untouched (does not exist on this branch, since we branched from `f49c044` before PR #14 merged).
  - `docs/WeierstrassFlexReducedQuotient.md` — untouched.
- **`BirkarProblem6.lean` and `Audit.lean` untouched** — so PR #14's added import line and `#print axioms` lines merge without any conflict from us.
- **`README.md` changed via local line replacements only:** removed only the `LogPairsAglib.lean` WIP row and added one note paragraph below the module-table link paragraph. All other `README.md` lines (including `MITNC-1.0` notice and any module row PR #14 adds for `WeierstrassFlexReducedQuotient.lean`) come from `main`. Before final merge, `README.md` is re-applied on top of latest `origin/main` if PR #14 lands first.
- **`docs/NEXT.md` untouched** — reserved for the main agent's unified sync.
- Pre-existing style warnings cleaned in `WeierstrassFlex.lean` (1 `<;>`), `WeierstrassFlexUsageB.lean` (1 `<;>`), and `Vendor/LogPairsWitness.lean` (9 `haveI`/`letI`) are in modules PR #14 does not modify. PR #14's own module imports `WeierstrassFlexSupportPoints` and `WeierstrassFlexProjective`, whose public signatures we do not change (`WeierstrassFlexSupportPoints.lean` only changes `<;>` to `;` inside two proofs, keeping theorem statements byte-identical).

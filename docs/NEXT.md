# Current work and handoff

This is the single current progress record for the repository. Replace the
status and evidence below at each stable checkpoint; do not create competing
progress files.

## Active status (`main` at `986d9ae`)

GitHub Actions CI run [50999157039](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/50999157039)
on `main` (`986d9ae3cfc41763d279e4ef30eba42bc6fdd024`) passed with:
`OK: Audited 517 declarations (11 axiom-free, 506 using only subsets of ['Classical.choice', 'Quot.sound', 'propext']).`

**Completed & merged (`PR #1–#13`):**

1. **Origin-fixed short Weierstrass Hessian–flex / 3-division track:**
   - Affine Cartier divisor `WeierstrassFlex.lean` (PR [#1](https://github.com/id5463/birkar-2612-25799-problem6/pull/1)),
     Usage B height/sharpness `WeierstrassFlexUsageB.lean` (PR [#2](https://github.com/id5463/birkar-2612-25799-problem6/pull/2)),
     and complete projective divisor `WeierstrassFlexProjective.lean` (PR [#3](https://github.com/id5463/birkar-2612-25799-problem6/pull/3):
     `3XY² + 3fX²Z + 9gXZ² - f²Z³`, `𝒪_E(-3)` `UnitCocycle`,
     `IsRelativeEffectiveCartier`, arbitrary field `k` with `(3 : k) ≠ 0` including
     singular fibers `Δ = 0` and `char k = 2`, `Γ(D, ⊤) ≃ₐ[k] Q_Z × k`, `finrank = 9`).
   - 2-jet Wronskian identity `WeierstrassJetWronskian.lean` (PR [#7](https://github.com/id5463/birkar-2612-25799-problem6/pull/7)),
     Bézout `Ψ₃` separability/squarefreeness `WeierstrassPsiSeparable.lean` (PR [#8](https://github.com/id5463/birkar-2612-25799-problem6/pull/8)),
     coordinate-ring 2-jet = Cartier flex ideal `WeierstrassJetCartierBridge.lean` (PR [#11](https://github.com/id5463/birkar-2612-25799-problem6/pull/11)),
     8 distinct affine flex points `WeierstrassFlexPointSet.lean` (PR [#12](https://github.com/id5463/birkar-2612-25799-problem6/pull/12)),
     and 8 distinct maximal-ideal closed support points `WeierstrassFlexSupportPoints.lean` (PR [#13](https://github.com/id5463/birkar-2612-25799-problem6/pull/13)).
2. **Origin-free `deg A = 3` Hessian / 2-jet rule (`R₂(L)`) core & spec:**
   - Group/coset reconstructibility, cardinality-9 model, smooth klt interval `0 ≤ t < 1`,
     and target data (`c' = 1`, `Γ' = {1, 9}`, `σ'(t) = 9t`) in `PolarizedFlexLevel.lean` (PR [#6](https://github.com/id5463/birkar-2612-25799-problem6/pull/6)).
   - Proof & Lean interface contract in [`docs/OriginFreeR2RuleSpec.md`](OriginFreeR2RuleSpec.md) (PR [#9](https://github.com/id5463/birkar-2612-25799-problem6/pull/9)).
   - Seesaw-to-relative-class quotient bridge `RelativePicLevelBridge.lean` (PR [#10](https://github.com/id5463/birkar-2612-25799-problem6/pull/10)).
   - Higher-dimensional rule roadmap in [`docs/HigherDimRuleRoadmap2026.md`](HigherDimRuleRoadmap2026.md) (`6201803`).
3. **Secondary coefficient candidate (`D_{α,β} = σ + α div(f) + β div(g)` — parked baseline):**
   - `WeierstrassCoefficientDivisor.lean` (PR [#4](https://github.com/id5463/birkar-2612-25799-problem6/pull/4) & PR [#5](https://github.com/id5463/birkar-2612-25799-problem6/pull/5)).
   - Parked as a baseline/contrast unless unmarked fibration recovery and `deg f = 8`, `deg g = 12`
     on `ℙ¹` are solved.

## Open PR & known maintenance items

- **Open PR [#14](https://github.com/id5463/birkar-2612-25799-problem6/pull/14)**
  (`agent/flex-reduced-quotient`, commit `6e76a8a`, `BirkarProblem6/StringTheory/WeierstrassFlexReducedQuotient.lean`):
  proves `IsReduced` for the smooth affine flex quotient over algebraically closed `k`
  (`12 ≠ 0`, `Δ ≠ 0`). CI run `50993349421` failed on 4 minor errors:
  - line `63:6`: `No goals to be solved` (redundant `exact` after `rw`);
  - line `71:35`: `Unknown identifier on` (missing `open Function` / `Function.onFun`);
  - lines `158:6`, `159:6`: `Ideal.Quotient.lift` missing explicit ideal argument `J`;
  - line `164:18`: `pointIdeal_eq_ker_evalAtPoint` given extra proof argument `i.2.2`.
- **Unimported WIP file:** `BirkarProblem6/Vendor/LogPairsAglib.lean` (not imported in `BirkarProblem6.lean`).
- **Non-blocking linter warnings:** ~30 minor warnings introduced across PRs #5–#13 (unused `simp` args,
  unused `ring`/`rfl`/`norm_num`, `<;>` → `;`, unused variable names `hp`/`hq`/`g`) plus pre-existing
  warnings in `Vendor/LogPairs.lean`, `WeierstrassFlex.lean`, `WeierstrassFlexUsageB.lean`, `EllipticPnBirkarCore.lean`.

## Verified checkpoints

* Baseline after removing duplicate `IsCartierZeroDivisor`: `f3b1034b9be21869580efb98fd3f676270706a04`, run [50860113052](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/50860113052).
* PR [#1](https://github.com/id5463/birkar-2612-25799-problem6/pull/1) (`WeierstrassFlex.lean`): merged as `ad539af7805f652057da8ada42f0f236995b2a42`, run [50897868534](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/50897868534).
* PR [#2](https://github.com/id5463/birkar-2612-25799-problem6/pull/2) (`WeierstrassFlexUsageB.lean`): merged as `51758bec80608b82305ec17ad80117f8e2fa8260`, run [50910016753](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/50910016753).
* PR [#3](https://github.com/id5463/birkar-2612-25799-problem6/pull/3) (`WeierstrassFlexProjective.lean`): `7372a8eb8223b428fb0cd072aae8fb8441c12c7b`, run [50927361849](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/50927361849) (403 audited decls); merged as `7403b9009acdb1786356f20b9a01a89026bc9ebd`.
* PR [#4](https://github.com/id5463/birkar-2612-25799-problem6/pull/4) (`agent/coefficient-divisor`) & PR [#5](https://github.com/id5463/birkar-2612-25799-problem6/pull/5) (`25f8c27`, `WeierstrassCoefficientDivisor.lean`): merged.
* PR [#6](https://github.com/id5463/birkar-2612-25799-problem6/pull/6) (`82b1eca`, `PolarizedFlexLevel.lean`): merged.
* PR [#7](https://github.com/id5463/birkar-2612-25799-problem6/pull/7) (`698d3a2`, `WeierstrassJetWronskian.lean`): merged.
* PR [#8](https://github.com/id5463/birkar-2612-25799-problem6/pull/8) (`b1b42ca`, `WeierstrassPsiSeparable.lean`): merged.
* PR [#9](https://github.com/id5463/birkar-2612-25799-problem6/pull/9) (`77ccc16`, `docs/OriginFreeR2RuleSpec.md`): merged.
* PR [#10](https://github.com/id5463/birkar-2612-25799-problem6/pull/10) (`e3e5c61`, `RelativePicLevelBridge.lean`): merged.
* PR [#11](https://github.com/id5463/birkar-2612-25799-problem6/pull/11) (`d893325`, `WeierstrassJetCartierBridge.lean`): merged.
* PR [#12](https://github.com/id5463/birkar-2612-25799-problem6/pull/12) (`605e4fa`, `WeierstrassFlexPointSet.lean`): merged.
* PR [#13](https://github.com/id5463/birkar-2612-25799-problem6/pull/13) (`d523228`, `WeierstrassFlexSupportPoints.lean`): merged (run `50993302766`).
* Roadmap doc sync (`6201803`, `986d9ae3cfc41763d279e4ef30eba42bc6fdd024`): run [50999157039](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/50999157039) passed (517 audited decls).

## Scope boundaries & lookup-before-write summary (2026-12-22)

See [`docs/ExternalLean4LookupReport2026.md`](ExternalLean4LookupReport2026.md) §6 for full paths.
Only `kangxyz/aglib` (`4f65be4e`, `v4.34.1`) is a Lake dependency; all other repos below are external non-dependencies:

* **`kangxyz/aglib` (`4f65be4e`, Lake dep, `v4.34.1`):** already provides `Weierstrass/BaseChange.lean`, `structureMap_flat`, `structureMap_proper`, `structureMap_geometricallyIntegral`, `EffectiveCartierDivisor/Relative/ZeroScheme.lean`, `Curves/Picard/*` (`DivisorClass`, `DivisorSheaf`, `EffectiveClass`, `KummerExactness`, `NormDegree`), and `RightDerivedFunctorPlus/BaseChange/*`.
* **`openai/math` (`25d68c07`, 2026-12-19, `v4.34.1`, non-dep; earlier `d8a83e95` cited for Dec 11/14 Usage B):**
  - `Scheme.{u}` (preferred ports): `HilbertScheme/Presentations/Affine/IdealCoefficientBaseChange.lean`, `Quotients/FiniteDescent/Seesaw.lean`, `CartierSections/{LocalMultiplier,WeightIdeals}.lean`.
  - `Scheme.{0}` (needs universe lift or wrapper): `Divisors/LineBundles/Relative/{CartierBaseChange,CartierDegreeBaseChange}.lean`.
  - `#066` (`CartierChartCompactnessSupport.lean`) is single-chart compactness only; `#039` (`MaximalSeshadriConstants.lean`) gives non-explicit, `(S, L)`-dependent `r₀(S, L)`.
* **`TauCetiProject/TauCeti` (`98f1a4b6`, Apache-2.0, `v4.38.0-rc2`, non-dep):** already has smooth `E[n]` / `ThreeTorsion.lean` / `LevelThreeNormalForm.lean`, `Div_{X/S}`, `divisorialPart` (Stacks 0BIB), sheaf-level `Modules/FittingIdeal/Pullback.lean`, and `PicardFunctor/Abel/GenusOne.lean`. Reference/selective-port only due to Lean version gap.
* **`AxiomMath/MMP` (`53e5ba1a`, `v4.36.0`, non-dep):** already has `SlcPrescribedSections.lean`, `NormalizationConductorFormula.lean`, `Positivity/Kleiman/RelativeCartier.lean`, `RiemannRochHodgeIndex.lean`.
* **`AndrewVSutherland/alpoge-anon-claude` (`91ea0fd9`, non-dep):** `HironakaTheorem.lean` transitive axiom audit is **still pending**; do not bridge before auditing.
* **Confirmed open gaps across all repos:** (1) singular-inclusive (`Δ = 0`, no `[W.IsElliptic]`) universal projective Hessian–flex divisor over `Spec (ℤ[1/3][f, g])`; (2) genuine `d ≥ 2` Birkar `arXiv:2612.25799` Problem (6) functorial divisor rules `F ⟶ 𝔖_{Ξ'}` × arithmetic tensor geometry (Usage B).

## Master execution plan (P0 → P4)

* **P0 — Stabilize & sync (immediate, 1–2 small PRs):**
  1. Fix the 4 minor errors in open PR [#14](https://github.com/id5463/birkar-2612-25799-problem6/pull/14) (`WeierstrassFlexReducedQuotient.lean`) and merge.
  2. Clean up PR #5–#13 non-blocking linter warnings and decide `Vendor/LogPairsAglib.lean` (promote unique pieces and audit, or archive so `BirkarProblem6/` has no unimported WIP).
  3. Keep `docs/NEXT.md`, [`docs/HigherDimRuleRoadmap2026.md`](HigherDimRuleRoadmap2026.md), [`docs/OriginFreeR2RuleSpec.md`](OriginFreeR2RuleSpec.md), and `README.md` synced.
* **P1 — Close the universal `d = 1` milestone (2 PRs):**
  1. `WeierstrassFlexProjectiveReduced.lean`: combine `Q_Z × k` (`WeierstrassFlexProjective.lean`) with PR #14 (`IsReduced Q_Z`) for smooth algebraically closed `k`, `12 ≠ 0` (9 reduced closed points for `L = O(3O)`).
  2. `WeierstrassFlexUniversal.lean`: singular-inclusive Hessian–flex `IsRelativeEffectiveCartier` divisor over `Spec (ℤ[1/3][f, g])`, assembled directly from Aglib (`Weierstrass/BaseChange.lean`, `structureMap_flat`, `structureMap_geometricallyIntegral`, `ZeroScheme.lean`).
* **P2 — Thin `v4.34.1` infrastructure reuse layer (2–3 PRs, no re-implementation):**
  - First inspect `Aglib`'s `Curves/Picard/*` and `RightDerivedFunctorPlus/BaseChange/*`.
  - Port/adapt from `openai/math` (`25d68c07`, preserving Apache-2.0 headers & exact commit provenance in `NOTICE`): `IdealCoefficientBaseChange.lean` (`Scheme.{u}`), `FiniteDescent/Seesaw.lean` (`Scheme.{u}`), `CartierSections/{LocalMultiplier,WeightIdeals}.lean`, and `CartierBaseChange.lean` / `CartierDegreeBaseChange.lean` (handling the `Scheme.{0}` pin).
* **P3 — Primary `d ≥ 2` functorial divisor rule track (focus on one track first):**
  - **Recommended primary: Track B (weighted initial-order / `Fitt₀` / ideal-coefficient rule on flat families)** — leverages `CokernelAndMinors`, `SmithNormalForm`, `WeierstrassHigherDim`, `Cy3WeightedBlowupLct`, Usage B (`diagLoss` / `FunctionFieldHeight`), and ported `IdealCoefficientBaseChange` / `LocalMultiplier` / `WeightIdeals`.
    1. Define an explicit `d ≥ 2` source subfunctor (distinguishing marked vs unmarked).
    2. Prove strict base-change compatibility over arbitrary flat families.
    3. Prove sharp uniform small-`t` thresholds / Usage B height bounds (explicitly excluding unbounded collisions like `1/(72m+60) → 0`).
    4. Prove reconstructibility or state the exact obstruction honestly.
  - Secondary: Track A (`#039` Seshadri boundary rule on polarized surfaces, after checking `r₀(S, L)` uniformity and dependency cost).
  - Long-term: Track C (`#066` Fano-contraction uniform Cartier sections — preprint-only core; keep separate from zero-axiom spine).
* **P4 — Scheme-level `R₂(L)` §3.1 closure & on-demand audit:**
  - Close [`docs/OriginFreeR2RuleSpec.md`](OriginFreeR2RuleSpec.md) (`prop-relative-jet-divisors`, `lem-wronskian`, `cor-relative-wronskians`, `L ↦ L ⊗ p^* N` invariance, curve `IsSLC`/`IsKlt`/`vol`), reusing `Aglib/Curves/Picard/*` and ported `Seesaw.lean`.
  - Run transitive axiom audit on `alpoge-anon-claude`'s `HironakaTheorem.lean` only if a char-0 resolution bridge is needed.
  - Keep `D_{α,β}` (PR #4/#5) parked unless unmarked fibration recovery and `deg f = 8, deg g = 12` are resolved.

## Repository conventions

Use `gh` / GitHub source evidence, GitHub Actions CI only for Lean (no local `lake build` CI),
zero `sorry` / `admit` / custom axioms, import every new module in `BirkarProblem6.lean`,
and audit headline declarations in `Audit.lean`. Original contributions use MITNC-1.0 (`LICENSE`, `NOTICE`);
third-party works retain their upstream licenses.

- Detailed proof and Lean interface specification for origin-free `R₂(L)`: [`docs/OriginFreeR2RuleSpec.md`](OriginFreeR2RuleSpec.md).
- Higher-dimensional (`d ≥ 2`) functorial divisor rule roadmap: [`docs/HigherDimRuleRoadmap2026.md`](HigherDimRuleRoadmap2026.md).
- External Lean 4 lookup audit: [`docs/ExternalLean4LookupReport2026.md`](ExternalLean4LookupReport2026.md).

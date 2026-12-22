# Higher-Dimensional Functorial Divisor Rules Roadmap (2026-12-22)

This roadmap guides subsequent development in `birkar-2612-25799-problem6` beyond the
`d = 1` origin-free Hessian–flex rule `R₂(L)`. It maps out which heavy algebraic-geometry
building blocks **already exist** in external repositories (separating Lean-verified theorems
from preprint-only PDFs), which gaps are **genuinely open** in Birkar `arXiv:2612.25799`
Problem (6), and a concrete phase-by-phase execution plan.

All upstream references below were checked directly against local checkouts at:
- `birkar-2612-25799-problem6`: commit `986d9ae3cfc41763d279e4ef30eba42bc6fdd024` (`leanprover/lean4:v4.34.1`, Mathlib `d13f23b7`, CI run `50999157039`, 517 audited declarations)
- `kangxyz/aglib`: commit `4f65be4eafa8964bd1f7a83682e99aa8165bd418` (`v4.34.1`, **Lake dependency**)
- `openai/math`: commit `25d68c07` (2026-12-19, `v4.34.1`, Mathlib `d13f23b7`; earlier `d8a83e95` cited for Dec 11/14 Usage B manuscripts)
- `TauCetiProject/TauCeti`: commit `98f1a4b6f14194fa5087ba2ed66ce3289eb99fd0` (Apache-2.0, **`v4.38.0-rc2`**, non-dep)
- `AxiomMath/MMP`: commit `53e5ba1a99cff54a19cae10b910942ef991710e2` (**`v4.36.0`**, non-dep)
- `AndrewVSutherland/alpoge-anon-claude`: commit `91ea0fd9` (`v4.34.1`, non-dep; cited in `ExternalCitations.lean`)

---

## 1. Current Baseline (What Is Already Closed in This Repo)

On `main` (`986d9ae`, PRs #1–#13 merged, 517 audited declarations), the `d = 1` elliptic Hessian–flex / 2-jet track has:
- Projective Hessian–flex Cartier divisor over any field `k` with `(3 : k) ≠ 0`, including
  singular fibers `Δ = 0` and `char k = 2`, with global sections ring `Q_Z × k` and
  `finrank = 9` (`WeierstrassFlexProjective.lean`).
- Coordinate-ring 2-jet determinant bridge (`WeierstrassJetCartierBridge.lean`),
  `Ψ₃` separability (`WeierstrassPsiSeparable.lean`), 8 distinct affine flex points
  (`WeierstrassFlexPointSet.lean`), and 8 distinct maximal-ideal closed support points
  (`WeierstrassFlexSupportPoints.lean`).
- Group/coset reconstructibility & target numerical core (`PolarizedFlexLevel.lean`),
  seesaw-to-relative-class bridge (`RelativePicLevelBridge.lean`), universe-polymorphic
  `FunctorialDivisorRulePoly.lean`, and `Scheme.{u}`-indexed
  `CartierDivisorRuleInstance.lean`.
- Higher-dimensional F-theory / CY3 / CY4 witness files (`WeierstrassHigherDim.lean`,
  `WeierstrassFermatAllDim.lean`, `WeierstrassHigherDimTangent.lean`,
  `Cy3WeightedBlowupLct.lean`).
- Secondary coefficient candidate `D_{α,β} = σ + α div(f) + β div(g)`
  (`WeierstrassCoefficientDivisor.lean`, PR #4/#5) — **parked as baseline** unless unmarked
  fibration recovery and `deg f = 8`, `deg g = 12` on `ℙ¹` are solved.
- **Open PR #14** (`agent/flex-reduced-quotient`, `6e76a8a`, `WeierstrassFlexReducedQuotient.lean`):
  smooth affine flex quotient reducedness (`IsReduced`), 4 minor compiler fixes away from green
  (CI run `50993349421`, lines 63, 71, 158–159, 164).
- **Technical debt:** unimported WIP `Vendor/LogPairsAglib.lean` and ~30 non-blocking linter
  warnings across PRs #5–#13.

**Honest scope note:** Even when `R₂(L)` is completed end-to-end as a Birkar §3.1 rule,
it remains a classical `d = 1` instance (plane-cubic flexes). Moving to **genuine
higher-dimensional (`d ≥ 2`) functorial divisor rules** on polarized varieties and
singular families is where novel mathematical contribution begins.

---

## 2. Verified External Building Blocks (`openai/math` & `alpoge-anon-claude`)

Do **not** conflate preprint PDFs with formalized Lean theorems. The table below tracks
what is actually formalized in Lean versus preprint-only.

### A. `openai/math` #066 — Bounded klt Complements & Uniform Cartier Sections
- **Preprints (PDF, not yet fully formalized in Lean):**
  - `Bounded-klt-complements-for-Fano-contractions-September-25-2026.pdf` (finite-rational
    Shokurov bounded-klt-complement conjecture for `ε`-lc Fano contractions over char-0
    algebraically closed fields, plus Birkar–Shokurov Cartier-divisor conjecture giving
    a Cartier divisor through a prescribed base point with pullback `lct` bounded below
    solely by `dim` and `ε`).
  - `Uniform-Cartier-sections-for-Fano-type-contractions-September-25-2026.pdf`.
- **Verified Lean scope (`lean/docs/066.md`):**
  - `lean/ComparatorChallenges/CartierChartCompactnessSupport.lean` proves **only** a
    single-chart compactness lemma:
    `OAI.CartierSections.isCompact_closedChartFieldRetraction_cone`
    (compactness of normalized chart-field retractions for weights `∑ aᵢ wᵢ = 1` on one
    formally unramified/étale local chart).
  - It does **not** yet formalize the full uniform Cartier-section theorem, fiberwise
    positive `lct` lower bounds, or bounded klt complements.
- **Reusable `v4.34.1` support modules under `lean/OAI/AlgebraicGeometry/CartierSections/`:**
  - `LocalMultiplier.lean` (`exists_unit_quotient_of_span_eq`, `rounding_criterion`,
    `admittingExponents_convex`)
  - `RegularJets.lean` (`isolated_unit_descends`, `isolated_unit_descends_from_completion`)
  - `WeightIdeals.lean`, `InitialExponents.lean`, `IsolatedJets.lean`,
    `InfinitesimalCharts.lean`, `ValuationBounds.lean`
  - `ChartCompactness.lean`, `ChartRetraction.lean`, `FieldTopology.lean`,
    `FieldRetraction.lean`, `ConeTopology.lean`.

### B. `openai/math` #039 — Nagata's Conjecture & Maximal Seshadri Constants
- **Preprints:**
  - `Nagatas-Conjecture-for-Plane-Curves-September-23-2026/main.pdf`
  - `Maximal-Seshadri-Constants-on-Arbitrary-Polarized-Surfaces-September-23-2026/main.pdf`
- **Verified Lean scope (`lean/docs/039.md`):**
  - `lean/ComparatorChallenges/Nagata.lean`: simultaneous strict inequality
    `∑ mᵢ < d √r` for all nonzero effective plane curves through `r ≥ 10` very general
    complex points (including reducible curves, repeated components, unequal multiplicities).
  - `lean/ComparatorChallenges/MaximalSeshadriConstants.lean`: for every smooth integral
    complex projective surface `(S, L)` with ample `L` and all sufficiently large `r`
    (threshold depending on `(S, L)`, non-explicit and non-uniform across all surfaces),
    the multipoint Seshadri constant equals `√(L² / r)` and the corresponding boundary
    class on the point blowup is nef.
  - Note: in `MaximalSeshadriConstants.lean`, the repo already defines `Surface`,
    `LineBundle`, `LineBundle.IsAmple`, `moduleTensor`, `modulePow`, `sectionOpen`.
- **Reusable `v4.34.1` support modules under `lean/OAI/AlgebraicGeometry/Seshadri/Blowup/`:**
  - `ExceptionalIdeal.lean`, `BlowupIntersectionGrowth.lean`, `BoundaryNef.lean`,
    `PointBlowupExistence.lean`, `PointSmoothness.lean`, `ReesAlgebra.lean`,
    `BlowupProper.lean`, `NefPerturbation.lean`, `EventualExceptionalAmple.lean`.

### C. `openai/math` Base-Change & Seesaw Infrastructure (Same `v4.34.1` Toolchain)
Checked at `openai/math` commit `25d68c07` (2026-12-19, `v4.34.1`):
- **`Scheme.{u}` universe-polymorphic (preferred ports):**
  - `lean/OAI/AlgebraicGeometry/HilbertScheme/Presentations/Affine/IdealCoefficientBaseChange.lean`
    — ideal coefficients for flat sources commute with arbitrary affine base change;
  - `lean/OAI/AlgebraicGeometry/Quotients/FiniteDescent/Seesaw.lean` — seesaw descent step (`trivial`).
- **`Scheme.{0}`-pinned (requires universe lift or `Scheme.{0}` wrapper when porting):**
  - `lean/OAI/AlgebraicGeometry/Divisors/LineBundles/Relative/CartierBaseChange.lean`
    — `relativeCartier_regularPrincipalImageIdeals_baseChange`;
  - `lean/OAI/AlgebraicGeometry/Divisors/LineBundles/Relative/CartierDegreeBaseChange.lean`
    — `relativeCartierDegree_baseChange`;
  - Plus `CartierBaseChangeIdeal.lean`, `CartierChartBaseChange.lean`,
    `CartierFiberChow.lean`, `CartierFiberPoint.lean`, `PrincipalDivisor.lean`,
    `ZeroCover.lean`.

### D. Other Relevant `openai/math` Preprints (Background / Premise Candidates)
From `openai/math/CONTENTS.md`:
- `Uniform-indices-for-semi-log-canonical-log-Calabi-Yau-pairs-October-5-2026`
  (uniform indices for slc log CY pairs)
- `Uniform-log-Iitaka-fibrations-and-bounded-moduli-denominators-October-4-2026`
  (`d ≥ 5` lc pairs, uniform log Iitaka fibrations & moduli divisor denominators)
- `#036`: Numerical semiampleness & generalized minimal models (Generalized Abundance &
  generalized lc MMP / Mori fiber spaces)
- `#037`: Ordinary-double-point volume gap for singular complex algebraic klt germs
  (`normalized volume ≤ 2(n−1)^n`)

### E. `alpoge-anon-claude`
- `further/statements/ResolutionOfSingularities.lean` and
  `projects/01-torsion-lang-silverman-shafarevich/src/R/BlowupsOfSchemes/EmbeddedResolution/HironakaTheorem.lean`
  (char-0 functorial resolution). **Prerequisite:** run a full transitive axiom audit
  before any formal bridge.

### F. `kangxyz/aglib` (`4f65be4e`, **Already a Lake Dependency**, `v4.34.1`)
- `Weierstrass/BaseChange.lean`, `structureMap_flat`, `structureMap_proper`,
  `structureMap_geometricallyIntegral`, and `EffectiveCartierDivisor/Relative/ZeroScheme.lean`
  (Kleiman Thm 3.13), `Relative/BaseChange.lean`.
- `Aglib/AlgebraicGeometry/Curves/Picard/*` (`DivisorClass`, `DivisorSheaf`, `EffectiveClass`,
  `KummerExactness`, `NormDegree`) and
  `Aglib/Algebra/Homology/DerivedCategory/RightDerivedFunctorPlus/BaseChange/*`.
  Always check Aglib before porting redundant curve Picard or base-change lemmas.

### G. `TauCetiProject/TauCeti` (`98f1a4b6`, Apache-2.0, **`v4.38.0-rc2`**, Non-Dep)
- Smooth `E[n]` (`rank n²`, étale away from `n`), `ThreeTorsion.lean` (`3P = 0 ↔ Ψ₃(x) = 0`
  for `[W.IsElliptic]`), `LevelThreeNormalForm.lean`, `Div_{X/S}` functor, `divisorialPart`
  (Stacks 0BIB), sheaf-level `Modules/FittingIdeal/Pullback.lean`, and
  `PicardFunctor/Abel/GenusOne.lean`. Reference or selective port only due to Lean version gap.

### H. `AxiomMath/MMP` (`53e5ba1a`, **`v4.36.0`**, Non-Dep)
- `MMP/AlgebraicGeometry/MMP/Abundance/Curve/SlcPrescribedSections.lean`,
  `Singularities/Slc/NormalizationConductorFormula.lean`,
  `Positivity/Kleiman/RelativeCartier.lean`,
  `Intersection/Surface/RiemannRochHodgeIndex.lean`. Reference/selective port only.

---

## 3. What Remains Open for Birkar `arXiv:2612.25799` Problem (6)

None of the external repos above directly constructs a Birkar §3.1 functorial divisor rule
`F ⟶ 𝔖_{Ξ'}` on higher-dimensional polarized varieties or singular families with:
1. Functorial assignment `D_R(X/S, B, A)` independent of `Pic(X/S)` representatives;
2. Strict base-change compatibility on families over reduced locally Noetherian bases;
3. Uniform small-`t` `slc` / `klt` thresholds and family local stability;
4. Target volume data `Ξ' = (d, Φ', Γ', σ'(t))` and reconstructibility (Prop 3.8).

Also still absent from all indexed repos: the singular-inclusive (`Δ = 0`, no `[W.IsElliptic]`)
universal projective Hessian–flex divisor over `Spec (ℤ[1/3][f, g])`.

---

## 4. Phased Execution Plan (P0 → P4)

### P0 — Stabilize & Sync (1–2 Small PRs, Immediate)
- Fix the 4 minor compiler errors in open PR #14 (`agent/flex-reduced-quotient`,
  `WeierstrassFlexReducedQuotient.lean`, CI run `50993349421`) and merge.
- Clean up the ~30 non-blocking linter warnings introduced across PRs #5–#13.
- Decide the fate of unimported WIP draft `BirkarProblem6/Vendor/LogPairsAglib.lean`
  (promote unique audited pieces, or archive so `BirkarProblem6/` has no unimported WIP).
- Keep `docs/NEXT.md`, this roadmap, `docs/OriginFreeR2RuleSpec.md`, `docs/ExternalLean4LookupReport2026.md`,
  and the `MITNC-1.0` badge/notice in `README.md` synchronized.

### P1 — Close the Universal `d = 1` Milestone (2 PRs)
- `WeierstrassFlexProjectiveReduced.lean`: combine `Q_Z × k` (`WeierstrassFlexProjective.lean`)
  with PR #14 (`IsReduced Q_Z`) to close reducedness (9 distinct closed points) on smooth
  short Weierstrass curves over algebraically closed `k` with `12 ≠ 0`.
- `WeierstrassFlexUniversal.lean`: promote `WeierstrassFlexProjective.lean` to the universal
  singular-inclusive Hessian–flex `IsRelativeEffectiveCartier` family over
  `Spec (ℤ[1/3][f, g])` using Aglib's `Weierstrass/BaseChange.lean`, `structureMap_flat`,
  `structureMap_geometricallyIntegral`, and `ZeroScheme.lean`.

### P2 — Thin `v4.34.1` Infrastructure Reuse Layer (2–3 PRs)
- Check `Aglib`'s `Curves/Picard/*` and `RightDerivedFunctorPlus/BaseChange/*` first.
- Port or adapt from `openai/math` (`25d68c07`, same Lean/Mathlib pin; keep upstream Apache-2.0
  headers and record exact commit provenance in `NOTICE` and module docstrings):
  1. `IdealCoefficientBaseChange.lean` (`Scheme.{u}`) and `FiniteDescent/Seesaw.lean` (`Scheme.{u}`).
  2. `CartierSections/LocalMultiplier.lean` (`rounding_criterion`, `admittingExponents_convex`)
     and `WeightIdeals.lean`.
  3. `CartierBaseChange.lean` and `CartierDegreeBaseChange.lean` (handling the `Scheme.{0}` pin).

### P3 — Attack One `d ≥ 2` Functorial Divisor Rule Track End-to-End
Pick **one** track first and drive it to a verified theorem before expanding:

- **Primary Recommendation — Track B (Weighted Initial-Order / `Fitt₀` / Ideal-Coefficient Rule):**
  Best synergy with existing repo assets (`CokernelAndMinors`, `SmithNormalForm`,
  `WeierstrassHigherDim`, `Cy3WeightedBlowupLct`, Usage B `diagLoss` / `FunctionFieldHeight`)
  and `openai/math`'s `Scheme.{u}` `IdealCoefficientBaseChange.lean` + `LocalMultiplier.lean` /
  `WeightIdeals.lean`.
  1. Define an explicit `d ≥ 2` source subfunctor (distinguishing marked vs unmarked).
  2. Prove strict base-change preservation over arbitrary flat families.
  3. Prove sharp uniform small-`t` thresholds / Usage B height bounds (explicitly excluding
     unbounded collision families like `1/(72m+60) → 0`).
  4. Prove reconstructibility or state the exact obstruction honestly.
- **Secondary — Track A (Seshadri-Boundary / Point-Blowup Rule, leveraging #039):**
  Target smooth polarized projective surfaces `(S, L)` using `MaximalSeshadriConstants.lean`
  and `Seshadri/Blowup/BoundaryNef.lean`; scope `r₀(S, L)` uniformity and dependency cost first.
- **Long-Term — Track C (Fano-Contraction Uniform Cartier Section Rule, leveraging #066):**
  The full theorem is preprint-only (`CartierChartCompactnessSupport.lean` proves only a
  single-chart compactness lemma). Keep tagged as an external working premise if explored;
  do not mix into the zero-axiom core.

### P4 — Scheme-Level `R₂(L)` §3.1 Closure & On-Demand Audit
- Implement the remaining Birkar §3.1 contract items from `docs/OriginFreeR2RuleSpec.md`:
  `prop-relative-jet-divisors`, `lem-wronskian`, `cor-relative-wronskians`,
  representative independence `L ↦ L ⊗ p^* N`, `Pic(X/S) ↪ MCl(X/S)`, and curve
  `IsSLC`/`IsKlt` + `vol` — reusing `Aglib/Curves/Picard/*` and ported `Seesaw.lean`.
- Park `D_{α,β}` (PR #4/#5) unless unmarked fibration recovery and `deg f = 8`, `deg g = 12`
  are resolved.
- Before linking any theorem from `alpoge-anon-claude`'s `HironakaTheorem.lean`, run a
  full transitive axiom audit.
- Every new module must be imported in `BirkarProblem6.lean`, audited in `Audit.lean`,
  and pass `gate.sh` in GitHub Actions CI with zero `sorry`, zero `admit`, zero custom
  `axiom`s.

---

## 5. Practical Positioning
- **Near-term win:** PR #14 + reduced smooth projective flex + universal `Spec (ℤ[1/3][f, g])`
  singular-inclusive Hessian–flex divisor + `openai/math` (`25d68c07`) `v4.34.1` base-change ports.
- **High-impact math target:** Track B `d ≥ 2` functorial divisor rule with strict flat
  base change, uniform `slc`/`klt` thresholds, Usage B height bounds, and exact reconstructibility
  (or explicit obstruction).

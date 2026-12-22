# Higher-Dimensional Functorial Divisor Rules Roadmap (2026-12-22)

This roadmap guides subsequent development in `birkar-2612-25799-problem6` beyond the
`d = 1` origin-free Hessian–flex rule `R₂(L)`. It maps out which heavy algebraic-geometry
building blocks **already exist** in external repositories (separating Lean-verified theorems
from preprint-only PDFs), which gaps are **genuinely open** in Birkar `arXiv:2612.25799`
Problem (6), and a concrete phase-by-phase execution plan.

All upstream references below were checked directly against local checkouts at:
- `birkar-2612-25799-problem6`: commit `d523228` (`leanprover/lean4:v4.34.1`, Mathlib `d13f23b7`)
- `openai/math`: commit `d8a83e95` (`leanprover/lean4:v4.34.1`, Mathlib `d13f23b7`)
- `AndrewVSutherland/alpoge-anon-claude`: commit `91ea0fd9` (`v4.34.1`)

---

## 1. Current Baseline (What Is Already Closed in This Repo)

On `main` (`d523228`), the `d = 1` elliptic Hessian–flex / 2-jet track has:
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

### C. `openai/math` Relative Cartier Base Change (Same `v4.34.1` Toolchain)
Under `lean/OAI/AlgebraicGeometry/Divisors/LineBundles/Relative/`:
- `CartierBaseChange.lean` — `relativeCartier_regularPrincipalImageIdeals_baseChange`
- `CartierDegreeBaseChange.lean` — `relativeCartierDegree_baseChange`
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

---

## 3. What Remains Open for Birkar `arXiv:2612.25799` Problem (6)

None of the external repos above directly constructs a Birkar §3.1 functorial divisor rule
`F ⟶ 𝔖_{Ξ'}` on higher-dimensional polarized varieties or singular families with:
1. Functorial assignment `D_R(X/S, B, A)` independent of `Pic(X/S)` representatives;
2. Strict base-change compatibility on families over reduced locally Noetherian bases;
3. Uniform small-`t` `slc` / `klt` thresholds and family local stability;
4. Target volume data `Ξ' = (d, Φ', Γ', σ'(t))` and reconstructibility (Prop 3.8).

---

## 4. Phased Execution Plan

### Phase 1 — Close the Universal `d = 1` Milestone (Short, Clean Deliverable)
- Promote `WeierstrassFlexProjective.lean` from a single field `k` (`3 ≠ 0`) to the
  universal singular-inclusive family over `Spec (ℤ[1/3][f, g])` using Aglib's
  `Weierstrass/BaseChange.lean`, `structureMap_flat`,
  `structureMap_geometricallyIntegral`, and `ZeroScheme.lean`.
- Keep `docs/NEXT.md` synchronized with merged PRs (`Psi₃` separability, 2-jet Cartier
  bridge, seesaw bridge, 8 affine flex points, 8 maximal-ideal support points).
- Decide the fate of unimported WIP draft `BirkarProblem6/Vendor/LogPairsAglib.lean`
  (promote and audit, or archive in favor of Aglib + `openai/math`).
- Add a concise `MITNC-1.0` badge and 2-line notice at the top of `README.md`.

### Phase 2 — Port Relative Cartier & Local Multiplier Infrastructure (`v4.34.1`)
- Port or adapt from `openai/math` (`d8a83e95`, same Lean/Mathlib pin):
  1. `CartierBaseChange.lean` (`relativeCartier_regularPrincipalImageIdeals_baseChange`)
     and `CartierDegreeBaseChange.lean` (`relativeCartierDegree_baseChange`).
  2. `CartierSections/LocalMultiplier.lean` (`rounding_criterion`,
     `admittingExponents_convex`) and `WeightIdeals.lean` for weighted-order /
     multiplier-ideal divisor rule experiments.
- Keep upstream Apache-2.0 copyright headers and record exact commit provenance in
  `NOTICE` and module docstrings.

### Phase 3 — Attack Higher-Dimensional (`d ≥ 2`) Functorial Divisor Rules
Pick **one** track first and drive it to a verified theorem before expanding:

- **Track A (Seshadri-Boundary / Point-Blowup Rule, leveraging #039):**
  - Target domain: smooth polarized projective surfaces `(S, L)` (or families with very
    general marked point tuples).
  - Leverage `MaximalSeshadriConstants.lean` and `Seshadri/Blowup/BoundaryNef.lean` to
    control nefness of the blowup boundary `π^* L − √(L²/r) E` and investigate uniform
    vs. `(S, L)`-dependent thresholds `r₀(S, L)` — directly testing the uniformity gap
    noted in `lean/docs/039.md`.
- **Track B (Weighted Initial-Order / Conductor Rule, leveraging `CartierSections/`):**
  - Construct a functorial divisor assignment from weighted initial ideals or flat-family
    ideal coefficients (compare `openai/math` `HilbertScheme/Presentations/Affine/IdealCoefficientBaseChange.lean`
    and `Algebra/Determinantal/ConductorDuality.lean`).
  - Verify base-change preservation directly over arbitrary flat families before proving
    fiberwise `lct` bounds.
- **Track C (Fano-Contraction Uniform Cartier Section Rule, leveraging #066):**
  - Use #066's *preprint* theorem as an explicitly cited external working premise (per
    `AGENTS.md`) to construct a candidate divisor rule on `ε`-lc Fano contractions, and
    gradually replace pieces using `CartierSections/ChartCompactness.lean` and
    `RegularJets.lean`.

### Phase 4 — Scheme-Level `R₂(L)` Spec Closure & Audit Discipline
- Implement the remaining Birkar §3.1 contract items from `docs/OriginFreeR2RuleSpec.md`:
  `prop-relative-jet-divisors`, `lem-wronskian`, `cor-relative-wronskians`,
  representative independence `L ↦ L ⊗ p^* N`, `Pic(X/S) ↪ MCl(X/S)`, and curve
  `IsSLC`/`IsKlt` + `vol`.
- Before linking any theorem from `alpoge-anon-claude`'s `HironakaTheorem.lean`, run a
  full transitive axiom audit.
- Every new module must be imported in `BirkarProblem6.lean`, audited in `Audit.lean`,
  and pass `gate.sh` in GitHub Actions CI with zero `sorry`, zero `admit`, zero custom
  `axiom`s.

---

## 5. Practical Positioning
- **Near-term win:** universal `Spec (ℤ[1/3][f, g])` Hessian–flex divisor + `openai/math`
  `v4.34.1` relative Cartier base-change integration (strong open-source / ITP / CPP /
  JAR contribution).
- **High-impact math target:** using `#066` / `#039` / `#036` / `#037` as building blocks
  to prove a **genuinely new `d ≥ 2` functorial divisor rule** with uniform `slc`/`klt`
  bounds, reconstructibility, and moduli-morphism properties.

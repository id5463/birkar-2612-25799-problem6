# Current work and handoff

This is the single current progress record for the repository. Replace the
status and evidence below at each stable checkpoint; do not create competing
progress files.

## Active objective (completed)

Delivered the **complete projective Weierstrass Hessian–flex / 3-division
divisor** on Aglib's `WeierstrassCurve.Projective.scheme (shortWeierstrassCurve f g)`
over any field `k` with `(3 : k) ≠ 0` (arbitrary `f, g`, including singular fibers
`Δ = 0` and `char k = 2`; `char k = 3` excluded), including:

- homogeneous cubic Hessian section `3XY² + 3fX²Z + 9gXZ² - f²Z³` (`H / 8`),
- two-chart (`D₊(Y)`, `D₊(Z)`) `UnitCocycle` twisting bundle `𝒪_E(-3)` and global
  section `φ_flex : 𝒪_E(-3) ⟶ 𝒪_E`,
- `IsRelativeEffectiveCartier (zeroInclusion (flexSheafMap f g)) (structureMap W)`
  and `projectiveFlexDivisorObj : Rules.CartierZeroDivisorObj (Spec k)`,
- exact chart kernels `⟨h/Z³⟩` and `⟨h/Y³⟩`, infinity membership
  (`infinityPoint_mem_projectiveFlex`), and complement `projectiveFlex_mem_affine_or_eq_infinity`,
- exact local infinity multiplicity `1` (`⟨s₁⟩ = 𝔪_O`, `dim_k = 1`) and `z`-chart rank `8`,
- global sections ring equivalence `Γ(zeroScheme (flexSheafMap f g), ⊤) ≃ₐ[k] Q_Z × k`
  (`projectiveFlex_globalSections_algEquiv`, via elementary Bézout idempotent splitting
  `infinityFlexQuotient_split` and two-open gluing), and
- global rank `9` (`projectiveFlex_globalSections_finrank_eq_nine`).

Also integrated the fixed-rational-coordinate Usage B height theorem
(`natDegree ≤ 8H`), sharpness witness, and nonvanishing-distinction examples,
reusing `StringTheory.Ψ₃_shortWeierstrassCurve` with no duplicate `Ψ₃` expansion.

## Verified checkpoints

* Baseline after removing duplicate `IsCartierZeroDivisor`: commit
  `f3b1034b9be21869580efb98fd3f676270706a04`; GitHub Actions run
  [50860113052](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/50860113052)
  passed.
* PR [#1](https://github.com/id5463/birkar-2612-25799-problem6/pull/1)
  (`agent/weierstrass-flex`, `BirkarProblem6/StringTheory/WeierstrassFlex.lean`):
  merged to `main` as `ad539af7805f652057da8ada42f0f236995b2a42`; run
  [50897868534](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/50897868534)
  passed.
* PR [#2](https://github.com/id5463/birkar-2612-25799-problem6/pull/2)
  (`agent/flex-usage-b`, `BirkarProblem6/UsageB/WeierstrassFlexUsageB.lean`,
  reusing `StringTheory.Ψ₃_shortWeierstrassCurve`): merged to `main` as
  `51758bec80608b82305ec17ad80117f8e2fa8260`; run
  [50910016753](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/50910016753)
  passed.
* PR [#3](https://github.com/id5463/birkar-2612-25799-problem6/pull/3)
  (`agent/flex-projective`, `BirkarProblem6/StringTheory/WeierstrassFlexProjective.lean`):
  - §§1–4 checkpoint `7a086fe`: run
    [50920852449](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/50920852449)
    passed (396 audited declarations, 0 errors, 0 warnings in `WeierstrassFlexProjective.lean`).
  - Complete §§1–5 (`Q_Z × k` and `finrank = 9`) commit `7372a8eb8223b428fb0cd072aae8fb8441c12c7b`:
    run [50927361849](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/50927361849)
    passed (`OK: Audited 403 declarations (5 axiom-free, 398 using only subsets of ['Classical.choice', 'Quot.sound', 'propext']).`,
    0 errors, 0 warnings in `WeierstrassFlexProjective.lean`).
  - Merged to `main` as `7403b9009acdb1786356f20b9a01a89026bc9ebd`.

## Active research track: origin-free `deg A = 3` Hessian / 2-jet rule (`R_2(L)`)

Primary full-rule candidate is now the origin-free locus `D_L = {p : O_E(3p) ≅ L}` for
a smooth genus-one curve with polarization line bundle `L` of degree `3` — equivalently
the plane-cubic Hessian of the embedding `|L|` and Birkar's second jet / Wronskian
divisor `R_2(L)`. Unlike fixed-origin `E[3]`, it depends only on the polarization class,
and actual-set equality `D_L = D_{L'}` forces `L ≅ L'` (choose a common point `p`).
Source data `Ξ = (1, Φ_0, {3}, 3t)` on smooth genus-1 families with `A ∈ Pic(X/S)` of
fiber degree `3`; target `Ξ' = (1, Φ_1, {1,9}, 9t)`, `c'=1`, `N_R = R_2(L)` integral
Cartier, sharp klt interval `0 ≤ t < 1` on smooth char-0 fibers.

`agent/r2-flex-level` proves the exact group/coset, reconstructibility, cardinality,
smooth-multiplicity interval, and target-number core in `PolarizedFlexLevel.lean`.
It does not yet claim full `S_{Ξ'}` membership, which needs the scheme-level jet divisor
theorem (`prop-relative-jet-divisors` / Wronskian corollary), seesaw, `MCl`, and local
stability. The full-paper formalization line has been instructed to prioritize the
jet numerical/Wronskian and target-family interfaces.

The earlier coefficient combination remains as a secondary candidate (its branch
`agent/coefficient-divisor` and PR #4 are already merged; PR #5 target bounds also
merged at `25f8c27`). Its domain additionally needs `deg f=8`, `deg g=12` on `P¹` to
exclude simultaneous zeros at infinity, and a canonical way to recover the fibration
from unmarked `(X,A)` (or an explicit marked subfunctor statement).

### Secondary coefficient candidate record

Branch `agent/coefficient-divisor` introduces
`BirkarProblem6/StringTheory/WeierstrassCoefficientDivisor.lean`, the verified
algebraic/cokernel core of `D_{α,β} = σ + α div(f) + β div(g)` for
`α = p/m`, `β = q/m`, with principal generator `f^p g^q`. Its target is not yet
claimed to satisfy full `S_{Ξ'}`. The required next proofs are universal relative
Cartier data, a non-empty base-change-closed target domain with slc/lct bounds, and
true general-fiber volume membership in `Γ'`. This track runs alongside the separate
full-paper formalization repository.

## In progress / scope boundaries

* `WeierstrassFlexProjective.lean` is proved over any field `k` with `(3 : k) ≠ 0`
  (including `Δ = 0` and `char k = 2`); `char k = 3` is excluded, and base change over
  a general base ring `Spec (ℤ[1/3][f, g])` is not yet formalized.
* `BirkarProblem6/Vendor/LogPairsAglib.lean` remains an unimported WIP draft.
* External repos (`openai/math`, `AndrewVSutherland/alpoge-anon-claude`,
  `facebookresearch/atlas-lean`, `riemann-hypothesis`, `TauCetiProject/TauCeti`,
  `AxiomMath/MMP`) are **not** Lake dependencies;
  `alpoge-anon-claude`'s `HironakaTheorem.lean` has not been transitively axiom-audited.
* **Lookup-before-write update (2026-12-22):** see
  [`docs/ExternalLean4LookupReport2026.md`](ExternalLean4LookupReport2026.md) §6.
  Smooth `E[3]` / `E[n]` over arbitrary bases (rank `n²`, étale away from `n`),
  `3P = 0 ↔ Ψ₃(x) = 0` over arbitrary `CommRing R` (`[W.IsElliptic]`), universal
  level-3 normal form, `Div_{X/S}`, and `divisorialPart` (Stacks 0BIB) **already exist**
  in `TauCetiProject/TauCeti` (`98f1a4b6`, Apache-2.0, Lean **`v4.38.0-rc2`**).
  Relative Cartier base change and `LogKodaira/*` **already exist** in `openai/math`
  (`25d68c07`, `v4.34.1`) and Aglib (`4f65be4e`, already a Lake dep).
  Do **not** re-implement those generic foundations from scratch.

## Repository conventions

Use `gh` / GitHub source evidence, cloud CI only for Lean, zero `sorry` /
`admit` / custom axioms, and `Audit.lean` for every headline declaration.
Original contributions use MITNC-1.0 (MIT + NO CLAUDE); see `LICENSE` and
`NOTICE`. Third-party works retain their upstream licenses.

## Next exact research targets (choose before writing new Lean)

1. **Universal singular-inclusive Hessian–flex family over `Spec (ℤ[1/3][f, g])`**:
   genuinely absent from `TauCeti` (`[W.IsElliptic]` only, no Hessian cubic), Aglib,
   `openai/math`, and `AxiomMath/MMP` — assemble directly from Aglib's existing
   `Weierstrass/BaseChange.lean`, `structureMap_flat`, `structureMap_geometricallyIntegral`,
   and `EffectiveCartierDivisor/Relative/ZeroScheme.lean`.
2. **Reuse/port existing `v4.34.1` / `TauCeti` infrastructure instead of hand-writing**:
   - from `openai/math` (`25d68c07`, same `v4.34.1` toolchain): `Divisors/LineBundles/Relative/CartierBaseChange.lean`, `CartierDegreeBaseChange.lean`, `LogKodaira/`, `CartierSections/`;
   - from `TauCeti` (`98f1a4b6`, `v4.38.0-rc2`, Apache-2.0): port `DivisorialPart.lean` or `EffectiveCartierDivisor/Functor/` only if needed for Birkar Problem (6).
3. **Transitive axiom audit** of `alpoge-anon-claude`'s `HironakaTheorem.lean`
   before considering any formal resolution-of-singularities bridge.
4. **Promote `Vendor/LogPairsAglib.lean`** (currently unimported WIP) once ready,
   or replace with verified Aglib-backed Cartier divisor lemmas.

- Detailed proof and Lean interface specification for the origin-free `deg A = 3` `R_2(L)` rule: [`docs/OriginFreeR2RuleSpec.md`](OriginFreeR2RuleSpec.md).
- Higher-dimensional (`d ≥ 2`) functorial divisor rule roadmap grounded in `openai/math` (`#066`, `#039`, `CartierBaseChange`, `CartierSections`) and `alpoge-anon-claude`: [`docs/HigherDimRuleRoadmap2026.md`](HigherDimRuleRoadmap2026.md).

# Projective Weierstrass Hessian–flex / 3-division divisor

**Module:** `BirkarProblem6/StringTheory/WeierstrassFlexProjective.lean`
**Namespace:** `BirkarProblem6.StringTheory`
**Toolchain:** Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, Aglib `4f65be4eafa8964bd1f7a83682e99aa8165bd418`

## 1. Mathematical summary

This module globalizes the affine `z`-chart Hessian–flex divisor of
[`WeierstrassFlex.lean`](../BirkarProblem6/StringTheory/WeierstrassFlex.lean) to
the actual projective short Weierstrass cubic
`E = WeierstrassCurve.Projective.scheme (shortWeierstrassCurve f g)` over `Spec k`,
using Aglib's two-chart open cover `monicChartCover` (`D₊(Y)` and `D₊(Z)`).

1. **Homogeneous cubic Hessian polynomial (`H / 8`):**
   `weierstrassFlexCubicPoly f g = 3XY² + 3fX²Z + 9gXZ² - f²Z³ ∈ R[X, Y, Z]₃`
   satisfies `8 · eval = weierstrassHessianForm`, is homogeneous of degree `3`,
   commutes strictly with every ring homomorphism, and scales by `u⁸` under
   `(f, g, x, y, z) ↦ (u⁴f, u⁶g, u²x, u³y, z)`.
   - Dehomogenizing on `D₊(Z)` (`Z = 1`) recovers `weierstrassFlexSection W`
     (= Mathlib's `W.Ψ₃(x)`).
   - Dehomogenizing on `D₊(Y)` (`Y = 1`) yields
     `weierstrassFlexInfinitySection f g = 3u + 3fu²v + 9guv² - f²v³`.
2. **Exact infinity multiplicity `1` (any field `k` with `3 ≠ 0`, arbitrary `f, g`,
   including `Δ = 0` and `char k = 2`):**
   - `infinityMaxIdeal f g = ⟨u, v⟩` is the maximal ideal of `O = [0 : 1 : 0]`.
   - `Ideal.span {s₁, v} = infinityMaxIdeal f g`, so `V(s₁, v) = {O}` reduced.
   - In `R_O = Localization.AtPrime (infinityMaxIdeal f g)`, the Weierstrass
     relation `v(1 - fuv - gv²) = u³` forces `v ∈ ⟨u³⟩` and `s₁ = u · unit`, hence
     `Ideal.span {s₁} = maximalIdeal R_O`, `R_O ⧸ ⟨s₁⟩ ≃ₐ[k] k`, and
     `Module.finrank k (R_O ⧸ ⟨s₁⟩) = 1`.
3. **Exact `z`-chart rank `8`:**
   via Aglib's `affineColength_eq_normDegree` and Mathlib's `Algebra.norm_algebraMap`,
   `Module.finrank k (affineRing W ⧸ ⟨weierstrassFlexSection W⟩) = 8`.
   Together with the infinity multiplicity `1`, `projectiveFlex_degree_sum` records `8 + 1 = 9`.
4. **Global twisting bundle `𝒪_E(-3)` and relative effective Cartier divisor:**
   - `flexCocycle` is an Aglib `UnitCocycle` on `{D₊(Y), D₊(Z)}` with transition
     `(Y / Z)³`, yielding `flexTwistingBundle : LineBundle (scheme W)`.
   - The local sections `h / Y³` and `h / Z³` glue via `TopCat.Sheaf.existsUnique_gluing'`
     to `flexSheafMap : (flexTwistingBundle W).val ⟶ 𝒪_E`.
   - For any field `k` with `(3 : k) ≠ 0`, `flexSheafMap` is monic (by
     `scheme_isIntegral_of_isDomain` and `nonzero_lineBundleMap_mono`) and
     `projectiveFlex_isRelativeEffectiveCartier` proves
     `IsRelativeEffectiveCartier (zeroInclusion (flexSheafMap f g)) (structureMap W)`.
   - `projectiveFlexDivisorObj` packages this as a `Rules.CartierZeroDivisorObj (Spec k)`
     with ambient scheme literally `WeierstrassCurve.Projective.scheme (shortWeierstrassCurve f g)`.
   - `infinityPoint_mem_projectiveFlex` proves `O = [0 : 1 : 0]` lies in the range, and
     `projectiveFlex_mem_affine_or_eq_infinity` proves every point outside `D₊(Z)` is `O`.
5. **Global sections ring equivalence `Q_Z × k` and exact rank `9`:**
   - Using an elementary Bézout idempotent splitting (no `Artinian` or `Algebra.norm`
     machinery required), `infinityFlexQuotient_split` proves
     `Q_Y ≃ₐ[k] Localization.Away v̄ × k` with first projection literally equal to the
     localization map (`infinityFlexQuotient_split_fst`).
   - `weierstrassTwoOpen_inf_eq_basicOpen` identifies `D₊(Y) ⊓ D₊(Z)` as the basic open
     of `v = Z / Y` on `D₊(Y)`.
   - `affineToChartZSectionEquiv_algebraMap` and `infinityToChartYSectionEquiv_algebraMap`
     verify compatibility with the `Spec k` structure map.
   - Gluing across `{D₊(Y), D₊(Z)}` on `zeroScheme (flexSheafMap f g)` yields the canonical
     `k`-algebra equivalence
     `projectiveFlex_globalSections_algEquiv`:
     `Γ(zeroScheme (flexSheafMap f g), ⊤) ≃ₐ[k] (affineRing W ⧸ ⟨weierstrassFlexSection W⟩) × k`,
     and `projectiveFlex_globalSections_finrank_eq_nine` proves
     `Module.finrank k Γ(zeroScheme (flexSheafMap f g), ⊤) = 9`.

## 2. Exact scope and next step

- **Proved, CI-verified, and merged on `main` (PR #3, `7403b90`):** projective `𝒪_E(-3)` bundle and global section,
  relative effective Cartier divisor over `Spec k` (`3 ≠ 0`, arbitrary `f, g` including
  singular fibers `Δ = 0` and `char k = 2`; `char k = 3` excluded), exact chart kernels
  `⟨h/Z³⟩` and `⟨h/Y³⟩`, infinity membership, exact `z`-chart colength `8`, exact local
  infinity colength `1`, global ring equivalence `Q_Z × k`, and global rank `9`.
- **Next step:** universal projective Hessian–flex family and base change over
  `Spec (ℤ[1/3][f, g])` (plus transitive axiom audit of `alpoge-anon-claude`'s
  `HironakaTheorem.lean` and inspection of `openai/math` `CartierSections/` / `LogKodaira/`
  and SIT `def:common-quotient`).

## 3. Lookup evidence

Checked before writing (per `docs/LookupBeforeWrite.md`):
- Aglib (`4f65be4eafa8964bd1f7a83682e99aa8165bd418`): reused
  `WeierstrassCurve.Projective.{scheme, grading, coordinate, structureMap, affineChart,
  infinityRing, infinityU, infinityV, infinity_relation, infinityDehomogenize,
  infinityAffineChart, monicChartCover, infinity_affine_cover, fromProjectiveChart,
  fromInfinityProjectiveChart, affineColength_eq_normDegree, infinityPoint,
  scheme_isIntegral_of_isDomain, infinityRing_isDomain_of_isDomain,
  toInfinityProjectiveChart_infinityV, fromInfinityProjectiveChart_constant}`,
  `UnitCocycle`, `UnitCocycle.lineBundle`, `UnitCocycle.localIso`,
  `zeroInclusion_kernel_eq_span_chart`, `nonzero_lineBundleMap_mono`, and
  `BirkarProblem6.Rules.isCartierZeroDivisor_of_mono_flat`.
- Mathlib (`v4.34.1`, `d13f23b7`): reused `Algebra.norm_algebraMap`,
  `WeierstrassCurve.Affine.CoordinateRing.basis`, `Proj.awayToSection`,
  `Proj.awayMap_awayToSection`, `Proj.basicOpenIsoAway`, `Proj.awayι_toSpecZero`,
  `Proj.awayι_preimage_basicOpen`, `Scheme.ΓSpecIso_inv_naturality`,
  `IsAffineOpen.isLocalization_basicOpen`, `IsLocalization.Away.lift`,
  `Module.finite_of_finrank_eq_succ`, `TopCat.Sheaf.existsUnique_gluing'`, and
  `IdealSheafData.range_subschemeι`.
- Also inspected `openai/math` commit `25d68c07` (merged 2026-12-20 UTC):
  `The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026`
  (`lean/docs/386.md`, `lean/ComparatorChallenges/TateDivisorsSurface.lean`),
  which addresses the Tate conjecture for divisors on smooth projective surfaces
  over finite fields (image of `Pic → H²_et(X, ℤ_ℓ(1))^{Frob}`), not projective
  Weierstrass Hessian–flex Cartier divisors.

## 4. Verification

Verified exclusively through GitHub Actions (`Lean Action CI`), per `AGENTS.md`:
- §§1–4 checkpoint: commit `7a086fe`, run
  [50920852449](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/50920852449)
  (396 audited declarations, 0 errors, 0 warnings in `WeierstrassFlexProjective.lean`).
- Complete §§1–5 (`Q_Z × k` and `finrank = 9`): commit `7372a8e`, run
  [50927361849](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/50927361849)
  (`OK: Audited 403 declarations (5 axiom-free, 398 using only subsets of ['Classical.choice', 'Quot.sound', 'propext']).`,
  0 errors, 0 warnings in `WeierstrassFlexProjective.lean`).

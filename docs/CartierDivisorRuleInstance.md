# Scheme-Level `PseudoFunctorialDivisorRule` Using Aglib

This document records the `LookupBeforeWrite.md` search, design, and exported API of:

- `BirkarProblem6/Core/FunctorialDivisorRulePoly.lean`
- `BirkarProblem6/Rules/CartierDivisorRuleInstance.lean`

These two files resolve the structural universe and strict-equality obstructions documented in
`BirkarProblem6/Rules/CartierZeroRule.lean` (lines 60–90).

## 1. Search Record (`docs/LookupBeforeWrite.md`)

Searched `.lake/packages/Aglib/Aglib/AlgebraicGeometry/` and `.lake/packages/mathlib/Mathlib/`
on 2026-12-21 before writing any code.

### Reused from Aglib and Mathlib

| Need | Existing API | Location |
|---|---|---|
| Relative effective Cartier divisor predicate & base change | `Scheme.Hom.IsEffectiveCartier`, `Scheme.Hom.IsRelativeEffectiveCartier`, `IsRelativeEffectiveCartier.of_isPullback`, `IsRelativeEffectiveCartier.of_iso` | `Aglib/AlgebraicGeometry/EffectiveCartierDivisor/Relative/Basic.lean` |
| Zero scheme & module-to-unit pullback | `Scheme.Modules.Hom.imageIdealData`, `zeroScheme`, `zeroInclusion`, `pullbackToUnit`, `imageIdealData_pullback` | `Aglib/AlgebraicGeometry/Modules/ZeroLocus.lean`, `Modules/ZeroLocus/Pullback.lean` |
| Canonical zero-scheme isomorphisms | `zeroSchemeIsoOfImageIdealDataEq`, `zeroSchemeIso_of_imageIdealData_eq_inclusion`, `zeroIdealInclusionIso`, `zeroIdealInclusionIso_inclusion`, `imageIdealData_idealInclusion`, `imageIdealData_precomp_iso` | `Aglib/AlgebraicGeometry/Modules/Invertible/ZeroLocus/Uniqueness.lean` |
| Closed subscheme pullback square | `Scheme.IdealSheafData.isPullback_subschemeMap_comap`, `ker_subschemeι` | `Aglib/AlgebraicGeometry/IdealSheaf/Comap.lean` |
| Quasi-coherence of ideal modules & pullbacks | `Scheme.Hom.idealModule_isQuasicoherent`, `Scheme.Modules.quasicoherent_pullback` | `Aglib/AlgebraicGeometry/IdealSheaf/FiniteType.lean`, `Modules/QuasiCoherent/Pullback.lean` |
| Principal regular ideal generator → locally rank one | `Ideal.regularPrincipalIdealBasis`, `tilde_isLocallyRankOne`, `Scheme.Hom.affineIdealIso` | `Aglib/RingTheory/Ideal/RegularPrincipal.lean`, `Modules/Invertible/Affine.lean`, `IdealSheaf/Affine.lean` |
| Projective Weierstrass cubic (checked) | `WeierstrassCurve.Projective.scheme`, `structureMap`, `infinitySection`, `infinitySection_structure` | `Aglib/AlgebraicGeometry/EllipticCurve/Weierstrass/Projective.lean` |
| Flatness over Dedekind domains & monic quotients | `Module.Flat` for `[IsDedekindDomain R] [IsTorsionFree R M]`, `AdjoinRoot.powerBasis'`, `Module.Flat.of_free` | `Mathlib/RingTheory/Flat/TorsionFree.lean`, `Mathlib/RingTheory/AdjoinRoot.lean` |
| Spec-level `Flat` and `IsClosedImmersion` | `HasRingHomProperty.Spec_iff (P := @Flat)`, `IsClosedImmersion.spec_of_surjective` | `Mathlib/AlgebraicGeometry/Morphisms/{Flat,ClosedImmersion}.lean` |

### Not found in Aglib (therefore written here)

1. **Universe-polymorphic / pseudofunctorial `DivisorRule` interface**: not in Aglib or
   `BirkarProblem6/Core/DivisorRule.lean` (the existing `Core.FunctorialDivisorRule` equates the
   hom universe of `Base` with the value universes of `F`, `S'`, and `Div`, and requires literal
   equality `assign T (F.map g.op x) = divPullback g (assign S x)`).
2. **Arbitrary-base `Scheme.{u}`-indexed Cartier zero-locus functorial rule**: Aglib's
   `ProjectiveSpace.relativeDivisorFunctor` (`HilbertScheme/Divisor/Functor.lean`) is restricted
   to a fixed embedded scheme `X ⊆ ℙⁿ_A` with a fixed Hilbert polynomial `θ` over
   `(Over (Spec A))ᵒᵖ`, using strict equality of ideal sheaves on `X ×_{Spec A} T`. It does not
   package arbitrary relative effective Cartier zero-locus data `(X, p, M, φ, IsRelativeEffectiveCartier)`
   over `Base := Scheme.{u}` as a `PseudoFunctorialDivisorRule`.
3. **Public principal-regular-generator Cartier lemma on `Spec A ⟶ Spec R`**: Aglib has
   `private lemma spectralIdeal_rankOne_of_regularGenerator` inside
   `IdealSheaf/Cartier/FlatComap.lean` (lines 38–48), which is not exported; we write the public
   `isLocallyRankOne_idealModule_principalQuotient`, `isRelativeEffectiveCartier_principalQuotient`,
   and `isCartierZeroDivisor_of_regular_flat` reusing the exact same Aglib primitives.
4. **Weierstrass cubic / discriminant `IsRelativeEffectiveCartier` instances**: searched
   `Aglib/AlgebraicGeometry/EllipticCurve/` for `IsEffectiveCartier`, `IsRelativeEffectiveCartier`,
   `Cartier`, `zeroInclusion`, `zeroScheme`; only conditional hypotheses appear in
   `PointedGroup.lean` (lines 46–52). We construct both the monic Weierstrass cubic branch divisor
   `Z(x³ + f x + g) ↪ 𝔸¹_{S_W} ⟶ S_W` and the universal discriminant divisor
   `Z(4 f³ + 27 g²) ↪ Spec (ℤ[f, g]) ⟶ Spec ℤ` directly and prove `IsRelativeEffectiveCartier`.

## 2. Exported API — `BirkarProblem6/Core/FunctorialDivisorRulePoly.lean`

- `FunctorialDivisorRulePoly.{u, v, w, d}` — separates `Base : Type u`, `[Category.{v} Base]`,
  `F S' : Baseᵒᵖ ⥤ Type w`, `Div : Base → Type d`.
- `FunctorialDivisorRulePoly.toNatTrans` — induced `F ⟶ S'`.
- `FunctorialDivisorRulePoly.ofDivisorRule`, `toDivisorRule`,
  `functorialDivisorRuleEquivPoly`, `ofDivisorRule_toNatTrans` — exact embedding and equivalence
  with `Core.FunctorialDivisorRule` when `w = d = v`.
- `FunctorialDivisorRulePoly.whiskerLeft`, `whiskerLeft_toNatTrans` — restriction along
  `ι : Base' ⥤ Base`.
- `PseudoFunctorialDivisorRule.{u, v, w, d, e}` — replaces strict equality with data-level
  canonical isomorphisms `DivIso : ∀ {S}, Div S → Div S → Type e`, with `divPullbackId`,
  `divPullbackComp`, `divPullbackMapIso`, `smmObj_of_iso`, and `toSMM_congr`.
- `PseudoFunctorialDivisorRule.toSMM_irrel`, `divSetoid`, `DivQuot`, `divPullbackQuot`,
  `divFunctor`, `toStrictQuotient`, `toStrictQuotient_toNatTrans`, `toNatTrans`,
  `ofStrict`, `ofStrict_toNatTrans`, `ofDivisorRule`, `whiskerLeft`, `whiskerLeft_toNatTrans`.
- `moduli_morphism_exists_unique_poly`, `pseudo_moduli_morphism_exists_unique` — using
  `Core.CoarseModuliSpace` when `w = v` and `Div : Base → Type d` for any `d`.
- `CoarseModuliSpaceULift`, `moduli_morphism_exists_unique_ulift`,
  `pseudo_moduli_morphism_exists_unique_ulift` — using `yoneda.obj space ⋙ uliftFunctor.{w, v}`
  for `F, S' : Baseᵒᵖ ⥤ Type (max v w)`.

## 3. Exported API — `BirkarProblem6/Rules/CartierDivisorRuleInstance.lean`

The module imports `BirkarProblem6.Rules.CartierZeroRule` for the shared zero-locus predicate
and imports the additional Aglib APIs it uses directly.

- `IsCartierZeroDivisor` — reused from `Rules.CartierZeroRule`; the duplicate local `abbrev`
  was removed after the combined root import exposed the name collision in cloud CI.
- `imageIdealData_pullbackToUnit_eq_comap`, `zeroSchemePullbackIso`,
  `zeroSchemePullbackIso_inclusion`, `isPullback_zeroSchemePullback` — canonical isomorphism
  `zeroScheme (pullbackToUnit b φ) ≅ ((imageIdealData φ).comap b).subscheme` via
  `zeroSchemeIsoOfImageIdealDataEq ≪≫ zeroIdealInclusionIso`, and cartesian square over `b`.
- `isCartierZeroDivisor_pullbackToUnit'`, `isCartierZeroDivisor_precomp_iso'`.
- `isLocallyRankOne_idealModule_principalQuotient`,
  `isRelativeEffectiveCartier_principalQuotient`,
  `isCartierZeroDivisor_of_regular_flat`.
- `CartierZeroDivisorObj (S : Scheme.{u}) : Type (u + 1)` and
  `CartierZeroDivisorObj.ofIsRelativeEffectiveCartier`.
- `CartierZeroDivisorIso` (`Type u`) with `refl`, `symm`, `trans`.
- `CartierZeroDivisorObj.precompIso`, `precompIsoEquiv`, `pullback`, `pullbackTopMap`,
  `isPullback_pullback`, `pullbackIdIso`, `pullbackCompIso`, `pullbackMapIso`.
- `coarseModuliSpaceYoneda`, `cartierZeroRuleOfUniversal`,
  `cartierZeroRuleOfUniversal_toNatTrans`, `cartierZeroRuleOfUniversal_moduli_morphism`.
- `ZUniv`, `weierstrassCoeffRing`, `weierstrassParamScheme`, `discriminantParamScheme`,
  `weierstrassDiscriminantUniv`, `weierstrassDiscriminantRingHom`, `weierstrassDiscriminantHom`,
  `weierstrassCubicPoly`, `weierstrassCubicPoly_monic`, `weierstrassCubicPoly_isSMulRegular`,
  `weierstrassDiscriminantUniv_short_Δ`, `monicPolyCartierDivisorObj`,
  `weierstrassCubicPoly_quotient_flat`, `weierstrassCubicDivisorObj`.
  (Private helper: `isFlat_monicQuotient` proves flatness of `R[x] ⧸ ⟨f⟩` over `R` for any monic
  polynomial `f` via `AdjoinRoot.powerBasis'` and `RingHom.flat_algebraMap_iff`.)
- `weierstrassCubicRule` — genuine `Scheme.{u}`-indexed `PseudoFunctorialDivisorRule` with
  distinct `F = yoneda.obj weierstrassParamScheme` and `S' = yoneda.obj discriminantParamScheme`,
  assigning the branch divisor `Z(x³ + f x + g) ↪ 𝔸¹_S ⟶ S` (via
  `weierstrassCubicDivisorObj.pullback x`), with `smmObj x D := Nonempty (CartierZeroDivisorIso D (weierstrassCubicDivisorObj.pullback x))`,
  `toSMM x _ _ := x ≫ weierstrassDiscriminantHom`, `weierstrassCubicRule_toNatTrans`
  (`= yoneda.map weierstrassDiscriminantHom`), and `weierstrassCubicRule_moduli_morphism`.
- `weierstrassDiscriminantUniv_quotient_flat` (via private helper `isFlat_int_quotient_Δ₀` over
  `ℤ` transported along ring equivalences with `RingHom.Flat.comp` and
  `RingHom.Flat.of_bijective`), `weierstrassDiscriminantUniv_isSMulRegular`
  (`X 0 ≠ 0`, `X 1 ≠ 0`, `Δ ≠ 0`, `IsSMulRegular`),
  `weierstrassDiscriminantDivisorObj` (`Z(4 f³ + 27 g²) ↪ Spec (ℤ[f, g]) ⟶ Spec ℤ`),
  and `weierstrassDiscriminantFiberObj` (base change to any field `k` of arbitrary characteristic,
  including characteristics `2` and `3`).

Note on `weierstrassDiscriminantUniv` in small characteristics:
- `weierstrassDiscriminantUniv_short_Δ` relates `4 f³ + 27 g²` to Mathlib's short Weierstrass
  `WeierstrassCurve.Δ` by `-16 * (4 f³ + 27 g²)`.
- Over every prime `p`, `4 f³ + 27 g²` remains nonzero mod `p` (at `(0, 1)` for `p = 2` and
  `(1, 0)` for `p ≠ 2`), so `ℤ[f, g] / (4 f³ + 27 g²)` is `ℤ`-torsion-free and hence flat over
  `Spec ℤ`, and its fiber `weierstrassDiscriminantFiberObj k` over any field `k` is a genuine
  relative effective Cartier divisor (in char `2` it defines `Z(g²)`, which is Cartier though
  non-reduced and not the general char-`2` Weierstrass discriminant, since `-16 = 0`).

## 4. Scope: Realized vs. Open Parts of Birkar §3.1 / Problem (6)

### Realized here
- **Universe-polymorphic & pseudofunctorial rule interface** (`FunctorialDivisorRulePoly`,
  `PseudoFunctorialDivisorRule`, `DivQuot`, `divFunctor`, `toStrictQuotient`, `toNatTrans`,
  `moduli_morphism_exists_unique_poly`, `pseudo_moduli_morphism_exists_unique`,
  `CoarseModuliSpaceULift`, `moduli_morphism_exists_unique_ulift`,
  `pseudo_moduli_morphism_exists_unique_ulift`), resolving the universe and strict-equality
  obstructions noted in `BirkarProblem6/Rules/CartierZeroRule.lean`.
- **Scheme-level relative effective Cartier divisor objects and pullback coherence** over
  `Base := Scheme.{u}` (`CartierZeroDivisorObj`, `CartierZeroDivisorIso`, `pullback`,
  `isPullback_pullback`, `pullbackIdIso`, `pullbackCompIso`, `pullbackMapIso`), including
  base change of `IsRelativeEffectiveCartier` along arbitrary cartesian squares.
- **Public affine principal-regular-flat Cartier criterion**
  (`isLocallyRankOne_idealModule_principalQuotient`, `isRelativeEffectiveCartier_principalQuotient`,
  `isCartierZeroDivisor_of_regular_flat`, `monicPolyCartierDivisorObj`).
- **Concrete universal and base-changed Weierstrass instances**: the monic cubic branch divisor
  `Z(x³ + f x + g) ↪ 𝔸¹_{S_W} ⟶ S_W`, the universal discriminant divisor
  `Z(4 f³ + 27 g²) ↪ Spec (ℤ[f, g]) ⟶ Spec ℤ` (flat over `Spec ℤ` with field fibers in every
  characteristic), and `weierstrassCubicRule` on `Base := Scheme.{u}` with distinct functors
  `F = yoneda.obj weierstrassParamScheme` and `S' = yoneda.obj discriminantParamScheme`.

### Open / Not formalized here
- **Coarse moduli spaces** beyond representable functors `yoneda.obj S₀` (no GIT/Keel–Mori/KSBA
  construction of non-representable coarse moduli spaces `M_F` or `M_{Ξ'}`).
- **slc/klt singularity bounds, log-canonical thresholds, and stable minimal model predicates**:
  `smmObj` in `cartierZeroRuleOfUniversal` and `weierstrassCubicRule` encodes membership by
  isomorphism to the assigned pulled-back Cartier divisor, not by Birkar's slc/klt or ampleness
  conditions.
- **Non-Weierstrass families** and higher-dimensional / projective polarized families (e.g.,
  Calabi–Yau threefolds or arbitrary `S_Ξ` families).
- **Discriminant extraction** directly from an abstract `CartierZeroDivisorObj`: in
  `weierstrassCubicRule`, `toSMM` sends `(x, D, _)` to `x ≫ weierstrassDiscriminantHom` rather
  than computing the discriminant functorially from an arbitrary degree-3 Cartier divisor `D`.
- **Coherence laws (pentagon / triangle) for `CartierZeroDivisorObj`**: `PseudoFunctorialDivisorRule`
  supplies the 1-cell isomorphisms `divPullbackId`, `divPullbackComp`, `divPullbackMapIso`
  needed to descend to `DivQuot` and induce `toNatTrans`, without proving full 2-categorical
  coherence axioms.

## 5. Verification Status

Verified on 2026-12-21 without running `lake build` or modifying `.lake/build`:
- `BirkarProblem6/Core/FunctorialDivisorRulePoly.lean` (**513 lines**):
  `lake env lean BirkarProblem6/Core/FunctorialDivisorRulePoly.lean` — exit code **0**, **0** warnings.
  Compiled to scratch `.olean` with exit code **0**, **0** warnings.
- `BirkarProblem6/Rules/CartierDivisorRuleInstance.lean` (**1003 lines**):
  verified against the scratch `FunctorialDivisorRulePoly.olean` (with read-only symlinks to the
  existing `DivisorRule.olean` and `NumericalData.olean` in `.lake/build`) — exit code **0**,
  **0** warnings; compiled to scratch `.olean` with exit code **0**, **0** warnings.
- Forbidden token scan (`sorry`, `admit`, `axiom`, `implemented_by`, `extern`, `unsafe`,
  `partial`, `opaque`, `native_decide`, `trustCompiler`): **none found** in either file.
- `#print axioms` check on all **23** exported theorems/defs in
  `BirkarProblem6.Core.FunctorialDivisorRulePoly` and all **42** exported theorems/defs in
  `BirkarProblem6.Rules.CartierDivisorRuleInstance`: every declaration depends strictly on a
  subset of `{propext, Classical.choice, Quot.sound}`.
  (Specifically, **9** declarations in `FunctorialDivisorRulePoly` use only `{propext, Quot.sound}`:
  `ofDivisorRule`, `toDivisorRule`, `functorialDivisorRuleEquivPoly`,
  `PseudoFunctorialDivisorRule.toSMM_irrel`, `divSetoid`, `divPullbackQuot`, `divFunctor`,
  `ofStrict`, and `PseudoFunctorialDivisorRule.ofDivisorRule`; the remaining **14** in
  `FunctorialDivisorRulePoly` and all **42** in `CartierDivisorRuleInstance` use
  `{propext, Classical.choice, Quot.sound}`.)


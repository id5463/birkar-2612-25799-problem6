# Universal projective Hessian–flex Cartier divisor (`WeierstrassFlexUniversal.lean`)

## Overview

This module promotes `WeierstrassFlexProjective.lean` from a field base `k` (`3 ≠ 0`)
to the **universal parameter base**

`R₀ := flexUniversalBaseRing := MvPolynomial (Fin 2) (Localization.Away (3 : ℤ))`

with universal parameters `flexUniversalF = X 0` and `flexUniversalG = X 1`.

It proves `Scheme.Hom.IsRelativeEffectiveCartier` (Aglib's relative effective Cartier
divisor predicate) for the zero scheme of the projective Hessian line-bundle map
`flexSheafMap flexUniversalF flexUniversalG : 𝒪_E(-3) ⟶ 𝒪_E` on
`WeierstrassCurve.Projective.scheme flexUniversalCurve`, over the structure morphism to
`Spec (CommRingCat.of R₀)`. **No discriminant nonvanishing hypothesis and no
`WeierstrassCurve.IsElliptic` hypothesis are assumed**, so fibers with `Δ = 0`
(including nodal and cuspidal singular Weierstrass cubics, and characteristic `2` or
characteristic `3` on non-unital points — note `3` is invertible on the universal base,
so `3` is nonzero on every field-valued geometric fiber, while `Δ = 0` fibers of every
reduced/discriminant type occur) are all covered by the same universal statement.

## Base ring equivalence and specialization

- `flexUniversalBaseRing = MvPolynomial (Fin 2) (Localization.Away (3 : ℤ))` is literally
  the polynomial ring in two variables over `ℤ[1/3]`, and is canonically isomorphic to
  localizing `ℤ[f, g]` away from `3` (polynomial extension commutes with localization).
- `flexUniversalBaseRing_three_isUnit : IsUnit (3 : flexUniversalBaseRing)`.
- `flexSpecializeHom f g h3 : flexUniversalBaseRing →+* S` for any commutative ring `S`
  and `h3 : IsUnit (3 : S)` satisfies `flexSpecializeHom_f` (`f₀ ↦ f`) and
  `flexSpecializeHom_g` (`g₀ ↦ g`), and `flexUniversalCurve_map_specialize` shows the
  universal curve specializes to `shortWeierstrassCurve f g`.

## Main declarations

1. `flexUniversalCurve_isRelativeEffectiveCartier`:
   ```lean
   IsRelativeEffectiveCartier
     (zeroInclusion (flexSheafMap flexUniversalF flexUniversalG))
     (structureMap flexUniversalCurve)
   ```
   over `flexUniversalBaseScheme = Spec (CommRingCat.of flexUniversalBaseRing)`.
2. `flexUniversalCurve_isCartierZeroDivisor`: the same statement in
   `BirkarProblem6.Rules.IsCartierZeroDivisor` form.
3. `flexUniversalProjectiveFlexDivisorObj : CartierZeroDivisorObj flexUniversalBaseScheme`
   and `flexUniversalProjectiveFlexDivisorObj_X` (ambient scheme is `scheme flexUniversalCurve`).
4. `flexUniversalCartierRule`: `cartierZeroRuleOfUniversal` applied to the universal
   divisor object, giving a `PseudoFunctorialDivisorRule` over `Spec R₀`.
5. Fiberwise nonvanishing bridge lemmas:
   - `universalFlex_map_over_base_ne_zero`: nonvanishing of the module-sheaf pullback of
     `flexSheafMap` over an explicit `Spec.map` base point `s = Spec.map (ofHom φ_s)`;
   - `universalFlex_fiber_pullback_map_ne_zero`: nonvanishing on every geometric fiber
     `t : Spec K ⟶ Spec R₀` (`K` any field, hence `(3 : K) ≠ 0` from `IsUnit (3 : R₀)`).
6. Geometric and structure lemmas (universe-generic):
   - `structureMap_geometricallyIntegral_of_commRing`: for any commutative ring `R` and
     `W : WeierstrassCurve R`, `GeometricallyIntegral (structureMap W)` (extends Aglib's
     field-base argument via `coefficientBaseChangeIso` and `scheme_isIntegral_of_isDomain`).
   - `pullback_map_ne_zero_of_app_ne_zero`: nonvanishing of a module-to-unit map on one
     section over an open implies nonvanishing of its module-sheaf pullback.

## Singular `Δ = 0` witnesses

Over `ℚ` (where `3` is a unit):
- **Nodal fiber** `(f, g) = (-3, 2)` (`y² = x³ - 3x + 2`, node at `x = 1`):
  - `nodalFlexCurve_Δ : nodalFlexCurve.Δ = 0`;
  - `nodalFlexCurve_flexSection_ne_zero : weierstrassFlexSection nodalFlexCurve ≠ 0`;
  - `nodalFlexCurve_Ψ₃_natDegree : nodalFlexCurve.Ψ₃.natDegree = 4`;
  - `nodalGeometricPoint : Spec ℚ ⟶ Spec R₀` with `nodalGeometricPoint_fiber_Δ` showing the
    universal family fiber over this geometric base point has `Δ = 0`.
- **Cuspidal fiber** `(f, g) = (0, 0)` (`y² = x³`):
  - `cuspFlexCurve_Δ`, `cuspGeometricPoint`, `cuspGeometricPoint_fiber_Δ`.

## Method and external dependencies (all imported, no source transplant)

- Aglib `WeierstrassCurve.Projective.structureMap_flat` (any `CommRing` base) and
  `structureMap_proper` (`IsProper`, hence `LocallyOfFiniteType`), combined with
  `IsNoetherianRing R₀` to get `LocallyOfFinitePresentation (structureMap flexUniversalCurve)`.
- Geometric integrality over the non-field base `Spec R₀` via
  `structureMap_geometricallyIntegral_of_commRing`.
- Fiberwise nonvanishing (`hφ` of Kleiman's criterion in Aglib's
  `isRelativeEffectiveCartier_zeroInclusion_of_geometricallyIntegral`):
  on each field fiber over `t : Spec K ⟶ Spec R₀`, `(3 : K) ≠ 0` follows from
  `flexUniversalBaseRing_three_isUnit`. Using `coefficientBaseChangeIso` and functoriality
  of module-sheaf pullback along natural isomorphisms, nonvanishing on the categorical
  fiber product reduces to nonvanishing of `coefficientSchemeMap` applied to
  `flexSectionZ` (`coefficientSchemeMap_app_flexSectionZ_ne_zero`), which is verified by
  `Proj.awayToSection_comp_appLE` and dehomogenizing `flexHomSection` to
  `weierstrassFlexSection` (nonzero over any field with `3 ≠ 0`).

All Lean compilation and `#print axioms` checks run on GitHub Actions CI.

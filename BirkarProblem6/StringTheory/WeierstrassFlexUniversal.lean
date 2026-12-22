/-
SPDX-License-Identifier: LicenseRef-MITNC-1.0
Copyright (c) 2026 id5463
Released under the MIT + NO CLAUDE License (`MITNC-1.0`); see `LICENSE` for the full license text.
-/
import BirkarProblem6.StringTheory.WeierstrassFlexProjective
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.BaseChange
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.Integrality
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Aglib.AlgebraicGeometry.EffectiveCartierDivisor.Relative.ZeroScheme
import Aglib.AlgebraicGeometry.Modules.Pullback.Unit
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Universal singular-inclusive projective Hessian–flex Cartier divisor

This module constructs the universal projective Hessian–flex / 3-division
relative effective Cartier divisor on Aglib's projective short Weierstrass cubic
over the base ring `R₀ = (ℤ[1/3])[f, g]`, allowing arbitrary `Δ = 0` singular
fibers (no smoothness or `IsElliptic` hypothesis is assumed anywhere).

## Base ring and equivalence conventions

We define `flexUniversalBaseRing` as `MvPolynomial (Fin 2) (Localization.Away (3 : ℤ))`
with parameter variables `flexUniversalF = X 0` and `flexUniversalG = X 1`.
This is precisely the polynomial ring in two variables over `ℤ[1/3]`: `3` is
invertible in `Localization.Away (3 : ℤ)` and hence in `flexUniversalBaseRing`.
Equivalently, `flexUniversalBaseRing` is the localization of `ℤ[f, g]` away from
`3`: polynomial extension commutes with localization, so inverting the image of
`3` in `ℤ[f, g]` gives `MvPolynomial (Fin 2) (Localization.Away (3 : ℤ))` up to
canonical ring isomorphism. Along any ring homomorphism
`φ : flexUniversalBaseRing →+* S` to a commutative ring `S`, `f` and `g` specialize
to `φ flexUniversalF` and `φ flexUniversalG`; conversely `flexSpecializeHom`
constructs `φ` from any `f g : S` with `IsUnit (3 : S)`.

## Main results

- `flexUniversalCurve_isRelativeEffectiveCartier`:
  `Scheme.Hom.IsRelativeEffectiveCartier (zeroInclusion (flexSheafMap flexUniversalF flexUniversalG))`
  `(structureMap flexUniversalCurve)` over `Spec flexUniversalBaseRing`, proved
  via Aglib's Kleiman fibrewise criterion
  `isRelativeEffectiveCartier_zeroInclusion_of_geometricallyIntegral`.
- `flexUniversalProjectiveFlexDivisorObj`:
  the packaged `CartierZeroDivisorObj` over `Spec flexUniversalBaseRing`, and
  `flexUniversalCartierRule`, the induced universal `PseudoFunctorialDivisorRule`.
- Singular `Δ = 0` specialization witnesses over `ℚ`: the nodal curve
  `y² = x³ - 3x + 2` (`f = -3, g = 2`) and the cuspidal curve `y² = x³` (`f = g = 0`).
  Both are geometric points of the universal base over fields, have `Δ = 0`,
  and their flex section `Ψ₃` is nonzero (with `natDegree = 4` in the nodal case).

## Method

For any commutative ring `R`, `structureMap` of a Weierstrass curve is flat
(Aglib `structureMap_flat`), proper (Aglib `structureMap_proper`), and locally of
finite presentation over a Noetherian base, and geometrically integral
(`structureMap_geometricallyIntegral_of_commRing`, extending Aglib's field-base
argument via `coefficientBaseChangeIso` and `scheme_isIntegral_of_isDomain`).
On each geometric fiber over a field `K`, `(3 : K) ≠ 0` because `3` is a unit in
`R₀`, so the pulled back Hessian line-bundle map is nonzero: we detect
nonvanishing on one chart section (`flexSectionZ`) via `Proj.awayToSection_comp_appLE`
and the computation that dehomogenization of the coefficient map of `flexHomSection`
is the affine flex section `weierstrassFlexSection`, which is nonzero over any field
with `3 ≠ 0` by `weierstrassFlexSection_ne_zero`.


## Lookup evidence and upstream revisions

Searched before writing (per `docs/LookupBeforeWrite.md`), against the pinned toolchain
Mathlib `v4.34.1` (`d13f23b723b8a846827a245b89c10fc7d3f11612`) and Aglib commit
`4f65be4eafa8964bd1f7a83682e99aa8165bd418` (`lakefile.toml`, `lake-manifest.json`):

- This repository `main`: `WeierstrassFlex.lean` (affine `z`-chart Cartier divisor over a
  field `k`), `WeierstrassFlexProjective.lean` (projective Hessian divisor over a field `k`,
  with `flexSheafMap` and `flexTwistingBundle` already defined for any `CommRing`),
  `CartierZeroRule.lean` and `CartierDivisorRuleInstance.lean`
  (`IsCartierZeroDivisor`, `CartierZeroDivisorObj`, `cartierZeroRuleOfUniversal`).
- Aglib (`4f65be4`): `Weierstrass/{BaseChange,Projective,InfinityChart,Integrality,Geometry}` and
  `EffectiveCartierDivisor/Relative/{Basic,BaseChange,ZeroScheme}` — supplies generic
  structure-map flatness, base change, and Kleiman's fibrewise Cartier criterion, but no
  Weierstrass Hessian `3XY²+3fX²Z+9gXZ²-f²Z³` relative divisor over `Spec (ℤ[1/3][f,g])`.
- External audit (`docs/ExternalLean4LookupReport2026.md` §5): TauCeti `ThreeTorsion`/`E[3]`
  and `DivisionPolynomial/Universal.lean` require smooth elliptic curves (`IsElliptic`)
  and do not construct the Hessian cubic `3XY²+3fX²Z+9gXZ²-f²Z³` divisor on `Spec R₀`.
  The external lookup audit found no existing relative Cartier divisor for this Hessian
  cubic over `Spec (ℤ[1/3][f, g])` in Aglib, TauCeti, `openai/math`, or Mathlib.
- Generic helper lemmas in this file (`pullback_map_ne_zero_of_app_ne_zero`,
  `structureMap_geometricallyIntegral_of_commRing`) are minimal bridges between the
  imported Aglib criteria and `flexSheafMap`; no imported declaration is duplicated.

This file is original to `BirkarProblem6` under the repository license `MITNC-1.0` (`LicenseRef-MITNC-1.0`).
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BirkarProblem6.StringTheory

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Modules.Hom
open AlgebraicGeometry.Scheme.Modules.Invertible
open _root_.WeierstrassCurve
open _root_.WeierstrassCurve.Projective
open BirkarProblem6.Rules
open scoped Polynomial

universe u

/-! ## 1. The universal coefficient ring and curve -/

/-- The universal base ring `(ℤ[1/3])[f, g]`, realized as `MvPolynomial (Fin 2)` over
`Localization.Away (3 : ℤ)` (the localization of `ℤ` away from `3`). -/
abbrev flexUniversalBaseRing : Type := MvPolynomial (Fin 2) (Localization.Away (3 : ℤ))

/-- The universal `f` parameter, `X 0`. -/
def flexUniversalF : flexUniversalBaseRing := MvPolynomial.X 0

/-- The universal `g` parameter, `X 1`. -/
def flexUniversalG : flexUniversalBaseRing := MvPolynomial.X 1

/-- The universal short Weierstrass curve `y² = x³ + f x + g` over `ℤ[1/3][f, g]`.
Its fibers over points of the base include arbitrary `Δ = 0` singular cubics. -/
def flexUniversalCurve : WeierstrassCurve flexUniversalBaseRing :=
  shortWeierstrassCurve flexUniversalF flexUniversalG

/-- The universal parameter scheme `Spec (ℤ[1/3][f, g])`. -/
abbrev flexUniversalBaseScheme : Scheme.{0} := Spec (CommRingCat.of flexUniversalBaseRing)

/-- The universal base ring is Noetherian. -/
instance flexUniversalBaseRing_isNoetherianRing : IsNoetherianRing flexUniversalBaseRing :=
  inferInstance

/-- The universal base scheme is locally Noetherian. -/
instance flexUniversalBaseScheme_isLocallyNoetherian :
    IsLocallyNoetherian flexUniversalBaseScheme := by
  have : IsNoetherianRing (CommRingCat.of flexUniversalBaseRing) :=
    flexUniversalBaseRing_isNoetherianRing
  infer_instance

/-- `3` is a unit in `flexUniversalBaseRing`. -/
theorem flexUniversalBaseRing_three_isUnit : IsUnit (3 : flexUniversalBaseRing) := by
  have h1 : IsUnit (algebraMap ℤ (Localization.Away (3 : ℤ)) (3 : ℤ)) :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (3 : ℤ)) (3 : ℤ)
  have h2 : IsUnit (3 : Localization.Away (3 : ℤ)) := by
    simpa only [map_ofNat] using h1
  have h3 := h2.map (MvPolynomial.C : Localization.Away (3 : ℤ) →+* flexUniversalBaseRing)
  simpa only [map_ofNat] using h3

/-- Specialization ring homomorphism `ℤ[1/3][f, g] →+* S` sending `(f₀, g₀)` to any
pair `(f, g)` in a commutative ring `S` where `3` is a unit. -/
def flexSpecializeHom {S : Type} [CommRing S] (f g : S) (h3 : IsUnit (3 : S)) :
    flexUniversalBaseRing →+* S :=
  let ι : Localization.Away (3 : ℤ) →+* S :=
    IsLocalization.Away.lift (S := Localization.Away (3 : ℤ)) (3 : ℤ)
      (g := Int.castRingHom S) (by simpa using h3)
  MvPolynomial.eval₂Hom ι ![f, g]

/-- `flexSpecializeHom` sends the universal `f` to `f`. -/
theorem flexSpecializeHom_f {S : Type} [CommRing S] (f g : S) (h3 : IsUnit (3 : S)) :
    flexSpecializeHom f g h3 flexUniversalF = f := by
  simp [flexSpecializeHom, flexUniversalF]

/-- `flexSpecializeHom` sends the universal `g` to `g`. -/
theorem flexSpecializeHom_g {S : Type} [CommRing S] (f g : S) (h3 : IsUnit (3 : S)) :
    flexSpecializeHom f g h3 flexUniversalG = g := by
  simp [flexSpecializeHom, flexUniversalG]

/-- Specialization of the universal short Weierstrass curve gives the short Weierstrass
curve with the specified parameters. -/
theorem flexUniversalCurve_map_specialize {S : Type} [CommRing S] (f g : S) (h3 : IsUnit (3 : S)) :
    flexUniversalCurve.map (flexSpecializeHom f g h3) = shortWeierstrassCurve f g := by
  unfold flexUniversalCurve
  rw [map_shortWeierstrassCurve, flexSpecializeHom_f, flexSpecializeHom_g]

/-- Discriminant formula for a short Weierstrass curve: `Δ = -16(4f³ + 27g²)`. -/
theorem shortWeierstrassCurve_Δ {R : Type u} [CommRing R] (f g : R) :
    (shortWeierstrassCurve f g).Δ = -16 * (4 * f ^ 3 + 27 * g ^ 2) := by
  simp only [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-! ## 2. Structure-map geometry over an arbitrary commutative base ring -/

/-- Over an arbitrary commutative ring `R`, the literal Weierstrass projective cubic
structure map is geometrically integral: geometric fibers over field-valued points
are Weierstrass curves over fields (possibly `Δ = 0`), hence integral schemes by
Aglib's unconditional `scheme_isIntegral_of_isDomain`. The proof follows Aglib's
`structureMap_geometricallyIntegral` argument via `coefficientBaseChangeIso`. -/
theorem structureMap_geometricallyIntegral_of_commRing {R : Type u} [CommRing R]
    (W : WeierstrassCurve R) : GeometricallyIntegral (structureMap W) := by
  constructor
  intro K _ s Z fst snd hp
  let f : R →+* K := (Spec.preimage s).hom
  let : Algebra R K := f.toAlgebra
  have hs : Spec.map (CommRingCat.ofHom (algebraMap R K)) = s := by
    exact Spec.map_preimage s
  rw [← hs] at hp
  let : IsIntegral (scheme (W.baseChange K)) := scheme_isIntegral_of_isDomain _
  exact IsIntegral.of_isIso ((coefficientBaseChangeIso (S := K) W) ≪≫ hp.isoPullback.symm).hom

/-- The universal projective cubic is geometrically integral over `Spec R₀`. -/
theorem flexUniversalCurve_geometricallyIntegral :
    GeometricallyIntegral (structureMap flexUniversalCurve) :=
  structureMap_geometricallyIntegral_of_commRing flexUniversalCurve

/-! ## 3. Section-level and functorial nonvanishing of pulled-back module maps -/

/-- Nonvanishing of a module-to-unit map on one section over an open implies nonvanishing
of its module-sheaf pullback along `b`. Tested through `pullbackUnitIso` and the
pullback-pushforward adjunction unit. -/
theorem pullback_map_ne_zero_of_app_ne_zero {X Y : Scheme.{u}} (b : Y ⟶ X)
    {M : X.Modules}
    (φ : M ⟶ (show X.Modules from SheafOfModules.unit X.ringCatSheaf))
    (U : X.Opens) (m : Γ(M, U)) (h : Scheme.Hom.app b U (Scheme.Modules.Hom.app φ U m) ≠ 0) :
    (Scheme.Modules.pullback b).map φ ≠ 0 := by
  intro hψ
  apply h
  let A := Scheme.Modules.pullbackPushforwardAdjunction b
  let s : Γ((Scheme.Modules.pullback b).obj M, b ⁻¹ᵁ U) :=
    (Scheme.Modules.Hom.app (A.unit.app M) U) m
  have hnat := A.unit.naturality φ
  have h1 : (Scheme.Modules.Hom.app ((Scheme.Modules.pullback b).map φ) (b ⁻¹ᵁ U)) s =
      (Scheme.Modules.Hom.app (A.unit.app (SheafOfModules.unit X.ringCatSheaf)) U)
        ((Scheme.Modules.Hom.app φ U) m) := by
    exact (congrArg (fun k => (Scheme.Modules.Hom.app k U) m) hnat).symm
  have h2 := congrArg
    (fun k => (Scheme.Modules.Hom.app k U) ((Scheme.Modules.Hom.app φ U) m))
    (Scheme.Modules.pullbackUnitIso_homEquiv b)
  have h2' : (Scheme.Modules.Hom.app (Scheme.Modules.pullbackUnitIso b).hom (b ⁻¹ᵁ U))
      ((Scheme.Modules.Hom.app (A.unit.app (SheafOfModules.unit X.ringCatSheaf)) U)
        ((Scheme.Modules.Hom.app φ U) m)) = Scheme.Hom.app b U ((Scheme.Modules.Hom.app φ U) m) := by
    exact h2
  have h3 : (Scheme.Modules.Hom.app (Scheme.Modules.pullbackUnitIso b).hom (b ⁻¹ᵁ U))
      ((Scheme.Modules.Hom.app ((Scheme.Modules.pullback b).map φ) (b ⁻¹ᵁ U)) s) =
      Scheme.Hom.app b U ((Scheme.Modules.Hom.app φ U) m) :=
    (congrArg (fun v => (Scheme.Modules.Hom.app (Scheme.Modules.pullbackUnitIso b).hom (b ⁻¹ᵁ U)) v) h1).trans h2'
  have hs_zero : (Scheme.Modules.Hom.app ((Scheme.Modules.pullback b).map φ) (b ⁻¹ᵁ U)) s = 0 := by
    simp [hψ]
  rw [hs_zero, map_zero] at h3
  exact h3.symm

/-- Equality with zero of a functor-mapped morphism transfers across natural isomorphisms. -/
private lemma functor_iso_map_eq_zero {X Y : Scheme.{u}}
    {F G : X.Modules ⥤ Y.Modules} (α : F ≅ G) {M N : X.Modules} {φ : M ⟶ N}
    (hF : F.map φ = 0) : G.map φ = 0 := by
  have hn := α.hom.naturality φ
  rw [hF, Limits.zero_comp] at hn
  apply (cancel_epi (α.hom.app M)).mp
  rw [Limits.comp_zero]
  exact hn.symm

/-- Nonvanishing of a functor-mapped morphism transfers across natural isomorphisms. -/
private lemma map_ne_zero_of_functor_iso {X Y : Scheme.{u}}
    {F G : X.Modules ⥤ Y.Modules} (α : F ≅ G) {M N : X.Modules} {φ : M ⟶ N}
    (h : F.map φ ≠ 0) : G.map φ ≠ 0 :=
  fun hG => h (functor_iso_map_eq_zero α.symm hG)

/-- Module-sheaf pullback along the inverse of a scheme isomorphism reflects nonzero maps. -/
private lemma pullback_map_ne_zero_along_iso {A B : Scheme.{u}} (e : A ≅ B)
    {M N : A.Modules} {ψ : M ⟶ N} (hψ : ψ ≠ 0) :
    (Scheme.Modules.pullback e.inv).map ψ ≠ 0 := by
  intro h0
  apply hψ
  let Θ : (Scheme.Modules.pullback e.inv ⋙ Scheme.Modules.pullback e.hom) ≅ 𝟭 A.Modules :=
    Scheme.Modules.pullbackComp e.hom e.inv ≪≫
      (Scheme.Modules.pullbackCongr (Iso.hom_inv_id e) ≪≫ Scheme.Modules.pullbackId A)
  have hF : (Scheme.Modules.pullback e.inv ⋙ Scheme.Modules.pullback e.hom).map ψ = 0 := by
    change (Scheme.Modules.pullback e.hom).map ((Scheme.Modules.pullback e.inv).map ψ) = 0
    rw [h0]
    simp
  exact functor_iso_map_eq_zero Θ hF

/-- Nonvanishing of module-sheaf pullback transfers along a triangle with scheme-iso map. -/
private lemma pullback_map_ne_zero_of_iso_factor {X Y A : Scheme.{u}} (e : A ≅ Y)
    (b : Y ⟶ X) (b' : A ⟶ X) (h : e.hom ≫ b = b') {M : X.Modules}
    (φ : M ⟶ (show X.Modules from SheafOfModules.unit X.ringCatSheaf))
    (h' : (Scheme.Modules.pullback b').map φ ≠ 0) :
    (Scheme.Modules.pullback b).map φ ≠ 0 := by
  have h_inv : e.inv ≫ b' = b := by
    rw [← h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have h1 : (Scheme.Modules.pullback e.inv).map ((Scheme.Modules.pullback b').map φ) ≠ 0 :=
    pullback_map_ne_zero_along_iso e h'
  have h2 : (Scheme.Modules.pullback (e.inv ≫ b')).map φ ≠ 0 :=
    map_ne_zero_of_functor_iso (Scheme.Modules.pullbackComp e.inv b') h1
  exact map_ne_zero_of_functor_iso (Scheme.Modules.pullbackCongr h_inv) h2
/-! ## 4. Nonvanishing of the coefficient scheme map on `flexSectionZ` -/

/-- Over a field `S` with `(3 : S) ≠ 0`, the coefficient morphism
`coefficientSchemeMap` sends `flexSectionZ` on `D₊(Z)` to a nonzero section on the
base-changed curve. This is the key input to fiberwise nonvanishing over `Spec R₀`. -/
theorem coefficientSchemeMap_app_flexSectionZ_ne_zero
    {R S : Type} [CommRing R] [Field S] (φ : R →+* S) (f g : R) (h3S : (3 : S) ≠ 0) :
    (Scheme.Hom.app (coefficientSchemeMap (shortWeierstrassCurve f g) φ) (weierstrassTwoOpen f g ⟨true⟩))
      (flexSectionZ f g) ≠ 0 := by
  have hmem : flexHomSection f g ∈ grading (shortWeierstrassCurve f g) (3 • 1) := by
    simpa using flexHomSection_mem f g
  have hflex : homogeneousCoefficientMap (shortWeierstrassCurve f g) φ (flexHomSection f g) =
      Ideal.Quotient.mk (cubicIdeal ((shortWeierstrassCurve f g).map φ)) (weierstrassFlexCubicPoly (φ f) (φ g)) := by
    unfold flexHomSection
    rw [homogeneousCoefficientMap_mk, map_weierstrassFlexCubicPoly]
  have hlhsK : dehomogenize ((shortWeierstrassCurve f g).map φ) (homogeneousCoefficientMap (shortWeierstrassCurve f g) φ (flexHomSection f g)) =
      3 * affineX ((shortWeierstrassCurve f g).map φ) * affineY ((shortWeierstrassCurve f g).map φ) ^ 2 +
        3 * algebraMap S (affineRing ((shortWeierstrassCurve f g).map φ)) (φ f) * affineX ((shortWeierstrassCurve f g).map φ) ^ 2 +
        9 * algebraMap S (affineRing ((shortWeierstrassCurve f g).map φ)) (φ g) * affineX ((shortWeierstrassCurve f g).map φ) -
        algebraMap S (affineRing ((shortWeierstrassCurve f g).map φ)) (φ f) ^ 2 := by
    rw [hflex]
    simp only [weierstrassFlexCubicPoly, map_add, map_sub, map_mul, map_pow, map_ofNat]
    have hx : dehomogenize ((shortWeierstrassCurve f g).map φ) (Ideal.Quotient.mk (cubicIdeal ((shortWeierstrassCurve f g).map φ)) (MvPolynomial.X 0)) =
        affineX ((shortWeierstrassCurve f g).map φ) := dehomogenize_coordinate ((shortWeierstrassCurve f g).map φ) 0
    have hy : dehomogenize ((shortWeierstrassCurve f g).map φ) (Ideal.Quotient.mk (cubicIdeal ((shortWeierstrassCurve f g).map φ)) (MvPolynomial.X 1)) =
        affineY ((shortWeierstrassCurve f g).map φ) := dehomogenize_coordinate ((shortWeierstrassCurve f g).map φ) 1
    have hz : dehomogenize ((shortWeierstrassCurve f g).map φ) (Ideal.Quotient.mk (cubicIdeal ((shortWeierstrassCurve f g).map φ)) (MvPolynomial.X 2)) = 1 :=
      dehomogenize_coordinate ((shortWeierstrassCurve f g).map φ) 2
    have hc (a : S) :
        dehomogenize ((shortWeierstrassCurve f g).map φ) (Ideal.Quotient.mk (cubicIdeal ((shortWeierstrassCurve f g).map φ)) (MvPolynomial.C a)) =
          algebraMap S (affineRing ((shortWeierstrassCurve f g).map φ)) a :=
      dehomogenize_constant ((shortWeierstrassCurve f g).map φ) a
    rw [hx, hy, hz, hc (φ f), hc (φ g)]
    ring
  have hrhsK : weierstrassFlexSection ((shortWeierstrassCurve f g).map φ) =
      3 * affineX ((shortWeierstrassCurve f g).map φ) ^ 4 +
        6 * algebraMap S (affineRing ((shortWeierstrassCurve f g).map φ)) (φ f) * affineX ((shortWeierstrassCurve f g).map φ) ^ 2 +
        12 * algebraMap S (affineRing ((shortWeierstrassCurve f g).map φ)) (φ g) * affineX ((shortWeierstrassCurve f g).map φ) -
        algebraMap S (affineRing ((shortWeierstrassCurve f g).map φ)) (φ f) ^ 2 := by
    unfold weierstrassFlexSection
    rw [WeierstrassCurve.map_Ψ₃, Ψ₃_shortWeierstrassCurve]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_add, map_sub, map_mul,
      map_pow, map_ofNat, AdjoinRoot.mk_C, affineX, AdjoinRoot.algebraMap_eq,
      AdjoinRoot.algebraMap_eq', RingHom.comp_apply, Polynomial.algebraMap_eq]
  have hrelK : affineY ((shortWeierstrassCurve f g).map φ) ^ 2 =
      affineX ((shortWeierstrassCurve f g).map φ) ^ 3 + algebraMap S (affineRing ((shortWeierstrassCurve f g).map φ)) (φ f) * affineX ((shortWeierstrassCurve f g).map φ) +
        algebraMap S (affineRing ((shortWeierstrassCurve f g).map φ)) (φ g) := by
    have aux : ∀ (Wv : WeierstrassCurve S), Wv = shortWeierstrassCurve (φ f) (φ g) →
        affineY Wv ^ 2 = affineX Wv ^ 3 + algebraMap S (affineRing Wv) (φ f) * affineX Wv +
          algebraMap S (affineRing Wv) (φ g) := by
      intro Wv hWv
      subst Wv
      set V := shortWeierstrassCurve (φ f) (φ g)
      have h := WeierstrassCurve.affine_relation V
      change affineY V ^ 2 + algebraMap S (affineRing V) 0 * affineX V * affineY V +
          algebraMap S (affineRing V) 0 * affineY V -
          (affineX V ^ 3 + algebraMap S (affineRing V) 0 * affineX V ^ 2 +
            algebraMap S (affineRing V) (φ f) * affineX V + algebraMap S (affineRing V) (φ g)) = 0 at h
      rw [map_zero] at h
      linear_combination h
    exact aux _ (map_shortWeierstrassCurve φ f g)
  have h_dehom_flex : dehomogenize ((shortWeierstrassCurve f g).map φ) (homogeneousCoefficientMap (shortWeierstrassCurve f g) φ (flexHomSection f g)) =
      weierstrassFlexSection ((shortWeierstrassCurve f g).map φ) := by
    rw [hlhsK, hrhsK, hrelK]
    ring
  have hq : (gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2) = coordinate ((shortWeierstrassCurve f g).map φ) 2 :=
    homogeneousCoefficientMap_coordinate (shortWeierstrassCurve f g) φ 2
  have hs_dehom : dehomogenize ((shortWeierstrassCurve f g).map φ) ((gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2)) = 1 := by
    rw [hq]
    simp [dehomogenize_coordinate]
  have h_unit : IsUnit (dehomogenize ((shortWeierstrassCurve f g).map φ) ((gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2))) := by
    rw [hs_dehom]
    exact isUnit_one
  set D : HomogeneousLocalization.Away (grading ((shortWeierstrassCurve f g).map φ)) ((gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2)) →+*
      affineRing ((shortWeierstrassCurve f g).map φ) :=
    (Localization.awayLift (dehomogenize ((shortWeierstrassCurve f g).map φ)) ((gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2)) h_unit).comp
      (algebraMap (HomogeneousLocalization.Away (grading ((shortWeierstrassCurve f g).map φ)) ((gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2)))
        (Localization (Submonoid.powers ((gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2))))) with hD_def

  have hD_mk (hf : ((gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2)) ∈ grading ((shortWeierstrassCurve f g).map φ) 1)
      (a' : homogeneousCoordinateRing ((shortWeierstrassCurve f g).map φ)) (ha' : a' ∈ grading ((shortWeierstrassCurve f g).map φ) (3 • 1)) :
      D (HomogeneousLocalization.Away.mk (grading ((shortWeierstrassCurve f g).map φ)) hf 3 a' ha') =
        dehomogenize ((shortWeierstrassCurve f g).map φ) a' := by
    simpa only [hD_def, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
      HomogeneousLocalization.Away.val_mk, hs_dehom, one_pow, mul_one] using
      Localization.awayLift_mk (dehomogenize ((shortWeierstrassCurve f g).map φ)) ((gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2)) a' 1
        (by rw [hs_dehom, mul_one]) 3
  have hmk := HomogeneousLocalization.Away.map_mk (gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2)
    (coordinate_mem (shortWeierstrassCurve f g) 2) 3 (flexHomSection f g) hmem
  have hDx' : D (HomogeneousLocalization.Away.map (gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2) (flexAwayZ f g)) =
      weierstrassFlexSection ((shortWeierstrassCurve f g).map φ) :=
    (congrArg (fun y => D y) hmk).trans ((hD_mk _ _ _).trans h_dehom_flex)
  have hx'_ne : HomogeneousLocalization.Away.map (gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2) (flexAwayZ f g) ≠ 0 := by
    intro hx0
    have hD0 := congrArg (fun y => D y) hx0
    rw [hDx', map_zero] at hD0
    exact weierstrassFlexSection_ne_zero ((shortWeierstrassCurve f g).map φ) h3S hD0
  have hs₁ : (gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2) ∈ grading ((shortWeierstrassCurve f g).map φ) 1 := by
    rw [hq]
    exact coordinate_mem _ 2
  have hinj : Function.Injective
      (Proj.awayToSection (grading ((shortWeierstrassCurve f g).map φ)) ((gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2))) :=
    (ConcreteCategory.bijective_of_isIso
      (Proj.basicOpenIsoAway (grading ((shortWeierstrassCurve f g).map φ)) ((gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2)) hs₁
        Nat.zero_lt_one).hom).1
  have h_away_ne : (Proj.awayToSection (grading ((shortWeierstrassCurve f g).map φ)) ((gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2))).hom
      (HomogeneousLocalization.Away.map (gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2) (flexAwayZ f g)) ≠ 0 := by
    intro hzero
    apply hx'_ne
    exact hinj (hzero.trans (map_zero _).symm)
  let V₀ : (scheme ((shortWeierstrassCurve f g).map φ)).Opens :=
    Proj.basicOpen (grading ((shortWeierstrassCurve f g).map φ)) ((gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2))
  let U₀ : (scheme (shortWeierstrassCurve f g)).Opens := weierstrassTwoOpen f g ⟨true⟩
  have eV : V₀ ≤ ((coefficientSchemeMap (shortWeierstrassCurve f g) φ)) ⁻¹ᵁ U₀ := by
    rfl
  have h_at :
      Proj.awayToSection (grading (shortWeierstrassCurve f g)) (coordinate (shortWeierstrassCurve f g) 2) ≫ (Scheme.Hom.appLE (coefficientSchemeMap (shortWeierstrassCurve f g) φ) U₀ V₀ eV) =
        CommRingCat.ofHom
            (HomogeneousLocalization.Away.map (gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2)) ≫
          Proj.awayToSection (grading ((shortWeierstrassCurve f g).map φ)) ((gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2)) := by
    exact Proj.awayToSection_comp_appLE (gradedCoefficientMap (shortWeierstrassCurve f g) φ)
      (irrelevant_le_map_coefficient (shortWeierstrassCurve f g) φ) (coordinate_mem (shortWeierstrassCurve f g) 2)
  have hval := congrArg (fun k => k.hom (flexAwayZ f g)) h_at
  have h_appLE_ne : ((Scheme.Hom.appLE (coefficientSchemeMap (shortWeierstrassCurve f g) φ) U₀ V₀ eV)).hom (flexSectionZ f g) ≠ 0 := by
    intro hz
    apply h_away_ne
    have hv' : ((Scheme.Hom.appLE (coefficientSchemeMap (shortWeierstrassCurve f g) φ) U₀ V₀ eV)).hom (flexSectionZ f g) =
        (Proj.awayToSection (grading ((shortWeierstrassCurve f g).map φ)) ((gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2))).hom
          (HomogeneousLocalization.Away.map (gradedCoefficientMap (shortWeierstrassCurve f g) φ) (coordinate (shortWeierstrassCurve f g) 2) (flexAwayZ f g)) := by
      exact hval
    exact hv'.symm.trans hz
  have happ_eq : (Scheme.Hom.appLE (coefficientSchemeMap (shortWeierstrassCurve f g) φ) U₀ V₀ eV) = (Scheme.Hom.app (coefficientSchemeMap (shortWeierstrassCurve f g) φ) U₀) :=
    Scheme.Hom.appLE_eq_app ((coefficientSchemeMap (shortWeierstrassCurve f g) φ))
  have happ_val := congrArg (fun k => k.hom (flexSectionZ f g)) happ_eq
  have h_b'_app_ne : ((Scheme.Hom.app (coefficientSchemeMap (shortWeierstrassCurve f g) φ) U₀)).hom (flexSectionZ f g) ≠ 0 :=
    fun hz => h_appLE_ne (happ_val.trans hz)
  exact h_b'_app_ne

/-! ## 5. The universal relative effective Cartier divisor over `Spec R₀` -/

/-- Nonvanishing on the `z`-chart of `flexSheafMap` evaluated on its canonical generator
after applying the coefficient scheme map on sections. -/
theorem flexSectionZ_chart_pullback_ne_zero
    {R S : Type} [CommRing R] [Field S] (φ : R →+* S) (f g : R) (h3S : (3 : S) ≠ 0) :
    Scheme.Hom.app (coefficientSchemeMap (shortWeierstrassCurve f g) φ)
      (weierstrassTwoOpen f g ⟨true⟩)
      (Scheme.Modules.Hom.app (flexSheafMap f g) (weierstrassTwoOpen f g ⟨true⟩)
        (chartGenerator (scheme (shortWeierstrassCurve f g))
          (flexTwistingBundle f g).val (weierstrassTwoOpen f g ⟨true⟩)
          ((flexCocycle f g).localIso ⟨true⟩))) ≠ 0 := by
  have hgen := flexSheafMap_chartZ_generator f g
  have hval := congrArg (fun v =>
    Scheme.Hom.app (coefficientSchemeMap (shortWeierstrassCurve f g) φ)
      (weierstrassTwoOpen f g ⟨true⟩) v) hgen
  have hne := coefficientSchemeMap_app_flexSectionZ_ne_zero φ f g h3S
  exact fun hz => hne (hval.symm.trans hz)

/-- Over an explicit `Spec.map` base point induced by `φ_s : R₀ →+* K` (where `K` is a field),
the module-sheaf pullback of the universal Hessian line-bundle map is nonzero. -/
theorem universalFlex_pullback_map_ne_zero_of_ringHom
    (K : Type) [Field K] [IsAlgClosed K] (φ_s : flexUniversalBaseRing →+* K) :
    (Scheme.Modules.pullback (Limits.pullback.fst (structureMap flexUniversalCurve)
      (Spec.map (CommRingCat.ofHom φ_s)))).map
      (flexSheafMap flexUniversalF flexUniversalG) ≠ 0 := by
  let : Algebra flexUniversalBaseRing K := φ_s.toAlgebra
  have h3K : (3 : K) ≠ 0 := by
    have hu := flexUniversalBaseRing_three_isUnit.map φ_s
    have hz := hu.ne_zero
    simpa only [map_ofNat] using hz
  have hb' : (Scheme.Modules.pullback (coefficientSchemeMap flexUniversalCurve
      (algebraMap flexUniversalBaseRing K))).map
      (flexSheafMap flexUniversalF flexUniversalG) ≠ 0 := by
    have hA := flexSectionZ_chart_pullback_ne_zero (algebraMap flexUniversalBaseRing K)
      flexUniversalF flexUniversalG h3K
    exact pullback_map_ne_zero_of_app_ne_zero _ _ _ _ hA
  exact pullback_map_ne_zero_of_iso_factor (coefficientBaseChangeIso (S := K) flexUniversalCurve)
    (Limits.pullback.fst (structureMap flexUniversalCurve) (Spec.map (CommRingCat.ofHom φ_s)))
    (coefficientSchemeMap flexUniversalCurve (algebraMap flexUniversalBaseRing K))
    (coefficientBaseChangeIso_hom_fst (S := K) flexUniversalCurve)
    (flexSheafMap flexUniversalF flexUniversalG) hb'

/-- Nonvanishing of the pulled-back Hessian line-bundle map on every geometric fiber
`Spec K ⟶ Spec R₀` over the universal base (`(3 : K) ≠ 0` because `3` is a unit in `R₀`). -/
theorem universalFlex_fiber_pullback_map_ne_zero :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ Spec (.of flexUniversalBaseRing)),
      (Scheme.Modules.pullback (Limits.pullback.fst (structureMap flexUniversalCurve) t)).map
        (flexSheafMap flexUniversalF flexUniversalG) ≠ 0 := by
  intro K _ _ t
  have ht : Spec.map (CommRingCat.ofHom ((Spec.preimage t).hom)) = t := by
    exact Spec.map_preimage t
  rw [← ht]
  exact universalFlex_pullback_map_ne_zero_of_ringHom K ((Spec.preimage t).hom)

/-- **Universal singular-inclusive projective Hessian–flex `IsRelativeEffectiveCartier` divisor**:
on the projective short Weierstrass cubic `scheme (shortWeierstrassCurve flexUniversalF flexUniversalG)`
over `Spec (ℤ[1/3][f, g])`, the zero scheme of the Hessian line-bundle section
`flexSheafMap flexUniversalF flexUniversalG : 𝒪_E(-3) ⟶ 𝒪_E` included by `zeroInclusion`
is a relative effective Cartier divisor over `structureMap`.
No discriminant hypothesis and no `IsElliptic` hypothesis are imposed, so all `Δ = 0`
fibers over `Spec (ℤ[1/3][f, g])` are included. -/
theorem flexUniversalCurve_isRelativeEffectiveCartier :
    IsRelativeEffectiveCartier
      (zeroInclusion (flexSheafMap flexUniversalF flexUniversalG))
      (structureMap flexUniversalCurve) := by
  have hgi : GeometricallyIntegral (structureMap flexUniversalCurve) :=
    flexUniversalCurve_geometricallyIntegral
  exact isRelativeEffectiveCartier_zeroInclusion_of_geometricallyIntegral
    (structureMap flexUniversalCurve) (flexTwistingBundle flexUniversalF flexUniversalG)
    (flexSheafMap flexUniversalF flexUniversalG) universalFlex_fiber_pullback_map_ne_zero

/-- The universal flex map has Cartier zero locus over `Spec (ℤ[1/3][f, g])` in the
repository's `IsCartierZeroDivisor` predicate (definitionally the same proposition). -/
theorem flexUniversalCurve_isCartierZeroDivisor :
    IsCartierZeroDivisor (structureMap flexUniversalCurve)
      (flexSheafMap flexUniversalF flexUniversalG) :=
  flexUniversalCurve_isRelativeEffectiveCartier

/-- Packaged `CartierZeroDivisorObj` of the universal Hessian–flex divisor over
`Spec (ℤ[1/3][f, g])`, with ambient scheme `scheme flexUniversalCurve`. -/
def flexUniversalProjectiveFlexDivisorObj :
    CartierZeroDivisorObj flexUniversalBaseScheme :=
  have : (flexTwistingBundle flexUniversalF flexUniversalG).val.IsQuasicoherent :=
    (flexCocycle flexUniversalF flexUniversalG).isQuasicoherent
      (weierstrassTwoOpen_iSup flexUniversalF flexUniversalG)
  { X := scheme flexUniversalCurve
    p := structureMap flexUniversalCurve
    M := (flexTwistingBundle flexUniversalF flexUniversalG).val
    φ := flexSheafMap flexUniversalF flexUniversalG
    isCartier := flexUniversalCurve_isCartierZeroDivisor }

/-- The ambient scheme of `flexUniversalProjectiveFlexDivisorObj` is definitionally
the projective universal Weierstrass cubic `scheme flexUniversalCurve`. -/
theorem flexUniversalProjectiveFlexDivisorObj_X :
    flexUniversalProjectiveFlexDivisorObj.X = scheme flexUniversalCurve := rfl

/-- The universal Cartier zero-locus divisor rule on `Base := Scheme.{0}` over the
universal base `Spec (ℤ[1/3][f, g])`. -/
def flexUniversalCartierRule :
    BirkarProblem6.Core.PseudoFunctorialDivisorRule.{1, 0, 0, 1, 0}
      (yoneda.obj flexUniversalBaseScheme) (yoneda.obj flexUniversalBaseScheme)
      CartierZeroDivisorObj :=
  cartierZeroRuleOfUniversal flexUniversalProjectiveFlexDivisorObj

/-! ## 6. Singular `Δ = 0` specialization witnesses -/

/-- Nodal specialization `(f, g) = (-3, 2)` into `ℚ` (where `3` is a unit). -/
def nodalFlexSpecHom : flexUniversalBaseRing →+* ℚ :=
  flexSpecializeHom (-3 : ℚ) (2 : ℚ) (isUnit_iff_ne_zero.mpr (by norm_num))

/-- The nodal specialized Weierstrass curve `y² = x³ - 3x + 2` over `ℚ`. -/
def nodalFlexCurve : WeierstrassCurve ℚ := flexUniversalCurve.map nodalFlexSpecHom

/-- The nodal specialized curve equals `shortWeierstrassCurve (-3) 2`. -/
theorem nodalFlexCurve_eq : nodalFlexCurve = shortWeierstrassCurve (-3 : ℚ) (2 : ℚ) := by
  exact flexUniversalCurve_map_specialize (-3 : ℚ) (2 : ℚ) _

/-- The nodal specialized curve has discriminant `Δ = 0` (singular fiber, no smoothness hypothesis). -/
theorem nodalFlexCurve_Δ : nodalFlexCurve.Δ = 0 := by
  rw [nodalFlexCurve_eq, shortWeierstrassCurve_Δ]
  norm_num

/-- On the singular nodal `Δ = 0` curve, the affine flex section `Ψ₃` is nonzero. -/
theorem nodalFlexCurve_flexSection_ne_zero :
    weierstrassFlexSection nodalFlexCurve ≠ 0 := by
  exact weierstrassFlexSection_ne_zero nodalFlexCurve (by norm_num)

/-- On the singular nodal `Δ = 0` curve, `Ψ₃` still has degree `4`. -/
theorem nodalFlexCurve_Ψ₃_natDegree :
    nodalFlexCurve.Ψ₃.natDegree = 4 := by
  rw [nodalFlexCurve_eq]
  exact natDegree_Ψ₃_shortWeierstrassCurve (-3 : ℚ) (2 : ℚ) (by norm_num)

/-- The geometric point `Spec ℚ ⟶ Spec (ℤ[1/3][f, g])` corresponding to `(f, g) = (-3, 2)`. -/
def nodalGeometricPoint : Spec (CommRingCat.of ℚ) ⟶ flexUniversalBaseScheme :=
  Spec.map (CommRingCat.ofHom nodalFlexSpecHom)

/-- The fiber of the universal curve over the geometric point `nodalGeometricPoint`
has discriminant `Δ = 0`, so the universal Cartier divisor family over `Spec R₀`
genuinely passes over singular discriminant-zero fibers. -/
theorem nodalGeometricPoint_fiber_Δ :
    (flexUniversalCurve.map (Spec.preimage nodalGeometricPoint).hom).Δ = 0 := by
  have hpre : (Spec.preimage nodalGeometricPoint).hom = nodalFlexSpecHom := by
    simp [nodalGeometricPoint]
  rw [hpre]
  exact nodalFlexCurve_Δ

/-- Cuspidal specialization `(f, g) = (0, 0)` into `ℚ` (`y² = x³`, `Δ = 0`). -/
def cuspFlexSpecHom : flexUniversalBaseRing →+* ℚ :=
  flexSpecializeHom (0 : ℚ) (0 : ℚ) (isUnit_iff_ne_zero.mpr (by norm_num))

/-- The cuspidal specialized curve has discriminant `Δ = 0`. -/
theorem cuspFlexCurve_Δ : (flexUniversalCurve.map cuspFlexSpecHom).Δ = 0 := by
  have heq : flexUniversalCurve.map cuspFlexSpecHom = shortWeierstrassCurve (0 : ℚ) (0 : ℚ) :=
    flexUniversalCurve_map_specialize (0 : ℚ) (0 : ℚ) _
  rw [heq, shortWeierstrassCurve_Δ]
  norm_num

/-- The cuspidal `Δ = 0` fiber's geometric point `Spec ℚ ⟶ Spec (ℤ[1/3][f, g])`. -/
def cuspGeometricPoint : Spec (CommRingCat.of ℚ) ⟶ flexUniversalBaseScheme :=
  Spec.map (CommRingCat.ofHom cuspFlexSpecHom)

/-- The fiber of the universal curve over `cuspGeometricPoint` also has `Δ = 0`. -/
theorem cuspGeometricPoint_fiber_Δ :
    (flexUniversalCurve.map (Spec.preimage cuspGeometricPoint).hom).Δ = 0 := by
  have hpre : (Spec.preimage cuspGeometricPoint).hom = cuspFlexSpecHom := by
    simp [cuspGeometricPoint]
  rw [hpre]
  exact cuspFlexCurve_Δ

end BirkarProblem6.StringTheory

end

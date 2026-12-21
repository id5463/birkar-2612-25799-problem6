import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Aglib.AlgebraicGeometry.Modules.ZeroLocus
import Aglib.AlgebraicGeometry.Modules.ZeroLocus.Pullback
import Aglib.AlgebraicGeometry.Modules.Invertible.ZeroLocus.Uniqueness
import Aglib.AlgebraicGeometry.Modules.Invertible.Basic
import Aglib.AlgebraicGeometry.Modules.QuasiCoherent.Pullback
import Aglib.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
import Aglib.AlgebraicGeometry.IdealSheaf.Comap
import Aglib.AlgebraicGeometry.IdealSheaf.Affine
import Aglib.RingTheory.Ideal.RegularPrincipal
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.Projective
import BirkarProblem6.Core.FunctorialDivisorRulePoly

/-!
# A Genuine `Scheme.{u}`-Indexed `PseudoFunctorialDivisorRule` Using Aglib

Resolves the structural obstruction documented in `BirkarProblem6/Rules/CartierZeroRule.lean`
(lines 60–90) by constructing a genuine `Scheme.{u}`-indexed
`Core.PseudoFunctorialDivisorRule` whose divisor fiber `Div S : Type (u + 1)` carries actual
Aglib relative effective Cartier zero-locus divisors `(X, p : X ⟶ S, M, φ : M ⟶ O_X,
IsRelativeEffectiveCartier (zeroInclusion φ) p)`.

Imports `Aglib` directly (rather than `BirkarProblem6.Rules.CartierZeroRule`) to avoid build
races while reproducing the exact predicate `IsCartierZeroDivisor` and base-change proof from
Aglib's `IsRelativeEffectiveCartier.of_isPullback`, `imageIdealData_pullback`,
`isPullback_subschemeMap_comap`, `zeroSchemeIsoOfImageIdealDataEq`, and
`zeroIdealInclusionIso`.

## Lookup record (`docs/LookupBeforeWrite.md`)
Reused from Aglib:
- `Scheme.Hom.IsEffectiveCartier`, `Scheme.Hom.IsRelativeEffectiveCartier`,
  `IsRelativeEffectiveCartier.of_isPullback`, `IsRelativeEffectiveCartier.of_iso`
- `Scheme.Modules.Hom.imageIdealData`, `zeroScheme`, `zeroInclusion`, `pullbackToUnit`,
  `imageIdealData_pullback`, `zeroSchemeIsoOfImageIdealDataEq`, `zeroIdealInclusionIso`,
  `zeroSchemeIso_of_imageIdealData_eq_inclusion`, `zeroIdealInclusionIso_inclusion`,
  `imageIdealData_idealInclusion`, `imageIdealData_precomp_iso`
- `Scheme.IdealSheafData.isPullback_subschemeMap_comap`, `ker_subschemeι`
- `Scheme.Hom.idealModule_isQuasicoherent`, `Scheme.Modules.quasicoherent_pullback`
- `Scheme.Hom.affineIdealIso`, `tilde_isLocallyRankOne`, `Ideal.regularPrincipalIdealBasis`
- `WeierstrassCurve.Projective.structureMap`, `WeierstrassCurve.Projective.infinitySection`

Not found in Aglib (see `docs/CartierDivisorRuleInstance.md`):
- A scheme-level `PseudoFunctorialDivisorRule` on `Base := Scheme.{u}` carrying arbitrary
  `(X, p, M, φ, IsRelativeEffectiveCartier (zeroInclusion φ) p)` (Aglib's
  `ProjectiveSpace.relativeDivisorFunctor` is specialized to a fixed `X ⊆ P^n_A` and fixed
  Hilbert polynomial `θ` over `Over (Spec A)`).
- A public affine principal-regular-generator lemma proving `IsRelativeEffectiveCartier` on
  `Spec (A ⧸ (d)) ⟶ Spec A ⟶ Spec R` (Aglib's `spectralIdeal_rankOne_of_regularGenerator` in
  `IdealSheaf/Cartier/FlatComap.lean` is `private`).
- A relative effective Cartier divisor instance for the Weierstrass discriminant
  `4 f³ + 27 g²` or the monic Weierstrass cubic `x³ + f x + g`.

## Main contents
1. `zeroSchemePullbackIso`, `isPullback_zeroSchemePullback`, and
   `isCartierZeroDivisor_pullbackToUnit`: canonical isomorphism and base change of Cartier
   zero loci.
2. `isRelativeEffectiveCartier_principalQuotient` and `isCartierZeroDivisor_of_regular_flat`:
   principal regular element with flat quotient defines a relative effective Cartier divisor.
3. `CartierZeroDivisorObj` and `CartierZeroDivisorIso`: scheme-valued divisor objects in
   `Type (u + 1)` with data-level isomorphisms in `Type u`, pullback along any `g : T ⟶ S`,
   and pseudofunctorial coherence (`pullbackIdIso`, `pullbackCompIso`, `pullbackMapIso`).
4. `cartierZeroRuleOfUniversal`: for any fixed `S₀ : Scheme.{u}` and
   `D₀ : CartierZeroDivisorObj S₀`, a `PseudoFunctorialDivisorRule` on `Base := Scheme.{u}`
   with `F = S' = yoneda.obj S₀` and `Div = CartierZeroDivisorObj`.
5. `weierstrassCubicRule`: a genuine `PseudoFunctorialDivisorRule` on `Base := Scheme.{u}`
   with **distinct** moduli and target functors `F = yoneda.obj S_W` (short Weierstrass pairs
   `(f, g) ∈ Γ(S, ⊤)²`) and `S' = yoneda.obj S_Δ` (discriminant sections `Δ ∈ Γ(S, ⊤)`),
   assigning to `(f, g)` the relative effective Cartier branch divisor
   `Z(x³ + f x + g) ↪ 𝔸¹_S ⟶ S`, with `toNatTrans = yoneda.map weierstrassDiscriminantHom`
   and unique coarse moduli morphism `weierstrassCubicRule_moduli_morphism`.
6. `weierstrassDiscriminantDivisorObj`: the universal short Weierstrass discriminant divisor
   `Z(4 f³ + 27 g²) ↪ Spec ((ULift ℤ)[f, g]) ⟶ Spec (ULift ℤ)` proven to be a genuine
   `IsRelativeEffectiveCartier` divisor (with nonzero `f, g, Δ`), together with its base
   change `weierstrassDiscriminantFiberObj` to every field `k` of arbitrary characteristic.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Rules

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Modules.Hom
open AlgebraicGeometry.Scheme.Modules.Invertible
open BirkarProblem6.Core

universe u

/-! ## 1. Predicate, Canonical Pullback Isomorphism, and Base Change -/

/-- A module-to-unit map `φ : M ⟶ O_X` has a *Cartier zero locus* over `p : X ⟶ T`
if `zeroInclusion φ : zeroScheme φ ⟶ X` is a relative effective Cartier divisor over `p`
(matching `BirkarProblem6.Rules.CartierZeroRule.IsCartierZeroDivisor`). -/
abbrev IsCartierZeroDivisor {X T : Scheme.{u}} (p : X ⟶ T) {M : X.Modules}
    (φ : M ⟶ (show X.Modules from SheafOfModules.unit X.ringCatSheaf)) : Prop :=
  IsRelativeEffectiveCartier (zeroInclusion φ) p

/-- Equality between the image ideal data of `pullbackToUnit b φ` and the kernel ideal
inclusion of `(imageIdealData φ).comap b`. -/
theorem imageIdealData_pullbackToUnit_eq_comap {X X' : Scheme.{u}} (b : X' ⟶ X)
    {M : X.Modules} [M.IsQuasicoherent]
    (φ : M ⟶ (show X.Modules from SheafOfModules.unit X.ringCatSheaf)) :
    imageIdealData (pullbackToUnit b φ) =
      imageIdealData (idealInclusion ((imageIdealData φ).comap b).subschemeι) := by
  rw [imageIdealData_pullback b φ,
    imageIdealData_idealInclusion (i := ((imageIdealData φ).comap b).subschemeι),
    AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι ((imageIdealData φ).comap b)]

/-- The canonical isomorphism
`zeroScheme (pullbackToUnit b φ) ≅ ((imageIdealData φ).comap b).subscheme`, built from
Aglib's `zeroSchemeIsoOfImageIdealDataEq ≪≫ zeroIdealInclusionIso`. -/
def zeroSchemePullbackIso {X X' : Scheme.{u}} (b : X' ⟶ X)
    {M : X.Modules} [M.IsQuasicoherent]
    (φ : M ⟶ (show X.Modules from SheafOfModules.unit X.ringCatSheaf)) :
    zeroScheme (pullbackToUnit b φ) ≅ ((imageIdealData φ).comap b).subscheme :=
  zeroSchemeIsoOfImageIdealDataEq (imageIdealData_pullbackToUnit_eq_comap b φ) ≪≫
    zeroIdealInclusionIso ((imageIdealData φ).comap b).subschemeι

@[reassoc (attr := simp)]
theorem zeroSchemePullbackIso_inclusion {X X' : Scheme.{u}} (b : X' ⟶ X)
    {M : X.Modules} [M.IsQuasicoherent]
    (φ : M ⟶ (show X.Modules from SheafOfModules.unit X.ringCatSheaf)) :
    (zeroSchemePullbackIso b φ).hom ≫ ((imageIdealData φ).comap b).subschemeι =
      zeroInclusion (pullbackToUnit b φ) := by
  simp only [zeroSchemePullbackIso, Iso.trans_hom, Category.assoc,
    zeroIdealInclusionIso_inclusion, zeroSchemeIso_of_imageIdealData_eq_inclusion]

/-- The canonical cartesian square identifying `zeroScheme (pullbackToUnit b φ)` as the
fiber product of `zeroInclusion φ : zeroScheme φ ⟶ X` along `b : X' ⟶ X`. -/
theorem isPullback_zeroSchemePullback {X X' : Scheme.{u}} (b : X' ⟶ X)
    {M : X.Modules} [M.IsQuasicoherent]
    (φ : M ⟶ (show X.Modules from SheafOfModules.unit X.ringCatSheaf)) :
    IsPullback
      ((zeroSchemePullbackIso b φ).hom ≫
        AlgebraicGeometry.Scheme.IdealSheafData.subschemeMap
          ((imageIdealData φ).comap b) (imageIdealData φ) b
          ((imageIdealData φ).le_map_comap b))
      (zeroInclusion (pullbackToUnit b φ))
      (zeroInclusion φ)
      b := by
  have hbase :=
    AlgebraicGeometry.Scheme.IdealSheafData.isPullback_subschemeMap_comap (imageIdealData φ) b
  have hleft : IsPullback (zeroSchemePullbackIso b φ).hom (zeroInclusion (pullbackToUnit b φ))
      ((imageIdealData φ).comap b).subschemeι (Iso.refl X').hom :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have hpaste := hleft.paste_horiz hbase
  dsimp only [zeroInclusion] at hpaste ⊢
  simpa only [Iso.refl_hom, Category.id_comp] using hpaste

/-- Base change of `IsCartierZeroDivisor` along any cartesian square
`IsPullback b p' p g`. -/
theorem isCartierZeroDivisor_pullbackToUnit' {X T X' T' : Scheme.{u}} {p : X ⟶ T}
    {g : T' ⟶ T} {p' : X' ⟶ T'} {b : X' ⟶ X} (H : IsPullback b p' p g)
    {M : X.Modules} [M.IsQuasicoherent]
    (φ : M ⟶ (show X.Modules from SheafOfModules.unit X.ringCatSheaf))
    (h : IsCartierZeroDivisor p φ) :
    IsCartierZeroDivisor p' (pullbackToUnit b φ) := by
  have hcart : IsRelativeEffectiveCartier ((imageIdealData φ).comap b).subschemeι p' :=
    IsRelativeEffectiveCartier.of_isPullback H
      (AlgebraicGeometry.Scheme.IdealSheafData.isPullback_subschemeMap_comap
        (imageIdealData φ) b) h
  exact IsRelativeEffectiveCartier.of_iso
    (zeroSchemePullbackIso b φ) (Iso.refl X') (Iso.refl T')
    (by simp) (by simp) hcart

/-- Precomposition with a module isomorphism preserves `IsCartierZeroDivisor`. -/
theorem isCartierZeroDivisor_precomp_iso' {X T : Scheme.{u}} {p : X ⟶ T}
    {M N : X.Modules} (e : M ≅ N)
    {φ : N ⟶ (show X.Modules from SheafOfModules.unit X.ringCatSheaf)}
    (h : IsCartierZeroDivisor p φ) :
    IsCartierZeroDivisor p (e.hom ≫ φ) := by
  have hI : imageIdealData (e.hom ≫ φ) = imageIdealData φ :=
    imageIdealData_precomp_iso e φ
  exact IsRelativeEffectiveCartier.of_iso
    (zeroSchemeIsoOfImageIdealDataEq hI) (Iso.refl X) (Iso.refl T)
    (by simp [zeroSchemeIso_of_imageIdealData_eq_inclusion]) (by simp) h

/-! ## 2. Principal Regular Elements with Flat Quotients -/

/-- A regular element `d : A` (non-zerodivisor) gives a locally rank-one ideal module on
`Spec A` for the quotient closed immersion `Spec (A ⧸ ⟨d⟩) ⟶ Spec A`.
Uses Aglib's `Ideal.regularPrincipalIdealBasis`, `tilde_isLocallyRankOne`, and
`affineIdealIso` (mirroring the private helper in `Aglib/.../IdealSheaf/Cartier/FlatComap.lean`). -/
theorem isLocallyRankOne_idealModule_principalQuotient {A : CommRingCat.{u}}
    (d : A) (hd : IsSMulRegular A d) :
    IsLocallyRankOne (Spec A)
      (idealModule (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({d} : Set A)))))) := by
  let φ : A ⟶ CommRingCat.of (A ⧸ Ideal.span ({d} : Set A)) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({d} : Set A)))
  have hker : RingHom.ker φ.hom = Ideal.span ({d} : Set A) := by
    exact Ideal.mk_ker
  let b := Ideal.regularPrincipalIdealBasis (RingHom.ker φ.hom) d hd hker
  let e : A ≃ₗ[A] RingHom.ker φ.hom :=
    (Module.Basis.singleton PUnit.{u + 1} A).equiv b (Equiv.refl _)
  let eM : ModuleCat.of A A ≅ ModuleCat.of A (RingHom.ker φ.hom) := e.toModuleIso
  let eUnit : tilde (ModuleCat.of A A) ≅
      (show (Spec A).Modules from SheafOfModules.unit.{u} (Spec A).ringCatSheaf) :=
    tildeSelf
  let eFree : SheafOfModules.free (R := (Spec A).ringCatSheaf) PUnit.{u + 1} ≅
      SheafOfModules.unit.{u} (Spec A).ringCatSheaf :=
    CategoryTheory.Limits.coproductUniqueIso
      (fun _ : PUnit.{u + 1} => SheafOfModules.unit.{u} (Spec A).ringCatSheaf)
  have hfree : IsLocallyRankOne (Spec A) (tilde (ModuleCat.of A A)) :=
    isLocallyRankOne_of_iso (Spec A) (eFree ≪≫ eUnit.symm) (trivialLineBundle (Spec A)).property
  exact isLocallyRankOne_of_iso _
    ((tilde.functor A).mapIso eM ≪≫ affineIdealIso φ) hfree

/-- A regular element `d : A` whose quotient `A ⧸ ⟨d⟩` is flat over `R` defines a relative
effective Cartier divisor `Spec (A ⧸ ⟨d⟩) ⟶ Spec A` over `Spec A ⟶ Spec R`. -/
theorem isRelativeEffectiveCartier_principalQuotient {R A : CommRingCat.{u}}
    (ρ : R ⟶ A) (d : A) (hd : IsSMulRegular A d)
    (hflat : RingHom.Flat ((Ideal.Quotient.mk (Ideal.span ({d} : Set A))).comp ρ.hom)) :
    IsRelativeEffectiveCartier
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({d} : Set A)))))
      (Spec.map ρ) where
  isClosedImmersion :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  isLocallyRankOne := isLocallyRankOne_idealModule_principalQuotient d hd
  flat := by
    rw [← Spec.map_comp]
    exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr hflat

/-- The zero-locus form of `isRelativeEffectiveCartier_principalQuotient`, using the ideal
inclusion `idealInclusion i : idealModule i ⟶ O_{Spec A}` and Aglib's
`zeroIdealInclusionIso`. -/
theorem isCartierZeroDivisor_of_regular_flat {R A : CommRingCat.{u}}
    (ρ : R ⟶ A) (d : A) (hd : IsSMulRegular A d)
    (hflat : RingHom.Flat ((Ideal.Quotient.mk (Ideal.span ({d} : Set A))).comp ρ.hom)) :
    IsCartierZeroDivisor (Spec.map ρ)
      (idealInclusion
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({d} : Set A)))))) := by
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({d} : Set A))))
  have hi : IsClosedImmersion i :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hrel : IsRelativeEffectiveCartier i (Spec.map ρ) :=
    isRelativeEffectiveCartier_principalQuotient ρ d hd hflat
  exact IsRelativeEffectiveCartier.of_iso
    (zeroIdealInclusionIso i) (Iso.refl (Spec A)) (Iso.refl (Spec R))
    (by simp [i, zeroIdealInclusionIso_inclusion]) (by simp) hrel

/-! ## 3. Scheme-Level Cartier Zero-Locus Divisor Objects and Pseudofunctorial Pullback -/

/-- A genuine relative effective Cartier zero-locus divisor over a base scheme `S : Scheme.{u}`.
Lives in `Type (u + 1)`, matching the separation of universes in
`Core.PseudoFunctorialDivisorRule`. -/
structure CartierZeroDivisorObj (S : Scheme.{u}) : Type (u + 1) where
  /-- Ambient scheme over `S`. -/
  X : Scheme.{u}
  /-- Structure morphism `p : X ⟶ S`. -/
  p : X ⟶ S
  /-- Quasi-coherent coefficient module sheaf on `X`. -/
  M : X.Modules
  /-- Quasi-coherence of `M` (required for `imageIdealData_pullback`). -/
  [isQuasicoherent : M.IsQuasicoherent]
  /-- Module-to-unit morphism `φ : M ⟶ O_X`. -/
  φ : M ⟶ (show X.Modules from SheafOfModules.unit X.ringCatSheaf)
  /-- Relative effective Cartier divisor property of `zeroInclusion φ` over `p`. -/
  isCartier : IsCartierZeroDivisor p φ

attribute [instance] CartierZeroDivisorObj.isQuasicoherent

/-- Construct a `CartierZeroDivisorObj S` from any relative effective Cartier divisor
`i : D ⟶ X` over `p : X ⟶ S` whose ideal module is quasi-coherent (automatic for affine
morphisms via `affineIdeal_isQuasicoherent` and for any line bundle via Aglib's
`lineBundle_isQuasicoherent`), using `M := idealModule i` and `φ := idealInclusion i`. -/
def CartierZeroDivisorObj.ofIsRelativeEffectiveCartier {X S D : Scheme.{u}}
    (p : X ⟶ S) (i : D ⟶ X) [(idealModule i).IsQuasicoherent]
    (h : IsRelativeEffectiveCartier i p) :
    CartierZeroDivisorObj S := by
  haveI : IsClosedImmersion i := h.isClosedImmersion
  exact
    { X := X
      p := p
      M := idealModule i
      φ := idealInclusion i
      isCartier := IsRelativeEffectiveCartier.of_iso
        (zeroIdealInclusionIso i) (Iso.refl X) (Iso.refl S)
        (by simp [zeroIdealInclusionIso_inclusion]) (by simp) h }

/-- Data-level canonical isomorphism between two Cartier zero-locus divisors over `S`.
Lives in `Type u`. -/
structure CartierZeroDivisorIso {S : Scheme.{u}}
    (D₁ D₂ : CartierZeroDivisorObj S) : Type u where
  /-- Isomorphism of ambient schemes. -/
  eX : D₁.X ≅ D₂.X
  /-- Compatibility with structure morphisms over `S`. -/
  hp : eX.hom ≫ D₂.p = D₁.p
  /-- Isomorphism of zero schemes. -/
  eD : zeroScheme D₁.φ ≅ zeroScheme D₂.φ
  /-- Compatibility with the zero-locus closed immersions. -/
  hi : eD.hom ≫ zeroInclusion D₂.φ = zeroInclusion D₁.φ ≫ eX.hom

namespace CartierZeroDivisorIso

/-- Identity divisor isomorphism. -/
def refl {S : Scheme.{u}} (D : CartierZeroDivisorObj S) : CartierZeroDivisorIso D D where
  eX := Iso.refl D.X
  hp := by simp
  eD := Iso.refl (zeroScheme D.φ)
  hi := by simp

/-- Inverse divisor isomorphism. -/
def symm {S : Scheme.{u}} {D₁ D₂ : CartierZeroDivisorObj S}
    (α : CartierZeroDivisorIso D₁ D₂) : CartierZeroDivisorIso D₂ D₁ where
  eX := α.eX.symm
  hp := by
    rw [Iso.symm_hom, ← α.hp, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  eD := α.eD.symm
  hi := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, α.hi,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Composition of divisor isomorphisms. -/
def trans {S : Scheme.{u}} {D₁ D₂ D₃ : CartierZeroDivisorObj S}
    (α : CartierZeroDivisorIso D₁ D₂) (β : CartierZeroDivisorIso D₂ D₃) :
    CartierZeroDivisorIso D₁ D₃ where
  eX := α.eX ≪≫ β.eX
  hp := by rw [Iso.trans_hom, Category.assoc, β.hp, α.hp]
  eD := α.eD ≪≫ β.eD
  hi := by rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, β.hi, ← Category.assoc, α.hi,
    Category.assoc]

end CartierZeroDivisorIso

namespace CartierZeroDivisorObj

/-- Precomposing `D.φ` with a module isomorphism `e : M ≅ D.M` yields a canonically
isomorphic `CartierZeroDivisorObj S` (via `zeroSchemeIsoOfImageIdealDataEq`). -/
def precompIso {S : Scheme.{u}} (D : CartierZeroDivisorObj S)
    {M : D.X.Modules} [M.IsQuasicoherent] (e : M ≅ D.M) :
    CartierZeroDivisorObj S where
  X := D.X
  p := D.p
  M := M
  φ := e.hom ≫ D.φ
  isCartier := isCartierZeroDivisor_precomp_iso' e D.isCartier

/-- The canonical isomorphism `(D.precompIso e) ≅ D`. -/
def precompIsoEquiv {S : Scheme.{u}} (D : CartierZeroDivisorObj S)
    {M : D.X.Modules} [M.IsQuasicoherent] (e : M ≅ D.M) :
    CartierZeroDivisorIso (D.precompIso e) D where
  eX := Iso.refl D.X
  hp := by simp [precompIso]
  eD := zeroSchemeIsoOfImageIdealDataEq (imageIdealData_precomp_iso e D.φ)
  hi := by simp [precompIso, zeroSchemeIso_of_imageIdealData_eq_inclusion]

/-- Base-change pullback of a `CartierZeroDivisorObj S` along any scheme morphism
`g : T ⟶ S`, using `Limits.pullback` and `pullbackToUnit`. -/
def pullback {S T : Scheme.{u}} (g : T ⟶ S) (D : CartierZeroDivisorObj S) :
    CartierZeroDivisorObj T where
  X := Limits.pullback D.p g
  p := Limits.pullback.snd D.p g
  M := (Scheme.Modules.pullback (Limits.pullback.fst D.p g)).obj D.M
  φ := pullbackToUnit (Limits.pullback.fst D.p g) D.φ
  isCartier := isCartierZeroDivisor_pullbackToUnit' (IsPullback.of_hasPullback D.p g) D.φ D.isCartier

/-- The canonical top morphism `zeroScheme (D.pullback g).φ ⟶ zeroScheme D.φ` in the
base-change pullback square. -/
def pullbackTopMap {S T : Scheme.{u}} (g : T ⟶ S) (D : CartierZeroDivisorObj S) :
    zeroScheme (D.pullback g).φ ⟶ zeroScheme D.φ :=
  (zeroSchemePullbackIso (Limits.pullback.fst D.p g) D.φ).hom ≫
    AlgebraicGeometry.Scheme.IdealSheafData.subschemeMap
      ((imageIdealData D.φ).comap (Limits.pullback.fst D.p g))
      (imageIdealData D.φ)
      (Limits.pullback.fst D.p g)
      ((imageIdealData D.φ).le_map_comap (Limits.pullback.fst D.p g))

/-- The canonical base-change square of zero schemes is cartesian. -/
theorem isPullback_pullback {S T : Scheme.{u}} (g : T ⟶ S) (D : CartierZeroDivisorObj S) :
    IsPullback (D.pullbackTopMap g) (zeroInclusion (D.pullback g).φ) (zeroInclusion D.φ)
      (Limits.pullback.fst D.p g) :=
  isPullback_zeroSchemePullback (Limits.pullback.fst D.p g) D.φ

/-- Pseudofunctorial identity coherence: `D.pullback (𝟙 S) ≅ D`. -/
def pullbackIdIso {S : Scheme.{u}} (D : CartierZeroDivisorObj S) :
    CartierZeroDivisorIso (D.pullback (𝟙 S)) D := by
  have hfst_iso : IsIso (Limits.pullback.fst D.p (𝟙 S)) :=
    (IsPullback.of_hasPullback D.p (𝟙 S)).isIso_fst_of_isIso
  have hpb := D.isPullback_pullback (𝟙 S)
  haveI : IsIso (D.pullbackTopMap (𝟙 S)) := hpb.isIso_fst_of_isIso hfst_iso
  exact
    { eX := @asIso _ _ _ _ (Limits.pullback.fst D.p (𝟙 S)) hfst_iso
      hp := by
        simpa [pullback] using Limits.pullback.condition (f := D.p) (g := 𝟙 S)
      eD := asIso (D.pullbackTopMap (𝟙 S))
      hi := by
        dsimp only [pullback]
        rw [asIso_hom]
        exact hpb.w }

/-- Pseudofunctorial composition coherence: `D.pullback (f ≫ g) ≅ (D.pullback g).pullback f`. -/
def pullbackCompIso {S T U : Scheme.{u}} (f : U ⟶ T) (g : T ⟶ S)
    (D : CartierZeroDivisorObj S) :
    CartierZeroDivisorIso (D.pullback (f ≫ g)) ((D.pullback g).pullback f) := by
  let eX : (D.pullback (f ≫ g)).X ≅ ((D.pullback g).pullback f).X :=
    (pullbackLeftPullbackSndIso D.p g f).symm
  have hinv_fst : eX.inv ≫ Limits.pullback.fst D.p (f ≫ g) =
      Limits.pullback.fst (Limits.pullback.snd D.p g) f ≫ Limits.pullback.fst D.p g :=
    pullbackLeftPullbackSndIso_hom_fst D.p g f
  have hsnd : eX.hom ≫ ((D.pullback g).pullback f).p = (D.pullback (f ≫ g)).p := by
    simp [eX, pullback]
  have hpb1 : IsPullback (D.pullbackTopMap (f ≫ g)) (zeroInclusion (D.pullback (f ≫ g)).φ)
      (zeroInclusion D.φ) (Limits.pullback.fst D.p (f ≫ g)) :=
    D.isPullback_pullback (f ≫ g)
  have hpb2 : IsPullback
      (((D.pullback g).pullbackTopMap f) ≫ D.pullbackTopMap g)
      (zeroInclusion ((D.pullback g).pullback f).φ)
      (zeroInclusion D.φ)
      (Limits.pullback.fst (Limits.pullback.snd D.p g) f ≫ Limits.pullback.fst D.p g) :=
    ((D.pullback g).isPullback_pullback f).paste_horiz (D.isPullback_pullback g)
  have hpb2' : IsPullback
      (((D.pullback g).pullbackTopMap f) ≫ D.pullbackTopMap g)
      (zeroInclusion ((D.pullback g).pullback f).φ ≫ eX.inv)
      (zeroInclusion D.φ)
      (Limits.pullback.fst D.p (f ≫ g)) := by
    refine hpb2.of_iso (Iso.refl _) (Iso.refl _) eX.symm (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · rw [Iso.refl_hom, Category.comp_id]; exact hinv_fst.symm
  let eD : zeroScheme (D.pullback (f ≫ g)).φ ≅ zeroScheme ((D.pullback g).pullback f).φ :=
    IsPullback.isoIsPullback _ _ hpb1 hpb2'
  have hi : eD.hom ≫ zeroInclusion ((D.pullback g).pullback f).φ =
      zeroInclusion (D.pullback (f ≫ g)).φ ≫ eX.hom := by
    have h : eD.hom ≫ zeroInclusion ((D.pullback g).pullback f).φ ≫ eX.inv =
        zeroInclusion (D.pullback (f ≫ g)).φ :=
      IsPullback.isoIsPullback_hom_snd _ _ hpb1 hpb2'
    rw [← h]
    simp [Category.assoc]
  exact
    { eX := eX
      hp := hsnd
      eD := eD
      hi := hi }

/-- Pullback preserves canonical divisor isomorphisms. -/
def pullbackMapIso {S T : Scheme.{u}} (g : T ⟶ S) {D₁ D₂ : CartierZeroDivisorObj S}
    (α : CartierZeroDivisorIso D₁ D₂) :
    CartierZeroDivisorIso (D₁.pullback g) (D₂.pullback g) := by
  let eX : (D₁.pullback g).X ≅ (D₂.pullback g).X :=
    { hom := Limits.pullback.map D₁.p g D₂.p g α.eX.hom (𝟙 T) (𝟙 S)
        (by rw [Category.comp_id, α.hp]) (by simp)
      inv := Limits.pullback.map D₂.p g D₁.p g α.eX.inv (𝟙 T) (𝟙 S)
        (by rw [Category.comp_id, ← α.hp, Iso.inv_hom_id_assoc]) (by simp)
      hom_inv_id := by
        dsimp only [pullback]
        apply Limits.pullback.hom_ext
        · rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc,
            Category.assoc, α.eX.hom_inv_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc,
            Limits.pullback.lift_snd]
          simp only [Category.comp_id, Category.id_comp]
      inv_hom_id := by
        dsimp only [pullback]
        apply Limits.pullback.hom_ext
        · rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc,
            Category.assoc, α.eX.inv_hom_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc,
            Limits.pullback.lift_snd]
          simp only [Category.comp_id, Category.id_comp] }
  have heX_fst : eX.hom ≫ Limits.pullback.fst D₂.p g =
      Limits.pullback.fst D₁.p g ≫ α.eX.hom :=
    Limits.pullback.lift_fst _ _ _
  have heX_snd : eX.hom ≫ (D₂.pullback g).p = (D₁.pullback g).p := by
    dsimp only [eX, pullback]
    rw [Limits.pullback.lift_snd, Category.comp_id]
  have hpb1 : IsPullback (D₁.pullbackTopMap g ≫ α.eD.hom)
      (zeroInclusion (D₁.pullback g).φ) (zeroInclusion D₂.φ)
      (Limits.pullback.fst D₁.p g ≫ α.eX.hom) :=
    (D₁.isPullback_pullback g).paste_horiz (IsPullback.of_horiz_isIso ⟨α.hi⟩)
  have hpb2 : IsPullback (D₂.pullbackTopMap g)
      (zeroInclusion (D₂.pullback g).φ ≫ eX.inv) (zeroInclusion D₂.φ)
      (Limits.pullback.fst D₁.p g ≫ α.eX.hom) := by
    refine (D₂.isPullback_pullback g).of_iso (Iso.refl _) (Iso.refl _) eX.symm (Iso.refl _)
      ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · change Limits.pullback.fst D₂.p g ≫ 𝟙 D₂.X = eX.inv ≫ Limits.pullback.fst D₁.p g ≫ α.eX.hom
      rw [Category.comp_id]
      exact (Iso.eq_inv_comp eX).mpr heX_fst
  let eD : zeroScheme (D₁.pullback g).φ ≅ zeroScheme (D₂.pullback g).φ :=
    IsPullback.isoIsPullback _ _ hpb1 hpb2
  have hi : eD.hom ≫ zeroInclusion (D₂.pullback g).φ =
      zeroInclusion (D₁.pullback g).φ ≫ eX.hom := by
    have h : eD.hom ≫ zeroInclusion (D₂.pullback g).φ ≫ eX.inv =
        zeroInclusion (D₁.pullback g).φ :=
      IsPullback.isoIsPullback_hom_snd _ _ hpb1 hpb2
    rw [← h]
    simp [Category.assoc]
  exact
    { eX := eX
      hp := heX_snd
      eD := eD
      hi := hi }

end CartierZeroDivisorObj

/-! ## 4. Genuine `Scheme.{u}`-Indexed `PseudoFunctorialDivisorRule` -/

/-- Every representable functor `yoneda.obj S₀` is its own coarse moduli space. -/
def coarseModuliSpaceYoneda {Base : Type*} [Category Base] (S₀ : Base) :
    CoarseModuliSpace (yoneda.obj S₀) where
  space := S₀
  classify := 𝟙 (yoneda.obj S₀)
  factor N η := by
    refine ⟨yonedaEquiv η, ?_, ?_⟩
    · dsimp only
      rw [Category.id_comp]
      exact yonedaEquiv.symm_apply_apply η
    · intro ρ hρ
      rw [Category.id_comp] at hρ
      apply yoneda.map_injective
      ext X f
      have hf := congrArg (fun τ : yoneda.obj S₀ ⟶ yoneda.obj N => τ.app X f) hρ
      have hsymm :=
        congrArg (fun τ : yoneda.obj S₀ ⟶ yoneda.obj N => τ.app X f)
          (yonedaEquiv.symm_apply_apply η)
      exact hf.trans hsymm.symm

/-- **Universal Cartier zero-locus rule on `Base := Scheme.{u}`**:
for any fixed base scheme `S₀ : Scheme.{u}` and any relative effective Cartier zero-locus
divisor `D₀ : CartierZeroDivisorObj S₀`, pulling back `D₀` along `x : S ⟶ S₀` gives a
genuine `Scheme.{u}`-indexed `PseudoFunctorialDivisorRule` with
- `Base := Scheme.{u}` (`Type (u + 1)`, `Category.{u}`),
- `F = S' = yoneda.obj S₀ : Scheme.{u}ᵒᵖ ⥤ Type u`,
- `Div := CartierZeroDivisorObj : Scheme.{u} → Type (u + 1)`,
- `DivIso := CartierZeroDivisorIso` (`Type u`).

This directly resolves the universe and strict-equality obstructions documented in
`BirkarProblem6/Rules/CartierZeroRule.lean` lines 60–90. -/
def cartierZeroRuleOfUniversal {S₀ : Scheme.{u}} (D₀ : CartierZeroDivisorObj S₀) :
    PseudoFunctorialDivisorRule.{u + 1, u, u, u + 1, u}
      (yoneda.obj S₀) (yoneda.obj S₀) CartierZeroDivisorObj where
  DivIso := CartierZeroDivisorIso
  divIsoRefl := CartierZeroDivisorIso.refl
  divIsoSymm := CartierZeroDivisorIso.symm
  divIsoTrans := CartierZeroDivisorIso.trans
  divPullback g D := D.pullback g
  divPullbackId := CartierZeroDivisorObj.pullbackIdIso
  divPullbackComp := CartierZeroDivisorObj.pullbackCompIso
  divPullbackMapIso := by
    intro S T g D₁ D₂ α
    exact CartierZeroDivisorObj.pullbackMapIso g α
  smmObj x D := Nonempty (CartierZeroDivisorIso D (D₀.pullback x))
  smmObj_of_iso := by
    intro S x D₁ D₂ α ⟨β⟩
    exact ⟨α.symm.trans β⟩
  toSMM x _ _ := x
  toSMM_congr := by
    intro S x D₁ D₂ _ _ _
    rfl
  toSMM_map := by
    intro S T g x D _ _
    rfl
  assign S x := D₀.pullback x
  assign_smm S x := ⟨CartierZeroDivisorIso.refl (D₀.pullback x)⟩
  assign_baseChange g x := D₀.pullbackCompIso g x

/-- The induced natural transformation of `cartierZeroRuleOfUniversal D₀` is the identity. -/
theorem cartierZeroRuleOfUniversal_toNatTrans {S₀ : Scheme.{u}}
    (D₀ : CartierZeroDivisorObj S₀) :
    (cartierZeroRuleOfUniversal D₀).toNatTrans = 𝟙 (yoneda.obj S₀) :=
  rfl

/-- Applying `Core.pseudo_moduli_morphism_exists_unique` to `cartierZeroRuleOfUniversal D₀`. -/
theorem cartierZeroRuleOfUniversal_moduli_morphism {S₀ : Scheme.{u}}
    (D₀ : CartierZeroDivisorObj S₀) :
    ∃! ρ : S₀ ⟶ S₀,
      (coarseModuliSpaceYoneda S₀).classify ≫ yoneda.map ρ =
        (cartierZeroRuleOfUniversal D₀).toNatTrans ≫ (coarseModuliSpaceYoneda S₀).classify :=
  pseudo_moduli_morphism_exists_unique
    (cartierZeroRuleOfUniversal D₀)
    (coarseModuliSpaceYoneda S₀)
    (coarseModuliSpaceYoneda S₀)

/-! ## 5. Concrete Weierstrass Branch and Discriminant Cartier Divisors -/

/-- The integer coefficient ring lifted to universe `u`. -/
abbrev ZUniv : Type u := ULift.{u} ℤ

/-- The universal short Weierstrass coefficient ring `ℤ[f, g]` in universe `u`,
with `f = X 0` and `g = X 1`. -/
abbrev weierstrassCoeffRing : Type u := MvPolynomial (Fin 2) ZUniv.{u}

/-- The affine parameter scheme `S_W = Spec ℤ[f, g]` of short Weierstrass pairs `(f, g)`. -/
abbrev weierstrassParamScheme : Scheme.{u} := Spec (CommRingCat.of weierstrassCoeffRing.{u})

/-- The affine parameter scheme `S_Δ = Spec ℤ[t]` carrying a single discriminant section. -/
abbrev discriminantParamScheme : Scheme.{u} := Spec (CommRingCat.of (Polynomial ZUniv.{u}))

/-- The universal short Weierstrass discriminant `Δ(f, g) = 4 f³ + 27 g² ∈ ℤ[f, g]`. -/
def weierstrassDiscriminantUniv : weierstrassCoeffRing.{u} :=
  4 * MvPolynomial.X 0 ^ 3 + 27 * MvPolynomial.X 1 ^ 2

/-- The ring homomorphism `ℤ[t] →+* ℤ[f, g]` sending `t ↦ 4 f³ + 27 g²`. -/
def weierstrassDiscriminantRingHom :
    Polynomial ZUniv.{u} →+* weierstrassCoeffRing.{u} :=
  Polynomial.eval₂RingHom MvPolynomial.C weierstrassDiscriminantUniv.{u}

/-- The moduli morphism `S_W = Spec ℤ[f, g] ⟶ S_Δ = Spec ℤ[t]` sending `(f, g) ↦ Δ(f, g)`. -/
def weierstrassDiscriminantHom :
    weierstrassParamScheme.{u} ⟶ discriminantParamScheme.{u} :=
  Spec.map (CommRingCat.ofHom weierstrassDiscriminantRingHom.{u})

/-- The universal short Weierstrass cubic `x³ + f x + g ∈ (ℤ[f, g])[x]`. -/
def weierstrassCubicPoly : Polynomial weierstrassCoeffRing.{u} :=
  Polynomial.X ^ 3 +
    Polynomial.C (MvPolynomial.X 0) * Polynomial.X +
    Polynomial.C (MvPolynomial.X 1)

/-- `weierstrassCubicPoly` is monic of degree 3. -/
theorem weierstrassCubicPoly_monic : weierstrassCubicPoly.{u}.Monic := by
  have hdeg : (Polynomial.C (MvPolynomial.X 0 : weierstrassCoeffRing.{u}) * Polynomial.X +
      Polynomial.C (MvPolynomial.X 1 : weierstrassCoeffRing.{u})).degree < ((3 : ℕ) : WithBot ℕ) := by
    calc
      (Polynomial.C (MvPolynomial.X 0 : weierstrassCoeffRing.{u}) * Polynomial.X +
          Polynomial.C (MvPolynomial.X 1 : weierstrassCoeffRing.{u})).degree
          ≤ max (Polynomial.C (MvPolynomial.X 0 : weierstrassCoeffRing.{u}) * Polynomial.X).degree
              (Polynomial.C (MvPolynomial.X 1 : weierstrassCoeffRing.{u})).degree :=
            Polynomial.degree_add_le _ _
      _ ≤ max (1 : WithBot ℕ) 0 := by
            apply max_le_max
            · calc
                (Polynomial.C (MvPolynomial.X 0 : weierstrassCoeffRing.{u}) * Polynomial.X).degree
                    ≤ (Polynomial.C (MvPolynomial.X 0 : weierstrassCoeffRing.{u})).degree +
                        (Polynomial.X : Polynomial weierstrassCoeffRing.{u}).degree :=
                      Polynomial.degree_mul_le _ _
                _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le Polynomial.degree_X_le
                _ = 1 := by simp
            · exact Polynomial.degree_C_le
      _ < ((3 : ℕ) : WithBot ℕ) := by decide
  have hrewrite : weierstrassCubicPoly.{u} =
      Polynomial.X ^ 3 +
        (Polynomial.C (MvPolynomial.X 0) * Polynomial.X + Polynomial.C (MvPolynomial.X 1)) := by
    unfold weierstrassCubicPoly; ring
  rw [hrewrite]
  exact Polynomial.monic_X_pow_add hdeg

/-- `weierstrassCubicPoly` is nonzero and hence a non-zerodivisor (`IsSMulRegular`). -/
theorem weierstrassCubicPoly_isSMulRegular :
    IsSMulRegular (Polynomial weierstrassCoeffRing.{u}) weierstrassCubicPoly.{u} := by
  have : IsDomain ZUniv.{u} := ULift.ringEquiv.toMulEquiv.isDomain ℤ
  have : IsDomain (Polynomial weierstrassCoeffRing.{u}) := inferInstance
  exact IsSMulRegular.of_ne_zero weierstrassCubicPoly_monic.{u}.ne_zero

/-- `weierstrassDiscriminantUniv` relates to Mathlib's `WeierstrassCurve.Δ` by the factor `-16`. -/
theorem weierstrassDiscriminantUniv_short_Δ :
    (WeierstrassCurve.mk (0 : weierstrassCoeffRing.{u}) 0 0
      (MvPolynomial.X 0) (MvPolynomial.X 1)).Δ = -16 * weierstrassDiscriminantUniv.{u} := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, weierstrassDiscriminantUniv]
  ring

/-- Any monic polynomial `f ∈ R[x]` gives a flat quotient `R[x] ⧸ ⟨f⟩` over `R`. -/
private theorem isFlat_monicQuotient {R : Type u} [CommRing R]
    (f : Polynomial R) (hf : f.Monic) :
    RingHom.Flat (algebraMap R (AdjoinRoot f)) := by
  have : Module.Free R (AdjoinRoot f) :=
    Module.Free.of_basis (AdjoinRoot.powerBasis' hf).basis
  exact RingHom.flat_algebraMap_iff.mpr Module.Flat.of_free

/-- Helper packaging a monic polynomial over a bundled `CommRingCat.{u}` into a
`CartierZeroDivisorObj` (avoiding quotient typeclass diamonds on nested polynomial rings). -/
def monicPolyCartierDivisorObj {R : CommRingCat.{u}}
    (f : Polynomial R) (hf : f.Monic) (hreg : IsSMulRegular (Polynomial R) f) :
    CartierZeroDivisorObj (Spec R) :=
  let A : CommRingCat.{u} := CommRingCat.of (Polynomial R)
  let ρ : R ⟶ A := CommRingCat.ofHom Polynomial.C
  have hflat : RingHom.Flat ((Ideal.Quotient.mk (Ideal.span ({f} : Set A))).comp ρ.hom) := by
    have h1 : RingHom.Flat (algebraMap R (AdjoinRoot f)) := isFlat_monicQuotient f hf
    have heq :
        ((Ideal.Quotient.mk (Ideal.span ({f} : Set A))).comp ρ.hom) =
          algebraMap R (AdjoinRoot f) := by
      ext r
      rfl
    exact heq ▸ h1
  CartierZeroDivisorObj.ofIsRelativeEffectiveCartier
    (Spec.map ρ)
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({f} : Set A)))))
    (isRelativeEffectiveCartier_principalQuotient ρ f hreg hflat)

/-- Because `weierstrassCubicPoly` is monic, the quotient ring
`ℤ[f, g][x] / (x³ + f x + g)` is free (of rank 3) and hence flat over `ℤ[f, g]`. -/
theorem weierstrassCubicPoly_quotient_flat :
    RingHom.Flat (algebraMap weierstrassCoeffRing.{u} (AdjoinRoot weierstrassCubicPoly.{u})) := by
  let R : CommRingCat.{u} := CommRingCat.of weierstrassCoeffRing.{u}
  exact isFlat_monicQuotient (R := R) weierstrassCubicPoly.{u} weierstrassCubicPoly_monic.{u}

/-- The universal Weierstrass cubic branch divisor
`Z(x³ + f x + g) ↪ 𝔸¹_{S_W} ⟶ S_W`, proven to be a genuine
`IsRelativeEffectiveCartier` divisor. -/
def weierstrassCubicDivisorObj : CartierZeroDivisorObj weierstrassParamScheme.{u} :=
  monicPolyCartierDivisorObj (R := CommRingCat.of weierstrassCoeffRing.{u})
    weierstrassCubicPoly.{u}
    weierstrassCubicPoly_monic.{u}
    weierstrassCubicPoly_isSMulRegular.{u}

/-- **Concrete `Scheme.{u}`-indexed `PseudoFunctorialDivisorRule` with `F ≠ S'`**:
- `Base := Scheme.{u}` (arbitrary schemes, NOT `CommRingCat.{0}`!),
- `F := yoneda.obj weierstrassParamScheme` (short Weierstrass pairs `(f, g) ∈ Γ(S, ⊤)²`),
- `S' := yoneda.obj discriminantParamScheme` (discriminant sections `Δ ∈ Γ(S, ⊤)`),
- `Div := CartierZeroDivisorObj : Scheme.{u} → Type (u + 1)`,
- `assign S (f, g)` is the actual relative effective Cartier branch divisor
  `Z(x³ + f x + g) ↪ 𝔸¹_S ⟶ S` (obtained by base-changing `weierstrassCubicDivisorObj`),
- `toSMM` sends `(f, g)` to `Δ(f, g) = 4 f³ + 27 g²` (`weierstrassDiscriminantHom`),
- `assign_baseChange` holds up to canonical isomorphism via `CartierZeroDivisorObj.pullbackCompIso`. -/
def weierstrassCubicRule :
    PseudoFunctorialDivisorRule.{u + 1, u, u, u + 1, u}
      (yoneda.obj weierstrassParamScheme.{u})
      (yoneda.obj discriminantParamScheme.{u})
      CartierZeroDivisorObj where
  DivIso := CartierZeroDivisorIso
  divIsoRefl := CartierZeroDivisorIso.refl
  divIsoSymm := CartierZeroDivisorIso.symm
  divIsoTrans := CartierZeroDivisorIso.trans
  divPullback g D := D.pullback g
  divPullbackId := CartierZeroDivisorObj.pullbackIdIso
  divPullbackComp := CartierZeroDivisorObj.pullbackCompIso
  divPullbackMapIso := by
    intro S T g D₁ D₂ α
    exact CartierZeroDivisorObj.pullbackMapIso g α
  smmObj x D := Nonempty (CartierZeroDivisorIso D (weierstrassCubicDivisorObj.pullback x))
  smmObj_of_iso := by
    intro S x D₁ D₂ α ⟨β⟩
    exact ⟨α.symm.trans β⟩
  toSMM x _ _ := x ≫ weierstrassDiscriminantHom.{u}
  toSMM_congr := by
    intro S x D₁ D₂ _ _ _
    rfl
  toSMM_map := by
    intro S T g x D _ _
    change g ≫ (x ≫ weierstrassDiscriminantHom.{u}) =
      (g ≫ x) ≫ weierstrassDiscriminantHom.{u}
    exact (Category.assoc _ _ _).symm
  assign S x := weierstrassCubicDivisorObj.pullback x
  assign_smm S x := ⟨CartierZeroDivisorIso.refl (weierstrassCubicDivisorObj.pullback x)⟩
  assign_baseChange g x := weierstrassCubicDivisorObj.pullbackCompIso g x

/-- The induced natural transformation of `weierstrassCubicRule` is literally
`yoneda.map weierstrassDiscriminantHom` (sending `(f, g) ↦ 4 f³ + 27 g²`). -/
theorem weierstrassCubicRule_toNatTrans :
    weierstrassCubicRule.{u}.toNatTrans = yoneda.map weierstrassDiscriminantHom.{u} :=
  rfl

/-- Applying `Core.pseudo_moduli_morphism_exists_unique` to `weierstrassCubicRule`
yields a unique moduli morphism `M_W ⟶ M_Δ` (witnessed by `weierstrassDiscriminantHom`). -/
theorem weierstrassCubicRule_moduli_morphism :
    ∃! ρ : weierstrassParamScheme.{u} ⟶ discriminantParamScheme.{u},
      (coarseModuliSpaceYoneda weierstrassParamScheme.{u}).classify ≫ yoneda.map ρ =
        weierstrassCubicRule.{u}.toNatTrans ≫
          (coarseModuliSpaceYoneda discriminantParamScheme.{u}).classify :=
  pseudo_moduli_morphism_exists_unique
    weierstrassCubicRule.{u}
    (coarseModuliSpaceYoneda weierstrassParamScheme.{u})
    (coarseModuliSpaceYoneda discriminantParamScheme.{u})

/-! ## 6. Universal Weierstrass Discriminant Divisor `Z(4 f³ + 27 g²) ↪ 𝔸²_ℤ ⟶ Spec ℤ` -/

/-- `Δ₀ = 4 f³ + 27 g²` in `ℤ[f, g]` (universe 0). -/
private def Δ₀ : MvPolynomial (Fin 2) ℤ :=
  4 * MvPolynomial.X 0 ^ 3 + 27 * MvPolynomial.X 1 ^ 2

private theorem Δ₀_map_zmod_ne_zero (p : ℕ) (hp : p.Prime) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) Δ₀ ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  by_cases h2 : p = 2
  · subst h2
    have he := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ZMod 2)) h
    simp [Δ₀, map_add, map_mul, map_pow] at he
    have hdvd : 2 ∣ 27 := (ZMod.natCast_eq_zero_iff 27 2).mp (by simpa using he)
    omega
  · have he := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ZMod p)) h
    simp [Δ₀, map_add, map_mul, map_pow] at he
    have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using he)
    have hdvd2 : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using hdvd : p ∣ 2 ^ 2)
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd2
    exact h2 this

private theorem Δ₀_int_dvd_of_mul (p : ℕ) (hp : p.Prime)
    (q : MvPolynomial (Fin 2) ℤ)
    (hmul : MvPolynomial.map (Int.castRingHom (ZMod p)) (Δ₀ * q) = 0) :
    ∃ q' : MvPolynomial (Fin 2) ℤ, q = (p : ℤ) • q' := by
  have : Fact p.Prime := ⟨hp⟩
  rw [map_mul] at hmul
  have hq0 : MvPolynomial.map (Int.castRingHom (ZMod p)) q = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (Δ₀_map_zmod_ne_zero p hp)
  have hdvd_coeff : ∀ s : Fin 2 →₀ ℕ, (p : ℤ) ∣ q.coeff s := by
    intro s
    have hs := congrArg (fun r : MvPolynomial (Fin 2) (ZMod p) => r.coeff s) hq0
    rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at hs
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (q.coeff s) p).mp hs
  let q' : MvPolynomial (Fin 2) ℤ :=
    AddMonoidAlgebra.ofCoeff <| Finsupp.onFinset q.support (fun s => q.coeff s / (p : ℤ)) (by
      intro s hs
      rw [MvPolynomial.mem_support_iff]
      intro hc
      exact hs (by simp [hc]))
  refine ⟨q', ?_⟩
  ext s
  have hsc : q'.coeff s = q.coeff s / (p : ℤ) := rfl
  rw [MvPolynomial.coeff_smul, smul_eq_mul, hsc]
  exact (Int.mul_ediv_cancel' (hdvd_coeff s)).symm

private theorem Δ₀_quotient_isTorsionFree_aux :
    ∀ (k : ℕ) (n : ℤ), n.natAbs = k → n ≠ 0 →
      ∀ (f : MvPolynomial (Fin 2) ℤ),
        n • f ∈ Ideal.span ({Δ₀} : Set (MvPolynomial (Fin 2) ℤ)) →
          f ∈ Ideal.span ({Δ₀} : Set (MvPolynomial (Fin 2) ℤ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n hk hn f hmem
    by_cases h1 : k = 1
    · have hu : IsUnit n := Int.isUnit_iff.mpr (by omega)
      obtain ⟨u, rfl⟩ := hu
      have hmul :=
        (Ideal.span ({Δ₀} : Set (MvPolynomial (Fin 2) ℤ))).mul_mem_left
          (MvPolynomial.C (↑u⁻¹ : ℤ)) hmem
      have heq : MvPolynomial.C (↑u⁻¹ : ℤ) * ((u : ℤ) • f) = f := by
        rw [zsmul_eq_mul, ← mul_assoc,
          ← map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 2) ℤ) (u : ℤ), ← map_mul]
        simp
      rwa [heq] at hmul
    · have hne1 : n.natAbs ≠ 1 := by omega
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hmem
      have hpn : (p : ℤ) ∣ n := Int.natCast_dvd.mpr hpdvd
      obtain ⟨m, rfl⟩ := hpn
      have hm_ne : m ≠ 0 := by intro hm; subst hm; simp at hn
      have hmul : MvPolynomial.map (Int.castRingHom (ZMod p)) (Δ₀ * q) = 0 := by
        have h' : Δ₀ * q = (p : ℤ) • (m • f) := by
          rw [mul_comm Δ₀ q, hq, mul_smul]
        rw [h', Algebra.smul_def]
        have hmap_p : MvPolynomial.map (Int.castRingHom (ZMod p))
            (MvPolynomial.C (p : ℤ) : MvPolynomial (Fin 2) ℤ) = 0 := by
          simp
        change MvPolynomial.map (Int.castRingHom (ZMod p))
          (MvPolynomial.C (p : ℤ) * (m • f)) = 0
        rw [map_mul, hmap_p, zero_mul]
      obtain ⟨q', hq'⟩ := Δ₀_int_dvd_of_mul p hp q hmul
      have hred : q' * Δ₀ = m • f := by
        have hp_ne : (MvPolynomial.C (p : ℤ) : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
          intro hz
          have := congrArg (MvPolynomial.eval 0) hz
          simp at this
          exact hp.ne_zero this
        apply mul_left_cancel₀ hp_ne
        calc
          MvPolynomial.C (p : ℤ) * (q' * Δ₀)
              = ((p : ℤ) • q') * Δ₀ := by
                  simp [zsmul_eq_mul, mul_assoc, mul_left_comm]
          _ = q * Δ₀ := by rw [← hq']
          _ = ((p : ℤ) * m) • f := hq
          _ = MvPolynomial.C (p : ℤ) * (m • f) := by
                simp [zsmul_eq_mul, mul_assoc]
      have hm_lt : m.natAbs < k := by
        rw [← hk, Int.natAbs_mul, Int.natAbs_natCast]
        have hp2 : 2 ≤ p := hp.two_le
        have hm1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm_ne
        nlinarith
      exact ih m.natAbs hm_lt m rfl hm_ne f (Ideal.mem_span_singleton'.mpr ⟨q', hred⟩)

/-- Over `ℤ` (universe 0), `ℤ[f, g] / (4 f³ + 27 g²)` is torsion-free and hence flat over `ℤ`. -/
private theorem isFlat_int_quotient_Δ₀ :
    RingHom.Flat
      ((Ideal.Quotient.mk (Ideal.span ({Δ₀} : Set (MvPolynomial (Fin 2) ℤ)))).comp
        (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 2) ℤ)) := by
  let I₀ : Ideal (MvPolynomial (Fin 2) ℤ) := Ideal.span ({Δ₀} : Set (MvPolynomial (Fin 2) ℤ))
  have htf : Module.IsTorsionFree ℤ (MvPolynomial (Fin 2) ℤ ⧸ I₀) := by
    refine ⟨?_⟩
    intro n hn a b hab
    have hn0 : n ≠ 0 := by
      intro h
      subst h
      have h01 : (0 : ℤ) * 1 = (0 : ℤ) * 0 := by simp
      exact one_ne_zero (hn.left h01)
    induction a using Quotient.ind with
    | _ f =>
      induction b using Quotient.ind with
      | _ g =>
        have hsub : n • (f - g) ∈ I₀ := by
          have h0 : Ideal.Quotient.mk I₀ (n • (f - g)) = 0 := by
            have := sub_eq_zero.mpr hab
            change n • Ideal.Quotient.mk I₀ f - n • Ideal.Quotient.mk I₀ g = 0 at this
            rw [← smul_sub, ← map_sub, ← map_zsmul] at this
            exact this
          exact Ideal.Quotient.eq_zero_iff_mem.mp h0
        exact Ideal.Quotient.eq.mpr
          (Δ₀_quotient_isTorsionFree_aux n.natAbs n rfl hn0 (f - g) hsub)
  have hflat : Module.Flat ℤ (MvPolynomial (Fin 2) ℤ ⧸ I₀) := inferInstance
  have heq :
      ((Ideal.Quotient.mk I₀).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 2) ℤ)) =
        algebraMap ℤ (MvPolynomial (Fin 2) ℤ ⧸ I₀) := by
    ext n
    change Ideal.Quotient.mk I₀ (MvPolynomial.C n) = (n : MvPolynomial (Fin 2) ℤ ⧸ I₀)
    simp
  rw [heq]
  exact RingHom.flat_algebraMap_iff.mpr hflat

/-- The quotient `ℤ[f, g] / (4 f³ + 27 g²)` is torsion-free over `ℤ`, hence flat over `ℤ`. -/
theorem weierstrassDiscriminantUniv_quotient_flat :
    @RingHom.Flat ZUniv.{u}
      (weierstrassCoeffRing.{u} ⧸
        Ideal.span ({weierstrassDiscriminantUniv.{u}} : Set weierstrassCoeffRing.{u}))
      inferInstance inferInstance
      ((Ideal.Quotient.mk (Ideal.span ({weierstrassDiscriminantUniv.{u}} :
        Set weierstrassCoeffRing.{u}))).comp
        (MvPolynomial.C : ZUniv.{u} →+* weierstrassCoeffRing.{u})) := by
  let I₀ : Ideal (MvPolynomial (Fin 2) ℤ) := Ideal.span ({Δ₀} : Set (MvPolynomial (Fin 2) ℤ))
  let I : Ideal weierstrassCoeffRing.{u} :=
    Ideal.span ({weierstrassDiscriminantUniv.{u}} : Set weierstrassCoeffRing.{u})
  let φ₀ : ℤ →+* (MvPolynomial (Fin 2) ℤ ⧸ I₀) :=
    (Ideal.Quotient.mk I₀).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 2) ℤ)
  let eInt : ZUniv.{u} ≃+* ℤ := ULift.ringEquiv (R := ℤ)
  let eRing : MvPolynomial (Fin 2) ℤ ≃+* weierstrassCoeffRing.{u} :=
    MvPolynomial.mapEquiv (Fin 2) eInt.symm
  have heΔ : eRing Δ₀ = weierstrassDiscriminantUniv.{u} := by
    simp [eRing, Δ₀, weierstrassDiscriminantUniv, map_add, map_mul, map_pow, map_ofNat]
  have hmap_ideal : I₀.map eRing.toRingHom = I := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span ({eRing Δ₀} : Set weierstrassCoeffRing.{u}) = I
    rw [heΔ]
  let eQ : (MvPolynomial (Fin 2) ℤ ⧸ I₀) ≃+* (weierstrassCoeffRing.{u} ⧸ I) :=
    Ideal.quotientEquiv I₀ I eRing hmap_ideal.symm
  have hcomp :
      ((Ideal.Quotient.mk I).comp (MvPolynomial.C : ZUniv.{u} →+* weierstrassCoeffRing.{u})) =
        eQ.toRingHom.comp (φ₀.comp eInt.toRingHom) := by
    ext ⟨n⟩
    change Ideal.Quotient.mk I (MvPolynomial.C (ULift.up n)) =
      Ideal.Quotient.mk I (eRing (MvPolynomial.C n))
    rw [show (ULift.up n : ZUniv.{u}) = (n : ZUniv.{u}) by rfl]
    simp [eRing, eInt, map_intCast]
  rw [hcomp]
  exact RingHom.Flat.comp
    (RingHom.Flat.comp (RingHom.Flat.of_bijective eInt.bijective) isFlat_int_quotient_Δ₀)
    (RingHom.Flat.of_bijective eQ.bijective)

/-- Nonvanishing witness: `f = 1, g = 1` are nonzero and `Δ(1, 1) = 31 ≠ 0`; hence
`weierstrassDiscriminantUniv` is nonzero and regular (`IsSMulRegular`). -/
theorem weierstrassDiscriminantUniv_isSMulRegular :
    (MvPolynomial.X 0 : weierstrassCoeffRing.{u}) ≠ 0 ∧
    (MvPolynomial.X 1 : weierstrassCoeffRing.{u}) ≠ 0 ∧
    weierstrassDiscriminantUniv.{u} ≠ 0 ∧
    IsSMulRegular weierstrassCoeffRing.{u} weierstrassDiscriminantUniv.{u} := by
  have : IsDomain ZUniv.{u} := ULift.ringEquiv.toMulEquiv.isDomain ℤ
  have : IsDomain weierstrassCoeffRing.{u} := inferInstance
  have hX0 : (MvPolynomial.X 0 : weierstrassCoeffRing.{u}) ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ZUniv.{u})) h
    simp at this
  have hX1 : (MvPolynomial.X 1 : weierstrassCoeffRing.{u}) ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ZUniv.{u})) h
    simp at this
  have hΔ : weierstrassDiscriminantUniv.{u} ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval (![1, 1] : Fin 2 → ZUniv.{u})) h
    simp [weierstrassDiscriminantUniv, map_add, map_mul, map_pow] at this
    exact (by decide : (31 : ℤ) ≠ 0) (congrArg ULift.down this)
  exact ⟨hX0, hX1, hΔ, IsSMulRegular.of_ne_zero hΔ⟩

/-- **The universal Weierstrass discriminant divisor**
`Z(4 f³ + 27 g²) ↪ Spec (ℤ[f, g]) ⟶ Spec ℤ`, proven to be a genuine Aglib
`IsRelativeEffectiveCartier` divisor over `Spec ℤ`. -/
def weierstrassDiscriminantDivisorObj :
    CartierZeroDivisorObj (Spec (CommRingCat.of ZUniv.{u})) :=
  let ρ : CommRingCat.of ZUniv.{u} ⟶ CommRingCat.of weierstrassCoeffRing.{u} :=
    CommRingCat.ofHom MvPolynomial.C
  let q : CommRingCat.of weierstrassCoeffRing.{u} ⟶
      CommRingCat.of (weierstrassCoeffRing.{u} ⧸
        Ideal.span ({weierstrassDiscriminantUniv.{u}} : Set weierstrassCoeffRing.{u})) :=
    CommRingCat.ofHom (Ideal.Quotient.mk _)
  CartierZeroDivisorObj.ofIsRelativeEffectiveCartier (Spec.map ρ) (Spec.map q)
    (isRelativeEffectiveCartier_principalQuotient ρ
      weierstrassDiscriminantUniv.{u}
      weierstrassDiscriminantUniv_isSMulRegular.{u}.2.2.2
      weierstrassDiscriminantUniv_quotient_flat.{u})

/-- Base change of the universal Weierstrass discriminant divisor to ANY field `k`
(of arbitrary characteristic, including `2` and `3`) is again a genuine relative
effective Cartier divisor over `Spec k`. -/
def weierstrassDiscriminantFiberObj (k : Type u) [Field k] :
    CartierZeroDivisorObj (Spec (CommRingCat.of k)) :=
  weierstrassDiscriminantDivisorObj.{u}.pullback
    (Spec.map (CommRingCat.ofHom ((Int.castRingHom k).comp (ULift.ringEquiv (R := ℤ)).toRingHom)))

end BirkarProblem6.Rules

end

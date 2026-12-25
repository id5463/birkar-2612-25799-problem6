import Mathlib
import Aglib.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.BaseChange
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.InfinityChart
import Aglib.AlgebraicGeometry.IdealSheaf.BaseChange.OpenRestriction
import Aglib.AlgebraicGeometry.IdealSheaf.Cartier.FlatComap
import Aglib.AlgebraicGeometry.IdealSheaf.Cartier.Product
import Aglib.AlgebraicGeometry.IdealSheaf.Colon
import Aglib.AlgebraicGeometry.IdealSheaf.Comap
import Aglib.AlgebraicGeometry.IdealSheaf.EmptySubscheme
import Aglib.AlgebraicGeometry.IdealSheaf.LocallyClosed
import Aglib.AlgebraicGeometry.Modules.Invertible.Affine
import Aglib.AlgebraicGeometry.Modules.Invertible.Power.UnitPower
import BirkarProblem6.Core.WeierstrassSectionDiscriminantRule
import BirkarProblem6.Rules.CartierDivisorRuleInstance
import BirkarProblem6.Rules.CartierZeroDivisorSum
import BirkarProblem6.Rules.WeierstrassInfinitySectionDivisor
import BirkarProblem6.Rules.WeierstrassInfinitySectionRule
import BirkarProblem6.Rules.WeierstrassSectionDiscriminantRuleFull
import BirkarProblem6.Rules.WeierstrassUnconditional
import BirkarProblem6.StringTheory.WeierstrassHigherDim

/-!
# Common-Ambient `k σ + m π^* Δ` and Corrected Coefficient-Point Pullback (§8.3)

Addresses §8.3 (`subsec:open-common-ambient`) of the manuscript:

1. **Unconditional linear combinations `k D₁ + m D₂` on a common ambient scheme `X` over
   `q : X ⟶ S`:**
   - `isRelativeEffectiveCartier_top`: the empty closed subscheme `(⊤ : X.IdealSheafData).subschemeι`
     (the zero divisor) is a relative effective Cartier divisor over any `q : X ⟶ S`.
   - `isRelativeEffectiveCartier_ideal_mul`, `isRelativeEffectiveCartier_ideal_pow`,
     `isRelativeEffectiveCartier_pow`, and `isRelativeEffectiveCartier_mul_pow`: building on
     `isRelativeEffectiveCartier_ker_mul'`, `(i₁.ker ^ k * i₂.ker ^ m).subschemeι` is
     unconditionally a relative effective Cartier divisor over `q` for all `k, m : ℕ`.
   - `commonAmbientLinearCombObj`: packages `(i₁.ker ^ k * i₂.ker ^ m).subschemeι` into a single
     `CartierZeroDivisorObj S` (discharging quasi-coherence automatically from
     `lineBundle_isQuasicoherent`).
   - `linearComb_scaling_and_ample_iff`: links `N = k σ + m π^* Δ` to `c' = 1 / k`, `c = m / k`,
     and the ampleness condition `0 < k ∧ k < 12 * m` via `Core.sectionRule_ample_iff`.
   - `isRelativeEffectiveCartier_comap_of_flat`: flat pullback of a relative effective Cartier
     divisor on `S ⟶ T` along a flat `f : X ⟶ S` is a relative effective Cartier divisor on `X`
     over `f ≫ q : X ⟶ T`.

2. **Corrected coefficient-point pullback of `Δ`:**
   - In `weierstrassSectionDiscriminantRuleFull`, the 4th component pulled back along
     `x ≫ weierstrassCoeffStructure : S ⟶ Spec ℤ`, which forgets `(f_S, g_S)`
     (`weierstrassCoeffPoint_comp_structure`).
   - We define `weierstrassDiscIdealUniv` as the kernel ideal sheaf of
     `Z(4 f³ + 27 g²) ↪ weierstrassParamScheme = Spec ℤ[f, g]`, prove it is a relative effective
     Cartier divisor over `weierstrassCoeffStructure : Spec ℤ[f, g] ⟶ Spec ℤ`, and pull it back
     directly along `x : S ⟶ weierstrassParamScheme` (and along `π_S : X_S ⟶ S`).
   - `weierstrassDiscIdealUniv_comap_coeffPoint` proves explicitly that for `x` given by
     `(f_R, g_R) ∈ R²`, the pullback ideal sheaf on `Spec R` corresponds to
     `Ideal.span {4 * f_R ^ 3 + 27 * g_R ^ 2}`.
   - `weierstrassDiscIdealUniv_comap_ne_zero_vs_smooth` witnesses that `(0, 0)` and `(1, 0)` over
     `ULift ℤ` yield distinct pullback ideals despite inducing identical maps to `Spec ℤ`.

3. **Common-ambient `k σ + m π^* Δ` divisor objects and `PseudoFunctorialDivisorRule`s:**
   - On the full projective universal Weierstrass scheme
     `X_univ = WeierstrassCurve.Projective.scheme weierstrassUniversalCurve` over
     `S_W = weierstrassParamScheme` (and over `Spec ℤ`), both `σ_univ` and `π_univ^* Δ_univ` live
     on the **same** `X_univ` and are unconditionally relative effective Cartier divisors over
     `π_univ ≫ weierstrassCoeffStructure : X_univ ⟶ Spec ℤ`. Hence the single combined closed
     subscheme `weierstrassUnivCombIdeal k m = I_σ ^ k * I_{πΔ} ^ m` gives an unconditional
     `CartierZeroDivisorObj (Spec ℤ)` (`weierstrassUnivCombDivisorObj k m`).
   - `CommonAmbientSecDisc S` replaces the disjoint pair `SecDiscPair S` with a single combined
     ideal sheaf `Icomb = Iσ ^ k * (IΔBase.comap π) ^ m` on a common flat ambient family `π : X ⟶ S`
     with the corrected coefficient-point pullback `IΔBase`. It yields
     `weierstrassCommonAmbientRule k m` with `F = yoneda.obj weierstrassParamScheme`,
     `S' = yoneda.obj discriminantParamScheme`, and `toNatTrans = yoneda.map weierstrassDiscriminantHom`.
     Whenever `q : S ⟶ T` is flat and `IΔBase` is relative effective Cartier over `q`,
     `CommonAmbientSecDisc.toCartierZeroDivisorObj` packages `Icomb` into a single
     `CartierZeroDivisorObj T` over `π ≫ q`.
   - Over the smooth locus `weierstrassSmoothParamScheme = Spec (Localization.Away Δ_univ)`,
     `Δ` pulls back to `⊤` (the empty divisor), so `Icomb` is unconditionally a
     `CartierZeroDivisorObj` over `π_smooth : X_Δ≠0 ⟶ weierstrassSmoothParamScheme` itself, giving
     `weierstrassSmoothLocusCombRule k m` with `Div := CartierZeroDivisorObj`.

4. **Bridge to `StringTheory.WeierstrassHigherDim`:**
   - Identifies `weierstrassDiscIdealUniv.comap (weierstrassCoeffPoint f g)` with the discriminant
     locus kernel of `weierstrassDiscLocus_isPullback`, identifies its pullback along
     `weierstrassProj f g` with the total-space 7-brane kernel of `weierstrassTotal7Brane_isPullback`,
     and verifies base-change compatibility with `weierstrassScheme_isPullback`.

## Scope and remaining gaps

- The projective universal curve `X_univ = scheme weierstrassUniversalCurve` has relative dimension
  `d = 1` over `weierstrassParamScheme = Spec ℤ[f, g]`; `WeierstrassHigherDim.weierstrassScheme`
  provides the arbitrary-dimension affine hypersurface model `y² - x³ - f x - g = 0` over `Spec R`.
  Constructing the full global `d`-fold projective bundle `Proj(Sym(O_B ⊕ L² ⊕ L³))` over a
  general base `B` (such as `ℙ²`) together with its global section closed immersion and `π^* Δ`
  over `S × B` remains open.
- Over an arbitrary `x : S ⟶ weierstrassParamScheme`, `Z(Δ_S)` need not be a relative effective
  Cartier divisor over `S` itself (e.g. when `Δ_S = 0`), so `weierstrassCommonAmbientRule` works
  with `CommonAmbientSecDisc` and provides `toCartierZeroDivisorObj` whenever `IΔBase` is relative
  effective Cartier over a flat `q : S ⟶ T` (in particular over `Spec ℤ` for the universal family
  and over `S` itself on the smooth locus `weierstrassSmoothParamScheme`, where `Δ_S` is empty).
- Aligning `divPullback` / `DivIso` with Birkar's divisorial pullback and relative Mumford class
  group `MCl`, and upgrading `smmObj` from isomorphism-with-universal-assignment to the full
  stable-minimal-model geometric predicate, remain open.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Rules

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.Invertible
open BirkarProblem6.Core
open WeierstrassCurve.Projective

universe u

/-! ## 1. Ideal-Sheaf Isomorphisms and Unconditional `k D₁ + m D₂` -/

/-- Canonical isomorphism between the closed subschemes of two equal ideal sheaves. -/
def subschemeIsoOfEq {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I = J) :
    I.subscheme ≅ J.subscheme where
  hom := Scheme.IdealSheafData.inclusion h.ge
  inv := Scheme.IdealSheafData.inclusion h.le
  hom_inv_id := by simp
  inv_hom_id := by simp

@[reassoc (attr := simp)]
theorem subschemeIsoOfEq_hom_subschemeι {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I = J) :
    (subschemeIsoOfEq h).hom ≫ J.subschemeι = I.subschemeι := by
  simp [subschemeIsoOfEq]

/-- Transport `IsRelativeEffectiveCartier` across an equality of ideal sheaves. -/
theorem isRelativeEffectiveCartier_of_ideal_eq {X S : Scheme.{u}} (q : X ⟶ S)
    {I J : X.IdealSheafData} (hIJ : I = J) (hI : IsRelativeEffectiveCartier I.subschemeι q) :
    IsRelativeEffectiveCartier J.subschemeι q :=
  IsRelativeEffectiveCartier.of_iso (subschemeIsoOfEq hIJ.symm) (Iso.refl X) (Iso.refl S)
    (by simp) (by simp) hI

/-- Transfer `IsRelativeEffectiveCartier` from a closed immersion `i` to `i.ker.subschemeι`. -/
theorem isRelativeEffectiveCartier_ker {X S D : Scheme.{u}} (q : X ⟶ S)
    (i : D ⟶ X) [IsClosedImmersion i] (hi : IsRelativeEffectiveCartier i q) :
    IsRelativeEffectiveCartier i.ker.subschemeι q :=
  IsRelativeEffectiveCartier.of_iso (asIso i.toImage).symm (Iso.refl X) (Iso.refl S)
    (by
      change i.ker.subschemeι ≫ 𝟙 X = inv i.toImage ≫ i
      rw [Category.comp_id]
      have h : inv i.toImage ≫ (i.toImage ≫ i.ker.subschemeι) = inv i.toImage ≫ i :=
        congrArg (fun g => inv i.toImage ≫ g) i.toImage_imageι
      rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] at h
      exact h)
    (by simp) hi

/-- Any effective Cartier divisor has a quasi-coherent ideal module (via `lineBundle_isQuasicoherent`). -/
theorem idealModule_isQuasicoherent_of_isEffectiveCartier {X D : Scheme.{u}}
    {i : D ⟶ X} (hi : IsEffectiveCartier i) :
    (idealModule i).IsQuasicoherent :=
  lineBundle_isQuasicoherent ⟨idealModule i, hi.isLocallyRankOne⟩

/-- Package an ideal sheaf whose closed immersion is relative effective Cartier as a
`CartierZeroDivisorObj S`. -/
def cartierZeroDivisorObjOfIdeal {X S : Scheme.{u}} (q : X ⟶ S)
    (I : X.IdealSheafData) (hI : IsRelativeEffectiveCartier I.subschemeι q) :
    CartierZeroDivisorObj S :=
  letI : (idealModule I.subschemeι).IsQuasicoherent :=
    idealModule_isQuasicoherent_of_isEffectiveCartier hI.toIsEffectiveCartier
  CartierZeroDivisorObj.ofIsRelativeEffectiveCartier q I.subschemeι hI

/-- **The empty (zero) divisor is relative effective Cartier** over any morphism `q : X ⟶ S`. -/
theorem isRelativeEffectiveCartier_top {X S : Scheme.{u}} (q : X ⟶ S) :
    IsRelativeEffectiveCartier (⊤ : X.IdealSheafData).subschemeι q where
  isClosedImmersion := inferInstance
  isLocallyRankOne :=
    isLocallyRankOne_of_iso X
      (idealModuleEmptyIso (⊤ : X.IdealSheafData).subschemeι).symm
      (UnitPower.unitLineBundle X).property
  flat := CartierSumFlat.flat_subschemeι_comp_of_forall_exists ⊤ q fun _ x _ =>
    isEmptyElim x

/-- **Unconditional sum** of two relative effective Cartier ideal sheaves on the same ambient
scheme `X` over `q : X ⟶ S`. -/
theorem isRelativeEffectiveCartier_ideal_mul {X S : Scheme.{u}} (q : X ⟶ S)
    {I J : X.IdealSheafData}
    (hI : IsRelativeEffectiveCartier I.subschemeι q)
    (hJ : IsRelativeEffectiveCartier J.subschemeι q) :
    IsRelativeEffectiveCartier (I * J).subschemeι q := by
  have h := isRelativeEffectiveCartier_ker_mul' q I.subschemeι J.subschemeι hI hJ
  exact isRelativeEffectiveCartier_of_ideal_eq q
    (by rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]) h

/-- **Unconditional `k`-fold multiple** `I ^ k` of a relative effective Cartier ideal sheaf on
`X` over `q : X ⟶ S`, for every `k : ℕ` (including `k = 0` via `⊤`). -/
theorem isRelativeEffectiveCartier_ideal_pow {X S : Scheme.{u}} (q : X ⟶ S)
    (I : X.IdealSheafData) (hI : IsRelativeEffectiveCartier I.subschemeι q) :
    ∀ k : ℕ, IsRelativeEffectiveCartier (I ^ k).subschemeι q
  | 0 => isRelativeEffectiveCartier_of_ideal_eq q
      (by rw [pow_zero, Scheme.IdealSheafData.one_eq_top])
      (isRelativeEffectiveCartier_top q)
  | k + 1 => isRelativeEffectiveCartier_of_ideal_eq q (pow_succ I k).symm
      (isRelativeEffectiveCartier_ideal_mul q
        (isRelativeEffectiveCartier_ideal_pow q I hI k) hI)

/-- **Unconditional `k`-fold multiple** `(i.ker ^ k).subschemeι` of a relative effective Cartier
closed immersion `i : D ⟶ X` over `q : X ⟶ S`, for every `k : ℕ`. -/
theorem isRelativeEffectiveCartier_pow {X S D : Scheme.{u}} (q : X ⟶ S)
    (i : D ⟶ X) [IsClosedImmersion i] (hi : IsRelativeEffectiveCartier i q) (k : ℕ) :
    IsRelativeEffectiveCartier (i.ker ^ k).subschemeι q :=
  isRelativeEffectiveCartier_ideal_pow q i.ker (isRelativeEffectiveCartier_ker q i hi) k

/-- **Unconditional non-negative linear combination `k D₁ + m D₂`** on a common ambient scheme
`X` over `q : X ⟶ S`: `(i₁.ker ^ k * i₂.ker ^ m).subschemeι` is a relative effective Cartier
divisor for all `k, m : ℕ`. -/
theorem isRelativeEffectiveCartier_mul_pow {X S D₁ D₂ : Scheme.{u}} (q : X ⟶ S)
    (i₁ : D₁ ⟶ X) (i₂ : D₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (h₁ : IsRelativeEffectiveCartier i₁ q) (h₂ : IsRelativeEffectiveCartier i₂ q)
    (k m : ℕ) :
    IsRelativeEffectiveCartier (i₁.ker ^ k * i₂.ker ^ m).subschemeι q :=
  isRelativeEffectiveCartier_ideal_mul q
    (isRelativeEffectiveCartier_pow q i₁ h₁ k)
    (isRelativeEffectiveCartier_pow q i₂ h₂ m)

/-- The single `CartierZeroDivisorObj S` representing `k D₁ + m D₂` on the common ambient scheme
`X` over `q : X ⟶ S`. -/
def commonAmbientLinearCombObj {X S D₁ D₂ : Scheme.{u}} (q : X ⟶ S)
    (i₁ : D₁ ⟶ X) (i₂ : D₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (h₁ : IsRelativeEffectiveCartier i₁ q) (h₂ : IsRelativeEffectiveCartier i₂ q)
    (k m : ℕ) : CartierZeroDivisorObj S :=
  cartierZeroDivisorObjOfIdeal q (i₁.ker ^ k * i₂.ker ^ m)
    (isRelativeEffectiveCartier_mul_pow q i₁ i₂ h₁ h₂ k m)

/-- **Flat pullback of a relative effective Cartier divisor** on `q : S ⟶ T` along a flat
morphism `f : X ⟶ S` yields a relative effective Cartier divisor on `X` over `f ≫ q : X ⟶ T`. -/
theorem isRelativeEffectiveCartier_comap_of_flat {X S T : Scheme.{u}}
    (f : X ⟶ S) [Flat f] (q : S ⟶ T) (I : S.IdealSheafData)
    (hI : IsRelativeEffectiveCartier I.subschemeι q) :
    IsRelativeEffectiveCartier (I.comap f).subschemeι (f ≫ q) where
  isClosedImmersion := inferInstance
  isLocallyRankOne :=
    Scheme.IdealSheafData.isLocallyRankOne_comap_of_flat I f hI.isLocallyRankOne
  flat := by
    have : Flat (I.subschemeι ≫ q) := hI.flat
    have : Flat (Scheme.IdealSheafData.subschemeMap (I.comap f) I f (I.le_map_comap f)) :=
      MorphismProperty.of_isPullback
        (Scheme.IdealSheafData.isPullback_subschemeMap_comap I f).flip
        (inferInstance : Flat f)
    have hcomp :
        (I.comap f).subschemeι ≫ (f ≫ q) =
          Scheme.IdealSheafData.subschemeMap (I.comap f) I f (I.le_map_comap f) ≫
            (I.subschemeι ≫ q) := by
      rw [← Category.assoc, ← Category.assoc,
        Scheme.IdealSheafData.subschemeMap_subschemeι]
    rw [hcomp]
    exact inferInstance

/-- Connecting the integral divisor `N = k σ + m π^* Δ` to the rational scaling `c' = 1 / k`,
`c = m / k`, and the ampleness threshold `0 < k ∧ k < 12 * m` (`Core.sectionRule_ample_iff`). -/
theorem linearComb_scaling_and_ample_iff (k m : ℕ) (hk : 0 < k) :
    let c' : ℚ := 1 / (k : ℚ)
    let c : ℚ := (m : ℚ) / (k : ℚ)
    (c' * (k : ℚ) = 1 ∧ c' * (m : ℚ) = c) ∧
    ((1 : ℚ) / 12 < c ↔ 0 < k ∧ k < 12 * m) := by
  intro c' c
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨⟨by simp [c', hkq], by dsimp [c', c]; ring⟩, ?_⟩
  rw [Core.sectionRule_ample_iff k m hk]
  exact ⟨fun h => ⟨hk, h⟩, fun h => h.2⟩

/-! ## 2. Corrected Coefficient-Point Pullback of the Discriminant Divisor -/

/-- For an affine morphism `Spec.map φ : Spec B ⟶ Spec A`, the global-sections ideal of
`I.comap (Spec.map φ)` (identified via `ΓSpecIso`) is the extension of the global-sections ideal
of `I` along `φ`. -/
theorem ideal_comap_top_map_ΓSpecIso {A B : CommRingCat.{u}}
    (I : (Spec A).IdealSheafData) (φ : A ⟶ B) :
    ((I.comap (Spec.map φ)).ideal ⟨⊤, isAffineOpen_top (Spec B)⟩).map
      (Scheme.ΓSpecIso B).hom.hom =
    ((I.ideal ⟨⊤, isAffineOpen_top (Spec A)⟩).map
      (Scheme.ΓSpecIso A).hom.hom).map φ.hom := by
  have he : (⊤ : (Spec B).Opens) ≤ (Spec.map φ) ⁻¹ᵁ (⊤ : (Spec A).Opens) := le_top
  have happ : (Spec.map φ).appLE ⊤ ⊤ he = (Spec.map φ).appTop :=
    (show (Spec.map φ).appLE ⊤ ⊤ he = (Spec.map φ).appLE ⊤ ((Spec.map φ) ⁻¹ᵁ ⊤) le_rfl
      from rfl).trans (Spec.map φ).appLE_eq_app
  rw [Scheme.IdealSheafData.ideal_comap_eq_map_appLE I (Spec.map φ)
    ⟨⊤, isAffineOpen_top (Spec A)⟩ ⟨⊤, isAffineOpen_top (Spec B)⟩ he,
    happ, Ideal.map_map, Ideal.map_map,
    ← CommRingCat.hom_comp, ← CommRingCat.hom_comp, Scheme.ΓSpecIso_naturality φ]

/-- The global-sections ideal of the kernel of `Spec (A ⧸ I) ⟶ Spec A` identifies with `I`
under `ΓSpecIso A`. -/
theorem specQuotient_ker_ideal_top_map (A : CommRingCat.{u}) (I : Ideal A) :
    ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).ker.ideal
      ⟨⊤, isAffineOpen_top (Spec A)⟩).map (Scheme.ΓSpecIso A).hom.hom = I := by
  let q : A ⟶ CommRingCat.of (A ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have : IsClosedImmersion (Spec.map q) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have htop : (Spec.map q).ker.ideal ⟨⊤, isAffineOpen_top (Spec A)⟩ =
      RingHom.ker (Spec.map q).appTop.hom :=
    Scheme.Hom.ker_apply (Spec.map q) ⟨⊤, isAffineOpen_top (Spec A)⟩
  rw [htop]
  have hker : RingHom.ker (Spec.map q).appTop.hom =
      I.comap (Scheme.ΓSpecIso A).hom.hom := by
    ext a
    change (Spec.map q).appTop a = 0 ↔ (Scheme.ΓSpecIso A).hom a ∈ I
    have hinj := (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ I))).commRingCatIsoToRingEquiv.injective
    have h0 : (Spec.map q).appTop a = 0 ↔
        (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ I))).hom ((Spec.map q).appTop a) = 0 := by
      constructor
      · intro ha; simp [ha]
      · intro ha; apply hinj; exact ha.trans (map_zero _).symm
    rw [h0]
    have hnat := congrArg (fun k : Γ(Spec A, ⊤) ⟶ CommRingCat.of (A ⧸ I) => k a)
      (Scheme.ΓSpecIso_naturality q)
    change (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ I))).hom ((Spec.map q).appTop a) =
      q ((Scheme.ΓSpecIso A).hom a) at hnat
    rw [hnat]
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [hker]
  exact Ideal.map_comap_of_surjective (Scheme.ΓSpecIso A).hom.hom
    (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.surjective I

/-- `weierstrassCoeffStructure : Spec ℤ[f, g] ⟶ Spec ℤ` is flat (`ℤ[f, g]` is free over `ℤ`). -/
instance weierstrassCoeffStructure_flat : Flat weierstrassCoeffStructure.{u} := by
  rw [weierstrassCoeffStructure, Flat.SpecMap_iff]
  change (MvPolynomial.C : ZUniv.{u} →+* weierstrassCoeffRing.{u}).Flat
  rw [← MvPolynomial.algebraMap_eq]
  exact RingHom.flat_algebraMap_iff.mpr Module.Flat.of_free

/-- The ideal sheaf of the universal discriminant hypersurface `Z(4 f³ + 27 g²)` inside
`weierstrassParamScheme = Spec ℤ[f, g]`. -/
def weierstrassDiscIdealUniv : weierstrassParamScheme.{u}.IdealSheafData :=
  let A : CommRingCat.{u} := CommRingCat.of weierstrassCoeffRing.{u}
  let I : Ideal A := Ideal.span ({weierstrassDiscriminantUniv.{u}} : Set A)
  let q : A ⟶ CommRingCat.of (A ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  (Spec.map q).ker

/-- The closed immersion `Z(Δ_univ) ↪ weierstrassParamScheme`. -/
def weierstrassDiscInclusionUniv :
    weierstrassDiscIdealUniv.{u}.subscheme ⟶ weierstrassParamScheme.{u} :=
  weierstrassDiscIdealUniv.{u}.subschemeι

/-- The global-sections ideal of `weierstrassDiscIdealUniv` identifies with
`Ideal.span {4 f³ + 27 g²}`. -/
theorem weierstrassDiscIdealUniv_ideal_top_map :
    (weierstrassDiscIdealUniv.{u}.ideal
      ⟨⊤, isAffineOpen_top weierstrassParamScheme.{u}⟩).map
      (Scheme.ΓSpecIso (CommRingCat.of weierstrassCoeffRing.{u})).hom.hom =
    Ideal.span ({weierstrassDiscriminantUniv.{u}} : Set weierstrassCoeffRing.{u}) :=
  specQuotient_ker_ideal_top_map (CommRingCat.of weierstrassCoeffRing.{u})
    (Ideal.span ({weierstrassDiscriminantUniv.{u}} :
      Set (CommRingCat.of weierstrassCoeffRing.{u})))

/-- `Z(Δ_univ) ↪ Spec ℤ[f, g]` is a relative effective Cartier divisor over `Spec ℤ`. -/
theorem weierstrassDiscInclusionUniv_isRelativeEffectiveCartier :
    IsRelativeEffectiveCartier weierstrassDiscInclusionUniv.{u}
      weierstrassCoeffStructure.{u} := by
  let A : CommRingCat.{u} := CommRingCat.of weierstrassCoeffRing.{u}
  let ρ : CommRingCat.of ZUniv.{u} ⟶ A := CommRingCat.ofHom MvPolynomial.C
  let I : Ideal A := Ideal.span ({weierstrassDiscriminantUniv.{u}} : Set A)
  let q : A ⟶ CommRingCat.of (A ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have hrel : IsRelativeEffectiveCartier (Spec.map q) (Spec.map ρ) :=
    isRelativeEffectiveCartier_principalQuotient ρ
      weierstrassDiscriminantUniv.{u}
      weierstrassDiscriminantUniv_isSMulRegular.{u}.2.2.2
      weierstrassDiscriminantUniv_quotient_flat.{u}
  have : IsClosedImmersion (Spec.map q) := hrel.isClosedImmersion
  exact isRelativeEffectiveCartier_ker (Spec.map ρ) (Spec.map q) hrel

/-- The cartesian pullback square for `weierstrassDiscIdealUniv.comap x` along any coefficient
morphism `x : S ⟶ weierstrassParamScheme`. -/
theorem weierstrassDiscIdeal_comap_isPullback {S : Scheme.{u}}
    (x : S ⟶ weierstrassParamScheme.{u}) :
    IsPullback
      (Scheme.IdealSheafData.subschemeMap
        (weierstrassDiscIdealUniv.{u}.comap x) weierstrassDiscIdealUniv.{u} x
        (weierstrassDiscIdealUniv.{u}.le_map_comap x))
      (weierstrassDiscIdealUniv.{u}.comap x).subschemeι
      weierstrassDiscInclusionUniv.{u}
      x :=
  Scheme.IdealSheafData.isPullback_subschemeMap_comap weierstrassDiscIdealUniv.{u} x

/-- Ring homomorphism `ℤ[f, g] →+* R` evaluating `(f, g) ↦ (f_R, g_R)`. -/
def weierstrassCoeffHom {R : Type u} [CommRing R] (f_R g_R : R) :
    weierstrassCoeffRing.{u} →+* R :=
  MvPolynomial.eval₂Hom
    ((Int.castRingHom R).comp (ULift.ringEquiv (R := ℤ)).toRingHom)
    ![f_R, g_R]

/-- The coefficient point `x : Spec R ⟶ Spec ℤ[f, g]` associated to `(f_R, g_R) ∈ R²`. -/
def weierstrassCoeffPoint {R : Type u} [CommRing R] (f_R g_R : R) :
    Spec (CommRingCat.of R) ⟶ weierstrassParamScheme.{u} :=
  Spec.map (CommRingCat.ofHom (weierstrassCoeffHom f_R g_R))

/-- Evaluating `weierstrassDiscriminantUniv` at `(f_R, g_R)` gives `4 f_R³ + 27 g_R²`. -/
theorem weierstrassCoeffHom_discriminantUniv {R : Type u} [CommRing R] (f_R g_R : R) :
    weierstrassCoeffHom f_R g_R weierstrassDiscriminantUniv.{u} =
      4 * f_R ^ 3 + 27 * g_R ^ 2 := by
  simp [weierstrassCoeffHom, weierstrassDiscriminantUniv, map_add, map_mul, map_pow, map_ofNat]

/-- Functoriality of `weierstrassCoeffHom` under ring homomorphisms `φ : R →+* S`. -/
theorem weierstrassCoeffHom_comp {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (f_R g_R : R) :
    φ.comp (weierstrassCoeffHom f_R g_R) = weierstrassCoeffHom (φ f_R) (φ g_R) := by
  apply MvPolynomial.ringHom_ext
  · intro ⟨n⟩
    simp [weierstrassCoeffHom]
  · intro i
    fin_cases i <;> simp [weierstrassCoeffHom]

/-- Functoriality of `weierstrassCoeffPoint` under `Spec.map (CommRingCat.ofHom φ)`. -/
theorem weierstrassCoeffPoint_comp {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (f_R g_R : R) :
    Spec.map (CommRingCat.ofHom φ) ≫ weierstrassCoeffPoint f_R g_R =
      weierstrassCoeffPoint (φ f_R) (φ g_R) := by
  simp only [weierstrassCoeffPoint, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact weierstrassCoeffHom_comp φ f_R g_R

/-- **Corrected pullback check.** For `x = weierstrassCoeffPoint f_R g_R : Spec R ⟶ Spec ℤ[f, g]`,
the global-sections ideal of `weierstrassDiscIdealUniv.comap x` is
`Ideal.span {4 * f_R ^ 3 + 27 * g_R ^ 2}` (not the formal polynomial `4 X₀³ + 27 X₁²`). -/
theorem weierstrassDiscIdealUniv_comap_coeffPoint {R : Type u} [CommRing R] (f_R g_R : R) :
    ((weierstrassDiscIdealUniv.{u}.comap (weierstrassCoeffPoint f_R g_R)).ideal
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩).map
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom =
    Ideal.span ({4 * f_R ^ 3 + 27 * g_R ^ 2} : Set R) := by
  have h := ideal_comap_top_map_ΓSpecIso
    weierstrassDiscIdealUniv.{u} (CommRingCat.ofHom (weierstrassCoeffHom f_R g_R))
  rw [weierstrassDiscIdealUniv_ideal_top_map, Ideal.map_span, Set.image_singleton] at h
  change _ = Ideal.span ({weierstrassCoeffHom f_R g_R weierstrassDiscriminantUniv.{u}} : Set R)
    at h
  rwa [weierstrassCoeffHom_discriminantUniv] at h

/-- **Why the old 4th component missed `(f_R, g_R)`.** Composing any coefficient point with
`weierstrassCoeffStructure : Spec ℤ[f, g] ⟶ Spec ℤ` forgets `(f_R, g_R)` completely. -/
theorem weierstrassCoeffPoint_comp_structure {R : Type u} [CommRing R]
    (f₁ g₁ f₂ g₂ : R) :
    weierstrassCoeffPoint f₁ g₁ ≫ weierstrassCoeffStructure.{u} =
      weierstrassCoeffPoint f₂ g₂ ≫ weierstrassCoeffStructure.{u} := by
  simp only [weierstrassCoeffPoint, weierstrassCoeffStructure, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro ⟨n⟩
  simp [weierstrassCoeffHom]

/-- **Separation witness.** Over `ULift ℤ`, `(0, 0)` and `(1, 0)` induce distinct corrected
discriminant pullback ideals (`⟨0⟩ ≠ ⟨4⟩`), even though their composites with
`weierstrassCoeffStructure` are equal. -/
theorem weierstrassDiscIdealUniv_comap_ne_zero_vs_smooth :
    weierstrassDiscIdealUniv.{u}.comap (weierstrassCoeffPoint (0 : ZUniv.{u}) 0) ≠
      weierstrassDiscIdealUniv.{u}.comap (weierstrassCoeffPoint (1 : ZUniv.{u}) 0) := by
  intro heq
  have hmap := congrArg (fun I : (Spec (CommRingCat.of ZUniv.{u})).IdealSheafData =>
    (I.ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of ZUniv.{u}))⟩).map
      (Scheme.ΓSpecIso (CommRingCat.of ZUniv.{u})).hom.hom) heq
  rw [weierstrassDiscIdealUniv_comap_coeffPoint,
    weierstrassDiscIdealUniv_comap_coeffPoint] at hmap
  have h1 : 4 * (1 : ZUniv.{u}) ^ 3 + 27 * (0 : ZUniv.{u}) ^ 2 = 4 := by ring
  have h0 : 4 * (0 : ZUniv.{u}) ^ 3 + 27 * (0 : ZUniv.{u}) ^ 2 = 0 := by ring
  rw [h0, h1] at hmap
  have hmem : (4 : ZUniv.{u}) ∈ Ideal.span ({4} : Set ZUniv.{u}) :=
    Ideal.subset_span (Set.mem_singleton _)
  rw [← hmap, Ideal.mem_span_singleton, zero_dvd_iff] at hmem
  exact (by decide : (4 : ℤ) ≠ 0) (congrArg ULift.down hmem)

/-! ## 3. Universal Common-Ambient `k σ + m π^* Δ` and `PseudoFunctorialDivisorRule`s -/

/-- Pullback of `weierstrassDiscIdealUniv` to the full projective universal Weierstrass scheme
`X_univ = scheme weierstrassUniversalCurve` along `π_univ = structureMap weierstrassUniversalCurve`. -/
def weierstrassPullbackDiscIdealUniv :
    (scheme weierstrassUniversalCurve.{u}).IdealSheafData :=
  weierstrassDiscIdealUniv.{u}.comap (structureMap weierstrassUniversalCurve.{u})

/-- On any base-changed Weierstrass family `X_S = X_univ ×_{S_W} S`, pulling back the corrected
base discriminant `I_Δ.comap x` along `π_S` equals pulling back `π_univ^* Δ_univ` along `b_x`. -/
theorem weierstrassPullbackDisc_baseChange_eq {S : Scheme.{u}}
    (x : S ⟶ weierstrassParamScheme.{u}) :
    (weierstrassDiscIdealUniv.{u}.comap x).comap
        (Limits.pullback.snd (structureMap weierstrassUniversalCurve.{u}) x) =
      weierstrassPullbackDiscIdealUniv.{u}.comap
        (Limits.pullback.fst (structureMap weierstrassUniversalCurve.{u}) x) := by
  dsimp only [weierstrassPullbackDiscIdealUniv]
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    Limits.pullback.condition]

/-- The zero section `σ_univ` on `X_univ` is unconditionally relative effective Cartier over
`π_univ : X_univ ⟶ weierstrassParamScheme`. -/
theorem weierstrassUnivSection_isRelativeEffectiveCartier_over_param :
    IsRelativeEffectiveCartier
      (infinitySection weierstrassUniversalCurve.{u})
      (structureMap weierstrassUniversalCurve.{u}) :=
  weierstrassInfinitySection_isRelativeEffectiveCartier
    infinitySectionCartierInput weierstrassUniversalCurve.{u}

/-- The kernel ideal sheaf `σ_univ.ker` is unconditionally relative effective Cartier over
`π_univ : X_univ ⟶ weierstrassParamScheme`. -/
theorem weierstrassUnivSection_ker_isRelativeEffectiveCartier_over_param :
    IsRelativeEffectiveCartier
      (infinitySection weierstrassUniversalCurve.{u}).ker.subschemeι
      (structureMap weierstrassUniversalCurve.{u}) := by
  have : IsClosedImmersion (infinitySection weierstrassUniversalCurve.{u}) :=
    weierstrassInfinitySection_isClosedImmersion weierstrassUniversalCurve.{u}
  exact isRelativeEffectiveCartier_ker _ _
    weierstrassUnivSection_isRelativeEffectiveCartier_over_param

/-- The zero section `σ_univ` on `X_univ` is unconditionally relative effective Cartier over
`π_univ ≫ weierstrassCoeffStructure : X_univ ⟶ Spec ℤ`. -/
theorem weierstrassUnivSection_isRelativeEffectiveCartier_over_Z :
    IsRelativeEffectiveCartier
      (infinitySection weierstrassUniversalCurve.{u})
      (structureMap weierstrassUniversalCurve.{u} ≫ weierstrassCoeffStructure.{u}) where
  isClosedImmersion :=
    weierstrassUnivSection_isRelativeEffectiveCartier_over_param.isClosedImmersion
  isLocallyRankOne :=
    weierstrassUnivSection_isRelativeEffectiveCartier_over_param.isLocallyRankOne
  flat := by
    rw [← Category.assoc, infinitySection_structure, Category.id_comp]
    exact inferInstance

/-- The pulled-back discriminant `π_univ^* Δ_univ` on `X_univ` is unconditionally relative
effective Cartier over `π_univ ≫ weierstrassCoeffStructure : X_univ ⟶ Spec ℤ`. -/
theorem weierstrassPullbackDisc_isRelativeEffectiveCartier_over_Z :
    IsRelativeEffectiveCartier
      weierstrassPullbackDiscIdealUniv.{u}.subschemeι
      (structureMap weierstrassUniversalCurve.{u} ≫ weierstrassCoeffStructure.{u}) :=
  isRelativeEffectiveCartier_comap_of_flat
    (structureMap weierstrassUniversalCurve.{u})
    weierstrassCoeffStructure.{u}
    weierstrassDiscIdealUniv.{u}
    weierstrassDiscInclusionUniv_isRelativeEffectiveCartier

/-- The single combined ideal sheaf `k σ_univ + m π_univ^* Δ_univ` on the common projective
universal Weierstrass scheme `X_univ = scheme weierstrassUniversalCurve`. -/
abbrev weierstrassUnivCombIdeal (k m : ℕ) :
    (scheme weierstrassUniversalCurve.{u}).IdealSheafData :=
  (infinitySection weierstrassUniversalCurve.{u}).ker ^ k *
    weierstrassPullbackDiscIdealUniv.{u} ^ m

/-- **Unconditional common-ambient `k σ + m π^* Δ` on `X_univ` over `Spec ℤ`.** For all
`k, m : ℕ`, the single closed subscheme cut out by `weierstrassUnivCombIdeal k m` is a relative
effective Cartier divisor over `structureMap weierstrassUniversalCurve ≫ weierstrassCoeffStructure`. -/
theorem weierstrassUnivComb_isRelativeEffectiveCartier (k m : ℕ) :
    IsRelativeEffectiveCartier
      (weierstrassUnivCombIdeal.{u} k m).subschemeι
      (structureMap weierstrassUniversalCurve.{u} ≫ weierstrassCoeffStructure.{u}) := by
  have : IsClosedImmersion (infinitySection weierstrassUniversalCurve.{u}) :=
    weierstrassInfinitySection_isClosedImmersion weierstrassUniversalCurve.{u}
  exact isRelativeEffectiveCartier_of_ideal_eq _
    (by rw [Scheme.IdealSheafData.ker_subschemeι])
    (isRelativeEffectiveCartier_mul_pow
      (structureMap weierstrassUniversalCurve.{u} ≫ weierstrassCoeffStructure.{u})
      (infinitySection weierstrassUniversalCurve.{u})
      weierstrassPullbackDiscIdealUniv.{u}.subschemeι
      weierstrassUnivSection_isRelativeEffectiveCartier_over_Z
      weierstrassPullbackDisc_isRelativeEffectiveCartier_over_Z
      k m)

/-- The single combined `k σ_univ + m π_univ^* Δ_univ` divisor as a `CartierZeroDivisorObj`
over `Spec ℤ`. -/
def weierstrassUnivCombDivisorObj (k m : ℕ) :
    CartierZeroDivisorObj (Spec (CommRingCat.of ZUniv.{u})) :=
  cartierZeroDivisorObjOfIdeal
    (structureMap weierstrassUniversalCurve.{u} ≫ weierstrassCoeffStructure.{u})
    (weierstrassUnivCombIdeal.{u} k m)
    (weierstrassUnivComb_isRelativeEffectiveCartier k m)

/-- The `Spec ℤ`-indexed `PseudoFunctorialDivisorRule` assigning base changes of the single
combined divisor `weierstrassUnivCombDivisorObj k m` (note: its base functor is `yoneda.obj (Spec ℤ)`,
not a coefficient-parameterized functor; see `weierstrassCommonAmbientRule` below for the
coefficient-parameterized rule). -/
def weierstrassUnivCombRule (k m : ℕ) :
    PseudoFunctorialDivisorRule.{u + 1, u, u, u + 1, u}
      (yoneda.obj (Spec (CommRingCat.of ZUniv.{u})))
      (yoneda.obj (Spec (CommRingCat.of ZUniv.{u})))
      CartierZeroDivisorObj :=
  cartierZeroRuleOfUniversal (weierstrassUnivCombDivisorObj.{u} k m)

/-! ### Common-ambient divisor objects parameterized by `x : S ⟶ Spec ℤ[f, g]` -/

/-- A single combined divisor object `k σ + m π^* Δ` on a common flat ambient family `π : X ⟶ S`,
replacing the disjoint pair `SecDiscPair S` of `WeierstrassSectionDiscriminantRuleFull`. -/
structure CommonAmbientSecDisc (S : Scheme.{u}) : Type (u + 1) where
  /-- Multiplicity of the zero section `σ`. -/
  k : ℕ
  /-- Multiplicity of the pulled-back discriminant `π^* Δ`. -/
  m : ℕ
  /-- Common ambient scheme over `S`. -/
  X : Scheme.{u}
  /-- Structure morphism `π : X ⟶ S`. -/
  π : X ⟶ S
  /-- Flatness of the ambient family over `S`. -/
  [flatπ : Flat π]
  /-- Ideal sheaf of the zero section `σ` on `X`. -/
  Iσ : X.IdealSheafData
  /-- Relative effective Cartier property of `σ` over `π : X ⟶ S`. -/
  hσ : IsRelativeEffectiveCartier Iσ.subschemeι π
  /-- Ideal sheaf of the discriminant divisor `Δ_S` on `S` (pulled back along the coefficient
  morphism `x : S ⟶ Spec ℤ[f, g]`). -/
  IΔBase : S.IdealSheafData
  /-- The single combined closed subscheme `k σ + m π^* Δ` on the common ambient `X`. -/
  Icomb : X.IdealSheafData
  /-- Exact identification `Icomb = Iσ ^ k * (IΔBase.comap π) ^ m`. -/
  hcomb : Icomb = Iσ ^ k * (IΔBase.comap π) ^ m

attribute [instance] CommonAmbientSecDisc.flatπ

/-- Data-level canonical isomorphism between two `CommonAmbientSecDisc` objects over `S`. -/
structure CommonAmbientSecDiscIso {S : Scheme.{u}}
    (D₁ D₂ : CommonAmbientSecDisc S) : Type u where
  /-- Equality of the `σ` weights. -/
  hk : D₁.k = D₂.k
  /-- Equality of the `π^* Δ` weights. -/
  hm : D₁.m = D₂.m
  /-- Isomorphism of the common ambient schemes. -/
  eX : D₁.X ≅ D₂.X
  /-- Compatibility with the structure morphisms over `S`. -/
  hπ : eX.hom ≫ D₂.π = D₁.π
  /-- Pullback of `D₂.Iσ` along `eX` equals `D₁.Iσ`. -/
  hIσ : D₂.Iσ.comap eX.hom = D₁.Iσ
  /-- Equality of the base discriminant ideal sheaves on `S`. -/
  hIΔBase : D₂.IΔBase = D₁.IΔBase

namespace CommonAmbientSecDiscIso

/-- Reflexivity. -/
def refl {S : Scheme.{u}} (D : CommonAmbientSecDisc S) : CommonAmbientSecDiscIso D D where
  hk := rfl
  hm := rfl
  eX := Iso.refl D.X
  hπ := by simp
  hIσ := Scheme.IdealSheafData.comap_id D.Iσ
  hIΔBase := rfl

/-- Symmetry. -/
def symm {S : Scheme.{u}} {D₁ D₂ : CommonAmbientSecDisc S}
    (α : CommonAmbientSecDiscIso D₁ D₂) : CommonAmbientSecDiscIso D₂ D₁ where
  hk := α.hk.symm
  hm := α.hm.symm
  eX := α.eX.symm
  hπ := by
    rw [Iso.symm_hom, ← α.hπ, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  hIσ := by
    rw [Iso.symm_hom, ← α.hIσ, ← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      Scheme.IdealSheafData.comap_id]
  hIΔBase := α.hIΔBase.symm

/-- Transitivity. -/
def trans {S : Scheme.{u}} {D₁ D₂ D₃ : CommonAmbientSecDisc S}
    (α : CommonAmbientSecDiscIso D₁ D₂) (β : CommonAmbientSecDiscIso D₂ D₃) :
    CommonAmbientSecDiscIso D₁ D₃ where
  hk := α.hk.trans β.hk
  hm := α.hm.trans β.hm
  eX := α.eX ≪≫ β.eX
  hπ := by rw [Iso.trans_hom, Category.assoc, β.hπ, α.hπ]
  hIσ := by rw [Iso.trans_hom, Scheme.IdealSheafData.comap_comp, β.hIσ, α.hIσ]
  hIΔBase := β.hIΔBase.trans α.hIΔBase

/-- A `CommonAmbientSecDiscIso` automatically identifies the single combined ideal sheaves. -/
theorem comb_comap_eq {S : Scheme.{u}} {D₁ D₂ : CommonAmbientSecDisc S}
    (α : CommonAmbientSecDiscIso D₁ D₂) :
    D₂.Icomb.comap α.eX.hom = D₁.Icomb := by
  rw [D₂.hcomb, D₁.hcomb, Scheme.IdealSheafData.comap_mul,
    Scheme.IdealSheafData.comap_pow, Scheme.IdealSheafData.comap_pow,
    α.hIσ, ← Scheme.IdealSheafData.comap_comp, α.hπ, α.hIΔBase, α.hk, α.hm]

/-- Canonical scheme isomorphism between the single combined closed subschemes. -/
def combSubschemeIso {S : Scheme.{u}} {D₁ D₂ : CommonAmbientSecDisc S}
    (α : CommonAmbientSecDiscIso D₁ D₂) :
    D₁.Icomb.subscheme ≅ D₂.Icomb.subscheme :=
  let e1 : D₁.Icomb.subscheme ≅ (D₂.Icomb.comap α.eX.hom).subscheme :=
    subschemeIsoOfEq α.comb_comap_eq.symm
  let pb : IsPullback
      (Scheme.IdealSheafData.subschemeMap (D₂.Icomb.comap α.eX.hom) D₂.Icomb α.eX.hom
        (D₂.Icomb.le_map_comap α.eX.hom))
      (D₂.Icomb.comap α.eX.hom).subschemeι D₂.Icomb.subschemeι α.eX.hom :=
    Scheme.IdealSheafData.isPullback_subschemeMap_comap D₂.Icomb α.eX.hom
  haveI : IsIso (Scheme.IdealSheafData.subschemeMap (D₂.Icomb.comap α.eX.hom) D₂.Icomb
      α.eX.hom (D₂.Icomb.le_map_comap α.eX.hom)) :=
    pb.isIso_fst_of_isIso
  e1 ≪≫ asIso (Scheme.IdealSheafData.subschemeMap (D₂.Icomb.comap α.eX.hom) D₂.Icomb
    α.eX.hom (D₂.Icomb.le_map_comap α.eX.hom))

@[reassoc (attr := simp)]
theorem combSubschemeIso_hom_subschemeι {S : Scheme.{u}} {D₁ D₂ : CommonAmbientSecDisc S}
    (α : CommonAmbientSecDiscIso D₁ D₂) :
    α.combSubschemeIso.hom ≫ D₂.Icomb.subschemeι = D₁.Icomb.subschemeι ≫ α.eX.hom := by
  dsimp only [combSubschemeIso]
  rw [Iso.trans_hom, Category.assoc, asIso_hom,
    Scheme.IdealSheafData.subschemeMap_subschemeι, ← Category.assoc,
    subschemeIsoOfEq_hom_subschemeι]

end CommonAmbientSecDiscIso

namespace CommonAmbientSecDisc

/-- Base-change pullback of a `CommonAmbientSecDisc S` along any `g : T ⟶ S`. -/
def pullback {S T : Scheme.{u}} (g : T ⟶ S) (D : CommonAmbientSecDisc S) :
    CommonAmbientSecDisc T where
  k := D.k
  m := D.m
  X := Limits.pullback D.π g
  π := Limits.pullback.snd D.π g
  Iσ := D.Iσ.comap (Limits.pullback.fst D.π g)
  hσ :=
    IsRelativeEffectiveCartier.of_isPullback
      (IsPullback.of_hasPullback D.π g)
      (Scheme.IdealSheafData.isPullback_subschemeMap_comap D.Iσ (Limits.pullback.fst D.π g))
      D.hσ
  IΔBase := D.IΔBase.comap g
  Icomb := D.Icomb.comap (Limits.pullback.fst D.π g)
  hcomb := by
    rw [D.hcomb, Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
      Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_comp,
      Limits.pullback.condition, Scheme.IdealSheafData.comap_comp]

/-- Pseudofunctorial identity coherence. -/
def pullbackIdIso {S : Scheme.{u}} (D : CommonAmbientSecDisc S) :
    CommonAmbientSecDiscIso (D.pullback (𝟙 S)) D := by
  have hfst_iso : IsIso (Limits.pullback.fst D.π (𝟙 S)) :=
    (IsPullback.of_hasPullback D.π (𝟙 S)).isIso_fst_of_isIso
  exact
    { hk := rfl
      hm := rfl
      eX := @asIso _ _ _ _ (Limits.pullback.fst D.π (𝟙 S)) hfst_iso
      hπ := by
        simpa [pullback] using Limits.pullback.condition (f := D.π) (g := 𝟙 S)
      hIσ := rfl
      hIΔBase := (Scheme.IdealSheafData.comap_id D.IΔBase).symm }

/-- Pseudofunctorial composition coherence. -/
def pullbackCompIso {S T U : Scheme.{u}} (f : U ⟶ T) (g : T ⟶ S)
    (D : CommonAmbientSecDisc S) :
    CommonAmbientSecDiscIso (D.pullback (f ≫ g)) ((D.pullback g).pullback f) where
  hk := rfl
  hm := rfl
  eX := (pullbackLeftPullbackSndIso D.π g f).symm
  hπ := by simp [pullback]
  hIσ := by
    change ((D.Iσ.comap (Limits.pullback.fst D.π g)).comap
      (Limits.pullback.fst (Limits.pullback.snd D.π g) f)).comap
        (pullbackLeftPullbackSndIso D.π g f).inv =
      D.Iσ.comap (Limits.pullback.fst D.π (f ≫ g))
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Category.assoc, pullbackLeftPullbackSndIso_inv_fst]
  hIΔBase := (Scheme.IdealSheafData.comap_comp D.IΔBase f g).symm

/-- Pullback preserves canonical isomorphisms. -/
def pullbackMapIso {S T : Scheme.{u}} (g : T ⟶ S) {D₁ D₂ : CommonAmbientSecDisc S}
    (α : CommonAmbientSecDiscIso D₁ D₂) :
    CommonAmbientSecDiscIso (D₁.pullback g) (D₂.pullback g) := by
  let eX : Limits.pullback D₁.π g ≅ Limits.pullback D₂.π g :=
    { hom := Limits.pullback.map D₁.π g D₂.π g α.eX.hom (𝟙 T) (𝟙 S)
        (by rw [Category.comp_id, α.hπ]) (by simp)
      inv := Limits.pullback.map D₂.π g D₁.π g α.eX.inv (𝟙 T) (𝟙 S)
        (by rw [Category.comp_id, ← α.hπ, Iso.inv_hom_id_assoc]) (by simp)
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
  have heX_fst : eX.hom ≫ Limits.pullback.fst D₂.π g =
      Limits.pullback.fst D₁.π g ≫ α.eX.hom :=
    Limits.pullback.lift_fst _ _ _
  have heX_snd : eX.hom ≫ (D₂.pullback g).π = (D₁.pullback g).π := by
    dsimp only [eX, pullback]
    rw [Limits.pullback.lift_snd, Category.comp_id]
  exact
    { hk := α.hk
      hm := α.hm
      eX := eX
      hπ := heX_snd
      hIσ := by
        change (D₂.Iσ.comap (Limits.pullback.fst D₂.π g)).comap eX.hom =
          D₁.Iσ.comap (Limits.pullback.fst D₁.π g)
        rw [← Scheme.IdealSheafData.comap_comp, heX_fst,
          Scheme.IdealSheafData.comap_comp, α.hIσ]
      hIΔBase := congrArg (fun I => I.comap g) α.hIΔBase }

/-- Whenever `q : S ⟶ T` is flat and `D.IΔBase` is relative effective Cartier over `q`, the single
combined closed subscheme `D.Icomb` on `D.X` is unconditionally relative effective Cartier over
`D.π ≫ q : D.X ⟶ T`. -/
theorem toIsRelativeEffectiveCartier {S T : Scheme.{u}}
    (D : CommonAmbientSecDisc S) (q : S ⟶ T) [Flat q]
    (hΔ : IsRelativeEffectiveCartier D.IΔBase.subschemeι q) :
    IsRelativeEffectiveCartier D.Icomb.subschemeι (D.π ≫ q) := by
  have : Flat D.π := D.flatπ
  have hσ_over_T : IsRelativeEffectiveCartier D.Iσ.subschemeι (D.π ≫ q) :=
    { isClosedImmersion := D.hσ.isClosedImmersion
      isLocallyRankOne := D.hσ.isLocallyRankOne
      flat := by
        have : Flat (D.Iσ.subschemeι ≫ D.π) := D.hσ.flat
        rw [← Category.assoc]
        exact inferInstance }
  have hπΔ_over_T : IsRelativeEffectiveCartier (D.IΔBase.comap D.π).subschemeι (D.π ≫ q) :=
    isRelativeEffectiveCartier_comap_of_flat D.π q D.IΔBase hΔ
  exact isRelativeEffectiveCartier_of_ideal_eq (D.π ≫ q)
    (by rw [D.hcomb, Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι])
    (isRelativeEffectiveCartier_mul_pow (D.π ≫ q) D.Iσ.subschemeι
      (D.IΔBase.comap D.π).subschemeι hσ_over_T hπΔ_over_T D.k D.m)

/-- Package `D.Icomb` as a single `CartierZeroDivisorObj T` over `D.π ≫ q : D.X ⟶ T`. -/
def toCartierZeroDivisorObj {S T : Scheme.{u}}
    (D : CommonAmbientSecDisc S) (q : S ⟶ T) [Flat q]
    (hΔ : IsRelativeEffectiveCartier D.IΔBase.subschemeι q) :
    CartierZeroDivisorObj T :=
  cartierZeroDivisorObjOfIdeal (D.π ≫ q) D.Icomb (D.toIsRelativeEffectiveCartier q hΔ)

end CommonAmbientSecDisc

/-- The universal common-ambient `k σ + m π^* Δ` object over `weierstrassParamScheme`. -/
def weierstrassUnivCommonAmbient (k m : ℕ) :
    CommonAmbientSecDisc weierstrassParamScheme.{u} where
  k := k
  m := m
  X := scheme weierstrassUniversalCurve.{u}
  π := structureMap weierstrassUniversalCurve.{u}
  Iσ := (infinitySection weierstrassUniversalCurve.{u}).ker
  hσ := weierstrassUnivSection_ker_isRelativeEffectiveCartier_over_param
  IΔBase := weierstrassDiscIdealUniv.{u}
  Icomb := weierstrassUnivCombIdeal.{u} k m
  hcomb := rfl

/-- **Coefficient-parameterized common-ambient `PseudoFunctorialDivisorRule` for
`k σ + m π^* Δ`.** Unlike `weierstrassSectionDiscriminantRuleFull`:
- it carries a single combined closed subscheme `Icomb = Iσ ^ k * (IΔBase.comap π) ^ m` on the
  common ambient Weierstrass family `X_S`, not a disjoint `SecDiscPair`;
- its discriminant component pulls back along the coefficient morphism `x : S ⟶ Spec ℤ[f, g]`
  rather than `x ≫ weierstrassCoeffStructure : S ⟶ Spec ℤ`. -/
def weierstrassCommonAmbientRule (k m : ℕ) :
    PseudoFunctorialDivisorRule.{u + 1, u, u, u + 1, u}
      (yoneda.obj weierstrassParamScheme.{u})
      (yoneda.obj discriminantParamScheme.{u})
      CommonAmbientSecDisc where
  DivIso := CommonAmbientSecDiscIso
  divIsoRefl := CommonAmbientSecDiscIso.refl
  divIsoSymm := CommonAmbientSecDiscIso.symm
  divIsoTrans := CommonAmbientSecDiscIso.trans
  divPullback g D := D.pullback g
  divPullbackId := CommonAmbientSecDisc.pullbackIdIso
  divPullbackComp := CommonAmbientSecDisc.pullbackCompIso
  divPullbackMapIso := by
    intro S T g D₁ D₂ α
    exact CommonAmbientSecDisc.pullbackMapIso g α
  smmObj x D :=
    Nonempty (CommonAmbientSecDiscIso D ((weierstrassUnivCommonAmbient.{u} k m).pullback x))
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
  assign S x := (weierstrassUnivCommonAmbient.{u} k m).pullback x
  assign_smm S x := ⟨CommonAmbientSecDiscIso.refl _⟩
  assign_baseChange g x := (weierstrassUnivCommonAmbient.{u} k m).pullbackCompIso g x

/-- The induced natural transformation of `weierstrassCommonAmbientRule` is
`yoneda.map weierstrassDiscriminantHom`. -/
theorem weierstrassCommonAmbientRule_toNatTrans (k m : ℕ) :
    (weierstrassCommonAmbientRule.{u} k m).toNatTrans =
      yoneda.map weierstrassDiscriminantHom.{u} :=
  rfl

/-- Applying `Core.pseudo_moduli_morphism_exists_unique` to `weierstrassCommonAmbientRule`. -/
theorem weierstrassCommonAmbientRule_moduli_morphism (k m : ℕ) :
    ∃! ρ : weierstrassParamScheme.{u} ⟶ discriminantParamScheme.{u},
      (coarseModuliSpaceYoneda weierstrassParamScheme.{u}).classify ≫ yoneda.map ρ =
        (weierstrassCommonAmbientRule.{u} k m).toNatTrans ≫
          (coarseModuliSpaceYoneda discriminantParamScheme.{u}).classify :=
  pseudo_moduli_morphism_exists_unique
    (weierstrassCommonAmbientRule.{u} k m)
    (coarseModuliSpaceYoneda weierstrassParamScheme.{u})
    (coarseModuliSpaceYoneda discriminantParamScheme.{u})

/-! ### Smooth-locus unconditional `CartierZeroDivisorObj` rule -/

/-- The coordinate ring `ℤ[f, g][Δ⁻¹]` of the smooth Weierstrass parameter locus `D(Δ)`. -/
abbrev weierstrassSmoothParamRing : Type u :=
  Localization.Away weierstrassDiscriminantUniv.{u}

/-- The smooth Weierstrass parameter locus `S_{Δ≠0} = D(Δ) ↪ Spec ℤ[f, g]`. -/
abbrev weierstrassSmoothParamScheme : Scheme.{u} :=
  Spec (CommRingCat.of weierstrassSmoothParamRing.{u})

/-- The open immersion `D(Δ) ⟶ Spec ℤ[f, g]`. -/
def weierstrassSmoothInclusion :
    weierstrassSmoothParamScheme.{u} ⟶ weierstrassParamScheme.{u} :=
  Spec.map (CommRingCat.ofHom
    (algebraMap weierstrassCoeffRing.{u} weierstrassSmoothParamRing.{u}))

/-- On the smooth locus `D(Δ)`, the universal discriminant ideal pulls back to the unit ideal `⊤`
(the empty divisor). -/
theorem weierstrassDiscIdealUniv_comap_smoothInclusion :
    weierstrassDiscIdealUniv.{u}.comap weierstrassSmoothInclusion.{u} = ⊤ := by
  let R : CommRingCat.{u} := CommRingCat.of weierstrassSmoothParamRing.{u}
  have hmap := ideal_comap_top_map_ΓSpecIso
    weierstrassDiscIdealUniv.{u}
    (CommRingCat.ofHom (algebraMap weierstrassCoeffRing.{u} weierstrassSmoothParamRing.{u}))
  rw [weierstrassDiscIdealUniv_ideal_top_map, Ideal.map_span, Set.image_singleton,
    CommRingCat.hom_ofHom] at hmap
  have hunit : IsUnit (algebraMap weierstrassCoeffRing.{u} weierstrassSmoothParamRing.{u}
      weierstrassDiscriminantUniv.{u}) :=
    IsLocalization.Away.algebraMap_isUnit weierstrassDiscriminantUniv.{u}
  have htop : Ideal.span ({algebraMap weierstrassCoeffRing.{u} weierstrassSmoothParamRing.{u}
      weierstrassDiscriminantUniv.{u}} : Set R) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_singleton _)) hunit
  rw [htop] at hmap
  have hcomap := congrArg (Ideal.comap (Scheme.ΓSpecIso R).hom.hom) hmap
  rw [Ideal.comap_map_of_bijective (Scheme.ΓSpecIso R).hom.hom
    (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.bijective, Ideal.comap_top] at hcomap
  exact Scheme.IdealSheafData.ext_of_isAffine hcomap

/-- The single combined ideal sheaf `k σ + m π^* Δ` on the smooth universal Weierstrass family
`X_{Δ≠0} = X_univ ×_{S_W} D(Δ)`. -/
abbrev weierstrassSmoothCombIdeal (k m : ℕ) :
    (Limits.pullback (structureMap weierstrassUniversalCurve.{u})
      weierstrassSmoothInclusion.{u}).IdealSheafData :=
  (weierstrassUnivCombIdeal.{u} k m).comap
    (Limits.pullback.fst (structureMap weierstrassUniversalCurve.{u})
      weierstrassSmoothInclusion.{u})

/-- On the smooth locus `D(Δ)`, `weierstrassSmoothCombIdeal k m` is unconditionally a relative
effective Cartier divisor over `D(Δ)` itself (since `π^* Δ` pulls back to `⊤`). -/
theorem weierstrassSmoothComb_isRelativeEffectiveCartier (k m : ℕ) :
    IsRelativeEffectiveCartier
      (weierstrassSmoothCombIdeal.{u} k m).subschemeι
      (Limits.pullback.snd (structureMap weierstrassUniversalCurve.{u})
        weierstrassSmoothInclusion.{u}) := by
  have hcomb :
      weierstrassSmoothCombIdeal.{u} k m =
        ((weierstrassUnivCommonAmbient.{u} k m).pullback
          weierstrassSmoothInclusion.{u}).Icomb := rfl
  rw [hcomb]
  have h := ((weierstrassUnivCommonAmbient.{u} k m).pullback
    weierstrassSmoothInclusion.{u}).toIsRelativeEffectiveCartier
    (𝟙 weierstrassSmoothParamScheme.{u})
    (isRelativeEffectiveCartier_of_ideal_eq _
      weierstrassDiscIdealUniv_comap_smoothInclusion.symm
      (isRelativeEffectiveCartier_top _))
  simpa only [CommonAmbientSecDisc.pullback, Category.comp_id] using h

/-- The single combined `k σ + m π^* Δ` divisor over the smooth locus `D(Δ)` as a
`CartierZeroDivisorObj`. -/
def weierstrassSmoothCombDivisorObj (k m : ℕ) :
    CartierZeroDivisorObj weierstrassSmoothParamScheme.{u} :=
  cartierZeroDivisorObjOfIdeal
    (Limits.pullback.snd (structureMap weierstrassUniversalCurve.{u})
      weierstrassSmoothInclusion.{u})
    (weierstrassSmoothCombIdeal.{u} k m)
    (weierstrassSmoothComb_isRelativeEffectiveCartier k m)

/-- **Smooth-locus `PseudoFunctorialDivisorRule` directly valued in `CartierZeroDivisorObj`:**
assigns the single combined divisor object `weierstrassSmoothCombDivisorObj k m` pulled back along
`x : S ⟶ D(Δ)` (where `Δ` is a unit, so `π^* Δ` is the empty divisor `⊤`). -/
def weierstrassSmoothLocusCombRule (k m : ℕ) :
    PseudoFunctorialDivisorRule.{u + 1, u, u, u + 1, u}
      (yoneda.obj weierstrassSmoothParamScheme.{u})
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
  smmObj x D :=
    Nonempty (CartierZeroDivisorIso D ((weierstrassSmoothCombDivisorObj.{u} k m).pullback x))
  smmObj_of_iso := by
    intro S x D₁ D₂ α ⟨β⟩
    exact ⟨α.symm.trans β⟩
  toSMM x _ _ := x ≫ (weierstrassSmoothInclusion.{u} ≫ weierstrassDiscriminantHom.{u})
  toSMM_congr := by
    intro S x D₁ D₂ _ _ _
    rfl
  toSMM_map := by
    intro S T g x D _ _
    change g ≫ (x ≫ (weierstrassSmoothInclusion.{u} ≫ weierstrassDiscriminantHom.{u})) =
      (g ≫ x) ≫ (weierstrassSmoothInclusion.{u} ≫ weierstrassDiscriminantHom.{u})
    exact (Category.assoc _ _ _).symm
  assign S x := (weierstrassSmoothCombDivisorObj.{u} k m).pullback x
  assign_smm S x := ⟨CartierZeroDivisorIso.refl _⟩
  assign_baseChange g x := (weierstrassSmoothCombDivisorObj.{u} k m).pullbackCompIso g x

/-- The induced natural transformation of `weierstrassSmoothLocusCombRule` is
`yoneda.map (weierstrassSmoothInclusion ≫ weierstrassDiscriminantHom)`. -/
theorem weierstrassSmoothLocusCombRule_toNatTrans (k m : ℕ) :
    (weierstrassSmoothLocusCombRule.{u} k m).toNatTrans =
      yoneda.map (weierstrassSmoothInclusion.{u} ≫ weierstrassDiscriminantHom.{u}) :=
  rfl

/-- Applying `Core.pseudo_moduli_morphism_exists_unique` to `weierstrassSmoothLocusCombRule`. -/
theorem weierstrassSmoothLocusCombRule_moduli_morphism (k m : ℕ) :
    ∃! ρ : weierstrassSmoothParamScheme.{u} ⟶ discriminantParamScheme.{u},
      (coarseModuliSpaceYoneda weierstrassSmoothParamScheme.{u}).classify ≫ yoneda.map ρ =
        (weierstrassSmoothLocusCombRule.{u} k m).toNatTrans ≫
          (coarseModuliSpaceYoneda discriminantParamScheme.{u}).classify :=
  pseudo_moduli_morphism_exists_unique
    (weierstrassSmoothLocusCombRule.{u} k m)
    (coarseModuliSpaceYoneda weierstrassSmoothParamScheme.{u})
    (coarseModuliSpaceYoneda discriminantParamScheme.{u})

/-! ## 4. Bridge to `StringTheory.WeierstrassHigherDim` -/

/-- The corrected discriminant pullback `weierstrassDiscIdealUniv.comap (weierstrassCoeffPoint f g)`
coincides with the kernel ideal sheaf of the discriminant locus in
`WeierstrassHigherDim.weierstrassDiscLocus_isPullback`. -/
theorem weierstrassDiscIdealUniv_comap_coeffPoint_eq_ker {R : Type u} [CommRing R]
    (f g : R) :
    weierstrassDiscIdealUniv.{u}.comap (weierstrassCoeffPoint f g) =
      (Spec.map (CommRingCat.ofHom
        (BirkarProblem6.StringTheory.principalQuotMk
          (BirkarProblem6.StringTheory.weierstrassDiscriminant f g)))).ker := by
  let A : CommRingCat.{u} := CommRingCat.of R
  have hL := weierstrassDiscIdealUniv_comap_coeffPoint f g
  have hR := specQuotient_ker_ideal_top_map A
    (Ideal.span ({BirkarProblem6.StringTheory.weierstrassDiscriminant f g} : Set R))
  simp only [BirkarProblem6.StringTheory.weierstrassDiscriminant] at hR
  simp only [BirkarProblem6.StringTheory.principalQuotMk,
    BirkarProblem6.StringTheory.weierstrassDiscriminant]
  apply Scheme.IdealSheafData.ext_of_isAffine
  have hc := congrArg (Ideal.comap (Scheme.ΓSpecIso A).hom.hom) (hL.trans hR.symm)
  have hb := (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.bijective
  rw [Ideal.comap_map_of_bijective (Scheme.ΓSpecIso A).hom.hom hb,
    Ideal.comap_map_of_bijective (Scheme.ΓSpecIso A).hom.hom hb] at hc
  exact hc

/-- Pulling back the corrected discriminant ideal along the arbitrary-dimension affine Weierstrass
projection `WeierstrassHigherDim.weierstrassProj f g` yields the exact kernel ideal sheaf of the
total-space 7-brane divisor in `WeierstrassHigherDim.weierstrassTotal7Brane_isPullback`. -/
theorem weierstrassTotal7Brane_ideal_eq_comap {R : Type u} [CommRing R] (f g : R) :
    (weierstrassDiscIdealUniv.{u}.comap (weierstrassCoeffPoint f g)).comap
        (BirkarProblem6.StringTheory.weierstrassProj f g) =
      (Spec.map (CommRingCat.ofHom
        (BirkarProblem6.StringTheory.principalQuotMk
          (BirkarProblem6.StringTheory.weierstrassAlgMap f g
            (BirkarProblem6.StringTheory.weierstrassDiscriminant f g))))).ker := by
  rw [weierstrassDiscIdealUniv_comap_coeffPoint_eq_ker f g]
  let A : CommRingCat.{u} := CommRingCat.of R
  let B : CommRingCat.{u} := CommRingCat.of (BirkarProblem6.StringTheory.weierstrassRing f g)
  let ψ : A ⟶ B := CommRingCat.ofHom (BirkarProblem6.StringTheory.weierstrassAlgMap f g)
  let ΔR : R := BirkarProblem6.StringTheory.weierstrassDiscriminant f g
  dsimp only [BirkarProblem6.StringTheory.weierstrassScheme,
    BirkarProblem6.StringTheory.weierstrassProj]
  simp only [BirkarProblem6.StringTheory.principalQuotMk]
  apply Scheme.IdealSheafData.ext_of_isAffine
  have hL := ideal_comap_top_map_ΓSpecIso
    (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (Ideal.span ({ΔR} : Set R))))).ker ψ
  rw [specQuotient_ker_ideal_top_map A (Ideal.span ({ΔR} : Set R)),
    Ideal.map_span, Set.image_singleton] at hL
  have hR := specQuotient_ker_ideal_top_map B
    (Ideal.span ({BirkarProblem6.StringTheory.weierstrassAlgMap f g ΔR} : Set B))
  have hc := congrArg (Ideal.comap (Scheme.ΓSpecIso B).hom.hom) (hL.trans hR.symm)
  have hb := (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv.bijective
  rw [Ideal.comap_map_of_bijective (Scheme.ΓSpecIso B).hom.hom hb,
    Ideal.comap_map_of_bijective (Scheme.ΓSpecIso B).hom.hom hb] at hc
  exact hc

/-- Base change of the total-space 7-brane ideal sheaf along `weierstrassScheme_isPullback` matches
the pullback of `weierstrassDiscIdealUniv` at `(φ f, φ g)` along `weierstrassProj (φ f) (φ g)`. -/
theorem weierstrassTotal7Brane_comap_baseChange {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g : R) :
    (Spec.map (CommRingCat.ofHom
      (BirkarProblem6.StringTheory.principalQuotMk
        (BirkarProblem6.StringTheory.weierstrassAlgMap f g
          (BirkarProblem6.StringTheory.weierstrassDiscriminant f g))))).ker.comap
      (Spec.map (CommRingCat.ofHom
        (BirkarProblem6.StringTheory.weierstrassBaseChangeRingHom φ f g))) =
    (weierstrassDiscIdealUniv.{u}.comap (weierstrassCoeffPoint (φ f) (φ g))).comap
      (BirkarProblem6.StringTheory.weierstrassProj (φ f) (φ g)) := by
  have hw :
      Spec.map (CommRingCat.ofHom
        (BirkarProblem6.StringTheory.weierstrassBaseChangeRingHom φ f g)) ≫
          BirkarProblem6.StringTheory.weierstrassProj f g =
        BirkarProblem6.StringTheory.weierstrassProj (φ f) (φ g) ≫
          Spec.map (CommRingCat.ofHom φ) :=
    (BirkarProblem6.StringTheory.weierstrassScheme_isPullback φ f g).w
  calc
    (Spec.map (CommRingCat.ofHom
      (BirkarProblem6.StringTheory.principalQuotMk
        (BirkarProblem6.StringTheory.weierstrassAlgMap f g
          (BirkarProblem6.StringTheory.weierstrassDiscriminant f g))))).ker.comap
      (Spec.map (CommRingCat.ofHom
        (BirkarProblem6.StringTheory.weierstrassBaseChangeRingHom φ f g)))
        = ((weierstrassDiscIdealUniv.{u}.comap (weierstrassCoeffPoint f g)).comap
            (BirkarProblem6.StringTheory.weierstrassProj f g)).comap
            (Spec.map (CommRingCat.ofHom
              (BirkarProblem6.StringTheory.weierstrassBaseChangeRingHom φ f g))) := by
              rw [← weierstrassTotal7Brane_ideal_eq_comap f g]
    _ = (weierstrassDiscIdealUniv.{u}.comap (weierstrassCoeffPoint f g)).comap
          (Spec.map (CommRingCat.ofHom
            (BirkarProblem6.StringTheory.weierstrassBaseChangeRingHom φ f g)) ≫
            BirkarProblem6.StringTheory.weierstrassProj f g) :=
          (Scheme.IdealSheafData.comap_comp
            (weierstrassDiscIdealUniv.{u}.comap (weierstrassCoeffPoint f g))
            (Spec.map (CommRingCat.ofHom
              (BirkarProblem6.StringTheory.weierstrassBaseChangeRingHom φ f g)))
            (BirkarProblem6.StringTheory.weierstrassProj f g)).symm
    _ = (weierstrassDiscIdealUniv.{u}.comap (weierstrassCoeffPoint f g)).comap
          (BirkarProblem6.StringTheory.weierstrassProj (φ f) (φ g) ≫
            Spec.map (CommRingCat.ofHom φ)) := by
          rw [hw]
    _ = weierstrassDiscIdealUniv.{u}.comap
          ((BirkarProblem6.StringTheory.weierstrassProj (φ f) (φ g) ≫
            Spec.map (CommRingCat.ofHom φ)) ≫ weierstrassCoeffPoint f g) :=
          (Scheme.IdealSheafData.comap_comp weierstrassDiscIdealUniv.{u}
            (BirkarProblem6.StringTheory.weierstrassProj (φ f) (φ g) ≫
              Spec.map (CommRingCat.ofHom φ))
            (weierstrassCoeffPoint f g)).symm
    _ = weierstrassDiscIdealUniv.{u}.comap
          (BirkarProblem6.StringTheory.weierstrassProj (φ f) (φ g) ≫
            weierstrassCoeffPoint (φ f) (φ g)) := by
          rw [Category.assoc, weierstrassCoeffPoint_comp]
    _ = (weierstrassDiscIdealUniv.{u}.comap (weierstrassCoeffPoint (φ f) (φ g))).comap
          (BirkarProblem6.StringTheory.weierstrassProj (φ f) (φ g)) :=
          Scheme.IdealSheafData.comap_comp weierstrassDiscIdealUniv.{u}
            (BirkarProblem6.StringTheory.weierstrassProj (φ f) (φ g))
            (weierstrassCoeffPoint (φ f) (φ g))

end BirkarProblem6.Rules

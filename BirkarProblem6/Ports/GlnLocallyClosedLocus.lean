-- Adapted from constantterm/gln (Levent Alpöge), commit
-- 9924a353b78b2920c20fdf585ae0e302d6206451, Apache License 2.0 (see NOTICE).
-- Upstream paths:
--   AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/Schemes/Immersions/ClosedVanishingLocus.lean
--   AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/Schemes/Immersions/LocallyClosedLocus.lean
-- Local path: BirkarProblem6/Ports/GlnLocallyClosedLocus.lean
--
-- Import/namespace changes: upstream imports `Mathlib` together with the gln-internal module
-- `AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand`, which only defines the
-- `p2m_exact_reverting` / `p2m_reactivate` porting macros.  That module is not ported: each
-- `p2m_exact_reverting` invocation is replaced by the proof it dispatches to (the `S_*`
-- wrapper theorem is dropped and its body inlined), and the `p2m_reactivate` calls (they only
-- re-activate the scoped `simp` set of an already closed namespace) are dropped.  Upstream
-- states the three public theorems in the root `AlgebraicGeometry.Scheme` namespace as aliases
-- of `FermatProofs.S_*` wrapper declarations; here every declaration is stated directly in
-- `BirkarProblem6.Ports.GlnLocallyClosedLocus` (upstream's inner namespaces `G0` / `O0` are
-- renamed `ClosedImmersionLocus` / `OpenLocus`, `LocallyClosedRepresentability` is kept).
-- Every statement is unchanged; see the module docstring for the correspondence table.
--
-- Compiler options: upstream elaborates this material inside the `s2_L1` lean_lib
-- (`AlgebraicGeometry.CurvesAndAbelianSchemes`) of its `lakefile.toml`, whose `leanOptions` are
-- `autoImplicit = false`, `backward.isDefEq.respectTransparency.types = false`,
-- `maxHeartbeats = 4000000` and `synthInstance.maxHeartbeats = 400000`.  This repository builds
-- every module with the toolchain defaults, and several of the upstream proofs below rely on
-- `isDefEq` unfolding `IdealSheafData.subschemeCover` and the `Scheme.affineOpens` subtype, so
-- the same four options are set at the top of this file: that restores exactly the environment
-- the upstream proofs were elaborated in.  No proof or statement is changed.

import Mathlib

/-!
# Functor-of-points open and locally closed loci: the representation theorems

Two representation theorems from `constantterm/gln`, ported verbatim apart from the
attribution/namespace layer.  Both convert a **base-change-stable condition on `R`-valued
points** of a scheme `E` into an actual subscheme of `E`, and both are pure `Mathlib`
(no scheme-level machinery beyond affine opens and closed subschemes).

## 1. Open loci, with the `↔ univ` maximality clause

`exists_opens_forall_range_subset_iff_eq_univ_of_forall_isOpen` (upstream
`AlgebraicGeometry.Scheme.exists_opens_forall_range_subset_iff_eq_univ_of_forall_isOpen`):
given

* `U R s ⊆ Spec R` for every ring `R` and every test point `s : Spec R ⟶ E`,
* `hUopen`: each `U R s` is **open**,
* `hU : U R' (Spec.map ψ ≫ s) = (Spec.map ψ).base ⁻¹' (U R s)`: `U` is **base-change stable**,

there is an open subscheme `V : E.Opens` with

* `s.base ⁻¹' V = U R s` for **every** test point `s`: the functor-of-points description of `V`
  is exactly `U`, hence `V` is *determined* by `U`; and
* `Set.range s.base ⊆ V ↔ U R s = Set.univ`: a test point factors through `V` **iff** the
  condition `U` holds at *every* point of `Spec R`.

The second conjunct is the formal **maximality clause**: if `V` is the open subscheme cut out
by a pointwise condition `U`, then nothing bigger is base-change closed with `U` still holding
everywhere (compare `BirkarProblem6.Rules.WeierstrassA3Maximality`).

The proof takes `V` to be the union over the affine opens `W` of `E` of the image of
`U (Γ(E, W)) W.fromSpec ⊆ Spec Γ(E, W)` under the open immersion `W.fromSpec`, using that the
affine opens form a basis of `E` (`Scheme.isBasis_affineOpens`) and that `U` pulls back along
`Spec.map` of ring maps between the chart rings.

## 2. Closed subschemes from base-change-stable ideals

`exists_isClosedImmersion_forall_exists_comp_eq_iff_ideal_eq_bot` (upstream
`AlgebraicGeometry.Scheme.exists_isClosedImmersion_forall_exists_comp_eq_iff_ideal_eq_bot`):
a base-change-stable assignment `I R s : Ideal R` (`I R' (Spec.map ψ ≫ s) = (I R s).map ψ`)
of an ideal to every test point is represented by a closed immersion `ι : Z ⟶ E`
(`Z = (I).subscheme`, the subscheme of the `IdealSheafData` glued from the chart ideals): a test
point `s` factors through `Z` iff `I R s = ⊥`.

## 3. Locally closed loci

`exists_isOpenImmersion_isClosedImmersion_forall_exists_comp_eq_iff_of_ideal_of_isOpen`
(upstream
`AlgebraicGeometry.Scheme.exists_isOpenImmersion_isClosedImmersion_forall_exists_comp_eq_iff_of_ideal_of_isOpen`):
an **alternation** ideal / open-condition / ideal / open-condition (`I₁`, `U₂`, `I₃`, `U₄`),
each base-change stable (the sets only being asked for at points where the preceding ideal
vanishes), is represented by an open ∩ closed ∩ open ∩ closed chain
`H ⟶ C₂ ⟶ V₁ ⟶ C₁ ⟶ E`; a test point factors through `H` iff all four conditions hold on all
of `Spec R`.  The proof is four applications of parts 2 and 1, with the `follow`-step
`LocallyClosedRepresentability.exists_comp_ι_eq_iff` converting "factors through the open
subscheme `U`" into `Set.range ⊆ U`.

## Correspondence with upstream

| upstream | this file |
| --- | --- |
| `AlgebraicGeometry.Scheme.exists_opens_forall_range_subset_iff_eq_univ_of_forall_isOpen` | same name |
| `AlgebraicGeometry.Scheme.exists_isClosedImmersion_forall_exists_comp_eq_iff_ideal_eq_bot` | same name |
| `AlgebraicGeometry.Scheme.exists_isOpenImmersion_isClosedImmersion_forall_exists_comp_eq_iff_of_ideal_of_isOpen` | same name |
| `FermatProofs.S_...exists_opens_....O0.{chartSet,isOpen_chartSet,Vopen,mem_Vopen_iff,ψV,fromSpec_eq_specMap_ψV,exists_local,preimage_Vopen_eq,main}` | `OpenLocus.*` |
| `FermatProofs.S_...ideal_eq_bot.G0.{idealOf,idealOf_map,J,J_ideal,ψV,fromSpec_eq_specMap_ψV,exists_theta,iSup_small_eq_top,main}` | `ClosedImmersionLocus.*` |
| `FermatProofs.S_...of_ideal_of_isOpen.LocallyClosedRepresentability.{congr_dependent_proof_one,congr_dependent_proof_two,congr_dependent_proof_three,exists_comp_ι_eq_iff}` | `LocallyClosedRepresentability.*` |

Every declaration name inside those namespaces is unchanged; the public theorems live in
`BirkarProblem6.Ports.GlnLocallyClosedLocus` (upstream: root `AlgebraicGeometry.Scheme`).
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace BirkarProblem6.Ports.GlnLocallyClosedLocus

/-! ## 1. A closed subscheme representing a base-change-stable ideal -/

section IdealVanishingLocus

namespace ClosedImmersionLocus

variable (E : Scheme.{u})
  (I : ∀ (R : Type u) [CommRing R], (Spec (CommRingCat.of R) ⟶ E) → Ideal R)
  (hI : ∀ (R R' : Type u) [CommRing R] [CommRing R'] (ψ : R →+* R') (s : Spec (CommRingCat.of R) ⟶ E),
      I R' (Spec.map (CommRingCat.ofHom ψ) ≫ s) = (I R s).map ψ)

def idealOf (U : E.affineOpens) : Ideal Γ(E, U) := I (Γ(E, U)) U.2.fromSpec

include hI in
theorem idealOf_map {U V : E.affineOpens} (h : V.1 ≤ U.1) :
    (idealOf E I U).map (E.presheaf.map (homOfLE h).op).hom = idealOf E I V := by
  unfold idealOf
  rw [← hI, CommRingCat.ofHom_hom, IsAffineOpen.map_fromSpec U.2 V.2 (homOfLE h).op]

def J : E.IdealSheafData where
  ideal U := idealOf E I U
  map_ideal_basicOpen U f := by
    have h := idealOf_map E I hI (U := U) (V := E.affineBasicOpen f) (E.basicOpen_le f)
    exact h

@[scoped simp] theorem J_ideal (U : E.affineOpens) : (J E I hI).ideal U = I (Γ(E, U)) U.2.fromSpec := rfl

section AffinePoints

variable (R : Type u) [CommRing R]

def ψV (V : (Spec (CommRingCat.of R)).affineOpens) : R →+* Γ(Spec (CommRingCat.of R), V) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (CommRingCat.of R)).presheaf.map (homOfLE le_top).op).hom

theorem fromSpec_eq_specMap_ψV (V : (Spec (CommRingCat.of R)).affineOpens) :
    V.2.fromSpec = Spec.map (CommRingCat.ofHom (ψV R V)) := by
  rw [ψV, CommRingCat.ofHom_hom, Spec.map_comp, ← IsAffineOpen.fromSpec_toSpecΓ, Category.assoc,
    ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

end AffinePoints

variable {E}

include hI in

theorem exists_theta {R : Type u} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E)
    (U : E.affineOpens) (V : (Spec (CommRingCat.of R)).affineOpens) (hV : V.1 ≤ s ⁻¹ᵁ U.1) :
    ∃ θ : Γ(E, U) ⟶ Γ(Spec (CommRingCat.of R), V),
      Spec.map θ ≫ U.2.fromSpec = V.2.fromSpec ≫ s ∧
      (idealOf E I U).map θ.hom = (I R s).map (ψV R V) := by
  have hrange : Set.range (V.2.fromSpec ≫ s) ⊆ Set.range U.1.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hy : V.2.fromSpec y ∈ (V.1 : Set _) := by
      have : V.2.fromSpec y ∈ Set.range V.2.fromSpec := ⟨y, rfl⟩
      rwa [IsAffineOpen.range_fromSpec] at this
    exact hV hy
  obtain ⟨θ, hθ⟩ := Spec.map_surjective (IsOpenImmersion.lift U.1.ι _ hrange ≫ U.2.isoSpec.hom)
  refine ⟨θ, ?_, ?_⟩
  · rw [hθ, Category.assoc, ← IsAffineOpen.isoSpec_inv_ι (hU := U.2), U.2.isoSpec.hom_inv_id_assoc, IsOpenImmersion.lift_fac]
  · have h1 := hI (Γ(E, U)) (Γ(Spec (CommRingCat.of R), V)) θ.hom U.2.fromSpec
    rw [CommRingCat.ofHom_hom] at h1
    have h2 := hI R (Γ(Spec (CommRingCat.of R), V)) (ψV R V) s
    rw [← fromSpec_eq_specMap_ψV] at h2
    unfold idealOf
    rw [← h1, ← h2]
    congr 1
    rw [hθ, Category.assoc, ← IsAffineOpen.isoSpec_inv_ι (hU := U.2), U.2.isoSpec.hom_inv_id_assoc, IsOpenImmersion.lift_fac]

theorem iSup_small_eq_top {R : Type u} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E) :
    (⨆ V : {V : (Spec (CommRingCat.of R)).affineOpens // ∃ U : E.affineOpens, V.1 ≤ s ⁻¹ᵁ U.1}, V.1.1) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨U, hU, hxU, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp E.isBasis_affineOpens)
    (TopologicalSpace.Opens.mem_top (s x))
  obtain ⟨V, hVaff, hxV, hVle⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Spec (CommRingCat.of R)).isBasis_affineOpens) (show x ∈ s ⁻¹ᵁ U from hxU)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hVaff⟩, ⟨U, hU⟩, hVle⟩, hxV⟩

include hI in

theorem main : ∃ (Z : Scheme.{u}) (ι : Z ⟶ E), IsClosedImmersion ι ∧
      ∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E),
        (∃ z : Spec (CommRingCat.of R) ⟶ Z, z ≫ ι = s) ↔ I R s = ⊥ := by
  refine ⟨(J E I hI).subscheme, (J E I hI).subschemeι, inferInstance, fun R _ s => ?_⟩

  let ι₀ := {V : (Spec (CommRingCat.of R)).affineOpens // ∃ U : E.affineOpens, V.1 ≤ s ⁻¹ᵁ U.1}
  have hU : ∀ V : ι₀, ∃ U : E.affineOpens, V.1.1 ≤ s ⁻¹ᵁ U.1 := fun V => V.2
  choose Uof hUof using hU
  have hloc : ∀ V : ι₀, ∃ θ : Γ(E, Uof V) ⟶ Γ(Spec (CommRingCat.of R), V.1),
      Spec.map θ ≫ (Uof V).2.fromSpec = V.1.2.fromSpec ≫ s ∧
      (idealOf E I (Uof V)).map θ.hom = (I R s).map (ψV R V.1) := fun V => exists_theta I hI s (Uof V) V.1 (hUof V)
  choose θ hθ₁ hθ₂ using hloc
  constructor
  ·
    rintro ⟨z, hz⟩
    have hlocal : ∀ V : ι₀, (I R s).map (ψV R V.1) = ⊥ := by
      intro V
      rw [← hθ₂]

      have hr : Set.range (V.1.2.fromSpec ≫ z) ⊆ Set.range ((J E I hI).subschemeCover.f (Uof V)) := by
        rintro _ ⟨y, rfl⟩
        rw [← Scheme.Hom.coe_opensRange, Scheme.IdealSheafData.opensRange_subschemeCover_map]
        show (J E I hI).subschemeι (z (V.1.2.fromSpec y)) ∈ ((Uof V) : E.Opens)
        rw [← Scheme.Hom.comp_apply z, hz]
        have hy : V.1.2.fromSpec y ∈ (V.1.1 : Set _) := by
          have : V.1.2.fromSpec y ∈ Set.range V.1.2.fromSpec := ⟨y, rfl⟩
          rwa [IsAffineOpen.range_fromSpec] at this
        exact hUof V hy
      obtain ⟨w, hw⟩ : ∃ w : Spec Γ(Spec (CommRingCat.of R), V.1) ⟶ Spec ((J E I hI).subschemeCover.X (Uof V)),
          w ≫ (J E I hI).subschemeCover.f (Uof V) = V.1.2.fromSpec ≫ z :=
        ⟨IsOpenImmersion.lift ((J E I hI).subschemeCover.f (Uof V)) (V.1.2.fromSpec ≫ z) hr,
          IsOpenImmersion.lift_fac ((J E I hI).subschemeCover.f (Uof V)) (V.1.2.fromSpec ≫ z) hr⟩
      obtain ⟨θ', hθ'⟩ := Spec.map_surjective w
      have e1 : (J E I hI).subschemeCover.f (Uof V) ≫ (J E I hI).subschemeι =
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((J E I hI).ideal (Uof V)))) ≫ (Uof V).2.fromSpec := by
        rw [Scheme.IdealSheafData.subschemeCover_map_subschemeι, Scheme.IdealSheafData.glueDataObjι_ι]
      have hcomp : w ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((J E I hI).ideal (Uof V)))) = Spec.map (θ V) := by
        rw [← cancel_mono (Uof V).2.fromSpec, Category.assoc]
        erw [← e1]
        rw [← Category.assoc, hw, Category.assoc, hz, hθ₁]
      rw [← hθ', ← Spec.map_comp] at hcomp
      have hfac := Spec.map_injective hcomp

      rw [← hfac, CommRingCat.hom_comp, ← Ideal.map_map]
      show ((idealOf E I (Uof V)).map (Ideal.Quotient.mk (idealOf E I (Uof V)))).map _ = ⊥
      rw [Ideal.map_quotient_self, Ideal.map_bot]

    rw [eq_bot_iff]
    intro x hx
    let σ : Γ(Spec (CommRingCat.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).inv x
    have hσ : σ = 0 := by
      apply TopCat.Sheaf.eq_of_locally_eq' (Spec (CommRingCat.of R)).sheaf (fun V : ι₀ => V.1.1) ⊤
        (fun V => homOfLE le_top) (by rw [iSup_small_eq_top])
      intro V
      erw [map_zero]
      have hm : ψV R V.1 x ∈ (I R s).map (ψV R V.1) := Ideal.mem_map_of_mem _ hx
      rw [hlocal V, Ideal.mem_bot] at hm
      exact hm
    have : x = (Scheme.ΓSpecIso (.of R)).hom σ := by
      show x = ((Scheme.ΓSpecIso (.of R)).inv ≫ (Scheme.ΓSpecIso (.of R)).hom) x
      rw [Iso.inv_hom_id]; rfl
    rw [this, hσ, map_zero]
    exact Ideal.zero_mem _
  ·
    intro hs
    have hker : ∀ (V : ι₀), ∀ a ∈ idealOf E I (Uof V), (θ V).hom a = 0 := by
      intro V a ha
      have h := hθ₂ V
      rw [hs, Ideal.map_bot, Ideal.map_eq_bot_iff_le_ker] at h
      exact h ha
    have e1 : ∀ V : ι₀, (J E I hI).subschemeCover.f (Uof V) ≫ (J E I hI).subschemeι =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((J E I hI).ideal (Uof V)))) ≫ (Uof V).2.fromSpec := by
      intro V
      rw [Scheme.IdealSheafData.subschemeCover_map_subschemeι, Scheme.IdealSheafData.glueDataObjι_ι]
    let zloc : ∀ V : ι₀, (V.1.1 : Scheme.{u}) ⟶ (J E I hI).subscheme := fun V =>
      V.1.2.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift _ (θ V).hom (hker V))) ≫
        (J E I hI).subschemeCover.f (Uof V)
    have hzloc : ∀ V : ι₀, zloc V ≫ (J E I hI).subschemeι = V.1.1.ι ≫ s := by
      intro V
      simp only [zloc, Category.assoc]
      erw [e1 V]
      erw [← Spec.map_comp_assoc]
      have : CommRingCat.ofHom (Ideal.Quotient.mk ((J E I hI).ideal (Uof V))) ≫
          CommRingCat.ofHom (Ideal.Quotient.lift (idealOf E I (Uof V)) (θ V).hom (hker V)) = θ V := by
        ext a; rfl
      erw [this]
      rw [hθ₁, ← Category.assoc, IsAffineOpen.isoSpec_hom, IsAffineOpen.toSpecΓ_fromSpec]
    let 𝒱 : (Spec (CommRingCat.of R)).OpenCover :=
      Scheme.Cover.mkOfCovers ι₀ (fun V => (V.1.1 : Scheme.{u})) (fun V => V.1.1.ι) (by
        intro x
        have hx : x ∈ (⨆ V : ι₀, V.1.1) := by rw [iSup_small_eq_top]; trivial
        obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
        exact ⟨V, ⟨x, hV⟩, rfl⟩)
    refine ⟨𝒱.glueMorphisms zloc ?_, ?_⟩
    · intro V W
      rw [← cancel_mono (J E I hI).subschemeι]
      have h1 : (pullback.fst (𝒱.f V) (𝒱.f W) ≫ zloc V) ≫ (J E I hI).subschemeι =
          (pullback.fst (𝒱.f V) (𝒱.f W) ≫ 𝒱.f V) ≫ s := by
        rw [Category.assoc, Category.assoc]; exact congrArg (pullback.fst (𝒱.f V) (𝒱.f W) ≫ ·) (hzloc V)
      have h2 : (pullback.snd (𝒱.f V) (𝒱.f W) ≫ zloc W) ≫ (J E I hI).subschemeι =
          (pullback.snd (𝒱.f V) (𝒱.f W) ≫ 𝒱.f W) ≫ s := by
        rw [Category.assoc, Category.assoc]; exact congrArg (pullback.snd (𝒱.f V) (𝒱.f W) ≫ ·) (hzloc W)
      rw [h1, h2, pullback.condition]
    · apply Scheme.Cover.hom_ext 𝒱
      intro V
      rw [← Category.assoc, Scheme.Cover.ι_glueMorphisms]
      exact hzloc V


end ClosedImmersionLocus

end IdealVanishingLocus

/-- **Closed subscheme of a base-change-stable ideal** (upstream
`AlgebraicGeometry.Scheme.exists_isClosedImmersion_forall_exists_comp_eq_iff_ideal_eq_bot`).

Given an assignment `I` of an ideal `I R s : Ideal R` to every `R`-valued point `s` of `E`,
stable under base change `ψ : R →+* R'`, there is a closed subscheme `ι : Z ⟶ E` such that `s`
factors through `Z` if and only if `I R s = ⊥`. -/
theorem exists_isClosedImmersion_forall_exists_comp_eq_iff_ideal_eq_bot
    (E : Scheme.{u})
    (I : ∀ (R : Type u) [CommRing R], (Spec (CommRingCat.of R) ⟶ E) → Ideal R)
    (hI : ∀ (R R' : Type u) [CommRing R] [CommRing R'] (ψ : R →+* R') (s : Spec (CommRingCat.of R) ⟶ E),
      I R' (Spec.map (CommRingCat.ofHom ψ) ≫ s) = (I R s).map ψ) :
    ∃ (Z : Scheme.{u}) (ι : Z ⟶ E), IsClosedImmersion ι ∧
      ∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E),
        (∃ z : Spec (CommRingCat.of R) ⟶ Z, z ≫ ι = s) ↔ I R s = ⊥ :=
  ClosedImmersionLocus.main I hI

/-! ## 2. Locally closed representability: the factoring bookkeeping -/

namespace LocallyClosedRepresentability

theorem congr_dependent_proof_one {α : Sort*} {β : Sort*} {P : α → Prop} (F : ∀ a, P a → β) {a a' : α} (e : a = a')
    (h : P a) (h' : P a') : F a h = F a' h' := by subst e; rfl

theorem congr_dependent_proof_two {α : Sort*} {β : Sort*} {P : α → Prop} {Q : ∀ a, P a → Prop} (F : ∀ a (h : P a), Q a h → β) {a a' : α}
    (e : a = a') (h : P a) (h' : P a') (k : Q a h) (k' : Q a' h') : F a h k = F a' h' k' := by subst e; rfl

theorem congr_dependent_proof_three {α : Sort*} {β : Sort*} {P : α → Prop} {Q : ∀ a, P a → Prop} {S : ∀ a (h : P a), Q a h → Prop}
    (F : ∀ a (h : P a) (k : Q a h), S a h k → β) {a a' : α}
    (e : a = a') (h : P a) (h' : P a') (k : Q a h) (k' : Q a' h') (l : S a h k) (l' : S a' h' k') :
    F a h k l = F a' h' k' l' := by subst e; rfl

theorem exists_comp_ι_eq_iff {X : Scheme.{u}} (U : X.Opens) {Y : Scheme.{u}} (t : Y ⟶ X) :
    (∃ z : Y ⟶ ↑U, z ≫ U.ι = t) ↔ Set.range t.base ⊆ (U : Set X) := by
  constructor
  · rintro ⟨z, rfl⟩
    rintro _ ⟨y, rfl⟩
    rw [← Scheme.Opens.range_ι U]
    exact ⟨z.base y, by simp [Scheme.Hom.comp_base]⟩
  · intro h
    refine ⟨IsOpenImmersion.lift U.ι t (by rwa [Scheme.Opens.range_ι]), IsOpenImmersion.lift_fac _ _ _⟩


end LocallyClosedRepresentability

/-! ## 3. An open subscheme representing a base-change-stable open condition -/

section FunctorOfPointsOpenLocus

namespace OpenLocus

variable (E : Scheme.{u})
  (U : ∀ (R : Type u) [CommRing R], (Spec (CommRingCat.of R) ⟶ E) → Set ↥(Spec (CommRingCat.of R)))
  (hUopen : ∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E), IsOpen (U R s))
  (hU : ∀ (R R' : Type u) [CommRing R] [CommRing R'] (ψ : R →+* R') (s : Spec (CommRingCat.of R) ⟶ E),
      U R' (Spec.map (CommRingCat.ofHom ψ) ≫ s) = (Spec.map (CommRingCat.ofHom ψ)).base ⁻¹' (U R s))

def chartSet (W : E.affineOpens) : Set E := W.2.fromSpec.base '' (U (Γ(E, W)) W.2.fromSpec)

include hUopen in
theorem isOpen_chartSet (W : E.affineOpens) : IsOpen (chartSet E U W) :=
  W.2.fromSpec.isOpenEmbedding.isOpenMap _ (hUopen _ _)

def Vopen : E.Opens := ⟨⋃ W : E.affineOpens, chartSet E U W, isOpen_iUnion fun W => isOpen_chartSet E U hUopen W⟩

theorem mem_Vopen_iff (e : E) : e ∈ (Vopen E U hUopen : Set E) ↔ ∃ W : E.affineOpens, e ∈ chartSet E U W := by
  show e ∈ (⋃ W : E.affineOpens, chartSet E U W) ↔ _
  exact Set.mem_iUnion

section AffinePoints

variable (R : Type u) [CommRing R]

def ψV (V : (Spec (CommRingCat.of R)).affineOpens) : R →+* Γ(Spec (CommRingCat.of R), V) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (CommRingCat.of R)).presheaf.map (homOfLE le_top).op).hom

theorem fromSpec_eq_specMap_ψV (V : (Spec (CommRingCat.of R)).affineOpens) :
    V.2.fromSpec = Spec.map (CommRingCat.ofHom (ψV R V)) := by
  rw [ψV, CommRingCat.ofHom_hom, Spec.map_comp, ← IsAffineOpen.fromSpec_toSpecΓ, Category.assoc,
    ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

end AffinePoints

variable {E}

include hU in

theorem exists_local {R : Type u} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E)
    (W : E.affineOpens) (x : ↥(Spec (CommRingCat.of R))) (hx : s.base x ∈ (W.1 : Set E)) :
    ∃ (V : (Spec (CommRingCat.of R)).affineOpens) (θ : Γ(E, W) ⟶ Γ(Spec (CommRingCat.of R), V))
      (y : ↥(Spec Γ(Spec (CommRingCat.of R), V))),
      V.2.fromSpec.base y = x ∧
      Spec.map θ ≫ W.2.fromSpec = V.2.fromSpec ≫ s ∧
      V.2.fromSpec.base ⁻¹' (U R s) = (Spec.map θ).base ⁻¹' (U (Γ(E, W)) W.2.fromSpec) := by
  obtain ⟨V, hVaff, hxV, hVle⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Spec (CommRingCat.of R)).isBasis_affineOpens) (show x ∈ s ⁻¹ᵁ W.1 from hx)
  let VV : (Spec (CommRingCat.of R)).affineOpens := ⟨V, hVaff⟩
  have hrange : Set.range (VV.2.fromSpec ≫ s).base ⊆ Set.range W.1.ι.base := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hy : VV.2.fromSpec.base y ∈ (V : Set _) := by
      have : VV.2.fromSpec.base y ∈ Set.range VV.2.fromSpec.base := ⟨y, rfl⟩
      rwa [IsAffineOpen.range_fromSpec] at this
    rw [Scheme.Hom.comp_apply]
    exact hVle hy
  obtain ⟨θ, hθ⟩ := Spec.map_surjective (IsOpenImmersion.lift W.1.ι _ hrange ≫ W.2.isoSpec.hom)
  have hfac : Spec.map θ ≫ W.2.fromSpec = VV.2.fromSpec ≫ s := by
    rw [hθ, Category.assoc, ← IsAffineOpen.isoSpec_inv_ι (hU := W.2), W.2.isoSpec.hom_inv_id_assoc, IsOpenImmersion.lift_fac]
  have hxr : x ∈ Set.range VV.2.fromSpec.base := by rw [IsAffineOpen.range_fromSpec]; exact hxV
  obtain ⟨y, hy⟩ := hxr
  refine ⟨VV, θ, y, hy, hfac, ?_⟩
  have h1 := hU (Γ(E, W)) (Γ(Spec (CommRingCat.of R), V)) θ.hom W.2.fromSpec
  rw [CommRingCat.ofHom_hom] at h1
  have h2 := hU R (Γ(Spec (CommRingCat.of R), V)) (ψV R VV) s
  rw [← fromSpec_eq_specMap_ψV] at h2
  rw [← h1, ← h2, hfac]

include hUopen hU in
theorem preimage_Vopen_eq {R : Type u} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E) :
    s.base ⁻¹' (Vopen E U hUopen : Set E) = U R s := by
  ext x
  simp only [Set.mem_preimage, mem_Vopen_iff]
  constructor
  · rintro ⟨W, z, hz, hzx⟩

    have hxW : s.base x ∈ (W.1 : Set E) := by
      rw [← hzx, ← IsAffineOpen.range_fromSpec (hU := W.2)]; exact ⟨z, rfl⟩
    obtain ⟨V, θ, y, hyx, hfac, hpre⟩ := exists_local U hU s W x hxW
    have hzy : (Spec.map θ).base y = z := by
      apply W.2.fromSpec.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, hfac, Scheme.Hom.comp_apply, hyx, hzx]
    have : y ∈ V.2.fromSpec.base ⁻¹' (U R s) := by
      rw [hpre, Set.mem_preimage, hzy]; exact hz
    rw [Set.mem_preimage] at this
    rw [← hyx]; exact this
  · intro hx
    obtain ⟨W', hW', hxW, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp E.isBasis_affineOpens)
      (TopologicalSpace.Opens.mem_top (s.base x))
    let W : E.affineOpens := ⟨W', hW'⟩
    obtain ⟨V, θ, y, hyx, hfac, hpre⟩ := exists_local U hU s W x hxW
    have hy : y ∈ V.2.fromSpec.base ⁻¹' (U R s) := by rw [Set.mem_preimage, hyx]; exact hx
    rw [hpre] at hy
    refine ⟨W, (Spec.map θ).base y, hy, ?_⟩
    rw [← Scheme.Hom.comp_apply, hfac, Scheme.Hom.comp_apply, hyx]

include hUopen hU in
theorem main : ∃ V : E.Opens,
      (∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E), s.base ⁻¹' (V : Set E) = U R s) ∧
      ∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E),
        Set.range s.base ⊆ (V : Set E) ↔ U R s = Set.univ := by
  refine ⟨Vopen E U hUopen, fun R _ s => preimage_Vopen_eq U hUopen hU s, fun R _ s => ?_⟩
  rw [← Set.preimage_eq_univ_iff, preimage_Vopen_eq U hUopen hU s]


end OpenLocus

end FunctorOfPointsOpenLocus

/-- **Open subscheme of a base-change-stable open condition, with the maximality clause**
(upstream
`AlgebraicGeometry.Scheme.exists_opens_forall_range_subset_iff_eq_univ_of_forall_isOpen`).

If `U R s ⊆ Spec R` is an open subset for every test point `s : Spec (CommRingCat.of R) ⟶ E`
and `U` is stable under base change, then there is `V : E.Opens` with `s.base ⁻¹' V = U R s`
for every `s`, and moreover a test point `s` factors through `V` if and only if `U R s` is
*all* of `Spec R`. -/
theorem exists_opens_forall_range_subset_iff_eq_univ_of_forall_isOpen
    (E : Scheme.{u})
    (U : ∀ (R : Type u) [CommRing R], (Spec (CommRingCat.of R) ⟶ E) → Set ↥(Spec (CommRingCat.of R)))
    (hUopen : ∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E), IsOpen (U R s))
    (hU : ∀ (R R' : Type u) [CommRing R] [CommRing R'] (ψ : R →+* R') (s : Spec (CommRingCat.of R) ⟶ E),
      U R' (Spec.map (CommRingCat.ofHom ψ) ≫ s) = (Spec.map (CommRingCat.ofHom ψ)).base ⁻¹' (U R s)) :
    ∃ V : E.Opens,
      (∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E), s.base ⁻¹' (V : Set E) = U R s) ∧
      ∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E),
        Set.range s.base ⊆ (V : Set E) ↔ U R s = Set.univ :=
  OpenLocus.main U hUopen hU

/-! ## 4. Locally closed representability: the four-step construction -/

/-- **Locally closed locus of an ideal / open / ideal / open alternation** (upstream
`AlgebraicGeometry.Scheme.exists_isOpenImmersion_isClosedImmersion_forall_exists_comp_eq_iff_of_ideal_of_isOpen`).

A base-change-stable chain `I₁` (ideal), `U₂` (open condition, asked for where `I₁ = ⊥`),
`I₃` (ideal, asked for where `I₁ = ⊥` and `U₂ = univ`) and `U₄` (open condition, asked for
where the preceding three hold) is represented by a chain
`H ⟶ C₂ ⟶ V₁ ⟶ C₁ ⟶ E` of open and closed immersions; a test point of `E` factors through `H`
if and only if the whole chain of conditions holds on all of `Spec R`. -/
theorem exists_isOpenImmersion_isClosedImmersion_forall_exists_comp_eq_iff_of_ideal_of_isOpen
    (E : Scheme.{u})
    (I₁ : ∀ (R : Type u) [CommRing R], (Spec (CommRingCat.of R) ⟶ E) → Ideal R)
    (hI₁ : ∀ (R R' : Type u) [CommRing R] [CommRing R'] (ψ : R →+* R') (s : Spec (CommRingCat.of R) ⟶ E),
      I₁ R' (Spec.map (CommRingCat.ofHom ψ) ≫ s) = (I₁ R s).map ψ)
    (U₂ : ∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E), I₁ R s = ⊥ → Set ↥(Spec (CommRingCat.of R)))
    (hU₂open : ∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E) (h₁ : I₁ R s = ⊥), IsOpen (U₂ R s h₁))
    (hU₂ : ∀ (R R' : Type u) [CommRing R] [CommRing R'] (ψ : R →+* R') (s : Spec (CommRingCat.of R) ⟶ E)
      (h₁ : I₁ R s = ⊥) (h₁' : I₁ R' (Spec.map (CommRingCat.ofHom ψ) ≫ s) = ⊥),
      U₂ R' (Spec.map (CommRingCat.ofHom ψ) ≫ s) h₁' = (Spec.map (CommRingCat.ofHom ψ)).base ⁻¹' (U₂ R s h₁))
    (I₃ : ∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E) (h₁ : I₁ R s = ⊥),
      U₂ R s h₁ = Set.univ → Ideal R)
    (hI₃ : ∀ (R R' : Type u) [CommRing R] [CommRing R'] (ψ : R →+* R') (s : Spec (CommRingCat.of R) ⟶ E)
      (h₁ : I₁ R s = ⊥) (h₂ : U₂ R s h₁ = Set.univ)
      (h₁' : I₁ R' (Spec.map (CommRingCat.ofHom ψ) ≫ s) = ⊥) (h₂' : U₂ R' (Spec.map (CommRingCat.ofHom ψ) ≫ s) h₁' = Set.univ),
      I₃ R' (Spec.map (CommRingCat.ofHom ψ) ≫ s) h₁' h₂' = (I₃ R s h₁ h₂).map ψ)
    (U₄ : ∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E) (h₁ : I₁ R s = ⊥) (h₂ : U₂ R s h₁ = Set.univ),
      I₃ R s h₁ h₂ = ⊥ → Set ↥(Spec (CommRingCat.of R)))
    (hU₄open : ∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E) (h₁ : I₁ R s = ⊥) (h₂ : U₂ R s h₁ = Set.univ)
      (h₃ : I₃ R s h₁ h₂ = ⊥), IsOpen (U₄ R s h₁ h₂ h₃))
    (hU₄ : ∀ (R R' : Type u) [CommRing R] [CommRing R'] (ψ : R →+* R') (s : Spec (CommRingCat.of R) ⟶ E)
      (h₁ : I₁ R s = ⊥) (h₂ : U₂ R s h₁ = Set.univ) (h₃ : I₃ R s h₁ h₂ = ⊥)
      (h₁' : I₁ R' (Spec.map (CommRingCat.ofHom ψ) ≫ s) = ⊥) (h₂' : U₂ R' (Spec.map (CommRingCat.ofHom ψ) ≫ s) h₁' = Set.univ)
      (h₃' : I₃ R' (Spec.map (CommRingCat.ofHom ψ) ≫ s) h₁' h₂' = ⊥),
      U₄ R' (Spec.map (CommRingCat.ofHom ψ) ≫ s) h₁' h₂' h₃' = (Spec.map (CommRingCat.ofHom ψ)).base ⁻¹' (U₄ R s h₁ h₂ h₃)) :
    ∃ (H C₂ V₁ C₁ : Scheme.{u}) (j₄ : H ⟶ C₂) (j₃ : C₂ ⟶ V₁) (j₂ : V₁ ⟶ C₁) (j₁ : C₁ ⟶ E),
      IsOpenImmersion j₄ ∧ IsClosedImmersion j₃ ∧ IsOpenImmersion j₂ ∧ IsClosedImmersion j₁ ∧
      ∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E),
        (∃ h : Spec (CommRingCat.of R) ⟶ H, h ≫ j₄ ≫ j₃ ≫ j₂ ≫ j₁ = s) ↔
          ∃ (h₁ : I₁ R s = ⊥) (h₂ : U₂ R s h₁ = Set.univ) (h₃ : I₃ R s h₁ h₂ = ⊥), U₄ R s h₁ h₂ h₃ = Set.univ := by
  classical

  obtain ⟨C₁, j₁, hj₁, iff₁⟩ :=
    exists_isClosedImmersion_forall_exists_comp_eq_iff_ideal_eq_bot E I₁ hI₁
  have p₁ : ∀ (R : Type u) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ C₁), I₁ R (t ≫ j₁) = ⊥ :=
    fun R _ t => (iff₁ R (t ≫ j₁)).mp ⟨t, rfl⟩

  let U₂' : ∀ (R : Type u) [CommRing R], (Spec (CommRingCat.of R) ⟶ C₁) → Set ↥(Spec (CommRingCat.of R)) :=
    fun R _ t => U₂ R (t ≫ j₁) (p₁ R t)
  have hU₂'open : ∀ (R : Type u) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ C₁), IsOpen (U₂' R t) :=
    fun R _ t => hU₂open R _ _
  have hU₂' : ∀ (R R' : Type u) [CommRing R] [CommRing R'] (ψ : R →+* R') (t : Spec (CommRingCat.of R) ⟶ C₁),
      U₂' R' (Spec.map (CommRingCat.ofHom ψ) ≫ t) = (Spec.map (CommRingCat.ofHom ψ)).base ⁻¹' (U₂' R t) := by
    intro R R' _ _ ψ t
    show U₂ R' ((Spec.map (CommRingCat.ofHom ψ) ≫ t) ≫ j₁) _ = _
    rw [LocallyClosedRepresentability.congr_dependent_proof_one (U₂ R') (Category.assoc _ _ _) (p₁ R' _) ((hI₁ R R' ψ (t ≫ j₁)).trans (by rw [p₁ R t, Ideal.map_bot]))]
    exact hU₂ R R' ψ (t ≫ j₁) (p₁ R t) _
  obtain ⟨V₁o, -, iff₂⟩ :=
    exists_opens_forall_range_subset_iff_eq_univ_of_forall_isOpen C₁ U₂' hU₂'open hU₂'
  have p₂ : ∀ (R : Type u) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ ↑V₁o), U₂' R (t ≫ V₁o.ι) = Set.univ :=
    fun R _ t => (iff₂ R (t ≫ V₁o.ι)).mp ((LocallyClosedRepresentability.exists_comp_ι_eq_iff V₁o _).mp ⟨t, rfl⟩)

  have q₁ : ∀ (R : Type u) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ ↑V₁o), I₁ R (t ≫ V₁o.ι ≫ j₁) = ⊥ :=
    fun R _ t => by rw [← Category.assoc]; exact p₁ R _
  have q₂ : ∀ (R : Type u) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ ↑V₁o), U₂ R (t ≫ V₁o.ι ≫ j₁) (q₁ R t) = Set.univ :=
    fun R _ t => by
      rw [LocallyClosedRepresentability.congr_dependent_proof_one (U₂ R) (Category.assoc _ _ _).symm (q₁ R t) (p₁ R (t ≫ V₁o.ι))]
      exact p₂ R t

  let I₃' : ∀ (R : Type u) [CommRing R], (Spec (CommRingCat.of R) ⟶ ↑V₁o) → Ideal R :=
    fun R _ t => I₃ R (t ≫ V₁o.ι ≫ j₁) (q₁ R t) (q₂ R t)
  have hI₃' : ∀ (R R' : Type u) [CommRing R] [CommRing R'] (ψ : R →+* R') (t : Spec (CommRingCat.of R) ⟶ ↑V₁o),
      I₃' R' (Spec.map (CommRingCat.ofHom ψ) ≫ t) = (I₃' R t).map ψ := by
    intro R R' _ _ ψ t
    show I₃ R' ((Spec.map (CommRingCat.ofHom ψ) ≫ t) ≫ V₁o.ι ≫ j₁) _ _ = _
    have e : (Spec.map (CommRingCat.ofHom ψ) ≫ t) ≫ V₁o.ι ≫ j₁ = Spec.map (CommRingCat.ofHom ψ) ≫ t ≫ V₁o.ι ≫ j₁ :=
      Category.assoc _ _ _
    have h₁' : I₁ R' (Spec.map (CommRingCat.ofHom ψ) ≫ t ≫ V₁o.ι ≫ j₁) = ⊥ :=
      (hI₁ R R' ψ _).trans (by rw [q₁ R t, Ideal.map_bot])
    have h₂' : U₂ R' (Spec.map (CommRingCat.ofHom ψ) ≫ t ≫ V₁o.ι ≫ j₁) h₁' = Set.univ := by
      rw [hU₂ R R' ψ _ (q₁ R t) h₁', q₂ R t, Set.preimage_univ]
    rw [LocallyClosedRepresentability.congr_dependent_proof_two (I₃ R') e (q₁ R' _) h₁' (q₂ R' _) h₂']
    exact hI₃ R R' ψ _ (q₁ R t) (q₂ R t) h₁' h₂'
  obtain ⟨C₂, j₃, hj₃, iff₃⟩ :=
    exists_isClosedImmersion_forall_exists_comp_eq_iff_ideal_eq_bot (↑V₁o) I₃' hI₃'
  have p₃ : ∀ (R : Type u) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ C₂), I₃' R (t ≫ j₃) = ⊥ :=
    fun R _ t => (iff₃ R (t ≫ j₃)).mp ⟨t, rfl⟩

  have r₁ : ∀ (R : Type u) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ C₂), I₁ R (t ≫ j₃ ≫ V₁o.ι ≫ j₁) = ⊥ :=
    fun R _ t => by rw [← Category.assoc]; exact q₁ R _
  have r₂ : ∀ (R : Type u) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ C₂),
      U₂ R (t ≫ j₃ ≫ V₁o.ι ≫ j₁) (r₁ R t) = Set.univ := fun R _ t => by
    rw [LocallyClosedRepresentability.congr_dependent_proof_one (U₂ R) (Category.assoc _ _ _).symm (r₁ R t) (q₁ R (t ≫ j₃))]
    exact q₂ R _
  have r₃ : ∀ (R : Type u) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ C₂),
      I₃ R (t ≫ j₃ ≫ V₁o.ι ≫ j₁) (r₁ R t) (r₂ R t) = ⊥ := fun R _ t => by
    rw [LocallyClosedRepresentability.congr_dependent_proof_two (I₃ R) (Category.assoc _ _ _).symm (r₁ R t) (q₁ R (t ≫ j₃)) (r₂ R t) (q₂ R (t ≫ j₃))]
    exact p₃ R t

  let U₄' : ∀ (R : Type u) [CommRing R], (Spec (CommRingCat.of R) ⟶ C₂) → Set ↥(Spec (CommRingCat.of R)) :=
    fun R _ t => U₄ R (t ≫ j₃ ≫ V₁o.ι ≫ j₁) (r₁ R t) (r₂ R t) (r₃ R t)
  have hU₄'open : ∀ (R : Type u) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ C₂), IsOpen (U₄' R t) :=
    fun R _ t => hU₄open R _ _ _ _
  have hU₄' : ∀ (R R' : Type u) [CommRing R] [CommRing R'] (ψ : R →+* R') (t : Spec (CommRingCat.of R) ⟶ C₂),
      U₄' R' (Spec.map (CommRingCat.ofHom ψ) ≫ t) = (Spec.map (CommRingCat.ofHom ψ)).base ⁻¹' (U₄' R t) := by
    intro R R' _ _ ψ t
    show U₄ R' ((Spec.map (CommRingCat.ofHom ψ) ≫ t) ≫ j₃ ≫ V₁o.ι ≫ j₁) _ _ _ = _
    have e : (Spec.map (CommRingCat.ofHom ψ) ≫ t) ≫ j₃ ≫ V₁o.ι ≫ j₁ = Spec.map (CommRingCat.ofHom ψ) ≫ t ≫ j₃ ≫ V₁o.ι ≫ j₁ :=
      Category.assoc _ _ _
    have h₁' : I₁ R' (Spec.map (CommRingCat.ofHom ψ) ≫ t ≫ j₃ ≫ V₁o.ι ≫ j₁) = ⊥ :=
      (hI₁ R R' ψ _).trans (by rw [r₁ R t, Ideal.map_bot])
    have h₂' : U₂ R' (Spec.map (CommRingCat.ofHom ψ) ≫ t ≫ j₃ ≫ V₁o.ι ≫ j₁) h₁' = Set.univ := by
      rw [hU₂ R R' ψ _ (r₁ R t) h₁', r₂ R t, Set.preimage_univ]
    have h₃' : I₃ R' (Spec.map (CommRingCat.ofHom ψ) ≫ t ≫ j₃ ≫ V₁o.ι ≫ j₁) h₁' h₂' = ⊥ :=
      (hI₃ R R' ψ _ (r₁ R t) (r₂ R t) h₁' h₂').trans (by rw [r₃ R t, Ideal.map_bot])
    rw [LocallyClosedRepresentability.congr_dependent_proof_three (U₄ R') e (r₁ R' _) h₁' (r₂ R' _) h₂' (r₃ R' _) h₃']
    exact hU₄ R R' ψ _ (r₁ R t) (r₂ R t) (r₃ R t) h₁' h₂' h₃'
  obtain ⟨Ho, -, iff₄⟩ :=
    exists_opens_forall_range_subset_iff_eq_univ_of_forall_isOpen C₂ U₄' hU₄'open hU₄'

  refine ⟨↑Ho, C₂, ↑V₁o, C₁, Ho.ι, j₃, V₁o.ι, j₁, inferInstance, hj₃, inferInstance, hj₁, fun R _ s => ?_⟩
  constructor
  · rintro ⟨h, rfl⟩
    have m₄ : U₄' R (h ≫ Ho.ι) = Set.univ :=
      (iff₄ R (h ≫ Ho.ι)).mp ((LocallyClosedRepresentability.exists_comp_ι_eq_iff Ho _).mp ⟨h, rfl⟩)
    have e : (h ≫ Ho.ι) ≫ j₃ ≫ V₁o.ι ≫ j₁ = h ≫ Ho.ι ≫ j₃ ≫ V₁o.ι ≫ j₁ := Category.assoc _ _ _
    have h₁' : I₁ R (h ≫ Ho.ι ≫ j₃ ≫ V₁o.ι ≫ j₁) = ⊥ := e ▸ r₁ R (h ≫ Ho.ι)
    have h₂' : U₂ R (h ≫ Ho.ι ≫ j₃ ≫ V₁o.ι ≫ j₁) h₁' = Set.univ := by
      rw [← LocallyClosedRepresentability.congr_dependent_proof_one (U₂ R) e (r₁ R _) h₁']; exact r₂ R _
    have h₃' : I₃ R (h ≫ Ho.ι ≫ j₃ ≫ V₁o.ι ≫ j₁) h₁' h₂' = ⊥ := by
      rw [← LocallyClosedRepresentability.congr_dependent_proof_two (I₃ R) e (r₁ R _) h₁' (r₂ R _) h₂']; exact r₃ R _
    refine ⟨h₁', h₂', h₃', ?_⟩
    rw [← LocallyClosedRepresentability.congr_dependent_proof_three (U₄ R) e (r₁ R _) h₁' (r₂ R _) h₂' (r₃ R _) h₃']
    exact m₄
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    obtain ⟨z₁, hz₁⟩ := (iff₁ R s).mpr h₁
    have m₂ : U₂' R z₁ = Set.univ := by
      show U₂ R (z₁ ≫ j₁) _ = Set.univ
      rw [LocallyClosedRepresentability.congr_dependent_proof_one (U₂ R) hz₁ (p₁ R z₁) h₁]; exact h₂
    obtain ⟨z₂, hz₂⟩ := (LocallyClosedRepresentability.exists_comp_ι_eq_iff V₁o z₁).mpr ((iff₂ R z₁).mpr m₂)
    have ez₂ : z₂ ≫ V₁o.ι ≫ j₁ = s := by rw [← Category.assoc, hz₂, hz₁]
    have m₃ : I₃' R z₂ = ⊥ := by
      show I₃ R (z₂ ≫ V₁o.ι ≫ j₁) _ _ = ⊥
      rw [LocallyClosedRepresentability.congr_dependent_proof_two (I₃ R) ez₂ (q₁ R z₂) h₁ (q₂ R z₂) h₂]; exact h₃
    obtain ⟨z₃, hz₃⟩ := (iff₃ R z₂).mpr m₃
    have ez₃ : z₃ ≫ j₃ ≫ V₁o.ι ≫ j₁ = s := by rw [← Category.assoc, hz₃, ez₂]
    have m₄ : U₄' R z₃ = Set.univ := by
      show U₄ R (z₃ ≫ j₃ ≫ V₁o.ι ≫ j₁) _ _ _ = Set.univ
      rw [LocallyClosedRepresentability.congr_dependent_proof_three (U₄ R) ez₃ (r₁ R z₃) h₁ (r₂ R z₃) h₂ (r₃ R z₃) h₃]; exact h₄
    obtain ⟨z₄, hz₄⟩ := (LocallyClosedRepresentability.exists_comp_ι_eq_iff Ho z₃).mpr ((iff₄ R z₃).mpr m₄)
    exact ⟨z₄, by rw [← ez₃, ← hz₄, Category.assoc]⟩
end BirkarProblem6.Ports.GlnLocallyClosedLocus

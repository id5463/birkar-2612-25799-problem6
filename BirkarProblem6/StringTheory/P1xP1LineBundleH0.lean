import Mathlib
import Aglib.AlgebraicGeometry.Modules.Invertible.Gluing.Sheaf
import Aglib.AlgebraicGeometry.Modules.Invertible.Gluing.Morphisms
import Aglib.AlgebraicGeometry.Modules.Invertible.Gluing
import Aglib.AlgebraicGeometry.Cohomology.Functoriality.Modules
import BirkarProblem6.StringTheory.P1xP1Scheme
import BirkarProblem6.StringTheory.WeierstrassLineBundles

/-!
# Line bundles `𝒪(a, b)` on the glued scheme `ℙ¹ × ℙ¹` and genuine sheaf cohomology `H⁰`

This module closes the remaining `ℙ¹ × ℙ¹` scheme-to-`Sheaf.H` gap from `docs/FutureWork.md`,
building on `BirkarProblem6.StringTheory.P1xP1Scheme` and reusing `openImmersionSecIso` from
`BirkarProblem6.StringTheory.WeierstrassLineBundles`:

1. **Generic ring-of-sections bridge for `AffineGlueSpec`:**
   For any `S : AffineGlueSpec` with triple-overlap cocycle `hcocycle`, `affineGlueChartAppIso`
   identifies `Γ(D.glued, U i) ≅ S.R i`, `affineGlueOverlapAppIso` identifies
   `Γ(D.glued, U i ⊓ U j) ≅ Localization.Away (S.e i j)`, and
   `affineGlue_restrict_left` / `affineGlue_restrict_right` identify the two restriction maps with
   `algebraMap` and `S.φ i j ∘ algebraMap`.
2. **Genuine `UnitCocycle` and `LineBundle` for `𝒪(a, b)` (`a, b : ℤ`):**
   `p1x1OabUnitZ k p q a b` extends `P1xP1Scheme.p1x1OabUnit` from `ℕ` to `ℤ` with
   `p1x1OabUnitZ_nat` matching `p1x1OabUnit`. It satisfies the Čech 1-cocycle law
   (`p1x1OabCocycle k a b : UnitCocycle (p1x1Cover k)`), yielding the genuine line bundle
   `p1x1OabLineBundle k a b : LineBundle (p1x1Base k)` on the glued scheme `p1x1Base k`.
3. **Bihomogeneous linear-system model and genuine `H⁰(ℙ¹ × ℙ¹, 𝒪(a, b))`:**
   `bihomogeneousSubmodule k a b : Submodule k (MvPolynomial (Fin 2 ⊕ Fin 2) k)` packages
   `ScalarDiscConverseDelPezzo.IsBihomogeneous a b` as a `k`-submodule. We prove:
   - `p1x1OabH0EquivBihomogeneous : H⁰(p1x1Base k, 𝒪(a, b)) ≃ₗ[k] bihomogeneousSubmodule k a b`
     for all `a, b : ℕ` (genuine `CategoryTheory.Sheaf.H` via `moduleH0EquivOfHom`).
   - `p1x1Oab_h0_eq : Module.finrank k H⁰(p1x1Base k, 𝒪(a, b)) = (a + 1) * (b + 1)` for `a, b : ℕ`.
   - `p1x1Oab_h0_eq_zero : Module.finrank k H⁰(p1x1Base k, 𝒪(a, b)) = 0` for `a < 0 ∨ b < 0`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.Invertible
open AlgebraicGeometry.Scheme.Cohomology
open MvPolynomial

namespace BirkarProblem6.StringTheory.P1xP1

open BirkarProblem6.StringTheory.WeierstrassScheme
open BirkarProblem6.StringTheory.WeierstrassLineBundles

private lemma p1x1_glueData_ι_isOpenImmersion (D : Scheme.GlueData.{0}) (p : D.J) :
    IsOpenImmersion (D.ι p) := inferInstance

/-! ## 1. Chart and overlap section rings for any `AffineGlueSpec` -/

section AffineGlueSections

variable (S : AffineGlueSpec)
  (hcocycle : ∀ i j k : S.J, ∀ r : S.R i,
    S.tripleTrans i j k (S.tripleTrans j k i
      (S.tripleTrans k i j (algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r))) =
    algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r)

instance affineGlue_ι_isOpenImmersion (i : S.J) :
    IsOpenImmersion ((S.toGlueData hcocycle).ι i) :=
  p1x1_glueData_ι_isOpenImmersion (S.toGlueData hcocycle) i

instance affineGlue_f_comp_ι_isOpenImmersion (i j : S.J) :
    IsOpenImmersion ((S.toGlueData hcocycle).f i j ≫ (S.toGlueData hcocycle).ι i) := by
  haveI := (S.toGlueData hcocycle).f_open i j
  haveI := affineGlue_ι_isOpenImmersion S hcocycle i
  infer_instance

/-- Open cover of a glued affine scheme by its affine charts. -/
abbrev affineGlueCover : S.J → (S.toGlueData hcocycle).glued.Opens :=
  fun i => ((S.toGlueData hcocycle).ι i).opensRange

theorem affineGlueCover_iSup : iSup (affineGlueCover S hcocycle) = ⊤ :=
  glueData_iSup_opensRange_eq_top (S.toGlueData hcocycle)

/-- The overlap morphism `V (i, j) ⟶ glued` has opensRange equal to `U i ⊓ U j`. -/
theorem affineGlue_opensRange_f_comp_ι (i j : S.J) :
    ((S.toGlueData hcocycle).f i j ≫ (S.toGlueData hcocycle).ι i).opensRange =
      affineGlueCover S hcocycle i ⊓ affineGlueCover S hcocycle j := by
  let D := S.toGlueData hcocycle
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨⟨D.f i j v, rfl⟩, ⟨D.f j i (D.t i j v), ?_⟩⟩
    change (D.t i j ≫ D.f j i ≫ D.ι j) v = (D.f i j ≫ D.ι i) v
    rw [D.glue_condition i j]
  · rintro ⟨⟨y, rfl⟩, hyj⟩
    have hne : S.e i j ∉ y.asIdeal :=
      (S.mem_opensRange_ι_iff hcocycle j i y).mp hyj
    have hy : y ∈ Set.range (D.f i j) := by
      change y ∈ Set.range (PrimeSpectrum.comap (algebraMap (S.R i) (Localization.Away (S.e i j))))
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (S.e i j)) (S.e i j)]
      exact hne
    obtain ⟨v, hv⟩ := hy
    exact ⟨v, by change D.ι i (D.f i j v) = D.ι i y; rw [hv]⟩

/-- Exact chart section ring isomorphism `Γ(glued, U i) ≅ S.R i`. -/
def affineGlueChartAppIso (i : S.J) :
    Γ((S.toGlueData hcocycle).glued, affineGlueCover S hcocycle i) ≅ CommRingCat.of (S.R i) :=
  @openImmersionSecIso _ _ _ ((S.toGlueData hcocycle).ι i)
    (affineGlue_ι_isOpenImmersion S hcocycle i)

/-- Exact overlap section ring isomorphism `Γ(glued, U i ⊓ U j) ≅ Localization.Away (S.e i j)`. -/
def affineGlueOverlapAppIso (i j : S.J) :
    Γ((S.toGlueData hcocycle).glued,
      affineGlueCover S hcocycle i ⊓ affineGlueCover S hcocycle j) ≅
      CommRingCat.of (Localization.Away (S.e i j)) :=
  (S.toGlueData hcocycle).glued.presheaf.mapIso
      (eqToIso (affineGlue_opensRange_f_comp_ι S hcocycle i j)).op ≪≫
    @openImmersionSecIso _ _ _ ((S.toGlueData hcocycle).f i j ≫ (S.toGlueData hcocycle).ι i)
      (affineGlue_f_comp_ι_isOpenImmersion S hcocycle i j)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Helper: `openImmersionSecIso` after restricting to a smaller open immersion `g` factoring
through `f` via `Spec.map ψ`. -/
private theorem affineGlue_restrict_via_factor {X : Scheme.{0}} {R₁ R₂ : Type}
    [CommRing R₁] [CommRing R₂]
    (g : Spec (CommRingCat.of R₂) ⟶ X) [IsOpenImmersion g]
    (W : X.Opens) (hg : g.opensRange = W)
    (ψ : R₁ →+* R₂)
    (f : Spec (CommRingCat.of R₁) ⟶ X) [IsOpenImmersion f]
    (hfac : Spec.map (CommRingCat.ofHom ψ) ≫ f = g)
    (V : X.Opens) (hVf : f.opensRange = V)
    (hUV : W ≤ V) (s : Γ(X, V)) :
    (Scheme.ΓSpecIso (CommRingCat.of R₂)).hom.hom
      ((X.presheaf.map (eqToHom hg).op ≫ (openImmersionSecIso g).hom ≫
        (Scheme.ΓSpecIso (CommRingCat.of R₂)).inv).hom
        (sectionRestrict X hUV s)) =
      ψ ((X.presheaf.mapIso (eqToIso hVf).op ≪≫ openImmersionSecIso f).hom.hom s) := by
  subst hVf
  have ht_g : (⊤ : (Spec (CommRingCat.of R₂)).Opens) ≤ g ⁻¹ᵁ g.opensRange :=
    openImmersion_top_le g rfl
  have ht_f : (⊤ : (Spec (CommRingCat.of R₁)).Opens) ≤ f ⁻¹ᵁ f.opensRange :=
    openImmersion_top_le f rfl
  have ht_gV : (⊤ : (Spec (CommRingCat.of R₂)).Opens) ≤ g ⁻¹ᵁ f.opensRange := by
    intro p _; exact hUV (hg ▸ ⟨p, rfl⟩)
  have h1 : X.presheaf.map (homOfLE hUV).op ≫
      X.presheaf.map (eqToHom hg).op ≫
      g.appLE g.opensRange ⊤ ht_g = g.appLE f.opensRange ⊤ ht_gV := by
    rw [← Functor.map_comp_assoc, Scheme.Hom.map_appLE]
  have h2 : g.appLE f.opensRange ⊤ ht_gV =
      f.appLE f.opensRange ⊤ ht_f ≫ (Spec.map (CommRingCat.ofHom ψ)).appTop := by
    let φm := Spec.map (CommRingCat.ofHom ψ)
    have hc := Scheme.Hom.appLE_comp_appLE φm f
      f.opensRange ⊤ ⊤ ht_f (fun _ _ => trivial)
    have htop : φm.appLE ⊤ ⊤ (fun _ _ => trivial) = φm.appTop := by
      rw [Scheme.Hom.appLE, Scheme.Hom.appTop]
      have hid : (Spec (CommRingCat.of R₂)).presheaf.map
          (homOfLE (show (⊤ : (Spec (CommRingCat.of R₂)).Opens) ≤
            φm ⁻¹ᵁ ⊤ from fun _ _ => trivial)).op = 𝟙 _ :=
        ((Spec (CommRingCat.of R₂)).presheaf.map_id _).symm ▸ rfl
      rw [hid, Category.comp_id]
    rw [htop] at hc
    subst hfac
    exact hc.symm
  have htot : X.presheaf.map (homOfLE hUV).op ≫
      (X.presheaf.map (eqToHom hg).op ≫ (openImmersionSecIso g).hom ≫
        (Scheme.ΓSpecIso _).inv) ≫ (Scheme.ΓSpecIso _).hom =
      (openImmersionSecIso f).hom ≫ CommRingCat.ofHom ψ := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, openImmersionSecIso_hom]
    rw [← Category.assoc (X.presheaf.map (eqToHom hg).op),
      ← Category.assoc (X.presheaf.map (homOfLE hUV).op), h1, h2,
      Category.assoc, Scheme.ΓSpecIso_naturality]
  have hev := congrArg (fun m => m.hom s) htot
  have hrefl : (X.presheaf.map (Iso.refl (Scheme.Hom.opensRange f)).hom.op).hom s = s := by
    change (X.presheaf.map (𝟙 (Opposite.op (Scheme.Hom.opensRange f)))).hom s = s
    rw [X.presheaf.map_id]; rfl
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    Iso.trans_hom, Functor.mapIso_hom, eqToIso_refl, CategoryTheory.Iso.op_hom,
    hrefl, sectionRestrict] using hev

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Restriction from chart `i` to overlap `U i ⊓ U j` corresponds to `algebraMap`. -/
theorem affineGlue_restrict_left (i j : S.J)
    (s : Γ((S.toGlueData hcocycle).glued, affineGlueCover S hcocycle i)) :
    (affineGlueOverlapAppIso S hcocycle i j).hom.hom
      (sectionRestrict (S.toGlueData hcocycle).glued inf_le_left s) =
      algebraMap (S.R i) (Localization.Away (S.e i j))
        ((affineGlueChartAppIso S hcocycle i).hom.hom s) := by
  let D := S.toGlueData hcocycle
  haveI := affineGlue_ι_isOpenImmersion S hcocycle i
  haveI := affineGlue_f_comp_ι_isOpenImmersion S hcocycle i j
  have h := affineGlue_restrict_via_factor
    (D.f i j ≫ D.ι i)
    (affineGlueCover S hcocycle i ⊓ affineGlueCover S hcocycle j)
    (affineGlue_opensRange_f_comp_ι S hcocycle i j)
    (algebraMap (S.R i) (Localization.Away (S.e i j))) (D.ι i) rfl
    (affineGlueCover S hcocycle i) rfl inf_le_left s
  have hmap_id : (D.glued.presheaf.mapIso
      (eqToIso (rfl : (D.ι i).opensRange = affineGlueCover S hcocycle i)).op).hom.hom s = s := by
    change (D.glued.presheaf.map (eqToHom (rfl : affineGlueCover S hcocycle i = (D.ι i).opensRange)).op).hom s = s
    rw [show eqToHom (rfl : affineGlueCover S hcocycle i = (D.ι i).opensRange) = 𝟙 _ from rfl,
      CategoryTheory.op_id, D.glued.presheaf.map_id]; rfl
  simp only [affineGlueOverlapAppIso, affineGlueChartAppIso, Iso.trans_hom,
    CommRingCat.hom_comp, RingHom.comp_apply, Iso.inv_hom_id_apply, Category.assoc] at h ⊢
  rw [hmap_id] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Restriction from chart `j` to overlap `U i ⊓ U j` corresponds to `S.φ i j ∘ algebraMap`. -/
theorem affineGlue_restrict_right (i j : S.J)
    (s : Γ((S.toGlueData hcocycle).glued, affineGlueCover S hcocycle j)) :
    (affineGlueOverlapAppIso S hcocycle i j).hom.hom
      (sectionRestrict (S.toGlueData hcocycle).glued inf_le_right s) =
      S.φ i j (algebraMap (S.R j) (Localization.Away (S.e j i))
        ((affineGlueChartAppIso S hcocycle j).hom.hom s)) := by
  let D := S.toGlueData hcocycle
  haveI := affineGlue_ι_isOpenImmersion S hcocycle j
  haveI := affineGlue_f_comp_ι_isOpenImmersion S hcocycle i j
  have hfac : Spec.map (CommRingCat.ofHom
      ((S.φ i j).comp (algebraMap (S.R j) (Localization.Away (S.e j i))))) ≫ D.ι j =
      D.f i j ≫ D.ι i := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    change D.t i j ≫ D.f j i ≫ D.ι j = D.f i j ≫ D.ι i
    exact D.glue_condition i j
  have h := affineGlue_restrict_via_factor
    (D.f i j ≫ D.ι i)
    (affineGlueCover S hcocycle i ⊓ affineGlueCover S hcocycle j)
    (affineGlue_opensRange_f_comp_ι S hcocycle i j)
    ((S.φ i j).comp (algebraMap (S.R j) (Localization.Away (S.e j i)))) (D.ι j) hfac
    (affineGlueCover S hcocycle j) rfl inf_le_right s
  have hmap_id : (D.glued.presheaf.mapIso
      (eqToIso (rfl : (D.ι j).opensRange = affineGlueCover S hcocycle j)).op).hom.hom s = s := by
    change (D.glued.presheaf.map (eqToHom (rfl : affineGlueCover S hcocycle j = (D.ι j).opensRange)).op).hom s = s
    rw [show eqToHom (rfl : affineGlueCover S hcocycle j = (D.ι j).opensRange) = 𝟙 _ from rfl,
      CategoryTheory.op_id, D.glued.presheaf.map_id]; rfl
  simp only [affineGlueOverlapAppIso, affineGlueChartAppIso, Iso.trans_hom,
    CommRingCat.hom_comp, RingHom.comp_apply, Iso.inv_hom_id_apply, Category.assoc] at h ⊢
  rw [hmap_id] at h
  exact h

end AffineGlueSections

/-! ## 2. Genuine `UnitCocycle` and `LineBundle` for `𝒪(a, b)` on `ℙ¹ × ℙ¹` -/

/-- Open cover of `p1x1Base k` by its four affine charts. -/
abbrev p1x1Cover (k : Type) [CommRing k] : (Fin 2 → Fin 2) → (p1x1Base k).Opens :=
  affineGlueCover (p1x1GlueSpec k) (p1x1GlueSpec_hcocycle k)

theorem p1x1Cover_iSup (k : Type) [CommRing k] : iSup (p1x1Cover k) = ⊤ :=
  affineGlueCover_iSup (p1x1GlueSpec k) (p1x1GlueSpec_hcocycle k)

/-- Unit factor `p1x1Fac k p q r` in `Localization.Away (p1x1Elem k p q)`. -/
private theorem p1x1Fac_isUnit' (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) (r : Fin 2) :
    IsUnit (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
      (p1x1Fac k p q r)) := by
  have hdvd : p1x1Fac k p q r ∣ p1x1Elem k p q := by
    fin_cases r
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  exact IsLocalization.Away.isUnit_of_dvd (p1x1Elem k p q) hdvd

private theorem p1x1Sub_elem_isUnit_local (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) :
    IsUnit (p1x1Sub k p q (p1x1Elem k q p)) := by
  rw [show p1x1Elem k q p = p1x1Fac k q p 0 * p1x1Fac k q p 1 from rfl,
    map_mul (p1x1Sub k p q)]
  refine IsUnit.mul ?_ ?_
  · by_cases h : q 0 = p 0
    · simp [p1x1Fac, h]
    · rw [show p1x1Fac k q p 0 = X 0 from by simp [p1x1Fac, h]]
      have hne : p 0 ≠ q 0 := Ne.symm h
      rw [show p1x1Sub k p q (X 0) = p1x1Coord k p q 0 from MvPolynomial.eval₂Hom_X' _ _ _,
        p1x1Coord, if_neg hne]
      refine isUnit_iff_exists_inv.mpr ⟨algebraMap (MvPolynomial (Fin 2) k) _ (X 0), ?_⟩
      exact p1x1InvX_mul k p q 0 hne
  · by_cases h : q 1 = p 1
    · simp [p1x1Fac, h]
    · rw [show p1x1Fac k q p 1 = X 1 from by simp [p1x1Fac, h]]
      have hne : p 1 ≠ q 1 := Ne.symm h
      rw [show p1x1Sub k p q (X 1) = p1x1Coord k p q 1 from MvPolynomial.eval₂Hom_X' _ _ _,
        p1x1Coord, if_neg hne]
      refine isUnit_iff_exists_inv.mpr ⟨algebraMap (MvPolynomial (Fin 2) k) _ (X 1), ?_⟩
      exact p1x1InvX_mul k p q 1 hne

private theorem p1x1Phi_alg (k : Type) [CommRing k] (p q : Fin 2 → Fin 2)
    (z : MvPolynomial (Fin 2) k) :
    p1x1Phi k p q (algebraMap (MvPolynomial (Fin 2) k)
        (Localization.Away (p1x1Elem k q p)) z) =
      p1x1Sub k p q z :=
  IsLocalization.Away.lift_eq (p1x1Elem k q p) (p1x1Sub_elem_isUnit_local k p q) z

private theorem p1x1Phi_algebraMap_X (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) (r : Fin 2) :
    p1x1Phi k p q (algebraMap (MvPolynomial (Fin 2) k)
        (Localization.Away (p1x1Elem k q p)) (X r)) =
      p1x1Coord k p q r := by
  rw [p1x1Phi_alg]
  simp [p1x1Sub]

private theorem p1x1Phi_algebraMap_C (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) (c : k) :
    p1x1Phi k p q (algebraMap (MvPolynomial (Fin 2) k)
        (Localization.Away (p1x1Elem k q p)) (C c)) =
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q)) (C c) := by
  rw [p1x1Phi_alg]
  simp [p1x1Sub]

/-- **`ℤ`-indexed transition unit of `𝒪(a, b)`** on `U_p ∩ U_q ⊂ ℙ¹ × ℙ¹`, extending
`P1xP1Scheme.p1x1OabUnit` from `ℕ` to `ℤ`. -/
def p1x1OabUnitZ (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) (a b : ℤ) :
    (Localization.Away (p1x1Elem k p q))ˣ :=
  (IsUnit.unit (p1x1Fac_isUnit' k p q 0)) ^ a * (IsUnit.unit (p1x1Fac_isUnit' k p q 1)) ^ b

theorem p1x1OabUnitZ_nat (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) (a b : ℕ) :
    p1x1OabUnitZ k p q a b = p1x1OabUnit k p q a b := by
  ext
  simp [p1x1OabUnitZ, p1x1OabUnit_coe]

/-- Exact cocycle identity for `p1x1OabUnitZ` in `Localization.Away (e p q * e p s)`. -/
theorem p1x1OabUnitZ_cocycle_ring (k : Type) [CommRing k] (p q s : Fin 2 → Fin 2) (a b : ℤ) :
    IsLocalization.Away.awayToAwayRight (S := Localization.Away (p1x1Elem k p q))
        (P := Localization.Away (p1x1Elem k p q * p1x1Elem k p s)) (p1x1Elem k p q) (p1x1Elem k p s)
        (p1x1OabUnitZ k p q a b : Localization.Away (p1x1Elem k p q)) *
      (p1x1GlueSpec k).tripleTrans p q s
        (IsLocalization.Away.awayToAwayRight (S := Localization.Away (p1x1Elem k q s))
          (P := Localization.Away (p1x1Elem k q s * p1x1Elem k q p)) (p1x1Elem k q s) (p1x1Elem k q p)
          (p1x1OabUnitZ k q s a b : Localization.Away (p1x1Elem k q s))) =
      IsLocalization.Away.awayToAwayLeft (S := Localization.Away (p1x1Elem k p s))
        (P := Localization.Away (p1x1Elem k p q * p1x1Elem k p s)) (p1x1Elem k p s) (p1x1Elem k p q)
        (p1x1OabUnitZ k p s a b : Localization.Away (p1x1Elem k p s)) := by
  let B := Localization.Away (p1x1Elem k p q * p1x1Elem k p s)
  let rR : Localization.Away (p1x1Elem k p q) →+* B :=
    IsLocalization.Away.awayToAwayRight (S := Localization.Away (p1x1Elem k p q))
      (P := B) (p1x1Elem k p q) (p1x1Elem k p s)
  let rL : Localization.Away (p1x1Elem k p s) →+* B :=
    IsLocalization.Away.awayToAwayLeft (S := Localization.Away (p1x1Elem k p s))
      (P := B) (p1x1Elem k p s) (p1x1Elem k p q)
  let t2 : Localization.Away (p1x1Elem k q s) →+* B :=
    ((p1x1GlueSpec k).tripleTrans p q s).comp
      (IsLocalization.Away.awayToAwayRight (S := Localization.Away (p1x1Elem k q s))
        (P := Localization.Away (p1x1Elem k q s * p1x1Elem k q p)) (p1x1Elem k q s) (p1x1Elem k q p))
  have hfac_eq : ∀ r : Fin 2,
      (Units.map rR.toMonoidHom (IsUnit.unit (p1x1Fac_isUnit' k p q r)) *
        Units.map t2.toMonoidHom (IsUnit.unit (p1x1Fac_isUnit' k q s r))) =
      Units.map rL.toMonoidHom (IsUnit.unit (p1x1Fac_isUnit' k p s r)) := by
    intro r
    apply Units.ext
    change rR (algebraMap _ _ (p1x1Fac k p q r)) * t2 (algebraMap _ _ (p1x1Fac k q s r)) =
      rL (algebraMap _ _ (p1x1Fac k p s r))
    have ht2_alg : ∀ z : MvPolynomial (Fin 2) k,
        t2 (algebraMap _ _ z) = rR (p1x1Phi k p q (algebraMap _ _ z)) := by
      intro z
      dsimp only [t2]
      rw [RingHom.comp_apply, IsLocalization.Away.awayToAwayRight_eq,
        (p1x1GlueSpec k).tripleTrans_algebraMap]
    rw [ht2_alg]
    by_cases h1 : q r = s r
    · have hq : p1x1Fac k q s r = 1 := by simp [p1x1Fac, h1]
      have hps : p1x1Fac k p s r = p1x1Fac k p q r := by simp [p1x1Fac, h1]
      rw [hq, hps, map_one, map_one, map_one, mul_one]
      simp only [rR, rL, IsLocalization.Away.awayToAwayRight_eq, IsLocalization.Away.awayToAwayLeft_eq]
    · have hq : p1x1Fac k q s r = MvPolynomial.X r := by simp [p1x1Fac, h1]
      rw [hq]
      by_cases h2 : p r = q r
      · have hpq : p1x1Fac k p q r = 1 := by simp [p1x1Fac, h2]
        have hps : p1x1Fac k p s r = MvPolynomial.X r := by
          rw [p1x1Fac, if_neg (by rw [h2]; exact h1)]
        have hphi : p1x1Phi k p q (algebraMap (MvPolynomial (Fin 2) k)
              (Localization.Away (p1x1Elem k q p)) (MvPolynomial.X r)) =
            algebraMap (MvPolynomial (Fin 2) k)
              (Localization.Away (p1x1Elem k p q)) (MvPolynomial.X r) := by
          rw [p1x1Phi_algebraMap_X, p1x1Coord, if_pos h2]
        rw [hpq, hps, hphi, map_one, map_one, one_mul]
        simp only [rR, rL, IsLocalization.Away.awayToAwayRight_eq, IsLocalization.Away.awayToAwayLeft_eq]
      · have hpq : p1x1Fac k p q r = MvPolynomial.X r := by simp [p1x1Fac, h2]
        have hps_eq : p r = s r := by
          generalize p r = a at h2 ⊢
          generalize q r = b at h1 h2
          generalize s r = c at h1 ⊢
          fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
        have hps : p1x1Fac k p s r = 1 := by simp [p1x1Fac, hps_eq]
        have hphi_mul : algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
              (MvPolynomial.X r) *
            p1x1Phi k p q (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k q p))
              (MvPolynomial.X r)) = 1 := by
          rw [p1x1Phi_algebraMap_X, p1x1Coord, if_neg h2, mul_comm]
          exact p1x1InvX_mul k p q r h2
        rw [hpq, hps, ← map_mul, hphi_mul, map_one, map_one, map_one]
  have hunit :
      Units.map rR.toMonoidHom (p1x1OabUnitZ k p q a b) *
        Units.map t2.toMonoidHom (p1x1OabUnitZ k q s a b) =
      Units.map rL.toMonoidHom (p1x1OabUnitZ k p s a b) := by
    simp only [p1x1OabUnitZ, map_mul, map_zpow]
    calc (Units.map rR.toMonoidHom (IsUnit.unit (p1x1Fac_isUnit' k p q 0)) ^ a *
            Units.map rR.toMonoidHom (IsUnit.unit (p1x1Fac_isUnit' k p q 1)) ^ b) *
          (Units.map t2.toMonoidHom (IsUnit.unit (p1x1Fac_isUnit' k q s 0)) ^ a *
            Units.map t2.toMonoidHom (IsUnit.unit (p1x1Fac_isUnit' k q s 1)) ^ b)
        = (Units.map rR.toMonoidHom (IsUnit.unit (p1x1Fac_isUnit' k p q 0)) *
            Units.map t2.toMonoidHom (IsUnit.unit (p1x1Fac_isUnit' k q s 0))) ^ a *
          (Units.map rR.toMonoidHom (IsUnit.unit (p1x1Fac_isUnit' k p q 1)) *
            Units.map t2.toMonoidHom (IsUnit.unit (p1x1Fac_isUnit' k q s 1))) ^ b := by
            rw [mul_zpow, mul_zpow]; ac_rfl
      _ = Units.map rL.toMonoidHom (IsUnit.unit (p1x1Fac_isUnit' k p s 0)) ^ a *
          Units.map rL.toMonoidHom (IsUnit.unit (p1x1Fac_isUnit' k p s 1)) ^ b := by
            rw [hfac_eq 0, hfac_eq 1]
  exact congrArg Units.val hunit

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Abstract triple-overlap cocycle identity on any `AffineGlueSpec`, avoiding concrete `abbrev`
unfolding (`maxRecDepth`) during typeclass synthesis. -/
theorem affineGlue_triple_section_eq (S : AffineGlueSpec)
    (hc : ∀ i j k : S.J, ∀ r : S.R i,
      S.tripleTrans i j k (S.tripleTrans j k i
        (S.tripleTrans k i j (algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r))) =
      algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r)
    (u : ∀ i j : S.J, Localization.Away (S.e i j))
    (hu : ∀ p q s : S.J,
      IsLocalization.Away.awayToAwayRight (S := Localization.Away (S.e p q))
          (P := Localization.Away (S.e p q * S.e p s)) (S.e p q) (S.e p s) (u p q) *
        S.tripleTrans p q s
          (IsLocalization.Away.awayToAwayRight (S := Localization.Away (S.e q s))
            (P := Localization.Away (S.e q s * S.e q p)) (S.e q s) (S.e q p) (u q s)) =
        IsLocalization.Away.awayToAwayLeft (S := Localization.Away (S.e p s))
          (P := Localization.Away (S.e p q * S.e p s)) (S.e p s) (S.e p q) (u p s))
    (p q s : S.J) (V : (S.toGlueData hc).glued.Opens)
    (hp : V ≤ affineGlueCover S hc p) (hq : V ≤ affineGlueCover S hc q)
    (hs : V ≤ affineGlueCover S hc s) :
    let iso := fun i j => affineGlueOverlapAppIso S hc i j
    sectionRestrict (S.toGlueData hc).glued (le_inf hp hq) ((iso p q).inv.hom (u p q)) *
    sectionRestrict (S.toGlueData hc).glued (le_inf hq hs) ((iso q s).inv.hom (u q s)) =
    sectionRestrict (S.toGlueData hc).glued (le_inf hp hs) ((iso p s).inv.hom (u p s)) := by
  let D := S.toGlueData hc
  let B := Localization.Away (S.e p q * S.e p s)
  let rR : Localization.Away (S.e p q) →+* B :=
    IsLocalization.Away.awayToAwayRight (S := Localization.Away (S.e p q))
      (P := B) (S.e p q) (S.e p s)
  let rL : Localization.Away (S.e p s) →+* B :=
    IsLocalization.Away.awayToAwayLeft (S := Localization.Away (S.e p s))
      (P := B) (S.e p s) (S.e p q)
  haveI : IsOpenImmersion (D.f p q) := D.f_open p q
  haveI : IsOpenImmersion (D.f p s) := D.f_open p s
  haveI : IsOpenImmersion (D.ι p) := affineGlue_ι_isOpenImmersion S hc p
  haveI : IsOpenImmersion (pullback.fst (D.f p q) (D.f p s)) := inferInstance
  let fT : Spec (CommRingCat.of B) ⟶ D.glued :=
    (specAwayPullbackIso (S.R p) (S.e p q) (S.e p s)).inv ≫
      pullback.fst (D.f p q) (D.f p s) ≫ D.f p q ≫ D.ι p
  haveI : IsOpenImmersion fT := by dsimp only [fT]; infer_instance
  have hcomp_fT : (specAwayPullbackIso (S.R p) (S.e p q) (S.e p s)).inv ≫
      pullback.fst (D.f p q) (D.f p s) ≫ D.f p q =
      Spec.map (CommRingCat.ofHom (algebraMap (S.R p) B)) := by
    change (specAwayPullbackIso (S.R p) (S.e p q) (S.e p s)).inv ≫
      pullback.fst
        (Spec.map (CommRingCat.ofHom (algebraMap (S.R p) (Localization.Away (S.e p q)))))
        (Spec.map (CommRingCat.ofHom (algebraMap (S.R p) (Localization.Away (S.e p s))))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (S.R p) (Localization.Away (S.e p q)))) = _
    rw [specAwayPullbackIso_inv_fst_assoc, ← Spec.map_comp]
    congr 1
    ext r
    exact IsLocalization.Away.awayToAwayRight_eq (S.e p q) (S.e p s) r
  have hfT_eq : fT = Spec.map (CommRingCat.ofHom (algebraMap (S.R p) B)) ≫ D.ι p := by
    calc fT
        = ((specAwayPullbackIso (S.R p) (S.e p q) (S.e p s)).inv ≫
            pullback.fst (D.f p q) (D.f p s) ≫ D.f p q) ≫ D.ι p := by
          simp only [fT, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (algebraMap (S.R p) B)) ≫ D.ι p := by
          rw [hcomp_fT]
  have hrange : fT.opensRange =
      affineGlueCover S hc p ⊓ affineGlueCover S hc q ⊓ affineGlueCover S hc s := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      let u0 := (specAwayPullbackIso (S.R p) (S.e p q) (S.e p s)).inv.base w
      refine ⟨⟨⟨D.f p q ((pullback.fst (D.f p q) (D.f p s)).base u0), by dsimp only [u0]; rfl⟩,
        ⟨D.f q p (D.t p q ((pullback.fst (D.f p q) (D.f p s)).base u0)), by
          change (D.t p q ≫ D.f q p ≫ D.ι q) _ = (D.f p q ≫ D.ι p) _
          rw [D.glue_condition p q]; rfl⟩⟩,
        ⟨D.f s p (D.t p s ((pullback.snd (D.f p q) (D.f p s)).base u0)), by
          change (D.t p s ≫ D.f s p ≫ D.ι s) _ = (D.f p q ≫ D.ι p) _
          rw [D.glue_condition p s]
          change (pullback.snd (D.f p q) (D.f p s) ≫ D.f p s ≫ D.ι p) u0 =
            (pullback.fst (D.f p q) (D.f p s) ≫ D.f p q ≫ D.ι p) u0
          rw [← pullback.condition_assoc]⟩⟩
    · rintro ⟨⟨⟨y, rfl⟩, hyq⟩, hys⟩
      have heq : S.e p q ∉ y.asIdeal := (S.mem_opensRange_ι_iff hc q p y).mp hyq
      have hes : S.e p s ∉ y.asIdeal := (S.mem_opensRange_ι_iff hc s p y).mp hys
      have hmul : S.e p q * S.e p s ∉ y.asIdeal :=
        fun h => (y.isPrime.mem_or_mem h).elim heq hes
      have hy : y ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap (S.R p) B))) := by
        change y ∈ Set.range (PrimeSpectrum.comap (algebraMap (S.R p) B))
        rw [PrimeSpectrum.localization_away_comap_range B (S.e p q * S.e p s)]
        exact hmul
      obtain ⟨w, hw⟩ := hy
      refine ⟨w, ?_⟩
      change fT w = D.ι p y
      rw [hfT_eq]
      change D.ι p (Spec.map (CommRingCat.ofHom (algebraMap (S.R p) B)) w) = D.ι p y
      rw [hw]
  have htriple :
      sectionRestrict D.glued (inf_le_left :
        affineGlueCover S hc p ⊓ affineGlueCover S hc q ⊓ affineGlueCover S hc s ≤ _)
        ((affineGlueOverlapAppIso S hc p q).inv.hom (u p q)) *
      sectionRestrict D.glued (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
        ((affineGlueOverlapAppIso S hc q s).inv.hom (u q s)) =
      sectionRestrict D.glued (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
        ((affineGlueOverlapAppIso S hc p s).inv.hom (u p s)) := by
    apply section_ext_of_openImmersion fT hrange
    have hpull : ∀ (i j : S.J)
        (hsub : affineGlueCover S hc p ⊓ affineGlueCover S hc q ⊓ affineGlueCover S hc s ≤
          affineGlueCover S hc i ⊓ affineGlueCover S hc j)
        (ψ : Localization.Away (S.e i j) →+* B)
        (hfac : Spec.map (CommRingCat.ofHom ψ) ≫ (D.f i j ≫ D.ι i) = fT)
        (x : Localization.Away (S.e i j)),
        (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom
          ((fT.appLE (affineGlueCover S hc p ⊓ affineGlueCover S hc q ⊓ affineGlueCover S hc s) ⊤
            (openImmersion_top_le fT hrange)).hom
            (sectionRestrict D.glued hsub
              ((affineGlueOverlapAppIso S hc i j).inv.hom x))) = ψ x := by
      intro i j hsub ψ hfac x
      haveI : IsOpenImmersion (D.f i j ≫ D.ι i) :=
        affineGlue_f_comp_ι_isOpenImmersion S hc i j
      have hcomp := affineGlue_restrict_via_factor fT
        (affineGlueCover S hc p ⊓ affineGlueCover S hc q ⊓ affineGlueCover S hc s) hrange
        ψ (D.f i j ≫ D.ι i) hfac
        (affineGlueCover S hc i ⊓ affineGlueCover S hc j)
        (affineGlue_opensRange_f_comp_ι S hc i j)
        hsub ((affineGlueOverlapAppIso S hc i j).inv.hom x)
      have hLHS : D.glued.presheaf.map (eqToHom hrange).op ≫
          (openImmersionSecIso fT).hom ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv =
          fT.appLE (affineGlueCover S hc p ⊓ affineGlueCover S hc q ⊓ affineGlueCover S hc s) ⊤
            (openImmersion_top_le fT hrange) := by
        rw [openImmersionSecIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
          Scheme.Hom.map_appLE]
      rw [hLHS] at hcomp
      exact hcomp.trans (congrArg ψ (by
        change ((affineGlueOverlapAppIso S hc i j).inv ≫
          (affineGlueOverlapAppIso S hc i j).hom).hom x = x
        rw [Iso.inv_hom_id]; rfl))
    apply (Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv.injective
    have hR := hpull p q inf_le_left rR (by
      change Spec.map (CommRingCat.ofHom rR) ≫ D.f p q ≫ D.ι p =
        (specAwayPullbackIso (S.R p) (S.e p q) (S.e p s)).inv ≫
          pullback.fst
            (Spec.map (CommRingCat.ofHom (algebraMap (S.R p) (Localization.Away (S.e p q)))))
            (Spec.map (CommRingCat.ofHom (algebraMap (S.R p) (Localization.Away (S.e p s))))) ≫
          D.f p q ≫ D.ι p
      rw [← specAwayPullbackIso_inv_fst (S.R p) (S.e p q) (S.e p s), Category.assoc]) (u p q)
    have hL := hpull p s (le_inf (inf_le_left.trans inf_le_left) inf_le_right) rL (by
      change Spec.map (CommRingCat.ofHom rL) ≫ D.f p s ≫ D.ι p =
        (specAwayPullbackIso (S.R p) (S.e p q) (S.e p s)).inv ≫
          pullback.fst
            (Spec.map (CommRingCat.ofHom (algebraMap (S.R p) (Localization.Away (S.e p q)))))
            (Spec.map (CommRingCat.ofHom (algebraMap (S.R p) (Localization.Away (S.e p s))))) ≫
          D.f p q ≫ D.ι p
      rw [← specAwayPullbackIso_inv_snd (S.R p) (S.e p q) (S.e p s), Category.assoc]
      change (specAwayPullbackIso (S.R p) (S.e p q) (S.e p s)).inv ≫
          pullback.snd (D.f p q) (D.f p s) ≫ D.f p s ≫ D.ι p =
        (specAwayPullbackIso (S.R p) (S.e p q) (S.e p s)).inv ≫
          pullback.fst (D.f p q) (D.f p s) ≫ D.f p q ≫ D.ι p
      have hcnd : pullback.snd (D.f p q) (D.f p s) ≫ D.f p s =
          pullback.fst (D.f p q) (D.f p s) ≫ D.f p q := pullback.condition.symm
      rw [← Category.assoc (pullback.snd _ _), hcnd, Category.assoc]) (u p s)
    let t2 : Localization.Away (S.e q s) →+* B :=
      (S.tripleTrans p q s).comp
        (IsLocalization.Away.awayToAwayRight (S := Localization.Away (S.e q s))
          (P := Localization.Away (S.e q s * S.e q p)) (S.e q s) (S.e q p))
    have hM := hpull q s (le_inf (inf_le_left.trans inf_le_right) inf_le_right) t2 (by
      have ht'_eq :
          Spec.map (CommRingCat.ofHom (S.tripleTrans p q s)) ≫
            (specAwayPullbackIso (S.R q) (S.e q s) (S.e q p)).inv =
          (specAwayPullbackIso (S.R p) (S.e p q) (S.e p s)).inv ≫ D.t' p q s := by
        change _ = (specAwayPullbackIso (S.R p) (S.e p q) (S.e p s)).inv ≫
          (specAwayPullbackIso (S.R p) (S.e p q) (S.e p s)).hom ≫
          Spec.map (CommRingCat.ofHom (S.tripleTrans p q s)) ≫
          (specAwayPullbackIso (S.R q) (S.e q s) (S.e q p)).inv
        rw [Iso.inv_hom_id_assoc]
      calc Spec.map (CommRingCat.ofHom t2) ≫ D.f q s ≫ D.ι q
          = Spec.map (CommRingCat.ofHom (S.tripleTrans p q s)) ≫
              Spec.map (CommRingCat.ofHom
                (IsLocalization.Away.awayToAwayRight (S := Localization.Away (S.e q s))
                  (P := Localization.Away (S.e q s * S.e q p)) (S.e q s) (S.e q p))) ≫
              D.f q s ≫ D.ι q := by
            dsimp only [t2]; rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
        _ = (Spec.map (CommRingCat.ofHom (S.tripleTrans p q s)) ≫
              (specAwayPullbackIso (S.R q) (S.e q s) (S.e q p)).inv) ≫
              pullback.fst (D.f q s) (D.f q p) ≫ D.f q s ≫ D.ι q := by
            rw [← specAwayPullbackIso_inv_fst (S.R q) (S.e q s) (S.e q p),
              Category.assoc, Category.assoc]
            rfl
        _ = (specAwayPullbackIso (S.R p) (S.e p q) (S.e p s)).inv ≫
              D.t' p q s ≫ pullback.fst (D.f q s) (D.f q p) ≫ D.f q s ≫ D.ι q := by
            rw [ht'_eq, Category.assoc]
        _ = (specAwayPullbackIso (S.R p) (S.e p q) (S.e p s)).inv ≫
              D.t' p q s ≫ pullback.snd (D.f q s) (D.f q p) ≫ D.f q p ≫ D.ι q := by
            rw [pullback.condition_assoc]
        _ = (specAwayPullbackIso (S.R p) (S.e p q) (S.e p s)).inv ≫
              (D.t' p q s ≫ pullback.snd (D.f q s) (D.f q p)) ≫ D.f q p ≫ D.ι q := by
            simp only [Category.assoc]
        _ = (specAwayPullbackIso (S.R p) (S.e p q) (S.e p s)).inv ≫
              pullback.fst (D.f p q) (D.f p s) ≫ D.t p q ≫ D.f q p ≫ D.ι q := by
            rw [D.t_fac p q s, Category.assoc]
        _ = fT := by
            rw [D.glue_condition p q]) (u q s)
    dsimp only [Iso.commRingCatIsoToRingEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [map_mul, map_mul]
    exact (congrArg₂ (· * ·) hR hM).trans ((hu p q s).trans hL.symm)
  have hV := congrArg (sectionRestrict D.glued (le_inf (le_inf hp hq) hs)) htriple
  simpa only [map_mul, sectionRestrict_comp] using hV

/-- Abstract helper lifting a unit from `Localization.Away (S.e i j)` to the overlap open. -/
def affineGluePullUnit (S : AffineGlueSpec)
    (hc : ∀ i j k : S.J, ∀ r : S.R i,
      S.tripleTrans i j k (S.tripleTrans j k i
        (S.tripleTrans k i j (algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r))) =
      algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r)
    (i j : S.J) (u : (Localization.Away (S.e i j))ˣ) :
    Γ((S.toGlueData hc).glued, affineGlueCover S hc i ⊓ affineGlueCover S hc j)ˣ :=
  Units.map (affineGlueOverlapAppIso S hc i j).inv.hom.toMonoidHom u

/-- Abstract helper gluing compatible chart ring maps `k →+* S.R i` into `k →+* Γ(glued, ⊤)`. -/
def affineGlueConstants (S : AffineGlueSpec)
    (hc : ∀ i j k : S.J, ∀ r : S.R i,
      S.tripleTrans i j k (S.tripleTrans j k i
        (S.tripleTrans k i j (algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r))) =
      algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r)
    {k : Type} [CommRing k] (chartHom : ∀ i : S.J, k →+* S.R i)
    (hcompat_ring : ∀ (i j : S.J) (c : k),
      S.φ i j (algebraMap (S.R j) (Localization.Away (S.e j i)) (chartHom j c)) =
        algebraMap (S.R i) (Localization.Away (S.e i j)) (chartHom i c)) :
    k →+* Γ((S.toGlueData hc).glued, ⊤) :=
  let D := S.toGlueData hc
  let chartC (i : S.J) (c : k) : Γ(D.glued, affineGlueCover S hc i) :=
    (affineGlueChartAppIso S hc i).inv.hom (chartHom i c)
  have hcompat (c : k) : TopCat.Presheaf.IsCompatible D.glued.presheaf
      (affineGlueCover S hc) (fun i => chartC i c) := by
    intro i j
    apply (affineGlueOverlapAppIso S hc i j).commRingCatIsoToRingEquiv.injective
    have hL := affineGlue_restrict_left S hc i j (chartC i c)
    have hR := affineGlue_restrict_right S hc i j (chartC j c)
    have hi : (affineGlueChartAppIso S hc i).hom.hom (chartC i c) = chartHom i c := by
      change ((affineGlueChartAppIso S hc i).inv ≫
        (affineGlueChartAppIso S hc i).hom).hom _ = _
      rw [Iso.inv_hom_id]; rfl
    have hj : (affineGlueChartAppIso S hc j).hom.hom (chartC j c) = chartHom j c := by
      change ((affineGlueChartAppIso S hc j).inv ≫
        (affineGlueChartAppIso S hc j).hom).hom _ = _
      rw [Iso.inv_hom_id]; rfl
    rw [hi] at hL; rw [hj] at hR
    change (affineGlueOverlapAppIso S hc i j).hom.hom
        (sectionRestrict D.glued inf_le_left (chartC i c)) =
      (affineGlueOverlapAppIso S hc i j).hom.hom
        (sectionRestrict D.glued inf_le_right (chartC j c))
    rw [hL, hR]
    exact (hcompat_ring i j c).symm
  let fn (c : k) : Γ(D.glued, ⊤) :=
    Classical.choose (D.glued.sheaf.existsUnique_gluing' (affineGlueCover S hc) ⊤
      (fun _ => homOfLE le_top) (affineGlueCover_iSup S hc).ge
      (fun i => chartC i c) (hcompat c)).exists
  have hfn (c : k) (i : S.J) :
      sectionRestrict D.glued le_top (fn c) = chartC i c :=
    Classical.choose_spec (D.glued.sheaf.existsUnique_gluing' (affineGlueCover S hc) ⊤
      (fun _ => homOfLE le_top) (affineGlueCover_iSup S hc).ge
      (fun i => chartC i c) (hcompat c)).exists i
  have heq (x y : Γ(D.glued, ⊤))
      (h : ∀ i, sectionRestrict D.glued le_top x = sectionRestrict D.glued le_top y) : x = y :=
    D.glued.sheaf.eq_of_locally_eq' (affineGlueCover S hc) ⊤
      (fun _ => homOfLE le_top) (affineGlueCover_iSup S hc).ge x y h
  { toFun := fn
    map_one' := heq _ _ fun i => by
      rw [hfn 1 i, map_one]
      change (affineGlueChartAppIso S hc i).inv.hom (chartHom i 1) = 1
      rw [map_one, map_one]
    map_mul' := fun c d => heq _ _ fun i => by
      rw [hfn (c * d) i, map_mul, hfn c i, hfn d i]
      change (affineGlueChartAppIso S hc i).inv.hom (chartHom i (c * d)) = _
      rw [map_mul, map_mul]
    map_zero' := heq _ _ fun i => by
      rw [hfn 0 i, map_zero]
      change (affineGlueChartAppIso S hc i).inv.hom (chartHom i 0) = 0
      rw [map_zero, map_zero]
    map_add' := fun c d => heq _ _ fun i => by
      rw [hfn (c + d) i, map_add, hfn c i, hfn d i]
      change (affineGlueChartAppIso S hc i).inv.hom (chartHom i (c + d)) = _
      rw [map_add, map_add] }

theorem affineGlueConstants_restrict (S : AffineGlueSpec)
    (hc : ∀ i j k : S.J, ∀ r : S.R i,
      S.tripleTrans i j k (S.tripleTrans j k i
        (S.tripleTrans k i j (algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r))) =
      algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r)
    {k : Type} [CommRing k] (chartHom : ∀ i : S.J, k →+* S.R i)
    (hcompat_ring : ∀ (i j : S.J) (c : k),
      S.φ i j (algebraMap (S.R j) (Localization.Away (S.e j i)) (chartHom j c)) =
        algebraMap (S.R i) (Localization.Away (S.e i j)) (chartHom i c))
    (i : S.J) (c : k) :
    (affineGlueChartAppIso S hc i).hom.hom
      (sectionRestrict (S.toGlueData hc).glued le_top
        (affineGlueConstants S hc chartHom hcompat_ring c)) = chartHom i c := by
  let D := S.toGlueData hc
  let chartC (j : S.J) (d : k) : Γ(D.glued, affineGlueCover S hc j) :=
    (affineGlueChartAppIso S hc j).inv.hom (chartHom j d)
  have hcompat : TopCat.Presheaf.IsCompatible D.glued.sheaf.obj (affineGlueCover S hc)
      (fun j => chartC j c) := by
    intro a b
    apply (affineGlueOverlapAppIso S hc a b).commRingCatIsoToRingEquiv.injective
    have hL := affineGlue_restrict_left S hc a b (chartC a c)
    have hR := affineGlue_restrict_right S hc a b (chartC b c)
    have hinvL : (affineGlueChartAppIso S hc a).hom.hom (chartC a c) = chartHom a c := by
      change ((affineGlueChartAppIso S hc a).inv ≫ (affineGlueChartAppIso S hc a).hom).hom
        (chartHom a c) = chartHom a c
      rw [Iso.inv_hom_id]; rfl
    have hinvR : (affineGlueChartAppIso S hc b).hom.hom (chartC b c) = chartHom b c := by
      change ((affineGlueChartAppIso S hc b).inv ≫ (affineGlueChartAppIso S hc b).hom).hom
        (chartHom b c) = chartHom b c
      rw [Iso.inv_hom_id]; rfl
    rw [hinvL] at hL; rw [hinvR] at hR
    change (affineGlueOverlapAppIso S hc a b).hom.hom
        (sectionRestrict D.glued inf_le_left (chartC a c)) =
      (affineGlueOverlapAppIso S hc a b).hom.hom
        (sectionRestrict D.glued inf_le_right (chartC b c))
    rw [hL, hR]
    exact (hcompat_ring a b c).symm
  have hfn := Classical.choose_spec
    (D.glued.sheaf.existsUnique_gluing' (affineGlueCover S hc) ⊤
      (fun _ => homOfLE le_top) (affineGlueCover_iSup S hc).ge
      (fun j => chartC j c) hcompat).exists i
  have hval : affineGlueConstants S hc chartHom hcompat_ring c =
      Classical.choose (D.glued.sheaf.existsUnique_gluing' (affineGlueCover S hc) ⊤
        (fun _ => homOfLE le_top) (affineGlueCover_iSup S hc).ge
        (fun j => chartC j c) hcompat).exists := rfl
  rw [hval]
  change (affineGlueChartAppIso S hc i).hom.hom
    (D.glued.sheaf.obj.map (homOfLE le_top).op (Classical.choose _)) = chartHom i c
  rw [hfn]
  change ((affineGlueChartAppIso S hc i).inv ≫
    (affineGlueChartAppIso S hc i).hom).hom (chartHom i c) = chartHom i c
  rw [Iso.inv_hom_id]; rfl

/-- Abstract `UnitCocycle` built from ring-level overlap units on an `AffineGlueSpec`. -/
def affineGlueUnitCocycle (S : AffineGlueSpec)
    (hc : ∀ i j k : S.J, ∀ r : S.R i,
      S.tripleTrans i j k (S.tripleTrans j k i
        (S.tripleTrans k i j (algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r))) =
      algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r)
    (u : ∀ i j : S.J, (Localization.Away (S.e i j))ˣ)
    (hu : ∀ p q s : S.J,
      IsLocalization.Away.awayToAwayRight (S := Localization.Away (S.e p q))
          (P := Localization.Away (S.e p q * S.e p s)) (S.e p q) (S.e p s) (u p q : _) *
        S.tripleTrans p q s
          (IsLocalization.Away.awayToAwayRight (S := Localization.Away (S.e q s))
            (P := Localization.Away (S.e q s * S.e q p)) (S.e q s) (S.e q p) (u q s : _)) =
        IsLocalization.Away.awayToAwayLeft (S := Localization.Away (S.e p s))
          (P := Localization.Away (S.e p q * S.e p s)) (S.e p s) (S.e p q) (u p s : _)) :
    UnitCocycle (affineGlueCover S hc) where
  transition i j := affineGluePullUnit S hc i j (u i j)
  cocycle p q s V hp hq hs := by
    apply Units.ext
    exact affineGlue_triple_section_eq S hc (fun i j => (u i j : _)) hu p q s V hp hq hs

/-- **Genuine `UnitCocycle` for `𝒪(a, b)` on `p1x1Base k`** (`a, b : ℤ`). -/
def p1x1OabCocycle (k : Type) [CommRing k] (a b : ℤ) : UnitCocycle (p1x1Cover k) :=
  affineGlueUnitCocycle (p1x1GlueSpec k) (p1x1GlueSpec_hcocycle k)
    (fun p q => p1x1OabUnitZ k p q a b)
    (fun p q s => p1x1OabUnitZ_cocycle_ring k p q s a b)

/-- **Genuine line bundle `𝒪(a, b)` on the glued scheme `p1x1Base k`** (`a, b : ℤ`). -/
def p1x1OabLineBundle (k : Type) [CommRing k] (a b : ℤ) : LineBundle (p1x1Base k) :=
  (p1x1OabCocycle k a b).lineBundle (p1x1Cover_iSup k)

/-- Structural `k`-algebra map `k →+* Γ(p1x1Base k, ⊤)` glued from `MvPolynomial.C` on each chart. -/
def p1x1Constants (k : Type) [CommRing k] : k →+* Γ(p1x1Base k, ⊤) :=
  affineGlueConstants (p1x1GlueSpec k) (p1x1GlueSpec_hcocycle k)
    (fun _ => MvPolynomial.C) (fun p q c => p1x1Phi_algebraMap_C k p q c)

set_option maxRecDepth 2000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem p1x1Constants_restrict (k : Type) [CommRing k] (p : Fin 2 → Fin 2) (c : k) :
    (affineGlueChartAppIso (p1x1GlueSpec k) (p1x1GlueSpec_hcocycle k) p).hom.hom
      (sectionRestrict ((p1x1GlueSpec k).toGlueData (p1x1GlueSpec_hcocycle k)).glued
        le_top (p1x1Constants k c)) = MvPolynomial.C c :=
  affineGlueConstants_restrict (p1x1GlueSpec k) (p1x1GlueSpec_hcocycle k)
    (fun _ => MvPolynomial.C) (fun p q c => p1x1Phi_algebraMap_C k p q c) p c

/-! ## 3. Bihomogeneous linear-system model and genuine `H⁰(ℙ¹ × ℙ¹, 𝒪(a, b))` -/

/-- `k`-submodule of bihomogeneous polynomials of bidegree `(a, b)` in `(x₀, x₁; y₀, y₁)`. -/
def bihomogeneousSubmodule (k : Type) [CommRing k] (a b : ℕ) :
    Submodule k (MvPolynomial (Fin 2 ⊕ Fin 2) k) where
  carrier := {F | IsBihomogeneous a b F}
  zero_mem' := ⟨MvPolynomial.isWeightedHomogeneous_zero _ _ _,
    MvPolynomial.isWeightedHomogeneous_zero _ _ _⟩
  add_mem' := fun hF hG => hF.add hG
  smul_mem' := fun c F hF => by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact hF.C_mul c

/-- Explicit monomial basis indexing set for `bihomogeneousSubmodule k a b`. -/
def bihomExp (a b : ℕ) (ij : Fin (a + 1) × Fin (b + 1)) : Fin 2 ⊕ Fin 2 →₀ ℕ :=
  Finsupp.single (Sum.inl 0) (a - ij.1.val) +
  Finsupp.single (Sum.inl 1) ij.1.val +
  Finsupp.single (Sum.inr 0) (b - ij.2.val) +
  Finsupp.single (Sum.inr 1) ij.2.val

theorem bihomExp_inl0 (a b : ℕ) (ij : Fin (a + 1) × Fin (b + 1)) :
    bihomExp a b ij (Sum.inl 0) = a - ij.1.val := by
  simp [bihomExp, Finsupp.single_eq_of_ne]

theorem bihomExp_inl1 (a b : ℕ) (ij : Fin (a + 1) × Fin (b + 1)) :
    bihomExp a b ij (Sum.inl 1) = ij.1.val := by
  simp [bihomExp, Finsupp.single_eq_of_ne]

theorem bihomExp_inr0 (a b : ℕ) (ij : Fin (a + 1) × Fin (b + 1)) :
    bihomExp a b ij (Sum.inr 0) = b - ij.2.val := by
  simp [bihomExp, Finsupp.single_eq_of_ne]

theorem bihomExp_inr1 (a b : ℕ) (ij : Fin (a + 1) × Fin (b + 1)) :
    bihomExp a b ij (Sum.inr 1) = ij.2.val := by
  simp [bihomExp, Finsupp.single_eq_of_ne]

theorem bihomExp_injective (a b : ℕ) : Function.Injective (bihomExp a b) := by
  intro x y h
  have h1 := congrArg (fun f : Fin 2 ⊕ Fin 2 →₀ ℕ => f (Sum.inl 1)) h
  have h2 := congrArg (fun f : Fin 2 ⊕ Fin 2 →₀ ℕ => f (Sum.inr 1)) h
  rw [bihomExp_inl1, bihomExp_inl1] at h1
  rw [bihomExp_inr1, bihomExp_inr1] at h2
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

theorem monomial_bihomExp_mem (k : Type) [CommRing k] (a b : ℕ)
    (ij : Fin (a + 1) × Fin (b + 1)) :
    MvPolynomial.monomial (bihomExp a b ij) (1 : k) ∈ bihomogeneousSubmodule k a b := by
  constructor
  · apply MvPolynomial.isWeightedHomogeneous_monomial
    rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [p1xP1WeightFst, Sum.elim_inl, Sum.elim_inr,
      bihomExp_inl0, bihomExp_inl1, bihomExp_inr0, bihomExp_inr1]
    have := ij.1.isLt; simp only [smul_eq_mul, mul_one, mul_zero, add_zero]; omega
  · apply MvPolynomial.isWeightedHomogeneous_monomial
    rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [p1xP1WeightSnd, Sum.elim_inl, Sum.elim_inr,
      bihomExp_inl0, bihomExp_inl1, bihomExp_inr0, bihomExp_inr1]
    have := ij.2.isLt; simp only [smul_eq_mul, mul_one, mul_zero, zero_add]; omega

/-- A `k`-linear equivalence between `bihomogeneousSubmodule k a b` and polynomials in `k[t, s]`
with `deg_t ≤ a` and `deg_s ≤ b` (the chart-`(0, 0)` sections of `𝒪(a, b)`). -/
def boundedBivarSubmodule (k : Type) [CommRing k] (a b : ℕ) :
    Submodule k (MvPolynomial (Fin 2) k) where
  carrier := {f | ∀ d : Fin 2 →₀ ℕ, f.coeff d ≠ 0 → d 0 ≤ a ∧ d 1 ≤ b}
  zero_mem' := fun _ h => absurd (by simp) h
  add_mem' := fun {x y} hx hy d hd => by
    rw [MvPolynomial.coeff_add] at hd
    by_cases h1 : x.coeff d = 0
    · rw [h1, zero_add] at hd; exact hy d hd
    · exact hx d h1
  smul_mem' := fun c f hf d hd => by
    rw [MvPolynomial.coeff_smul, smul_eq_mul] at hd
    exact hf d (right_ne_zero_of_mul hd)

/-- Equivalence between `bihomogeneousSubmodule k a b` and `boundedBivarSubmodule k a b` via
dehomogenization `(x₀, x₁, y₀, y₁) ↦ (1, t, 1, s)`. -/
def bihomEquivBoundedBivar (k : Type) [CommRing k] (a b : ℕ) :
    bihomogeneousSubmodule k a b ≃ₗ[k] boundedBivarSubmodule k a b :=
  let dehom : MvPolynomial (Fin 2 ⊕ Fin 2) k →ₗ[k] MvPolynomial (Fin 2) k :=
    (MvPolynomial.aeval fun v : Fin 2 ⊕ Fin 2 =>
      match v with
      | Sum.inl 0 => (1 : MvPolynomial (Fin 2) k)
      | Sum.inl 1 => MvPolynomial.X 0
      | Sum.inr 0 => 1
      | Sum.inr 1 => MvPolynomial.X 1).toLinearMap
  let homog : MvPolynomial (Fin 2) k →ₗ[k] MvPolynomial (Fin 2 ⊕ Fin 2) k :=
    { toFun := fun f => ∑ d ∈ f.support,
        if h : d 0 ≤ a ∧ d 1 ≤ b then
          MvPolynomial.monomial (bihomExp a b (⟨d 0, by omega⟩, ⟨d 1, by omega⟩)) (f.coeff d)
        else 0
      map_add' := fun f g => by
        classical
        have hsum : ∀ (p : MvPolynomial (Fin 2) k) (S : Finset (Fin 2 →₀ ℕ)),
            p.support ⊆ S →
            (∑ d ∈ p.support,
              if h : d 0 ≤ a ∧ d 1 ≤ b then
                MvPolynomial.monomial (bihomExp a b (⟨d 0, by omega⟩, ⟨d 1, by omega⟩)) (p.coeff d)
              else 0) =
            ∑ d ∈ S,
              if h : d 0 ≤ a ∧ d 1 ≤ b then
                MvPolynomial.monomial (bihomExp a b (⟨d 0, by omega⟩, ⟨d 1, by omega⟩)) (p.coeff d)
              else 0 := by
          intro p S hsub
          refine Finset.sum_subset hsub fun d _ hnot => ?_
          have hz : p.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hnot
          split_ifs <;> simp [hz]
        rw [hsum (f + g) (f.support ∪ g.support) MvPolynomial.support_add,
          hsum f (f.support ∪ g.support) Finset.subset_union_left,
          hsum g (f.support ∪ g.support) Finset.subset_union_right,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        split_ifs <;> simp [MvPolynomial.coeff_add, map_add]
      map_smul' := fun c f => by
        classical
        simp only [RingHom.id_apply]
        rw [Finset.smul_sum]
        have hsum : ∀ (S : Finset (Fin 2 →₀ ℕ)), (c • f).support ⊆ S →
            (∑ d ∈ (c • f).support,
              if h : d 0 ≤ a ∧ d 1 ≤ b then
                MvPolynomial.monomial (bihomExp a b (⟨d 0, Nat.lt_succ_of_le h.1⟩,
                  ⟨d 1, Nat.lt_succ_of_le h.2⟩)) ((c • f).coeff d)
              else 0) =
            ∑ d ∈ S,
              if h : d 0 ≤ a ∧ d 1 ≤ b then
                MvPolynomial.monomial (bihomExp a b (⟨d 0, Nat.lt_succ_of_le h.1⟩,
                  ⟨d 1, Nat.lt_succ_of_le h.2⟩)) ((c • f).coeff d)
              else 0 := by
          intro S hsub
          refine Finset.sum_subset hsub fun d _ hnot => ?_
          have hz : (c • f).coeff d = 0 := MvPolynomial.notMem_support_iff.mp hnot
          rw [MvPolynomial.coeff_smul, smul_eq_mul] at hz
          split_ifs <;> simp [hz]
        rw [hsum f.support (MvPolynomial.support_smul)]
        refine Finset.sum_congr rfl fun d _ => ?_
        split_ifs <;> simp [MvPolynomial.coeff_smul, MvPolynomial.smul_monomial] }
  let hterm_all : ∀ (e : Fin 2 ⊕ Fin 2 →₀ ℕ) (c : k),
      dehom (MvPolynomial.monomial e c) =
        MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) (e (Sum.inl 1)) + Finsupp.single (1 : Fin 2) (e (Sum.inr 1))) c := by
    intro e c
    change (MvPolynomial.aeval _) (MvPolynomial.monomial e c) = _
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      map_finsuppProd, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type,
      Fin.prod_univ_two, Fin.prod_univ_two]
    rw [MvPolynomial.monomial_eq,
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    simp only [map_pow, MvPolynomial.aeval_X, one_pow, one_mul]
  { toFun := fun F => ⟨dehom F.val, by
      intro d hd
      have hmem : ∃ e ∈ F.val.support,
          Finsupp.single (0 : Fin 2) (e (Sum.inl 1)) + Finsupp.single 1 (e (Sum.inr 1)) = d := by
        by_contra hnone
        push Not at hnone
        apply hd
        rw [show F.val = ∑ e ∈ F.val.support, MvPolynomial.monomial e (F.val.coeff e) from
          (MvPolynomial.support_sum_monomial_coeff F.val).symm, map_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun e he => ?_
        rw [hterm_all e (F.val.coeff e), MvPolynomial.coeff_monomial, if_neg (hnone e he)]
      obtain ⟨e, he, hde⟩ := hmem
      have h1 := F.property.1 (MvPolynomial.mem_support_iff.mp he)
      have h2 := F.property.2 (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two] at h1 h2
      simp only [p1xP1WeightFst, p1xP1WeightSnd, Sum.elim_inl, Sum.elim_inr,
        smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h1 h2
      have hd0 : d 0 = e (Sum.inl 1) := by
        rw [← hde]; simp [Finsupp.single_eq_of_ne]
      have hd1 : d 1 = e (Sum.inr 1) := by
        rw [← hde]; simp [Finsupp.single_eq_of_ne]
      omega⟩
    invFun := fun f => ⟨homog f.val, by
      refine Submodule.sum_mem _ fun d _ => ?_
      split_ifs with h
      · have hmem := monomial_bihomExp_mem k a b (⟨d 0, by omega⟩, ⟨d 1, by omega⟩)
        simpa [MvPolynomial.smul_monomial] using
          (bihomogeneousSubmodule k a b).smul_mem (f.val.coeff d) hmem
      · exact (bihomogeneousSubmodule k a b).zero_mem⟩
    map_add' := fun F G => Subtype.ext (map_add dehom F.val G.val)
    map_smul' := fun c F => Subtype.ext (map_smul dehom c F.val)
    left_inv := fun F => Subtype.ext <| by
      change homog (dehom F.val) = F.val
      have hde_hom : ∀ (e : Fin 2 ⊕ Fin 2 →₀ ℕ) (he : e ∈ F.val.support),
          ∃ (h0 : e (Sum.inl 1) < a + 1) (h1 : e (Sum.inr 1) < b + 1),
            bihomExp a b (⟨e (Sum.inl 1), h0⟩, ⟨e (Sum.inr 1), h1⟩) = e := by
        intro e he
        have h1 := F.property.1 (MvPolynomial.mem_support_iff.mp he)
        have h2 := F.property.2 (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two] at h1 h2
        simp only [p1xP1WeightFst, p1xP1WeightSnd, Sum.elim_inl, Sum.elim_inr,
          smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h1 h2
        refine ⟨by omega, by omega, ?_⟩
        ext v
        cases v with
        | inl i => fin_cases i <;> simp [bihomExp_inl0, bihomExp_inl1] <;> omega
        | inr i => fin_cases i <;> simp [bihomExp_inr0, bihomExp_inr1] <;> omega
      conv_lhs =>
        rw [show F.val = ∑ e ∈ F.val.support, MvPolynomial.monomial e (F.val.coeff e) from
          (MvPolynomial.support_sum_monomial_coeff F.val).symm, map_sum, map_sum]
      conv_rhs =>
        rw [show F.val = ∑ e ∈ F.val.support, MvPolynomial.monomial e (F.val.coeff e) from
          (MvPolynomial.support_sum_monomial_coeff F.val).symm]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [hterm_all e (F.val.coeff e)]
      dsimp only [homog, LinearMap.coe_mk, AddHom.coe_mk]
      have hne : F.val.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
      let ed : Fin 2 →₀ ℕ :=
        Finsupp.single (0 : Fin 2) (e (Sum.inl 1)) + Finsupp.single 1 (e (Sum.inr 1))
      have hsupp : (MvPolynomial.monomial ed (F.val.coeff e)).support = {ed} := by
        classical
        rw [MvPolynomial.support_monomial, if_neg hne]
      rw [hsupp, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]
      obtain ⟨h0, h1, hpair⟩ := hde_hom e he
      have hbd : ed 0 ≤ a ∧ ed 1 ≤ b := by
        simp only [ed, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
          Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), add_zero, zero_add]
        omega
      rw [dif_pos hbd]
      congr 1
      have hfst : (⟨ed 0, by omega⟩ : Fin (a + 1)) = ⟨e (Sum.inl 1), h0⟩ := by
        ext; simp [ed, Finsupp.single_eq_of_ne]
      have hsnd : (⟨ed 1, by omega⟩ : Fin (b + 1)) = ⟨e (Sum.inr 1), h1⟩ := by
        ext; simp [ed, Finsupp.single_eq_of_ne]
      rw [hfst, hsnd]
      exact congrArg MvPolynomial.monomial hpair
    right_inv := fun f => Subtype.ext <| by
      change dehom (homog f.val) = f.val
      dsimp only [homog, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_sum]
      conv_rhs => rw [(MvPolynomial.support_sum_monomial_coeff f.val).symm]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hbd := f.property d (MvPolynomial.mem_support_iff.mp hd)
      rw [dif_pos hbd, hterm_all]
      exact congrArg (fun m : Fin 2 →₀ ℕ => MvPolynomial.monomial m (f.val.coeff d))
        (Finsupp.ext fun i => by fin_cases i <;> simp [bihomExp_inl1, bihomExp_inr1, Finsupp.single_eq_of_ne]) }

/-- Explicit monomial basis of `boundedBivarSubmodule k a b`. -/
def boundedBivarBasis (k : Type) [Field k] (a b : ℕ) :
    Module.Basis (Fin (a + 1) × Fin (b + 1)) k (boundedBivarSubmodule k a b) :=
  let exp (ij : Fin (a + 1) × Fin (b + 1)) : Fin 2 →₀ ℕ :=
    Finsupp.single 0 ij.1.val + Finsupp.single 1 ij.2.val
  let vec (ij : Fin (a + 1) × Fin (b + 1)) : boundedBivarSubmodule k a b :=
    ⟨MvPolynomial.monomial (exp ij) 1, fun d hd => by
      rw [MvPolynomial.coeff_monomial] at hd
      split_ifs at hd with h
      · subst h
        have h0 := ij.1.isLt; have h1 := ij.2.isLt
        simp [exp, Finsupp.single_eq_of_ne]; omega
      · exact absurd rfl hd⟩
  Module.Basis.mk
    (v := vec)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc ij
      have hval := congrArg (fun x : boundedBivarSubmodule k a b => x.val.coeff (exp ij)) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_smul, ZeroMemClass.coe_zero, MvPolynomial.coeff_zero, smul_eq_mul] at hval
      rw [Finset.sum_eq_single ij] at hval
      · simpa [vec, MvPolynomial.coeff_monomial] using hval
      · intro kl _ hne
        have hne_exp : exp kl ≠ exp ij := by
          intro heq
          apply hne
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
          simp [exp, Finsupp.single_eq_of_ne] at h0 h1
          exact Prod.ext (Fin.ext h0) (Fin.ext h1)
        simp [vec, MvPolynomial.coeff_monomial, hne_exp]
      · intro hnot; exact absurd (Finset.mem_univ ij) hnot)
    (by
      intro f _
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun ij => f.val.coeff (exp ij), Subtype.ext ?_⟩
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      ext d
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
        vec, MvPolynomial.coeff_monomial]
      by_cases hbd : d 0 ≤ a ∧ d 1 ≤ b
      · let ij : Fin (a + 1) × Fin (b + 1) := (⟨d 0, by omega⟩, ⟨d 1, by omega⟩)
        have hd_eq : exp ij = d := by
          ext r; fin_cases r <;> simp [exp, ij, Finsupp.single_eq_of_ne]
        rw [Finset.sum_eq_single ij]
        · rw [hd_eq, if_pos rfl, mul_one]
        · intro kl _ hne
          have hne_exp : exp kl ≠ d := by
            intro heq
            apply hne
            have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) heq
            have h1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) heq
            simp [exp, Finsupp.single_eq_of_ne] at h0 h1
            exact Prod.ext (Fin.ext h0) (Fin.ext h1)
          rw [if_neg hne_exp, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ ij) hnot
      · have hz : f.val.coeff d = 0 := by
          by_contra hne; exact hbd (f.property d hne)
        rw [hz]
        refine Finset.sum_eq_zero fun kl _ => ?_
        have hne_exp : exp kl ≠ d := by
          intro heq
          apply hbd
          have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) heq
          have h1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) heq
          simp [exp, Finsupp.single_eq_of_ne] at h0 h1
          have := kl.1.isLt; have := kl.2.isLt; omega
        rw [if_neg hne_exp, mul_zero])

/-- `Module.finrank k (bihomogeneousSubmodule k a b) = (a + 1) * (b + 1)`. -/
theorem bihomogeneousSubmodule_finrank (k : Type) [Field k] (a b : ℕ) :
    Module.finrank k (bihomogeneousSubmodule k a b) = (a + 1) * (b + 1) := by
  rw [(bihomEquivBoundedBivar k a b).finrank_eq,
    Module.finrank_eq_card_basis (boundedBivarBasis k a b),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Exact characterization of global sections of `𝒪(a, b)` on `p1x1Base k` via the chart-`(0, 0)`
polynomial in `MvPolynomial (Fin 2) k`. -/
private theorem p1x1Oab_matching_iff (k : Type) [Field k] (a b : ℤ)
    (f : (Fin 2 → Fin 2) → MvPolynomial (Fin 2) k) :
    (∀ p q : Fin 2 → Fin 2,
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q)) (f p) =
        (p1x1OabUnitZ k p q a b : Localization.Away (p1x1Elem k p q)) *
          p1x1Phi k p q (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.Away (p1x1Elem k q p)) (f q))) ↔
    (∀ p : Fin 2 → Fin 2,
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k ![0, 0] p)) (f ![0, 0]) =
        (p1x1OabUnitZ k ![0, 0] p a b : Localization.Away (p1x1Elem k ![0, 0] p)) *
          p1x1Phi k ![0, 0] p (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.Away (p1x1Elem k p ![0, 0])) (f p))) := by
  constructor
  · intro h p; exact h ![0, 0] p
  · intro h p q
    let S := p1x1GlueSpec k
    let p0 : Fin 2 → Fin 2 := ![0, 0]
    let B := Localization.Away (p1x1Elem k p q * p1x1Elem k p p0)
    have hinj : Function.Injective (IsLocalization.Away.awayToAwayRight
        (S := Localization.Away (p1x1Elem k p q)) (P := B) (p1x1Elem k p q) (p1x1Elem k p p0)) := by
      haveI : IsDomain (MvPolynomial (Fin 2) k) := inferInstance
      have hne1 : p1x1Elem k p q ≠ 0 := by
        have : ∀ r : Fin 2, p1x1Fac k p q r ≠ 0 := fun r => by
          unfold p1x1Fac; split_ifs; exact one_ne_zero; exact MvPolynomial.X_ne_zero r
        exact mul_ne_zero (this 0) (this 1)
      have hne2 : p1x1Elem k p p0 ≠ 0 := by
        have : ∀ r : Fin 2, p1x1Fac k p p0 r ≠ 0 := fun r => by
          unfold p1x1Fac; split_ifs; exact one_ne_zero; exact MvPolynomial.X_ne_zero r
        exact mul_ne_zero (this 0) (this 1)
      haveI : IsDomain (Localization.Away (p1x1Elem k p q)) :=
        IsLocalization.isDomain_localization (Submonoid.powers_le.mpr (by
          change p1x1Elem k p q ∈ nonZeroDivisors (MvPolynomial (Fin 2) k)
          exact mem_nonZeroDivisors_of_ne_zero hne1))
      have hinj1 : Function.Injective (algebraMap (MvPolynomial (Fin 2) k)
          (Localization.Away (p1x1Elem k p q))) :=
        IsLocalization.injective (Localization.Away (p1x1Elem k p q))
          (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hne1))
      have hinjB : Function.Injective (algebraMap (MvPolynomial (Fin 2) k) B) :=
        IsLocalization.injective B
          (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hne1 hne2)))
      let fR := IsLocalization.Away.awayToAwayRight
        (S := Localization.Away (p1x1Elem k p q)) (P := B) (p1x1Elem k p q) (p1x1Elem k p p0)
      intro x y hxy
      have hsub : fR (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      obtain ⟨⟨num, den⟩, hm⟩ := IsLocalization.surj (Submonoid.powers (p1x1Elem k p q)) (x - y)
      obtain ⟨m, hden⟩ := den.2
      have hnum_zero : algebraMap (MvPolynomial (Fin 2) k) B num = 0 := by
        have h1 := congrArg fR hm
        dsimp only [fR] at h1
        rw [map_mul, hsub, zero_mul, IsLocalization.Away.awayToAwayRight_eq] at h1
        exact h1.symm
      have hnum0 : num = 0 := hinjB (by simpa using hnum_zero)
      have hxmy : x - y = 0 := by
        have hunit : IsUnit (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
            den.1) := by
          rw [← hden, map_pow]
          exact (IsLocalization.Away.algebraMap_isUnit (p1x1Elem k p q)).pow m
        rw [hnum0, map_zero] at hm
        exact hunit.mul_right_eq_zero.mp (by rw [mul_comm]; exact hm)
      exact sub_eq_zero.mp hxmy
    apply hinj
    -- Push the relation along p0 -> p and p0 -> q using `p1x1OabUnitZ_cocycle_ring`!
    let rR : Localization.Away (p1x1Elem k p q) →+* B :=
      IsLocalization.Away.awayToAwayRight (S := Localization.Away (p1x1Elem k p q))
        (P := B) (p1x1Elem k p q) (p1x1Elem k p p0)
    let rL : Localization.Away (p1x1Elem k p p0) →+* B :=
      IsLocalization.Away.awayToAwayLeft (S := Localization.Away (p1x1Elem k p p0))
        (P := B) (p1x1Elem k p p0) (p1x1Elem k p q)
    let t2 : Localization.Away (p1x1Elem k q p0) →+* B :=
      (S.tripleTrans p q p0).comp
        (IsLocalization.Away.awayToAwayRight (S := Localization.Away (p1x1Elem k q p0))
          (P := Localization.Away (p1x1Elem k q p0 * p1x1Elem k q p))
          (p1x1Elem k q p0) (p1x1Elem k q p))
    have h0p := h p
    have h0q := h q
    -- Apply `p1x1Phi k p p0` to `h0p` and `p1x1Phi k q p0` to `h0q`, using `φ_inv`.
    have hp_eq : rL (algebraMap _ _ (f p)) =
        rL (p1x1OabUnitZ k p p0 a b : _) *
          rL (p1x1Phi k p p0 (algebraMap _ _ (f p0))) := by
      have h1 := congrArg (p1x1Phi k p p0) h0p
      rw [map_mul, show p1x1Phi k p p0 (p1x1Phi k p0 p (algebraMap _ _ (f p))) =
          algebraMap _ _ (f p) from by
        have := RingHom.congr_fun (S.φ_inv p p0) (algebraMap _ _ (f p))
        simpa only [RingHom.comp_apply, RingHom.id_apply] using this] at h1
      have hu_inv : (p1x1OabUnitZ k p p0 a b : Localization.Away (p1x1Elem k p p0)) *
          p1x1Phi k p p0 (p1x1OabUnitZ k p0 p a b : Localization.Away (p1x1Elem k p0 p)) = 1 := by
        have hfac : ∀ r : Fin 2,
            algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p p0))
              (p1x1Fac k p p0 r) *
            p1x1Phi k p p0 (algebraMap _ _ (p1x1Fac k p0 p r)) = 1 := by
          intro r
          by_cases hr : p r = p0 r
          · simp [p1x1Fac, hr, p1x1Phi_alg, p1x1Sub]
          · have h1 : p1x1Fac k p p0 r = MvPolynomial.X r := by simp [p1x1Fac, hr]
            have h2 : p1x1Fac k p0 p r = MvPolynomial.X r := by simp [p1x1Fac, Ne.symm hr]
            rw [h1, h2, p1x1Phi_algebraMap_X]
            simp only [p1x1Coord, if_neg hr, p1x1InvX]
            rw [← h1, mul_comm, mul_assoc, ← map_mul, mul_comm (p1x1Fac k p p0 _),
              p1x1Fac_mul_other k p p0 r, p1x1InvSelf_mul k p p0]
        have hu1 := congrArg Units.val (show
          p1x1OabUnitZ k p p0 a b *
            Units.map (p1x1Phi k p p0).toMonoidHom (p1x1OabUnitZ k p0 p a b) = 1 from by
          simp only [p1x1OabUnitZ, map_mul, map_zpow]
          calc _ = (IsUnit.unit (p1x1Fac_isUnit' k p p0 0) *
                    Units.map (p1x1Phi k p p0).toMonoidHom (IsUnit.unit (p1x1Fac_isUnit' k p0 p 0))) ^ a *
                  (IsUnit.unit (p1x1Fac_isUnit' k p p0 1) *
                    Units.map (p1x1Phi k p p0).toMonoidHom (IsUnit.unit (p1x1Fac_isUnit' k p0 p 1))) ^ b := by
                  rw [mul_zpow, mul_zpow, mul_mul_mul_comm]
            _ = 1 := by
              have hfu : ∀ r : Fin 2, IsUnit.unit (p1x1Fac_isUnit' k p p0 r) *
                  Units.map (p1x1Phi k p p0).toMonoidHom (IsUnit.unit (p1x1Fac_isUnit' k p0 p r)) = 1 :=
                fun r => Units.ext (hfac r)
              rw [hfu 0, hfu 1, one_zpow, one_zpow, mul_one])
        exact hu1
      have h2 := congrArg ((p1x1OabUnitZ k p p0 a b : Localization.Away (p1x1Elem k p p0)) * ·) h1
      rw [← mul_assoc, hu_inv, one_mul] at h2
      simpa only [map_mul] using congrArg rL h2.symm
    have hq_eq : t2 (algebraMap _ _ (f q)) =
        t2 (p1x1OabUnitZ k q p0 a b : _) *
          rL (p1x1Phi k p p0 (algebraMap _ _ (f p0))) := by
      have h1 := congrArg (p1x1Phi k q p0) h0q
      rw [map_mul, show p1x1Phi k q p0 (p1x1Phi k p0 q (algebraMap _ _ (f q))) =
          algebraMap _ _ (f q) from by
        have := RingHom.congr_fun (S.φ_inv q p0) (algebraMap _ _ (f q))
        simpa only [RingHom.comp_apply, RingHom.id_apply] using this] at h1
      have hu_inv : (p1x1OabUnitZ k q p0 a b : Localization.Away (p1x1Elem k q p0)) *
          p1x1Phi k q p0 (p1x1OabUnitZ k p0 q a b : Localization.Away (p1x1Elem k p0 q)) = 1 := by
        have hfac : ∀ r : Fin 2,
            algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k q p0))
              (p1x1Fac k q p0 r) *
            p1x1Phi k q p0 (algebraMap _ _ (p1x1Fac k p0 q r)) = 1 := by
          intro r
          by_cases hr : q r = p0 r
          · simp [p1x1Fac, hr, p1x1Phi_alg, p1x1Sub]
          · have h1' : p1x1Fac k q p0 r = MvPolynomial.X r := by simp [p1x1Fac, hr]
            have h2' : p1x1Fac k p0 q r = MvPolynomial.X r := by simp [p1x1Fac, Ne.symm hr]
            rw [h1', h2', p1x1Phi_algebraMap_X]
            simp only [p1x1Coord, if_neg hr, p1x1InvX]
            rw [← h1', mul_comm, mul_assoc, ← map_mul, mul_comm (p1x1Fac k q p0 _),
              p1x1Fac_mul_other k q p0 r, p1x1InvSelf_mul k q p0]
        exact congrArg Units.val (show
          p1x1OabUnitZ k q p0 a b *
            Units.map (p1x1Phi k q p0).toMonoidHom (p1x1OabUnitZ k p0 q a b) = 1 from by
          simp only [p1x1OabUnitZ, map_mul, map_zpow]
          calc _ = (IsUnit.unit (p1x1Fac_isUnit' k q p0 0) *
                    Units.map (p1x1Phi k q p0).toMonoidHom (IsUnit.unit (p1x1Fac_isUnit' k p0 q 0))) ^ a *
                  (IsUnit.unit (p1x1Fac_isUnit' k q p0 1) *
                    Units.map (p1x1Phi k q p0).toMonoidHom (IsUnit.unit (p1x1Fac_isUnit' k p0 q 1))) ^ b := by
                  rw [mul_zpow, mul_zpow, mul_mul_mul_comm]
            _ = 1 := by
              have hfu : ∀ r : Fin 2, IsUnit.unit (p1x1Fac_isUnit' k q p0 r) *
                  Units.map (p1x1Phi k q p0).toMonoidHom (IsUnit.unit (p1x1Fac_isUnit' k p0 q r)) = 1 :=
                fun r => Units.ext (hfac r)
              rw [hfu 0, hfu 1, one_zpow, one_zpow, mul_one])
      have h2 := congrArg ((p1x1OabUnitZ k q p0 a b : Localization.Away (p1x1Elem k q p0)) * ·) h1
      rw [← mul_assoc, hu_inv, one_mul] at h2
      have h3 := congrArg t2 h2.symm
      rw [map_mul] at h3
      have hcomp_eq : t2 (p1x1Phi k q p0 (algebraMap _ _ (f p0))) =
          rL (p1x1Phi k p p0 (algebraMap _ _ (f p0))) := by
        have hc := p1x1GlueSpec_hcocycle k p q p0
        have hcomp_ring :
            (S.tripleTrans p q p0).comp
              ((IsLocalization.Away.awayToAwayRight (S := Localization.Away (p1x1Elem k q p0))
                (P := Localization.Away (p1x1Elem k q p0 * p1x1Elem k q p))
                (p1x1Elem k q p0) (p1x1Elem k q p)).comp
                ((p1x1Phi k q p0).comp (algebraMap (MvPolynomial (Fin 2) k)
                  (Localization.Away (p1x1Elem k p0 q))))) =
            rL.comp ((p1x1Phi k p p0).comp (algebraMap (MvPolynomial (Fin 2) k)
              (Localization.Away (p1x1Elem k p0 p)))) := by
          apply MvPolynomial.ringHom_ext
          · intro c
            simp only [RingHom.comp_apply, p1x1Phi_algebraMap_C]
            dsimp only [S, rL]
            rw [IsLocalization.Away.awayToAwayRight_eq, (p1x1GlueSpec k).tripleTrans_algebraMap,
              p1x1Phi_algebraMap_C, IsLocalization.Away.awayToAwayRight_eq,
              IsLocalization.Away.awayToAwayLeft_eq]
          · intro r
            simp only [RingHom.comp_apply, p1x1Phi_algebraMap_X]
            dsimp only [p1x1Coord]
            by_cases hqp : q r = p0 r
            · rw [if_pos hqp, IsLocalization.Away.awayToAwayRight_eq,
                S.tripleTrans_algebraMap, p1x1Phi_algebraMap_X]
              simp only [p1x1Coord, rL, IsLocalization.Away.awayToAwayRight_eq,
                IsLocalization.Away.awayToAwayLeft_eq]
              by_cases hpq : p r = q r
              · rw [if_pos hpq, if_pos (hpq.trans hqp)]
                exact (IsLocalization.Away.awayToAwayRight_eq (S.e p q) (S.e p p0) _).trans
                  (IsLocalization.Away.awayToAwayLeft_eq (p1x1Elem k p p0) (p1x1Elem k p q) _).symm
              · rw [if_neg hpq, if_neg (by rw [← hqp]; exact hpq)]
                have hinv1 : (IsLocalization.Away.awayToAwayRight (S.e p q) (S.e p p0))
                    (p1x1InvX k p q r) *
                    algebraMap (MvPolynomial (Fin 2) k) B (MvPolynomial.X r) = 1 := by
                  have hax : (IsLocalization.Away.awayToAwayRight
                      (S := Localization.Away (p1x1Elem k p q)) (P := B)
                      (p1x1Elem k p q) (p1x1Elem k p p0))
                      (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X r)) =
                      algebraMap (MvPolynomial (Fin 2) k) B (MvPolynomial.X r) :=
                    IsLocalization.Away.awayToAwayRight_eq _ _ _
                  change (IsLocalization.Away.awayToAwayRight
                      (S := Localization.Away (p1x1Elem k p q)) (P := B)
                      (p1x1Elem k p q) (p1x1Elem k p p0)) (p1x1InvX k p q r) *
                    algebraMap (MvPolynomial (Fin 2) k) B (MvPolynomial.X r) = 1
                  rw [← hax, ← map_mul, p1x1InvX_mul k p q r hpq, map_one]
                have hinv2 : algebraMap (MvPolynomial (Fin 2) k) B (MvPolynomial.X r) *
                    (IsLocalization.Away.awayToAwayLeft (p1x1Elem k p p0) (p1x1Elem k p q))
                      (p1x1InvX k p p0 r) = 1 := by
                  have hax : (IsLocalization.Away.awayToAwayLeft
                      (S := Localization.Away (p1x1Elem k p p0)) (P := B)
                      (p1x1Elem k p p0) (p1x1Elem k p q))
                      (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X r)) =
                      algebraMap (MvPolynomial (Fin 2) k) B (MvPolynomial.X r) :=
                    IsLocalization.Away.awayToAwayLeft_eq _ _ _
                  have h1 := congrArg (IsLocalization.Away.awayToAwayLeft
                      (S := Localization.Away (p1x1Elem k p p0)) (P := B)
                      (p1x1Elem k p p0) (p1x1Elem k p q))
                    (show algebraMap (MvPolynomial (Fin 2) k)
                        (Localization.Away (p1x1Elem k p p0)) (MvPolynomial.X r) *
                        p1x1InvX k p p0 r = 1 by
                      rw [mul_comm]
                      exact p1x1InvX_mul k p p0 r (by rw [← hqp]; exact hpq))
                  rw [map_mul, map_one] at h1
                  exact (congrArg (· * _) hax.symm).trans h1
                exact left_inv_eq_right_inv hinv1 hinv2
            · rw [if_neg hqp]
              have hinv_t : t2 (p1x1InvX k q p0 r) *
                  t2 (algebraMap (MvPolynomial (Fin 2) k)
                    (Localization.Away (p1x1Elem k q p0)) (MvPolynomial.X r)) = 1 := by
                rw [← map_mul, p1x1InvX_mul k q p0 r hqp, map_one]
              by_cases hpq : p r = q r
              · have hp0 : p r ≠ p0 r := by rw [hpq]; exact hqp
                have hphiX : t2 (algebraMap (MvPolynomial (Fin 2) k)
                      (Localization.Away (p1x1Elem k q p0)) (MvPolynomial.X r)) =
                    rL (algebraMap (MvPolynomial (Fin 2) k)
                      (Localization.Away (p1x1Elem k p p0)) (MvPolynomial.X r)) := by
                  dsimp only [t2]
                  rw [RingHom.comp_apply, IsLocalization.Away.awayToAwayRight_eq,
                    S.tripleTrans_algebraMap, p1x1Phi_algebraMap_X]
                  simp only [p1x1Coord, if_pos hpq]
                  dsimp only [rL]
                  rw [IsLocalization.Away.awayToAwayRight_eq,
                    IsLocalization.Away.awayToAwayLeft_eq]
                rw [if_neg hp0]
                have hinv_p : rL (p1x1InvX k p p0 r) *
                    rL (algebraMap (MvPolynomial (Fin 2) k)
                      (Localization.Away (p1x1Elem k p p0)) (MvPolynomial.X r)) = 1 := by
                  rw [← map_mul, p1x1InvX_mul k p p0 r hp0, map_one]
                rw [hphiX] at hinv_t
                exact left_inv_eq_right_inv hinv_t ((mul_comm _ _).trans hinv_p)
              · have hp0 : p r = p0 r := by
                  have h1 : (p r).val < 2 := (p r).isLt
                  have h2 : (q r).val < 2 := (q r).isLt
                  have h3 : (p0 r).val < 2 := (p0 r).isLt
                  have hnqp : (q r).val ≠ (p0 r).val := fun hv => hqp (Fin.ext hv)
                  have hnpq : (p r).val ≠ (q r).val := fun hv => hpq (Fin.ext hv)
                  exact Fin.ext (by omega)
                rw [if_pos hp0]
                have hphiX : t2 (algebraMap (MvPolynomial (Fin 2) k)
                      (Localization.Away (p1x1Elem k q p0)) (MvPolynomial.X r)) =
                    IsLocalization.Away.awayToAwayRight
                      (S := Localization.Away (p1x1Elem k p q)) (P := B)
                      (p1x1Elem k p q) (p1x1Elem k p p0) (p1x1InvX k p q r) := by
                  dsimp only [t2]
                  rw [RingHom.comp_apply, IsLocalization.Away.awayToAwayRight_eq,
                    S.tripleTrans_algebraMap, p1x1Phi_algebraMap_X]
                  simp only [p1x1Coord, if_neg hpq]
                  rfl
                have hinv_p : IsLocalization.Away.awayToAwayRight
                      (S := Localization.Away (p1x1Elem k p q)) (P := B)
                      (p1x1Elem k p q) (p1x1Elem k p p0) (p1x1InvX k p q r) *
                    rL (algebraMap (MvPolynomial (Fin 2) k)
                      (Localization.Away (p1x1Elem k p p0)) (MvPolynomial.X r)) = 1 := by
                  have hfac : p1x1Fac k p q r = MvPolynomial.X r := by simp [p1x1Fac, hpq]
                  rw [show rL (algebraMap (MvPolynomial (Fin 2) k)
                        (Localization.Away (p1x1Elem k p p0)) (MvPolynomial.X r)) =
                      IsLocalization.Away.awayToAwayRight
                        (S := Localization.Away (p1x1Elem k p q)) (P := B)
                        (p1x1Elem k p q) (p1x1Elem k p p0)
                        (algebraMap (MvPolynomial (Fin 2) k)
                          (Localization.Away (p1x1Elem k p q)) (MvPolynomial.X r)) from by
                    simp [rL, IsLocalization.Away.awayToAwayRight_eq,
                      IsLocalization.Away.awayToAwayLeft_eq]]
                  rw [← map_mul, ← hfac, p1x1InvX, mul_assoc, ← map_mul,
                    mul_comm (p1x1Fac k p q _), p1x1Fac_mul_other k p q r,
                    p1x1InvSelf_mul k p q, map_one]
                rw [hphiX] at hinv_t
                exact left_inv_eq_right_inv hinv_t
                  ((mul_comm
                    (rL (algebraMap (MvPolynomial (Fin 2) k)
                      (Localization.Away (p1x1Elem k p p0)) (MvPolynomial.X r))) _).trans hinv_p)
        exact RingHom.congr_fun hcomp_ring (f p0)
      rw [hcomp_eq] at h3
      exact h3
    rw [map_mul]
    have hphi_fq : rR (p1x1Phi k p q (algebraMap _ _ (f q))) = t2 (algebraMap _ _ (f q)) := by
      dsimp only [t2, rR]
      rw [RingHom.comp_apply, IsLocalization.Away.awayToAwayRight_eq,
        S.tripleTrans_algebraMap]
    rw [hphi_fq, hq_eq, ← mul_assoc,
      show rR (p1x1OabUnitZ k p q a b : _) * t2 (p1x1OabUnitZ k q p0 a b : _) =
          rL (p1x1OabUnitZ k p p0 a b : _) from p1x1OabUnitZ_cocycle_ring k p q p0 a b,
      ← hp_eq]
    simp [rR, rL, IsLocalization.Away.awayToAwayRight_eq, IsLocalization.Away.awayToAwayLeft_eq]

/-- Clearing the denominator of `X r ^ n * φ_{0, p}(g)` when `p` flips only factor `r`. -/
private theorem p1x1_clear_denom (k : Type) [Field k] (r : Fin 2) (a b : ℤ)
    (p : Fin 2 → Fin 2) (hp_r : p r = 1) (hp_o : p (p1x1Other r) = 0)
    (f0 fp : MvPolynomial (Fin 2) k)
    (heq : algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k ![0, 0] p)) f0 =
      (p1x1OabUnitZ k ![0, 0] p a b : Localization.Away (p1x1Elem k ![0, 0] p)) *
        p1x1Phi k ![0, 0] p (algebraMap (MvPolynomial (Fin 2) k)
          (Localization.Away (p1x1Elem k p ![0, 0])) fp))
    (d : Fin 2 →₀ ℕ) (hd : f0.coeff d ≠ 0) :
    (d r : ℤ) ≤ (if r = 0 then a else b) := by
  let p0 : Fin 2 → Fin 2 := ![0, 0]
  let z : ℤ := if r = 0 then a else b
  have hne : p0 r ≠ p r := by fin_cases r <;> simp_all [p0]
  have heq_o : p0 (p1x1Other r) = p (p1x1Other r) := by
    fin_cases r <;> simp_all [p0, p1x1Other]
  have hfac_r : p1x1Fac k p0 p r = MvPolynomial.X r := by simp [p1x1Fac, hne]
  have hfac_o : p1x1Fac k p0 p (p1x1Other r) = 1 := by simp [p1x1Fac, heq_o]
  have hinv : p1x1InvX k p0 p r *
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
        (MvPolynomial.X r) = 1 :=
    p1x1InvX_mul k p0 p r hne
  have hunit_eq : (p1x1OabUnitZ k p0 p a b : Localization.Away (p1x1Elem k p0 p)) =
      ((IsUnit.unit (p1x1Fac_isUnit' k p0 p r) ^ z : _) :
        Localization.Away (p1x1Elem k p0 p)) := by
    fin_cases r
    · have ho : p1x1Fac k p0 p 1 = 1 := hfac_o
      have hu1 : IsUnit.unit (p1x1Fac_isUnit' k p0 p 1) = 1 := by
        ext; change algebraMap _ _ (p1x1Fac k p0 p 1) = 1; rw [ho, map_one]
      simp [p1x1OabUnitZ, hu1, z]
    · have ho : p1x1Fac k p0 p 0 = 1 := hfac_o
      have hu0 : IsUnit.unit (p1x1Fac_isUnit' k p0 p 0) = 1 := by
        ext; change algebraMap _ _ (p1x1Fac k p0 p 0) = 1; rw [ho, map_one]
      simp [p1x1OabUnitZ, hu0, z]
  let N : ℕ := fp.totalDegree
  let M : ℕ := N + (-z).toNat
  let P : ℕ := (z + (M : ℤ)).toNat
  have hP_cast : (P : ℤ) = z + (M : ℤ) := Int.toNat_of_nonneg (by omega)
  have hM_ge_N : N ≤ M := Nat.le_add_right _ _
  have hmul := congrArg
    ((algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
      (MvPolynomial.X r ^ M)) * ·) heq
  have hRHS : algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
        (MvPolynomial.X r ^ M) *
      ((p1x1OabUnitZ k p0 p a b : Localization.Away (p1x1Elem k p0 p)) *
        p1x1Phi k p0 p (algebraMap (MvPolynomial (Fin 2) k)
          (Localization.Away (p1x1Elem k p p0)) fp)) =
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
        (∑ e ∈ fp.support,
          MvPolynomial.C (fp.coeff e) *
            MvPolynomial.X (p1x1Other r) ^ e (p1x1Other r) *
            MvPolynomial.X r ^ (P - e r)) := by
    rw [hunit_eq, ← mul_assoc]
    have hpow_z : algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
          (MvPolynomial.X r ^ M) *
        ((IsUnit.unit (p1x1Fac_isUnit' k p0 p r) ^ z : _) :
          Localization.Away (p1x1Elem k p0 p)) =
        algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
          (MvPolynomial.X r) ^ P := by
      let ur : (Localization.Away (p1x1Elem k p0 p))ˣ := IsUnit.unit (p1x1Fac_isUnit' k p0 p r)
      have hur : (ur : Localization.Away (p1x1Elem k p0 p)) =
          algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
            (MvPolynomial.X r) := by
        change algebraMap _ _ (p1x1Fac k p0 p r) = _; rw [hfac_r]
      rw [map_pow, ← hur, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        ← zpow_natCast ur M, ← zpow_add, add_comm (M : ℤ) z, ← hP_cast, zpow_natCast,
        Units.val_pow_eq_pow_val]
    rw [hpow_z]
    conv_lhs => rw [(MvPolynomial.support_sum_monomial_coeff fp).symm, map_sum, map_sum]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have he_le : e r ≤ P := by
      have hdeg : e r ≤ fp.totalDegree := by
        refine le_trans ?_ (Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ v => v) he)
        rw [Finsupp.sum_fintype _ _ (by simp)]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      omega
    have hsplit_mon : MvPolynomial.monomial e (fp.coeff e) =
        MvPolynomial.C (fp.coeff e) * MvPolynomial.X (p1x1Other r) ^ e (p1x1Other r) *
          MvPolynomial.X r ^ e r := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
      fin_cases r <;> simp [p1x1Other, Fin.prod_univ_two] <;> ring
    rw [hsplit_mon, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
      p1x1Phi_algebraMap_C, p1x1Phi_algebraMap_X, p1x1Phi_algebraMap_X]
    simp only [p1x1Coord, if_pos heq_o, if_neg hne]
    have hpow_cancel :
        algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
            (MvPolynomial.X r) ^ P *
          (p1x1InvX k p0 p r) ^ e r =
        algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
            (MvPolynomial.X r) ^ (P - e r) := by
      have hsplit : P = (P - e r) + e r := by omega
      conv_lhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow,
        mul_comm _ (p1x1InvX k p0 p r), hinv, one_pow, mul_one]
    calc _ = (algebraMap _ _ (MvPolynomial.C (fp.coeff e)) *
              algebraMap _ _ (MvPolynomial.X (p1x1Other r)) ^ e (p1x1Other r)) *
            (algebraMap _ _ (MvPolynomial.X r) ^ P * (p1x1InvX k p0 p r) ^ e r) := by ring
      _ = _ := by rw [hpow_cancel, map_mul, map_mul, map_pow, map_pow]
  rw [← map_mul, hRHS] at hmul
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) k)
      (Localization.Away (p1x1Elem k p0 p))) := by
    haveI : IsDomain (MvPolynomial (Fin 2) k) := inferInstance
    refine IsLocalization.injective (M := Submonoid.powers (p1x1Elem k p0 p))
      (Localization.Away (p1x1Elem k p0 p))
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero ?_ ?_))) <;>
      (unfold p1x1Fac; split_ifs; exact one_ne_zero; exact MvPolynomial.X_ne_zero _)
  have hpoly := hinj hmul
  by_contra hgt
  push Not at hgt
  have hcoeff := congrArg (fun q : MvPolynomial (Fin 2) k => q.coeff (d + Finsupp.single r M)) hpoly
  have hL : (MvPolynomial.X r ^ M * f0).coeff (d + Finsupp.single r M) = f0.coeff d := by
    rw [MvPolynomial.X_pow_eq_monomial, add_comm d, MvPolynomial.coeff_monomial_mul, one_mul]
  have hR : (∑ e ∈ fp.support,
      MvPolynomial.C (fp.coeff e) *
        MvPolynomial.X (p1x1Other r) ^ e (p1x1Other r) *
        MvPolynomial.X r ^ (P - e r)).coeff (d + Finsupp.single r M) = 0 := by
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    have hmon_eq : MvPolynomial.C (fp.coeff e) *
          MvPolynomial.X (p1x1Other r) ^ e (p1x1Other r) *
          MvPolynomial.X r ^ (P - e r) =
        MvPolynomial.monomial
          (Finsupp.single (p1x1Other r) (e (p1x1Other r)) + Finsupp.single r (P - e r))
          (fp.coeff e) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
      fin_cases r <;> simp [p1x1Other, Fin.prod_univ_two] <;> ring
    rw [hmon_eq, MvPolynomial.coeff_monomial, if_neg]
    intro heq_exp
    have hr_eq := congrArg (fun g : Fin 2 →₀ ℕ => g r) heq_exp
    have hor_ne : p1x1Other r ≠ r := by fin_cases r <;> decide
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hor_ne.symm,
      zero_add] at hr_eq
    omega
  rw [hL, hR] at hcoeff
  exact hd hcoeff

/-- Checking the `𝒪(a, b)` condition against `(0, 0)` characterizes `boundedBivarSubmodule k a b`
when `a, b : ℕ`. -/
private theorem p1x1Oab_zero_cond_iff (k : Type) [Field k] (a b : ℕ)
    (f0 : MvPolynomial (Fin 2) k) :
    (∃ f : (Fin 2 → Fin 2) → MvPolynomial (Fin 2) k, f ![0, 0] = f0 ∧
      ∀ p : Fin 2 → Fin 2,
        algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k ![0, 0] p)) (f ![0, 0]) =
          (p1x1OabUnitZ k ![0, 0] p a b : Localization.Away (p1x1Elem k ![0, 0] p)) *
            p1x1Phi k ![0, 0] p (algebraMap (MvPolynomial (Fin 2) k)
              (Localization.Away (p1x1Elem k p ![0, 0])) (f p))) ↔
    f0 ∈ boundedBivarSubmodule k a b := by
  let p0 : Fin 2 → Fin 2 := ![0, 0]
  constructor
  · rintro ⟨f, rfl, hf⟩ d hd
    have h0 : (d 0 : ℤ) ≤ a := by
      simpa using p1x1_clear_denom k 0 a b ![1, 0] rfl rfl (f p0) (f ![1, 0]) (hf ![1, 0]) d hd
    have h1 : (d 1 : ℤ) ≤ b := by
      simpa using p1x1_clear_denom k 1 a b ![0, 1] rfl rfl (f p0) (f ![0, 1]) (hf ![0, 1]) d hd
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  · intro hf0
    let f : (Fin 2 → Fin 2) → MvPolynomial (Fin 2) k := fun p =>
      ∑ d ∈ f0.support, MvPolynomial.C (f0.coeff d) *
        (if p 0 = 0 then MvPolynomial.X 0 ^ d 0 else MvPolynomial.X 0 ^ (a - d 0)) *
        (if p 1 = 0 then MvPolynomial.X 1 ^ d 1 else MvPolynomial.X 1 ^ (b - d 1))
    refine ⟨f, ?_, fun p => ?_⟩
    · simp only [f, p0, Matrix.cons_val_zero, Matrix.cons_val_one, if_true]
      conv_rhs => rw [(MvPolynomial.support_sum_monomial_coeff f0).symm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      ring
    · simp only [f, p0, Matrix.cons_val_zero, Matrix.cons_val_one, if_true, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have ⟨hd0, hd1⟩ := hf0 d (MvPolynomial.mem_support_iff.mp hd)
      rw [p1x1OabUnitZ_nat, p1x1OabUnit_coe]
      have hterm_fac : ∀ r : Fin 2, ∀ (dr nr : ℕ), dr ≤ nr →
          algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
              (p1x1Fac k p0 p r) ^ nr *
            p1x1Phi k p0 p (algebraMap (MvPolynomial (Fin 2) k)
              (Localization.Away (p1x1Elem k p p0))
              (if p r = 0 then MvPolynomial.X r ^ dr else MvPolynomial.X r ^ (nr - dr))) =
          algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
            (MvPolynomial.X r ^ dr) := by
        intro r dr nr hle
        have hp0r : p0 r = 0 := by fin_cases r <;> rfl
        by_cases hr : p r = 0
        · have heqr : p0 r = p r := hp0r.trans hr.symm
          rw [if_pos hr, show p1x1Fac k p0 p r = 1 from by simp [p1x1Fac, heqr],
            map_one, one_pow, one_mul, map_pow, map_pow, p1x1Phi_algebraMap_X,
            p1x1Coord, if_pos heqr, ← map_pow]
        · have hner : p0 r ≠ p r := by rw [hp0r]; exact Ne.symm hr
          rw [if_neg hr, show p1x1Fac k p0 p r = MvPolynomial.X r from by simp [p1x1Fac, hner],
            map_pow, map_pow, p1x1Phi_algebraMap_X, p1x1Coord, if_neg hner, map_pow]
          have hinv : p1x1InvX k p0 p r *
              algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
                (MvPolynomial.X r) = 1 :=
            p1x1InvX_mul k p0 p r hner
          calc algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
                (MvPolynomial.X r) ^ nr * (p1x1InvX k p0 p r) ^ (nr - dr)
              = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
                  (MvPolynomial.X r) ^ (dr + (nr - dr)) * (p1x1InvX k p0 p r) ^ (nr - dr) := by
                rw [Nat.add_sub_cancel' hle]
            _ = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
                  (MvPolynomial.X r) ^ dr *
                (p1x1InvX k p0 p r *
                  algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
                    (MvPolynomial.X r)) ^ (nr - dr) := by
                rw [pow_add, mul_assoc, mul_pow]; ring
            _ = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
                  (MvPolynomial.X r) ^ dr := by
                rw [hinv, one_pow, mul_one]
      have h0 := hterm_fac 0 (d 0) a hd0
      have h1 := hterm_fac 1 (d 1) b hd1
      rw [map_mul, map_mul]
      change algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
            (MvPolynomial.C (f0.coeff d)) *
          algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
            (MvPolynomial.X 0 ^ d 0) *
          algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
            (MvPolynomial.X 1 ^ d 1) = _
      rw [← h0, ← h1]
      simp only [map_mul, p1x1Phi_algebraMap_C]
      ring

set_option maxRecDepth 2000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Global sections of `𝒪(a, b)` on `p1x1Base k` are `k`-linearly equivalent to
`boundedBivarSubmodule k a b` (for `a, b : ℕ`). -/
private def p1x1OabSectionsEquivBounded (k : Type) [Field k] (a b : ℕ) :
    letI : Module k ((p1x1OabLineBundle k a b).val.val.obj (op ⊤)) :=
      Module.compHom _ (p1x1Constants k)
    (p1x1OabLineBundle k a b).val.val.obj (op ⊤) ≃ₗ[k] boundedBivarSubmodule k a b := by
  let S := p1x1GlueSpec k
  let hc := p1x1GlueSpec_hcocycle k
  let c := p1x1OabCocycle k a b
  letI : Module k ((p1x1OabLineBundle k a b).val.val.obj (op ⊤)) :=
    Module.compHom _ (p1x1Constants k)
  let chartFun (s : c.Sections ⊤) (p : Fin 2 → Fin 2) : MvPolynomial (Fin 2) k :=
    (affineGlueChartAppIso S hc p).hom.hom
      (sectionRestrict (S.toGlueData hc).glued
        (le_inf le_top le_rfl : affineGlueCover S hc p ≤ ⊤ ⊓ affineGlueCover S hc p) (s.val p))
  have hchart_match (s : c.Sections ⊤) (p q : Fin 2 → Fin 2) :
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q)) (chartFun s p) =
        (p1x1OabUnitZ k p q a b : Localization.Away (p1x1Elem k p q)) *
          p1x1Phi k p q (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.Away (p1x1Elem k q p)) (chartFun s q)) := by
    have hraw := s.property (p1x1Cover k p ⊓ p1x1Cover k q) le_top p q inf_le_left inf_le_right
    have hev := congrArg (affineGlueOverlapAppIso S hc p q).hom.hom hraw
    simp only [map_mul, c, p1x1OabCocycle, UnitCocycle.transitionOn_inf] at hev
    have hL := affineGlue_restrict_left S hc p q
      (sectionRestrict (S.toGlueData hc).glued
        (le_inf le_top le_rfl : affineGlueCover S hc p ≤ ⊤ ⊓ affineGlueCover S hc p) (s.val p))
    have hR := affineGlue_restrict_right S hc p q
      (sectionRestrict (S.toGlueData hc).glued
        (le_inf le_top le_rfl : affineGlueCover S hc q ≤ ⊤ ⊓ affineGlueCover S hc q) (s.val q))
    have hU : (affineGlueOverlapAppIso S hc p q).hom.hom
        ((affineGlueOverlapAppIso S hc p q).inv.hom (p1x1OabUnitZ k p q a b : _)) =
        (p1x1OabUnitZ k p q a b : _) := by
      change ((affineGlueOverlapAppIso S hc p q).inv ≫ (affineGlueOverlapAppIso S hc p q).hom).hom _ = _
      rw [Iso.inv_hom_id]; rfl
    rw [sectionRestrict_comp] at hL hR
    rw [hL, hR] at hev
    simp only [affineGlueUnitCocycle, affineGluePullUnit, Units.coe_map,
      MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe] at hev
    rw [show (affineGlueOverlapAppIso S hc p q).hom.hom
          ((affineGlueOverlapAppIso (p1x1GlueSpec k) (p1x1GlueSpec_hcocycle k) p q).inv.hom
            (p1x1OabUnitZ k p q a b : _)) = (p1x1OabUnitZ k p q a b : _) from
        Iso.inv_hom_id_apply (affineGlueOverlapAppIso S hc p q) _] at hev
    exact hev
  let toPoly (s : c.Sections ⊤) : boundedBivarSubmodule k a b :=
    ⟨chartFun s ![0, 0], (p1x1Oab_zero_cond_iff k a b (chartFun s ![0, 0])).mp
      ⟨chartFun s, rfl, fun p => hchart_match s ![0, 0] p⟩⟩
  let ofPoly (f0 : boundedBivarSubmodule k a b) : c.Sections ⊤ := by
    let p0 : Fin 2 → Fin 2 := ![0, 0]
    let f : (Fin 2 → Fin 2) → MvPolynomial (Fin 2) k := fun p =>
      ∑ d ∈ f0.val.support, MvPolynomial.C (f0.val.coeff d) *
        (if p 0 = 0 then MvPolynomial.X 0 ^ d 0 else MvPolynomial.X 0 ^ (a - d 0)) *
        (if p 1 = 0 then MvPolynomial.X 1 ^ d 1 else MvPolynomial.X 1 ^ (b - d 1))
    have hmatch0 : ∀ p,
        algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p)) (f p0) =
          (p1x1OabUnitZ k p0 p a b : Localization.Away (p1x1Elem k p0 p)) *
            p1x1Phi k p0 p (algebraMap (MvPolynomial (Fin 2) k)
              (Localization.Away (p1x1Elem k p p0)) (f p)) := by
      intro p
      have hf0_eq : f p0 = f0.val := by
        simp only [f, p0, Matrix.cons_val_zero, Matrix.cons_val_one, if_true]
        conv_rhs => rw [(MvPolynomial.support_sum_monomial_coeff f0.val).symm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]; ring
      rw [hf0_eq]
      simp only [f, map_sum, Finset.mul_sum]
      conv_lhs => rw [(MvPolynomial.support_sum_monomial_coeff f0.val).symm, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have ⟨hd0, hd1⟩ := f0.property d (MvPolynomial.mem_support_iff.mp hd)
      rw [p1x1OabUnitZ_nat, p1x1OabUnit_coe]
      have hterm_fac : ∀ r : Fin 2, ∀ (dr nr : ℕ), dr ≤ nr →
          algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
              (p1x1Fac k p0 p r) ^ nr *
            p1x1Phi k p0 p (algebraMap (MvPolynomial (Fin 2) k)
              (Localization.Away (p1x1Elem k p p0))
              (if p r = 0 then MvPolynomial.X r ^ dr else MvPolynomial.X r ^ (nr - dr))) =
          algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
            (MvPolynomial.X r ^ dr) := by
        intro r dr nr hle
        have hp0r : p0 r = 0 := by fin_cases r <;> rfl
        by_cases hr : p r = 0
        · have heqr : p0 r = p r := hp0r.trans hr.symm
          rw [if_pos hr, show p1x1Fac k p0 p r = 1 from by simp [p1x1Fac, heqr],
            map_one, one_pow, one_mul, map_pow, map_pow, p1x1Phi_algebraMap_X,
            p1x1Coord, if_pos heqr, ← map_pow]
        · have hner : p0 r ≠ p r := by rw [hp0r]; exact Ne.symm hr
          rw [if_neg hr, show p1x1Fac k p0 p r = MvPolynomial.X r from by simp [p1x1Fac, hner],
            map_pow, map_pow, p1x1Phi_algebraMap_X, p1x1Coord, if_neg hner, map_pow]
          have hinv : p1x1InvX k p0 p r *
              algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
                (MvPolynomial.X r) = 1 :=
            p1x1InvX_mul k p0 p r hner
          calc algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
                (MvPolynomial.X r) ^ nr * (p1x1InvX k p0 p r) ^ (nr - dr)
              = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
                  (MvPolynomial.X r) ^ (dr + (nr - dr)) * (p1x1InvX k p0 p r) ^ (nr - dr) := by
                rw [Nat.add_sub_cancel' hle]
            _ = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
                  (MvPolynomial.X r) ^ dr *
                (p1x1InvX k p0 p r *
                  algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
                    (MvPolynomial.X r)) ^ (nr - dr) := by
                rw [pow_add, mul_assoc, mul_pow]; ring
            _ = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
                  (MvPolynomial.X r) ^ dr := by
                rw [hinv, one_pow, mul_one]
      have h0 := hterm_fac 0 (d 0) a hd0
      have h1 := hterm_fac 1 (d 1) b hd1
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
        map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, p1x1Phi_algebraMap_C]
      rw [← h0, ← h1]
      ring
    have hmatch := (p1x1Oab_matching_iff k a b f).mpr hmatch0
    refine ⟨fun p => sectionRestrict (S.toGlueData hc).glued
      (inf_le_right : ⊤ ⊓ affineGlueCover S hc p ≤ affineGlueCover S hc p)
      ((affineGlueChartAppIso S hc p).inv.hom (f p)), ?_⟩
    intro V _ p q hp hq
    have hpair :
        sectionRestrict (S.toGlueData hc).glued inf_le_left
          ((affineGlueChartAppIso S hc p).inv.hom (f p)) =
        (c.transition p q :
            Γ((S.toGlueData hc).glued, affineGlueCover S hc p ⊓ affineGlueCover S hc q)) *
          sectionRestrict (S.toGlueData hc).glued inf_le_right
            ((affineGlueChartAppIso S hc q).inv.hom (f q)) := by
      apply (affineGlueOverlapAppIso S hc p q).commRingCatIsoToRingEquiv.injective
      change (affineGlueOverlapAppIso S hc p q).hom.hom _ =
        (affineGlueOverlapAppIso S hc p q).hom.hom (_ * _)
      rw [map_mul, affineGlue_restrict_left S hc p q, affineGlue_restrict_right S hc p q]
      have hp_id : ∀ r, (affineGlueChartAppIso S hc r).hom.hom
          ((affineGlueChartAppIso S hc r).inv.hom (f r)) = f r := fun r => by
        change ((affineGlueChartAppIso S hc r).inv ≫ (affineGlueChartAppIso S hc r).hom).hom _ = _
        rw [Iso.inv_hom_id]; rfl
      have hu_id : (affineGlueOverlapAppIso S hc p q).hom.hom
          ((affineGlueOverlapAppIso S hc p q).inv.hom (p1x1OabUnitZ k p q a b : _)) =
          (p1x1OabUnitZ k p q a b : _) := by
        change ((affineGlueOverlapAppIso S hc p q).inv ≫ (affineGlueOverlapAppIso S hc p q).hom).hom _ = _
        rw [Iso.inv_hom_id]; rfl
      rw [hp_id p, hp_id q]
      simp only [c, p1x1OabCocycle, affineGlueUnitCocycle, affineGluePullUnit,
        Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
      rw [show (affineGlueOverlapAppIso S hc p q).hom.hom
            ((affineGlueOverlapAppIso (p1x1GlueSpec k) (p1x1GlueSpec_hcocycle k) p q).inv.hom
              (p1x1OabUnitZ k p q a b : _)) = (p1x1OabUnitZ k p q a b : _) from
          Iso.inv_hom_id_apply (affineGlueOverlapAppIso S hc p q) _]
      exact hmatch p q
    have hV := congrArg (sectionRestrict (S.toGlueData hc).glued (le_inf hp hq)) hpair
    simp only [map_mul, UnitCocycle.transitionOn,
      Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe] at hV ⊢
    dsimp only [S, hc, p1x1Base, p1x1Glue] at hV ⊢
    convert hV
    all_goals
      (repeat' (first
        | rfl
        | exact Subsingleton.elim _ _
        | apply heq_of_eq
        | congr 1))
  have huniq : ∀ (s t : c.Sections ⊤), chartFun s ![0, 0] = chartFun t ![0, 0] → s = t := by
    intro s t h0
    apply Subtype.ext
    funext p
    have hchart_eq : chartFun s p = chartFun t p := by
      have hinj_alg : Function.Injective (algebraMap (MvPolynomial (Fin 2) k)
          (Localization.Away (p1x1Elem k p ![0, 0]))) := by
        haveI : IsDomain (MvPolynomial (Fin 2) k) := inferInstance
        refine IsLocalization.injective (M := Submonoid.powers (p1x1Elem k p ![0, 0]))
          (Localization.Away (p1x1Elem k p ![0, 0]))
          (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero ?_ ?_))) <;>
          (unfold p1x1Fac; split_ifs; exact one_ne_zero; exact MvPolynomial.X_ne_zero _)
      apply hinj_alg
      rw [hchart_match s p ![0, 0], hchart_match t p ![0, 0], h0]
    have hsec_eq : sectionRestrict (S.toGlueData hc).glued
          (le_inf le_top le_rfl : affineGlueCover S hc p ≤ ⊤ ⊓ affineGlueCover S hc p) (s.val p) =
        sectionRestrict (S.toGlueData hc).glued
          (le_inf le_top le_rfl : affineGlueCover S hc p ≤ ⊤ ⊓ affineGlueCover S hc p) (t.val p) :=
      (affineGlueChartAppIso S hc p).commRingCatIsoToRingEquiv.injective (by
        change (affineGlueChartAppIso S hc p).hom.hom _ = (affineGlueChartAppIso S hc p).hom.hom _
        exact hchart_eq)
    have hres := congrArg (sectionRestrict (S.toGlueData hc).glued
      (inf_le_right : ⊤ ⊓ affineGlueCover S hc p ≤ affineGlueCover S hc p)) hsec_eq
    rw [sectionRestrict_comp, sectionRestrict_comp] at hres
    have hid : (S.toGlueData hc).glued.presheaf.map (homOfLE (le_refl (⊤ ⊓ affineGlueCover S hc p))).op = 𝟙 _ := by
      rw [show homOfLE (le_refl (⊤ ⊓ affineGlueCover S hc p)) = 𝟙 _ from rfl,
        CategoryTheory.op_id, (S.toGlueData hc).glued.presheaf.map_id]
    change ((S.toGlueData hc).glued.presheaf.map (homOfLE (le_refl _)).op).hom (s.val p) =
      ((S.toGlueData hc).glued.presheaf.map (homOfLE (le_refl _)).op).hom (t.val p) at hres
    rw [hid] at hres
    exact hres
  exact
    { toFun := toPoly
      invFun := ofPoly
      map_add' := fun s t => Subtype.ext <| by
        change (affineGlueChartAppIso S hc ![0, 0]).hom.hom
          (sectionRestrict (S.toGlueData hc).glued
            (le_inf le_top le_rfl : affineGlueCover S hc ![0, 0] ≤ ⊤ ⊓ affineGlueCover S hc ![0, 0])
            (s.val ![0, 0] + t.val ![0, 0])) = chartFun s ![0, 0] + chartFun t ![0, 0]
        rw [map_add, map_add]
      map_smul' := fun r s => Subtype.ext <| by
        change (affineGlueChartAppIso S hc ![0, 0]).hom.hom
          (sectionRestrict (S.toGlueData hc).glued
            (le_inf le_top le_rfl : affineGlueCover S hc ![0, 0] ≤ ⊤ ⊓ affineGlueCover S hc ![0, 0])
            (sectionRestrict (S.toGlueData hc).glued inf_le_left (p1x1Constants k r) * s.val ![0, 0])) =
          r • chartFun s ![0, 0]
        rw [map_mul, map_mul, sectionRestrict_comp, p1x1Constants_restrict,
          Algebra.smul_def, MvPolynomial.algebraMap_eq]
      left_inv := fun s => huniq (ofPoly (toPoly s)) s <| by
        have hstep : chartFun (ofPoly (toPoly s)) ![0, 0] =
            (affineGlueChartAppIso S hc ![0, 0]).hom.hom
              ((affineGlueChartAppIso S hc ![0, 0]).inv.hom
                (∑ d ∈ (chartFun s ![0, 0]).support,
                  MvPolynomial.C ((chartFun s ![0, 0]).coeff d) *
                    (MvPolynomial.X 0 ^ d 0) * (MvPolynomial.X 1 ^ d 1))) := by
          dsimp only [chartFun, ofPoly, toPoly]
          rw [sectionRestrict_comp]
          have hid : (S.toGlueData hc).glued.presheaf.map
              (homOfLE (le_refl (affineGlueCover S hc ![0, 0]))).op = 𝟙 _ := by
            rw [show homOfLE (le_refl (affineGlueCover S hc ![0, 0])) = 𝟙 _ from rfl,
              CategoryTheory.op_id, (S.toGlueData hc).glued.presheaf.map_id]
          simp only [sectionRestrict, hid, CommRingCat.hom_id, RingHom.id_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, if_true]
        rw [hstep]
        rw [show (affineGlueChartAppIso S hc ![0, 0]).hom.hom
              ((affineGlueChartAppIso S hc ![0, 0]).inv.hom
                (∑ d ∈ (chartFun s ![0, 0]).support,
                  MvPolynomial.C ((chartFun s ![0, 0]).coeff d) *
                    (MvPolynomial.X 0 ^ d 0) * (MvPolynomial.X 1 ^ d 1))) =
              (∑ d ∈ (chartFun s ![0, 0]).support,
                MvPolynomial.C ((chartFun s ![0, 0]).coeff d) *
                  (MvPolynomial.X 0 ^ d 0) * (MvPolynomial.X 1 ^ d 1)) from
            Iso.inv_hom_id_apply (affineGlueChartAppIso S hc ![0, 0]) _]
        conv_rhs => rw [(MvPolynomial.support_sum_monomial_coeff (chartFun s ![0, 0])).symm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]; ring
      right_inv := fun f0 => Subtype.ext <| by
        have hstep : (toPoly (ofPoly f0)).val =
            (affineGlueChartAppIso S hc ![0, 0]).hom.hom
              ((affineGlueChartAppIso S hc ![0, 0]).inv.hom
                (∑ d ∈ f0.val.support,
                  MvPolynomial.C (f0.val.coeff d) *
                    (MvPolynomial.X 0 ^ d 0) * (MvPolynomial.X 1 ^ d 1))) := by
          dsimp only [toPoly, chartFun, ofPoly]
          rw [sectionRestrict_comp]
          have hid : (S.toGlueData hc).glued.presheaf.map
              (homOfLE (le_refl (affineGlueCover S hc ![0, 0]))).op = 𝟙 _ := by
            rw [show homOfLE (le_refl (affineGlueCover S hc ![0, 0])) = 𝟙 _ from rfl,
              CategoryTheory.op_id, (S.toGlueData hc).glued.presheaf.map_id]
          simp only [sectionRestrict, hid, CommRingCat.hom_id, RingHom.id_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, if_true]
        rw [hstep]
        rw [show (affineGlueChartAppIso S hc ![0, 0]).hom.hom
              ((affineGlueChartAppIso S hc ![0, 0]).inv.hom
                (∑ d ∈ f0.val.support,
                  MvPolynomial.C (f0.val.coeff d) *
                    (MvPolynomial.X 0 ^ d 0) * (MvPolynomial.X 1 ^ d 1))) =
              (∑ d ∈ f0.val.support,
                MvPolynomial.C (f0.val.coeff d) *
                  (MvPolynomial.X 0 ^ d 0) * (MvPolynomial.X 1 ^ d 1)) from
            Iso.inv_hom_id_apply (affineGlueChartAppIso S hc ![0, 0]) _]
        conv_rhs => rw [(MvPolynomial.support_sum_monomial_coeff f0.val).symm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]; ring }

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Genuine degree-zero sheaf cohomology of `𝒪(a, b)` on `ℙ¹ × ℙ¹`**:
`H⁰(p1x1Base k, 𝒪(a, b)) ≃ₗ[k] bihomogeneousSubmodule k a b` for all `a, b : ℕ`. -/
def p1x1OabH0EquivBihomogeneous (k : Type) [Field k] (a b : ℕ) :
    letI := moduleCohomologyModuleOfHom (p1x1Base k)
      (p1x1Constants k) (p1x1OabLineBundle k a b).val 0
    Sheaf.H (moduleAddSheaf (p1x1Base k) (p1x1OabLineBundle k a b).val) 0 ≃ₗ[k]
      bihomogeneousSubmodule k a b := by
  letI := moduleCohomologyModuleOfHom (p1x1Base k)
    (p1x1Constants k) (p1x1OabLineBundle k a b).val 0
  letI : Module k ((p1x1OabLineBundle k a b).val.val.obj (op ⊤)) :=
    Module.compHom _ (p1x1Constants k)
  exact (moduleH0EquivOfHom (p1x1Base k) (p1x1Constants k) (p1x1OabLineBundle k a b).val).trans
    ((p1x1OabSectionsEquivBounded k a b).trans (bihomEquivBoundedBivar k a b).symm)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **`h⁰(ℙ¹ × ℙ¹, 𝒪(a, b)) = (a + 1) * (b + 1)`** in genuine sheaf cohomology `CategoryTheory.Sheaf.H`
for all `a, b : ℕ` and every field `k`. -/
theorem p1x1Oab_h0_eq (k : Type) [Field k] (a b : ℕ) :
    letI := moduleCohomologyModuleOfHom (p1x1Base k)
      (p1x1Constants k) (p1x1OabLineBundle k a b).val 0
    Module.finrank k
      (Sheaf.H (moduleAddSheaf (p1x1Base k) (p1x1OabLineBundle k a b).val) 0) =
      (a + 1) * (b + 1) := by
  letI := moduleCohomologyModuleOfHom (p1x1Base k)
    (p1x1Constants k) (p1x1OabLineBundle k a b).val 0
  rw [(p1x1OabH0EquivBihomogeneous k a b).finrank_eq, bihomogeneousSubmodule_finrank]

set_option maxRecDepth 2000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **`h⁰(ℙ¹ × ℙ¹, 𝒪(a, b)) = 0` when `a < 0` or `b < 0`** in genuine sheaf cohomology. -/
theorem p1x1Oab_h0_eq_zero (k : Type) [Field k] {a b : ℤ} (h : a < 0 ∨ b < 0) :
    letI := moduleCohomologyModuleOfHom (p1x1Base k)
      (p1x1Constants k) (p1x1OabLineBundle k a b).val 0
    Module.finrank k
      (Sheaf.H (moduleAddSheaf (p1x1Base k) (p1x1OabLineBundle k a b).val) 0) = 0 := by
  let S := p1x1GlueSpec k
  let hc := p1x1GlueSpec_hcocycle k
  let c := p1x1OabCocycle k a b
  letI := moduleCohomologyModuleOfHom (p1x1Base k)
    (p1x1Constants k) (p1x1OabLineBundle k a b).val 0
  letI : Module k ((p1x1OabLineBundle k a b).val.val.obj (op ⊤)) :=
    Module.compHom _ (p1x1Constants k)
  rw [(moduleH0EquivOfHom (p1x1Base k) (p1x1Constants k) (p1x1OabLineBundle k a b).val).finrank_eq]
  have hsub : Subsingleton (c.Sections ⊤) := by
    refine ⟨fun s t => ?_⟩
    have hzero : ∀ u : c.Sections ⊤, u = 0 := fun u => by
      let chartFun (p : Fin 2 → Fin 2) : MvPolynomial (Fin 2) k :=
        (affineGlueChartAppIso S hc p).hom.hom
          (sectionRestrict (S.toGlueData hc).glued
            (le_inf le_top le_rfl : affineGlueCover S hc p ≤ ⊤ ⊓ affineGlueCover S hc p) (u.val p))
      have hmatch : ∀ p q,
          algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q)) (chartFun p) =
            (p1x1OabUnitZ k p q a b : Localization.Away (p1x1Elem k p q)) *
              p1x1Phi k p q (algebraMap (MvPolynomial (Fin 2) k)
                (Localization.Away (p1x1Elem k q p)) (chartFun q)) := by
        intro p q
        have hraw := u.property (p1x1Cover k p ⊓ p1x1Cover k q) le_top p q inf_le_left inf_le_right
        have hev := congrArg (affineGlueOverlapAppIso S hc p q).hom.hom hraw
        simp only [map_mul, c, p1x1OabCocycle, UnitCocycle.transitionOn_inf] at hev
        have hL := affineGlue_restrict_left S hc p q
          (sectionRestrict (S.toGlueData hc).glued
            (le_inf le_top le_rfl : affineGlueCover S hc p ≤ ⊤ ⊓ affineGlueCover S hc p) (u.val p))
        have hR := affineGlue_restrict_right S hc p q
          (sectionRestrict (S.toGlueData hc).glued
            (le_inf le_top le_rfl : affineGlueCover S hc q ≤ ⊤ ⊓ affineGlueCover S hc q) (u.val q))
        have hU : (affineGlueOverlapAppIso S hc p q).hom.hom
            ((affineGlueOverlapAppIso S hc p q).inv.hom (p1x1OabUnitZ k p q a b : _)) =
            (p1x1OabUnitZ k p q a b : _) := by
          change ((affineGlueOverlapAppIso S hc p q).inv ≫
            (affineGlueOverlapAppIso S hc p q).hom).hom _ = _
          rw [Iso.inv_hom_id]; rfl
        rw [sectionRestrict_comp] at hL hR
        rw [hL, hR] at hev
        simp only [affineGlueUnitCocycle, affineGluePullUnit, Units.coe_map,
          MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe] at hev
        rw [show (affineGlueOverlapAppIso S hc p q).hom.hom
              ((affineGlueOverlapAppIso (p1x1GlueSpec k) (p1x1GlueSpec_hcocycle k) p q).inv.hom
                (p1x1OabUnitZ k p q a b : _)) = (p1x1OabUnitZ k p q a b : _) from
            Iso.inv_hom_id_apply (affineGlueOverlapAppIso S hc p q) _] at hev
        exact hev
      have h0 : chartFun ![0, 0] = 0 := by
        ext d
        by_contra hd
        rcases h with ha | hb
        · have hle := p1x1_clear_denom k 0 a b ![1, 0] rfl rfl
            (chartFun ![0, 0]) (chartFun ![1, 0]) (hmatch ![0, 0] ![1, 0]) d hd
          simp at hle; omega
        · have hle := p1x1_clear_denom k 1 a b ![0, 1] rfl rfl
            (chartFun ![0, 0]) (chartFun ![0, 1]) (hmatch ![0, 0] ![0, 1]) d hd
          simp at hle; omega
      apply Subtype.ext
      funext p
      have hp0 : chartFun p = 0 := by
        have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.Away (p1x1Elem k p ![0, 0]))) := by
          haveI : IsDomain (MvPolynomial (Fin 2) k) := inferInstance
          refine IsLocalization.injective (M := Submonoid.powers (p1x1Elem k p ![0, 0])) _
            (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero ?_ ?_))) <;>
            (unfold p1x1Fac; split_ifs; exact one_ne_zero; exact MvPolynomial.X_ne_zero _)
        apply hinj
        rw [hmatch p ![0, 0], h0, map_zero, map_zero, mul_zero, map_zero]
      have hsec0 : sectionRestrict (S.toGlueData hc).glued
          (le_inf le_top le_rfl : affineGlueCover S hc p ≤ ⊤ ⊓ affineGlueCover S hc p)
          (u.val p) = 0 :=
        (affineGlueChartAppIso S hc p).commRingCatIsoToRingEquiv.injective (by
          change (affineGlueChartAppIso S hc p).hom.hom _ =
            (affineGlueChartAppIso S hc p).hom.hom 0
          simpa only [chartFun, map_zero] using hp0)
      have hres := congrArg (sectionRestrict (S.toGlueData hc).glued
        (inf_le_right : ⊤ ⊓ affineGlueCover S hc p ≤ affineGlueCover S hc p)) hsec0
      rw [sectionRestrict_comp, map_zero] at hres
      have hid : (S.toGlueData hc).glued.presheaf.map (homOfLE (le_refl (⊤ ⊓ affineGlueCover S hc p))).op = 𝟙 _ := by
        rw [show homOfLE (le_refl (⊤ ⊓ affineGlueCover S hc p)) = 𝟙 _ from rfl,
          CategoryTheory.op_id, (S.toGlueData hc).glued.presheaf.map_id]
      change ((S.toGlueData hc).glued.presheaf.map (homOfLE (le_refl _)).op).hom (u.val p) = 0 at hres
      rw [hid] at hres
      exact hres
    rw [hzero s, hzero t]
  haveI : Subsingleton ((p1x1OabLineBundle k a b).val.val.obj (op ⊤)) := hsub
  exact Module.finrank_zero_of_subsingleton

end BirkarProblem6.StringTheory.P1xP1

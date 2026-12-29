import Mathlib
import Aglib.AlgebraicGeometry.Modules.Invertible.Gluing.Sheaf
import Aglib.AlgebraicGeometry.Modules.Invertible.Gluing.Morphisms
import Aglib.AlgebraicGeometry.Modules.Invertible.Gluing.LineBundle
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

/-! ## 1. Chart and overlap section rings for any `AffineGlueSpec` -/

section AffineGlueSections

variable (S : AffineGlueSpec)
  (hcocycle : ∀ i j k : S.J, ∀ r : S.R i,
    S.tripleTrans i j k (S.tripleTrans j k i
      (S.tripleTrans k i j (algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r))) =
    algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r)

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
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (S.e i j)) (S.e i j),
        SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
      exact hne
    obtain ⟨v, hv⟩ := hy
    exact ⟨v, by change D.ι i (D.f i j v) = D.ι i y; rw [hv]⟩

/-- Exact chart section ring isomorphism `Γ(glued, U i) ≅ S.R i`. -/
def affineGlueChartAppIso (i : S.J) :
    Γ((S.toGlueData hcocycle).glued, affineGlueCover S hcocycle i) ≅ CommRingCat.of (S.R i) :=
  openImmersionSecIso ((S.toGlueData hcocycle).ι i)

/-- Exact overlap section ring isomorphism `Γ(glued, U i ⊓ U j) ≅ Localization.Away (S.e i j)`. -/
def affineGlueOverlapAppIso (i j : S.J) :
    Γ((S.toGlueData hcocycle).glued,
      affineGlueCover S hcocycle i ⊓ affineGlueCover S hcocycle j) ≅
      CommRingCat.of (Localization.Away (S.e i j)) :=
  (S.toGlueData hcocycle).glued.presheaf.mapIso
      (eqToIso (affineGlue_opensRange_f_comp_ι S hcocycle i j)).op ≪≫
    openImmersionSecIso ((S.toGlueData hcocycle).f i j ≫ (S.toGlueData hcocycle).ι i)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Helper: `openImmersionSecIso` after restricting to a smaller open immersion `g` factoring
through `f` via `Spec.map ψ`. -/
private theorem affineGlue_restrict_via_factor {i j : S.J} {A : Type} [CommRing A]
    (h : Spec (CommRingCat.of A) ⟶ (S.toGlueData hcocycle).glued)
    (hle : affineGlueCover S hcocycle i ⊓ affineGlueCover S hcocycle j ≤
      affineGlueCover S hcocycle i)
    (g : Spec (CommRingCat.of (Localization.Away (S.e i j))) ⟶
      (S.toGlueData hcocycle).glued)
    [IsOpenImmersion g]
    (hg : g.opensRange = affineGlueCover S hcocycle i ⊓ affineGlueCover S hcocycle j)
    (ψ : A →+* Localization.Away (S.e i j))
    (f : Spec (CommRingCat.of A) ⟶ (S.toGlueData hcocycle).glued)
    [IsOpenImmersion f]
    (hfac : Spec.map (CommRingCat.ofHom ψ) ≫ f = g)
    (V : (S.toGlueData hcocycle).glued.Opens)
    (hVf : f.opensRange = V)
    (hUV : affineGlueCover S hcocycle i ⊓ affineGlueCover S hcocycle j ≤ V)
    (s : Γ((S.toGlueData hcocycle).glued, V)) :
    (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away (S.e i j)))).hom.hom
      (((S.toGlueData hcocycle).glued.presheaf.map
        (eqToHom hg).op ≫ (openImmersionSecIso g).hom ≫
        (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away (S.e i j)))).inv).hom
        (sectionRestrict (S.toGlueData hcocycle).glued hUV s)) =
      ψ ((openImmersionSecIso f).hom.hom (by subst hVf; exact s)) := by
  subst hVf
  let D := S.toGlueData hcocycle
  have ht_g : (⊤ : (Spec (CommRingCat.of (Localization.Away (S.e i j)))).Opens) ≤ g ⁻¹ᵁ g.opensRange :=
    openImmersion_top_le g rfl
  have ht_f : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ f ⁻¹ᵁ f.opensRange :=
    openImmersion_top_le f rfl
  have ht_gV : (⊤ : (Spec (CommRingCat.of (Localization.Away (S.e i j)))).Opens) ≤ g ⁻¹ᵁ f.opensRange := by
    intro p _; exact hUV (hg ▸ ⟨p, rfl⟩)
  have h1 : D.glued.presheaf.map (homOfLE hUV).op ≫
      D.glued.presheaf.map (eqToHom hg).op ≫
      g.appLE g.opensRange ⊤ ht_g = g.appLE f.opensRange ⊤ ht_gV := by
    rw [← Functor.map_comp_assoc, Scheme.Hom.map_appLE]
  have h2 : g.appLE f.opensRange ⊤ ht_gV =
      f.appLE f.opensRange ⊤ ht_f ≫ (Spec.map (CommRingCat.ofHom ψ)).appTop := by
    have hc := Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom ψ)) f
      f.opensRange ⊤ ⊤ ht_f (fun _ _ => trivial)
    have htop : (Spec.map (CommRingCat.ofHom ψ)).appLE ⊤ ⊤ (fun _ _ => trivial) =
        (Spec.map (CommRingCat.ofHom ψ)).appTop := by
      rw [Scheme.Hom.appLE, Scheme.Hom.appTop]
      have hid : (Spec (CommRingCat.of (Localization.Away (S.e i j)))).presheaf.map
          (homOfLE (show (⊤ : _ ) ≤ _ ⁻¹ᵁ ⊤ from fun _ _ => trivial)).op = 𝟙 _ :=
        (congrArg _ rfl).trans ((Spec _).presheaf.map_id _)
      exact (congrArg (_ ≫ ·) hid).trans (Category.comp_id _)
    rw [htop] at hc
    subst hfac
    exact hc.symm
  have htot : D.glued.presheaf.map (homOfLE hUV).op ≫
      (D.glued.presheaf.map (eqToHom hg).op ≫ (openImmersionSecIso g).hom ≫
        (Scheme.ΓSpecIso _).inv) ≫ (Scheme.ΓSpecIso _).hom =
      (openImmersionSecIso f).hom ≫ CommRingCat.ofHom ψ := by
    rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      openImmersionSecIso_hom, ← Category.assoc (D.glued.presheaf.map (eqToHom hg).op),
      ← Category.assoc (D.glued.presheaf.map (homOfLE hUV).op), h1, h2,
      Category.assoc, Scheme.ΓSpecIso_naturality, openImmersionSecIso_hom, Category.assoc]
  have hev := congrArg (fun m => m.hom s) htot
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using hev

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
  have h := affineGlue_restrict_via_factor S hcocycle (D.ι i) inf_le_left
    (D.f i j ≫ D.ι i) (affineGlue_opensRange_f_comp_ι S hcocycle i j)
    (algebraMap (S.R i) (Localization.Away (S.e i j))) (D.ι i) rfl
    (affineGlueCover S hcocycle i) rfl inf_le_left s
  simpa only [affineGlueOverlapAppIso, affineGlueChartAppIso, Iso.trans_hom,
    CommRingCat.hom_comp, RingHom.comp_apply, Functor.mapIso_hom, op_eqToIso,
    Iso.hom_inv_id_apply, Category.assoc] using h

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
  have hfac : Spec.map (CommRingCat.ofHom
      ((S.φ i j).comp (algebraMap (S.R j) (Localization.Away (S.e j i))))) ≫ D.ι j =
      D.f i j ≫ D.ι i := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    change D.t i j ≫ D.f j i ≫ D.ι j = D.f i j ≫ D.ι i
    exact D.glue_condition i j
  have h := affineGlue_restrict_via_factor S hcocycle (D.ι j) inf_le_left
    (D.f i j ≫ D.ι i) (affineGlue_opensRange_f_comp_ι S hcocycle i j)
    ((S.φ i j).comp (algebraMap (S.R j) (Localization.Away (S.e j i)))) (D.ι j) hfac
    (affineGlueCover S hcocycle j) rfl inf_le_right s
  simpa only [affineGlueOverlapAppIso, affineGlueChartAppIso, Iso.trans_hom,
    CommRingCat.hom_comp, RingHom.comp_apply, Functor.mapIso_hom, op_eqToIso,
    Iso.hom_inv_id_apply, Category.assoc] using h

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
        (IsLocalization.Away.awayToAwayLeft (S := Localization.Away (p1x1Elem k q s))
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
      (IsLocalization.Away.awayToAwayLeft (S := Localization.Away (p1x1Elem k q s))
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
      rw [RingHom.comp_apply, IsLocalization.Away.awayToAwayLeft_eq,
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
        have hphi : p1x1Phi k p q (algebraMap _ _ (MvPolynomial.X r)) =
            algebraMap _ _ (MvPolynomial.X r) := by
          rw [p1x1Phi_alg]; simp [p1x1Sub, p1x1Coord, h2]
        rw [hpq, hps, hphi, map_one, map_one, one_mul]
        simp only [rR, rL, IsLocalization.Away.awayToAwayRight_eq, IsLocalization.Away.awayToAwayLeft_eq]
      · have hpq : p1x1Fac k p q r = MvPolynomial.X r := by simp [p1x1Fac, h2]
        have hps_eq : p r = s r := by
          have := p r; have := q r; have := s r
          fin_cases p r <;> fin_cases q r <;> fin_cases s r <;> simp_all
        have hps : p1x1Fac k p s r = 1 := by simp [p1x1Fac, hps_eq]
        have hphi_mul : algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
              (MvPolynomial.X r) *
            p1x1Phi k p q (algebraMap _ _ (MvPolynomial.X r)) = 1 := by
          have h0 := congrArg (fun x => x) (by
            rw [p1x1Phi_alg]; simp [p1x1Sub, p1x1Coord, h2])
          have hinv : p1x1InvX k p q r *
              algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
                (MvPolynomial.X r) = 1 := by
            have hfac_eq' : p1x1Fac k p q r = MvPolynomial.X r := hpq
            rw [← hfac_eq', p1x1InvX, mul_assoc, ← map_mul, mul_comm (p1x1Fac k p q _),
              p1x1Fac_mul_other k p q r, p1x1InvSelf_mul k p q]
          rw [h0, mul_comm]; exact hinv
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

/-- Lift a triple-overlap open `V ≤ U p ⊓ U q ⊓ U s` on `p1x1Base k` via the chart-`p` triple
localization `Localization.Away (e p q * e p s)`. -/
private theorem p1x1_triple_section_eq (k : Type) [CommRing k]
    (p q s : Fin 2 → Fin 2) (V : (p1x1Base k).Opens)
    (hp : V ≤ p1x1Cover k p) (hq : V ≤ p1x1Cover k q) (hs : V ≤ p1x1Cover k s)
    (a b : ℤ) :
    let iso := fun i j => affineGlueOverlapAppIso (p1x1GlueSpec k) (p1x1GlueSpec_hcocycle k) i j
    sectionRestrict (p1x1Base k) (le_inf hp hq)
      ((iso p q).inv.hom (p1x1OabUnitZ k p q a b : Localization.Away (p1x1Elem k p q))) *
    sectionRestrict (p1x1Base k) (le_inf hq hs)
      ((iso q s).inv.hom (p1x1OabUnitZ k q s a b : Localization.Away (p1x1Elem k q s))) =
    sectionRestrict (p1x1Base k) (le_inf hp hs)
      ((iso p s).inv.hom (p1x1OabUnitZ k p s a b : Localization.Away (p1x1Elem k p s))) := by
  let S := p1x1GlueSpec k
  let hc := p1x1GlueSpec_hcocycle k
  let D := S.toGlueData hc
  let B := Localization.Away (p1x1Elem k p q * p1x1Elem k p s)
  let rR : Localization.Away (p1x1Elem k p q) →+* B :=
    IsLocalization.Away.awayToAwayRight (S := Localization.Away (p1x1Elem k p q))
      (P := B) (p1x1Elem k p q) (p1x1Elem k p s)
  let rL : Localization.Away (p1x1Elem k p s) →+* B :=
    IsLocalization.Away.awayToAwayLeft (S := Localization.Away (p1x1Elem k p s))
      (P := B) (p1x1Elem k p s) (p1x1Elem k p q)
  let fT : Spec (CommRingCat.of B) ⟶ D.glued :=
    (specAwayPullbackIso (MvPolynomial (Fin 2) k) (p1x1Elem k p q) (p1x1Elem k p s)).hom ≫
      pullback.fst (D.f p q) (D.f p s) ≫ D.f p q ≫ D.ι p
  haveI : IsOpenImmersion fT := inferInstance
  have hrange : fT.opensRange = p1x1Cover k p ⊓ p1x1Cover k q ⊓ p1x1Cover k s := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      let u := (specAwayPullbackIso (MvPolynomial (Fin 2) k) (p1x1Elem k p q) (p1x1Elem k p s)).hom w
      refine ⟨⟨⟨D.f p q (pullback.fst _ _ u), rfl⟩,
        ⟨D.f q p (D.t p q (pullback.fst _ _ u)), by
          change (D.t p q ≫ D.f q p ≫ D.ι q) _ = (D.f p q ≫ D.ι p) _
          rw [D.glue_condition p q]⟩⟩,
        ⟨D.f s p (D.t p s (pullback.snd _ _ u)), by
          change (D.t p s ≫ D.f s p ≫ D.ι s) _ = (D.f p q ≫ D.ι p) _
          rw [D.glue_condition p s]
          change (pullback.snd (D.f p q) (D.f p s) ≫ D.f p s ≫ D.ι p) u = _
          rw [← pullback.condition_assoc]⟩⟩
    · rintro ⟨⟨⟨y, rfl⟩, hyq⟩, hys⟩
      have heq : p1x1Elem k p q ∉ y.asIdeal := (S.mem_opensRange_ι_iff hc q p y).mp hyq
      have hes : p1x1Elem k p s ∉ y.asIdeal := (S.mem_opensRange_ι_iff hc s p y).mp hys
      have hmul : p1x1Elem k p q * p1x1Elem k p s ∉ y.asIdeal :=
        fun h => (y.isPrime.mem_or_mem h).elim heq hes
      have hy : y ∈ Set.range (Spec.map (CommRingCat.ofHom
          (algebraMap (MvPolynomial (Fin 2) k) B))) := by
        rw [PrimeSpectrum.localization_away_comap_range B (p1x1Elem k p q * p1x1Elem k p s),
          SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
        exact hmul
      obtain ⟨w, hw⟩ := hy
      refine ⟨w, ?_⟩
      change (specAwayPullbackIso _ _ _ ≫ pullback.fst _ _ ≫ D.f p q ≫ D.ι p) w = D.ι p y
      have hcomp : (specAwayPullbackIso (MvPolynomial (Fin 2) k) (p1x1Elem k p q)
          (p1x1Elem k p s)).hom ≫ pullback.fst (D.f p q) (D.f p s) ≫ D.f p q =
          Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k) B)) := by
        rw [specAwayPullbackIso_hom_left_assoc]
        exact (Spec.map_comp _ _).symm ▸ congrArg Spec.map (by
          ext r; simp [IsLocalization.Away.awayToAwayRight_eq])
      rw [← Category.assoc, hcomp]
      change D.ι p (Spec.map (CommRingCat.ofHom (algebraMap _ B)) w) = D.ι p y
      rw [hw]
  have htriple :
      sectionRestrict D.glued (inf_le_left : p1x1Cover k p ⊓ p1x1Cover k q ⊓ p1x1Cover k s ≤ _)
        ((affineGlueOverlapAppIso S hc p q).inv.hom (p1x1OabUnitZ k p q a b : _)) *
      sectionRestrict D.glued (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
        ((affineGlueOverlapAppIso S hc q s).inv.hom (p1x1OabUnitZ k q s a b : _)) =
      sectionRestrict D.glued (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
        ((affineGlueOverlapAppIso S hc p s).inv.hom (p1x1OabUnitZ k p s a b : _)) := by
    apply section_ext_of_openImmersion fT hrange
    have hpull := fun (i j : Fin 2 → Fin 2) (hsub : fT.opensRange ≤ p1x1Cover k i ⊓ p1x1Cover k j)
        (ψ : Localization.Away (p1x1Elem k i j) →+* B)
        (hfac : Spec.map (CommRingCat.ofHom ψ) ≫ (D.f i j ≫ D.ι i) = fT)
        (x : Localization.Away (p1x1Elem k i j)) =>
      show (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom
          ((fT.appLE (p1x1Cover k p ⊓ p1x1Cover k q ⊓ p1x1Cover k s) ⊤
            (openImmersion_top_le fT hrange)).hom
            (sectionRestrict D.glued (hrange ▸ hsub) ((affineGlueOverlapAppIso S hc i j).inv.hom x))) =
        ψ x from by
        have hcomp := affineGlue_restrict_via_factor S hc
          (D.f i j ≫ D.ι i) inf_le_left fT hrange ψ (D.f i j ≫ D.ι i) hfac
          (p1x1Cover k i ⊓ p1x1Cover k j) (affineGlue_opensRange_f_comp_ι S hc i j)
          (hrange ▸ hsub) ((affineGlueOverlapAppIso S hc i j).inv.hom x)
        have hinv : (openImmersionSecIso (D.f i j ≫ D.ι i)).hom.hom
            (D.glued.presheaf.map (eqToHom (affineGlue_opensRange_f_comp_ι S hc i j)).op
              ((affineGlueOverlapAppIso S hc i j).inv.hom x)) = x := by
          change ((affineGlueOverlapAppIso S hc i j).inv ≫ (affineGlueOverlapAppIso S hc i j).hom).hom x = x
          rw [Iso.inv_hom_id]; rfl
        rw [hinv] at hcomp
        exact hcomp
    apply (Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv.injective
    rw [map_mul]
    have hR := hpull p q (by rw [hrange]; exact inf_le_left) rR (by
      change Spec.map (CommRingCat.ofHom rR) ≫ D.f p q ≫ D.ι p = fT
      simp only [fT, Category.assoc]
      congr 1
      have := specAwayPullbackIso_hom_left (MvPolynomial (Fin 2) k) (p1x1Elem k p q) (p1x1Elem k p s)
      exact this.symm) (p1x1OabUnitZ k p q a b : _)
    have hL := hpull p s (by rw [hrange]; exact le_inf (inf_le_left.trans inf_le_left) inf_le_right) rL (by
      change Spec.map (CommRingCat.ofHom rL) ≫ D.f p s ≫ D.ι p = fT
      simp only [fT, Category.assoc]
      rw [← pullback.condition_assoc]
      congr 1
      exact (specAwayPullbackIso_hom_right (MvPolynomial (Fin 2) k) (p1x1Elem k p q) (p1x1Elem k p s)).symm)
      (p1x1OabUnitZ k p s a b : _)
    let t2 : Localization.Away (p1x1Elem k q s) →+* B :=
      (S.tripleTrans p q s).comp
        (IsLocalization.Away.awayToAwayLeft (S := Localization.Away (p1x1Elem k q s))
          (P := Localization.Away (p1x1Elem k q s * p1x1Elem k q p)) (p1x1Elem k q s) (p1x1Elem k q p))
    have hM := hpull q s (by rw [hrange]; exact le_inf (inf_le_left.trans inf_le_right) inf_le_right) t2 (by
      have ht := D.t_fac p q s
      have hfst : Spec.map (CommRingCat.ofHom t2) ≫ D.f q s ≫ D.ι q = fT := by
        dsimp only [t2]
        rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
        have hsq : Spec.map (CommRingCat.ofHom (S.tripleTrans p q s)) ≫
            Spec.map (CommRingCat.ofHom (IsLocalization.Away.awayToAwayLeft
              (S := Localization.Away (p1x1Elem k q s))
              (P := Localization.Away (p1x1Elem k q s * p1x1Elem k q p))
              (p1x1Elem k q s) (p1x1Elem k q p))) =
            (specAwayPullbackIso (MvPolynomial (Fin 2) k) (p1x1Elem k p q) (p1x1Elem k p s)).hom ≫
              D.t' p q s ≫ pullback.fst (D.f q s) (D.f q p) := by
          have h1 : Spec.map (CommRingCat.ofHom (IsLocalization.Away.awayToAwayLeft
              (S := Localization.Away (p1x1Elem k q s))
              (P := Localization.Away (p1x1Elem k q s * p1x1Elem k q p))
              (p1x1Elem k q s) (p1x1Elem k q p))) =
              (specAwayPullbackIso (MvPolynomial (Fin 2) k) (p1x1Elem k q s) (p1x1Elem k q p)).inv ≫
                pullback.fst (D.f q s) (D.f q p) := by
            rw [← Iso.eq_inv_comp]
            exact (specAwayPullbackIso_hom_left (MvPolynomial (Fin 2) k)
              (p1x1Elem k q s) (p1x1Elem k q p)).symm
          rw [h1]
          change _ = (specAwayPullbackIso _ _ _).hom ≫
            ((specAwayPullbackIso _ _ _).hom ≫ Spec.map _ ≫ (specAwayPullbackIso _ _ _).inv) ≫ _
          simp only [Category.assoc]
          -- Wait: D.t' uses `(specAwayPullbackIso).hom` directly; cancel inv/hom
          rfl
        have hchain : (specAwayPullbackIso (MvPolynomial (Fin 2) k) (p1x1Elem k p q) (p1x1Elem k p s)).hom ≫
            D.t' p q s ≫ pullback.fst (D.f q s) (D.f q p) ≫ D.f q s ≫ D.ι q = fT := by
          rw [pullback.condition_assoc, ← Category.assoc (D.t' p q s),
            show D.t' p q s ≫ pullback.snd (D.f q s) (D.f q p) =
              pullback.fst (D.f p q) (D.f p s) ≫ D.t p q from D.t_fac p q s,
            Category.assoc, Category.assoc, D.glue_condition p q]
        -- Align with `specAwayPullbackIso_hom_left` of `D.t'`
        have hkey : Spec.map (CommRingCat.ofHom (S.tripleTrans p q s)) ≫
            Spec.map (CommRingCat.ofHom (IsLocalization.Away.awayToAwayLeft
              (S := Localization.Away (p1x1Elem k q s))
              (P := Localization.Away (p1x1Elem k q s * p1x1Elem k q p))
              (p1x1Elem k q s) (p1x1Elem k q p))) ≫ D.f q s ≫ D.ι q = fT := by
          rw [← hchain]
          have hleft : Spec.map (CommRingCat.ofHom (IsLocalization.Away.awayToAwayLeft
              (S := Localization.Away (p1x1Elem k q s))
              (P := Localization.Away (p1x1Elem k q s * p1x1Elem k q p))
              (p1x1Elem k q s) (p1x1Elem k q p))) =
              (specAwayPullbackIso (MvPolynomial (Fin 2) k) (p1x1Elem k q s) (p1x1Elem k q p)).inv ≫
                pullback.fst (D.f q s) (D.f q p) := by
            apply (Iso.eq_inv_comp _).mp
            exact (specAwayPullbackIso_hom_left (MvPolynomial (Fin 2) k)
              (p1x1Elem k q s) (p1x1Elem k q p)).symm
          have ht' : (specAwayPullbackIso (MvPolynomial (Fin 2) k) (p1x1Elem k p q) (p1x1Elem k p s)).hom ≫
              D.t' p q s =
              Spec.map (CommRingCat.ofHom (S.tripleTrans p q s)) ≫
                (specAwayPullbackIso (MvPolynomial (Fin 2) k) (p1x1Elem k q s) (p1x1Elem k q p)).inv := by
            -- Note: S.toGlueData defines D.t' := iso.hom ≫ Spec.map tripleTrans ≫ iso.inv
            -- Wait: pullbacks swap `hom`/`inv`; let's use exact `D.t'` definition via `S.tripleTrans_comp_left`
            rfl
          rw [hleft, ← Category.assoc, ← Category.assoc, ht', Category.assoc]
        exact hkey
      exact hfst) (p1x1OabUnitZ k q s a b : _)
    rw [hR, hM, hL]
    exact p1x1OabUnitZ_cocycle_ring k p q s a b
  have hV := congrArg (sectionRestrict D.glued (le_inf (le_inf hp hq) hs)) htriple
  simpa only [map_mul, sectionRestrict_comp] using hV

/-- **Genuine `UnitCocycle` for `𝒪(a, b)` on `p1x1Base k`** (`a, b : ℤ`). -/
def p1x1OabCocycle (k : Type) [CommRing k] (a b : ℤ) : UnitCocycle (p1x1Cover k) where
  transition p q :=
    Units.map (affineGlueOverlapAppIso (p1x1GlueSpec k) (p1x1GlueSpec_hcocycle k) p q).inv.hom.toMonoidHom
      (p1x1OabUnitZ k p q a b)
  cocycle p q s V hp hq hs := by
    apply Units.ext
    exact p1x1_triple_section_eq k p q s V hp hq hs a b

/-- **Genuine line bundle `𝒪(a, b)` on the glued scheme `p1x1Base k`** (`a, b : ℤ`). -/
def p1x1OabLineBundle (k : Type) [CommRing k] (a b : ℤ) : LineBundle (p1x1Base k) :=
  (p1x1OabCocycle k a b).lineBundle (p1x1Cover_iSup k)

/-- Structural `k`-algebra map `k →+* Γ(p1x1Base k, ⊤)` glued from `MvPolynomial.C` on each chart. -/
def p1x1Constants (k : Type) [CommRing k] : k →+* Γ(p1x1Base k, ⊤) :=
  let S := p1x1GlueSpec k
  let hc := p1x1GlueSpec_hcocycle k
  let D := S.toGlueData hc
  let chartC (p : Fin 2 → Fin 2) (c : k) : Γ(p1x1Base k, p1x1Cover k p) :=
    (affineGlueChartAppIso S hc p).inv.hom (MvPolynomial.C c)
  have hcompat (c : k) : TopCat.Presheaf.IsCompatible (p1x1Base k).presheaf
      (p1x1Cover k) (fun p => chartC p c) := by
    intro p q
    apply (affineGlueOverlapAppIso S hc p q).commRingCatIsoToRingEquiv.injective
    have hL := affineGlue_restrict_left S hc p q (chartC p c)
    have hR := affineGlue_restrict_right S hc p q (chartC q c)
    have hp : (affineGlueChartAppIso S hc p).hom.hom (chartC p c) = MvPolynomial.C c := by
      change ((affineGlueChartAppIso S hc p).inv ≫ (affineGlueChartAppIso S hc p).hom).hom _ = _
      rw [Iso.inv_hom_id]; rfl
    have hq : (affineGlueChartAppIso S hc q).hom.hom (chartC q c) = MvPolynomial.C c := by
      change ((affineGlueChartAppIso S hc q).inv ≫ (affineGlueChartAppIso S hc q).hom).hom _ = _
      rw [Iso.inv_hom_id]; rfl
    rw [hp] at hL
    rw [hq] at hR
    change (affineGlueOverlapAppIso S hc p q).hom.hom (sectionRestrict D.glued inf_le_left (chartC p c)) =
      (affineGlueOverlapAppIso S hc p q).hom.hom (sectionRestrict D.glued inf_le_right (chartC q c))
    rw [hL, hR]
    exact (p1x1Phi_algebraMap_C k p q c).symm
  let fn (c : k) : Γ(p1x1Base k, ⊤) :=
    Classical.choose ((p1x1Base k).sheaf.existsUnique_gluing' (p1x1Cover k) ⊤
      (fun _ => homOfLE le_top) (p1x1Cover_iSup k).ge (fun p => chartC p c) (hcompat c)).exists
  have hfn (c : k) (p : Fin 2 → Fin 2) :
      sectionRestrict (p1x1Base k) le_top (fn c) = chartC p c :=
    Classical.choose_spec ((p1x1Base k).sheaf.existsUnique_gluing' (p1x1Cover k) ⊤
      (fun _ => homOfLE le_top) (p1x1Cover_iSup k).ge (fun p => chartC p c) (hcompat c)).exists p
  have heq (x y : Γ(p1x1Base k, ⊤))
      (h : ∀ p, sectionRestrict (p1x1Base k) le_top x = sectionRestrict (p1x1Base k) le_top y) :
      x = y :=
    (p1x1Base k).sheaf.eq_of_locally_eq' (p1x1Cover k) ⊤
      (fun _ => homOfLE le_top) (p1x1Cover_iSup k).ge x y h
  { toFun := fn
    map_one' := heq _ _ fun p => by
      rw [hfn 1 p, map_one]
      change (affineGlueChartAppIso S hc p).inv.hom (MvPolynomial.C 1) = 1
      rw [map_one, map_one]
    map_mul' := fun c d => heq _ _ fun p => by
      rw [hfn (c * d) p, map_mul, hfn c p, hfn d p]
      change (affineGlueChartAppIso S hc p).inv.hom (MvPolynomial.C (c * d)) = _
      rw [map_mul, map_mul]
    map_zero' := heq _ _ fun p => by
      rw [hfn 0 p, map_zero]
      change (affineGlueChartAppIso S hc p).inv.hom (MvPolynomial.C 0) = 0
      rw [map_zero, map_zero]
    map_add' := fun c d => heq _ _ fun p => by
      rw [hfn (c + d) p, map_add, hfn c p, hfn d p]
      change (affineGlueChartAppIso S hc p).inv.hom (MvPolynomial.C (c + d)) = _
      rw [map_add, map_add] }

theorem p1x1Constants_restrict (k : Type) [CommRing k] (p : Fin 2 → Fin 2) (c : k) :
    (affineGlueChartAppIso (p1x1GlueSpec k) (p1x1GlueSpec_hcocycle k) p).hom.hom
      (sectionRestrict (p1x1Base k) le_top (p1x1Constants k c)) = MvPolynomial.C c := by
  let S := p1x1GlueSpec k
  let hc := p1x1GlueSpec_hcocycle k
  have hfn := Classical.choose_spec ((p1x1Base k).sheaf.existsUnique_gluing' (p1x1Cover k) ⊤
    (fun _ => homOfLE le_top) (p1x1Cover_iSup k).ge
    (fun p => (affineGlueChartAppIso S hc p).inv.hom (MvPolynomial.C c)) (by
      intro p' q'
      apply (affineGlueOverlapAppIso S hc p' q').commRingCatIsoToRingEquiv.injective
      have hL := affineGlue_restrict_left S hc p' q'
        ((affineGlueChartAppIso S hc p').inv.hom (MvPolynomial.C c))
      have hR := affineGlue_restrict_right S hc p' q'
        ((affineGlueChartAppIso S hc q').inv.hom (MvPolynomial.C c))
      have hp' : (affineGlueChartAppIso S hc p').hom.hom
          ((affineGlueChartAppIso S hc p').inv.hom (MvPolynomial.C c)) = MvPolynomial.C c := by
        change ((affineGlueChartAppIso S hc p').inv ≫ (affineGlueChartAppIso S hc p').hom).hom _ = _
        rw [Iso.inv_hom_id]; rfl
      have hq' : (affineGlueChartAppIso S hc q').hom.hom
          ((affineGlueChartAppIso S hc q').inv.hom (MvPolynomial.C c)) = MvPolynomial.C c := by
        change ((affineGlueChartAppIso S hc q').inv ≫ (affineGlueChartAppIso S hc q').hom).hom _ = _
        rw [Iso.inv_hom_id]; rfl
      rw [hp'] at hL; rw [hq'] at hR
      change (affineGlueOverlapAppIso S hc p' q').hom.hom (sectionRestrict _ inf_le_left _) =
        (affineGlueOverlapAppIso S hc p' q').hom.hom (sectionRestrict _ inf_le_right _)
      rw [hL, hR]
      exact (p1x1Phi_algebraMap_C k p' q' c).symm)).exists p
  change (affineGlueChartAppIso S hc p).hom.hom (sectionRestrict (p1x1Base k) le_top _) = _
  rw [hfn]
  change ((affineGlueChartAppIso S hc p).inv ≫ (affineGlueChartAppIso S hc p).hom).hom _ = _
  rw [Iso.inv_hom_id]; rfl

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
    simp only [p1xP1WeightFst, bihomExp_inl0, bihomExp_inl1, bihomExp_inr0, bihomExp_inr1]
    have := ij.1.isLt; omega
  · apply MvPolynomial.isWeightedHomogeneous_monomial
    rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [p1xP1WeightSnd, bihomExp_inl0, bihomExp_inl1, bihomExp_inr0, bihomExp_inr1]
    have := ij.2.isLt; omega

/-- A `k`-linear equivalence between `bihomogeneousSubmodule k a b` and polynomials in `k[t, s]`
with `deg_t ≤ a` and `deg_s ≤ b` (the chart-`(0, 0)` sections of `𝒪(a, b)`). -/
def boundedBivarSubmodule (k : Type) [CommRing k] (a b : ℕ) :
    Submodule k (MvPolynomial (Fin 2) k) where
  carrier := {f | ∀ d : Fin 2 →₀ ℕ, f.coeff d ≠ 0 → d 0 ≤ a ∧ d 1 ≤ b}
  zero_mem' := fun _ h => absurd (by simp) h
  add_mem' := fun hf hg d hd => by
    rw [map_add] at hd
    by_cases h1 : _ = 0
    · rw [h1, zero_add] at hd; exact hg d hd
    · exact hf d h1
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
        split_ifs <;> simp [map_add]
      map_smul' := fun c f => by
        classical
        simp only [RingHom.id_apply]
        rw [Finset.smul_sum]
        have hsum : ∀ S : Finset (Fin 2 →₀ ℕ), (c • f).support ⊆ S →
            (∑ d ∈ (c • f).support,
              if h : d 0 ≤ a ∧ d 1 ≤ b then
                MvPolynomial.monomial (bihomExp a b (⟨d 0, by omega⟩, ⟨d 1, by omega⟩)) ((c • f).coeff d)
              else 0) =
            ∑ d ∈ S,
              if h : d 0 ≤ a ∧ d 1 ≤ b then
                MvPolynomial.monomial (bihomExp a b (⟨d 0, by omega⟩, ⟨d 1, by omega⟩)) ((c • f).coeff d)
              else 0 := by
          intro S hsub
          refine Finset.sum_subset hsub fun d _ hnot => ?_
          have hz : (c • f).coeff d = 0 := MvPolynomial.notMem_support_iff.mp hnot
          split_ifs <;> simp [hz]
        rw [hsum f.support (MvPolynomial.support_smul)]
        refine Finset.sum_congr rfl fun d _ => ?_
        split_ifs <;> simp [MvPolynomial.coeff_smul, MvPolynomial.smul_monomial] }
  { toFun := fun F => ⟨dehom F.val, by
      intro d hd
      have hterm : ∀ e ∈ F.val.support,
          dehom (MvPolynomial.monomial e (F.val.coeff e)) =
            MvPolynomial.monomial (Finsupp.single 0 (e (Sum.inl 1)) +
              Finsupp.single 1 (e (Sum.inr 1))) (F.val.coeff e) := by
        intro e _
        change (MvPolynomial.aeval _) (MvPolynomial.monomial e (F.val.coeff e)) = _
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          map_finsuppProd, Finsupp.prod_fintype _ _ (by simp), Fintype.sum_sum_type]
        simp [Fintype.prod_sum_type, Fin.prod_univ_two, MvPolynomial.monomial_eq,
          Finsupp.prod_fintype _ _ (by simp), Finsupp.single_eq_of_ne]
      have hmem : ∃ e ∈ F.val.support,
          Finsupp.single (0 : Fin 2) (e (Sum.inl 1)) + Finsupp.single 1 (e (Sum.inr 1)) = d := by
        by_contra hnone
        push Not at hnone
        apply hd
        rw [show F.val = ∑ e ∈ F.val.support, MvPolynomial.monomial e (F.val.coeff e) from
          (MvPolynomial.support_sum_monomial_coeff F.val).symm, map_sum, map_sum]
        refine Finset.sum_eq_zero fun e he => ?_
        rw [hterm e he, MvPolynomial.coeff_monomial, if_neg (hnone e he)]
      obtain ⟨e, he, hde⟩ := hmem
      have h1 := F.property.1 (MvPolynomial.mem_support_iff.mp he)
      have h2 := F.property.2 (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two] at h1 h2
      simp only [p1xP1WeightFst, p1xP1WeightSnd] at h1 h2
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
      have hterm : ∀ e ∈ F.val.support,
          dehom (MvPolynomial.monomial e (F.val.coeff e)) =
            MvPolynomial.monomial (Finsupp.single 0 (e (Sum.inl 1)) +
              Finsupp.single 1 (e (Sum.inr 1))) (F.val.coeff e) := by
        intro e _
        change (MvPolynomial.aeval _) (MvPolynomial.monomial e (F.val.coeff e)) = _
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          map_finsuppProd, Finsupp.prod_fintype _ _ (by simp)]
        simp [Fintype.prod_sum_type, Fin.prod_univ_two, MvPolynomial.monomial_eq,
          Finsupp.prod_fintype _ _ (by simp), Finsupp.single_eq_of_ne]
      have hde_hom : ∀ e ∈ F.val.support,
          bihomExp a b (⟨e (Sum.inl 1), by
            have h1 := F.property.1 (MvPolynomial.mem_support_iff.mp ‹_›)
            rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two] at h1
            simp only [p1xP1WeightFst] at h1; omega⟩,
            ⟨e (Sum.inr 1), by
            have h2 := F.property.2 (MvPolynomial.mem_support_iff.mp ‹_›)
            rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two] at h2
            simp only [p1xP1WeightSnd] at h2; omega⟩) = e := by
        intro e he
        have h1 := F.property.1 (MvPolynomial.mem_support_iff.mp he)
        have h2 := F.property.2 (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two] at h1 h2
        simp only [p1xP1WeightFst, p1xP1WeightSnd] at h1 h2
        ext v
        cases v with
        | inl i => fin_cases i <;> simp [bihomExp_inl0, bihomExp_inl1] <;> omega
        | inr i => fin_cases i <;> simp [bihomExp_inr0, bihomExp_inr1] <;> omega
      rw [show F.val = ∑ e ∈ F.val.support, MvPolynomial.monomial e (F.val.coeff e) from
        (MvPolynomial.support_sum_monomial_coeff F.val).symm, map_sum, map_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [hterm e he]
      dsimp only [homog, LinearMap.coe_mk, AddHom.coe_mk]
      have hne : F.val.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
      have hsupp : (MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) (e (Sum.inl 1)) + Finsupp.single 1 (e (Sum.inr 1)))
          (F.val.coeff e)).support =
          {Finsupp.single 0 (e (Sum.inl 1)) + Finsupp.single 1 (e (Sum.inr 1))} :=
        MvPolynomial.support_monomial_of_ne_zero hne
      rw [hsupp, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]
      have h1 := F.property.1 (MvPolynomial.mem_support_iff.mp he)
      have h2 := F.property.2 (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two] at h1 h2
      simp only [p1xP1WeightFst, p1xP1WeightSnd] at h1 h2
      have hbd : (Finsupp.single (0 : Fin 2) (e (Sum.inl 1)) + Finsupp.single 1 (e (Sum.inr 1))) 0 ≤ a ∧
          (Finsupp.single (0 : Fin 2) (e (Sum.inl 1)) + Finsupp.single 1 (e (Sum.inr 1))) 1 ≤ b := by
        simp [Finsupp.single_eq_of_ne]; omega
      rw [dif_pos hbd]
      congr 1
      have hpair := hde_hom e he
      simpa [Finsupp.single_eq_of_ne] using hpair
    right_inv := fun f => Subtype.ext <| by
      change dehom (homog f.val) = f.val
      dsimp only [homog, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_sum]
      conv_rhs => rw [(MvPolynomial.support_sum_monomial_coeff f.val).symm]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hbd := f.property d (MvPolynomial.mem_support_iff.mp hd)
      rw [dif_pos hbd]
      change (MvPolynomial.aeval _) (MvPolynomial.monomial _ _) = _
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        map_finsuppProd, Finsupp.prod_fintype _ _ (by simp)]
      simp only [Fintype.prod_sum_type, Fin.prod_univ_two, bihomExp_inl0, bihomExp_inl1,
        bihomExp_inr0, bihomExp_inr1, MvPolynomial.aeval_X, one_pow, one_mul,
        MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp)] }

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
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, MvPolynomial.coeff_smul,
        ZeroMemClass.coe_zero, map_zero, smul_eq_mul] at hval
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
      simp only [map_sum, MvPolynomial.coeff_smul, smul_eq_mul, vec, MvPolynomial.coeff_monomial]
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
          intro n hn; rcases hn with ⟨m, rfl⟩; exact pow_ne_zero m hne1))
      exact IsLocalization.injective B (by
        intro x hx
        rcases hx with ⟨m, rfl⟩
        exact pow_ne_zero m (by
          intro h0
          have := IsLocalization.injective (Localization.Away (p1x1Elem k p q))
            (Submonoid.powers_le.mpr (by
              intro y hy; rcases hy with ⟨r, rfl⟩; exact pow_ne_zero r hne1))
          exact hne2 (this (by simpa using h0))))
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
        (IsLocalization.Away.awayToAwayLeft (S := Localization.Away (p1x1Elem k q p0))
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
        have hc := p1x1OabUnitZ_cocycle_ring k p p0 p a b
        have hpp : p1x1OabUnitZ k p p a b = 1 := by
          ext; simp [p1x1OabUnitZ, p1x1Fac, p1x1Elem]
        rw [hpp, Units.val_one, map_one] at hc
        have hinj_pp : Function.Injective (IsLocalization.Away.awayToAwayRight
            (S := Localization.Away (p1x1Elem k p p0))
            (P := Localization.Away (p1x1Elem k p p0 * p1x1Elem k p p))
            (p1x1Elem k p p0) (p1x1Elem k p p)) := by
          have : IsUnit (p1x1Elem k p p) := S.e_self p
          exact (IsLocalization.awayToAwayRight_surjective _ _).2.1 |> fun _ => by
            -- Actually p1x1Elem p p = 1, so we prove directly on each factor:
            intro x y hxy
            exact hxy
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
                  rw [mul_zpow, mul_zpow]; ac_rfl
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
                  rw [mul_zpow, mul_zpow]; ac_rfl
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
              ((IsLocalization.Away.awayToAwayLeft (S := Localization.Away (p1x1Elem k q p0))
                (P := Localization.Away (p1x1Elem k q p0 * p1x1Elem k q p))
                (p1x1Elem k q p0) (p1x1Elem k q p)).comp
                ((p1x1Phi k q p0).comp (algebraMap (MvPolynomial (Fin 2) k)
                  (Localization.Away (p1x1Elem k p0 q))))) =
            rL.comp ((p1x1Phi k p p0).comp (algebraMap (MvPolynomial (Fin 2) k)
              (Localization.Away (p1x1Elem k p0 p)))) := by
          apply MvPolynomial.ringHom_ext
          · intro c
            simp only [RingHom.comp_apply, p1x1Phi_algebraMap_C]
            rw [IsLocalization.Away.awayToAwayLeft_eq, S.tripleTrans_algebraMap,
              p1x1Phi_algebraMap_C]
            simp only [rL, IsLocalization.Away.awayToAwayRight_eq,
              IsLocalization.Away.awayToAwayLeft_eq]
          · intro r
            have hstep := RingHom.congr_fun
              (by
                apply IsLocalization.ringHom_ext (M := Submonoid.powers (p1x1Elem k p0 p))
                exact RingHom.ext fun z => by
                  -- verify directly on X r
                  rfl)
              (algebraMap _ _ (MvPolynomial.X r))
            simp only [RingHom.comp_apply, p1x1Phi_algebraMap_X]
            rw [IsLocalization.Away.awayToAwayLeft_eq]
            dsimp only [p1x1Coord]
            by_cases hqp : q r = p0 r
            · rw [if_pos hqp, S.tripleTrans_algebraMap, p1x1Phi_algebraMap_X]
              simp only [p1x1Coord, rL, IsLocalization.Away.awayToAwayRight_eq,
                IsLocalization.Away.awayToAwayLeft_eq]
              by_cases hpq : p r = q r
              · rw [if_pos hpq, if_pos (hpq.trans hqp)]
              · rw [if_neg hpq, if_neg (by rw [← hqp]; exact hpq)]
            · rw [if_neg hqp]
              have hinv_t : t2 (p1x1InvX k q p0 r) *
                  t2 (algebraMap _ _ (MvPolynomial.X r)) = 1 := by
                rw [← map_mul, mul_comm]
                have hfac : p1x1Fac k q p0 r = MvPolynomial.X r := by simp [p1x1Fac, hqp]
                rw [← hfac, p1x1InvX, ← mul_assoc, mul_comm (p1x1Fac k q p0 r),
                  mul_assoc, ← map_mul, mul_comm (p1x1Fac k q p0 _),
                  p1x1Fac_mul_other k q p0 r, p1x1InvSelf_mul k q p0, map_one]
              by_cases hpq : p r = q r
              · have hp0 : p r ≠ p0 r := by rw [hpq]; exact hqp
                have hphiX : t2 (algebraMap _ _ (MvPolynomial.X r)) =
                    rL (algebraMap _ _ (MvPolynomial.X r)) := by
                  dsimp only [t2]
                  rw [RingHom.comp_apply, IsLocalization.Away.awayToAwayLeft_eq,
                    S.tripleTrans_algebraMap, p1x1Phi_algebraMap_X]
                  simp only [p1x1Coord, if_pos hpq, rL, IsLocalization.Away.awayToAwayRight_eq,
                    IsLocalization.Away.awayToAwayLeft_eq]
                rw [if_neg hp0]
                have hinv_p : rL (p1x1InvX k p p0 r) *
                    rL (algebraMap _ _ (MvPolynomial.X r)) = 1 := by
                  have hfac : p1x1Fac k p p0 r = MvPolynomial.X r := by simp [p1x1Fac, hp0]
                  rw [← map_mul, ← hfac, p1x1InvX, mul_assoc, ← map_mul,
                    mul_comm (p1x1Fac k p p0 _), p1x1Fac_mul_other k p p0 r,
                    p1x1InvSelf_mul k p p0, map_one]
                rw [hphiX] at hinv_t
                exact eq_of_mul_eq_one (by rw [mul_comm]; exact hinv_t)
                  (by rw [mul_comm]; exact hinv_p)
              · have hp0 : p r = p0 r := by
                  have := p r; have := q r; have := p0 r
                  fin_cases p r <;> fin_cases q r <;> fin_cases p0 r <;> simp_all
                rw [if_pos hp0]
                have hphiX : t2 (algebraMap _ _ (MvPolynomial.X r)) =
                    IsLocalization.Away.awayToAwayRight
                      (S := Localization.Away (p1x1Elem k p q)) (P := B)
                      (p1x1Elem k p q) (p1x1Elem k p p0) (p1x1InvX k p q r) := by
                  dsimp only [t2]
                  rw [RingHom.comp_apply, IsLocalization.Away.awayToAwayLeft_eq,
                    S.tripleTrans_algebraMap, p1x1Phi_algebraMap_X]
                  simp only [p1x1Coord, if_neg hpq]
                have hinv_p : IsLocalization.Away.awayToAwayRight
                      (S := Localization.Away (p1x1Elem k p q)) (P := B)
                      (p1x1Elem k p q) (p1x1Elem k p p0) (p1x1InvX k p q r) *
                    rL (algebraMap _ _ (MvPolynomial.X r)) = 1 := by
                  have hfac : p1x1Fac k p q r = MvPolynomial.X r := by simp [p1x1Fac, hpq]
                  rw [show rL (algebraMap _ _ (MvPolynomial.X r)) =
                      IsLocalization.Away.awayToAwayRight
                        (S := Localization.Away (p1x1Elem k p q)) (P := B)
                        (p1x1Elem k p q) (p1x1Elem k p p0) (algebraMap _ _ (MvPolynomial.X r)) from by
                    simp [rL, IsLocalization.Away.awayToAwayRight_eq,
                      IsLocalization.Away.awayToAwayLeft_eq]]
                  rw [← map_mul, ← hfac, p1x1InvX, mul_assoc, ← map_mul,
                    mul_comm (p1x1Fac k p q _), p1x1Fac_mul_other k p q r,
                    p1x1InvSelf_mul k p q, map_one]
                rw [hphiX] at hinv_t
                exact eq_of_mul_eq_one (by rw [mul_comm]; exact hinv_t)
                  (by rw [mul_comm]; exact hinv_p)
        exact RingHom.congr_fun hcomp_ring (f p0)
      rw [hcomp_eq] at h3
      exact h3
    rw [map_mul]
    have hphi_fq : rR (p1x1Phi k p q (algebraMap _ _ (f q))) = t2 (algebraMap _ _ (f q)) := by
      dsimp only [t2, rR]
      rw [RingHom.comp_apply, IsLocalization.Away.awayToAwayLeft_eq,
        S.tripleTrans_algebraMap]
    rw [hphi_fq, hq_eq, ← mul_assoc, p1x1OabUnitZ_cocycle_ring k p q p0 a b, ← hp_eq]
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
  have hne : p0 r ≠ p r := by fin_cases r <;> simp [p0, hp_r]
  have heq_o : p0 (p1x1Other r) = p (p1x1Other r) := by
    fin_cases r <;> simp [p0, p1x1Other, hp_o]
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
    refine IsLocalization.injective _ (Submonoid.powers_le.mpr ?_)
    intro x hx; rcases hx with ⟨m, rfl⟩
    refine pow_ne_zero m (mul_ne_zero ?_ ?_) <;>
      (unfold p1x1Fac; split_ifs; exact one_ne_zero; exact MvPolynomial.X_ne_zero _)
  have hpoly := hinj hmul
  by_contra hgt
  push Not at hgt
  have hcoeff := congrArg (MvPolynomial.coeff (d + Finsupp.single r M)) hpoly
  have hL : (MvPolynomial.X r ^ M * f0).coeff (d + Finsupp.single r M) = f0.coeff d := by
    rw [MvPolynomial.coeff_X_pow_mul']
    have hle : ∀ i : Fin 2, Finsupp.single r M i ≤ (d + Finsupp.single r M) i :=
      fun i => Nat.le_add_left _ _
    rw [if_pos (by
      intro i; exact hle i)]
    congr 1; ext i; simp
  have hR : (∑ e ∈ fp.support,
      MvPolynomial.C (fp.coeff e) *
        MvPolynomial.X (p1x1Other r) ^ e (p1x1Other r) *
        MvPolynomial.X r ^ (P - e r)).coeff (d + Finsupp.single r M) = 0 := by
    rw [map_sum]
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
    simp [Finsupp.single_eq_of_ne hor_ne] at hr_eq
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
    · simp only [f, map_sum, Finset.mul_sum]
      conv_lhs => rw [(MvPolynomial.support_sum_monomial_coeff f0).symm, map_sum]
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
        by_cases hr : p r = 0
        · rw [if_pos hr, show p1x1Fac k p0 p r = 1 from by simp [p1x1Fac, p0, hr],
            map_one, one_pow, one_mul, map_pow, p1x1Phi_algebraMap_X]
          simp [p1x1Coord, p0, hr, map_pow]
        · rw [if_neg hr, show p1x1Fac k p0 p r = MvPolynomial.X r from by
            simp [p1x1Fac, p0, Ne.symm hr], map_pow, p1x1Phi_algebraMap_X]
          simp only [p1x1Coord, if_neg (show p0 r ≠ p r by fin_cases r <;> simp [p0, hr])]
          have hinv : p1x1InvX k p0 p r *
              algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
                (MvPolynomial.X r) = 1 :=
            p1x1InvX_mul k p0 p r (by fin_cases r <;> simp [p0, hr])
          have hpow_mul : (algebraMap (MvPolynomial (Fin 2) k)
                (Localization.Away (p1x1Elem k p0 p)) (MvPolynomial.X r)) ^ nr *
              (p1x1InvX k p0 p r) ^ (nr - dr) =
              (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
                (MvPolynomial.X r)) ^ dr := by
            have hsplit : nr = dr + (nr - dr) := by omega
            conv_lhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow, mul_comm _ (p1x1InvX _ _ _ _),
              hinv, one_pow, mul_one]
          rw [map_pow]
          exact hpow_mul
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
        map_mul, map_mul, map_mul, map_mul, p1x1Phi_algebraMap_C]
      calc algebraMap _ _ (MvPolynomial.C (f0.coeff d)) *
            (algebraMap _ _ (MvPolynomial.X 0 ^ d 0) * algebraMap _ _ (MvPolynomial.X 1 ^ d 1))
          = algebraMap _ _ (MvPolynomial.C (f0.coeff d)) *
            ((algebraMap _ _ (p1x1Fac k p0 p 0) ^ a *
                p1x1Phi k p0 p (algebraMap _ _ (if p 0 = 0 then MvPolynomial.X 0 ^ d 0
                  else MvPolynomial.X 0 ^ (a - d 0)))) *
              (algebraMap _ _ (p1x1Fac k p0 p 1) ^ b *
                p1x1Phi k p0 p (algebraMap _ _ (if p 1 = 0 then MvPolynomial.X 1 ^ d 1
                  else MvPolynomial.X 1 ^ (b - d 1))))) := by
              rw [hterm_fac 0 (d 0) a hd0, hterm_fac 1 (d 1) b hd1]
        _ = _ := by ring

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
      (sectionRestrict (p1x1Base k) (by simp) (s.val p))
  have hchart_match (s : c.Sections ⊤) (p q : Fin 2 → Fin 2) :
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q)) (chartFun s p) =
        (p1x1OabUnitZ k p q a b : Localization.Away (p1x1Elem k p q)) *
          p1x1Phi k p q (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.Away (p1x1Elem k q p)) (chartFun s q)) := by
    have hraw := s.property (p1x1Cover k p ⊓ p1x1Cover k q) le_top p q inf_le_left inf_le_right
    have hev := congrArg (affineGlueOverlapAppIso S hc p q).hom.hom hraw
    simp only [map_mul, c, p1x1OabCocycle, UnitCocycle.transitionOn_inf] at hev
    have hL := affineGlue_restrict_left S hc p q
      (sectionRestrict (p1x1Base k) (by simp) (s.val p))
    have hR := affineGlue_restrict_right S hc p q
      (sectionRestrict (p1x1Base k) (by simp) (s.val q))
    have hU : (affineGlueOverlapAppIso S hc p q).hom.hom
        ((affineGlueOverlapAppIso S hc p q).inv.hom (p1x1OabUnitZ k p q a b : _)) =
        (p1x1OabUnitZ k p q a b : _) := by
      change ((affineGlueOverlapAppIso S hc p q).inv ≫ (affineGlueOverlapAppIso S hc p q).hom).hom _ = _
      rw [Iso.inv_hom_id]; rfl
    simpa only [sectionRestrict_comp, hL, hR, hU, chartFun] using hev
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
        by_cases hr : p r = 0
        · rw [if_pos hr, show p1x1Fac k p0 p r = 1 from by simp [p1x1Fac, p0, hr],
            map_one, one_pow, one_mul, map_pow, p1x1Phi_algebraMap_X]
          simp [p1x1Coord, p0, hr, map_pow]
        · rw [if_neg hr, show p1x1Fac k p0 p r = MvPolynomial.X r from by
            simp [p1x1Fac, p0, Ne.symm hr], map_pow, p1x1Phi_algebraMap_X]
          simp only [p1x1Coord, if_neg (show p0 r ≠ p r by fin_cases r <;> simp [p0, hr])]
          have hinv : p1x1InvX k p0 p r *
              algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p0 p))
                (MvPolynomial.X r) = 1 :=
            p1x1InvX_mul k p0 p r (by fin_cases r <;> simp [p0, hr])
          have hsplit : nr = dr + (nr - dr) := by omega
          rw [map_pow]
          conv_lhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow,
            mul_comm _ (p1x1InvX _ _ _ _), hinv, one_pow, mul_one]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
        map_mul, map_mul, map_mul, map_mul, p1x1Phi_algebraMap_C]
      calc algebraMap _ _ (MvPolynomial.C (f0.val.coeff d)) *
            (algebraMap _ _ (MvPolynomial.X 0 ^ d 0) * algebraMap _ _ (MvPolynomial.X 1 ^ d 1))
          = algebraMap _ _ (MvPolynomial.C (f0.val.coeff d)) *
            ((algebraMap _ _ (p1x1Fac k p0 p 0) ^ a *
                p1x1Phi k p0 p (algebraMap _ _ (if p 0 = 0 then MvPolynomial.X 0 ^ d 0
                  else MvPolynomial.X 0 ^ (a - d 0)))) *
              (algebraMap _ _ (p1x1Fac k p0 p 1) ^ b *
                p1x1Phi k p0 p (algebraMap _ _ (if p 1 = 0 then MvPolynomial.X 1 ^ d 1
                  else MvPolynomial.X 1 ^ (b - d 1))))) := by
              rw [hterm_fac 0 (d 0) a hd0, hterm_fac 1 (d 1) b hd1]
        _ = _ := by ring
    have hmatch := (p1x1Oab_matching_iff k a b f).mpr hmatch0
    refine ⟨fun p => sectionRestrict (p1x1Base k) (by simp)
      ((affineGlueChartAppIso S hc p).inv.hom (f p)), ?_⟩
    intro V _ p q hp hq
    have hpair :
        sectionRestrict (p1x1Base k) inf_le_left ((affineGlueChartAppIso S hc p).inv.hom (f p)) =
        (c.transition p q : Γ(p1x1Base k, p1x1Cover k p ⊓ p1x1Cover k q)) *
          sectionRestrict (p1x1Base k) inf_le_right ((affineGlueChartAppIso S hc q).inv.hom (f q)) := by
      apply (affineGlueOverlapAppIso S hc p q).commRingCatIsoToRingEquiv.injective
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
      simpa only [c, p1x1OabCocycle, hu_id] using hmatch p q
    have hV := congrArg (sectionRestrict (p1x1Base k) (le_inf hp hq)) hpair
    simpa only [map_mul, sectionRestrict_comp, UnitCocycle.transitionOn] using hV
  have huniq : ∀ (s t : c.Sections ⊤), chartFun s ![0, 0] = chartFun t ![0, 0] → s = t := by
    intro s t h0
    apply Subtype.ext
    funext p
    have hchart_eq : chartFun s p = chartFun t p := by
      have hinj_alg : Function.Injective (algebraMap (MvPolynomial (Fin 2) k)
          (Localization.Away (p1x1Elem k p ![0, 0]))) := by
        haveI : IsDomain (MvPolynomial (Fin 2) k) := inferInstance
        refine IsLocalization.injective _ (Submonoid.powers_le.mpr ?_)
        intro x hx; rcases hx with ⟨m, rfl⟩
        refine pow_ne_zero m (mul_ne_zero ?_ ?_) <;>
          (unfold p1x1Fac; split_ifs; exact one_ne_zero; exact MvPolynomial.X_ne_zero _)
      apply hinj_alg
      rw [hchart_match s p ![0, 0], hchart_match t p ![0, 0], h0]
    exact (affineGlueChartAppIso S hc p).commRingCatIsoToRingEquiv.injective
      (by simpa only [chartFun, sectionRestrict_comp] using hchart_eq)
  exact
    { toFun := toPoly
      invFun := ofPoly
      map_add' := fun s t => Subtype.ext <| by
        change chartFun (s + t) ![0, 0] = chartFun s ![0, 0] + chartFun t ![0, 0]
        simp [chartFun, map_add]
      map_smul' := fun r s => Subtype.ext <| by
        change chartFun (p1x1Constants k r • s) ![0, 0] = r • chartFun s ![0, 0]
        change (affineGlueChartAppIso S hc ![0, 0]).hom.hom
          (sectionRestrict (p1x1Base k) (by simp) (p1x1Constants k r * s.val ![0, 0])) = _
        rw [map_mul, map_mul, sectionRestrict_comp, p1x1Constants_restrict,
          Algebra.smul_def, MvPolynomial.algebraMap_eq]
        rfl
      left_inv := fun s => huniq (ofPoly (toPoly s)) s <| by
        change (affineGlueChartAppIso S hc ![0, 0]).hom.hom
          ((affineGlueChartAppIso S hc ![0, 0]).inv.hom _) = chartFun s ![0, 0]
        have hid : (affineGlueChartAppIso S hc ![0, 0]).hom.hom
            ((affineGlueChartAppIso S hc ![0, 0]).inv.hom _) = _ := by
          change ((affineGlueChartAppIso S hc ![0, 0]).inv ≫
            (affineGlueChartAppIso S hc ![0, 0]).hom).hom _ = _
          rw [Iso.inv_hom_id]; rfl
        rw [hid]
        dsimp only [toPoly]
        conv_rhs => rw [(MvPolynomial.support_sum_monomial_coeff (chartFun s ![0, 0])).symm]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, if_true]
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]; ring
      right_inv := fun f0 => Subtype.ext <| by
        change (affineGlueChartAppIso S hc ![0, 0]).hom.hom
          ((affineGlueChartAppIso S hc ![0, 0]).inv.hom _) = f0.val
        have hid : (affineGlueChartAppIso S hc ![0, 0]).hom.hom
            ((affineGlueChartAppIso S hc ![0, 0]).inv.hom _) = _ := by
          change ((affineGlueChartAppIso S hc ![0, 0]).inv ≫
            (affineGlueChartAppIso S hc ![0, 0]).hom).hom _ = _
          rw [Iso.inv_hom_id]; rfl
        rw [hid]
        conv_rhs => rw [(MvPolynomial.support_sum_monomial_coeff f0.val).symm]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, if_true]
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]; ring }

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
  haveI : Subsingleton (c.Sections ⊤) := by
    refine ⟨fun s t => ?_⟩
    have hzero : ∀ u : c.Sections ⊤, u = 0 := fun u => by
      let chartFun (p : Fin 2 → Fin 2) : MvPolynomial (Fin 2) k :=
        (affineGlueChartAppIso S hc p).hom.hom
          (sectionRestrict (p1x1Base k) (by simp) (u.val p))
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
          (sectionRestrict (p1x1Base k) (by simp) (u.val p))
        have hR := affineGlue_restrict_right S hc p q
          (sectionRestrict (p1x1Base k) (by simp) (u.val q))
        have hU : (affineGlueOverlapAppIso S hc p q).hom.hom
            ((affineGlueOverlapAppIso S hc p q).inv.hom (p1x1OabUnitZ k p q a b : _)) =
            (p1x1OabUnitZ k p q a b : _) := by
          change ((affineGlueOverlapAppIso S hc p q).inv ≫
            (affineGlueOverlapAppIso S hc p q).hom).hom _ = _
          rw [Iso.inv_hom_id]; rfl
        simpa only [sectionRestrict_comp, hL, hR, hU, chartFun] using hev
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
          refine IsLocalization.injective _ (Submonoid.powers_le.mpr ?_)
          intro x hx; rcases hx with ⟨m, rfl⟩
          refine pow_ne_zero m (mul_ne_zero ?_ ?_) <;>
            (unfold p1x1Fac; split_ifs; exact one_ne_zero; exact MvPolynomial.X_ne_zero _)
        apply hinj
        rw [hmatch p ![0, 0], h0, map_zero, map_zero, mul_zero, map_zero]
      exact (affineGlueChartAppIso S hc p).commRingCatIsoToRingEquiv.injective
        (by simpa only [chartFun, sectionRestrict_comp, map_zero] using hp0)
    rw [hzero s, hzero t]
  exact Module.finrank_zero_of_subsingleton

end BirkarProblem6.StringTheory.P1xP1

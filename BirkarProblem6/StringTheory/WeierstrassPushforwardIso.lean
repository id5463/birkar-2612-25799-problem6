import BirkarProblem6.StringTheory.WeierstrassAffPoleBound
import Aglib.AlgebraicGeometry.Cohomology.Cech.Pushforward
import Aglib.AlgebraicGeometry.Modules.Invertible.Gluing.Morphisms

/-!
# Pushforward sheaf isomorphism `π_* 𝒪_X(dσ + nH)`, `H⁰(X, 𝒪_X(dσ))`, and `ℤ² ↪+ PicardGroup X`

This module completes T2-a on the **nine-chart glued Weierstrass Calabi–Yau threefold scheme**
`X = weierstrassCY3 k hf hg` over `B = ProjectiveSpace k (Fin 3)`
(`π = weierstrassPiP2 k 3 hf hg`, `σ = weierstrassSigmaP2 k 3 hf hg`), with zero `sorry` and
standard axioms only (arbitrary field `k`, including char 2 and 3, and arbitrary homogeneous
`f, g`, including singular fibers).

## Main results

* `weierstrassPushforwardIso`: for every `d : ℕ` and `n : ℤ`, an actual isomorphism in
  `(ProjectiveSpace k (Fin 3)).Modules`:
  `⨁ (o : Option ↥(Finset.Icc 2 d)), twistingSheaf k (Fin 3) (n - 3 * poleOrder o) ≅ π_* 𝒪_X(dσ + nH)`.
* `weierstrassPushforwardIso_zero`: specialization at `n = 0` identifying
  `weierstrassPushSheaf k d ≅ π_* 𝒪_X(dσ)`.
* `weierstrassH0_equiv_pushSheafH0` and `weierstrassH0_eq_one`:
  `H⁰(X, 𝒪_X(dσ)) ≃ₗ[k] H⁰(ℙ²_k, weierstrassPushSheaf k d)` and
  `Module.finrank k H⁰(X, 𝒪_X(dσ)) = 1`, via Aglib's
  `moduleCohomologyPushforwardMap_bijective_zero` (using the structural `k`-action induced by
  `π.appTop.hom.comp (projectiveConstants k (Fin 3))`).
* `twistClassHom_p2_injective`: `ProjectiveSpace.twistClassHom k (Fin 3) : ℤ →+ PicardGroup ℙ²_k`
  is injective.
* `weierstrassPicHom_injective`: `weierstrassPicHom k hf hg : ℤ × ℤ →+ PicardGroup X` is
  **unconditionally injective**.

## Honest boundaries

* This establishes `ℤ² ↪+ PicardGroup X`, NOT surjectivity (`Pic(X) = ℤ²` for very general
  `f, g`, nor higher-rank Shioda–Tate for special `f, g`).
* Only `R⁰π_*` and degree-zero cohomology `H⁰` are constructed; `R¹π_*` and higher `H^q`
  (`q > 0`) are not proved here.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.ProjectiveSpace
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.Invertible
open AlgebraicGeometry.Scheme.Cohomology
open BirkarProblem6.StringTheory.WeierstrassScheme
open BirkarProblem6.StringTheory.WeierstrassLineBundles
open MvPolynomial
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

namespace BirkarProblem6.StringTheory.WeierstrassPushforward

/-! ## 0. Strict-transparency and morphism helpers -/

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem appLE_top_top' {X Y : Scheme.{0}} (f : X ⟶ Y) :
    f.appLE ⊤ ⊤ (fun _ _ => trivial) = f.appTop := by
  rw [Scheme.Hom.appLE, Scheme.Hom.appTop]
  have h : X.presheaf.map (homOfLE (show (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤ from fun _ _ => trivial)).op =
      𝟙 _ :=
    (congrArg X.presheaf.map rfl).trans (X.presheaf.map_id (op (⊤ : X.Opens)))
  exact (congrArg (f.app ⊤ ≫ ·) h).trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private lemma opens_ι_appLE' {X : Scheme.{0}} (V : X.Opens) :
    V.ι.appLE V ⊤ (fun p _ => p.2) = V.topIso.inv := by
  rw [Scheme.Opens.ι_appLE]; rfl

private lemma awayLift_apply' {R S : Type} [CommRing R] [CommRing S]
    (x : R) (g : R →+* S) (hg : IsUnit (g x)) (a : R) :
    Localization.awayLift g x hg (algebraMap R (Localization.Away x) a) = g a :=
  IsLocalization.Away.lift_eq x hg a

private lemma awayLift_comp_algebraMap' {R S : Type} [CommRing R] [CommRing S]
    (x : R) (g : R →+* S) (hg : IsUnit (g x)) :
    (Localization.awayLift g x hg).comp (algebraMap R (Localization.Away x)) = g :=
  RingHom.ext fun a => awayLift_apply' x g hg a

private lemma specMap_comp_two' {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom (g.comp f)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

private lemma specMap_comp_three' {A B C D : Type} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] (f : A →+* B) (g : B →+* C) (h : C →+* D) :
    Spec.map (CommRingCat.ofHom h) ≫ Spec.map (CommRingCat.ofHom g) ≫
        Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom (h.comp (g.comp f))) := by
  rw [specMap_comp_two', specMap_comp_two']

private lemma openImmersionSecIso_hom_inv_apply' {X : Scheme.{0}} {R : Type} [CommRing R]
    (f : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion f] (a : R) :
    (openImmersionSecIso f).hom.hom ((openImmersionSecIso f).inv.hom a) = a :=
  congrArg (fun m : CommRingCat.of R ⟶ CommRingCat.of R => m.hom a)
    (openImmersionSecIso f).inv_hom_id

private lemma openImmersionSecIso_inv_hom_apply' {X : Scheme.{0}} {R : Type} [CommRing R]
    (f : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion f] (s : Γ(X, f.opensRange)) :
    (openImmersionSecIso f).inv.hom ((openImmersionSecIso f).hom.hom s) = s :=
  congrArg (fun m : Γ(X, f.opensRange) ⟶ Γ(X, f.opensRange) => m.hom s)
    (openImmersionSecIso f).hom_inv_id

private lemma appLE_factor_via_specMap' {X : Scheme.{0}} {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (f : Spec (CommRingCat.of R₁) ⟶ X) [IsOpenImmersion f]
    (ψ : R₁ →+* R₂)
    (g : Spec (CommRingCat.of R₂) ⟶ X) (hfac : Spec.map (CommRingCat.ofHom ψ) ≫ f = g)
    (ht : (⊤ : (Spec (CommRingCat.of R₂)).Opens) ≤ g ⁻¹ᵁ f.opensRange)
    (s : Γ(X, f.opensRange)) :
    (Scheme.ΓSpecIso (CommRingCat.of R₂)).hom.hom ((g.appLE f.opensRange ⊤ ht).hom s) =
      ψ ((openImmersionSecIso f).hom.hom s) := by
  have htop_f : (⊤ : (Spec (CommRingCat.of R₁)).Opens) ≤ f ⁻¹ᵁ f.opensRange :=
    openImmersion_top_le f rfl
  have hc := Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom ψ)) f
    f.opensRange ⊤ ⊤ htop_f (fun _ _ => trivial)
  rw [appLE_top_top'] at hc
  have happ : g.appLE f.opensRange ⊤ ht =
      f.appLE f.opensRange ⊤ htop_f ≫ (Spec.map (CommRingCat.ofHom ψ)).appTop := by
    subst hfac; exact hc.symm
  have hfact : g.appLE f.opensRange ⊤ ht ≫ (Scheme.ΓSpecIso (CommRingCat.of R₂)).hom =
      (openImmersionSecIso f).hom ≫ CommRingCat.ofHom ψ := by
    rw [happ, Category.assoc, Scheme.ΓSpecIso_naturality, openImmersionSecIso_hom,
      Category.assoc]
  have hstep := congrArg (fun m => m.hom s) hfact
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hstep
  exact hstep

private lemma appLE_restrict_eval {X : Scheme.{0}} {R : Type} [CommRing R]
    (g : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion g]
    {V W : X.Opens} (hle : V ≤ W) (hV : g.opensRange = V) (s : Γ(X, W)) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        ((g.appLE V ⊤ (openImmersion_top_le g hV)).hom (sectionRestrict X hle s)) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        ((g.appLE W ⊤ ((openImmersion_top_le g hV).trans (fun _ hx => hle hx))).hom s) := by
  have h := congrArg (fun φ => φ.hom s) (g.map_appLE (openImmersion_top_le g hV) (homOfLE hle).op)
  exact congrArg (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom h

private lemma invSelf_eq_of_mul_eq_one {R : Type} [CommRing R] {a : R}
    (e : Localization.Away a) (h : e * algebraMap R (Localization.Away a) a = 1) :
    e = IsLocalization.Away.invSelf a := by
  calc e = e * (algebraMap R (Localization.Away a) a * IsLocalization.Away.invSelf a) := by
          rw [IsLocalization.Away.mul_invSelf, mul_one]
    _ = (e * algebraMap R (Localization.Away a) a) * IsLocalization.Away.invSelf a := by ring
    _ = IsLocalization.Away.invSelf a := by rw [h, one_mul]

private lemma invSelf_eq_of_mul_eq_one' {R : Type} [CommRing R] {a : R}
    (e : Localization.Away a) (h : algebraMap R (Localization.Away a) a * e = 1) :
    e = IsLocalization.Away.invSelf a :=
  invSelf_eq_of_mul_eq_one e (by rw [mul_comm, h])

private lemma units_val_zpow_of_mul_eq_one {R : Type} [CommRing R] (u : Rˣ) (v : R)
    (h : (u : R) * v = 1) : (u⁻¹ : Rˣ) = (⟨v, u, by rw [mul_comm, h], h⟩ : Rˣ) := by
  apply Units.ext
  exact u.isUnit.mul_left_cancel
    ((by rw [← Units.val_mul, mul_inv_cancel, Units.val_one] : (u : R) * (u⁻¹ : Rˣ) = 1).trans
      h.symm)

private lemma specMap_away_isOpenImmersion' {X : Scheme.{0}} {A : Type} [CommRing A]
    (r : A) (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r))) ≫ ι) :=
  inferInstance

/-! ## 1. Open covers inside `π⁻¹(U_i)`, local coordinates, and transitions -/

section Setup

variable (k : Type) [Field k] {f g : MvPolynomial (Fin 3) k}
  (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)

private theorem fiberElem_0_1_eq : fiberElem k 0 1 = MvPolynomial.X 2 := by
  rw [fiberElem, show (1 : Fin 3) = (p2OtherIdx 0 0).1 from rfl, fiberDehom_X_other]; rfl

private theorem fiberElem_0_2_eq : fiberElem k 0 2 = MvPolynomial.X 3 := by
  rw [fiberElem, show (2 : Fin 3) = (p2OtherIdx 0 1).1 from rfl, fiberDehom_X_other]; rfl

private theorem fiberElem_1_2_eq : fiberElem k 1 2 = MvPolynomial.X 3 := by
  rw [fiberElem, show (2 : Fin 3) = (p2OtherIdx 1 1).1 from rfl, fiberDehom_X_other]; rfl

private theorem mem_weierstrassU9_iff' (p q : Fin 3 × Fin 3)
    (y : PrimeSpectrum (MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g q)) :
    (weierstrassGlue k 3 hf hg).ι q y ∈ weierstrassU9 k hf hg p ↔
      Ideal.Quotient.mk (weierstrassIdeal k f g q) (bundleElem k q p) ∉ y.asIdeal :=
  ((bundleGlueSpec k 3).quotient (weierstrassIdeal k f g)
      (weierstrassIdeal_compat k 3 hf hg)).mem_opensRange_ι_iff
    ((bundleGlueSpec k 3).quotient_hcocycle (bundleGlueSpec_hcocycle k 3)
      (weierstrassIdeal k f g) (weierstrassIdeal_compat k 3 hf hg)) p q y

/-- Chart `U_{(i, 0)}` (`x ≠ 0`) is contained in the affine Weierstrass chart `U_{(i, 2)}`
(`z ≠ 0`), because `z/x` is a unit on `U_{(i, 0)}`. -/
theorem weierstrassU9_zero_le_two (i : Fin 3) :
    weierstrassU9 k hf hg (i, 0) ≤ weierstrassU9 k hf hg (i, 2) := by
  intro x hx
  obtain ⟨y, rfl⟩ : ∃ y : PrimeSpectrum
      (MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g (i, 0)),
      (weierstrassGlue k 3 hf hg).ι (i, 0) y = x := hx
  rw [mem_weierstrassU9_iff']
  intro hmem
  have hrel : Ideal.Quotient.mk (weierstrassIdeal k f g (i, 0))
      (weierstrassChartPoly k f g (i, 0)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  dsimp only [weierstrassChartPoly] at hrel
  rw [fiberElem_self, fiberElem_0_1_eq, fiberElem_0_2_eq] at hrel
  let mk0 := Ideal.Quotient.mk (weierstrassIdeal k f g (i, 0))
  have hb : mk0 (X 3) ∈ y.asIdeal := by
    simpa [bundleElem, baseElem_self, fiberElem_0_2_eq] using hmem
  have h1 : (1 : MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g (i, 0)) =
      mk0 (X 3) * (mk0 (X 2) ^ 2 - mk0 (baseIncl k (dehomP2 k i f)) * mk0 (X 3) -
        mk0 (baseIncl k (dehomP2 k i g)) * mk0 (X 3) ^ 2) := by
    simp only [map_sub, map_mul, map_pow, map_one, one_pow] at hrel
    linear_combination -hrel
  have h1_mem : (1 : MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g (i, 0)) ∈ y.asIdeal := by
    rw [h1]; exact y.asIdeal.mul_mem_right _ hb
  exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)

/-- `D(v_i) ⊆ U_{(i, 1)}` is contained in the affine Weierstrass chart `U_{(i, 2)}`. -/
theorem secV_le_u9_two (i : Fin 3) :
    secOpen k hf hg i (secV k f g i) ≤ weierstrassU9 k hf hg (i, 2) := by
  intro x hx
  obtain ⟨y, rfl, hv⟩ := (mem_secOpen_iff k hf hg i _ x).mp hx
  rw [mem_weierstrassU9_iff']
  simpa [bundleElem, baseElem_self, fiberElem_1_2_eq, secV] using hv

/-- Base chart open immersion `Spec k[s, t] ⟶ ℙ²_k` with range `coordinateOpen k (Fin 3) i`. -/
def p2ChartMap (i : Fin 3) :
    Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ ProjectiveSpace k (Fin 3) :=
  (p2Glue k).ι i ≫ p2GlueToProjectiveSpace k

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
instance p2ChartMap_isOpenImmersion (i : Fin 3) : IsOpenImmersion (p2ChartMap k i) := by
  dsimp only [p2ChartMap]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem p2ChartMap_opensRange (i : Fin 3) :
    (p2ChartMap k i).opensRange = ProjectiveSpace.coordinateOpen k (Fin 3) i := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change (p2Glue k).ι i y ∈
      p2GlueToProjectiveSpace k ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i
    rw [p2GlueToProjectiveSpace_preimage_coordinateOpen]
    exact ⟨y, rfl⟩
  · intro hx
    obtain ⟨q, rfl⟩ := (p2BaseIsoProjectiveSpace k).hom.homeomorph.surjective x
    have hq : q ∈ ((p2Glue k).ι i).opensRange := by
      rw [← p2GlueToProjectiveSpace_preimage_coordinateOpen]
      exact hx
    obtain ⟨y, rfl⟩ := hq
    exact ⟨y, rfl⟩

/-- Principal open immersion `Spec k[s, t][1/a] ⟶ ℙ²_k` inside chart `U_i`. -/
def p2LocMap (i : Fin 3) (a : MvPolynomial (Fin 2) k) :
    Spec (CommRingCat.of (Localization.Away a)) ⟶ ProjectiveSpace k (Fin 3) :=
  Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a))) ≫
    p2ChartMap k i

instance p2LocMap_isOpenImmersion (i : Fin 3) (a : MvPolynomial (Fin 2) k) :
    IsOpenImmersion (p2LocMap k i a) :=
  @specMap_away_isOpenImmersion' _ _ _ a _ (p2ChartMap_isOpenImmersion k i)

/-- The principal open `D(a) ⊆ U_i` inside `ProjectiveSpace k (Fin 3)`. -/
def p2Open (i : Fin 3) (a : MvPolynomial (Fin 2) k) : (ProjectiveSpace k (Fin 3)).Opens :=
  (p2LocMap k i a).opensRange

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem mem_p2Open_iff (i : Fin 3) (a : MvPolynomial (Fin 2) k) (x : ProjectiveSpace k (Fin 3)) :
    x ∈ p2Open k i a ↔
      ∃ y : PrimeSpectrum (MvPolynomial (Fin 2) k), p2ChartMap k i y = x ∧ a ∉ y.asIdeal := by
  constructor
  · rintro ⟨z, hz⟩
    let y : PrimeSpectrum (MvPolynomial (Fin 2) k) :=
      PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a)) z
    refine ⟨y, hz, ?_⟩
    have hmem : y ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum (MvPolynomial (Fin 2) k))) := by
      rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away a) a]
      exact ⟨z, rfl⟩
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hmem
  · rintro ⟨y, hy, ha⟩
    have hmem : y ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away a) a]
      exact (PrimeSpectrum.mem_basicOpen _ _).mpr ha
    obtain ⟨z, hz⟩ := hmem
    refine ⟨z, ?_⟩
    change (Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away a))) ≫
      p2ChartMap k i) z = x
    rw [Scheme.Hom.comp_apply]
    have hz' : Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away a))) z = y := hz
    rw [hz', hy]

theorem p2Open_le_coordinateOpen (i : Fin 3) (a : MvPolynomial (Fin 2) k) :
    p2Open k i a ≤ ProjectiveSpace.coordinateOpen k (Fin 3) i := by
  intro x hx
  obtain ⟨y, hy, _⟩ := (mem_p2Open_iff k i a x).mp hx
  rw [← p2ChartMap_opensRange k i]
  exact ⟨y, hy⟩

/-- Every open `V ⊆ ℙ²_k` is covered by the principal opens `p2Open i a ≤ V`. -/
theorem p2Open_basis_cover (V : (ProjectiveSpace k (Fin 3)).Opens) :
    V ≤ ⨆ (w : { p : Fin 3 × MvPolynomial (Fin 2) k // p2Open k p.1 p.2 ≤ V }),
      p2Open k w.val.1 w.val.2 := by
  intro x hxV
  have hcov : x ∈ ⨆ i, ProjectiveSpace.coordinateOpen k (Fin 3) i := by
    rw [ProjectiveSpace.iSup_coordinateOpen_eq_top k (Fin 3)]; trivial
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hcov
  rw [← p2ChartMap_opensRange k i] at hxi
  obtain ⟨y, hy⟩ := hxi
  have hy_pre : y ∈ (p2ChartMap k i) ⁻¹ᵁ V := by
    change p2ChartMap k i y ∈ V; rw [hy]; exact hxV
  obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, hya, ha_sub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hy_pre
      ((p2ChartMap k i) ⁻¹ᵁ V).isOpen
  have hle : p2Open k i a ≤ V := by
    intro z hz
    obtain ⟨y', rfl, ha'⟩ := (mem_p2Open_iff k i a z).mp hz
    exact ha_sub ((PrimeSpectrum.mem_basicOpen _ _).mpr ha')
  exact Opens.mem_iSup.mpr ⟨⟨(i, a), hle⟩, (mem_p2Open_iff k i a x).mpr
    ⟨y, hy, (PrimeSpectrum.mem_basicOpen _ _).mp hya⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Chart `(j, α)` projected along `π` agrees with `p2ChartMap j` after `baseIncl`. -/
private theorem weierstrassGlue_ι_pi_p2 (j α : Fin 3) :
    (weierstrassGlue k 3 hf hg).ι (j, α) ≫ weierstrassPiP2 k 3 hf hg =
      Spec.map (CommRingCat.ofHom
        ((Ideal.Quotient.mk (weierstrassIdeal k f g (j, α))).comp (baseIncl k))) ≫
        p2ChartMap k j := by
  dsimp only [weierstrassPiP2, p2ChartMap]
  rw [← Category.assoc, weierstrassGlue_ι_pi, Category.assoc]

set_option maxRecDepth 2000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem mem_pi_preimage_coord_iff (i j α : Fin 3)
    (y : PrimeSpectrum (MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g (j, α))) :
    (weierstrassGlue k 3 hf hg).ι (j, α) y ∈
        weierstrassPiP2 k 3 hf hg ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i ↔
      Ideal.Quotient.mk (weierstrassIdeal k f g (j, α)) (baseIncl k (baseElem k j i)) ∉
        y.asIdeal := by
  change ((weierstrassGlue k 3 hf hg).ι (j, α) ≫ weierstrassPiP2 k 3 hf hg) y ∈
    ProjectiveSpace.coordinateOpen k (Fin 3) i ↔ _
  rw [weierstrassGlue_ι_pi_p2]
  let y' : PrimeSpectrum (MvPolynomial (Fin 2) k) :=
    PrimeSpectrum.comap ((Ideal.Quotient.mk (weierstrassIdeal k f g (j, α))).comp (baseIncl k)) y
  change (p2Glue k).ι j y' ∈
    p2GlueToProjectiveSpace k ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i ↔ _
  rw [p2GlueToProjectiveSpace_preimage_coordinateOpen]
  exact (p2GlueSpec k).mem_opensRange_ι_iff (p2GlueSpec_hcocycle k) i j y'

/-- For every `i, j : Fin 3`, `U_{(j, 2)} ⊓ π⁻¹(U_i) ≤ U_{(i, 2)}`. -/
theorem weierstrassU9_two_inf_pi_le (i j : Fin 3) :
    weierstrassU9 k hf hg (j, 2) ⊓
        weierstrassPiP2 k 3 hf hg ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i ≤
      weierstrassU9 k hf hg (i, 2) := by
  intro x ⟨h2, hpi⟩
  obtain ⟨y, rfl⟩ : ∃ y : PrimeSpectrum (affChartRing k f g j),
      (weierstrassGlue k 3 hf hg).ι (j, 2) y = x := h2
  have hb := (mem_pi_preimage_coord_iff k hf hg i j 2 y).mp hpi
  rw [mem_weierstrassU9_iff']
  simpa [bundleElem, fiberElem_self] using hb

/-- `π⁻¹(U_i) ≤ U_{(i, 2)} ⊔ D(h_i)` for every `i : Fin 3`. -/
theorem pi_preimage_coordinateOpen_le_sup (i : Fin 3) :
    weierstrassPiP2 k 3 hf hg ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i ≤
      weierstrassU9 k hf hg (i, 2) ⊔ weierstrassDivCover k hf hg (i, 1) := by
  intro x hpi
  have hcov : x ∈ ⨆ c, weierstrassDivCover k hf hg c := by
    rw [weierstrassDivCover_iSup k hf hg]; trivial
  obtain ⟨⟨j, α⟩, hxj⟩ := Opens.mem_iSup.mp hcov
  fin_cases α
  · left
    exact weierstrassU9_two_inf_pi_le k hf hg i j ⟨weierstrassU9_zero_le_two k hf hg j hxj, hpi⟩
  · obtain ⟨y, rfl, _⟩ := (mem_secOpen_iff k hf hg j _ x).mp hxj
    have hb := (mem_pi_preimage_coord_iff k hf hg i j 1 y).mp hpi
    have hmem_u1 : (weierstrassGlue k 3 hf hg).ι (j, 1) y ∈ weierstrassU9 k hf hg (i, 1) := by
      rw [mem_weierstrassU9_iff']
      simpa [bundleElem, fiberElem_self] using hb
    rw [← secH_sup_secV_eq_u9 k hf hg i] at hmem_u1
    rcases hmem_u1 with hh | hv
    · exact Or.inr hh
    · exact Or.inl (secV_le_u9_two k hf hg i hv)
  · left
    exact weierstrassU9_two_inf_pi_le k hf hg i j ⟨hxj, hpi⟩
  · left
    exact weierstrassU9_two_inf_pi_le k hf hg i j ⟨secV_le_u9_two k hf hg j hxj, hpi⟩

/-! ### Section extensionality and 2-open gluing for `weierstrassDivCocycle` -/

/-- Two sections of `weierstrassDivCocycle d n` over `W ≤ π⁻¹(U_i)` agree iff their `(i, 2)`
and `(i, 1)` components agree. -/
theorem weierstrassDiv_section_ext (d n : ℤ) (i : Fin 3)
    {W : (weierstrassCY3 k hf hg).Opens}
    (hW : W ≤ weierstrassPiP2 k 3 hf hg ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i)
    {s t : (weierstrassDivCocycle k hf hg d n).Sections W}
    (h2 : s.val (i, 2) = t.val (i, 2)) (h1 : s.val (i, 1) = t.val (i, 1)) :
    s = t := by
  let X := weierstrassCY3 k hf hg
  let c := weierstrassDivCocycle k hf hg d n
  apply Subtype.ext; funext p
  let T : Fin 2 → X.Opens := fun r =>
    if r = 0 then (W ⊓ weierstrassDivCover k hf hg p) ⊓ weierstrassDivCover k hf hg (i, 2)
    else (W ⊓ weierstrassDivCover k hf hg p) ⊓ weierstrassDivCover k hf hg (i, 1)
  have hTcov : W ⊓ weierstrassDivCover k hf hg p ≤ ⨆ r : Fin 2, T r := by
    intro x hx
    rcases pi_preimage_coordinateOpen_le_sup k hf hg i (hW hx.1) with hx2 | hx1
    · exact Opens.mem_iSup.mpr ⟨0, ⟨hx, hx2⟩⟩
    · exact Opens.mem_iSup.mpr ⟨1, ⟨hx, hx1⟩⟩
  apply X.sheaf.eq_of_locally_eq' T (W ⊓ weierstrassDivCover k hf hg p)
    (fun r => homOfLE (by fin_cases r <;> exact inf_le_left)) hTcov
  intro r
  fin_cases r
  · have hT_p : T 0 ≤ weierstrassDivCover k hf hg p := inf_le_left.trans inf_le_right
    have hT_2 : T 0 ≤ weierstrassDivCover k hf hg (i, 2) := inf_le_right
    have hT_W : T 0 ≤ W := inf_le_left.trans inf_le_left
    change sectionRestrict X (le_inf hT_W hT_p) (s.val p) =
      sectionRestrict X (le_inf hT_W hT_p) (t.val p)
    rw [s.property (T 0) hT_W p (i, 2) hT_p hT_2,
      t.property (T 0) hT_W p (i, 2) hT_p hT_2, h2]
  · have hT_p : T 1 ≤ weierstrassDivCover k hf hg p := inf_le_left.trans inf_le_right
    have hT_1 : T 1 ≤ weierstrassDivCover k hf hg (i, 1) := inf_le_right
    have hT_W : T 1 ≤ W := inf_le_left.trans inf_le_left
    change sectionRestrict X (le_inf hT_W hT_p) (s.val p) =
      sectionRestrict X (le_inf hT_W hT_p) (t.val p)
    rw [s.property (T 1) hT_W p (i, 1) hT_p hT_1,
      t.property (T 1) hT_W p (i, 1) hT_p hT_1, h1]

/-- Exact transition unit `c_div.transitionOn (i, 1) (i, 2) = u_i^d` on any subopen of
`D(h_i) ⊓ U_{(i, 2)}`. -/
theorem weierstrassDivCocycle_transition_12 (d n : ℤ) (i : Fin 3)
    {V : (weierstrassCY3 k hf hg).Opens}
    (h1 : V ≤ weierstrassDivCover k hf hg (i, 1))
    (h2 : V ≤ weierstrassDivCover k hf hg (i, 2)) :
    ((weierstrassDivCocycle k hf hg d n).transitionOn (i, 1) (i, 2) h1 h2 :
        Γ(weierstrassCY3 k hf hg, V)) =
      ((Units.map (sectionRestrict (weierstrassCY3 k hf hg) (le_inf h1 h2)).toMonoidHom
        (secUOverlapUnit k hf hg i (i, 2) (by dsimp; decide))) ^ d :
          (Γ(weierstrassCY3 k hf hg, V))ˣ).val := by
  have hsig : (weierstrassSigmaCocycle k hf hg).transitionOn (i, 1) (i, 2) h1 h2 =
      Units.map (sectionRestrict (weierstrassCY3 k hf hg) (le_inf h1 h2)).toMonoidHom
        (secUOverlapUnit k hf hg i (i, 2) (by dsimp; decide)) := by
    apply Units.ext
    simp [UnitCocycle.transitionOn, weierstrassSigmaCocycle, weierstrassSigmaTransition]
  have hbase : (weierstrassBaseDivCocycle k hf hg).transitionOn (i, 1) (i, 2) h1 h2 = 1 := by
    have h1' : V ≤ weierstrassPiP2 k 3 hf hg ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i :=
      h1.trans (weierstrassDivCover_le_pi_coordinateOpen k hf hg (i, 1))
    change Units.map _ (Units.map _ _) = 1
    rw [UnitCocycle.units_map_sectionRestrict_comp]
    exact ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).pullbackCocycle
      (weierstrassPiP2 k 3 hf hg) (fun _ => rfl)).transitionOn_self i h1'
  dsimp only [weierstrassDivCocycle, UnitCocycle.transitionOn]
  simp only [UnitCocycle.mul_transition, UnitCocycle.zpow_transition, map_mul, map_zpow]
  change ((weierstrassSigmaCocycle k hf hg).transitionOn (i, 1) (i, 2) h1 h2 ^ d *
    (weierstrassBaseDivCocycle k hf hg).transitionOn (i, 1) (i, 2) h1 h2 ^ (-n)).val = _
  rw [hsig, hbase, one_zpow, mul_one]

/-- Construct a section of `weierstrassDivCocycle d n` over any `W ≤ π⁻¹(U_i)` from a pair
`(s2, s1)` on `W ⊓ U_{(i, 2)}` and `W ⊓ D(h_i)` satisfying `s1 = u_i^d * s2` on the overlap. -/
private def mkDivT (i : Fin 3) (W : (weierstrassCY3 k hf hg).Opens)
    (p : Fin 3 × Fin 4) (r : Fin 2) : (weierstrassCY3 k hf hg).Opens :=
  if r = 0 then (W ⊓ weierstrassDivCover k hf hg p) ⊓ weierstrassDivCover k hf hg (i, 2)
  else (W ⊓ weierstrassDivCover k hf hg p) ⊓ weierstrassDivCover k hf hg (i, 1)

private theorem mkDivT_cov (i : Fin 3) {W : (weierstrassCY3 k hf hg).Opens}
    (hW : W ≤ weierstrassPiP2 k 3 hf hg ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i)
    (p : Fin 3 × Fin 4) :
    W ⊓ weierstrassDivCover k hf hg p ≤ ⨆ r : Fin 2, mkDivT k hf hg i W p r := by
  intro x hx
  rcases pi_preimage_coordinateOpen_le_sup k hf hg i (hW hx.1) with hx2 | hx1
  · exact Opens.mem_iSup.mpr ⟨0, ⟨hx, hx2⟩⟩
  · exact Opens.mem_iSup.mpr ⟨1, ⟨hx, hx1⟩⟩

private def mkDivPiece (d : ℕ) (n : ℤ) (i : Fin 3) {W : (weierstrassCY3 k hf hg).Opens}
    (s2 : Γ(weierstrassCY3 k hf hg, W ⊓ weierstrassDivCover k hf hg (i, 2)))
    (s1 : Γ(weierstrassCY3 k hf hg, W ⊓ weierstrassDivCover k hf hg (i, 1)))
    (p : Fin 3 × Fin 4) (r : Fin 2) : Γ(weierstrassCY3 k hf hg, mkDivT k hf hg i W p r) :=
  let c := weierstrassDivCocycle k hf hg (d : ℤ) n
  if h : r = 0 then
    (c.transitionOn p (i, 2)
      (by rw [mkDivT, ite_eq_left h]; exact inf_le_left.trans inf_le_right)
      (by rw [mkDivT, ite_eq_left h]; exact inf_le_right)).val *
      sectionRestrict (weierstrassCY3 k hf hg)
        (by rw [mkDivT, ite_eq_left h]; exact le_inf (inf_le_left.trans inf_le_left) inf_le_right)
        s2
  else
    (c.transitionOn p (i, 1)
      (by rw [mkDivT, ite_eq_right h]; exact inf_le_left.trans inf_le_right)
      (by rw [mkDivT, ite_eq_right h]; exact inf_le_right)).val *
      sectionRestrict (weierstrassCY3 k hf hg)
        (by rw [mkDivT, ite_eq_right h]; exact le_inf (inf_le_left.trans inf_le_left) inf_le_right)
        s1

private theorem mkDivPiece_compat (d : ℕ) (n : ℤ) (i : Fin 3) {W : (weierstrassCY3 k hf hg).Opens}
    (s2 : Γ(weierstrassCY3 k hf hg, W ⊓ weierstrassDivCover k hf hg (i, 2)))
    (s1 : Γ(weierstrassCY3 k hf hg, W ⊓ weierstrassDivCover k hf hg (i, 1)))
    (hmatch : sectionRestrict (weierstrassCY3 k hf hg)
        (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
          (W ⊓ weierstrassDivCover k hf hg (i, 2)) ⊓ weierstrassDivCover k hf hg (i, 1) ≤
            W ⊓ weierstrassDivCover k hf hg (i, 1)) s1 =
      sectionRestrict (weierstrassCY3 k hf hg)
        (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
          (W ⊓ weierstrassDivCover k hf hg (i, 2)) ⊓ weierstrassDivCover k hf hg (i, 1) ≤
            weierstrassDivCover k hf hg (i, 2) ⊓ weierstrassDivCover k hf hg (i, 1))
        (sectionRestrict (weierstrassCY3 k hf hg) inf_le_right (secUOnDiv k hf hg i)) ^ d *
      sectionRestrict (weierstrassCY3 k hf hg) inf_le_left s2)
    (p : Fin 3 × Fin 4) :
    TopCat.Presheaf.IsCompatible (weierstrassCY3 k hf hg).presheaf
      (mkDivT k hf hg i W p) (mkDivPiece k hf hg d n i s2 s1 p) := by
  let c := weierstrassDivCocycle k hf hg (d : ℤ) n
  intro r₁ r₂
  fin_cases r₁ <;> fin_cases r₂
  · rfl
  · let V := mkDivT k hf hg i W p 0 ⊓ mkDivT k hf hg i W p 1
    have hVp : V ≤ weierstrassDivCover k hf hg p := inf_le_left.trans (inf_le_left.trans inf_le_right)
    have hV2 : V ≤ weierstrassDivCover k hf hg (i, 2) := inf_le_left.trans inf_le_right
    have hV1 : V ≤ weierstrassDivCover k hf hg (i, 1) := inf_le_right.trans inf_le_right
    have hVW : V ≤ W := inf_le_left.trans (inf_le_left.trans inf_le_left)
    have hV21 : V ≤ (W ⊓ weierstrassDivCover k hf hg (i, 2)) ⊓ weierstrassDivCover k hf hg (i, 1) :=
      le_inf (le_inf hVW hV2) hV1
    have hm : sectionRestrict (weierstrassCY3 k hf hg) (le_inf hVW hV1) s1 =
        sectionRestrict (weierstrassCY3 k hf hg) hV1 (secUOnDiv k hf hg i) ^ d *
          sectionRestrict (weierstrassCY3 k hf hg) (le_inf hVW hV2) s2 := by
      simpa only [map_mul, map_pow, sectionRestrict_comp] using
        congrArg (sectionRestrict (weierstrassCY3 k hf hg) hV21) hmatch
    have htr12 : (c.transitionOn (i, 1) (i, 2) hV1 hV2).val =
        sectionRestrict (weierstrassCY3 k hf hg) hV1 (secUOnDiv k hf hg i) ^ d := by
      rw [weierstrassDivCocycle_transition_12 k hf hg (d : ℤ) n i hV1 hV2, zpow_natCast]
      change sectionRestrict (weierstrassCY3 k hf hg) _
        (sectionRestrict (weierstrassCY3 k hf hg) inf_le_left (secUOnDiv k hf hg i)) ^ d = _
      rw [sectionRestrict_comp]
    change sectionRestrict (weierstrassCY3 k hf hg) inf_le_left (mkDivPiece k hf hg d n i s2 s1 p 0) =
      sectionRestrict (weierstrassCY3 k hf hg) inf_le_right (mkDivPiece k hf hg d n i s2 s1 p 1)
    simp only [mkDivPiece, ↓reduceDIte, show (1 : Fin 2) ≠ 0 by decide, map_mul,
      UnitCocycle.sectionRestrict_transitionOn, sectionRestrict_comp]
    rw [hm, ← htr12, ← mul_assoc]
    have hcoc := congrArg Units.val (c.transitionOn_cocycle p (i, 1) (i, 2) hVp hV1 hV2)
    rw [Units.val_mul] at hcoc
    rw [hcoc]
  · let V := mkDivT k hf hg i W p 1 ⊓ mkDivT k hf hg i W p 0
    have hVp : V ≤ weierstrassDivCover k hf hg p := inf_le_left.trans (inf_le_left.trans inf_le_right)
    have hV1 : V ≤ weierstrassDivCover k hf hg (i, 1) := inf_le_left.trans inf_le_right
    have hV2 : V ≤ weierstrassDivCover k hf hg (i, 2) := inf_le_right.trans inf_le_right
    have hVW : V ≤ W := inf_le_left.trans (inf_le_left.trans inf_le_left)
    have hV21 : V ≤ (W ⊓ weierstrassDivCover k hf hg (i, 2)) ⊓ weierstrassDivCover k hf hg (i, 1) :=
      le_inf (le_inf hVW hV2) hV1
    have hm : sectionRestrict (weierstrassCY3 k hf hg) (le_inf hVW hV1) s1 =
        sectionRestrict (weierstrassCY3 k hf hg) hV1 (secUOnDiv k hf hg i) ^ d *
          sectionRestrict (weierstrassCY3 k hf hg) (le_inf hVW hV2) s2 := by
      simpa only [map_mul, map_pow, sectionRestrict_comp] using
        congrArg (sectionRestrict (weierstrassCY3 k hf hg) hV21) hmatch
    have htr12 : (c.transitionOn (i, 1) (i, 2) hV1 hV2).val =
        sectionRestrict (weierstrassCY3 k hf hg) hV1 (secUOnDiv k hf hg i) ^ d := by
      rw [weierstrassDivCocycle_transition_12 k hf hg (d : ℤ) n i hV1 hV2, zpow_natCast]
      change sectionRestrict (weierstrassCY3 k hf hg) _
        (sectionRestrict (weierstrassCY3 k hf hg) inf_le_left (secUOnDiv k hf hg i)) ^ d = _
      rw [sectionRestrict_comp]
    change sectionRestrict (weierstrassCY3 k hf hg) inf_le_left (mkDivPiece k hf hg d n i s2 s1 p 1) =
      sectionRestrict (weierstrassCY3 k hf hg) inf_le_right (mkDivPiece k hf hg d n i s2 s1 p 0)
    simp only [mkDivPiece, ↓reduceDIte, show (1 : Fin 2) ≠ 0 by decide, map_mul,
      UnitCocycle.sectionRestrict_transitionOn, sectionRestrict_comp]
    rw [hm, ← htr12, ← mul_assoc]
    have hcoc := congrArg Units.val (c.transitionOn_cocycle p (i, 1) (i, 2) hVp hV1 hV2)
    rw [Units.val_mul] at hcoc
    rw [← hcoc]
  · rfl

def mkWeierstrassDivSection (d : ℕ) (n : ℤ) (i : Fin 3)
    {W : (weierstrassCY3 k hf hg).Opens}
    (hW : W ≤ weierstrassPiP2 k 3 hf hg ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i)
    (s2 : Γ(weierstrassCY3 k hf hg, W ⊓ weierstrassDivCover k hf hg (i, 2)))
    (s1 : Γ(weierstrassCY3 k hf hg, W ⊓ weierstrassDivCover k hf hg (i, 1)))
    (hmatch : sectionRestrict (weierstrassCY3 k hf hg)
        (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
          (W ⊓ weierstrassDivCover k hf hg (i, 2)) ⊓ weierstrassDivCover k hf hg (i, 1) ≤
            W ⊓ weierstrassDivCover k hf hg (i, 1)) s1 =
      sectionRestrict (weierstrassCY3 k hf hg)
        (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
          (W ⊓ weierstrassDivCover k hf hg (i, 2)) ⊓ weierstrassDivCover k hf hg (i, 1) ≤
            weierstrassDivCover k hf hg (i, 2) ⊓ weierstrassDivCover k hf hg (i, 1))
        (sectionRestrict (weierstrassCY3 k hf hg) inf_le_right (secUOnDiv k hf hg i)) ^ d *
      sectionRestrict (weierstrassCY3 k hf hg) inf_le_left s2) :
    (weierstrassDivCocycle k hf hg (d : ℤ) n).Sections W := by
  let X := weierstrassCY3 k hf hg
  let c := weierstrassDivCocycle k hf hg (d : ℤ) n
  let s (p : Fin 3 × Fin 4) : Γ(X, W ⊓ weierstrassDivCover k hf hg p) :=
    (X.sheaf.existsUnique_gluing' (mkDivT k hf hg i W p) (W ⊓ weierstrassDivCover k hf hg p)
      (fun r => homOfLE (by fin_cases r <;> exact inf_le_left))
      (mkDivT_cov k hf hg i hW p) (mkDivPiece k hf hg d n i s2 s1 p)
      (mkDivPiece_compat k hf hg d n i s2 s1 hmatch p)).choose
  have hs_spec (p : Fin 3 × Fin 4) (r : Fin 2) :
      sectionRestrict X (by fin_cases r <;> exact inf_le_left : mkDivT k hf hg i W p r ≤ _) (s p) =
        mkDivPiece k hf hg d n i s2 s1 p r :=
    (X.sheaf.existsUnique_gluing' (mkDivT k hf hg i W p) (W ⊓ weierstrassDivCover k hf hg p)
      (fun r => homOfLE (by fin_cases r <;> exact inf_le_left))
      (mkDivT_cov k hf hg i hW p) (mkDivPiece k hf hg d n i s2 s1 p)
      (mkDivPiece_compat k hf hg d n i s2 s1 hmatch p)).choose_spec.1 r
  refine ⟨s, ?_⟩
  intro V hVW p q hp hq
  let TV (r : Fin 2) : X.Opens :=
    if r = 0 then V ⊓ weierstrassDivCover k hf hg (i, 2)
    else V ⊓ weierstrassDivCover k hf hg (i, 1)
  have hTVcov : V ≤ ⨆ r : Fin 2, TV r := by
    intro x hx
    rcases pi_preimage_coordinateOpen_le_sup k hf hg i (hW (hVW hx)) with hx2 | hx1
    · exact Opens.mem_iSup.mpr ⟨0, ⟨hx, hx2⟩⟩
    · exact Opens.mem_iSup.mpr ⟨1, ⟨hx, hx1⟩⟩
  apply X.sheaf.eq_of_locally_eq' TV V (fun r => homOfLE (by fin_cases r <;> exact inf_le_left)) hTVcov
  intro r
  fin_cases r
  · have hsubp : TV 0 ≤ mkDivT k hf hg i W p 0 :=
      le_inf (le_inf (inf_le_left.trans hVW) (inf_le_left.trans hp)) inf_le_right
    have hsubq : TV 0 ≤ mkDivT k hf hg i W q 0 :=
      le_inf (le_inf (inf_le_left.trans hVW) (inf_le_left.trans hq)) inf_le_right
    change sectionRestrict X inf_le_left (sectionRestrict X (le_inf hVW hp) (s p)) =
      sectionRestrict X inf_le_left ((c.transitionOn p q hp hq).val * sectionRestrict X (le_inf hVW hq) (s q))
    rw [map_mul, UnitCocycle.sectionRestrict_transitionOn, sectionRestrict_comp, sectionRestrict_comp]
    have hL := congrArg (sectionRestrict X hsubp) (hs_spec p 0)
    have hR := congrArg (sectionRestrict X hsubq) (hs_spec q 0)
    simp only [sectionRestrict_comp, mkDivPiece, ↓reduceDIte, map_mul,
      UnitCocycle.sectionRestrict_transitionOn] at hL hR
    rw [hL, hR, ← mul_assoc]
    have hcoc := congrArg Units.val (c.transitionOn_cocycle p q (i, 2)
      (inf_le_left.trans hp) (inf_le_left.trans hq) inf_le_right)
    rw [Units.val_mul] at hcoc
    rw [hcoc]
    simp only [X, sectionRestrict_comp]
    rfl
  · have hsubp : TV 1 ≤ mkDivT k hf hg i W p 1 :=
      le_inf (le_inf (inf_le_left.trans hVW) (inf_le_left.trans hp)) inf_le_right
    have hsubq : TV 1 ≤ mkDivT k hf hg i W q 1 :=
      le_inf (le_inf (inf_le_left.trans hVW) (inf_le_left.trans hq)) inf_le_right
    change sectionRestrict X inf_le_left (sectionRestrict X (le_inf hVW hp) (s p)) =
      sectionRestrict X inf_le_left ((c.transitionOn p q hp hq).val * sectionRestrict X (le_inf hVW hq) (s q))
    rw [map_mul, UnitCocycle.sectionRestrict_transitionOn, sectionRestrict_comp, sectionRestrict_comp]
    have hL := congrArg (sectionRestrict X hsubp) (hs_spec p 1)
    have hR := congrArg (sectionRestrict X hsubq) (hs_spec q 1)
    simp only [sectionRestrict_comp, mkDivPiece, show (1 : Fin 2) ≠ 0 by decide, ↓reduceDIte, map_mul,
      UnitCocycle.sectionRestrict_transitionOn] at hL hR
    rw [hL, hR, ← mul_assoc]
    have hcoc := congrArg Units.val (c.transitionOn_cocycle p q (i, 1)
      (inf_le_left.trans hp) (inf_le_left.trans hq) inf_le_right)
    rw [Units.val_mul] at hcoc
    rw [hcoc]
    simp only [X, sectionRestrict_comp]
    rfl

private theorem mkWeierstrassDivSection_val_two (d : ℕ) (n : ℤ) (i : Fin 3)
    {W : (weierstrassCY3 k hf hg).Opens}
    (hW : W ≤ weierstrassPiP2 k 3 hf hg ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i)
    (s2 : Γ(weierstrassCY3 k hf hg, W ⊓ weierstrassDivCover k hf hg (i, 2)))
    (s1 : Γ(weierstrassCY3 k hf hg, W ⊓ weierstrassDivCover k hf hg (i, 1)))
    (hmatch) :
    (mkWeierstrassDivSection k hf hg d n i hW s2 s1 hmatch).val (i, 2) = s2 := by
  let X := weierstrassCY3 k hf hg
  let c := weierstrassDivCocycle k hf hg (d : ℤ) n
  let T := mkDivT k hf hg i W (i, 2)
  have hcov : W ⊓ weierstrassDivCover k hf hg (i, 2) ≤ ⨆ r : Fin 2, T r :=
    mkDivT_cov k hf hg i hW (i, 2)
  dsimp only [mkWeierstrassDivSection]
  apply X.sheaf.eq_of_locally_eq' T _ (fun r => homOfLE (by fin_cases r <;> exact inf_le_left)) hcov
  intro r
  have hspec : sectionRestrict X (by fin_cases r <;> exact inf_le_left : T r ≤ _)
      ((X.sheaf.existsUnique_gluing' (mkDivT k hf hg i W (i, 2))
        (W ⊓ weierstrassDivCover k hf hg (i, 2))
        (fun r => homOfLE (by fin_cases r <;> exact inf_le_left))
        (mkDivT_cov k hf hg i hW (i, 2)) (mkDivPiece k hf hg d n i s2 s1 (i, 2))
        (mkDivPiece_compat k hf hg d n i s2 s1 hmatch (i, 2))).choose) =
      mkDivPiece k hf hg d n i s2 s1 (i, 2) r :=
    (X.sheaf.existsUnique_gluing' (mkDivT k hf hg i W (i, 2))
      (W ⊓ weierstrassDivCover k hf hg (i, 2))
      (fun r => homOfLE (by fin_cases r <;> exact inf_le_left))
      (mkDivT_cov k hf hg i hW (i, 2)) (mkDivPiece k hf hg d n i s2 s1 (i, 2))
      (mkDivPiece_compat k hf hg d n i s2 s1 hmatch (i, 2))).choose_spec.1 r
  fin_cases r
  · refine hspec.trans ?_
    simp only [mkDivPiece, Fin.zero_eta, ↓reduceDIte, UnitCocycle.transitionOn_self,
      Units.val_one, one_mul]
    rfl
  · refine hspec.trans ?_
    simp only [mkDivPiece, Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceDIte]
    have hV2 : (W ⊓ weierstrassDivCover k hf hg (i, 2)) ⊓ weierstrassDivCover k hf hg (i, 1) ≤
        weierstrassDivCover k hf hg (i, 2) := inf_le_left.trans inf_le_right
    have hV1 : (W ⊓ weierstrassDivCover k hf hg (i, 2)) ⊓ weierstrassDivCover k hf hg (i, 1) ≤
        weierstrassDivCover k hf hg (i, 1) := inf_le_right
    have h12 := weierstrassDivCocycle_transition_12 k hf hg (d : ℤ) n i hV1 hV2
    have hcoc := c.transitionOn_cocycle (i, 2) (i, 1) (i, 2) hV2 hV1 hV2
    rw [UnitCocycle.transitionOn_self] at hcoc
    have hinv : (c.transitionOn (i, 2) (i, 1) hV2 hV1).val *
        (c.transitionOn (i, 1) (i, 2) hV1 hV2).val = 1 := congrArg Units.val hcoc
    have h12' : (c.transitionOn (i, 1) (i, 2) hV1 hV2).val =
        sectionRestrict (weierstrassCY3 k hf hg) hV1 (secUOnDiv k hf hg i) ^ d := by
      rw [h12, zpow_natCast]
      change sectionRestrict (weierstrassCY3 k hf hg) _
        (sectionRestrict (weierstrassCY3 k hf hg) inf_le_left (secUOnDiv k hf hg i)) ^ d = _
      rw [sectionRestrict_comp]
    have hm : sectionRestrict (weierstrassCY3 k hf hg)
          (le_inf (inf_le_left.trans inf_le_left) inf_le_right) s1 =
        sectionRestrict (weierstrassCY3 k hf hg) hV1 (secUOnDiv k hf hg i) ^ d *
          sectionRestrict (weierstrassCY3 k hf hg) inf_le_left s2 := by
      simpa only [map_mul, map_pow, sectionRestrict_comp] using hmatch
    have hgoal : (c.transitionOn (i, 2) (i, 1) hV2 hV1).val *
        sectionRestrict (weierstrassCY3 k hf hg)
          (le_inf (inf_le_left.trans inf_le_left) inf_le_right) s1 =
      sectionRestrict (weierstrassCY3 k hf hg) inf_le_left s2 := by
      rw [hm, ← h12', ← mul_assoc, hinv, one_mul]
    exact hgoal

private theorem mkWeierstrassDivSection_val_one (d : ℕ) (n : ℤ) (i : Fin 3)
    {W : (weierstrassCY3 k hf hg).Opens}
    (hW : W ≤ weierstrassPiP2 k 3 hf hg ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i)
    (s2 : Γ(weierstrassCY3 k hf hg, W ⊓ weierstrassDivCover k hf hg (i, 2)))
    (s1 : Γ(weierstrassCY3 k hf hg, W ⊓ weierstrassDivCover k hf hg (i, 1)))
    (hmatch) :
    (mkWeierstrassDivSection k hf hg d n i hW s2 s1 hmatch).val (i, 1) = s1 := by
  let X := weierstrassCY3 k hf hg
  let c := weierstrassDivCocycle k hf hg (d : ℤ) n
  let T := mkDivT k hf hg i W (i, 1)
  have hcov : W ⊓ weierstrassDivCover k hf hg (i, 1) ≤ ⨆ r : Fin 2, T r :=
    mkDivT_cov k hf hg i hW (i, 1)
  dsimp only [mkWeierstrassDivSection]
  apply X.sheaf.eq_of_locally_eq' T _ (fun r => homOfLE (by fin_cases r <;> exact inf_le_left)) hcov
  intro r
  have hspec : sectionRestrict X (by fin_cases r <;> exact inf_le_left : T r ≤ _)
      ((X.sheaf.existsUnique_gluing' (mkDivT k hf hg i W (i, 1))
        (W ⊓ weierstrassDivCover k hf hg (i, 1))
        (fun r => homOfLE (by fin_cases r <;> exact inf_le_left))
        (mkDivT_cov k hf hg i hW (i, 1)) (mkDivPiece k hf hg d n i s2 s1 (i, 1))
        (mkDivPiece_compat k hf hg d n i s2 s1 hmatch (i, 1))).choose) =
      mkDivPiece k hf hg d n i s2 s1 (i, 1) r :=
    (X.sheaf.existsUnique_gluing' (mkDivT k hf hg i W (i, 1))
      (W ⊓ weierstrassDivCover k hf hg (i, 1))
      (fun r => homOfLE (by fin_cases r <;> exact inf_le_left))
      (mkDivT_cov k hf hg i hW (i, 1)) (mkDivPiece k hf hg d n i s2 s1 (i, 1))
      (mkDivPiece_compat k hf hg d n i s2 s1 hmatch (i, 1))).choose_spec.1 r
  fin_cases r
  · refine hspec.trans ?_
    simp only [mkDivPiece, Fin.zero_eta, ↓reduceDIte]
    have hV1 : (W ⊓ weierstrassDivCover k hf hg (i, 1)) ⊓ weierstrassDivCover k hf hg (i, 2) ≤
        weierstrassDivCover k hf hg (i, 1) := inf_le_left.trans inf_le_right
    have hV2 : (W ⊓ weierstrassDivCover k hf hg (i, 1)) ⊓ weierstrassDivCover k hf hg (i, 2) ≤
        weierstrassDivCover k hf hg (i, 2) := inf_le_right
    have hV21 : (W ⊓ weierstrassDivCover k hf hg (i, 1)) ⊓ weierstrassDivCover k hf hg (i, 2) ≤
        (W ⊓ weierstrassDivCover k hf hg (i, 2)) ⊓ weierstrassDivCover k hf hg (i, 1) :=
      le_inf (le_inf (inf_le_left.trans inf_le_left) hV2) hV1
    have h12 : (c.transitionOn (i, 1) (i, 2) hV1 hV2).val =
        sectionRestrict (weierstrassCY3 k hf hg) hV1 (secUOnDiv k hf hg i) ^ d := by
      rw [weierstrassDivCocycle_transition_12 k hf hg (d : ℤ) n i hV1 hV2, zpow_natCast]
      change sectionRestrict (weierstrassCY3 k hf hg) _
        (sectionRestrict (weierstrassCY3 k hf hg) inf_le_left (secUOnDiv k hf hg i)) ^ d = _
      rw [sectionRestrict_comp]
    have hm : sectionRestrict (weierstrassCY3 k hf hg)
          (le_inf (inf_le_left.trans inf_le_left) hV1) s1 =
        sectionRestrict (weierstrassCY3 k hf hg) hV1 (secUOnDiv k hf hg i) ^ d *
          sectionRestrict (weierstrassCY3 k hf hg)
            (le_inf (inf_le_left.trans inf_le_left) hV2) s2 := by
      simpa only [map_mul, map_pow, sectionRestrict_comp] using
        congrArg (sectionRestrict (weierstrassCY3 k hf hg) hV21) hmatch
    change (c.transitionOn (i, 1) (i, 2) hV1 hV2).val *
        sectionRestrict (weierstrassCY3 k hf hg)
          (le_inf (inf_le_left.trans inf_le_left) hV2) s2 =
      sectionRestrict (weierstrassCY3 k hf hg) inf_le_left s1
    rw [h12, ← hm]
  · refine hspec.trans ?_
    simp only [mkDivPiece, Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceDIte,
      UnitCocycle.transitionOn_self, Units.val_one, one_mul]
    rfl

/-! ### Principal opens on chart `(i, 2)` and coordinate sections -/

private def affChartι (i : Fin 3) :
    Spec (CommRingCat.of (affChartRing k f g i)) ⟶ weierstrassCY3 k hf hg :=
  (weierstrassGlue k 3 hf hg).ι (i, 2)

private instance affChartι_isOpenImmersion (i : Fin 3) :
    IsOpenImmersion (affChartι k hf hg i) :=
  weierstrassGlue_ι_isOpenImmersion k hf hg (i, 2)

/-- Principal open immersion `Spec (affChartRing i)[1/r] ⟶ weierstrassCY3 k hf hg`. -/
def affLocMap (i : Fin 3) (r : affChartRing k f g i) :
    Spec (CommRingCat.of (Localization.Away r)) ⟶ weierstrassCY3 k hf hg :=
  Spec.map (CommRingCat.ofHom (algebraMap (affChartRing k f g i) (Localization.Away r))) ≫
    affChartι k hf hg i

instance affLocMap_isOpenImmersion (i : Fin 3) (r : affChartRing k f g i) :
    IsOpenImmersion (affLocMap k hf hg i r) :=
  @specMap_away_isOpenImmersion' _ _ _ r _ (affChartι_isOpenImmersion k hf hg i)

/-- The principal open `D(r) ⊆ U_{(i, 2)}` inside `weierstrassCY3 k hf hg`. -/
def affOpen (i : Fin 3) (r : affChartRing k f g i) : (weierstrassCY3 k hf hg).Opens :=
  (affLocMap k hf hg i r).opensRange

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem mem_affOpen_iff (i : Fin 3) (r : affChartRing k f g i) (x : weierstrassCY3 k hf hg) :
    x ∈ affOpen k hf hg i r ↔
      ∃ y : PrimeSpectrum (affChartRing k f g i),
        (weierstrassGlue k 3 hf hg).ι (i, 2) y = x ∧ r ∉ y.asIdeal := by
  constructor
  · rintro ⟨z, hz⟩
    let y : PrimeSpectrum (affChartRing k f g i) :=
      PrimeSpectrum.comap (algebraMap (affChartRing k f g i) (Localization.Away r)) z
    refine ⟨y, hz, ?_⟩
    have hmem : y ∈ (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum (affChartRing k f g i))) := by
      rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
      exact ⟨z, rfl⟩
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hmem
  · rintro ⟨y, hy, hr⟩
    have hmem : y ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (affChartRing k f g i) (Localization.Away r))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
      exact (PrimeSpectrum.mem_basicOpen _ _).mpr hr
    obtain ⟨z, hz⟩ := hmem
    refine ⟨z, ?_⟩
    change (Spec.map (CommRingCat.ofHom
      (algebraMap (affChartRing k f g i) (Localization.Away r))) ≫
      affChartι k hf hg i) z = x
    rw [Scheme.Hom.comp_apply]
    have hz' : Spec.map (CommRingCat.ofHom
      (algebraMap (affChartRing k f g i) (Localization.Away r))) z = y := hz
    rw [hz']
    exact hy

theorem affOverlap_eq_affOpen (i j : Fin 3) :
    affOpen k hf hg i
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (bundleElem k (i, 2) (j, 2))) =
      weierstrassDivCover k hf hg (i, 2) ⊓ weierstrassDivCover k hf hg (j, 2) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, rfl, h⟩ := (mem_affOpen_iff k hf hg i _ x).mp hx
    exact ⟨⟨y, rfl⟩, (mem_weierstrassU9_iff' k hf hg (j, 2) (i, 2) y).mpr h⟩
  · rintro ⟨hi, hj⟩
    obtain ⟨y, rfl⟩ : ∃ y : PrimeSpectrum (affChartRing k f g i),
        (weierstrassGlue k 3 hf hg).ι (i, 2) y = x := hi
    exact (mem_affOpen_iff k hf hg i _ _).mpr
      ⟨y, rfl, (mem_weierstrassU9_iff' k hf hg (j, 2) (i, 2) y).mp hj⟩

theorem pi_preimage_p2Open_inf_u2 (i : Fin 3) (a : MvPolynomial (Fin 2) k) :
    weierstrassPiP2 k 3 hf hg ⁻¹ᵁ p2Open k i a ⊓ weierstrassDivCover k hf hg (i, 2) =
      affOpen k hf hg i (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k a)) := by
  ext x
  constructor
  · rintro ⟨hpi, h2⟩
    obtain ⟨y, rfl⟩ : ∃ y : PrimeSpectrum (affChartRing k f g i),
        (weierstrassGlue k 3 hf hg).ι (i, 2) y = x := h2
    refine (mem_affOpen_iff k hf hg i _ _).mpr ⟨y, rfl, ?_⟩
    change ((weierstrassGlue k 3 hf hg).ι (i, 2) ≫ weierstrassPiP2 k 3 hf hg) y ∈ p2Open k i a at hpi
    rw [weierstrassGlue_ι_pi_p2] at hpi
    obtain ⟨y', hy', ha'⟩ := (mem_p2Open_iff k i a _).mp hpi
    have hy_eq : y' = Spec.map (CommRingCat.ofHom
        ((Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))).comp (baseIncl k))) y :=
      (p2ChartMap k i).isOpenEmbedding.injective hy'
    subst hy_eq
    exact ha'
  · intro hx
    obtain ⟨y, rfl, ha⟩ := (mem_affOpen_iff k hf hg i _ x).mp hx
    refine ⟨?_, ⟨y, rfl⟩⟩
    change ((weierstrassGlue k 3 hf hg).ι (i, 2) ≫ weierstrassPiP2 k 3 hf hg) y ∈ p2Open k i a
    rw [weierstrassGlue_ι_pi_p2]
    exact (mem_p2Open_iff k i a _).mpr ⟨_, rfl, ha⟩

theorem pi_preimage_p2Open_inf_secH (i : Fin 3) (a : MvPolynomial (Fin 2) k) :
    weierstrassPiP2 k 3 hf hg ⁻¹ᵁ p2Open k i a ⊓ weierstrassDivCover k hf hg (i, 1) =
      secOpen k hf hg i
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k a) * secH k f g i) := by
  ext x
  constructor
  · rintro ⟨hpi, h1⟩
    obtain ⟨y, rfl, hh⟩ := (mem_secOpen_iff k hf hg i _ x).mp h1
    change ((weierstrassGlue k 3 hf hg).ι (i, 1) ≫ weierstrassPiP2 k 3 hf hg) y ∈ p2Open k i a at hpi
    rw [weierstrassGlue_ι_pi_p2] at hpi
    obtain ⟨y', hy', ha'⟩ := (mem_p2Open_iff k i a _).mp hpi
    have hy_eq : y' = Spec.map (CommRingCat.ofHom
        ((Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))).comp (baseIncl k))) y :=
      (p2ChartMap k i).isOpenEmbedding.injective hy'
    subst hy_eq
    exact (mem_secOpen_iff k hf hg i _ _).mpr
      ⟨y, rfl, fun hm => (y.isPrime.mem_or_mem hm).elim ha' hh⟩
  · intro hx
    obtain ⟨y, rfl, hm⟩ := (mem_secOpen_iff k hf hg i _ x).mp hx
    have ha : Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k a) ∉ y.asIdeal :=
      fun h => hm (y.asIdeal.mul_mem_right _ h)
    have hh : secH k f g i ∉ y.asIdeal :=
      fun h => hm (y.asIdeal.mul_mem_left _ h)
    refine ⟨?_, (mem_secOpen_iff k hf hg i _ _).mpr ⟨y, rfl, hh⟩⟩
    change ((weierstrassGlue k 3 hf hg).ι (i, 1) ≫ weierstrassPiP2 k 3 hf hg) y ∈ p2Open k i a
    rw [weierstrassGlue_ι_pi_p2]
    exact (mem_p2Open_iff k i a _).mpr ⟨_, rfl, ha⟩

theorem pi_preimage_p2Open_inf_secH_inf_u2 (i : Fin 3) (a : MvPolynomial (Fin 2) k) :
    (weierstrassPiP2 k 3 hf hg ⁻¹ᵁ p2Open k i a ⊓ weierstrassDivCover k hf hg (i, 2)) ⊓
        weierstrassDivCover k hf hg (i, 1) =
      secOpen k hf hg i
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k a) *
          secH k f g i * secV k f g i) := by
  ext x
  constructor
  · rintro ⟨⟨hpi, h2⟩, h1⟩
    have hm1 : x ∈ weierstrassPiP2 k 3 hf hg ⁻¹ᵁ p2Open k i a ⊓ weierstrassDivCover k hf hg (i, 1) :=
      ⟨hpi, h1⟩
    rw [pi_preimage_p2Open_inf_secH] at hm1
    obtain ⟨y, rfl, hah⟩ := (mem_secOpen_iff k hf hg i _ x).mp hm1
    have hv : secV k f g i ∉ y.asIdeal := by
      have hv' := (mem_weierstrassU9_iff' k hf hg (i, 2) (i, 1) y).mp h2
      simpa [bundleElem, baseElem_self, fiberElem_1_2_eq, secV] using hv'
    exact (mem_secOpen_iff k hf hg i _ _).mpr ⟨y, rfl, fun hm => (y.isPrime.mem_or_mem hm).elim hah hv⟩
  · intro hx
    obtain ⟨y, rfl, hm⟩ := (mem_secOpen_iff k hf hg i _ x).mp hx
    have hah : Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k a) * secH k f g i ∉
        y.asIdeal := fun h => hm (y.asIdeal.mul_mem_right _ h)
    have hv : secV k f g i ∉ y.asIdeal := fun h => hm (y.asIdeal.mul_mem_left _ h)
    have hm1 : (weierstrassGlue k 3 hf hg).ι (i, 1) y ∈
        weierstrassPiP2 k 3 hf hg ⁻¹ᵁ p2Open k i a ⊓ weierstrassDivCover k hf hg (i, 1) := by
      rw [pi_preimage_p2Open_inf_secH]
      exact (mem_secOpen_iff k hf hg i _ _).mpr ⟨y, rfl, hah⟩
    have hm2 : (weierstrassGlue k 3 hf hg).ι (i, 1) y ∈ weierstrassDivCover k hf hg (i, 2) := by
      rw [weierstrassDivCover, mem_weierstrassU9_iff']
      simpa [bundleElem, baseElem_self, fiberElem_1_2_eq, secV] using hv
    exact ⟨⟨hm1.1, hm2⟩, hm1.2⟩

/-- Coordinate section `x_i ∈ Γ(X, U_{(i, 2)})`. -/
def affCoordXOnU2 (i : Fin 3) : Γ(weierstrassCY3 k hf hg, weierstrassDivCover k hf hg (i, 2)) :=
  (openImmersionSecIso (affChartι k hf hg i)).inv.hom (affCoordX k f g i)

/-- Coordinate section `y_i ∈ Γ(X, U_{(i, 2)})`. -/
def affCoordYOnU2 (i : Fin 3) : Γ(weierstrassCY3 k hf hg, weierstrassDivCover k hf hg (i, 2)) :=
  (openImmersionSecIso (affChartι k hf hg i)).inv.hom (affCoordY k f g i)

/-- Section `h_i ∈ Γ(X, D(h_i))`. -/
def secHOnDiv (i : Fin 3) : Γ(weierstrassCY3 k hf hg, weierstrassDivCover k hf hg (i, 1)) :=
  (openImmersionSecIso (secLocMap k hf hg i (secH k f g i))).inv.hom
    (algebraMap (secChartRing k f g i) (Localization.Away (secH k f g i)) (secH k f g i))

/-- Section `v_i ∈ Γ(X, D(h_i))`. -/
def secVOnDiv (i : Fin 3) : Γ(weierstrassCY3 k hf hg, weierstrassDivCover k hf hg (i, 1)) :=
  (openImmersionSecIso (secLocMap k hf hg i (secH k f g i))).inv.hom
    (algebraMap (secChartRing k f g i) (Localization.Away (secH k f g i)) (secV k f g i))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem affLocMap_appLE_coord (i : Fin 3) (r : affChartRing k f g i)
    (c : affChartRing k f g i)
    (hle : (⊤ : (Spec (CommRingCat.of (Localization.Away r))).Opens) ≤
      affLocMap k hf hg i r ⁻¹ᵁ weierstrassDivCover k hf hg (i, 2)) :
    (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away r))).hom.hom
        (((affLocMap k hf hg i r).appLE (weierstrassDivCover k hf hg (i, 2)) ⊤ hle).hom
          ((openImmersionSecIso (affChartι k hf hg i)).inv.hom c)) =
      algebraMap (affChartRing k f g i) (Localization.Away r) c := by
  have h := appLE_factor_via_specMap' (affChartι k hf hg i)
    (algebraMap (affChartRing k f g i) (Localization.Away r))
    (affLocMap k hf hg i r) rfl hle
    ((openImmersionSecIso (affChartι k hf hg i)).inv.hom c)
  exact h.trans (congrArg _
    (openImmersionSecIso_hom_inv_apply' (R := affChartRing k f g i) (affChartι k hf hg i) c))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem secLocMap_appLE_chartElem (i : Fin 3) (r : secChartRing k f g i)
    (hdvd : secH k f g i ∣ r) (c : secChartRing k f g i)
    (hle : (⊤ : (Spec (CommRingCat.of (Localization.Away r))).Opens) ≤
      secLocMap k hf hg i r ⁻¹ᵁ weierstrassDivCover k hf hg (i, 1)) :
    (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away r))).hom.hom
        (((secLocMap k hf hg i r).appLE (weierstrassDivCover k hf hg (i, 1)) ⊤ hle).hom
          ((openImmersionSecIso (secLocMap k hf hg i (secH k f g i))).inv.hom
            (algebraMap (secChartRing k f g i) (Localization.Away (secH k f g i)) c))) =
      algebraMap (secChartRing k f g i) (Localization.Away r) c := by
  let gmap : Localization.Away (secH k f g i) →+* Localization.Away r :=
    Localization.awayLift
      (algebraMap (secChartRing k f g i) (Localization.Away r)) (secH k f g i)
      (IsLocalization.Away.isUnit_of_dvd r hdvd)
  have hfac : Spec.map (CommRingCat.ofHom gmap) ≫ secLocMap k hf hg i (secH k f g i) =
      secLocMap k hf hg i r := by
    dsimp only [secLocMap]
    rw [← Category.assoc, specMap_comp_two', awayLift_comp_algebraMap']
  have h := appLE_factor_via_specMap' (secLocMap k hf hg i (secH k f g i)) gmap
    (secLocMap k hf hg i r) hfac hle
    ((openImmersionSecIso (secLocMap k hf hg i (secH k f g i))).inv.hom
      (algebraMap (secChartRing k f g i) (Localization.Away (secH k f g i)) c))
  exact h.trans ((congrArg gmap
    (openImmersionSecIso_hom_inv_apply' (R := Localization.Away (secH k f g i))
      (secLocMap k hf hg i (secH k f g i)) _)).trans
    (awayLift_apply' (secH k f g i) _ _ c))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem affLocMap_appLE_baseCocycle (i j : Fin 3) :
    let eij : affChartRing k f g i :=
      Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (bundleElem k (i, 2) (j, 2))
    let hV := affOverlap_eq_affOpen k hf hg i j
    (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away eij))).hom.hom
        (((affLocMap k hf hg i eij).appLE
          (weierstrassDivCover k hf hg (i, 2) ⊓ weierstrassDivCover k hf hg (j, 2)) ⊤
          (openImmersion_top_le (affLocMap k hf hg i eij) hV)).hom
          ((weierstrassBaseDivCocycle k hf hg).transition (i, 2) (j, 2) :
            Γ(weierstrassCY3 k hf hg, _))) =
      IsLocalization.Away.invSelf eij := by
  intro eij hV
  have htopV := openImmersion_top_le (affLocMap k hf hg i eij) hV
  have hb_unit : IsUnit (((algebraMap (affChartRing k f g i) (Localization.Away eij)).comp
        ((Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))).comp (baseIncl k)))
      (baseElem k i j)) := by
    change IsUnit (algebraMap (affChartRing k f g i) (Localization.Away eij)
      (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k (baseElem k i j))))
    have heq : Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k (baseElem k i j)) = eij := by
      simp [eij, bundleElem, fiberElem_self]
    rw [heq]
    exact IsLocalization.Away.algebraMap_isUnit eij
  let bToR : Localization.Away (baseElem k i j) →+* Localization.Away eij :=
    Localization.awayLift
      ((algebraMap (affChartRing k f g i) (Localization.Away eij)).comp
        ((Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))).comp (baseIncl k)))
      (baseElem k i j) hb_unit
  have hpi_fac : affLocMap k hf hg i eij ≫ weierstrassPiP2 k 3 hf hg =
      Spec.map (CommRingCat.ofHom (bToR.comp (p2OverlapToPoly k i j))) ≫
        Proj.awayι (homogeneousSubmodule (Fin 3) k) (X i * X j)
          ((isHomogeneous_X k i).mul (isHomogeneous_X k j)) (by decide) := by
    have h1 : affLocMap k hf hg i eij ≫ weierstrassPi k 3 hf hg =
        Spec.map (CommRingCat.ofHom bToR) ≫
          Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.Away (baseElem k i j)))) ≫ (p2Glue k).ι i := by
      dsimp only [affLocMap, affChartι]
      rw [Category.assoc, weierstrassGlue_ι_pi, ← Category.assoc, specMap_comp_two',
        ← Category.assoc, specMap_comp_two', awayLift_comp_algebraMap']
    have hL : (p2OverlapToPoly k i j).comp
        (ProjectiveSpace.coordinateLeftToOverlap k (Fin 3) i j) =
        (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j))).comp
          (p2CoordEquiv k i).toRingHom := by
      apply RingHom.ext; intro z
      obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
        (homogeneousSubmodule (Fin 3) k) (isHomogeneous_X k i) z
      simp only [RingHom.comp_apply, ProjectiveSpace.coordinateLeftToOverlap,
        HomogeneousLocalization.awayMap_mk]
      rw [p2OverlapToPoly_mk, map_mul, map_pow, map_mul, map_pow]
      change (algebraMap _ _ (dehomP2 k i p) * algebraMap _ _ (baseElem k i j) ^ n) *
          baseUnit k i j ^ n =
        algebraMap _ _ (p2CoordEquiv k i (HomogeneousLocalization.Away.mk _ _ n p hp))
      rw [p2CoordEquiv_mk, mul_assoc, ← mul_pow, mul_comm _ (baseUnit k i j),
        baseUnit_mul_baseElem, one_pow, mul_one]
    have h2 : Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k)
          (Localization.Away (baseElem k i j)))) ≫ p2ChartMap k i =
        Spec.map (CommRingCat.ofHom (p2OverlapToPoly k i j)) ≫
          Proj.awayι (homogeneousSubmodule (Fin 3) k) (X i * X j)
            ((isHomogeneous_X k i).mul (isHomogeneous_X k j)) (by decide) := by
      dsimp only [p2ChartMap]
      rw [p2Glue_ι_toProjectiveSpace, p2ChartToProjectiveSpace, ← Category.assoc,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hL, CommRingCat.ofHom_comp, Spec.map_comp,
        Category.assoc, ProjectiveSpace.coordinateLeftToOverlap, Proj.SpecMap_awayMap_awayι]
    dsimp only [weierstrassPiP2]
    rw [← Category.assoc, h1, Category.assoc, Category.assoc]
    change Spec.map (CommRingCat.ofHom bToR) ≫
      Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away (baseElem k i j)))) ≫
        p2ChartMap k i = _
    rw [h2, ← Category.assoc, specMap_comp_two']
  let W_ij : (ProjectiveSpace k (Fin 3)).Opens :=
    Proj.basicOpen (homogeneousSubmodule (Fin 3) k) (X i * X j)
  have hle_ij : weierstrassDivCover k hf hg (i, 2) ⊓ weierstrassDivCover k hf hg (j, 2) ≤
      weierstrassPiP2 k 3 hf hg ⁻¹ᵁ W_ij := by
    change _ ≤ weierstrassPiP2 k 3 hf hg ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule (Fin 3) k) (X i * X j)
    rw [Proj.basicOpen_mul]
    exact le_inf (inf_le_left.trans (weierstrassDivCover_le_pi_coordinateOpen k hf hg (i, 2)))
      (inf_le_right.trans (weierstrassDivCover_le_pi_coordinateOpen k hf hg (j, 2)))
  have htop_ij : (⊤ : (Spec (CommRingCat.of (Localization.Away eij))).Opens) ≤
      (affLocMap k hf hg i eij ≫ weierstrassPiP2 k 3 hf hg) ⁻¹ᵁ W_ij :=
    htopV.trans (fun _ hx => hle_ij hx)
  have hsec_eq : ((affLocMap k hf hg i eij).appLE
      (weierstrassDivCover k hf hg (i, 2) ⊓ weierstrassDivCover k hf hg (j, 2)) ⊤ htopV).hom
        ((weierstrassBaseDivCocycle k hf hg).transition (i, 2) (j, 2) :
          Γ(weierstrassCY3 k hf hg, _)) =
      ((affLocMap k hf hg i eij ≫ weierstrassPiP2 k 3 hf hg).appLE W_ij ⊤ htop_ij).hom
        (ProjectiveSpace.coordinateTransitionSectionUnit k (Fin 3) i j).val := by
    have hcomp := Scheme.Hom.appLE_comp_appLE (affLocMap k hf hg i eij)
      (weierstrassPiP2 k 3 hf hg) W_ij
      (weierstrassDivCover k hf hg (i, 2) ⊓ weierstrassDivCover k hf hg (j, 2)) ⊤ hle_ij htopV
    dsimp only [weierstrassBaseDivCocycle, UnitCocycle.pullbackCocycle,
      ProjectiveSpace.coordinateUnitCocycle, ProjectiveSpace.coordinateTransitionOn]
    change ((affLocMap k hf hg i eij).appLE _ ⊤ _).hom
        (sectionRestrict (weierstrassCY3 k hf hg) _
          (((weierstrassPiP2 k 3 hf hg).appLE _ _ _).hom
            (sectionRestrict (ProjectiveSpace k (Fin 3)) _
              (ProjectiveSpace.coordinateTransitionSectionUnit k (Fin 3) i j).val))) = _
    rw [UnitCocycle.sectionRestrict_appLE (weierstrassPiP2 k 3 hf hg) _ _ _ hle_ij,
      sectionRestrict_comp, sectionRestrict_refl]
    · exact congrArg (fun φ => φ.hom
        (ProjectiveSpace.coordinateTransitionSectionUnit k (Fin 3) i j).val) hcomp
    · exact (Proj.basicOpen_mul (homogeneousSubmodule (Fin 3) k) (X i) (X j)).le
  have hmul_one : (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away eij))).hom.hom
      (((affLocMap k hf hg i eij ≫ weierstrassPiP2 k 3 hf hg).appLE W_ij ⊤ htop_ij).hom
        (ProjectiveSpace.coordinateTransitionSectionUnit k (Fin 3) i j).val) *
      algebraMap (affChartRing k f g i) (Localization.Away eij) eij = 1 := by
    let iso := Proj.basicOpenIsoSpec (homogeneousSubmodule (Fin 3) k) (X i * X j)
      ((isHomogeneous_X k i).mul (isHomogeneous_X k j)) (by decide)
    have haway_top : (⊤ : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (homogeneousSubmodule (Fin 3) k) (X i * X j)))).Opens) ≤
        (Proj.awayι (homogeneousSubmodule (Fin 3) k) (X i * X j)
          ((isHomogeneous_X k i).mul (isHomogeneous_X k j)) (by decide)) ⁻¹ᵁ W_ij :=
      fun x _ => (iso.inv x).2
    have haway_app : Proj.awayToSection (homogeneousSubmodule (Fin 3) k) (X i * X j) ≫
        (Proj.awayι (homogeneousSubmodule (Fin 3) k) (X i * X j)
          ((isHomogeneous_X k i).mul (isHomogeneous_X k j)) (by decide)).appLE W_ij ⊤ haway_top =
        (Scheme.ΓSpecIso (CommRingCat.of
          (ProjectiveSpace.coordinateOverlapRing k (Fin 3) i j))).inv := by
      have hι : W_ij.ι.appLE W_ij ⊤ (fun p _ => p.2) = W_ij.topIso.inv := opens_ι_appLE' W_ij
      have happ : iso.inv.appLE ⊤ ⊤ (fun _ _ => trivial) = iso.inv.appTop := appLE_top_top' iso.inv
      have hcomp := Scheme.Hom.appLE_comp_appLE iso.inv W_ij.ι W_ij ⊤ ⊤
        (fun p _ => p.2) (fun _ _ => trivial)
      rw [hι, happ] at hcomp
      have hmul : (Scheme.ΓSpecIso _).hom ≫
          Proj.awayToSection (homogeneousSubmodule (Fin 3) k) (X i * X j) ≫
          (Proj.awayι (homogeneousSubmodule (Fin 3) k) (X i * X j)
            ((isHomogeneous_X k i).mul (isHomogeneous_X k j)) (by decide)).appLE W_ij ⊤
            haway_top = 𝟙 _ := by
        rw [show (Proj.awayι (homogeneousSubmodule (Fin 3) k) (X i * X j)
              ((isHomogeneous_X k i).mul (isHomogeneous_X k j)) (by decide)).appLE W_ij ⊤ haway_top =
              W_ij.topIso.inv ≫ iso.inv.appTop from hcomp.symm,
          ← Category.assoc (Proj.awayToSection _ _),
          ← Category.assoc (Scheme.ΓSpecIso _).hom,
          ← Proj.basicOpenToSpec_app_top (homogeneousSubmodule (Fin 3) k) (X i * X j)]
        change iso.hom.appTop ≫ iso.inv.appTop = _
        rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
      rw [← Iso.eq_inv_comp] at hmul
      simpa only [Category.comp_id] using hmul
    have hfactor : (affLocMap k hf hg i eij ≫ weierstrassPiP2 k 3 hf hg).appLE W_ij ⊤ htop_ij ≫
        (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away eij))).hom =
        (Proj.awayι (homogeneousSubmodule (Fin 3) k) (X i * X j)
          ((isHomogeneous_X k i).mul (isHomogeneous_X k j)) (by decide)).appLE W_ij ⊤ haway_top ≫
          (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (bToR.comp (p2OverlapToPoly k i j)) := by
      have hc := Scheme.Hom.appLE_comp_appLE
        (Spec.map (CommRingCat.ofHom (bToR.comp (p2OverlapToPoly k i j))))
        (Proj.awayι (homogeneousSubmodule (Fin 3) k) (X i * X j)
          ((isHomogeneous_X k i).mul (isHomogeneous_X k j)) (by decide)) W_ij ⊤ ⊤
        haway_top (fun _ _ => trivial)
      rw [appLE_top_top'] at hc
      have hrew : (affLocMap k hf hg i eij ≫ weierstrassPiP2 k 3 hf hg).appLE W_ij ⊤ htop_ij =
          (Proj.awayι _ (X i * X j) _ _).appLE W_ij ⊤ haway_top ≫
            (Spec.map (CommRingCat.ofHom (bToR.comp (p2OverlapToPoly k i j)))).appTop := by
        simpa only [hpi_fac] using hc.symm
      rw [hrew, Category.assoc, Scheme.ΓSpecIso_naturality]
    have hstep := congrArg (fun φ => φ.hom
      (ProjectiveSpace.coordinateTransitionSectionUnit k (Fin 3) i j).val) hfactor
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hstep
    have heval : (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away eij))).hom.hom
        (((affLocMap k hf hg i eij ≫ weierstrassPiP2 k 3 hf hg).appLE W_ij ⊤ htop_ij).hom
          (ProjectiveSpace.coordinateTransitionSectionUnit k (Fin 3) i j).val) =
        bToR (baseUnit k i j) := by
      rw [hstep]
      change (bToR.comp (p2OverlapToPoly k i j))
        ((Scheme.ΓSpecIso _).hom.hom
          ((Proj.awayToSection (homogeneousSubmodule (Fin 3) k) (X i * X j) ≫
            (Proj.awayι _ (X i * X j) _ _).appLE W_ij ⊤ haway_top).hom
            (ProjectiveSpace.coordinateOverlapRatio k (Fin 3) i j i))) = bToR (baseUnit k i j)
      rw [haway_app]
      let R_ij := CommRingCat.of (ProjectiveSpace.coordinateOverlapRing k (Fin 3) i j)
      rw [show (Scheme.ΓSpecIso R_ij).hom.hom ((Scheme.ΓSpecIso R_ij).inv.hom
          (ProjectiveSpace.coordinateOverlapRatio k (Fin 3) i j i)) =
          ProjectiveSpace.coordinateOverlapRatio k (Fin 3) i j i from
        congrArg (fun φ : R_ij ⟶ R_ij => φ.hom _) (Scheme.ΓSpecIso R_ij).inv_hom_id]
      change bToR (p2OverlapToPoly k i j
          (HomogeneousLocalization.Away.mk (homogeneousSubmodule (Fin 3) k)
            ((isHomogeneous_X k i).mul (isHomogeneous_X k j)) 1 (X i ^ 2)
            (by simpa using (isHomogeneous_X k i).pow 2))) = bToR (baseUnit k i j)
      rw [p2OverlapToPoly_mk, map_pow, dehomP2_X_self, one_pow, map_one, one_mul, pow_one]
    rw [heval]
    have hbe : algebraMap (affChartRing k f g i) (Localization.Away eij) eij =
        bToR (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j))
          (baseElem k i j)) := by
      rw [awayLift_apply' (baseElem k i j) _ hb_unit (baseElem k i j)]
      change algebraMap (affChartRing k f g i) (Localization.Away eij) eij =
        algebraMap (affChartRing k f g i) (Localization.Away eij)
          (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k (baseElem k i j)))
      congr 1; simp [eij, bundleElem, fiberElem_self]
    rw [hbe, ← map_mul, baseUnit_mul_baseElem, map_one]
  rw [hsec_eq]
  exact invSelf_eq_of_mul_eq_one _ hmul_one

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private lemma weierstrassGlue_aff_compat (i j : Fin 3) :
    Spec.map (CommRingCat.ofHom
        (algebraMap (affChartRing k f g i)
          (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
            (bundleElem k (i, 2) (j, 2)))))) ≫
        affChartι k hf hg i =
      Spec.map (CommRingCat.ofHom ((weierstrassGlueSpec k 3 hf hg).φ (i, 2) (j, 2))) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap (affChartRing k f g j)
            (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (j, 2))
              (bundleElem k (j, 2) (i, 2)))))) ≫
        affChartι k hf hg j :=
  ((weierstrassGlue k 3 hf hg).glue_condition (i, 2) (j, 2)).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private lemma weierstrassGlue_sec_aff_compat (i : Fin 3) :
    Spec.map (CommRingCat.ofHom
        (algebraMap (secChartRing k f g i)
          (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
            (bundleElem k (i, 1) (i, 2)))))) ≫
        (weierstrassGlue k 3 hf hg).ι (i, 1) =
      Spec.map (CommRingCat.ofHom ((weierstrassGlueSpec k 3 hf hg).φ (i, 1) (i, 2))) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap (affChartRing k f g i)
            (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
              (bundleElem k (i, 2) (i, 1)))))) ≫
        affChartι k hf hg i :=
  ((weierstrassGlue k 3 hf hg).glue_condition (i, 1) (i, 2)).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private lemma affLocMap_facJ (i j : Fin 3) :
    let eij : affChartRing k f g i :=
      Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (bundleElem k (i, 2) (j, 2))
    let eji : affChartRing k f g j :=
      Ideal.Quotient.mk (weierstrassIdeal k f g (j, 2)) (bundleElem k (j, 2) (i, 2))
    let φ : Localization.Away eji →+* Localization.Away eij :=
      (weierstrassGlueSpec k 3 hf hg).φ (i, 2) (j, 2)
    Spec.map (CommRingCat.ofHom
        (φ.comp (algebraMap (affChartRing k f g j) (Localization.Away eji)))) ≫
      affChartι k hf hg j = affLocMap k hf hg i eij := by
  intro eij eji φ
  rw [← specMap_comp_two', Category.assoc]
  exact (weierstrassGlue_aff_compat k hf hg i j).symm

/-- Transition of `affCoordXOnU2` and `affCoordYOnU2` on `U_{(i, 2)} ⊓ U_{(j, 2)}`. -/
theorem affMonomial_transition (i j : Fin 3) (m : ℕ) (hm : m = 0 ∨ 2 ≤ m) :
    sectionRestrict (weierstrassCY3 k hf hg) inf_le_right
        (weierstrassMonomial (affCoordXOnU2 k hf hg j) (affCoordYOnU2 k hf hg j) m) =
      ((weierstrassBaseDivCocycle k hf hg).transition (i, 2) (j, 2) :
          Γ(weierstrassCY3 k hf hg,
            weierstrassDivCover k hf hg (i, 2) ⊓ weierstrassDivCover k hf hg (j, 2))) ^ (3 * m) *
        sectionRestrict (weierstrassCY3 k hf hg) inf_le_left
          (weierstrassMonomial (affCoordXOnU2 k hf hg i) (affCoordYOnU2 k hf hg i) m) := by
  let eij : affChartRing k f g i :=
    Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (bundleElem k (i, 2) (j, 2))
  let eji : affChartRing k f g j :=
    Ideal.Quotient.mk (weierstrassIdeal k f g (j, 2)) (bundleElem k (j, 2) (i, 2))
  let φ : Localization.Away eji →+* Localization.Away eij :=
    (weierstrassGlueSpec k 3 hf hg).φ (i, 2) (j, 2)
  have hV := affOverlap_eq_affOpen k hf hg i j
  have htopV := openImmersion_top_le (affLocMap k hf hg i eij) hV
  have htopI : (⊤ : (Spec (CommRingCat.of (Localization.Away eij))).Opens) ≤
      affLocMap k hf hg i eij ⁻¹ᵁ weierstrassDivCover k hf hg (i, 2) :=
    htopV.trans (fun _ hx => hx.1)
  have htopJ : (⊤ : (Spec (CommRingCat.of (Localization.Away eij))).Opens) ≤
      affLocMap k hf hg i eij ⁻¹ᵁ weierstrassDivCover k hf hg (j, 2) :=
    htopV.trans (fun _ hx => hx.2)
  apply section_ext_of_openImmersion (affLocMap k hf hg i eij) hV
  let R := CommRingCat.of (Localization.Away eij)
  apply (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.injective
  let ev : Γ(weierstrassCY3 k hf hg,
      weierstrassDivCover k hf hg (i, 2) ⊓ weierstrassDivCover k hf hg (j, 2)) →+*
      Localization.Away eij :=
    (Scheme.ΓSpecIso R).hom.hom.comp
      ((affLocMap k hf hg i eij).appLE _ ⊤ htopV).hom
  change ev _ = ev _
  have hfacJ := affLocMap_facJ k hf hg i j
  have hxi : ev (sectionRestrict _ inf_le_left (affCoordXOnU2 k hf hg i)) =
      algebraMap (affChartRing k f g i) (Localization.Away eij) (affCoordX k f g i) :=
    (appLE_restrict_eval (affLocMap k hf hg i eij) inf_le_left hV _).trans
      (affLocMap_appLE_coord k hf hg i eij (affCoordX k f g i) htopI)
  have hyi : ev (sectionRestrict _ inf_le_left (affCoordYOnU2 k hf hg i)) =
      algebraMap (affChartRing k f g i) (Localization.Away eij) (affCoordY k f g i) :=
    (appLE_restrict_eval (affLocMap k hf hg i eij) inf_le_left hV _).trans
      (affLocMap_appLE_coord k hf hg i eij (affCoordY k f g i) htopI)
  have hxj : ev (sectionRestrict _ inf_le_right (affCoordXOnU2 k hf hg j)) =
      φ (algebraMap (affChartRing k f g j) (Localization.Away eji) (affCoordX k f g j)) := by
    refine (appLE_restrict_eval (affLocMap k hf hg i eij) inf_le_right hV _).trans ?_
    exact (appLE_factor_via_specMap' (affChartι k hf hg j)
      (φ.comp (algebraMap (affChartRing k f g j) (Localization.Away eji)))
      (affLocMap k hf hg i eij) hfacJ htopJ _).trans
      (congrArg _ (openImmersionSecIso_hom_inv_apply' (R := affChartRing k f g j)
        (affChartι k hf hg j) _))
  have hyj : ev (sectionRestrict _ inf_le_right (affCoordYOnU2 k hf hg j)) =
      φ (algebraMap (affChartRing k f g j) (Localization.Away eji) (affCoordY k f g j)) := by
    refine (appLE_restrict_eval (affLocMap k hf hg i eij) inf_le_right hV _).trans ?_
    exact (appLE_factor_via_specMap' (affChartι k hf hg j)
      (φ.comp (algebraMap (affChartRing k f g j) (Localization.Away eji)))
      (affLocMap k hf hg i eij) hfacJ htopJ _).trans
      (congrArg _ (openImmersionSecIso_hom_inv_apply' (R := affChartRing k f g j)
        (affChartι k hf hg j) _))
  have hb : ev ((weierstrassBaseDivCocycle k hf hg).transition (i, 2) (j, 2) :
      Γ(weierstrassCY3 k hf hg, _)) = IsLocalization.Away.invSelf eij :=
    affLocMap_appLE_baseCocycle k hf hg i j
  have hxi' : ev (sectionRestrict _ inf_le_left (affCoordXOnU2 k hf hg i)) =
      algebraMap (affChartRing k f g i) (Localization.Away eij) (affCoordX k f g i) := hxi
  have h1 : ev (sectionRestrict _ inf_le_right
      (weierstrassMonomial (affCoordXOnU2 k hf hg j) (affCoordYOnU2 k hf hg j) m)) =
      weierstrassMonomial
        (ev (sectionRestrict _ inf_le_right (affCoordXOnU2 k hf hg j)))
        (ev (sectionRestrict _ inf_le_right (affCoordYOnU2 k hf hg j))) m :=
    weierstrassMonomial_map (ev.comp (sectionRestrict _ inf_le_right)) _ _ m
  have h2 : ev (sectionRestrict _ inf_le_left
      (weierstrassMonomial (affCoordXOnU2 k hf hg i) (affCoordYOnU2 k hf hg i) m)) =
      weierstrassMonomial
        (ev (sectionRestrict _ inf_le_left (affCoordXOnU2 k hf hg i)))
        (ev (sectionRestrict _ inf_le_left (affCoordYOnU2 k hf hg i))) m :=
    weierstrassMonomial_map (ev.comp (sectionRestrict _ inf_le_left)) _ _ m
  rw [h1, map_mul, map_pow, h2, hxj, hyj, hxi', hyi, hb,
    affCoordX_transition k hf hg i j, affCoordY_transition k hf hg i j,
    weierstrassMonomial_scale _ _ _ hm]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private lemma weierstrassGlue_sec_compat' (i j : Fin 3) :
    Spec.map (CommRingCat.ofHom
        (algebraMap (secChartRing k f g i)
          (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
            (bundleElem k (i, 1) (j, 1)))))) ≫
        (weierstrassGlue k 3 hf hg).ι (i, 1) =
      Spec.map (CommRingCat.ofHom ((weierstrassGlueSpec k 3 hf hg).φ (i, 1) (j, 1))) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap (secChartRing k f g j)
            (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (j, 1))
              (bundleElem k (j, 1) (i, 1)))))) ≫
        (weierstrassGlue k 3 hf hg).ι (j, 1) :=
  ((weierstrassGlue k 3 hf hg).glue_condition (i, 1) (j, 1)).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private lemma secLocMap_glue_step' (i j : Fin 3)
    (r : secChartRing k f g i)
    (ψ : Localization.Away (secH k f g j) →+* Localization.Away r)
    (φToR : Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
      (bundleElem k (i, 1) (j, 1))) →+* Localization.Away r)
    (h1 : Spec.map (CommRingCat.ofHom φToR) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (secChartRing k f g i)
          (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
            (bundleElem k (i, 1) (j, 1)))))) =
        Spec.map (CommRingCat.ofHom (algebraMap (secChartRing k f g i) (Localization.Away r))))
    (h2 : Spec.map (CommRingCat.ofHom ψ) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (secChartRing k f g j)
          (Localization.Away (secH k f g j)))) =
        Spec.map (CommRingCat.ofHom φToR) ≫
          Spec.map (CommRingCat.ofHom ((weierstrassGlueSpec k 3 hf hg).φ (i, 1) (j, 1))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap (secChartRing k f g j)
            (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (j, 1))
              (bundleElem k (j, 1) (i, 1))))))) :
    Spec.map (CommRingCat.ofHom ψ) ≫ secLocMap k hf hg j (secH k f g j) =
      secLocMap k hf hg i r := by
  dsimp only [secLocMap]
  rw [← Category.assoc, h2, Category.assoc, Category.assoc,
    ← weierstrassGlue_sec_compat' k hf hg i j, ← Category.assoc, h1]

private theorem secLocMap_exists_psi_h (i j : Fin 3) :
    let eij : secChartRing k f g i :=
      Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (j, 1))
    let r : secChartRing k f g i := eij * secH k f g i
    ∃ ψ : Localization.Away (secH k f g j) →+* Localization.Away r,
      Spec.map (CommRingCat.ofHom ψ) ≫ secLocMap k hf hg j (secH k f g j) =
        secLocMap k hf hg i r ∧
      ψ (algebraMap (secChartRing k f g j) (Localization.Away (secH k f g j)) (secH k f g j)) =
        algebraMap (secChartRing k f g i) (Localization.Away r) (secH k f g i) := by
  intro eij r
  let eji : secChartRing k f g j :=
    Ideal.Quotient.mk (weierstrassIdeal k f g (j, 1)) (bundleElem k (j, 1) (i, 1))
  let φ : Localization.Away eji →+* Localization.Away eij :=
    (weierstrassGlueSpec k 3 hf hg).φ (i, 1) (j, 1)
  have heij_unit : IsUnit (algebraMap (secChartRing k f g i) (Localization.Away r) eij) :=
    IsLocalization.Away.isUnit_of_dvd r (dvd_mul_right eij (secH k f g i))
  let φToR : Localization.Away eij →+* Localization.Away r :=
    Localization.awayLift
      (algebraMap (secChartRing k f g i) (Localization.Away r)) eij heij_unit
  let algJ : secChartRing k f g j →+* Localization.Away eji :=
    algebraMap (secChartRing k f g j) (Localization.Away eji)
  have hhj_eq : φ (algJ (secH k f g j)) =
      algebraMap (secChartRing k f g i) (Localization.Away eij) (secH k f g i) :=
    secH_transition k 3 hf hg i j
  have hhj_unit : IsUnit ((φToR.comp (φ.comp algJ)) (secH k f g j)) := by
    change IsUnit (φToR (φ (algJ (secH k f g j))))
    rw [hhj_eq, awayLift_apply' eij _ heij_unit (secH k f g i)]
    exact IsLocalization.Away.isUnit_of_dvd r (dvd_mul_left _ _)
  let ψ : Localization.Away (secH k f g j) →+* Localization.Away r :=
    Localization.awayLift (φToR.comp (φ.comp algJ)) (secH k f g j) hhj_unit
  refine ⟨ψ, ?_, ?_⟩
  · have h1 : Spec.map (CommRingCat.ofHom φToR) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (secChartRing k f g i) (Localization.Away eij))) =
        Spec.map (CommRingCat.ofHom (algebraMap (secChartRing k f g i) (Localization.Away r))) :=
      (specMap_comp_two' _ φToR).trans
        (congrArg (fun m => Spec.map (CommRingCat.ofHom m))
          (awayLift_comp_algebraMap' eij _ heij_unit))
    have h2 : Spec.map (CommRingCat.ofHom ψ) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (secChartRing k f g j)
          (Localization.Away (secH k f g j)))) =
        Spec.map (CommRingCat.ofHom φToR) ≫ Spec.map (CommRingCat.ofHom φ) ≫
          Spec.map (CommRingCat.ofHom algJ) :=
      (specMap_comp_two' _ ψ).trans
        ((congrArg (fun m => Spec.map (CommRingCat.ofHom m))
            (awayLift_comp_algebraMap' (secH k f g j) _ hhj_unit)).trans
          (specMap_comp_three' algJ φ φToR).symm)
    exact secLocMap_glue_step' k hf hg i j r ψ φToR h1 h2
  · rw [awayLift_apply' (secH k f g j) _ hhj_unit (secH k f g j)]
    change φToR (φ (algJ (secH k f g j))) = _
    rw [hhj_eq]
    exact awayLift_apply' eij _ heij_unit (secH k f g i)

/-- `secHOnDiv` is invariant across section-chart overlaps `D(h_i) ⊓ D(h_j)`. -/
theorem secHOnDiv_transition (i j : Fin 3) :
    sectionRestrict (weierstrassCY3 k hf hg)
        (inf_le_left : weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, 1) ≤
          weierstrassDivCover k hf hg (i, 1))
        (secHOnDiv k hf hg i) =
      sectionRestrict (weierstrassCY3 k hf hg)
        (inf_le_right : weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, 1) ≤
          weierstrassDivCover k hf hg (j, 1))
        (secHOnDiv k hf hg j) := by
  let eij : secChartRing k f g i :=
    Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (j, 1))
  let r : secChartRing k f g i := eij * secH k f g i
  have hV := secOverlap_eq_secOpen k hf hg i j
  have htopV := openImmersion_top_le (secLocMap k hf hg i r) hV
  have htop1 : (⊤ : (Spec (CommRingCat.of (Localization.Away r))).Opens) ≤
      secLocMap k hf hg i r ⁻¹ᵁ weierstrassDivCover k hf hg (i, 1) :=
    htopV.trans (fun _ hx => hx.1)
  have htop2 : (⊤ : (Spec (CommRingCat.of (Localization.Away r))).Opens) ≤
      secLocMap k hf hg i r ⁻¹ᵁ weierstrassDivCover k hf hg (j, 1) :=
    htopV.trans (fun _ hx => hx.2)
  apply section_ext_of_openImmersion (secLocMap k hf hg i r) hV
  let R := CommRingCat.of (Localization.Away r)
  apply (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.injective
  have hL : (Scheme.ΓSpecIso R).hom.hom
      (((secLocMap k hf hg i r).appLE _ ⊤ htopV).hom
        (sectionRestrict _ inf_le_left (secHOnDiv k hf hg i))) =
      algebraMap (secChartRing k f g i) (Localization.Away r) (secH k f g i) :=
    (appLE_restrict_eval (secLocMap k hf hg i r) inf_le_left hV _).trans
      (secLocMap_appLE_chartElem k hf hg i r (dvd_mul_left _ _) (secH k f g i) htop1)
  obtain ⟨ψ, hfac, hψh⟩ := secLocMap_exists_psi_h k hf hg i j
  have hR : (Scheme.ΓSpecIso R).hom.hom
      (((secLocMap k hf hg i r).appLE _ ⊤ htopV).hom
        (sectionRestrict _ inf_le_right (secHOnDiv k hf hg j))) =
      algebraMap (secChartRing k f g i) (Localization.Away r) (secH k f g i) :=
    (appLE_restrict_eval (secLocMap k hf hg i r) inf_le_right hV _).trans
      ((appLE_factor_via_specMap' (secLocMap k hf hg j (secH k f g j)) ψ
        (secLocMap k hf hg i r) hfac htop2 (secHOnDiv k hf hg j)).trans
        ((congrArg ψ (openImmersionSecIso_hom_inv_apply' (R := Localization.Away (secH k f g j))
          (secLocMap k hf hg j (secH k f g j)) _)).trans hψh))
  exact hL.trans hR.symm

private lemma secLocMap_glue_aff (i : Fin 3) (r : secChartRing k f g i)
    (φ : Localization.Away
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (bundleElem k (i, 2) (i, 1))) →+*
      Localization.Away
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (i, 2))))
    (hφ : Spec.map (CommRingCat.ofHom φ) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap (affChartRing k f g i)
            (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
              (bundleElem k (i, 2) (i, 1)))))) ≫
        affChartι k hf hg i =
      Spec.map (CommRingCat.ofHom
        (algebraMap (secChartRing k f g i)
          (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
            (bundleElem k (i, 1) (i, 2)))))) ≫
        (weierstrassGlue k 3 hf hg).ι (i, 1))
    (φToR : Localization.Away
      (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (i, 2))) →+*
      Localization.Away r)
    (h1 : φToR.comp (algebraMap (secChartRing k f g i)
        (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
          (bundleElem k (i, 1) (i, 2))))) =
      algebraMap (secChartRing k f g i) (Localization.Away r)) :
    Spec.map (CommRingCat.ofHom
      (φToR.comp (φ.comp
        (algebraMap (affChartRing k f g i)
          (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
            (bundleElem k (i, 2) (i, 1)))))))) ≫
      affChartι k hf hg i = secLocMap k hf hg i r := by
  calc Spec.map (CommRingCat.ofHom
          (φToR.comp (φ.comp
            (algebraMap (affChartRing k f g i)
              (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
                (bundleElem k (i, 2) (i, 1)))))))) ≫ affChartι k hf hg i
      = (Spec.map (CommRingCat.ofHom φToR) ≫
          Spec.map (CommRingCat.ofHom φ) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap (affChartRing k f g i)
              (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
                (bundleElem k (i, 2) (i, 1))))))) ≫ affChartι k hf hg i :=
        congrArg (· ≫ affChartι k hf hg i) (specMap_comp_three' _ _ _).symm
    _ = Spec.map (CommRingCat.ofHom φToR) ≫
          (Spec.map (CommRingCat.ofHom φ) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap (affChartRing k f g i)
                (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
                  (bundleElem k (i, 2) (i, 1)))))) ≫ affChartι k hf hg i) :=
        (Category.assoc _ _ _).trans
          (congrArg (Spec.map (CommRingCat.ofHom φToR) ≫ ·) (Category.assoc _ _ _))
    _ = Spec.map (CommRingCat.ofHom φToR) ≫
          (Spec.map (CommRingCat.ofHom
            (algebraMap (secChartRing k f g i)
              (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
                (bundleElem k (i, 1) (i, 2)))))) ≫
            (weierstrassGlue k 3 hf hg).ι (i, 1)) :=
        congrArg (Spec.map (CommRingCat.ofHom φToR) ≫ ·) hφ
    _ = (Spec.map (CommRingCat.ofHom φToR) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap (secChartRing k f g i)
              (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
                (bundleElem k (i, 1) (i, 2))))))) ≫
          (weierstrassGlue k 3 hf hg).ι (i, 1) :=
        (Category.assoc _ _ _).symm
    _ = Spec.map (CommRingCat.ofHom
          (φToR.comp (algebraMap (secChartRing k f g i)
            (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
              (bundleElem k (i, 1) (i, 2))))))) ≫
          (weierstrassGlue k 3 hf hg).ι (i, 1) :=
        congrArg (· ≫ (weierstrassGlue k 3 hf hg).ι (i, 1)) (specMap_comp_two' _ _)
    _ = secLocMap k hf hg i r := by
        rw [h1]; rfl

/-- Key overlap identity on `D(h_i) ⊓ U_{(i, 2)}`:
`secMonomial d u_i h_i m = u_i^d * weierstrassMonomial x_i y_i m`. -/
theorem secMonomial_overlap_12 (d : ℕ) (i : Fin 3) (m : ℕ)
    (hm : m = 0 ∨ (2 ≤ m ∧ m ≤ d)) :
    let V := weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (i, 2)
    sectionRestrict (weierstrassCY3 k hf hg) inf_le_left
        (secMonomial d (secUOnDiv k hf hg i) (secHOnDiv k hf hg i) m) =
      sectionRestrict (weierstrassCY3 k hf hg) inf_le_left (secUOnDiv k hf hg i) ^ d *
        sectionRestrict (weierstrassCY3 k hf hg) inf_le_right
          (weierstrassMonomial (affCoordXOnU2 k hf hg i) (affCoordYOnU2 k hf hg i) m) := by
  intro V
  let e12 : secChartRing k f g i :=
    Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (i, 2))
  let e21 : affChartRing k f g i :=
    Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (bundleElem k (i, 2) (i, 1))
  let r : secChartRing k f g i := e12 * secH k f g i
  have hV : secOpen k hf hg i r = V := secH_inf_u9_eq_secOpen k hf hg i i 2
  have htopV := openImmersion_top_le (secLocMap k hf hg i r) hV
  have htop1 : (⊤ : (Spec (CommRingCat.of (Localization.Away r))).Opens) ≤
      secLocMap k hf hg i r ⁻¹ᵁ weierstrassDivCover k hf hg (i, 1) :=
    htopV.trans (fun _ hx => hx.1)
  have htop2 : (⊤ : (Spec (CommRingCat.of (Localization.Away r))).Opens) ≤
      secLocMap k hf hg i r ⁻¹ᵁ weierstrassDivCover k hf hg (i, 2) :=
    htopV.trans (fun _ hx => hx.2)
  apply section_ext_of_openImmersion (secLocMap k hf hg i r) hV
  let R := CommRingCat.of (Localization.Away r)
  apply (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.injective
  let ev : Γ(weierstrassCY3 k hf hg, V) →+* Localization.Away r :=
    (Scheme.ΓSpecIso R).hom.hom.comp ((secLocMap k hf hg i r).appLE V ⊤ htopV).hom
  change ev _ = ev _
  have he12_unit : IsUnit (algebraMap (secChartRing k f g i) (Localization.Away r) e12) :=
    IsLocalization.Away.isUnit_of_dvd r (dvd_mul_right e12 (secH k f g i))
  let φToR : Localization.Away e12 →+* Localization.Away r :=
    Localization.awayLift (algebraMap (secChartRing k f g i) (Localization.Away r)) e12 he12_unit
  let φ : Localization.Away e21 →+* Localization.Away e12 :=
    (weierstrassGlueSpec k 3 hf hg).φ (i, 1) (i, 2)
  have hfac2 := secLocMap_glue_aff k hf hg i r φ (weierstrassGlue_sec_aff_compat k hf hg i).symm φToR
    (awayLift_comp_algebraMap' e12 _ he12_unit)
  have hu : ev (sectionRestrict _ inf_le_left (secUOnDiv k hf hg i)) =
      algebraMap (secChartRing k f g i) (Localization.Away r) (secU k f g i) :=
    (appLE_restrict_eval (secLocMap k hf hg i r) inf_le_left hV _).trans
      (secLocMap_appLE_secUOnDiv k hf hg i r (dvd_mul_left _ _) htop1)
  have hh : ev (sectionRestrict _ inf_le_left (secHOnDiv k hf hg i)) =
      algebraMap (secChartRing k f g i) (Localization.Away r) (secH k f g i) :=
    (appLE_restrict_eval (secLocMap k hf hg i r) inf_le_left hV _).trans
      (secLocMap_appLE_chartElem k hf hg i r (dvd_mul_left _ _) (secH k f g i) htop1)
  have hv_eq : secV k f g i = e12 := by simp [e12, bundleElem, baseElem_self, fiberElem_1_2_eq, secV]
  let vUnit : (Localization.Away r)ˣ := he12_unit.unit
  have hinv_eq : φToR (IsLocalization.Away.invSelf e12) = (vUnit⁻¹ : (Localization.Away r)ˣ) := by
    apply vUnit.isUnit.mul_left_cancel
    rw [Units.mul_inv]
    change algebraMap (secChartRing k f g i) (Localization.Away r) e12 *
      φToR (IsLocalization.Away.invSelf e12) = 1
    rw [← awayLift_apply' e12 _ he12_unit e12, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hx : ev (sectionRestrict _ inf_le_right (affCoordXOnU2 k hf hg i)) =
      algebraMap (secChartRing k f g i) (Localization.Away r) (secU k f g i) *
        (vUnit⁻¹ : (Localization.Away r)ˣ) := by
    refine (appLE_restrict_eval (secLocMap k hf hg i r) inf_le_right hV _).trans ?_
    refine (appLE_factor_via_specMap' (affChartι k hf hg i) _
      (secLocMap k hf hg i r) hfac2 htop2 _).trans ?_
    dsimp only [affCoordXOnU2]
    rw [openImmersionSecIso_hom_inv_apply' (R := affChartRing k f g i) (affChartι k hf hg i)]
    change φToR (φ (algebraMap (affChartRing k f g i) (Localization.Away e21)
      (affCoordX k f g i))) = _
    rw [secToAff_coordX k hf hg i, map_mul, awayLift_apply' e12 _ he12_unit (secU k f g i),
      hinv_eq]
  have hy : ev (sectionRestrict _ inf_le_right (affCoordYOnU2 k hf hg i)) =
      (vUnit⁻¹ : (Localization.Away r)ˣ) := by
    refine (appLE_restrict_eval (secLocMap k hf hg i r) inf_le_right hV _).trans ?_
    refine (appLE_factor_via_specMap' (affChartι k hf hg i) _
      (secLocMap k hf hg i r) hfac2 htop2 _).trans ?_
    dsimp only [affCoordYOnU2]
    rw [openImmersionSecIso_hom_inv_apply' (R := affChartRing k f g i) (affChartι k hf hg i)]
    change φToR (φ (algebraMap (affChartRing k f g i) (Localization.Away e21)
      (affCoordY k f g i))) = _
    rw [secToAff_coordY k hf hg i, hinv_eq]
  have hrel : (vUnit : Localization.Away r) *
      algebraMap (secChartRing k f g i) (Localization.Away r) (secH k f g i) =
      algebraMap (secChartRing k f g i) (Localization.Away r) (secU k f g i) ^ 3 := by
    change algebraMap (secChartRing k f g i) (Localization.Away r) e12 *
      algebraMap (secChartRing k f g i) (Localization.Away r) (secH k f g i) = _
    rw [← hv_eq, ← map_mul, ← map_pow, secV_mul_secH]
  have hL : ev (sectionRestrict _ inf_le_left
      (secMonomial d (secUOnDiv k hf hg i) (secHOnDiv k hf hg i) m)) =
      secMonomial d
        (ev (sectionRestrict _ inf_le_left (secUOnDiv k hf hg i)))
        (ev (sectionRestrict _ inf_le_left (secHOnDiv k hf hg i))) m :=
    secMonomial_map (ev.comp (sectionRestrict _ inf_le_left)) d _ _ m
  have hR : ev (sectionRestrict _ inf_le_right
      (weierstrassMonomial (affCoordXOnU2 k hf hg i) (affCoordYOnU2 k hf hg i) m)) =
      weierstrassMonomial
        (ev (sectionRestrict _ inf_le_right (affCoordXOnU2 k hf hg i)))
        (ev (sectionRestrict _ inf_le_right (affCoordYOnU2 k hf hg i))) m :=
    weierstrassMonomial_map (ev.comp (sectionRestrict _ inf_le_right)) _ _ m
  rw [hL, map_mul, map_pow, hR, hu, hh, hx, hy]
  exact secMonomial_eq_u_pow_mul_monomial d _ _ vUnit hrel hm

/-! ## 2. The graded summand inclusions and `pushforwardFwd` -/

/-- The local generator section of `π_* 𝒪_X(dσ + nH)` over `π⁻¹(U_i)` corresponding to
pole order `o ∈ Option ↥(Finset.Icc 2 d)`. -/
private theorem summandLocalSection_match (d : ℕ) (o : Option ↥(Finset.Icc 2 d)) (i : Fin 3) :
    sectionRestrict (weierstrassCY3 k hf hg)
        (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
          (weierstrassPiP2 k 3 hf hg ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i ⊓
              weierstrassDivCover k hf hg (i, 2)) ⊓ weierstrassDivCover k hf hg (i, 1) ≤
            weierstrassPiP2 k 3 hf hg ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i ⊓
              weierstrassDivCover k hf hg (i, 1))
        (sectionRestrict (weierstrassCY3 k hf hg) inf_le_right
          (secMonomial d (secUOnDiv k hf hg i) (secHOnDiv k hf hg i) (poleOrder o))) =
      sectionRestrict (weierstrassCY3 k hf hg)
        (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
          (weierstrassPiP2 k 3 hf hg ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i ⊓
              weierstrassDivCover k hf hg (i, 2)) ⊓ weierstrassDivCover k hf hg (i, 1) ≤
            weierstrassDivCover k hf hg (i, 2) ⊓ weierstrassDivCover k hf hg (i, 1))
        (sectionRestrict (weierstrassCY3 k hf hg) inf_le_right (secUOnDiv k hf hg i)) ^ d *
      sectionRestrict (weierstrassCY3 k hf hg) inf_le_left
        (sectionRestrict (weierstrassCY3 k hf hg) inf_le_right
          (weierstrassMonomial (affCoordXOnU2 k hf hg i) (affCoordYOnU2 k hf hg i) (poleOrder o))) := by
  let V := (weierstrassPiP2 k 3 hf hg ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i ⊓
    weierstrassDivCover k hf hg (i, 2)) ⊓ weierstrassDivCover k hf hg (i, 1)
  have hV12 : V ≤ weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (i, 2) :=
    le_inf inf_le_right (inf_le_left.trans inf_le_right)
  have h := congrArg (sectionRestrict (weierstrassCY3 k hf hg) hV12)
    (secMonomial_overlap_12 k hf hg d i (poleOrder o) (poleOrder_zero_or_mem o))
  simpa only [map_mul, map_pow, sectionRestrict_comp] using h

def summandLocalSection (d : ℕ) (n : ℤ) (o : Option ↥(Finset.Icc 2 d)) (i : Fin 3) :
    (weierstrassDivCocycle k hf hg (d : ℤ) n).Sections
      (weierstrassPiP2 k 3 hf hg ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i) :=
  mkWeierstrassDivSection k hf hg d n i le_rfl
    (sectionRestrict (weierstrassCY3 k hf hg) inf_le_right
      (weierstrassMonomial (affCoordXOnU2 k hf hg i) (affCoordYOnU2 k hf hg i) (poleOrder o)))
    (sectionRestrict (weierstrassCY3 k hf hg) inf_le_right
      (secMonomial d (secUOnDiv k hf hg i) (secHOnDiv k hf hg i) (poleOrder o)))
    (summandLocalSection_match k hf hg d o i)

private theorem summandLocalSection_val_two (d : ℕ) (n : ℤ) (o : Option ↥(Finset.Icc 2 d))
    (i : Fin 3) :
    (summandLocalSection k hf hg d n o i).val (i, 2) =
      sectionRestrict (weierstrassCY3 k hf hg) inf_le_right
        (weierstrassMonomial (affCoordXOnU2 k hf hg i) (affCoordYOnU2 k hf hg i) (poleOrder o)) :=
  mkWeierstrassDivSection_val_two k hf hg d n i le_rfl _ _
    (summandLocalSection_match k hf hg d o i)

private theorem summandLocalSection_val_one (d : ℕ) (n : ℤ) (o : Option ↥(Finset.Icc 2 d))
    (i : Fin 3) :
    (summandLocalSection k hf hg d n o i).val (i, 1) =
      sectionRestrict (weierstrassCY3 k hf hg) inf_le_right
        (secMonomial d (secUOnDiv k hf hg i) (secHOnDiv k hf hg i) (poleOrder o)) :=
  mkWeierstrassDivSection_val_one k hf hg d n i le_rfl _ _
    (summandLocalSection_match k hf hg d o i)

/-- The transition identity for `summandLocalSection` over `π⁻¹(U_i ⊓ U_j)`. -/
private theorem summandLocalSection_compat_vals (d : ℕ) (n : ℤ) (o : Option ↥(Finset.Icc 2 d))
    (i j : Fin 3) (V : (ProjectiveSpace k (Fin 3)).Opens)
    (hi : V ≤ ProjectiveSpace.coordinateOpen k (Fin 3) i)
    (hj : V ≤ ProjectiveSpace.coordinateOpen k (Fin 3) j) :
    let X := weierstrassCY3 k hf hg
    let π := weierstrassPiP2 k 3 hf hg
    let r : Γ(X, π ⁻¹ᵁ V) :=
      (π.appLE V (π ⁻¹ᵁ V) le_rfl).hom
        ((((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).zpow (-(pushTwist d n o))).transitionOn
          i j hi hj).val)
    (sectionRestrict X (inf_le_inf (fun _ hx => hj hx) le_rfl)
        ((summandLocalSection k hf hg d n o j).val (i, 2)) =
      sectionRestrict X inf_le_left r *
        sectionRestrict X (inf_le_inf (fun _ hx => hi hx) le_rfl)
          ((summandLocalSection k hf hg d n o i).val (i, 2))) ∧
    (sectionRestrict X (inf_le_inf (fun _ hx => hj hx) le_rfl)
        ((summandLocalSection k hf hg d n o j).val (i, 1)) =
      sectionRestrict X inf_le_left r *
        sectionRestrict X (inf_le_inf (fun _ hx => hi hx) le_rfl)
          ((summandLocalSection k hf hg d n o i).val (i, 1))) := by
  let X := weierstrassCY3 k hf hg
  let π := weierstrassPiP2 k 3 hf hg
  let c := weierstrassDivCocycle k hf hg (d : ℤ) n
  let cB := weierstrassBaseDivCocycle k hf hg
  let m := poleOrder o
  have hV_pi : π ⁻¹ᵁ V ≤ π ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i := fun _ hx => hi hx
  have hV_pj : π ⁻¹ᵁ V ≤ π ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) j := fun _ hx => hj hx
  have hscalar : ∀ (α β : Fin 4) {W : X.Opens}
      (hWi : W ≤ weierstrassDivCover k hf hg (i, α))
      (hWj : W ≤ weierstrassDivCover k hf hg (j, β))
      (hWV : W ≤ π ⁻¹ᵁ V),
      sectionRestrict X hWV ((π.appLE V (π ⁻¹ᵁ V) le_rfl).hom
        ((((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).zpow (-(pushTwist d n o))).transitionOn
          i j hi hj).val)) =
      ((cB.transitionOn (i, α) (j, β) hWi hWj : (Γ(X, W))ˣ) ^ (3 * (m : ℤ) - n)).val := by
    intro α β W hWi hWj hWV
    have hVij : V ≤ ProjectiveSpace.coordinateOpen k (Fin 3) i ⊓
        ProjectiveSpace.coordinateOpen k (Fin 3) j := le_inf hi hj
    have hWij : W ≤ π ⁻¹ᵁ (ProjectiveSpace.coordinateOpen k (Fin 3) i ⊓
        ProjectiveSpace.coordinateOpen k (Fin 3) j) :=
      hWV.trans (fun _ hx => hVij hx)
    have hneg : -(pushTwist d n o) = 3 * (m : ℤ) - n := by
      dsimp only [pushTwist, m]; ring
    have hL : sectionRestrict X hWV ((π.appLE V (π ⁻¹ᵁ V) le_rfl).hom
        ((((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).zpow (-(pushTwist d n o))).transitionOn
          i j hi hj).val)) =
        ((Units.map (π.appLE (ProjectiveSpace.coordinateOpen k (Fin 3) i ⊓
          ProjectiveSpace.coordinateOpen k (Fin 3) j) W hWij).hom.toMonoidHom
          ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).transition i j)) ^
            (3 * (m : ℤ) - n) : (Γ(X, W))ˣ).val := by
      have hm1 : (((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).zpow
            (-(pushTwist d n o))).transitionOn i j hi hj).val =
          ((Units.map (sectionRestrict (ProjectiveSpace k (Fin 3)) hVij).toMonoidHom
            ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).transition i j)) ^
              (3 * (m : ℤ) - n) : (Γ(ProjectiveSpace k (Fin 3), V))ˣ).val := by
        simp only [UnitCocycle.transitionOn, UnitCocycle.zpow_transition, hneg, map_zpow]
      rw [hm1]
      have hunit_L : (π.appLE V (π ⁻¹ᵁ V) le_rfl).hom
          (Units.map (sectionRestrict (ProjectiveSpace k (Fin 3)) hVij).toMonoidHom
            ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).transition i j) ^
              (3 * (m : ℤ) - n)).val =
          (Units.map (π.appLE V (π ⁻¹ᵁ V) le_rfl).hom.toMonoidHom
            (Units.map (sectionRestrict (ProjectiveSpace k (Fin 3)) hVij).toMonoidHom
              ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).transition i j)) ^
                (3 * (m : ℤ) - n)).val :=
        congrArg Units.val (map_zpow (Units.map (π.appLE V (π ⁻¹ᵁ V) le_rfl).hom.toMonoidHom)
          (Units.map (sectionRestrict (ProjectiveSpace k (Fin 3)) hVij).toMonoidHom
            ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).transition i j))
          (3 * (m : ℤ) - n))
      change sectionRestrict X hWV ((π.appLE V (π ⁻¹ᵁ V) le_rfl).hom
        ((Units.map (sectionRestrict _ hVij).toMonoidHom
          ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).transition i j) ^
            (3 * (m : ℤ) - n)).val)) = _
      rw [hunit_L]
      have harg : sectionRestrict X hWV ((π.appLE V (π ⁻¹ᵁ V) le_rfl).hom
          (sectionRestrict (ProjectiveSpace k (Fin 3)) hVij
            ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).transition i j).val)) =
          (π.appLE _ W hWij).hom
            ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).transition i j).val := by
        have hpreV : π ⁻¹ᵁ V ≤ π ⁻¹ᵁ (ProjectiveSpace.coordinateOpen k (Fin 3) i ⊓
            ProjectiveSpace.coordinateOpen k (Fin 3) j) := fun _ hx => hVij hx
        have hstep1 : (π.appLE V (π ⁻¹ᵁ V) le_rfl).hom
              (sectionRestrict (ProjectiveSpace k (Fin 3)) hVij
                ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).transition i j).val) =
            (π.appLE (ProjectiveSpace.coordinateOpen k (Fin 3) i ⊓
                ProjectiveSpace.coordinateOpen k (Fin 3) j) (π ⁻¹ᵁ V) hpreV).hom
              ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).transition i j).val :=
          congrArg (fun φ : Γ(ProjectiveSpace k (Fin 3),
                ProjectiveSpace.coordinateOpen k (Fin 3) i ⊓
                ProjectiveSpace.coordinateOpen k (Fin 3) j) ⟶ Γ(X, π ⁻¹ᵁ V) => φ.hom _)
            (π.map_appLE le_rfl (homOfLE hVij).op)
        have hstep2 : sectionRestrict X hWV
            ((π.appLE (ProjectiveSpace.coordinateOpen k (Fin 3) i ⊓
                ProjectiveSpace.coordinateOpen k (Fin 3) j) (π ⁻¹ᵁ V) hpreV).hom
              ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).transition i j).val) =
            (π.appLE (ProjectiveSpace.coordinateOpen k (Fin 3) i ⊓
                ProjectiveSpace.coordinateOpen k (Fin 3) j) W hWij).hom
              ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).transition i j).val :=
          congrArg (fun φ : Γ(ProjectiveSpace k (Fin 3),
                ProjectiveSpace.coordinateOpen k (Fin 3) i ⊓
                ProjectiveSpace.coordinateOpen k (Fin 3) j) ⟶ Γ(X, W) => φ.hom _)
            (π.appLE_map hpreV (homOfLE hWV).op)
        exact (congrArg (sectionRestrict X hWV) hstep1).trans hstep2
      let u0 := Units.map (sectionRestrict (ProjectiveSpace k (Fin 3)) hVij).toMonoidHom
        ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).transition i j)
      have hz := congrArg Units.val
        (map_zpow (Units.map (sectionRestrict X hWV).toMonoidHom)
          (Units.map (π.appLE V (π ⁻¹ᵁ V) le_rfl).hom.toMonoidHom u0) (3 * (m : ℤ) - n))
      refine hz.trans ?_
      congr 1; congr 1; apply Units.ext; exact harg
    have hR : (cB.transitionOn (i, α) (j, β) hWi hWj : (Γ(X, W))ˣ).val =
        (π.appLE (ProjectiveSpace.coordinateOpen k (Fin 3) i ⊓
          ProjectiveSpace.coordinateOpen k (Fin 3) j) W hWij).hom
          ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).transition i j).val := by
      dsimp only [cB, weierstrassBaseDivCocycle, UnitCocycle.transitionOn,
        UnitCocycle.pullbackCocycle]
      change sectionRestrict X (le_inf hWi hWj)
        (sectionRestrict X _
          ((π.appLE _ _ _).hom
            ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).transition i j).val)) = _
      rw [sectionRestrict_comp]
      have hpre_le : π ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i ⊓
            π ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) j ≤
          π ⁻¹ᵁ (ProjectiveSpace.coordinateOpen k (Fin 3) i ⊓
            ProjectiveSpace.coordinateOpen k (Fin 3) j) := fun _ hx => hx
      have hW_pre : W ≤ π ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i ⊓
            π ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) j := hWij
      exact congrArg (fun φ : Γ(ProjectiveSpace k (Fin 3), _) ⟶ Γ(X, W) => φ.hom _)
        (π.appLE_map hpre_le (homOfLE hW_pre).op)
    have hR_unit : cB.transitionOn (i, α) (j, β) hWi hWj =
        Units.map (π.appLE (ProjectiveSpace.coordinateOpen k (Fin 3) i ⊓
          ProjectiveSpace.coordinateOpen k (Fin 3) j) W hWij).hom.toMonoidHom
          ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).transition i j) :=
      Units.ext hR
    change sectionRestrict X hWV _ = _
    rw [hL, ← hR_unit]
  have h2_eq : ∀ {W : X.Opens} (hWV : W ≤ π ⁻¹ᵁ V)
      (hWi : W ≤ weierstrassDivCover k hf hg (i, 2))
      (hWj : W ≤ weierstrassDivCover k hf hg (j, 2)),
      sectionRestrict X (le_inf (hWV.trans hV_pj) hWi)
          ((summandLocalSection k hf hg d n o j).val (i, 2)) =
        sectionRestrict X hWV ((π.appLE V (π ⁻¹ᵁ V) le_rfl).hom
          ((((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).zpow (-(pushTwist d n o))).transitionOn
            i j hi hj).val)) *
          sectionRestrict X (le_inf (hWV.trans hV_pi) hWi)
            ((summandLocalSection k hf hg d n o i).val (i, 2)) := by
    intro W hWV hWi hWj
    rw [show sectionRestrict X (le_inf (hWV.trans hV_pj) hWi)
          ((summandLocalSection k hf hg d n o j).val (i, 2)) =
        (c.transitionOn (i, 2) (j, 2) hWi hWj).val *
          sectionRestrict X (le_inf (hWV.trans hV_pj) hWj)
            ((summandLocalSection k hf hg d n o j).val (j, 2)) by
        have h := (summandLocalSection k hf hg d n o j).property W
          (hWV.trans hV_pj) (i, 2) (j, 2) hWi hWj
        simpa only [sectionRestrict_comp] using h]
    rw [summandLocalSection_val_two, summandLocalSection_val_two]
    simp only [X, sectionRestrict_comp]
    have hmon := congrArg (sectionRestrict (weierstrassCY3 k hf hg) (le_inf hWi hWj))
      (affMonomial_transition k hf hg i j m (by
        rcases poleOrder_zero_or_mem o with h | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h))
    simp only [map_mul, map_pow, sectionRestrict_comp] at hmon
    rw [hmon]
    have hctr : (c.transitionOn (i, 2) (j, 2) hWi hWj).val =
        ((cB.transitionOn (i, 2) (j, 2) hWi hWj : (Γ(X, W))ˣ) ^ (-n)).val := by
      dsimp only [c, weierstrassDivCocycle, UnitCocycle.transitionOn]
      simp only [UnitCocycle.mul_transition, UnitCocycle.zpow_transition, map_mul, map_zpow]
      have hsig : (weierstrassSigmaCocycle k hf hg).transitionOn (i, 2) (j, 2) hWi hWj = 1 := by
        apply Units.ext
        simp [UnitCocycle.transitionOn, weierstrassSigmaCocycle, weierstrassSigmaTransition]
      change (((weierstrassSigmaCocycle k hf hg).transitionOn (i, 2) (j, 2) hWi hWj) ^ (d : ℤ) *
        (cB.transitionOn (i, 2) (j, 2) hWi hWj) ^ (-n)).val = _
      rw [hsig, one_zpow, one_mul]
      rfl
    rw [hctr, ← mul_assoc]
    rw [show sectionRestrict (weierstrassCY3 k hf hg) (le_inf hWi hWj)
          ((weierstrassBaseDivCocycle k hf hg).transition (i, 2) (j, 2)).val =
        (cB.transitionOn (i, 2) (j, 2) hWi hWj).val from rfl]
    have hexp : ((cB.transitionOn (i, 2) (j, 2) hWi hWj) ^ (-n)).val *
        (cB.transitionOn (i, 2) (j, 2) hWi hWj).val ^ (3 * m) =
        ((cB.transitionOn (i, 2) (j, 2) hWi hWj) ^ (3 * (m : ℤ) - n)).val := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast _ (3 * m), ← Units.val_mul, ← zpow_add]
      congr 2; push_cast; ring
    rw [hexp, ← hscalar 2 2 hWi hWj hWV]
  refine ⟨?_, ?_⟩
  · let W := π ⁻¹ᵁ V ⊓ weierstrassDivCover k hf hg (i, 2)
    have hWi : W ≤ weierstrassDivCover k hf hg (i, 2) := inf_le_right
    have hWj : W ≤ weierstrassDivCover k hf hg (j, 2) :=
      fun _ hx => weierstrassU9_two_inf_pi_le k hf hg j i ⟨hWi hx, (inf_le_left.trans hV_pj) hx⟩
    change sectionRestrict X (inf_le_inf hV_pj le_rfl)
        ((summandLocalSection k hf hg d n o j).val (i, 2)) =
      sectionRestrict X inf_le_left ((π.appLE V (π ⁻¹ᵁ V) le_rfl).hom _) *
        sectionRestrict X (inf_le_inf hV_pi le_rfl)
          ((summandLocalSection k hf hg d n o i).val (i, 2))
    simpa only [sectionRestrict_comp] using h2_eq inf_le_left hWi hWj
  · let W := π ⁻¹ᵁ V ⊓ weierstrassDivCover k hf hg (i, 1)
    let T (r : Fin 2) : X.Opens :=
      if r = 0 then W ⊓ weierstrassDivCover k hf hg (j, 1)
      else W ⊓ weierstrassDivCover k hf hg (j, 2)
    have hTcov : W ≤ ⨆ r : Fin 2, T r := by
      intro x hx
      rcases pi_preimage_coordinateOpen_le_sup k hf hg j (hV_pj hx.1) with hx2 | hx1
      · exact Opens.mem_iSup.mpr ⟨1, ⟨hx, hx2⟩⟩
      · exact Opens.mem_iSup.mpr ⟨0, ⟨hx, hx1⟩⟩
    apply X.sheaf.eq_of_locally_eq' T W (fun r => homOfLE (by fin_cases r <;> exact inf_le_left)) hTcov
    intro r
    fin_cases r
    · let W0 := T 0
      have hWi : W0 ≤ weierstrassDivCover k hf hg (i, 1) := inf_le_left.trans inf_le_right
      have hWj : W0 ≤ weierstrassDivCover k hf hg (j, 1) := inf_le_right
      have hW0V : W0 ≤ π ⁻¹ᵁ V := inf_le_left.trans inf_le_left
      let bU : (Γ(X, W0))ˣ := cB.transitionOn (i, 1) (j, 1) hWi hWj
      have hu_tr : sectionRestrict (weierstrassCY3 k hf hg) hWi (secUOnDiv k hf hg i) =
          (bU : Γ(weierstrassCY3 k hf hg, W0)) ^ 3 *
            sectionRestrict (weierstrassCY3 k hf hg) hWj (secUOnDiv k hf hg j) := by
        have h := congrArg (sectionRestrict (weierstrassCY3 k hf hg) (le_inf hWi hWj))
          (secUOnDiv_transition k hf hg i j)
        rw [show (bU : Γ(weierstrassCY3 k hf hg, W0)) =
            sectionRestrict (weierstrassCY3 k hf hg) (le_inf hWi hWj)
              ((weierstrassBaseDivCocycle k hf hg).transition (i, 1) (j, 1)).val from rfl]
        simpa only [map_mul, map_pow, sectionRestrict_comp] using h
      have hh_tr : sectionRestrict (weierstrassCY3 k hf hg) hWj (secHOnDiv k hf hg j) =
          sectionRestrict (weierstrassCY3 k hf hg) hWi (secHOnDiv k hf hg i) := by
        have h := congrArg (sectionRestrict (weierstrassCY3 k hf hg) (le_inf hWi hWj))
          (secHOnDiv_transition k hf hg i j)
        simpa only [sectionRestrict_comp] using h.symm
      have hsc : sectionRestrict X hWi
            (secMonomial d (secUOnDiv k hf hg i) (secHOnDiv k hf hg i) m) =
          (bU : Γ(X, W0)) ^ (3 * (d - m)) *
            sectionRestrict X hWj
              (secMonomial d (secUOnDiv k hf hg j) (secHOnDiv k hf hg j) m) := by
        rw [secMonomial_map (sectionRestrict X hWi), secMonomial_map (sectionRestrict X hWj),
          hu_tr, hh_tr, secMonomial_scale]
      have hctr : (c.transitionOn (i, 1) (j, 1) hWi hWj).val =
          (bU ^ (3 * (d : ℤ) - n)).val := by
        dsimp only [c, weierstrassDivCocycle, UnitCocycle.transitionOn]
        simp only [UnitCocycle.mul_transition, UnitCocycle.zpow_transition, map_mul, map_zpow]
        have hsig : (weierstrassSigmaCocycle k hf hg).transitionOn (i, 1) (j, 1) hWi hWj = bU ^ 3 := by
          apply Units.ext
          simp [UnitCocycle.transitionOn, weierstrassSigmaCocycle, weierstrassSigmaTransition, bU, cB]
        change (((weierstrassSigmaCocycle k hf hg).transitionOn (i, 1) (j, 1) hWi hWj) ^ (d : ℤ) *
          bU ^ (-n)).val = _
        rw [hsig, ← zpow_natCast, ← zpow_mul, ← zpow_add]
        congr 2
      change sectionRestrict X inf_le_left
          (sectionRestrict X (inf_le_inf hV_pj le_rfl)
            ((summandLocalSection k hf hg d n o j).val (i, 1))) =
        sectionRestrict X inf_le_left
          (sectionRestrict X inf_le_left ((π.appLE V (π ⁻¹ᵁ V) le_rfl).hom _) *
            sectionRestrict X (inf_le_inf hV_pi le_rfl)
              ((summandLocalSection k hf hg d n o i).val (i, 1)))
      rw [show sectionRestrict X inf_le_left
            (sectionRestrict X (inf_le_inf hV_pj le_rfl)
              ((summandLocalSection k hf hg d n o j).val (i, 1))) =
          (c.transitionOn (i, 1) (j, 1) hWi hWj).val *
            sectionRestrict X (le_inf (hW0V.trans hV_pj) hWj)
              ((summandLocalSection k hf hg d n o j).val (j, 1)) by
          have h := (summandLocalSection k hf hg d n o j).property W0
            (hW0V.trans hV_pj) (i, 1) (j, 1) hWi hWj
          simpa only [sectionRestrict_comp] using h]
      rw [summandLocalSection_val_one, summandLocalSection_val_one]
      simp only [X, map_mul, sectionRestrict_comp]
      dsimp only [m] at hsc
      rw [hctr, hsc, hscalar 1 1 hWi hWj hW0V, ← mul_assoc]
      have hexp : (bU ^ (3 * (d : ℤ) - n)).val =
          (bU ^ (3 * (m : ℤ) - n)).val * (bU : Γ(X, W0)) ^ (3 * (d - m)) := by
        have hm_le : m ≤ d := poleOrder_le o
        rw [← Units.val_pow_eq_pow_val, ← zpow_natCast _ (3 * (d - m)), ← Units.val_mul, ← zpow_add]
        congr 2
        have hsub : ((d - m : ℕ) : ℤ) = (d : ℤ) - (m : ℤ) := Int.ofNat_sub hm_le
        push_cast; rw [hsub]; ring
      rw [hexp]
    · let W1 := T 1
      have hWi1 : W1 ≤ weierstrassDivCover k hf hg (i, 1) := inf_le_left.trans inf_le_right
      have hWj2 : W1 ≤ weierstrassDivCover k hf hg (j, 2) := inf_le_right
      have hW1V : W1 ≤ π ⁻¹ᵁ V := inf_le_left.trans inf_le_left
      have hWi2 : W1 ≤ weierstrassDivCover k hf hg (i, 2) :=
        fun _ hx => weierstrassU9_two_inf_pi_le k hf hg i j ⟨hWj2 hx, (hW1V.trans hV_pi) hx⟩
      have hcomp_i := (summandLocalSection k hf hg d n o i).property W1
        (hW1V.trans hV_pi) (i, 1) (i, 2) hWi1 hWi2
      have hcomp_j := (summandLocalSection k hf hg d n o j).property W1
        (hW1V.trans hV_pj) (i, 1) (i, 2) hWi1 hWi2
      change sectionRestrict X inf_le_left
          (sectionRestrict X (inf_le_inf hV_pj le_rfl)
            ((summandLocalSection k hf hg d n o j).val (i, 1))) =
        sectionRestrict X inf_le_left
          (sectionRestrict X inf_le_left ((π.appLE V (π ⁻¹ᵁ V) le_rfl).hom _) *
            sectionRestrict X (inf_le_inf hV_pi le_rfl)
              ((summandLocalSection k hf hg d n o i).val (i, 1)))
      simp only [map_mul, sectionRestrict_comp]
      rw [hcomp_j, hcomp_i, h2_eq hW1V hWi2 hWj2]
      ring

private lemma appLE_preimage_eq_app' {X Y : Scheme.{0}} (f : X ⟶ Y) (V : Y.Opens) :
    f.appLE V (f ⁻¹ᵁ V) le_rfl = f.app V := by
  rw [Scheme.Hom.appLE]
  exact (congrArg (f.app V ≫ ·) (X.presheaf.map_id _)).trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private lemma pushforward_smul_val {X Y : Scheme.{0}} {ι : Type} {U : ι → X.Opens}
    (f : X ⟶ Y) (c : UnitCocycle U) (hU : iSup U = ⊤)
    (V : Y.Opens) (r : Γ(Y, V))
    (s : c.Sections (f ⁻¹ᵁ V)) (p : ι) :
    ((@HSMul.hSMul (Γ(Y, V))
        (((Scheme.Modules.pushforward f).obj (c.lineBundle hU).val).val.obj (op V))
        (((Scheme.Modules.pushforward f).obj (c.lineBundle hU).val).val.obj (op V))
        _ r s : c.Sections (f ⁻¹ᵁ V)).val p) =
      sectionRestrict X (inf_le_left : f ⁻¹ᵁ V ⊓ U p ≤ f ⁻¹ᵁ V)
        ((f.appLE V (f ⁻¹ᵁ V) le_rfl).hom r) * s.val p := by
  have happ : (f.app V).hom r = (f.appLE V (f ⁻¹ᵁ V) le_rfl).hom r :=
    (congrArg (fun m : Γ(Y, V) ⟶ Γ(X, f ⁻¹ᵁ V) => m.hom r) (appLE_preimage_eq_app' f V)).symm
  exact congrArg (fun a : Γ(X, f ⁻¹ᵁ V) =>
    sectionRestrict X (inf_le_left : f ⁻¹ᵁ V ⊓ U p ≤ f ⁻¹ᵁ V) a * s.val p) happ

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private lemma pushforward_map_val {X Y : Scheme.{0}} {ι : Type} {U : ι → X.Opens}
    (f : X ⟶ Y) (c : UnitCocycle U) (hU : iSup U = ⊤)
    {V W : Y.Opens} (hVW : V ≤ W)
    (s : c.Sections (f ⁻¹ᵁ W)) (p : ι) :
    ((((Scheme.Modules.pushforward f).obj (c.lineBundle hU).val).val.map (homOfLE hVW).op s :
        c.Sections (f ⁻¹ᵁ V)).val p) =
      sectionRestrict X (inf_le_inf (fun _ hx => hVW hx) le_rfl) (s.val p) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Genuine sheaf morphism `𝒪_{ℙ²}(n - 3j) ⟶ π_* 𝒪_X(dσ + nH)` for pole order `j`. -/
def summandIncl (d : ℕ) (n : ℤ) (o : Option ↥(Finset.Icc 2 d)) :
    ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist d n o) ⟶
      (Scheme.Modules.pushforward (weierstrassPiP2 k 3 hf hg)).obj
        (weierstrassDivLineBundle k hf hg (d : ℤ) n).val :=
  ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).zpow (-(pushTwist d n o))).homOfLocalSections
    ((Scheme.Modules.pushforward (weierstrassPiP2 k 3 hf hg)).obj
      (weierstrassDivLineBundle k hf hg (d : ℤ) n).val)
    (ProjectiveSpace.iSup_coordinateOpen_eq_top k (Fin 3))
    (summandLocalSection k hf hg d n o)
    (fun i j V hi hj => by
      have hpi_i : weierstrassPiP2 k 3 hf hg ⁻¹ᵁ V ≤
          weierstrassPiP2 k 3 hf hg ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i :=
        fun _ hx => hi hx
      have ⟨h2, h1⟩ := summandLocalSection_compat_vals k hf hg d n o i j V hi hj
      apply weierstrassDiv_section_ext k hf hg (d : ℤ) n i hpi_i
      · dsimp only [weierstrassDivLineBundle]
        rw [pushforward_map_val, pushforward_smul_val, pushforward_map_val]
        exact h2
      · dsimp only [weierstrassDivLineBundle]
        rw [pushforward_map_val, pushforward_smul_val, pushforward_map_val]
        exact h1)

/-- The graded pushforward morphism
`⨁_{o ∈ {0} ∪ [2, d]} 𝒪_{ℙ²}(n - 3 poleOrder o) ⟶ π_* 𝒪_X(dσ + nH)` in `ℙ²_k.Modules`. -/
def pushforwardFwd (d : ℕ) (n : ℤ) :
    (⨁ fun o : Option ↥(Finset.Icc 2 d) =>
      ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist d n o)) ⟶
    (Scheme.Modules.pushforward (weierstrassPiP2 k 3 hf hg)).obj
      (weierstrassDivLineBundle k hf hg (d : ℤ) n).val :=
  biproduct.desc (summandIncl k hf hg d n)

/-- Componentwise evaluation of `pushforwardFwd` on any open `V ⊆ ℙ²_k`. -/
def fwdTuple (d : ℕ) (n : ℤ) (V : (ProjectiveSpace k (Fin 3)).Opens)
    (t : ∀ o : Option ↥(Finset.Icc 2 d),
      (ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist d n o)).val.obj (op V)) :
    (weierstrassDivCocycle k hf hg (d : ℤ) n).Sections (weierstrassPiP2 k 3 hf hg ⁻¹ᵁ V) :=
  ∑ o : Option ↥(Finset.Icc 2 d), (summandIncl k hf hg d n o).val.app (op V) (t o)

/-! ## 3. Local bijectivity on `p2Open i a` and the sheaf isomorphism -/

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem fwdTuple_restrict (d : ℕ) (n : ℤ) {V W : (ProjectiveSpace k (Fin 3)).Opens}
    (hVW : V ≤ W)
    (t : ∀ o : Option ↥(Finset.Icc 2 d),
      (ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist d n o)).val.obj (op W)) :
    (weierstrassDivCocycle k hf hg (d : ℤ) n).restrictSections
        (show weierstrassPiP2 k 3 hf hg ⁻¹ᵁ V ≤ weierstrassPiP2 k 3 hf hg ⁻¹ᵁ W from
          fun _ hx => hVW hx)
        (fwdTuple k hf hg d n W t) =
      fwdTuple k hf hg d n V (fun o =>
        (ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist d n o)).val.map (homOfLE hVW).op (t o)) := by
  dsimp only [fwdTuple]
  rw [map_sum]
  apply Finset.sum_congr rfl; intro o _
  exact (congrArg (fun φ => φ.hom (t o))
    ((summandIncl k hf hg d n o).val.naturality (homOfLE hVW).op)).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem fwdTuple_p2Open_two_eval (d : ℕ) (n : ℤ) (i : Fin 3) (a : MvPolynomial (Fin 2) k)
    (t : ∀ o : Option ↥(Finset.Icc 2 d),
      (ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist d n o)).val.obj (op (p2Open k i a))) :
    let A := Localization.Away a
    let fA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i f)
    let gA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i g)
    let aW : affChartRing k f g i :=
      Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k a)
    let hV := pi_preimage_p2Open_inf_u2 k hf hg i a
    let c : Option ↥(Finset.Icc 2 d) → A := fun o =>
      (openImmersionSecIso (p2LocMap k i a)).hom.hom
        (((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).zpow (-(pushTwist d n o))).localSectionsEquiv
          i (p2Open_le_coordinateOpen k i a) (t o))
    affChartAwayIso k f g i a
      ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away aW))).hom.hom
        (((affLocMap k hf hg i aW).appLE _ ⊤
          (openImmersion_top_le (affLocMap k hf hg i aW) hV.symm)).hom
          ((fwdTuple k hf hg d n (p2Open k i a) t).val (i, 2)))) =
      ∑ o : Option ↥(Finset.Icc 2 d),
        affWeierstrassBaseHom A fA gA (c o) *
          weierstrassMonomial (affWeierstrassX A fA gA) (affWeierstrassY A fA gA) (poleOrder o) := by
  intro A fA gA aW hV c
  let htopV := openImmersion_top_le (affLocMap k hf hg i aW) hV.symm
  let htop2 : (⊤ : (Spec (CommRingCat.of (Localization.Away aW))).Opens) ≤
      affLocMap k hf hg i aW ⁻¹ᵁ weierstrassDivCover k hf hg (i, 2) :=
    htopV.trans (fun _ hx => hx.2)
  let baseToAff : A →+* Localization.Away aW :=
    Localization.awayLift
      ((algebraMap (affChartRing k f g i) (Localization.Away aW)).comp
        ((Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))).comp (baseIncl k)))
      a (IsLocalization.Away.algebraMap_isUnit aW)
  have hpi_fac : affLocMap k hf hg i aW ≫ weierstrassPiP2 k 3 hf hg =
      Spec.map (CommRingCat.ofHom baseToAff) ≫ p2LocMap k i a := by
    dsimp only [affLocMap, affChartι, p2LocMap]
    rw [Category.assoc, weierstrassGlue_ι_pi_p2, ← Category.assoc, specMap_comp_two',
      ← Category.assoc, specMap_comp_two', awayLift_comp_algebraMap']
  have hbase_iso : (affChartAwayIso k f g i a).toRingHom.comp baseToAff =
      affWeierstrassBaseHom A fA gA := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    apply RingHom.ext; intro p
    simp only [RingHom.comp_apply, baseToAff]
    rw [awayLift_apply']
    dsimp only [A, fA, gA, aW]
    exact affChartAwayIso_base k f g i a p
  have hev_base : ∀ r : Γ(ProjectiveSpace k (Fin 3), p2Open k i a),
      affChartAwayIso k f g i a
        ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away aW))).hom.hom
          (((affLocMap k hf hg i aW).appLE _ ⊤ htopV).hom
            (sectionRestrict (weierstrassCY3 k hf hg) inf_le_left
              (((weierstrassPiP2 k 3 hf hg).appLE (p2Open k i a) _ le_rfl).hom r)))) =
        affWeierstrassBaseHom A fA gA ((openImmersionSecIso (p2LocMap k i a)).hom.hom r) := by
    intro r
    have htop1_base : (⊤ : (Spec (CommRingCat.of (Localization.Away aW))).Opens) ≤
        affLocMap k hf hg i aW ⁻¹ᵁ (weierstrassPiP2 k 3 hf hg ⁻¹ᵁ p2Open k i a) :=
      fun _ hx => (htopV hx).1
    have hcomp := congrArg (fun φ => φ.hom r)
      (Scheme.Hom.appLE_comp_appLE (affLocMap k hf hg i aW) (weierstrassPiP2 k 3 hf hg)
        (p2Open k i a) (weierstrassPiP2 k 3 hf hg ⁻¹ᵁ p2Open k i a) ⊤ le_rfl
        htop1_base)
    have hr := appLE_restrict_eval (affLocMap k hf hg i aW) inf_le_left hV.symm
      (((weierstrassPiP2 k 3 hf hg).appLE (p2Open k i a) _ le_rfl).hom r)
    rw [hr]
    change affChartAwayIso k f g i a
      ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away aW))).hom.hom
        (((weierstrassPiP2 k 3 hf hg).appLE (p2Open k i a) _ le_rfl ≫
          (affLocMap k hf hg i aW).appLE _ ⊤ htop1_base).hom r)) = _
    rw [hcomp]
    have hfac := appLE_factor_via_specMap' (p2LocMap k i a) baseToAff
      (affLocMap k hf hg i aW ≫ weierstrassPiP2 k 3 hf hg) hpi_fac.symm
      htop1_base r
    dsimp only [p2Open]
    rw [hfac]
    exact congrArg (fun φ : Localization.Away a →+* affWeierstrassRing A fA gA =>
      φ ((openImmersionSecIso (p2LocMap k i a)).hom.hom r)) hbase_iso
  let ev : Γ(weierstrassCY3 k hf hg,
      weierstrassPiP2 k 3 hf hg ⁻¹ᵁ p2Open k i a ⊓ weierstrassDivCover k hf hg (i, 2)) →+*
      affWeierstrassRing A fA gA :=
    (affChartAwayIso k f g i a).toRingHom.comp
      ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away aW))).hom.hom.comp
        ((affLocMap k hf hg i aW).appLE _ ⊤ htopV).hom)
  change ev ((fwdTuple k hf hg d n (p2Open k i a) t).val (i, 2)) = _
  have hsum : (fwdTuple k hf hg d n (p2Open k i a) t).val (i, 2) =
      ∑ o, ((summandIncl k hf hg d n o).val.app (op (p2Open k i a)) (t o)).val (i, 2) := by
    dsimp only [fwdTuple]
    have haux : ∀ (s : Finset (Option ↥(Finset.Icc 2 d)))
        (g : Option ↥(Finset.Icc 2 d) →
          (weierstrassDivCocycle k hf hg (d : ℤ) n).Sections
            (weierstrassPiP2 k 3 hf hg ⁻¹ᵁ p2Open k i a)),
        (∑ o ∈ s, g o).val (i, 2) = ∑ o ∈ s, (g o).val (i, 2) := by
      intro s g; induction s using Finset.cons_induction with
      | empty => rfl
      | cons x s hx ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact congrArg₂ (· + ·) rfl ih
    exact haux Finset.univ _
  rw [hsum, map_sum]
  apply Finset.sum_congr rfl; intro o _
  rw [show (summandIncl k hf hg d n o).val.app (op (p2Open k i a)) (t o) =
      ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).zpow (-(pushTwist d n o))).localSectionsEquiv
        i (p2Open_le_coordinateOpen k i a) (t o) •
      ((Scheme.Modules.pushforward (weierstrassPiP2 k 3 hf hg)).obj
        (weierstrassDivLineBundle k hf hg (d : ℤ) n).val).val.map
          (homOfLE (p2Open_le_coordinateOpen k i a)).op
          (summandLocalSection k hf hg d n o i) from
    UnitCocycle.homOfLocalSections_apply _ _ _ _ _ i (p2Open k i a)
      (p2Open_le_coordinateOpen k i a) (t o)]
  dsimp only [weierstrassDivLineBundle]
  rw [pushforward_smul_val, pushforward_map_val]
  rw [summandLocalSection_val_two, sectionRestrict_comp, map_mul]
  congr 1
  · exact hev_base _
  · have hmono := weierstrassMonomial_map
      (ev.comp (sectionRestrict (weierstrassCY3 k hf hg)
        (inf_le_right : weierstrassPiP2 k 3 hf hg ⁻¹ᵁ p2Open k i a ⊓
          weierstrassDivCover k hf hg (i, 2) ≤ weierstrassDivCover k hf hg (i, 2))))
      (affCoordXOnU2 k hf hg i) (affCoordYOnU2 k hf hg i) (poleOrder o)
    have hx : ev (sectionRestrict (weierstrassCY3 k hf hg) inf_le_right
        (affCoordXOnU2 k hf hg i)) = affWeierstrassX A fA gA :=
      (congrArg (affChartAwayIso k f g i a)
        ((appLE_restrict_eval (affLocMap k hf hg i aW) inf_le_right hV.symm
          (affCoordXOnU2 k hf hg i)).trans
          (affLocMap_appLE_coord k hf hg i aW (affCoordX k f g i) htop2))).trans
        (affChartAwayIso_coordX k f g i a)
    have hy : ev (sectionRestrict (weierstrassCY3 k hf hg) inf_le_right
        (affCoordYOnU2 k hf hg i)) = affWeierstrassY A fA gA :=
      (congrArg (affChartAwayIso k f g i a)
        ((appLE_restrict_eval (affLocMap k hf hg i aW) inf_le_right hV.symm
          (affCoordYOnU2 k hf hg i)).trans
          (affLocMap_appLE_coord k hf hg i aW (affCoordY k f g i) htop2))).trans
        (affChartAwayIso_coordY k f g i a)
    exact hmono.trans (congrArg₂ (fun x y => weierstrassMonomial x y (poleOrder o)) hx hy)

private theorem fwdTuple_p2Open_injective (d : ℕ) (n : ℤ) (i : Fin 3) (a : MvPolynomial (Fin 2) k) :
    Function.Injective (fwdTuple k hf hg d n (p2Open k i a)) := by
  intro t₁ t₂ h
  have hsub : fwdTuple k hf hg d n (p2Open k i a) (t₁ - t₂) = 0 := by
    dsimp only [fwdTuple]
    have heq : (∑ o, (summandIncl k hf hg d n o).val.app (op (p2Open k i a)) (t₁ o - t₂ o)) =
        fwdTuple k hf hg d n (p2Open k i a) t₁ - fwdTuple k hf hg d n (p2Open k i a) t₂ := by
      dsimp only [fwdTuple]
      calc ∑ o, (summandIncl k hf hg d n o).val.app (op (p2Open k i a)) (t₁ o - t₂ o)
          = ∑ o, ((summandIncl k hf hg d n o).val.app (op (p2Open k i a)) (t₁ o) -
              (summandIncl k hf hg d n o).val.app (op (p2Open k i a)) (t₂ o)) :=
            Finset.sum_congr rfl fun o _ =>
              map_sub ((summandIncl k hf hg d n o).val.app (op (p2Open k i a))).hom (t₁ o) (t₂ o)
        _ = (∑ o, (summandIncl k hf hg d n o).val.app (op (p2Open k i a)) (t₁ o)) -
              ∑ o, (summandIncl k hf hg d n o).val.app (op (p2Open k i a)) (t₂ o) :=
            Finset.sum_sub_distrib _ _
    exact heq.trans (sub_eq_zero.mpr h)
  have hev := fwdTuple_p2Open_two_eval k hf hg d n i a (t₁ - t₂)
  rw [hsub] at hev
  let A := Localization.Away a
  let fA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i f)
  let gA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i g)
  let c : Option ↥(Finset.Icc 2 d) → A := fun o =>
    (openImmersionSecIso (p2LocMap k i a)).hom.hom
      (((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).zpow (-(pushTwist d n o))).localSectionsEquiv
        i (p2Open_le_coordinateOpen k i a) ((t₁ - t₂) o))
  have hzero : (0 : affWeierstrassRing A fA gA) =
      ∑ o : Option ↥(Finset.Icc 2 d),
        affWeierstrassBaseHom A fA gA (c o) *
          weierstrassMonomial (affWeierstrassX A fA gA) (affWeierstrassY A fA gA) (poleOrder o) := by
    rw [show (0 : (weierstrassDivCocycle k hf hg (d : ℤ) n).Sections
        (weierstrassPiP2 k 3 hf hg ⁻¹ᵁ p2Open k i a)).val (i, 2) = 0 from rfl] at hev
    have hL0 : (affChartAwayIso k f g i a)
        ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away
          (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k a))))).hom.hom
          (((affLocMap k hf hg i
            (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k a))).appLE
            (weierstrassPiP2 k 3 hf hg ⁻¹ᵁ p2Open k i a ⊓ weierstrassDivCover k hf hg (i, 2)) ⊤
            (openImmersion_top_le _ (pi_preimage_p2Open_inf_u2 k hf hg i a).symm)).hom 0)) = 0 := by
      rw [RingHom.map_zero, RingHom.map_zero, RingEquiv.map_zero]
    exact hL0.symm.trans hev
  have hc := (weierstrassMonomial_sum_eq_zero_iff A fA gA d c).mp hzero.symm
  funext o
  apply sub_eq_zero.mp
  apply (((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).zpow
    (-(pushTwist d n o))).localSectionsEquiv i (p2Open_le_coordinateOpen k i a)).injective
  apply (openImmersionSecIso (p2LocMap k i a)).commRingCatIsoToRingEquiv.injective
  have hRHS : (openImmersionSecIso (p2LocMap k i a)).commRingCatIsoToRingEquiv
      ((((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).zpow
        (-(pushTwist d n o))).localSectionsEquiv i (p2Open_le_coordinateOpen k i a)) 0) = 0 :=
    (congrArg (openImmersionSecIso (p2LocMap k i a)).commRingCatIsoToRingEquiv
      (LinearEquiv.map_zero _)).trans (map_zero _)
  exact (hc o).trans hRHS.symm

theorem fwdTuple_injective (d : ℕ) (n : ℤ) (V : (ProjectiveSpace k (Fin 3)).Opens) :
    Function.Injective (fwdTuple k hf hg d n V) := by
  intro t₁ t₂ h
  let W := { p : Fin 3 × MvPolynomial (Fin 2) k // p2Open k p.1 p.2 ≤ V }
  funext o
  let M := ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist d n o)
  apply (TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩
    (fun w : W => p2Open k w.val.1 w.val.2) V (fun w => homOfLE w.property)
    (p2Open_basis_cover k V))
  intro w
  have hr := congrArg ((weierstrassDivCocycle k hf hg (d : ℤ) n).restrictSections
    (show weierstrassPiP2 k 3 hf hg ⁻¹ᵁ p2Open k w.val.1 w.val.2 ≤
        weierstrassPiP2 k 3 hf hg ⁻¹ᵁ V from fun _ hx => w.property hx)) h
  rw [fwdTuple_restrict k hf hg d n w.property, fwdTuple_restrict k hf hg d n w.property] at hr
  exact congrFun (fwdTuple_p2Open_injective k hf hg d n w.val.1 w.val.2 hr) o

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private lemma secLocMap_factor_step (i : Fin 3) (r s : secChartRing k f g i)
    (g1 : Localization.Away r →+* Localization.Away s)
    (h1 : Spec.map (CommRingCat.ofHom g1) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (secChartRing k f g i) (Localization.Away r))) =
        Spec.map (CommRingCat.ofHom (algebraMap (secChartRing k f g i) (Localization.Away s)))) :
    Spec.map (CommRingCat.ofHom g1) ≫ secLocMap k hf hg i r = secLocMap k hf hg i s := by
  dsimp only [secLocMap]
  rw [← Category.assoc, h1]

private theorem secLocalAway_aff_ring_compat (i : Fin 3) (a : MvPolynomial (Fin 2) k)
    (φ : Localization.Away
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (bundleElem k (i, 2) (i, 1))) →+*
      Localization.Away
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (i, 2))))
    (hφ_base : ∀ p : MvPolynomial (Fin 2) k,
      φ (algebraMap (affChartRing k f g i)
          (Localization.Away
            (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (bundleElem k (i, 2) (i, 1))))
          (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k p))) =
      algebraMap (secChartRing k f g i)
        (Localization.Away
          (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (i, 2))))
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k p)))
    (hφ_X :
      φ (algebraMap (affChartRing k f g i)
          (Localization.Away
            (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (bundleElem k (i, 2) (i, 1))))
          (affCoordX k f g i)) =
      algebraMap (secChartRing k f g i)
        (Localization.Away
          (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (i, 2))))
        (secU k f g i) *
      IsLocalization.Away.invSelf
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (i, 2))))
    (hφ_Y :
      φ (algebraMap (affChartRing k f g i)
          (Localization.Away
            (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (bundleElem k (i, 2) (i, 1))))
          (affCoordY k f g i)) =
      IsLocalization.Away.invSelf
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (i, 2))))
    (φ21 : Localization.Away
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (i, 2))) →+*
      Localization.Away
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k a) *
          secH k f g i * secV k f g i))
    (g2 : Localization.Away
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k a)) →+*
      Localization.Away
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k a) *
          secH k f g i * secV k f g i))
    (hφ21 : ∀ x : secChartRing k f g i,
      φ21 (algebraMap (secChartRing k f g i)
        (Localization.Away
          (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (i, 2)))) x) =
      algebraMap (secChartRing k f g i)
        (Localization.Away
          (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k a) *
            secH k f g i * secV k f g i)) x)
    (hg2 : ∀ x : affChartRing k f g i,
      g2 (algebraMap (affChartRing k f g i)
        (Localization.Away
          (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k a))) x) =
      φ21 (φ (algebraMap (affChartRing k f g i)
        (Localization.Away
          (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (bundleElem k (i, 2) (i, 1)))) x))) :
    (secLocalAwayVRingIso k f g i a).toRingHom.comp g2 =
      (affToSecLocalAwayV k f g i a).comp (affChartAwayIso k f g i a).toRingHom := by
  let A := Localization.Away a
  let a1 : secChartRing k f g i :=
    Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k a)
  let aW : affChartRing k f g i :=
    Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k a)
  let ah : secChartRing k f g i := a1 * secH k f g i
  let ahv : secChartRing k f g i := ah * secV k f g i
  let e21_val : secChartRing k f g i :=
    Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (i, 2))
  let mk1 := Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
  let mk2 := Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
  have he21_eq : e21_val = secV k f g i := by
    simp [e21_val, bundleElem, baseElem_self, fiberElem_1_2_eq, secV]
  have hbase_ring : ∀ p : MvPolynomial (Fin 2) k,
      secLocalAwayRingIso k f g i a
        (algebraMap (secChartRing k f g i) (Localization.Away ah) (mk1 (baseIncl k p))) =
        secLocalAwayBaseHom k f g i a (algebraMap (MvPolynomial (Fin 2) k) A p) := fun p => by
    dsimp only [secLocalAwayBaseHom, secLocalAwayRingIso, ah, a1, mk1]
    rw [awayLift_apply']
    exact (awayMulEquiv_algebraMap (secChartRing k f g i) a1 (secH k f g i)
      (mk1 (baseIncl k p))).trans rfl
  have hinv_v : secLocalAwayVRingIso k f g i a (φ21 (IsLocalization.Away.invSelf e21_val)) =
      IsLocalization.Away.invSelf (secLocalAwayV k f g i a) := by
    apply invSelf_eq_of_mul_eq_one'
    have hmul : algebraMap (secChartRing k f g i) (Localization.Away ahv) (secV k f g i) *
        φ21 (IsLocalization.Away.invSelf e21_val) = 1 := by
      have hveq : algebraMap (secChartRing k f g i) (Localization.Away ahv) (secV k f g i) =
          algebraMap (secChartRing k f g i) (Localization.Away ahv) e21_val :=
        congrArg _ he21_eq.symm
      rw [hveq, ← hφ21 e21_val, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    have hmap := congrArg (secLocalAwayVRingIso k f g i a) hmul
    rw [map_mul, map_one, secLocalAwayVRingIso_algebraMap] at hmap
    have hv_eq : secLocalAwayRingIso k f g i a
        (algebraMap (secChartRing k f g i) (Localization.Away ah) (secV k f g i)) =
        secLocalAwayV k f g i a := by
      dsimp only [secLocalAwayRingIso, secLocalAwayV, ah, a1]
      exact awayMulEquiv_algebraMap _ _ _ _
    rwa [hv_eq] at hmap
  have hbase_eq : ∀ p : MvPolynomial (Fin 2) k,
      secLocalAwayVRingIso k f g i a
        (g2 (algebraMap (affChartRing k f g i) (Localization.Away aW) (mk2 (baseIncl k p)))) =
      affToSecLocalAwayV k f g i a
        (affChartAwayIso k f g i a
          (algebraMap (affChartRing k f g i) (Localization.Away aW) (mk2 (baseIncl k p)))) := fun p => by
    rw [hg2 (mk2 (baseIncl k p)), hφ_base p, hφ21 (mk1 (baseIncl k p)),
      secLocalAwayVRingIso_algebraMap, affChartAwayIso_base k f g i a p,
      affToSecLocalAwayV_base, hbase_ring p]
  apply IsLocalization.ringHom_ext (Submonoid.powers aW)
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    change secLocalAwayVRingIso k f g i a
        (g2 (algebraMap (affChartRing k f g i) (Localization.Away aW) (mk2 (C c)))) =
      affToSecLocalAwayV k f g i a
        (affChartAwayIso k f g i a
          (algebraMap (affChartRing k f g i) (Localization.Away aW) (mk2 (C c))))
    rw [← baseIncl_C k c]
    exact hbase_eq (C c)
  · intro r
    fin_cases r
    · change secLocalAwayVRingIso k f g i a
          (g2 (algebraMap (affChartRing k f g i) (Localization.Away aW) (mk2 (X 0)))) =
        affToSecLocalAwayV k f g i a
          (affChartAwayIso k f g i a
            (algebraMap (affChartRing k f g i) (Localization.Away aW) (mk2 (X 0))))
      rw [show (X 0 : MvPolynomial (Fin 4) k) = baseIncl k (X 0) from (baseIncl_X k 0).symm]
      exact hbase_eq (X 0)
    · change secLocalAwayVRingIso k f g i a
          (g2 (algebraMap (affChartRing k f g i) (Localization.Away aW) (mk2 (X 1)))) =
        affToSecLocalAwayV k f g i a
          (affChartAwayIso k f g i a
            (algebraMap (affChartRing k f g i) (Localization.Away aW) (mk2 (X 1))))
      rw [show (X 1 : MvPolynomial (Fin 4) k) = baseIncl k (X 1) from (baseIncl_X k 1).symm]
      exact hbase_eq (X 1)
    · change secLocalAwayVRingIso k f g i a
          (g2 (algebraMap (affChartRing k f g i) (Localization.Away aW) (affCoordX k f g i))) =
        affToSecLocalAwayV k f g i a
          (affChartAwayIso k f g i a
            (algebraMap (affChartRing k f g i) (Localization.Away aW) (affCoordX k f g i)))
      rw [hg2 (affCoordX k f g i), hφ_X, map_mul, hφ21 (secU k f g i),
        map_mul, secLocalAwayVRingIso_algebraMap, affChartAwayIso_coordX, affToSecLocalAwayV_X]
      have hu_eq : secLocalAwayRingIso k f g i a
          (algebraMap (secChartRing k f g i) (Localization.Away ah) (secU k f g i)) =
          secLocalAwayU k f g i a := by
        dsimp only [secLocalAwayRingIso, secLocalAwayU, ah, a1]
        exact awayMulEquiv_algebraMap _ _ _ _
      rw [hu_eq, hinv_v]
    · change secLocalAwayVRingIso k f g i a
          (g2 (algebraMap (affChartRing k f g i) (Localization.Away aW) (affCoordY k f g i))) =
        affToSecLocalAwayV k f g i a
          (affChartAwayIso k f g i a
            (algebraMap (affChartRing k f g i) (Localization.Away aW) (affCoordY k f g i)))
      rw [hg2 (affCoordY k f g i), hφ_Y,
        affChartAwayIso_coordY, affToSecLocalAwayV_Y]
      exact hinv_v

private theorem fwdTuple_p2Open_surjective (d : ℕ) (n : ℤ) (i : Fin 3) (a : MvPolynomial (Fin 2) k) :
    Function.Surjective (fwdTuple k hf hg d n (p2Open k i a)) := by
  intro s
  let X := weierstrassCY3 k hf hg
  let π := weierstrassPiP2 k 3 hf hg
  let A := Localization.Away a
  let fA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i f)
  let gA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i g)
  let aW : affChartRing k f g i :=
    Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k a)
  let a1 : secChartRing k f g i :=
    Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k a)
  let ah : secChartRing k f g i := a1 * secH k f g i
  let ahv : secChartRing k f g i := ah * secV k f g i
  have hV2 := pi_preimage_p2Open_inf_u2 k hf hg i a
  have hV1 := pi_preimage_p2Open_inf_secH k hf hg i a
  have hV12 := pi_preimage_p2Open_inf_secH_inf_u2 k hf hg i a
  have htop2 := openImmersion_top_le (affLocMap k hf hg i aW) hV2.symm
  have htop1 := openImmersion_top_le (secLocMap k hf hg i ah) hV1.symm
  have htop12 := openImmersion_top_le (secLocMap k hf hg i ahv) hV12.symm
  let e2 : Γ(X, π ⁻¹ᵁ p2Open k i a ⊓ weierstrassDivCover k hf hg (i, 2)) →+*
      affWeierstrassRing A fA gA :=
    (affChartAwayIso k f g i a).toRingHom.comp
      ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away aW))).hom.hom.comp
        ((affLocMap k hf hg i aW).appLE _ ⊤ htop2).hom)
  let e1 : Γ(X, π ⁻¹ᵁ p2Open k i a ⊓ weierstrassDivCover k hf hg (i, 1)) →+*
      secLocalAwayRing k f g i a :=
    (secLocalAwayRingIso k f g i a).toRingHom.comp
      ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away ah))).hom.hom.comp
        ((secLocMap k hf hg i ah).appLE _ ⊤ htop1).hom)
  let e12 : Γ(X, (π ⁻¹ᵁ p2Open k i a ⊓ weierstrassDivCover k hf hg (i, 2)) ⊓
      weierstrassDivCover k hf hg (i, 1)) →+* Localization.Away (secLocalAwayV k f g i a) :=
    (secLocalAwayVRingIso k f g i a).toRingHom.comp
      ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away ahv))).hom.hom.comp
        ((secLocMap k hf hg i ahv).appLE _ ⊤ htop12).hom)
  let toAwayV : secLocalAwayRing k f g i a →+* Localization.Away (secLocalAwayV k f g i a) :=
    algebraMap _ _
  have he12_s1 : ∀ x : Γ(X, π ⁻¹ᵁ p2Open k i a ⊓ weierstrassDivCover k hf hg (i, 1)),
      e12 (sectionRestrict X (le_inf (inf_le_left.trans inf_le_left) inf_le_right) x) =
        (algebraMap (secLocalAwayRing k f g i a)
          (Localization.Away (secLocalAwayV k f g i a)) :
          secLocalAwayRing k f g i a →+* Localization.Away (secLocalAwayV k f g i a)) (e1 x) := by
    let g1 : Localization.Away ah →+* Localization.Away ahv :=
      Localization.awayLift (algebraMap (secChartRing k f g i) (Localization.Away ahv)) ah
        (IsLocalization.Away.isUnit_of_dvd ahv (dvd_mul_right ah (secV k f g i)))
    have hfac1 : Spec.map (CommRingCat.ofHom g1) ≫ secLocMap k hf hg i ah =
        secLocMap k hf hg i ahv :=
      secLocMap_factor_step k hf hg i ah ahv g1
        (by rw [specMap_comp_two', awayLift_comp_algebraMap'])
    have hring : (secLocalAwayVRingIso k f g i a).toRingHom.comp g1 =
        (algebraMap (secLocalAwayRing k f g i a)
          (Localization.Away (secLocalAwayV k f g i a))).comp
          (secLocalAwayRingIso k f g i a).toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers ah)
      apply RingHom.ext; intro r
      dsimp only [RingHom.comp_apply, g1]
      rw [awayLift_apply']
      exact secLocalAwayVRingIso_algebraMap k f g i a r
    intro x
    let x' : Γ(X, (secLocMap k hf hg i ah).opensRange) := sectionRestrict X hV1.symm.le x
    have hle12_sec : (π ⁻¹ᵁ p2Open k i a ⊓ weierstrassDivCover k hf hg (i, 2)) ⊓
        weierstrassDivCover k hf hg (i, 1) ≤ (secLocMap k hf hg i ah).opensRange :=
      (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans hV1.le
    have hx_res : sectionRestrict X hle12_sec x' =
        sectionRestrict X (le_inf (inf_le_left.trans inf_le_left) inf_le_right) x :=
      sectionRestrict_comp X _ _ x
    have hr := appLE_restrict_eval (secLocMap k hf hg i ahv) hle12_sec hV12.symm x'
    have htop_1_sub : (⊤ : (Spec (CommRingCat.of (Localization.Away ahv))).Opens) ≤
        secLocMap k hf hg i ahv ⁻¹ᵁ (secLocMap k hf hg i ah).opensRange :=
      fun z hz => by
        have h := htop12 hz
        change secLocMap k hf hg i ahv z ∈ secOpen k hf hg i ah
        rw [← hV1]
        exact ⟨h.1.1, h.2⟩
    have hfac_ev := appLE_factor_via_specMap' (secLocMap k hf hg i ah) g1 (secLocMap k hf hg i ahv)
      hfac1 htop_1_sub x'
    change (secLocalAwayVRingIso k f g i a)
      ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away ahv))).hom.hom
        (((secLocMap k hf hg i ahv).appLE _ ⊤ htop12).hom
          (sectionRestrict X (le_inf (inf_le_left.trans inf_le_left) inf_le_right) x))) =
      algebraMap (secLocalAwayRing k f g i a)
        (Localization.Away (secLocalAwayV k f g i a))
        ((secLocalAwayRingIso k f g i a)
          ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away ah))).hom.hom
            (((secLocMap k hf hg i ah).appLE _ ⊤ htop1).hom x)))
    rw [← hx_res, hr, hfac_ev]
    have hx_eq : (openImmersionSecIso (secLocMap k hf hg i ah)).hom.hom x' =
        (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away ah))).hom.hom
          (((secLocMap k hf hg i ah).appLE _ ⊤ htop1).hom x) := by
      rw [openImmersionSecIso_hom]
      change (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away ah))).hom.hom
        (((secLocMap k hf hg i ah).appLE _ ⊤ (openImmersion_top_le _ rfl)).hom
          (sectionRestrict X hV1.symm.le x)) = _
      exact appLE_restrict_eval (secLocMap k hf hg i ah) hV1.symm.le rfl x
    have heq := congrArg (fun φ => φ
      ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away ah))).hom.hom
        (((secLocMap k hf hg i ah).appLE _ ⊤ htop1).hom x))) hring
    exact (congrArg (fun y => secLocalAwayVRingIso k f g i a (g1 y)) hx_eq).trans heq
  let e12_val : affChartRing k f g i :=
    Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (bundleElem k (i, 2) (i, 1))
  let e21_val : secChartRing k f g i :=
    Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (i, 2))
  have he21_eq : e21_val = secV k f g i := by
    simp [e21_val, bundleElem, baseElem_self, fiberElem_1_2_eq, secV]
  have he21_unit : IsUnit (algebraMap (secChartRing k f g i) (Localization.Away ahv) e21_val) := by
    rw [he21_eq]
    exact IsLocalization.Away.isUnit_of_dvd ahv (dvd_mul_left _ _)
  let φ21 : Localization.Away e21_val →+* Localization.Away ahv :=
    Localization.awayLift (algebraMap (secChartRing k f g i) (Localization.Away ahv)) e21_val he21_unit
  let φ : Localization.Away e12_val →+* Localization.Away e21_val :=
    (weierstrassGlueSpec k 3 hf hg).φ (i, 1) (i, 2)
  have haW_unit : IsUnit ((φ21.comp (φ.comp (algebraMap (affChartRing k f g i) _))) aW) := by
    change IsUnit (φ21 (φ (algebraMap _ _ (Ideal.Quotient.mk _ (baseIncl k a)))))
    rw [secToAff_baseIncl k hf hg i a, awayLift_apply' e21_val _ he21_unit a1]
    exact IsLocalization.Away.isUnit_of_dvd ahv (dvd_mul_of_dvd_left (dvd_mul_right a1 _) _)
  let g2 : Localization.Away aW →+* Localization.Away ahv :=
    Localization.awayLift (φ21.comp (φ.comp (algebraMap _ _))) aW haW_unit
  have hfac2 : Spec.map (CommRingCat.ofHom g2) ≫ affLocMap k hf hg i aW =
      secLocMap k hf hg i ahv := by
    have hg2 : Spec.map (CommRingCat.ofHom g2) ≫ affLocMap k hf hg i aW =
        Spec.map (CommRingCat.ofHom
          (φ21.comp (φ.comp (algebraMap (affChartRing k f g i)
            (Localization.Away e12_val))))) ≫ affChartι k hf hg i := by
      dsimp only [affLocMap]
      rw [← Category.assoc, specMap_comp_two', awayLift_comp_algebraMap']
    exact hg2.trans (secLocMap_glue_aff k hf hg i ahv φ
      (weierstrassGlue_sec_aff_compat k hf hg i).symm φ21
      (awayLift_comp_algebraMap' e21_val _ he21_unit))
  have he12_s2 : ∀ y : Γ(X, π ⁻¹ᵁ p2Open k i a ⊓ weierstrassDivCover k hf hg (i, 2)),
      e12 (sectionRestrict X inf_le_left y) = affToSecLocalAwayV k f g i a (e2 y) := by
    have hring := secLocalAway_aff_ring_compat k i a φ
      (fun p => secToAff_baseIncl k hf hg i p)
      (secToAff_coordX k hf hg i)
      (secToAff_coordY k hf hg i)
      φ21 g2
      (fun x => awayLift_apply' e21_val _ he21_unit x)
      (fun x => awayLift_apply' aW _ haW_unit x)
    intro y
    let y' : Γ(X, (affLocMap k hf hg i aW).opensRange) := sectionRestrict X hV2.symm.le y
    have hle12_aff : (π ⁻¹ᵁ p2Open k i a ⊓ weierstrassDivCover k hf hg (i, 2)) ⊓
        weierstrassDivCover k hf hg (i, 1) ≤ (affLocMap k hf hg i aW).opensRange :=
      inf_le_left.trans hV2.le
    have hy_res : sectionRestrict X hle12_aff y' = sectionRestrict X inf_le_left y :=
      sectionRestrict_comp X _ _ y
    have hr := appLE_restrict_eval (secLocMap k hf hg i ahv) hle12_aff hV12.symm y'
    have htop_2_sub : (⊤ : (Spec (CommRingCat.of (Localization.Away ahv))).Opens) ≤
        secLocMap k hf hg i ahv ⁻¹ᵁ (affLocMap k hf hg i aW).opensRange :=
      fun z hz => hV2.le (htop12 hz).1
    have hfac_ev := appLE_factor_via_specMap' (affLocMap k hf hg i aW) g2 (secLocMap k hf hg i ahv)
      hfac2 htop_2_sub y'
    change secLocalAwayVRingIso k f g i a
        ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away ahv))).hom.hom
          (((secLocMap k hf hg i ahv).appLE _ ⊤ htop12).hom
            (sectionRestrict X inf_le_left y))) =
      affToSecLocalAwayV k f g i a
        (affChartAwayIso k f g i a
          ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away aW))).hom.hom
            (((affLocMap k hf hg i aW).appLE _ ⊤ htop2).hom y)))
    rw [← hy_res, hr, hfac_ev]
    have hy_eq : (openImmersionSecIso (affLocMap k hf hg i aW)).hom.hom y' =
        (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away aW))).hom.hom
          (((affLocMap k hf hg i aW).appLE _ ⊤ htop2).hom y) := by
      rw [openImmersionSecIso_hom]
      change (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away aW))).hom.hom
        (((affLocMap k hf hg i aW).appLE _ ⊤ (openImmersion_top_le _ rfl)).hom
          (sectionRestrict X hV2.symm.le y)) = _
      exact appLE_restrict_eval (affLocMap k hf hg i aW) hV2.symm.le rfl y
    have heq := congrArg (fun φ => φ
      ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away aW))).hom.hom
        (((affLocMap k hf hg i aW).appLE _ ⊤ htop2).hom y))) hring
    exact (congrArg (fun z => secLocalAwayVRingIso k f g i a (g2 z)) hy_eq).trans heq
  let z : affWeierstrassRing A fA gA := e2 (s.val (i, 2))
  let G : secLocalAwayRing k f g i a := e1 (s.val (i, 1))
  have hmatch_s : toAwayV (secLocalAwayU k f g i a) ^ d * affToSecLocalAwayV k f g i a z =
      toAwayV G := by
    let W := (π ⁻¹ᵁ p2Open k i a ⊓ weierstrassDivCover k hf hg (i, 2)) ⊓
      weierstrassDivCover k hf hg (i, 1)
    have hW1 : W ≤ weierstrassDivCover k hf hg (i, 1) := inf_le_right
    have hW2 : W ≤ weierstrassDivCover k hf hg (i, 2) := inf_le_left.trans inf_le_right
    have hprop := s.property W (inf_le_left.trans inf_le_left) (i, 1) (i, 2) hW1 hW2
    rw [weierstrassDivCocycle_transition_12 k hf hg (d : ℤ) n i hW1 hW2, zpow_natCast] at hprop
    have hev_prop := congrArg e12 hprop
    simp only [map_mul] at hev_prop
    rw [show e12 (sectionRestrict X (le_inf (inf_le_left.trans inf_le_left) hW1) (s.val (i, 1))) =
        toAwayV G from he12_s1 (s.val (i, 1)),
      show e12 (sectionRestrict X (le_inf (inf_le_left.trans inf_le_left) hW2) (s.val (i, 2))) =
        affToSecLocalAwayV k f g i a z from he12_s2 (s.val (i, 2))] at hev_prop
    have hu12 : e12 (sectionRestrict X hW1 (secUOnDiv k hf hg i)) =
        toAwayV (secLocalAwayU k f g i a) := by
      have hr := appLE_restrict_eval (secLocMap k hf hg i ahv) hW1 hV12.symm (secUOnDiv k hf hg i)
      change secLocalAwayVRingIso k f g i a _ = _
      dsimp only [W, π, RingHom.comp_apply] at hr ⊢
      rw [hr, secLocMap_appLE_secUOnDiv k hf hg i ahv
        (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (fun _ hx => (htop12 hx).2),
        secLocalAwayVRingIso_algebraMap]
      congr 1
      dsimp only [secLocalAwayRingIso, secLocalAwayU, ah, a1]
      exact awayMulEquiv_algebraMap _ _ _ _
    have hunit_u : ((Units.map (sectionRestrict X (le_inf hW1 hW2)).toMonoidHom
        (secUOverlapUnit k hf hg i (i, 2) (by dsimp; decide : ((i, 2) : Fin 3 × Fin 4).2 ≠ 1))) ^ d).val =
        sectionRestrict X hW1 (secUOnDiv k hf hg i) ^ d := by
      change sectionRestrict X (le_inf hW1 hW2)
        (sectionRestrict X inf_le_left (secUOnDiv k hf hg i)) ^ d = _
      rw [sectionRestrict_comp]
    rw [hunit_u, map_pow, hu12] at hev_prop
    exact hev_prop.symm
  obtain ⟨coeffs, hcoeffs, _⟩ := secLocalAway_expand k f g i a d z ⟨G, hmatch_s⟩
  let t : ∀ o : Option ↥(Finset.Icc 2 d),
      (ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist d n o)).val.obj (op (p2Open k i a)) :=
    fun o => (((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).zpow
      (-(pushTwist d n o))).localSectionsEquiv i (p2Open_le_coordinateOpen k i a)).symm
      ((openImmersionSecIso (p2LocMap k i a)).inv.hom (coeffs o))
  refine ⟨t, ?_⟩
  apply weierstrassDiv_section_ext k hf hg (d : ℤ) n i
    (show π ⁻¹ᵁ p2Open k i a ≤ π ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i from
      fun _ hx => p2Open_le_coordinateOpen k i a hx)
  · apply section_ext_of_openImmersion (affLocMap k hf hg i aW) hV2.symm
    apply (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away aW))).commRingCatIsoToRingEquiv.injective
    apply (affChartAwayIso k f g i a).injective
    have hev := fwdTuple_p2Open_two_eval k hf hg d n i a t
    have hc_eq : (fun o => (openImmersionSecIso (p2LocMap k i a)).hom.hom
        (((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).zpow (-(pushTwist d n o))).localSectionsEquiv
          i (p2Open_le_coordinateOpen k i a) (t o))) = coeffs := by
      funext o; dsimp only [t]
      let eO := ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).zpow
        (-(pushTwist d n o))).localSectionsEquiv i (p2Open_le_coordinateOpen k i a)
      exact (congrArg (openImmersionSecIso (p2LocMap k i a)).hom.hom
        (eO.apply_symm_apply _)).trans
        (openImmersionSecIso_hom_inv_apply' (R := A) (p2LocMap k i a) (coeffs o))
    rw [hc_eq] at hev
    exact hev.trans hcoeffs.symm
  · have h2_eq : (fwdTuple k hf hg d n (p2Open k i a) t).val (i, 2) = s.val (i, 2) := by
      apply section_ext_of_openImmersion (affLocMap k hf hg i aW) hV2.symm
      apply (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away aW))).commRingCatIsoToRingEquiv.injective
      apply (affChartAwayIso k f g i a).injective
      have hev := fwdTuple_p2Open_two_eval k hf hg d n i a t
      have hc_eq : (fun o => (openImmersionSecIso (p2LocMap k i a)).hom.hom
          (((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).zpow (-(pushTwist d n o))).localSectionsEquiv
            i (p2Open_le_coordinateOpen k i a) (t o))) = coeffs := by
        funext o; dsimp only [t]
        let eO := ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).zpow
          (-(pushTwist d n o))).localSectionsEquiv i (p2Open_le_coordinateOpen k i a)
        exact (congrArg (openImmersionSecIso (p2LocMap k i a)).hom.hom
          (eO.apply_symm_apply _)).trans
          (openImmersionSecIso_hom_inv_apply' (R := A) (p2LocMap k i a) (coeffs o))
      rw [hc_eq] at hev
      exact hev.trans hcoeffs.symm
    apply section_ext_of_openImmersion (secLocMap k hf hg i ah) hV1.symm
    apply (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away ah))).commRingCatIsoToRingEquiv.injective
    apply (secLocalAwayRingIso k f g i a).injective
    apply secLocalAway_to_away_v_injective k f g i a
    change toAwayV (e1 _) = toAwayV G
    rw [← he12_s1, ← he12_s1]
    let W := (π ⁻¹ᵁ p2Open k i a ⊓ weierstrassDivCover k hf hg (i, 2)) ⊓
      weierstrassDivCover k hf hg (i, 1)
    have hW1 : W ≤ weierstrassDivCover k hf hg (i, 1) := inf_le_right
    have hW2 : W ≤ weierstrassDivCover k hf hg (i, 2) := inf_le_left.trans inf_le_right
    have hp1 := (fwdTuple k hf hg d n (p2Open k i a) t).property W
      (inf_le_left.trans inf_le_left) (i, 1) (i, 2) hW1 hW2
    have hp2 := s.property W (inf_le_left.trans inf_le_left) (i, 1) (i, 2) hW1 hW2
    rw [hp1, hp2, h2_eq]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem fwdTuple_surjective (d : ℕ) (n : ℤ) (V : (ProjectiveSpace k (Fin 3)).Opens) :
    Function.Surjective (fwdTuple k hf hg d n V) := by
  intro s
  let P := ProjectiveSpace k (Fin 3)
  let X := weierstrassCY3 k hf hg
  let π := weierstrassPiP2 k 3 hf hg
  let W := { p : Fin 3 × MvPolynomial (Fin 2) k // p2Open k p.1 p.2 ≤ V }
  have hex (w : W) : ∃ t_w, fwdTuple k hf hg d n (p2Open k w.val.1 w.val.2) t_w =
      (weierstrassDivCocycle k hf hg (d : ℤ) n).restrictSections
        (show π ⁻¹ᵁ p2Open k w.val.1 w.val.2 ≤ π ⁻¹ᵁ V from fun _ hx => w.property hx) s :=
    fwdTuple_p2Open_surjective k hf hg d n w.val.1 w.val.2 _
  choose tw htw using hex
  have hcompat (o : Option ↥(Finset.Icc 2 d)) :
      TopCat.Presheaf.IsCompatible
        (ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist d n o)).presheaf
        (fun w : W => p2Open k w.val.1 w.val.2) (fun w => tw w o) := by
    intro w₁ w₂
    let M := fun o' => ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist d n o')
    let U12 := p2Open k w₁.val.1 w₁.val.2 ⊓ p2Open k w₂.val.1 w₂.val.2
    have heq : fwdTuple k hf hg d n U12 (fun o' => (M o').val.map (homOfLE inf_le_left).op (tw w₁ o')) =
        fwdTuple k hf hg d n U12 (fun o' => (M o').val.map (homOfLE inf_le_right).op (tw w₂ o')) := by
      rw [← fwdTuple_restrict, ← fwdTuple_restrict, htw w₁, htw w₂,
        UnitCocycle.restrictSections_comp, UnitCocycle.restrictSections_comp]
    exact congrFun (fwdTuple_injective k hf hg d n U12 heq) o
  have hglue (o : Option ↥(Finset.Icc 2 d)) :
      ∃ t : (ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist d n o)).val.obj (op V),
        ∀ w : W, (ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist d n o)).val.map
          (homOfLE w.property).op t = tw w o := by
    let M := ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist d n o)
    obtain ⟨t, ht, _⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨M.presheaf, M.isSheaf⟩
      (fun w : W => p2Open k w.val.1 w.val.2) V (fun w => homOfLE w.property)
      (p2Open_basis_cover k V) (fun w => tw w o) (hcompat o)
    exact ⟨t, ht⟩
  choose t ht using hglue
  refine ⟨t, ?_⟩
  let N := (weierstrassDivCocycle k hf hg (d : ℤ) n).sheaf
  have hcovX : π ⁻¹ᵁ V ≤ ⨆ w : W, π ⁻¹ᵁ p2Open k w.val.1 w.val.2 := by
    intro x hx
    obtain ⟨w, hw⟩ := Opens.mem_iSup.mp (p2Open_basis_cover k V hx)
    exact Opens.mem_iSup.mpr ⟨w, hw⟩
  apply (TopCat.Sheaf.eq_of_locally_eq' ⟨N.presheaf, N.isSheaf⟩
    (fun w : W => π ⁻¹ᵁ p2Open k w.val.1 w.val.2) (π ⁻¹ᵁ V)
    (fun w => homOfLE (fun _ hx => w.property hx)) hcovX)
  intro w
  change (weierstrassDivCocycle k hf hg (d : ℤ) n).restrictSections
      (show π ⁻¹ᵁ p2Open k w.val.1 w.val.2 ≤ π ⁻¹ᵁ V from fun _ hx => w.property hx)
      (fwdTuple k hf hg d n V t) =
    (weierstrassDivCocycle k hf hg (d : ℤ) n).restrictSections
      (show π ⁻¹ᵁ p2Open k w.val.1 w.val.2 ≤ π ⁻¹ᵁ V from fun _ hx => w.property hx) s
  rw [fwdTuple_restrict k hf hg d n w.property,
    show (fun o => (ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist d n o)).val.map
      (homOfLE w.property).op (t o)) = tw w from funext (fun o => ht o w), htw w]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Evaluation isomorphism `(⨁ M_o)(V) ≅ ∀ o, M_o(V)` for any finite family of module sheaves. -/
private def evalBiproductEquiv {P : Scheme.{0}} {ι : Type} [Fintype ι]
    (M : ι → P.Modules) (V : P.Opens) :
    (⨁ M).val.obj (op V) ≃+ ∀ o : ι, (M o).val.obj (op V) where
  toFun x o := (biproduct.π M o).val.app (op V) x
  invFun t := ∑ o : ι, (biproduct.ι M o).val.app (op V) (t o)
  map_add' x y := funext fun o => map_add _ x y
  left_inv x := by
    have htot := congrArg (fun φ : (⨁ M) ⟶ (⨁ M) => φ.val.app (op V) x)
      (biproduct.total (f := M))
    change (∑ o : ι, (biproduct.ι M o).val.app (op V)
      ((biproduct.π M o).val.app (op V) x)) = x
    have hsum : (∑ o : ι, biproduct.π M o ≫ biproduct.ι M o).val.app (op V) x =
        ∑ o : ι, (biproduct.ι M o).val.app (op V) ((biproduct.π M o).val.app (op V) x) := by
      have : ∀ (s : Finset ι) (g : ι → ((⨁ M) ⟶ (⨁ M))),
          (∑ o ∈ s, g o).val.app (op V) x = ∑ o ∈ s, (g o).val.app (op V) x := by
        intro s g; induction s using Finset.cons_induction with
        | empty => simp; rfl
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact congrArg₂ (· + ·) rfl ih
      exact this Finset.univ _
    exact hsum.symm.trans htot
  right_inv t := by
    classical
    funext o
    dsimp only
    rw [map_sum, Finset.sum_eq_single o]
    · have h := congrArg (fun φ : M o ⟶ M o => φ.val.app (op V) (t o))
        (biproduct.ι_π_self M o)
      exact h
    · intro o' _ hne
      have h := congrArg (fun φ : M o' ⟶ M o => φ.val.app (op V) (t o'))
        (biproduct.ι_π_ne M hne)
      exact h
    · intro hnot; exact (hnot (Finset.mem_univ o)).elim

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Genuine sheaf isomorphism `⨁_{o ∈ {0} ∪ [2, d]} 𝒪_{ℙ²}(n - 3 poleOrder o) ≅ π_* 𝒪_X(dσ + nH)`**
in `(ProjectiveSpace k (Fin 3)).Modules` for every `d : ℕ`, `n : ℤ`, every field `k`, and every
pair of homogeneous Weierstrass polynomials `f` (deg 12) and `g` (deg 18). -/
def weierstrassPushforwardIso (d : ℕ) (n : ℤ) :
    (⨁ fun o : Option ↥(Finset.Icc 2 d) =>
      ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist d n o)) ≅
    (Scheme.Modules.pushforward (weierstrassPiP2 k 3 hf hg)).obj
      (weierstrassDivLineBundle k hf hg (d : ℤ) n).val := by
  let M : Option ↥(Finset.Icc 2 d) → (ProjectiveSpace k (Fin 3)).Modules :=
    fun o => ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist d n o)
  have hbij (V : (ProjectiveSpace k (Fin 3)).Opens) :
      Function.Bijective ((pushforwardFwd k hf hg d n).val.app (op V)) := by
    have hcomp : ∀ x : (⨁ M).val.obj (op V),
        (pushforwardFwd k hf hg d n).val.app (op V) x =
          fwdTuple k hf hg d n V (evalBiproductEquiv M V x) := by
      intro x
      have hx := (evalBiproductEquiv M V).left_inv x
      calc (pushforwardFwd k hf hg d n).val.app (op V) x
          = (pushforwardFwd k hf hg d n).val.app (op V)
              (∑ o, (biproduct.ι M o).val.app (op V) (evalBiproductEquiv M V x o)) :=
              (congrArg ((pushforwardFwd k hf hg d n).val.app (op V)) hx).symm
        _ = ∑ o, (pushforwardFwd k hf hg d n).val.app (op V)
              ((biproduct.ι M o).val.app (op V) (evalBiproductEquiv M V x o)) := map_sum _ _ _
        _ = ∑ o, (summandIncl k hf hg d n o).val.app (op V) (evalBiproductEquiv M V x o) := by
            apply Finset.sum_congr rfl; intro o _
            exact congrArg (fun φ : M o ⟶ _ => φ.val.app (op V) _)
              (biproduct.ι_desc (summandIncl k hf hg d n) o)
    have hfun : ((pushforwardFwd k hf hg d n).val.app (op V) : _ → _) =
        (fwdTuple k hf hg d n V) ∘ (evalBiproductEquiv M V) := funext hcomp
    rw [hfun]
    exact ⟨(fwdTuple_injective k hf hg d n V).comp (evalBiproductEquiv M V).injective,
      (fwdTuple_surjective k hf hg d n V).comp (evalBiproductEquiv M V).surjective⟩
  refine (SheafOfModules.fullyFaithfulForget (ProjectiveSpace k (Fin 3)).ringCatSheaf).preimageIso <|
    _root_.PresheafOfModules.isoMk
      (fun V => (LinearEquiv.ofBijective
        ((pushforwardFwd k hf hg d n).val.app V).hom (hbij V.unop)).toModuleIso)
      (fun {V W} g => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        exact congrArg (fun φ => φ.hom x) ((pushforwardFwd k hf hg d n).val.naturality g))

/-- Specialization of `weierstrassPushforwardIso` at `n = 0`:
`weierstrassPushSheaf k d ≅ π_* 𝒪_X(dσ)` in `(ProjectiveSpace k (Fin 3)).Modules`. -/
def weierstrassPushforwardIso_zero (d : ℕ) :
    weierstrassPushSheaf k d ≅
      (Scheme.Modules.pushforward (weierstrassPiP2 k 3 hf hg)).obj
        (weierstrassDivLineBundle k hf hg (d : ℤ) 0).val := by
  let e : weierstrassPushSheaf k d ≅
      (⨁ fun o : Option ↥(Finset.Icc 2 d) =>
        ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist d 0 o)) :=
    biproduct.mapIso fun o =>
      eqToIso (match o with
        | none => congrArg (ProjectiveSpace.twistingSheaf k (Fin 3))
            (by simp [pushTwist_zero] : (0 : ℤ) = pushTwist d 0 none)
        | some j => congrArg (ProjectiveSpace.twistingSheaf k (Fin 3))
            (by simp [pushTwist_zero] : weierstrassPushTwist j.val = pushTwist d 0 (some j)))
  exact e ≪≫ weierstrassPushforwardIso k hf hg d 0

/-! ## 4. Genuine `H⁰(X, 𝒪_X(dσ)) ≃ₗ[k] k` and unconditional `ℤ² ↪+ PicardGroup X` -/

/-- Structural `k`-algebra map on `X = weierstrassCY3 k hf hg` pulled back from `ℙ²_k`. -/
def weierstrassConstants : k →+* Γ(weierstrassCY3 k hf hg, ⊤) :=
  (weierstrassPiP2 k 3 hf hg).appTop.hom.comp (projectiveConstants k (Fin 3))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Genuine degree-zero cohomology identification on the glued threefold `X`**:
`H⁰(X, 𝒪_X(dσ)) ≃ₗ[k] H⁰(ℙ²_k, weierstrassPushSheaf k d)` via Aglib's
`moduleCohomologyPushforwardMap_bijective_zero` and `weierstrassPushforwardIso_zero`. -/
def weierstrassH0_equiv_pushSheafH0 (d : ℕ) :
    letI := moduleCohomologyModuleOfHom (weierstrassCY3 k hf hg)
      (weierstrassConstants k hf hg) (weierstrassDivLineBundle k hf hg (d : ℤ) 0).val 0
    letI := moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
      (projectiveConstants k (Fin 3)) (weierstrassPushSheaf k d) 0
    Sheaf.H (moduleAddSheaf (weierstrassCY3 k hf hg)
        (weierstrassDivLineBundle k hf hg (d : ℤ) 0).val) 0 ≃ₗ[k]
      Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3)) (weierstrassPushSheaf k d)) 0 := by
  let π := weierstrassPiP2 k 3 hf hg
  let M := (weierstrassDivLineBundle k hf hg (d : ℤ) 0).val
  let ePush := LinearEquiv.ofBijective
    (moduleCohomologyMapAlongLinear π (projectiveConstants k (Fin 3))
      (𝟙 ((Scheme.Modules.pushforward π).obj M)) 0)
    (moduleCohomologyPushforwardMap_bijective_zero π M)
  let eIso := (weierstrassPushforwardIso_zero k hf hg d).symm
  let eMod :
      letI := moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
        (projectiveConstants k (Fin 3)) ((Scheme.Modules.pushforward π).obj M) 0
      letI := moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
        (projectiveConstants k (Fin 3)) (weierstrassPushSheaf k d) 0
      Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
          ((Scheme.Modules.pushforward π).obj M)) 0 ≃ₗ[k]
        Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3)) (weierstrassPushSheaf k d)) 0 := by
    letI := moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
      (projectiveConstants k (Fin 3)) ((Scheme.Modules.pushforward π).obj M) 0
    letI := moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
      (projectiveConstants k (Fin 3)) (weierstrassPushSheaf k d) 0
    exact LinearEquiv.ofLinearMap
      (moduleCohomologyMapOfHom (ProjectiveSpace k (Fin 3)) (projectiveConstants k (Fin 3))
        eIso.hom 0)
      (moduleCohomologyMapOfHom (ProjectiveSpace k (Fin 3)) (projectiveConstants k (Fin 3))
        eIso.inv 0)
      (LinearMap.ext fun x => by
        change Sheaf.H.map _ 0 (Sheaf.H.map _ 0 x) = x
        rw [← Sheaf.H.map_comp_apply,
          ← (SheafOfModules.toSheaf (ProjectiveSpace k (Fin 3)).ringCatSheaf).map_comp,
          eIso.inv_hom_id,
          (SheafOfModules.toSheaf (ProjectiveSpace k (Fin 3)).ringCatSheaf).map_id]
        exact Sheaf.H.map_id_apply x)
      (LinearMap.ext fun x => by
        change Sheaf.H.map _ 0 (Sheaf.H.map _ 0 x) = x
        rw [← Sheaf.H.map_comp_apply,
          ← (SheafOfModules.toSheaf (ProjectiveSpace k (Fin 3)).ringCatSheaf).map_comp,
          eIso.hom_inv_id,
          (SheafOfModules.toSheaf (ProjectiveSpace k (Fin 3)).ringCatSheaf).map_id]
        exact Sheaf.H.map_id_apply x)
  exact ePush.symm.trans eMod

/-- **Genuine `h⁰(X, 𝒪_X(dσ)) = 1`** on the glued threefold `X = weierstrassCY3 k hf hg` for
every `d : ℕ`, every field `k`, and every homogeneous `f` (deg 12), `g` (deg 18). -/
theorem weierstrassH0_eq_one (d : ℕ) :
    letI := moduleCohomologyModuleOfHom (weierstrassCY3 k hf hg)
      (weierstrassConstants k hf hg) (weierstrassDivLineBundle k hf hg (d : ℤ) 0).val 0
    Module.finrank k (Sheaf.H (moduleAddSheaf (weierstrassCY3 k hf hg)
      (weierstrassDivLineBundle k hf hg (d : ℤ) 0).val) 0) = 1 := by
  letI := moduleCohomologyModuleOfHom (weierstrassCY3 k hf hg)
    (weierstrassConstants k hf hg) (weierstrassDivLineBundle k hf hg (d : ℤ) 0).val 0
  letI := moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
    (projectiveConstants k (Fin 3)) (weierstrassPushSheaf k d) 0
  exact (weierstrassH0_equiv_pushSheafH0 k hf hg d).finrank_eq.trans
    (weierstrassPushSheafH0_eq_one k d)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- `ProjectiveSpace.twistClassHom k (Fin 3) : ℤ →+ PicardGroup ℙ²_k` is injective. -/
theorem twistClassHom_p2_injective :
    Function.Injective (ProjectiveSpace.twistClassHom k (Fin 3)) := by
  intro a b hab
  have h0 : ProjectiveSpace.twistClassHom k (Fin 3) (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  by_contra hne
  have hdiff : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hpos : ∃ m : ℕ, 1 ≤ m ∧ ProjectiveSpace.twistClassHom k (Fin 3) (m : ℤ) = 0 := by
    by_cases hgt : 0 < a - b
    · refine ⟨(a - b).toNat, by omega, ?_⟩
      rwa [Int.toNat_of_nonneg hgt.le]
    · refine ⟨(b - a).toNat, by omega, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), show b - a = -(a - b) by ring, map_neg, h0, neg_zero]
  obtain ⟨m, hm, hm0⟩ := hpos
  rw [ProjectiveSpace.twistClassHom_apply, ← classOf_trivial] at hm0
  dsimp only [classOf] at hm0
  rw [class_eq_iff] at hm0
  obtain ⟨iso⟩ := hm0
  have hdim : projectiveCohomologyDim k (Fin 3)
      (ProjectiveSpace.twistingSheaf k (Fin 3) (m : ℤ)) 0 =
      projectiveCohomologyDim k (Fin 3)
        (ProjectiveSpace.twistingSheaf k (Fin 3) 0) 0 := by
    have e : ProjectiveSpace.twistingSheaf k (Fin 3) (m : ℤ) ≅
        ProjectiveSpace.twistingSheaf k (Fin 3) 0 :=
      iso ≪≫ coproductUniqueIso (fun _ : PUnit.{1} =>
          SheafOfModules.unit (ProjectiveSpace k (Fin 3)).ringCatSheaf) ≪≫
        (twistingZeroIso k (Fin 3)).symm
    exact projectiveCohomologyDim_congr k (Fin 3) e 0
  rw [BirkarProblem6.Ports.p2_h0_twist k m, weierstrassPushSheafH0_zero_summand k] at hdim
  have hge : 3 ≤ (m + 2).choose 2 := by
    calc 3 = (1 + 2).choose 2 := by decide
      _ ≤ (m + 2).choose 2 := Nat.choose_le_choose 2 (by omega)
  omega

/-- **Unconditional injectivity of `weierstrassPicHom : ℤ × ℤ →+ PicardGroup (weierstrassCY3 k hf hg)`**:
over every field `k` (including char 2, 3) and for every pair of homogeneous Weierstrass
polynomials `f` (deg 12), `g` (deg 18) (including singular fibers), the subgroup generated by
`[𝒪_X(σ)]` and `[𝒪_X(H)]` in `PicardGroup (weierstrassCY3 k hf hg)` is free abelian of rank 2. -/
theorem weierstrassPicHom_injective :
    Function.Injective (weierstrassPicHom k hf hg) := by
  intro ⟨d₁, n₁⟩ ⟨d₂, n₂⟩ heq
  have h0 : weierstrassPicHom k hf hg (d₁ - d₂, n₁ - n₂) = 0 := by
    change weierstrassPicHom k hf hg ((d₁, n₁) - (d₂, n₂)) = 0
    rw [map_sub, heq, sub_self]
  have hsig := congrArg (pullbackClass (weierstrassSigmaP2 k 3 hf hg)) h0
  rw [pullbackClass_zero, weierstrassSigmaP2_pullback_picHom] at hsig
  have hn : (n₁ - n₂) - 3 * (d₁ - d₂) = 0 :=
    twistClassHom_p2_injective k (by simpa only [map_zero] using hsig)
  have hrel : n₁ - n₂ = 3 * (d₁ - d₂) := by omega
  suffices hd : d₁ - d₂ = 0 by
    exact Prod.ext (sub_eq_zero.mp hd) (sub_eq_zero.mp (by rw [hrel, hd]; ring))
  by_contra hd_ne
  have hpos : ∃ m : ℕ, 1 ≤ m ∧ weierstrassPicHom k hf hg ((m : ℤ), 3 * (m : ℤ)) = 0 := by
    by_cases hgt : 0 < d₁ - d₂
    · refine ⟨(d₁ - d₂).toNat, by omega, ?_⟩
      rwa [Int.toNat_of_nonneg hgt.le, ← hrel]
    · refine ⟨(d₂ - d₁).toNat, by omega, ?_⟩
      rw [Int.toNat_of_nonneg (by omega),
        show ((d₂ - d₁ : ℤ), 3 * (d₂ - d₁)) = -((d₁ - d₂, n₁ - n₂) : ℤ × ℤ) by
          exact Prod.ext (by dsimp; ring) (by dsimp; rw [hrel]; ring),
        map_neg, h0, neg_zero]
  obtain ⟨m, hm, hm0⟩ := hpos
  have h00 : weierstrassPicHom k hf hg (0, 0) = 0 := map_zero _
  have hiso_X : (weierstrassDivLineBundle k hf hg (m : ℤ) (3 * (m : ℤ))).val ≅
      (weierstrassDivLineBundle k hf hg 0 0).val := by
    exact ((class_eq_iff (weierstrassCY3 k hf hg) _ _).mp (hm0.trans h00.symm)).some
  let π := weierstrassPiP2 k 3 hf hg
  let M : Option ↥(Finset.Icc 2 m) → (ProjectiveSpace k (Fin 3)).Modules :=
    fun o => ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist m (3 * (m : ℤ)) o)
  letI : Unique (Option ↥(Finset.Icc 2 0)) :=
    { default := none
      uniq := fun o => match o with
        | none => rfl
        | some j => by have hj := Finset.mem_Icc.mp j.property; omega }
  have hsum_iso : (⨁ M) ≅ ProjectiveSpace.twistingSheaf k (Fin 3) 0 :=
    weierstrassPushforwardIso k hf hg m (3 * (m : ℤ)) ≪≫
      (Scheme.Modules.pushforward π).mapIso hiso_X ≪≫
      (weierstrassPushforwardIso_zero k hf hg 0).symm ≪≫
      { hom := show weierstrassPushSheaf k 0 ⟶ ProjectiveSpace.twistingSheaf k (Fin 3) 0 from
          biproduct.desc fun o => eqToHom (by
            have ho : o = none := Subsingleton.elim o none; subst ho; rfl)
        inv := show ProjectiveSpace.twistingSheaf k (Fin 3) 0 ⟶ weierstrassPushSheaf k 0 from
          biproduct.ι (weierstrassPushSummand k 0) none
        hom_inv_id := by
          dsimp only [weierstrassPushSheaf]
          apply biproduct.hom_ext'
          intro o
          have ho : o = none := Subsingleton.elim o none; subst ho
          simp
        inv_hom_id := by
          dsimp only [weierstrassPushSheaf]
          simp }
  letI : Module k (Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3)) (⨁ M)) 0) :=
    moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3)) (projectiveConstants k (Fin 3)) (⨁ M) 0
  letI : ∀ o, Module k (Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3)) (M o)) 0) :=
    fun o => moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
      (projectiveConstants k (Fin 3)) (M o) 0
  letI : Module k (Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
      (ProjectiveSpace.twistingSheaf k (Fin 3) 0)) 0) :=
    moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
      (projectiveConstants k (Fin 3)) (ProjectiveSpace.twistingSheaf k (Fin 3) 0) 0
  have hdim_sum : Module.finrank k (Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3)) (⨁ M)) 0) = 1 := by
    have hcongr := projectiveCohomologyDim_congr k (Fin 3) hsum_iso 0
    exact hcongr.trans (weierstrassPushSheafH0_zero_summand k)
  have hfin_sum : Module.Finite k (Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3)) (⨁ M)) 0) :=
    Module.finite_of_finrank_pos (by omega)
  let eBip := moduleCohomologyBiproductLinearEquiv (ProjectiveSpace k (Fin 3))
    (projectiveConstants k (Fin 3)) 0 M
  let inclNone : Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3)) (M none)) 0 →ₗ[k]
      ∀ o, Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3)) (M o)) 0 :=
    { toFun := fun x o => match o with | none => x | some _ => 0
      map_add' := fun x y => funext fun o => by cases o <;> simp
      map_smul' := fun r x => funext fun o => by cases o <;> simp }
  have hinj : Function.Injective (eBip.symm.toLinearMap.comp inclNone) :=
    eBip.symm.injective.comp (fun x y h => congrFun h none)
  have hle : Module.finrank k (Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3)) (M none)) 0) ≤ 1 := by
    rw [← hdim_sum]
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hnone_dim : Module.finrank k (Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3)) (M none)) 0) =
      (3 * m + 2).choose 2 := by
    change projectiveCohomologyDim k (Fin 3)
      (ProjectiveSpace.twistingSheaf k (Fin 3) (3 * (m : ℤ) - 3 * (0 : ℤ))) 0 = _
    have htw : (3 * (m : ℤ) - 3 * (0 : ℤ)) = ((3 * m : ℕ) : ℤ) := by push_cast; ring
    rw [htw]
    exact BirkarProblem6.Ports.p2_h0_twist k (3 * m)
  rw [hnone_dim] at hle
  have hge : 10 ≤ (3 * m + 2).choose 2 := by
    calc 10 = (3 * 1 + 2).choose 2 := by decide
      _ ≤ (3 * m + 2).choose 2 := Nat.choose_le_choose 2 (by omega)
  omega

end Setup

end BirkarProblem6.StringTheory.WeierstrassPushforward


import BirkarProblem6.StringTheory.WeierstrassSchemeDemarkingModel
import Aglib.AlgebraicGeometry.ProjectiveSpace.Twisting
import Aglib.AlgebraicGeometry.ProjectiveSpace.Twisting.Picard
import Aglib.AlgebraicGeometry.Modules.Invertible.Gluing
import Aglib.AlgebraicGeometry.Modules.Invertible.Gluing.Tensor
import Aglib.AlgebraicGeometry.Modules.Invertible.Gluing.PullbackCocycle
import Aglib.AlgebraicGeometry.Modules.Invertible.Gluing.Cohomologous

/-!
# Genuine line bundles `𝒪_X(dσ + nH)` and `PicardGroup` subgroup on `weierstrassCY3`

This module advances T2-a directly on the **nine-chart glued Calabi–Yau threefold scheme**
`X = weierstrassCY3 k hf hg ⊂ ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(6) ⊕ 𝒪(9))` over `B = ProjectiveSpace k (Fin 3)`
(`π = weierstrassPiP2 k 3 hf hg`, `σ = weierstrassSigmaP2 k 3 hf hg`), with zero `sorry` and
standard axioms only.

## What is constructed and proved

* **12-chart open cover separating the zero section `σ`** (`weierstrassDivCover k hf hg`):
  Each base chart `i : Fin 3` contributes four opens of `X`:
  - `(i, 0)`: chart `U_{(i, 0)}` (`x ≠ 0`),
  - `(i, 1)`: principal open `D(h_i) ⊆ U_{(i, 1)}` containing `σ(U_i)`,
  - `(i, 2)`: affine Weierstrass chart `U_{(i, 2)}` (`z ≠ 0`),
  - `(i, 3)`: principal open `D(v_i) ⊆ U_{(i, 1)}`.
  Because `h_i = 1 - f_i u_i v_i - g_i v_i²`, `D(h_i) ⊔ D(v_i) = U_{(i, 1)}`, so these 12 opens cover
  all of `X` (`weierstrassDivCover_iSup`).
* **Exact Cartier transition unit of `σ`** (`weierstrassSigmaCocycle`):
  On `D(h_i)`, the section `σ` is cut out by the non-zero-divisor `u_i = x/y`
  (`secLocalSigmaHom_ker`), while on the other 9 opens `σ` is empty (`f = 1`). Every pairwise ratio
  is a genuine unit in `Γ(X, W c₁ ⊓ W c₂)ˣ`:
  - on `D(h_i) ⊓ D(h_j)`: `u_i / u_j = π^*(x_i / x_j)^3` (by `secU_transition` at `m = 3`),
  - on `D(h_i) ⊓ W c₂` (`c₂.2 ≠ 1`): `u_i` itself is a unit (since `u_i³ = v_i h_i`),
  - on `W c₁ ⊓ D(h_j)` (`c₁.2 ≠ 1`): `u_j⁻¹`,
  - otherwise: `1`.
  All 8 cocycle cases hold on the nose on `weierstrassCY3 k hf hg`.
* **Genuine base-pullback cocycle** (`weierstrassBaseDivCocycle`):
  Restriction of `π^* (ProjectiveSpace.coordinateUnitCocycle k (Fin 3))` to the 12-chart cover.
* **Genuine line bundles `𝒪_X(dσ + nH)` and `ℤ² →+ PicardGroup X`**
  (`weierstrassSigmaLineBundle`, `weierstrassDivLineBundle`, `weierstrassPicHom`):
  For every `(d, n) : ℤ × ℤ`, `𝒪_X(dσ + nH)` is a genuine `IsLocallyRankOne` /
  `IsFiniteLocallyFree` object of `(weierstrassCY3 k hf hg).Modules` whose class in
  `PicardGroup (weierstrassCY3 k hf hg)` is additive in `(d, n)`, with:
  - `weierstrassPicHom_base`: `weierstrassPicHom (0, n) = pullbackClass π (twistClassHom k (Fin 3) n)`.
* **Exact adjunction pullback along `σ : ℙ²_k ⟶ X`** (`weierstrassSigmaP2_pullback_picHom`):
  `σ ⁻¹ᵁ W (i, 1) = coordinateOpen k (Fin 3) i` and `σ ⁻¹ᵁ W (i, α) = ⊥` for `α ≠ 1`.
  Pulling `𝒪_X(dσ + nH)` back along `σ` gives `𝒪_{ℙ²}(n - 3d)` in `PicardGroup (ℙ²_k)`, in
  particular `σ^* 𝒪_X(σ) = 𝒪_{ℙ²}(-3) = ω_{ℙ²}`.

## Honest scope note

This module builds the genuine line bundles `𝒪_X(dσ + nH)` on `X = weierstrassCY3 k hf hg` and
proves the exact `σ^*` adjunction identity in `PicardGroup (ℙ²_k)`. The sheaf isomorphism
`π_* 𝒪_X(dσ + nH) ≅ ⨁_{j ∈ {0} ∪ [2, d]} 𝒪_{ℙ²}(n - 3j)` in `(ProjectiveSpace k (Fin 3)).Modules`,
the degree-0 cohomology identification on `X`, and injectivity of `weierstrassPicHom` are proved
in the follow-up module `WeierstrassPushforwardIso.lean`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules.Invertible
open AlgebraicGeometry.ProjectiveSpace
open BirkarProblem6.StringTheory.WeierstrassScheme
open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace BirkarProblem6.StringTheory.WeierstrassLineBundles

/-! ## 1. Generic `UnitCocycle` algebra and empty-open helper -/

/-- Any two sections of a scheme's structure sheaf over an empty open coincide. -/
theorem section_eq_of_eq_bot {X : Scheme.{0}} {V : X.Opens} (hV : V = ⊥)
    (a b : Γ(X, V)) : a = b := by
  subst hV
  exact X.sheaf.eq_of_locally_eq' (fun _ : PEmpty.{1} => (⊥ : X.Opens)) ⊥
    (fun e : PEmpty.{1} => PEmpty.elim e) (fun _ hx => False.elim hx) a b
    (fun e : PEmpty.{1} => PEmpty.elim e)

/-- Any two units of a scheme's structure sheaf over an empty open coincide. -/
theorem units_eq_of_eq_bot {X : Scheme.{0}} {V : X.Opens} (hV : V = ⊥)
    (a b : (Γ(X, V))ˣ) : a = b :=
  Units.ext (section_eq_of_eq_bot hV a.val b.val)

theorem unitCocycle_zpow_zero {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}
    (c : UnitCocycle U) : c.zpow 0 = 1 :=
  UnitCocycle.ext fun i j => by simp [UnitCocycle.zpow_transition]

theorem unitCocycle_zpow_add {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}
    (c : UnitCocycle U) (a b : ℤ) : c.zpow (a + b) = c.zpow a * c.zpow b :=
  UnitCocycle.ext fun i j => by simp [UnitCocycle.zpow_transition, zpow_add]

theorem unitCocycle_zpow_one {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}
    (c : UnitCocycle U) : c.zpow 1 = c :=
  UnitCocycle.ext fun i j => by simp [UnitCocycle.zpow_transition]

theorem unitCocycle_mul_comm {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}
    (c₁ c₂ : UnitCocycle U) : c₁ * c₂ = c₂ * c₁ :=
  UnitCocycle.ext fun i j => by simp [UnitCocycle.mul_transition, mul_comm]

theorem classOf_lineBundle_one {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}
    (hU : iSup U = ⊤) : classOf X ((1 : UnitCocycle U).lineBundle hU) = 0 := by
  rw [← classOf_trivial X]
  exact (class_eq_iff X _ _).mpr ⟨UnitCocycle.oneSheafIso hU ≪≫
    (CategoryTheory.Limits.coproductUniqueIso
      (fun _ : PUnit.{1} => SheafOfModules.unit X.ringCatSheaf)).symm⟩

theorem classOf_lineBundle_zpow {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}
    (c : UnitCocycle U) (hU : iSup U = ⊤) (n : ℤ) :
    classOf X ((c.zpow n).lineBundle hU) = n • classOf X (c.lineBundle hU) := by
  induction n using Int.induction_on with
  | zero =>
    rw [unitCocycle_zpow_zero, classOf_lineBundle_one hU, zero_zsmul]
  | succ m ih =>
    rw [unitCocycle_zpow_add, UnitCocycle.classOf_lineBundle_mul, ih,
      unitCocycle_zpow_one, add_zsmul, one_zsmul]
  | pred m ih =>
    have heq : c.zpow (-(m : ℤ) - 1) * c = c.zpow (-(m : ℤ)) := by
      have h1 : c.zpow (-(m : ℤ) - 1 + 1) = c.zpow (-(m : ℤ) - 1) * c.zpow 1 :=
        unitCocycle_zpow_add c (-(m : ℤ) - 1) 1
      rw [unitCocycle_zpow_one] at h1
      rw [← h1]
      exact congrArg c.zpow (by ring)
    have hsum : classOf X ((c.zpow (-(m : ℤ) - 1)).lineBundle hU) +
        classOf X (c.lineBundle hU) =
        classOf X ((c.zpow (-(m : ℤ))).lineBundle hU) := by
      rw [← UnitCocycle.classOf_lineBundle_mul, heq]
    rw [ih] at hsum
    have hstep := eq_sub_of_add_eq hsum
    simpa only [sub_eq_add_neg, add_zsmul, neg_zsmul, one_zsmul] using hstep

theorem openImmersion_top_le {X : Scheme.{0}} {R : Type} [CommRing R]
    (f : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion f]
    {V : X.Opens} (hV : f.opensRange = V) :
    (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ f ⁻¹ᵁ V := by
  intro x _
  change f x ∈ V
  rw [← hV]
  exact ⟨x, rfl⟩

/-- If a scheme's open immersion `f : Spec R ⟶ X` lands in `V` with `f.opensRange = V`, pulling
sections back along `f` gives a ring isomorphism `Γ(X, V) ≅ R`. -/
def openImmersionSecIso {X : Scheme.{0}} {R : Type} [CommRing R]
    (f : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion f] :
    Γ(X, f.opensRange) ≅ CommRingCat.of R :=
  let e := IsOpenImmersion.isoOfRangeEq f f.opensRange.ι (by simp)
  let eTop : Γ(f.opensRange.toScheme, ⊤) ≅ Γ(Spec (CommRingCat.of R), ⊤) :=
    { hom := e.hom.appTop
      inv := e.inv.appTop
      hom_inv_id := by rw [← Scheme.Hom.comp_appTop, e.inv_hom_id, Scheme.Hom.id_appTop]
      inv_hom_id := by rw [← Scheme.Hom.comp_appTop, e.hom_inv_id, Scheme.Hom.id_appTop] }
  f.opensRange.topIso.symm ≪≫ eTop ≪≫ Scheme.ΓSpecIso (CommRingCat.of R)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem appLE_top_top {X Y : Scheme.{0}} (f : X ⟶ Y) :
    f.appLE ⊤ ⊤ (fun _ _ => trivial) = f.appTop := by
  rw [Scheme.Hom.appLE, Scheme.Hom.appTop]
  have h : X.presheaf.map (homOfLE (show (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤ from fun _ _ => trivial)).op =
      𝟙 _ :=
    (congrArg X.presheaf.map rfl).trans (X.presheaf.map_id (op (⊤ : X.Opens)))
  exact (congrArg (f.app ⊤ ≫ ·) h).trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private lemma opens_ι_appLE {X : Scheme.{0}} (V : X.Opens) :
    V.ι.appLE V ⊤ (fun p _ => p.2) = V.topIso.inv := by
  rw [Scheme.Opens.ι_appLE]; rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem appLE_eq_of_eq_id {X : Scheme.{0}} {g : X ⟶ X} (hg : g = 𝟙 X)
    {V W : X.Opens} (hWV : W ≤ g ⁻¹ᵁ V) (hW : W = V) (s : Γ(X, V)) :
    (g.appLE V W hWV).hom s = sectionRestrict X hW.le s := by
  subst hg; subst hW
  rw [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp]

private lemma awayLift_apply {R S : Type} [CommRing R] [CommRing S]
    (x : R) (g : R →+* S) (hg : IsUnit (g x)) (a : R) :
    Localization.awayLift g x hg (algebraMap R (Localization.Away x) a) = g a :=
  IsLocalization.Away.lift_eq x hg a

private lemma awayLift_comp_algebraMap {R S : Type} [CommRing R] [CommRing S]
    (x : R) (g : R →+* S) (hg : IsUnit (g x)) :
    (Localization.awayLift g x hg).comp (algebraMap R (Localization.Away x)) = g :=
  RingHom.ext fun a => awayLift_apply x g hg a

private lemma specMap_comp_two {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom (g.comp f)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

private lemma specMap_comp_three {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : B →+* C) (h : C →+* D) :
    Spec.map (CommRingCat.ofHom h) ≫ Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom (h.comp (g.comp f))) := by
  rw [specMap_comp_two, specMap_comp_two]

theorem openImmersionSecIso_hom {X : Scheme.{0}} {R : Type} [CommRing R]
    (f : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion f] :
    (openImmersionSecIso f).hom =
      f.appLE f.opensRange ⊤ (openImmersion_top_le f rfl) ≫
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom := by
  change (f.opensRange.topIso.inv ≫
      (IsOpenImmersion.isoOfRangeEq f f.opensRange.ι (by simp)).hom.appTop) ≫
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom = _
  congr 1
  let e := IsOpenImmersion.isoOfRangeEq f f.opensRange.ι (by simp)
  have hfac : e.hom ≫ f.opensRange.ι = f := IsOpenImmersion.isoOfRangeEq_hom_fac f f.opensRange.ι _
  have hι : f.opensRange.ι.appLE f.opensRange ⊤ (fun p _ => p.2) = f.opensRange.topIso.inv :=
    opens_ι_appLE f.opensRange
  have he : e.hom.appLE ⊤ ⊤ (fun _ _ => trivial) = e.hom.appTop :=
    appLE_top_top e.hom
  have hcomp := Scheme.Hom.appLE_comp_appLE e.hom f.opensRange.ι f.opensRange ⊤ ⊤
    (fun p _ => p.2) (fun _ _ => trivial)
  rw [hι, he] at hcomp
  simpa only [hfac] using hcomp

/-- Checking equality of sections on `V` after pulling back along an open immersion `f` whose
range equals `V`. -/
theorem section_ext_of_openImmersion {X : Scheme.{0}} {R : Type} [CommRing R]
    (f : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion f]
    {V : X.Opens} (hV : f.opensRange = V)
    {s t : Γ(X, V)}
    (h : (f.appLE V ⊤ (openImmersion_top_le f hV)).hom s =
      (f.appLE V ⊤ (openImmersion_top_le f hV)).hom t) :
    s = t := by
  subst hV
  have hinj : Function.Injective (openImmersionSecIso f).hom.hom :=
    (openImmersionSecIso f).commRingCatIsoToRingEquiv.injective
  apply hinj
  rw [openImmersionSecIso_hom]
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using
    congrArg (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom h

/-- If a section `s ∈ Γ(X, V)` pulls back to a unit along an open immersion `f : Spec R ⟶ X` with
`f.opensRange = V`, then `s` is a unit in `Γ(X, V)`. -/
theorem isUnit_of_openImmersion_appLE {X : Scheme.{0}} {R : Type} [CommRing R]
    (f : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion f]
    {V : X.Opens} (hV : f.opensRange = V) (s : Γ(X, V))
    (hs : IsUnit ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
      ((f.appLE V ⊤ (openImmersion_top_le f hV)).hom s))) :
    IsUnit s := by
  subst hV
  have heq : (openImmersionSecIso f).hom.hom s =
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        ((f.appLE f.opensRange ⊤ (openImmersion_top_le f rfl)).hom s) := by
    rw [openImmersionSecIso_hom]
    rfl
  rw [← heq] at hs
  have h := hs.map (openImmersionSecIso f).inv.hom
  have hcancel : (openImmersionSecIso f).inv.hom ((openImmersionSecIso f).hom.hom s) = s :=
    congrArg (fun φ => φ.hom s) (openImmersionSecIso f).hom_inv_id
  rwa [hcancel] at h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Restricting a unit cocycle from a 12-chart cover whose `α ≠ 1` opens are empty to its
3-chart subcover `i ↦ (i, 1)` preserves the glued module sheaf up to isomorphism. -/
def subcoverFin4OneIso {X : Scheme.{0}} {U : Fin 3 × Fin 4 → X.Opens}
    (c : UnitCocycle U) (hbot : ∀ i : Fin 3, ∀ α : Fin 4, α ≠ 1 → U (i, α) = ⊥)
    (c' : UnitCocycle (fun i : Fin 3 => U (i, 1)))
    (htrans : ∀ i j : Fin 3, c'.transition i j = c.transition (i, 1) (j, 1)) :
    c.sheaf ≅ c'.sheaf :=
  let fwd (V : X.Opens) : c.Sections V →ₗ[Γ(X, V)] c'.Sections V :=
    { toFun := fun s =>
        ⟨fun i => s.val (i, 1), fun W hWV i j hi hj => by
          have ht : c'.transitionOn i j hi hj = c.transitionOn (i, 1) (j, 1) hi hj := by
            simp only [UnitCocycle.transitionOn, htrans]
          rw [ht]
          exact s.property W hWV (i, 1) (j, 1) hi hj⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  let bwd (V : X.Opens) : c'.Sections V →ₗ[Γ(X, V)] c.Sections V :=
    { toFun := fun t =>
        ⟨fun p => if h : p.2 = 1 then
            sectionRestrict X (le_inf inf_le_left (by rw [← h]; exact inf_le_right)) (t.val p.1)
          else 0,
         fun W hWV p q hp hq => by
           by_cases hp1 : p.2 = 1
           · by_cases hq1 : q.2 = 1
             · have ht : c.transitionOn p q hp hq =
                   c'.transitionOn p.1 q.1 (by rwa [← hp1]) (by rwa [← hq1]) := by
                 rcases p with ⟨i, α⟩; rcases q with ⟨j, β⟩
                 dsimp only at hp1 hq1; subst hp1; subst hq1
                 simp only [UnitCocycle.transitionOn, htrans]
               dsimp only
               rw [dite_eq_left hp1, dite_eq_left hq1, ht, sectionRestrict_comp, sectionRestrict_comp]
               exact t.property W hWV p.1 q.1 (by rwa [← hp1]) (by rwa [← hq1])
             · have hW : W = ⊥ := le_bot_iff.mp (hq.trans (hbot q.1 q.2 hq1).le)
               exact section_eq_of_eq_bot hW _ _
           · have hW : W = ⊥ := le_bot_iff.mp (hp.trans (hbot p.1 p.2 hp1).le)
             exact section_eq_of_eq_bot hW _ _⟩
      map_add' := fun s t => by
        apply Subtype.ext; funext p
        change (if h : p.2 = 1 then sectionRestrict X _ (s.val p.1 + t.val p.1) else 0) =
          (if h : p.2 = 1 then sectionRestrict X _ (s.val p.1) else 0) +
          (if h : p.2 = 1 then sectionRestrict X _ (t.val p.1) else 0)
        by_cases hp : p.2 = 1
        · simp only [dite_eq_left hp, map_add]
        · simp only [dite_eq_right hp, add_zero]
      map_smul' := fun r s => by
        apply Subtype.ext; funext p
        change (if h : p.2 = 1 then sectionRestrict X _ (sectionRestrict X inf_le_left r * s.val p.1) else 0) =
          sectionRestrict X inf_le_left r * (if h : p.2 = 1 then sectionRestrict X _ (s.val p.1) else 0)
        by_cases hp : p.2 = 1
        · simp only [dite_eq_left hp, map_mul, sectionRestrict_comp]
        · simp only [dite_eq_right hp, mul_zero] }
  let e (V : X.Opens) : c.Sections V ≃ₗ[Γ(X, V)] c'.Sections V :=
    LinearEquiv.ofLinearMap (fwd V) (bwd V)
      (LinearMap.ext fun t => by
        apply Subtype.ext; funext i
        change sectionRestrict X _ (t.val i) = t.val i
        exact sectionRestrict_refl X _ _)
      (LinearMap.ext fun s => by
        apply Subtype.ext; funext p
        by_cases hp : p.2 = 1
        · rcases p with ⟨i, α⟩; dsimp only at hp; subst hp
          change sectionRestrict X _ (s.val (i, 1)) = s.val (i, 1)
          exact sectionRestrict_refl X _ _
        · exact section_eq_of_eq_bot (le_bot_iff.mp (inf_le_right.trans (hbot p.1 p.2 hp).le)) _ _)
  (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimageIso <|
    _root_.PresheafOfModules.isoMk (fun V => (e V.unop).toModuleIso) (by
      intro V W g
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      apply Subtype.ext
      funext i
      rfl)

/-! ## 2. The 12-chart open cover of `weierstrassCY3` separating `σ` -/

section Setup

variable (k : Type) [Field k] {f g : MvPolynomial (Fin 3) k}
  (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)

private theorem fiberElem_1_0' : fiberElem k 1 0 = MvPolynomial.X 2 := by
  rw [fiberElem, show (0 : Fin 3) = (p2OtherIdx 1 0).1 from rfl, fiberDehom_X_other]; rfl

private theorem fiberElem_1_2' : fiberElem k 1 2 = MvPolynomial.X 3 := by
  rw [fiberElem, show (2 : Fin 3) = (p2OtherIdx 1 1).1 from rfl, fiberDehom_X_other]; rfl

private lemma glueData_ι_isOpenImmersion (D : Scheme.GlueData.{0}) (p : D.J) :
    IsOpenImmersion (D.ι p) := inferInstance

instance weierstrassGlue_ι_isOpenImmersion (p : Fin 3 × Fin 3) :
    IsOpenImmersion ((weierstrassGlue k 3 hf hg).ι p) :=
  glueData_ι_isOpenImmersion (weierstrassGlue k 3 hf hg) p

/-- Abbreviation for the nine-chart affine open `U_{(i, α)}` of `weierstrassCY3 k hf hg`. -/
abbrev weierstrassU9 (p : Fin 3 × Fin 3) : (weierstrassCY3 k hf hg).Opens :=
  ((weierstrassGlue k 3 hf hg).ι p).opensRange

/-- Principal open immersion `Spec (Localization.Away r) ⟶ weierstrassCY3 k hf hg` inside the
section chart `(i, 1)`. -/
def secLocMap (i : Fin 3) (r : secChartRing k f g i) :
    Spec (CommRingCat.of (Localization.Away r)) ⟶ weierstrassCY3 k hf hg :=
  Spec.map (CommRingCat.ofHom (algebraMap (secChartRing k f g i) (Localization.Away r))) ≫
    (weierstrassGlue k 3 hf hg).ι (i, 1)

private lemma specMap_away_comp_isOpenImmersion {X : Scheme.{0}} {A : Type} [CommRing A]
    (r : A) (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r))) ≫ ι) :=
  inferInstance

instance secLocMap_isOpenImmersion (i : Fin 3) (r : secChartRing k f g i) :
    IsOpenImmersion (secLocMap k hf hg i r) :=
  @specMap_away_comp_isOpenImmersion _ _ _ r _
    (weierstrassGlue_ι_isOpenImmersion k hf hg (i, 1))

/-- The principal open `D(r) ⊆ U_{(i, 1)}` inside `weierstrassCY3 k hf hg`. -/
def secOpen (i : Fin 3) (r : secChartRing k f g i) : (weierstrassCY3 k hf hg).Opens :=
  (secLocMap k hf hg i r).opensRange

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem mem_secOpen_iff (i : Fin 3) (r : secChartRing k f g i)
    (x : weierstrassCY3 k hf hg) :
    x ∈ secOpen k hf hg i r ↔
      ∃ y : PrimeSpectrum (secChartRing k f g i),
        (weierstrassGlue k 3 hf hg).ι (i, 1) y = x ∧ r ∉ y.asIdeal := by
  constructor
  · rintro ⟨z, hz⟩
    let y : PrimeSpectrum (secChartRing k f g i) :=
      PrimeSpectrum.comap (algebraMap (secChartRing k f g i) (Localization.Away r)) z
    refine ⟨y, hz, ?_⟩
    have hmem : y ∈ (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum (secChartRing k f g i))) := by
      rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
      exact ⟨z, rfl⟩
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hmem
  · rintro ⟨y, hy, hr⟩
    have hmem : y ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (secChartRing k f g i) (Localization.Away r))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
      exact (PrimeSpectrum.mem_basicOpen _ _).mpr hr
    obtain ⟨z, hz⟩ := hmem
    refine ⟨z, ?_⟩
    change (Spec.map (CommRingCat.ofHom (algebraMap (secChartRing k f g i) (Localization.Away r))) ≫
      (weierstrassGlue k 3 hf hg).ι (i, 1)) z = x
    rw [Scheme.Hom.comp_apply]
    have hz' : Spec.map (CommRingCat.ofHom (algebraMap (secChartRing k f g i) (Localization.Away r))) z = y := hz
    rw [hz']
    exact hy

theorem secOpen_le_u9 (i : Fin 3) (r : secChartRing k f g i) :
    secOpen k hf hg i r ≤ weierstrassU9 k hf hg (i, 1) := by
  intro x hx
  obtain ⟨y, hy, _⟩ := (mem_secOpen_iff k hf hg i r x).mp hx
  exact ⟨y, hy⟩

/-- The **12-chart open cover** of `weierstrassCY3 k hf hg`:
- `(i, 0)` = chart `U_{(i, 0)}` (`x ≠ 0`),
- `(i, 1)` = `D(h_i) ⊆ U_{(i, 1)}` (neighborhood of `σ(U_i)`),
- `(i, 2)` = chart `U_{(i, 2)}` (`z ≠ 0`, affine Weierstrass chart),
- `(i, 3)` = `D(v_i) ⊆ U_{(i, 1)}`. -/
def weierstrassDivCover (c : Fin 3 × Fin 4) : (weierstrassCY3 k hf hg).Opens :=
  match c.2 with
  | 0 => weierstrassU9 k hf hg (c.1, 0)
  | 1 => secOpen k hf hg c.1 (secH k f g c.1)
  | 2 => weierstrassU9 k hf hg (c.1, 2)
  | 3 => secOpen k hf hg c.1 (secV k f g c.1)

/-- `D(h_i) ⊔ D(v_i) = U_{(i, 1)}`, since `h_i = 1 - f_i u_i v_i - g_i v_i²`. -/
theorem secH_sup_secV_eq_u9 (i : Fin 3) :
    secOpen k hf hg i (secH k f g i) ⊔ secOpen k hf hg i (secV k f g i) =
      weierstrassU9 k hf hg (i, 1) := by
  apply le_antisymm
  · exact sup_le (secOpen_le_u9 k hf hg i _) (secOpen_le_u9 k hf hg i _)
  · intro x hx
    obtain ⟨y, rfl⟩ : ∃ y : PrimeSpectrum (secChartRing k f g i),
        (weierstrassGlue k 3 hf hg).ι (i, 1) y = x := hx
    by_cases hv : secV k f g i ∈ y.asIdeal
    · left
      change (weierstrassGlue k 3 hf hg).ι (i, 1) y ∈ secOpen k hf hg i (secH k f g i)
      rw [mem_secOpen_iff]
      refine ⟨y, rfl, ?_⟩
      intro hh
      have h1 : (1 : secChartRing k f g i) ∈ y.asIdeal := by
        have hdecomp : (1 : secChartRing k f g i) =
            secH k f g i +
              (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k (dehomP2 k i f)) *
                secU k f g i +
              Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k (dehomP2 k i g)) *
                secV k f g i) * secV k f g i := by
          dsimp only [secH]; ring
        rw [hdecomp]
        exact y.asIdeal.add_mem hh (y.asIdeal.mul_mem_left _ hv)
      exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    · right
      exact (mem_secOpen_iff k hf hg i _ _).mpr ⟨y, rfl, hv⟩

/-- The 12-chart family covers all of `weierstrassCY3 k hf hg`. -/
theorem weierstrassDivCover_iSup : ⨆ c, weierstrassDivCover k hf hg c = ⊤ := by
  apply top_unique
  rw [← glueData_iSup_opensRange_eq_top (weierstrassGlue k 3 hf hg)]
  refine iSup_le fun ⟨i, α⟩ => ?_
  fin_cases α
  · exact le_iSup (weierstrassDivCover k hf hg) (i, 0)
  · change weierstrassU9 k hf hg (i, 1) ≤ _
    rw [← secH_sup_secV_eq_u9 k hf hg i]
    exact sup_le (le_iSup (weierstrassDivCover k hf hg) (i, 1))
      (le_iSup (weierstrassDivCover k hf hg) (i, 3))
  · exact le_iSup (weierstrassDivCover k hf hg) (i, 2)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Each of the 12 charts lies inside `π⁻¹(U_i)` on `ProjectiveSpace k (Fin 3)`. -/
theorem weierstrassDivCover_le_pi_coordinateOpen (c : Fin 3 × Fin 4) :
    weierstrassDivCover k hf hg c ≤
      weierstrassPiP2 k 3 hf hg ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) c.1 := by
  have hu9 : ∀ (i α : Fin 3), weierstrassU9 k hf hg (i, α) ≤
      weierstrassPiP2 k 3 hf hg ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i := by
    intro i α x hx
    obtain ⟨y, rfl⟩ : ∃ y : PrimeSpectrum
        (MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g (i, α)),
        (weierstrassGlue k 3 hf hg).ι (i, α) y = x := hx
    change (weierstrassPiP2 k 3 hf hg) ((weierstrassGlue k 3 hf hg).ι (i, α) y) ∈
      ProjectiveSpace.coordinateOpen k (Fin 3) i
    change ((weierstrassGlue k 3 hf hg).ι (i, α) ≫ weierstrassPi k 3 hf hg ≫
        p2GlueToProjectiveSpace k) y ∈ ProjectiveSpace.coordinateOpen k (Fin 3) i
    rw [← Category.assoc, weierstrassGlue_ι_pi, Category.assoc]
    change (p2GlueToProjectiveSpace k) ((p2Glue k).ι i _) ∈
      ProjectiveSpace.coordinateOpen k (Fin 3) i
    change _ ∈ p2GlueToProjectiveSpace k ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i
    rw [p2GlueToProjectiveSpace_preimage_coordinateOpen]
    exact ⟨_, rfl⟩
  rcases c with ⟨i, α⟩
  fin_cases α
  · exact hu9 i 0
  · exact (secOpen_le_u9 k hf hg i _).trans (hu9 i 1)
  · exact hu9 i 2
  · exact (secOpen_le_u9 k hf hg i _).trans (hu9 i 1)

/-! ## 3. Exact base-pullback unit cocycle and `secU` transition identities -/

/-- Pullback of `ProjectiveSpace.coordinateUnitCocycle` along `π : X ⟶ ℙ²_k` to the 12-chart
cover `weierstrassDivCover`. On `U_i ∩ U_j`, this is `π^*(x_i / x_j)`. -/
def weierstrassBaseDivCocycle : UnitCocycle (weierstrassDivCover k hf hg) where
  transition c₁ c₂ :=
    Units.map (sectionRestrict (weierstrassCY3 k hf hg)
      (le_inf
        (inf_le_left.trans (weierstrassDivCover_le_pi_coordinateOpen k hf hg c₁))
        (inf_le_right.trans (weierstrassDivCover_le_pi_coordinateOpen k hf hg c₂)))).toMonoidHom
      (((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).pullbackCocycle
        (weierstrassPiP2 k 3 hf hg) (fun _ => rfl)).transition c₁.1 c₂.1)
  cocycle c₁ c₂ c₃ V h1 h2 h3 := by
    have hV1 : V ≤ weierstrassPiP2 k 3 hf hg ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) c₁.1 :=
      h1.trans (weierstrassDivCover_le_pi_coordinateOpen k hf hg c₁)
    have hV2 : V ≤ weierstrassPiP2 k 3 hf hg ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) c₂.1 :=
      h2.trans (weierstrassDivCover_le_pi_coordinateOpen k hf hg c₂)
    have hV3 : V ≤ weierstrassPiP2 k 3 hf hg ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) c₃.1 :=
      h3.trans (weierstrassDivCover_le_pi_coordinateOpen k hf hg c₃)
    simp only [UnitCocycle.units_map_sectionRestrict_comp]
    exact ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).pullbackCocycle
      (weierstrassPiP2 k 3 hf hg) (fun _ => rfl)).cocycle c₁.1 c₂.1 c₃.1 V hV1 hV2 hV3

/-- Chart `(i, α)` ring map to the `j`-th overlap localization in `weierstrassCY3`. -/
private theorem mem_weierstrassU9_iff (p q : Fin 3 × Fin 3)
    (y : PrimeSpectrum (MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g q)) :
    (weierstrassGlue k 3 hf hg).ι q y ∈ weierstrassU9 k hf hg p ↔
      Ideal.Quotient.mk (weierstrassIdeal k f g q) (bundleElem k q p) ∉ y.asIdeal :=
  ((bundleGlueSpec k 3).quotient (weierstrassIdeal k f g)
      (weierstrassIdeal_compat k 3 hf hg)).mem_opensRange_ι_iff
    ((bundleGlueSpec k 3).quotient_hcocycle (bundleGlueSpec_hcocycle k 3)
      (weierstrassIdeal k f g) (weierstrassIdeal_compat k 3 hf hg)) p q y

private theorem weierstrassGlue_sec_compat (i j : Fin 3) :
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
/-- Overlap of two section charts `D(h_i) ⊓ D(h_j)` equals the principal open
`D(mk (bundleElem (i,1) (j,1)) * secH i)` inside chart `(i, 1)`. -/
theorem secOverlap_eq_secOpen (i j : Fin 3) :
    secOpen k hf hg i
      (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (j, 1)) *
        secH k f g i) =
      weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, 1) := by
  let eij : secChartRing k f g i :=
    Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (j, 1))
  let eji : secChartRing k f g j :=
    Ideal.Quotient.mk (weierstrassIdeal k f g (j, 1)) (bundleElem k (j, 1) (i, 1))
  let φ := (weierstrassGlueSpec k 3 hf hg).φ (i, 1) (j, 1)
  have hcompat := weierstrassGlue_sec_compat k hf hg i j
  ext x
  constructor
  · intro hx
    obtain ⟨y, rfl, hmul⟩ := (mem_secOpen_iff k hf hg i _ x).mp hx
    have heij : eij ∉ y.asIdeal := fun h => hmul (y.asIdeal.mul_mem_right _ h)
    have hhi : secH k f g i ∉ y.asIdeal := fun h => hmul (y.asIdeal.mul_mem_left _ h)
    refine ⟨(mem_secOpen_iff k hf hg i _ _).mpr ⟨y, rfl, hhi⟩, ?_⟩
    have hmem_loc : y ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (secChartRing k f g i) (Localization.Away eij))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away eij) eij]
      exact (PrimeSpectrum.mem_basicOpen _ _).mpr heij
    obtain ⟨z, hz⟩ := hmem_loc
    let algJ : secChartRing k f g j →+* Localization.Away eji :=
      algebraMap (secChartRing k f g j) (Localization.Away eji)
    let y' : PrimeSpectrum (secChartRing k f g j) :=
      PrimeSpectrum.comap (φ.comp algJ) z
    have hpt : (weierstrassGlue k 3 hf hg).ι (j, 1) y' = (weierstrassGlue k 3 hf hg).ι (i, 1) y := by
      have h := congrArg (fun m => m z) hcompat
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
      exact (congrArg ((weierstrassGlue k 3 hf hg).ι (j, 1))
        (PrimeSpectrum.comap_comp_apply algJ φ z)).trans
        (h.symm.trans (congrArg ((weierstrassGlue k 3 hf hg).ι (i, 1)) hz))
    refine (mem_secOpen_iff k hf hg j _ _).mpr ⟨y', hpt, ?_⟩
    intro hhj
    have hφh : φ (algJ (secH k f g j)) ∈ z.asIdeal := hhj
    rw [show φ (algJ (secH k f g j)) =
        algebraMap (secChartRing k f g i) (Localization.Away eij) (secH k f g i) from
      secH_transition k 3 hf hg i j] at hφh
    have hmem_z : secH k f g i ∈
        (PrimeSpectrum.comap (algebraMap (secChartRing k f g i) (Localization.Away eij)) z).asIdeal := hφh
    rw [hz] at hmem_z
    exact hhi hmem_z
  · rintro ⟨hi, hj⟩
    obtain ⟨y, rfl, hhi⟩ := (mem_secOpen_iff k hf hg i _ x).mp hi
    have hmemj : (weierstrassGlue k 3 hf hg).ι (i, 1) y ∈ weierstrassU9 k hf hg (j, 1) :=
      secOpen_le_u9 k hf hg j _ hj
    have heij : eij ∉ y.asIdeal := (mem_weierstrassU9_iff k hf hg (j, 1) (i, 1) y).mp hmemj
    exact (mem_secOpen_iff k hf hg i _ _).mpr ⟨y, rfl,
      fun h => (y.isPrime.mem_or_mem h).elim heij hhi⟩

/-- `secOpen i (secH i * mk (bundleElem (i,1) (j, α)))` equals `D(h_i) ⊓ U_{(j, α)}`. -/
theorem secH_inf_u9_eq_secOpen (i j α : Fin 3) :
    secOpen k hf hg i
      (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (j, α)) *
        secH k f g i) =
      weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassU9 k hf hg (j, α) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, rfl, hmul⟩ := (mem_secOpen_iff k hf hg i _ x).mp hx
    have he : Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (j, α)) ∉
        y.asIdeal := fun h => hmul (y.asIdeal.mul_mem_right _ h)
    have hh : secH k f g i ∉ y.asIdeal := fun h => hmul (y.asIdeal.mul_mem_left _ h)
    exact ⟨(mem_secOpen_iff k hf hg i _ _).mpr ⟨y, rfl, hh⟩,
      (mem_weierstrassU9_iff k hf hg (j, α) (i, 1) y).mpr he⟩
  · rintro ⟨hi, hj⟩
    obtain ⟨y, rfl, hh⟩ := (mem_secOpen_iff k hf hg i _ x).mp hi
    have he := (mem_weierstrassU9_iff k hf hg (j, α) (i, 1) y).mp hj
    exact (mem_secOpen_iff k hf hg i _ _).mpr ⟨y, rfl,
      fun h => (y.isPrime.mem_or_mem h).elim he hh⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- `D(h_i) ⊓ D(v_j)` equals `D(mk (bundleElem (i,1) (j,1)) * secH i * secV i)` inside chart `(i, 1)`. -/
theorem secH_inf_secV_eq_secOpen (i j : Fin 3) :
    secOpen k hf hg i
      (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (j, 1)) *
        secH k f g i * secV k f g i) =
      weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, 3) := by
  let eij : secChartRing k f g i :=
    Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (j, 1))
  let eji : secChartRing k f g j :=
    Ideal.Quotient.mk (weierstrassIdeal k f g (j, 1)) (bundleElem k (j, 1) (i, 1))
  let φ := (weierstrassGlueSpec k 3 hf hg).φ (i, 1) (j, 1)
  have hcompat := weierstrassGlue_sec_compat k hf hg i j
  have hvi_iff : ∀ (y : PrimeSpectrum (secChartRing k f g i))
      (heij : eij ∉ y.asIdeal),
      (weierstrassGlue k 3 hf hg).ι (i, 1) y ∈ weierstrassDivCover k hf hg (j, 3) ↔
        secV k f g i ∉ y.asIdeal := by
    intro y heij
    have hmem_loc : y ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (secChartRing k f g i) (Localization.Away eij))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away eij) eij]
      exact (PrimeSpectrum.mem_basicOpen _ _).mpr heij
    obtain ⟨z, hz⟩ := hmem_loc
    let algJ : secChartRing k f g j →+* Localization.Away eji :=
      algebraMap (secChartRing k f g j) (Localization.Away eji)
    let y' : PrimeSpectrum (secChartRing k f g j) :=
      PrimeSpectrum.comap (φ.comp algJ) z
    have hpt : (weierstrassGlue k 3 hf hg).ι (j, 1) y' = (weierstrassGlue k 3 hf hg).ι (i, 1) y := by
      have h := congrArg (fun m => m z) hcompat
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
      exact (congrArg ((weierstrassGlue k 3 hf hg).ι (j, 1))
        (PrimeSpectrum.comap_comp_apply algJ φ z)).trans
        (h.symm.trans (congrArg ((weierstrassGlue k 3 hf hg).ι (i, 1)) hz))
    have hbij : Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
        (baseIncl k (baseElem k i j)) ∉ y.asIdeal := by
      simpa only [eij, bundleElem, fiberElem_self, mul_one] using heij
    have hv_eq : secV k f g j ∈ y'.asIdeal ↔ secV k f g i ∈ y.asIdeal := by
      change φ (algJ (secV k f g j)) ∈ z.asIdeal ↔ secV k f g i ∈ y.asIdeal
      rw [show φ (algJ (secV k f g j)) = algebraMap (secChartRing k f g i) (Localization.Away eij)
          (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k (baseElem k i j)) ^ 9 *
            secV k f g i) from secV_transition k 3 hf hg i j]
      have : Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
            (baseIncl k (baseElem k i j)) ^ 9 * secV k f g i ∈ y.asIdeal ↔
          secV k f g i ∈ y.asIdeal := by
        constructor
        · intro hm
          exact (y.isPrime.mem_or_mem hm).resolve_left
            (fun hp => hbij (y.isPrime.mem_of_pow_mem 9 hp))
        · intro hm; exact y.asIdeal.mul_mem_left _ hm
      have hcomap_mem :
          algebraMap (secChartRing k f g i) (Localization.Away eij)
              (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k (baseElem k i j)) ^ 9 *
                secV k f g i) ∈ z.asIdeal ↔
            Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k (baseElem k i j)) ^ 9 *
                secV k f g i ∈ y.asIdeal := by
        change Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k (baseElem k i j)) ^ 9 *
            secV k f g i ∈
            (PrimeSpectrum.comap (algebraMap (secChartRing k f g i) (Localization.Away eij)) z).asIdeal ↔ _
        rw [hz]
      exact hcomap_mem.trans this
    constructor
    · intro hmem
      obtain ⟨y'', hy'', hvy''⟩ := (mem_secOpen_iff k hf hg j _ _).mp hmem
      have hy_eq : y'' = y' :=
        ((weierstrassGlue k 3 hf hg).ι (j, 1)).isOpenEmbedding.injective (hy''.trans hpt.symm)
      subst hy_eq
      exact fun hvi => hvy'' (hv_eq.mpr hvi)
    · intro hvi
      exact (mem_secOpen_iff k hf hg j _ _).mpr ⟨y', hpt, fun hvj => hvi (hv_eq.mp hvj)⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y, rfl, hmul⟩ := (mem_secOpen_iff k hf hg i _ x).mp hx
    have heij : eij ∉ y.asIdeal := fun h =>
      hmul (y.asIdeal.mul_mem_right _ (y.asIdeal.mul_mem_right _ h))
    have hhi : secH k f g i ∉ y.asIdeal := fun h =>
      hmul (y.asIdeal.mul_mem_right _ (y.asIdeal.mul_mem_left _ h))
    have hvi : secV k f g i ∉ y.asIdeal := fun h =>
      hmul (y.asIdeal.mul_mem_left _ h)
    exact ⟨(mem_secOpen_iff k hf hg i _ _).mpr ⟨y, rfl, hhi⟩, (hvi_iff y heij).mpr hvi⟩
  · rintro ⟨hi, hj⟩
    obtain ⟨y, rfl, hhi⟩ := (mem_secOpen_iff k hf hg i _ x).mp hi
    have hmemj : (weierstrassGlue k 3 hf hg).ι (i, 1) y ∈ weierstrassU9 k hf hg (j, 1) :=
      secOpen_le_u9 k hf hg j _ hj
    have heij : eij ∉ y.asIdeal := (mem_weierstrassU9_iff k hf hg (j, 1) (i, 1) y).mp hmemj
    have hvi : secV k f g i ∉ y.asIdeal := (hvi_iff y heij).mp hj
    exact (mem_secOpen_iff k hf hg i _ _).mpr ⟨y, rfl, fun h => by
      rcases y.isPrime.mem_or_mem h with hh | hv
      · exact (y.isPrime.mem_or_mem hh).elim heij hhi
      · exact hvi hv⟩

/-- The regular function `u_i = x/y` as an actual section in `Γ(X, D(h_i))`. -/
def secUOnDiv (i : Fin 3) : Γ(weierstrassCY3 k hf hg, weierstrassDivCover k hf hg (i, 1)) :=
  (openImmersionSecIso (secLocMap k hf hg i (secH k f g i))).inv.hom
    (algebraMap (secChartRing k f g i) (Localization.Away (secH k f g i)) (secU k f g i))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Pulling `secUOnDiv i` back along any principal open map `secLocMap i r` with `secH i ∣ r`
yields `algebraMap _ _ (secU i)`. -/
theorem secLocMap_appLE_secUOnDiv (i : Fin 3) (r : secChartRing k f g i)
    (hdvd : secH k f g i ∣ r)
    (hle : (⊤ : (Spec (CommRingCat.of (Localization.Away r))).Opens) ≤
      secLocMap k hf hg i r ⁻¹ᵁ weierstrassDivCover k hf hg (i, 1)) :
    (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away r))).hom.hom
        (((secLocMap k hf hg i r).appLE (weierstrassDivCover k hf hg (i, 1)) ⊤ hle).hom
          (secUOnDiv k hf hg i)) =
      algebraMap (secChartRing k f g i) (Localization.Away r) (secU k f g i) := by
  let gmap : Localization.Away (secH k f g i) →+* Localization.Away r :=
    Localization.awayLift
      (algebraMap (secChartRing k f g i) (Localization.Away r)) (secH k f g i)
      (IsLocalization.Away.isUnit_of_dvd r hdvd)
  have hfac : Spec.map (CommRingCat.ofHom gmap) ≫ secLocMap k hf hg i (secH k f g i) =
      secLocMap k hf hg i r := by
    dsimp only [secLocMap]
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      awayLift_comp_algebraMap]
  have htop_h : (⊤ : (Spec (CommRingCat.of (Localization.Away (secH k f g i)))).Opens) ≤
      secLocMap k hf hg i (secH k f g i) ⁻¹ᵁ weierstrassDivCover k hf hg (i, 1) :=
    openImmersion_top_le (secLocMap k hf hg i (secH k f g i)) rfl
  have hcomp := Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom gmap))
    (secLocMap k hf hg i (secH k f g i)) (weierstrassDivCover k hf hg (i, 1)) ⊤ ⊤
    htop_h (fun _ _ => trivial)
  have htop : (Spec.map (CommRingCat.ofHom gmap)).appLE ⊤ ⊤ (fun _ _ => trivial) =
      (Spec.map (CommRingCat.ofHom gmap)).appTop :=
    appLE_top_top _
  rw [htop] at hcomp
  have happ : ((secLocMap k hf hg i r).appLE (weierstrassDivCover k hf hg (i, 1)) ⊤ hle) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away r))).hom =
      (openImmersionSecIso (secLocMap k hf hg i (secH k f g i))).hom ≫
        CommRingCat.ofHom gmap := by
    have h1 : (secLocMap k hf hg i r).appLE (weierstrassDivCover k hf hg (i, 1)) ⊤ hle =
        (secLocMap k hf hg i (secH k f g i)).appLE (weierstrassDivCover k hf hg (i, 1)) ⊤
          htop_h ≫ (Spec.map (CommRingCat.ofHom gmap)).appTop := by
      simpa only [hfac] using hcomp.symm
    rw [h1, Category.assoc, Scheme.ΓSpecIso_naturality, openImmersionSecIso_hom, Category.assoc]
    rfl
  have he := congrArg (fun φ : Γ(weierstrassCY3 k hf hg, weierstrassDivCover k hf hg (i, 1)) ⟶
      CommRingCat.of (Localization.Away r) => φ.hom (secUOnDiv k hf hg i)) happ
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at he
  rw [he]
  let f_h := secLocMap k hf hg i (secH k f g i)
  let R_h := CommRingCat.of (Localization.Away (secH k f g i))
  change gmap ((openImmersionSecIso f_h).hom.hom ((openImmersionSecIso f_h).inv.hom
    (algebraMap (secChartRing k f g i) (Localization.Away (secH k f g i)) (secU k f g i)))) = _
  rw [show (openImmersionSecIso f_h).hom.hom ((openImmersionSecIso f_h).inv.hom
        (algebraMap (secChartRing k f g i) (Localization.Away (secH k f g i)) (secU k f g i))) =
      algebraMap (secChartRing k f g i) (Localization.Away (secH k f g i)) (secU k f g i) from
    congrArg (fun φ : R_h ⟶ R_h =>
      φ.hom (algebraMap (secChartRing k f g i) (Localization.Away (secH k f g i)) (secU k f g i)))
      (openImmersionSecIso f_h).inv_hom_id]
  exact awayLift_apply (secH k f g i) _ _ (secU k f g i)

/-- **Key unit property**: `u_i` is a genuine unit on every overlap `D(h_i) ⊓ W c₂` with
`c₂.2 ≠ 1` (because `u_i` is inverted on `U_{(j,0)}`, and `u_i³ = v_i h_i` is inverted on
`U_{(j,2)}` and `D(v_j)`). -/
theorem secUOnDiv_isUnit_of_ne_one (i : Fin 3) (c₂ : Fin 3 × Fin 4) (hc : c₂.2 ≠ 1) :
    IsUnit (sectionRestrict (weierstrassCY3 k hf hg)
      (inf_le_left : weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg c₂ ≤
        weierstrassDivCover k hf hg (i, 1))
      (secUOnDiv k hf hg i)) := by
  rcases c₂ with ⟨j, α⟩
  dsimp only at hc
  have hsec_eq : ∀ (r : secChartRing k f g i) (hdvd : secH k f g i ∣ r)
      (hV : secOpen k hf hg i r =
        weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, α))
      (hu : IsUnit (algebraMap (secChartRing k f g i) (Localization.Away r) (secU k f g i))),
      IsUnit (sectionRestrict (weierstrassCY3 k hf hg)
        (inf_le_left : weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, α) ≤
          weierstrassDivCover k hf hg (i, 1))
        (secUOnDiv k hf hg i)) := by
    intro r hdvd hV hu
    have htopV := openImmersion_top_le (secLocMap k hf hg i r) hV
    have htop1 : (⊤ : (Spec (CommRingCat.of (Localization.Away r))).Opens) ≤
        secLocMap k hf hg i r ⁻¹ᵁ weierstrassDivCover k hf hg (i, 1) :=
      htopV.trans (fun _ hx => hx.1)
    apply isUnit_of_openImmersion_appLE (secLocMap k hf hg i r) hV
    have hleL : weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, α) ≤
        weierstrassDivCover k hf hg (i, 1) := inf_le_left
    have hcomp : ((secLocMap k hf hg i r).appLE
        (weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, α)) ⊤ htopV).hom
          (sectionRestrict (weierstrassCY3 k hf hg) hleL (secUOnDiv k hf hg i)) =
        ((secLocMap k hf hg i r).appLE (weierstrassDivCover k hf hg (i, 1)) ⊤ htop1).hom
          (secUOnDiv k hf hg i) := by
      have h := (secLocMap k hf hg i r).map_appLE htopV (homOfLE hleL).op
      exact congrArg (fun φ => φ.hom (secUOnDiv k hf hg i)) h
    rw [hcomp, secLocMap_appLE_secUOnDiv k hf hg i r hdvd htop1]
    exact hu
  fin_cases α
  · let r : secChartRing k f g i :=
      Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (j, 0)) *
        secH k f g i
    refine hsec_eq r (dvd_mul_left _ _) (secH_inf_u9_eq_secOpen k hf hg i j 0) ?_
    apply IsLocalization.Away.isUnit_of_dvd r
    refine ⟨Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k (baseElem k i j)) *
      secH k f g i, ?_⟩
    simp only [r, bundleElem, fiberElem_1_0', map_mul, secU]
    ring
  · exact (hc rfl).elim
  · let r : secChartRing k f g i :=
      Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (j, 2)) *
        secH k f g i
    refine hsec_eq r (dvd_mul_left _ _) (secH_inf_u9_eq_secOpen k hf hg i j 2) ?_
    have hh : IsUnit (algebraMap (secChartRing k f g i) (Localization.Away r) (secH k f g i)) :=
      IsLocalization.Away.isUnit_of_dvd r (dvd_mul_left _ _)
    have hv : IsUnit (algebraMap (secChartRing k f g i) (Localization.Away r) (secV k f g i)) := by
      apply IsLocalization.Away.isUnit_of_dvd r
      refine ⟨Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k (baseElem k i j)) *
        secH k f g i, ?_⟩
      simp only [r, bundleElem, fiberElem_1_2', map_mul, secV]
      ring
    have hpow : IsUnit (algebraMap (secChartRing k f g i) (Localization.Away r)
        (secU k f g i) ^ 3) := by
      rw [← map_pow, ← secV_mul_secH, map_mul]
      exact hv.mul hh
    exact (isUnit_pow_iff (by decide : 3 ≠ 0)).mp hpow
  · let r : secChartRing k f g i :=
      Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (j, 1)) *
        secH k f g i * secV k f g i
    refine hsec_eq r (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      (secH_inf_secV_eq_secOpen k hf hg i j) ?_
    have hh : IsUnit (algebraMap (secChartRing k f g i) (Localization.Away r) (secH k f g i)) :=
      IsLocalization.Away.isUnit_of_dvd r (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    have hv : IsUnit (algebraMap (secChartRing k f g i) (Localization.Away r) (secV k f g i)) :=
      IsLocalization.Away.isUnit_of_dvd r (dvd_mul_left _ _)
    have hpow : IsUnit (algebraMap (secChartRing k f g i) (Localization.Away r)
        (secU k f g i) ^ 3) := by
      rw [← map_pow, ← secV_mul_secH, map_mul]
      exact hv.mul hh
    exact (isUnit_pow_iff (by decide : 3 ≠ 0)).mp hpow

/-- The unit `u_i` on `D(h_i) ⊓ W c₂` (`c₂.2 ≠ 1`). -/
def secUOverlapUnit (i : Fin 3) (c₂ : Fin 3 × Fin 4) (hc : c₂.2 ≠ 1) :
    (Γ(weierstrassCY3 k hf hg,
      weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg c₂))ˣ :=
  (secUOnDiv_isUnit_of_ne_one k hf hg i c₂ hc).unit

@[simp]
theorem secUOverlapUnit_val (i : Fin 3) (c₂ : Fin 3 × Fin 4) (hc : c₂.2 ≠ 1) :
    (secUOverlapUnit k hf hg i c₂ hc :
      Γ(weierstrassCY3 k hf hg,
        weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg c₂)) =
      sectionRestrict (weierstrassCY3 k hf hg) inf_le_left (secUOnDiv k hf hg i) := rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Evaluating the base cocycle `(weierstrassBaseDivCocycle).transition (i,1) (j,1)` on the
principal open `D(bundleElem (i,1) (j,1) * secH i)` gives `(baseElem i j)⁻¹`. -/
theorem secLocMap_appLE_baseCocycle (i j : Fin 3) :
    let r : secChartRing k f g i :=
      Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (j, 1)) *
        secH k f g i
    let hV := secOverlap_eq_secOpen k hf hg i j
    (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away r))).hom.hom
        (((secLocMap k hf hg i r).appLE
          (weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, 1)) ⊤
          (openImmersion_top_le (secLocMap k hf hg i r) hV)).hom
          ((weierstrassBaseDivCocycle k hf hg).transition (i, 1) (j, 1) :
            Γ(weierstrassCY3 k hf hg, _))) *
      algebraMap (secChartRing k f g i) (Localization.Away r)
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k (baseElem k i j))) = 1 := by
  intro r hV
  have htopV := openImmersion_top_le (secLocMap k hf hg i r) hV
  have hb_unit : IsUnit (((algebraMap (secChartRing k f g i) (Localization.Away r)).comp
        ((Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))).comp (baseIncl k)))
      (baseElem k i j)) := by
    simp only [RingHom.comp_apply]
    apply IsLocalization.Away.isUnit_of_dvd r
    refine ⟨secH k f g i, ?_⟩
    simp only [r, bundleElem, fiberElem_self, mul_one]
  let bToR : Localization.Away (baseElem k i j) →+* Localization.Away r :=
    Localization.awayLift
      ((algebraMap (secChartRing k f g i) (Localization.Away r)).comp
        ((Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))).comp (baseIncl k)))
      (baseElem k i j) hb_unit
  have hpi_fac : secLocMap k hf hg i r ≫ weierstrassPiP2 k 3 hf hg =
      Spec.map (CommRingCat.ofHom (bToR.comp (p2OverlapToPoly k i j))) ≫
        Proj.awayι (homogeneousSubmodule (Fin 3) k) (X i * X j)
          ((isHomogeneous_X k i).mul (isHomogeneous_X k j)) (by decide) := by
    have h1 : secLocMap k hf hg i r ≫ weierstrassPi k 3 hf hg =
        Spec.map (CommRingCat.ofHom bToR) ≫
          Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.Away (baseElem k i j)))) ≫ (p2Glue k).ι i := by
      dsimp only [secLocMap]
      rw [Category.assoc, weierstrassGlue_ι_pi, ← Category.assoc, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rw [← awayLift_comp_algebraMap (baseElem k i j) _ hb_unit]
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
      change (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j))
          (dehomP2 k i p) *
            algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j))
              (baseElem k i j) ^ n) * baseUnit k i j ^ n =
        algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j))
          (p2CoordEquiv k i (HomogeneousLocalization.Away.mk _ _ n p hp))
      rw [p2CoordEquiv_mk, mul_assoc, ← mul_pow, mul_comm _ (baseUnit k i j),
        baseUnit_mul_baseElem, one_pow, mul_one]
    have h2 : Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k)
          (Localization.Away (baseElem k i j)))) ≫ (p2Glue k).ι i ≫ p2GlueToProjectiveSpace k =
        Spec.map (CommRingCat.ofHom (p2OverlapToPoly k i j)) ≫
          Proj.awayι (homogeneousSubmodule (Fin 3) k) (X i * X j)
            ((isHomogeneous_X k i).mul (isHomogeneous_X k j)) (by decide) := by
      rw [p2Glue_ι_toProjectiveSpace, p2ChartToProjectiveSpace, ← Category.assoc,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hL, CommRingCat.ofHom_comp, Spec.map_comp,
        Category.assoc, ProjectiveSpace.coordinateLeftToOverlap, Proj.SpecMap_awayMap_awayι]
    dsimp only [weierstrassPiP2]
    rw [← Category.assoc, h1, Category.assoc, Category.assoc, h2, ← Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let W_ij : (ProjectiveSpace k (Fin 3)).Opens :=
    Proj.basicOpen (homogeneousSubmodule (Fin 3) k) (X i * X j)
  have hle_ij : weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, 1) ≤
      weierstrassPiP2 k 3 hf hg ⁻¹ᵁ W_ij := by
    change _ ≤ weierstrassPiP2 k 3 hf hg ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule (Fin 3) k) (X i * X j)
    rw [Proj.basicOpen_mul]
    exact le_inf (inf_le_left.trans (weierstrassDivCover_le_pi_coordinateOpen k hf hg (i, 1)))
      (inf_le_right.trans (weierstrassDivCover_le_pi_coordinateOpen k hf hg (j, 1)))
  have htop_ij : (⊤ : (Spec (CommRingCat.of (Localization.Away r))).Opens) ≤
      (secLocMap k hf hg i r ≫ weierstrassPiP2 k 3 hf hg) ⁻¹ᵁ W_ij :=
    htopV.trans (fun _ hx => hle_ij hx)
  have hsec_eq : ((secLocMap k hf hg i r).appLE
      (weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, 1)) ⊤ htopV).hom
        ((weierstrassBaseDivCocycle k hf hg).transition (i, 1) (j, 1) :
          Γ(weierstrassCY3 k hf hg, _)) =
      ((secLocMap k hf hg i r ≫ weierstrassPiP2 k 3 hf hg).appLE W_ij ⊤ htop_ij).hom
        (ProjectiveSpace.coordinateTransitionSectionUnit k (Fin 3) i j).val := by
    have hcomp := Scheme.Hom.appLE_comp_appLE (secLocMap k hf hg i r)
      (weierstrassPiP2 k 3 hf hg) W_ij
      (weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, 1)) ⊤ hle_ij htopV
    dsimp only [weierstrassBaseDivCocycle, UnitCocycle.pullbackCocycle,
      ProjectiveSpace.coordinateUnitCocycle, ProjectiveSpace.coordinateTransitionOn]
    change ((secLocMap k hf hg i r).appLE _ ⊤ _).hom
        (sectionRestrict (weierstrassCY3 k hf hg) _
          (((weierstrassPiP2 k 3 hf hg).appLE _ _ _).hom
            (sectionRestrict (ProjectiveSpace k (Fin 3)) _
              (ProjectiveSpace.coordinateTransitionSectionUnit k (Fin 3) i j).val))) = _
    rw [UnitCocycle.sectionRestrict_appLE (weierstrassPiP2 k 3 hf hg) _ _ _ hle_ij,
      sectionRestrict_comp, sectionRestrict_refl]
    have e := congrArg (fun φ => φ.hom
      (ProjectiveSpace.coordinateTransitionSectionUnit k (Fin 3) i j).val) hcomp
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using e
    exact (Proj.basicOpen_mul (homogeneousSubmodule (Fin 3) k) (X i) (X j)).le
  rw [hsec_eq]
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
    have hι : W_ij.ι.appLE W_ij ⊤ (fun p _ => p.2) = W_ij.topIso.inv := by
      change (Proj.basicOpen (homogeneousSubmodule (Fin 3) k) (X i * X j)).ι.appLE
        (Proj.basicOpen (homogeneousSubmodule (Fin 3) k) (X i * X j)) ⊤ (fun p _ => p.2) = _
      rw [Scheme.Opens.ι_appLE]; rfl
    have happ : iso.inv.appLE ⊤ ⊤ (fun _ _ => trivial) = iso.inv.appTop :=
      appLE_top_top iso.inv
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
  have heval : (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away r))).hom.hom
      (((secLocMap k hf hg i r ≫ weierstrassPiP2 k 3 hf hg).appLE W_ij ⊤ htop_ij).hom
        (ProjectiveSpace.coordinateTransitionSectionUnit k (Fin 3) i j).val) =
      bToR (baseUnit k i j) := by
    have hfactor : (secLocMap k hf hg i r ≫ weierstrassPiP2 k 3 hf hg).appLE W_ij ⊤ htop_ij ≫
        (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away r))).hom =
        (Proj.awayι (homogeneousSubmodule (Fin 3) k) (X i * X j)
          ((isHomogeneous_X k i).mul (isHomogeneous_X k j)) (by decide)).appLE W_ij ⊤ haway_top ≫
          (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (bToR.comp (p2OverlapToPoly k i j)) := by
      have hc := Scheme.Hom.appLE_comp_appLE
        (Spec.map (CommRingCat.ofHom (bToR.comp (p2OverlapToPoly k i j))))
        (Proj.awayι (homogeneousSubmodule (Fin 3) k) (X i * X j)
          ((isHomogeneous_X k i).mul (isHomogeneous_X k j)) (by decide)) W_ij ⊤ ⊤
        haway_top (fun _ _ => trivial)
      rw [appLE_top_top] at hc
      have hrew : (secLocMap k hf hg i r ≫ weierstrassPiP2 k 3 hf hg).appLE W_ij ⊤ htop_ij =
          (Proj.awayι _ (X i * X j) _ _).appLE W_ij ⊤ haway_top ≫
            (Spec.map (CommRingCat.ofHom (bToR.comp (p2OverlapToPoly k i j)))).appTop := by
        simpa only [hpi_fac] using hc.symm
      rw [hrew, Category.assoc, Scheme.ΓSpecIso_naturality]
    have hstep := congrArg (fun φ => φ.hom
      (ProjectiveSpace.coordinateTransitionSectionUnit k (Fin 3) i j).val) hfactor
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hstep
    rw [hstep]
    change (bToR.comp (p2OverlapToPoly k i j))
      ((Scheme.ΓSpecIso _).hom.hom
        ((Proj.awayToSection (homogeneousSubmodule (Fin 3) k) (X i * X j) ≫
          (Proj.awayι _ (X i * X j) _ _).appLE W_ij ⊤ haway_top).hom
          (ProjectiveSpace.coordinateOverlapRatio k (Fin 3) i j i))) = bToR (baseUnit k i j)
    rw [haway_app]
    let R_ij := CommRingCat.of (ProjectiveSpace.coordinateOverlapRing k (Fin 3) i j)
    have hcancel : (Scheme.ΓSpecIso R_ij).hom.hom ((Scheme.ΓSpecIso R_ij).inv.hom
        (ProjectiveSpace.coordinateOverlapRatio k (Fin 3) i j i)) =
        ProjectiveSpace.coordinateOverlapRatio k (Fin 3) i j i :=
      congrArg (fun φ : R_ij ⟶ R_ij => φ.hom (ProjectiveSpace.coordinateOverlapRatio k (Fin 3) i j i))
        (Scheme.ΓSpecIso R_ij).inv_hom_id
    rw [hcancel]
    change bToR (p2OverlapToPoly k i j
        (HomogeneousLocalization.Away.mk (homogeneousSubmodule (Fin 3) k)
          ((isHomogeneous_X k i).mul (isHomogeneous_X k j)) 1 (X i ^ 2)
          (by simpa using (isHomogeneous_X k i).pow 2))) = bToR (baseUnit k i j)
    rw [p2OverlapToPoly_mk, map_pow, dehomP2_X_self, one_pow, map_one, one_mul, pow_one]
  rw [heval]
  have hbe : algebraMap (secChartRing k f g i) (Localization.Away r)
      (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k (baseElem k i j))) =
      bToR (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j))
        (baseElem k i j)) :=
    (awayLift_apply (baseElem k i j) _ hb_unit (baseElem k i j)).symm
  rw [hbe, ← map_mul, baseUnit_mul_baseElem, map_one]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private lemma secLocMap_glue_step (i j : Fin 3)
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
    ← weierstrassGlue_sec_compat k hf hg i j, ← Category.assoc, h1]

private theorem secLocMap_exists_psi (i j : Fin 3) :
    let eij : secChartRing k f g i :=
      Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (j, 1))
    let r : secChartRing k f g i := eij * secH k f g i
    ∃ ψ : Localization.Away (secH k f g j) →+* Localization.Away r,
      Spec.map (CommRingCat.ofHom ψ) ≫ secLocMap k hf hg j (secH k f g j) =
        secLocMap k hf hg i r ∧
      ψ (algebraMap (secChartRing k f g j) (Localization.Away (secH k f g j)) (secU k f g j)) =
        algebraMap (secChartRing k f g i) (Localization.Away r)
          (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k (baseElem k i j)) ^ 3 *
            secU k f g i) := by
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
    rw [hhj_eq, awayLift_apply eij _ heij_unit (secH k f g i)]
    exact IsLocalization.Away.isUnit_of_dvd r (dvd_mul_left _ _)
  let ψ : Localization.Away (secH k f g j) →+* Localization.Away r :=
    Localization.awayLift (φToR.comp (φ.comp algJ)) (secH k f g j) hhj_unit
  refine ⟨ψ, ?_, ?_⟩
  · have h1 : Spec.map (CommRingCat.ofHom φToR) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (secChartRing k f g i) (Localization.Away eij))) =
        Spec.map (CommRingCat.ofHom (algebraMap (secChartRing k f g i) (Localization.Away r))) :=
      (specMap_comp_two (algebraMap (secChartRing k f g i) (Localization.Away eij)) φToR).trans
        (congrArg (fun m => Spec.map (CommRingCat.ofHom m))
          (awayLift_comp_algebraMap eij
            (algebraMap (secChartRing k f g i) (Localization.Away r)) heij_unit))
    have h2 : Spec.map (CommRingCat.ofHom ψ) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (secChartRing k f g j)
          (Localization.Away (secH k f g j)))) =
        Spec.map (CommRingCat.ofHom φToR) ≫ Spec.map (CommRingCat.ofHom φ) ≫
          Spec.map (CommRingCat.ofHom algJ) :=
      (specMap_comp_two (algebraMap (secChartRing k f g j) (Localization.Away (secH k f g j))) ψ).trans
        ((congrArg (fun m => Spec.map (CommRingCat.ofHom m))
            (awayLift_comp_algebraMap (secH k f g j) (φToR.comp (φ.comp algJ)) hhj_unit)).trans
          (specMap_comp_three algJ φ φToR).symm)
    exact secLocMap_glue_step k hf hg i j r ψ φToR h1 h2
  · rw [awayLift_apply (secH k f g j) _ hhj_unit (secU k f g j)]
    simp only [RingHom.comp_apply]
    rw [secU_transition k 3 hf hg i j]
    exact awayLift_apply eij _ heij_unit _

/-- **Exact section transition identity on `D(h_i) ⊓ D(h_j)`**:
`u_i = π^*(x_i / x_j)^3 * u_j`, matching `σ^* 𝒪_X(σ) ≅ 𝒪_{ℙ²}(-3)`. -/
theorem secUOnDiv_transition (i j : Fin 3) :
    sectionRestrict (weierstrassCY3 k hf hg)
      (inf_le_left : weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, 1) ≤
        weierstrassDivCover k hf hg (i, 1))
      (secUOnDiv k hf hg i) =
    ((weierstrassBaseDivCocycle k hf hg).transition (i, 1) (j, 1) :
        Γ(weierstrassCY3 k hf hg, _)) ^ 3 *
      sectionRestrict (weierstrassCY3 k hf hg)
        (inf_le_right : weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, 1) ≤
          weierstrassDivCover k hf hg (j, 1))
        (secUOnDiv k hf hg j) := by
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
  have hleL : weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, 1) ≤
      weierstrassDivCover k hf hg (i, 1) := inf_le_left
  have hleR : weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, 1) ≤
      weierstrassDivCover k hf hg (j, 1) := inf_le_right
  apply section_ext_of_openImmersion (secLocMap k hf hg i r) hV
  let R_r := CommRingCat.of (Localization.Away r)
  have hinj : Function.Injective (Scheme.ΓSpecIso R_r).hom.hom :=
    (Scheme.ΓSpecIso R_r).commRingCatIsoToRingEquiv.injective
  apply hinj
  have hL : (Scheme.ΓSpecIso R_r).hom.hom
      (((secLocMap k hf hg i r).appLE
        (weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, 1)) ⊤ htopV).hom
        (sectionRestrict (weierstrassCY3 k hf hg) hleL (secUOnDiv k hf hg i))) =
      algebraMap (secChartRing k f g i) (Localization.Away r) (secU k f g i) := by
    have h := congrArg (fun φ => φ.hom (secUOnDiv k hf hg i))
      ((secLocMap k hf hg i r).map_appLE htopV (homOfLE hleL).op)
    exact (congrArg (Scheme.ΓSpecIso R_r).hom.hom h).trans
      (secLocMap_appLE_secUOnDiv k hf hg i r (dvd_mul_left _ _) htop1)
  obtain ⟨ψ, hfac_j, hψ_u⟩ := secLocMap_exists_psi k hf hg i j
  have hRj : (Scheme.ΓSpecIso R_r).hom.hom
      (((secLocMap k hf hg i r).appLE
        (weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, 1)) ⊤ htopV).hom
        (sectionRestrict (weierstrassCY3 k hf hg) hleR (secUOnDiv k hf hg j))) =
      algebraMap (secChartRing k f g i) (Localization.Away r)
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k (baseElem k i j)) ^ 3 *
          secU k f g i) := by
    have hr1 : ((secLocMap k hf hg i r).appLE _ ⊤ htopV).hom
        (sectionRestrict (weierstrassCY3 k hf hg) hleR (secUOnDiv k hf hg j)) =
        ((secLocMap k hf hg i r).appLE _ ⊤ htop2).hom (secUOnDiv k hf hg j) :=
      congrArg (fun φ => φ.hom (secUOnDiv k hf hg j))
        ((secLocMap k hf hg i r).map_appLE htopV (homOfLE hleR).op)
    let f_j := secLocMap k hf hg j (secH k f g j)
    let R_j := CommRingCat.of (Localization.Away (secH k f g j))
    have htop_j : (⊤ : (Spec R_j).Opens) ≤ f_j ⁻¹ᵁ weierstrassDivCover k hf hg (j, 1) :=
      openImmersion_top_le f_j rfl
    have hc := Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom ψ)) f_j
      (weierstrassDivCover k hf hg (j, 1)) ⊤ ⊤ htop_j (fun _ _ => trivial)
    rw [appLE_top_top] at hc
    have happ_eq : (secLocMap k hf hg i r).appLE (weierstrassDivCover k hf hg (j, 1)) ⊤ htop2 =
        f_j.appLE (weierstrassDivCover k hf hg (j, 1)) ⊤ htop_j ≫
          (Spec.map (CommRingCat.ofHom ψ)).appTop := by
      have : ∀ (m : Spec R_r ⟶ weierstrassCY3 k hf hg) (hm : m = Spec.map (CommRingCat.ofHom ψ) ≫ f_j)
          (ht : ⊤ ≤ m ⁻¹ᵁ weierstrassDivCover k hf hg (j, 1)),
          m.appLE (weierstrassDivCover k hf hg (j, 1)) ⊤ ht =
            f_j.appLE (weierstrassDivCover k hf hg (j, 1)) ⊤ htop_j ≫
              (Spec.map (CommRingCat.ofHom ψ)).appTop := by
        rintro m rfl ht; exact hc.symm
      exact this _ hfac_j.symm htop2
    have hfact : (secLocMap k hf hg i r).appLE (weierstrassDivCover k hf hg (j, 1)) ⊤ htop2 ≫
        (Scheme.ΓSpecIso R_r).hom =
        (openImmersionSecIso f_j).hom ≫ CommRingCat.ofHom ψ := by
      rw [happ_eq, Category.assoc, Scheme.ΓSpecIso_naturality, openImmersionSecIso_hom,
        Category.assoc]
      rfl
    have hstep := congrArg (fun m => m.hom (secUOnDiv k hf hg j)) hfact
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hstep
    rw [hr1, hstep]
    change ψ ((openImmersionSecIso f_j).hom.hom ((openImmersionSecIso f_j).inv.hom
      (algebraMap (secChartRing k f g j) (Localization.Away (secH k f g j)) (secU k f g j)))) = _
    rw [show (openImmersionSecIso f_j).hom.hom ((openImmersionSecIso f_j).inv.hom
          (algebraMap (secChartRing k f g j) (Localization.Away (secH k f g j)) (secU k f g j))) =
        algebraMap (secChartRing k f g j) (Localization.Away (secH k f g j)) (secU k f g j) from
      congrArg (fun m : R_j ⟶ R_j =>
        m.hom (algebraMap (secChartRing k f g j) (Localization.Away (secH k f g j)) (secU k f g j)))
        (openImmersionSecIso f_j).inv_hom_id]
    exact hψ_u
  have hbase : (Scheme.ΓSpecIso R_r).hom.hom
        (((secLocMap k hf hg i r).appLE
          (weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, 1)) ⊤ htopV).hom
          ((weierstrassBaseDivCocycle k hf hg).transition (i, 1) (j, 1) :
            Γ(weierstrassCY3 k hf hg, _))) *
      algebraMap (secChartRing k f g i) (Localization.Away r)
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k (baseElem k i j))) = 1 :=
    secLocMap_appLE_baseCocycle k hf hg i j
  change (Scheme.ΓSpecIso R_r).hom.hom _ = (Scheme.ΓSpecIso R_r).hom.hom _
  simp only [map_mul, map_pow]
  rw [hL, hRj]
  simp only [map_mul, map_pow]
  set b := (Scheme.ΓSpecIso R_r).hom.hom
    (((secLocMap k hf hg i r).appLE
      (weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, 1)) ⊤ htopV).hom
      ((weierstrassBaseDivCocycle k hf hg).transition (i, 1) (j, 1) :
        Γ(weierstrassCY3 k hf hg, _)))
  set e := algebraMap (secChartRing k f g i) (Localization.Away r)
    (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k (baseElem k i j)))
  set u := algebraMap (secChartRing k f g i) (Localization.Away r) (secU k f g i)
  calc u = 1 * u := (one_mul u).symm
    _ = (b * e) ^ 3 * u := by rw [hbase, one_pow]
    _ = b ^ 3 * (e ^ 3 * u) := by ring

/-! ## 4. Genuine `UnitCocycle` and line bundles `𝒪_X(dσ + nH)` on `weierstrassCY3` -/

/-- Exact transition unit of the Cartier divisor `σ` on every pairwise overlap `W c₁ ⊓ W c₂`. -/
def weierstrassSigmaTransition (c₁ c₂ : Fin 3 × Fin 4) :
    (Γ(weierstrassCY3 k hf hg,
      weierstrassDivCover k hf hg c₁ ⊓ weierstrassDivCover k hf hg c₂))ˣ :=
  if h1 : c₁.2 = 1 then
    if h2 : c₂.2 = 1 then
      (weierstrassBaseDivCocycle k hf hg).transition c₁ c₂ ^ 3
    else
      Units.map (sectionRestrict (weierstrassCY3 k hf hg)
        (by rcases c₁ with ⟨i, α⟩; dsimp only at h1; subst h1; exact le_rfl)).toMonoidHom
        (secUOverlapUnit k hf hg c₁.1 c₂ h2)
  else
    if h2 : c₂.2 = 1 then
      (Units.map (sectionRestrict (weierstrassCY3 k hf hg)
        (by
          rcases c₂ with ⟨j, β⟩; dsimp only at h2; subst h2
          exact le_inf inf_le_right inf_le_left)).toMonoidHom
        (secUOverlapUnit k hf hg c₂.1 c₁ h1))⁻¹
    else 1

/-- The **genuine Čech 1-cocycle of the Cartier divisor `σ`** on `weierstrassCY3 k hf hg`. -/
def weierstrassSigmaCocycle : UnitCocycle (weierstrassDivCover k hf hg) where
  transition := weierstrassSigmaTransition k hf hg
  cocycle c₁ c₂ c₃ V h1 h2 h3 := by
    apply Units.ext
    have h12 : ∀ (i j : Fin 3) (ha : V ≤ weierstrassDivCover k hf hg (i, 1))
        (hb : V ≤ weierstrassDivCover k hf hg (j, 1)),
        sectionRestrict (weierstrassCY3 k hf hg) ha (secUOnDiv k hf hg i) =
          ((weierstrassBaseDivCocycle k hf hg).transitionOn (i, 1) (j, 1) ha hb :
            Γ(weierstrassCY3 k hf hg, V)) ^ 3 *
          sectionRestrict (weierstrassCY3 k hf hg) hb (secUOnDiv k hf hg j) := by
      intro i j ha hb
      have h := congrArg (sectionRestrict (weierstrassCY3 k hf hg) (le_inf ha hb))
        (secUOnDiv_transition k hf hg i j)
      simp only [map_mul, map_pow, sectionRestrict_comp] at h
      exact h
    have hunit_val : ∀ (i : Fin 3) (c : Fin 3 × Fin 4) (hc : c.2 ≠ 1)
        (ha : V ≤ weierstrassDivCover k hf hg (i, 1))
        (hb : V ≤ weierstrassDivCover k hf hg c),
        ((Units.map (sectionRestrict (weierstrassCY3 k hf hg) (le_inf ha hb)).toMonoidHom
          (secUOverlapUnit k hf hg i c hc) : (Γ(weierstrassCY3 k hf hg, V))ˣ) :
          Γ(weierstrassCY3 k hf hg, V)) =
        sectionRestrict (weierstrassCY3 k hf hg) ha (secUOnDiv k hf hg i) := by
      intro i c hc ha hb
      change sectionRestrict (weierstrassCY3 k hf hg) (le_inf ha hb)
        (sectionRestrict (weierstrassCY3 k hf hg) inf_le_left (secUOnDiv k hf hg i)) = _
      exact sectionRestrict_comp _ _ _ _
    rcases c₁ with ⟨i₁, α₁⟩; rcases c₂ with ⟨i₂, α₂⟩; rcases c₃ with ⟨i₃, α₃⟩
    by_cases hα₁ : α₁ = 1 <;> by_cases hα₂ : α₂ = 1 <;> by_cases hα₃ : α₃ = 1
    · subst hα₁; subst hα₂; subst hα₃
      have hbc := congrArg (fun u : (Γ(weierstrassCY3 k hf hg, V))ˣ => u.val ^ 3)
        ((weierstrassBaseDivCocycle k hf hg).cocycle (i₁, 1) (i₂, 1) (i₃, 1) V h1 h2 h3)
      simp only [weierstrassSigmaTransition, ↓reduceDIte, map_pow, Units.val_mul,
        Units.val_pow_eq_pow_val]
      simpa only [UnitCocycle.transitionOn, Units.val_mul, mul_pow] using hbc
    · subst hα₁; subst hα₂
      simp only [weierstrassSigmaTransition, ↓reduceDIte, dite_eq_right hα₃, map_pow,
        UnitCocycle.units_map_sectionRestrict_comp, Units.val_mul, Units.val_pow_eq_pow_val]
      rw [hunit_val i₂ (i₃, α₃) hα₃ h2 h3, hunit_val i₁ (i₃, α₃) hα₃ h1 h3]
      exact (h12 i₁ i₂ h1 h2).symm
    · subst hα₁; subst hα₃
      simp only [weierstrassSigmaTransition, ↓reduceDIte, dite_eq_right hα₂, map_inv, map_pow,
        UnitCocycle.units_map_sectionRestrict_comp, Units.val_mul, Units.val_pow_eq_pow_val]
      let u₁ : (Γ(weierstrassCY3 k hf hg, V))ˣ :=
        Units.map (sectionRestrict (weierstrassCY3 k hf hg) (le_inf h1 h2)).toMonoidHom
          (secUOverlapUnit k hf hg i₁ (i₂, α₂) hα₂)
      let u₃ : (Γ(weierstrassCY3 k hf hg, V))ˣ :=
        Units.map (sectionRestrict (weierstrassCY3 k hf hg) (le_inf h3 h2)).toMonoidHom
          (secUOverlapUnit k hf hg i₃ (i₂, α₂) hα₂)
      have hmul : u₁.val =
          ((weierstrassBaseDivCocycle k hf hg).transitionOn (i₁, 1) (i₃, 1) h1 h3).val ^ 3 *
            u₃.val := by
        rw [hunit_val i₁ (i₂, α₂) hα₂ h1 h2, hunit_val i₃ (i₂, α₂) hα₂ h3 h2]
        exact h12 i₁ i₃ h1 h3
      show u₁.val * u₃.inv =
        ((weierstrassBaseDivCocycle k hf hg).transitionOn (i₁, 1) (i₃, 1) h1 h3).val ^ 3
      rw [hmul, mul_assoc, u₃.val_inv, mul_one]
    · subst hα₁
      simp only [weierstrassSigmaTransition, ↓reduceDIte, dite_eq_right hα₂, dite_eq_right hα₃,
        map_one, mul_one, UnitCocycle.units_map_sectionRestrict_comp]
      rw [hunit_val i₁ (i₂, α₂) hα₂ h1 h2, hunit_val i₁ (i₃, α₃) hα₃ h1 h3]
    · subst hα₂; subst hα₃
      simp only [weierstrassSigmaTransition, dite_eq_right hα₁, ↓reduceDIte, map_inv, map_pow,
        UnitCocycle.units_map_sectionRestrict_comp, Units.val_mul, Units.val_pow_eq_pow_val]
      let u₂ : (Γ(weierstrassCY3 k hf hg, V))ˣ :=
        Units.map (sectionRestrict (weierstrassCY3 k hf hg) (le_inf h2 h1)).toMonoidHom
          (secUOverlapUnit k hf hg i₂ (i₁, α₁) hα₁)
      let u₃ : (Γ(weierstrassCY3 k hf hg, V))ˣ :=
        Units.map (sectionRestrict (weierstrassCY3 k hf hg) (le_inf h3 h1)).toMonoidHom
          (secUOverlapUnit k hf hg i₃ (i₁, α₁) hα₁)
      let b : (Γ(weierstrassCY3 k hf hg, V))ˣ :=
        (weierstrassBaseDivCocycle k hf hg).transitionOn (i₂, 1) (i₃, 1) h2 h3
      have hmul : u₂.val = b.val ^ 3 * u₃.val := by
        rw [hunit_val i₂ (i₁, α₁) hα₁ h2 h1, hunit_val i₃ (i₁, α₁) hα₁ h3 h1]
        exact h12 i₂ i₃ h2 h3
      show u₂.inv * b.val ^ 3 = u₃.inv
      apply u₃.isUnit.mul_left_cancel
      rw [u₃.val_inv]
      calc u₃.val * (u₂.inv * b.val ^ 3)
          = u₂.inv * (b.val ^ 3 * u₃.val) := by ring
        _ = u₂.inv * u₂.val := by rw [← hmul]
        _ = 1 := u₂.inv_val
    · subst hα₂
      simp only [weierstrassSigmaTransition, dite_eq_right hα₁, ↓reduceDIte, dite_eq_right hα₃,
        map_inv, UnitCocycle.units_map_sectionRestrict_comp, map_one, Units.val_mul, Units.val_one]
      let u₂ : (Γ(weierstrassCY3 k hf hg, V))ˣ :=
        Units.map (sectionRestrict (weierstrassCY3 k hf hg) (le_inf h2 h1)).toMonoidHom
          (secUOverlapUnit k hf hg i₂ (i₁, α₁) hα₁)
      let u₂' : (Γ(weierstrassCY3 k hf hg, V))ˣ :=
        Units.map (sectionRestrict (weierstrassCY3 k hf hg) (le_inf h2 h3)).toMonoidHom
          (secUOverlapUnit k hf hg i₂ (i₃, α₃) hα₃)
      have heq : u₂'.val = u₂.val := by
        rw [hunit_val i₂ (i₃, α₃) hα₃ h2 h3, hunit_val i₂ (i₁, α₁) hα₁ h2 h1]
      show u₂.inv * u₂'.val = 1
      rw [heq, u₂.inv_val]
    · subst hα₃
      simp only [weierstrassSigmaTransition, dite_eq_right hα₁, dite_eq_right hα₂, ↓reduceDIte,
        map_one, one_mul, map_inv, UnitCocycle.units_map_sectionRestrict_comp]
      change (Units.map (sectionRestrict (weierstrassCY3 k hf hg) (le_inf h3 h2)).toMonoidHom
          (secUOverlapUnit k hf hg i₃ (i₂, α₂) hα₂)).inv =
        (Units.map (sectionRestrict (weierstrassCY3 k hf hg) (le_inf h3 h1)).toMonoidHom
          (secUOverlapUnit k hf hg i₃ (i₁, α₁) hα₁)).inv
      congr 1; apply Units.ext
      rw [hunit_val i₃ (i₂, α₂) hα₂ h3 h2, hunit_val i₃ (i₁, α₁) hα₁ h3 h1]
    · simp [weierstrassSigmaTransition, hα₁, hα₂, hα₃]

/-- Combined cocycle for `𝒪_X(dσ + nH)` (`H = π^* 𝒪_{ℙ²}(1)`) on the 12-chart cover. -/
def weierstrassDivCocycle (d n : ℤ) : UnitCocycle (weierstrassDivCover k hf hg) :=
  (weierstrassSigmaCocycle k hf hg).zpow d * (weierstrassBaseDivCocycle k hf hg).zpow (-n)

/-- The **genuine section line bundle `𝒪_X(dσ)`** on `weierstrassCY3 k hf hg`. -/
def weierstrassSigmaLineBundle (d : ℤ) : LineBundle (weierstrassCY3 k hf hg) :=
  ((weierstrassSigmaCocycle k hf hg).zpow d).lineBundle (weierstrassDivCover_iSup k hf hg)

/-- The **genuine line bundle `𝒪_X(dσ + nH)`** on `weierstrassCY3 k hf hg`. -/
def weierstrassDivLineBundle (d n : ℤ) : LineBundle (weierstrassCY3 k hf hg) :=
  (weierstrassDivCocycle k hf hg d n).lineBundle (weierstrassDivCover_iSup k hf hg)

/-- Every `𝒪_X(dσ + nH)` is finite locally free in `(weierstrassCY3 k hf hg).Modules`. -/
instance weierstrassDivLineBundle_isFiniteLocallyFree (d n : ℤ) :
    Scheme.Modules.IsFiniteLocallyFree (weierstrassCY3 k hf hg)
      (weierstrassDivLineBundle k hf hg d n).val :=
  (weierstrassDivCocycle k hf hg d n).isFiniteLocallyFree (weierstrassDivCover_iSup k hf hg)

/-- **Genuine Picard-group homomorphism `ℤ × ℤ →+ PicardGroup (weierstrassCY3 k hf hg)`**,
sending `(d, n)` to the isomorphism class of `𝒪_X(dσ + nH)`. -/
def weierstrassPicHom : ℤ × ℤ →+ PicardGroup (weierstrassCY3 k hf hg) where
  toFun p := classOf (weierstrassCY3 k hf hg) (weierstrassDivLineBundle k hf hg p.1 p.2)
  map_zero' := by
    change classOf _ (((weierstrassSigmaCocycle k hf hg).zpow 0 *
        (weierstrassBaseDivCocycle k hf hg).zpow (-0)).lineBundle _) = 0
    have h1 : (weierstrassSigmaCocycle k hf hg).zpow 0 *
        (weierstrassBaseDivCocycle k hf hg).zpow (-0) = 1 := by
      simp only [neg_zero, unitCocycle_zpow_zero]
      exact UnitCocycle.ext fun _ _ => mul_one 1
    rw [h1, classOf_lineBundle_one]
  map_add' p q := by
    change classOf _ ((((weierstrassSigmaCocycle k hf hg).zpow (p.1 + q.1)) *
        (weierstrassBaseDivCocycle k hf hg).zpow (-(p.2 + q.2))).lineBundle _) = _
    have heq : (weierstrassSigmaCocycle k hf hg).zpow (p.1 + q.1) *
        (weierstrassBaseDivCocycle k hf hg).zpow (-(p.2 + q.2)) =
        weierstrassDivCocycle k hf hg p.1 p.2 * weierstrassDivCocycle k hf hg q.1 q.2 := by
      dsimp only [weierstrassDivCocycle]
      rw [neg_add, unitCocycle_zpow_add, unitCocycle_zpow_add]
      exact UnitCocycle.ext fun _ _ => by
        simp only [UnitCocycle.mul_transition, mul_comm, mul_left_comm, mul_assoc]
    rw [heq, UnitCocycle.classOf_lineBundle_mul]
    rfl

/-! ## 5. Exact base pullback `𝒪_X(nH) = π^* 𝒪_{ℙ²}(n)` and adjunction `σ^* 𝒪_X(dσ + nH) = 𝒪_{ℙ²}(n - 3d)` -/

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Refining a unit cocycle along any covering refinement `ρ : κ → ι` (`W a ≤ U (ρ a)`)
preserves the glued module sheaf up to canonical isomorphism. -/
def refinementIso {X : Scheme.{0}} {ι κ : Type} {U : ι → X.Opens} {W : κ → X.Opens}
    (hW : iSup W = ⊤) (ρ : κ → ι) (hρ : ∀ a, W a ≤ U (ρ a))
    (c : UnitCocycle U) (c' : UnitCocycle W)
    (htrans : ∀ a b, c'.transition a b =
      Units.map (sectionRestrict X
        (le_inf (inf_le_left.trans (hρ a)) (inf_le_right.trans (hρ b)))).toMonoidHom
        (c.transition (ρ a) (ρ b))) :
    c.sheaf ≅ c'.sheaf :=
  let hcov (T : X.Opens) : T ≤ ⨆ a : κ, T ⊓ W a := by
    rw [← inf_iSup_eq, hW, inf_top_eq]
  have htr : ∀ (a b : κ) {T : X.Opens} (ha : T ≤ W a) (hb : T ≤ W b),
      c'.transitionOn a b ha hb = c.transitionOn (ρ a) (ρ b) (ha.trans (hρ a)) (hb.trans (hρ b)) := by
    intro a b T ha hb
    simp only [UnitCocycle.transitionOn, htrans, UnitCocycle.units_map_sectionRestrict_comp]
  let fwd (V : X.Opens) : c.Sections V →ₗ[Γ(X, V)] c'.Sections V :=
    { toFun := fun s =>
        ⟨fun a => sectionRestrict X (le_inf inf_le_left (inf_le_right.trans (hρ a))) (s.val (ρ a)),
         fun T hTV a b ha hb => by
           rw [sectionRestrict_comp, sectionRestrict_comp, htr a b ha hb]
           exact s.property T hTV (ρ a) (ρ b) (ha.trans (hρ a)) (hb.trans (hρ b))⟩
      map_add' := fun s t => by
        apply Subtype.ext; funext a; exact map_add _ _ _
      map_smul' := fun r s => by
        apply Subtype.ext; funext a
        change sectionRestrict X _ (sectionRestrict X inf_le_left r * s.val (ρ a)) =
          sectionRestrict X inf_le_left r * sectionRestrict X _ (s.val (ρ a))
        rw [map_mul, sectionRestrict_comp] }
  let piece (V : X.Opens) (t : c'.Sections V) (i : ι) (a : κ) :
      Γ(X, (V ⊓ U i) ⊓ W a) :=
    (c.transitionOn i (ρ a)
      (inf_le_left.trans inf_le_right : (V ⊓ U i) ⊓ W a ≤ U i)
      (inf_le_right.trans (hρ a) : (V ⊓ U i) ⊓ W a ≤ U (ρ a))).val *
      sectionRestrict X (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (t.val a)
  have hpiece_compat : ∀ (V : X.Opens) (t : c'.Sections V) (i : ι),
      TopCat.Presheaf.IsCompatible X.presheaf (fun a => (V ⊓ U i) ⊓ W a) (piece V t i) := by
    intro V t i a b
    let T := ((V ⊓ U i) ⊓ W a) ⊓ ((V ⊓ U i) ⊓ W b)
    have hTV : T ≤ V := inf_le_left.trans (inf_le_left.trans inf_le_left)
    have hTi : T ≤ U i := inf_le_left.trans (inf_le_left.trans inf_le_right)
    have hTa : T ≤ W a := inf_le_left.trans inf_le_right
    have hTb : T ≤ W b := inf_le_right.trans inf_le_right
    change sectionRestrict X inf_le_left (piece V t i a) =
      sectionRestrict X inf_le_right (piece V t i b)
    dsimp only [piece]
    rw [map_mul, map_mul, sectionRestrict_comp, sectionRestrict_comp,
      UnitCocycle.sectionRestrict_transitionOn, UnitCocycle.sectionRestrict_transitionOn]
    have ht := t.property T hTV a b hTa hTb
    rw [htr a b hTa hTb] at ht
    rw [ht, ← mul_assoc]
    have hcoc := congrArg Units.val (c.transitionOn_cocycle i (ρ a) (ρ b)
      hTi (hTa.trans (hρ a)) (hTb.trans (hρ b)))
    change (c.transitionOn i (ρ a) hTi (hTa.trans (hρ a)) : Γ(X, T)) *
        (c.transitionOn (ρ a) (ρ b) (hTa.trans (hρ a)) (hTb.trans (hρ b)) : Γ(X, T)) =
      (c.transitionOn i (ρ b) hTi (hTb.trans (hρ b)) : Γ(X, T)) at hcoc
    rw [hcoc]
  let bwdFun (V : X.Opens) (t : c'.Sections V) (i : ι) : Γ(X, V ⊓ U i) :=
    (X.sheaf.existsUnique_gluing' (fun a => (V ⊓ U i) ⊓ W a) (V ⊓ U i)
      (fun _ => homOfLE inf_le_left) (hcov (V ⊓ U i)) (piece V t i)
      (hpiece_compat V t i)).choose
  have hbwd_spec : ∀ (V : X.Opens) (t : c'.Sections V) (i : ι) (a : κ),
      sectionRestrict X inf_le_left (bwdFun V t i) = piece V t i a := fun V t i a =>
    (X.sheaf.existsUnique_gluing' (fun a => (V ⊓ U i) ⊓ W a) (V ⊓ U i)
      (fun _ => homOfLE inf_le_left) (hcov (V ⊓ U i)) (piece V t i)
      (hpiece_compat V t i)).choose_spec.1 a
  let bwd (V : X.Opens) : c'.Sections V →ₗ[Γ(X, V)] c.Sections V :=
    { toFun := fun t =>
        ⟨bwdFun V t, fun T hTV i j hi hj => by
          apply X.sheaf.eq_of_locally_eq' (fun a => T ⊓ W a) T
            (fun _ => homOfLE inf_le_left) (hcov T)
          intro a
          have hsub_i : T ⊓ W a ≤ (V ⊓ U i) ⊓ W a :=
            le_inf (le_inf (inf_le_left.trans hTV) (inf_le_left.trans hi)) inf_le_right
          have hsub_j : T ⊓ W a ≤ (V ⊓ U j) ⊓ W a :=
            le_inf (le_inf (inf_le_left.trans hTV) (inf_le_left.trans hj)) inf_le_right
          have hL : sectionRestrict X inf_le_left (sectionRestrict X (le_inf hTV hi) (bwdFun V t i)) =
              sectionRestrict X hsub_i (piece V t i a) := by
            rw [sectionRestrict_comp, ← hbwd_spec V t i a, sectionRestrict_comp]
          have hR : sectionRestrict X inf_le_left
                ((c.transitionOn i j hi hj).val * sectionRestrict X (le_inf hTV hj) (bwdFun V t j)) =
              (c.transitionOn i j (inf_le_left.trans hi) (inf_le_left.trans hj)).val *
              sectionRestrict X hsub_j (piece V t j a) := by
            rw [map_mul, UnitCocycle.sectionRestrict_transitionOn, sectionRestrict_comp,
              ← hbwd_spec V t j a, sectionRestrict_comp]
          change sectionRestrict X inf_le_left _ = sectionRestrict X inf_le_left _
          rw [hL, hR]
          dsimp only [piece]
          rw [map_mul, map_mul, sectionRestrict_comp, sectionRestrict_comp,
            UnitCocycle.sectionRestrict_transitionOn, UnitCocycle.sectionRestrict_transitionOn,
            ← mul_assoc]
          have hcoc := congrArg Units.val (c.transitionOn_cocycle i j (ρ a)
            (inf_le_left.trans hi : T ⊓ W a ≤ U i)
            (inf_le_left.trans hj : T ⊓ W a ≤ U j)
            (inf_le_right.trans (hρ a) : T ⊓ W a ≤ U (ρ a)))
          rw [Units.val_mul] at hcoc
          exact congrArg (· * _) hcoc.symm⟩
      map_add' := fun s t => by
        apply Subtype.ext; funext i
        apply X.sheaf.eq_of_locally_eq' (fun a => (V ⊓ U i) ⊓ W a) (V ⊓ U i)
          (fun _ => homOfLE inf_le_left) (hcov (V ⊓ U i))
        intro a
        change sectionRestrict X inf_le_left (bwdFun V (s + t) i) =
          sectionRestrict X inf_le_left (bwdFun V s i + bwdFun V t i)
        rw [map_add, hbwd_spec, hbwd_spec, hbwd_spec]
        dsimp only [piece]
        change _ * sectionRestrict X _ (s.val a + t.val a) = _
        rw [map_add, mul_add]
      map_smul' := fun r s => by
        apply Subtype.ext; funext i
        apply X.sheaf.eq_of_locally_eq' (fun a => (V ⊓ U i) ⊓ W a) (V ⊓ U i)
          (fun _ => homOfLE inf_le_left) (hcov (V ⊓ U i))
        intro a
        change sectionRestrict X inf_le_left (bwdFun V (r • s) i) =
          sectionRestrict X inf_le_left (sectionRestrict X inf_le_left r * bwdFun V s i)
        rw [map_mul, hbwd_spec, hbwd_spec]
        dsimp only [piece]
        change _ * sectionRestrict X _ (sectionRestrict X inf_le_left r * s.val a) = _
        rw [map_mul, sectionRestrict_comp, sectionRestrict_comp]; ring }
  let e (V : X.Opens) : c.Sections V ≃ₗ[Γ(X, V)] c'.Sections V :=
    LinearEquiv.ofLinearMap (fwd V) (bwd V)
      (LinearMap.ext fun t => by
        apply Subtype.ext; funext b
        apply X.sheaf.eq_of_locally_eq' (fun a => (V ⊓ W b) ⊓ W a) (V ⊓ W b)
          (fun _ => homOfLE inf_le_left) (hcov (V ⊓ W b))
        intro a
        have hsub : (V ⊓ W b) ⊓ W a ≤ (V ⊓ U (ρ b)) ⊓ W a :=
          le_inf (le_inf (inf_le_left.trans inf_le_left)
            (inf_le_left.trans (inf_le_right.trans (hρ b)))) inf_le_right
        change sectionRestrict X inf_le_left
            (sectionRestrict X (le_inf inf_le_left (inf_le_right.trans (hρ b)))
              (bwdFun V t (ρ b))) =
          sectionRestrict X inf_le_left (t.val b)
        rw [sectionRestrict_comp,
          show sectionRestrict X (inf_le_left.trans (le_inf inf_le_left (inf_le_right.trans (hρ b))))
              (bwdFun V t (ρ b)) =
            sectionRestrict X hsub (sectionRestrict X inf_le_left (bwdFun V t (ρ b))) from
            (sectionRestrict_comp X hsub inf_le_left (bwdFun V t (ρ b))).symm,
          hbwd_spec V t (ρ b) a]
        dsimp only [piece]
        rw [map_mul, sectionRestrict_comp, UnitCocycle.sectionRestrict_transitionOn,
          ← htr b a (inf_le_left.trans inf_le_right) inf_le_right]
        exact (t.property ((V ⊓ W b) ⊓ W a) (inf_le_left.trans inf_le_left) b a
          (inf_le_left.trans inf_le_right) inf_le_right).symm)
      (LinearMap.ext fun s => by
        apply Subtype.ext; funext i
        apply X.sheaf.eq_of_locally_eq' (fun a => (V ⊓ U i) ⊓ W a) (V ⊓ U i)
          (fun _ => homOfLE inf_le_left) (hcov (V ⊓ U i))
        intro a
        change sectionRestrict X inf_le_left (bwdFun V (fwd V s) i) =
          sectionRestrict X inf_le_left (s.val i)
        rw [hbwd_spec V (fwd V s) i a]
        dsimp only [piece, fwd, LinearMap.coe_mk, AddHom.coe_mk]
        rw [sectionRestrict_comp]
        exact (s.property ((V ⊓ U i) ⊓ W a) (inf_le_left.trans inf_le_left) i (ρ a)
          (inf_le_left.trans inf_le_right) (inf_le_right.trans (hρ a))).symm)
  (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimageIso <|
    _root_.PresheafOfModules.isoMk (fun V => (e V.unop).toModuleIso) (by
      intro V W g
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      apply Subtype.ext
      funext a
      change sectionRestrict X _ (sectionRestrict X _ (s.val (ρ a))) =
        sectionRestrict X _ (sectionRestrict X _ (s.val (ρ a)))
      rw [sectionRestrict_comp, sectionRestrict_comp])

/-- `weierstrassPicHom (0, n)` equals the genuine pullback `π^* 𝒪_{ℙ²}(n)` in `PicardGroup X`. -/
theorem weierstrassPicHom_base (n : ℤ) :
    weierstrassPicHom k hf hg (0, n) =
      pullbackClass (weierstrassPiP2 k 3 hf hg) (ProjectiveSpace.twistClassHom k (Fin 3) n) := by
  let X := weierstrassCY3 k hf hg
  let π := weierstrassPiP2 k 3 hf hg
  let cP := (ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).zpow (-n)
  let cX := cP.pullbackCocycle π (fun _ => rfl)
  have hpull : pullbackClass π (ProjectiveSpace.twistClassHom k (Fin 3) n) =
      classOf X (cX.lineBundle (UnitCocycle.iSup_eq_top_of_preimage (fun _ => rfl)
        (iSup_coordinateOpen_eq_top k (Fin 3)))) := 
    UnitCocycle.classOf_pullbackLineBundle π cP (fun _ => rfl)
      (iSup_coordinateOpen_eq_top k (Fin 3))
  rw [hpull]
  have htrans : ∀ c₁ c₂ : Fin 3 × Fin 4,
      (weierstrassDivCocycle k hf hg 0 n).transition c₁ c₂ =
        Units.map (sectionRestrict X
          (le_inf (inf_le_left.trans (weierstrassDivCover_le_pi_coordinateOpen k hf hg c₁))
            (inf_le_right.trans (weierstrassDivCover_le_pi_coordinateOpen k hf hg c₂)))).toMonoidHom
          (cX.transition c₁.1 c₂.1) := by
    intro c₁ c₂
    dsimp only [weierstrassDivCocycle, weierstrassBaseDivCocycle, cX, cP,
      UnitCocycle.pullbackCocycle]
    rw [unitCocycle_zpow_zero]
    simp only [UnitCocycle.mul_transition, UnitCocycle.one_transition, one_mul,
      UnitCocycle.zpow_transition, map_zpow]
    rfl
  have hiso := refinementIso (weierstrassDivCover_iSup k hf hg) Prod.fst
    (weierstrassDivCover_le_pi_coordinateOpen k hf hg) cX (weierstrassDivCocycle k hf hg 0 n) htrans
  exact (class_eq_iff X _ _).mpr ⟨hiso.symm⟩

set_option maxRecDepth 2000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Preimage of the 12-chart cover under `σ = weierstrassSigmaP2 k 3 hf hg`:
`σ⁻¹(D(h_i)) = U_i` and `σ⁻¹(W (i, α)) = ⊥` for every `α ≠ 1`. -/
theorem weierstrassSigmaP2_preimage_divCover (i : Fin 3) (α : Fin 4) :
    weierstrassSigmaP2 k 3 hf hg ⁻¹ᵁ weierstrassDivCover k hf hg (i, α) =
      if α = 1 then ProjectiveSpace.coordinateOpen k (Fin 3) i else ⊥ := by
  ext p
  obtain ⟨q, rfl⟩ := (p2BaseIsoProjectiveSpace k).hom.homeomorph.surjective p
  obtain ⟨j, y, rfl⟩ : ∃ (j : Fin 3) (y : PrimeSpectrum (MvPolynomial (Fin 2) k)),
      (p2Glue k).ι j y = q := by
    have hp : q ∈ ⨆ i, ((p2Glue k).ι i).opensRange := by
      rw [glueData_iSup_opensRange_eq_top (p2Glue k)]; trivial
    obtain ⟨j, y, hy⟩ := Opens.mem_iSup.mp hp
    exact ⟨j, y, hy⟩
  have hsig_pt : weierstrassSigmaP2 k 3 hf hg
      ((p2BaseIsoProjectiveSpace k).hom ((p2Glue k).ι j y)) =
      (weierstrassGlue k 3 hf hg).ι (j, 1)
        (Spec.map (CommRingCat.ofHom (sigmaChartHom k f g j)) y) := by
    change ((p2BaseIsoProjectiveSpace k).inv ≫ weierstrassSigma k 3 hf hg)
      ((p2BaseIsoProjectiveSpace k).hom ((p2Glue k).ι j y)) = _
    have hinv : (p2BaseIsoProjectiveSpace k).inv
        ((p2BaseIsoProjectiveSpace k).hom ((p2Glue k).ι j y)) = (p2Glue k).ι j y :=
      congrArg (fun m => m ((p2Glue k).ι j y)) (p2BaseIsoProjectiveSpace k).hom_inv_id
    rw [show ((p2BaseIsoProjectiveSpace k).inv ≫ weierstrassSigma k 3 hf hg)
          ((p2BaseIsoProjectiveSpace k).hom ((p2Glue k).ι j y)) =
          weierstrassSigma k 3 hf hg ((p2Glue k).ι j y) from
        congrArg (weierstrassSigma k 3 hf hg) hinv]
    exact congrArg (fun m => m y) (p2Glue_ι_sigma k 3 hf hg j)
  have hU_iff : (p2BaseIsoProjectiveSpace k).hom ((p2Glue k).ι j y) ∈
      ProjectiveSpace.coordinateOpen k (Fin 3) i ↔ baseElem k j i ∉ y.asIdeal := by
    change (p2Glue k).ι j y ∈
      p2GlueToProjectiveSpace k ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i ↔ _
    rw [p2GlueToProjectiveSpace_preimage_coordinateOpen]
    exact (p2GlueSpec k).mem_opensRange_ι_iff (p2GlueSpec_hcocycle k) i j y
  have hmem_sigma_u : secU k f g j ∈
      (Spec.map (CommRingCat.ofHom (sigmaChartHom k f g j)) y).asIdeal := by
    change sigmaChartHom k f g j (secU k f g j) ∈ y.asIdeal
    simp [secU, sigmaChartHom_mk]
  have hmem_sigma_v : secV k f g j ∈
      (Spec.map (CommRingCat.ofHom (sigmaChartHom k f g j)) y).asIdeal := by
    change sigmaChartHom k f g j (secV k f g j) ∈ y.asIdeal
    simp [secV, sigmaChartHom_mk]
  have hnot_sigma_h : secH k f g j ∉
      (Spec.map (CommRingCat.ofHom (sigmaChartHom k f g j)) y).asIdeal := by
    change sigmaChartHom k f g j (secH k f g j) ∉ y.asIdeal
    rw [sigmaChartHom_secH]
    exact fun h => y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
  change weierstrassSigmaP2 k 3 hf hg ((p2BaseIsoProjectiveSpace k).hom ((p2Glue k).ι j y)) ∈
    weierstrassDivCover k hf hg (i, α) ↔ _
  rw [hsig_pt]
  fin_cases α
  · simp only [Fin.isValue]
    change (weierstrassGlue k 3 hf hg).ι (j, 1)
        (Spec.map (CommRingCat.ofHom (sigmaChartHom k f g j)) y) ∈
        weierstrassU9 k hf hg (i, 0) ↔ False
    rw [mem_weierstrassU9_iff, iff_false, not_not]
    change sigmaChartHom k f g j (Ideal.Quotient.mk _ (bundleElem k (j, 1) (i, 0))) ∈ y.asIdeal
    simp [bundleElem, fiberElem_1_0', sigmaChartHom_mk]
  · simp only [Fin.isValue, weierstrassDivCover]
    change _ ∈ secOpen k hf hg i (secH k f g i) ↔
      (p2BaseIsoProjectiveSpace k).hom ((p2Glue k).ι j y) ∈
        ProjectiveSpace.coordinateOpen k (Fin 3) i
    rw [hU_iff]
    have hD : (weierstrassGlue k 3 hf hg).ι (j, 1)
          (Spec.map (CommRingCat.ofHom (sigmaChartHom k f g j)) y) ∈
        secOpen k hf hg i (secH k f g i) ↔
        (weierstrassGlue k 3 hf hg).ι (j, 1)
          (Spec.map (CommRingCat.ofHom (sigmaChartHom k f g j)) y) ∈
        weierstrassDivCover k hf hg (j, 1) ⊓ weierstrassDivCover k hf hg (i, 1) := by
      constructor
      · intro h
        exact ⟨(mem_secOpen_iff k hf hg j _ _).mpr ⟨_, rfl, hnot_sigma_h⟩, h⟩
      · exact And.right
    rw [hD, ← secOverlap_eq_secOpen k hf hg j i, mem_secOpen_iff]
    constructor
    · rintro ⟨z, hz, hmul⟩
      have hzeq : z = Spec.map (CommRingCat.ofHom (sigmaChartHom k f g j)) y :=
        ((weierstrassGlue k 3 hf hg).ι (j, 1)).isOpenEmbedding.injective hz
      subst hzeq
      intro hb
      apply hmul
      change sigmaChartHom k f g j
        (Ideal.Quotient.mk _ (bundleElem k (j, 1) (i, 1)) * secH k f g j) ∈ y.asIdeal
      rw [map_mul]
      refine y.asIdeal.mul_mem_right _ ?_
      simpa [bundleElem, fiberElem_self, sigmaChartHom_mk] using hb
    · intro hb
      refine ⟨_, rfl, fun h => ?_⟩
      rcases (Spec.map (CommRingCat.ofHom (sigmaChartHom k f g j)) y).isPrime.mem_or_mem h with h1 | h2
      · apply hb
        change sigmaChartHom k f g j (Ideal.Quotient.mk _ (bundleElem k (j, 1) (i, 1))) ∈ y.asIdeal at h1
        simpa [bundleElem, fiberElem_self, sigmaChartHom_mk] using h1
      · exact hnot_sigma_h h2
  · simp only [Fin.isValue]
    change (weierstrassGlue k 3 hf hg).ι (j, 1)
        (Spec.map (CommRingCat.ofHom (sigmaChartHom k f g j)) y) ∈
        weierstrassU9 k hf hg (i, 2) ↔ False
    rw [mem_weierstrassU9_iff, iff_false, not_not]
    change sigmaChartHom k f g j (Ideal.Quotient.mk _ (bundleElem k (j, 1) (i, 2))) ∈ y.asIdeal
    simp [bundleElem, fiberElem_1_2', sigmaChartHom_mk]
  · simp only [Fin.isValue, weierstrassDivCover]
    change _ ↔ False; rw [iff_false]
    intro hmem
    have hmem' : (weierstrassGlue k 3 hf hg).ι (j, 1)
        (Spec.map (CommRingCat.ofHom (sigmaChartHom k f g j)) y) ∈
        weierstrassDivCover k hf hg (j, 1) ⊓ weierstrassDivCover k hf hg (i, 3) :=
      ⟨(mem_secOpen_iff k hf hg j _ _).mpr ⟨_, rfl, hnot_sigma_h⟩, hmem⟩
    rw [← secH_inf_secV_eq_secOpen k hf hg j i, mem_secOpen_iff] at hmem'
    obtain ⟨z, hz, hmul⟩ := hmem'
    have hzeq : z = Spec.map (CommRingCat.ofHom (sigmaChartHom k f g j)) y :=
      ((weierstrassGlue k 3 hf hg).ι (j, 1)).isOpenEmbedding.injective hz
    subst hzeq
    exact hmul (Ideal.mul_mem_left _ _ hmem_sigma_v)

/-- **Exact adjunction pullback along the zero section `σ : ℙ²_k ⟶ weierstrassCY3 k hf hg`**:
`σ^* 𝒪_X(dσ + nH) = 𝒪_{ℙ²}(n - 3d)` in `PicardGroup (ProjectiveSpace k (Fin 3))`.
In particular `σ^* 𝒪_X(σ) = 𝒪_{ℙ²}(-3) = ω_{ℙ²}`. -/
theorem weierstrassSigmaP2_pullback_picHom (d n : ℤ) :
    pullbackClass (weierstrassSigmaP2 k 3 hf hg) (weierstrassPicHom k hf hg (d, n)) =
      ProjectiveSpace.twistClassHom k (Fin 3) (n - 3 * d) := by
  let σ := weierstrassSigmaP2 k 3 hf hg
  let π := weierstrassPiP2 k 3 hf hg
  let U' : Fin 3 × Fin 4 → (ProjectiveSpace k (Fin 3)).Opens :=
    fun p => if p.2 = 1 then ProjectiveSpace.coordinateOpen k (Fin 3) p.1 else ⊥
  have hU' : ∀ p, σ ⁻¹ᵁ weierstrassDivCover k hf hg p = U' p :=
    fun ⟨i, α⟩ => weierstrassSigmaP2_preimage_divCover k hf hg i α
  let cP := (weierstrassDivCocycle k hf hg d n).pullbackCocycle σ hU'
  have hpull : pullbackClass σ (weierstrassPicHom k hf hg (d, n)) =
      classOf (ProjectiveSpace k (Fin 3))
        (cP.lineBundle (UnitCocycle.iSup_eq_top_of_preimage hU' (weierstrassDivCover_iSup k hf hg))) :=
    UnitCocycle.classOf_pullbackLineBundle σ (weierstrassDivCocycle k hf hg d n) hU'
      (weierstrassDivCover_iSup k hf hg)
  rw [hpull]
  let cTarget : UnitCocycle (fun i : Fin 3 => U' (i, 1)) :=
    (ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).zpow (-(n - 3 * d))
  have hbot : ∀ i : Fin 3, ∀ α : Fin 4, α ≠ 1 → U' (i, α) = ⊥ :=
    fun i α hα => ite_eq_right hα
  have htrans : ∀ i j : Fin 3, cTarget.transition i j = cP.transition (i, 1) (j, 1) := by
    intro i j
    apply Units.ext
    have hcomp_id : σ ≫ π = 𝟙 (ProjectiveSpace k (Fin 3)) :=
      weierstrassSigmaP2_comp_piP2 k 3 hf hg
    have hbase_pull :
        ((weierstrassBaseDivCocycle k hf hg).pullbackCocycle σ hU').transition (i, 1) (j, 1) =
          (ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).transition i j := by
      apply Units.ext
      change (σ.appLE _ _ _).hom
        (sectionRestrict (weierstrassCY3 k hf hg) _
          ((π.appLE _ _ _).hom
            ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).transition i j).val)) = _
      have he₁ : weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, 1) ≤
          π ⁻¹ᵁ (ProjectiveSpace.coordinateOpen k (Fin 3) i ⊓
            ProjectiveSpace.coordinateOpen k (Fin 3) j) :=
        le_inf (inf_le_left.trans (weierstrassDivCover_le_pi_coordinateOpen k hf hg (i, 1)))
          (inf_le_right.trans (weierstrassDivCover_le_pi_coordinateOpen k hf hg (j, 1)))
      rw [UnitCocycle.sectionRestrict_appLE π _ _ _ he₁, sectionRestrict_refl]
      have he₂ : U' (i, 1) ⊓ U' (j, 1) ≤
          σ ⁻¹ᵁ (weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, 1)) :=
        le_inf (inf_le_left.trans (hU' (i, 1)).ge) (inf_le_right.trans (hU' (j, 1)).ge)
      have hc := Scheme.Hom.appLE_comp_appLE σ π
        (ProjectiveSpace.coordinateOpen k (Fin 3) i ⊓ ProjectiveSpace.coordinateOpen k (Fin 3) j)
        (weierstrassDivCover k hf hg (i, 1) ⊓ weierstrassDivCover k hf hg (j, 1))
        (U' (i, 1) ⊓ U' (j, 1)) he₁ he₂
      have he := congrArg (fun φ => φ.hom
        ((ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).transition i j).val) hc
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at he
      rw [he]
      have hW_eq : U' (i, 1) ⊓ U' (j, 1) =
          ProjectiveSpace.coordinateOpen k (Fin 3) i ⊓
            ProjectiveSpace.coordinateOpen k (Fin 3) j := rfl
      rw [appLE_eq_of_eq_id hcomp_id _ hW_eq _]
      exact sectionRestrict_refl _ _ _
      exact le_rfl
    have hval : cP.transition (i, 1) (j, 1) =
        (((weierstrassBaseDivCocycle k hf hg).pullbackCocycle σ hU').transition (i, 1) (j, 1)) ^
          (3 * d - n) := by
      change Units.map _ ((((weierstrassSigmaCocycle k hf hg).transition (i, 1) (j, 1)) ^ d) *
          (((weierstrassBaseDivCocycle k hf hg).transition (i, 1) (j, 1)) ^ (-n))) = _
      have hsig : (weierstrassSigmaCocycle k hf hg).transition (i, 1) (j, 1) =
          (weierstrassBaseDivCocycle k hf hg).transition (i, 1) (j, 1) ^ 3 := by
        simp [weierstrassSigmaCocycle, weierstrassSigmaTransition]
      rw [hsig, ← zpow_natCast, ← zpow_mul, ← zpow_add, map_zpow]
      exact congrArg (fun e : ℤ =>
        ((weierstrassBaseDivCocycle k hf hg).pullbackCocycle σ hU').transition (i, 1) (j, 1) ^ e)
        (by push_cast; ring)
    rw [hval, hbase_pull]
    exact congrArg Units.val (congrArg (fun e : ℤ =>
      (ProjectiveSpace.coordinateUnitCocycle k (Fin 3)).transition i j ^ e) (by ring))
  have hiso := subcoverFin4OneIso cP hbot cTarget htrans
  exact (class_eq_iff _ _ _).mpr ⟨hiso⟩

/-- Specialization of `weierstrassSigmaP2_pullback_picHom` to the adjunction formula:
`σ^* 𝒪_X(σ) = 𝒪_{ℙ²}(-3) = ω_{ℙ²}`. -/
theorem weierstrassSigmaP2_pullback_sigma :
    pullbackClass (weierstrassSigmaP2 k 3 hf hg) (weierstrassPicHom k hf hg (1, 0)) =
      ProjectiveSpace.twistClassHom k (Fin 3) (-3) := by
  simpa using weierstrassSigmaP2_pullback_picHom k hf hg 1 0

end Setup

end BirkarProblem6.StringTheory.WeierstrassLineBundles

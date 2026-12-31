import Mathlib
import BirkarProblem6.StringTheory.Bl1SchemeGlued
import BirkarProblem6.StringTheory.P1xP1LineBundleH0

/-!
# Line bundles `L^m = (π^*𝒪(3) - E)^m` on `Bl_1 ℙ²` and genuine sheaf cohomology `H⁰`

This module closes the final `Bl_1 ℙ²` follow-up recorded in `Bl1SchemeGlued.lean`, identifying
the genuine degree-zero sheaf cohomology `H⁰(bl1Scheme k, L^m)` with the linear-system submodule
`blSectionSubmodule ![ ![0, 0, 1] ] m` for every `m : ℕ` and every field `k`:

1. **`blCover k`, `blLmCocycle k m`, `blLmLineBundle k m`:**
   Packages `Bl1SchemeGlued.blLmUnit` as an `Aglib` `UnitCocycle` on the four-chart open cover of
   `bl1Scheme k = (blGlue k).glued`, yielding the genuine `LineBundle (bl1Scheme k)` for every
   `m : ℤ`, together with the glued structural constant map `blConstants k : k →+* Γ(bl1Scheme k, ⊤)`.
2. **Exact chart-0 characterization (`blLm_matching_iff`, `blLm_chart0_cond_iff`):**
   A matching section of `blLmCocycle k m` (`m : ℕ`) is uniquely determined by its chart-`0`
   polynomial `f₀ ∈ k[X 0, X 1]`, and extends to all four charts iff every monomial `t^b z^d` in
   `f₀.support` satisfies `d ≤ 2 * m ∧ b + d ≤ 3 * m`.
3. **Genuine sheaf cohomology isomorphism and exact dimension formula:**
   - `blLmH0EquivBlSection : H⁰(bl1Scheme k, L^m) ≃ₗ[k] blSectionSubmodule ![ ![0, 0, 1] ] m`
   - `blLm_h0_eq : Module.finrank k H⁰(bl1Scheme k, L^m) = (2 * m + 1) ^ 2`
   - `blLm_h0_one_eq_nine : Module.finrank k H⁰(bl1Scheme k, L^1) = 9`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.Invertible
open AlgebraicGeometry.Scheme.Cohomology
open MvPolynomial

namespace BirkarProblem6.StringTheory.BlrScheme

open BirkarProblem6.StringTheory.P1xP1
open BirkarProblem6.StringTheory.WeierstrassScheme

/-! ## 1. Open cover, `UnitCocycle`, `LineBundle`, and structural constants on `bl1Scheme k` -/

/-- Open cover of `bl1Scheme k` by its four affine charts. -/
abbrev blCover (k : Type) [CommRing k] : Fin 4 → (bl1Scheme k).Opens :=
  affineGlueCover (blGlueSpec k) (blGlueSpec_hcocycle k)

theorem blCover_iSup (k : Type) [CommRing k] : iSup (blCover k) = ⊤ :=
  affineGlueCover_iSup (blGlueSpec k) (blGlueSpec_hcocycle k)

/-- **Genuine `UnitCocycle` for `L^m = (π^*𝒪(3) - E)^m` on `bl1Scheme k`** (`m : ℤ`). -/
def blLmCocycle (k : Type) [CommRing k] (m : ℤ) : UnitCocycle (blCover k) :=
  affineGlueUnitCocycle (blGlueSpec k) (blGlueSpec_hcocycle k)
    (fun i j => blLmUnit k i j m)
    (fun i j l => blLmUnit_cocycle k i j l m)

/-- **Genuine line bundle `L^m = (π^*𝒪(3) - E)^m` on `bl1Scheme k`** (`m : ℤ`). -/
def blLmLineBundle (k : Type) [CommRing k] (m : ℤ) : LineBundle (bl1Scheme k) :=
  (blLmCocycle k m).lineBundle (blCover_iSup k)

/-- Structural `k`-algebra map `k →+* Γ(bl1Scheme k, ⊤)` glued from `MvPolynomial.C` on each chart. -/
def blConstants (k : Type) [CommRing k] : k →+* Γ(bl1Scheme k, ⊤) :=
  affineGlueConstants (blGlueSpec k) (blGlueSpec_hcocycle k)
    (fun _ => MvPolynomial.C) (fun i j c => blPhi_algebraMap_C k i j c)

set_option maxRecDepth 2000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem blConstants_restrict (k : Type) [CommRing k] (i : Fin 4) (c : k) :
    (affineGlueChartAppIso (blGlueSpec k) (blGlueSpec_hcocycle k) i).hom.hom
      (sectionRestrict ((blGlueSpec k).toGlueData (blGlueSpec_hcocycle k)).glued
        le_top (blConstants k c)) = MvPolynomial.C c :=
  affineGlueConstants_restrict (blGlueSpec k) (blGlueSpec_hcocycle k)
    (fun _ => MvPolynomial.C) (fun a b d => blPhi_algebraMap_C k a b d) i c

/-! ## 2. Exact chart-0 characterization of matching sections of `L^m` -/

private lemma blElem_ne_zero (k : Type) [Field k] (i j : Fin 4) : blElem k i j ≠ 0 := by
  have hfac : ∀ s : Fin 2, blFac k i j s ≠ 0 := fun s => by
    unfold blFac
    split_ifs
    · unfold blBaseFac; split_ifs; exact one_ne_zero; exact MvPolynomial.X_ne_zero 0
    · unfold blFibFac; split_ifs; exact one_ne_zero; exact MvPolynomial.X_ne_zero 1
  exact mul_ne_zero (hfac 0) (hfac 1)

private lemma bl_algebraMap_injective (k : Type) [Field k] (i j : Fin 4) :
    Function.Injective (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k i j))) :=
  IsLocalization.injective (M := Submonoid.powers (blElem k i j)) _
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (blElem_ne_zero k i j)))

set_option maxHeartbeats 1600000 in
private theorem blLmUnit_mul_phi (k : Type) [CommRing k] (i j : Fin 4) (m : ℤ) :
    (blLmUnit k i j m : Localization.Away (blElem k i j)) *
      blPhi k i j (blLmUnit k j i m : Localization.Away (blElem k j i)) = 1 := by
  let S := blGlueSpec k
  have hunit_col : IsUnit (algebraMap (MvPolynomial (Fin 2) k)
      (Localization.Away (blElem k i j)) (blElem k i j * blElem k i i)) := by
    rw [blElem_self, mul_one]
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (blElem k i j))
      (blElem k i j)
  let col : Localization.Away (blElem k i j * blElem k i i) →+*
      Localization.Away (blElem k i j) :=
    IsLocalization.Away.lift (blElem k i j * blElem k i i) hunit_col
  have hcol_R : col.comp
      (IsLocalization.Away.awayToAwayRight (S := Localization.Away (blElem k i j))
        (P := Localization.Away (blElem k i j * blElem k i i)) (blElem k i j) (blElem k i i)) =
      RingHom.id _ := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers (blElem k i j))
    apply RingHom.ext
    intro r
    simp only [RingHom.comp_apply, RingHom.id_apply, IsLocalization.Away.awayToAwayRight_eq]
    exact IsLocalization.Away.lift_eq (S := Localization.Away (blElem k i j * blElem k i i))
      (blElem k i j * blElem k i i) hunit_col r
  have hcol_t : col.comp ((S.tripleTrans i j i).comp
      (IsLocalization.Away.awayToAwayRight (S := Localization.Away (blElem k j i))
        (P := Localization.Away (blElem k j i * blElem k j i)) (blElem k j i) (blElem k j i))) =
      blPhi k i j := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers (blElem k j i))
    apply RingHom.ext
    intro r
    simp only [RingHom.comp_apply, IsLocalization.Away.awayToAwayRight_eq]
    rw [S.tripleTrans_algebraMap i j i r]
    exact RingHom.congr_fun hcol_R (blPhi k i j (algebraMap _ _ r))
  have hcoc := congrArg col (blLmUnit_cocycle k i j i m)
  rw [map_mul] at hcoc
  have h1 : col (IsLocalization.Away.awayToAwayRight
      (S := Localization.Away (blElem k i j))
      (P := Localization.Away (blElem k i j * blElem k i i)) (blElem k i j) (blElem k i i)
      (blLmUnit k i j m : _)) = (blLmUnit k i j m : _) :=
    RingHom.congr_fun hcol_R (blLmUnit k i j m : _)
  have h2 : col (S.tripleTrans i j i (IsLocalization.Away.awayToAwayRight
      (S := Localization.Away (blElem k j i))
      (P := Localization.Away (blElem k j i * blElem k j i)) (blElem k j i) (blElem k j i)
      (blLmUnit k j i m : _))) = blPhi k i j (blLmUnit k j i m : _) :=
    RingHom.congr_fun hcol_t (blLmUnit k j i m : _)
  have h3 : col (IsLocalization.Away.awayToAwayLeft
      (S := Localization.Away (blElem k i i))
      (P := Localization.Away (blElem k i j * blElem k i i)) (blElem k i i) (blElem k i j)
      (blLmUnit k i i m : _)) = 1 := by
    rw [blLmUnit_self, Units.val_one, map_one, map_one]
  dsimp only [S] at h2
  exact (congrArg₂ (· * ·) h1 h2).symm.trans (hcoc.trans h3)

set_option maxRecDepth 6000 in
private theorem blLm_matching_iff (k : Type) [Field k] (m : ℤ)
    (f : Fin 4 → MvPolynomial (Fin 2) k) :
    (∀ i j : Fin 4,
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k i j)) (f i) =
        (blLmUnit k i j m : Localization.Away (blElem k i j)) *
          blPhi k i j (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.Away (blElem k j i)) (f j))) ↔
    (∀ i : Fin 4,
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 i)) (f 0) =
        (blLmUnit k 0 i m : Localization.Away (blElem k 0 i)) *
          blPhi k 0 i (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.Away (blElem k i 0)) (f i))) := by
  constructor
  · intro h i; exact h 0 i
  · intro h i j
    let S := blGlueSpec k
    let B := Localization.Away (blElem k i j * blElem k i 0)
    haveI : IsDomain (Localization.Away (blElem k i j)) :=
      IsLocalization.isDomain_localization
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (blElem_ne_zero k i j)))
    let rIJ := IsLocalization.Away.awayToAwayRight
      (S := Localization.Away (blElem k i j)) (P := B) (blElem k i j) (blElem k i 0)
    let rI0 := IsLocalization.Away.awayToAwayLeft
      (S := Localization.Away (blElem k i 0)) (P := B) (blElem k i 0) (blElem k i j)
    let rJ0 := IsLocalization.Away.awayToAwayRight
      (S := Localization.Away (blElem k j 0))
      (P := Localization.Away (blElem k j 0 * blElem k j i)) (blElem k j 0) (blElem k j i)
    let t2 : Localization.Away (blElem k j 0) →+* B := (S.tripleTrans i j 0).comp rJ0
    have hinjB : Function.Injective (algebraMap (MvPolynomial (Fin 2) k) B) :=
      IsLocalization.injective (M := Submonoid.powers (blElem k i j * blElem k i 0)) B
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero
          (mul_ne_zero (blElem_ne_zero k i j) (blElem_ne_zero k i 0))))
    have hinj : Function.Injective rIJ := by
      intro x y hxy
      have hsub : rIJ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      obtain ⟨⟨num, den⟩, hm⟩ := IsLocalization.surj (Submonoid.powers (blElem k i j)) (x - y)
      obtain ⟨m, hden⟩ := den.2
      have hnum_zero : algebraMap (MvPolynomial (Fin 2) k) B num = 0 := by
        have h1 := congrArg rIJ hm
        dsimp only [rIJ] at h1
        rw [map_mul, hsub, zero_mul, IsLocalization.Away.awayToAwayRight_eq] at h1
        exact h1.symm
      have hnum0 : num = 0 := hinjB (by simpa using hnum_zero)
      have hxmy : x - y = 0 := by
        have hunit : IsUnit (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.Away (blElem k i j)) den.1) := by
          rw [← hden, map_pow]
          exact (IsLocalization.Away.algebraMap_isUnit (blElem k i j)).pow m
        rw [hnum0, map_zero] at hm
        exact hunit.mul_right_eq_zero.mp ((mul_comm _ _).trans hm)
      exact sub_eq_zero.mp hxmy
    apply hinj
    have hflip : ∀ l : Fin 4,
        algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k l 0)) (f l) =
          (blLmUnit k l 0 m : Localization.Away (blElem k l 0)) *
            blPhi k l 0 (algebraMap (MvPolynomial (Fin 2) k)
              (Localization.Away (blElem k 0 l)) (f 0)) := by
      intro l
      have h1 := congrArg (blPhi k l 0) (h l)
      rw [map_mul, show blPhi k l 0 (blPhi k 0 l (algebraMap _ _ (f l))) =
          algebraMap _ _ (f l) from RingHom.congr_fun (blPhi_inv k l 0) (algebraMap _ _ (f l))] at h1
      have h2 := congrArg ((blLmUnit k l 0 m : Localization.Away (blElem k l 0)) * ·) h1
      rw [← mul_assoc, blLmUnit_mul_phi k l 0 m, one_mul] at h2
      exact h2.symm
    have hL : rIJ (algebraMap _ _ (f i)) =
        rI0 (blLmUnit k i 0 m : _) * rI0 (blPhi k i 0 (algebraMap _ _ (f 0))) := by
      have ha : rIJ (algebraMap _ _ (f i)) = rI0 (algebraMap _ _ (f i)) := by
        dsimp only [rIJ, rI0]
        rw [IsLocalization.Away.awayToAwayRight_eq, IsLocalization.Away.awayToAwayLeft_eq]
      rw [ha]
      simpa only [map_mul] using congrArg rI0 (hflip i)
    have hR : rIJ ((blLmUnit k i j m : _) * blPhi k i j (algebraMap _ _ (f j))) =
        rI0 (blLmUnit k i 0 m : _) * t2 (blPhi k j 0 (algebraMap _ _ (f 0))) := by
      rw [map_mul]
      have htr : rIJ (blPhi k i j (algebraMap _ _ (f j))) = t2 (algebraMap _ _ (f j)) := by
        dsimp only [t2, rJ0, rIJ]
        simp only [RingHom.comp_apply, IsLocalization.Away.awayToAwayRight_eq]
        exact (S.tripleTrans_algebraMap i j 0 (f j)).symm
      have hj' : t2 (algebraMap _ _ (f j)) =
          t2 (blLmUnit k j 0 m : _) * t2 (blPhi k j 0 (algebraMap _ _ (f 0))) := by
        simpa only [map_mul] using congrArg t2 (hflip j)
      have hcoc : rIJ (blLmUnit k i j m : _) * t2 (blLmUnit k j 0 m : _) =
          rI0 (blLmUnit k i 0 m : _) := blLmUnit_cocycle k i j 0 m
      rw [htr, hj', ← mul_assoc, hcoc]
    have hmid : t2 (blPhi k j 0 (algebraMap _ _ (f 0))) =
        rI0 (blPhi k i 0 (algebraMap _ _ (f 0))) := by
      have hcomp_id :
          (S.tripleTrans i j 0).comp ((S.tripleTrans j 0 i).comp (S.tripleTrans 0 i j)) =
            RingHom.id B := by
        apply IsLocalization.ringHom_ext (M := Submonoid.powers (blElem k i j * blElem k i 0))
        apply RingHom.ext
        intro z
        change (blGlueSpec k).tripleTrans i j 0
          ((blGlueSpec k).tripleTrans j 0 i
            ((blGlueSpec k).tripleTrans 0 i j
              (algebraMap ((blGlueSpec k).R i)
                (Localization.Away ((blGlueSpec k).e i j * (blGlueSpec k).e i 0)) z))) =
          algebraMap ((blGlueSpec k).R i)
            (Localization.Away ((blGlueSpec k).e i j * (blGlueSpec k).e i 0)) z
        exact blGlueSpec_hcocycle k i j 0 z
      have h1 : S.tripleTrans 0 i j (rI0 (blPhi k i 0 (algebraMap _ _ (f 0)))) =
          algebraMap (MvPolynomial (Fin 2) k)
            (Localization.Away (blElem k 0 i * blElem k 0 j)) (f 0) := by
        have hl := RingHom.congr_fun (S.tripleTrans_comp_left 0 i j)
          (blPhi k i 0 (algebraMap _ _ (f 0)))
        change S.tripleTrans 0 i j (rI0 (blPhi k i 0 (algebraMap _ _ (f 0)))) =
          IsLocalization.Away.awayToAwayRight (S := Localization.Away (blElem k 0 i))
            (P := Localization.Away (blElem k 0 i * blElem k 0 j)) (blElem k 0 i) (blElem k 0 j)
            (blPhi k 0 i (blPhi k i 0 (algebraMap _ _ (f 0)))) at hl
        rw [hl, show blPhi k 0 i (blPhi k i 0 (algebraMap _ _ (f 0))) =
            algebraMap _ _ (f 0) from RingHom.congr_fun (blPhi_inv k 0 i) (algebraMap _ _ (f 0)),
          IsLocalization.Away.awayToAwayRight_eq]
      have h2 : S.tripleTrans j 0 i
          (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.Away (blElem k 0 i * blElem k 0 j)) (f 0)) =
          rJ0 (blPhi k j 0 (algebraMap _ _ (f 0))) :=
        S.tripleTrans_algebraMap j 0 i (f 0)
      have h3 := RingHom.congr_fun hcomp_id (rI0 (blPhi k i 0 (algebraMap _ _ (f 0))))
      simp only [RingHom.comp_apply, h1, h2] at h3
      exact h3
    exact hL.trans ((congrArg (rI0 (blLmUnit k i 0 m : _) * ·) hmid.symm).trans hR.symm)

/-- The exact submodule of `MvPolynomial (Fin 2) k` corresponding to chart-`0` sections of
`L^m = (π^*𝒪(3) - E)^m`: every monomial `t^b z^d` satisfies `d ≤ 2 * m ∧ b + d ≤ 3 * m`. -/
def blChart0Submodule (k : Type) [CommRing k] (m : ℕ) : Submodule k (MvPolynomial (Fin 2) k) where
  carrier := {f | ∀ d ∈ f.support, d 1 ≤ 2 * m ∧ d 0 + d 1 ≤ 3 * m}
  zero_mem' := by simp
  add_mem' := fun {p q} hp hq d hd => by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
    · exact hp d h
    · exact hq d h
  smul_mem' := fun c {p} hp d hd => hp d (MvPolynomial.support_smul hd)

/-- Linear equivalence between `blChart0Submodule k m` and `blSectionSubmodule ![ ![0, 0, 1] ] m`
given by homogenizing `t^b z^d ↦ x₀^{3m - b - d} x₁^b x₂^d` (inverse: evaluate at `(1, t, z)`). -/
def blChart0EquivBlSection (k : Type) [Field k] (m : ℕ) :
    blChart0Submodule k m ≃ₗ[k] blSectionSubmodule (k := k) (pts := ![ ![0, 0, 1] ]) m :=
  let toHom (f : blChart0Submodule k m) : MvPolynomial (Fin 3) k :=
    ∑ d ∈ f.val.support,
      MvPolynomial.monomial
        (Finsupp.single 0 (3 * m - d 0 - d 1) + Finsupp.single 1 (d 0) + Finsupp.single 2 (d 1))
        (f.val.coeff d)
  have htoHom_mem : ∀ f : blChart0Submodule k m,
      toHom f ∈ blSectionSubmodule (k := k) (pts := ![ ![0, 0, 1] ]) m := by
    intro f
    rw [mem_blSectionSubmodule]
    refine ⟨?_, fun j => ?_⟩
    · refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin 3) k (3 * m)) fun d hd => ?_
      have hbd := f.property d hd
      refine MvPolynomial.isHomogeneous_monomial _ ?_
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
      simp [Finsupp.single_eq_of_ne]
      omega
    · fin_cases j
      refine (vanishesAtPoint_001_iff_mem_blCentre_pow k (D := 3 * m) ?_ m).mpr ?_
      · refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin 3) k (3 * m)) fun d hd => ?_
        have hbd := f.property d hd
        change (MvPolynomial.monomial _ (f.val.coeff d)).IsHomogeneous (3 * m)
        refine MvPolynomial.isHomogeneous_monomial _ ?_
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
        simp [Finsupp.single_eq_of_ne]; omega
      · refine Submodule.sum_mem (blCentre k ^ m) fun d hd => ?_
        have hbd := f.property d hd
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), add_zero, zero_add]
        have h0m : (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) ∈ blCentre k :=
          Ideal.subset_span (by simp)
        have h1m : (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) ∈ blCentre k :=
          Ideal.subset_span (by simp)
        have hmul : MvPolynomial.X (0 : Fin 3) ^ (3 * m - d 0 - d 1) * MvPolynomial.X 1 ^ d 0 ∈
            blCentre k ^ ((3 * m - d 0 - d 1) + d 0) := by
          rw [pow_add]
          exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h0m _) (Ideal.pow_mem_pow h1m _)
        have hge : m ≤ (3 * m - d 0 - d 1) + d 0 := by omega
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hge hmul))
  have hdehom_mem : ∀ F : blSectionSubmodule (k := k) (pts := ![ ![0, 0, 1] ]) m,
      blBlowdown k 0 F.val ∈ blChart0Submodule k m := by
    intro F d hd
    have hmem := (mem_blSectionSubmodule (k := k) (pts := ![ ![0, 0, 1] ]) m F.val).mp F.property
    have hcentre : F.val ∈ blCentre k ^ m :=
      (vanishesAtPoint_001_iff_mem_blCentre_pow k hmem.1 m).mp (by simpa using hmem.2 0)
    rw [show F.val = ∑ e ∈ F.val.support, MvPolynomial.monomial e (F.val.coeff e) from
      (MvPolynomial.support_sum_monomial_coeff F.val).symm, map_sum] at hd
    obtain ⟨e, he, hde⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
    have he_deg : e 0 + e 1 + e 2 = 3 * m := by
      have := hmem.1 (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
      simpa using this
    have he_ge : m ≤ e 0 + e 1 := by
      by_contra hlt
      exact (MvPolynomial.mem_support_iff.mp he)
        (coeff_eq_zero_of_mem_blCentre_pow k m hcentre e (lt_of_not_ge hlt))
    have hmon : blBlowdown k 0 (MvPolynomial.monomial e (F.val.coeff e)) =
        MvPolynomial.monomial (Finsupp.single 0 (e 1) + Finsupp.single 1 (e 2)) (F.val.coeff e) := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
        Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three,
        Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      simp [blBlowdown_C, blBlowdown_X, blBlowdownCoord, Finsupp.single_eq_of_ne]
    rw [hmon, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hde
    split_ifs at hde with heq
    · subst heq
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
      omega
    · exact absurd rfl hde
  { toFun := fun f => ⟨toHom f, htoHom_mem f⟩
    invFun := fun F => ⟨blBlowdown k 0 F.val, hdehom_mem F⟩
    map_add' := fun f g => Subtype.ext <| by
      change toHom (f + g) = toHom f + toHom g
      have hexp : ∀ (p : MvPolynomial (Fin 2) k) (S : Finset (Fin 2 →₀ ℕ)),
          p.support ⊆ S →
          (∑ d ∈ p.support, MvPolynomial.monomial
              (Finsupp.single (0 : Fin 3) (3 * m - d 0 - d 1) + Finsupp.single 1 (d 0) +
                Finsupp.single 2 (d 1))
              (p.coeff d)) =
          ∑ d ∈ S, MvPolynomial.monomial
              (Finsupp.single (0 : Fin 3) (3 * m - d 0 - d 1) + Finsupp.single 1 (d 0) +
                Finsupp.single 2 (d 1))
              (p.coeff d) := fun p S hsub =>
        Finset.sum_subset hsub fun d _ hd => by
          rw [MvPolynomial.notMem_support_iff.mp hd, MvPolynomial.monomial_zero]
      let S := f.val.support ∪ g.val.support
      dsimp only [toHom]
      rw [show (f + g).val = f.val + g.val from rfl]
      exact (hexp (f.val + g.val) S MvPolynomial.support_add).trans <|
        (Finset.sum_congr rfl fun d _ => by rw [MvPolynomial.coeff_add, map_add]).trans <|
          (Finset.sum_add_distrib).trans <|
            congrArg₂ (· + ·)
              (hexp f.val S Finset.subset_union_left).symm
              (hexp g.val S Finset.subset_union_right).symm
    map_smul' := fun c f => Subtype.ext <| by
      change toHom (c • f) = c • toHom f
      dsimp only [toHom]
      rw [show (c • f).val = c • f.val from rfl]
      rw [Finset.smul_sum, Finset.sum_subset MvPolynomial.support_smul (fun d _ hd => by
        rw [MvPolynomial.notMem_support_iff.mp hd, MvPolynomial.monomial_zero])]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.coeff_smul, MvPolynomial.smul_monomial]
    left_inv := fun f => Subtype.ext <| by
      change blBlowdown k 0 (toHom f) = f.val
      dsimp only [toHom]
      rw [map_sum]
      conv_rhs => rw [(MvPolynomial.support_sum_monomial_coeff f.val).symm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
        Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three,
        Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      simp [blBlowdown_C, blBlowdown_X, blBlowdownCoord, Finsupp.single_eq_of_ne]
    right_inv := fun F => Subtype.ext <| by
      change toHom ⟨blBlowdown k 0 F.val, hdehom_mem F⟩ = F.val
      have hmem := (mem_blSectionSubmodule (k := k) (pts := ![ ![0, 0, 1] ]) m F.val).mp F.property
      have hF_eval : ∀ (G : MvPolynomial (Fin 3) k),
          G.IsHomogeneous (3 * m) →
          (∑ d ∈ (blBlowdown k 0 G).support, MvPolynomial.monomial
            (Finsupp.single 0 (3 * m - d 0 - d 1) + Finsupp.single 1 (d 0) + Finsupp.single 2 (d 1))
            ((blBlowdown k 0 G).coeff d)) = G := by
        intro G hG
        have hce : ∀ d : Fin 2 →₀ ℕ,
            (blBlowdown k 0 G).coeff d =
              if d 0 + d 1 ≤ 3 * m then
                G.coeff (Finsupp.single 0 (3 * m - d 0 - d 1) + Finsupp.single 1 (d 0) +
                  Finsupp.single 2 (d 1))
              else 0 := by
          intro d
          conv_lhs => rw [(MvPolynomial.support_sum_monomial_coeff G).symm, map_sum,
            MvPolynomial.coeff_sum]
          split_ifs with hle
          · let tgt : Fin 3 →₀ ℕ :=
              Finsupp.single 0 (3 * m - d 0 - d 1) + Finsupp.single 1 (d 0) + Finsupp.single 2 (d 1)
            refine (Finset.sum_eq_single tgt (fun e he hne => ?_) (fun hnot => ?_)).trans ?_
            · have he_deg : e 0 + e 1 + e 2 = 3 * m := by
                have := hG (MvPolynomial.mem_support_iff.mp he)
                rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
                simpa using this
              have hmon : blBlowdown k 0 (MvPolynomial.monomial e (G.coeff e)) =
                  MvPolynomial.monomial (Finsupp.single 0 (e 1) + Finsupp.single 1 (e 2))
                    (G.coeff e) := by
                rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
                  Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three,
                  Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
                simp [blBlowdown_C, blBlowdown_X, blBlowdownCoord, Finsupp.single_eq_of_ne]
              rw [hmon, MvPolynomial.coeff_monomial]
              refine ite_eq_right fun hdeq => hne ?_
              have h1 : e 1 = d 0 := by simpa [Finsupp.single_eq_of_ne] using congrFun (congrArg DFunLike.coe hdeq) 0
              have h2 : e 2 = d 1 := by simpa [Finsupp.single_eq_of_ne] using congrFun (congrArg DFunLike.coe hdeq) 1
              ext i; fin_cases i <;> simp [tgt, Finsupp.single_eq_of_ne] <;> omega
            · rw [MvPolynomial.notMem_support_iff.mp hnot, MvPolynomial.monomial_zero,
                map_zero, MvPolynomial.coeff_zero]; exact Finsupp.zero_apply
            · rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
              simp only [tgt, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
                Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
                Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
                Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
                Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
                Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), add_zero, zero_add,
                map_mul, map_pow, blBlowdown_C, blBlowdown_X, blBlowdownCoord, one_pow, one_mul,
                mul_one]
              rw [show MvPolynomial.C (G.coeff tgt) * (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1) =
                  MvPolynomial.monomial d (G.coeff tgt) by
                rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]]
              rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
          · refine Finset.sum_eq_zero fun e he => ?_
            have he_deg : e 0 + e 1 + e 2 = 3 * m := by
              have := hG (MvPolynomial.mem_support_iff.mp he)
              rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
              simpa using this
            have hmon : blBlowdown k 0 (MvPolynomial.monomial e (G.coeff e)) =
                MvPolynomial.monomial (Finsupp.single 0 (e 1) + Finsupp.single 1 (e 2))
                  (G.coeff e) := by
              rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
                Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three,
                Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
              simp [blBlowdown_C, blBlowdown_X, blBlowdownCoord, Finsupp.single_eq_of_ne]
            rw [hmon, MvPolynomial.coeff_monomial]
            refine ite_eq_right fun hdeq => hle ?_
            have h1 : e 1 = d 0 := by simpa [Finsupp.single_eq_of_ne] using congrFun (congrArg DFunLike.coe hdeq) 0
            have h2 : e 2 = d 1 := by simpa [Finsupp.single_eq_of_ne] using congrFun (congrArg DFunLike.coe hdeq) 1
            omega
        let S : Finset (Fin 2 →₀ ℕ) :=
          G.support.image (fun e => Finsupp.single (0 : Fin 2) (e 1) + Finsupp.single (1 : Fin 2) (e 2))
        have hsub : (blBlowdown k 0 G).support ⊆ S := by
          intro d hd
          rw [MvPolynomial.mem_support_iff, hce d] at hd
          split_ifs at hd with hle
          · refine Finset.mem_image.mpr ⟨_, MvPolynomial.mem_support_iff.mpr hd, ?_⟩
            ext i; fin_cases i <;> simp [Finsupp.single_eq_of_ne]
          · exact absurd rfl hd
        rw [Finset.sum_subset hsub (fun d _ hd => by
          rw [MvPolynomial.notMem_support_iff.mp hd, MvPolynomial.monomial_zero])]
        conv_rhs => rw [(MvPolynomial.support_sum_monomial_coeff G).symm]
        refine Finset.sum_bij (fun d _ =>
          Finsupp.single 0 (3 * m - d 0 - d 1) + Finsupp.single 1 (d 0) + Finsupp.single 2 (d 1))
          ?_ ?_ ?_ ?_
        · intro d hd
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
          have he_deg : e 0 + e 1 + e 2 = 3 * m := by
            have := hG (MvPolynomial.mem_support_iff.mp he)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
            simpa using this
          convert he using 1
          ext i; fin_cases i <;> simp [Finsupp.single_eq_of_ne] <;> omega
        · intro d1 hd1 d2 hd2 heq
          ext i; fin_cases i
          · simpa [Finsupp.single_eq_of_ne] using congrFun (congrArg DFunLike.coe heq) 1
          · simpa [Finsupp.single_eq_of_ne] using congrFun (congrArg DFunLike.coe heq) 2
        · intro e he
          have he_deg : e 0 + e 1 + e 2 = 3 * m := by
            have := hG (MvPolynomial.mem_support_iff.mp he)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
            simpa using this
          refine ⟨Finsupp.single 0 (e 1) + Finsupp.single 1 (e 2),
            Finset.mem_image.mpr ⟨e, he, rfl⟩, ?_⟩
          ext i; fin_cases i <;> simp [Finsupp.single_eq_of_ne] <;> omega
        · intro d hd
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
          have he_deg : e 0 + e 1 + e 2 = 3 * m := by
            have := hG (MvPolynomial.mem_support_iff.mp he)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
            simpa using this
          rw [hce _, ite_eq_left (by simp [Finsupp.single_eq_of_ne]; omega)]
      exact hF_eval F.val hmem.1 }

/-- Helper: clear denominator for a polynomial `f₀` matching chart `i ∈ {1, 2, 3}` on `bl1Scheme`. -/
private theorem blLm_chart0_cond_iff (k : Type) [Field k] (m : ℕ)
    (f0 : MvPolynomial (Fin 2) k) :
    (∀ i : Fin 4, ∃ fi : MvPolynomial (Fin 2) k,
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 i)) f0 =
        (blLmUnit k 0 i (m : ℤ) : Localization.Away (blElem k 0 i)) *
          blPhi k 0 i (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.Away (blElem k i 0)) fi)) ↔
    f0 ∈ blChart0Submodule k m := by
  have hcoord : ∀ (i : Fin 4) (fi : MvPolynomial (Fin 2) k) (e0 e1 : ℤ),
      blLChg 0 i 0 = e0 → blLChg 0 i 1 = e1 →
      (blLmUnit k 0 i (m : ℤ) : Localization.Away (blElem k 0 i)) *
        blPhi k 0 i (algebraMap (MvPolynomial (Fin 2) k)
          (Localization.Away (blElem k i 0)) fi) =
      ∑ d ∈ fi.support,
        algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 i))
          (MvPolynomial.C (fi.coeff d)) *
        blXPow k 0 i 0 ((m : ℤ) * e0 + (d 0 : ℤ) * blChg 0 i 0 0 + (d 1 : ℤ) * blChg 0 i 1 0) *
        blXPow k 0 i 1 ((m : ℤ) * e1 + (d 0 : ℤ) * blChg 0 i 0 1 + (d 1 : ℤ) * blChg 0 i 1 1) := by
    intro i fi e0 e1 he0 he1
    have hfi_eq : algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k i 0)) fi =
        ∑ d ∈ fi.support, algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k i 0))
          (MvPolynomial.monomial d (fi.coeff d)) := by
      rw [← map_sum, MvPolynomial.support_sum_monomial_coeff fi]
    rw [hfi_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [map_mul, map_pow, blPhi_algebraMap_C, blPhi_algebraMap_X, blCoord, blLmUnit_coe,
      he0, he1]
    have hmul_pow : ∀ (s : Fin 2) (a : ℤ) (r : Fin 2) (n0 n1 : ℕ),
        (a < 0 → blInverted 0 i s) →
        (blChg 0 i 0 s < 0 → blInverted 0 i s) →
        (blChg 0 i 1 s < 0 → blInverted 0 i s) →
        blXPow k 0 i s a * (blXPow k 0 i s (blChg 0 i 0 s)) ^ n0 *
          (blXPow k 0 i s (blChg 0 i 1 s)) ^ n1 =
        blXPow k 0 i s (a + (n0 : ℤ) * blChg 0 i 0 s + (n1 : ℤ) * blChg 0 i 1 s) := by
      intro s a _ n0 n1 ha h0 h1
      by_cases hs : blInverted 0 i s
      · have hinv := blInvX_mul k 0 i s hs
        have hpow : ∀ (z : ℤ) (n : ℕ), blXPow k 0 i s z ^ n = blXPow k 0 i s ((n : ℤ) * z) := by
          intro z n; induction n with
          | zero => simp [blXPow]
          | succ n ih =>
            rw [pow_succ, ih, blXPow, blXPow, ← intPow_add hinv]
            congr 1; push_cast; ring
        rw [hpow, hpow, blXPow, blXPow, blXPow, blXPow, ← intPow_add hinv, ← intPow_add hinv]
      · have ha0 : 0 ≤ a := by by_contra h; exact hs (ha (lt_of_not_ge h))
        have h00 : 0 ≤ blChg 0 i 0 s := by by_contra h; exact hs (h0 (lt_of_not_ge h))
        have h10 : 0 ≤ blChg 0 i 1 s := by by_contra h; exact hs (h1 (lt_of_not_ge h))
        have hnn_sum : 0 ≤ a + (n0 : ℤ) * blChg 0 i 0 s + (n1 : ℤ) * blChg 0 i 1 s :=
          add_nonneg (add_nonneg ha0 (mul_nonneg (Int.natCast_nonneg _) h00))
            (mul_nonneg (Int.natCast_nonneg _) h10)
        rw [blXPow, blXPow, blXPow, blXPow,
          intPow_of_nonneg _ _ ha0, intPow_of_nonneg _ _ h00, intPow_of_nonneg _ _ h10,
          intPow_of_nonneg _ _ hnn_sum,
          ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        have hsum : ((a.toNat + (blChg 0 i 0 s).toNat * n0 +
            (blChg 0 i 1 s).toNat * n1 : ℕ) : ℤ) =
            a + (n0 : ℤ) * blChg 0 i 0 s + (n1 : ℤ) * blChg 0 i 1 s := by
          push_cast
          rw [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg h00, Int.toNat_of_nonneg h10]
          ring
        rw [← hsum, Int.toNat_natCast]
    calc (blXPow k 0 i 0 ((m : ℤ) * e0) * blXPow k 0 i 1 ((m : ℤ) * e1)) *
          (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 i)) (MvPolynomial.C (fi.coeff d)) *
            ((blXPow k 0 i 0 (blChg 0 i 0 0) * blXPow k 0 i 1 (blChg 0 i 0 1)) ^ d 0 *
             (blXPow k 0 i 0 (blChg 0 i 1 0) * blXPow k 0 i 1 (blChg 0 i 1 1)) ^ d 1))
        = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 i)) (MvPolynomial.C (fi.coeff d)) *
          (blXPow k 0 i 0 ((m : ℤ) * e0) * blXPow k 0 i 0 (blChg 0 i 0 0) ^ d 0 *
            blXPow k 0 i 0 (blChg 0 i 1 0) ^ d 1) *
          (blXPow k 0 i 1 ((m : ℤ) * e1) * blXPow k 0 i 1 (blChg 0 i 0 1) ^ d 0 *
            blXPow k 0 i 1 (blChg 0 i 1 1) ^ d 1) := by rw [mul_pow, mul_pow]; ring
      _ = _ := by
        have hL0 : 0 ≤ e0 := by rw [← he0]; fin_cases i <;> decide
        have hL1 : 0 ≤ e1 := by rw [← he1]; fin_cases i <;> decide
        rw [hmul_pow 0 ((m : ℤ) * e0) 0 (d 0) (d 1)
              (fun h => absurd h (not_lt_of_ge (mul_nonneg (Int.natCast_nonneg m) hL0)))
              (fun h => by fin_cases i <;> first | decide | exact absurd h (by decide))
              (fun h => by fin_cases i <;> first | decide | exact absurd h (by decide)),
            hmul_pow 1 ((m : ℤ) * e1) 1 (d 0) (d 1)
              (fun h => absurd h (not_lt_of_ge (mul_nonneg (Int.natCast_nonneg m) hL1)))
              (fun h => by fin_cases i <;> first | decide | exact absurd h (by decide))
              (fun h => by fin_cases i <;> first | decide | exact absurd h (by decide))]
  -- Helper: compute the coefficient of `X 0 ^ b * X 1 ^ d` after multiplying by `(X 0)^p * (X 1)^q`!
  have hmem_of_mon : ∀ (i : Fin 4) (fi : MvPolynomial (Fin 2) k) (e0 e1 : ℤ) (P Q : ℕ),
      blLChg 0 i 0 = e0 → blLChg 0 i 1 = e1 →
      (∀ d ∈ fi.support,
        0 ≤ (P : ℤ) + ((m : ℤ) * e0 + (d 0 : ℤ) * blChg 0 i 0 0 + (d 1 : ℤ) * blChg 0 i 1 0) ∧
        0 ≤ (Q : ℤ) + ((m : ℤ) * e1 + (d 0 : ℤ) * blChg 0 i 0 1 + (d 1 : ℤ) * blChg 0 i 1 1)) →
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 i)) f0 =
        (blLmUnit k 0 i (m : ℤ) : Localization.Away (blElem k 0 i)) *
          blPhi k 0 i (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.Away (blElem k i 0)) fi) →
      ∀ b d : ℕ, (Finsupp.single 0 b + Finsupp.single 1 d) ∈ f0.support →
        ((i = 1 → d ≤ 2 * m) ∧ (i = 2 → b + d ≤ 3 * m)) := by
    intro i fi e0 e1 P Q he0 he1 hnn heq b d hbd
    rw [hcoord i fi e0 e1 he0 he1] at heq
    have hmul := congrArg (fun z =>
      algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 0 ^ P * MvPolynomial.X 1 ^ Q) * z) heq
    rw [← map_mul, Finset.mul_sum] at hmul
    let rhsPoly : MvPolynomial (Fin 2) k :=
      ∑ d' ∈ fi.support,
        MvPolynomial.monomial
          (Finsupp.single 0 ((P : ℤ) + ((m : ℤ) * e0 + (d' 0 : ℤ) * blChg 0 i 0 0 +
              (d' 1 : ℤ) * blChg 0 i 1 0)).toNat +
            Finsupp.single 1 ((Q : ℤ) + ((m : ℤ) * e1 + (d' 0 : ℤ) * blChg 0 i 0 1 +
              (d' 1 : ℤ) * blChg 0 i 1 1)).toNat)
          (fi.coeff d')
    have hrhs_eq : algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 i)) rhsPoly =
        ∑ d' ∈ fi.support,
          algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 0 ^ P * MvPolynomial.X 1 ^ Q) *
          (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.C (fi.coeff d')) *
            blXPow k 0 i 0 ((m : ℤ) * e0 + (d' 0 : ℤ) * blChg 0 i 0 0 + (d' 1 : ℤ) * blChg 0 i 1 0) *
            blXPow k 0 i 1 ((m : ℤ) * e1 + (d' 0 : ℤ) * blChg 0 i 0 1 + (d' 1 : ℤ) * blChg 0 i 1 1)) := by
      dsimp only [rhsPoly]; rw [map_sum]
      refine Finset.sum_congr rfl fun d' hd' => ?_
      have h0n := (hnn d' hd').1
      have h1n := (hnn d' hd').2
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      simp only [map_mul, map_pow, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
      have hpow_z : ∀ (s : Fin 2) (p : ℕ) (z : ℤ), 0 ≤ (p : ℤ) + z →
          (z < 0 → blInverted 0 i s) →
          algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 i))
            (MvPolynomial.X s ^ ((p : ℤ) + z).toNat) =
          algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X s ^ p) * blXPow k 0 i s z := by
        intro s p z hpz hz
        by_cases hs : blInverted 0 i s
        · have hinv := blInvX_mul k 0 i s hs
          rw [map_pow, map_pow,
            show (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 i))
              (MvPolynomial.X s)) ^ p =
              intPow (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 i))
                (MvPolynomial.X s)) (blInvX k 0 i s) (p : ℤ) by
              rw [intPow_of_nonneg _ _ (Int.natCast_nonneg p), Int.toNat_natCast],
            blXPow, ← intPow_add hinv, ← intPow_of_nonneg _ _ hpz]
        · have hz0 : 0 ≤ z := by by_contra h; exact hs (hz (lt_of_not_ge h))
          rw [map_pow, map_pow, blXPow, intPow_of_nonneg _ _ hz0, ← pow_add]
          congr 1
          omega
      have hp0 := hpow_z 0 P _ h0n (fun hlt => by
        have hL0 : 0 ≤ e0 := by rw [← he0]; fin_cases i <;> decide
        have hc0 : blChg 0 i 0 0 < 0 ∨ blChg 0 i 1 0 < 0 := by
          by_contra hc; push Not at hc
          linarith [mul_nonneg (Int.natCast_nonneg m) hL0,
            mul_nonneg (Int.natCast_nonneg (d' 0)) hc.1,
            mul_nonneg (Int.natCast_nonneg (d' 1)) hc.2]
        rcases hc0 with h | h <;>
          (fin_cases i <;> first | decide | exact absurd h (by decide)))
      have hp1 := hpow_z 1 Q _ h1n (fun hlt => by
        have hL1 : 0 ≤ e1 := by rw [← he1]; fin_cases i <;> decide
        have hc1 : blChg 0 i 0 1 < 0 ∨ blChg 0 i 1 1 < 0 := by
          by_contra hc; push Not at hc
          linarith [mul_nonneg (Int.natCast_nonneg m) hL1,
            mul_nonneg (Int.natCast_nonneg (d' 0)) hc.1,
            mul_nonneg (Int.natCast_nonneg (d' 1)) hc.2]
        rcases hc1 with h | h <;>
          (fin_cases i <;> first | decide | exact absurd h (by decide)))
      let alg := algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 i))
      calc alg (MvPolynomial.C (fi.coeff d')) *
              (alg (MvPolynomial.X 0) ^ ((P : ℤ) + ((m : ℤ) * e0 + (d' 0 : ℤ) * blChg 0 i 0 0 + (d' 1 : ℤ) * blChg 0 i 1 0)).toNat *
               alg (MvPolynomial.X 1) ^ ((Q : ℤ) + ((m : ℤ) * e1 + (d' 0 : ℤ) * blChg 0 i 0 1 + (d' 1 : ℤ) * blChg 0 i 1 1)).toNat)
          = alg (MvPolynomial.C (fi.coeff d')) *
              ((alg (MvPolynomial.X 0 ^ P) * blXPow k 0 i 0 ((m : ℤ) * e0 + (d' 0 : ℤ) * blChg 0 i 0 0 + (d' 1 : ℤ) * blChg 0 i 1 0)) *
               (alg (MvPolynomial.X 1 ^ Q) * blXPow k 0 i 1 ((m : ℤ) * e1 + (d' 0 : ℤ) * blChg 0 i 0 1 + (d' 1 : ℤ) * blChg 0 i 1 1))) := by
                rw [← map_pow, ← map_pow, hp0, hp1]
        _ = alg (MvPolynomial.X 0) ^ P * alg (MvPolynomial.X 1) ^ Q *
              (alg (MvPolynomial.C (fi.coeff d')) *
                blXPow k 0 i 0 ((m : ℤ) * e0 + (d' 0 : ℤ) * blChg 0 i 0 0 + (d' 1 : ℤ) * blChg 0 i 1 0) *
                blXPow k 0 i 1 ((m : ℤ) * e1 + (d' 0 : ℤ) * blChg 0 i 0 1 + (d' 1 : ℤ) * blChg 0 i 1 1)) := by
                rw [map_pow, map_pow]; ring
    have hpoly : MvPolynomial.X 0 ^ P * MvPolynomial.X 1 ^ Q * f0 = rhsPoly :=
      bl_algebraMap_injective k 0 i (hmul.trans hrhs_eq.symm)
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) k =>
      p.coeff (Finsupp.single 0 (P + b) + Finsupp.single 1 (Q + d))) hpoly
    have hL_c : (MvPolynomial.X 0 ^ P * MvPolynomial.X 1 ^ Q * f0).coeff
        (Finsupp.single 0 (P + b) + Finsupp.single 1 (Q + d)) =
        f0.coeff (Finsupp.single 0 b + Finsupp.single 1 d) := by
      have hm : (MvPolynomial.X 0 ^ P * MvPolynomial.X 1 ^ Q : MvPolynomial (Fin 2) k) =
          MvPolynomial.monomial (Finsupp.single 0 P + Finsupp.single 1 Q) 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
        simp [Finsupp.single_eq_of_ne]
      rw [hm, MvPolynomial.coeff_monomial_mul', one_mul]
      split_ifs with hle
      · congr 1; ext s; fin_cases s <;> simp [Finsupp.single_eq_of_ne] <;> omega
      · exfalso; apply hle; intro s; fin_cases s <;> simp [Finsupp.single_eq_of_ne]
    rw [hL_c] at hcoeff
    have hne : f0.coeff (Finsupp.single 0 b + Finsupp.single 1 d) ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hbd
    rw [hcoeff, MvPolynomial.coeff_sum] at hne
    obtain ⟨d', hd', hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [MvPolynomial.coeff_monomial] at hnz
    split_ifs at hnz with hdeq
    · have hc0 := congrFun (congrArg DFunLike.coe hdeq) 0
      have hc1 := congrFun (congrArg DFunLike.coe hdeq) 1
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at hc0 hc1
      have h0n := (hnn d' hd').1
      have h1n := (hnn d' hd').2
      constructor
      · intro hi1; subst hi1
        have ⟨h00, h10, h01, h11⟩ : blChg 0 1 0 0 = 1 ∧ blChg 0 1 1 0 = 0 ∧
            blChg 0 1 0 1 = 0 ∧ blChg 0 1 1 1 = -1 := by decide
        have he1_val : e1 = 2 := by rw [← he1]; decide
        simp only [h00, h10, h01, h11, he1_val] at hc1 h1n
        omega
      · intro hi2; subst hi2
        have ⟨h00, h10, h01, h11⟩ : blChg 0 2 0 0 = -1 ∧ blChg 0 2 1 0 = -1 ∧
            blChg 0 2 0 1 = 0 ∧ blChg 0 2 1 1 = 1 := by decide
        have he0_val : e0 = 3 := by rw [← he0]; decide
        have he1_val : e1 = 0 := by rw [← he1]; decide
        simp only [h00, h10, h01, h11, he0_val, he1_val] at hc0 hc1 h0n h1n
        omega
    · exact absurd rfl hnz
  constructor
  · intro hall d hd
    have hd_eq : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
      ext s; fin_cases s <;> simp [Finsupp.single_eq_of_ne]
    rw [hd_eq] at hd
    obtain ⟨f1, hf1⟩ := hall 1
    obtain ⟨f2, hf2⟩ := hall 2
    have h1 := (hmem_of_mon 1 f1 0 2 0 (f1.support.sup fun e => e 1) (by decide) (by decide)
      (fun e he => by
        have hle : e 1 ≤ f1.support.sup (fun e => e 1) := Finset.le_sup (f := fun e => e 1) he
        have ⟨h00, h10, h01, h11⟩ : blChg 0 1 0 0 = 1 ∧ blChg 0 1 1 0 = 0 ∧
            blChg 0 1 0 1 = 0 ∧ blChg 0 1 1 1 = -1 := by decide
        simp only [h00, h10, h01, h11]
        omega) hf1 (d 0) (d 1) hd).1 rfl
    have h2 := (hmem_of_mon 2 f2 3 0 (f2.support.sup fun e => e 0 + e 1) 0 (by decide) (by decide)
      (fun e he => by
        have hle : e 0 + e 1 ≤ f2.support.sup (fun e => e 0 + e 1) :=
          Finset.le_sup (f := fun e => e 0 + e 1) he
        have ⟨h00, h10, h01, h11⟩ : blChg 0 2 0 0 = -1 ∧ blChg 0 2 1 0 = -1 ∧
            blChg 0 2 0 1 = 0 ∧ blChg 0 2 1 1 = 1 := by decide
        simp only [h00, h10, h01, h11]
        omega) hf2 (d 0) (d 1) hd).2 rfl
    exact ⟨h1, h2⟩
  · intro hf0 i
    refine ⟨∑ d ∈ f0.support,
      match i with
      | 0 => MvPolynomial.monomial d (f0.coeff d)
      | 1 => MvPolynomial.monomial (Finsupp.single 0 (d 0) + Finsupp.single 1 (2 * m - d 1)) (f0.coeff d)
      | 2 => MvPolynomial.monomial (Finsupp.single 0 (3 * m - d 0 - d 1) + Finsupp.single 1 (d 1)) (f0.coeff d)
      | 3 => MvPolynomial.monomial (Finsupp.single 0 (3 * m - d 0 - d 1) + Finsupp.single 1 (2 * m - d 1)) (f0.coeff d),
      ?_⟩
    have hf0_eq : algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 i)) f0 =
        ∑ d ∈ f0.support, algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 i))
          (MvPolynomial.monomial d (f0.coeff d)) := by
      rw [← map_sum, MvPolynomial.support_sum_monomial_coeff f0]
    rw [hf0_eq, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd1, hd01⟩ := hf0 d hd
    fin_cases i
    · dsimp only
      rw [show ∀ h, (⟨0, h⟩ : Fin 4) = 0 from fun _ => rfl]
      simp only [blLmUnit_self, Units.val_one, one_mul, blPhi_self, RingHom.id_apply]
    · -- chart 1: z^{2m} * t^{d0} * (z^{-1})^{2m - d1} = t^{d0} z^{d1}
      dsimp only
      rw [show ∀ h, (⟨1, h⟩ : Fin 4) = 1 from fun _ => rfl]
      have hiz : blInverted 0 1 1 := by decide
      have hz := blInvX_mul k 0 1 1 hiz
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
        Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
        Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      simp only [map_mul, map_pow, blPhi_algebraMap_C, blPhi_algebraMap_X, blCoord, blLmUnit_coe,
        Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
      have hch : blLChg 0 1 0 = 0 ∧ blLChg 0 1 1 = 2 ∧ blChg 0 1 0 0 = 1 ∧
          blChg 0 1 0 1 = 0 ∧ blChg 0 1 1 0 = 0 ∧ blChg 0 1 1 1 = -1 := by decide
      rw [hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2.1, hch.2.2.2.2.2]
      simp only [mul_zero, blXPow, intPow_zero, one_mul, mul_one, intPow_one, one_pow]
      have hpow_neg : ∀ n : ℕ, intPow (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 1))
          (blInvX k 0 1 1) (-1) ^ n =
          intPow (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 1))
            (blInvX k 0 1 1) (-(n : ℤ)) := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, ih, ← intPow_add hz]; congr 1; push_cast; ring
      rw [hpow_neg]
      symm
      calc _ = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 1))
                (MvPolynomial.C (f0.coeff d)) *
              algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 1))
                (MvPolynomial.X 0) ^ d 0 *
              (intPow (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 1))
                  (MvPolynomial.X 1)) (blInvX k 0 1 1) ((m : ℤ) * 2) *
               intPow (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 1))
                  (MvPolynomial.X 1)) (blInvX k 0 1 1) (-((2 * m - d 1 : ℕ) : ℤ))) := by ring
        _ = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 1))
              (MvPolynomial.C (f0.coeff d)) *
              (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 1))
                 (MvPolynomial.X 0) ^ d 0 *
               algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 1))
                 (MvPolynomial.X 1) ^ d 1) := by
          rw [← intPow_add hz, show (m : ℤ) * 2 + -((2 * m - d 1 : ℕ) : ℤ) = (d 1 : ℤ) by omega,
            intPow_of_nonneg _ _ (Int.natCast_nonneg _)]
          simp only [Int.toNat_natCast]
          ring
    · -- chart 2: t^{3m} * (t^{-1})^{3m - d0 - d1} * (t^{-1} z)^{d1} = t^{d0} z^{d1}
      dsimp only
      rw [show ∀ h, (⟨2, h⟩ : Fin 4) = 2 from fun _ => rfl]
      have hit : blInverted 0 2 0 := by decide
      have ht := blInvX_mul k 0 2 0 hit
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
        Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
        Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      simp only [map_mul, map_pow, blPhi_algebraMap_C, blPhi_algebraMap_X, blCoord, blLmUnit_coe,
        Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
      have hch : blLChg 0 2 0 = 3 ∧ blLChg 0 2 1 = 0 ∧ blChg 0 2 0 0 = -1 ∧
          blChg 0 2 0 1 = 0 ∧ blChg 0 2 1 0 = -1 ∧ blChg 0 2 1 1 = 1 := by decide
      rw [hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2.1, hch.2.2.2.2.2]
      simp only [mul_zero, blXPow, intPow_zero, mul_one, one_mul, intPow_one, one_pow]
      have hpow_neg : ∀ n : ℕ, intPow (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 0))
          (blInvX k 0 2 0) (-1) ^ n =
          intPow (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 0))
            (blInvX k 0 2 0) (-(n : ℤ)) := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, ih, ← intPow_add ht]; congr 1; push_cast; ring
      rw [mul_pow, hpow_neg, hpow_neg]
      symm
      calc _ = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 2))
                (MvPolynomial.C (f0.coeff d)) *
              (intPow (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 2))
                  (MvPolynomial.X 0)) (blInvX k 0 2 0) ((m : ℤ) * 3) *
               intPow (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 2))
                  (MvPolynomial.X 0)) (blInvX k 0 2 0) (-((3 * m - d 0 - d 1 : ℕ) : ℤ)) *
               intPow (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 2))
                  (MvPolynomial.X 0)) (blInvX k 0 2 0) (-((d 1 : ℕ) : ℤ))) *
              algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 2))
                (MvPolynomial.X 1) ^ d 1 := by ring
        _ = _ := by
          rw [← intPow_add ht, ← intPow_add ht,
            show (m : ℤ) * 3 + -((3 * m - d 0 - d 1 : ℕ) : ℤ) + -((d 1 : ℕ) : ℤ) = (d 0 : ℤ) by omega,
            intPow_of_nonneg _ _ (Int.natCast_nonneg _)]
          simp only [Int.toNat_natCast]
          ring
    · -- chart 3: t^m z^{2m} * (t^{-1})^{3m - d0 - d1} * (t z^{-1})^{2m - d1} = t^{d0} z^{d1}
      dsimp only
      rw [show ∀ h, (⟨3, h⟩ : Fin 4) = 3 from fun _ => rfl]
      have hit : blInverted 0 3 0 := by decide
      have hiz : blInverted 0 3 1 := by decide
      have ht := blInvX_mul k 0 3 0 hit
      have hz := blInvX_mul k 0 3 1 hiz
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
        Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
        Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      simp only [map_mul, map_pow, blPhi_algebraMap_C, blPhi_algebraMap_X, blCoord, blLmUnit_coe,
        Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
      have hch : blLChg 0 3 0 = 1 ∧ blLChg 0 3 1 = 2 ∧ blChg 0 3 0 0 = -1 ∧
          blChg 0 3 0 1 = 0 ∧ blChg 0 3 1 0 = 1 ∧ blChg 0 3 1 1 = -1 := by decide
      rw [hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2.1, hch.2.2.2.2.2]
      simp only [mul_one, one_mul, blXPow, intPow_zero, intPow_one, one_pow]
      have hpow_t : ∀ n : ℕ, intPow (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 0))
          (blInvX k 0 3 0) (-1) ^ n =
          intPow (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 0))
            (blInvX k 0 3 0) (-(n : ℤ)) := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, ih, ← intPow_add ht]; congr 1; push_cast; ring
      have hpow_z : ∀ n : ℕ, intPow (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 1))
          (blInvX k 0 3 1) (-1) ^ n =
          intPow (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 1))
            (blInvX k 0 3 1) (-(n : ℤ)) := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, ih, ← intPow_add hz]; congr 1; push_cast; ring
      rw [mul_pow, hpow_t, hpow_z,
        show (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 3))
              (MvPolynomial.X 0)) ^ (2 * m - d 1) =
            (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 3))
              (MvPolynomial.X 0)) ^ (((2 * m - d 1 : ℕ) : ℤ)).toNat from rfl,
        ← intPow_of_nonneg (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 3))
            (MvPolynomial.X 0)) (blInvX k 0 3 0) (Int.natCast_nonneg (2 * m - d 1))]
      symm
      calc _ = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 3))
                (MvPolynomial.C (f0.coeff d)) *
              (intPow (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 3))
                  (MvPolynomial.X 0)) (blInvX k 0 3 0) (m : ℤ) *
               intPow (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 3))
                  (MvPolynomial.X 0)) (blInvX k 0 3 0) (-((3 * m - d 0 - d 1 : ℕ) : ℤ)) *
               intPow (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 3))
                  (MvPolynomial.X 0)) (blInvX k 0 3 0) ((2 * m - d 1 : ℕ) : ℤ)) *
              (intPow (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 3))
                  (MvPolynomial.X 1)) (blInvX k 0 3 1) ((m : ℤ) * 2) *
               intPow (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 3))
                  (MvPolynomial.X 1)) (blInvX k 0 3 1) (-((2 * m - d 1 : ℕ) : ℤ))) := by ring
        _ = _ := by
          rw [← intPow_add ht, ← intPow_add ht, ← intPow_add hz,
            show (m : ℤ) + -((3 * m - d 0 - d 1 : ℕ) : ℤ) + ((2 * m - d 1 : ℕ) : ℤ) = (d 0 : ℤ) by omega,
            show (m : ℤ) * 2 + -((2 * m - d 1 : ℕ) : ℤ) = (d 1 : ℤ) by omega,
            intPow_of_nonneg _ _ (Int.natCast_nonneg _),
            intPow_of_nonneg _ _ (Int.natCast_nonneg _)]
          simp only [Int.toNat_natCast]
          ring

/-! ## 3. Genuine `H⁰(bl1Scheme k, L^m)` equivalence and exact dimension `(2m + 1)²` -/

set_option maxRecDepth 2000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Equivalence between matching global sections of `blLmCocycle k m` and `blChart0Submodule k m`. -/
private def blLmSectionsEquivChart0 (k : Type) [Field k] (m : ℕ) :
    letI : Module k ((blLmLineBundle k (m : ℤ)).val.val.obj (op ⊤)) :=
      Module.compHom _ (blConstants k)
    (blLmLineBundle k (m : ℤ)).val.val.obj (op ⊤) ≃ₗ[k] blChart0Submodule k m := by
  let S := blGlueSpec k
  let hc := blGlueSpec_hcocycle k
  let c := blLmCocycle k (m : ℤ)
  letI : Module k ((blLmLineBundle k (m : ℤ)).val.val.obj (op ⊤)) :=
    Module.compHom _ (blConstants k)
  let chartFun (s : c.Sections ⊤) (i : Fin 4) : MvPolynomial (Fin 2) k :=
    (affineGlueChartAppIso S hc i).hom.hom
      (sectionRestrict (S.toGlueData hc).glued
        (le_inf le_top le_rfl : affineGlueCover S hc i ≤ ⊤ ⊓ affineGlueCover S hc i) (s.val i))
  have hchart_match : ∀ (s : c.Sections ⊤) (i j : Fin 4),
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k i j)) (chartFun s i) =
        (blLmUnit k i j (m : ℤ) : Localization.Away (blElem k i j)) *
          blPhi k i j (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.Away (blElem k j i)) (chartFun s j)) := by
    intro s i j
    have hm := s.property (blCover k i ⊓ blCover k j) le_top i j inf_le_left inf_le_right
    have hpush := congrArg (affineGlueOverlapAppIso S hc i j).hom.hom hm
    simp only [map_mul, c, blLmCocycle, UnitCocycle.transitionOn_inf] at hpush
    have hL := affineGlue_restrict_left S hc i j
      (sectionRestrict (S.toGlueData hc).glued
        (le_inf le_top le_rfl : affineGlueCover S hc i ≤ ⊤ ⊓ affineGlueCover S hc i) (s.val i))
    have hR := affineGlue_restrict_right S hc i j
      (sectionRestrict (S.toGlueData hc).glued
        (le_inf le_top le_rfl : affineGlueCover S hc j ≤ ⊤ ⊓ affineGlueCover S hc j) (s.val j))
    rw [sectionRestrict_comp] at hL hR
    rw [hL, hR] at hpush
    simp only [affineGlueUnitCocycle, affineGluePullUnit, Units.coe_map, MonoidHom.coe_coe,
      RingHom.toMonoidHom_eq_coe] at hpush
    rw [show (affineGlueOverlapAppIso S hc i j).hom.hom
        ((affineGlueOverlapAppIso (blGlueSpec k) (blGlueSpec_hcocycle k) i j).inv.hom
          (blLmUnit k i j (m : ℤ) : Localization.Away (blElem k i j))) =
        (blLmUnit k i j (m : ℤ) : Localization.Away (blElem k i j)) from
      Iso.inv_hom_id_apply _ _] at hpush
    exact hpush
  let toChart0 (s : c.Sections ⊤) : blChart0Submodule k m :=
    ⟨chartFun s 0, (blLm_chart0_cond_iff k m (chartFun s 0)).mp (fun i => ⟨chartFun s i, hchart_match s 0 i⟩)⟩
  let ofChart0 (f0 : blChart0Submodule k m) : c.Sections ⊤ :=
    let fi_ex (i : Fin 4) := (blLm_chart0_cond_iff k m f0.val).mpr f0.property i
    let f (i : Fin 4) : MvPolynomial (Fin 2) k :=
      if i = 0 then f0.val else Classical.choose (fi_ex i)
    have hf0_match : ∀ i : Fin 4,
        algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k 0 i)) (f 0) =
          (blLmUnit k 0 i (m : ℤ) : Localization.Away (blElem k 0 i)) *
            blPhi k 0 i (algebraMap (MvPolynomial (Fin 2) k)
              (Localization.Away (blElem k i 0)) (f i)) := by
      intro i
      by_cases hi : i = 0
      · subst hi; simp [f, blLmUnit_self, blPhi_self]
      · simp only [f, if_pos rfl, if_neg hi]
        exact Classical.choose_spec (fi_ex i)
    have hmatch : ∀ i j : Fin 4,
        algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k i j)) (f i) =
          (blLmUnit k i j (m : ℤ) : Localization.Away (blElem k i j)) *
            blPhi k i j (algebraMap (MvPolynomial (Fin 2) k)
              (Localization.Away (blElem k j i)) (f j)) :=
      (blLm_matching_iff k (m : ℤ) f).mpr hf0_match
    ⟨fun i => sectionRestrict (bl1Scheme k)
        (inf_le_right : ⊤ ⊓ blCover k i ≤ blCover k i)
        ((affineGlueChartAppIso S hc i).inv.hom (f i)),
     fun V _ i j hi hj => by
       have hpair : sectionRestrict (bl1Scheme k)
             (inf_le_left : blCover k i ⊓ blCover k j ≤ blCover k i)
             ((affineGlueChartAppIso S hc i).inv.hom (f i)) =
           (c.transition i j : Γ(bl1Scheme k, blCover k i ⊓ blCover k j)) *
             sectionRestrict (bl1Scheme k)
               (inf_le_right : blCover k i ⊓ blCover k j ≤ blCover k j)
               ((affineGlueChartAppIso S hc j).inv.hom (f j)) := by
         apply (affineGlueOverlapAppIso S hc i j).commRingCatIsoToRingEquiv.injective
         change (affineGlueOverlapAppIso S hc i j).hom.hom _ =
           (affineGlueOverlapAppIso S hc i j).hom.hom (_ * _)
         rw [map_mul, affineGlue_restrict_left S hc i j, affineGlue_restrict_right S hc i j]
         have hid_c : ∀ r, (affineGlueChartAppIso S hc r).hom.hom
             ((affineGlueChartAppIso S hc r).inv.hom (f r)) = f r := fun r =>
           Iso.inv_hom_id_apply (affineGlueChartAppIso S hc r) _
         rw [hid_c i, hid_c j]
         simp only [c, blLmCocycle, affineGlueUnitCocycle, affineGluePullUnit,
           Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
         rw [show (affineGlueOverlapAppIso S hc i j).hom.hom
             ((affineGlueOverlapAppIso (blGlueSpec k) (blGlueSpec_hcocycle k) i j).inv.hom
               (blLmUnit k i j (m : ℤ) : Localization.Away (blElem k i j))) =
             (blLmUnit k i j (m : ℤ) : Localization.Away (blElem k i j)) from
           Iso.inv_hom_id_apply _ _]
         exact hmatch i j
       have hV := congrArg (sectionRestrict (bl1Scheme k) (le_inf hi hj)) hpair
       simp only [map_mul, UnitCocycle.transitionOn,
         Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe,
         sectionRestrict_comp] at hV ⊢
       exact hV⟩
  have hid : ∀ i : Fin 4,
      (S.toGlueData hc).glued.presheaf.map
        (homOfLE (le_refl (⊤ ⊓ affineGlueCover S hc i))).op = 𝟙 _ :=
    fun i => by
      rw [show homOfLE (le_refl (⊤ ⊓ affineGlueCover S hc i)) = 𝟙 _ from rfl,
        CategoryTheory.op_id, (S.toGlueData hc).glued.presheaf.map_id]
  have huniq : ∀ (s t : c.Sections ⊤), chartFun s 0 = chartFun t 0 → s = t := by
    intro s t h0
    apply Subtype.ext; funext i
    have hci : chartFun s i = chartFun t i := by
      apply bl_algebraMap_injective k i 0
      rw [hchart_match s i 0, hchart_match t i 0, h0]
    have hsec : sectionRestrict (S.toGlueData hc).glued
          (le_inf le_top le_rfl : affineGlueCover S hc i ≤ ⊤ ⊓ affineGlueCover S hc i)
          (s.val i) =
        sectionRestrict (S.toGlueData hc).glued
          (le_inf le_top le_rfl : affineGlueCover S hc i ≤ ⊤ ⊓ affineGlueCover S hc i)
          (t.val i) :=
      (affineGlueChartAppIso S hc i).commRingCatIsoToRingEquiv.injective (by
        change (affineGlueChartAppIso S hc i).hom.hom _ = (affineGlueChartAppIso S hc i).hom.hom _
        exact hci)
    have hres := congrArg (sectionRestrict (S.toGlueData hc).glued
      (inf_le_right : ⊤ ⊓ affineGlueCover S hc i ≤ affineGlueCover S hc i)) hsec
    rw [sectionRestrict_comp, sectionRestrict_comp] at hres
    change ((S.toGlueData hc).glued.presheaf.map
        (homOfLE (le_refl (⊤ ⊓ affineGlueCover S hc i))).op).hom (s.val i) =
      ((S.toGlueData hc).glued.presheaf.map
        (homOfLE (le_refl (⊤ ⊓ affineGlueCover S hc i))).op).hom (t.val i) at hres
    have hmap : ∀ x : Γ((S.toGlueData hc).glued, ⊤ ⊓ affineGlueCover S hc i),
        ((S.toGlueData hc).glued.presheaf.map
          (homOfLE (le_refl (⊤ ⊓ affineGlueCover S hc i))).op).hom x = x :=
      fun x => by
        have h := congrArg (fun f => f.hom x) (hid i)
        simpa only [CommRingCat.hom_id, RingHom.id_apply] using h
    exact (hmap (s.val i)).symm.trans (hres.trans (hmap (t.val i)))
  exact
    { toFun := toChart0
      invFun := ofChart0
      map_add' := fun s t => Subtype.ext <| by
        change (affineGlueChartAppIso S hc 0).hom.hom
          (sectionRestrict (S.toGlueData hc).glued
            (le_inf le_top le_rfl : affineGlueCover S hc 0 ≤ ⊤ ⊓ affineGlueCover S hc 0)
            (s.val 0 + t.val 0)) = chartFun s 0 + chartFun t 0
        rw [map_add, map_add]
      map_smul' := fun r s => Subtype.ext <| by
        change (affineGlueChartAppIso S hc 0).hom.hom
          (sectionRestrict (S.toGlueData hc).glued
            (le_inf le_top le_rfl : affineGlueCover S hc 0 ≤ ⊤ ⊓ affineGlueCover S hc 0)
            (sectionRestrict (S.toGlueData hc).glued inf_le_left (blConstants k r) * s.val 0)) =
          r • chartFun s 0
        rw [map_mul, map_mul, sectionRestrict_comp, blConstants_restrict,
          Algebra.smul_def, MvPolynomial.algebraMap_eq]
      left_inv := fun s => huniq (ofChart0 (toChart0 s)) s <| by
        have hid0 : (bl1Scheme k).presheaf.map (homOfLE (le_refl (blCover k 0))).op = 𝟙 _ := by
          rw [show homOfLE (le_refl (blCover k 0)) = 𝟙 _ from rfl,
            CategoryTheory.op_id, (bl1Scheme k).presheaf.map_id]
        have hcomp : sectionRestrict (bl1Scheme k)
            (le_inf le_top le_rfl : blCover k 0 ≤ ⊤ ⊓ blCover k 0)
            (sectionRestrict (bl1Scheme k)
              (inf_le_right : ⊤ ⊓ blCover k 0 ≤ blCover k 0)
              ((affineGlueChartAppIso S hc 0).inv.hom (chartFun s 0))) =
            (affineGlueChartAppIso S hc 0).inv.hom (chartFun s 0) := by
          rw [sectionRestrict_comp]
          have h := congrArg (fun f => f.hom ((affineGlueChartAppIso S hc 0).inv.hom (chartFun s 0))) hid0
          simpa only [sectionRestrict, CommRingCat.hom_id, RingHom.id_apply] using h
        change (affineGlueChartAppIso S hc 0).hom.hom
          (sectionRestrict (bl1Scheme k)
            (le_inf le_top le_rfl : blCover k 0 ≤ ⊤ ⊓ blCover k 0)
            (sectionRestrict (bl1Scheme k)
              (inf_le_right : ⊤ ⊓ blCover k 0 ≤ blCover k 0)
              ((affineGlueChartAppIso S hc 0).inv.hom (chartFun s 0)))) = chartFun s 0
        rw [hcomp]
        exact Iso.inv_hom_id_apply (affineGlueChartAppIso S hc 0) _
      right_inv := fun f0 => Subtype.ext <| by
        have hid0 : (bl1Scheme k).presheaf.map (homOfLE (le_refl (blCover k 0))).op = 𝟙 _ := by
          rw [show homOfLE (le_refl (blCover k 0)) = 𝟙 _ from rfl,
            CategoryTheory.op_id, (bl1Scheme k).presheaf.map_id]
        have hcomp : sectionRestrict (bl1Scheme k)
            (le_inf le_top le_rfl : blCover k 0 ≤ ⊤ ⊓ blCover k 0)
            (sectionRestrict (bl1Scheme k)
              (inf_le_right : ⊤ ⊓ blCover k 0 ≤ blCover k 0)
              ((affineGlueChartAppIso S hc 0).inv.hom f0.val)) =
            (affineGlueChartAppIso S hc 0).inv.hom f0.val := by
          rw [sectionRestrict_comp]
          have h := congrArg (fun f => f.hom ((affineGlueChartAppIso S hc 0).inv.hom f0.val)) hid0
          simpa only [sectionRestrict, CommRingCat.hom_id, RingHom.id_apply] using h
        change (affineGlueChartAppIso S hc 0).hom.hom
          (sectionRestrict (bl1Scheme k)
            (le_inf le_top le_rfl : blCover k 0 ≤ ⊤ ⊓ blCover k 0)
            (sectionRestrict (bl1Scheme k)
              (inf_le_right : ⊤ ⊓ blCover k 0 ≤ blCover k 0)
              ((affineGlueChartAppIso S hc 0).inv.hom f0.val))) = f0.val
        rw [hcomp]
        exact Iso.inv_hom_id_apply (affineGlueChartAppIso S hc 0) _ }

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Genuine degree-zero sheaf cohomology of `L^m = (π^*𝒪(3) - E)^m` on `bl1Scheme k`**:
`H⁰(bl1Scheme k, L^m) ≃ₗ[k] blSectionSubmodule ![ ![0, 0, 1] ] m` for all `m : ℕ`. -/
def blLmH0EquivBlSection (k : Type) [Field k] (m : ℕ) :
    letI := moduleCohomologyModuleOfHom (bl1Scheme k)
      (blConstants k) (blLmLineBundle k (m : ℤ)).val 0
    Sheaf.H (moduleAddSheaf (bl1Scheme k) (blLmLineBundle k (m : ℤ)).val) 0 ≃ₗ[k]
      blSectionSubmodule (k := k) (pts := ![ ![0, 0, 1] ]) m := by
  letI := moduleCohomologyModuleOfHom (bl1Scheme k)
    (blConstants k) (blLmLineBundle k (m : ℤ)).val 0
  letI : Module k ((blLmLineBundle k (m : ℤ)).val.val.obj (op ⊤)) :=
    Module.compHom _ (blConstants k)
  exact (moduleH0EquivOfHom (bl1Scheme k) (blConstants k) (blLmLineBundle k (m : ℤ)).val).trans
    ((blLmSectionsEquivChart0 k m).trans (blChart0EquivBlSection k m))

/-- The exact finite index set `{(b, d) | d ≤ 2m ∧ b + d ≤ 3m}` has cardinality `(2m + 1)²`. -/
private def blChart0Finset (m : ℕ) : Finset (Fin (3 * m + 1) × Fin (2 * m + 1)) :=
  Finset.univ.filter fun bd => bd.1.val + bd.2.val ≤ 3 * m

private lemma blChart0Finset_card (m : ℕ) : (blChart0Finset m).card = (2 * m + 1) ^ 2 := by
  have hsum : (blChart0Finset m).card = ∑ d ∈ Finset.range (2 * m + 1), (3 * m + 1 - d) := by
    calc (blChart0Finset m).card
        = ∑ d : Fin (2 * m + 1),
            (Finset.univ.filter fun b : Fin (3 * m + 1) => b.val + d.val ≤ 3 * m).card := by
          unfold blChart0Finset
          rw [Finset.card_eq_sum_ones, Finset.sum_filter,
            Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ d : Fin (2 * m + 1), (3 * m + 1 - d.val) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          have hbij : (Finset.univ.filter fun b : Fin (3 * m + 1) => b.val + d.val ≤ 3 * m).card =
              (Finset.range (3 * m + 1 - d.val)).card :=
            Finset.card_bij (fun b _ => b.val)
              (fun b hb => Finset.mem_range.mpr (by
                have := (Finset.mem_filter.mp hb).2; omega))
              (fun _ _ _ _ h => Fin.ext h)
              (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  dsimp only; have := Finset.mem_range.mp hn; omega⟩, rfl⟩)
          simpa using hbij
      _ = ∑ d ∈ Finset.range (2 * m + 1), (3 * m + 1 - d) :=
          Fin.sum_univ_eq_sum_range (fun d => 3 * m + 1 - d) (2 * m + 1)
  have harith : ∀ n : ℕ, ∑ d ∈ Finset.range (2 * n + 1), (3 * n + 1 - d) = (2 * n + 1) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : ∑ d ∈ Finset.range (2 * (n + 1) + 1), (3 * (n + 1) + 1 - d) =
          (∑ d ∈ Finset.range (2 * n + 1), (3 * n + 1 - d)) +
          (∑ _d ∈ Finset.range (2 * n + 1), 3) + (n + 3) + (n + 2) := by
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        have hterm : ∑ d ∈ Finset.range (2 * n + 1), (3 * (n + 1) + 1 - d) =
            ∑ d ∈ Finset.range (2 * n + 1), ((3 * n + 1 - d) + 3) :=
          Finset.sum_congr rfl fun d hd => by
            have := Finset.mem_range.mp hd; omega
        rw [hterm, Finset.sum_add_distrib]
        omega
      rw [hsplit, ih, Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring
  exact hsum.trans (harith m)

/-- Monomial basis of `blChart0Submodule k m` indexed by `blChart0Finset m`. -/
private def blChart0Basis (k : Type) [Field k] (m : ℕ) :
    Module.Basis (blChart0Finset m) k (blChart0Submodule k m) :=
  let mon (bd : blChart0Finset m) : blChart0Submodule k m :=
    ⟨MvPolynomial.monomial (Finsupp.single 0 bd.val.1.val + Finsupp.single 1 bd.val.2.val) 1,
     fun d hd => by
       rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hd
       split_ifs at hd with hdeq
       · subst hdeq
         have hfilt := (Finset.mem_filter.mp bd.property).2
         simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
           Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
           Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
         exact ⟨by omega, hfilt⟩
       · exact absurd rfl hd⟩
  Module.Basis.mk
    (v := mon)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc bd
      have hval := congrArg Subtype.val hc
      have hcoef := congrArg (fun p : MvPolynomial (Fin 2) k =>
        p.coeff (Finsupp.single 0 bd.val.1.val + Finsupp.single 1 bd.val.2.val)) hval
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
        MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul] at hcoef
      rw [Finset.sum_eq_single bd] at hcoef
      · simpa [mon, MvPolynomial.coeff_monomial] using hcoef
      · intro bd' _ hne
        simp only [mon, MvPolynomial.coeff_monomial]
        have hne_exp :
            Finsupp.single (0 : Fin 2) bd'.val.1.val + Finsupp.single (1 : Fin 2) bd'.val.2.val ≠
            Finsupp.single (0 : Fin 2) bd.val.1.val + Finsupp.single (1 : Fin 2) bd.val.2.val := by
          intro heq
          apply hne
          apply Subtype.ext
          apply Prod.ext
          · apply Fin.ext
            simpa [Finsupp.single_eq_of_ne] using congrFun (congrArg DFunLike.coe heq) 0
          · apply Fin.ext
            simpa [Finsupp.single_eq_of_ne] using congrFun (congrArg DFunLike.coe heq) 1
        rw [ite_eq_right hne_exp, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ bd) hnot)
    (by
      intro f _
      rw [show f = ∑ d ∈ f.val.support.attach, f.val.coeff d.val •
            mon ⟨(⟨d.val 0, by have := f.property d.val d.property; omega⟩,
                  ⟨d.val 1, by have := f.property d.val d.property; omega⟩),
                 Finset.mem_filter.mpr ⟨Finset.mem_univ _, (f.property d.val d.property).2⟩⟩ from
        Subtype.ext <| by
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, mon,
            MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          conv_lhs => rw [(MvPolynomial.support_sum_monomial_coeff f.val).symm]
          rw [← Finset.sum_attach f.val.support]
          refine Finset.sum_congr rfl fun d _ => ?_
          exact congrArg (fun e : Fin 2 →₀ ℕ => MvPolynomial.monomial e (f.val.coeff d.val))
            (by ext s; fin_cases s <;> simp [Finsupp.single_eq_of_ne])]
      exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Exact sheaf-cohomology dimension formula for ALL `m : ℕ`:**
`h⁰(Bl_1 ℙ², (π^*𝒪(3) - E)^m) = (2m + 1)²` over every field `k`. -/
theorem blLm_h0_eq (k : Type) [Field k] (m : ℕ) :
    letI := moduleCohomologyModuleOfHom (bl1Scheme k)
      (blConstants k) (blLmLineBundle k (m : ℤ)).val 0
    Module.finrank k
      (Sheaf.H (moduleAddSheaf (bl1Scheme k) (blLmLineBundle k (m : ℤ)).val) 0) =
      (2 * m + 1) ^ 2 := by
  letI := moduleCohomologyModuleOfHom (bl1Scheme k)
    (blConstants k) (blLmLineBundle k (m : ℤ)).val 0
  letI : Module k ((blLmLineBundle k (m : ℤ)).val.val.obj (op ⊤)) :=
    Module.compHom _ (blConstants k)
  rw [(moduleH0EquivOfHom (bl1Scheme k) (blConstants k) (blLmLineBundle k (m : ℤ)).val).finrank_eq,
    (blLmSectionsEquivChart0 k m).finrank_eq,
    Module.finrank_eq_card_basis (blChart0Basis k m),
    Fintype.card_coe, blChart0Finset_card]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Classical count `h⁰(Bl_1 ℙ², L) = 9` in genuine sheaf cohomology `CategoryTheory.Sheaf.H`**,
matching `Bl1SchemeGlued.blSectionSubmodule_one_one_finrank`. -/
theorem blLm_h0_one_eq_nine (k : Type) [Field k] :
    letI := moduleCohomologyModuleOfHom (bl1Scheme k)
      (blConstants k) (blLmLineBundle k 1).val 0
    Module.finrank k
      (Sheaf.H (moduleAddSheaf (bl1Scheme k) (blLmLineBundle k 1).val) 0) = 9 := by
  simpa using blLm_h0_eq k 1

end BirkarProblem6.StringTheory.BlrScheme

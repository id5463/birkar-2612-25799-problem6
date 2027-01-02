import Mathlib
import BirkarProblem6.Rules.WeierstrassFamilySlcAndLiteralA3
import BirkarProblem6.StringTheory.Cy3Delta3Value

/-!
# Global `ℙ²` realisation of the `δ₃(ℙ²) = 1/60` attaining family (`f = 0`, `deg g = 18`)

`StringTheory/Cy3Delta3Value.lean` certified the local model `(f, g) = (0, t⁵)` attaining
`σ(w_j) = (j + 1)/(60j) ↓ 1/60` (and `II^*` at the fiber level `deltaLct = 1/60`), noting in its
honest-scope section that the **global `ℙ²` realisation** — a homogeneous degree-`18` polynomial
`g` on `ℙ²_k` with multiplicity `5` at `[0 : 0 : 1]` and no point of multiplicity `≥ 6` (in fact
multiplicity `≤ 2`) anywhere else — was not yet formalized.

This module gives an explicit, analytic, zero-enumeration construction over **every field `k` of
characteristic `0`** (including `ℚ` and `ℂ`):

    globalAttainingG k :=
      (∏ j ∈ Finset.range 5, (x - j * y)) *
      (∏ t ∈ Finset.Icc (1 : ℕ) 13, (z - t * x - t² * y))

where `x = X 0`, `y = X 1`, `z = X 2` (in `ULift (Fin 3)` matching `WeierstrassFamilySlcAndLiteralA3`):

1. **Degree & homogeneity**: `globalAttainingG_isHomogeneous` (`IsHomogeneous 18`) and
   `globalAttainingG_totalDegree` (`totalDegree = 18`), `globalAttainingG_ne_zero`.
2. **Exact vanishing counts on `ℙ²_k` (zero enumeration)**:
   - At `(0, 0, 1)`: all `5` lines `x - j y` vanish and none of the `13` lines `z - t x - t² y`
     vanish (`exact_five_through_origin`).
   - At every `(a, b, c) ≠ (0, 0, 0)` with `(a, b) ≠ (0, 0)`:
     * at most `1` of the `5` lines `x - j y` vanishes;
     * at most `2` of the `13` lines `z - t x - t² y` vanish (roots of the nonzero quadratic
       `b t² + a t - c`);
     * a line `x - j y` (`j ∈ {0..4}`) and two distinct lines `z - t₁ x - t₁² y`, `z - t₂ x - t₂² y`
       (`t₁, t₂ ∈ {1..13}`) **never** concur, because substituting `x = j y` gives
       `(t₁ - t₂)(j + t₁ + t₂) = 0` with `j + t₁ + t₂ ≥ 3 > 0`!
     Hence at most **`2`** of the `18` factors vanish (`at_most_two_away_from_origin`).
3. **Exact multiplicity via `mvHasseDeriv` (connecting directly to `minOpens46`)**:
   - Helper `exists_mvHasseDeriv_ne_zero_of_not_dvd_line`: if `¬ X ^ r ∣ p(a + v t)` in `k[t]`,
     then some `mvHasseDeriv α p` with `α.degree < r` is nonzero at `a`.
   - At `(0, 0, 1)`: **every** `mvHasseDeriv α (globalAttainingG k)` with `α.degree < 5` vanishes
     (`origin_mvHasseDeriv_eq_zero_of_lt_five`), and some `α` with `α.degree = 5` is nonzero
     (`origin_has_order_five`), so `mult_{[0:0:1]}(g) = 5` exactly!
   - At every `(a, b, c) ≠ (0, 0, 0)` with `(a, b) ≠ (0, 0)`: some `α` with `α.degree < 3` is
     nonzero (`away_from_origin_mult_le_two`), so `mult_p(g) ≤ 2` everywhere else!
   - **Global `(4, 6)`-minimality over `ℙ²_k`**: for **every** point `p = (a, b, c) ∈ k³ \ {0}`,
     there exists `α` with `α.degree < 6` and `(mvHasseDeriv α (globalAttainingG k)).eval p ≠ 0`
     (`globalAttainingG_pointwise_minimal`)!

## Honest scope

This constructs and certifies the global degree-`18` polynomial `g` on `ℙ²_k` (`f = 0`) with exact
multiplicity `5` at `[0 : 0 : 1]` and multiplicity `≤ 2` at every other `k`-point (for any
`[Field k] [CharZero k]`, e.g. `ℂ`, `ℚ`). It proves pointwise Hasse-derivative `(4, 6)`-minimality
at every `k`-point (hence over any algebraically closed `k` like `ℂ`, at every closed point of
`ℙ²_k`). Note that proving `minOpens46 0 globalAttainingG = ⊤` at the scheme level additionally
applies Hilbert's Nullstellensatz (or checks non-closed primes); we do not re-state L6 (the
bounded cancelling branch) here.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.StringTheory.Cy3Delta3Global

open MvPolynomial
open BirkarProblem6.Rules

/-! ## 1. The 18-line arrangement on `ℙ²_k` -/

abbrev P2Idx : Type := ULift.{0} (Fin 3)
abbrev xVar (k : Type) [CommRing k] : MvPolynomial P2Idx k := MvPolynomial.X ⟨0⟩
abbrev yVar (k : Type) [CommRing k] : MvPolynomial P2Idx k := MvPolynomial.X ⟨1⟩
abbrev zVar (k : Type) [CommRing k] : MvPolynomial P2Idx k := MvPolynomial.X ⟨2⟩

/-- One of the 5 lines `x - j y = 0` (`j ∈ {0, …, 4}`) through `[0 : 0 : 1]`. -/
def originLine (k : Type) [CommRing k] (j : ℕ) : MvPolynomial P2Idx k :=
  xVar k - MvPolynomial.C (j : k) * yVar k

/-- One of the 13 lines `z - t x - t² y = 0` (`t ∈ {1, …, 13}`) missing `[0 : 0 : 1]`. -/
def generalLine (k : Type) [CommRing k] (t : ℕ) : MvPolynomial P2Idx k :=
  zVar k - MvPolynomial.C (t : k) * xVar k - MvPolynomial.C ((t : k) ^ 2) * yVar k

/-- Product of the 5 lines through `[0 : 0 : 1]`. -/
def originProd (k : Type) [CommRing k] : MvPolynomial P2Idx k :=
  ∏ j ∈ Finset.range 5, originLine k j

/-- Product of the 13 general-position lines missing `[0 : 0 : 1]`. -/
def generalProd (k : Type) [CommRing k] : MvPolynomial P2Idx k :=
  ∏ t ∈ Finset.Icc (1 : ℕ) 13, generalLine k t

/-- The global degree-`18` polynomial `g` on `ℙ²_k` (paired with `f = 0`). -/
def globalAttainingG (k : Type) [CommRing k] : MvPolynomial P2Idx k :=
  originProd k * generalProd k

/-! ## 2. Homogeneity of degree `18` -/

private theorem weight_one_eq_sum {σ : Type*} (β : σ →₀ ℕ) :
    Finsupp.weight (fun _ : σ => (1 : ℕ)) β = ∑ i ∈ β.support, β i := by
  simp [Finsupp.weight_apply, Finsupp.sum]

theorem originLine_isHomogeneous (k : Type) [CommRing k] (j : ℕ) :
    (originLine k j).IsHomogeneous 1 := by
  unfold originLine xVar yVar
  have h1 : (MvPolynomial.C (j : k) * MvPolynomial.X (⟨1⟩ : P2Idx)).IsHomogeneous 1 := by
    have h := (MvPolynomial.isHomogeneous_C P2Idx (j : k)).mul
      (MvPolynomial.isHomogeneous_X k (⟨1⟩ : P2Idx))
    exact Nat.zero_add 1 ▸ h
  exact (MvPolynomial.isHomogeneous_X k (⟨0⟩ : P2Idx)).sub h1

theorem generalLine_isHomogeneous (k : Type) [CommRing k] (t : ℕ) :
    (generalLine k t).IsHomogeneous 1 := by
  unfold generalLine xVar yVar zVar
  have h1 : (MvPolynomial.C (t : k) * MvPolynomial.X (⟨0⟩ : P2Idx)).IsHomogeneous 1 := by
    have h := (MvPolynomial.isHomogeneous_C P2Idx (t : k)).mul
      (MvPolynomial.isHomogeneous_X k (⟨0⟩ : P2Idx))
    exact Nat.zero_add 1 ▸ h
  have h2 : (MvPolynomial.C ((t : k) ^ 2) * MvPolynomial.X (⟨1⟩ : P2Idx)).IsHomogeneous 1 := by
    have h := (MvPolynomial.isHomogeneous_C P2Idx ((t : k) ^ 2)).mul
      (MvPolynomial.isHomogeneous_X k (⟨1⟩ : P2Idx))
    exact Nat.zero_add 1 ▸ h
  exact ((MvPolynomial.isHomogeneous_X k (⟨2⟩ : P2Idx)).sub h1).sub h2

private theorem prod_isHomogeneous_card {ι σ R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (hf : ∀ i ∈ s, (f i).IsHomogeneous 1) :
    (∏ i ∈ s, f i).IsHomogeneous s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_one σ R
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    simpa [Nat.add_comm] using h1.mul h2

theorem originProd_isHomogeneous (k : Type) [CommRing k] :
    (originProd k).IsHomogeneous 5 := by
  simpa [originProd] using prod_isHomogeneous_card (Finset.range 5) (originLine k)
    (fun j _ => originLine_isHomogeneous k j)

theorem generalProd_isHomogeneous (k : Type) [CommRing k] :
    (generalProd k).IsHomogeneous 13 := by
  simpa [generalProd] using prod_isHomogeneous_card (Finset.Icc (1 : ℕ) 13) (generalLine k)
    (fun t _ => generalLine_isHomogeneous k t)

/-- `globalAttainingG k` is homogeneous of exact degree `18`. -/
theorem globalAttainingG_isHomogeneous (k : Type) [CommRing k] :
    (globalAttainingG k).IsHomogeneous 18 := by
  have h := (originProd_isHomogeneous k).mul (generalProd_isHomogeneous k)
  simpa [globalAttainingG] using h

theorem globalAttainingG_ne_zero (k : Type) [Field k] [CharZero k] :
    globalAttainingG k ≠ 0 := by
  intro hz
  -- Evaluate at `(1, -1, 0)`: `1 + j ≠ 0` for `j ∈ 0..4` and `0 - t + t² = t(t-1)` -> use `(1, -1, -1)`!
  -- At `(1, -1, -1)`: `1 + j ≥ 1 > 0` and `-1 - t + t² = t² - t - 1` (no integer roots!).
  have he := congrArg (MvPolynomial.eval fun i : P2Idx =>
    match i.down with | ⟨0, _⟩ => (1 : k) | ⟨1, _⟩ => (-1 : k) | ⟨2, _⟩ => (-1 : k)) hz
  rw [globalAttainingG, map_mul, originProd, generalProd, map_prod, map_prod, map_zero] at he
  have hO : ∏ j ∈ Finset.range 5,
      (MvPolynomial.eval fun i : P2Idx =>
        match i.down with | ⟨0, _⟩ => (1 : k) | ⟨1, _⟩ => (-1 : k) | ⟨2, _⟩ => (-1 : k))
        (originLine k j) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    simp only [originLine, xVar, yVar, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    have hpos : (1 : ℤ) + (j : ℤ) ≠ 0 := by omega
    have hcast : (1 : k) - (j : k) * (-1 : k) = ((1 + (j : ℤ) : ℤ) : k) := by push_cast; ring
    rw [hcast]
    exact Int.cast_ne_zero.mpr hpos
  have hG : ∏ t ∈ Finset.Icc (1 : ℕ) 13,
      (MvPolynomial.eval fun i : P2Idx =>
        match i.down with | ⟨0, _⟩ => (1 : k) | ⟨1, _⟩ => (-1 : k) | ⟨2, _⟩ => (-1 : k))
        (generalLine k t) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun t ht => ?_
    simp only [generalLine, xVar, yVar, zVar, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hni : (-1 : ℤ) - (t : ℤ) + (t : ℤ) ^ 2 ≠ 0 := by
      by_cases ht1' : t = 1
      · subst ht1'; norm_num
      · have ht2 : (2 : ℤ) ≤ (t : ℤ) := by omega
        nlinarith
    have hcast : (-1 : k) - (t : k) * 1 - (t : k) ^ 2 * (-1 : k) =
        (((-1 : ℤ) - (t : ℤ) + (t : ℤ) ^ 2 : ℤ) : k) := by push_cast; ring
    rw [hcast]
    exact Int.cast_ne_zero.mpr hni
  exact mul_ne_zero hO hG he

theorem globalAttainingG_totalDegree (k : Type) [Field k] [CharZero k] :
    (globalAttainingG k).totalDegree = 18 := by
  have hhom := globalAttainingG_isHomogeneous k
  have hne := globalAttainingG_ne_zero k
  rw [MvPolynomial.totalDegree]
  apply le_antisymm
  · refine Finset.sup_le fun β hβ => ?_
    have hsum : ∑ i ∈ β.support, β i = 18 :=
      (weight_one_eq_sum β).symm.trans (hhom (MvPolynomial.mem_support_iff.mp hβ))
    exact le_of_eq hsum
  · obtain ⟨β, hβ⟩ := MvPolynomial.support_nonempty.mpr hne
    have hsum : ∑ i ∈ β.support, β i = 18 :=
      (weight_one_eq_sum β).symm.trans (hhom (MvPolynomial.mem_support_iff.mp hβ))
    exact (le_of_eq hsum.symm).trans (Finset.le_sup (f := fun s => s.sum fun _ e => e) hβ)

/-! ## 3. Exact vanishing counts (zero enumeration, valid over every `CharZero` field) -/

/-- Helper evaluation tuple `(a, b, c) : P2Idx → k`. -/
def pt3 {k : Type} (a b c : k) : P2Idx → k
  | ⟨⟨0, _⟩⟩ => a
  | ⟨⟨1, _⟩⟩ => b
  | ⟨⟨2, _⟩⟩ => c

theorem eval_originLine {k : Type} [CommRing k] (a b c : k) (j : ℕ) :
    MvPolynomial.eval (pt3 a b c) (originLine k j) = a - (j : k) * b := by
  simp [originLine, xVar, yVar, pt3]

theorem eval_generalLine {k : Type} [CommRing k] (a b c : k) (t : ℕ) :
    MvPolynomial.eval (pt3 a b c) (generalLine k t) = c - (t : k) * a - (t : k) ^ 2 * b := by
  simp [generalLine, xVar, yVar, zVar, pt3]

/-- At `[0 : 0 : 1]`, all 5 origin lines vanish and none of the 13 general lines vanish. -/
theorem exact_five_through_origin (k : Type) [Field k] :
    (∀ j ∈ Finset.range 5, MvPolynomial.eval (pt3 (0 : k) 0 1) (originLine k j) = 0) ∧
    (∀ t ∈ Finset.Icc (1 : ℕ) 13, MvPolynomial.eval (pt3 (0 : k) 0 1) (generalLine k t) ≠ 0) := by
  constructor
  · intro j _; simp [eval_originLine]
  · intro t _; simp [eval_generalLine]

/-- At any `(a, b, c)` with `(a, b) ≠ (0, 0)`, at most `1` origin line vanishes. -/
theorem origin_vanish_card_le_one {k : Type} [Field k] [CharZero k] {a b c : k}
    [DecidableEq k] (hab : a ≠ 0 ∨ b ≠ 0) :
    ((Finset.range 5).filter (fun j : ℕ => a - (j : k) * b = 0)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro j₁ hj₁ j₂ hj₂
  have h1 : a - (j₁ : k) * b = 0 := (Finset.mem_filter.mp hj₁).2
  have h2 : a - (j₂ : k) * b = 0 := (Finset.mem_filter.mp hj₂).2
  by_cases hb : b = 0
  · subst hb; simp at h1; exact (hab.resolve_right (by simp) h1).elim
  · have hsub : ((j₁ : k) - (j₂ : k)) * b = 0 := by linear_combination h2 - h1
    have heq : (j₁ : k) = (j₂ : k) := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hb)
    exact Nat.cast_injective heq

/-- At any `(a, b, c)` with `(a, b) ≠ (0, 0)`, at most `2` general lines vanish (roots of the
nonzero polynomial `c - a T - b T²`). -/
theorem general_vanish_card_le_two {k : Type} [Field k] [CharZero k] [DecidableEq k] {a b c : k}
    (hab : a ≠ 0 ∨ b ≠ 0) :
    ((Finset.Icc (1 : ℕ) 13).filter (fun t : ℕ => c - (t : k) * a - (t : k) ^ 2 * b = 0)).card ≤ 2 := by
  let q : Polynomial k :=
    Polynomial.C c - Polynomial.C a * Polynomial.X - Polynomial.C b * Polynomial.X ^ 2
  have hq_ne : q ≠ 0 := by
    intro hz
    rcases hab with ha | hb
    · have := congrArg (fun p : Polynomial k => p.coeff 1) hz
      simp [q, Polynomial.coeff_X_pow] at this
      exact ha this
    · have := congrArg (fun p : Polynomial k => p.coeff 2) hz
      simp [q, Polynomial.coeff_X_pow] at this
      exact hb this
  have hq_deg : q.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  let S : Finset ℕ := (Finset.Icc (1 : ℕ) 13).filter (fun t : ℕ => c - (t : k) * a - (t : k) ^ 2 * b = 0)
  have hsub : S.image (fun t : ℕ => (t : k)) ⊆ q.roots.toFinset := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    have h0 := (Finset.mem_filter.mp ht).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot]
    simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    linear_combination h0
  calc S.card
      = (S.image (fun t : ℕ => (t : k))).card :=
        (Finset.card_image_of_injective S Nat.cast_injective).symm
    _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ q.roots.card := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := Polynomial.card_roots' q
    _ ≤ 2 := hq_deg

/-- **No triple concurrency involving an origin line and two general lines**:
for `j ∈ {0..4}` and distinct `t₁, t₂ ∈ {1..13}`, the three lines never share a point with
`(a, b) ≠ (0, 0)`. -/
theorem no_origin_general_triple {k : Type} [Field k] [CharZero k] {a b c : k}
    (hab : a ≠ 0 ∨ b ≠ 0) {j t₁ t₂ : ℕ} (ht₁ : t₁ ∈ Finset.Icc (1 : ℕ) 13) (ht₂ : t₂ ∈ Finset.Icc (1 : ℕ) 13)
    (hne : t₁ ≠ t₂)
    (hj0 : a - (j : k) * b = 0)
    (h1 : c - (t₁ : k) * a - (t₁ : k) ^ 2 * b = 0)
    (h2 : c - (t₂ : k) * a - (t₂ : k) ^ 2 * b = 0) :
    False := by
  have hb : b ≠ 0 := by
    intro hb0; subst hb0; simp at hj0; exact hab.resolve_right (by simp) hj0
  have ha : a = (j : k) * b := sub_eq_zero.mp hj0
  have hfac : ((t₁ : k) - (t₂ : k)) * ((j : k) + (t₁ : k) + (t₂ : k)) * b = 0 := by
    rw [ha] at h1 h2
    linear_combination h2 - h1
  have h12 := (mul_eq_zero.mp hfac).resolve_right hb
  rcases mul_eq_zero.mp h12 with ht | hsum
  · exact hne (Nat.cast_injective (sub_eq_zero.mp ht))
  · have ht1_pos : 1 ≤ t₁ := (Finset.mem_Icc.mp ht₁).1
    have ht2_pos : 1 ≤ t₂ := (Finset.mem_Icc.mp ht₂).1
    have hpos : (j + t₁ + t₂ : ℕ) ≠ 0 := by omega
    have hcast : ((j + t₁ + t₂ : ℕ) : k) = 0 := by push_cast; exact hsum
    exact hpos (Nat.cast_eq_zero.mp hcast)

/-! ## 4. From `mvTaylor_coeff` to non-vanishing Hasse derivatives -/

/-- Evaluation along the affine line `u ↦ a + u • v` as a univariate polynomial in `k[u]`. -/
def lineEval {σ k : Type*} [CommRing k] (a v : σ → k) : MvPolynomial σ k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X)

theorem lineEval_eq_comp_mvTaylor {σ k : Type*} [CommRing k] (a v : σ → k)
    (p : MvPolynomial σ k) :
    lineEval a v p =
      MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (v i) * Polynomial.X)
        (mvTaylor a p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [lineEval, mvTaylor]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ihp =>
    have hX : lineEval a v (MvPolynomial.X i) =
        MvPolynomial.eval₂Hom Polynomial.C (fun j => Polynomial.C (v j) * Polynomial.X)
          (mvTaylor a (MvPolynomial.X i)) := by
      simp only [lineEval, mvTaylor, MvPolynomial.aeval_X, map_add,
        MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
      ring
    rw [map_mul, map_mul, ihp, hX, ← map_mul]

/-- **Multiplicity criterion via `mvHasseDeriv`**: if `X ^ r ∤ lineEval a v p` in `k[X]`, then
some Hasse derivative `mvHasseDeriv α p` of degree `< r` does NOT vanish at `a`. -/
theorem exists_mvHasseDeriv_ne_zero_of_not_dvd_line {σ k : Type*} [CommRing k]
    (a v : σ → k) (p : MvPolynomial σ k) (r : ℕ)
    (hndvd : ¬ Polynomial.X ^ r ∣ lineEval a v p) :
    ∃ α : σ →₀ ℕ, α.degree < r ∧ MvPolynomial.eval a (mvHasseDeriv α p) ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hndvd
  rw [lineEval_eq_comp_mvTaylor]
  have hsum : mvTaylor a p =
      ∑ α ∈ (mvTaylor a p).support, MvPolynomial.monomial α ((mvTaylor a p).coeff α) :=
    MvPolynomial.as_sum (mvTaylor a p)
  rw [hsum, map_sum]
  refine Finset.dvd_sum fun α hα => ?_
  have hge : r ≤ α.degree := by
    by_contra hlt
    push_neg at hlt
    have hc : (mvTaylor a p).coeff α = 0 := by
      rw [mvTaylor_coeff]
      exact hall α hlt
    exact MvPolynomial.mem_support_iff.mp hα hc
  simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  have hprod_dvd : Polynomial.X ^ α.degree ∣
      α.prod (fun i n => (Polynomial.C (v i) * Polynomial.X) ^ n) := by
    have hdeg : α.degree = ∑ i ∈ α.support, α i := by
      rw [Finsupp.degree_eq_weight_one, weight_one_eq_sum]
    rw [Finsupp.prod, hdeg]
    have heq : (∏ i ∈ α.support, (Polynomial.C (v i) * Polynomial.X) ^ α i) =
        (∏ i ∈ α.support, Polynomial.C (v i) ^ α i) *
          (∏ i ∈ α.support, Polynomial.X ^ α i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => mul_pow _ _ _
    rw [heq, Finset.prod_pow_eq_pow_sum]
    exact ⟨∏ i ∈ α.support, Polynomial.C (v i) ^ α i, mul_comm _ _⟩
  exact dvd_mul_of_dvd_right ((pow_dvd_pow Polynomial.X hge).trans hprod_dvd) _

/-- If `lineEval a v L = C (v_L) * X` with `v_L ≠ 0`, then `X ∣` holds; if `L(a) ≠ 0`,
`¬ X ∣ lineEval a v L`. Thus a product of linear factors with `c` vanishing at `a` and `L(v) ≠ 0`
for every vanishing factor is NOT divisible by `X ^ (c + 1)`. -/
set_option maxHeartbeats 400000 in
private theorem not_dvd_X_pow_prod_linear {ι k : Type*} [Field k] [DecidableEq k]
    (s : Finset ι) (c0 d0 : ι → k)
    (hv : ∀ i ∈ s, c0 i = 0 → d0 i ≠ 0) :
    ¬ Polynomial.X ^ ((s.filter (fun i => c0 i = 0)).card + 1) ∣
      ∏ i ∈ s, (Polynomial.C (c0 i) + Polynomial.C (d0 i) * Polynomial.X) := by
  let s0 := s.filter (fun i => c0 i = 0)
  let s1 := s.filter (fun i => c0 i ≠ 0)
  let n := s0.card
  have hsplit : (∏ i ∈ s, (Polynomial.C (c0 i) + Polynomial.C (d0 i) * Polynomial.X)) =
      Polynomial.X ^ n *
        ((∏ i ∈ s0, Polynomial.C (d0 i)) *
         (∏ i ∈ s1, (Polynomial.C (c0 i) + Polynomial.C (d0 i) * Polynomial.X))) := by
    have hp := (Finset.prod_filter_mul_prod_filter_not s (fun i => c0 i = 0)
      (fun i => Polynomial.C (c0 i) + Polynomial.C (d0 i) * Polynomial.X)).symm
    have hz : (∏ i ∈ s0, (Polynomial.C (c0 i) + Polynomial.C (d0 i) * Polynomial.X)) =
        Polynomial.X ^ n * ∏ i ∈ s0, Polynomial.C (d0 i) := by
      have hcongr : (∏ i ∈ s0, (Polynomial.C (c0 i) + Polynomial.C (d0 i) * Polynomial.X)) =
          ∏ i ∈ s0, ((Polynomial.X : Polynomial k) * Polynomial.C (d0 i)) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.mp hi).2, map_zero, zero_add, mul_comm]
      rw [hcongr, Finset.prod_mul_distrib]
      have hpow : (∏ _i ∈ s0, (Polynomial.X : Polynomial k)) = Polynomial.X ^ n :=
        Finset.prod_const Polynomial.X
      rw [hpow]
    calc (∏ i ∈ s, (Polynomial.C (c0 i) + Polynomial.C (d0 i) * Polynomial.X))
        = (∏ i ∈ s0, (Polynomial.C (c0 i) + Polynomial.C (d0 i) * Polynomial.X)) *
          (∏ i ∈ s1, (Polynomial.C (c0 i) + Polynomial.C (d0 i) * Polynomial.X)) := hp
      _ = (Polynomial.X ^ n * ∏ i ∈ s0, Polynomial.C (d0 i)) *
          (∏ i ∈ s1, (Polynomial.C (c0 i) + Polynomial.C (d0 i) * Polynomial.X)) := by rw [hz]
      _ = Polynomial.X ^ n *
          ((∏ i ∈ s0, Polynomial.C (d0 i)) *
           (∏ i ∈ s1, (Polynomial.C (c0 i) + Polynomial.C (d0 i) * Polynomial.X))) := mul_assoc _ _ _
  intro hdvd
  rw [hsplit, pow_succ] at hdvd
  have hX : Polynomial.X ∣
      ((∏ i ∈ s0, Polynomial.C (d0 i)) *
       (∏ i ∈ s1,
          (Polynomial.C (c0 i) + Polynomial.C (d0 i) * Polynomial.X))) :=
    (mul_dvd_mul_iff_left (pow_ne_zero n Polynomial.X_ne_zero)).mp hdvd
  obtain ⟨q, hq⟩ := hX
  have he0 := congrArg (Polynomial.eval (0 : k)) hq
  rw [Polynomial.eval_mul, Polynomial.eval_X, zero_mul,
    Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod] at he0
  have h1 : ∏ i ∈ s0, (Polynomial.C (d0 i)).eval 0 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    simp only [Polynomial.eval_C]
    exact hv i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  have h2 : ∏ i ∈ s1,
      (Polynomial.C (c0 i) + Polynomial.C (d0 i) * Polynomial.X).eval 0 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, mul_zero, add_zero]
    exact (Finset.mem_filter.mp hi).2
  exact mul_ne_zero h1 h2 he0

/-- Unified evaluation of `lineEval` on `globalAttainingG`. -/
private theorem lineEval_globalAttainingG {k : Type} [CommRing k] (a b c vx vy vz : k) :
    lineEval (pt3 a b c) (pt3 vx vy vz) (globalAttainingG k) =
      (∏ j ∈ (Finset.range 5 : Finset ℕ),
        (Polynomial.C (a - (j : k) * b) + Polynomial.C (vx - (j : k) * vy) * Polynomial.X)) *
      (∏ t ∈ (Finset.Icc (1 : ℕ) 13 : Finset ℕ),
        (Polynomial.C (c - (t : k) * a - (t : k) ^ 2 * b) +
          Polynomial.C (vz - (t : k) * vx - (t : k) ^ 2 * vy) * Polynomial.X)) := by
  rw [globalAttainingG, map_mul, originProd, generalProd, map_prod, map_prod]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    simp only [originLine, xVar, yVar, lineEval, pt3, map_sub, map_mul,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
    ring
  · apply Finset.prod_congr rfl
    intro t _
    simp only [generalLine, xVar, yVar, zVar, lineEval, pt3, map_sub, map_mul,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
    ring

/-! ## 5. Exact multiplicity `5` at `[0 : 0 : 1]`, `≤ 2` elsewhere, global `(4, 6)`-minimality -/

/-- At `[0 : 0 : 1]`, every Hasse derivative of `globalAttainingG k` of order `< 5` vanishes. -/
theorem origin_mvHasseDeriv_eq_zero_of_lt_five (k : Type) [Field k]
    (α : P2Idx →₀ ℕ) (hα : α.degree < 5) :
    MvPolynomial.eval (pt3 (0 : k) 0 1) (mvHasseDeriv α (globalAttainingG k)) = 0 := by
  rw [← mvTaylor_coeff]
  have hshift : mvTaylor (pt3 (0 : k) 0 1) (globalAttainingG k) =
      (originProd k) * mvTaylor (pt3 (0 : k) 0 1) (generalProd k) := by
    rw [globalAttainingG, map_mul]
    congr 1
    rw [originProd, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [originLine, xVar, yVar, mvTaylor, pt3]
  rw [hshift]
  have hO_deg : ∀ β ∈ (originProd k).support, 5 ≤ β.degree := by
    intro β hβ
    have hsum := (originProd_isHomogeneous k) (MvPolynomial.mem_support_iff.mp hβ)
    rw [Finsupp.degree_eq_weight_one, weight_one_eq_sum]
    have h5 : ∑ i ∈ β.support, β i = 5 := (weight_one_eq_sum β).symm.trans hsum
    omega
  -- Write as sum of products of monomials; every term has degree ≥ 5 > α.degree
  rw [MvPolynomial.as_sum (originProd k), Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun β hβ => ?_
  have hβ5 : 5 ≤ β.degree := hO_deg β hβ
  rw [MvPolynomial.coeff_monomial_mul']
  split_ifs with hle
  · have hdeg_le : β.degree ≤ α.degree := by
      rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
      exact Finset.sum_le_sum fun i _ => hle i
    omega
  · rfl

/-- At `[0 : 0 : 1]`, some Hasse derivative of `globalAttainingG k` of order `< 6` is nonzero
(so exact multiplicity at `[0 : 0 : 1]` is `5`). -/
theorem origin_exists_mvHasseDeriv_lt_six_ne_zero (k : Type) [Field k] :
    ∃ α : P2Idx →₀ ℕ, α.degree < 6 ∧
      MvPolynomial.eval (pt3 (0 : k) 0 1) (mvHasseDeriv α (globalAttainingG k)) ≠ 0 := by
  classical
  refine exists_mvHasseDeriv_ne_zero_of_not_dvd_line (pt3 (0 : k) 0 1) (pt3 (1 : k) 0 0)
    (globalAttainingG k) 6 ?_
  rw [lineEval_globalAttainingG]
  have hG_ndvd : ¬ Polynomial.X ∣
      ∏ t ∈ Finset.Icc (1 : ℕ) 13,
        (Polynomial.C ((1 : k) - (t : k) * 0 - (t : k) ^ 2 * 0) +
          Polynomial.C ((0 : k) - (t : k) * 1 - (t : k) ^ 2 * 0) * Polynomial.X) := by
    rintro ⟨q, hq⟩
    have he0 := congrArg (Polynomial.eval (0 : k)) hq
    rw [Polynomial.eval_mul, Polynomial.eval_X, zero_mul, Polynomial.eval_prod] at he0
    refine Finset.prod_ne_zero_iff.mpr (fun t _ => by simp) he0
  have hO_ndvd : ¬ Polynomial.X ^ 6 ∣
      ∏ j ∈ Finset.range 5,
        (Polynomial.C ((0 : k) - (j : k) * 0) +
          Polynomial.C ((1 : k) - (j : k) * 0) * Polynomial.X) := by
    have h := not_dvd_X_pow_prod_linear (Finset.range 5)
      (fun j : ℕ => (0 : k) - (j : k) * 0) (fun j : ℕ => (1 : k) - (j : k) * 0)
      (fun j _ _ => by simp)
    have hcard : ((Finset.range 5).filter (fun j : ℕ => (0 : k) - (j : k) * 0 = 0)).card = 5 := by
      have : (Finset.range 5).filter (fun j : ℕ => (0 : k) - (j : k) * 0 = 0) = Finset.range 5 :=
        Finset.filter_true_of_mem (fun j _ => by simp)
      rw [this, Finset.card_range]
    rwa [hcard] at h
  intro hdvd
  have hcop : IsCoprime (Polynomial.X ^ 6 : Polynomial k)
      (∏ t ∈ Finset.Icc (1 : ℕ) 13,
        (Polynomial.C ((1 : k) - (t : k) * 0 - (t : k) ^ 2 * 0) +
          Polynomial.C ((0 : k) - (t : k) * 1 - (t : k) ^ 2 * 0) * Polynomial.X)) := by
    refine IsCoprime.pow_left ?_
    have hX_irr : Irreducible (Polynomial.X : Polynomial k) := Polynomial.irreducible_X
    exact (hX_irr.coprime_iff_not_dvd).mpr hG_ndvd
  exact hO_ndvd (hcop.dvd_of_dvd_mul_right hdvd)

/-- **Multiplicity `≤ 2` away from `[0 : 0 : 1]`**: for every `(a, b, c) ∈ k³` with
`(a, b) ≠ (0, 0)`, some Hasse derivative of `globalAttainingG k` of order `< 3` is nonzero. -/
theorem away_from_origin_exists_mvHasseDeriv_lt_three_ne_zero {k : Type} [Field k] [CharZero k]
    {a b c : k} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ α : P2Idx →₀ ℕ, α.degree < 3 ∧
      MvPolynomial.eval (pt3 a b c) (mvHasseDeriv α (globalAttainingG k)) ≠ 0 := by
  classical
  let S_O : Finset ℕ := (Finset.range 5).filter (fun j : ℕ => a - (j : k) * b = 0)
  let S_G : Finset ℕ := (Finset.Icc (1 : ℕ) 13).filter (fun t : ℕ => c - (t : k) * a - (t : k) ^ 2 * b = 0)
  have hSO_le : S_O.card ≤ 1 := origin_vanish_card_le_one (c := c) hab
  have hSG_le : S_G.card ≤ 2 := general_vanish_card_le_two hab
  -- Choose direction `v` avoiding ALL vanishing factors (at most 2!).
  have ⟨vx, vy, vz, hvO, hvG⟩ :
      ∃ vx vy vz : k,
        (∀ j ∈ S_O, vx - (j : k) * vy ≠ 0) ∧
        (∀ t ∈ S_G, vz - (t : k) * vx - (t : k) ^ 2 * vy ≠ 0) := by
    by_cases hO0 : S_O.card = 0
    · refine ⟨0, 0, 1, ?_, ?_⟩
      · intro j hj; exact absurd (Finset.card_pos.mpr ⟨j, hj⟩) (by omega)
      · intro t _; simp
    · have hO1 : S_O.card = 1 := by omega
      obtain ⟨j0, hj0_eq⟩ := Finset.card_eq_one.mp hO1
      have hj0_mem : j0 ∈ S_O := by rw [hj0_eq]; simp
      have hj0_val : a - (j0 : k) * b = 0 := (Finset.mem_filter.mp hj0_mem).2
      have hSG_le1 : S_G.card ≤ 1 := by
        by_contra hgt
        have hge2 : 1 < S_G.card := by omega
        obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := Finset.one_lt_card.mp hge2
        exact no_origin_general_triple hab (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₂).1
          hne hj0_val (Finset.mem_filter.mp ht₁).2 (Finset.mem_filter.mp ht₂).2
      by_cases hG0 : S_G.card = 0
      · refine ⟨1, 0, 0, ?_, ?_⟩
        · intro j _; simp
        · intro t ht; exact absurd (Finset.card_pos.mpr ⟨t, ht⟩) (by omega)
      · have hG1 : S_G.card = 1 := by omega
        obtain ⟨t0, ht0_eq⟩ := Finset.card_eq_one.mp hG1
        refine ⟨1, 0, (t0 : k) + 1, ?_, ?_⟩
        · intro j _; simp
        · intro t ht
          have ht_eq : t = t0 := by
            rw [ht0_eq] at ht; exact Finset.mem_singleton.mp ht
          subst ht_eq; simp
  have hsum_le : S_O.card + S_G.card ≤ 2 := by
    by_cases hO0 : S_O.card = 0
    · omega
    · have hO1 : S_O.card = 1 := by omega
      obtain ⟨j0, hj0_eq⟩ := Finset.card_eq_one.mp hO1
      have hj0_val : a - (j0 : k) * b = 0 :=
        (Finset.mem_filter.mp (by rw [hj0_eq]; simp : j0 ∈ S_O)).2
      have hSG_le1 : S_G.card ≤ 1 := by
        by_contra hgt
        obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S_G.card)
        exact no_origin_general_triple hab (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₂).1
          hne hj0_val (Finset.mem_filter.mp ht₁).2 (Finset.mem_filter.mp ht₂).2
      omega
  refine exists_mvHasseDeriv_ne_zero_of_not_dvd_line (pt3 a b c) (pt3 vx vy vz)
    (globalAttainingG k) 3 ?_
  rw [lineEval_globalAttainingG]
  have hcard : S_O.card + S_G.card + 1 ≤ 3 := by omega
  intro hdvd
  let sO : Finset (ℕ ⊕ ℕ) := (Finset.range 5).image Sum.inl
  let sG : Finset (ℕ ⊕ ℕ) := (Finset.Icc (1 : ℕ) 13).image Sum.inr
  let s : Finset (ℕ ⊕ ℕ) := sO ∪ sG
  have hdisj : Disjoint sO sG := by
    refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨t, _, heq⟩ := Finset.mem_image.mp h2
    cases heq
  let c0 : ℕ ⊕ ℕ → k := Sum.elim (fun j => a - (j : k) * b)
    (fun t => c - (t : k) * a - (t : k) ^ 2 * b)
  let d0 : ℕ ⊕ ℕ → k := Sum.elim (fun j => vx - (j : k) * vy)
    (fun t => vz - (t : k) * vx - (t : k) ^ 2 * vy)
  have hnd := not_dvd_X_pow_prod_linear s c0 d0 (by
    intro i hi hci
    rcases Finset.mem_union.mp hi with h1 | h2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h1
      exact hvO j (Finset.mem_filter.mpr ⟨hj, by simpa [c0] using hci⟩)
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h2
      exact hvG t (Finset.mem_filter.mpr ⟨ht, by simpa [c0] using hci⟩))
  have hprod_eq :
      (∏ i ∈ s, (Polynomial.C (c0 i) + Polynomial.C (d0 i) * Polynomial.X)) =
      (∏ j ∈ Finset.range 5,
        (Polynomial.C (a - (j : k) * b) + Polynomial.C (vx - (j : k) * vy) * Polynomial.X)) *
      (∏ t ∈ Finset.Icc (1 : ℕ) 13,
        (Polynomial.C (c - (t : k) * a - (t : k) ^ 2 * b) +
          Polynomial.C (vz - (t : k) * vx - (t : k) ^ 2 * vy) * Polynomial.X)) := by
    rw [show s = sO ∪ sG from rfl, Finset.prod_union hdisj,
      Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h),
      Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj h)]
    rfl
  have hfilt_card : (s.filter (fun i => c0 i = 0)).card = S_O.card + S_G.card := by
    rw [show s = sO ∪ sG from rfl, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    congr 1
    · rw [Finset.filter_image, Finset.card_image_of_injective _ Sum.inl_injective]; rfl
    · rw [Finset.filter_image, Finset.card_image_of_injective _ Sum.inr_injective]; rfl
  rw [hfilt_card, hprod_eq] at hnd
  exact hnd ((pow_dvd_pow Polynomial.X hcard).trans hdvd)

/-- **Global `(4, 6)`-minimality at every `k`-point of `ℙ²_k`**: for every field `k` of
characteristic `0` (e.g. `ℂ` or `ℚ`) and every nonzero `(a, b, c) ∈ k³`, some Hasse derivative of
`globalAttainingG k` of order `< 6` does NOT vanish at `(a, b, c)`. -/
theorem globalAttainingG_pointwise_minimal (k : Type) [Field k] [CharZero k]
    {a b c : k} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ α : P2Idx →₀ ℕ, α.degree < 6 ∧
      MvPolynomial.eval (pt3 a b c) (mvHasseDeriv α (globalAttainingG k)) ≠ 0 := by
  by_cases hab : a ≠ 0 ∨ b ≠ 0
  · obtain ⟨α, hα, hval⟩ := away_from_origin_exists_mvHasseDeriv_lt_three_ne_zero (c := c) hab
    exact ⟨α, by omega, hval⟩
  · push Not at hab
    rcases hab with ⟨rfl, rfl⟩
    have hc : c ≠ 0 := by rcases hne with h | h | h <;> simp_all
    obtain ⟨α, hα, hval⟩ := origin_exists_mvHasseDeriv_lt_six_ne_zero k
    refine ⟨α, hα, ?_⟩
    have hhom := mvHasseDeriv_isHomogeneous α (globalAttainingG_isHomogeneous k) (by omega : α.degree ≤ 18)
    have hscale : pt3 (0 : k) 0 c = fun i => c * pt3 (0 : k) 0 1 i := by
      ext i; match i with | ⟨⟨0, _⟩⟩ => simp [pt3] | ⟨⟨1, _⟩⟩ => simp [pt3] | ⟨⟨2, _⟩⟩ => simp [pt3]
    rw [hscale]
    have heval_smul : ∀ (q : MvPolynomial P2Idx k) (m : ℕ), q.IsHomogeneous m →
        MvPolynomial.eval (fun i => c * pt3 (0 : k) 0 1 i) q =
          c ^ m * MvPolynomial.eval (pt3 (0 : k) 0 1) q := by
      intro q m hq
      rw [q.as_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β hβ => ?_
      have hβm : ∑ i ∈ β.support, β i = m :=
        (weight_one_eq_sum β).symm.trans (hq (MvPolynomial.mem_support_iff.mp hβ))
      simp only [MvPolynomial.eval_monomial, Finsupp.prod]
      have hprod : (∏ i ∈ β.support, (c * pt3 (0 : k) 0 1 i) ^ β i) =
          c ^ m * ∏ i ∈ β.support, pt3 (0 : k) 0 1 i ^ β i := by
        rw [← hβm, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => mul_pow _ _ _
      rw [hprod]; ring
    rw [heval_smul _ (18 - α.degree) hhom]
    exact mul_ne_zero (pow_ne_zero _ hc) hval

end BirkarProblem6.StringTheory.Cy3Delta3Global

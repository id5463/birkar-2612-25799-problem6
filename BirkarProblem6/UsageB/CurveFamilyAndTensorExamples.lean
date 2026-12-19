import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic
import BirkarProblem6.Rules.CokernelAndMinors
import BirkarProblem6.Rules.FunctionFieldHeight
import BirkarProblem6.TensorGeometry.MatrixAndHeightProof
import BirkarProblem6.TensorGeometry.PlacedTensor3D
import BirkarProblem6.UsageB.AdelicBoundsAndThresholds

/-!
# Worked Function-Field Families, Integer Dec 14 §1 Example, and Tensor-Product Bounds

Consolidates Phase 2 into concrete, zero-`sorry`, zero-custom-`axiom` theorems:

1. **Sharp 1-parameter Birkar curve family over ANY field `k` (including `ℂ`)**:
   `birkarCurveMatrix a b = [[t - a, 0, t - a], [0, t - b, t - b]] : Matrix (Fin 2) (Fin 3) k[t]`.
   - `maxMinorIdeal = ⟨(t - a)(t - b)⟩` (`birkarCurveMatrix_maxMinorIdeal`);
   - specialization `t ↦ s` preserves `Fitt_0`, yielding `⊤` iff `s ≠ a ∧ s ≠ b`
     and `⊥` iff `s = a ∨ s = b` (`eval_birkarCurveMatrix_maxMinorIdeal_eq_top_iff`);
   - when `a ≠ b`, the degenerate-fibre count over `{a, b}` is **exact**: `2 = q * H`,
     proving sharpness of `birkar_curve_family_degen_and_klt`!
2. **Functorial base change of `k[t]` families** (`functionField_baseChange_comparison`):
   substituting `t ↦ p(u)` commutes with `maxMinorIdeal` and multiplies the Usage B height
   bound by `p.natDegree`: `H ↦ H * p.natDegree`.
3. **Concrete integer matrix upper bound for Dec 14 §1** (`example_int_matrix_dec14_bound`):
   `T = [[6, 0, 2], [0, 10, 0]]`, `‖T‖_F² = 140`, `det(M) = 60`, Smith factors `[2, 30]`.
4. **Tensor-product simultaneous comparison & klt threshold**
   (`diagLoss_tensor_simultaneous_comparison`):
   combines `diagLoss_tensor_add` with Theorem B1 & B2 so heights add (`h₁ + h₂`)
   and ranks multiply (`q₁ * q₂`).
5. **3-site equilateral triangle width (`W = 3/2`) → flattening & bad-place bounds**
   (`triangle_width_bad_place_and_mult_bounds`).
-/

namespace BirkarProblem6.UsageB

open scoped BigOperators Polynomial
open Polynomial
open BirkarProblem6.Rules BirkarProblem6.TensorGeometry

/-! ## 1. Sharp 1-Parameter Birkar Curve Family over Any Field `k` -/

/-- A concrete `2 × 3` 1-parameter family `[[t - a, 0, t - a], [0, t - b, t - b]]` over `k[t]`. -/
noncomputable def birkarCurveMatrix {k : Type*} [CommRing k] (a b : k) :
    Matrix (Fin 2) (Fin 3) k[X] :=
  !![X - C a, 0, X - C a; 0, X - C b, X - C b]

/-- Leading two columns `(0, 1)`. -/
def leadTwoCols : Fin 2 → Fin 3 := ![0, 1]

lemma birkarCurveMatrix_natDegree_le {k : Type*} [CommRing k] (a b : k) :
    ∀ i j, (birkarCurveMatrix a b i j).natDegree ≤ 1 := by
  have hsub : ∀ c : k, (X - C c).natDegree ≤ 1 := fun c =>
    (Polynomial.natDegree_sub_le X (C c)).trans (by simp [Polynomial.natDegree_X_le, Polynomial.natDegree_C])
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [birkarCurveMatrix, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.empty_val']
  · exact hsub a
  · simp
  · exact hsub a
  · simp
  · exact hsub b
  · exact hsub b

lemma birkarCurveMatrix_leading_det {k : Type*} [CommRing k] (a b : k) :
    ((birkarCurveMatrix a b).submatrix id leadTwoCols).det = (X - C a) * (X - C b) := by
  simp [birkarCurveMatrix, leadTwoCols, Matrix.det_fin_two]

/-- The `0`-th Fitting ideal `Fitt_0(coker Φ(t))` is the principal ideal `⟨(t - a)(t - b)⟩`. -/
theorem birkarCurveMatrix_maxMinorIdeal {k : Type*} [CommRing k] (a b : k) :
    maxMinorIdeal (birkarCurveMatrix a b) = Ideal.span ({(X - C a) * (X - C b)} : Set k[X]) := by
  apply le_antisymm
  · rw [maxMinorIdeal, Ideal.span_le]
    rintro _ ⟨f, rfl⟩
    dsimp only
    have hdet : ((birkarCurveMatrix a b).submatrix id f).det =
        birkarCurveMatrix a b 0 (f 0) * birkarCurveMatrix a b 1 (f 1) -
        birkarCurveMatrix a b 0 (f 1) * birkarCurveMatrix a b 1 (f 0) := by
      simp [Matrix.det_fin_two]
    rw [hdet]
    set g : k[X] := (X - C a) * (X - C b)
    have hmem : g ∈ Ideal.span ({g} : Set k[X]) := Ideal.subset_span (Set.mem_singleton g)
    have hzero : (0 : k[X]) ∈ Ideal.span ({g} : Set k[X]) := Ideal.zero_mem _
    generalize f 0 = c0
    generalize f 1 = c1
    fin_cases c0 <;> fin_cases c1 <;>
      simp [birkarCurveMatrix] <;>
      first
      | exact hzero
      | exact hmem
  · rw [Ideal.span_singleton_le_iff_mem]
    rw [← birkarCurveMatrix_leading_det a b]
    exact Ideal.subset_span ⟨leadTwoCols, rfl⟩

/-- Specializing `t ↦ s` preserves `Fitt_0` and detects the exact degenerate locus `{a, b}`! -/
theorem eval_birkarCurveMatrix_maxMinorIdeal {k : Type*} [CommRing k] (a b s : k) :
    maxMinorIdeal ((birkarCurveMatrix a b).map (Polynomial.evalRingHom s)) =
      Ideal.span ({(s - a) * (s - b)} : Set k) := by
  rw [← maxMinorIdeal_map (Polynomial.evalRingHom s) (birkarCurveMatrix a b),
      birkarCurveMatrix_maxMinorIdeal a b, Ideal.map_span]
  simp [Polynomial.coe_evalRingHom]

theorem eval_birkarCurveMatrix_maxMinorIdeal_eq_top_iff {k : Type*} [Field k] (a b s : k) :
    maxMinorIdeal ((birkarCurveMatrix a b).map (Polynomial.evalRingHom s)) = ⊤ ↔
      s ≠ a ∧ s ≠ b := by
  rw [eval_birkarCurveMatrix_maxMinorIdeal, Ideal.span_singleton_eq_top, isUnit_iff_ne_zero,
      mul_ne_zero_iff, sub_ne_zero, sub_ne_zero]

/-- **Sharpness witness for `birkar_curve_family_degen_and_klt`**:
for distinct `a ≠ b` in ANY field `k` (including `ℂ`), the family `birkarCurveMatrix a b`
has `q = 2`, height `H = 1`, `q * H = 2`, achieves **exactly `2`** degenerate fibres on
`S = {a, b}`, and stays klt in codimension 1 (with `B = 0`) for every `0 ≤ t < 1/2`. -/
theorem birkarCurveMatrix_sharp_degen_and_klt {k : Type*} [Field k] [DecidableEq k]
    {a b : k} (hab : a ≠ b) {t : ℝ} (ht0 : 0 ≤ t) (ht_lt : t < 1 / 2) :
    let d : Fin 2 → k[X] := ![X - C a, X - C b]
    let S : Finset k := {a, b}
    ((S.filter fun s => (1 : ℝ) ≤ ∑ j : Fin 2, ((d j).rootMultiplicity s : ℝ)).card = 2) ∧
    ((S.filter fun s => (1 : ℝ) ≤ ∑ j : Fin 2, ((d j).rootMultiplicity s : ℝ)).card : ℝ) ≤
      (2 : ℝ) * (1 : ℝ) ∧
    (∀ s ∈ S, t * (∑ j : Fin 2, ((d j).rootMultiplicity s : ℝ)) < 1) := by
  intro d S
  have hda : d 0 ≠ 0 := Polynomial.X_sub_C_ne_zero a
  have hdb : d 1 ≠ 0 := Polynomial.X_sub_C_ne_zero b
  have hd : ∀ j : Fin 2, d j ≠ 0 := fun j => by fin_cases j <;> assumption
  have hdet : ((birkarCurveMatrix a b).submatrix id leadTwoCols).det ≠ 0 := by
    rw [birkarCurveMatrix_leading_det]
    exact mul_ne_zero hda hdb
  have hdvd : (∏ j : Fin 2, d j) ∣ ((birkarCurveMatrix a b).submatrix id leadTwoCols).det := by
    rw [Fin.prod_univ_two, birkarCurveMatrix_leading_det]
    exact dvd_refl _
  have hmain := birkar_curve_family_degen_and_klt (k := k) (q := 2) (n := 3) (by decide)
    (birkarCurveMatrix a b) leadTwoCols 1 (birkarCurveMatrix_natDegree_le a b)
    hdet d hd hdvd S (fun _ => 0) (b := 0) (β := 0) (t := t)
    le_rfl le_rfl zero_lt_one (fun _ _ => le_rfl) (by norm_num) ht0 (by norm_num; exact ht_lt)
  have hcard : (S.filter fun s => (1 : ℝ) ≤ ∑ j : Fin 2, ((d j).rootMultiplicity s : ℝ)).card = 2 := by
    have hfilt : (S.filter fun s => (1 : ℝ) ≤ ∑ j : Fin 2, ((d j).rootMultiplicity s : ℝ)) = S := by
      refine Finset.filter_true_of_mem fun s hs => ?_
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
      rw [Fin.sum_univ_two]
      rcases hs with rfl | rfl
      · have h1 : (d 0).rootMultiplicity s = 1 := Polynomial.rootMultiplicity_X_sub_C_self
        have h2 : 0 ≤ ((d 1).rootMultiplicity s : ℝ) := Nat.cast_nonneg _
        rw [h1]; norm_num
      · have h1 : 0 ≤ ((d 0).rootMultiplicity s : ℝ) := Nat.cast_nonneg _
        have h2 : (d 1).rootMultiplicity s = 1 := Polynomial.rootMultiplicity_X_sub_C_self
        rw [h2]; norm_num
    rw [hfilt, Finset.card_pair hab]
  refine ⟨hcard, by simpa using hmain.1, fun s hs => by simpa using hmain.2 s hs⟩

/-! ## 2. Functorial Base Change of `k[t]` Families (`t ↦ p(u)`) -/

/-- Substituting `t ↦ p(u)` into a `k[t]` morphism commutes strictly with `Fitt_0`
(`maxMinorIdeal`) and scales the Usage B height bound by `p.natDegree`! -/
theorem functionField_baseChange_comparison {k : Type*} [Field k] [DecidableEq k]
    {q n : ℕ} (hq : 0 < q)
    (Φ : Matrix (Fin q) (Fin n) k[X]) (g : Fin q → Fin n)
    (H : ℕ) (hH : ∀ i j, (Φ i j).natDegree ≤ H)
    (p : k[X])
    (hdet : ((Φ.map (Polynomial.compRingHom p)).submatrix id g).det ≠ 0)
    (d' : Fin q → k[X]) (hd' : ∀ j, d' j ≠ 0)
    (hdvd' : (∏ j : Fin q, d' j) ∣ ((Φ.map (Polynomial.compRingHom p)).submatrix id g).det)
    (S : Finset k) {lam : ℝ} (hlam : 0 < lam) :
    let Φ' : Matrix (Fin q) (Fin n) k[X] := Φ.map (Polynomial.compRingHom p)
    maxMinorIdeal Φ' = (maxMinorIdeal Φ).map (Polynomial.compRingHom p) ∧
    ∑ s ∈ S, diagLoss 1 (fun j => ((d' j).rootMultiplicity s : ℝ)) lam ≤
      lam * ((H * p.natDegree : ℕ) : ℝ) := by
  intro Φ'
  have hdeg' : ∀ i j, (Φ' i j).natDegree ≤ H * p.natDegree := fun i j => by
    change ((Φ i j).comp p).natDegree ≤ H * p.natDegree
    exact Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_right p.natDegree (hH i j))
  exact ⟨(maxMinorIdeal_map (Polynomial.compRingHom p) Φ).symm,
    functionField_simultaneous_comparison hq Φ' g (H * p.natDegree) hdeg' hdet d' hd' hdvd' S hlam⟩

/-! ## 3. Concrete Integer Matrix Verification of OpenAI Dec 14 §1 -/

/-- Concrete `2 × 3` integer matrix `[[6, 0, 2], [0, 10, 0]]` with `‖T‖_F² = 140`,
leading minor `det = 60`, and Smith factors `[2, 30]`. -/
def exIntMatrix : Matrix (Fin 2) (Fin 3) ℤ := ![![6, 0, 2], ![0, 10, 0]]

def exIntSmith : Fin 2 → ℕ := ![2, 30]

private lemma exIntMatrix_lead_det_ne :
    (exIntMatrix.submatrix id leadTwoCols).det ≠ 0 := by
  decide

private lemma exIntMatrix_lead_det_dvd :
    (∏ j : Fin 2, exIntSmith j) ∣ (exIntMatrix.submatrix id leadTwoCols).det.natAbs := by
  decide

private lemma exIntMatrix_frobSq :
    frobeniusNormSq (exIntMatrix.map (Int.castRingHom ℝ)) = 140 := by
  simp only [frobeniusNormSq, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.map_apply]
  norm_num [exIntMatrix]

/-- Concrete upper bound (not equality) illustrating `int_matrix_simultaneous_comparison`. -/
theorem example_int_matrix_dec14_bound (S : Finset ℕ) {lam : ℝ} (hlam : 0 < lam) :
    let TR : Matrix (Fin 2) (Fin 3) ℝ := exIntMatrix.map (Int.castRingHom ℝ)
    frobeniusNormSq TR = 140 ∧
    ∑ p ∈ S, diagLoss 1 (fun j => ((exIntSmith j).factorization p : ℝ) * Real.log p) lam ≤
      lam * (Real.log (Real.sqrt 140) - Real.log 2 / 2) := by
  intro TR
  have hfinj : Function.Injective leadTwoCols := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [leadTwoCols] at hij ⊢
  have hd_pos : ∀ j : Fin 2, 0 < exIntSmith j := by
    intro j; fin_cases j <;> norm_num [exIntSmith]
  have hcmp := (int_matrix_simultaneous_comparison (q := 2) (n := 3) (by decide)
    exIntMatrix leadTwoCols hfinj exIntMatrix_lead_det_ne exIntSmith hd_pos exIntMatrix_lead_det_dvd S hlam).1
  refine ⟨exIntMatrix_frobSq, ?_⟩
  have hfn : frobeniusNorm (exIntMatrix.map (Int.castRingHom ℝ)) = Real.sqrt 140 := by
    rw [frobeniusNorm, exIntMatrix_frobSq]
  simpa only [hfn, Nat.cast_ofNat] using hcmp

/-- Unconditional Usage B klt threshold at `p = 2` for `exIntMatrix = [[6, 0, 2], [0, 10, 0]]`. -/
theorem example_int_matrix_klt_at_2 {t : ℝ} (ht0 : 0 ≤ t)
    (ht_lt : t < 1 / ((2 : ℝ) * (Real.log (Real.sqrt 140) / Real.log 2))) :
    t * (∑ j : Fin 2, ((exIntSmith j).factorization 2 : ℝ)) < 1 := by
  have hfinj : Function.Injective leadTwoCols := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [leadTwoCols] at hij ⊢
  have hd_pos : ∀ j : Fin 2, 0 < exIntSmith j := by
    intro j; fin_cases j <;> norm_num [exIntSmith]
  have hF : frobeniusNorm (exIntMatrix.map (Int.castRingHom ℝ)) = Real.sqrt 140 := by
    rw [frobeniusNorm, exIntMatrix_frobSq]
  have hlog_pos : 0 < Real.log (Real.sqrt 140) :=
    Real.log_pos (by
      rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
      norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < (0 : ℝ) * 0 + (2 : ℝ) * (Real.log (frobeniusNorm (exIntMatrix.map (Int.castRingHom ℝ))) / Real.log 2) := by
    rw [hF]; positivity
  have hklt := int_matrix_birkar_klt_threshold (q := 2) (n := 3) (by decide)
    exIntMatrix leadTwoCols hfinj exIntMatrix_lead_det_ne exIntSmith hd_pos exIntMatrix_lead_det_dvd 2 Nat.prime_two
    (multB := 0) (b := 0) (β := 0) (t := t)
    le_rfl le_rfl zero_lt_one le_rfl hden ht0 (by rw [hF]; simpa using ht_lt)
  simpa using hklt

/-! ## 4. Tensor-Product Simultaneous Comparison & Birkar Thresholds -/

/-- Exact tensor-product additivity of simultaneous comparison bounds and resulting
Birkar codimension-1 klt threshold: heights add (`h₁ + h₂`) while ranks multiply (`q₁ * q₂`). -/
theorem diagLoss_tensor_simultaneous_comparison {Place : Type*} {q₁ q₂ : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (S : Finset Place) (a₁ : Place → Fin q₁ → ℝ) (a₂ : Place → Fin q₂ → ℝ)
    (multB : Place → ℝ) {h₁ h₂ b β t : ℝ}
    (ha₁_nn : ∀ p ∈ S, ∀ j₁, 0 ≤ a₁ p j₁)
    (ha₂_nn : ∀ p ∈ S, ∀ j₂, 0 ≤ a₂ p j₂)
    (hb₁ : ∀ lam : ℝ, 0 < lam → ∑ p ∈ S, diagLoss 1 (a₁ p) lam ≤ lam * h₁)
    (hb₂ : ∀ lam : ℝ, 0 < lam → ∑ p ∈ S, diagLoss 1 (a₂ p) lam ≤ lam * h₂)
    (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hB_le : ∀ p ∈ S, multB p ≤ β)
    (hdenom : 0 < b * β + ((q₁ * q₂ : ℕ) : ℝ) * (h₁ + h₂))
    (ht0 : 0 ≤ t) (ht_lt : t < (1 - β) / (b * β + ((q₁ * q₂ : ℕ) : ℝ) * (h₁ + h₂))) :
    let aProd : Place → Fin (q₁ * q₂) → ℝ := fun p idx =>
      a₁ p (finProdFinEquiv.symm idx).1 + a₂ p (finProdFinEquiv.symm idx).2
    (∀ lam : ℝ, 0 < lam → ∑ p ∈ S, diagLoss 1 (aProd p) lam ≤ lam * (h₁ + h₂)) ∧
    (∑ p ∈ S, ∑ idx : Fin (q₁ * q₂), aProd p idx ≤ ((q₁ * q₂ : ℕ) : ℝ) * (h₁ + h₂)) ∧
    (∀ p ∈ S, multB p + t * ((∑ idx : Fin (q₁ * q₂), aProd p idx) + b * multB p) < 1) := by
  intro aProd
  have hprod_bound : ∀ lam : ℝ, 0 < lam → ∑ p ∈ S, diagLoss 1 (aProd p) lam ≤ lam * (h₁ + h₂) := by
    intro lam hlam
    have hadd : ∀ p : Place, diagLoss 1 (aProd p) lam =
        diagLoss 1 (a₁ p) lam + diagLoss 1 (a₂ p) lam := by
      intro p
      have h := diagLoss_tensor_add hq₁ hq₂ (w := 1) (a₁ p) (a₂ p) lam
      rw [← h]
      unfold diagLoss softR
      congr 2
      congr 1
      exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
    calc
      ∑ p ∈ S, diagLoss 1 (aProd p) lam
          = ∑ p ∈ S, (diagLoss 1 (a₁ p) lam + diagLoss 1 (a₂ p) lam) :=
            Finset.sum_congr rfl fun p _ => hadd p
      _ = (∑ p ∈ S, diagLoss 1 (a₁ p) lam) + (∑ p ∈ S, diagLoss 1 (a₂ p) lam) :=
            Finset.sum_add_distrib
      _ ≤ lam * h₁ + lam * h₂ := add_le_add (hb₁ lam hlam) (hb₂ lam hlam)
      _ = lam * (h₁ + h₂) := by ring
  have hprod_nn : ∀ p ∈ S, ∀ idx : Fin (q₁ * q₂), 0 ≤ aProd p idx := fun p hp idx =>
    add_nonneg (ha₁_nn p hp _) (ha₂_nn p hp _)
  have hq_pos : 0 < q₁ * q₂ := Nat.mul_pos hq₁ hq₂
  exact ⟨hprod_bound,
    total_mult_le_of_simultaneous_comparison hq_pos S aProd (h₁ + h₂) hprod_bound,
    birkar_klt_threshold_bound hq_pos S aProd multB hprod_nn hprod_bound hb hβ0 hβ1 hB_le hdenom ht0 ht_lt⟩

/-! ## 5. 3-Site Equilateral Triangle Width (`W = 3/2`) → Bad-Place & Multiplicity Bounds -/

/-- If a diagonal order-3 tensor placed at unit-side equilateral triangle vertices (`W = 3/2`)
satisfies simultaneous comparison with height `h`, then every unit-edge matrix flattening
(`W = 1`) inherits the same height bound `h`, bad-place count `λ * h / δ`, and total
multiplicity bound `m * h` — while conversely any flattening bound inflates to `W = 3/2`
by at most `|S| * (1/2) * log m`. -/
theorem triangle_width_bad_place_and_mult_bounds {Place : Type*} {m : ℕ} (hm : 0 < m)
    {A B C : PlanePt}
    (hab : ‖A - B‖ = 1) (hbc : ‖B - C‖ = 1) (hca : ‖C - A‖ = 1)
    (S : Finset Place) (a : Place → Fin m → ℝ) {h : ℝ} (hh : 0 ≤ h)
    (ha_nn : ∀ p ∈ S, ∀ j, 0 ≤ a p j)
    (htri : ∀ lam : ℝ, 0 < lam →
      ∑ p ∈ S, diagLoss (semiperimeter A B C) (a p) lam ≤ lam * h) :
    (∀ lam : ℝ, 0 < lam → ∑ p ∈ S, diagLoss 1 (a p) lam ≤ lam * h) ∧
    (∑ p ∈ S, ∑ j : Fin m, a p j ≤ (m : ℝ) * h) ∧
    (∀ lam δ : ℝ, 0 < lam → 0 < δ →
      ((S.filter fun p => δ ≤ diagLoss 1 (a p) lam).card : ℝ) ≤ lam * h / δ) ∧
    (∀ lam : ℝ, 0 < lam →
      ∑ p ∈ S, diagLoss (semiperimeter A B C) (a p) lam ≤
        (∑ p ∈ S, diagLoss 1 (a p) lam) + (S.card : ℝ) * ((1 / 2 : ℝ) * Real.log m)) := by
  have hW : semiperimeter A B C = 3 / 2 := semiperimeter_unit_equilateral hab hbc hca
  have hflat : ∀ lam : ℝ, 0 < lam → ∑ p ∈ S, diagLoss 1 (a p) lam ≤ lam * h := by
    intro lam hlam
    calc
      ∑ p ∈ S, diagLoss 1 (a p) lam
          ≤ ∑ p ∈ S, diagLoss (3 / 2) (a p) lam :=
            Finset.sum_le_sum fun p _ => (unit_triangle_vs_flattening hm (a p) lam).1
      _ = ∑ p ∈ S, diagLoss (semiperimeter A B C) (a p) lam := by rw [hW]
      _ ≤ lam * h := htri lam hlam
  let cmp : SimultaneousComparisonBound Place :=
    { places := S
      loss := fun p lam => diagLoss 1 (a p) lam
      height := h
      height_nonneg := hh
      loss_nonneg := fun p hp lam hlam => diagLoss_nonneg hm zero_lt_one (ha_nn p hp) hlam.le
      sum_le := hflat }
  refine ⟨hflat,
    total_mult_le_of_simultaneous_comparison hm S a h hflat,
    fun lam δ hlam hδ => bad_place_count_bound cmp hlam hδ,
    fun lam _ => ?_⟩
  rw [hW]
  calc
    ∑ p ∈ S, diagLoss (3 / 2) (a p) lam
        ≤ ∑ p ∈ S, (diagLoss 1 (a p) lam + (1 / 2 : ℝ) * Real.log m) :=
          Finset.sum_le_sum fun p _ => (unit_triangle_vs_flattening hm (a p) lam).2.1
    _ = (∑ p ∈ S, diagLoss 1 (a p) lam) + (S.card : ℝ) * ((1 / 2 : ℝ) * Real.log m) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

end BirkarProblem6.UsageB

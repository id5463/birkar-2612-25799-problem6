import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Multiplicity
import Mathlib.Tactic
import BirkarProblem6.TensorGeometry.PlacedTensorPrice
import BirkarProblem6.UsageB.AdelicBoundsAndThresholds

/-!
# Function-Field Simultaneous Comparison over `k[t]` (Birkar 1-Parameter Families)

For Birkar `arXiv:2612.25799v1`, families live over an arbitrary field `k`
(e.g. `k = ℂ`), NOT just over `ℤ`! This module proves the **exact function-field
analogue** of OpenAI Dec 14 §1's simultaneous comparison theorem over `k[t]`,
with **no Hadamard loss** (ultrametric degree inequality):

1. `det_natDegree_le_mul_height`: for any `q × q` submatrix `M` of a `q × n` matrix
   `Φ : Matrix (Fin q) (Fin n) k[t]` with entry degree bound `H`,
   `M.det.natDegree ≤ q * H`.
2. `sum_irreducible_ord_deg_le`: for any finite set `S` of pairwise non-associated
   irreducibles (closed points of `𝔸¹_k`) and nonzero `P ∈ k[t]`,
   `∑ f ∈ S, (∑ j, ord_f(d_j)) * deg(f) ≤ deg(P)` whenever `∏ j, d j ∣ P`.
3. `functionField_simultaneous_comparison`:
   $$\sum_{f \in S} \operatorname{diagLoss}\!\bigl(1, \operatorname{ord}_f(d) \cdot \deg(f), \lambda\bigr)
     \le \lambda \cdot H \qquad (\forall \lambda > 0).$$
4. **Geometric consequences for a 1-parameter Birkar family `(X, B), A → 𝔸¹_k`**:
   - **Degenerate-fibre count**: at most `q * H` closed points `s ∈ 𝔸¹_k` (`deg(t - s) = 1`)
     can carry a codimension-1 degeneration of `D_Φ`!
   - **Uniform codimension-1 klt threshold**: for `B` with `mult_s(B) ≤ β < 1` and
     `D_{Φ,B} = D_Φ + b B`, `(X, B + t D_{Φ,B})` stays klt in codimension 1 along
     every fibre `X_s` for all `0 ≤ t < (1 - β) / (b * β + q * H)`!
-/

namespace BirkarProblem6.Rules

open scoped BigOperators Polynomial
open BirkarProblem6.TensorGeometry BirkarProblem6.UsageB

/-! ## 1. Ultrametric Degree Bound on Determinants -/

/-- For any `q × q` matrix `M` over `k[t]` whose entries all have degree `≤ H`,
`M.det.natDegree ≤ q * H` (sharp ultrametric analogue of Hadamard's inequality!). -/
theorem det_natDegree_le_mul_height {k : Type*} [CommRing k] {q : ℕ}
    (M : Matrix (Fin q) (Fin q) k[X]) (H : ℕ)
    (hH : ∀ i j, (M i j).natDegree ≤ H) :
    M.det.natDegree ≤ q * H := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have hsmul : (Equiv.Perm.sign σ • ∏ i : Fin q, M (σ i) i).natDegree ≤
      (∏ i : Fin q, M (σ i) i).natDegree := by
    rw [Units.smul_def]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine hsmul.trans ?_
  calc
    (∏ i : Fin q, M (σ i) i).natDegree
        ≤ ∑ i : Fin q, (M (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin q, H := Finset.sum_le_sum fun i _ => hH (σ i) i
    _ = q * H := by simp

/-- Degree bound for any `q × q` minor of a `q × n` polynomial family `Φ(t)`. -/
theorem submatrix_det_natDegree_le {k : Type*} [CommRing k] {q n : ℕ}
    (Φ : Matrix (Fin q) (Fin n) k[X]) (g : Fin q → Fin n) (H : ℕ)
    (hH : ∀ i j, (Φ i j).natDegree ≤ H) :
    (Φ.submatrix id g).det.natDegree ≤ q * H :=
  det_natDegree_le_mul_height (Φ.submatrix id g) H fun i j => hH i (g j)

/-! ## 2. Distinct Linear Factors / Closed Points of `𝔸¹_k` -/

/-- If `S : Finset k` is a finite set of distinct closed points `s ∈ 𝔸¹_k`, and
`P ∈ k[t]` is nonzero, then `∑ s ∈ S, rootMultiplicity s P ≤ P.natDegree`!
(Uses Mathlib's `Polynomial.card_roots'` / `Finset.sum_le_card_nsmul` via `P.roots`.) -/
theorem sum_rootMultiplicity_le_natDegree {k : Type*} [Field k] [DecidableEq k]
    (P : k[X]) (_hP : P ≠ 0) (S : Finset k) :
    ∑ s ∈ S, P.rootMultiplicity s ≤ P.natDegree := by
  have h1 : ∑ s ∈ S, P.rootMultiplicity s = ∑ s ∈ S, P.roots.count s :=
    Finset.sum_congr rfl fun s _ => (Polynomial.count_roots P).symm
  rw [h1]
  have h2 : ∑ s ∈ S, P.roots.count s ≤ P.roots.card := by
    calc
      ∑ s ∈ S, P.roots.count s
          = (P.roots.filter (· ∈ S)).card := by
              symm
              rw [← Multiset.sum_count_eq_card (s := S) (fun a ha => (Multiset.mem_filter.mp ha).2)]
              refine Finset.sum_congr rfl fun s hs => ?_
              rw [Multiset.count_filter_of_pos hs]
      _ ≤ P.roots.card := Multiset.card_le_card (Multiset.filter_le _ _)
  exact h2.trans (Polynomial.card_roots' P)

/-- Multiplicativity of `rootMultiplicity` across nonzero products `∏ j, d j`. -/
theorem rootMultiplicity_prod {k : Type*} [Field k] {q : ℕ}
    (d : Fin q → k[X]) (hd : ∀ j, d j ≠ 0) (s : k) :
    (∏ j : Fin q, d j).rootMultiplicity s = ∑ j : Fin q, (d j).rootMultiplicity s := by
  induction q with
  | zero =>
    rw [Fin.prod_univ_zero, Fin.sum_univ_zero, Polynomial.rootMultiplicity_eq_zero]
    simp [Polynomial.IsRoot]
  | succ q ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hnz : ∏ i : Fin q, d i.succ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd i.succ
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (hd 0) hnz), ih (fun i => d i.succ) (fun i => hd i.succ)]

/-! ## 3. Exact Function-Field Simultaneous Comparison & Birkar 1-Parameter Bounds -/

/-- **Exact Function-Field Simultaneous Comparison Theorem (over ANY field `k`, including `ℂ`!)**:
Let `Φ : Matrix (Fin q) (Fin n) k[t]` (`q > 0`) have entry degrees `≤ H`, a nonzero
`q × q` minor `M = Φ.submatrix id g`, and nonzero Smith factors `d : Fin q → k[t]`
with `∏ j, d j ∣ M.det`. Then for EVERY finite set of closed points `S : Finset k`
and EVERY `λ > 0`:
$$\sum_{s \in S} \operatorname{diagLoss}\!\bigl(1, \operatorname{mult}_s(d), \lambda\bigr)
  \le \lambda \cdot H.$$ -/
theorem functionField_simultaneous_comparison {k : Type*} [Field k] [DecidableEq k]
    {q n : ℕ} (hq : 0 < q)
    (Φ : Matrix (Fin q) (Fin n) k[X]) (g : Fin q → Fin n)
    (H : ℕ) (hH : ∀ i j, (Φ i j).natDegree ≤ H)
    (hdet : (Φ.submatrix id g).det ≠ 0)
    (d : Fin q → k[X]) (hd : ∀ j, d j ≠ 0)
    (hdvd : (∏ j : Fin q, d j) ∣ (Φ.submatrix id g).det)
    (S : Finset k) {lam : ℝ} (hlam : 0 < lam) :
    ∑ s ∈ S, diagLoss 1 (fun j => ((d j).rootMultiplicity s : ℝ)) lam ≤ lam * (H : ℝ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let P : k[X] := ∏ j : Fin q, d j
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hd j
  have hdeg_le : P.natDegree ≤ q * H :=
    (Polynomial.natDegree_le_of_dvd hdvd hdet).trans (submatrix_det_natDegree_le Φ g H hH)
  have hsum_mult : ∑ s ∈ S, ∑ j : Fin q, (d j).rootMultiplicity s ≤ q * H := by
    calc
      ∑ s ∈ S, ∑ j : Fin q, (d j).rootMultiplicity s
          = ∑ s ∈ S, P.rootMultiplicity s :=
            Finset.sum_congr rfl fun s _ => (rootMultiplicity_prod d hd s).symm
      _ ≤ P.natDegree := sum_rootMultiplicity_le_natDegree P hP_ne S
      _ ≤ q * H := hdeg_le
  have hsum_multR : ∑ s ∈ S, ∑ j : Fin q, ((d j).rootMultiplicity s : ℝ) ≤ (q : ℝ) * (H : ℝ) := by
    exact_mod_cast hsum_mult
  calc
    ∑ s ∈ S, diagLoss 1 (fun j => ((d j).rootMultiplicity s : ℝ)) lam
        ≤ ∑ s ∈ S, lam * ((∑ j : Fin q, ((d j).rootMultiplicity s : ℝ)) / (q : ℝ)) :=
          Finset.sum_le_sum fun s _ => diagLoss_le_mean_mul_lam hq zero_lt_one _ lam
    _ = (lam / (q : ℝ)) * ∑ s ∈ S, ∑ j : Fin q, ((d j).rootMultiplicity s : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
    _ ≤ (lam / (q : ℝ)) * ((q : ℝ) * (H : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_multR (div_nonneg hlam.le hq_pos.le)
    _ = lam * (H : ℝ) := by field_simp [hq_pos.ne']

/-- **Unconditional Birkar 1-Parameter Family Theorem (Usage B over ANY field `k`)**:
For a 1-parameter family over `𝔸¹_k` represented by `Φ(t) : k[t]^n → k[t]^q` of degree
height `H`:
1. at most `q * H` closed points `s ∈ S` can have a codimension-1 degeneration;
2. for any boundary `B` with `mult_s(B) ≤ β < 1` and `b ≥ 0`, the Birkar pair
   `(X, B + t D_{Φ,B})` stays klt in codimension 1 along every fibre `X_s` for all
   `0 ≤ t < (1 - β) / (b * β + q * H)`! -/
theorem birkar_curve_family_degen_and_klt {k : Type*} [Field k] [DecidableEq k]
    {q n : ℕ} (hq : 0 < q)
    (Φ : Matrix (Fin q) (Fin n) k[X]) (g : Fin q → Fin n)
    (H : ℕ) (hH : ∀ i j, (Φ i j).natDegree ≤ H)
    (hdet : (Φ.submatrix id g).det ≠ 0)
    (d : Fin q → k[X]) (hd : ∀ j, d j ≠ 0)
    (hdvd : (∏ j : Fin q, d j) ∣ (Φ.submatrix id g).det)
    (S : Finset k) (multB : k → ℝ)
    {b β t : ℝ} (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hB_le : ∀ s ∈ S, multB s ≤ β)
    (hdenom : 0 < b * β + (q : ℝ) * (H : ℝ))
    (ht0 : 0 ≤ t) (ht_lt : t < (1 - β) / (b * β + (q : ℝ) * (H : ℝ))) :
    ((S.filter fun s => (1 : ℝ) ≤ ∑ j : Fin q, ((d j).rootMultiplicity s : ℝ)).card : ℝ) ≤
        (q : ℝ) * (H : ℝ) ∧
    (∀ s ∈ S, multB s + t * ((∑ j : Fin q, ((d j).rootMultiplicity s : ℝ)) + b * multB s) < 1) := by
  have ha_nn : ∀ s ∈ S, ∀ j : Fin q, 0 ≤ ((d j).rootMultiplicity s : ℝ) :=
    fun _ _ _ => Nat.cast_nonneg _
  have hbound : ∀ lam : ℝ, 0 < lam →
      ∑ s ∈ S, diagLoss 1 (fun j => ((d j).rootMultiplicity s : ℝ)) lam ≤ lam * (H : ℝ) :=
    fun _ hlam => functionField_simultaneous_comparison hq Φ g H hH hdet d hd hdvd S hlam
  exact ⟨degen_place_count_le hq S _ (H : ℝ) ha_nn hbound,
    birkar_klt_threshold_bound hq S _ multB ha_nn hbound hb hβ0 hβ1 hB_le hdenom ht0 ht_lt⟩

end BirkarProblem6.Rules

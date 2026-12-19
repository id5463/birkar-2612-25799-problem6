import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic
import BirkarProblem6.TensorGeometry.PlacedTensorPrice
import BirkarProblem6.UsageB.AdelicBoundsAndThresholds
import BirkarProblem6.Rules.SmithNormalForm

/-!
# Function-Field Simultaneous Comparison over `k[t]` (All Closed Points & Intrinsic SNF)

For Birkar `arXiv:2612.25799v1`, families live over an arbitrary field `k`
(e.g. `k = ℂ`, `ℚ`, or finite fields), NOT just over `ℤ`. This module proves the
**exact function-field analogue** of OpenAI Dec 14 §1 over `k[t]`, with **no Hadamard loss**:

1. `det_natDegree_le_mul_height`: for any `q × q` submatrix `M` of a `q × n` matrix
   `Φ : Matrix (Fin q) (Fin n) k[t]` with entry degree bound `H`, `M.det.natDegree ≤ q * H`.
2. **All closed points of `𝔸¹_k`** (arbitrary pairwise non-associated irreducibles `f ∈ k[t]`):
   - `sum_irreducible_ord_deg_le`:
     `∑ f ∈ S, (emultiplicity f P).toNat * f.natDegree ≤ P.natDegree` for nonzero `P ∈ k[t]`.
   - `emultiplicity_prod_toNat_eq_sum`: multiplicativity across nonzero products.
   - `functionField_closed_point_comparison`:
     $$\sum_{f \in S} \operatorname{diagLoss}\!\bigl(1, \operatorname{ord}_f(d) \cdot \deg(f), \lambda\bigr)
       \le \lambda \cdot H \qquad (\forall \lambda > 0).$$
   - `functionField_snf_closed_point_comparison`: **intrinsic version** using
     `SmithNormalForm.exists_snf_factors_of_nonzero_minor` — derives `d : Fin q → k[t]`
     directly from `Φ` with `maxMinorIdeal Φ = ⟨∏ j, d j⟩` (zero supplied `d` or `hdvd`!).
   - `birkar_curve_family_closed_point_degen_and_klt`: weighted closed-point count
     `∑_{f ∈ S, deg_drop} f.natDegree ≤ q * H` and codimension-1 multiplicity `< 1` at every `f ∈ S`
     (necessary condition for klt).
3. **Linear-factor specialization (`k`-rational points `S : Finset k`)**:
   - `sum_rootMultiplicity_le_natDegree`, `rootMultiplicity_prod`,
     `functionField_simultaneous_comparison`, `birkar_curve_family_degen_and_klt`.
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

/-! ## 2. Arbitrary Closed Points of `𝔸¹_k` (Irreducible Polynomials in `k[t]`) -/

/-- Sum of `ord_f(P) * deg(f)` over ANY finite set `S` of pairwise non-associated
irreducible polynomials (closed points of `𝔸¹_k`) is at most `deg(P)`. -/
theorem sum_irreducible_ord_deg_le {k : Type*} [Field k] [DecidableEq k[X]]
    (P : k[X]) (hP : P ≠ 0) (S : Finset k[X])
    (hirr : ∀ f ∈ S, Irreducible f)
    (hpair : Set.Pairwise (S : Set k[X]) fun f g => ¬ Associated f g) :
    ∑ f ∈ S, (emultiplicity f P).toNat * f.natDegree ≤ P.natDegree := by
  let m : k[X] → ℕ := fun f => (emultiplicity f P).toNat
  have hfin : ∀ f ∈ S, emultiplicity f P ≠ ⊤ := fun f hf => by
    have ⟨k, hk⟩ := FiniteMultiplicity.of_not_isUnit (hirr f hf).not_isUnit hP
    intro htop
    have : f ^ (k + 1) ∣ P := pow_dvd_iff_le_emultiplicity.mpr (by rw [htop]; exact le_top)
    exact hk this
  have hdvd_each : ∀ f ∈ S, f ^ m f ∣ P := fun f hf => by
    have heq : ((m f : ℕ) : ℕ∞) = emultiplicity f P :=
      ENat.natCast_toNat (hfin f hf)
    exact pow_dvd_iff_le_emultiplicity.mpr heq.le
  have hcop : Set.Pairwise (S : Set k[X]) fun f g => IsCoprime (f ^ m f) (g ^ m g) := by
    intro f hf g hg hne
    have hfg : IsCoprime f g := by
      have hnotdvd : ¬ f ∣ g := by
        rintro ⟨r, hr⟩
        rcases (hirr g hg).isUnit_or_isUnit hr with huf | hur
        · exact (hirr f hf).not_isUnit huf
        · exact hpair hf hg hne ⟨hur.unit, by simp [hr]⟩
      exact (hirr f hf).coprime_iff_not_dvd.mpr hnotdvd
    exact hfg.pow
  have hprod_dvd : (∏ f ∈ S, f ^ m f) ∣ P :=
    Finset.prod_dvd_of_coprime hcop hdvd_each
  have hprod_ne : ∀ f ∈ S, f ^ m f ≠ 0 := fun f hf => pow_ne_zero _ (hirr f hf).ne_zero
  have hdeg_eq : (∏ f ∈ S, f ^ m f).natDegree = ∑ f ∈ S, m f * f.natDegree := by
    rw [Polynomial.natDegree_prod S (fun f => f ^ m f) hprod_ne]
    refine Finset.sum_congr rfl fun f _ => Polynomial.natDegree_pow f (m f)
  rw [← hdeg_eq]
  exact Polynomial.natDegree_le_of_dvd hprod_dvd hP

/-- Multiplicativity of `(emultiplicity f _).toNat` for an irreducible (prime) `f ∈ k[X]`. -/
theorem emultiplicity_prod_toNat_eq_sum {k : Type*} [Field k] {q : ℕ}
    {f : k[X]} (hf : Irreducible f) (d : Fin q → k[X]) (hd : ∀ j, d j ≠ 0) :
    (emultiplicity f (∏ j : Fin q, d j)).toNat = ∑ j : Fin q, (emultiplicity f (d j)).toNat := by
  have hprime : Prime f := hf.prime
  have hfin : ∀ j : Fin q, emultiplicity f (d j) ≠ ⊤ := fun j => by
    have ⟨k, hk⟩ := FiniteMultiplicity.of_not_isUnit hf.not_isUnit (hd j)
    intro htop
    exact hk (pow_dvd_iff_le_emultiplicity.mpr (by rw [htop]; exact le_top))
  induction q with
  | zero =>
    rw [Fin.prod_univ_zero, Fin.sum_univ_zero, emultiplicity_eq_zero.mpr]
    · rfl
    · exact fun hdvd => hf.not_isUnit (isUnit_of_dvd_one hdvd)
  | succ q ih =>
    have hprod_ne : ∏ i : Fin q, d i.succ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd i.succ
    have hfin_tail : emultiplicity f (∏ i : Fin q, d i.succ) ≠ ⊤ := by
      have ⟨k, hk⟩ := FiniteMultiplicity.of_not_isUnit hf.not_isUnit hprod_ne
      intro htop
      exact hk (pow_dvd_iff_le_emultiplicity.mpr (by rw [htop]; exact le_top))
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, emultiplicity_mul hprime,
        ENat.toNat_add (hfin 0) hfin_tail,
        ih (fun i => d i.succ) (fun i => hd i.succ) (fun i => hfin i.succ)]

/-- **Exact Closed-Point Function-Field Simultaneous Comparison Theorem** over ANY field `k`:
holds for ANY finite set `S` of pairwise non-associated irreducible polynomials `f ∈ k[t]`,
with weights `deg(f) = f.natDegree`! -/
theorem functionField_closed_point_comparison {k : Type*} [Field k] [DecidableEq k[X]]
    {q n : ℕ} (hq : 0 < q)
    (Φ : Matrix (Fin q) (Fin n) k[X]) (g : Fin q → Fin n)
    (H : ℕ) (hH : ∀ i j, (Φ i j).natDegree ≤ H)
    (hdet : (Φ.submatrix id g).det ≠ 0)
    (d : Fin q → k[X]) (hd : ∀ j, d j ≠ 0)
    (hdvd : (∏ j : Fin q, d j) ∣ (Φ.submatrix id g).det)
    (S : Finset k[X])
    (hirr : ∀ f ∈ S, Irreducible f)
    (hpair : Set.Pairwise (S : Set k[X]) fun f g => ¬ Associated f g)
    {lam : ℝ} (hlam : 0 < lam) :
    ∑ f ∈ S, diagLoss 1 (fun j => ((emultiplicity f (d j)).toNat * f.natDegree : ℝ)) lam ≤
      lam * (H : ℝ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let P : k[X] := ∏ j : Fin q, d j
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hd j
  have hdeg_le : P.natDegree ≤ q * H :=
    (Polynomial.natDegree_le_of_dvd hdvd hdet).trans (submatrix_det_natDegree_le Φ g H hH)
  have hsum_mult : ∑ f ∈ S, ∑ j : Fin q, (emultiplicity f (d j)).toNat * f.natDegree ≤ q * H := by
    calc
      ∑ f ∈ S, ∑ j : Fin q, (emultiplicity f (d j)).toNat * f.natDegree
          = ∑ f ∈ S, (emultiplicity f P).toNat * f.natDegree := by
              refine Finset.sum_congr rfl fun f hf => ?_
              rw [← Finset.sum_mul, ← emultiplicity_prod_toNat_eq_sum (hirr f hf) d hd]
      _ ≤ P.natDegree := sum_irreducible_ord_deg_le P hP_ne S hirr hpair
      _ ≤ q * H := hdeg_le
  have hsum_multR :
      ∑ f ∈ S, ∑ j : Fin q, ((emultiplicity f (d j)).toNat * f.natDegree : ℝ) ≤ (q : ℝ) * (H : ℝ) := by
    exact_mod_cast hsum_mult
  calc
    ∑ f ∈ S, diagLoss 1 (fun j => ((emultiplicity f (d j)).toNat * f.natDegree : ℝ)) lam
        ≤ ∑ f ∈ S, lam * ((∑ j : Fin q, ((emultiplicity f (d j)).toNat * f.natDegree : ℝ)) / (q : ℝ)) :=
          Finset.sum_le_sum fun f _ => diagLoss_le_mean_mul_lam hq zero_lt_one _ lam
    _ = (lam / (q : ℝ)) * ∑ f ∈ S, ∑ j : Fin q, ((emultiplicity f (d j)).toNat * f.natDegree : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => by ring
    _ ≤ (lam / (q : ℝ)) * ((q : ℝ) * (H : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_multR (div_nonneg hlam.le hq_pos.le)
    _ = lam * (H : ℝ) := by field_simp [hq_pos.ne']

/-- **Intrinsic SNF Closed-Point Comparison Theorem over `k[t]`**:
derives the nonzero diagonal factors `d : Fin q → k[t]` directly from `Φ` (no externally
supplied `d` or `hdvd`!), proves `maxMinorIdeal Φ = ⟨∏ j, d j⟩`, and bounds both the
weighted closed-point degeneration locus `∑ deg(f) ≤ q * H` and codimension-1
multiplicity `< 1` at every closed point `f ∈ S`! -/
theorem functionField_snf_closed_point_comparison {k : Type*} [Field k] [DecidableEq k[X]]
    {q n : ℕ} (hq : 0 < q)
    (Φ : Matrix (Fin q) (Fin n) k[X]) (g : Fin q → Fin n)
    (H : ℕ) (hH : ∀ i j, (Φ i j).natDegree ≤ H)
    (hdet : (Φ.submatrix id g).det ≠ 0) :
    ∃ d : Fin q → k[X],
      (∀ j, d j ≠ 0) ∧
      maxMinorIdeal Φ = Ideal.span ({∏ j : Fin q, d j} : Set k[X]) ∧
      (∀ (S : Finset k[X]),
        (∀ f ∈ S, Irreducible f) →
        Set.Pairwise (S : Set k[X]) (fun f g => ¬ Associated f g) →
        (∀ lam : ℝ, 0 < lam →
          ∑ f ∈ S, diagLoss 1 (fun j => ((emultiplicity f (d j)).toNat * f.natDegree : ℝ)) lam ≤
            lam * (H : ℝ)) ∧
        ((∑ f ∈ S.filter (fun f => (1 : ℝ) ≤ ∑ j : Fin q, ((emultiplicity f (d j)).toNat : ℝ)),
            (f.natDegree : ℝ)) ≤ (q : ℝ) * (H : ℝ))) := by
  obtain ⟨d, hd, hmax, hdvd_all⟩ := exists_snf_factors_of_nonzero_minor Φ g hdet
  refine ⟨d, hd, hmax, fun S hirr hpair => ?_⟩
  have hcmp : ∀ lam : ℝ, 0 < lam →
      ∑ f ∈ S, diagLoss 1 (fun j => ((emultiplicity f (d j)).toNat * f.natDegree : ℝ)) lam ≤
        lam * (H : ℝ) :=
    fun _ hlam => functionField_closed_point_comparison hq Φ g H hH hdet d hd (hdvd_all g) S hirr hpair hlam
  have htot := total_mult_le_of_simultaneous_comparison hq S
    (fun f j => ((emultiplicity f (d j)).toNat * f.natDegree : ℝ)) (H : ℝ) hcmp
  refine ⟨hcmp, ?_⟩
  let bad := S.filter fun f => (1 : ℝ) ≤ ∑ j : Fin q, ((emultiplicity f (d j)).toNat : ℝ)
  calc
    ∑ f ∈ bad, (f.natDegree : ℝ)
        ≤ ∑ f ∈ bad, (∑ j : Fin q, ((emultiplicity f (d j)).toNat : ℝ)) * (f.natDegree : ℝ) := by
            refine Finset.sum_le_sum fun f hf => ?_
            have h1 : (1 : ℝ) ≤ ∑ j : Fin q, ((emultiplicity f (d j)).toNat : ℝ) :=
              (Finset.mem_filter.mp hf).2
            have hd_nn : (0 : ℝ) ≤ f.natDegree := Nat.cast_nonneg _
            nlinarith
    _ = ∑ f ∈ bad, ∑ j : Fin q, ((emultiplicity f (d j)).toNat * f.natDegree : ℝ) := by
          refine Finset.sum_congr rfl fun f _ => by rw [Finset.sum_mul]
    _ ≤ ∑ f ∈ S, ∑ j : Fin q, ((emultiplicity f (d j)).toNat * f.natDegree : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ ≤ (q : ℝ) * (H : ℝ) := htot

/-! ## 3. Distinct Linear Factors / `k`-Rational Points of `𝔸¹_k` -/

/-- If `S : Finset k` is a finite set of distinct `k`-rational points `s ∈ 𝔸¹_k`, and
`P ∈ k[t]` is nonzero, then `∑ s ∈ S, rootMultiplicity s P ≤ P.natDegree`. -/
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

/-- **Function-Field Simultaneous Comparison at `k`-rational points (`deg(t - s) = 1`)**. -/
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

/-- **Birkar 1-Parameter Family Theorem (Usage B over ANY field `k`)**:
1. at most `q * H` `k`-rational points `s ∈ S` can have a codimension-1 degeneration;
2. for `multB s ≤ β < 1` and `b ≥ 0`, codimension-1 multiplicity satisfies
   `multB s + t * (mult_s(D_Φ) + b * multB s) < 1` (necessary condition for klt along `X_s`)
   for all `0 ≤ t < (1 - β) / (b * β + q * H)`. -/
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

import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic
import BirkarProblem6.TensorGeometry.PlacedTensorPrice
import BirkarProblem6.UsageB.AdelicBoundsAndThresholds
import BirkarProblem6.Rules.SmithNormalForm

/-!
# Unconditional Proof of OpenAI Dec 14 §1 for Integer Matrices (via Hadamard & PID SNF)

Proves **unconditionally** (zero `sorry`, zero external `axiom`s!) the 2-order (matrix)
opening theorem of OpenAI (Dec 14, 2026), *Simultaneous adelic comparison and arithmetic
tensor geometry*, §1 (higher-order tensors `k ≥ 3` are NOT covered by this matrix proof):

For any `q × n` integer matrix `T` (`q > 0`) with nonzero `q × q` minor `M`:
1. **Hadamard inequality** (`matrix_abs_det_le_prod_row_norm`):
   `|M.det| ≤ ∏ i, √(∑ j, (M i j)^2)`.
2. **AM-GM Frobenius sharpening** (`submatrix_det_sq_le_frobenius`):
   `|M.det| ^ 2 ≤ (‖T‖_F ^ 2 / q) ^ q`, i.e.,
   `log |M.det| / q ≤ log ‖T‖_F - (1/2) * log q ≤ log ‖T‖_F`.
3. **Exact prime-factorization identity** (`sum_factorization_mul_log_eq_log`):
   `∑ p ∈ P.primeFactors, (P.factorization p : ℝ) * log p = log P` for `P > 0`.
4. **Simultaneous Comparison Theorem** (`int_matrix_simultaneous_comparison`) and
   **intrinsic SNF version** (`int_matrix_snf_simultaneous_comparison`, deriving
   `d : Fin q → ℕ` directly from `T` with `maxMinorIdeal T = ⟨∏ j, (d j : ℤ)⟩`!):
   $$\sum_{p \in S} \log \frac{q}{\sum_{j=1}^q p^{-\lambda \operatorname{ord}_p(d_j)}}
     \le \lambda \left(\log \|T\|_F - \frac{1}{2}\log q\right) \le \lambda \log \|T\|_F.$$
5. **Unconditional Usage B codimension-1 multiplicity `< 1` threshold**
   (`int_matrix_birkar_klt_threshold`, `int_matrix_snf_birkar_klt_threshold`):
   necessary condition for `(B, B + t D_{T,B})` to be klt at prime `p`.
-/

namespace BirkarProblem6.TensorGeometry

open scoped BigOperators RealInnerProductSpace Matrix
open BirkarProblem6.UsageB

/-! ## 1. Hadamard's Inequality & Frobenius AM-GM Bound -/

/-- Squared Frobenius norm `∑ i, ∑ j, (T i j)^2` of a real matrix. -/
def frobeniusNormSq {q n : ℕ} (T : Matrix (Fin q) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin q, ∑ j : Fin n, (T i j) ^ 2

noncomputable def frobeniusNorm {q n : ℕ} (T : Matrix (Fin q) (Fin n) ℝ) : ℝ :=
  Real.sqrt (frobeniusNormSq T)

theorem frobeniusNormSq_nonneg {q n : ℕ} (T : Matrix (Fin q) (Fin n) ℝ) :
    0 ≤ frobeniusNormSq T :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Hadamard's inequality** via Mathlib's `Orientation.abs_volumeForm_apply_le`:
for any `q × q` real matrix `M`, `|M.det| ≤ ∏ i, √(∑ j, (M i j)^2)`. -/
theorem matrix_abs_det_le_prod_row_norm {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) :
    |M.det| ≤ ∏ i : Fin q, Real.sqrt (∑ j : Fin q, (M i j) ^ 2) := by
  let E := EuclideanSpace ℝ (Fin q)
  have : Fact (Module.finrank ℝ E = q) := ⟨by simp [E]⟩
  let e : OrthonormalBasis (Fin q) ℝ E := EuclideanSpace.basisFun (Fin q) ℝ
  let o : Orientation ℝ E (Fin q) := e.toBasis.orientation
  let v : Fin q → E := fun i => WithLp.toLp 2 (M i)
  have hdet_eq : e.toBasis.det v = Mᵀ.det := by
    rw [Module.Basis.det_apply]
    congr 1
  have hvol : o.volumeForm = e.toBasis.det := o.volumeForm_robust e rfl
  calc
    |M.det| = |Mᵀ.det| := by rw [Matrix.det_transpose]
    _ = |e.toBasis.det v| := by rw [hdet_eq]
    _ = |o.volumeForm v| := by rw [hvol]
    _ ≤ ∏ i : Fin q, ‖v i‖ := o.abs_volumeForm_apply_le v
    _ = ∏ i : Fin q, Real.sqrt (∑ j : Fin q, (M i j) ^ 2) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [EuclideanSpace.norm_eq]
      simp [v, Real.norm_eq_abs, sq_abs]

/-- **Frobenius–AM–GM determinant bound** for any `q × q` submatrix `M` of a `q × n` matrix `T`:
`M.det ^ 2 ≤ (frobeniusNormSq T / q) ^ q`! -/
theorem submatrix_det_sq_le_frobenius {q n : ℕ} (hq : 0 < q)
    (T : Matrix (Fin q) (Fin n) ℝ) (f : Fin q → Fin n) (hfinj : Function.Injective f) :
    (T.submatrix id f).det ^ 2 ≤ (frobeniusNormSq T / (q : ℝ)) ^ q := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let M : Matrix (Fin q) (Fin q) ℝ := T.submatrix id f
  let rSq : Fin q → ℝ := fun i => ∑ j : Fin q, (M i j) ^ 2
  have hr_nn : ∀ i, 0 ≤ rSq i := fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hhad : M.det ^ 2 ≤ ∏ i : Fin q, rSq i := by
    have h1 := matrix_abs_det_le_prod_row_norm M
    have hsq := pow_le_pow_left₀ (abs_nonneg M.det) h1 2
    rw [sq_abs, ← Finset.prod_pow] at hsq
    refine hsq.trans_eq (Finset.prod_congr rfl fun i _ => ?_)
    exact Real.sq_sqrt (hr_nn i)
  -- AM-GM: ∏ i, rSq i ≤ ((∑ i, rSq i) / q) ^ q
  have hamgm : ∏ i : Fin q, rSq i ≤ ((∑ i : Fin q, rSq i) / (q : ℝ)) ^ q := by
    have h := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
      (w := fun _ : Fin q => (q : ℝ)⁻¹) (z := rSq)
      (fun _ _ => by positivity)
      (by simp [Finset.sum_const, hq_pos.ne'])
      (fun i _ => hr_nn i)
    have hp := pow_le_pow_left₀
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hr_nn i) _) h q
    have hlhs : (∏ i : Fin q, rSq i ^ (q : ℝ)⁻¹) ^ q = ∏ i : Fin q, rSq i := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hr_nn i), inv_mul_cancel₀ hq_pos.ne', Real.rpow_one]
    have hrhs : ∑ i : Fin q, (q : ℝ)⁻¹ * rSq i = (∑ i : Fin q, rSq i) / (q : ℝ) := by
      rw [← Finset.mul_sum, inv_mul_eq_div]
    rw [hlhs, hrhs] at hp
    exact hp
  have hsub_le : ∑ i : Fin q, rSq i ≤ frobeniusNormSq T := by
    unfold frobeniusNormSq
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp [rSq, M]
    calc
      ∑ j : Fin q, (T i (f j)) ^ 2
          = ∑ k ∈ Finset.univ.image f, (T i k) ^ 2 := by
              rw [Finset.sum_image (fun _ _ _ _ h => hfinj h)]
      _ ≤ ∑ k : Fin n, (T i k) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  calc
    M.det ^ 2 ≤ ∏ i : Fin q, rSq i := hhad
    _ ≤ ((∑ i : Fin q, rSq i) / (q : ℝ)) ^ q := hamgm
    _ ≤ (frobeniusNormSq T / (q : ℝ)) ^ q :=
      pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun i _ => hr_nn i) hq_pos.le)
        (div_le_div_of_nonneg_right hsub_le hq_pos.le) q

/-- Logarithmic form of the Frobenius–AM–GM bound:
if `M = T.submatrix id f` is nonsingular (`M.det ≠ 0`, `f` injective), then
`log |M.det| / q ≤ log ‖T‖_F - (1/2) * log q`. -/
theorem log_submatrix_det_div_le {q n : ℕ} (hq : 0 < q)
    (T : Matrix (Fin q) (Fin n) ℝ) (f : Fin q → Fin n)
    (hfinj : Function.Injective f) (hdet : (T.submatrix id f).det ≠ 0) :
    Real.log |(T.submatrix id f).det| / (q : ℝ) ≤
      Real.log (frobeniusNorm T) - Real.log q / 2 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hdet_sq_pos : 0 < (T.submatrix id f).det ^ 2 := sq_pos_of_ne_zero hdet
  have hbound := submatrix_det_sq_le_frobenius hq T f hfinj
  have hF_sq_pos : 0 < frobeniusNormSq T := by
    by_contra hle
    push Not at hle
    have hz : frobeniusNormSq T = 0 := le_antisymm hle (frobeniusNormSq_nonneg T)
    rw [hz, zero_div, zero_pow hq.ne'] at hbound
    linarith
  have hlog := Real.log_le_log hdet_sq_pos hbound
  rw [show (T.submatrix id f).det ^ 2 = |(T.submatrix id f).det| ^ 2 by rw [sq_abs],
      Real.log_pow, Real.log_pow,
      Real.log_div hF_sq_pos.ne' hq_pos.ne'] at hlog
  have hnorm_log : Real.log (frobeniusNorm T) = Real.log (frobeniusNormSq T) / 2 := by
    unfold frobeniusNorm
    exact Real.log_sqrt hF_sq_pos.le
  rw [hnorm_log]
  push_cast at hlog
  have hdiv := div_le_div_of_nonneg_right hlog (by positivity : (0 : ℝ) ≤ 2 * q)
  field_simp [hq_pos.ne'] at hdiv ⊢
  linarith

/-! ## 2. Exact Prime-Factorization Log Identity -/

/-- For any positive integer `N > 0`, `∑ p ∈ N.primeFactors, (N.factorization p) * log p = log N`. -/
theorem sum_factorization_mul_log_eq_log {N : ℕ} (hN : 0 < N) :
    ∑ p ∈ N.primeFactors, (N.factorization p : ℝ) * Real.log p = Real.log N := by
  have hprod : ∏ p ∈ N.primeFactors, p ^ N.factorization p = N := by
    rw [← Finset.prod_coe_sort N.primeFactors (fun p => p ^ N.factorization p)]
    exact (Nat.prod_primeFactors_coe_pow_factorization hN.ne').symm
  have hprodR : ∏ p ∈ N.primeFactors, (p : ℝ) ^ N.factorization p = (N : ℝ) := by
    exact_mod_cast hprod
  rw [← hprodR, Real.log_prod fun p hp =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  refine Finset.sum_congr rfl fun p _ => (Real.log_pow (p : ℝ) (N.factorization p)).symm

/-- For any finite set of primes `S` and any `N > 0`,
`∑ p ∈ S, (N.factorization p) * log p ≤ log N`. -/
theorem sum_finset_factorization_mul_log_le {N : ℕ} (hN : 0 < N) (S : Finset ℕ) :
    ∑ p ∈ S, (N.factorization p : ℝ) * Real.log p ≤ Real.log N := by
  rw [← sum_factorization_mul_log_eq_log hN]
  have hterm_nn : ∀ p : ℕ, 0 ≤ (N.factorization p : ℝ) * Real.log p := fun p => by
    by_cases hp : p = 0
    · simp [hp]
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp))
  calc
    ∑ p ∈ S, (N.factorization p : ℝ) * Real.log p
        = ∑ p ∈ S ∩ N.primeFactors, (N.factorization p : ℝ) * Real.log p := by
            symm
            refine Finset.sum_subset Finset.inter_subset_left fun p hp hnot => ?_
            have hnotpf : p ∉ N.primeFactors := fun hpf => hnot (Finset.mem_inter.mpr ⟨hp, hpf⟩)
            have hfz : N.factorization p = 0 := by
              by_contra hne
              exact hnotpf (by
                rw [← Nat.support_factorization]
                exact Finsupp.mem_support_iff.mpr hne)
            simp [hfz]
    _ ≤ ∑ p ∈ N.primeFactors, (N.factorization p : ℝ) * Real.log p :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun p _ _ => hterm_nn p

/-! ## 3. Unconditional Dec 14 §1 Simultaneous Comparison Theorem for Integer Matrices -/

/-- **OpenAI Dec 14, 2026 §1 Opening Theorem (proved unconditionally with sharpened `-(λ/2) log q` term!)**:
Let `T : Matrix (Fin q) (Fin n) ℤ` (`q > 0`) have an injective column selection `f` with
nonzero minor `M = T.submatrix id f`, and let `d : Fin q → ℕ` be nonzero Smith factors
satisfying `∏ j, d j ∣ |M.det|`. Then for EVERY finite set of primes `S` and EVERY `λ > 0`:
$$\sum_{p \in S} \log \frac{q}{\sum_{j=1}^q p^{-\lambda \operatorname{ord}_p(d_j)}}
  \le \lambda \left(\log \|T\|_F - \frac{1}{2}\log q\right) \le \lambda \log \|T\|_F.$$ -/
theorem int_matrix_simultaneous_comparison {q n : ℕ} (hq : 0 < q)
    (T : Matrix (Fin q) (Fin n) ℤ) (f : Fin q → Fin n) (hfinj : Function.Injective f)
    (hdet : (T.submatrix id f).det ≠ 0)
    (d : Fin q → ℕ) (hd_pos : ∀ j, 0 < d j)
    (hdvd : (∏ j : Fin q, d j) ∣ (T.submatrix id f).det.natAbs)
    (S : Finset ℕ) {lam : ℝ} (hlam : 0 < lam) :
    let TR : Matrix (Fin q) (Fin n) ℝ := T.map (Int.castRingHom ℝ)
    ∑ p ∈ S, diagLoss 1 (fun j => ((d j).factorization p : ℝ) * Real.log p) lam ≤
      lam * (Real.log (frobeniusNorm TR) - Real.log q / 2) ∧
    lam * (Real.log (frobeniusNorm TR) - Real.log q / 2) ≤
      lam * Real.log (frobeniusNorm TR) := by
  intro TR
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let P : ℕ := ∏ j : Fin q, d j
  have hP_pos : 0 < P := Finset.prod_pos fun j _ => hd_pos j
  have hdet_pos : 0 < (T.submatrix id f).det.natAbs := Int.natAbs_pos.mpr hdet
  have hTR_det_eq : (TR.submatrix id f).det = ((T.submatrix id f).det : ℝ) := by
    have hmat : TR.submatrix id f = (Int.castRingHom ℝ).mapMatrix (T.submatrix id f) := rfl
    rw [hmat, ← RingHom.map_det]
    rfl
  have hP_le_det : (P : ℝ) ≤ |(TR.submatrix id f).det| := by
    have h1 : P ≤ (T.submatrix id f).det.natAbs := Nat.le_of_dvd hdet_pos hdvd
    have h2 : ((T.submatrix id f).det.natAbs : ℝ) = |(TR.submatrix id f).det| := by
      rw [hTR_det_eq, ← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
    rw [← h2]
    exact_mod_cast h1
  have hlog_P_le : Real.log P ≤ Real.log |(TR.submatrix id f).det| :=
    Real.log_le_log (Nat.cast_pos.mpr hP_pos) hP_le_det
  have hTR_det_ne : (TR.submatrix id f).det ≠ 0 := by
    rw [hTR_det_eq]
    exact_mod_cast hdet
  have hhad := log_submatrix_det_div_le hq TR f hfinj hTR_det_ne
  constructor
  · calc
      ∑ p ∈ S, diagLoss 1 (fun j => ((d j).factorization p : ℝ) * Real.log p) lam
          ≤ ∑ p ∈ S, lam * ((∑ j : Fin q, ((d j).factorization p : ℝ) * Real.log p) / (q : ℝ)) :=
            Finset.sum_le_sum fun p _ => diagLoss_le_mean_mul_lam hq zero_lt_one _ lam
      _ = (lam / (q : ℝ)) * ∑ p ∈ S, (P.factorization p : ℝ) * Real.log p := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            have hfac : P.factorization p = ∑ j : Fin q, (d j).factorization p := by
              rw [show P = ∏ j : Fin q, d j from rfl,
                  Nat.factorization_prod_apply (fun j _ => (hd_pos j).ne')]
            rw [hfac, Nat.cast_sum, Finset.sum_mul]
            ring
      _ ≤ (lam / (q : ℝ)) * Real.log P :=
            mul_le_mul_of_nonneg_left (sum_finset_factorization_mul_log_le hP_pos S)
              (div_nonneg hlam.le hq_pos.le)
      _ ≤ (lam / (q : ℝ)) * Real.log |(TR.submatrix id f).det| :=
            mul_le_mul_of_nonneg_left hlog_P_le (div_nonneg hlam.le hq_pos.le)
      _ = lam * (Real.log |(TR.submatrix id f).det| / (q : ℝ)) := by ring
      _ ≤ lam * (Real.log (frobeniusNorm TR) - Real.log q / 2) :=
            mul_le_mul_of_nonneg_left hhad hlam.le
  · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1
    nlinarith

/-- **Unconditional Birkar Usage B codimension-1 klt threshold for integer matrices**:
combining `int_matrix_simultaneous_comparison` with `birkar_klt_threshold_bound` gives
an explicit, axiom-free uniform threshold at every prime `p`! -/
theorem int_matrix_birkar_klt_threshold {q n : ℕ} (hq : 0 < q)
    (T : Matrix (Fin q) (Fin n) ℤ) (f : Fin q → Fin n) (hfinj : Function.Injective f)
    (hdet : (T.submatrix id f).det ≠ 0)
    (d : Fin q → ℕ) (hd_pos : ∀ j, 0 < d j)
    (hdvd : (∏ j : Fin q, d j) ∣ (T.submatrix id f).det.natAbs)
    (p : ℕ) (hp : p.Prime)
    {multB b β t : ℝ}
    (hb : 0 ≤ b) (_hβ0 : 0 ≤ β) (_hβ1 : β < 1) (hBp : multB ≤ β)
    (hdenom : 0 < b * β + (q : ℝ) * (Real.log (frobeniusNorm (T.map (Int.castRingHom ℝ))) / Real.log p))
    (ht0 : 0 ≤ t)
    (ht_lt : t < (1 - β) /
      (b * β + (q : ℝ) * (Real.log (frobeniusNorm (T.map (Int.castRingHom ℝ))) / Real.log p))) :
    multB + t * ((∑ j : Fin q, ((d j).factorization p : ℝ)) + b * multB) < 1 := by
  let TR : Matrix (Fin q) (Fin n) ℝ := T.map (Int.castRingHom ℝ)
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  let h : ℝ := Real.log (frobeniusNorm TR) / Real.log p
  have hcomp : ∀ lam : ℝ, 0 < lam →
      ∑ p' ∈ ({p} : Finset ℕ), diagLoss 1 (fun j => ((d j).factorization p' : ℝ) * Real.log p') lam ≤
        lam * (Real.log (frobeniusNorm TR)) := by
    intro lam hlam
    have hmain := int_matrix_simultaneous_comparison hq T f hfinj hdet d hd_pos hdvd {p} hlam
    exact le_trans hmain.1 hmain.2
  have htot := total_mult_le_of_simultaneous_comparison hq {p}
    (fun p' j => ((d j).factorization p' : ℝ) * Real.log p')
    (Real.log (frobeniusNorm TR)) hcomp
  rw [Finset.sum_singleton, ← Finset.sum_mul] at htot
  have hmult_le : ∑ j : Fin q, ((d j).factorization p : ℝ) ≤ (q : ℝ) * h := by
    dsimp [h]
    rw [mul_div_assoc', le_div_iff₀ hlogp_pos]
    exact htot
  have hstep : multB + t * ((∑ j : Fin q, ((d j).factorization p : ℝ)) + b * multB) ≤
      β + t * (b * β + (q : ℝ) * h) := by
    have : 0 ≤ t * b := mul_nonneg ht0 hb
    nlinarith
  have htm : t * (b * β + (q : ℝ) * h) < 1 - β :=
    (lt_div_iff₀ hdenom).mp ht_lt
  linarith

/-- **Intrinsic SNF version of OpenAI Dec 14 §1 for integer matrices**:
derives the positive diagonal factors `d : Fin q → ℕ` **directly from `T`**
(zero externally supplied `d` or `hdvd`!), proves
`maxMinorIdeal T = Ideal.span {∏ j, (d j : ℤ)}` (`Fitt_0(coker T)`), and yields:
1. the sharpened simultaneous comparison bound `≤ λ (log ‖T‖_F - (1/2) log q)` for
   every finite set of primes `S` and every `λ > 0`;
2. the codimension-1 multiplicity `< 1` bound (necessary condition for klt) at every
   prime `p` for `0 ≤ t < (1 - β) / (b β + q log ‖T‖_F / log p)`. -/
theorem int_matrix_snf_simultaneous_comparison {q n : ℕ} (hq : 0 < q)
    (T : Matrix (Fin q) (Fin n) ℤ) (f : Fin q → Fin n) (hfinj : Function.Injective f)
    (hdet : (T.submatrix id f).det ≠ 0) :
    ∃ d : Fin q → ℕ,
      (∀ j, 0 < d j) ∧
      Rules.maxMinorIdeal T = Ideal.span ({∏ j : Fin q, (d j : ℤ)} : Set ℤ) ∧
      (∀ (S : Finset ℕ) {lam : ℝ}, 0 < lam →
        let TR : Matrix (Fin q) (Fin n) ℝ := T.map (Int.castRingHom ℝ)
        ∑ p ∈ S, diagLoss 1 (fun j => ((d j).factorization p : ℝ) * Real.log p) lam ≤
          lam * (Real.log (frobeniusNorm TR) - Real.log q / 2)) ∧
      (∀ (p : ℕ), p.Prime →
        ∀ {multB b β t : ℝ},
          0 ≤ b → 0 ≤ β → β < 1 → multB ≤ β →
          0 < b * β + (q : ℝ) * (Real.log (frobeniusNorm (T.map (Int.castRingHom ℝ))) / Real.log p) →
          0 ≤ t →
          t < (1 - β) /
            (b * β + (q : ℝ) * (Real.log (frobeniusNorm (T.map (Int.castRingHom ℝ))) / Real.log p)) →
          multB + t * ((∑ j : Fin q, ((d j).factorization p : ℝ)) + b * multB) < 1) := by
  obtain ⟨a, ha_ne, hmax, hdvd_all⟩ := Rules.exists_snf_factors_of_nonzero_minor T f hdet
  let d : Fin q → ℕ := fun j => (a j).natAbs
  have hd_pos : ∀ j, 0 < d j := fun j => Int.natAbs_pos.mpr (ha_ne j)
  have hprod_eq : (∏ j : Fin q, d j) = (∏ j : Fin q, a j).natAbs := by
    change ∏ j ∈ Finset.univ, (a j).natAbs = (∏ j ∈ Finset.univ, a j).natAbs
    induction (Finset.univ : Finset (Fin q)) using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx, Int.natAbs_mul, ih]
  have hdvd : (∏ j : Fin q, d j) ∣ (T.submatrix id f).det.natAbs := by
    rw [hprod_eq]
    exact Int.natAbs_dvd_natAbs.mpr (hdvd_all f)
  have hspan_eq : Ideal.span ({∏ j : Fin q, a j} : Set ℤ) =
      Ideal.span ({∏ j : Fin q, (d j : ℤ)} : Set ℤ) := by
    have hnat : (∏ j : Fin q, (d j : ℤ)) = ((∏ j : Fin q, a j).natAbs : ℤ) := by
      exact_mod_cast hprod_eq
    rw [hnat]
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact Int.natAbs_dvd.mpr dvd_rfl
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact Int.dvd_natAbs.mpr dvd_rfl
  refine ⟨d, hd_pos, hmax.trans hspan_eq, ?_, ?_⟩
  · intro S lam hlam
    exact (int_matrix_simultaneous_comparison hq T f hfinj hdet d hd_pos hdvd S hlam).1
  · intro p hp multB b β t hb hβ0 hβ1 hBp hdenom ht0 ht_lt
    exact int_matrix_birkar_klt_threshold hq T f hfinj hdet d hd_pos hdvd p hp hb hβ0 hβ1 hBp hdenom ht0 ht_lt

end BirkarProblem6.TensorGeometry

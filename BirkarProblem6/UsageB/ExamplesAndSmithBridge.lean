import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.Multiplicity
import Mathlib.Tactic
import BirkarProblem6.Core.NumericalData
import BirkarProblem6.Rules.CokernelAndMinors
import BirkarProblem6.Rules.PrincipalPartsAndForms
import BirkarProblem6.TensorGeometry.PlacedTensorPrice
import BirkarProblem6.UsageB.AdelicBoundsAndThresholds

/-!
# Exact Smith-Factor Bridge and Worked Geometric Examples (Usage B)

Connects all three pillars of the repository end-to-end:
1. **Exact Smith-form bridge**:
   for a diagonal matrix `Φ = diag(π^{a₁}, ..., π^{a_q})` (or rectangular
   `[diag(π^{a₁}, ..., π^{a_q}) | 0]`), proves that:
   - `maxMinorIdeal Φ = Ideal.span {π ^ ∑ j, a j}`, and
   - `q * deriv (diagLoss 1 (fun j => (a j : ℝ))) 0 = (∑ j, a j : ℝ)` —
   linking `Fitt_0(coker Φ)`, `det Φ`, and OpenAI Dec 14's `diagLoss` directly!
2. **Exact jet ratio identity `(d + 1) * c(d, m) = m * r(d, m)`** and its
   geometric applications from Birkar `arXiv:2612.25799v1`:
   - **Fano index criterion**: for `K_X = -i H`, `R_m(X, H) ~ (r_{d,m} - i c_{d,m}) H`
     is strictly ample iff `i * m < d + 1` (and vanishes for `(ℙ^d, O(1))`, `m = 1`).
   - **Curves / Wronskians (§6.11, `d = 1`)**: `r(1, m) = m + 1`, `2 * c(1, m) = m * (m + 1)`,
     recovering the classical Wronskian degree `(m + 1) * (deg A + m * (g - 1))`.
   - **Calabi–Yau / K3 / Abelian / Hyperkähler (`K_X = 0`)**: the volume polynomial
     scales cleanly as `σ'(t) = r_{d,m}^d * σ_0 * t^d` and the uniform Usage B
     klt threshold is `1 / (r_{d,m} * h)`.
-/

namespace BirkarProblem6.UsageB

open scoped BigOperators Polynomial
open BirkarProblem6.Core BirkarProblem6.Rules BirkarProblem6.TensorGeometry

/-! ## 1. Exact Bridge: `maxMinorIdeal` ↔ `det` ↔ `diagLoss'(0)` -/

/-- Rectangular Smith-form matrix `[diag(π^{a₁}, ..., π^{a_q}) | 0]` of size `q × (q + p)`. -/
def smithRectMatrix {R : Type*} [CommRing R] {q p : ℕ} (π : R) (a : Fin q → ℕ) :
    Matrix (Fin q) (Fin (q + p)) R :=
  fun i j =>
    if _h : j.val < q then
      if i.val = j.val then π ^ a i else 0
    else 0

/-- The determinant of the leading `q × q` block of `smithRectMatrix π a` is `π ^ ∑ j, a j`. -/
theorem smithRectMatrix_leading_det {R : Type*} [CommRing R] {q p : ℕ}
    (π : R) (a : Fin q → ℕ) :
    ((smithRectMatrix (p := p) π a).submatrix id (Fin.castAdd p)).det =
      π ^ (∑ j : Fin q, a j) := by
  have hdiag :
      (smithRectMatrix (p := p) π a).submatrix id (Fin.castAdd p) =
        Matrix.diagonal (fun i : Fin q => π ^ a i) := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, smithRectMatrix, Fin.val_castAdd,
      j.isLt, ↓reduceDIte, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, this]
  rw [hdiag, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]

/-- Every `q × q` minor of `smithRectMatrix π a` is divisible by `π ^ ∑ j, a j`;
hence `Fitt_0(coker Φ) = Ideal.span {π ^ ∑ j, a j}`! -/
theorem maxMinorIdeal_smithRectMatrix {R : Type*} [CommRing R] {q p : ℕ}
    (π : R) (a : Fin q → ℕ) :
    maxMinorIdeal (smithRectMatrix (p := p) π a) =
      Ideal.span ({π ^ (∑ j : Fin q, a j)} : Set R) := by
  apply le_antisymm
  · rw [maxMinorIdeal, Ideal.span_le]
    rintro _ ⟨f, rfl⟩
    change ((smithRectMatrix (p := p) π a).submatrix id f).det ∈
      Ideal.span {π ^ (∑ j : Fin q, a j)}
    rw [Ideal.mem_span_singleton]
    by_cases hinj : Function.Injective f
    · by_cases hlt : ∀ j : Fin q, (f j).val < q
      · let f' : Fin q → Fin q := fun j => ⟨(f j).val, hlt j⟩
        have hf'_inj : Function.Injective f' := fun i j hij =>
          hinj (Fin.ext (congrArg (fun x : Fin q => x.val) hij))
        let e : Equiv.Perm (Fin q) := Equiv.ofBijective f' (Finite.injective_iff_bijective.mp hf'_inj)
        have hsub : (smithRectMatrix (p := p) π a).submatrix id f =
            ((smithRectMatrix (p := p) π a).submatrix id (Fin.castAdd p)).submatrix id e := by
          ext i j
          simp only [Matrix.submatrix_apply, id_eq, smithRectMatrix, Fin.val_castAdd,
            e, Equiv.ofBijective_apply, f', hlt j, ↓reduceDIte]
        rw [hsub, Matrix.det_permute', smithRectMatrix_leading_det]
        exact dvd_mul_left _ _
      · push Not at hlt
        obtain ⟨j, hj⟩ := hlt
        have hzero : ((smithRectMatrix (p := p) π a).submatrix id f).det = 0 := by
          apply Matrix.det_eq_zero_of_column_eq_zero j
          intro i
          simp [smithRectMatrix, Nat.not_lt.mpr hj]
        rw [hzero]
        exact dvd_zero _
    · obtain ⟨i, j, hfij, hij⟩ := Function.not_injective_iff.mp hinj
      have hzero : ((smithRectMatrix (p := p) π a).submatrix id f).det = 0 := by
        apply Matrix.det_zero_of_column_eq hij
        intro r
        simp [hfij]
      rw [hzero]
      exact dvd_zero _
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span ⟨Fin.castAdd p, by simpa using smithRectMatrix_leading_det (p := p) π a⟩

/-- **Exact bridge between `maxMinorIdeal` / `Fitt_0` and OpenAI Dec 14's `diagLoss'(0)`**:
the derivative of `diagLoss 1` at `λ = 0` times the rank `q` equals the exact exponent
`∑ j, a j` generating `maxMinorIdeal (smithRectMatrix π a)`! -/
theorem smith_diagLoss_deriv_eq_fitt0_exp {q : ℕ} (hq : 0 < q) (a : Fin q → ℕ) :
    (q : ℝ) * deriv (diagLoss 1 (fun j => (a j : ℝ))) 0 = ((∑ j : Fin q, a j : ℕ) : ℝ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [(diagLoss_hasDerivAt_zero hq zero_lt_one (fun j => (a j : ℝ))).deriv]
  field_simp [hq_pos.ne']
  push_cast
  rfl

/-- Applying `maxMinorIdeal_eq_of_compat` + `smith_diagLoss_deriv_eq_fitt0_exp`:
any morphism `Φ` equivalent over a local ring to `smithRectMatrix π a` (via `GL`,
line-bundle twist, and unit scaling) has `Fitt_0(coker Φ) = ⟨π ^ N⟩` with
`N = q * diagLoss'(0)`. -/
theorem smith_compat_fitt0_eq_and_deriv {R : Type*} [CommRing R] {q p : ℕ}
    (hq : 0 < q) (π : R) (a : Fin q → ℕ)
    {Φ : Matrix (Fin q) (Fin (q + p)) R}
    (A : GL (Fin (q + p)) R) (B : GL (Fin q) R) (u ℓ : Rˣ)
    (hcompat : B.val * Φ = ((u * ℓ : Rˣ) : R) • (smithRectMatrix (p := p) π a * A.val)) :
    maxMinorIdeal Φ = Ideal.span ({π ^ (∑ j : Fin q, a j)} : Set R) ∧
      (q : ℝ) * deriv (diagLoss 1 (fun j => (a j : ℝ))) 0 = ((∑ j : Fin q, a j : ℕ) : ℝ) :=
  ⟨by rw [maxMinorIdeal_eq_of_compat A B u ℓ hcompat, maxMinorIdeal_smithRectMatrix],
    smith_diagLoss_deriv_eq_fitt0_exp hq a⟩

/-! ## 2. Exact Ratio Identity `(d + 1) * c(d, m) = m * r(d, m)` & Geometric Examples -/

/-- Exact ratio identity between the two Birkar jet constants:
`(d + 1) * c(d, m) = m * r(d, m)` (i.e., `c_{d,m} / r_{d,m} = m / (d + 1)`). -/
theorem jet_ratio_identity (d m : ℕ) :
    (d + 1) * Rules.c d m = m * Rules.r d m := by
  unfold Rules.c Rules.r
  have h := Nat.choose_succ_right_eq (d + m) d
  have hsub : d + m - d = m := by omega
  rw [hsub] at h
  linarith

/-- **Fano index positivity criterion**:
for a Fano `d`-fold of index `i` (`K_X = -i • H`), the `m`-jet divisor class
`r(d, m) • H + c(d, m) • (-i • H) = (r(d, m) - i * c(d, m)) • H`
has strictly positive coefficient iff `i * m < d + 1`, and vanishes iff `i * m = d + 1`. -/
theorem fano_jet_coeff_pos_iff (d m i : ℕ) :
    (i * Rules.c d m : ℤ) < Rules.r d m ↔ i * m < d + 1 := by
  have hr : 0 < Rules.r d m := Rules.r_pos d m
  have hid := jet_ratio_identity d m
  constructor
  · intro hlt
    have hZ : ((d + 1 : ℕ) : ℤ) * ((i * Rules.c d m : ℕ) : ℤ) <
        ((d + 1 : ℕ) : ℤ) * (Rules.r d m : ℤ) := by
      have hd1 : (0 : ℤ) < ((d + 1 : ℕ) : ℤ) := by positivity
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hlt) hd1
    have hidZ : ((d : ℤ) + 1) * (Rules.c d m : ℤ) = (m : ℤ) * (Rules.r d m : ℤ) := by
      exact_mod_cast hid
    have hlhs : ((d + 1 : ℕ) : ℤ) * ((i * Rules.c d m : ℕ) : ℤ) =
        ((i * m : ℕ) : ℤ) * (Rules.r d m : ℤ) := by
      push_cast
      calc
        ((d : ℤ) + 1) * ((i : ℤ) * (Rules.c d m : ℤ))
            = (i : ℤ) * (((d : ℤ) + 1) * (Rules.c d m : ℤ)) := by ring
        _ = (i : ℤ) * ((m : ℤ) * (Rules.r d m : ℤ)) := by rw [hidZ]
        _ = (i : ℤ) * (m : ℤ) * (Rules.r d m : ℤ) := by ring
    rw [hlhs] at hZ
    have hrZ : (0 : ℤ) < (Rules.r d m : ℤ) := by exact_mod_cast hr
    have hfin : ((i * m : ℕ) : ℤ) < ((d + 1 : ℕ) : ℤ) := lt_of_mul_lt_mul_right hZ hrZ.le
    exact_mod_cast hfin
  · intro hlt
    have hmul : i * m * Rules.r d m < (d + 1) * Rules.r d m :=
      Nat.mul_lt_mul_of_pos_right hlt hr
    have hlhs : (d + 1) * (i * Rules.c d m) = i * m * Rules.r d m := by
      calc
        (d + 1) * (i * Rules.c d m) = i * ((d + 1) * Rules.c d m) := by ring
        _ = i * (m * Rules.r d m) := by rw [hid]
        _ = i * m * Rules.r d m := by ring
    have hnat : (d + 1) * (i * Rules.c d m) < (d + 1) * Rules.r d m := by
      rwa [hlhs]
    have hfinal : i * Rules.c d m < Rules.r d m := Nat.lt_of_mul_lt_mul_left hnat
    exact_mod_cast hfinal

/-- On projective space `ℙ^d` (`i = d + 1`) with `A = O(1)` and `m = 1`,
`R_1(ℙ^d, O(1))` has coefficient `r(d, 1) - (d + 1) * c(d, 1) = 0` (exact vanishing!). -/
theorem projective_space_R1_vanishes (d : ℕ) :
    (Rules.r d 1 : ℤ) - ((d + 1 : ℕ) : ℤ) * (Rules.c d 1 : ℤ) = 0 := by
  rw [Rules.r_one, Rules.c_one]
  push_cast
  ring

/-- **Curves / Wronskians (Birkar §6.11, `d = 1`)**:
`r(1, m) = m + 1` and `2 * c(1, m) = m * (m + 1)`. -/
theorem curve_wronskian_constants (m : ℕ) :
    Rules.r 1 m = m + 1 ∧ 2 * Rules.c 1 m = m * (m + 1) := by
  have hr : Rules.r 1 m = m + 1 := by
    unfold Rules.r
    rw [add_comm 1 m, Nat.choose_one_right]
  have hid := jet_ratio_identity 1 m
  rw [hr] at hid
  exact ⟨hr, by simpa using hid⟩

/-- Classical Plücker / Brill–Noether Wronskian degree for a curve of genus `g`
(`deg K_X = 2g - 2`) and line bundle of degree `n`:
`r(1, m) * n + c(1, m) * (2g - 2) = (m + 1) * (n + m * (g - 1))`. -/
theorem curve_wronskian_degree (m : ℕ) (n g : ℤ) :
    (Rules.r 1 m : ℤ) * n + (Rules.c 1 m : ℤ) * (2 * g - 2) =
      (m + 1 : ℤ) * (n + m * (g - 1)) := by
  obtain ⟨hr, hc⟩ := curve_wronskian_constants m
  have hrZ : (Rules.r 1 m : ℤ) = m + 1 := by exact_mod_cast hr
  have hcZ : 2 * (Rules.c 1 m : ℤ) = m * (m + 1) := by exact_mod_cast hc
  rw [hrZ]
  calc
    (m + 1 : ℤ) * n + (Rules.c 1 m : ℤ) * (2 * g - 2)
        = (m + 1 : ℤ) * n + (2 * (Rules.c 1 m : ℤ)) * (g - 1) := by ring
    _ = (m + 1 : ℤ) * n + ((m : ℤ) * (m + 1)) * (g - 1) := by rw [hcZ]
    _ = (m + 1 : ℤ) * (n + m * (g - 1)) := by ring

/-- **Calabi–Yau / K3 / Abelian / Hyperkähler volume polynomial (`K_X = 0`)**:
when `σ(t) = v * t^d` (since `vol(t A) = v * t^d`), the `(1 + c t)^d` factors cancel
identically, giving `σ'(t) = (r_{d,m}^d * v) * t^d`! -/
theorem calabiYau_jet_volume_poly (d m : ℕ) (v : ℚ) {t : ℚ}
    (hden : 1 + (Rules.c d m : ℚ) * t ≠ 0) :
    (jetTargetData
      { d := d
        c := 0
        hc := le_rfl
        Γ := ∅
        hΓ_pos := fun _ h => absurd h (Finset.notMem_empty _)
        σ := Polynomial.C v * Polynomial.X ^ d
        hσ_deg := by
          calc
            (Polynomial.C v * Polynomial.X ^ d).natDegree
                ≤ (Polynomial.C v).natDegree + (Polynomial.X ^ d : ℚ[X]).natDegree :=
              Polynomial.natDegree_mul_le
            _ ≤ 0 + d := by
              gcongr
              · exact (Polynomial.natDegree_C v).le
              · exact Polynomial.natDegree_X_pow_le d
            _ = d := zero_add d } m).σ.eval t =
      ((Rules.r d m : ℚ) ^ d * v) * t ^ d := by
  rw [eval_jetTargetData_sigma _ m hden]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    div_pow]
  have hne : (1 + (Rules.c d m : ℚ) * t) ^ d ≠ 0 := pow_ne_zero d hden
  field_simp [hne]
  ring

/-- **K3 surface `1`-jet & `2`-jet Usage B summary (`d = 2`, `B = 0`)**:
`r(2, 1) = 3`, `r(2, 2) = 6`, `c(2, 1) = 1`, `c(2, 2) = 4`, and for any `1`-jet
height bound `h > 0`, `R_1(X, A) ~ 3 A` stays klt in codimension 1 for `0 ≤ t < 1 / (3 h)`. -/
theorem k3_jet_constants :
    Rules.r 2 1 = 3 ∧ Rules.c 2 1 = 1 ∧ Rules.r 2 2 = 6 ∧ Rules.c 2 2 = 4 := by
  decide

theorem k3_R1_uniform_klt_threshold {Place : Type*}
    (S : Finset Place) (a : Place → Fin (Rules.r 2 1) → ℝ)
    {h t : ℝ} (hh : 0 < h)
    (ha_nonneg : ∀ p ∈ S, ∀ j, 0 ≤ a p j)
    (hbound : ∀ lam : ℝ, 0 < lam → ∑ p ∈ S, diagLoss 1 (a p) lam ≤ lam * h)
    (ht0 : 0 ≤ t) (ht_lt : t < 1 / (3 * h)) :
    ∀ p ∈ S, t * (∑ j : Fin (Rules.r 2 1), a p j) < 1 := by
  have hr : (Rules.r 2 1 : ℝ) = 3 := by norm_num [Rules.r]
  exact jet_rule_uniform_klt_threshold 2 1 S a hh ha_nonneg hbound ht0 (by rwa [hr])

end BirkarProblem6.UsageB

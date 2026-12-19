import Mathlib.Tactic
import BirkarProblem6.Core.NumericalData
import BirkarProblem6.Rules.PrincipalPartsAndForms
import BirkarProblem6.TensorGeometry.PlacedTensorPrice
import BirkarProblem6.UsageB.AdelicBoundsAndThresholds
import BirkarProblem6.UsageB.ExamplesAndSmithBridge

/-!
# Unified Usage B Pipeline and Monoid Action on Birkar Numerical Data

1. **Composition law for `targetGamma`** and **`NumericalData.transform` composition**:
   `(a₁, b₁)` followed by `(a₂, b₂)` equals `(a₁ * a₂, b₁ * a₂ + b₂)` on `σ` AND
   produces `targetGamma d (a₁ * a₂) Γ ⊆ targetGamma d a₂ (targetGamma d a₁ Γ)`
   (exact equality when `d = 0` or `a = 1`).
2. **Sharp finite-`λ` multiplicity-depth inequality**:
   if a rank-`q` diagonal tensor has nonnegative exponents `a j ≥ 0` and at least one
   component with multiplicity `a j₀ ≥ M`, then any global bound `diagLoss 1 a λ ≤ λ * h`
   forces `q * exp (-λ * h) - (q - 1) ≤ exp (-λ * M)` (and in particular `M ≤ q * h`).
3. **End-to-end `ColdPriceSamplePF` → Birkar §4.4 codimension-1 multiplicity `< 1` threshold**:
   chains Theorem B4 (`coldPrice_pf_gap_bounds`), Theorem B1 (`total_mult_le_of_simultaneous_comparison`),
   and Theorem B2 (`birkar_klt_threshold_bound`), taking diagonal lower-comparison
   inequalities (`1 ≤ weight`, `log q ≤ coldVal`, `localVal ≤ softR 1 (-λ a)`, `pf.archVal ≤ archVal`).
4. **Concrete `2 × 3` Smith-form verification (`[diag(1, π³) | 0]`)**:
   verifies `Fitt_0 = ⟨π³⟩`, `2 * diagLoss'(0) = 3`, `diagLoss''(0) = -9/4`,
   and rank-drop limit `log 2`.
-/

namespace BirkarProblem6.UsageB

open scoped BigOperators
open Filter Topology
open BirkarProblem6.Core BirkarProblem6.Rules BirkarProblem6.TensorGeometry

/-! ## 1. Composition Law on `targetGamma` and `NumericalData` -/

/-- Every fibre volume reached by the composed rule `(a₁ * a₂)` lies in the
iterated fibre-volume set `targetGamma d a₂ (targetGamma d a₁ Γ)`. -/
theorem targetGamma_comp_subset (d : ℕ) (a₁ a₂ : ℚ) (Γ : Finset ℚ) :
    targetGamma d (a₁ * a₂) Γ ⊆ targetGamma d a₂ (targetGamma d a₁ Γ) := by
  intro w hw
  rcases (mem_targetGamma_iff d (a₁ * a₂) Γ w).mp hw with ⟨r, hr, v, hv, rfl⟩
  rw [mem_targetGamma_iff]
  refine ⟨r, hr, a₁ ^ r * v, ?_, ?_⟩
  · exact (mem_targetGamma_iff d a₁ Γ _).mpr ⟨r, hr, v, hv, rfl⟩
  · rw [mul_pow]; ring

/-- Exact polynomial transformation law for composing two Birkar divisor rules:
`Ξ.transform (a₁, b₁) |>.transform (a₂, b₂)` has the exact same volume polynomial
as `Ξ.transform (a₁ * a₂, b₁ * a₂ + b₂)` and contains its fibre-volume set! -/
theorem numericalData_transform_comp (Ξ : NumericalData)
    {a₁ b₁ a₂ b₂ c₁ c₂ : ℚ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    let Ξ₁ := Ξ.transform (a := a₁) (b := b₁) (c' := c₁) ha₁ hc₁
    let Ξ₂ := Ξ₁.transform (a := a₂) (b := b₂) (c' := c₂) ha₂ hc₂
    let Ξ₁₂ := Ξ.transform (a := a₁ * a₂) (b := b₁ * a₂ + b₂) (c' := c₂) (mul_pos ha₁ ha₂) hc₂
    Ξ₂.σ = Ξ₁₂.σ ∧ Ξ₁₂.Γ ⊆ Ξ₂.Γ :=
  ⟨targetVolumePoly_comp Ξ.d a₁ b₁ a₂ b₂ Ξ.σ Ξ.hσ_deg,
    targetGamma_comp_subset Ξ.d a₁ a₂ Ξ.Γ⟩

/-! ## 2. Sharp Finite-`λ` Multiplicity-Depth Inequality -/

/-- If a rank-`q` diagonal tensor has `a j ≥ 0` everywhere and some index `j₀` has
multiplicity `a j₀ ≥ M`, then `diagLoss 1 a λ ≥ log (q / ((q - 1) + exp (-λ * M)))`. -/
theorem diagLoss_ge_single_spike {q : ℕ} (hq : 0 < q)
    {a : Fin q → ℝ} (ha : ∀ j, 0 ≤ a j) {j₀ : Fin q} {M : ℝ} (hM : M ≤ a j₀)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Real.log ((q : ℝ) / (((q : ℝ) - 1) + Real.exp (-lam * M))) ≤ diagLoss 1 a lam := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsum_le :
      ∑ j : Fin q, Real.exp (-lam * a j) ≤ ((q : ℝ) - 1) + Real.exp (-lam * M) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have h0 : Real.exp (-lam * a j₀) ≤ Real.exp (-lam * M) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hrest : ∑ j ∈ Finset.univ.erase j₀, Real.exp (-lam * a j) ≤ ((q : ℝ) - 1) := by
      calc
        ∑ j ∈ Finset.univ.erase j₀, Real.exp (-lam * a j)
            ≤ ∑ _j ∈ Finset.univ.erase j₀, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ => by
                simpa using Real.exp_le_exp.mpr (by nlinarith [ha j] : -lam * a j ≤ 0)
        _ = ((Finset.univ.erase j₀).card : ℝ) := by simp
        _ = ((q - 1 : ℕ) : ℝ) := by rw [Finset.card_erase_of_mem (Finset.mem_univ j₀)]; simp
        _ = (q : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hq
    linarith
  have hsum_pos : 0 < ∑ j : Fin q, Real.exp (-lam * a j) := by
    have : Nonempty (Fin q) := ⟨j₀⟩
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hden_pos : 0 < ((q : ℝ) - 1) + Real.exp (-lam * M) := lt_of_lt_of_le hsum_pos hsum_le
  have hlog := Real.log_le_log hsum_pos hsum_le
  unfold diagLoss softR
  rw [one_mul, one_mul, Real.log_div hq_pos.ne' hden_pos.ne']
  have hdiv : ∀ j : Fin q, -lam * a j / 1 = -lam * a j := fun j => div_one _
  simp_rw [hdiv]
  linarith

/-- Finite-`λ` consequence of a comparison bound `diagLoss 1 a λ ≤ λ * h`:
`q * exp (-λ * h) - (q - 1) ≤ exp (-λ * M)`. -/
theorem spike_exp_lower_bound {q : ℕ} (hq : 0 < q)
    {a : Fin q → ℝ} (ha : ∀ j, 0 ≤ a j) {j₀ : Fin q} {M h lam : ℝ}
    (hM : M ≤ a j₀) (hlam : 0 ≤ lam) (hbound : diagLoss 1 a lam ≤ lam * h) :
    (q : ℝ) * Real.exp (-lam * h) - ((q : ℝ) - 1) ≤ Real.exp (-lam * M) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h1 := le_trans (diagLoss_ge_single_spike hq ha hM hlam) hbound
  have hden_pos : 0 < ((q : ℝ) - 1) + Real.exp (-lam * M) := by
    have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    linarith [Real.exp_pos (-lam * M)]
  have hexp := Real.exp_le_exp.mpr h1
  rw [Real.exp_log (div_pos hq_pos hden_pos), div_le_iff₀ hden_pos] at hexp
  have hmul : (q : ℝ) * Real.exp (-lam * h) ≤ ((q : ℝ) - 1) + Real.exp (-lam * M) := by
    calc
      (q : ℝ) * Real.exp (-lam * h)
          ≤ (Real.exp (lam * h) * (((q : ℝ) - 1) + Real.exp (-lam * M))) * Real.exp (-lam * h) :=
            mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = (Real.exp (lam * h) * Real.exp (-lam * h)) * (((q : ℝ) - 1) + Real.exp (-lam * M)) := by
            ring
      _ = ((q : ℝ) - 1) + Real.exp (-lam * M) := by
            rw [← Real.exp_add]; simp
  linarith

/-! ## 3. End-to-End `ColdPriceSamplePF` → Birkar §4.4 Codimension-1 Multiplicity `< 1` Threshold -/

/-- **Usage B Chain** connecting the abstract `ColdPriceSamplePF` interface
(mirroring the inequality shape of `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.ProductFormulaAt`)
to the codimension-1 multiplicity `< 1` bound (necessary condition for klt).
Note: requires the **diagonal lower-comparison hypothesis** that for every `λ > 0`
there is a sample with `1 ≤ weight p`, `log q ≤ coldVal`, `localVal p ≤ softR 1 (-λ a p)`,
and `pf.archVal ≤ archVal` (with `archVal` independent of `λ`). -/
theorem coldPrice_pf_to_birkar_klt_threshold {Place : Type*} {q : ℕ} (hq : 0 < q)
    (S : Finset Place) (a : Place → Fin q → ℝ) (multB : Place → ℝ)
    {archVal b β t : ℝ}
    (ha_nonneg : ∀ p ∈ S, ∀ j, 0 ≤ a p j)
    (hpf_all : ∀ lam : ℝ, 0 < lam →
      ∃ pf : ColdPriceSamplePF Place,
        pf.places = S ∧
        (∀ p ∈ S, 1 ≤ pf.weight p) ∧
        Real.log q ≤ pf.coldVal ∧
        (∀ p ∈ S, pf.localVal p ≤ softR 1 (fun j => -lam * a p j)) ∧
        pf.scale = lam ∧
        pf.archVal ≤ archVal)
    (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hB_le : ∀ p ∈ S, multB p ≤ β)
    (hdenom : 0 < b * β + (q : ℝ) * archVal)
    (ht0 : 0 ≤ t) (ht_lt : t < (1 - β) / (b * β + (q : ℝ) * archVal)) :
    ∀ p ∈ S, multB p + t * ((∑ j : Fin q, a p j) + b * multB p) < 1 := by
  have hbound : ∀ lam : ℝ, 0 < lam →
      ∑ p ∈ S, diagLoss 1 (a p) lam ≤ lam * archVal := by
    intro lam hlam
    obtain ⟨pf, hS, hw, hcold, hloc, hsc, harch⟩ := hpf_all lam hlam
    have hgap := (coldPrice_pf_gap_bounds pf).1
    rw [hS, hsc] at hgap
    have hsum_le : ∑ p ∈ S, diagLoss 1 (a p) lam ≤
        ∑ p ∈ S, pf.weight p * (pf.coldVal - pf.localVal p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hd_nn : 0 ≤ diagLoss 1 (a p) lam :=
        diagLoss_nonneg hq zero_lt_one (ha_nonneg p hp) hlam.le
      have hdiff_le : diagLoss 1 (a p) lam ≤ pf.coldVal - pf.localVal p := by
        unfold diagLoss
        rw [one_mul]
        linarith [hcold, hloc p hp]
      have hw1 : 1 ≤ pf.weight p := hw p hp
      nlinarith
    have harch_mul : lam * pf.archVal ≤ lam * archVal :=
      mul_le_mul_of_nonneg_left harch hlam.le
    linarith
  exact birkar_klt_threshold_bound hq S a multB ha_nonneg hbound hb hβ0 hβ1 hB_le hdenom ht0 ht_lt

/-! ## 4. Concrete Worked Example: `2 × 3` Matrix `[diag(1, π³) | 0]` -/

/-- Exact invariant factors `a = ![0, 3]` for `[diag(1, π³) | 0]`. -/
def exExponents : Fin 2 → ℕ := ![0, 3]

/-- Concrete check linking `Fitt_0`, first derivative, second derivative, and rank-drop limit
for the rectangular morphism `[diag(1, π³) | 0] : R³ → R²`! -/
theorem example_2x3_smith_complete {R : Type*} [CommRing R] (π : R) :
    maxMinorIdeal (smithRectMatrix (p := 1) π exExponents) = Ideal.span ({π ^ 3} : Set R) ∧
    (2 : ℝ) * deriv (diagLoss 1 (fun j => (exExponents j : ℝ))) 0 = 3 ∧
    deriv (deriv (diagLoss 1 (fun j => (exExponents j : ℝ)))) 0 = -(9 / 4 : ℝ) ∧
    Tendsto (diagLoss 1 (fun j => (exExponents j : ℝ))) atTop (𝓝 (Real.log 2)) := by
  have hsum : ∑ j : Fin 2, exExponents j = 3 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [maxMinorIdeal_smithRectMatrix, hsum]
  · have h := smith_diagLoss_deriv_eq_fitt0_exp (q := 2) (by decide) exExponents
    rw [hsum] at h
    norm_num at h
    exact h
  · have h2 := (diagLoss_second_deriv_zero (m := 2) (by decide) zero_lt_one
      (fun j => (exExponents j : ℝ))).deriv
    rw [h2]
    norm_num [exExponents, Fin.sum_univ_two]
  · have ha : ∀ j : Fin 2, 0 ≤ (exExponents j : ℝ) := fun j => Nat.cast_nonneg _
    have hcard : (Finset.univ.filter fun j : Fin 2 => (exExponents j : ℝ) = 0).card = 1 := by
      rw [show (Finset.univ.filter fun j : Fin 2 => (exExponents j : ℝ) = 0) = {0} by
        ext j; fin_cases j <;> simp [exExponents]]
      rfl
    have ht := diagLoss_tendsto_rank_drop (m := 2) (by decide) zero_lt_one ha (k := 1) (by decide) hcard
    simpa using ht

end BirkarProblem6.UsageB

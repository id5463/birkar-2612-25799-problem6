import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic
import BirkarProblem6.TensorGeometry.PlacedTensorPrice
import BirkarProblem6.Core.NumericalData
import BirkarProblem6.Rules.PrincipalPartsAndForms

/-!
# Usage B: Simultaneous Adelic Comparison → Multiplicity, LCT/SLC Threshold, and Hodge Bounds

Connects OpenAI's arithmetic tensor geometry:
- `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.ProductFormulaAt`
  (proved in `openai/math` commit `d8a83e95f2784780115951f4e26343f0de305676`,
  `OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Global.lean`, `ColdPrice.exists_pf`)
- OpenAI Dec 14, 2026 preprint *Simultaneous adelic comparison and arithmetic tensor geometry*,
  Theorem 1.3 (`thm:A3`): `P_λ(T) ≤ H(T)` and `∑_p E_{λ,p}[H(T) - P_λ(T)] ≤ λ * h_∞(T)`.
- OpenAI Dec 11, 2026 preprint *Adelic comparison for tensors and Hodge filtrations*,
  Theorem A.1 (`thm:Aprices`) and §H1 (`sec:H1`).

to Birkar `arXiv:2612.25799v1` (Problem (6), §2.6 stable minimal models, §4.4 cokernel rules,
§5.2 jet rules):
- **Theorem B1 (`total_mult_le_of_simultaneous_comparison`)**:
  taking `λ → 0⁺` in `∑_p diagLoss 1 (a p) λ ≤ λ * h` yields `∑_p ∑_j a_{p,j} ≤ q * h`.
- **Theorem B2 (`single_place_mult_le` & `birkar_klt_threshold_bound`)**:
  for a boundary `B = c M` with `mult_p(B) ≤ β < 1` and `D_{Φ,B} = D_Φ + b B` with
  `mult_p(D_Φ) ≤ q * h`, the pair `(X, B + t D_{Φ,B})` stays klt in codimension 1
  uniformly for all `0 ≤ t < (1 - β) / (b * β + q * h)`!
- **Theorem B3 (`bad_place_count_bound`)**:
  Markov bound `#{p ∈ S | loss p λ ≥ δ} ≤ λ * h / δ` for arbitrary placed tensors.
- **Theorem B4 (`coldPrice_pf_gap_bounds`)**:
  direct bridge from `OAI`'s exact `ColdPrice.ProductFormulaAt` inequality to
  single-place gap bounds and weighted bad-place measure bounds.
- **Theorem B5 (`jet_rule_uniform_threshold`)**:
  end-to-end instantiation on Birkar's `m`-jet rule (`q = r_{d,m}`, `a = r_{d,m}`, `b = c_{d,m}`).
- **Theorem B6 (`hodge_displacement_nonvanishing` & `arch_width_shift_penalty`)**:
  Dec 11 §H1 finite-level entropy transfer + `W(S) + λ/2` archimedean soft-max bound.

Every theorem below accepts external comparison inputs as explicit structure hypotheses
and is proved with **zero `sorry` and zero custom axioms**.
-/

namespace BirkarProblem6.UsageB

open scoped BigOperators
open Filter Topology
open BirkarProblem6.TensorGeometry

/-! ## 1. Simultaneous Adelic Comparison Interface (Dec 14 `thm:A3` & OAI `ProductFormulaAt`) -/

/-- Interface capturing the exact quantitative output of OpenAI Dec 14 `thm:A3`
(or its function-field / DVR geometric analogue) on a finite set of places `S`. -/
structure SimultaneousComparisonBound (Place : Type*) where
  places : Finset Place
  loss : Place → ℝ → ℝ
  height : ℝ
  height_nonneg : 0 ≤ height
  loss_nonneg : ∀ p ∈ places, ∀ lam : ℝ, 0 < lam → 0 ≤ loss p lam
  sum_le : ∀ lam : ℝ, 0 < lam → ∑ p ∈ places, loss p lam ≤ lam * height

/-- **Theorem B3 (Bad-place count bound / Markov)**:
For ANY placed tensor (arbitrary order `k ≥ 2`) obeying simultaneous comparison,
the number of places with local loss at least `δ > 0` at scale `λ > 0` is at most `λ * h / δ`. -/
theorem bad_place_count_bound {Place : Type*}
    (C : SimultaneousComparisonBound Place)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    ((C.places.filter fun p => δ ≤ C.loss p lam).card : ℝ) ≤ lam * C.height / δ := by
  let bad := C.places.filter fun p => δ ≤ C.loss p lam
  have h1 : (bad.card : ℝ) * δ ≤ ∑ p ∈ bad, C.loss p lam := by
    calc
      (bad.card : ℝ) * δ = ∑ _p ∈ bad, δ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ bad, C.loss p lam :=
        Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
  have h2 : ∑ p ∈ bad, C.loss p lam ≤ ∑ p ∈ C.places, C.loss p lam :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
      C.loss_nonneg p hp lam hlam
  have h3 := C.sum_le lam hlam
  rw [le_div_iff₀ hδ]
  linarith

/-- Single-place loss bound: at every place `p₀ ∈ S`, `loss p₀ λ ≤ λ * h`. -/
theorem single_place_loss_le {Place : Type*}
    (C : SimultaneousComparisonBound Place)
    {p₀ : Place} (hp₀ : p₀ ∈ C.places) {lam : ℝ} (hlam : 0 < lam) :
    C.loss p₀ lam ≤ lam * C.height := by
  calc
    C.loss p₀ lam ≤ ∑ p ∈ C.places, C.loss p lam :=
      Finset.single_le_sum (fun p hp => C.loss_nonneg p hp lam hlam) hp₀
    _ ≤ lam * C.height := C.sum_le lam hlam

/-! ## 2. Theorem B1 & B2: Multiplicity Sum and Codimension-1 KLT/SLC Threshold Bounds -/

/-- **Theorem B1 (`total_mult_le_of_simultaneous_comparison`)**:
If a morphism `Φ` of rank `q ≥ 1` has Smith invariant-factor valuation exponents
`a p : Fin q → ℝ` (all `≥ 0`, i.e., `ord_E(d_{p,j})`) over places `p ∈ S`, and satisfies
the simultaneous comparison inequality `∑ p ∈ S, diagLoss 1 (a p) λ ≤ λ * h` for all `λ > 0`,
then taking `λ → 0⁺` via `diagLoss_hasDerivAt_zero` yields the exact global multiplicity bound:
`∑ p ∈ S, ∑ j : Fin q, a p j ≤ q * h`. -/
theorem total_mult_le_of_simultaneous_comparison {Place : Type*} {q : ℕ} (hq : 0 < q)
    (S : Finset Place) (a : Place → Fin q → ℝ) (h : ℝ)
    (hbound : ∀ lam : ℝ, 0 < lam →
      ∑ p ∈ S, diagLoss 1 (a p) lam ≤ lam * h) :
    ∑ p ∈ S, ∑ j : Fin q, a p j ≤ (q : ℝ) * h := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let F : ℝ → ℝ := fun lam => ∑ p ∈ S, diagLoss 1 (a p) lam
  have hF0 : F 0 = 0 := by
    simp [F, diagLoss_zero hq zero_lt_one]
  have hderiv : HasDerivAt F (∑ p ∈ S, (∑ j : Fin q, a p j) / (q : ℝ)) 0 :=
    HasDerivAt.fun_sum fun p _ => diagLoss_hasDerivAt_zero hq zero_lt_one (a p)
  have hslope : Tendsto (fun lam : ℝ => (F lam - F 0) / lam) (𝓝[>] 0)
      (𝓝 (∑ p ∈ S, (∑ j : Fin q, a p j) / (q : ℝ))) := by
    have ht := hderiv.tendsto_slope_zero_right
    simpa [smul_eq_mul, inv_mul_eq_div] using ht
  have hle_ev : ∀ᶠ lam in 𝓝[>] (0 : ℝ), (F lam - F 0) / lam ≤ h := by
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    have hlam_pos : 0 < lam := hlam
    rw [hF0, sub_zero, div_le_iff₀ hlam_pos, mul_comm]
    exact hbound lam hlam_pos
  have hmean_le : ∑ p ∈ S, (∑ j : Fin q, a p j) / (q : ℝ) ≤ h :=
    le_of_tendsto hslope hle_ev
  rw [← Finset.sum_div, div_le_iff₀ hq_pos] at hmean_le
  linarith

/-- Same Theorem B1 for an arbitrary positive geometric width `w = W(S) > 0`
(the width `w` cancels completely in the `λ → 0⁺` derivative!). -/
theorem total_mult_le_of_width_comparison {Place : Type*} {q : ℕ} (hq : 0 < q)
    {w : ℝ} (hw : 0 < w) (S : Finset Place) (a : Place → Fin q → ℝ) (h : ℝ)
    (hbound : ∀ lam : ℝ, 0 < lam →
      ∑ p ∈ S, diagLoss w (a p) lam ≤ lam * h) :
    ∑ p ∈ S, ∑ j : Fin q, a p j ≤ (q : ℝ) * h := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let F : ℝ → ℝ := fun lam => ∑ p ∈ S, diagLoss w (a p) lam
  have hF0 : F 0 = 0 := by simp [F, diagLoss_zero hq hw]
  have hderiv : HasDerivAt F (∑ p ∈ S, (∑ j : Fin q, a p j) / (q : ℝ)) 0 :=
    HasDerivAt.fun_sum fun p _ => diagLoss_hasDerivAt_zero hq hw (a p)
  have hslope : Tendsto (fun lam : ℝ => (F lam - F 0) / lam) (𝓝[>] 0)
      (𝓝 (∑ p ∈ S, (∑ j : Fin q, a p j) / (q : ℝ))) := by
    have ht := hderiv.tendsto_slope_zero_right
    simpa [smul_eq_mul, inv_mul_eq_div] using ht
  have hle_ev : ∀ᶠ lam in 𝓝[>] (0 : ℝ), (F lam - F 0) / lam ≤ h := by
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    have hlam_pos : 0 < lam := hlam
    rw [hF0, sub_zero, div_le_iff₀ hlam_pos, mul_comm]
    exact hbound lam hlam_pos
  have hmean_le : ∑ p ∈ S, (∑ j : Fin q, a p j) / (q : ℝ) ≤ h :=
    le_of_tendsto hslope hle_ev
  rw [← Finset.sum_div, div_le_iff₀ hq_pos] at hmean_le
  linarith

/-- Single-place multiplicity bound deduced from Theorem B1. -/
theorem single_place_mult_le {Place : Type*} {q : ℕ} (hq : 0 < q)
    (S : Finset Place) (a : Place → Fin q → ℝ) (h : ℝ)
    (ha_nonneg : ∀ p ∈ S, ∀ j, 0 ≤ a p j)
    (hbound : ∀ lam : ℝ, 0 < lam → ∑ p ∈ S, diagLoss 1 (a p) lam ≤ lam * h)
    {p₀ : Place} (hp₀ : p₀ ∈ S) :
    ∑ j : Fin q, a p₀ j ≤ (q : ℝ) * h := by
  calc
    ∑ j : Fin q, a p₀ j ≤ ∑ p ∈ S, ∑ j : Fin q, a p j :=
      Finset.single_le_sum (fun p hp => Finset.sum_nonneg fun j _ => ha_nonneg p hp j) hp₀
    _ ≤ (q : ℝ) * h := total_mult_le_of_simultaneous_comparison hq S a h hbound

/-- Finite support bound for integer-valued rank drops: if each place `p ∈ S`
with a nonzero Smith exponent has `∑ j, a p j ≥ 1`, then at most `q * h` places
can exhibit any codimension-1 degeneration at all! -/
theorem degen_place_count_le {Place : Type*} {q : ℕ} (hq : 0 < q)
    (S : Finset Place) (a : Place → Fin q → ℝ) (h : ℝ)
    (ha_nonneg : ∀ p ∈ S, ∀ j, 0 ≤ a p j)
    (hbound : ∀ lam : ℝ, 0 < lam → ∑ p ∈ S, diagLoss 1 (a p) lam ≤ lam * h) :
    ((S.filter fun p => (1 : ℝ) ≤ ∑ j : Fin q, a p j).card : ℝ) ≤ (q : ℝ) * h := by
  let bad := S.filter fun p => (1 : ℝ) ≤ ∑ j : Fin q, a p j
  calc
    (bad.card : ℝ) = ∑ _p ∈ bad, (1 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ bad, ∑ j : Fin q, a p j :=
      Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
    _ ≤ ∑ p ∈ S, ∑ j : Fin q, a p j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
        Finset.sum_nonneg fun j _ => ha_nonneg p hp j
    _ ≤ (q : ℝ) * h := total_mult_le_of_simultaneous_comparison hq S a h hbound

/-- **Theorem B2 (Birkar §4.4 Uniform Codimension-1 LC/KLT Threshold Bound)**:
For a Birkar cokernel divisor `D_{Φ,B} = D_Φ + b B` with `b ≥ 0`, boundary
multiplicity `mult_p(B) ≤ β < 1`, and height-bounded morphism multiplicity
`mult_p(D_Φ) ≤ q * h`, we have:
- `mult_p(B + t D_{Φ,B}) ≤ 1` (codimension-1 lc) for all `0 ≤ t ≤ (1 - β) / (b * β + q * h)`;
- `mult_p(B + t D_{Φ,B}) < 1` (codimension-1 klt) for all `0 ≤ t < (1 - β) / (b * β + q * h)`. -/
theorem birkar_lc_threshold_bound {Place : Type*} {q : ℕ} (hq : 0 < q)
    (S : Finset Place) (a : Place → Fin q → ℝ) (multB : Place → ℝ)
    {h b β t : ℝ}
    (ha_nonneg : ∀ p ∈ S, ∀ j, 0 ≤ a p j)
    (hbound : ∀ lam : ℝ, 0 < lam → ∑ p ∈ S, diagLoss 1 (a p) lam ≤ lam * h)
    (hb : 0 ≤ b) (_hβ0 : 0 ≤ β) (_hβ1 : β < 1)
    (hB_le : ∀ p ∈ S, multB p ≤ β)
    (hdenom : 0 < b * β + (q : ℝ) * h)
    (ht0 : 0 ≤ t) (ht_le : t ≤ (1 - β) / (b * β + (q : ℝ) * h)) :
    ∀ p ∈ S, multB p + t * ((∑ j : Fin q, a p j) + b * multB p) ≤ 1 := by
  intro p hp
  have hD_le : ∑ j : Fin q, a p j ≤ (q : ℝ) * h :=
    single_place_mult_le hq S a h ha_nonneg hbound hp
  have hBp : multB p ≤ β := hB_le p hp
  have hstep : multB p + t * ((∑ j : Fin q, a p j) + b * multB p) ≤
      β + t * (b * β + (q : ℝ) * h) := by
    have : 0 ≤ t * b := mul_nonneg ht0 hb
    nlinarith
  have ht_mul : t * (b * β + (q : ℝ) * h) ≤ 1 - β :=
    (le_div_iff₀ hdenom).mp ht_le
  linarith

theorem birkar_klt_threshold_bound {Place : Type*} {q : ℕ} (hq : 0 < q)
    (S : Finset Place) (a : Place → Fin q → ℝ) (multB : Place → ℝ)
    {h b β t : ℝ}
    (ha_nonneg : ∀ p ∈ S, ∀ j, 0 ≤ a p j)
    (hbound : ∀ lam : ℝ, 0 < lam → ∑ p ∈ S, diagLoss 1 (a p) lam ≤ lam * h)
    (hb : 0 ≤ b) (_hβ0 : 0 ≤ β) (_hβ1 : β < 1)
    (hB_le : ∀ p ∈ S, multB p ≤ β)
    (hdenom : 0 < b * β + (q : ℝ) * h)
    (ht0 : 0 ≤ t) (ht_lt : t < (1 - β) / (b * β + (q : ℝ) * h)) :
    ∀ p ∈ S, multB p + t * ((∑ j : Fin q, a p j) + b * multB p) < 1 := by
  intro p hp
  have hD_le : ∑ j : Fin q, a p j ≤ (q : ℝ) * h :=
    single_place_mult_le hq S a h ha_nonneg hbound hp
  have hBp : multB p ≤ β := hB_le p hp
  have hstep : multB p + t * ((∑ j : Fin q, a p j) + b * multB p) ≤
      β + t * (b * β + (q : ℝ) * h) := by
    have : 0 ≤ t * b := mul_nonneg ht0 hb
    nlinarith
  have ht_mul : t * (b * β + (q : ℝ) * h) < 1 - β :=
    (lt_div_iff₀ hdenom).mp ht_lt
  linarith

/-- **Theorem B5 (End-to-end instantiation on Birkar's `m`-jet rule, `B = 0`)**:
For a klt minimal model with zero boundary (`β = 0`), rank `q = r(d, m) = C(d + m, d)`,
and tensor height bound `h > 0`, the jet divisor `R_m(X, A)` has codimension-1 klt
threshold at least `1 / (r(d, m) * h)`. -/
theorem jet_rule_uniform_klt_threshold {Place : Type*} (d m : ℕ)
    (S : Finset Place) (a : Place → Fin (Rules.r d m) → ℝ)
    {h t : ℝ} (hh : 0 < h)
    (ha_nonneg : ∀ p ∈ S, ∀ j, 0 ≤ a p j)
    (hbound : ∀ lam : ℝ, 0 < lam →
      ∑ p ∈ S, diagLoss 1 (a p) lam ≤ lam * h)
    (ht0 : 0 ≤ t) (ht_lt : t < 1 / ((Rules.r d m : ℝ) * h)) :
    ∀ p ∈ S, t * (∑ j : Fin (Rules.r d m), a p j) < 1 := by
  have hr : 0 < Rules.r d m := Rules.r_pos d m
  have hr_pos : (0 : ℝ) < Rules.r d m := Nat.cast_pos.mpr hr
  have hden : 0 < (Rules.c d m : ℝ) * 0 + (Rules.r d m : ℝ) * h := by
    simp only [mul_zero, zero_add]; exact mul_pos hr_pos hh
  have hklt := birkar_klt_threshold_bound hr S a (fun _ => 0)
    ha_nonneg hbound (Nat.cast_nonneg _) le_rfl zero_lt_one (fun _ _ => le_rfl)
    hden ht0 (by simpa [sub_zero, mul_zero, zero_add] using ht_lt)
  intro p hp
  simpa using hklt p hp

/-! ## 3. Theorem B4: Direct Bridge to `openai/math`'s `ColdPrice.ProductFormulaAt` -/

/-- Abstract finite-sample inequality capturing the shape of
`OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.ProductFormulaAt`
(`OAI/NumberTheory/ExtendedRiemannHypothesis/Price/ProductFormula.lean`, lines 69–77).
Note: omits `T ≠ 0`, `IsIntegral ℤ (T x)`, the `Sample` structure (`av_map`, `upper`),
and the explicit Euclidean definition of `Price.arch T`. -/
structure ColdPriceSamplePF (FinPlace : Type*) where
  places : Finset FinPlace
  weight : FinPlace → ℝ
  weight_nonneg : ∀ v ∈ places, 0 ≤ weight v
  coldVal : ℝ
  localVal : FinPlace → ℝ
  local_le_cold : ∀ v ∈ places, localVal v ≤ coldVal
  scale : ℝ
  scale_pos : 0 < scale
  archVal : ℝ
  pf_ineq : 0 ≤ (∑ v ∈ places, weight v * (localVal v - coldVal)) + scale * archVal

/-- **Theorem B4**: Rearranging `OAI`'s exact `ColdPrice.ProductFormulaAt` inequality
gives total weighted gap bound, single-place gap bound, and weighted bad-place measure bound! -/
theorem coldPrice_pf_gap_bounds {FinPlace : Type*} (pf : ColdPriceSamplePF FinPlace) :
    (∑ v ∈ pf.places, pf.weight v * (pf.coldVal - pf.localVal v) ≤ pf.scale * pf.archVal) ∧
    (∀ v ∈ pf.places, pf.weight v * (pf.coldVal - pf.localVal v) ≤ pf.scale * pf.archVal) ∧
    (∀ δ : ℝ, 0 < δ →
      (∑ v ∈ pf.places.filter (fun v => δ ≤ pf.coldVal - pf.localVal v), pf.weight v) ≤
        pf.scale * pf.archVal / δ) := by
  have hsum :
      ∑ v ∈ pf.places, pf.weight v * (pf.coldVal - pf.localVal v) ≤ pf.scale * pf.archVal := by
    have hneg :
        ∑ v ∈ pf.places, pf.weight v * (pf.coldVal - pf.localVal v) =
          -(∑ v ∈ pf.places, pf.weight v * (pf.localVal v - pf.coldVal)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    linarith [pf.pf_ineq, hneg]
  have hterm_nn : ∀ v ∈ pf.places, 0 ≤ pf.weight v * (pf.coldVal - pf.localVal v) :=
    fun v hv => mul_nonneg (pf.weight_nonneg v hv) (sub_nonneg.mpr (pf.local_le_cold v hv))
  refine ⟨hsum, fun v hv => le_trans (Finset.single_le_sum hterm_nn hv) hsum, ?_⟩
  intro δ hδ
  let bad := pf.places.filter fun v => δ ≤ pf.coldVal - pf.localVal v
  have h1 : (∑ v ∈ bad, pf.weight v) * δ ≤
      ∑ v ∈ bad, pf.weight v * (pf.coldVal - pf.localVal v) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hv).2
        (pf.weight_nonneg v (Finset.mem_filter.mp hv).1)
  have h2 : ∑ v ∈ bad, pf.weight v * (pf.coldVal - pf.localVal v) ≤
      ∑ v ∈ pf.places, pf.weight v * (pf.coldVal - pf.localVal v) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun v hv _ => hterm_nn v hv
  rw [le_div_iff₀ hδ]
  linarith

/-! ## 4. Theorem B6: Dec 11 Hodge-Filtration Width Shift & Non-Vanishing Transfer -/

/-- Exact archimedean inflation bound for Dec 11 `thm:Aprices`:
replacing `W(S)` by `W(S) + λ / 2` increases `softR` by at most `(λ / 2) * log m`. -/
theorem arch_width_shift_penalty {m : ℕ} (hm : 0 < m) {W lam : ℝ}
    (hW : 0 < W) (hlam : 0 < lam) (a : Fin m → ℝ) :
    softR W a ≤ softR (W + lam / 2) a ∧
      softR (W + lam / 2) a ≤ softR W a + (lam / 2) * Real.log m := by
  have hle : W ≤ W + lam / 2 := by linarith
  refine ⟨softR_le_of_width_le hm hW hle a, ?_⟩
  have h := softR_width_le_add_log hm hW hle a
  simpa [add_sub_cancel_left] using h

/-- Exact non-vanishing transfer from Dec 11 `sec:H1` (comparison of Hodge-filtration
displacements at reference vs comparison embeddings): if the finite-level entropy bound
gives `η ≤ dispRef`, the adelic comparison gap satisfies `|dispRef - dispCmp| ≤ δ`, and
`δ < η`, then `dispCmp > 0` (so the canonical VHS degeneracy morphism is nontrivial!). -/
theorem hodge_displacement_nonvanishing {dispRef dispCmp η δ : ℝ}
    (hent : η ≤ dispRef) (hgap : |dispRef - dispCmp| ≤ δ) (hlt : δ < η) :
    0 < dispCmp := by
  have := (abs_le.mp hgap).2
  linarith

/-- Sign-convention reconciliation between Dec 11 `thm:Aprices` (`P_v(T) ≤ H(T) + λ log F_v(T)`,
`∑_v n_v (E P_v(T) - H(T)) ≥ 0`) and Dec 14 `thm:A3` (total gap `≤ λ h_∞(T)`):
for an integral tensor (`log F_v(T) ≤ 0` at finite places `v`), the weighted sum of
nonnegative local gaps is bounded by `λ` times the archimedean Frobenius height! -/
theorem dec11_implies_dec14_gap_sum {Place : Type*}
    (places : Finset Place) (isInf : Place → Prop) [DecidablePred isInf]
    (n : Place → ℝ) (EP H logF : Place → ℝ) {lam : ℝ}
    (hn : ∀ v ∈ places, 0 ≤ n v) (hlam : 0 ≤ lam)
    (hpf : 0 ≤ ∑ v ∈ places, n v * (EP v - H v))
    (hint : ∀ v ∈ places, ¬ isInf v → logF v ≤ 0) :
    ∑ v ∈ places, n v * (H v + lam * logF v - EP v) ≤
      lam * ∑ v ∈ places.filter isInf, n v * logF v := by
  have hsplit :
      ∑ v ∈ places, n v * (H v + lam * logF v - EP v) =
        -(∑ v ∈ places, n v * (EP v - H v)) +
          lam * ∑ v ∈ places, n v * logF v := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hF_le : ∑ v ∈ places, n v * logF v ≤ ∑ v ∈ places.filter isInf, n v * logF v := by
    rw [← Finset.sum_filter_add_sum_filter_not places isInf]
    have hnonpos : ∑ v ∈ places.filter (fun v => ¬ isInf v), n v * logF v ≤ 0 :=
      Finset.sum_nonpos fun v hv => by
        have hv' := Finset.mem_filter.mp hv
        exact mul_nonpos_of_nonneg_of_nonpos (hn v hv'.1) (hint v hv'.1 hv'.2)
    linarith
  rw [hsplit]
  nlinarith

end BirkarProblem6.UsageB

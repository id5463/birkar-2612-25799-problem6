import Mathlib
import BirkarProblem6.TensorGeometry.PlacedTensorPrice
import BirkarProblem6.TensorGeometry.MatrixAndHeightProof
import BirkarProblem6.TensorGeometry.GeneralHMTCBridge
import BirkarProblem6.TensorGeometry.ColdPriceWeierstrassBridge
import BirkarProblem6.TensorGeometry.ColdPriceArchBridge
import BirkarProblem6.TensorGeometry.Codim2WeightedPrice
import BirkarProblem6.StringTheory.Cy3CodimTwoCollision
import BirkarProblem6.StringTheory.Weierstrass7Brane

/-!
# Arithmetic Tensor Geometry Gaps 2–5: Tight Order-3 Bound, Codim-1 Blind Spot, `WeakSimAdelicInput`, and Tensor Multiplicativity

Companion module closing **Gaps 2, 3, 4, and 5** of the repository's Arithmetic Tensor
Geometry (ATG) integration (Gap 1, the full global `k(t)` function-field product formula,
is handled separately in the sibling module `FunctionFieldKTPrice.lean`, so this file
introduces zero duplicate function-field definitions):

1. **Gap 2 — Exact tight order-3 `2 × 2 × 2` `cayleyHyperdet` height-multiplicity & `diagLoss` bound**
   (sharpening `GeneralHMTCBridge.two_mul_abs_cayleyHyperdet_le_frobSq3_sq`'s constant `1/2`
   to the exact optimal constant `C = 1/4`, attained at `diagTensor3 1 1`):
   - `cayleyHyperdet_frobSlice_identity`: exact three-square identity
     `s₀ · s₁ - cayleyHyperdet T = T₁² + T₂² + T₃²` over `ℝ`;
   - `four_mul_abs_cayleyHyperdet_le_frobSq3_sq`, `cayleyHyperdet_abs_le_mul_frobSq_sq`,
     `cayleyHyperdet_abs_le_mul_frobSq_sq_int`:
     `|cayleyHyperdet T| ≤ (1 / 4) · (∑ T_{ijk}²)²` (sharpness proved in
     `cayleyHyperdet_sharpness_diagTensor3_one`);
   - `cayleyHyperdet_primeFactors_log_le_tight`:
     `∑ p ∈ |Det T|.primeFactors, v_p(|Det T|) · log p ≤ 2 · log (∑ T_{ijk}²) + log (1 / 4)`;
   - `price_arch_tensor222_eq_half_log` and `cayleyHyperdet_log_le_four_mul_price_arch`:
     `log |Det T| ≤ 4 · Price.arch (intTensor222ToQ T) + log (1 / 4)`;
   - `tensor222_hyperdet_diagLoss_tight_comparison` (sharpening the `-log 2` penalty to
     `log (1 / 4) = -2 log 2` for every width `w > 0`) and explicit instantiation
     `nondiagTensor3_tight_height_and_diagLoss` (`cayleyHyperdet = 5`, `‖T‖_F² = 5`,
     all three `2 × 4` flattenings have `maxMinorIdeal = ⊤`).

2. **Gap 3 — Codim-1 `PriceInput` blind-spot No-Go theorem on `g_m = s⁵ t⁵ (s + t^m)`**:
   - `tangentIIstarCodim1PriceInput : PriceInput ℕ (Fin 3) 1` tracking the three codim-1
     branches `{s = 0, t = 0, s + t^{m+1} = 0}` with discriminant orders `10, 10, 2`
     (total `22`, `width = 1`, `height _ = 22`);
   - `tangentIIstarCodim1PriceInput_uniform_height`: `UniformFamilyHeightBound ... 22`;
   - `tangentIIstar_codim1_blind_spot_no_go` and `tangentIIstar_codim1_safe_fails_codim2`:
     `uniform_family_codim1_klt_threshold` succeeds with uniform `t₀ = (1 - β) / (b * β + 22)`
     on all three codim-1 branches (explicitly `t₀ = 1 / 22` at `b = β = 0`), yet for every
     `δ > 0` there exist `m ≥ 1` and `u ∈ (0, δ)` with `codimTwoPairLogDisc m u < 0`
     (explicitly `m = 1, u = 1 / 66 ∈ (0, 1 / 22)` gives `codimTwoPairLogDisc 1 (1 / 66) = -1 < 0`);
   - `not_uniform_codim1_priceInput_implies_codim2_lct`: no uniform codim-1 `PriceInput`
     height bound can block codim-2 `(4, 6)` collapse; ATG must act on weighted centres/slices
     (as in `Codim2WeightedPrice.lean`).

3. **Gap 4 — `WeakSimAdelicInput` → `PriceInput` → `uniform_family_codim1_klt_threshold`**:
   - `WeakSimAdelicInput`: explicit hypothesis structure capturing the minimal `t`-independent,
     sample-level dominance bridge missing between `ColdPrice.ProductFormulaAt` and
     `SimAdelic` Theorem 1.3;
   - `WeakSimAdelicInput.toPriceInput` and `weakSimAdelic_implies_uniform_codim1_threshold`;
   - `diagLoss_one_singleton_eq`, `diagLoss_one_le_of_mean_le`,
     `sylvesterCubic_price_arch_eq_and_le`, and `exists_bounded_weierstrass_weakSimAdelicInput`
     tying `Price.arch (intMatrixToQ (sylvesterCubic f g)) = (1 / 2) log (29 + 5 f² + 2 g²)`
     directly to `exists_bounded_weierstrass_priceInput`'s height `log √(29 + 7 M²)`.

   **Honest scope note on Gap 4**: upstream `ColdPrice.exists_pf` produces existential thermal
   samples `∃ P : ∀ v : s, ColdPrice.Sample H i t v` that may depend on `(T, s, t)`, and does
   not supply a lower bound `diagLoss w (exp x p) λ ≤ w_p · (H(x) - P_p(x, λ))`. Therefore
   `ColdPrice.exists_pf` does **not** by itself instantiate `WeakSimAdelicInput`; closing that
   gap is precisely `SimAdelic` Theorem 1.3.

4. **Gap 5 — Tensor product / fiber-product multiplicativity (`A ⊗ₖ B`, `tmul`, and `tpow`)**:
   - `kronecker_frobeniusNormSq_mul`: `‖A ⊗ₖ B‖_F² = ‖A‖_F² · ‖B‖_F²`;
   - `price_arch_int_kronecker_add`, `price_arch_int_tmul_add`, `price_arch_int_tpow_mul`:
     exact `Price.arch` additivity under `⊗ₖ` and `tmul`, and exact `n *` homogeneity under `tpow`;
   - `kronecker_sylvesterCubic_det` (`det = Δ₁⁵ · Δ₂⁵` via `Matrix.det_kronecker`),
     `price_arch_sylvesterCubic_kronecker`,
     `coldPrice_sylvesterCubic_kronecker_productFormula`, and
     `coldPrice_sylvesterCubic_tmul_and_tpow` (combining `ColdPrice.val_tmul`,
     `Price.cost_tpow`, `Price.arch`, and `ColdPrice.exists_pf ℚ`);
   - `diagLoss_shift_const`, `diagLoss_smul_width_lam`, and `diagLoss_sylvester_pair_tensor_add`.
-/

namespace BirkarProblem6.TensorGeometry

open scoped BigOperators Matrix Kronecker
open BirkarProblem6.Rules
open BirkarProblem6.UsageB
open BirkarProblem6.StringTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith

/-! ## 1. Gap 2 — Sharp Order-3 `2 × 2 × 2` `cayleyHyperdet` Bound (`C = 1/4`) -/

private theorem cayleyHyperdet_coe_real (T : Tensor222 ℤ) :
    cayleyHyperdet (fun i j k => (T i j k : ℝ)) = ((cayleyHyperdet T : ℤ) : ℝ) := by
  dsimp [cayleyHyperdet]
  push_cast
  rfl

/-- Exact three-square identity relating slice Frobenius norms and Cayley's `2 × 2 × 2`
hyperdeterminant: `s₀ · s₁ - cayleyHyperdet T = T₁² + T₂² + T₃²` (yielding the sharp
upper bound `cayleyHyperdet T ≤ s₀ · s₁`). -/
theorem cayleyHyperdet_frobSlice_identity (T : Tensor222 ℝ) :
    let a000 := T 0 0 0; let a001 := T 0 0 1; let a010 := T 0 1 0; let a011 := T 0 1 1
    let a100 := T 1 0 0; let a101 := T 1 0 1; let a110 := T 1 1 0; let a111 := T 1 1 1
    let s0 : ℝ := a000 ^ 2 + a001 ^ 2 + a010 ^ 2 + a011 ^ 2
    let s1 : ℝ := a100 ^ 2 + a101 ^ 2 + a110 ^ 2 + a111 ^ 2
    s0 * s1 - cayleyHyperdet T =
      (a000 * a100 + a001 * a101 + a010 * a110 + a011 * a111) ^ 2 +
      (a000 * a101 + a010 * a111 - a001 * a100 - a011 * a110) ^ 2 +
      (a000 * a110 + a001 * a111 - a010 * a100 - a011 * a101) ^ 2 := by
  dsimp [cayleyHyperdet]
  ring

/-- **Optimal archimedean bound for Cayley's `2 × 2 × 2` hyperdeterminant**:
`4 * |cayleyHyperdet T| ≤ (frobSq3 T) ^ 2`, improving
`GeneralHMTCBridge.two_mul_abs_cayleyHyperdet_le_frobSq3_sq` to the sharp constant `C = 1/4`. -/
theorem four_mul_abs_cayleyHyperdet_le_frobSq3_sq (T : Tensor222 ℝ) :
    4 * |cayleyHyperdet T| ≤ (frobSq3 T) ^ 2 := by
  set a000 := T 0 0 0; set a001 := T 0 0 1; set a010 := T 0 1 0; set a011 := T 0 1 1
  set a100 := T 1 0 0; set a101 := T 1 0 1; set a110 := T 1 1 0; set a111 := T 1 1 1
  set s0 : ℝ := a000 ^ 2 + a001 ^ 2 + a010 ^ 2 + a011 ^ 2
  set s1 : ℝ := a100 ^ 2 + a101 ^ 2 + a110 ^ 2 + a111 ^ 2
  have hfrob : frobSq3 T = s0 + s1 := by
    simp only [frobSq3, Fin.sum_univ_two, s0, s1]; ring
  have hupper : cayleyHyperdet T ≤ s0 * s1 := by
    have hident : s0 * s1 - cayleyHyperdet T =
        (a000 * a100 + a001 * a101 + a010 * a110 + a011 * a111) ^ 2 +
        (a000 * a101 + a010 * a111 - a001 * a100 - a011 * a110) ^ 2 +
        (a000 * a110 + a001 * a111 - a010 * a100 - a011 * a101) ^ 2 := by
      dsimp [cayleyHyperdet]; ring
    linarith [
      sq_nonneg (a000 * a100 + a001 * a101 + a010 * a110 + a011 * a111),
      sq_nonneg (a000 * a101 + a010 * a111 - a001 * a100 - a011 * a110),
      sq_nonneg (a000 * a110 + a001 * a111 - a010 * a100 - a011 * a101)]
  set A : ℝ := a000 * a011 - a001 * a010
  set C : ℝ := a100 * a111 - a101 * a110
  set B : ℝ := a000 * a111 + a011 * a100 - a001 * a110 - a010 * a101
  have hA_bound : 2 * |A| ≤ s0 := by
    have h : |2 * A| ≤ s0 := abs_le.mpr
      ⟨by dsimp [A, s0]; linarith [sq_nonneg (a000 + a011), sq_nonneg (a001 - a010)],
       by dsimp [A, s0]; linarith [sq_nonneg (a000 - a011), sq_nonneg (a001 + a010)]⟩
    rwa [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hC_bound : 2 * |C| ≤ s1 := by
    have h : |2 * C| ≤ s1 := abs_le.mpr
      ⟨by dsimp [C, s1]; linarith [sq_nonneg (a100 + a111), sq_nonneg (a101 - a110)],
       by dsimp [C, s1]; linarith [sq_nonneg (a100 - a111), sq_nonneg (a101 + a110)]⟩
    rwa [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hAC : 4 * |A * C| ≤ s0 * s1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg A, abs_nonneg C, hA_bound, hC_bound]
  have hlower : -(s0 * s1) ≤ cayleyHyperdet T := by
    rw [cayleyHyperdet_eq_disc]
    have hAC_le : 4 * A * C ≤ s0 * s1 := by
      have hself : A * C ≤ |A * C| := le_abs_self (A * C)
      linarith
    linarith [sq_nonneg B]
  have habs : |cayleyHyperdet T| ≤ s0 * s1 := abs_le.mpr ⟨hlower, hupper⟩
  have hamgm : 4 * (s0 * s1) ≤ (s0 + s1) ^ 2 := by nlinarith [sq_nonneg (s0 - s1)]
  rw [hfrob]
  linarith

/-- Sharp constant `C = 1 / 4` form of the `cayleyHyperdet` upper bound over `ℝ`:
`|cayleyHyperdet T| ≤ (1 / 4) * (∑ i, ∑ j, ∑ k, (T i j k)^2)^2`. -/
theorem cayleyHyperdet_abs_le_mul_frobSq_sq (T : Tensor222 ℝ) :
    |cayleyHyperdet T| ≤
      (1 / 4 : ℝ) * (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, (T i j k) ^ 2) ^ 2 := by
  have h := four_mul_abs_cayleyHyperdet_le_frobSq3_sq T
  change 4 * |cayleyHyperdet T| ≤ (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, (T i j k) ^ 2) ^ 2 at h
  linarith

/-- Sharp constant `C = 1 / 4` form of the `cayleyHyperdet` upper bound over `ℤ`. -/
theorem cayleyHyperdet_abs_le_mul_frobSq_sq_int (T : Tensor222 ℤ) :
    |((cayleyHyperdet T : ℤ) : ℝ)| ≤
      (1 / 4 : ℝ) * (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, (T i j k : ℝ) ^ 2) ^ 2 := by
  rw [← cayleyHyperdet_coe_real T]
  exact cayleyHyperdet_abs_le_mul_frobSq_sq (fun i j k => (T i j k : ℝ))

/-- Exact sharpness witness: `diagTensor3 1 1` achieves equality in
`|cayleyHyperdet T| = (1 / 4) * (frobSq3 T) ^ 2` (`1 = (1 / 4) * 2 ^ 2`). -/
theorem cayleyHyperdet_sharpness_diagTensor3_one :
    cayleyHyperdet (diagTensor3 1 1) = 1 ∧
    frobSq3 (fun i j k => (diagTensor3 1 1 i j k : ℝ)) = 2 ∧
    |((cayleyHyperdet (diagTensor3 1 1) : ℤ) : ℝ)| =
      (1 / 4 : ℝ) * (frobSq3 (fun i j k => (diagTensor3 1 1 i j k : ℝ))) ^ 2 := by
  have hdet : cayleyHyperdet (diagTensor3 1 1) = 1 := by
    simp [cayleyHyperdet, diagTensor3]
  have hfrob : frobSq3 (fun i j k => (diagTensor3 1 1 i j k : ℝ)) = 2 := by
    simp [frobSq3, Fin.sum_univ_two, diagTensor3]
    norm_num
  refine ⟨hdet, hfrob, ?_⟩
  rw [hdet, hfrob]
  norm_num

/-- Exact `Price.arch` formula for any `2 × 2 × 2` integer tensor with positive Frobenius norm. -/
theorem price_arch_tensor222_eq_half_log (T : Tensor222 ℤ)
    (hpos : 0 < frobSq3 (fun i j k => (T i j k : ℝ))) :
    Price.arch (intTensor222ToQ T) =
      (1 / 2 : ℝ) * Real.log (frobSq3 (fun i j k => (T i j k : ℝ))) := by
  have hsum_eq :
      ∑ ijk : Fin 2 × Fin 2 × Fin 2, ((T ijk.1 ijk.2.1 ijk.2.2 : ℤ) : ℝ) ^ 2 =
        frobSq3 (fun i j k => (T i j k : ℝ)) := by
    simp [Fintype.sum_prod_type, frobSq3]
  have hpos' : 0 < ∑ ijk : Fin 2 × Fin 2 × Fin 2, ((T ijk.1 ijk.2.1 ijk.2.2 : ℤ) : ℝ) ^ 2 := by
    rwa [hsum_eq]
  have h := price_arch_int_eq_half_log
    (fun ijk : Fin 2 × Fin 2 × Fin 2 => T ijk.1 ijk.2.1 ijk.2.2) hpos'
  have heq : (fun ijk : Fin 2 × Fin 2 × Fin 2 => ((T ijk.1 ijk.2.1 ijk.2.2 : ℤ) : ℚ)) =
      intTensor222ToQ T := rfl
  rw [heq, hsum_eq] at h
  exact h

private theorem tensor222_frobSq_pos_and_log_natAbs_le (T : Tensor222 ℤ)
    (hDet : cayleyHyperdet T ≠ 0) :
    let TR : Tensor222 ℝ := fun i j k => (T i j k : ℝ)
    let N : ℕ := (cayleyHyperdet T).natAbs
    0 < N ∧ 0 < frobSq3 TR ∧
    Real.log (N : ℝ) ≤ 2 * Real.log (frobSq3 TR) + Real.log (1 / 4 : ℝ) := by
  intro TR N
  have hN_pos : 0 < N := Int.natAbs_pos.mpr hDet
  have hN_eq : (N : ℝ) = |cayleyHyperdet TR| := by
    rw [cayleyHyperdet_coe_real T, ← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
  have hbound : 4 * (N : ℝ) ≤ (frobSq3 TR) ^ 2 := by
    rw [hN_eq]; exact four_mul_abs_cayleyHyperdet_le_frobSq3_sq TR
  have hF_pos : 0 < frobSq3 TR := by
    by_contra hle
    push Not at hle
    have hz : frobSq3 TR = 0 := le_antisymm hle (frobSq3_nonneg TR)
    rw [hz] at hbound
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    linarith
  have hlog : Real.log 4 + Real.log (N : ℝ) ≤ 2 * Real.log (frobSq3 TR) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < 4 * N) hbound
    rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr hN_pos).ne', Real.log_pow] at h
    push_cast at h
    exact h
  have hquarter : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
    rw [one_div, Real.log_inv]
  exact ⟨hN_pos, hF_pos, by rw [hquarter]; linarith⟩

/-- **Global prime-multiplicity sum bound for order-3 `2 × 2 × 2` integer tensors**
with sharp constant `C = 1 / 4` (`2 * log (‖T‖_F²) = 4 * log ‖T‖_F`). -/
theorem cayleyHyperdet_primeFactors_log_le_tight (T : Tensor222 ℤ)
    (hDet : cayleyHyperdet T ≠ 0) :
    ∑ p ∈ (cayleyHyperdet T).natAbs.primeFactors,
        ((cayleyHyperdet T).natAbs.factorization p : ℝ) * Real.log p ≤
      2 * Real.log (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, (T i j k : ℝ) ^ 2) +
        Real.log (1 / 4 : ℝ) := by
  obtain ⟨hN_pos, _, hlog_le⟩ := tensor222_frobSq_pos_and_log_natAbs_le T hDet
  rw [sum_factorization_mul_log_eq_log hN_pos]
  exact hlog_le

/-- Direct bridge between `cayleyHyperdet` height-multiplicity and `OAI`'s `Price.arch`:
`log |cayleyHyperdet T| ≤ 4 * Price.arch (intTensor222ToQ T) + log (1 / 4)`. -/
theorem cayleyHyperdet_log_le_four_mul_price_arch (T : Tensor222 ℤ)
    (hDet : cayleyHyperdet T ≠ 0) :
    Real.log |((cayleyHyperdet T : ℤ) : ℝ)| ≤
      4 * Price.arch (intTensor222ToQ T) + Real.log (1 / 4 : ℝ) ∧
    ∑ p ∈ (cayleyHyperdet T).natAbs.primeFactors,
        ((cayleyHyperdet T).natAbs.factorization p : ℝ) * Real.log p ≤
      4 * Price.arch (intTensor222ToQ T) + Real.log (1 / 4 : ℝ) := by
  obtain ⟨hN_pos, hF_pos, hlog_le⟩ := tensor222_frobSq_pos_and_log_natAbs_le T hDet
  have harch := price_arch_tensor222_eq_half_log T hF_pos
  have hN_eq : ((cayleyHyperdet T).natAbs : ℝ) = |((cayleyHyperdet T : ℤ) : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
  have h1 : Real.log |((cayleyHyperdet T : ℤ) : ℝ)| ≤
      4 * Price.arch (intTensor222ToQ T) + Real.log (1 / 4 : ℝ) := by
    rw [← hN_eq, harch]
    linarith
  refine ⟨h1, ?_⟩
  rw [sum_factorization_mul_log_eq_log hN_pos, harch]
  linarith

/-- **Tight simultaneous `diagLoss` comparison bound for order-3 `2 × 2 × 2` integer tensors**
at every positive width `w > 0` (including equilateral-triangle width `w = 3/2`) and every
finite set of primes `S : Finset ℕ`, sharpening `tensor222_hyperdet_simultaneous_comparison`
from `-log 2` to `log (1 / 4) = -2 log 2` and connecting directly to `Price.arch`. -/
theorem tensor222_hyperdet_diagLoss_tight_comparison (T : Tensor222 ℤ)
    (hDet : cayleyHyperdet T ≠ 0) (S : Finset ℕ) {w lam : ℝ} (hw : 0 < w) (hlam : 0 < lam) :
    let TR : Tensor222 ℝ := fun i j k => (T i j k : ℝ)
    let N : ℕ := (cayleyHyperdet T).natAbs
    ∑ p ∈ S, diagLoss w (fun _ : Fin 1 => (N.factorization p : ℝ) * Real.log p) lam ≤
      lam * (2 * Real.log (frobSq3 TR) + Real.log (1 / 4 : ℝ)) ∧
    lam * (2 * Real.log (frobSq3 TR) + Real.log (1 / 4 : ℝ)) =
      lam * (4 * Price.arch (intTensor222ToQ T) + Real.log (1 / 4 : ℝ)) := by
  intro TR N
  obtain ⟨hN_pos, hF_pos, hlog_le⟩ := tensor222_frobSq_pos_and_log_natAbs_le T hDet
  have hsum :
      ∑ p ∈ S, diagLoss w (fun _ : Fin 1 => (N.factorization p : ℝ) * Real.log p) lam ≤
        lam * (2 * Real.log (frobSq3 TR) + Real.log (1 / 4 : ℝ)) := by
    calc
      ∑ p ∈ S, diagLoss w (fun _ : Fin 1 => (N.factorization p : ℝ) * Real.log p) lam
          = ∑ p ∈ S, lam * ((N.factorization p : ℝ) * Real.log p) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            unfold diagLoss softR
            simp only [Nat.cast_one, Real.log_one, mul_zero, zero_sub, Fin.sum_univ_one,
              Real.log_exp]
            field_simp [hw.ne']
      _ = lam * ∑ p ∈ S, (N.factorization p : ℝ) * Real.log p := (Finset.mul_sum _ _ _).symm
      _ ≤ lam * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_finset_factorization_mul_log_le hN_pos S) hlam.le
      _ ≤ lam * (2 * Real.log (frobSq3 TR) + Real.log (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_le hlam.le
  refine ⟨hsum, ?_⟩
  rw [price_arch_tensor222_eq_half_log T hF_pos]
  ring

/-- **Explicit Gap 2 instantiation on `nondiagTensor3`**: all three `2 × 4` flattenings have
`maxMinorIdeal = ⊤`, yet `cayleyHyperdet = 5`, `‖nondiagTensor3‖_F² = 5`,
`Price.arch = (1 / 2) * log 5`, and both the prime-factorization sum and `diagLoss` at `p = 5`
satisfy the tight `C = 1 / 4` bound `2 * log 5 + log (1 / 4) = log (25 / 4)`. -/
theorem nondiagTensor3_tight_height_and_diagLoss {w lam : ℝ} (hw : 0 < w) (hlam : 0 < lam) :
    cayleyHyperdet nondiagTensor3 = 5 ∧
    maxMinorIdeal (flatten0 nondiagTensor3) = ⊤ ∧
    maxMinorIdeal (flatten1 nondiagTensor3) = ⊤ ∧
    maxMinorIdeal (flatten2 nondiagTensor3) = ⊤ ∧
    Price.arch (intTensor222ToQ nondiagTensor3) = (1 / 2 : ℝ) * Real.log 5 ∧
    (∑ p ∈ (cayleyHyperdet nondiagTensor3).natAbs.primeFactors,
        ((cayleyHyperdet nondiagTensor3).natAbs.factorization p : ℝ) * Real.log p ≤
      2 * Real.log 5 + Real.log (1 / 4 : ℝ)) ∧
    diagLoss w
        (fun _ : Fin 1 => (((cayleyHyperdet nondiagTensor3).natAbs.factorization 5 : ℝ) *
          Real.log 5)) lam ≤
      lam * (2 * Real.log 5 + Real.log (1 / 4 : ℝ)) := by
  have hbf := nondiagTensor3_beyond_flattenings
  have hne : cayleyHyperdet nondiagTensor3 ≠ 0 := by rw [hbf.1]; norm_num
  have hfrob5 : frobSq3 (fun i j k => (nondiagTensor3 i j k : ℝ)) = 5 := by
    simp [frobSq3, Fin.sum_univ_two, nondiagTensor3]
    norm_num
  have hpf := cayleyHyperdet_primeFactors_log_le_tight nondiagTensor3 hne
  change ∑ p ∈ (cayleyHyperdet nondiagTensor3).natAbs.primeFactors,
      ((cayleyHyperdet nondiagTensor3).natAbs.factorization p : ℝ) * Real.log p ≤
    2 * Real.log (frobSq3 (fun i j k => (nondiagTensor3 i j k : ℝ))) +
      Real.log (1 / 4 : ℝ) at hpf
  rw [hfrob5] at hpf
  have hdiag := (tensor222_hyperdet_diagLoss_tight_comparison nondiagTensor3 hne {5} hw hlam).1
  simp only [Finset.sum_singleton, Nat.cast_ofNat, hfrob5] at hdiag
  exact ⟨hbf.1, hbf.2.1, hbf.2.2.1, hbf.2.2.2.1, price_arch_nondiagTensor3.2, hpf, hdiag⟩

/-! ## 2. Gap 3 — Codim-1 `PriceInput` Blind-Spot No-Go Theorem on `g_m = s⁵ t⁵ (s + t^m)` -/

/-- Discriminant vanishing orders along the three codimension-1 branches
`{s = 0}`, `{t = 0}`, `{s + t^{m+1} = 0}` of `Δ_{m+1} = 27 s¹⁰ t¹⁰ (s + t^{m+1})²`. -/
def tangentIIstarCodim1Order : Fin 3 → ℝ
  | 0 => 10
  | 1 => 10
  | 2 => 2

theorem tangentIIstarCodim1Order_nonneg (p : Fin 3) : 0 ≤ tangentIIstarCodim1Order p := by
  fin_cases p <;> norm_num [tangentIIstarCodim1Order]

theorem tangentIIstarCodim1Order_sum : ∑ p : Fin 3, tangentIIstarCodim1Order p = 22 := by
  simp [Fin.sum_univ_three, tangentIIstarCodim1Order]
  norm_num

/-- Exact codim-1 branch factorization of `Δ_{m+1} = 27 · g_{m+1}²` for every `m : ℕ`:
branch multiplicities are `(10, 10, 2)` with `m`-independent sum `22`. -/
theorem tangentIIstar_disc_codim1_factorization (m : ℕ) :
    weierstrassDiscriminant (0 : MvPolynomial (Fin 2) ℚ) (tangentIIstarG (m + 1)) =
      MvPolynomial.C 27 *
        (MvPolynomial.X 0 ^ 10 * MvPolynomial.X 1 ^ 10 *
          (MvPolynomial.X 0 + MvPolynomial.X 1 ^ (m + 1)) ^ 2) ∧
    ∑ p : Fin 3, tangentIIstarCodim1Order p = 22 := by
  refine ⟨?_, tangentIIstarCodim1Order_sum⟩
  rw [weierstrassDiscriminant_zero_f, tangentIIstarG, ← map_ofNat (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ) 27]
  ring

/-- Explicit codimension-1 `PriceInput ℕ (Fin 3) 1` for the collision family
`g_{m+1} = s⁵ t⁵ (s + t^{m+1})` (`m : ℕ` representing `m + 1 ≥ 1`): tracks the three
codim-1 branches `{s = 0, t = 0, s + t^{m+1} = 0}` with exponents `10, 10, 2`,
`width = 1`, and constant height `22` independent of `m`. -/
def tangentIIstarCodim1PriceInput : PriceInput ℕ (Fin 3) 1 where
  places := fun _ => Finset.univ
  exp := fun _ p _ => tangentIIstarCodim1Order p
  exp_nonneg := fun _ p _ _ => tangentIIstarCodim1Order_nonneg p
  height := fun _ => 22
  height_nonneg := fun _ => by norm_num
  width := 1
  width_pos := zero_lt_one
  comparison := fun _ lam _ => by
    have hsum : ∑ p : Fin 3, diagLoss 1 (fun _ : Fin 1 => tangentIIstarCodim1Order p) lam ≤
        ∑ p : Fin 3, lam * tangentIIstarCodim1Order p := by
      refine Finset.sum_le_sum fun p _ => ?_
      simpa [Fin.sum_univ_one] using
        diagLoss_le_mean_mul_lam (m := 1) (by decide) zero_lt_one
          (fun _ : Fin 1 => tangentIIstarCodim1Order p) lam
    calc
      ∑ p : Fin 3, diagLoss 1 (fun _ : Fin 1 => tangentIIstarCodim1Order p) lam
          ≤ ∑ p : Fin 3, lam * tangentIIstarCodim1Order p := hsum
      _ = lam * ∑ p : Fin 3, tangentIIstarCodim1Order p := (Finset.mul_sum _ _ _).symm
      _ = lam * 22 := by rw [tangentIIstarCodim1Order_sum]

/-- The codimension-1 height bound `H₀ = 22` is completely uniform in `m : ℕ`. -/
theorem tangentIIstarCodim1PriceInput_uniform_height :
    UniformFamilyHeightBound tangentIIstarCodim1PriceInput 22 :=
  ⟨by norm_num, fun _ => le_rfl⟩

/-- **Gap 3 — Codim-1 `PriceInput` blind-spot No-Go theorem**:
on the tangent `II* + II*` family `g_m = s⁵ t⁵ (s + t^m)`, `tangentIIstarCodim1PriceInput`
satisfies `UniformFamilyHeightBound ... 22`, so `uniform_family_codim1_klt_threshold`
**succeeds** with a single uniform `t₀ = (1 - β) / (b * β + 22) > 0` across all three codim-1
branches and every `m`; **simultaneously**, for every `δ > 0`, there exist `m ≥ 1` and
`u ∈ (0, δ)` such that `codimTwoPairLogDisc m u < 0` (the codim-2 `(4, 6)` centre collapses),
so no uniform positive codim-2 `δ₃` exists. -/
theorem tangentIIstar_codim1_blind_spot_no_go
    {b β : ℝ} (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (multB : ℕ → Fin 3 → ℝ) (hB_le : ∀ m p, multB m p ≤ β) :
    UniformFamilyHeightBound tangentIIstarCodim1PriceInput 22 ∧
    (∃ t₀ : ℝ,
      t₀ = (1 - β) / (b * β + 22) ∧
      0 < t₀ ∧
      (∀ m : ℕ, ∀ p : Fin 3, ∀ t : ℝ, 0 ≤ t → t < t₀ →
        multB m p +
          t * ((∑ j : Fin 1, tangentIIstarCodim1PriceInput.exp m p j) + b * multB m p) < 1) ∧
      (∀ m : ℕ,
        (((tangentIIstarCodim1PriceInput.places m).filter fun p =>
          (1 : ℝ) ≤ ∑ j : Fin 1, tangentIIstarCodim1PriceInput.exp m p j).card : ℝ) ≤ 22)) ∧
    (∀ δ : ℚ, 0 < δ → ∃ m : ℕ, 1 ≤ m ∧ ∃ u : ℚ, 0 < u ∧ u < δ ∧ codimTwoPairLogDisc m u < 0) ∧
    (¬ ∃ δ₃ : ℚ, 0 < δ₃ ∧ ∀ m : ℕ, 1 ≤ m → ∀ u : ℚ,
      0 < u → u < δ₃ → 0 < codimTwoPairLogDisc m u) := by
  have hdenom : 0 < b * β + ((1 : ℕ) : ℝ) * 22 := by
    rw [Nat.cast_one]
    have := mul_nonneg hb hβ0
    linarith
  obtain ⟨t₀, ht₀_eq, ht₀_pos, hcodim1, hcard⟩ :=
    uniform_family_codim1_klt_threshold (by decide : 0 < 1) tangentIIstarCodim1PriceInput
      tangentIIstarCodim1PriceInput_uniform_height hb hβ0 hβ1 hdenom multB
      (fun m p _ => hB_le m p)
  simp only [Nat.cast_one, one_mul] at ht₀_eq
  refine ⟨tangentIIstarCodim1PriceInput_uniform_height,
    ⟨t₀, ht₀_eq, ht₀_pos,
      fun m p t ht0 ht_lt => hcodim1 m p (Finset.mem_univ p) t ht0 ht_lt,
      fun m => by simpa [one_mul] using hcard m⟩,
    ?_, codimTwo_no_uniform_lct_lower_bound⟩
  intro δ hδ
  obtain ⟨m, hm1, hm_lt⟩ := tangentIIstar_no_uniform_lct_bound (δ / 2) (by linarith)
  refine ⟨m, hm1, 2 / (72 * m + 60 : ℚ), by positivity, ?_, ?_⟩
  · have hrew : (2 : ℚ) / (72 * m + 60 : ℚ) = 2 * (1 / (72 * m + 60 : ℚ)) := by ring
    linarith
  · rw [codimTwoPairLogDisc_eq]
    have hne : (72 * m + 60 : ℚ) ≠ 0 := by positivity
    have hval : (1 : ℚ) - (72 * m + 60 : ℚ) * (2 / (72 * m + 60 : ℚ)) = -1 := by
      field_simp [hne]
      ring
    linarith

/-- Concrete separation witness at `b = β = 0`, `multB = 0`: the uniform codim-1 safe interval
is `[0, 1 / 22)`, yet already at `m = 1` the coefficient `u = 1 / 66 ∈ (0, 1 / 22)` violates
codim-2 klt with `codimTwoPairLogDisc 1 (1 / 66) = -1 < 0`. -/
theorem tangentIIstar_codim1_safe_fails_codim2 :
    (∀ m : ℕ, ∀ p : Fin 3, ∀ t : ℝ, 0 ≤ t → t < (1 / 22 : ℝ) →
      t * (∑ j : Fin 1, tangentIIstarCodim1PriceInput.exp m p j) < 1) ∧
    (0 : ℚ) < 1 / 66 ∧
    (1 / 66 : ℚ) < 1 / 22 ∧
    codimTwoPairLogDisc 1 (1 / 66) = -1 ∧
    codimTwoPairLogDisc 1 (1 / 66) < 0 := by
  have h := tangentIIstar_codim1_blind_spot_no_go (b := 0) (β := 0) le_rfl le_rfl zero_lt_one
    (fun _ _ => 0) (fun _ _ => le_rfl)
  obtain ⟨t₀, ht₀_eq, _, hcodim1, _⟩ := h.2.1
  have ht₀_val : t₀ = (1 / 22 : ℝ) := by rw [ht₀_eq]; norm_num
  have hdisc : codimTwoPairLogDisc 1 (1 / 66) = -1 := by
    rw [codimTwoPairLogDisc_eq]
    norm_num
  refine ⟨fun m p t ht0 ht_lt => ?_, by norm_num, by norm_num, hdisc, by linarith⟩
  have := hcodim1 m p t ht0 (by rwa [ht₀_val])
  simpa using this

/-- **Negated universal implication**: no theorem deducing a uniform positive codim-2 `(4, 6)`
lct lower bound on `tangentIIstarG` solely from a uniform codim-1 `PriceInput` height bound
can hold. -/
theorem not_uniform_codim1_priceInput_implies_codim2_lct :
    ¬ (∀ (P : PriceInput ℕ (Fin 3) 1) (H₀ : ℝ),
        UniformFamilyHeightBound P H₀ →
        ∃ δ₃ : ℚ, 0 < δ₃ ∧ ∀ m : ℕ, 1 ≤ m → ∀ u : ℚ,
          0 < u → u < δ₃ → 0 < codimTwoPairLogDisc m u) := by
  intro hall
  exact codimTwo_no_uniform_lct_lower_bound
    (hall tangentIIstarCodim1PriceInput 22 tangentIIstarCodim1PriceInput_uniform_height)

/-! ## 3. Gap 4 — `WeakSimAdelicInput` → `PriceInput` → `uniform_family_codim1_klt_threshold` -/

/-- Minimal `t`-independent / sample-level adelic comparison bundle bridging the gap between
`ColdPrice.ProductFormulaAt` and `GeneralHMTCBridge.PriceInput` (toward `SimAdelic` Theorem 1.3).

**Honest scope note**: `ColdPrice.exists_pf` only gives existential thermal samples
`∃ P : ∀ v : s, ColdPrice.Sample H i t v` depending on `(T, s, t)` with no pointwise lower
bound `diagLoss w (exp x p) λ ≤ w_p · (H(x) - P_p(x, λ))`, so `ColdPrice.exists_pf` does **not**
by itself instantiate `WeakSimAdelicInput`. Supplying that tensor-independent sample law is
precisely `SimAdelic` Theorem 1.3. -/
structure WeakSimAdelicInput (Family Place : Type*) (q : ℕ) where
  /-- Finite set of nonarchimedean places (or codimension-1 divisors) tracked for member `x`. -/
  places : Family → Finset Place
  /-- Nonnegative local place weight `w_p ≥ 0` (e.g. `1` over `ℚ`). -/
  placeWeight : Place → ℝ
  placeWeight_nonneg : ∀ p, 0 ≤ placeWeight p
  /-- Nonnegative Smith / valuation exponents at each tracked place `p ∈ places x`. -/
  exp : Family → Place → Fin q → ℝ
  exp_nonneg : ∀ x p, p ∈ places x → ∀ j, 0 ≤ exp x p j
  /-- Archimedean comparison height `h_∞(x) ≥ 0` (e.g. `Price.arch` of the presentation). -/
  archHeight : Family → ℝ
  archHeight_nonneg : ∀ x, 0 ≤ archHeight x
  /-- Geometric site width `w = W(S) > 0` (`1` for matrices, `3/2` for unit equilateral triangles). -/
  width : ℝ
  width_pos : 0 < width
  /-- Cold price evaluation `H(x)` (analog of `H.real L T` in `ColdPrice.ProductFormulaAt`). -/
  coldVal : Family → ℝ
  /-- Thermal sample evaluation `P_p(x, λ)` (analog of `(P v).price.real L T`), fixed over
  the single family `places x` uniformly in finite truncations `s`. -/
  sampleVal : Family → Place → ℝ → ℝ
  /-- Rearranged weighted simultaneous adelic inequality:
  `∑ p ∈ places x, w_p · (H(x) - P_p(x, λ)) ≤ λ · archHeight x`. -/
  adelic_sum_le : ∀ x (lam : ℝ), 0 < lam →
    ∑ p ∈ places x, placeWeight p * (coldVal x - sampleVal x p lam) ≤ lam * archHeight x
  /-- Pointwise dominance of weighted cold-minus-sample price drop over `diagLoss`. -/
  diagLoss_le_drop : ∀ x (lam : ℝ), 0 < lam → ∀ p ∈ places x,
    diagLoss width (exp x p) lam ≤ placeWeight p * (coldVal x - sampleVal x p lam)

/-- Unconditional conversion from `WeakSimAdelicInput` to `GeneralHMTCBridge.PriceInput`. -/
def WeakSimAdelicInput.toPriceInput {Family Place : Type*} {q : ℕ}
    (W : WeakSimAdelicInput Family Place q) : PriceInput Family Place q where
  places := W.places
  exp := W.exp
  exp_nonneg := W.exp_nonneg
  height := W.archHeight
  height_nonneg := W.archHeight_nonneg
  width := W.width
  width_pos := W.width_pos
  comparison := fun x lam hlam =>
    (Finset.sum_le_sum fun p hp => W.diagLoss_le_drop x lam hlam p hp).trans
      (W.adelic_sum_le x lam hlam)

/-- **Gap 4 main bridge**: any uniformly archimedean-height-bounded `WeakSimAdelicInput`
immediately yields the uniform codimension-1 threshold of `uniform_family_codim1_klt_threshold`. -/
theorem weakSimAdelic_implies_uniform_codim1_threshold {Family Place : Type*} {q : ℕ}
    (hq : 0 < q) (W : WeakSimAdelicInput Family Place q) {H₀ b β : ℝ}
    (hH₀_nn : 0 ≤ H₀) (hH_le : ∀ x : Family, W.archHeight x ≤ H₀)
    (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hdenom : 0 < b * β + (q : ℝ) * H₀)
    (multB : Family → Place → ℝ)
    (hB_le : ∀ x p, p ∈ W.places x → multB x p ≤ β) :
    ∃ t₀ : ℝ,
      t₀ = (1 - β) / (b * β + (q : ℝ) * H₀) ∧
      0 < t₀ ∧
      (∀ x : Family, ∀ p ∈ W.places x, ∀ t : ℝ, 0 ≤ t → t < t₀ →
        multB x p + t * ((∑ j : Fin q, W.exp x p j) + b * multB x p) < 1) ∧
      (∀ x : Family,
        (((W.places x).filter fun p => (1 : ℝ) ≤ ∑ j : Fin q, W.exp x p j).card : ℝ) ≤
          (q : ℝ) * H₀) :=
  uniform_family_codim1_klt_threshold hq W.toPriceInput ⟨hH₀_nn, hH_le⟩ hb hβ0 hβ1 hdenom multB hB_le

/-- Exact normalization for a singleton exponent at width `w = 1`: `diagLoss 1 ![a] λ = λ · a`. -/
theorem diagLoss_one_singleton_eq (a lam : ℝ) :
    diagLoss 1 ![a] lam = lam * a := by
  unfold diagLoss softR
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_sub, Fin.sum_univ_one,
    Matrix.cons_val_zero, div_one, Real.log_exp]
  ring

/-- Mean/determinant-exponent upper bound for `diagLoss` at width `w = 1`. -/
theorem diagLoss_one_le_of_mean_le {q : ℕ} (hq : 0 < q) (a : Fin q → ℝ)
    {H lam : ℝ} (hlam : 0 < lam) (hmean : (∑ j : Fin q, a j) / q ≤ H) :
    diagLoss 1 a lam ≤ lam * H :=
  (diagLoss_le_mean_mul_lam hq zero_lt_one a lam).trans
    (mul_le_mul_of_nonneg_left hmean hlam.le)

/-- **Exact height normalization bridge for `sylvesterCubic f g`**:
`Price.arch (intMatrixToQ (sylvesterCubic f g))` equals **both**
`(1 / 2) * log (29 + 5 f² + 2 g²)` and `log (frobeniusNorm (sylvesterCubic f g))`, and when
`|f|, |g| ≤ M` it is bounded by `log √(29 + 7 M²)`, matching
`GeneralHMTCBridge.exists_bounded_weierstrass_priceInput M` verbatim. -/
theorem sylvesterCubic_price_arch_eq_and_le (M : ℕ) {f g : ℤ}
    (hf : |f| ≤ (M : ℤ)) (hg : |g| ≤ (M : ℤ)) :
    Price.arch (intMatrixToQ (sylvesterCubic f g)) =
      (1 / 2 : ℝ) * Real.log (29 + 5 * (f : ℝ) ^ 2 + 2 * (g : ℝ) ^ 2) ∧
    Price.arch (intMatrixToQ (sylvesterCubic f g)) =
      Real.log (frobeniusNorm ((sylvesterCubic f g).map (Int.castRingHom ℝ))) ∧
    Price.arch (intMatrixToQ (sylvesterCubic f g)) ≤
      Real.log (Real.sqrt (29 + 7 * (M : ℝ) ^ 2)) := by
  have harch := price_arch_sylvesterCubic f g
  have hfrob_eq :
      frobeniusNormSq ((sylvesterCubic f g).map (Int.castRingHom ℝ)) =
        29 + 5 * (f : ℝ) ^ 2 + 2 * (g : ℝ) ^ 2 := by
    have h := sylvesterCubic_frobenius_sq f g
    simpa [frobeniusNormSq, Fintype.sum_prod_type] using h
  have hpos : 0 < 29 + 5 * (f : ℝ) ^ 2 + 2 * (g : ℝ) ^ 2 := by positivity
  have hnorm_eq :
      Price.arch (intMatrixToQ (sylvesterCubic f g)) =
        Real.log (frobeniusNorm ((sylvesterCubic f g).map (Int.castRingHom ℝ))) := by
    rw [harch]
    unfold frobeniusNorm
    rw [hfrob_eq, Real.log_sqrt hpos.le]
    ring
  have hf_sq : (f : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
    have : |(f : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hf
    nlinarith [abs_le.mp this]
  have hg_sq : (g : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
    have : |(g : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hg
    nlinarith [abs_le.mp this]
  have hle :
      Price.arch (intMatrixToQ (sylvesterCubic f g)) ≤
        Real.log (Real.sqrt (29 + 7 * (M : ℝ) ^ 2)) := by
    rw [hnorm_eq]
    apply Real.log_le_log (Real.sqrt_pos.mpr (by rw [hfrob_eq]; exact hpos))
    apply Real.sqrt_le_sqrt
    rw [hfrob_eq]
    linarith
  exact ⟨harch, hnorm_eq, hle⟩

/-- **Inhabitedness witness for `WeakSimAdelicInput` on bounded short Weierstrass cubics**:
exhibits a concrete `WeakSimAdelicInput Fam ℕ 5` with `archHeight x = Price.arch (sylvesterCubic x)`
and uniform bound `log √(29 + 7 M²)`. (Constructed from the Hadamard/SNF comparison theorem
`int_matrix_simultaneous_comparison`, NOT from `ColdPrice.exists_pf`.) -/
theorem exists_bounded_weierstrass_weakSimAdelicInput (M : ℕ) :
    let Fam := { fg : ℤ × ℤ //
      weierstrassDiscriminant fg.1 fg.2 ≠ 0 ∧ |fg.1| ≤ (M : ℤ) ∧ |fg.2| ≤ (M : ℤ) }
    ∃ (W : WeakSimAdelicInput Fam ℕ 5),
      W.width = 1 ∧
      (∀ x : Fam, W.archHeight x = Price.arch (intMatrixToQ (sylvesterCubic x.1.1 x.1.2))) ∧
      UniformFamilyHeightBound W.toPriceInput (Real.log (Real.sqrt (29 + 7 * (M : ℝ) ^ 2))) := by
  intro Fam
  have hspec : ∀ x : Fam,
      ∃ d : Fin 5 → ℕ, (∀ j, 0 < d j) ∧
        (∏ j : Fin 5, d j) ∣ (sylvesterCubic x.1.1 x.1.2).det.natAbs := by
    intro x
    obtain ⟨d, hd, _hmax, hdvd⟩ :=
      exists_snf_factors_of_nonzero_minor (sylvesterCubic x.1.1 x.1.2) id
        (by rw [Matrix.submatrix_id_id, det_sylvesterCubic]; exact x.2.1)
    refine ⟨fun j => (d j).natAbs, fun j => Int.natAbs_pos.mpr (hd j), ?_⟩
    have hprod_eq : (∏ j : Fin 5, (d j).natAbs) = (∏ j : Fin 5, d j).natAbs := by
      induction (Finset.univ : Finset (Fin 5)) using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi, Int.natAbs_mul, ih]
    rw [hprod_eq]
    simpa [Matrix.submatrix_id_id] using Int.natAbs_dvd_natAbs.mpr (hdvd id)
  choose d hd_pos hdvd using hspec
  have hH₀_nn : 0 ≤ Real.log (Real.sqrt (29 + 7 * (M : ℝ) ^ 2)) := by
    apply Real.log_nonneg
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg (M : ℝ)])
  let W : WeakSimAdelicInput Fam ℕ 5 := {
    places := fun x => (∏ j : Fin 5, d x j).primeFactors
    placeWeight := fun _ => 1
    placeWeight_nonneg := fun _ => zero_le_one
    exp := fun x p j => ((d x j).factorization p : ℝ) * Real.log p
    exp_nonneg := fun x p hp j =>
      mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
    archHeight := fun x => Price.arch (intMatrixToQ (sylvesterCubic x.1.1 x.1.2))
    archHeight_nonneg := fun x => by
      rw [(sylvesterCubic_price_arch_eq_and_le M x.2.2.1 x.2.2.2).1]
      apply mul_nonneg (by norm_num)
      apply Real.log_nonneg
      nlinarith [sq_nonneg (x.1.1 : ℝ), sq_nonneg (x.1.2 : ℝ)]
    width := 1
    width_pos := zero_lt_one
    coldVal := fun _ => 0
    sampleVal := fun x p lam =>
      -diagLoss 1 (fun j => ((d x j).factorization p : ℝ) * Real.log p) lam
    adelic_sum_le := fun x lam hlam => by
      simp only [one_mul, zero_sub, neg_neg]
      rw [(sylvesterCubic_price_arch_eq_and_le M x.2.2.1 x.2.2.2).2.1]
      have hdet : ((sylvesterCubic x.1.1 x.1.2).submatrix id id).det ≠ 0 := by
        rw [Matrix.submatrix_id_id, det_sylvesterCubic]; exact x.2.1
      have hdvd' : (∏ j : Fin 5, d x j) ∣
          ((sylvesterCubic x.1.1 x.1.2).submatrix id id).det.natAbs := by
        simpa [Matrix.submatrix_id_id] using hdvd x
      have hc := int_matrix_simultaneous_comparison (q := 5) (n := 5) (by decide)
        (sylvesterCubic x.1.1 x.1.2) id Function.injective_id hdet (d x) (hd_pos x) hdvd'
        (∏ j : Fin 5, d x j).primeFactors hlam
      exact hc.1.trans hc.2
    diagLoss_le_drop := fun _ _ _ _ _ => by simp
  }
  exact ⟨W, rfl, fun _ => rfl, hH₀_nn,
    fun x => (sylvesterCubic_price_arch_eq_and_le M x.2.2.1 x.2.2.2).2.2⟩

/-! ## 4. Gap 5 — Tensor Product / Fiber-Product Multiplicativity (`⊗ₖ`, `tmul`, `tpow`) -/

/-- Flatten the Kronecker product `A ⊗ₖ B` of two integer matrices to a `ℚ`-valued array. -/
def intKroneckerToQ {q₁ n₁ q₂ n₂ : ℕ}
    (A : Matrix (Fin q₁) (Fin n₁) ℤ) (B : Matrix (Fin q₂) (Fin n₂) ℤ) :
    ((Fin q₁ × Fin q₂) × (Fin n₁ × Fin n₂)) → ℚ :=
  fun ij => (((A ⊗ₖ B) ij.1 ij.2 : ℤ) : ℚ)

/-- Standard unit-distance planar layout for a Kronecker product matrix `A ⊗ₖ B`. -/
noncomputable def stdKroneckerLayout (q₁ n₁ q₂ n₂ : ℕ) :
    Layout Plane ((Fin q₁ × Fin q₂) × (Fin n₁ × Fin n₂)) :=
  (Layout.atom eqTriA (Fin q₁ × Fin q₂)).prod (Layout.atom eqTriB (Fin n₁ × Fin n₂))

private theorem frobeniusNormSq_int_pos_of_ne_zero {q n : ℕ}
    {A : Matrix (Fin q) (Fin n) ℤ} (hA : A ≠ 0) :
    0 < frobeniusNormSq (A.map (Int.castRingHom ℝ)) := by
  by_contra hle
  push Not at hle
  have hz : frobeniusNormSq (A.map (Int.castRingHom ℝ)) = 0 :=
    le_antisymm hle (frobeniusNormSq_nonneg _)
  simp only [frobeniusNormSq, Matrix.map_apply, Int.coe_castRingHom] at hz
  apply hA
  ext i j
  have hrow : ∑ j' : Fin n, ((A i j' : ℤ) : ℝ) ^ 2 = 0 :=
    le_antisymm
      ((Finset.single_le_sum (f := fun i' => ∑ j' : Fin n, ((A i' j' : ℤ) : ℝ) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)).trans_eq hz)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsq : ((A i j : ℤ) : ℝ) ^ 2 = 0 :=
    le_antisymm
      ((Finset.single_le_sum (f := fun j' => ((A i j' : ℤ) : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq hrow)
      (sq_nonneg _)
  have hcast : ((A i j : ℤ) : ℝ) = 0 := sq_eq_zero_iff.mp hsq
  exact_mod_cast hcast

/-- **Exact squared Frobenius norm multiplicativity under Kronecker product**:
`‖A ⊗ₖ B‖_F² = ‖A‖_F² · ‖B‖_F²` for all real matrices `A, B`. -/
theorem kronecker_frobeniusNormSq_mul {q₁ n₁ q₂ n₂ : ℕ}
    (A : Matrix (Fin q₁) (Fin n₁) ℝ) (B : Matrix (Fin q₂) (Fin n₂) ℝ) :
    (∑ i : Fin q₁ × Fin q₂, ∑ j : Fin n₁ × Fin n₂, ((A ⊗ₖ B) i j) ^ 2) =
      frobeniusNormSq A * frobeniusNormSq B := by
  unfold frobeniusNormSq
  simp only [Fintype.sum_prod_type, Matrix.kronecker_apply, mul_pow]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  calc
    ∑ i₂ : Fin q₂, ∑ j₁ : Fin n₁, ∑ j₂ : Fin n₂, (A i₁ j₁) ^ 2 * (B i₂ j₂) ^ 2
        = ∑ i₂ : Fin q₂, (∑ j₁ : Fin n₁, (A i₁ j₁) ^ 2) * (∑ j₂ : Fin n₂, (B i₂ j₂) ^ 2) := by
            refine Finset.sum_congr rfl fun i₂ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₁ _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ j₁ : Fin n₁, (A i₁ j₁) ^ 2) * ∑ i₂ : Fin q₂, ∑ j₂ : Fin n₂, (B i₂ j₂) ^ 2 :=
          (Finset.mul_sum _ _ _).symm

/-- **Exact `Price.arch` additivity under matrix Kronecker product** over `ℚ` for all nonzero
integral matrices `A, B`. -/
theorem price_arch_int_kronecker_add {q₁ n₁ q₂ n₂ : ℕ}
    (A : Matrix (Fin q₁) (Fin n₁) ℤ) (B : Matrix (Fin q₂) (Fin n₂) ℤ)
    (hA : A ≠ 0) (hB : B ≠ 0) :
    Price.arch (intKroneckerToQ A B) =
      Price.arch (intMatrixToQ A) + Price.arch (intMatrixToQ B) := by
  have hA_eq : ∑ ij : Fin q₁ × Fin n₁, ((A ij.1 ij.2 : ℤ) : ℝ) ^ 2 =
      frobeniusNormSq (A.map (Int.castRingHom ℝ)) := by
    simp [frobeniusNormSq, Fintype.sum_prod_type]
  have hB_eq : ∑ ij : Fin q₂ × Fin n₂, ((B ij.1 ij.2 : ℤ) : ℝ) ^ 2 =
      frobeniusNormSq (B.map (Int.castRingHom ℝ)) := by
    simp [frobeniusNormSq, Fintype.sum_prod_type]
  have hA_frob_pos : 0 < frobeniusNormSq (A.map (Int.castRingHom ℝ)) :=
    frobeniusNormSq_int_pos_of_ne_zero hA
  have hB_frob_pos : 0 < frobeniusNormSq (B.map (Int.castRingHom ℝ)) :=
    frobeniusNormSq_int_pos_of_ne_zero hB
  have hA_pos : 0 < ∑ ij : Fin q₁ × Fin n₁, ((A ij.1 ij.2 : ℤ) : ℝ) ^ 2 := by
    rwa [hA_eq]
  have hB_pos : 0 < ∑ ij : Fin q₂ × Fin n₂, ((B ij.1 ij.2 : ℤ) : ℝ) ^ 2 := by
    rwa [hB_eq]
  have hAB_eq :
      ∑ ij : (Fin q₁ × Fin q₂) × (Fin n₁ × Fin n₂), (((A ⊗ₖ B) ij.1 ij.2 : ℤ) : ℝ) ^ 2 =
        frobeniusNormSq (A.map (Int.castRingHom ℝ)) *
          frobeniusNormSq (B.map (Int.castRingHom ℝ)) := by
    rw [← kronecker_frobeniusNormSq_mul (A.map (Int.castRingHom ℝ)) (B.map (Int.castRingHom ℝ))]
    simp only [Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.map_apply, Int.cast_mul,
      Int.coe_castRingHom]
  have hAB_pos :
      0 < ∑ ij : (Fin q₁ × Fin q₂) × (Fin n₁ × Fin n₂), (((A ⊗ₖ B) ij.1 ij.2 : ℤ) : ℝ) ^ 2 := by
    rw [hAB_eq]
    exact mul_pos hA_frob_pos hB_frob_pos
  have h1 := price_arch_int_eq_half_log
    (fun ij : (Fin q₁ × Fin q₂) × (Fin n₁ × Fin n₂) => (A ⊗ₖ B) ij.1 ij.2) hAB_pos
  have h2 := price_arch_int_eq_half_log (fun ij : Fin q₁ × Fin n₁ => A ij.1 ij.2) hA_pos
  have h3 := price_arch_int_eq_half_log (fun ij : Fin q₂ × Fin n₂ => B ij.1 ij.2) hB_pos
  have hK : intKroneckerToQ A B =
      (fun ij : (Fin q₁ × Fin q₂) × (Fin n₁ × Fin n₂) => (((A ⊗ₖ B) ij.1 ij.2 : ℤ) : ℚ)) := rfl
  have hMA : intMatrixToQ A = (fun ij : Fin q₁ × Fin n₁ => ((A ij.1 ij.2 : ℤ) : ℚ)) := rfl
  have hMB : intMatrixToQ B = (fun ij : Fin q₂ × Fin n₂ => ((B ij.1 ij.2 : ℤ) : ℚ)) := rfl
  rw [hK, hMA, hMB, h1, h2, h3, hAB_eq, hA_eq, hB_eq, Real.log_mul hA_frob_pos.ne' hB_frob_pos.ne']
  ring

/-- **Exact `Price.arch` additivity under `OAI`'s tensor product `tmul`** over `ℚ`. -/
theorem price_arch_int_tmul_add {X Y : Type} [Fintype X] [Fintype Y]
    (T : X → ℤ) (U : Y → ℤ)
    (hT : 0 < ∑ x : X, (T x : ℝ) ^ 2) (hU : 0 < ∑ y : Y, (U y : ℝ) ^ 2) :
    Price.arch (tmul (fun x : X => (T x : ℚ)) (fun y : Y => (U y : ℚ))) =
      Price.arch (fun x : X => (T x : ℚ)) + Price.arch (fun y : Y => (U y : ℚ)) := by
  let TU : X × Y → ℤ := fun p => T p.1 * U p.2
  have hTU_eq : (fun p : X × Y => (TU p : ℚ)) =
      tmul (fun x : X => (T x : ℚ)) (fun y : Y => (U y : ℚ)) := by
    funext p
    simp [TU, tmul]
  have hsum_eq : ∑ p : X × Y, (TU p : ℝ) ^ 2 =
      (∑ x : X, (T x : ℝ) ^ 2) * (∑ y : Y, (U y : ℝ) ^ 2) := by
    simp only [TU, Int.cast_mul, mul_pow, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  have hTU_pos : 0 < ∑ p : X × Y, (TU p : ℝ) ^ 2 := by
    rw [hsum_eq]; exact mul_pos hT hU
  rw [← hTU_eq, price_arch_int_eq_half_log TU hTU_pos,
      price_arch_int_eq_half_log T hT, price_arch_int_eq_half_log U hU,
      hsum_eq, Real.log_mul hT.ne' hU.ne']
  ring

/-- **Exact `Price.arch` homogeneity under `OAI`'s tensor power `tpow`** over `ℚ`
(valid for every `n : ℕ`, including `n = 0`). -/
theorem price_arch_int_tpow_mul {X : Type} [Fintype X]
    (T : X → ℤ) (hT : 0 < ∑ x : X, (T x : ℝ) ^ 2) (n : ℕ) :
    Price.arch (tpow (fun x : X => (T x : ℚ)) n) =
      (n : ℝ) * Price.arch (fun x : X => (T x : ℚ)) := by
  let Tn : (Fin n → X) → ℤ := fun f => ∏ k : Fin n, T (f k)
  have hTn_eq : (fun f : Fin n → X => (Tn f : ℚ)) =
      tpow (fun x : X => (T x : ℚ)) n := by
    funext f
    simp [Tn, tpow, tpi]
  have hsum_eq : ∑ f : Fin n → X, (Tn f : ℝ) ^ 2 = (∑ x : X, (T x : ℝ) ^ 2) ^ n := by
    rw [Fintype.sum_pow]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Tn, Int.cast_prod, Finset.prod_pow]
  have hTn_pos : 0 < ∑ f : Fin n → X, (Tn f : ℝ) ^ 2 := by
    rw [hsum_eq]; exact pow_pos hT n
  rw [← hTn_eq, price_arch_int_eq_half_log Tn hTn_pos,
      price_arch_int_eq_half_log T hT, hsum_eq, Real.log_pow]
  ring

/-- **Exact Kronecker determinant identity for pairs of Weierstrass Sylvester matrices**:
`det (sylvesterCubic f₁ g₁ ⊗ₖ sylvesterCubic f₂ g₂) = Δ₁⁵ · Δ₂⁵`. -/
theorem kronecker_sylvesterCubic_det (f₁ g₁ f₂ g₂ : ℤ) :
    ((sylvesterCubic f₁ g₁) ⊗ₖ (sylvesterCubic f₂ g₂)).det =
      weierstrassDiscriminant f₁ g₁ ^ 5 * weierstrassDiscriminant f₂ g₂ ^ 5 := by
  rw [Matrix.det_kronecker, Fintype.card_fin, det_sylvesterCubic, det_sylvesterCubic]

/-- **Exact `Price.arch` formula for Kronecker pairs of Weierstrass Sylvester matrices**:
`(1 / 2) * log (29 + 5 f₁² + 2 g₁²) + (1 / 2) * log (29 + 5 f₂² + 2 g₂²)`. -/
theorem price_arch_sylvesterCubic_kronecker (f₁ g₁ f₂ g₂ : ℤ) :
    Price.arch (intKroneckerToQ (sylvesterCubic f₁ g₁) (sylvesterCubic f₂ g₂)) =
      (1 / 2 : ℝ) * Real.log (29 + 5 * (f₁ : ℝ) ^ 2 + 2 * (g₁ : ℝ) ^ 2) +
      (1 / 2 : ℝ) * Real.log (29 + 5 * (f₂ : ℝ) ^ 2 + 2 * (g₂ : ℝ) ^ 2) := by
  have hne₁ : sylvesterCubic f₁ g₁ ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [sylvesterCubic] at h00
  have hne₂ : sylvesterCubic f₂ g₂ ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [sylvesterCubic] at h00
  rw [price_arch_int_kronecker_add _ _ hne₁ hne₂,
      price_arch_sylvesterCubic, price_arch_sylvesterCubic]

/-- **Unconditional `ColdPrice.exists_pf ℚ` on Kronecker pairs of Weierstrass Sylvester matrices**,
bundling the exact determinant `Δ₁⁵ · Δ₂⁵` and exact additive `Price.arch` formula. -/
theorem coldPrice_sylvesterCubic_kronecker_productFormula (f₁ g₁ f₂ g₂ : ℤ) :
    ((sylvesterCubic f₁ g₁) ⊗ₖ (sylvesterCubic f₂ g₂)).det =
      weierstrassDiscriminant f₁ g₁ ^ 5 * weierstrassDiscriminant f₂ g₂ ^ 5 ∧
    Price.arch (intKroneckerToQ (sylvesterCubic f₁ g₁) (sylvesterCubic f₂ g₂)) =
      (1 / 2 : ℝ) * Real.log (29 + 5 * (f₁ : ℝ) ^ 2 + 2 * (g₁ : ℝ) ^ 2) +
      (1 / 2 : ℝ) * Real.log (29 + 5 * (f₂ : ℝ) ^ 2 + 2 * (g₂ : ℝ) ^ 2) ∧
    ∃ H : ColdPrice ℚ,
      ∀ (s : Finset (FinPlace ℚ)) {t : ℝ}, 0 < t →
        ∃ P : ∀ v : s, ColdPrice.Sample H (RingHom.id ℚ) t v,
          0 ≤ (∑ v : s, v.val.place.weight *
                ((P v).price.real (stdKroneckerLayout 5 5 5 5)
                    (RingHom.id ℚ ∘
                      intKroneckerToQ (sylvesterCubic f₁ g₁) (sylvesterCubic f₂ g₂)) -
                 H.real (stdKroneckerLayout 5 5 5 5)
                    (RingHom.id ℚ ∘
                      intKroneckerToQ (sylvesterCubic f₁ g₁) (sylvesterCubic f₂ g₂)))) +
              t * ((1 / 2 : ℝ) * Real.log (29 + 5 * (f₁ : ℝ) ^ 2 + 2 * (g₁ : ℝ) ^ 2) +
                   (1 / 2 : ℝ) * Real.log (29 + 5 * (f₂ : ℝ) ^ 2 + 2 * (g₂ : ℝ) ^ 2)) := by
  have harch := price_arch_sylvesterCubic_kronecker f₁ g₁ f₂ g₂
  refine ⟨kronecker_sylvesterCubic_det f₁ g₁ f₂ g₂, harch, ?_⟩
  obtain ⟨H, hH⟩ := ColdPrice.exists_pf ℚ
  have hne : intKroneckerToQ (sylvesterCubic f₁ g₁) (sylvesterCubic f₂ g₂) ≠ 0 := by
    intro h0
    have h00 : (((sylvesterCubic f₁ g₁ ⊗ₖ sylvesterCubic f₂ g₂)
        ((0 : Fin 5), (0 : Fin 5)) ((0 : Fin 5), (0 : Fin 5)) : ℤ) : ℚ) = 0 :=
      congrFun h0 ((0, 0), (0, 0))
    have h00' : (((sylvesterCubic f₁ g₁ 0 0 * sylvesterCubic f₂ g₂ 0 0 : ℤ) : ℚ)) = 0 := by
      rwa [Matrix.kronecker_apply] at h00
    simp [sylvesterCubic] at h00'
  have hint : ∀ ij : (Fin 5 × Fin 5) × (Fin 5 × Fin 5),
      IsIntegral ℤ (intKroneckerToQ (sylvesterCubic f₁ g₁) (sylvesterCubic f₂ g₂) ij) :=
    fun ij => by
      simpa [intKroneckerToQ] using
        isIntegral_algebraMap (R := ℤ) (A := ℚ)
          (x := ((sylvesterCubic f₁ g₁) ⊗ₖ (sylvesterCubic f₂ g₂)) ij.1 ij.2)
  refine ⟨H, fun s {t} ht => ?_⟩
  obtain ⟨P, hP⟩ := hH (RingHom.id ℚ) (stdKroneckerLayout 5 5 5 5) hne hint s ht
  rw [harch] at hP
  exact ⟨P, hP⟩

/-- **Combined `tmul` and `tpow` multiplicativity on Weierstrass Sylvester matrices**:
pairs exact `Price.arch` additivity / `n *` homogeneity with `ColdPrice.val_tmul`,
upstream `Price.cost_tpow`, and unconditional `ColdPrice.exists_pf ℚ` on `tmul`. -/
theorem coldPrice_sylvesterCubic_tmul_and_tpow (f₁ g₁ f₂ g₂ : ℤ) (n : ℕ) :
    Price.arch (tmul (intMatrixToQ (sylvesterCubic f₁ g₁))
                     (intMatrixToQ (sylvesterCubic f₂ g₂))) =
      (1 / 2 : ℝ) * Real.log (29 + 5 * (f₁ : ℝ) ^ 2 + 2 * (g₁ : ℝ) ^ 2) +
      (1 / 2 : ℝ) * Real.log (29 + 5 * (f₂ : ℝ) ^ 2 + 2 * (g₂ : ℝ) ^ 2) ∧
    Price.arch (tpow (intMatrixToQ (sylvesterCubic f₁ g₁)) n) =
      (n : ℝ) * ((1 / 2 : ℝ) * Real.log (29 + 5 * (f₁ : ℝ) ^ 2 + 2 * (g₁ : ℝ) ^ 2)) ∧
    (∀ (p : ColdPrice ℚ) (V : View Plane (Fin 5 × Fin 5)),
      p.val ((stdMatrixLayout 5 5).prod (stdMatrixLayout 5 5))
          (tmul (intMatrixToQ (sylvesterCubic f₁ g₁))
                (intMatrixToQ (sylvesterCubic f₂ g₂))) =
        p.val (stdMatrixLayout 5 5) (intMatrixToQ (sylvesterCubic f₁ g₁)) +
        p.val (stdMatrixLayout 5 5) (intMatrixToQ (sylvesterCubic f₂ g₂)) ∧
      p.toPrice.cost (V.pow n) (tpow (intMatrixToQ (sylvesterCubic f₁ g₁)) n) =
        n • p.toPrice.cost V (intMatrixToQ (sylvesterCubic f₁ g₁))) ∧
    ∃ H : ColdPrice ℚ,
      ∀ (s : Finset (FinPlace ℚ)) {t : ℝ}, 0 < t →
        ∃ P : ∀ v : s, ColdPrice.Sample H (RingHom.id ℚ) t v,
          0 ≤ (∑ v : s, v.val.place.weight *
                ((P v).price.real ((stdMatrixLayout 5 5).prod (stdMatrixLayout 5 5))
                    (RingHom.id ℚ ∘ tmul (intMatrixToQ (sylvesterCubic f₁ g₁))
                                         (intMatrixToQ (sylvesterCubic f₂ g₂))) -
                 H.real ((stdMatrixLayout 5 5).prod (stdMatrixLayout 5 5))
                    (RingHom.id ℚ ∘ tmul (intMatrixToQ (sylvesterCubic f₁ g₁))
                                         (intMatrixToQ (sylvesterCubic f₂ g₂))))) +
              t * ((1 / 2 : ℝ) * Real.log (29 + 5 * (f₁ : ℝ) ^ 2 + 2 * (g₁ : ℝ) ^ 2) +
                   (1 / 2 : ℝ) * Real.log (29 + 5 * (f₂ : ℝ) ^ 2 + 2 * (g₂ : ℝ) ^ 2)) := by
  have hpos₁ : 0 < ∑ ij : Fin 5 × Fin 5, ((sylvesterCubic f₁ g₁ ij.1 ij.2 : ℤ) : ℝ) ^ 2 := by
    rw [sylvesterCubic_frobenius_sq]; positivity
  have hpos₂ : 0 < ∑ ij : Fin 5 × Fin 5, ((sylvesterCubic f₂ g₂ ij.1 ij.2 : ℤ) : ℝ) ^ 2 := by
    rw [sylvesterCubic_frobenius_sq]; positivity
  have harch_tmul :
      Price.arch (tmul (intMatrixToQ (sylvesterCubic f₁ g₁))
                       (intMatrixToQ (sylvesterCubic f₂ g₂))) =
        (1 / 2 : ℝ) * Real.log (29 + 5 * (f₁ : ℝ) ^ 2 + 2 * (g₁ : ℝ) ^ 2) +
        (1 / 2 : ℝ) * Real.log (29 + 5 * (f₂ : ℝ) ^ 2 + 2 * (g₂ : ℝ) ^ 2) := by
    have h := price_arch_int_tmul_add
      (fun ij : Fin 5 × Fin 5 => sylvesterCubic f₁ g₁ ij.1 ij.2)
      (fun ij : Fin 5 × Fin 5 => sylvesterCubic f₂ g₂ ij.1 ij.2) hpos₁ hpos₂
    change Price.arch (tmul (intMatrixToQ (sylvesterCubic f₁ g₁))
                            (intMatrixToQ (sylvesterCubic f₂ g₂))) =
      Price.arch (intMatrixToQ (sylvesterCubic f₁ g₁)) +
      Price.arch (intMatrixToQ (sylvesterCubic f₂ g₂)) at h
    rw [h, price_arch_sylvesterCubic, price_arch_sylvesterCubic]
  have harch_tpow :
      Price.arch (tpow (intMatrixToQ (sylvesterCubic f₁ g₁)) n) =
        (n : ℝ) * ((1 / 2 : ℝ) * Real.log (29 + 5 * (f₁ : ℝ) ^ 2 + 2 * (g₁ : ℝ) ^ 2)) := by
    have h := price_arch_int_tpow_mul
      (fun ij : Fin 5 × Fin 5 => sylvesterCubic f₁ g₁ ij.1 ij.2) hpos₁ n
    change Price.arch (tpow (intMatrixToQ (sylvesterCubic f₁ g₁)) n) =
      (n : ℝ) * Price.arch (intMatrixToQ (sylvesterCubic f₁ g₁)) at h
    rw [h, price_arch_sylvesterCubic]
  refine ⟨harch_tmul, harch_tpow,
    fun p V => ⟨p.val_tmul _ _ _ _, p.toPrice.cost_tpow V _ n⟩, ?_⟩
  obtain ⟨H, hH⟩ := ColdPrice.exists_pf ℚ
  have hne : tmul (intMatrixToQ (sylvesterCubic f₁ g₁))
                  (intMatrixToQ (sylvesterCubic f₂ g₂)) ≠ 0 := by
    intro h0
    have h00 := congrFun h0 ((0, 0), (0, 0))
    simp [tmul, intMatrixToQ, sylvesterCubic] at h00
  have hint : ∀ ij : (Fin 5 × Fin 5) × (Fin 5 × Fin 5),
      IsIntegral ℤ (tmul (intMatrixToQ (sylvesterCubic f₁ g₁))
                         (intMatrixToQ (sylvesterCubic f₂ g₂)) ij) :=
    fun ij => by
      simpa [tmul, intMatrixToQ] using
        isIntegral_algebraMap (R := ℤ) (A := ℚ)
          (x := sylvesterCubic f₁ g₁ ij.1.1 ij.1.2 * sylvesterCubic f₂ g₂ ij.2.1 ij.2.2)
  refine ⟨H, fun s {t} ht => ?_⟩
  obtain ⟨P, hP⟩ := hH (RingHom.id ℚ) ((stdMatrixLayout 5 5).prod (stdMatrixLayout 5 5))
    hne hint s ht
  rw [harch_tmul] at hP
  exact ⟨P, hP⟩

/-- Shift law for `diagLoss` (corresponding to scalar multiplication shifting every valuation
exponent by a constant `c`). -/
theorem diagLoss_shift_const {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w)
    (a : Fin m → ℝ) (c lam : ℝ) :
    diagLoss w (fun j => a j + c) lam = diagLoss w a lam + lam * c := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold diagLoss
  have hfun : (fun j : Fin m => -lam * (a j + c)) = fun j : Fin m => -lam * a j + (-lam * c) := by
    funext j; ring
  rw [hfun, softR_add_const hw]
  ring

/-- Joint `(width, λ)` scaling law for `diagLoss`:
`diagLoss (c * w) a (c * λ) = c * diagLoss w a λ` for every `c > 0`. -/
theorem diagLoss_smul_width_lam {m : ℕ} {w c : ℝ} (hc : 0 < c)
    (a : Fin m → ℝ) (lam : ℝ) :
    diagLoss (c * w) a (c * lam) = c * diagLoss w a lam := by
  unfold diagLoss softR
  have harg : ∀ j : Fin m, -(c * lam) * a j / (c * w) = -lam * a j / w := by
    intro j
    calc
      -(c * lam) * a j / (c * w) = (c * (-lam * a j)) / (c * w) := by ring
      _ = -lam * a j / w := mul_div_mul_left _ _ hc.ne'
  simp_rw [harg]
  ring

/-- Direct specialization of `PlacedTensorPrice.diagLoss_tensor_add` to pairs of `5 × 5`
Weierstrass Sylvester Smith exponent vectors. -/
theorem diagLoss_sylvester_pair_tensor_add {w : ℝ}
    (a b : Fin 5 → ℝ) (lam : ℝ) :
    w * Real.log (25 : ℝ) -
        w * Real.log (∑ p : Fin 5 × Fin 5, Real.exp (-lam * (a p.1 + b p.2) / w)) =
      diagLoss w a lam + diagLoss w b lam := by
  simpa [show ((5 * 5 : ℕ) : ℝ) = (25 : ℝ) by norm_num] using
    diagLoss_tensor_add (by decide : 0 < 5) (by decide : 0 < 5) a b lam

end BirkarProblem6.TensorGeometry

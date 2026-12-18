import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import BirkarProblem6.TensorGeometry.PlacedTensorPrice

/-!
# Three-Site Planar Geometry and Width Comparison (`W(S)`)

Formalizes the exact planar semiperimeter width `W(A, B, C)` from OpenAI's
*Euclidean geometry in the asymptotic spectrum of tensors* (Nov 24, 2026) and
*Simultaneous adelic comparison and arithmetic tensor geometry* (Dec 14, 2026),
and connects it to Birkar Problem (6)'s higher-order tensor local losses:

1. `semiperimeter A B C := (‖A - B‖ + ‖B - C‖ + ‖C - A‖) / 2`:
   - `semiperimeter_nonneg`, `semiperimeter_singleton`,
   - `semiperimeter_pair` (collapses to Euclidean distance `‖A - B‖` when two sites coincide!),
   - `semiperimeter_unit_triangle` (equals `3/2` for a unit equilateral triangle),
   - `semiperimeter_smul` (exact degree-1 positive homogeneity),
   - `semiperimeter_translate` (translation invariance),
   - `semiperimeter_ge_dist` (every pairwise flattening distance is `≤ W(A, B, C)`).
2. **Exact `diagLoss` width comparison theorem**:
   for `0 < w ≤ w'` and `m ≥ 1`:
   `diagLoss w a λ ≤ diagLoss w' a λ ≤ diagLoss w a λ + (w' - w) * log m`.
   In particular, placing a diagonal tensor at the vertices of a unit equilateral triangle
   (`W = 3/2`) versus a matrix flattening (`W = 1`) shifts local loss by an amount in
   `[0, (1/2) * log m]`, while leaving the `λ → 0⁺` derivative `(1/m) ∑ a_j` invariant!
-/

namespace BirkarProblem6.TensorGeometry

/-- A point in the Euclidean plane `ℝ²`. -/
abbrev PlanePt := EuclideanSpace ℝ (Fin 2)

/-- Half the perimeter of the triangle with vertices `A, B, C ∈ ℝ²`, matching
OpenAI's normalized mean width `W({A, B, C})` (Dec 14 §1, Nov 24 Thm 1.1). -/
noncomputable def semiperimeter (A B C : PlanePt) : ℝ :=
  (‖A - B‖ + ‖B - C‖ + ‖C - A‖) / 2

theorem semiperimeter_nonneg (A B C : PlanePt) : 0 ≤ semiperimeter A B C := by
  unfold semiperimeter
  have := norm_nonneg (A - B)
  have := norm_nonneg (B - C)
  have := norm_nonneg (C - A)
  linarith

theorem semiperimeter_singleton (A : PlanePt) : semiperimeter A A A = 0 := by
  simp [semiperimeter]

/-- When two sites merge (`A = B`), the 3-site width collapses to the 2-site
matrix distance `‖A - C‖`! -/
theorem semiperimeter_pair_left (A C : PlanePt) : semiperimeter A A C = ‖A - C‖ := by
  unfold semiperimeter
  rw [sub_self, norm_zero, norm_sub_rev C A]
  ring

theorem semiperimeter_pair_right (A C : PlanePt) : semiperimeter A C C = ‖A - C‖ := by
  unfold semiperimeter
  rw [sub_self, norm_zero, norm_sub_rev C A]
  ring

/-- Translation invariance of `W({A, B, C})`. -/
theorem semiperimeter_translate (v A B C : PlanePt) :
    semiperimeter (A + v) (B + v) (C + v) = semiperimeter A B C := by
  simp [semiperimeter]

/-- Exact positive homogeneity of degree 1 under scaling of the plane. -/
theorem semiperimeter_smul {s : ℝ} (hs : 0 ≤ s) (A B C : PlanePt) :
    semiperimeter (s • A) (s • B) (s • C) = s * semiperimeter A B C := by
  unfold semiperimeter
  rw [← smul_sub, ← smul_sub, ← smul_sub, norm_smul, norm_smul, norm_smul,
      Real.norm_of_nonneg hs]
  ring

/-- Every pairwise edge length (flattening width) is bounded above by the semiperimeter `W`. -/
theorem dist_le_semiperimeter_ab (A B C : PlanePt) : ‖A - B‖ ≤ semiperimeter A B C := by
  unfold semiperimeter
  have htri : ‖A - B‖ ≤ ‖B - C‖ + ‖C - A‖ := by
    have heq : A - B = (A - C) + (C - B) := by abel
    rw [heq]
    calc
      ‖(A - C) + (C - B)‖ ≤ ‖A - C‖ + ‖C - B‖ := norm_add_le _ _
      _ = ‖B - C‖ + ‖C - A‖ := by rw [norm_sub_rev A C, norm_sub_rev C B, add_comm]
  linarith

theorem dist_le_semiperimeter_bc (A B C : PlanePt) : ‖B - C‖ ≤ semiperimeter A B C := by
  have h := dist_le_semiperimeter_ab B C A
  have hsym : semiperimeter B C A = semiperimeter A B C := by unfold semiperimeter; ring
  rwa [hsym] at h

theorem dist_le_semiperimeter_ca (A B C : PlanePt) : ‖C - A‖ ≤ semiperimeter A B C := by
  have h := dist_le_semiperimeter_ab C A B
  have hsym : semiperimeter C A B = semiperimeter A B C := by unfold semiperimeter; ring
  rwa [hsym] at h

/-- Any unit-side equilateral triangle gives `W = 3/2` (OpenAI's "half the perimeter"). -/
theorem semiperimeter_unit_equilateral {A B C : PlanePt}
    (hab : ‖A - B‖ = 1) (hbc : ‖B - C‖ = 1) (hca : ‖C - A‖ = 1) :
    semiperimeter A B C = 3 / 2 := by
  rw [semiperimeter, hab, hbc, hca]
  norm_num

/-! ## Exact Width-Comparison Bounds for `diagLoss` -/

/-- **Monotonicity & inflation bounds for `diagLoss` under widening sites `w ≤ w'`**:
`diagLoss w a λ ≤ diagLoss w' a λ ≤ diagLoss w a λ + (w' - w) * log m`. -/
theorem diagLoss_width_comparison {m : ℕ} (hm : 0 < m) {w w' : ℝ}
    (hw : 0 < w) (hww' : w ≤ w') (a : Fin m → ℝ) (lam : ℝ) :
    diagLoss w a lam ≤ diagLoss w' a lam ∧
      diagLoss w' a lam ≤ diagLoss w a lam + (w' - w) * Real.log m := by
  have hlo : softR w (fun j => -lam * a j) ≤ softR w' (fun j => -lam * a j) :=
    softR_le_of_width_le hm hw hww' _
  have hhi : softR w' (fun j => -lam * a j) ≤
      softR w (fun j => -lam * a j) + (w' - w) * Real.log m :=
    softR_width_le_add_log hm hw hww' _
  unfold diagLoss
  constructor <;> linarith

/-- **Exact triangle-vs-flattening bound** for any diagonal order-3 tensor placed at
unit-side equilateral triangle vertices (`W = 3/2`) vs any unit-edge flattening (`W = 1`):
`diagLoss 1 a λ ≤ diagLoss (3/2) a λ ≤ diagLoss 1 a λ + (1/2) * log m`,
while both have the **exact same `λ → 0⁺` derivative `(∑ a_j) / m`**! -/
theorem unit_triangle_vs_flattening {m : ℕ} (hm : 0 < m)
    (a : Fin m → ℝ) (lam : ℝ) :
    diagLoss 1 a lam ≤ diagLoss (3 / 2) a lam ∧
    diagLoss (3 / 2) a lam ≤ diagLoss 1 a lam + (1 / 2) * Real.log m ∧
    deriv (diagLoss (3 / 2) a) 0 = deriv (diagLoss 1 a) 0 := by
  have hcomp := diagLoss_width_comparison hm zero_lt_one (by norm_num : (1 : ℝ) ≤ 3 / 2) a lam
  have hd1 := (diagLoss_hasDerivAt_zero hm (by norm_num : (0 : ℝ) < 3 / 2) a).deriv
  have hd2 := (diagLoss_hasDerivAt_zero hm zero_lt_one a).deriv
  refine ⟨hcomp.1, ?_, by rw [hd1, hd2]⟩
  linarith [hcomp.2]

end BirkarProblem6.TensorGeometry

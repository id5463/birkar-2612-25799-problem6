import Mathlib
import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global
import BirkarProblem6.TensorGeometry.PlacedTensorPrice
import BirkarProblem6.TensorGeometry.PlacedTensor3D
import BirkarProblem6.TensorGeometry.GeneralHMTCBridge
import BirkarProblem6.StringTheory.Weierstrass7Brane

/-!
# Upstream `ColdPrice.exists_pf` Integration & Weierstrass / Order-3 ATG Bridge

Connects the vendored 242-file pure-Mathlib `openai/math` closure of
`OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.exists_pf`
(`25d68c071b4859f800ddbe07a3d51f37830104d2`, Apache-2.0, identical toolchain `Lean v4.34.1` and
`Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612`) directly to this repository's
Arithmetic Tensor Geometry (ATG) and Weierstrass elliptic-fibration modules:

1. **Zero-`sorry` audit of upstream `ColdPrice.exists_pf` and `Price.localProductFormula`**
   (registered in `Audit.lean` so `gate.sh` machine-verifies the entire 242-file proof term
   against `{propext, Classical.choice, Quot.sound}`).
2. **Exact `soft` / `softR` alignment** (`oai_soft_coe_eq_softR`): for every width `w > 0` and
   every nonempty finite index type, `openai/math`'s `WithBot ℝ` softmax `soft w` coincides
   identically with `BirkarProblem6.TensorGeometry.softR w`, welding `Price.direct` directly
   to our `diagLoss` local-loss calculus.
3. **Planar `Layout Plane` placements** for arbitrary `q × n` matrices (`matrixLayout`) and
   `2 × 2 × 2` order-3 tensors (`tensor222Layout`), including the unit equilateral triangle
   placement `equilateralTensorLayout` matching `PlacedTensor3D.semiperimeter_unit_equilateral`.
4. **Unconditional `ColdPrice` simultaneous adelic product formula** instantiated directly on:
   - any nonzero integral `q × n` matrix (`coldPrice_integral_matrix_productFormula`),
   - every short Weierstrass Sylvester cubic matrix `sylvesterCubic f g` for all `f, g : ℤ`
     (`coldPrice_weierstrass_sylvester_productFormula`),
   - any nonzero integral order-3 `2 × 2 × 2` tensor placed at a unit equilateral triangle
     (`coldPrice_order3_tensor_productFormula`),
   - specifically `nondiagTensor3` (`cayleyHyperdet = 5`, where all three `2 × 4` flattenings
     have trivial maximal-minor ideal `⊤`, `coldPrice_nondiagTensor3_productFormula`).

## Honest scope note

This discharges the finite-form arithmetic tensor price existence (`r:input` /
`ColdPrice.exists_pf`) inside this repository's Lean kernel with zero custom axioms.
It does **not** prove the full Borel-probability-law expectation statement `thm:A3` of
*Simultaneous adelic comparison and arithmetic tensor geometry* (Dec 14, 2026) — which has
no standalone Lean theorem in `openai/math` — nor does it prove global klt/slc on singular
compactifications or codimension-2 `(4, 6)` centres.
-/

namespace BirkarProblem6.TensorGeometry

open scoped BigOperators
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith
open BirkarProblem6.StringTheory

/-! ## 1. Direct `WithBot ℝ` Softmax Alignment (`OAI.soft` = `softR`) -/

/-- For positive width `w > 0` and any nonempty finite family of real values,
`openai/math`'s `WithBot ℝ` log-sum-exp `soft` coincides with `softR`. -/
theorem oai_soft_coe_eq_softR {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ℝ} (hw : 0 < w) (a : ι → ℝ) :
    OAI.NumberTheory.ExtendedRiemannHypothesis.soft w (fun i => (a i : WithBot ℝ)) =
      (softR w a : WithBot ℝ) := by
  have hw0 : w ≠ 0 := ne_of_gt hw
  have hsum_pos : 0 < ∑ i : ι, Real.exp (a i / w) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hsum_ne : (∑ i : ι, Real.exp (a i / w)) ≠ 0 := ne_of_gt hsum_pos
  have hterm : ∀ i : ι,
      OAI.NumberTheory.ExtendedRiemannHypothesis.expBot
        (OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot w⁻¹ (a i : WithBot ℝ)) =
      Real.exp (a i / w) := by
    intro i
    change Real.exp (w⁻¹ * a i) = Real.exp (a i / w)
    rw [div_eq_inv_mul]
  have hsum_eq :
      (∑ i : ι,
        OAI.NumberTheory.ExtendedRiemannHypothesis.expBot
          (OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot w⁻¹ (a i : WithBot ℝ))) =
      ∑ i : ι, Real.exp (a i / w) :=
    Finset.sum_congr rfl fun i _ => hterm i
  unfold OAI.NumberTheory.ExtendedRiemannHypothesis.soft softR
  simp only [hw0, ↓reduceIte, hsum_eq]
  unfold OAI.NumberTheory.ExtendedRiemannHypothesis.logBot
  simp only [hsum_ne, ↓reduceIte]
  rfl

/-- Exact alignment between `OAI.soft` and `BirkarProblem6.TensorGeometry.diagLoss`. -/
theorem oai_soft_neg_eq_diagLoss {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w)
    (a : Fin m → ℝ) (lam : ℝ) :
    OAI.NumberTheory.ExtendedRiemannHypothesis.soft w
        (fun j : Fin m => ((-lam * a j : ℝ) : WithBot ℝ)) =
      ((w * Real.log m - diagLoss w a lam : ℝ) : WithBot ℝ) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [oai_soft_coe_eq_softR hw]
  congr 1
  unfold diagLoss softR
  ring

/-! ## 2. Planar `Layout Plane` Placements for Matrices & Order-3 Tensors -/

/-- Convenience constructor for a point in `OAI`'s `Plane` (= `EuclideanSpace ℝ (Fin 2)`). -/
noncomputable def oaiPlanePt (x y : ℝ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

/-- `OAI`'s `Plane` coincides definitionally with `PlacedTensor3D.PlanePt`. -/
theorem oaiPlanePt_eq_planePt (x y : ℝ) :
    (oaiPlanePt x y : PlanePt) = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] :=
  rfl

/-- First vertex `(0, 0)` of the unit equilateral triangle in `Plane`. -/
noncomputable def eqTriA : Plane := oaiPlanePt 0 0

/-- Second vertex `(1, 0)` of the unit equilateral triangle in `Plane`. -/
noncomputable def eqTriB : Plane := oaiPlanePt 1 0

/-- Third vertex `(1/2, √3/2)` of the unit equilateral triangle in `Plane`. -/
noncomputable def eqTriC : Plane := oaiPlanePt (1 / 2) (Real.sqrt 3 / 2)

/-- The vertices `eqTriA, eqTriB, eqTriC` form a unit equilateral triangle in `Plane`,
so their planar semiperimeter width equals `3/2`. -/
theorem eqTri_semiperimeter : semiperimeter eqTriA eqTriB eqTriC = 3 / 2 := by
  apply semiperimeter_unit_equilateral
  · rw [EuclideanSpace.norm_eq]
    have h : ∑ i : Fin 2, ‖(eqTriA - eqTriB) i‖ ^ 2 = 1 := by
      simp [Fin.sum_univ_two, eqTriA, eqTriB, oaiPlanePt]
    rw [h, Real.sqrt_one]
  · rw [EuclideanSpace.norm_eq]
    have h : ∑ i : Fin 2, ‖(eqTriB - eqTriC) i‖ ^ 2 = 1 := by
      simp [Fin.sum_univ_two, eqTriB, eqTriC, oaiPlanePt]
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [h, Real.sqrt_one]
  · rw [EuclideanSpace.norm_eq]
    have h : ∑ i : Fin 2, ‖(eqTriC - eqTriA) i‖ ^ 2 = 1 := by
      simp [Fin.sum_univ_two, eqTriC, eqTriA, oaiPlanePt]
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [h, Real.sqrt_one]

/-- Planar layout placing a `q × n` matrix at sites `p₀, p₁ ∈ Plane`. -/
def matrixLayout (p₀ p₁ : Plane) (q n : ℕ) : Layout Plane (Fin q × Fin n) :=
  (Layout.atom p₀ (Fin q)).prod (Layout.atom p₁ (Fin n))

/-- Standard unit-distance planar layout for a `q × n` matrix at `(0, 0)` and `(1, 0)`. -/
noncomputable def stdMatrixLayout (q n : ℕ) : Layout Plane (Fin q × Fin n) :=
  matrixLayout eqTriA eqTriB q n

/-- Planar layout placing a `2 × 2 × 2` order-3 tensor at sites `p₀, p₁, p₂ ∈ Plane`. -/
def tensor222Layout (p₀ p₁ p₂ : Plane) : Layout Plane (Fin 2 × Fin 2 × Fin 2) :=
  (Layout.atom p₀ (Fin 2)).prod ((Layout.atom p₁ (Fin 2)).prod (Layout.atom p₂ (Fin 2)))

/-- Unit equilateral triangle layout for a `2 × 2 × 2` order-3 tensor. -/
noncomputable def equilateralTensorLayout : Layout Plane (Fin 2 × Fin 2 × Fin 2) :=
  tensor222Layout eqTriA eqTriB eqTriC

/-- Flatten a `q × n` integer matrix into a rational array indexed by `Fin q × Fin n`. -/
def intMatrixToQ {q n : ℕ} (M : Matrix (Fin q) (Fin n) ℤ) : (Fin q × Fin n) → ℚ :=
  fun ij => (M ij.1 ij.2 : ℚ)

/-- Flatten a `2 × 2 × 2` integer tensor into a rational array indexed by `Fin 2 × Fin 2 × Fin 2`. -/
def intTensor222ToQ (T : Tensor222 ℤ) : (Fin 2 × Fin 2 × Fin 2) → ℚ :=
  fun ijk => (T ijk.1 ijk.2.1 ijk.2.2 : ℚ)

/-! ## 3. Re-export & Unconditional `ColdPrice` Instantiations over `ℚ` -/

/-- Direct re-export of upstream `openai/math` `ColdPrice.exists_pf` specialized to `ℚ`. -/
theorem coldPrice_exists_pf_rat :
    ∃ H : ColdPrice ℚ, H.ProductFormula :=
  ColdPrice.exists_pf ℚ

/-- Direct re-export of upstream `openai/math` `ColdPrice.exists_pf` over any algebraic
extension `A` of `ℚ`. -/
theorem coldPrice_exists_pf_alg (A : Type) [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] :
    ∃ H : ColdPrice A, H.ProductFormula :=
  ColdPrice.exists_pf A

/-- Unconditional `ColdPrice` simultaneous adelic product formula for **every** nonzero integral
`q × n` matrix placed at arbitrary planar sites `p₀, p₁ ∈ Plane`, over `ℚ`. -/
theorem coldPrice_integral_matrix_productFormula {q n : ℕ}
    (p₀ p₁ : Plane) (M : Matrix (Fin q) (Fin n) ℤ) (hM : M ≠ 0) :
    ∃ H : ColdPrice ℚ,
      ∀ (s : Finset (FinPlace ℚ)) {t : ℝ}, 0 < t →
        ∃ P : ∀ v : s, ColdPrice.Sample H (RingHom.id ℚ) t v,
          0 ≤ (∑ v : s, v.val.place.weight *
                ((P v).price.real (matrixLayout p₀ p₁ q n) (RingHom.id ℚ ∘ intMatrixToQ M) -
                 H.real (matrixLayout p₀ p₁ q n) (RingHom.id ℚ ∘ intMatrixToQ M))) +
              t * Price.arch (intMatrixToQ M) := by
  obtain ⟨H, hH⟩ := ColdPrice.exists_pf ℚ
  have hT_ne : intMatrixToQ M ≠ 0 := by
    intro h0
    apply hM
    ext i j
    have hij := congrFun h0 (i, j)
    dsimp [intMatrixToQ] at hij
    exact_mod_cast hij
  have hT_int : ∀ ij : Fin q × Fin n, IsIntegral ℤ (intMatrixToQ M ij) :=
    fun ij => by simpa [intMatrixToQ] using isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := M ij.1 ij.2)
  exact ⟨H, fun s {t} ht => hH (RingHom.id ℚ) (matrixLayout p₀ p₁ q n) hT_ne hT_int s ht⟩

/-- Unconditional `ColdPrice` simultaneous adelic product formula instantiated directly on the
Weierstrass cubic Sylvester matrix `sylvesterCubic f g` for **every** pair `(f, g) ∈ ℤ²`! -/
theorem coldPrice_weierstrass_sylvester_productFormula (f g : ℤ) :
    ∃ H : ColdPrice ℚ,
      ∀ (s : Finset (FinPlace ℚ)) {t : ℝ}, 0 < t →
        ∃ P : ∀ v : s, ColdPrice.Sample H (RingHom.id ℚ) t v,
          0 ≤ (∑ v : s, v.val.place.weight *
                ((P v).price.real (stdMatrixLayout 5 5)
                    (RingHom.id ℚ ∘ intMatrixToQ (sylvesterCubic f g)) -
                 H.real (stdMatrixLayout 5 5)
                    (RingHom.id ℚ ∘ intMatrixToQ (sylvesterCubic f g)))) +
              t * Price.arch (intMatrixToQ (sylvesterCubic f g)) := by
  have hne : sylvesterCubic f g ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [sylvesterCubic] at h00
  exact coldPrice_integral_matrix_productFormula eqTriA eqTriB (sylvesterCubic f g) hne

/-- Unconditional `ColdPrice` simultaneous adelic product formula for **every** nonzero integral
order-3 `2 × 2 × 2` tensor placed at the unit equilateral triangle `(eqTriA, eqTriB, eqTriC)`
(genuinely outside the 2-order matrix Hadamard proof in `MatrixAndHeightProof.lean`). -/
theorem coldPrice_order3_tensor_productFormula (T : Tensor222 ℤ) (hT : T ≠ 0) :
    ∃ H : ColdPrice ℚ,
      ∀ (s : Finset (FinPlace ℚ)) {t : ℝ}, 0 < t →
        ∃ P : ∀ v : s, ColdPrice.Sample H (RingHom.id ℚ) t v,
          0 ≤ (∑ v : s, v.val.place.weight *
                ((P v).price.real equilateralTensorLayout (RingHom.id ℚ ∘ intTensor222ToQ T) -
                 H.real equilateralTensorLayout (RingHom.id ℚ ∘ intTensor222ToQ T))) +
              t * Price.arch (intTensor222ToQ T) := by
  obtain ⟨H, hH⟩ := ColdPrice.exists_pf ℚ
  have hT_ne : intTensor222ToQ T ≠ 0 := by
    intro h0
    apply hT
    funext i j k
    have hijk := congrFun h0 (i, j, k)
    dsimp [intTensor222ToQ] at hijk
    exact_mod_cast hijk
  have hT_int : ∀ ijk : Fin 2 × Fin 2 × Fin 2, IsIntegral ℤ (intTensor222ToQ T ijk) :=
    fun ijk => by simpa [intTensor222ToQ] using isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := T ijk.1 ijk.2.1 ijk.2.2)
  exact ⟨H, fun s {t} ht => hH (RingHom.id ℚ) equilateralTensorLayout hT_ne hT_int s ht⟩

/-- Instantiation of `ColdPrice.exists_pf` directly on `nondiagTensor3` (whose three `2 × 4`
flattenings all have `maxMinorIdeal = ⊤`, while `cayleyHyperdet = 5`). -/
theorem coldPrice_nondiagTensor3_productFormula :
    cayleyHyperdet nondiagTensor3 = 5 ∧
    ∃ H : ColdPrice ℚ,
      ∀ (s : Finset (FinPlace ℚ)) {t : ℝ}, 0 < t →
        ∃ P : ∀ v : s, ColdPrice.Sample H (RingHom.id ℚ) t v,
          0 ≤ (∑ v : s, v.val.place.weight *
                ((P v).price.real equilateralTensorLayout
                    (RingHom.id ℚ ∘ intTensor222ToQ nondiagTensor3) -
                 H.real equilateralTensorLayout
                    (RingHom.id ℚ ∘ intTensor222ToQ nondiagTensor3))) +
              t * Price.arch (intTensor222ToQ nondiagTensor3) := by
  have hne : nondiagTensor3 ≠ 0 := by
    intro h0
    have h000 := congrFun (congrFun (congrFun h0 0) 0) 0
    simp [nondiagTensor3] at h000
  exact ⟨nondiagTensor3_beyond_flattenings.1,
    coldPrice_order3_tensor_productFormula nondiagTensor3 hne⟩

end BirkarProblem6.TensorGeometry

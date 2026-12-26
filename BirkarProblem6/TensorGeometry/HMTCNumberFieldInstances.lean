import Mathlib
import BirkarProblem6.TensorGeometry.PlacedTensorPrice
import BirkarProblem6.TensorGeometry.MatrixAndHeightProof
import BirkarProblem6.TensorGeometry.GeneralHMTCBridge
import BirkarProblem6.TensorGeometry.HMTCSharpness
import BirkarProblem6.TensorGeometry.FunctionFieldKTPrice
import BirkarProblem6.Rules.FunctionFieldHeight

/-!
# HMTC Bridge Instances over the Quadratic Number Field `ℚ(i)` and Non-Diagonal Tensors (§7)

Additional concrete instances for the HMTC bridge of §7, complementing the existing `ℤ`-model
(`GeneralHMTCBridge.exists_bounded_weierstrass_priceInput`) and the `k[t] / k(t) / ℚ` function-field
instances (`TensorGeometry.FunctionFieldKTPrice`, `Rules.FunctionFieldHeight`).

1. **§1 — `ℚ(i)` place package (Gaussian-integer norm form)**:
   - `gaussianNormSq`, `gaussianNormSq_cast`, `gaussianNormSq_eq_zero_iff`: the norm form
     `N(a + b·i) = a² + b²` on `ℤ[i]`, its real cast, and `N(α) = 0 ↔ α = 0`.
   - `gaussianNormPlaces`, `gaussianPlaceExp`, `gaussian_norm_product_formula`: the place support
     is **all** rational primes `p ∣ N(α)` (no fixed-`S` truncation) with place exponent
     `v_p(N(α)) · log p`, and the `ℚ(i)` product formula
     `∑_{p ∣ N(α)} v_p(N(α)) log p = log N(α)`.
   - `sum_factorization_log_eq_of_subset`: the product formula on any place superset
     `N.primeFactors ⊆ S` (used for the rank-`2` instance).
   - `GaussianIntFam`, `gaussianPlacePriceInput`, `gaussianPlacePriceInput_uniform`,
     `gaussianPlace_uniform_codim1_klt_threshold`: explicit `PriceInput (GaussianIntFam M) ℕ 1`
     with width `2` (the two archimedean places of `ℚ(i)`), **exact** comparison equality
     `∑_p diagLoss 2 (exp p) λ = λ · log N` for all `λ > 0` (via `HMTCSharpness.diagLoss_const`),
     uniform family height `H₀ = log (2 M²)`, and the resulting uniform codimension-1 threshold
     `t₀ = (1 - β) / (b β + H₀)` from `GeneralHMTCBridge.uniform_family_codim1_klt_threshold`.

2. **§2 — rank-`2` Gaussian pair instance**:
   - `GaussianPairFam`, `gaussianPairPlaces`, `gaussianPairPlaceExp`,
     `gaussianPair_comparison_le`, `gaussianTwoRankPriceInput`,
     `gaussianTwoRank_uniform_threshold`: place support `N₁.primeFactors ∪ N₂.primeFactors`,
     exponent vector `(v_p(N₁) log p, v_p(N₂) log p)`, height `(log N₁ + log N₂) / 2`
     (`q = 2`, `w = 1`), comparison via `diagLoss_le_mean_mul_lam` plus two applications of the
     product formula, uniform height `H₀ = log (2 M²)`, threshold
     `t₀ = (1 - β) / (b β + 2 H₀)`.

3. **§3 — explicit non-diagonal `2 × 2` and `3 × 3` integer tensors**:
   - `one_le_frobeniusNorm_of_det_ne_zero`: every nonsingular integer `q × q` matrix (`q > 0`)
     has `‖T‖_F ≥ 1`, so its log-Frobenius height is nonnegative.
   - `matrixPriceInputOfSmith`: general `PriceInput Unit ℕ q` from a nonsingular `q × q` integer
     matrix `T` plus Smith-type data `d : Fin q → ℕ` (`∏ j, d j ∣ |det T|`), reusing
     `MatrixAndHeightProof.int_matrix_simultaneous_comparison`.
   - `nondiagMatrix2 = [[2, 1], [1, 2]]` (`det = 3`, `d = (1, 3)`) and
     `nondiagMatrix3 = [[2, 3, 0], [0, 3, 5], [0, 0, 5]]` (`det = 30`, `d = (2, 3, 5)`), with their
     `PriceInput` instances (place supports `{3}` resp. `{2, 3, 5}`) and
     `nondiagMatrix2_threshold` / `nondiagMatrix3_threshold`.

**Honest scope notes.**
- No prime-ideal / valuation theory of `ℤ[i]` is formalized here: places are indexed by
  *rational* primes `p`, with exponent `v_p(N(α))`, which equals the sum of the `p`-adic
  valuations over the primes of `ℤ[i]` above `p`. The splitting pattern (`p ≡ 1 mod 4` splits,
  `p ≡ 3 mod 4` stays inert, `2 = -i (1 + i)²`) is **not** proved, and no `ℚ(i)` residue-field
  weights are supplied.
- The number-field case is therefore an *instance of the place-indexed interface* with a
  norm-form height, not a proof of `SimAdelic` Theorem 1.3 / ATG Corollary 5.9; a uniform
  positive codimension-2 `δ₃` remains impossible in general (see
  `GeneralHMTCBridge.codim1_cannot_imply_codim2_lct`).
- Every statement here is a codimension-1 comparison / threshold statement. Zero `sorry`, zero
  custom axioms (standard axioms only).
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.TensorGeometry

open scoped BigOperators Matrix

/-! ## §1. `ℚ(i)` Place Package: Gaussian Norm Form and All-Prime Product Formula -/

/-- Squared norm `N(a + b·i) = a² + b²` of the Gaussian integer `a + b·i ∈ ℤ[i]`. -/
def gaussianNormSq (a b : ℤ) : ℕ := a.natAbs ^ 2 + b.natAbs ^ 2

/-- Real cast of the Gaussian norm form: `N(a + b·i) = a² + b²` in `ℝ`. -/
theorem gaussianNormSq_cast (a b : ℤ) :
    ((gaussianNormSq a b : ℕ) : ℝ) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
  have h1 : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    exact Int.cast_abs
  have h2 : ((b.natAbs : ℕ) : ℝ) = |(b : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    exact Int.cast_abs
  unfold gaussianNormSq
  push_cast
  rw [h1, h2, sq_abs, sq_abs]

/-- `ℤ[i]` is a domain in norm form: `N(a + b·i) = 0` iff `a = 0` and `b = 0`. -/
theorem gaussianNormSq_eq_zero_iff (a b : ℤ) : gaussianNormSq a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hR : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = 0 := by
      have hcast := gaussianNormSq_cast a b
      rw [← hcast, h]
      simp
    have ha : (a : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]
    have hb : (b : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]
    exact ⟨Int.cast_eq_zero.mp (sq_eq_zero_iff.mp ha), Int.cast_eq_zero.mp (sq_eq_zero_iff.mp hb)⟩
  · rintro ⟨rfl, rfl⟩
    simp [gaussianNormSq]

/-- Place support of the Gaussian integer `a + b·i`: **all** rational primes dividing
`N(a + b·i)` (no fixed finite truncation `S`). -/
def gaussianNormPlaces (a b : ℤ) : Finset ℕ := (gaussianNormSq a b).primeFactors

/-- Place exponent of the Gaussian integer `a + b·i` at the rational prime `p`:
`v_p(N(a + b·i)) · log p`. -/
def gaussianPlaceExp (a b : ℤ) (p : ℕ) : ℝ :=
  ((gaussianNormSq a b).factorization p : ℝ) * Real.log p

/-- **`ℚ(i)` product formula in norm form**: for `N(a + b·i) ≠ 0`,
`∑_{p ∣ N(α)} v_p(N(α)) · log p = log N(α)`. -/
theorem gaussian_norm_product_formula {a b : ℤ} (h : gaussianNormSq a b ≠ 0) :
    ∑ p ∈ gaussianNormPlaces a b, gaussianPlaceExp a b p =
      Real.log ((gaussianNormSq a b : ℕ) : ℝ) := by
  simp only [gaussianNormPlaces, gaussianPlaceExp]
  exact sum_factorization_mul_log_eq_log (Nat.pos_of_ne_zero h)

/-- **Product formula on any place superset**: if `S` contains all prime divisors of `N > 0`, then
`∑_{p ∈ S} v_p(N) log p = log N`. -/
theorem sum_factorization_log_eq_of_subset {N : ℕ} (hN : 0 < N) {S : Finset ℕ}
    (hsub : N.primeFactors ⊆ S) :
    ∑ p ∈ S, (N.factorization p : ℝ) * Real.log p = Real.log (N : ℝ) := by
  rw [← sum_factorization_mul_log_eq_log hN]
  refine (Finset.sum_subset hsub fun p _ hnot => ?_).symm
  have hz : N.factorization p = 0 := by
    by_contra hne
    exact hnot (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
  simp [hz]

/-- Bounded nonzero Gaussian integers: `N(a + b·i) ≠ 0` and `|a|, |b| ≤ M`. -/
abbrev GaussianIntFam (M : ℕ) :=
  { ab : ℤ × ℤ // gaussianNormSq ab.1 ab.2 ≠ 0 ∧ |ab.1| ≤ (M : ℤ) ∧ |ab.2| ≤ (M : ℤ) }

/-- Explicit `PriceInput (GaussianIntFam M) ℕ 1`: place support = all primes dividing the norm,
place exponent `v_p(N) log p`, height `log N`, width `2` (two archimedean places of `ℚ(i)`).
The comparison is an **exact equality** for every `λ > 0`. -/
def gaussianPlacePriceInput {M : ℕ} : PriceInput (GaussianIntFam M) ℕ 1 where
  places := fun x => gaussianNormPlaces x.1.1 x.1.2
  exp := fun x p _ => gaussianPlaceExp x.1.1 x.1.2 p
  exp_nonneg := fun x p _ _ => by
    by_cases hp : p = 0
    · simp [gaussianPlaceExp, hp]
    · exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp))
  height := fun x => Real.log ((gaussianNormSq x.1.1 x.1.2 : ℕ) : ℝ)
  height_nonneg := fun x => Real.log_nonneg (by
    have h1 : 1 ≤ gaussianNormSq x.1.1 x.1.2 := Nat.one_le_iff_ne_zero.mpr x.2.1
    exact_mod_cast h1)
  width := 2
  width_pos := by norm_num
  comparison := fun x lam _hlam => by
    calc
      ∑ p ∈ gaussianNormPlaces x.1.1 x.1.2,
            diagLoss 2 (fun _ : Fin 1 => gaussianPlaceExp x.1.1 x.1.2 p) lam
          = ∑ p ∈ gaussianNormPlaces x.1.1 x.1.2,
              lam * gaussianPlaceExp x.1.1 x.1.2 p :=
            Finset.sum_congr rfl fun p _ =>
              diagLoss_const (q := 1) (by decide) (by norm_num) _ lam
      _ = lam * ∑ p ∈ gaussianNormPlaces x.1.1 x.1.2, gaussianPlaceExp x.1.1 x.1.2 p :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ lam * Real.log ((gaussianNormSq x.1.1 x.1.2 : ℕ) : ℝ) :=
            le_of_eq (by rw [gaussian_norm_product_formula x.2.1])

/-- Uniform height bound `H₀ = log (2 M²)` for the bounded Gaussian-integer family (`M ≥ 1`). -/
theorem gaussianPlacePriceInput_uniform (M : ℕ) (hM : 1 ≤ M) :
    UniformFamilyHeightBound (gaussianPlacePriceInput (M := M)) (Real.log (2 * (M : ℝ) ^ 2)) := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  refine ⟨?_, fun x => ?_⟩
  · exact Real.log_nonneg (by nlinarith [sq_nonneg (M : ℝ)])
  · have hNpos : (0 : ℝ) < ((gaussianNormSq x.1.1 x.1.2 : ℕ) : ℝ) := by
      have hpos : 0 < gaussianNormSq x.1.1 x.1.2 := Nat.pos_of_ne_zero x.2.1
      exact_mod_cast hpos
    have hle : ((gaussianNormSq x.1.1 x.1.2 : ℕ) : ℝ) ≤ 2 * (M : ℝ) ^ 2 := by
      rw [gaussianNormSq_cast]
      have h1 : (x.1.1 : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
        have habs : |(x.1.1 : ℝ)| ≤ (M : ℝ) := by exact_mod_cast x.2.2.1
        nlinarith [abs_le.mp habs]
      have h2 : (x.1.2 : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
        have habs : |(x.1.2 : ℝ)| ≤ (M : ℝ) := by exact_mod_cast x.2.2.2
        nlinarith [abs_le.mp habs]
      linarith
    exact Real.log_le_log hNpos hle

/-- **Uniform codimension-1 threshold over `ℚ(i)` (rank `1`)**: for every `M ≥ 1`, every
`b ≥ 0`, `β ∈ [0, 1)` with `b β + H₀ > 0` (`H₀ = log (2 M²)`), there is a single
`t₀ = (1 - β) / (b β + H₀) > 0` valid for every Gaussian integer in the family and every
rational prime `p ∣ N(α)`. -/
theorem gaussianPlace_uniform_codim1_klt_threshold (M : ℕ) (hM : 1 ≤ M)
    {b β : ℝ} (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hdenom : 0 < b * β + Real.log (2 * (M : ℝ) ^ 2))
    (multB : GaussianIntFam M → ℕ → ℝ)
    (hB_le : ∀ x p, p ∈ (gaussianPlacePriceInput (M := M)).places x → multB x p ≤ β) :
    ∃ t₀ : ℝ,
      t₀ = (1 - β) / (b * β + Real.log (2 * (M : ℝ) ^ 2)) ∧
      0 < t₀ ∧
      (∀ x : GaussianIntFam M, ∀ p ∈ (gaussianPlacePriceInput (M := M)).places x,
        ∀ t : ℝ, 0 ≤ t → t < t₀ →
          multB x p + t * ((∑ j : Fin 1, (gaussianPlacePriceInput (M := M)).exp x p j) +
            b * multB x p) < 1) ∧
      (∀ x : GaussianIntFam M,
        ((((gaussianPlacePriceInput (M := M)).places x).filter fun p =>
          (1 : ℝ) ≤ ∑ j : Fin 1, (gaussianPlacePriceInput (M := M)).exp x p j).card : ℝ) ≤
          Real.log (2 * (M : ℝ) ^ 2)) := by
  have hdenom' : 0 < b * β + ((1 : ℕ) : ℝ) * Real.log (2 * (M : ℝ) ^ 2) := by
    simpa using hdenom
  obtain ⟨t₀, ht₀_eq, ht₀_pos, hcodim1, hcard⟩ :=
    uniform_family_codim1_klt_threshold (q := 1) (by decide)
      (gaussianPlacePriceInput (M := M)) (gaussianPlacePriceInput_uniform M hM)
      hb hβ0 hβ1 hdenom' multB hB_le
  exact ⟨t₀, by simpa using ht₀_eq, ht₀_pos, hcodim1, by simpa using hcard⟩

/-! ## §2. Rank-`2` Gaussian Pair Instance -/

/-- Pairs of bounded nonzero Gaussian integers (`rank 2` family over `ℤ[i]`). -/
abbrev GaussianPairFam (M : ℕ) :=
  { z : Fin 2 → ℤ × ℤ //
      (∀ j : Fin 2, gaussianNormSq (z j).1 (z j).2 ≠ 0) ∧
      (∀ j : Fin 2, |(z j).1| ≤ (M : ℤ) ∧ |(z j).2| ≤ (M : ℤ)) }

/-- Place support of a pair of Gaussian integers: all rational primes dividing either norm. -/
def gaussianPairPlaces (N₁ N₂ : ℕ) : Finset ℕ := N₁.primeFactors ∪ N₂.primeFactors

/-- Place exponent vector `(v_p(N₁) log p, v_p(N₂) log p)` of a pair of Gaussian integers. -/
def gaussianPairPlaceExp (N₁ N₂ p : ℕ) : Fin 2 → ℝ :=
  ![((N₁.factorization p : ℝ) * Real.log p), ((N₂.factorization p : ℝ) * Real.log p)]

/-- **Rank-`2` Gaussian place comparison**: `∑_p diagLoss 1 (exp p) λ ≤ λ · (log N₁ + log N₂)/2`
for all `λ > 0` (Jensen bound `diagLoss_le_mean_mul_lam` plus two product formulas). -/
theorem gaussianPair_comparison_le {N₁ N₂ : ℕ} (h₁ : N₁ ≠ 0) (h₂ : N₂ ≠ 0) {lam : ℝ}
    (hlam : 0 < lam) :
    ∑ p ∈ gaussianPairPlaces N₁ N₂, diagLoss 1 (gaussianPairPlaceExp N₁ N₂ p) lam ≤
      lam * ((Real.log (N₁ : ℝ) + Real.log (N₂ : ℝ)) / 2) := by
  have hpoint : ∀ p : ℕ, ∑ j : Fin 2, gaussianPairPlaceExp N₁ N₂ p j =
      (N₁.factorization p : ℝ) * Real.log p + (N₂.factorization p : ℝ) * Real.log p := by
    intro p
    simp [gaussianPairPlaceExp, Fin.sum_univ_two]
  have hsum1 : ∑ p ∈ gaussianPairPlaces N₁ N₂, (N₁.factorization p : ℝ) * Real.log p =
      Real.log (N₁ : ℝ) :=
    sum_factorization_log_eq_of_subset (Nat.pos_of_ne_zero h₁)
      (Finset.subset_union_left : N₁.primeFactors ⊆ gaussianPairPlaces N₁ N₂)
  have hsum2 : ∑ p ∈ gaussianPairPlaces N₁ N₂, (N₂.factorization p : ℝ) * Real.log p =
      Real.log (N₂ : ℝ) :=
    sum_factorization_log_eq_of_subset (Nat.pos_of_ne_zero h₂)
      (Finset.subset_union_right : N₂.primeFactors ⊆ gaussianPairPlaces N₁ N₂)
  calc
    ∑ p ∈ gaussianPairPlaces N₁ N₂, diagLoss 1 (gaussianPairPlaceExp N₁ N₂ p) lam
        ≤ ∑ p ∈ gaussianPairPlaces N₁ N₂,
            lam * (((N₁.factorization p : ℝ) * Real.log p +
              (N₂.factorization p : ℝ) * Real.log p) / 2) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have h := diagLoss_le_mean_mul_lam (m := 2) (w := 1) (by decide : 0 < 2) zero_lt_one
            (gaussianPairPlaceExp N₁ N₂ p) lam
          rw [hpoint p] at h
          simpa using h
    _ = (lam / 2) * (∑ p ∈ gaussianPairPlaces N₁ N₂,
          ((N₁.factorization p : ℝ) * Real.log p +
            (N₂.factorization p : ℝ) * Real.log p)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          ring
    _ = (lam / 2) * (Real.log (N₁ : ℝ) + Real.log (N₂ : ℝ)) := by
          rw [Finset.sum_add_distrib, hsum1, hsum2]
    _ ≤ lam * ((Real.log (N₁ : ℝ) + Real.log (N₂ : ℝ)) / 2) :=
          le_of_eq (by ring)

/-- Explicit rank-`2` `PriceInput (GaussianPairFam M) ℕ 2`: place support is the union of the
prime divisors of the two norms (unbounded in `M`), height is the mean
`(log N₁ + log N₂) / 2`, width `1`. -/
def gaussianTwoRankPriceInput {M : ℕ} : PriceInput (GaussianPairFam M) ℕ 2 where
  places := fun x =>
    gaussianPairPlaces (gaussianNormSq (x.1 0).1 (x.1 0).2) (gaussianNormSq (x.1 1).1 (x.1 1).2)
  exp := fun x p j =>
    gaussianPairPlaceExp (gaussianNormSq (x.1 0).1 (x.1 0).2)
      (gaussianNormSq (x.1 1).1 (x.1 1).2) p j
  exp_nonneg := fun x p _ j => by
    have hnonneg : ∀ N : ℕ, 0 ≤ (N.factorization p : ℝ) * Real.log p := fun N => by
      by_cases hp : p = 0
      · simp [hp]
      · exact mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp))
    fin_cases j
    · simpa [gaussianPairPlaceExp] using hnonneg (gaussianNormSq (x.1 0).1 (x.1 0).2)
    · simpa [gaussianPairPlaceExp] using hnonneg (gaussianNormSq (x.1 1).1 (x.1 1).2)
  height := fun x => (Real.log ((gaussianNormSq (x.1 0).1 (x.1 0).2 : ℕ) : ℝ) +
    Real.log ((gaussianNormSq (x.1 1).1 (x.1 1).2 : ℕ) : ℝ)) / 2
  height_nonneg := fun x => by
    have h1 : 0 ≤ Real.log ((gaussianNormSq (x.1 0).1 (x.1 0).2 : ℕ) : ℝ) :=
      Real.log_nonneg (by
        have h1' : 1 ≤ gaussianNormSq (x.1 0).1 (x.1 0).2 :=
          Nat.one_le_iff_ne_zero.mpr (x.2.1 0)
        exact_mod_cast h1')
    have h2 : 0 ≤ Real.log ((gaussianNormSq (x.1 1).1 (x.1 1).2 : ℕ) : ℝ) :=
      Real.log_nonneg (by
        have h2' : 1 ≤ gaussianNormSq (x.1 1).1 (x.1 1).2 :=
          Nat.one_le_iff_ne_zero.mpr (x.2.1 1)
        exact_mod_cast h2')
    linarith
  width := 1
  width_pos := zero_lt_one
  comparison := fun x lam hlam => gaussianPair_comparison_le (x.2.1 0) (x.2.1 1) hlam

/-- **Uniform height bound and uniform codimension-1 threshold over the rank-`2` Gaussian
family**: `H₀ = log (2 M²)` and `t₀ = (1 - β) / (b β + 2 H₀) > 0`. -/
theorem gaussianTwoRank_uniform_threshold (M : ℕ) (hM : 1 ≤ M)
    {b β : ℝ} (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hdenom : 0 < b * β + (2 : ℝ) * Real.log (2 * (M : ℝ) ^ 2))
    (multB : GaussianPairFam M → ℕ → ℝ)
    (hB_le : ∀ x p, p ∈ (gaussianTwoRankPriceInput (M := M)).places x → multB x p ≤ β) :
    UniformFamilyHeightBound (gaussianTwoRankPriceInput (M := M)) (Real.log (2 * (M : ℝ) ^ 2)) ∧
      ∃ t₀ : ℝ,
        t₀ = (1 - β) / (b * β + (2 : ℝ) * Real.log (2 * (M : ℝ) ^ 2)) ∧
        0 < t₀ ∧
        (∀ x : GaussianPairFam M, ∀ p ∈ (gaussianTwoRankPriceInput (M := M)).places x,
          ∀ t : ℝ, 0 ≤ t → t < t₀ →
            multB x p + t * ((∑ j : Fin 2, (gaussianTwoRankPriceInput (M := M)).exp x p j) +
              b * multB x p) < 1) ∧
        (∀ x : GaussianPairFam M,
          ((((gaussianTwoRankPriceInput (M := M)).places x).filter fun p =>
            (1 : ℝ) ≤ ∑ j : Fin 2, (gaussianTwoRankPriceInput (M := M)).exp x p j).card : ℝ) ≤
            (2 : ℝ) * Real.log (2 * (M : ℝ) ^ 2)) := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hH₀_nn : 0 ≤ Real.log (2 * (M : ℝ) ^ 2) :=
    Real.log_nonneg (by nlinarith [sq_nonneg (M : ℝ)])
  have hN_le : ∀ (a c : ℤ), |a| ≤ (M : ℤ) → |c| ≤ (M : ℤ) → 0 < gaussianNormSq a c →
      Real.log ((gaussianNormSq a c : ℕ) : ℝ) ≤ Real.log (2 * (M : ℝ) ^ 2) := by
    intro a c ha hc hpos
    have hNpos : (0 : ℝ) < ((gaussianNormSq a c : ℕ) : ℝ) := by exact_mod_cast hpos
    have hle : ((gaussianNormSq a c : ℕ) : ℝ) ≤ 2 * (M : ℝ) ^ 2 := by
      rw [gaussianNormSq_cast]
      have h1 : (a : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
        have habs : |(a : ℝ)| ≤ (M : ℝ) := by exact_mod_cast ha
        nlinarith [abs_le.mp habs]
      have h2 : (c : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
        have habs : |(c : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hc
        nlinarith [abs_le.mp habs]
      linarith
    exact Real.log_le_log hNpos hle
  have hU : UniformFamilyHeightBound (gaussianTwoRankPriceInput (M := M))
      (Real.log (2 * (M : ℝ) ^ 2)) := by
    refine ⟨hH₀_nn, fun x => ?_⟩
    have h1 := hN_le (x.1 0).1 (x.1 0).2 (x.2.2 0).1 (x.2.2 0).2 (Nat.pos_of_ne_zero (x.2.1 0))
    have h2 := hN_le (x.1 1).1 (x.1 1).2 (x.2.2 1).1 (x.2.2 1).2 (Nat.pos_of_ne_zero (x.2.1 1))
    change (Real.log ((gaussianNormSq (x.1 0).1 (x.1 0).2 : ℕ) : ℝ) +
        Real.log ((gaussianNormSq (x.1 1).1 (x.1 1).2 : ℕ) : ℝ)) / 2 ≤
      Real.log (2 * (M : ℝ) ^ 2)
    linarith
  have hdenom' : 0 < b * β + ((2 : ℕ) : ℝ) * Real.log (2 * (M : ℝ) ^ 2) := by
    simpa using hdenom
  obtain ⟨t₀, ht₀_eq, ht₀_pos, hcodim1, hcard⟩ :=
    uniform_family_codim1_klt_threshold (q := 2) (by decide : 0 < 2)
      (gaussianTwoRankPriceInput (M := M)) hU hb hβ0 hβ1 hdenom' multB hB_le
  exact ⟨hU, t₀, by simpa using ht₀_eq, ht₀_pos, hcodim1, by simpa using hcard⟩

/-! ## §3. Explicit Non-Diagonal `2 × 2` and `3 × 3` Integer Tensors -/

/-- Every nonsingular integer `q × q` matrix (`q > 0`) has Frobenius norm `≥ 1`, hence
nonnegative log-Frobenius height. -/
theorem one_le_frobeniusNorm_of_det_ne_zero {q : ℕ} (hq : 0 < q) (T : Matrix (Fin q) (Fin q) ℤ)
    (hdet : T.det ≠ 0) :
    (1 : ℝ) ≤ frobeniusNorm (T.map (Int.castRingHom ℝ)) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let TR : Matrix (Fin q) (Fin q) ℝ := T.map (Int.castRingHom ℝ)
  have hne : T ≠ 0 := by
    intro h
    rw [h] at hdet
    simp at hdet
  have hex : ∃ i j, T i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (by ext i j; exact h i j)
  obtain ⟨i, j, hij⟩ := hex
  have h1 : (1 : ℝ) ≤ (TR i j) ^ 2 := by
    have habs : (1 : ℝ) ≤ |TR i j| := by
      have hcast : TR i j = ((T i j : ℤ) : ℝ) := rfl
      rw [hcast, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hij
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) habs 2
    simpa [sq_abs] using hpow
  have hsq : (1 : ℝ) ≤ frobeniusNormSq TR := by
    calc
      (1 : ℝ) ≤ (TR i j) ^ 2 := h1
      _ ≤ ∑ j' : Fin q, (TR i j') ^ 2 :=
            Finset.single_le_sum (fun j' _ => sq_nonneg (TR i j')) (Finset.mem_univ j)
      _ ≤ ∑ i' : Fin q, ∑ j' : Fin q, (TR i' j') ^ 2 :=
            Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg (TR i' j'))
              (Finset.mem_univ i)
      _ = frobeniusNormSq TR := rfl
  unfold frobeniusNorm
  exact (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (frobeniusNormSq_nonneg TR)).mpr
    (by simpa using hsq)

/-- `PriceInput Unit ℕ q` built from a nonsingular `q × q` integer matrix `T` and Smith-type
divisor data `d : Fin q → ℕ` with `∏ j, d j ∣ |det T|`: place support `(∏ j, d j).primeFactors`,
place exponent `v_p(d j) log p`, height `log ‖T‖_F`, site width `1`. -/
def matrixPriceInputOfSmith {q : ℕ} (hq : 0 < q) (T : Matrix (Fin q) (Fin q) ℤ)
    (hdet : T.det ≠ 0) (d : Fin q → ℕ) (hd_pos : ∀ j, 0 < d j)
    (hdvd : (∏ j : Fin q, d j) ∣ T.det.natAbs) :
    PriceInput Unit ℕ q where
  places := fun _ => (∏ j : Fin q, d j).primeFactors
  exp := fun _ p j => ((d j).factorization p : ℝ) * Real.log p
  exp_nonneg := fun _ p _ j => by
    by_cases hp : p = 0
    · simp [hp]
    · exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp))
  height := fun _ => Real.log (frobeniusNorm (T.map (Int.castRingHom ℝ)))
  height_nonneg := fun _ => Real.log_nonneg (one_le_frobeniusNorm_of_det_ne_zero hq T hdet)
  width := 1
  width_pos := zero_lt_one
  comparison := fun _ lam hlam => by
    have hdet' : (T.submatrix id id).det ≠ 0 := by rwa [Matrix.submatrix_id_id]
    have hdvd' : (∏ j : Fin q, d j) ∣ (T.submatrix id id).det.natAbs := by
      rwa [Matrix.submatrix_id_id]
    have hcmp := int_matrix_simultaneous_comparison (q := q) (n := q) hq T id
      Function.injective_id hdet' d hd_pos hdvd' (∏ j : Fin q, d j).primeFactors hlam
    exact hcmp.1.trans hcmp.2

/-- The non-diagonal `2 × 2` integer tensor `[[2, 1], [1, 2]]` with `det = 3`. -/
def nondiagMatrix2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 2]

/-- `PriceInput Unit ℕ 2` for `nondiagMatrix2` with `d = (1, 3)` (place support `{3}`). -/
def nondiagMatrix2PriceInput : PriceInput Unit ℕ 2 :=
  matrixPriceInputOfSmith (q := 2) (by decide : 0 < 2) nondiagMatrix2
    (by
      rw [Matrix.det_fin_two]
      simp [nondiagMatrix2] <;> norm_num)
    ![1, 3]
    (fun j => by fin_cases j <;> simp <;> norm_num)
    (by
      have hdet3 : nondiagMatrix2.det = 3 := by
        rw [Matrix.det_fin_two]
        simp [nondiagMatrix2] <;> norm_num
      have hprod3 : (∏ j : Fin 2, (![1, 3] : Fin 2 → ℕ) j) = 3 := by
        simp [Fin.prod_univ_two] <;> norm_num
      rw [hprod3, hdet3]
      exact ⟨1, by decide⟩)

/-- **Non-diagonal `2 × 2` threshold**: `UniformFamilyHeightBound` at `H₀ = log ‖T‖_F` and the
uniform codimension-1 threshold `t₀ = (1 - β) / (b β + 2 H₀)` over the place support `{3}`. -/
theorem nondiagMatrix2_threshold {b β : ℝ} (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hdenom : 0 < b * β +
      (2 : ℝ) * Real.log (frobeniusNorm (nondiagMatrix2.map (Int.castRingHom ℝ))))
    (multB : Unit → ℕ → ℝ)
    (hB_le : ∀ x p, p ∈ nondiagMatrix2PriceInput.places x → multB x p ≤ β) :
    let H₀ : ℝ := Real.log (frobeniusNorm (nondiagMatrix2.map (Int.castRingHom ℝ)))
    UniformFamilyHeightBound nondiagMatrix2PriceInput H₀ ∧
      ∃ t₀ : ℝ,
        t₀ = (1 - β) / (b * β + (2 : ℝ) * H₀) ∧
        0 < t₀ ∧
        (∀ x : Unit, ∀ p ∈ nondiagMatrix2PriceInput.places x, ∀ t : ℝ, 0 ≤ t → t < t₀ →
          multB x p + t * ((∑ j : Fin 2, nondiagMatrix2PriceInput.exp x p j) +
            b * multB x p) < 1) ∧
        (∀ x : Unit,
          (((nondiagMatrix2PriceInput.places x).filter fun p =>
            (1 : ℝ) ≤ ∑ j : Fin 2, nondiagMatrix2PriceInput.exp x p j).card : ℝ) ≤
            (2 : ℝ) * H₀) := by
  intro H₀
  have hdet : nondiagMatrix2.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [nondiagMatrix2] <;> norm_num
  have hU : UniformFamilyHeightBound nondiagMatrix2PriceInput H₀ :=
    ⟨Real.log_nonneg (one_le_frobeniusNorm_of_det_ne_zero (by decide : 0 < 2) nondiagMatrix2 hdet),
      fun _ => le_rfl⟩
  have hdenom' : 0 < b * β + ((2 : ℕ) : ℝ) * H₀ := hdenom
  obtain ⟨t₀, ht₀_eq, ht₀_pos, hcodim1, hcard⟩ :=
    uniform_family_codim1_klt_threshold (q := 2) (by decide : 0 < 2) nondiagMatrix2PriceInput hU
      hb hβ0 hβ1 hdenom' multB hB_le
  exact ⟨hU, t₀, by simpa using ht₀_eq, ht₀_pos, hcodim1, by simpa using hcard⟩

/-- The non-diagonal `3 × 3` integer tensor `[[2, 3, 0], [0, 3, 5], [0, 0, 5]]` with `det = 30`
(a unimodular row-operation twist of `diag (2, 3, 5)`). -/
def nondiagMatrix3 : Matrix (Fin 3) (Fin 3) ℤ := !![2, 3, 0; 0, 3, 5; 0, 0, 5]

/-- `PriceInput Unit ℕ 3` for `nondiagMatrix3` with `d = (2, 3, 5)` (place support `{2, 3, 5}`). -/
def nondiagMatrix3PriceInput : PriceInput Unit ℕ 3 :=
  matrixPriceInputOfSmith (q := 3) (by decide : 0 < 3) nondiagMatrix3
    (by
      rw [Matrix.det_fin_three]
      simp [nondiagMatrix3] <;> norm_num)
    ![2, 3, 5]
    (fun j => by fin_cases j <;> simp <;> norm_num)
    (by
      have hdet30 : nondiagMatrix3.det = 30 := by
        rw [Matrix.det_fin_three]
        simp [nondiagMatrix3] <;> norm_num
      have hprod30 : (∏ j : Fin 3, (![2, 3, 5] : Fin 3 → ℕ) j) = 30 := by
        simp [Fin.prod_univ_three] <;> norm_num
      rw [hprod30, hdet30]
      exact ⟨1, by decide⟩)

/-- **Non-diagonal `3 × 3` threshold**: `UniformFamilyHeightBound` at `H₀ = log ‖T‖_F` and the
uniform codimension-1 threshold `t₀ = (1 - β) / (b β + 3 H₀)` over the place support `{2, 3, 5}`. -/
theorem nondiagMatrix3_threshold {b β : ℝ} (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hdenom : 0 < b * β +
      (3 : ℝ) * Real.log (frobeniusNorm (nondiagMatrix3.map (Int.castRingHom ℝ))))
    (multB : Unit → ℕ → ℝ)
    (hB_le : ∀ x p, p ∈ nondiagMatrix3PriceInput.places x → multB x p ≤ β) :
    let H₀ : ℝ := Real.log (frobeniusNorm (nondiagMatrix3.map (Int.castRingHom ℝ)))
    UniformFamilyHeightBound nondiagMatrix3PriceInput H₀ ∧
      ∃ t₀ : ℝ,
        t₀ = (1 - β) / (b * β + (3 : ℝ) * H₀) ∧
        0 < t₀ ∧
        (∀ x : Unit, ∀ p ∈ nondiagMatrix3PriceInput.places x, ∀ t : ℝ, 0 ≤ t → t < t₀ →
          multB x p + t * ((∑ j : Fin 3, nondiagMatrix3PriceInput.exp x p j) +
            b * multB x p) < 1) ∧
        (∀ x : Unit,
          (((nondiagMatrix3PriceInput.places x).filter fun p =>
            (1 : ℝ) ≤ ∑ j : Fin 3, nondiagMatrix3PriceInput.exp x p j).card : ℝ) ≤
            (3 : ℝ) * H₀) := by
  intro H₀
  have hdet : nondiagMatrix3.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simp [nondiagMatrix3] <;> norm_num
  have hU : UniformFamilyHeightBound nondiagMatrix3PriceInput H₀ :=
    ⟨Real.log_nonneg (one_le_frobeniusNorm_of_det_ne_zero (by decide : 0 < 3) nondiagMatrix3 hdet),
      fun _ => le_rfl⟩
  have hdenom' : 0 < b * β + ((3 : ℕ) : ℝ) * H₀ := hdenom
  obtain ⟨t₀, ht₀_eq, ht₀_pos, hcodim1, hcard⟩ :=
    uniform_family_codim1_klt_threshold (q := 3) (by decide : 0 < 3) nondiagMatrix3PriceInput hU
      hb hβ0 hβ1 hdenom' multB hB_le
  exact ⟨hU, t₀, by simpa using ht₀_eq, ht₀_pos, hcodim1, by simpa using hcard⟩

end BirkarProblem6.TensorGeometry

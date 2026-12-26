import Mathlib
import BirkarProblem6.StringTheory.ScalarDiscConverse
import BirkarProblem6.StringTheory.WeierstrassDemarkingGen

/-!
# Scalar-Discriminant Converse on the Remaining Smooth del Pezzo Surfaces

Extends `ScalarDiscConverse.lean` (PR #76), which proved the characteristic-`0`
finite-vs-infinite boundary for fixed nonzero scalar discriminant `Δ₀` on `𝔸^m`, `ℙ^m`,
`ℙ¹` and `ℙ²`, to the other **9** smooth del Pezzo base families:
`ℙ¹ × ℙ¹` (`K_B² = 8`) and `Bl_r ℙ²` for `r = 1, …, 8` (`K_B² = 9 − r`), so all 10
smooth del Pezzo families are now covered (with `ℙ²` itself in `ScalarDiscConverse.lean`).
All statements use the exact scalar-discriminant fibre sets `weierstrassDiscriminant f g = Δ₀`
and the sixth-power boundary `Δ₀ ≠ C lam * h ^ 6` from `ScalarDiscConverse.lean`, with
**no** black-box Lang–Néron input and no additional axioms.

## Models used (explicit honesty note — polynomial / linear-system models, not schemes)

We work at the **graded-ring / linear-system (polynomial-algebra) level**, exactly as
`WeierstrassQuasiFinite.lean` models `H⁰(ℙ², 𝒪(d))` by `homogeneousSubmodule` and
`ScalarDiscConverse.lean` models `H⁰(ℙ^m, 𝒪(d))` by homogeneous polynomials:

1. **`ℙ¹ × ℙ¹` model (`IsBihomogeneous`, variables `Fin 2 ⊕ Fin 2`).**
   Coordinates are `(x₀, x₁, y₀, y₁)` indexed by `Fin 2 ⊕ Fin 2`: `Sum.inl i` (`i : Fin 2`)
   is the `i`-th homogeneous coordinate of the first `ℙ¹` and `Sum.inr j` is the `j`-th
   homogeneous coordinate of the second `ℙ¹`. A polynomial `F` is bihomogeneous of
   bidegree `(d₁, d₂)` (`IsBihomogeneous d₁ d₂ F`) if it is weighted homogeneous of
   weight `d₁` for `p1xP1WeightFst` (`1` on `Sum.inl`, `0` on `Sum.inr`) and weight `d₂`
   for `p1xP1WeightSnd` (`0` on `Sum.inl`, `1` on `Sum.inr`).
   `H⁰(ℙ¹ × ℙ¹, 𝒪(d₁, d₂))` is modelled by `{F | IsBihomogeneous d₁ d₂ F}`; the
   identification with sheaf cohomology `CategoryTheory.Sheaf.H` is **not** reproved.
   For line bundle `L = 𝒪(a, b)` and twist parameter `n`, the Weierstrass sections are:
   `f` of bidegree `(4*n*a, 4*n*b)`, `g` of bidegree `(6*n*a, 6*n*b)`, `Δ₀` of bidegree
   `(12*n*a, 12*n*b)`, and sixth roots `h` of bidegree `(2*n*a, 2*n*b)`.
   For `L = −K_{ℙ¹×ℙ¹} = 𝒪(2, 2)` (`a = b = 2`, `K_B² = 8`), `n = 1` gives the literal
   CY3 Weierstrass bidegrees `f : (8, 8)`, `g : (12, 12)`, `Δ₀ : (24, 24)`, `h : (4, 4)`.

   The bihomogeneous divisor / sixth-root argument is proved directly by weighted
   homogeneity (`isWeightedHomogeneous_of_dvd`, adapting the min–max weighted-component
   UFD argument to `Finsupp.weight w` and `weightedHomogeneousComponent`, then applying
   it for both weights `p1xP1WeightFst` and `p1xP1WeightSnd`): if `Δ₀ ≠ 0` is
   bihomogeneous of bidegree `(6*d₁, 6*d₂)` and `Δ₀ = C lam * h ^ 6` (`lam ≠ 0`), then `h`
   itself is bihomogeneous of bidegree `(d₁, d₂)`. Finiteness then reduces via
   `IsBihomogeneous.totalDegree_le` (`totalDegree ≤ d₁ + d₂`) to
   `scalarDisc_bounded_fiber_finite` on `𝔸⁴`.

2. **`Bl_r ℙ²` model (`BlSection` and `blSectionSubmodule`: linear-system model).**
   For `r : ℕ` (del Pezzo when `1 ≤ r ≤ 8`) and blown-up centres represented by
   `pts : Fin r → Fin 3 → k` (`pts i` a homogeneous coordinate representative
   of the `i`-th centre `p_i ∈ ℙ²`), `H⁰(Bl_r ℙ², L ^ l)` for
   `L = −K_B = π^*𝒪(3) − ∑ E_i` is modelled by the plane linear system `BlSection pts l F`:
   * `F` is homogeneous of degree `3 * l` (a plane form in `H⁰(ℙ², 𝒪(3l))`), and
   * `F` vanishes to order `≥ l` at every centre (`VanishesAtPoint (pts i) l F`,
     defined by vanishing of all coefficients of total degree `< l` in
     `shiftAtPoint (pts i) F`, where `shiftAtPoint p` translates coordinates by `p`,
     `X s ↦ X s + C (p s)`).
   The anticanonical self-intersection of this class is `L² = (3H − ∑ E_i)² = 9 − r`
   (`DelPezzoFamily.anticanonicalDeg = 9 − r` for `.Bl1` … `.Bl8`).

   The **injective pullback** `H⁰(B, L ^ l) ↪ H⁰(ℙ², 𝒪(3l))` is formalized in this
   model by `blSectionSubmodule pts l` (a genuine `Submodule k (MvPolynomial (Fin 3) k)`)
   and the inclusion linear map `blPullbackLinearMap` to
   `homogeneousSubmodule (Fin 3) k (3 * l)`, proved injective in
   `blPullbackLinearMap_injective` (it is the identity on representing plane forms).
   Underlying geometric injectivity (surjectivity with connected fibres / codim `≥ 2`
   centre, and equality of section sheaves off exceptional divisors) is the geometric
   justification for this linear-system model, not a scheme morphism proved here.

   For parameter `j : ℕ` (power of `L = −K_B`), sections are `BlSection pts (4*j) f`,
   `BlSection pts (6*j) g`, `BlSection pts (12*j) Δ₀`, and sixth roots are modelled by
   `BlSection pts (2*j) h`; `j = 1` is the literal CY3 anticanonical case
   (`f` degree `12` mult `≥ 4`, `g` degree `18` mult `≥ 6`, `Δ₀` degree `36` mult `≥ 12`,
   `h` degree `6` mult `≥ 2`). The key multiplicity root fact
   (`vanishesAtPoint_of_pow_six`) says that if `Δ₀ = C lam * h ^ 6` (`lam ≠ 0`) vanishes
   to order `≥ 6*m` at `p`, then `h` vanishes to order `≥ m` at `p`. Its proof uses
   initial forms in `MvPowerSeries` (`MvPowerSeries.order_le`,
   `homogeneousComponent_of_order`, `homogeneousComponent_mul_of_le_order`, and
   `NoZeroDivisors` of `MvPowerSeries`) after coordinate translation by `shiftAtPoint`.
   Consequently every sixth root `C lam * h ^ 6 = Δ₀` of a discriminant section
   `Δ₀ ∈ H⁰(B, L^{12j})` automatically lies in `H⁰(B, L^{2j})`
   (`BlSection_of_eq_C_mul_pow_six`), which is what makes the exact `↔` boundary on the
   `Bl_r` linear system hold with no extra hypotheses.

## What remains outside this module (prose only, not claimed as theorems)

* Scheme-level realizations: `ℙ¹ × ℙ¹` and `Bl_r ℙ²` as schemes, the line bundles
  `𝒪(a,b)` and `L = −K_B` as sheaves, and sheaf-cohomology identifications
  `CategoryTheory.Sheaf.H` with our polynomial / linear-system models.
* The general complex function-field Lang–Néron theorem over `ℂ(B)` for arbitrary
  function fields (`ScalarDiscConverse` avoids it on `ℙ^m`; here the pullback to
  plane forms avoids it for `Bl_r` and weighted UFD homogeneity avoids it for
  `ℙ¹ × ℙ¹`). Geometric finite Torelli modulo base automorphisms and coarse moduli
  quasi-finiteness are likewise not claimed here.
-/

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

/-! ## 1. Weighted divisor homogeneity and bihomogeneous polynomials on `ℙ¹ × ℙ¹` -/

section WeightedDivisor

variable {R : Type*} [CommRing R]

private lemma whc_eq_zero_of_forall_mem_support {σ : Type*} {w : σ → ℕ}
    {a : MvPolynomial σ R} {n : ℕ} (h : ∀ d ∈ a.support, Finsupp.weight w d ≠ n) :
    MvPolynomial.weightedHomogeneousComponent w n a = 0 :=
  MvPolynomial.weightedHomogeneousComponent_eq_zero' n a h

private lemma whc_ne_zero_of_mem_support {σ : Type*} {w : σ → ℕ}
    {a : MvPolynomial σ R} {d : σ →₀ ℕ} (hd : d ∈ a.support) :
    MvPolynomial.weightedHomogeneousComponent w (Finsupp.weight w d) a ≠ 0 := by
  intro hz
  have h := congrArg (fun p : MvPolynomial σ R => p.coeff d) hz
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, ite_eq_left rfl] at h
  have h0 : a.coeff d = 0 := by simpa using h
  exact (MvPolynomial.mem_support_iff.mp hd) h0

private lemma sum_whc_range_eq {σ : Type*} (w : σ → ℕ) (a : MvPolynomial σ R)
    {B : ℕ} (hB : ∀ d ∈ a.support, Finsupp.weight w d < B) :
    (∑ i ∈ Finset.range B, MvPolynomial.weightedHomogeneousComponent w i a) = a := by
  classical
  ext d
  rw [MvPolynomial.coeff_sum]
  by_cases hd : Finsupp.weight w d < B
  · rw [Finset.sum_eq_single (Finsupp.weight w d)]
    · rw [MvPolynomial.coeff_weightedHomogeneousComponent, ite_eq_left rfl]
    · intro b _ hb
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, ite_eq_right (Ne.symm hb)]
    · intro h
      exact absurd (Finset.mem_range.mpr hd) h
  · have hge : B ≤ Finsupp.weight w d := Nat.le_of_not_gt hd
    have h0 : a.coeff d = 0 := by
      by_contra hne
      exact hd (hB d (MvPolynomial.mem_support_iff.mpr hne))
    rw [h0]
    apply Finset.sum_eq_zero
    intro b hb
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    rw [Finset.mem_range] at hb
    apply ite_eq_right
    intro heq
    omega

private lemma whc_mul {σ : Type*} (w : σ → ℕ) {a b : MvPolynomial σ R} (i j k : ℕ) :
    MvPolynomial.weightedHomogeneousComponent w k
        (MvPolynomial.weightedHomogeneousComponent w i a *
          MvPolynomial.weightedHomogeneousComponent w j b) =
      if k = i + j then
        MvPolynomial.weightedHomogeneousComponent w i a *
          MvPolynomial.weightedHomogeneousComponent w j b
      else 0 := by
  classical
  have hmem : (MvPolynomial.weightedHomogeneousComponent w i a *
      MvPolynomial.weightedHomogeneousComponent w j b) ∈
      MvPolynomial.weightedHomogeneousSubmodule R w (i + j) := by
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
    exact (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous i a).mul
      (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous j b)
  exact MvPolynomial.weightedHomogeneousComponent_of_mem hmem

/-- **Weighted divisor homogeneity** over any domain coefficient ring `R`: every nonzero
factor of a weighted homogeneous polynomial with respect to weights `w : σ → ℕ` is
weighted homogeneous. Adapts the min–max homogeneous-component UFD argument of
`isHomogeneous_of_dvd` to `Finsupp.weight w` and `weightedHomogeneousComponent`. -/
theorem isWeightedHomogeneous_of_dvd [IsDomain R] {σ : Type*} (w : σ → ℕ)
    {a b : MvPolynomial σ R} {n : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hprod : MvPolynomial.IsWeightedHomogeneous w (a * b) n) :
    ∃ m : ℕ, MvPolynomial.IsWeightedHomogeneous w a m := by
  classical
  have hSa_ne : (a.support.image (fun d => Finsupp.weight w d)).Nonempty := by
    obtain ⟨d, hd⟩ := MvPolynomial.exists_coeff_ne_zero ha
    exact ⟨Finsupp.weight w d,
      Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr hd)⟩
  have hSb_ne : (b.support.image (fun d => Finsupp.weight w d)).Nonempty := by
    obtain ⟨d, hd⟩ := MvPolynomial.exists_coeff_ne_zero hb
    exact ⟨Finsupp.weight w d,
      Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr hd)⟩
  set Sa := a.support.image (fun d => Finsupp.weight w d)
  set Sb := b.support.image (fun d => Finsupp.weight w d)
  set M := Sa.max' hSa_ne
  set m := Sa.min' hSa_ne
  set M' := Sb.max' hSb_ne
  set m' := Sb.min' hSb_ne
  have hmM : m ≤ M := Finset.min'_le _ _ (Finset.max'_mem _ hSa_ne)
  have hmM' : m' ≤ M' := Finset.min'_le _ _ (Finset.max'_mem _ hSb_ne)
  have hM_mem : M ∈ Sa := Finset.max'_mem _ hSa_ne
  have hm_mem : m ∈ Sa := Finset.min'_mem _ hSa_ne
  have hM'_mem : M' ∈ Sb := Finset.max'_mem _ hSb_ne
  have hm'_mem : m' ∈ Sb := Finset.min'_mem _ hSb_ne
  have hMa_ne : MvPolynomial.weightedHomogeneousComponent w M a ≠ 0 := by
    obtain ⟨d, hd, hdeg⟩ := Finset.mem_image.mp hM_mem
    rw [← hdeg]
    exact whc_ne_zero_of_mem_support hd
  have hma_ne : MvPolynomial.weightedHomogeneousComponent w m a ≠ 0 := by
    obtain ⟨d, hd, hdeg⟩ := Finset.mem_image.mp hm_mem
    rw [← hdeg]
    exact whc_ne_zero_of_mem_support hd
  have hMb_ne : MvPolynomial.weightedHomogeneousComponent w M' b ≠ 0 := by
    obtain ⟨d, hd, hdeg⟩ := Finset.mem_image.mp hM'_mem
    rw [← hdeg]
    exact whc_ne_zero_of_mem_support hd
  have hmb_ne : MvPolynomial.weightedHomogeneousComponent w m' b ≠ 0 := by
    obtain ⟨d, hd, hdeg⟩ := Finset.mem_image.mp hm'_mem
    rw [← hdeg]
    exact whc_ne_zero_of_mem_support hd
  have hM_bound : ∀ d ∈ a.support, Finsupp.weight w d ≤ M := by
    intro d hd
    exact Finset.le_max' Sa (Finsupp.weight w d) (Finset.mem_image_of_mem _ hd)
  have hM'_bound : ∀ d ∈ b.support, Finsupp.weight w d ≤ M' := by
    intro d hd
    exact Finset.le_max' Sb (Finsupp.weight w d) (Finset.mem_image_of_mem _ hd)
  have hcomp_mul : ∀ k : ℕ,
      MvPolynomial.weightedHomogeneousComponent w k (a * b) =
        ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M' + 1),
          if k = i + j then
            MvPolynomial.weightedHomogeneousComponent w i a *
              MvPolynomial.weightedHomogeneousComponent w j b
          else 0 := by
    intro k
    conv_lhs =>
      rw [← sum_whc_range_eq w a (B := M + 1)
            (fun d hd => Nat.lt_succ_of_le (hM_bound d hd)),
        ← sum_whc_range_eq w b (B := M' + 1)
            (fun d hd => Nat.lt_succ_of_le (hM'_bound d hd)),
        Finset.sum_mul_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact whc_mul w i j k
  have htop_eq : MvPolynomial.weightedHomogeneousComponent w (M + M') (a * b) =
      MvPolynomial.weightedHomogeneousComponent w M a *
        MvPolynomial.weightedHomogeneousComponent w M' b := by
    rw [hcomp_mul (M + M'), Finset.sum_eq_single M]
    · rw [Finset.sum_eq_single M']
      · rw [ite_eq_left rfl]
      · intro j _ hjM'
        split_ifs with hij
        · have hjgt : M' < j := by omega
          rw [whc_eq_zero_of_forall_mem_support (w := w) (a := b) (n := j)
            (fun d hd => by have hb := hM'_bound d hd; omega), mul_zero]
        · rfl
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self M')) h
    · intro i _ hiM
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hij
      · by_cases higt : M < i
        · rw [whc_eq_zero_of_forall_mem_support (w := w) (a := a) (n := i)
            (fun d hd => by have hb := hM_bound d hd; omega), zero_mul]
        · have hjgt : M' < j := by omega
          rw [whc_eq_zero_of_forall_mem_support (w := w) (a := b) (n := j)
            (fun d hd => by have hb := hM'_bound d hd; omega), mul_zero]
      · rfl
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self M)) h
  have hbot_eq : MvPolynomial.weightedHomogeneousComponent w (m + m') (a * b) =
      MvPolynomial.weightedHomogeneousComponent w m a *
        MvPolynomial.weightedHomogeneousComponent w m' b := by
    rw [hcomp_mul (m + m'), Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single m']
      · rw [ite_eq_left rfl]
      · intro j _ hjm'
        split_ifs with hij
        · have hjlt : j < m' := by omega
          rw [whc_eq_zero_of_forall_mem_support (w := w) (a := b) (n := j)
            (fun d hd => by
              have hb : m' ≤ Finsupp.weight w d :=
                Finset.min'_le Sb (Finsupp.weight w d) (Finset.mem_image_of_mem _ hd)
              omega), mul_zero]
        · rfl
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmM')) h
    · intro i _ him
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hij
      · by_cases hilt : i < m
        · rw [whc_eq_zero_of_forall_mem_support (w := w) (a := a) (n := i)
            (fun d hd => by
              have hb : m ≤ Finsupp.weight w d :=
                Finset.min'_le Sa (Finsupp.weight w d) (Finset.mem_image_of_mem _ hd)
              omega), zero_mul]
        · have hjlt : j < m' := by omega
          rw [whc_eq_zero_of_forall_mem_support (w := w) (a := b) (n := j)
            (fun d hd => by
              have hb : m' ≤ Finsupp.weight w d :=
                Finset.min'_le Sb (Finsupp.weight w d) (Finset.mem_image_of_mem _ hd)
              omega), mul_zero]
      · rfl
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmM)) h
  have htop_n : M + M' = n := by
    by_contra hne
    have h0 := MvPolynomial.weightedHomogeneousComponent_of_mem (m := M + M')
      (show a * b ∈ MvPolynomial.weightedHomogeneousSubmodule R w n from hprod)
    rw [ite_eq_right hne, htop_eq] at h0
    exact mul_ne_zero hMa_ne hMb_ne h0
  have hbot_n : m + m' = n := by
    by_contra hne
    have h0 := MvPolynomial.weightedHomogeneousComponent_of_mem (m := m + m')
      (show a * b ∈ MvPolynomial.weightedHomogeneousSubmodule R w n from hprod)
    rw [ite_eq_right hne, hbot_eq] at h0
    exact mul_ne_zero hma_ne hmb_ne h0
  have hm_eq_M : m = M := by omega
  refine ⟨M, ?_⟩
  intro d hd
  have hd_supp : d ∈ a.support := MvPolynomial.mem_support_iff.mpr hd
  have hmem : Finsupp.weight w d ∈ Sa := Finset.mem_image_of_mem _ hd_supp
  have hle : Finsupp.weight w d ≤ M := Finset.le_max' Sa _ hmem
  have hge : m ≤ Finsupp.weight w d := Finset.min'_le Sa _ hmem
  omega

private lemma weighted_sixth_root_homogeneous [IsDomain R] {σ : Type*} {w : σ → ℕ}
    {Δ₀ h : MvPolynomial σ R} {lam : R} {d : ℕ}
    (hΔ₀ : Δ₀ ≠ 0) (hlam : lam ≠ 0)
    (hΔ : MvPolynomial.IsWeightedHomogeneous w Δ₀ (6 * d))
    (heq : Δ₀ = MvPolynomial.C lam * h ^ 6) :
    MvPolynomial.IsWeightedHomogeneous w h d := by
  have hh : h ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 6 ≠ 0), mul_zero] at heq
    exact hΔ₀ heq
  have hC_ne : (MvPolynomial.C lam : MvPolynomial σ R) ≠ 0 :=
    MvPolynomial.C_ne_zero.mpr hlam
  have hrest : (MvPolynomial.C lam * h ^ 5 : MvPolynomial σ R) ≠ 0 :=
    mul_ne_zero hC_ne (pow_ne_zero 5 hh)
  have hmul : MvPolynomial.IsWeightedHomogeneous w (h * (MvPolynomial.C lam * h ^ 5)) (6 * d) := by
    have heq' : h * (MvPolynomial.C lam * h ^ 5) = Δ₀ := by rw [heq]; ring
    rw [heq']
    exact hΔ
  obtain ⟨m, hm⟩ := isWeightedHomogeneous_of_dvd w hh hrest hmul
  have hp : MvPolynomial.IsWeightedHomogeneous w (h ^ 6) (6 * m) := by
    simpa using hm.pow 6
  have hΔm : MvPolynomial.IsWeightedHomogeneous w Δ₀ (6 * m) := by
    rw [heq]
    exact hp.C_mul lam
  have hmeq : 6 * m = 6 * d := MvPolynomial.IsWeightedHomogeneous.inj_right hΔ₀ hΔm hΔ
  have hmd : m = d := by omega
  rwa [hmd] at hm

/-- First coordinate weight on `Fin 2 ⊕ Fin 2`: `1` on the first `ℙ¹` variables `Sum.inl i`,
`0` on the second `ℙ¹` variables `Sum.inr j`. -/
def p1xP1WeightFst : Fin 2 ⊕ Fin 2 → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

/-- Second coordinate weight on `Fin 2 ⊕ Fin 2`: `0` on `Sum.inl i`, `1` on `Sum.inr j`. -/
def p1xP1WeightSnd : Fin 2 ⊕ Fin 2 → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

end WeightedDivisor

section BihomDefs

variable {R : Type*} [CommSemiring R]

/-- **Bihomogeneity on `ℙ¹ × ℙ¹`** in coordinates `(x₀, x₁, y₀, y₁)` indexed by
`Fin 2 ⊕ Fin 2` (`Sum.inl` = first `ℙ¹`, `Sum.inr` = second `ℙ¹`): weighted homogeneity of
weight `d₁` in the `x` variables and weight `d₂` in the `y` variables. Models sections of
`𝒪(d₁, d₂)` on `ℙ¹ × ℙ¹`. -/
def IsBihomogeneous (d₁ d₂ : ℕ) (F : MvPolynomial (Fin 2 ⊕ Fin 2) R) : Prop :=
  MvPolynomial.IsWeightedHomogeneous p1xP1WeightFst F d₁ ∧
    MvPolynomial.IsWeightedHomogeneous p1xP1WeightSnd F d₂

variable {d₁ d₂ e₁ e₂ : ℕ} {F G : MvPolynomial (Fin 2 ⊕ Fin 2) R}

/-- Multiplying a bihomogeneous polynomial by a scalar constant preserves bidegree. -/
theorem IsBihomogeneous.C_mul (hF : IsBihomogeneous d₁ d₂ F) (c : R) :
    IsBihomogeneous d₁ d₂ (MvPolynomial.C c * F) :=
  ⟨hF.1.C_mul c, hF.2.C_mul c⟩

/-- Bihomogeneous polynomials multiply with bidegrees adding componentwise. -/
theorem IsBihomogeneous.mul (hF : IsBihomogeneous d₁ d₂ F) (hG : IsBihomogeneous e₁ e₂ G) :
    IsBihomogeneous (d₁ + e₁) (d₂ + e₂) (F * G) :=
  ⟨hF.1.mul hG.1, hF.2.mul hG.2⟩

/-- Powers of bihomogeneous polynomials scale both bidegree components by the exponent. -/
theorem IsBihomogeneous.pow (k : ℕ) (hF : IsBihomogeneous d₁ d₂ F) :
    IsBihomogeneous (k * d₁) (k * d₂) (F ^ k) := by
  constructor
  · simpa using hF.1.pow k
  · simpa using hF.2.pow k

/-- Sum of two polynomials of the same bidegree has the same bidegree. -/
theorem IsBihomogeneous.add (hF : IsBihomogeneous d₁ d₂ F) (hG : IsBihomogeneous d₁ d₂ G) :
    IsBihomogeneous d₁ d₂ (F + G) :=
  ⟨hF.1.add hG.1, hF.2.add hG.2⟩

/-- A bihomogeneous polynomial of bidegree `(d₁, d₂)` has total degree at most `d₁ + d₂`
(every monomial of bidegree `(d₁, d₂)` has ordinary degree `d₁ + d₂`). -/
theorem IsBihomogeneous.totalDegree_le (hF : IsBihomogeneous d₁ d₂ F) :
    F.totalDegree ≤ d₁ + d₂ := by
  have hsum : ∀ d : Fin 2 ⊕ Fin 2 →₀ ℕ,
      d.sum (fun _ e => e) =
        Finsupp.weight p1xP1WeightFst d + Finsupp.weight p1xP1WeightSnd d := by
    intro d
    conv_lhs => rw [Finsupp.sum_fintype d (fun _ v => v) (fun _ => rfl)]
    rw [Finsupp.weight_eq_sum, Finsupp.weight_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases i <;> simp [p1xP1WeightFst, p1xP1WeightSnd]
  change F.support.sup (fun s => s.sum fun _ e => e) ≤ d₁ + d₂
  refine Finset.sup_le fun d hd => ?_
  have h1 : Finsupp.weight p1xP1WeightFst d = d₁ :=
    hF.1 (MvPolynomial.mem_support_iff.mp hd)
  have h2 : Finsupp.weight p1xP1WeightSnd d = d₂ :=
    hF.2 (MvPolynomial.mem_support_iff.mp hd)
  have he : d.sum (fun _ e => e) = d₁ + d₂ := by rw [hsum d, h1, h2]
  exact he.le

end BihomDefs

/-- **Bihomogeneous sixth-root extraction**: if `Δ₀ ≠ 0` is bihomogeneous of bidegree
`(6*d₁, 6*d₂)` and `Δ₀ = C lam * h ^ 6` with `lam ≠ 0`, then `h` itself is bihomogeneous
of bidegree `(d₁, d₂)`. Uses weighted divisor homogeneity in each coordinate group. -/
theorem isBihomogeneous_of_eq_C_mul_pow_six {R : Type*} [CommRing R] [IsDomain R]
    {Δ₀ h : MvPolynomial (Fin 2 ⊕ Fin 2) R} {lam : R} {d₁ d₂ : ℕ}
    (hΔ₀ : Δ₀ ≠ 0) (hlam : lam ≠ 0)
    (hΔ : IsBihomogeneous (6 * d₁) (6 * d₂) Δ₀)
    (heq : Δ₀ = MvPolynomial.C lam * h ^ 6) :
    IsBihomogeneous d₁ d₂ h := by
  constructor
  · exact weighted_sixth_root_homogeneous hΔ₀ hlam hΔ.1 heq
  · exact weighted_sixth_root_homogeneous hΔ₀ hlam hΔ.2 heq

/-! ## 2. Scalar-discriminant converse on `ℙ¹ × ℙ¹` -/

section P1xP1Converse

/-- **Scalar-discriminant fibre finiteness on `ℙ¹ × ℙ¹` in bidegree `(a, b)`** over any
algebraically closed field `k` of characteristic `0`: if `Δ₀ ≠ 0` is bihomogeneous of
bidegree `(12*n*a, 12*n*b)` and is not `C lam * h ^ 6` for any bihomogeneous `h` of
bidegree `(2*n*a, 2*n*b)`, then the bihomogeneous fibre with `f` of bidegree
`(4*n*a, 4*n*b)` and `g` of bidegree `(6*n*a, 6*n*b)` is finite (even before
quotienting by weighted `𝔾_m`-scaling). Modelled by bihomogeneous polynomials in
`MvPolynomial (Fin 2 ⊕ Fin 2) k`. -/
theorem scalarDisc_p1xP1_fiber_finite
    {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (a b n : ℕ) (Δ₀ : MvPolynomial (Fin 2 ⊕ Fin 2) k) (hΔ₀ : Δ₀ ≠ 0)
    (hΔhom : IsBihomogeneous (12 * n * a) (12 * n * b) Δ₀)
    (hnot : ∀ (lam : k) (h : MvPolynomial (Fin 2 ⊕ Fin 2) k),
      IsBihomogeneous (2 * n * a) (2 * n * b) h → Δ₀ ≠ MvPolynomial.C lam * h ^ 6) :
    Set.Finite {p : MvPolynomial (Fin 2 ⊕ Fin 2) k × MvPolynomial (Fin 2 ⊕ Fin 2) k |
      IsBihomogeneous (4 * n * a) (4 * n * b) p.1 ∧
      IsBihomogeneous (6 * n * a) (6 * n * b) p.2 ∧
      weierstrassDiscriminant p.1 p.2 = Δ₀} := by
  classical
  have hΔ' : IsBihomogeneous (6 * (2 * n * a)) (6 * (2 * n * b)) Δ₀ := by
    rw [show 6 * (2 * n * a) = 12 * n * a by ring,
      show 6 * (2 * n * b) = 12 * n * b by ring]
    exact hΔhom
  have hnot_univ : ∀ (lam : k) (h : MvPolynomial (Fin 2 ⊕ Fin 2) k),
      Δ₀ ≠ MvPolynomial.C lam * h ^ 6 := by
    intro lam h heq
    have hlam : lam ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul] at heq
      exact hΔ₀ heq
    exact hnot lam h (isBihomogeneous_of_eq_C_mul_pow_six hΔ₀ hlam hΔ' heq) heq
  refine (scalarDisc_bounded_fiber_finite (k := k) (σ := Fin 2 ⊕ Fin 2)
    (4 * n * (a + b)) (6 * n * (a + b)) Δ₀ hΔ₀ hnot_univ).subset ?_
  intro p hp
  refine ⟨?_, ?_, hp.2.2⟩
  · have hf := hp.1.totalDegree_le
    rw [show (4 * n * a) + (4 * n * b) = 4 * n * (a + b) by ring] at hf
    exact hf
  · have hg := hp.2.1.totalDegree_le
    rw [show (6 * n * a) + (6 * n * b) = 6 * n * (a + b) by ring] at hg
    exact hg

/-- **Exact sharp `↔` boundary on `ℙ¹ × ℙ¹` over `ℂ`** for bidegree `(a, b)` and parameter `n`:
the bihomogeneous fixed-discriminant fibre is finite if and only if `Δ₀` is not
`C lam * h ^ 6` for any bihomogeneous `h` of bidegree `(2*n*a, 2*n*b)`. -/
theorem scalarDisc_p1xP1_boundary_iff_complex
    (a b n : ℕ) (Δ₀ : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ) (hΔ₀ : Δ₀ ≠ 0)
    (hΔhom : IsBihomogeneous (12 * n * a) (12 * n * b) Δ₀) :
    Set.Finite {p : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ × MvPolynomial (Fin 2 ⊕ Fin 2) ℂ |
      IsBihomogeneous (4 * n * a) (4 * n * b) p.1 ∧
      IsBihomogeneous (6 * n * a) (6 * n * b) p.2 ∧
      weierstrassDiscriminant p.1 p.2 = Δ₀} ↔
    ∀ (lam : ℂ) (h : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ),
      IsBihomogeneous (2 * n * a) (2 * n * b) h → Δ₀ ≠ MvPolynomial.C lam * h ^ 6 := by
  constructor
  · intro hfin lam h hh_hom hΔ_eq
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq lam (by decide : 0 < 6)
    let h' : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ := MvPolynomial.C c * h
    have hh'_pow6 : h' ^ 6 = Δ₀ := by
      rw [hΔ_eq]
      dsimp only [h']
      rw [mul_pow, ← map_pow, hc]
    have hh'_bih : IsBihomogeneous (2 * n * a) (2 * n * b) h' := hh_hom.C_mul c
    have hh'_ne : h' ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 6 ≠ 0)] at hh'_pow6
      exact hΔ₀ hh'_pow6.symm
    obtain ⟨u, v, huv, _, _, hnoniso⟩ :=
      scalarDisc_i0star_infinite_family_complex 1 one_ne_zero
    have huvC : ∀ m : ℕ,
        (4 : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ) * (MvPolynomial.C (u m)) ^ 3 +
          (27 : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ) * (MvPolynomial.C (v m)) ^ 2 = 1 := by
      intro m
      have hm := congrArg (MvPolynomial.C (σ := Fin 2 ⊕ Fin 2)) (huv m)
      simpa only [map_add, map_mul, map_pow, map_ofNat, map_one] using hm
    let S := {p : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ × MvPolynomial (Fin 2 ⊕ Fin 2) ℂ |
      IsBihomogeneous (4 * n * a) (4 * n * b) p.1 ∧
      IsBihomogeneous (6 * n * a) (6 * n * b) p.2 ∧
      weierstrassDiscriminant p.1 p.2 = Δ₀}
    have hmem : ∀ m : ℕ, (MvPolynomial.C (u m) * h' ^ 2, MvPolynomial.C (v m) * h' ^ 3) ∈ S := by
      intro m
      refine ⟨?_, ?_, ?_⟩
      · have hp := hh'_bih.pow 2
        rw [show 2 * (2 * n * a) = 4 * n * a by ring,
          show 2 * (2 * n * b) = 4 * n * b by ring] at hp
        exact hp.C_mul (u m)
      · have hp := hh'_bih.pow 3
        rw [show 3 * (2 * n * a) = 6 * n * a by ring,
          show 3 * (2 * n * b) = 6 * n * b by ring] at hp
        exact hp.C_mul (v m)
      · exact (scalarDisc_i0star_family_disc h' (MvPolynomial.C (u m)) (MvPolynomial.C (v m))
          (huvC m)).trans hh'_pow6
    let emb : ℕ → S := fun m =>
      ⟨(MvPolynomial.C (u m) * h' ^ 2, MvPolynomial.C (v m) * h' ^ 3), hmem m⟩
    have hemb_inj : Function.Injective emb := by
      intro m₁ m₂ h
      by_contra hne
      have hp := congrArg Subtype.val h
      have hf : MvPolynomial.C (u m₁) * h' ^ 2 = MvPolynomial.C (u m₂) * h' ^ 2 :=
        congrArg Prod.fst hp
      have hg : MvPolynomial.C (v m₁) * h' ^ 3 = MvPolynomial.C (v m₂) * h' ^ 3 :=
        congrArg Prod.snd hp
      have huC := mul_right_cancel₀ (pow_ne_zero 2 hh'_ne) hf
      have hvC := mul_right_cancel₀ (pow_ne_zero 3 hh'_ne) hg
      have hu : u m₁ = u m₂ := MvPolynomial.C_injective _ _ huC
      have hv : v m₁ = v m₂ := MvPolynomial.C_injective _ _ hvC
      apply hnoniso m₁ m₂ hne 1
      simpa using And.intro hu hv
    have : Finite S := hfin.to_subtype
    have : Finite ℕ := Finite.of_injective emb hemb_inj
    exact not_finite ℕ
  · exact scalarDisc_p1xP1_fiber_finite a b n Δ₀ hΔ₀ hΔhom

/-- Anticanonical `ℙ¹ × ℙ¹` (`L = −K = 𝒪(2, 2)`) fibre finiteness for parameter `n`
(`L^n` twist: `f` bidegree `(8*n, 8*n)`, `g` `(12*n, 12*n)`, `Δ₀` `(24*n, 24*n)`,
sixth roots `h` bidegree `(4*n, 4*n)`). -/
theorem scalarDisc_p1xP1_anticanonical_fiber_finite
    {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (n : ℕ) (Δ₀ : MvPolynomial (Fin 2 ⊕ Fin 2) k) (hΔ₀ : Δ₀ ≠ 0)
    (hΔhom : IsBihomogeneous (24 * n) (24 * n) Δ₀)
    (hnot : ∀ (lam : k) (h : MvPolynomial (Fin 2 ⊕ Fin 2) k),
      IsBihomogeneous (4 * n) (4 * n) h → Δ₀ ≠ MvPolynomial.C lam * h ^ 6) :
    Set.Finite {p : MvPolynomial (Fin 2 ⊕ Fin 2) k × MvPolynomial (Fin 2 ⊕ Fin 2) k |
      IsBihomogeneous (8 * n) (8 * n) p.1 ∧
      IsBihomogeneous (12 * n) (12 * n) p.2 ∧
      weierstrassDiscriminant p.1 p.2 = Δ₀} := by
  have hΔ' : IsBihomogeneous (12 * n * 2) (12 * n * 2) Δ₀ := by
    rw [show 12 * n * 2 = 24 * n by ring]
    exact hΔhom
  have hnot' : ∀ (lam : k) (h : MvPolynomial (Fin 2 ⊕ Fin 2) k),
      IsBihomogeneous (2 * n * 2) (2 * n * 2) h → Δ₀ ≠ MvPolynomial.C lam * h ^ 6 := by
    intro lam h hh heq
    have hh' := hh
    rw [show 2 * n * 2 = 4 * n by ring] at hh'
    exact hnot lam h hh' heq
  have th := scalarDisc_p1xP1_fiber_finite (2 : ℕ) 2 n Δ₀ hΔ₀ hΔ' hnot'
  simp only [show 4 * n * 2 = 8 * n by ring, show 6 * n * 2 = 12 * n by ring] at th
  exact th

/-- Exact sharp `↔` boundary over `ℂ` for the anticanonical polarization
`L = −K_{ℙ¹×ℙ¹} = 𝒪(2, 2)` and twist parameter `n`. -/
theorem scalarDisc_p1xP1_anticanonical_boundary_iff_complex
    (n : ℕ) (Δ₀ : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ) (hΔ₀ : Δ₀ ≠ 0)
    (hΔhom : IsBihomogeneous (24 * n) (24 * n) Δ₀) :
    Set.Finite {p : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ × MvPolynomial (Fin 2 ⊕ Fin 2) ℂ |
      IsBihomogeneous (8 * n) (8 * n) p.1 ∧
      IsBihomogeneous (12 * n) (12 * n) p.2 ∧
      weierstrassDiscriminant p.1 p.2 = Δ₀} ↔
    ∀ (lam : ℂ) (h : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ),
      IsBihomogeneous (4 * n) (4 * n) h → Δ₀ ≠ MvPolynomial.C lam * h ^ 6 := by
  have hΔ' : IsBihomogeneous (12 * n * 2) (12 * n * 2) Δ₀ := by
    rw [show 12 * n * 2 = 24 * n by ring]
    exact hΔhom
  have hnot_eq : (∀ (lam : ℂ) (h : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ),
      IsBihomogeneous (2 * n * 2) (2 * n * 2) h → Δ₀ ≠ MvPolynomial.C lam * h ^ 6) ↔
    (∀ (lam : ℂ) (h : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ),
      IsBihomogeneous (4 * n) (4 * n) h → Δ₀ ≠ MvPolynomial.C lam * h ^ 6) := by
    constructor
    · intro h' lam h hh heq
      have hh_conv : IsBihomogeneous (2 * n * 2) (2 * n * 2) h := by
        rw [show 2 * n * 2 = 4 * n by ring]
        exact hh
      exact h' lam h hh_conv heq
    · intro h' lam h hh heq
      have hh_conv : IsBihomogeneous (4 * n) (4 * n) h := by
        rw [show 4 * n = 2 * n * 2 by ring]
        exact hh
      exact h' lam h hh_conv heq
  have th := (scalarDisc_p1xP1_boundary_iff_complex (2 : ℕ) 2 n Δ₀ hΔ₀ hΔ').trans hnot_eq
  simp only [show 4 * n * 2 = 8 * n by ring, show 6 * n * 2 = 12 * n by ring] at th
  exact th

/-- Literal CY3 scalar-discriminant boundary over `ℂ` on `ℙ¹ × ℙ¹` with
`L = −K_{ℙ¹×ℙ¹} = 𝒪(2, 2)` (`L² = 8`): `f` of bidegree `(8, 8)`, `g` of bidegree
`(12, 12)`, `Δ₀` of bidegree `(24, 24)` (`H⁰(B, L^{12})`), sixth roots `h` of bidegree
`(4, 4)`. -/
theorem scalarDisc_p1xP1_cy3_boundary_iff_complex
    (Δ₀ : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ) (hΔ₀ : Δ₀ ≠ 0)
    (hΔhom : IsBihomogeneous 24 24 Δ₀) :
    Set.Finite {p : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ × MvPolynomial (Fin 2 ⊕ Fin 2) ℂ |
      IsBihomogeneous 8 8 p.1 ∧ IsBihomogeneous 12 12 p.2 ∧
      weierstrassDiscriminant p.1 p.2 = Δ₀} ↔
    ∀ (lam : ℂ) (h : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ),
      IsBihomogeneous 4 4 h → Δ₀ ≠ MvPolynomial.C lam * h ^ 6 := by
  have hΔ' : IsBihomogeneous (24 * 1) (24 * 1) Δ₀ := by
    rw [show (24 : ℕ) * 1 = 24 by ring]
    exact hΔhom
  have th := scalarDisc_p1xP1_anticanonical_boundary_iff_complex 1 Δ₀ hΔ₀ hΔ'
  simp only [show (8 : ℕ) * 1 = 8 by ring, show (12 : ℕ) * 1 = 12 by ring,
    show (4 : ℕ) * 1 = 4 by ring] at th
  exact th

/-- Anticanonical self-intersection on `ℙ¹ × ℙ¹`: `L = 𝒪(2, 2)` has `L² = 2·2·2 = 8`
(on `ℙ¹ × ℙ¹`, `𝒪(a,b)·𝒪(c,d) = a*d + b*c`, so `(2,2)·(2,2) = 2*2 + 2*2 = 8`), matching
`DelPezzoFamily.P1xP1.anticanonicalDeg = 8`. -/
theorem p1xP1_anticanonical_self_intersection :
    (2 : ℤ) * 2 + 2 * 2 = 8 ∧ DelPezzoFamily.P1xP1.anticanonicalDeg = 8 :=
  ⟨by norm_num, rfl⟩

end P1xP1Converse

/-! ## 3. Linear-system model, vanishing order, and injective pullback for `Bl_r ℙ²` -/

section BlModel

variable {k : Type*} [Field k]

/-- Coordinate translation at point representative `p : Fin 3 → k` on affine/local
coordinates of `MvPolynomial (Fin 3) k`: `X s ↦ X s + C (p s)` as a `k`-algebra hom. -/
noncomputable def shiftAtPoint (p : Fin 3 → k) :
    MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (p i))

@[simp]
theorem shiftAtPoint_X (p : Fin 3 → k) (i : Fin 3) :
    shiftAtPoint p (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (p i) := by
  simp [shiftAtPoint]

@[simp]
theorem shiftAtPoint_C (p : Fin 3 → k) (c : k) :
    shiftAtPoint p (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [shiftAtPoint]

/-- `shiftAtPoint p` is injective (it has left inverse `shiftAtPoint (-p)`). -/
theorem shiftAtPoint_injective (p : Fin 3 → k) :
    Function.Injective (shiftAtPoint p) := by
  have hcomp : (shiftAtPoint (fun i => -p i)).comp (shiftAtPoint p) =
      AlgHom.id k (MvPolynomial (Fin 3) k) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, shiftAtPoint_X, map_add, shiftAtPoint_C]
    have hneg : (MvPolynomial.C (-p i) : MvPolynomial (Fin 3) k) = -MvPolynomial.C (p i) :=
      map_neg MvPolynomial.C (p i)
    rw [hneg]
    ring
  intro a b hab
  have h := congrArg (shiftAtPoint (fun i => -p i)) hab
  have ha := AlgHom.congr_fun hcomp a
  have hb := AlgHom.congr_fun hcomp b
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at ha hb
  rw [← ha, ← hb]
  exact h

/-- `F` vanishes to order at least `m` at the point representative `p` in local coordinates:
in `shiftAtPoint p F` (expressing `F` in coordinates centered at `p`), every monomial
coefficient of total degree `< m` vanishes. -/
def VanishesAtPoint (p : Fin 3 → k) (m : ℕ) (F : MvPolynomial (Fin 3) k) : Prop :=
  ∀ d : Fin 3 →₀ ℕ, Finsupp.degree d < m → (shiftAtPoint p F).coeff d = 0

/-- Bridge between coefficient-wise vanishing at `p` and `MvPowerSeries.order` of the
translated polynomial viewed as a formal power series. -/
theorem vanishesAtPoint_iff_order (p : Fin 3 → k) (m : ℕ) (F : MvPolynomial (Fin 3) k) :
    VanishesAtPoint p m F ↔
      (↑m : ℕ∞) ≤ ((shiftAtPoint p F : MvPolynomial (Fin 3) k) : MvPowerSeries (Fin 3) k).order := by
  constructor
  · intro h
    apply MvPowerSeries.nat_le_order
    intro d hd
    exact h d hd
  · intro h d hd
    have hlt : (↑(Finsupp.degree d) : ℕ∞) < (↑m : ℕ∞) := by exact_mod_cast hd
    have hlt' := lt_of_lt_of_le hlt h
    have hz := MvPowerSeries.coeff_of_lt_order
      (f := (↑(shiftAtPoint p F) : MvPowerSeries (Fin 3) k)) (d := d) hlt'
    exact hz

/-- The zero polynomial vanishes to any order at any point. -/
theorem vanishesAtPoint_zero (p : Fin 3 → k) (m : ℕ) :
    VanishesAtPoint p m (0 : MvPolynomial (Fin 3) k) := by
  intro d _
  rw [map_zero]
  simp

/-- Vanishing orders add under sums (minimum order is preserved by addition). -/
theorem vanishesAtPoint_add (p : Fin 3 → k) {m : ℕ} {A B : MvPolynomial (Fin 3) k}
    (hA : VanishesAtPoint p m A) (hB : VanishesAtPoint p m B) :
    VanishesAtPoint p m (A + B) := by
  intro d hd
  have h1 : (shiftAtPoint p A).coeff d = 0 := hA d hd
  have h2 : (shiftAtPoint p B).coeff d = 0 := hB d hd
  rw [map_add]
  simp [h1, h2]

/-- Multiplying by a constant polynomial preserves vanishing order. -/
theorem vanishesAtPoint_C_mul (p : Fin 3 → k) (c : k) {m : ℕ} {h : MvPolynomial (Fin 3) k}
    (hh : VanishesAtPoint p m h) : VanishesAtPoint p m (MvPolynomial.C c * h) := by
  intro d hd
  have h1 : (shiftAtPoint p h).coeff d = 0 := hh d hd
  rw [map_mul, shiftAtPoint_C, MvPolynomial.coeff_C_mul, h1, mul_zero]

/-- Vanishing orders add under multiplication (`ord(a*b) ≥ ord(a) + ord(b)` in local
coordinates at `p`). -/
theorem vanishesAtPoint_mul (p : Fin 3 → k) {m₁ m₂ : ℕ} {A B : MvPolynomial (Fin 3) k}
    (hA : VanishesAtPoint p m₁ A) (hB : VanishesAtPoint p m₂ B) :
    VanishesAtPoint p (m₁ + m₂) (A * B) := by
  rw [vanishesAtPoint_iff_order] at hA hB ⊢
  rw [map_mul, MvPolynomial.coe_mul]
  calc
    (↑(m₁ + m₂) : ℕ∞) = (↑m₁ : ℕ∞) + ↑m₂ := by push_cast; ring
    _ ≤ (↑(shiftAtPoint p A) : MvPowerSeries (Fin 3) k).order +
          (↑(shiftAtPoint p B) : MvPowerSeries (Fin 3) k).order := add_le_add hA hB
    _ ≤ ((↑(shiftAtPoint p A) : MvPowerSeries (Fin 3) k) *
          (↑(shiftAtPoint p B) : MvPowerSeries (Fin 3) k)).order :=
      MvPowerSeries.le_order_mul

/-- Vanishing order `≥ m` implies vanishing order `≥ n * m` for the `n`-th power. -/
theorem vanishesAtPoint_pow (p : Fin 3 → k) {m : ℕ} {h : MvPolynomial (Fin 3) k}
    (hh : VanishesAtPoint p m h) (n : ℕ) : VanishesAtPoint p (n * m) (h ^ n) := by
  induction n with
  | zero =>
    intro d hd
    simp only [zero_mul] at hd
    omega
  | succ n ih =>
    rw [pow_succ, show (n + 1) * m = n * m + m by ring]
    exact vanishesAtPoint_mul p ih hh

private lemma ps_order_pow_ge {R σ : Type*} [Semiring R] (Ψ : MvPowerSeries σ R) {δ : ℕ}
    (hδ : (↑δ : ℕ∞) ≤ Ψ.order) (n : ℕ) :
    (↑((n + 1) * δ) : ℕ∞) ≤ (Ψ ^ (n + 1)).order := by
  induction n with
  | zero =>
    simpa using hδ
  | succ n ih =>
    calc
      (↑((n + 1 + 1) * δ) : ℕ∞) = (↑((n + 1) * δ) : ℕ∞) + (↑δ : ℕ∞) := by push_cast; ring
      _ ≤ (Ψ ^ (n + 1)).order + Ψ.order := add_le_add ih hδ
      _ ≤ (Ψ ^ (n + 1) * Ψ).order := MvPowerSeries.le_order_mul
      _ = (Ψ ^ (n + 1 + 1)).order := by rw [pow_succ Ψ (n + 1)]

private lemma ps_hc_pow {R σ : Type*} [Semiring R] (Ψ : MvPowerSeries σ R) (δ : ℕ)
    (hδ : (↑δ : ℕ∞) ≤ Ψ.order) (n : ℕ) :
    (Ψ ^ (n + 1)).homogeneousComponent ((n + 1) * δ) =
      (Ψ.homogeneousComponent δ) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (↑((n + 1) * δ) : ℕ∞) ≤ (Ψ ^ (n + 1)).order := ps_order_pow_ge Ψ hδ n
    have hmul := MvPowerSeries.homogeneousComponent_mul_of_le_order
      (f := Ψ ^ (n + 1)) (g := Ψ) (p := (n + 1) * δ) (q := δ) h1 hδ
    rw [ih] at hmul
    have hidx : (n + 1 + 1) * δ = (n + 1) * δ + δ := by ring
    rw [hidx, pow_succ Ψ (n + 1), pow_succ (Ψ.homogeneousComponent δ) (n + 1)]
    exact hmul

/-- **Multiplicity of a sixth root at a point** over any field `k`: if `Δ₀ = C lam * h ^ 6`
with `lam ≠ 0` and `Δ₀` vanishes to order `≥ 6*m` at `p`, then `h` vanishes to order
`≥ m` at `p`. -/
theorem vanishesAtPoint_of_pow_six (p : Fin 3 → k) {m : ℕ}
    {Δ₀ h : MvPolynomial (Fin 3) k} {lam : k}
    (hlam : lam ≠ 0) (heq : Δ₀ = MvPolynomial.C lam * h ^ 6)
    (hΔ : VanishesAtPoint p (6 * m) Δ₀) : VanishesAtPoint p m h := by
  classical
  by_contra hnot
  have hnot' : ¬ ∀ d : Fin 3 →₀ ℕ, Finsupp.degree d < m → (shiftAtPoint p h).coeff d = 0 := hnot
  push Not at hnot'
  obtain ⟨d₀, hd₀lt, hd₀ne⟩ := hnot'
  set Ψ : MvPowerSeries (Fin 3) k := (↑(shiftAtPoint p h) : MvPowerSeries (Fin 3) k) with hΨ
  have hψ0 : MvPowerSeries.coeff d₀ Ψ ≠ 0 := by
    rw [hΨ, MvPolynomial.coeff_coe]
    exact hd₀ne
  have hord_le : Ψ.order ≤ (↑(Finsupp.degree d₀) : ℕ∞) := MvPowerSeries.order_le hψ0
  have hδle_ord : (↑(Ψ.order.toNat) : ℕ∞) ≤ Ψ.order := ENat.natCast_toNat_le_self Ψ.order
  have hδlt : Ψ.order.toNat < m := by
    have h1 : (↑(Ψ.order.toNat) : ℕ∞) < (↑m : ℕ∞) :=
      lt_of_le_of_lt (le_trans hδle_ord hord_le) (by exact_mod_cast hd₀lt)
    exact_mod_cast h1
  have htop : Ψ.order ≠ ⊤ := by
    intro htop
    rw [htop] at hord_le
    simp at hord_le
  have hδeq : (↑(Ψ.order.toNat) : ℕ∞) = Ψ.order := ENat.natCast_toNat htop
  have hδle : (↑(Ψ.order.toNat) : ℕ∞) ≤ Ψ.order := le_of_eq hδeq
  have hHne := MvPowerSeries.homogeneousComponent_of_order hδeq
  have hpow6 : (Ψ ^ 6).homogeneousComponent (6 * Ψ.order.toNat) =
      (Ψ.homogeneousComponent Ψ.order.toNat) ^ 6 := by
    simpa using ps_hc_pow Ψ Ψ.order.toNat hδle 5
  have hcomp_ne : (Ψ ^ 6).homogeneousComponent (6 * Ψ.order.toNat) ≠ 0 := by
    rw [hpow6]
    exact pow_ne_zero 6 hHne
  obtain ⟨e, he⟩ := (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero _).mp hcomp_ne
  rw [MvPowerSeries.coeff_homogeneousComponent] at he
  split_ifs at he with hdeg
  · have hΨpow : Ψ ^ 6 = (↑((shiftAtPoint p h) ^ 6) : MvPowerSeries (Fin 3) k) := by
      rw [hΨ, MvPolynomial.coe_pow]
    rw [hΨpow, MvPolynomial.coeff_coe] at he
    have he_poly : ((shiftAtPoint p h) ^ 6).coeff e ≠ 0 := he
    have hdeg' : Finsupp.degree e = 6 * Ψ.order.toNat := hdeg
    have he_lt : Finsupp.degree e < 6 * m := by omega
    have hz : (shiftAtPoint p Δ₀).coeff e = 0 := hΔ e he_lt
    have hshift_eq : shiftAtPoint p Δ₀ = MvPolynomial.C lam * (shiftAtPoint p h) ^ 6 := by
      rw [heq, map_mul, map_pow, shiftAtPoint_C]
    rw [hshift_eq, MvPolynomial.coeff_C_mul] at hz
    exact (mul_ne_zero hlam he_poly) hz
  · exact (he rfl).elim

/-- **Linear-system model of `H⁰(Bl_r ℙ², L ^ l)`** for `L = −K_{Bl_r ℙ²} = π^*𝒪(3) − ∑ E_i`
and blown-up centres `pts : Fin r → Fin 3 → k`: homogeneous plane forms of degree `3 * l`
vanishing to order `≥ l` at every centre `pts i` (so pullback along `π : Bl_r ℙ² → ℙ²`
identifies sections of `L^l` with this plane linear system). -/
def BlSection {r : ℕ} (pts : Fin r → Fin 3 → k) (l : ℕ) (F : MvPolynomial (Fin 3) k) : Prop :=
  F.IsHomogeneous (3 * l) ∧ ∀ i : Fin r, VanishesAtPoint (pts i) l F

/-- `BlSection` as a `k`-submodule of `MvPolynomial (Fin 3) k` (model of global sections of
`L^l` as a linear subspace of plane forms). -/
noncomputable def blSectionSubmodule {r : ℕ} (pts : Fin r → Fin 3 → k) (l : ℕ) :
    Submodule k (MvPolynomial (Fin 3) k) where
  carrier := {F | BlSection pts l F}
  zero_mem' := by
    exact ⟨MvPolynomial.isHomogeneous_zero (Fin 3) k (3 * l),
      fun i => vanishesAtPoint_zero (pts i) l⟩
  add_mem' := by
    rintro A B ⟨hA1, hA2⟩ ⟨hB1, hB2⟩
    exact ⟨hA1.add hB1, fun i => vanishesAtPoint_add (pts i) (hA2 i) (hB2 i)⟩
  smul_mem' := by
    rintro c A ⟨hA1, hA2⟩
    rw [MvPolynomial.smul_eq_C_mul]
    exact ⟨hA1.C_mul c, fun i => vanishesAtPoint_C_mul (pts i) c (hA2 i)⟩

/-- Membership characterization for `blSectionSubmodule` (`Iff.rfl`). -/
theorem mem_blSectionSubmodule {r : ℕ} (pts : Fin r → Fin 3 → k) (l : ℕ)
    (F : MvPolynomial (Fin 3) k) : F ∈ blSectionSubmodule pts l ↔ BlSection pts l F :=
  Iff.rfl

/-- Total degree bound for `BlSection` members: `totalDegree ≤ 3 * l`. -/
theorem BlSection.totalDegree_le {r : ℕ} {pts : Fin r → Fin 3 → k} {l : ℕ}
    {F : MvPolynomial (Fin 3) k} (hF : BlSection pts l F) : F.totalDegree ≤ 3 * l :=
  hF.1.totalDegree_le

private lemma blSectionSubmodule_le_homogeneous {r : ℕ} (pts : Fin r → Fin 3 → k) (l : ℕ) :
    blSectionSubmodule pts l ≤ MvPolynomial.homogeneousSubmodule (Fin 3) k (3 * l) := by
  intro F hF
  rw [MvPolynomial.mem_homogeneousSubmodule]
  exact hF.1

/-- **Injective pullback `H⁰(B, L ^ l) ↪ H⁰(ℙ², 𝒪(3l))` in the linear-system model**:
the `k`-linear inclusion of `blSectionSubmodule pts l` into the degree-`3*l` homogeneous
submodule of plane forms `homogeneousSubmodule (Fin 3) k (3 * l)`. -/
noncomputable def blPullbackLinearMap {r : ℕ} (pts : Fin r → Fin 3 → k) (l : ℕ) :
    blSectionSubmodule pts l →ₗ[k] MvPolynomial.homogeneousSubmodule (Fin 3) k (3 * l) :=
  Submodule.inclusion (blSectionSubmodule_le_homogeneous pts l)

/-- The injective pullback linear map is injective. -/
theorem blPullbackLinearMap_injective {r : ℕ} (pts : Fin r → Fin 3 → k) (l : ℕ) :
    Function.Injective (blPullbackLinearMap pts l) :=
  Submodule.inclusion_injective (blSectionSubmodule_le_homogeneous pts l)

/-- The injective pullback linear map is the identity on representing plane forms. -/
theorem blPullbackLinearMap_coe {r : ℕ} (pts : Fin r → Fin 3 → k) (l : ℕ)
    (s : blSectionSubmodule pts l) :
    ((blPullbackLinearMap pts l s : MvPolynomial.homogeneousSubmodule (Fin 3) k (3 * l)) :
      MvPolynomial (Fin 3) k) = (s : MvPolynomial (Fin 3) k) :=
  rfl

end BlModel

/-! ## 4. Scalar-discriminant converse on `Bl_r ℙ²` (`r = 1, …, 8`) -/

section BlConverse

/-- **Automatic membership of sixth roots in `H⁰(B, L^{2j})`**: if `Δ₀` lies in the
anticanonical linear system `BlSection pts (12*j)` (degree `36*j` and multiplicity
`≥ 12*j` at each centre) and `Δ₀ = C lam * h ^ 6` with `lam ≠ 0`, then `h` automatically
lies in `BlSection pts (2*j)` (homogeneous of degree `6*j` and multiplicity `≥ 2*j` at
each centre). Combines `isHomogeneous_of_eq_C_mul_pow_six` with multiplicity additivity
`vanishesAtPoint_of_pow_six`. -/
theorem BlSection_of_eq_C_mul_pow_six
    {k : Type*} [Field k] {r : ℕ} {pts : Fin r → Fin 3 → k} {j : ℕ}
    {Δ₀ h : MvPolynomial (Fin 3) k} {lam : k}
    (hΔ : BlSection pts (12 * j) Δ₀) (hlam : lam ≠ 0)
    (heq : Δ₀ = MvPolynomial.C lam * h ^ 6) :
    BlSection pts (2 * j) h := by
  constructor
  · have hhom : h.IsHomogeneous (6 * j) :=
      isHomogeneous_of_eq_C_mul_pow_six (d := 6 * j) hlam
        (by
          have h1 := hΔ.1
          rw [show 6 * (6 * j) = 3 * (12 * j) by ring]
          exact h1) heq
    rw [show 3 * (2 * j) = 6 * j by ring]
    exact hhom
  · intro i
    have hv := hΔ.2 i
    rw [show 12 * j = 6 * (2 * j) by ring] at hv
    exact vanishesAtPoint_of_pow_six (pts i) hlam heq hv

/-- **Scalar-discriminant fibre finiteness on `Bl_r ℙ²` in the anticanonical linear-system
model** over any algebraically closed field `k` of characteristic `0`: for `L = −K_B`
(`L² = 9 − r` on the del Pezzo range `1 ≤ r ≤ 8`), `j` a power of `L`, and `Δ₀` a nonzero
section in `BlSection pts (12*j)` that is not `C lam * h ^ 6` for any sixth root section
`h ∈ BlSection pts (2*j)`, the fibre of `(f, g) ↦ 4*f³ + 27*g²` on
`BlSection pts (4*j) × BlSection pts (6*j)` is finite. -/
theorem scalarDisc_bl_fiber_finite
    {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (r : ℕ) (pts : Fin r → Fin 3 → k) (j : ℕ) (Δ₀ : MvPolynomial (Fin 3) k)
    (hΔ₀ : Δ₀ ≠ 0) (hΔ : BlSection pts (12 * j) Δ₀)
    (hnot : ∀ (lam : k) (h : MvPolynomial (Fin 3) k),
      BlSection pts (2 * j) h → Δ₀ ≠ MvPolynomial.C lam * h ^ 6) :
    Set.Finite {p : MvPolynomial (Fin 3) k × MvPolynomial (Fin 3) k |
      BlSection pts (4 * j) p.1 ∧ BlSection pts (6 * j) p.2 ∧
      weierstrassDiscriminant p.1 p.2 = Δ₀} := by
  have hnot_univ : ∀ (lam : k) (h : MvPolynomial (Fin 3) k),
      Δ₀ ≠ MvPolynomial.C lam * h ^ 6 := by
    intro lam h heq
    have hlam : lam ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul] at heq
      exact hΔ₀ heq
    exact hnot lam h (BlSection_of_eq_C_mul_pow_six hΔ hlam heq) heq
  have hP2 := scalarDisc_homogeneous_fiber_finite (k := k) (σ := Fin 3)
    (3 * j) Δ₀ hΔ₀ hnot_univ
  refine hP2.subset ?_
  intro p hp
  refine ⟨?_, ?_, hp.2.2⟩
  · have h1 := hp.1.1
    rw [show 4 * (3 * j) = 3 * (4 * j) by ring]
    exact h1
  · have h2 := hp.2.1.1
    rw [show 6 * (3 * j) = 3 * (6 * j) by ring]
    exact h2

/-- **Exact sharp `↔` boundary on `Bl_r ℙ²` over `ℂ` in the anticanonical linear-system
model**: for `L = −K_B` and parameter `j`, the fixed-discriminant fibre over
`BlSection pts (4*j) × BlSection pts (6*j)` is finite if and only if `Δ₀` is not
`C lam * h ^ 6` for any `h` in `BlSection pts (2*j)`. -/
theorem scalarDisc_bl_boundary_iff_complex
    (r : ℕ) (pts : Fin r → Fin 3 → ℂ) (j : ℕ) (Δ₀ : MvPolynomial (Fin 3) ℂ)
    (hΔ₀ : Δ₀ ≠ 0) (hΔ : BlSection pts (12 * j) Δ₀) :
    Set.Finite {p : MvPolynomial (Fin 3) ℂ × MvPolynomial (Fin 3) ℂ |
      BlSection pts (4 * j) p.1 ∧ BlSection pts (6 * j) p.2 ∧
      weierstrassDiscriminant p.1 p.2 = Δ₀} ↔
    ∀ (lam : ℂ) (h : MvPolynomial (Fin 3) ℂ),
      BlSection pts (2 * j) h → Δ₀ ≠ MvPolynomial.C lam * h ^ 6 := by
  constructor
  · intro hfin lam h hh_bl hΔ_eq
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq lam (by decide : 0 < 6)
    let h' : MvPolynomial (Fin 3) ℂ := MvPolynomial.C c * h
    have hh'_pow6 : h' ^ 6 = Δ₀ := by
      rw [hΔ_eq]
      dsimp only [h']
      rw [mul_pow, ← map_pow, hc]
    have hh'_ne : h' ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 6 ≠ 0)] at hh'_pow6
      exact hΔ₀ hh'_pow6.symm
    have hh'_bl : BlSection pts (2 * j) h' := by
      constructor
      · exact hh_bl.1.C_mul c
      · intro i
        exact vanishesAtPoint_C_mul (pts i) c (hh_bl.2 i)
    obtain ⟨u, v, huv, _, _, hnoniso⟩ :=
      scalarDisc_i0star_infinite_family_complex 1 one_ne_zero
    have huvC : ∀ m : ℕ,
        (4 : MvPolynomial (Fin 3) ℂ) * (MvPolynomial.C (u m)) ^ 3 +
          (27 : MvPolynomial (Fin 3) ℂ) * (MvPolynomial.C (v m)) ^ 2 = 1 := by
      intro m
      have hm := congrArg (MvPolynomial.C (σ := Fin 3)) (huv m)
      simpa only [map_add, map_mul, map_pow, map_ofNat, map_one] using hm
    let S := {p : MvPolynomial (Fin 3) ℂ × MvPolynomial (Fin 3) ℂ |
      BlSection pts (4 * j) p.1 ∧ BlSection pts (6 * j) p.2 ∧
      weierstrassDiscriminant p.1 p.2 = Δ₀}
    have hmem : ∀ m : ℕ, (MvPolynomial.C (u m) * h' ^ 2, MvPolynomial.C (v m) * h' ^ 3) ∈ S := by
      intro m
      refine ⟨?_, ?_, ?_⟩
      · constructor
        · rw [show 3 * (4 * j) = 3 * (2 * j) * 2 by ring]
          exact (hh'_bl.1.pow 2).C_mul (u m)
        · intro i
          have hv := vanishesAtPoint_pow (pts i) (hh'_bl.2 i) 2
          rw [show 2 * (2 * j) = 4 * j by ring] at hv
          exact vanishesAtPoint_C_mul (pts i) (u m) hv
      · constructor
        · rw [show 3 * (6 * j) = 3 * (2 * j) * 3 by ring]
          exact (hh'_bl.1.pow 3).C_mul (v m)
        · intro i
          have hv := vanishesAtPoint_pow (pts i) (hh'_bl.2 i) 3
          rw [show 3 * (2 * j) = 6 * j by ring] at hv
          exact vanishesAtPoint_C_mul (pts i) (v m) hv
      · exact (scalarDisc_i0star_family_disc h' (MvPolynomial.C (u m)) (MvPolynomial.C (v m))
          (huvC m)).trans hh'_pow6
    let emb : ℕ → S := fun m =>
      ⟨(MvPolynomial.C (u m) * h' ^ 2, MvPolynomial.C (v m) * h' ^ 3), hmem m⟩
    have hemb_inj : Function.Injective emb := by
      intro m₁ m₂ h
      by_contra hne
      have hp := congrArg Subtype.val h
      have hf : MvPolynomial.C (u m₁) * h' ^ 2 = MvPolynomial.C (u m₂) * h' ^ 2 :=
        congrArg Prod.fst hp
      have hg : MvPolynomial.C (v m₁) * h' ^ 3 = MvPolynomial.C (v m₂) * h' ^ 3 :=
        congrArg Prod.snd hp
      have huC := mul_right_cancel₀ (pow_ne_zero 2 hh'_ne) hf
      have hvC := mul_right_cancel₀ (pow_ne_zero 3 hh'_ne) hg
      have hu : u m₁ = u m₂ := MvPolynomial.C_injective _ _ huC
      have hv : v m₁ = v m₂ := MvPolynomial.C_injective _ _ hvC
      apply hnoniso m₁ m₂ hne 1
      simpa using And.intro hu hv
    have : Finite S := hfin.to_subtype
    have : Finite ℕ := Finite.of_injective emb hemb_inj
    exact not_finite ℕ
  · exact scalarDisc_bl_fiber_finite r pts j Δ₀ hΔ₀ hΔ

/-- **Literal CY3 boundary on `Bl_r ℙ²` (`j = 1`, `L = −K_B`) over `ℂ`**: `f` homogeneous of
degree `12` vanishing to order `≥ 4` at the centres, `g` degree `18` mult `≥ 6`, `Δ₀`
degree `36` mult `≥ 12`, sixth roots `h` degree `6` mult `≥ 2`. -/
theorem scalarDisc_bl_cy3_boundary_iff_complex
    (r : ℕ) (pts : Fin r → Fin 3 → ℂ) (Δ₀ : MvPolynomial (Fin 3) ℂ)
    (hΔ₀ : Δ₀ ≠ 0) (hΔ : BlSection pts 12 Δ₀) :
    Set.Finite {p : MvPolynomial (Fin 3) ℂ × MvPolynomial (Fin 3) ℂ |
      BlSection pts 4 p.1 ∧ BlSection pts 6 p.2 ∧
      weierstrassDiscriminant p.1 p.2 = Δ₀} ↔
    ∀ (lam : ℂ) (h : MvPolynomial (Fin 3) ℂ),
      BlSection pts 2 h → Δ₀ ≠ MvPolynomial.C lam * h ^ 6 := by
  have hΔ' : BlSection pts (12 * 1) Δ₀ := by
    rw [show (12 : ℕ) * 1 = 12 by ring]
    exact hΔ
  have th := scalarDisc_bl_boundary_iff_complex r pts 1 Δ₀ hΔ₀ hΔ'
  simp only [show (4 : ℕ) * 1 = 4 by ring, show (6 : ℕ) * 1 = 6 by ring,
    show (2 : ℕ) * 1 = 2 by ring] at th
  exact th

/-- For a `DelPezzoFamily` with `1 ≤ r` and anticanonical self-intersection `9 − r`
(as for `.Bl1` through `.Bl8` with `r = 1, …, 8`), `1 ≤ r ≤ 8` holds. (For `.P2`, `K_B² = 9`
corresponds to `r = 0`, hence `1 ≤ r` is a necessary hypothesis.) -/
theorem delPezzoFamily_bl_anticanonicalDeg_bounds (F : DelPezzoFamily) (r : ℕ)
    (hr1 : 1 ≤ r) (hr : F.anticanonicalDeg = 9 - (r : ℤ)) : 1 ≤ r ∧ r ≤ 8 := by
  refine ⟨hr1, ?_⟩
  have h1 : (1 : ℤ) ≤ 9 - (r : ℤ) := by rw [← hr]; exact F.anticanonicalDeg_bounds.1
  have hrZ : (r : ℤ) ≤ 8 := by omega
  exact_mod_cast hrZ

/-- **Del Pezzo `Bl_r` (`r = 1, …, 8`, `K_B² = 9 − r`) scalar-discriminant boundary** in the
linear-system model: for `F : DelPezzoFamily` with `1 ≤ r` and `F.anticanonicalDeg = 9 − r`
(so automatically `r ≤ 8`), blown-up centres `pts`, and `Δ₀` in `BlSection pts (12*j)`,
the anticanonical Weierstrass fibre has the exact `Δ₀ ≠ C lam * h ^ 6` finite boundary.
For `F = .Bl1` … `.Bl8` and `r = 1` … `8`, the hypotheses `hr1` and `hr` are discharged by
`decide`, `rfl` or `norm_num`. -/
theorem scalarDisc_bl_delPezzo_boundary_iff_complex
    (F : DelPezzoFamily) (r : ℕ) (hr1 : 1 ≤ r) (hr : F.anticanonicalDeg = 9 - (r : ℤ))
    (pts : Fin r → Fin 3 → ℂ) (j : ℕ) (Δ₀ : MvPolynomial (Fin 3) ℂ)
    (hΔ₀ : Δ₀ ≠ 0) (hΔ : BlSection pts (12 * j) Δ₀) :
    1 ≤ r ∧ r ≤ 8 ∧
    (Set.Finite {p : MvPolynomial (Fin 3) ℂ × MvPolynomial (Fin 3) ℂ |
        BlSection pts (4 * j) p.1 ∧ BlSection pts (6 * j) p.2 ∧
        weierstrassDiscriminant p.1 p.2 = Δ₀} ↔
      ∀ (lam : ℂ) (h : MvPolynomial (Fin 3) ℂ),
        BlSection pts (2 * j) h → Δ₀ ≠ MvPolynomial.C lam * h ^ 6) := by
  obtain ⟨h1, h2⟩ := delPezzoFamily_bl_anticanonicalDeg_bounds F r hr1 hr
  exact ⟨h1, h2, scalarDisc_bl_boundary_iff_complex r pts j Δ₀ hΔ₀ hΔ⟩

end BlConverse

end BirkarProblem6.StringTheory

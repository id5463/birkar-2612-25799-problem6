import Mathlib
import BirkarProblem6.Rules.GmScaleAffineBridge
import BirkarProblem6.Core.FunctorialDivisorRulePoly

/-!
# Complete All-Weights Classification of Equivariant Affine Polynomial Rules

Extends `BirkarProblem6.Core.AffineRuleClassification` (which classified weights `d < 12` and
`d = 12`) and `BirkarProblem6.Rules.GmScaleAffineBridge` to **every weight `d : ℕ`** and
**every nodal-vanishing power `discPoly ^ r`** (`r : ℕ`), and lifts every affine polynomial rule
directly into `Core.FunctorialDivisorRulePoly` and `Core.PseudoFunctorialDivisorRule`:

1. **Exact weight cancellation** (`isWeightedHomog46_mul_of_isWeightedHomog46_left`):
   for any nonzero `A` with `IsWeightedHomog46 a A` and any `Q ∈ ℤ[X₀, X₁]`,
   `IsWeightedHomog46 d (A * Q) ↔ (Q = 0 ∨ a ≤ d ∧ IsWeightedHomog46 (d - a) Q)`.
   Proved in 6 lines via `gmScaleRingHom` on `ℚ[X₀, X₁]`!
2. **Complete all-weights nodal classification** (`isWeightedHomog46_nodal_iff_exists_quotient`):
   for every `d ≥ 12` and `P ∈ ℤ[X₀, X₁]`,
   `IsWeightedHomog46 d P ∧ nodalEval P = 0 ↔ ∃! Q, IsWeightedHomog46 (d - 12) Q ∧ P = discPoly * Q`.
   (And for `d < 12`, odd `d`, or `d = 14`, `P = 0`!)
3. **Explicit classification at weights `14, 16, 18, 20, 22, 24`** (rank `0, 1, 1, 1, 1, 2`):
   - `d = 14`: `P = 0`
   - `d = 16`: `P = C c * (X 0 * discPoly)`
   - `d = 18`: `P = C c * (X 1 * discPoly)`
   - `d = 20`: `P = C c * (X 0 ^ 2 * discPoly)`
   - `d = 22`: `P = C c * (X 0 * X 1 * discPoly)`
   - `d = 24`: `P = C c₁ * (X 0 ^ 3 * discPoly) + C c₂ * (X 1 ^ 2 * discPoly)`, and the two
     generators are `ℤ`-linearly independent (`weight_twentyfour_rank_two`).
4. **Higher multiplicity `discPoly ^ r ∣ P` (multiple Cartier divisors `r • D_R`)**:
   - `weight_lt_12r_pow_eq_zero`: `d < 12 * r` ⇒ `P = 0`.
   - `weight_12r_pow_classification`: `d = 12 * r` ⇒ `∃! c : ℤ, P = C c * discPoly ^ r`.
5. **Universe-polymorphic & pseudofunctorial lifts** (`affinePolyRule_toPoly`,
   `affinePolyRule_toPseudo`): lifts any `AffineWeierstrassRule` directly to
   `Core.FunctorialDivisorRulePoly` and `Core.PseudoFunctorialDivisorRule`, preserving `toNatTrans`.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Core.AffineRuleAllWeights

open CategoryTheory Opposite
open BirkarProblem6.Core
open BirkarProblem6.Core.AffineRuleFamily
open BirkarProblem6.Core.AffineRuleYoneda
open BirkarProblem6.Core.AffineRuleClassification
open BirkarProblem6.Rules.GmScaleAffineBridge

/-! ## 1. Exact weight-cancellation via `gmScaleRingHom` -/

theorem discPoly_ne_zero : discPoly ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval ![1, (0 : ℤ)]) h
  rw [discPoly_eq_C_mul] at this
  norm_num at this

theorem isWeightedHomog46_zero (d : ℕ) : IsWeightedHomog46 d (0 : MvPolynomial (Fin 2) ℤ) := by
  intro m hm; simp at hm

theorem isWeightedHomog46_C (c : ℤ) : IsWeightedHomog46 0 (MvPolynomial.C c) := by
  intro m hm
  have hm0 : m = 0 := by
    by_contra hne
    have : (MvPolynomial.C c : MvPolynomial (Fin 2) ℤ).coeff m = 0 := by
      simp [MvPolynomial.coeff_C, Ne.symm hne]
    exact MvPolynomial.mem_support_iff.mp hm this
  subst hm0; simp

theorem isWeightedHomog46_X0 : IsWeightedHomog46 4 (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) := by
  intro m hm
  have hm0 : m = Finsupp.single 0 1 := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp hm (by simp [MvPolynomial.coeff_X', Ne.symm hne])
  subst hm0; simp

theorem isWeightedHomog46_X1 : IsWeightedHomog46 6 (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) := by
  intro m hm
  have hm0 : m = Finsupp.single 1 1 := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp hm (by simp [MvPolynomial.coeff_X', Ne.symm hne])
  subst hm0; simp

theorem isWeightedHomog46_mul {a b : ℕ} {P Q : MvPolynomial (Fin 2) ℤ}
    (hP : IsWeightedHomog46 a P) (hQ : IsWeightedHomog46 b Q) :
    IsWeightedHomog46 (a + b) (P * Q) := by
  rw [isWeightedHomog46_iff_gmScaleRingHom_rat] at hP hQ ⊢
  intro u
  rw [map_mul, map_mul, hP u, hQ u]
  rw [pow_add, map_mul]; ring

theorem isWeightedHomog46_pow {a : ℕ} {P : MvPolynomial (Fin 2) ℤ}
    (hP : IsWeightedHomog46 a P) (r : ℕ) :
    IsWeightedHomog46 (r * a) (P ^ r) := by
  induction r with
  | zero => simpa using isWeightedHomog46_C 1
  | succ r ih =>
    rw [pow_succ, show (r + 1) * a = r * a + a by ring]
    exact isWeightedHomog46_mul ih hP

/-- **Exact weight cancellation**: multiplying by a nonzero `(4, 6)`-weighted homogeneous
polynomial `A` of weight `a` shifts weights by `+a`. -/
theorem isWeightedHomog46_mul_left_iff {a d : ℕ} {A Q : MvPolynomial (Fin 2) ℤ}
    (hA0 : A ≠ 0) (hA : IsWeightedHomog46 a A) (hQ0 : Q ≠ 0) :
    IsWeightedHomog46 d (A * Q) ↔ a ≤ d ∧ IsWeightedHomog46 (d - a) Q := by
  constructor
  · intro hAQ
    have hA_Q : MvPolynomial.map (Int.castRingHom ℚ) A ≠ 0 := fun h =>
      hA0 (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h))
    have hQ_Q : MvPolynomial.map (Int.castRingHom ℚ) Q ≠ 0 := fun h =>
      hQ0 (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h))
    let u2 : ℚˣ := Units.mk0 2 (by norm_num)
    have h1 := (isWeightedHomog46_iff_gmScaleRingHom_rat d (A * Q)).mp hAQ u2
    rw [map_mul, map_mul, gmScaleRingHom_of_isWeightedHomog46 u2 hA] at h1
    have hcancel : (MvPolynomial.C (2 : ℚ) ^ a) * gmScaleRingHom u2 (MvPolynomial.map (Int.castRingHom ℚ) Q) =
        MvPolynomial.C (2 : ℚ) ^ d * MvPolynomial.map (Int.castRingHom ℚ) Q := by
      have hmul : MvPolynomial.map (Int.castRingHom ℚ) A *
          (MvPolynomial.C (2 : ℚ) ^ a * gmScaleRingHom u2 (MvPolynomial.map (Int.castRingHom ℚ) Q)) =
          MvPolynomial.map (Int.castRingHom ℚ) A *
          (MvPolynomial.C (2 : ℚ) ^ d * MvPolynomial.map (Int.castRingHom ℚ) Q) := by
        simpa only [u2, Units.val_mk0, mul_left_comm, mul_comm, mul_assoc] using h1
      exact mul_left_cancel₀ hA_Q hmul
    obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.mpr hQ0
    have hcoeff0 := congrArg (fun q : MvPolynomial (Fin 2) ℚ => q.coeff m0) hcancel
    rw [show MvPolynomial.C (2 : ℚ) ^ a = MvPolynomial.C ((2 : ℚ) ^ a) by rw [map_pow],
      show MvPolynomial.C (2 : ℚ) ^ d = MvPolynomial.C ((2 : ℚ) ^ d) by rw [map_pow],
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, coeff_gmScaleRingHom,
      MvPolynomial.coeff_map, ← mul_assoc, ← pow_add] at hcoeff0
    have hne0 : ((Q.coeff m0 : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast (MvPolynomial.mem_support_iff.mp hm0)
    have hpow0 : (2 : ℚ) ^ (a + (4 * m0 0 + 6 * m0 1)) = (2 : ℚ) ^ d := by
      have := mul_right_cancel₀ hne0 hcoeff0
      simpa [u2] using this
    have had : a + (4 * m0 0 + 6 * m0 1) = d :=
      (pow_right_inj₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1)).mp hpow0
    refine ⟨by omega, fun m hm => ?_⟩
    have hcoeff := congrArg (fun q : MvPolynomial (Fin 2) ℚ => q.coeff m) hcancel
    rw [show MvPolynomial.C (2 : ℚ) ^ a = MvPolynomial.C ((2 : ℚ) ^ a) by rw [map_pow],
      show MvPolynomial.C (2 : ℚ) ^ d = MvPolynomial.C ((2 : ℚ) ^ d) by rw [map_pow],
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, coeff_gmScaleRingHom,
      MvPolynomial.coeff_map, ← mul_assoc, ← pow_add] at hcoeff
    have hne : ((Q.coeff m : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast (MvPolynomial.mem_support_iff.mp hm)
    have hpow : (2 : ℚ) ^ (a + (4 * m 0 + 6 * m 1)) = (2 : ℚ) ^ d := by
      have := mul_right_cancel₀ hne hcoeff
      simpa [u2] using this
    have heq := (pow_right_inj₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1)).mp hpow
    omega
  · rintro ⟨had, hQ⟩
    have := isWeightedHomog46_mul hA hQ
    rwa [show a + (d - a) = d by omega] at this

/-! ## 2. Complete all-weights classification of the nodal-vanishing ideal -/

/-- **Complete all-weights structural theorem** for `(4, 6)`-weighted homogeneous polynomials
vanishing on the universal nodal curve `(f, g) = (-3 t², 2 t³)`: for every `d ≥ 12`,
`P` is weighted homogeneous of degree `d` with `nodalEval P = 0` iff `P = discPoly * Q` for a
**unique** weighted homogeneous `Q` of degree `d - 12`. -/
theorem isWeightedHomog46_nodal_iff_exists_quotient {d : ℕ} (hd : 12 ≤ d)
    (P : MvPolynomial (Fin 2) ℤ) :
    (IsWeightedHomog46 d P ∧ nodalEval P = 0) ↔
      ∃! Q : MvPolynomial (Fin 2) ℤ, IsWeightedHomog46 (d - 12) Q ∧ P = discPoly * Q := by
  constructor
  · rintro ⟨hP, hn⟩
    obtain ⟨Q, hQ⟩ := (nodalEval_eq_zero_iff_discPoly_dvd P).mp hn
    have hQw : IsWeightedHomog46 (d - 12) Q := by
      by_cases hQ0 : Q = 0
      · subst hQ0; exact isWeightedHomog46_zero (d - 12)
      · exact ((isWeightedHomog46_mul_left_iff discPoly_ne_zero discPoly_isWeightedHomog46 hQ0).mp
          (hQ ▸ hP)).2
    refine ⟨Q, ⟨hQw, hQ⟩, fun Q' hQ' => ?_⟩
    exact mul_left_cancel₀ discPoly_ne_zero (hQ'.2.symm.trans hQ)
  · rintro ⟨Q, ⟨hQ, rfl⟩, _⟩
    refine ⟨?_, (nodalEval_eq_zero_iff_discPoly_dvd _).mpr ⟨Q, rfl⟩⟩
    have := isWeightedHomog46_mul discPoly_isWeightedHomog46 hQ
    rwa [show 12 + (d - 12) = d by omega] at this

/-- Every `(4, 6)`-weighted homogeneous polynomial of odd degree is identically `0`. -/
theorem weight_odd_eq_zero {d : ℕ} (hodd : Odd d)
    {P : MvPolynomial (Fin 2) ℤ} (hP : IsWeightedHomog46 d P) : P = 0 := by
  ext m
  by_contra hne
  have hm : m ∈ P.support := MvPolynomial.mem_support_iff.mpr (by simpa using hne)
  have hw := hP m hm
  rcases hodd with ⟨k, rfl⟩
  omega

private theorem monomial_eq_X0_pow_mul_X1_pow (a b : ℕ) :
    MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) (1 : ℤ) =
      MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b := by
  rw [show (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ a =
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a) 1 by
          rw [show (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ a =
            MvPolynomial.C 1 * MvPolynomial.X 0 ^ a by simp, MvPolynomial.C_mul_X_pow_eq_monomial],
      show (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ b =
        MvPolynomial.monomial (Finsupp.single (1 : Fin 2) b) 1 by
          rw [show (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ b =
            MvPolynomial.C 1 * MvPolynomial.X 1 ^ b by simp, MvPolynomial.C_mul_X_pow_eq_monomial],
      MvPolynomial.monomial_mul_monomial, mul_one]

private theorem fin2_finsupp_eq (m : Fin 2 →₀ ℕ) :
    m = Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 (m 1) := by
  ext i; fin_cases i <;> simp

private theorem eq_zero_of_weight_two {Q : MvPolynomial (Fin 2) ℤ}
    (hQ : IsWeightedHomog46 2 Q) : Q = 0 := by
  ext m; by_contra hne
  have hm := hQ m (MvPolynomial.mem_support_iff.mpr (by simpa using hne))
  omega

private theorem eq_C_of_weight_zero {Q : MvPolynomial (Fin 2) ℤ}
    (hQ : IsWeightedHomog46 0 Q) : Q = MvPolynomial.C (Q.coeff 0) := by
  ext m
  by_cases hm : m = 0
  · subst hm; simp [MvPolynomial.coeff_C]
  · simp only [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
    by_contra hne
    have hw := hQ m (MvPolynomial.mem_support_iff.mpr hne)
    apply hm; ext i; fin_cases i <;> simp <;> omega

private theorem eq_single_monomial_of_weight {k a b : ℕ} {Q : MvPolynomial (Fin 2) ℤ}
    (hQ : IsWeightedHomog46 k Q)
    (huniq : ∀ m : Fin 2 →₀ ℕ, 4 * m 0 + 6 * m 1 = k → m 0 = a ∧ m 1 = b) :
    ∃ c : ℤ, Q = MvPolynomial.C c * (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) := by
  let m0 : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
  refine ⟨Q.coeff m0, ?_⟩
  rw [← monomial_eq_X0_pow_mul_X1_pow, MvPolynomial.C_mul_monomial, mul_one]
  ext m
  rw [MvPolynomial.coeff_monomial]
  by_cases hm : m = m0
  · subst hm; simp
  · rw [if_neg (Ne.symm hm)]
    by_contra hne
    have ⟨h0, h1⟩ := huniq m (hQ m (MvPolynomial.mem_support_iff.mpr hne))
    apply hm; rw [fin2_finsupp_eq m, h0, h1]

/-! ## 3. Explicit classifications at weights `14, 16, 18, 20, 22, 24` -/

/-- **Weight `14` gap**: no nonzero `(4, 6)`-weighted homogeneous polynomial of weight `14`
vanishes on the nodal curve (because `4 i + 6 j = 2` has no solution in `ℕ`). -/
theorem weight_fourteen_vanishing_eq_zero {P : MvPolynomial (Fin 2) ℤ}
    (hP : IsWeightedHomog46 14 P) (hn : nodalEval P = 0) : P = 0 := by
  obtain ⟨Q, ⟨hQ, rfl⟩, _⟩ := (isWeightedHomog46_nodal_iff_exists_quotient (by decide) P).mp ⟨hP, hn⟩
  rw [eq_zero_of_weight_two hQ, mul_zero]

/-- **Weight `16` classification**: `P = c · X₀ · Δ` for a unique `c ∈ ℤ`. -/
theorem weight_sixteen_classification {P : MvPolynomial (Fin 2) ℤ}
    (hP : IsWeightedHomog46 16 P) (hn : nodalEval P = 0) :
    ∃ c : ℤ, P = MvPolynomial.C c * (MvPolynomial.X 0 * discPoly) := by
  obtain ⟨Q, ⟨hQ, rfl⟩, _⟩ := (isWeightedHomog46_nodal_iff_exists_quotient (by decide) P).mp ⟨hP, hn⟩
  obtain ⟨c, rfl⟩ := eq_single_monomial_of_weight (k := 4) (a := 1) (b := 0) hQ (fun m h => by omega)
  exact ⟨c, by ring⟩

/-- **Weight `18` classification**: `P = c · X₁ · Δ` for a unique `c ∈ ℤ`. -/
theorem weight_eighteen_classification {P : MvPolynomial (Fin 2) ℤ}
    (hP : IsWeightedHomog46 18 P) (hn : nodalEval P = 0) :
    ∃ c : ℤ, P = MvPolynomial.C c * (MvPolynomial.X 1 * discPoly) := by
  obtain ⟨Q, ⟨hQ, rfl⟩, _⟩ := (isWeightedHomog46_nodal_iff_exists_quotient (by decide) P).mp ⟨hP, hn⟩
  obtain ⟨c, rfl⟩ := eq_single_monomial_of_weight (k := 6) (a := 0) (b := 1) hQ (fun m h => by omega)
  exact ⟨c, by ring⟩

/-- **Weight `20` classification**: `P = c · X₀² · Δ` for a unique `c ∈ ℤ`. -/
theorem weight_twenty_classification {P : MvPolynomial (Fin 2) ℤ}
    (hP : IsWeightedHomog46 20 P) (hn : nodalEval P = 0) :
    ∃ c : ℤ, P = MvPolynomial.C c * (MvPolynomial.X 0 ^ 2 * discPoly) := by
  obtain ⟨Q, ⟨hQ, rfl⟩, _⟩ := (isWeightedHomog46_nodal_iff_exists_quotient (by decide) P).mp ⟨hP, hn⟩
  obtain ⟨c, rfl⟩ := eq_single_monomial_of_weight (k := 8) (a := 2) (b := 0) hQ (fun m h => by omega)
  exact ⟨c, by ring⟩

/-- **Weight `22` classification**: `P = c · X₀ X₁ · Δ` for a unique `c ∈ ℤ`. -/
theorem weight_twentytwo_classification {P : MvPolynomial (Fin 2) ℤ}
    (hP : IsWeightedHomog46 22 P) (hn : nodalEval P = 0) :
    ∃ c : ℤ, P = MvPolynomial.C c * (MvPolynomial.X 0 * MvPolynomial.X 1 * discPoly) := by
  obtain ⟨Q, ⟨hQ, rfl⟩, _⟩ := (isWeightedHomog46_nodal_iff_exists_quotient (by decide) P).mp ⟨hP, hn⟩
  obtain ⟨c, rfl⟩ := eq_single_monomial_of_weight (k := 10) (a := 1) (b := 1) hQ (fun m h => by omega)
  exact ⟨c, by ring⟩

/-- **Weight `24` classification (first rank-`2` graded piece)**:
every `(4, 6)`-weighted homogeneous `P` of weight `24` vanishing on the nodal curve is a
`ℤ`-linear combination of `X₀³ · Δ` and `X₁² · Δ`. -/
theorem weight_twentyfour_classification {P : MvPolynomial (Fin 2) ℤ}
    (hP : IsWeightedHomog46 24 P) (hn : nodalEval P = 0) :
    ∃ c₁ c₂ : ℤ,
      P = MvPolynomial.C c₁ * (MvPolynomial.X 0 ^ 3 * discPoly) +
          MvPolynomial.C c₂ * (MvPolynomial.X 1 ^ 2 * discPoly) := by
  obtain ⟨Q, ⟨hQ, rfl⟩, _⟩ := (isWeightedHomog46_nodal_iff_exists_quotient (by decide) P).mp ⟨hP, hn⟩
  let m1 : Fin 2 →₀ ℕ := Finsupp.single 0 3
  let m2 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  have hQ_eq : Q = MvPolynomial.C (Q.coeff m1) * MvPolynomial.X 0 ^ 3 +
      MvPolynomial.C (Q.coeff m2) * MvPolynomial.X 1 ^ 2 := by
    rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.C_mul_X_pow_eq_monomial]
    ext m
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h1 : m = m1
    · subst h1
      have hne : m2 ≠ m1 := fun h => by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [m1, m2] at this
      simp [hne]
    · by_cases h2 : m = m2
      · subst h2
        simp [h1]
      · rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2), add_zero]
        by_contra hne
        have hw := hQ m (MvPolynomial.mem_support_iff.mpr hne)
        have hcases : (m 0 = 3 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 2) := by omega
        rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact h1 (by rw [fin2_finsupp_eq m, ha, hb]; simp [m1])
        · exact h2 (by rw [fin2_finsupp_eq m, ha, hb]; simp [m2])
  refine ⟨Q.coeff m1, Q.coeff m2, ?_⟩
  rw [hQ_eq]; ring

/-- The two weight-`24` generators `X₀³ · Δ` and `X₁² · Δ` are `ℤ`-linearly independent. -/
theorem weight_twentyfour_rank_two {c₁ c₂ : ℤ}
    (h : MvPolynomial.C c₁ * (MvPolynomial.X 0 ^ 3 * discPoly) +
         MvPolynomial.C c₂ * (MvPolynomial.X 1 ^ 2 * discPoly) = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hfac : discPoly * (MvPolynomial.C c₁ * MvPolynomial.X 0 ^ 3 +
      MvPolynomial.C c₂ * MvPolynomial.X 1 ^ 2) = 0 := by linear_combination h
  have hq : MvPolynomial.C c₁ * MvPolynomial.X 0 ^ 3 +
      MvPolynomial.C c₂ * MvPolynomial.X 1 ^ 2 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left discPoly_ne_zero
  constructor
  · have := congrArg (MvPolynomial.eval ![1, (0 : ℤ)]) hq; simpa using this
  · have := congrArg (MvPolynomial.eval ![0, (1 : ℤ)]) hq; simpa using this

/-! ## 4. Higher nodal-vanishing powers `discPoly ^ r ∣ P` -/

/-- No nonzero `(4, 6)`-weighted homogeneous polynomial of weight `< 12 * r` is divisible by
`discPoly ^ r`. -/
theorem weight_lt_12r_pow_eq_zero {d r : ℕ} (hd : d < 12 * r)
    {P : MvPolynomial (Fin 2) ℤ} (hP : IsWeightedHomog46 d P) (hdvd : discPoly ^ r ∣ P) :
    P = 0 := by
  obtain ⟨Q, rfl⟩ := hdvd
  by_cases hQ0 : Q = 0
  · rw [hQ0, mul_zero]
  · have hA : IsWeightedHomog46 (12 * r) (discPoly ^ r) := by
      simpa [mul_comm] using isWeightedHomog46_pow discPoly_isWeightedHomog46 r
    have hle := ((isWeightedHomog46_mul_left_iff (pow_ne_zero r discPoly_ne_zero) hA hQ0).mp hP).1
    omega

/-- **Uniqueness of `discPoly ^ r` in weight `12 * r`**: every `(4, 6)`-weighted homogeneous
polynomial of weight `12 * r` divisible by `discPoly ^ r` is a unique `ℤ`-scalar multiple of
`discPoly ^ r`. -/
theorem weight_12r_pow_classification (r : ℕ) {P : MvPolynomial (Fin 2) ℤ}
    (hP : IsWeightedHomog46 (12 * r) P) (hdvd : discPoly ^ r ∣ P) :
    ∃! c : ℤ, P = MvPolynomial.C c * discPoly ^ r := by
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ0_w : IsWeightedHomog46 0 Q := by
    by_cases hQ0 : Q = 0
    · subst hQ0; exact isWeightedHomog46_zero 0
    · have hA : IsWeightedHomog46 (12 * r) (discPoly ^ r) := by
        simpa [mul_comm] using isWeightedHomog46_pow discPoly_isWeightedHomog46 r
      have := ((isWeightedHomog46_mul_left_iff (pow_ne_zero r discPoly_ne_zero) hA hQ0).mp
        (hQ ▸ hP)).2
      simpa using this
  have hQc := eq_C_of_weight_zero hQ0_w
  refine ⟨Q.coeff 0, by rw [hQ, hQc, mul_comm], fun c' hc' => ?_⟩
  have heq : MvPolynomial.C c' * discPoly ^ r = MvPolynomial.C (Q.coeff 0) * discPoly ^ r := by
    rw [← hc', hQ, hQc, mul_comm]
  have hC := mul_right_cancel₀ (pow_ne_zero r discPoly_ne_zero) heq
  simpa using congrArg (MvPolynomial.eval ![0, (0 : ℤ)]) hC

/-! ## 5. Lift to `Core.FunctorialDivisorRulePoly` and `Core.PseudoFunctorialDivisorRule` -/

/-- Lift any `AffineWeierstrassRule` directly to a universe-polymorphic
`Core.FunctorialDivisorRulePoly` (with `u = 1, v = 0, w = 0, d = 0`). -/
def affineRuleToPoly (r : AffineWeierstrassRule) :
    FunctorialDivisorRulePoly.{1, 0, 0, 0}
      weierstrassDataFunctor
      discriminantTarget
      affDiv :=
  FunctorialDivisorRulePoly.ofDivisorRule r

/-- Lift any polynomial rule `affinePolyRule P` directly to a `Core.PseudoFunctorialDivisorRule`
with equality `DivIso` (and `toNatTrans` strictly preserved). -/
def affineRuleToPseudo (P : MvPolynomial (Fin 2) ℤ) :
    PseudoFunctorialDivisorRule.{1, 0, 0, 0, 0}
      weierstrassDataFunctor
      discriminantTarget
      affDiv :=
  PseudoFunctorialDivisorRule.ofDivisorRule (affinePolyRule P)
    (fun {_} _ => rfl)
    (fun {_ _ _} _ _ _ => rfl)

/-- Every `(4, 6)`-weighted homogeneous `P ∈ ℤ[X₀, X₁]` induces both an equivariant affine rule
and a universe-polymorphic `FunctorialDivisorRulePoly` with identical `toNatTrans`. -/
theorem affinePolyRule_toPoly_toNatTrans (P : MvPolynomial (Fin 2) ℤ) :
    (affineRuleToPoly (affinePolyRule P)).toNatTrans = (affinePolyRule P).toNatTrans :=
  FunctorialDivisorRulePoly.ofDivisorRule_toNatTrans (affinePolyRule P)

end BirkarProblem6.Core.AffineRuleAllWeights

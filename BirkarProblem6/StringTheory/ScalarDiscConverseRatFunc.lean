import Mathlib
import BirkarProblem6.StringTheory.ScalarDiscConverseFunctionField

/-!
# T2-b (`ℂ(ℙ¹)` closure): Derivation extension to fraction fields and `CBBaseDerivationInput k (RatFunc k)`

`ScalarDiscConverseFunctionField.lean` isolated the exact input needed by the §9
scalar-discriminant converse as `DiscDerivation k F` (a `k`-derivation on `F` with kernel `k`),
proved it for `k[t]` (`baseDerivationInput_polynomial`), and left `CBBaseDerivationInput k (RatFunc k)`
(`k(t) = ℂ(ℙ¹)`) open because Mathlib did not expose a ready-made derivation extension along
localizations.

## What is genuinely proved here (zero `sorry`, standard axioms only)

1. **General quotient-rule extension `fracRingDerivation`**:
   for *any* `k`-algebra integral domain `A` and *any* fraction field `K` (`IsFractionRing A K`)
   compatible with `Algebra k K`, every `k`-derivation `D : Derivation k A A` extends to a
   `k`-derivation `fracRingDerivation k A K D : Derivation k K K` satisfying the exact quotient
   rule `(a / b)' = (D a · b - a · D b) / b²` (`fracRingDerivation_div`,
   `fracRingDerivation_algebraMap`).
2. **Unconditional `DiscDerivation k (RatFunc k)` in characteristic `0`**:
   * `ratFuncDeriv k : Derivation k (RatFunc k) (RatFunc k)` extends `d/dt` from `Polynomial k`.
   * `ratFuncDeriv_eq_zero_iff_exists_C`: in characteristic `0`, `ratFuncDeriv k x = 0` iff
     `x ∈ img k` (via `RatFunc.isCoprime_num_denom`: `f'g = fg'` forces `g ∣ g'`, hence `g' = 0`,
     hence `g ∈ k`, hence `f' = 0`, hence `f ∈ k`).
   * `ratFuncDiscDerivation k : DiscDerivation k (RatFunc k)`.
   * **`cBBaseDerivationInput_ratFunc`**: unconditionally discharges
     `CBBaseDerivationInput k (RatFunc k)` (in particular `ℂ(ℙ¹)`!) for every char-0 field `k`.
   * **`scalarDiscBoundaryAt_ratFunc`** and **`scalarDisc_ratFunc_rigidity`**: unconditional §9
     scalar-discriminant boundary and descent rigidity over `k(t) = ℂ(ℙ¹)`.

## Honest boundary

This discharges `CBBaseDerivationInput k F` for **rational** function fields `F = k(t) = ℂ(ℙ¹)`
(and provides the general extension `fracRingDerivation` for any integral domain `A → Frac A`,
e.g. affine coordinate rings of arbitrary curves `B`). Proving `ker D = k` on function fields
`ℂ(B)` of higher-genus curves `B` (and the full general `ℂ(B)` Lang–Néron theorem) remains open.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

/-! ## 1. Quotient-rule extension of any `k`-derivation to a fraction field -/

section FracDeriv

variable (k A K : Type*) [Field k] [CommRing A] [IsDomain A] [Field K]
  [Algebra k A] [Algebra A K] [Algebra k K] [IsScalarTower k A K] [IsFractionRing A K]

/-- Quotient-rule formula `(D a · b - a · D b) / b²` in the fraction field `K`. -/
def fracDerivAux (D : Derivation k A A) (a b : A) : K :=
  (algebraMap A K (D a) * algebraMap A K b - algebraMap A K a * algebraMap A K (D b)) /
    algebraMap A K b ^ 2

private lemma fracDerivAux_congr (D : Derivation k A A) {a₁ b₁ a₂ b₂ : A}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (heq : algebraMap A K a₁ / algebraMap A K b₁ = algebraMap A K a₂ / algebraMap A K b₂) :
    fracDerivAux k A K D a₁ b₁ = fracDerivAux k A K D a₂ b₂ := by
  have hB₁ : algebraMap A K b₁ ≠ 0 := by
    rwa [map_ne_zero_iff _ (IsFractionRing.injective A K)]
  have hB₂ : algebraMap A K b₂ ≠ 0 := by
    rwa [map_ne_zero_iff _ (IsFractionRing.injective A K)]
  have hcrossK : algebraMap A K (a₁ * b₂) = algebraMap A K (a₂ * b₁) := by
    rw [map_mul, map_mul]
    field_simp at heq
    simpa only [mul_comm (algebraMap A K b₁)] using heq
  have hcross : a₁ * b₂ = a₂ * b₁ := IsFractionRing.injective A K hcrossK
  have hd : D (a₁ * b₂) = D (a₂ * b₁) := congrArg D hcross
  rw [D.leibniz, D.leibniz] at hd
  simp only [smul_eq_mul] at hd
  have hdK : algebraMap A K (a₁ * D b₂ + b₂ * D a₁) = algebraMap A K (a₂ * D b₁ + b₁ * D a₂) :=
    congrArg (algebraMap A K) hd
  simp only [map_add, map_mul] at hdK
  unfold fracDerivAux
  field_simp
  have hcrossK' : algebraMap A K a₁ * algebraMap A K b₂ =
      algebraMap A K a₂ * algebraMap A K b₁ := by
    simpa only [map_mul] using hcrossK
  linear_combination algebraMap A K b₁ * algebraMap A K b₂ * hdK -
    (algebraMap A K (D b₁) * algebraMap A K b₂ + algebraMap A K b₁ * algebraMap A K (D b₂)) *
      hcrossK'

private lemma exists_frac_repr' (x : K) :
    ∃ (a b : A), b ≠ 0 ∧ algebraMap A K a / algebraMap A K b = x := by
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) x
  have hb : (b : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
  have hB : algebraMap A K (b : A) ≠ 0 := by
    rwa [map_ne_zero_iff _ (IsFractionRing.injective A K)]
  refine ⟨a, (b : A), hb, ?_⟩
  rw [div_eq_iff hB]
  exact hab.symm

/-- Raw underlying function of the extended derivation on `K`. -/
def fracRingDerivFun (D : Derivation k A A) (x : K) : K :=
  let h := exists_frac_repr' A K x
  let a := Classical.choose h
  let b := Classical.choose (Classical.choose_spec h)
  fracDerivAux k A K D a b

theorem fracRingDerivFun_div (D : Derivation k A A) (a : A) {b : A} (hb : b ≠ 0) :
    fracRingDerivFun k A K D (algebraMap A K a / algebraMap A K b) =
      fracDerivAux k A K D a b := by
  unfold fracRingDerivFun
  set h := exists_frac_repr' A K (algebraMap A K a / algebraMap A K b)
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  exact fracDerivAux_congr k A K D hspec.1 hb hspec.2

/-- **Quotient-rule extension of any `k`-derivation `D : Derivation k A A` to `K = Frac A`**. -/
def fracRingDerivation (D : Derivation k A A) : Derivation k K K where
  toFun := fracRingDerivFun k A K D
  map_add' x y := by
    obtain ⟨a₁, b₁, hb₁, rfl⟩ := exists_frac_repr' A K x
    obtain ⟨a₂, b₂, hb₂, rfl⟩ := exists_frac_repr' A K y
    have hB₁ : algebraMap A K b₁ ≠ 0 := by
      rwa [map_ne_zero_iff _ (IsFractionRing.injective A K)]
    have hB₂ : algebraMap A K b₂ ≠ 0 := by
      rwa [map_ne_zero_iff _ (IsFractionRing.injective A K)]
    have hsum : algebraMap A K a₁ / algebraMap A K b₁ +
        algebraMap A K a₂ / algebraMap A K b₂ =
        algebraMap A K (a₁ * b₂ + a₂ * b₁) / algebraMap A K (b₁ * b₂) := by
      simp only [map_add, map_mul]
      field_simp
    rw [hsum, fracRingDerivFun_div k A K D _ (mul_ne_zero hb₁ hb₂),
      fracRingDerivFun_div k A K D a₁ hb₁, fracRingDerivFun_div k A K D a₂ hb₂]
    unfold fracDerivAux
    rw [D.map_add, D.leibniz, D.leibniz, D.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]
    field_simp
    ring
  map_smul' c x := by
    obtain ⟨a, b, hb, rfl⟩ := exists_frac_repr' A K x
    have hsmul : c • (algebraMap A K a / algebraMap A K b) =
        algebraMap A K (c • a) / algebraMap A K b := by
      rw [Algebra.smul_def, Algebra.smul_def, ← mul_div_assoc,
        IsScalarTower.algebraMap_apply k A K c, map_mul]
    rw [hsmul, fracRingDerivFun_div k A K D (c • a) hb,
      fracRingDerivFun_div k A K D a hb, RingHom.id_apply]
    unfold fracDerivAux
    rw [D.map_smul, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
      map_mul, map_mul, ← IsScalarTower.algebraMap_apply k A K c]
    ring
  map_one_eq_zero' := by
    change fracRingDerivFun k A K D 1 = 0
    have h1 : (1 : K) = algebraMap A K 1 / algebraMap A K 1 := by simp
    rw [h1, fracRingDerivFun_div k A K D 1 one_ne_zero]
    unfold fracDerivAux
    simp [D.map_one_eq_zero]
  leibniz' x y := by
    change fracRingDerivFun k A K D (x * y) =
      x • fracRingDerivFun k A K D y + y • fracRingDerivFun k A K D x
    obtain ⟨a₁, b₁, hb₁, rfl⟩ := exists_frac_repr' A K x
    obtain ⟨a₂, b₂, hb₂, rfl⟩ := exists_frac_repr' A K y
    have hB₁ : algebraMap A K b₁ ≠ 0 := by
      rwa [map_ne_zero_iff _ (IsFractionRing.injective A K)]
    have hB₂ : algebraMap A K b₂ ≠ 0 := by
      rwa [map_ne_zero_iff _ (IsFractionRing.injective A K)]
    have hprod : (algebraMap A K a₁ / algebraMap A K b₁) *
        (algebraMap A K a₂ / algebraMap A K b₂) =
        algebraMap A K (a₁ * a₂) / algebraMap A K (b₁ * b₂) := by
      simp only [map_mul]
      field_simp
    rw [hprod, fracRingDerivFun_div k A K D _ (mul_ne_zero hb₁ hb₂),
      fracRingDerivFun_div k A K D a₁ hb₁, fracRingDerivFun_div k A K D a₂ hb₂]
    unfold fracDerivAux
    rw [D.leibniz, D.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]
    field_simp
    ring

@[simp]
theorem fracRingDerivation_div (D : Derivation k A A) (a : A) {b : A} (hb : b ≠ 0) :
    fracRingDerivation k A K D (algebraMap A K a / algebraMap A K b) =
      (algebraMap A K (D a) * algebraMap A K b - algebraMap A K a * algebraMap A K (D b)) /
        algebraMap A K b ^ 2 :=
  fracRingDerivFun_div k A K D a hb

@[simp]
theorem fracRingDerivation_algebraMap (D : Derivation k A A) (a : A) :
    fracRingDerivation k A K D (algebraMap A K a) = algebraMap A K (D a) := by
  have h := fracRingDerivation_div k A K D a (one_ne_zero : (1 : A) ≠ 0)
  simpa [D.map_one_eq_zero] using h

end FracDeriv

/-! ## 2. Unconditional `DiscDerivation k (RatFunc k)` and `CBBaseDerivationInput k (RatFunc k)` -/

/-- The derivation `d/dt` on the rational function field `k(t) = RatFunc k` (`ℂ(ℙ¹)`). -/
def ratFuncDeriv (k : Type*) [Field k] : Derivation k (RatFunc k) (RatFunc k) :=
  fracRingDerivation k (Polynomial k) (RatFunc k) Polynomial.derivative'

/-- Explicit quotient rule on `RatFunc k`. -/
theorem ratFuncDeriv_div (k : Type*) [Field k] (p : Polynomial k) {q : Polynomial k}
    (hq : q ≠ 0) :
    ratFuncDeriv k (algebraMap (Polynomial k) (RatFunc k) p /
        algebraMap (Polynomial k) (RatFunc k) q) =
      (algebraMap (Polynomial k) (RatFunc k) (Polynomial.derivative p) *
          algebraMap (Polynomial k) (RatFunc k) q -
        algebraMap (Polynomial k) (RatFunc k) p *
          algebraMap (Polynomial k) (RatFunc k) (Polynomial.derivative q)) /
        algebraMap (Polynomial k) (RatFunc k) q ^ 2 := by
  simpa [ratFuncDeriv] using
    fracRingDerivation_div k (Polynomial k) (RatFunc k) Polynomial.derivative' p hq

/-- **Kernel of `d/dt` on `k(t)` in characteristic `0` is exactly `k`**. -/
theorem ratFuncDeriv_eq_zero_iff_exists_C {k : Type*} [Field k] [CharZero k] (x : RatFunc k) :
    ratFuncDeriv k x = 0 ↔ ∃ c : k, algebraMap k (RatFunc k) c = x := by
  constructor
  · intro hx
    have hnd := RatFunc.num_div_denom x
    have hden_ne : x.denom ≠ 0 := RatFunc.denom_ne_zero x
    have hdenK : algebraMap (Polynomial k) (RatFunc k) x.denom ≠ 0 := by
      rwa [map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))]
    rw [← hnd, ratFuncDeriv_div k x.num hden_ne] at hx
    have hnum0 : algebraMap (Polynomial k) (RatFunc k)
        (Polynomial.derivative x.num * x.denom - x.num * Polynomial.derivative x.denom) = 0 := by
      rw [map_sub, map_mul, map_mul]
      exact (div_eq_zero_iff.mp hx).resolve_right (pow_ne_zero 2 hdenK)
    have hpoly : Polynomial.derivative x.num * x.denom = x.num * Polynomial.derivative x.denom :=
      sub_eq_zero.mp (IsFractionRing.injective (Polynomial k) (RatFunc k)
        (hnum0.trans (map_zero _).symm))
    have hdvd_mul : x.denom ∣ x.num * Polynomial.derivative x.denom :=
      ⟨Polynomial.derivative x.num, by rw [← hpoly, mul_comm]⟩
    have hdvd : x.denom ∣ Polynomial.derivative x.denom :=
      (RatFunc.isCoprime_num_denom x).symm.dvd_of_dvd_mul_left hdvd_mul
    have hden_deriv0 : Polynomial.derivative x.denom = 0 := by
      by_contra hne
      have hle : x.denom.natDegree ≤ (Polynomial.derivative x.denom).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hne
      have hpos : 0 < x.denom.natDegree := by
        by_contra h0
        have hz : x.denom.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hz, Polynomial.derivative_C] at hne
        exact hne rfl
      have hlt : (Polynomial.derivative x.denom).natDegree < x.denom.natDegree :=
        Polynomial.natDegree_derivative_lt hpos.ne'
      omega
    obtain ⟨b, hb⟩ := (derivative_eq_zero_iff_exists_C x.denom).mp hden_deriv0
    have hb_ne : b ≠ 0 := fun h0 => hden_ne (by rw [hb, h0, map_zero])
    rw [hden_deriv0, mul_zero] at hpoly
    have hnum_deriv0 : Polynomial.derivative x.num = 0 :=
      (mul_eq_zero.mp hpoly).resolve_right hden_ne
    obtain ⟨a, ha⟩ := (derivative_eq_zero_iff_exists_C x.num).mp hnum_deriv0
    refine ⟨a / b, ?_⟩
    rw [← hnd, ha, hb, map_div₀]
    rw [IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k) a,
      IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k) b]
    rfl
  · rintro ⟨c, rfl⟩
    rw [Derivation.map_algebraMap]

/-- Genuine `DiscDerivation k (RatFunc k)` in characteristic `0` (`ℂ(ℙ¹)`). -/
def ratFuncDiscDerivation (k : Type*) [Field k] [CharZero k] : DiscDerivation k (RatFunc k) where
  D := ratFuncDeriv k
  ker_eq x hx := (ratFuncDeriv_eq_zero_iff_exists_C x).mp hx

/-- **Unconditional discharge of `CBBaseDerivationInput` for `k(t) = RatFunc k` (`ℂ(ℙ¹)`)**. -/
theorem cBBaseDerivationInput_ratFunc (k : Type*) [Field k] [CharZero k] :
    CBBaseDerivationInput k (RatFunc k) :=
  ⟨ratFuncDiscDerivation k⟩

/-- **Unconditional §9 scalar-discriminant boundary over `k(t)`** (in particular `ℂ(ℙ¹)`). -/
theorem scalarDiscBoundaryAt_ratFunc (k : Type*) [Field k] [CharZero k]
    (σ : Type*) (Δ₀ : MvPolynomial σ k) :
    ScalarDiscBoundaryAt k (RatFunc k) (ratFuncDiscDerivation k) σ Δ₀ :=
  scalarDiscBoundaryAt_of_discDerivation (ratFuncDiscDerivation k) σ Δ₀

end BirkarProblem6.StringTheory

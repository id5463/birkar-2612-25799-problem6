import Mathlib
import BirkarProblem6.StringTheory.WeierstrassHigherDim

/-!
# Singular Locus of the Explicit Elliptic CY3 over `ℙ²`

Closes item 3 of *Exact Scope & Next Open Deep Targets* in
`docs/WeierstrassHigherDim.md` §5 for the concrete model
`explicit_cy3_over_P2` (`f = b₀¹² + b₁¹² + b₂¹²`, `g = b₀¹⁸ + b₁¹⁸ + b₂¹⁸`):

**the affine singular locus of the Weierstrass threefold
`X : y² - x³ - f(b) x - g(b) = 0` is exactly the origin `(0, 0, 0, 0, 0)`.**

The argument has three steps, each a theorem below:

1. `pderiv_weierstrassDiscriminant_cy3`: the closed-form base derivative
   `∂ᵢ Δ = 36 · bᵢ¹¹ · (4 f² + 27 g bᵢ⁶)` for `Δ = 4 f³ + 27 g²`.
2. `eval_cy3_critical_eq_zero`: the core proposition — if `b ≠ 0` and
   `∂ᵢ Δ(b) = 0` for all `i`, then `f(b) = 0` and `g(b) = 0`.
3. `explicit_cy3_singular_iff`: combining (2) with the two singularity criteria of
   `WeierstrassHigherDim.lean` (`weierstrass_nodal_singular_iff_disc_singular` and
   `weierstrass_additive_singular_iff_dg_zero`) gives that `X` is Jacobian-singular
   at a point of `X` **iff** the point is the origin.
-/

namespace BirkarProblem6.StringTheory

open MvPolynomial

/-- The base polynomial `f = b₀¹² + b₁¹² + b₂¹²` of the explicit elliptic CY3 over `ℙ²`. -/
noncomputable def cy3F : MvPolynomial (Fin 3) ℂ := X 0 ^ 12 + X 1 ^ 12 + X 2 ^ 12

/-- The base polynomial `g = b₀¹⁸ + b₁¹⁸ + b₂¹⁸` of the explicit elliptic CY3 over `ℙ²`. -/
noncomputable def cy3G : MvPolynomial (Fin 3) ℂ := X 0 ^ 18 + X 1 ^ 18 + X 2 ^ 18

/-! ## 1. Closed-form derivatives -/

/-- Partial derivative of a single monomial `X j ^ (m + 1)`. -/
private theorem pderiv_X_pow_cy3 (i j : Fin 3) (m : ℕ) :
    pderiv i (X j ^ (m + 1) : MvPolynomial (Fin 3) ℂ) =
      if j = i then ((m + 1 : ℕ) : MvPolynomial (Fin 3) ℂ) * X j ^ m else 0 := by
  induction m with
  | zero =>
    by_cases hji : j = i
    · subst hji; simp [pderiv_X]
    · simp [pderiv_X, hji]
  | succ r ih =>
    rw [pow_succ, Derivation.leibniz, ih, pderiv_X]
    by_cases hji : j = i
    · subst hji; simp [smul_eq_mul]; ring
    · simp [hji]

/-- `∂ᵢ f = 12 bᵢ¹¹` for `f = Σ bᵢ¹²`. -/
theorem pderiv_cy3F (i : Fin 3) :
    pderiv i cy3F = (12 : MvPolynomial (Fin 3) ℂ) * X i ^ 11 := by
  simp only [cy3F]
  rw [map_add, map_add, pderiv_X_pow_cy3 i 0 11, pderiv_X_pow_cy3 i 1 11,
    pderiv_X_pow_cy3 i 2 11]
  fin_cases i <;> simp

/-- `∂ᵢ g = 18 bᵢ¹⁷` for `g = Σ bᵢ¹⁸`. -/
theorem pderiv_cy3G (i : Fin 3) :
    pderiv i cy3G = (18 : MvPolynomial (Fin 3) ℂ) * X i ^ 17 := by
  simp only [cy3G]
  rw [map_add, map_add, pderiv_X_pow_cy3 i 0 17, pderiv_X_pow_cy3 i 1 17,
    pderiv_X_pow_cy3 i 2 17]
  fin_cases i <;> simp

/-- **Closed-form base derivative of the discriminant**:
`∂ᵢ Δ = 36 · bᵢ¹¹ · (4 f² + 27 g bᵢ⁶)` for `Δ = 4 f³ + 27 g²`. -/
theorem pderiv_weierstrassDiscriminant_cy3 (i : Fin 3) :
    pderiv i (weierstrassDiscriminant cy3F cy3G) =
      (36 : MvPolynomial (Fin 3) ℂ) * X i ^ 11 * (4 * cy3F ^ 2 + 27 * cy3G * X i ^ 6) := by
  rw [pderiv_weierstrassDiscriminant, pderiv_cy3F, pderiv_cy3G]
  ring

/-! ## 2. The critical locus of `Δ` is contained in `{f = g = 0}` -/

/-- **Core proposition.**  Away from the origin, a critical point of
`Δ = 4 f³ + 27 g²` (all base partial derivatives zero) must satisfy
`f = 0` and `g = 0`. -/
theorem eval_cy3_critical_eq_zero (b : Fin 3 → ℂ) (hb : b ≠ 0)
    (hcrit : ∀ i : Fin 3, eval b (pderiv i (weierstrassDiscriminant cy3F cy3G)) = 0) :
    eval b cy3F = 0 ∧ eval b cy3G = 0 := by
  classical
  -- The set `S` of nonzero coordinates.
  set S : Finset (Fin 3) := Finset.univ.filter (fun i => b i ≠ 0) with hS
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hS0
    apply hb
    funext i
    have hi : i ∉ S := by rw [hS0]; simp
    simpa [hS] using hi
  have hScard1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hScard3 : S.card ≤ 3 := by
    simpa using Finset.card_le_univ S
  -- (2) at every `i ∈ S`.
  have hlocal : ∀ i ∈ S, 4 * eval b cy3F ^ 2 + 27 * eval b cy3G * (b i) ^ 6 = 0 := by
    intro i hi
    have hbi : b i ≠ 0 := by
      simpa [hS] using hi
    have h := hcrit i
    rw [pderiv_weierstrassDiscriminant_cy3 i] at h
    simp only [map_mul, map_pow, map_add, map_ofNat, eval_X] at h
    have hmul : (36 : ℂ) * (b i) ^ 11 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 11 hbi)
    exact (mul_eq_zero.mp h).resolve_left hmul
  -- Case `g = 0` is immediate.
  by_cases hg0 : eval b cy3G = 0
  · obtain ⟨i, hi⟩ := hSne
    have h := hlocal i hi
    rw [hg0] at h
    simp only [mul_zero, zero_mul, add_zero] at h
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    have hsq : eval b cy3F ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left h4
    exact ⟨sq_eq_zero_iff.mp hsq, hg0⟩
  -- Case `g ≠ 0`: all `b i ^ 6` (`i ∈ S`) agree.
  · exfalso
    have hsame : ∀ i ∈ S, ∀ j ∈ S, (b i) ^ 6 = (b j) ^ 6 := by
      intro i hi j hj
      have hi' := hlocal i hi
      have hj' := hlocal j hj
      have hEq : 27 * eval b cy3G * (b i) ^ 6 = 27 * eval b cy3G * (b j) ^ 6 := by
        linear_combination hi' - hj'
      have h27 : (27 : ℂ) * eval b cy3G ≠ 0 :=
        mul_ne_zero (by norm_num) hg0
      exact mul_left_cancel₀ h27 hEq
    obtain ⟨i₀, hi₀⟩ := hSne
    set C : ℂ := (b i₀) ^ 6 with hCdef
    have hC : ∀ i ∈ S, (b i) ^ 6 = C := fun i hi => hsame i hi i₀ hi₀
    have hCne : C ≠ 0 := by
      have hbi : b i₀ ≠ 0 := by simpa [hS] using hi₀
      rw [hCdef]
      exact pow_ne_zero 6 hbi
    -- `f(b) = k C²` and `g(b) = k C³` with `k = |S|`.
    have hfval : eval b cy3F = (S.card : ℂ) * C ^ 2 := by
      have hsumF : eval b cy3F = ∑ i : Fin 3, (b i) ^ 12 := by
        rw [Fin.sum_univ_three]
        simp [cy3F]
      rw [hsumF, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => b i ≠ 0)]
      rw [show Finset.univ.filter (fun i : Fin 3 => b i ≠ 0) = S from hS.symm]
      have hzero :
          ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => ¬ b i ≠ 0), (b i) ^ 12 = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hbi : b i = 0 := by
          have := (Finset.mem_filter.mp hi).2
          simpa using this
        simp [hbi]
      rw [hzero, add_zero]
      have hterm : ∀ i ∈ S, (b i) ^ 12 = C ^ 2 := by
        intro i hi
        rw [show (b i) ^ 12 = ((b i) ^ 6) ^ 2 by ring, hC i hi]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hgval : eval b cy3G = (S.card : ℂ) * C ^ 3 := by
      have hsumG : eval b cy3G = ∑ i : Fin 3, (b i) ^ 18 := by
        rw [Fin.sum_univ_three]
        simp [cy3G]
      rw [hsumG, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => b i ≠ 0)]
      rw [show Finset.univ.filter (fun i : Fin 3 => b i ≠ 0) = S from hS.symm]
      have hzero :
          ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => ¬ b i ≠ 0), (b i) ^ 18 = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hbi : b i = 0 := by
          have := (Finset.mem_filter.mp hi).2
          simpa using this
        simp [hbi]
      rw [hzero, add_zero]
      have hterm : ∀ i ∈ S, (b i) ^ 18 = C ^ 3 := by
        intro i hi
        rw [show (b i) ^ 18 = ((b i) ^ 6) ^ 3 by ring, hC i hi]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    -- Substituting into (2) at `i₀` gives `k C⁴ (4k + 27) = 0`.
    have hfinal := hlocal i₀ hi₀
    rw [hfval, hgval, hC i₀ hi₀] at hfinal
    have hk : (S.card : ℂ) ≠ 0 := by
      have : S.card ≠ 0 := by omega
      exact_mod_cast this
    have h47 : 4 * (S.card : ℂ) + 27 ≠ 0 := by
      have hc : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
      rcases hc with h1 | h2 | h3
      · rw [h1]; norm_num
      · rw [h2]; norm_num
      · rw [h3]; norm_num
    have hzero : (S.card : ℂ) * C ^ 4 * (4 * (S.card : ℂ) + 27) = 0 := by
      linear_combination hfinal
    exact mul_ne_zero (mul_ne_zero hk (pow_ne_zero 4 hCne)) h47 hzero

/-! ## 3. The singular locus is the origin -/

/-- **Main theorem.**  For `f = b₀¹² + b₁¹² + b₂¹²`, `g = b₀¹⁸ + b₁¹⁸ + b₂¹⁸` and
`P = weierstrassTotalEq f g = y² - x³ - f(b) x - g(b)`, a point `(x₀, y₀, b)` with
`P(x₀, y₀, b) = 0` is Jacobian-singular **iff** it is the origin. -/
theorem explicit_cy3_singular_iff (x₀ y₀ : ℂ) (b : Fin 3 → ℂ)
    (hP : eval (Fin.cons x₀ (Fin.cons y₀ b)) (weierstrassTotalEq cy3F cy3G) = 0) :
    (∀ j : Fin 5, eval (Fin.cons x₀ (Fin.cons y₀ b))
        (pderiv j (weierstrassTotalEq cy3F cy3G)) = 0) ↔
      (x₀ = 0 ∧ y₀ = 0 ∧ b = 0) := by
  by_cases hf0 : eval b cy3F = 0
  · -- Additive / cuspidal locus: `f(b) = 0`.
    have hadd := weierstrass_additive_singular_iff_dg_zero (k := ℂ)
      (by norm_num : (2 : ℂ) ≠ 0) (by norm_num : (3 : ℂ) ≠ 0)
      cy3F cy3G x₀ y₀ b hP hf0
    dsimp only at hadd
    rw [hadd]
    constructor
    · rintro ⟨hx, hy, _, hdg⟩
      refine ⟨hx, hy, ?_⟩
      funext i
      have hi := hdg i
      rw [pderiv_cy3G i] at hi
      simp only [map_mul, map_pow, map_ofNat, eval_X] at hi
      exact (pow_eq_zero_iff (by norm_num)).mp
        ((mul_eq_zero.mp hi).resolve_left (by norm_num : (18 : ℂ) ≠ 0))
    · rintro ⟨hx, hy, hb⟩
      refine ⟨hx, hy, ?_, ?_⟩
      · rw [hb]; simp [cy3G]
      · intro i
        rw [hb, pderiv_cy3G i]
        simp
  · -- Nodal locus: `f(b) ≠ 0`.
    have hnodal := weierstrass_nodal_singular_iff_disc_singular (k := ℂ)
      (by norm_num : (2 : ℂ) ≠ 0) (by norm_num : (3 : ℂ) ≠ 0)
      cy3F cy3G x₀ y₀ b hP hf0
    dsimp only at hnodal
    rw [hnodal]
    have hbne : b ≠ 0 := by
      intro hb0
      exact hf0 (by rw [hb0]; simp [cy3F])
    constructor
    · rintro ⟨_, _, _, hcrit⟩
      exact absurd (eval_cy3_critical_eq_zero b hbne hcrit).1 hf0
    · rintro ⟨_, _, hb⟩
      exact absurd (by rw [hb]; simp [cy3F]) hf0

end BirkarProblem6.StringTheory

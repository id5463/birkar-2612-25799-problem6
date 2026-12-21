import Mathlib
import BirkarProblem6.StringTheory.Weierstrass7Brane
import BirkarProblem6.StringTheory.WeierstrassHigherDim

/-!
# All-Dimension Fermat Weierstrass CY `d`-Folds & Tangent `II* + II*` CY3 Family

Zero-deviation formalization of two higher-dimensional F-theory Weierstrass
constructions over `Weierstrass7Brane` and `WeierstrassHigherDim`:

1. **All-dimension Fermat-type elliptic CY `d`-fold over `ℙ^n_ℂ` (ALL `n : ℕ`, `d = n + 1`)**:
   - `fermatF n := ∑ i : Fin (n + 1), X i ^ (4 * (n + 1))`
   - `fermatG n := ∑ i : Fin (n + 1), X i ^ (6 * (n + 1))`
   - Exact homogeneity degrees `4 * (n + 1)`, `6 * (n + 1)`, and `12 * (n + 1)` for `Δ`.
   - Non-degeneracy: `eval (Pi.single 0 1) Δ = 31 ≠ 0`.
   - Closed-form base derivatives `pderiv i (fermatF n)`, `pderiv i (fermatG n)`,
     and `pderiv i Δ = 12*(n+1) * X i^(4*(n+1)-1) * (4*f^2 + 27*g*X i^(2*(n+1)))`.
   - `fermat_critical_eq_zero`: away from `b = 0`, `∀ i, ∂_i Δ(b) = 0 → f(b) = 0 ∧ g(b) = 0`.
   - `fermat_affine_singular_iff`: on `weierstrassTotalEq (fermatF n) (fermatG n) = 0`,
     all Jacobian partials vanish iff `x₀ = 0 ∧ y₀ = 0 ∧ b = 0`.
   - Projective fiber at infinity `weierstrassHomPoly`: unique point `[0 : 1 : 0]` on `z = 0`,
     and smoothness on the `y = 1` chart at `(x, z) = (0, 0)` over every `b : Fin (n + 1) → ℂ`
     (both fiberwise via `weierstrass_section_smooth` and on the total space).
   - Polarization volume `((12*c)^(n+1) - (12*c - 1)^(n+1)) * (n+1)^n > 0` for all `n : ℕ`
     and `c > 1/12`, with exact specializations for `n = 1` (K3), `n = 2` (CY3), `n = 3` (CY4).
   - Headline theorem `fermat_weierstrass_cy_over_Pn_smooth`.

2. **Infinite `m`-parameter tangent `II* + II*` CY3 family (`g_m = s⁵ t⁵ (s + t^m)`, `f = 0`)**:
   - `tangentIIstarG (m : ℕ) := X 0 ^ 5 * X 1 ^ 5 * (X 0 + X 1 ^ m)`.
   - Weighted homogeneity of `weierstrassTotalEq 0 (tangentIIstarG m)` of degree `6*(6*m+5)`
     and of `Δ_m` of degree `72*m+60` under `![2*(6*m+5), 3*(6*m+5), 6*m, 6]`.
   - Exact Reid discrepancy `a(E_w, X_m) = 1`, `a(E_w, X_m, t · π^* Δ_m) = 1 - (72*m+60)*t`,
     forcing `t < 1/(72*m+60)` (no uniform positive lower bound across `m ≥ 1`).
   - Explicit two-chart crepant base blow-up for all `m ≥ 1`:
     Chart 1 `(s, t) ↦ (s₁ t₁, t₁)` sends `g_m ↦ t₁^6 * g_{m-1}` (and total-space rescaling),
     Chart 2 `(s, t) ↦ (s₁, t₁ s₁)` sends `g_m ↦ s₁^6 * (s₁^5 * t₁^5 * (1 + s₁^{m-1} * t₁^m))`.
   - Explicit `m = 0` crepant descent for `s^5 t^k` (`k ∈ {5, 4, 3, 2, 1}`),
     plus general `(a, b) ↦ (a, a+b-6) / (a+b-6, b)` crepant step for `a + b ≥ 6` and `g_0` charts.
   - Global `ℙ²_ℂ` witness `explicit_cy3_P2_tangent_m7`:
     `f = 0`, `g = s⁵ t⁵ (s u⁶ + t⁷) (s + t + u)` of degree `18`, `Δ` of degree `36`,
     `Δ(1, 1, 1) = 972 ≠ 0`, zero `(4, 6)`-curve (both `¬(X i ^ 6 ∣ g)` and full
     `∀ p, ¬ IsUnit p → ¬(p ^ 6 ∣ g)` via UFD prime factorization), exact minimal total degrees
     `11, 11, 5 < 12` at `[0:0:1], [1:0:0], [0:1:0]`, and at `[0:0:1]` exact minimal weighted
     order `282` for `g(s, t, 1)` under `![94, 141, 42, 6]` with `a = 1`, `w(Δ) = 564`,
     and `a(E_w, X, t · π^* Δ) = 1 - 564 * t`.
-/

namespace BirkarProblem6.StringTheory

open MvPolynomial

/-! ## Helper: Minimal Weighted Degree Predicate -/

/-- Every monomial in `p.support` has `w`-weight at least `d`. -/
def HasMinWeight {σ R : Type*} [CommSemiring R] (w : σ → ℕ)
    (p : MvPolynomial σ R) (d : ℕ) : Prop :=
  ∀ m ∈ p.support, d ≤ Finsupp.weight w m

theorem HasMinWeight.of_isWeightedHomogeneous {σ R : Type*} [CommSemiring R]
    {w : σ → ℕ} {p : MvPolynomial σ R} {d : ℕ}
    (hp : IsWeightedHomogeneous w p d) : HasMinWeight w p d := by
  intro m hm
  exact le_of_eq (hp (mem_support_iff.mp hm)).symm

theorem HasMinWeight.mono {σ R : Type*} [CommSemiring R]
    {w : σ → ℕ} {p : MvPolynomial σ R} {d₁ d₂ : ℕ}
    (hle : d₁ ≤ d₂) (hp : HasMinWeight w p d₂) : HasMinWeight w p d₁ :=
  fun m hm => le_trans hle (hp m hm)

theorem HasMinWeight.add {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    {w : σ → ℕ} {p q : MvPolynomial σ R} {d : ℕ}
    (hp : HasMinWeight w p d) (hq : HasMinWeight w q d) :
    HasMinWeight w (p + q) d := by
  intro m hm
  rcases Finset.mem_union.mp (support_add hm) with h | h
  · exact hp m h
  · exact hq m h

theorem HasMinWeight.sub {σ R : Type*} [CommRing R] [DecidableEq σ]
    {w : σ → ℕ} {p q : MvPolynomial σ R} {d : ℕ}
    (hp : HasMinWeight w p d) (hq : HasMinWeight w q d) :
    HasMinWeight w (p - q) d := by
  intro m hm
  rcases Finset.mem_union.mp (support_sub _ _ _ hm) with h | h
  · exact hp m h
  · exact hq m h

theorem HasMinWeight.mul {σ R : Type*} [CommSemiring R]
    {w : σ → ℕ} {p q : MvPolynomial σ R} {d₁ d₂ : ℕ}
    (hp : HasMinWeight w p d₁) (hq : HasMinWeight w q d₂) :
    HasMinWeight w (p * q) (d₁ + d₂) := by
  intro m hm
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul p q hm)
  rw [map_add]
  exact add_le_add (hp a ha) (hq b hb)

theorem HasMinWeight.pow {σ R : Type*} [CommSemiring R]
    {w : σ → ℕ} {p : MvPolynomial σ R} {d : ℕ}
    (hp : HasMinWeight w p d) (k : ℕ) :
    HasMinWeight w (p ^ k) (k * d) := by
  induction k with
  | zero =>
    simpa using HasMinWeight.of_isWeightedHomogeneous (isWeightedHomogeneous_one R w)
  | succ k ih =>
    rw [pow_succ, show (k + 1) * d = k * d + d by ring]
    exact ih.mul hp

theorem HasMinWeight.C_mul {σ R : Type*} [CommSemiring R]
    {w : σ → ℕ} {p : MvPolynomial σ R} {d : ℕ}
    (c : R) (hp : HasMinWeight w p d) : HasMinWeight w (C c * p) d := by
  simpa using (HasMinWeight.of_isWeightedHomogeneous (isWeightedHomogeneous_C w c)).mul hp

theorem HasMinWeight.coeff_eq_zero_of_lt {σ R : Type*} [CommSemiring R]
    {w : σ → ℕ} {p : MvPolynomial σ R} {d : ℕ}
    (hp : HasMinWeight w p d) {m : σ →₀ ℕ} (hlt : Finsupp.weight w m < d) :
    p.coeff m = 0 := by
  by_contra hne
  have := hp m (mem_support_iff.mpr hne)
  omega

/-- Partial derivative of `X j ^ (k + 1)` over any commutative ring and `Fin m`. -/
private theorem pderiv_X_pow_fin {R : Type*} [CommRing R] {m : ℕ}
    (i j : Fin m) (k : ℕ) :
    pderiv i (X j ^ (k + 1) : MvPolynomial (Fin m) R) =
      if j = i then ((k + 1 : ℕ) : MvPolynomial (Fin m) R) * X j ^ k else 0 := by
  induction k with
  | zero =>
    by_cases hji : j = i
    · subst hji; simp [pderiv_X]
    · simp [pderiv_X, hji]
  | succ r ih =>
    rw [pow_succ, Derivation.leibniz, ih, pderiv_X]
    by_cases hji : j = i
    · subst hji; simp [smul_eq_mul]; ring
    · simp [hji]

/-! ## 1. All-Dimension Fermat-Type Elliptic CY `d`-Fold over `ℙ^n_ℂ` (`d = n + 1`) -/

section FermatAllDim

/-- Fermat section `f_n = ∑_{i=0}^n b_i^{4(n+1)} ∈ H⁰(ℙ^n_ℂ, O(4(n+1)))`. -/
noncomputable def fermatF (n : ℕ) : MvPolynomial (Fin (n + 1)) ℂ :=
  ∑ i : Fin (n + 1), (X i : MvPolynomial (Fin (n + 1)) ℂ) ^ (4 * (n + 1))

/-- Fermat section `g_n = ∑_{i=0}^n b_i^{6(n+1)} ∈ H⁰(ℙ^n_ℂ, O(6(n+1)))`. -/
noncomputable def fermatG (n : ℕ) : MvPolynomial (Fin (n + 1)) ℂ :=
  ∑ i : Fin (n + 1), (X i : MvPolynomial (Fin (n + 1)) ℂ) ^ (6 * (n + 1))

/-- `fermatF n` is homogeneous of degree `4 * (n + 1)`. -/
theorem isHomogeneous_fermatF (n : ℕ) :
    IsHomogeneous (fermatF n) (4 * (n + 1)) := by
  unfold fermatF
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (isHomogeneous_X ℂ i).pow (4 * (n + 1))

/-- `fermatG n` is homogeneous of degree `6 * (n + 1)`. -/
theorem isHomogeneous_fermatG (n : ℕ) :
    IsHomogeneous (fermatG n) (6 * (n + 1)) := by
  unfold fermatG
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (isHomogeneous_X ℂ i).pow (6 * (n + 1))

/-- The discriminant `Δ_n = 4 f_n^3 + 27 g_n^2` is homogeneous of degree `12 * (n + 1)`. -/
theorem isHomogeneous_fermatDiscriminant (n : ℕ) :
    IsHomogeneous (weierstrassDiscriminant (fermatF n) (fermatG n)) (12 * (n + 1)) := by
  unfold weierstrassDiscriminant
  have h1 : IsHomogeneous (4 * fermatF n ^ 3) (12 * (n + 1)) := by
    have h4 : (4 : MvPolynomial (Fin (n + 1)) ℂ) = C 4 := (map_ofNat C 4).symm
    rw [h4]
    simpa [show 4 * (n + 1) * 3 = 12 * (n + 1) by ring] using
      (isHomogeneous_C _ (4 : ℂ)).mul ((isHomogeneous_fermatF n).pow 3)
  have h2 : IsHomogeneous (27 * fermatG n ^ 2) (12 * (n + 1)) := by
    have h27 : (27 : MvPolynomial (Fin (n + 1)) ℂ) = C 27 := (map_ofNat C 27).symm
    rw [h27]
    simpa [show 6 * (n + 1) * 2 = 12 * (n + 1) by ring] using
      (isHomogeneous_C _ (27 : ℂ)).mul ((isHomogeneous_fermatG n).pow 2)
  exact h1.add h2

/-- Evaluation of `fermatF n` at `b` equals `∑ i, b i ^ (4 * (n + 1))`. -/
theorem eval_fermatF (n : ℕ) (b : Fin (n + 1) → ℂ) :
    eval b (fermatF n) = ∑ i : Fin (n + 1), (b i) ^ (4 * (n + 1)) := by
  simp [fermatF, map_sum, map_pow]

/-- Evaluation of `fermatG n` at `b` equals `∑ i, b i ^ (6 * (n + 1))`. -/
theorem eval_fermatG (n : ℕ) (b : Fin (n + 1) → ℂ) :
    eval b (fermatG n) = ∑ i : Fin (n + 1), (b i) ^ (6 * (n + 1)) := by
  simp [fermatG, map_sum, map_pow]

/-- Non-degeneracy: `Δ_n(1, 0, …, 0) = 31 ≠ 0` for every `n : ℕ`, so the Fermat
Weierstrass family defines a genuine elliptic fibration (smooth over `[1 : 0 : … : 0]`). -/
theorem fermatDiscriminant_eval_e0 (n : ℕ) :
    eval (Pi.single (0 : Fin (n + 1)) (1 : ℂ))
      (weierstrassDiscriminant (fermatF n) (fermatG n)) = 31 := by
  have hf : eval (Pi.single (0 : Fin (n + 1)) (1 : ℂ)) (fermatF n) = 1 := by
    rw [eval_fermatF]
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi, show 4 * (n + 1) ≠ 0 by omega]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hg : eval (Pi.single (0 : Fin (n + 1)) (1 : ℂ)) (fermatG n) = 1 := by
    rw [eval_fermatG]
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi, show 6 * (n + 1) ≠ 0 by omega]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [weierstrassDiscriminant, map_add, map_mul, map_pow, map_ofNat, hf, hg]
  norm_num

/-- Closed-form derivative `∂_i (fermatF n) = 4(n+1) * X_i^{4(n+1) - 1}`. -/
theorem pderiv_fermatF (n : ℕ) (i : Fin (n + 1)) :
    pderiv i (fermatF n) =
      ((4 * (n + 1) : ℕ) : MvPolynomial (Fin (n + 1)) ℂ) * X i ^ (4 * (n + 1) - 1) := by
  unfold fermatF
  rw [map_sum]
  rw [Finset.sum_eq_single i]
  · have hexp : 4 * (n + 1) = (4 * (n + 1) - 1) + 1 := by omega
    rw [hexp, pderiv_X_pow_fin i i (4 * (n + 1) - 1)]
    simp
  · intro j _ hji
    have hexp : 4 * (n + 1) = (4 * (n + 1) - 1) + 1 := by omega
    rw [hexp, pderiv_X_pow_fin i j (4 * (n + 1) - 1)]
    simp [hji]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Closed-form derivative `∂_i (fermatG n) = 6(n+1) * X_i^{6(n+1) - 1}`. -/
theorem pderiv_fermatG (n : ℕ) (i : Fin (n + 1)) :
    pderiv i (fermatG n) =
      ((6 * (n + 1) : ℕ) : MvPolynomial (Fin (n + 1)) ℂ) * X i ^ (6 * (n + 1) - 1) := by
  unfold fermatG
  rw [map_sum]
  rw [Finset.sum_eq_single i]
  · have hexp : 6 * (n + 1) = (6 * (n + 1) - 1) + 1 := by omega
    rw [hexp, pderiv_X_pow_fin i i (6 * (n + 1) - 1)]
    simp
  · intro j _ hji
    have hexp : 6 * (n + 1) = (6 * (n + 1) - 1) + 1 := by omega
    rw [hexp, pderiv_X_pow_fin i j (6 * (n + 1) - 1)]
    simp [hji]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Closed-form derivative of the discriminant for all `n : ℕ`:
`∂_i Δ_n = 12(n+1) * X_i^{4(n+1)-1} * (4 f_n^2 + 27 g_n * X_i^{2(n+1)})`. -/
theorem pderiv_fermatDiscriminant (n : ℕ) (i : Fin (n + 1)) :
    pderiv i (weierstrassDiscriminant (fermatF n) (fermatG n)) =
      ((12 * (n + 1) : ℕ) : MvPolynomial (Fin (n + 1)) ℂ) *
        X i ^ (4 * (n + 1) - 1) *
        (4 * fermatF n ^ 2 + 27 * fermatG n * X i ^ (2 * (n + 1))) := by
  rw [pderiv_weierstrassDiscriminant, pderiv_fermatF, pderiv_fermatG]
  have hpow :
      (X i : MvPolynomial (Fin (n + 1)) ℂ) ^ (6 * (n + 1) - 1) =
        X i ^ (4 * (n + 1) - 1) * X i ^ (2 * (n + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  push_cast
  ring

/-- Both `{fermatF n = 0}` and `{fermatG n = 0}` are smooth on `ℙ^n_ℂ`:
away from `b = 0`, neither `df_n` nor `dg_n` vanishes identically. -/
theorem fermat_base_sections_smooth (n : ℕ) (b : Fin (n + 1) → ℂ) (hb : b ≠ 0) :
    (∃ i : Fin (n + 1), eval b (pderiv i (fermatF n)) ≠ 0) ∧
    (∃ i : Fin (n + 1), eval b (pderiv i (fermatG n)) ≠ 0) := by
  have hne : ∃ i : Fin (n + 1), b i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hb (funext hall)
  obtain ⟨i, hi⟩ := hne
  constructor
  · refine ⟨i, ?_⟩
    rw [pderiv_fermatF]
    simp only [map_mul, map_pow, map_natCast, eval_X]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hi)
  · refine ⟨i, ?_⟩
    rw [pderiv_fermatG]
    simp only [map_mul, map_pow, map_natCast, eval_X]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hi)

/-- **Core all-dimension critical-locus theorem**: for every `n : ℕ` and every
`b ∈ ℂ^{n+1} \ {0}`, if `∂_i Δ_n(b) = 0` for all `i : Fin (n + 1)`, then
`f_n(b) = 0` and `g_n(b) = 0`. -/
theorem fermat_critical_eq_zero (n : ℕ) (b : Fin (n + 1) → ℂ) (hb : b ≠ 0)
    (hcrit : ∀ i : Fin (n + 1),
      eval b (pderiv i (weierstrassDiscriminant (fermatF n) (fermatG n))) = 0) :
    eval b (fermatF n) = 0 ∧ eval b (fermatG n) = 0 := by
  classical
  set S : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => b i ≠ 0) with hS
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hS0
    apply hb
    funext i
    have hi : i ∉ S := by rw [hS0]; simp
    simpa [hS] using hi
  have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hlocal : ∀ i ∈ S,
      4 * eval b (fermatF n) ^ 2 + 27 * eval b (fermatG n) * (b i) ^ (2 * (n + 1)) = 0 := by
    intro i hi
    have hbi : b i ≠ 0 := by simpa [hS] using hi
    have h := hcrit i
    rw [pderiv_fermatDiscriminant n i] at h
    simp only [map_mul, map_pow, map_add, map_natCast, map_ofNat, eval_X] at h
    have hmul : ((12 * (n + 1) : ℕ) : ℂ) * (b i) ^ (4 * (n + 1) - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hbi)
    exact (mul_eq_zero.mp h).resolve_left hmul
  by_cases hg0 : eval b (fermatG n) = 0
  · obtain ⟨i, hi⟩ := hSne
    have h := hlocal i hi
    rw [hg0] at h
    simp only [mul_zero, zero_mul, add_zero] at h
    have hsq : eval b (fermatF n) ^ 2 = 0 :=
      (mul_eq_zero.mp h).resolve_left (by norm_num : (4 : ℂ) ≠ 0)
    exact ⟨sq_eq_zero_iff.mp hsq, hg0⟩
  · exfalso
    have hsame : ∀ i ∈ S, ∀ j ∈ S, (b i) ^ (2 * (n + 1)) = (b j) ^ (2 * (n + 1)) := by
      intro i hi j hj
      have hi' := hlocal i hi
      have hj' := hlocal j hj
      have hEq :
          27 * eval b (fermatG n) * (b i) ^ (2 * (n + 1)) =
          27 * eval b (fermatG n) * (b j) ^ (2 * (n + 1)) := by
        linear_combination hi' - hj'
      have h27 : (27 : ℂ) * eval b (fermatG n) ≠ 0 := mul_ne_zero (by norm_num) hg0
      exact mul_left_cancel₀ h27 hEq
    obtain ⟨i₀, hi₀⟩ := hSne
    set u : ℂ := (b i₀) ^ (2 * (n + 1)) with hu_def
    have hu : ∀ i ∈ S, (b i) ^ (2 * (n + 1)) = u := fun i hi => hsame i hi i₀ hi₀
    have hu_ne : u ≠ 0 := by
      have hbi : b i₀ ≠ 0 := by simpa [hS] using hi₀
      rw [hu_def]
      exact pow_ne_zero _ hbi
    have hfval : eval b (fermatF n) = (S.card : ℂ) * u ^ 2 := by
      rw [eval_fermatF, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => b i ≠ 0)]
      rw [show Finset.univ.filter (fun i : Fin (n + 1) => b i ≠ 0) = S from hS.symm]
      have hzero :
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬ b i ≠ 0),
            (b i) ^ (4 * (n + 1)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hbi : b i = 0 := by simpa using (Finset.mem_filter.mp hi).2
        simp [hbi, show 4 * (n + 1) ≠ 0 by omega]
      rw [hzero, add_zero]
      have hterm : ∀ i ∈ S, (b i) ^ (4 * (n + 1)) = u ^ 2 := by
        intro i hi
        rw [show (b i) ^ (4 * (n + 1)) = ((b i) ^ (2 * (n + 1))) ^ 2 by rw [← pow_mul]; congr 1; ring,
          hu i hi]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hgval : eval b (fermatG n) = (S.card : ℂ) * u ^ 3 := by
      rw [eval_fermatG, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => b i ≠ 0)]
      rw [show Finset.univ.filter (fun i : Fin (n + 1) => b i ≠ 0) = S from hS.symm]
      have hzero :
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬ b i ≠ 0),
            (b i) ^ (6 * (n + 1)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hbi : b i = 0 := by simpa using (Finset.mem_filter.mp hi).2
        simp [hbi, show 6 * (n + 1) ≠ 0 by omega]
      rw [hzero, add_zero]
      have hterm : ∀ i ∈ S, (b i) ^ (6 * (n + 1)) = u ^ 3 := by
        intro i hi
        rw [show (b i) ^ (6 * (n + 1)) = ((b i) ^ (2 * (n + 1))) ^ 3 by rw [← pow_mul]; congr 1; ring,
          hu i hi]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hfinal := hlocal i₀ hi₀
    rw [hfval, hgval, hu i₀ hi₀] at hfinal
    have hm_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h4m27_ne : 4 * (S.card : ℂ) + 27 ≠ 0 := by
      have : ((4 * S.card + 27 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa [Nat.cast_add, Nat.cast_mul] using this
    have hzero : (S.card : ℂ) * u ^ 4 * (4 * (S.card : ℂ) + 27) = 0 := by
      linear_combination hfinal
    exact mul_ne_zero (mul_ne_zero hm_ne (pow_ne_zero 4 hu_ne)) h4m27_ne hzero

/-- **Full affine singular locus theorem for ALL `n : ℕ` (`d = n + 1`)**:
a point `(x₀, y₀, b)` on `y² - x³ - f_n(b) x - g_n(b) = 0` is Jacobian-singular
if and only if `(x₀, y₀, b) = (0, 0, 0)`. -/
theorem fermat_affine_singular_iff (n : ℕ) (x₀ y₀ : ℂ) (b : Fin (n + 1) → ℂ)
    (hP : eval (Fin.cons x₀ (Fin.cons y₀ b))
      (weierstrassTotalEq (fermatF n) (fermatG n)) = 0) :
    (∀ j : Fin (n + 3), eval (Fin.cons x₀ (Fin.cons y₀ b))
        (pderiv j (weierstrassTotalEq (fermatF n) (fermatG n))) = 0) ↔
      (x₀ = 0 ∧ y₀ = 0 ∧ b = 0) := by
  by_cases hf0 : eval b (fermatF n) = 0
  · have hadd := weierstrass_additive_singular_iff_dg_zero (k := ℂ)
      (by norm_num : (2 : ℂ) ≠ 0) (by norm_num : (3 : ℂ) ≠ 0)
      (fermatF n) (fermatG n) x₀ y₀ b hP hf0
    dsimp only at hadd
    rw [hadd]
    constructor
    · rintro ⟨hx, hy, _, hdg⟩
      refine ⟨hx, hy, ?_⟩
      funext i
      have hi := hdg i
      rw [pderiv_fermatG n i] at hi
      simp only [map_mul, map_pow, map_natCast, eval_X] at hi
      exact (pow_eq_zero_iff (by omega : 6 * (n + 1) - 1 ≠ 0)).mp
        ((mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr (by omega)))
    · rintro ⟨hx, hy, hb⟩
      refine ⟨hx, hy, ?_, ?_⟩
      · rw [hb, eval_fermatG]
        simp [show 6 * (n + 1) ≠ 0 by omega]
      · intro i
        rw [hb, pderiv_fermatG n i]
        simp [show 6 * (n + 1) - 1 ≠ 0 by omega]
  · have hnodal := weierstrass_nodal_singular_iff_disc_singular (k := ℂ)
      (by norm_num : (2 : ℂ) ≠ 0) (by norm_num : (3 : ℂ) ≠ 0)
      (fermatF n) (fermatG n) x₀ y₀ b hP hf0
    dsimp only at hnodal
    rw [hnodal]
    have hbne : b ≠ 0 := by
      intro hb0
      exact hf0 (by rw [hb0, eval_fermatF]; simp [show 4 * (n + 1) ≠ 0 by omega])
    constructor
    · rintro ⟨_, _, _, hcrit⟩
      exact absurd (fermat_critical_eq_zero n b hbne hcrit).1 hf0
    · rintro ⟨_, _, hb⟩
      exact absurd (by rw [hb, eval_fermatF]; simp [show 4 * (n + 1) ≠ 0 by omega]) hf0

/-- Homogeneous Weierstrass fiber equation `z * y² - x³ - f * x * z² - g * z³`. -/
def weierstrassHomPoly {R : Type*} [CommRing R] (f g x y z : R) : R :=
  z * y ^ 2 - x ^ 3 - f * x * z ^ 2 - g * z ^ 3

/-- On the affine chart `z = 1`, `weierstrassHomPoly` agrees identically with
`weierstrassTotalEq`. -/
theorem weierstrassHomPoly_one_eq_eval_totalEq {R : Type*} [CommRing R] {n : ℕ}
    (f g : MvPolynomial (Fin n) R) (x y : R) (b : Fin n → R) :
    weierstrassHomPoly (eval b f) (eval b g) x y 1 =
      eval (Fin.cons x (Fin.cons y b)) (weierstrassTotalEq f g) := by
  simp [weierstrassHomPoly, weierstrassTotalEq, eval_baseLift]

/-- Uniqueness of the point at infinity `[0 : 1 : 0]`: over any reduced commutative ring,
every nonzero solution of `weierstrassHomPoly f g x y z = 0` with `z = 0` satisfies
`x = 0 ∧ y ≠ 0`. -/
theorem weierstrassHomPoly_infinity_unique {R : Type*} [CommRing R] [IsReduced R]
    (f g x y z : R) (hz : z = 0) (hW : weierstrassHomPoly f g x y z = 0)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    x = 0 ∧ y ≠ 0 := by
  subst hz
  simp only [weierstrassHomPoly, zero_mul, ne_eq, not_true_eq_false, or_false,
    zero_pow two_ne_zero, zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero, zero_sub,
    neg_eq_zero] at hW hne
  have hx0 : x = 0 := IsReduced.eq_zero x ⟨3, hW⟩
  exact ⟨hx0, hne.resolve_left (by simp [hx0])⟩

/-- Total-space Weierstrass equation on the `y = 1` chart around the zero section `σ`:
`W_inf(x, z, b) = z - x³ - f(b) * x * z² - g(b) * z³` (`0 = x`, `1 = z`, `i.succ.succ = b_i`). -/
noncomputable def weierstrassTotalInfEq {R : Type*} [CommRing R] {n : ℕ}
    (f g : MvPolynomial (Fin n) R) : MvPolynomial (Fin (n + 2)) R :=
  X 1 - X 0 ^ 3 - baseLift f * X 0 * X 1 ^ 2 - baseLift g * X 1 ^ 3

/-- Smoothness at infinity (both fiberwise via `weierstrass_section_smooth` and on the
total space): at `(x, z, b) = (0, 0, b)` for EVERY `b`, the `y = 1` chart equation
vanishes and `∂/∂z = 1 ≠ 0`. -/
theorem weierstrass_infinity_smooth {R : Type*} [CommRing R] {n : ℕ}
    (f g : MvPolynomial (Fin n) R) (b : Fin n → R) :
    let pt := Fin.cons 0 (Fin.cons 0 b)
    let W := weierstrassTotalInfEq f g
    let Wfib : MvPolynomial (Fin 2) R :=
      X 1 - C (eval b f) * X 0 * X 1 ^ 2 - C (eval b g) * X 1 ^ 3 - X 0 ^ 3
    eval pt W = 0 ∧
    eval pt (pderiv 1 W) = 1 ∧
    eval ![0, 0] Wfib = 0 ∧
    eval ![0, 0] (pderiv 1 Wfib) = 1 := by
  intro pt W Wfib
  have hfib := weierstrass_section_smooth (eval b f) (eval b g)
  refine ⟨?_, ?_, hfib.1, hfib.2⟩
  · simp [W, weierstrassTotalInfEq, pt]
  · simp [W, weierstrassTotalInfEq, pt, map_sub, Derivation.leibniz,
      pderiv_one_baseLift, pderiv_X]

/-- Polarization volume over `ℙ^n_ℂ` (`d = n + 1`, `(-K_{ℙ^n})^n = (n + 1)^n`):
for all `n : ℕ` and `c > 1/12`, `((12*c)^(n+1) - (12*c - 1)^(n+1)) * (n+1)^n > 0`,
with exact binomial formula and specializations for K3 (`n = 1`), CY3 (`n = 2`), CY4 (`n = 3`). -/
theorem fermat_polarization_volume_pos (n : ℕ) {c : ℚ} (hc : 1 / 12 < c) :
    0 < ((12 * c) ^ (n + 1) - (12 * c - 1) ^ (n + 1)) * ((n + 1 : ℚ) ^ n) := by
  have h1 : 0 < weierstrassVolCoeff (n + 1) c := weierstrassVolCoeff_pos (Nat.succ_pos n) hc
  have h2 : (0 : ℚ) < (n + 1 : ℚ) ^ n := pow_pos (by positivity) n
  exact mul_pos h1 h2

/-- Exact K3 (`n = 1`), CY3 (`n = 2`), and CY4 (`n = 3`) polarization volume specializations
over `ℙ^n_ℂ`, derived directly from `weierstrass_cy_volumes` and
`weierstrass_self_intersection_formula`. -/
theorem fermat_polarization_volume_specializations (c : ℚ) :
    (((12 * c) ^ 2 - (12 * c - 1) ^ 2) * (2 : ℚ) ^ 1 = 48 * c - 2) ∧
    (((12 * c) ^ 3 - (12 * c - 1) ^ 3) * (3 : ℚ) ^ 2 = 9 * (432 * c ^ 2 - 36 * c + 1)) ∧
    (((12 * c) ^ 4 - (12 * c - 1) ^ 4) * (4 : ℚ) ^ 3 =
      64 * (6912 * c ^ 3 - 864 * c ^ 2 + 48 * c - 1)) ∧
    (((12 * (1 / 6 : ℚ)) ^ 2 - (12 * (1 / 6 : ℚ) - 1) ^ 2) * (2 : ℚ) ^ 1 = 6) ∧
    (((12 * (1 / 6 : ℚ)) ^ 3 - (12 * (1 / 6 : ℚ) - 1) ^ 3) * (3 : ℚ) ^ 2 = 63) ∧
    (((12 * (1 / 6 : ℚ)) ^ 4 - (12 * (1 / 6 : ℚ) - 1) ^ 4) * (4 : ℚ) ^ 3 = 960) ∧
    (∀ n : ℕ, (∑ k ∈ Finset.range (n + 1),
      (Nat.choose (n + 1) k : ℚ) * (12 * c) ^ k * (-1 : ℚ) ^ (n - k)) * ((n + 1 : ℚ) ^ n) =
      ((12 * c) ^ (n + 1) - (12 * c - 1) ^ (n + 1)) * ((n + 1 : ℚ) ^ n)) := by
  have hv := weierstrass_cy_volumes c
  unfold weierstrassVolCoeff at hv
  refine ⟨by linarith [hv.1], by linarith [hv.2.1], by linarith [hv.2.2.1],
    by linarith [hv.2.2.2.1], by linarith [hv.2.2.2.2], by norm_num, ?_⟩
  intro n
  have hbin := weierstrass_self_intersection_formula (n + 1) c
  unfold weierstrassVolCoeff at hbin
  simp only [Nat.add_sub_cancel] at hbin
  rw [hbin]

/-- **Headline theorem**: for EVERY `n : ℕ`, the Fermat Weierstrass elliptic Calabi–Yau
`(n+1)`-fold over `ℙ^n_ℂ` is homogeneous of exact Calabi–Yau weights `(4(n+1), 6(n+1), 12(n+1))`,
non-degenerate (`Δ(1, 0, …, 0) = 31 ≠ 0`), has smooth base sections `f_n = 0` and `g_n = 0`,
is Jacobian-smooth on the entire affine chart away from `(0, 0, 0)`, has unique smooth
point at infinity `[0 : 1 : 0]` over every `b ∈ ℂ^{n+1}`, and has strictly positive
polarization volume `D_c^{n+1} > 0` for all `c > 1/12`. -/
theorem fermat_weierstrass_cy_over_Pn_smooth (n : ℕ) :
    IsHomogeneous (fermatF n) (4 * (n + 1)) ∧
    IsHomogeneous (fermatG n) (6 * (n + 1)) ∧
    IsHomogeneous (weierstrassDiscriminant (fermatF n) (fermatG n)) (12 * (n + 1)) ∧
    eval (Pi.single (0 : Fin (n + 1)) (1 : ℂ))
      (weierstrassDiscriminant (fermatF n) (fermatG n)) = 31 ∧
    (∀ b : Fin (n + 1) → ℂ, b ≠ 0 →
      (∃ i, eval b (pderiv i (fermatF n)) ≠ 0) ∧
      (∃ i, eval b (pderiv i (fermatG n)) ≠ 0)) ∧
    (∀ x₀ y₀ : ℂ, ∀ b : Fin (n + 1) → ℂ,
      eval (Fin.cons x₀ (Fin.cons y₀ b)) (weierstrassTotalEq (fermatF n) (fermatG n)) = 0 →
      ((∀ j : Fin (n + 3),
        eval (Fin.cons x₀ (Fin.cons y₀ b))
          (pderiv j (weierstrassTotalEq (fermatF n) (fermatG n))) = 0) ↔
        x₀ = 0 ∧ y₀ = 0 ∧ b = 0)) ∧
    (∀ b : Fin (n + 1) → ℂ,
      (∀ x y z : ℂ, z = 0 →
        weierstrassHomPoly (eval b (fermatF n)) (eval b (fermatG n)) x y z = 0 →
        (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → x = 0 ∧ y ≠ 0) ∧
      eval (Fin.cons 0 (Fin.cons 0 b)) (weierstrassTotalInfEq (fermatF n) (fermatG n)) = 0 ∧
      eval (Fin.cons 0 (Fin.cons 0 b))
        (pderiv 1 (weierstrassTotalInfEq (fermatF n) (fermatG n))) = 1) ∧
    (∀ c : ℚ, 1 / 12 < c →
      0 < ((12 * c) ^ (n + 1) - (12 * c - 1) ^ (n + 1)) * ((n + 1 : ℚ) ^ n)) := by
  refine ⟨isHomogeneous_fermatF n, isHomogeneous_fermatG n,
    isHomogeneous_fermatDiscriminant n, fermatDiscriminant_eval_e0 n,
    fermat_base_sections_smooth n, fermat_affine_singular_iff n, ?_,
    fun c hc => fermat_polarization_volume_pos n hc⟩
  intro b
  have hinf := weierstrass_infinity_smooth (fermatF n) (fermatG n) b
  exact ⟨fun x y z hz hW hne =>
    weierstrassHomPoly_infinity_unique (eval b (fermatF n)) (eval b (fermatG n)) x y z hz hW hne,
    hinf.1, hinf.2.1⟩

end FermatAllDim

/-! ## 2. Infinite `m`-Parameter Tangent `II* + II*` CY3 Family (`g_m = s⁵ t⁵ (s + t^m)`) -/

section TangentIIstarFamily

/-- The `m`-parameter tangent `II* + II*` CY3 base section `g_m = s⁵ t⁵ (s + t^m)` (`f = 0`). -/
noncomputable def tangentIIstarG (m : ℕ) : MvPolynomial (Fin 2) ℚ :=
  X 0 ^ 5 * X 1 ^ 5 * (X 0 + X 1 ^ m)

/-- Weight vector `w_m = ![2*(6*m+5), 3*(6*m+5), 6*m, 6]` on `ℚ[x, y, s, t]`. -/
def tangentIIstarWeight (m : ℕ) : Fin 4 → ℕ :=
  ![2 * (6 * m + 5), 3 * (6 * m + 5), 6 * m, 6]

/-- Exact weighted homogeneity, discriminant weight, Reid discrepancy `a = 1`,
and log discrepancy `1 - (72*m + 60) * t` for ALL `m : ℕ` (in particular all `m ≥ 1`). -/
theorem tangentIIstar_weighted_and_discrepancy (m : ℕ) :
    let w := tangentIIstarWeight m
    let P : MvPolynomial (Fin 4) ℚ := weierstrassTotalEq 0 (tangentIIstarG m)
    let Δ : MvPolynomial (Fin 4) ℚ := baseLift (weierstrassDiscriminant 0 (tangentIIstarG m))
    IsWeightedHomogeneous w P (6 * (6 * m + 5)) ∧
    IsWeightedHomogeneous w Δ (72 * m + 60) ∧
    ((∑ i : Fin 4, w i : ℕ) : ℚ) - (6 * (6 * m + 5) : ℚ) = 1 ∧
    (∀ t : ℚ,
      ((∑ i : Fin 4, w i : ℕ) : ℚ) - (6 * (6 * m + 5) : ℚ) - t * (72 * m + 60 : ℚ) =
        1 - (72 * m + 60 : ℚ) * t) ∧
    (∀ t : ℚ, 0 < 1 - (72 * m + 60 : ℚ) * t ↔ t < 1 / (72 * m + 60 : ℚ)) := by
  intro w P Δ
  have hs : IsWeightedHomogeneous w (X 2 : MvPolynomial (Fin 4) ℚ) (6 * m) := by
    simpa [w, tangentIIstarWeight] using isWeightedHomogeneous_X ℚ w (2 : Fin 4)
  have ht : IsWeightedHomogeneous w (X 3 : MvPolynomial (Fin 4) ℚ) 6 := by
    simpa [w, tangentIIstarWeight] using isWeightedHomogeneous_X ℚ w (3 : Fin 4)
  have htm : IsWeightedHomogeneous w (X 3 ^ m : MvPolynomial (Fin 4) ℚ) (6 * m) := by
    simpa [mul_comm] using ht.pow m
  have hg' : IsWeightedHomogeneous w
      (X 2 ^ 5 * X 3 ^ 5 * (X 2 + X 3 ^ m) : MvPolynomial (Fin 4) ℚ) (6 * (6 * m + 5)) := by
    have h := ((hs.pow 5).mul (ht.pow 5)).mul (hs.add htm)
    simpa [show 5 * (6 * m) + 5 * 6 + 6 * m = 6 * (6 * m + 5) by ring] using h
  have hsum : ((∑ i : Fin 4, w i : ℕ) : ℚ) = 36 * m + 31 := by
    simp only [w, tangentIIstarWeight, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast
    ring
  refine ⟨?_, ?_, by rw [hsum]; ring, fun t => by rw [hsum]; ring, ?_⟩
  · have hy2 : IsWeightedHomogeneous w (X 1 ^ 2 : MvPolynomial (Fin 4) ℚ) (6 * (6 * m + 5)) := by
      simpa [w, tangentIIstarWeight, show 2 * (3 * (6 * m + 5)) = 6 * (6 * m + 5) by ring] using
        (isWeightedHomogeneous_X ℚ w (1 : Fin 4)).pow 2
    have hx3 : IsWeightedHomogeneous w (X 0 ^ 3 : MvPolynomial (Fin 4) ℚ) (6 * (6 * m + 5)) := by
      simpa [w, tangentIIstarWeight, show 3 * (2 * (6 * m + 5)) = 6 * (6 * m + 5) by ring] using
        (isWeightedHomogeneous_X ℚ w (0 : Fin 4)).pow 3
    have hP_eq : P = X 1 ^ 2 - X 0 ^ 3 - X 2 ^ 5 * X 3 ^ 5 * (X 2 + X 3 ^ m) := by
      simp [P, weierstrassTotalEq, tangentIIstarG, baseLift]
    rw [hP_eq]
    exact (hy2.sub hx3).sub hg'
  · have hΔ_eq : Δ = C 27 * (X 2 ^ 5 * X 3 ^ 5 * (X 2 + X 3 ^ m)) ^ 2 := by
      simp [Δ, weierstrassDiscriminant, tangentIIstarG, baseLift, map_ofNat]
    rw [hΔ_eq]
    simpa [show 2 * (6 * (6 * m + 5)) = 72 * m + 60 by ring] using
      (isWeightedHomogeneous_C w (27 : ℚ)).mul (hg'.pow 2)
  · intro t
    have hpos : (0 : ℚ) < 72 * m + 60 := by positivity
    rw [sub_pos, lt_div_iff₀ hpos]
    constructor <;> intro h <;> linarith

/-- There is no uniform positive lower bound on `1 / (72 * m + 60)` across `m ≥ 1`. -/
theorem tangentIIstar_no_uniform_lct_bound (ε : ℚ) (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ (1 : ℚ) / (72 * m + 60 : ℚ) < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  refine ⟨k + 1, Nat.succ_pos k, ?_⟩
  have hpos : (0 : ℚ) < 72 * (k + 1 : ℕ) + 60 := by positivity
  rw [div_lt_iff₀ hpos]
  have h1 : 1 < ε * k := by rwa [div_lt_iff₀ hε, mul_comm] at hk
  have h2 : (k : ℚ) < 72 * (k + 1 : ℕ) + 60 := by push_cast; linarith
  exact lt_trans h1 (mul_lt_mul_of_pos_left h2 hε)

/-- Base blow-up Chart 1: `(s, t) ↦ (s₁ t₁, t₁)` (exceptional divisor `E = {t₁ = 0}`). -/
noncomputable def baseBlowupChart1 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.aeval ![X 0 * X 1, X 1]

/-- Base blow-up Chart 2: `(s, t) ↦ (s₁, t₁ s₁)` (exceptional divisor `E = {s₁ = 0}`). -/
noncomputable def baseBlowupChart2 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.aeval ![X 0, X 1 * X 0]

/-- Crepant total-space blow-up Chart 1: `(x, y, s, t) ↦ (t₁² x₁, t₁³ y₁, s₁ t₁, t₁)`. -/
noncomputable def totalBlowupChart1 : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 4) ℚ :=
  MvPolynomial.aeval ![X 3 ^ 2 * X 0, X 3 ^ 3 * X 1, X 2 * X 3, X 3]

/-- Crepant total-space blow-up Chart 2: `(x, y, s, t) ↦ (s₁² x₁, s₁³ y₁, s₁, t₁ s₁)`. -/
noncomputable def totalBlowupChart2 : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 4) ℚ :=
  MvPolynomial.aeval ![X 2 ^ 2 * X 0, X 2 ^ 3 * X 1, X 2, X 3 * X 2]

/-- **Explicit two-chart crepant base blow-up** of `g_m = s⁵ t⁵ (s + t^m)` for every `m ≥ 1`:
- Chart 1 `(s, t) ↦ (s₁ t₁, t₁)` pulls back `g_m` to `t₁⁶ * g_{m-1}(s₁, t₁)` (reducing `m ↦ m - 1`);
- Chart 2 `(s, t) ↦ (s₁, t₁ s₁)` pulls back `g_m` to `s₁⁶ * (s₁⁵ t₁⁵ (1 + s₁^{m-1} t₁^m))`
  (normal-crossing `II* + II*` at `(0, 0)` since `1 + s₁^{m-1} t₁^m` evaluates to `1 ≠ 0`);
- both lift to exact crepant Weierstrass total-space pullbacks divisible by `t₁⁶` and `s₁⁶`,
  and the base Jacobian determinants are `t₁` and `s₁`. -/
theorem tangentIIstar_crepant_blowup (m : ℕ) (hm : 1 ≤ m) :
    (baseBlowupChart1 (tangentIIstarG m) = X 1 ^ 6 * tangentIIstarG (m - 1)) ∧
    (baseBlowupChart2 (tangentIIstarG m) =
      X 0 ^ 6 * (X 0 ^ 5 * X 1 ^ 5 * (1 + X 0 ^ (m - 1) * X 1 ^ m))) ∧
    (totalBlowupChart1 (weierstrassTotalEq 0 (tangentIIstarG m)) =
      X 3 ^ 6 * weierstrassTotalEq 0 (tangentIIstarG (m - 1))) ∧
    (totalBlowupChart2 (weierstrassTotalEq 0 (tangentIIstarG m)) =
      X 2 ^ 6 * weierstrassTotalEq 0 (X 0 ^ 5 * X 1 ^ 5 * (1 + X 0 ^ (m - 1) * X 1 ^ m))) ∧
    (eval ![0, 0] (1 + X 0 ^ (m - 1) * X 1 ^ m : MvPolynomial (Fin 2) ℚ) = 1) ∧
    (pderiv 0 (baseBlowupChart1 (X 0)) * pderiv 1 (baseBlowupChart1 (X 1)) -
      pderiv 1 (baseBlowupChart1 (X 0)) * pderiv 0 (baseBlowupChart1 (X 1)) = X 1) ∧
    (pderiv 0 (baseBlowupChart2 (X 0)) * pderiv 1 (baseBlowupChart2 (X 1)) -
      pderiv 1 (baseBlowupChart2 (X 0)) * pderiv 0 (baseBlowupChart2 (X 1)) = X 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp only [Nat.succ_sub_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [baseBlowupChart1, tangentIIstarG, pow_succ]; ring
  · simp [baseBlowupChart2, tangentIIstarG, mul_pow, pow_succ]; ring
  · simp [totalBlowupChart1, weierstrassTotalEq, tangentIIstarG, baseLift, pow_succ]
    ring
  · simp [totalBlowupChart2, weierstrassTotalEq, tangentIIstarG, baseLift, mul_pow, pow_succ]
    ring
  · simp [pow_succ]
  · simp [baseBlowupChart1, Derivation.leibniz, pderiv_X]
  · simp [baseBlowupChart2, Derivation.leibniz, pderiv_X]

/-- Monomial collision `s⁵ t^k` (local model for `m = 0` descent). -/
noncomputable def monomialIIstarG (k : ℕ) : MvPolynomial (Fin 2) ℚ :=
  X 0 ^ 5 * X 1 ^ k

/-- General monomial collision `s^a t^b` crepant step when `a + b ≥ 6`:
Chart 1 drops to `(a, a + b - 6)` and Chart 2 drops to `(a + b - 6, b)`. -/
theorem monomial_collision_crepant_step (a b : ℕ) (hab : 6 ≤ a + b) :
    (baseBlowupChart1 (X 0 ^ a * X 1 ^ b) =
      X 1 ^ 6 * (X 0 ^ a * X 1 ^ (a + b - 6))) ∧
    (baseBlowupChart2 (X 0 ^ a * X 1 ^ b) =
      X 0 ^ 6 * (X 0 ^ (a + b - 6) * X 1 ^ b)) := by
  have hexp : 6 + (a + b - 6) = a + b := by omega
  constructor
  · simp only [baseBlowupChart1, map_mul, map_pow, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_pow]
    rw [mul_assoc, ← pow_add, ← hexp, pow_add, mul_left_comm, Nat.add_sub_cancel_left]
  · simp only [baseBlowupChart2, map_mul, map_pow, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_pow]
    rw [mul_left_comm (X 0 ^ a), ← pow_add, mul_comm, ← hexp, pow_add, mul_assoc,
      Nat.add_sub_cancel_left]

/-- **Explicit `m = 0` crepant descent** of `s⁵ t^k`:
- for every `k ≥ 1`, Chart 1 sends `s⁵ t^k ↦ t₁⁶ * (s₁⁵ t₁^{k-1})`;
- explicit chain `k = 5 → 4 → 3 → 2 → 1 → 0` terminating at pure `II*` fiber `s₁⁵`
  (with `s₁⁵` smooth away from `s₁ = 0`);
- also `tangentIIstarG 0 = s⁵ t⁵ (s + 1)` pulls back crepantly to
  `t₁⁶ * (s₁⁵ t₁⁴ (s₁ t₁ + 1))` on Chart 1 and `s₁⁶ * (s₁⁴ t₁⁵ (s₁ + 1))` on Chart 2. -/
theorem tangentIIstar_m0_crepant_descent :
    (∀ k : ℕ, 1 ≤ k → baseBlowupChart1 (monomialIIstarG k) = X 1 ^ 6 * monomialIIstarG (k - 1)) ∧
    (baseBlowupChart1 (monomialIIstarG 5) = X 1 ^ 6 * monomialIIstarG 4) ∧
    (baseBlowupChart1 (monomialIIstarG 4) = X 1 ^ 6 * monomialIIstarG 3) ∧
    (baseBlowupChart1 (monomialIIstarG 3) = X 1 ^ 6 * monomialIIstarG 2) ∧
    (baseBlowupChart1 (monomialIIstarG 2) = X 1 ^ 6 * monomialIIstarG 1) ∧
    (baseBlowupChart1 (monomialIIstarG 1) = X 1 ^ 6 * X 0 ^ 5) ∧
    (baseBlowupChart1 (tangentIIstarG 0) = X 1 ^ 6 * (X 0 ^ 5 * X 1 ^ 4 * (X 0 * X 1 + 1))) ∧
    (baseBlowupChart2 (tangentIIstarG 0) = X 0 ^ 6 * (X 0 ^ 4 * X 1 ^ 5 * (X 0 + 1))) := by
  have hgen : ∀ k : ℕ, 1 ≤ k →
      baseBlowupChart1 (monomialIIstarG k) = X 1 ^ 6 * monomialIIstarG (k - 1) := by
    intro k hk
    have h := (monomial_collision_crepant_step 5 k (by omega)).1
    simpa [monomialIIstarG, show 5 + k - 6 = k - 1 by omega] using h
  refine ⟨hgen, hgen 5 (by decide), hgen 4 (by decide), hgen 3 (by decide),
    hgen 2 (by decide), ?_, ?_, ?_⟩
  · simpa [monomialIIstarG] using hgen 1 (by decide)
  · simp [baseBlowupChart1, tangentIIstarG]; ring
  · simp [baseBlowupChart2, tangentIIstarG]; ring

/-! ## 3. Global `ℙ²_ℂ` Witness: `f = 0`, `g = s⁵ t⁵ (s u⁶ + t⁷) (s + t + u)` -/

/-- The global `ℙ²_ℂ` tangent `II* + II*` (`m = 7`) section `g = s⁵ t⁵ (s u⁶ + t⁷) (s + t + u)`. -/
noncomputable def cy3P2TangentM7G : MvPolynomial (Fin 3) ℂ :=
  X 0 ^ 5 * X 1 ^ 5 * (X 0 * X 2 ^ 6 + X 1 ^ 7) * (X 0 + X 1 + X 2)

/-- Linear polynomials `C a * X + C b` over a domain with coprime coefficients are irreducible. -/
private theorem irreducible_linear_poly {D : Type*} [CommRing D] [IsDomain D]
    {a b : D} (ha : a ≠ 0) (hcop : ∀ d : D, d ∣ a → d ∣ b → IsUnit d) :
    Irreducible (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
  set P : Polynomial D := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hdeg : P.natDegree = 1 := by
    have hlt : (Polynomial.C b : Polynomial D).natDegree < (Polynomial.C a * Polynomial.X).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ ha]
      decide
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_C_mul_X _ ha]
  refine ⟨?_, ?_⟩
  · intro hunit
    have := Polynomial.natDegree_eq_zero_of_isUnit hunit
    omega
  · intro p q hpq
    have hPne : P ≠ 0 := fun hz => by rw [hz] at hdeg; simp at hdeg
    have hpne : p ≠ 0 := fun hz => hPne (by rw [hpq, hz, zero_mul])
    have hqne : q ≠ 0 := fun hz => hPne (by rw [hpq, hz, mul_zero])
    have hsum : p.natDegree + q.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hpne hqne, ← hpq, hdeg]
    by_cases hp0 : p.natDegree = 0
    · left
      have hp_eq : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0
      have hda : p.coeff 0 ∣ a := ⟨q.coeff 1, by
        have h := congrArg (fun r : Polynomial D => r.coeff 1) hpq
        rw [hp_eq] at h
        simpa [P, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C] using h⟩
      have hdb : p.coeff 0 ∣ b := ⟨q.coeff 0, by
        have h := congrArg (fun r : Polynomial D => r.coeff 0) hpq
        rw [hp_eq] at h
        simpa [P, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C] using h⟩
      rw [hp_eq]
      exact (hcop _ hda hdb).map Polynomial.C
    · right
      have hq0 : q.natDegree = 0 := by omega
      have hq_eq : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq0
      have hda : q.coeff 0 ∣ a := ⟨p.coeff 1, by
        have h := congrArg (fun r : Polynomial D => r.coeff 1) hpq
        rw [hq_eq, mul_comm] at h
        simpa [P, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C] using h⟩
      have hdb : q.coeff 0 ∣ b := ⟨p.coeff 0, by
        have h := congrArg (fun r : Polynomial D => r.coeff 0) hpq
        rw [hq_eq, mul_comm] at h
        simpa [P, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C] using h⟩
      rw [hq_eq]
      exact (hcop _ hda hdb).map Polynomial.C

/-- Transfer irreducibility backward along any ring equivalence. -/
private theorem irreducible_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) {a : A} (h : Irreducible (e a)) : Irreducible a := by
  refine ⟨fun hu => h.not_isUnit (hu.map e.toRingHom), ?_⟩
  intro x y hxy
  have he : e a = e x * e y := by rw [hxy, map_mul]
  rcases h.isUnit_or_isUnit he with hx | hy
  · left; simpa using hx.map e.symm.toRingHom
  · right; simpa using hy.map e.symm.toRingHom

/-- `X i` is irreducible (hence prime) in `MvPolynomial σ ℂ`. -/
private theorem prime_X_mv {σ : Type*} [DecidableEq σ] (i : σ) :
    Prime (X i : MvPolynomial σ ℂ) := by
  have hirr : Irreducible (X i : MvPolynomial σ ℂ) := by
    refine ⟨?_, ?_⟩
    · intro hu
      have h := hu.map (eval (fun _ => (0 : ℂ)))
      simp at h
    · intro a b hab
      have ha_ne : a ≠ 0 := by intro hz; rw [hz, zero_mul] at hab; exact (X_ne_zero i) hab
      have hb_ne : b ≠ 0 := by intro hz; rw [hz, mul_zero] at hab; exact (X_ne_zero i) hab
      have hdeg : a.totalDegree + b.totalDegree = 1 := by
        rw [← totalDegree_mul_of_isDomain ha_ne hb_ne, ← hab, totalDegree_X]
      by_cases ha0 : a.totalDegree = 0
      · left
        have ha_eq : a = C (constantCoeff a) := by
          rw [totalDegree_eq_zero_iff_eq_C.mp ha0, constantCoeff_C]
        have hc_ne : constantCoeff a ≠ 0 := by
          intro hz; apply ha_ne; rw [ha_eq, hz, map_zero]
        rw [ha_eq]
        exact (IsUnit.mk0 _ hc_ne).map C
      · right
        have hb0 : b.totalDegree = 0 := by omega
        have hb_eq : b = C (constantCoeff b) := by
          rw [totalDegree_eq_zero_iff_eq_C.mp hb0, constantCoeff_C]
        have hc_ne : constantCoeff b ≠ 0 := by
          intro hz; apply hb_ne; rw [hb_eq, hz, map_zero]
        rw [hb_eq]
        exact (IsUnit.mk0 _ hc_ne).map C
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr

/-- `s u⁶ + t⁷` is prime in `MvPolynomial (Fin 3) ℂ`. -/
private theorem prime_tangent_factor :
    Prime (X 0 * X 2 ^ 6 + X 1 ^ 7 : MvPolynomial (Fin 3) ℂ) := by
  have hirr_poly : Irreducible
      (Polynomial.C (X 1 ^ 6 : MvPolynomial (Fin 2) ℂ) * Polynomial.X +
        Polynomial.C (X 0 ^ 7 : MvPolynomial (Fin 2) ℂ)) := by
    refine irreducible_linear_poly (pow_ne_zero 6 (X_ne_zero 1)) ?_
    intro d hd1 hd0
    by_contra hnu
    obtain ⟨q, hq_irr, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hnu
      (fun hz => pow_ne_zero 6 (X_ne_zero (1 : Fin 2)) (by rw [hz] at hd1; exact zero_dvd_iff.mp hd1))
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hq_X1 : q ∣ X 1 := hq_prime.dvd_of_dvd_pow (hqd.trans hd1)
    have hq_X0 : q ∣ X 0 := hq_prime.dvd_of_dvd_pow (hqd.trans hd0)
    have ha1 : Associated q (X 1) := hq_irr.associated_of_dvd (prime_X_mv 1).irreducible hq_X1
    have ha0 : Associated q (X 0) := hq_irr.associated_of_dvd (prime_X_mv 0).irreducible hq_X0
    have hdvd : (X 0 : MvPolynomial (Fin 2) ℂ) ∣ X 1 := (ha0.symm.trans ha1).dvd
    obtain ⟨u, hu⟩ := hdvd
    have hev := congrArg (eval ![0, 1]) hu
    simp at hev
  have h1 : (finSuccEquiv ℂ 2) (X 1) = Polynomial.C (X 0) := by
    change (finSuccEquiv ℂ 2) (X (Fin.succ (0 : Fin 2))) = Polynomial.C (X (0 : Fin 2))
    exact finSuccEquiv_X_succ
  have h2 : (finSuccEquiv ℂ 2) (X 2) = Polynomial.C (X 1) := by
    change (finSuccEquiv ℂ 2) (X (Fin.succ (1 : Fin 2))) = Polynomial.C (X (1 : Fin 2))
    exact finSuccEquiv_X_succ
  have heq : (finSuccEquiv ℂ 2) (X 0 * X 2 ^ 6 + X 1 ^ 7 : MvPolynomial (Fin 3) ℂ) =
      Polynomial.C (X 1 ^ 6) * Polynomial.X + Polynomial.C (X 0 ^ 7) := by
    simp only [map_add, map_mul, map_pow, finSuccEquiv_X_zero, h1, h2]
    ring
  have hirr : Irreducible (X 0 * X 2 ^ 6 + X 1 ^ 7 : MvPolynomial (Fin 3) ℂ) :=
    irreducible_of_ringEquiv (finSuccEquiv ℂ 2).toRingEquiv (by
      change Irreducible ((finSuccEquiv ℂ 2) (X 0 * X 2 ^ 6 + X 1 ^ 7))
      rw [heq]; exact hirr_poly)
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr

/-- `s + t + u` is prime in `MvPolynomial (Fin 3) ℂ`. -/
private theorem prime_sum_factor :
    Prime (X 0 + X 1 + X 2 : MvPolynomial (Fin 3) ℂ) := by
  have hirr_poly : Irreducible
      (Polynomial.C (1 : MvPolynomial (Fin 2) ℂ) * Polynomial.X +
        Polynomial.C (X 0 + X 1 : MvPolynomial (Fin 2) ℂ)) :=
    irreducible_linear_poly one_ne_zero fun d hd1 _ => isUnit_of_dvd_one hd1
  have h1 : (finSuccEquiv ℂ 2) (X 1) = Polynomial.C (X 0) := by
    change (finSuccEquiv ℂ 2) (X (Fin.succ (0 : Fin 2))) = Polynomial.C (X (0 : Fin 2))
    exact finSuccEquiv_X_succ
  have h2 : (finSuccEquiv ℂ 2) (X 2) = Polynomial.C (X 1) := by
    change (finSuccEquiv ℂ 2) (X (Fin.succ (1 : Fin 2))) = Polynomial.C (X (1 : Fin 2))
    exact finSuccEquiv_X_succ
  have heq : (finSuccEquiv ℂ 2) (X 0 + X 1 + X 2 : MvPolynomial (Fin 3) ℂ) =
      Polynomial.C 1 * Polynomial.X + Polynomial.C (X 0 + X 1) := by
    simp only [map_add, finSuccEquiv_X_zero, h1, h2, map_one]
    ring
  have hirr : Irreducible (X 0 + X 1 + X 2 : MvPolynomial (Fin 3) ℂ) :=
    irreducible_of_ringEquiv (finSuccEquiv ℂ 2).toRingEquiv (by
      change Irreducible ((finSuccEquiv ℂ 2) (X 0 + X 1 + X 2))
      rw [heq]; exact hirr_poly)
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr

/-- Helper: if `p(v) = 0` and `q(v) ≠ 0`, then `¬ (p ∣ q)`. -/
private theorem not_dvd_of_eval_zero_ne_zero {p q : MvPolynomial (Fin 3) ℂ}
    (v : Fin 3 → ℂ) (hp : eval v p = 0) (hq : eval v q ≠ 0) : ¬ (p ∣ q) := by
  rintro ⟨r, hr⟩
  have h := congrArg (eval v) hr
  simp [hp] at h
  exact hq h

/-- No non-unit polynomial `p` satisfies `p⁶ ∣ cy3P2TangentM7G`, proving there is NO
`(4, 6)`-curve anywhere on `ℙ²_ℂ`. -/
theorem cy3P2TangentM7G_no_sixth_power_dvd (p : MvPolynomial (Fin 3) ℂ)
    (hp : ¬ IsUnit p) : ¬ (p ^ 6 ∣ cy3P2TangentM7G) := by
  set p1 : MvPolynomial (Fin 3) ℂ := X 0
  set p2 : MvPolynomial (Fin 3) ℂ := X 1
  set p3 : MvPolynomial (Fin 3) ℂ := X 0 * X 2 ^ 6 + X 1 ^ 7
  set p4 : MvPolynomial (Fin 3) ℂ := X 0 + X 1 + X 2
  have hg_ne : cy3P2TangentM7G ≠ 0 := by
    intro hz
    have h := congrArg (eval ![1, 1, 1]) hz
    simp [cy3P2TangentM7G] at h
    norm_num at h
  intro hdvd6
  have hp_ne : p ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 6 ≠ 0)] at hdvd6
    exact hg_ne (zero_dvd_iff.mp hdvd6)
  obtain ⟨q, hq_irr, hqp⟩ := WfDvdMonoid.exists_irreducible_factor hp hp_ne
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hq6 : q ^ 6 ∣ p1 ^ 5 * p2 ^ 5 * p3 * p4 := by
    have : q ^ 6 ∣ p ^ 6 := pow_dvd_pow_of_dvd hqp 6
    exact this.trans hdvd6
  have hq_dvd : q ∣ p1 ^ 5 * p2 ^ 5 * p3 * p4 :=
    (dvd_pow_self q (by decide : 6 ≠ 0)).trans hq6
  have hq_case : q ∣ p1 ∨ q ∣ p2 ∨ q ∣ p3 ∨ q ∣ p4 := by
    rcases hq_prime.dvd_or_dvd hq_dvd with h | h4
    · rcases hq_prime.dvd_or_dvd h with h | h3
      · rcases hq_prime.dvd_or_dvd h with h1 | h2
        · exact Or.inl (hq_prime.dvd_of_dvd_pow h1)
        · exact Or.inr (Or.inl (hq_prime.dvd_of_dvd_pow h2))
      · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))
  -- Pairwise non-divisibility via witness evaluations
  have h12 : ¬ (p1 ∣ p2) := not_dvd_of_eval_zero_ne_zero ![0, 1, 0] (by simp [p1]) (by simp [p2])
  have h13 : ¬ (p1 ∣ p3) := not_dvd_of_eval_zero_ne_zero ![0, 1, 0] (by simp [p1]) (by simp [p3])
  have h14 : ¬ (p1 ∣ p4) := not_dvd_of_eval_zero_ne_zero ![0, 1, 0] (by simp [p1]) (by simp [p4])
  have h21 : ¬ (p2 ∣ p1) := not_dvd_of_eval_zero_ne_zero ![1, 0, 1] (by simp [p2]) (by simp [p1])
  have h23 : ¬ (p2 ∣ p3) := not_dvd_of_eval_zero_ne_zero ![1, 0, 1] (by simp [p2]) (by simp [p3])
  have h24 : ¬ (p2 ∣ p4) := not_dvd_of_eval_zero_ne_zero ![1, 0, 1] (by simp [p2]) (by simp [p4])
  have h31 : ¬ (p3 ∣ p1) := not_dvd_of_eval_zero_ne_zero ![-1, 1, 1] (by simp [p3]) (by simp [p1])
  have h32 : ¬ (p3 ∣ p2) := not_dvd_of_eval_zero_ne_zero ![-1, 1, 1] (by simp [p3]) (by simp [p2])
  have h34 : ¬ (p3 ∣ p4) := not_dvd_of_eval_zero_ne_zero ![-1, 1, 1] (by simp [p3]) (by simp [p4])
  have h41 : ¬ (p4 ∣ p1) := not_dvd_of_eval_zero_ne_zero ![1, 1, -2] (by simp [p4]; norm_num) (by simp [p1])
  have h42 : ¬ (p4 ∣ p2) := not_dvd_of_eval_zero_ne_zero ![1, 1, -2] (by simp [p4]; norm_num) (by simp [p2])
  have h43 : ¬ (p4 ∣ p3) := not_dvd_of_eval_zero_ne_zero ![1, 1, -2] (by simp [p4]; norm_num) (by simp [p3]; norm_num)
  have hp1 : Prime p1 := prime_X_mv 0
  have hp2 : Prime p2 := prime_X_mv 1
  have hp3 : Prime p3 := prime_tangent_factor
  have hp4 : Prime p4 := prime_sum_factor
  rcases hq_case with h | h | h | h
  · have hass : Associated q p1 := hq_irr.associated_of_dvd hp1.irreducible h
    have hp1_6 : p1 ^ 6 ∣ p1 ^ 5 * (p2 ^ 5 * p3 * p4) := by
      have := (pow_dvd_pow_of_dvd hass.symm.dvd 6).trans hq6
      simpa [mul_assoc] using this
    rw [show p1 ^ 6 = p1 ^ 5 * p1 by ring] at hp1_6
    have hd : p1 ∣ p2 ^ 5 * p3 * p4 := (mul_dvd_mul_iff_left (pow_ne_zero 5 hp1.ne_zero)).mp hp1_6
    rcases hp1.dvd_or_dvd hd with hd | hd
    · rcases hp1.dvd_or_dvd hd with hd | hd
      · exact h12 (hp1.dvd_of_dvd_pow hd)
      · exact h13 hd
    · exact h14 hd
  · have hass : Associated q p2 := hq_irr.associated_of_dvd hp2.irreducible h
    have hp2_6 : p2 ^ 6 ∣ p2 ^ 5 * (p1 ^ 5 * p3 * p4) := by
      have := (pow_dvd_pow_of_dvd hass.symm.dvd 6).trans hq6
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    rw [show p2 ^ 6 = p2 ^ 5 * p2 by ring] at hp2_6
    have hd : p2 ∣ p1 ^ 5 * p3 * p4 := (mul_dvd_mul_iff_left (pow_ne_zero 5 hp2.ne_zero)).mp hp2_6
    rcases hp2.dvd_or_dvd hd with hd | hd
    · rcases hp2.dvd_or_dvd hd with hd | hd
      · exact h21 (hp2.dvd_of_dvd_pow hd)
      · exact h23 hd
    · exact h24 hd
  · have hass : Associated q p3 := hq_irr.associated_of_dvd hp3.irreducible h
    have hp3_6 : p3 ^ 6 ∣ p3 * (p1 ^ 5 * p2 ^ 5 * p4) := by
      have := (pow_dvd_pow_of_dvd hass.symm.dvd 6).trans hq6
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have hp3_2 : p3 * p3 ∣ p3 * (p1 ^ 5 * p2 ^ 5 * p4) :=
      ((show p3 * p3 ∣ p3 ^ 6 by rw [← pow_two]; exact pow_dvd_pow p3 (by decide : 2 ≤ 6))).trans hp3_6
    have hd : p3 ∣ p1 ^ 5 * p2 ^ 5 * p4 := (mul_dvd_mul_iff_left hp3.ne_zero).mp hp3_2
    rcases hp3.dvd_or_dvd hd with hd | hd
    · rcases hp3.dvd_or_dvd hd with hd | hd
      · exact h31 (hp3.dvd_of_dvd_pow hd)
      · exact h32 (hp3.dvd_of_dvd_pow hd)
    · exact h34 hd
  · have hass : Associated q p4 := hq_irr.associated_of_dvd hp4.irreducible h
    have hp4_6 : p4 ^ 6 ∣ p4 * (p1 ^ 5 * p2 ^ 5 * p3) := by
      have := (pow_dvd_pow_of_dvd hass.symm.dvd 6).trans hq6
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have hp4_2 : p4 * p4 ∣ p4 * (p1 ^ 5 * p2 ^ 5 * p3) :=
      ((show p4 * p4 ∣ p4 ^ 6 by rw [← pow_two]; exact pow_dvd_pow p4 (by decide : 2 ≤ 6))).trans hp4_6
    have hd : p4 ∣ p1 ^ 5 * p2 ^ 5 * p3 := (mul_dvd_mul_iff_left hp4.ne_zero).mp hp4_2
    rcases hp4.dvd_or_dvd hd with hd | hd
    · rcases hp4.dvd_or_dvd hd with hd | hd
      · exact h41 (hp4.dvd_of_dvd_pow hd)
      · exact h42 (hp4.dvd_of_dvd_pow hd)
    · exact h43 hd

/-- Helper: coefficient of a sum in `MvPolynomial` (using `AddMonoidAlgebra.coeff_add`). -/
private theorem mv_coeff_add {σ R : Type*} [CommSemiring R]
    (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    (p + q).coeff m = p.coeff m + q.coeff m := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

/-- Helper: `(X 0 ^ a * X 1 ^ b).coeff m` is `1` at `single 0 a + single 1 b` and `0` otherwise. -/
private theorem coeff_X0_pow_mul_X1_pow {R : Type*} [CommSemiring R] (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) R).coeff m =
      if Finsupp.single 0 a + Finsupp.single 1 b = m then 1 else 0 := by
  have hm : (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) R) =
      monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  rw [hm, coeff_monomial]

/-- Helper: total weight `weight (fun _ => 1) (single 0 a + single 1 b) = a + b`. -/
private theorem weight_ones_pair (a b : ℕ) :
    Finsupp.weight (fun _ : Fin 2 => 1) (Finsupp.single 0 a + Finsupp.single 1 b) = a + b := by
  rw [map_add, Finsupp.weight_single, Finsupp.weight_single]
  simp

/-- **Global `ℙ²_ℂ` witness `explicit_cy3_P2_tangent_m7`**:
Take `f = 0` and `g = s⁵ t⁵ (s u⁶ + t⁷) (s + t + u)` on `ℙ²_ℂ`:
1. `g` is homogeneous of degree `18`, `Δ = 27 g²` is homogeneous of degree `36`,
   and `Δ(1, 1, 1) = 972 ≠ 0`.
2. Zero `(4, 6)`-curve: `¬ (X i ^ 6 ∣ g)` for all `i : Fin 3`, AND more strongly
   `∀ p, ¬ IsUnit p → ¬ (p ^ 6 ∣ g)`.
3. All three coordinate points `[0:0:1]`, `[1:0:0]`, `[0:1:0]` have vanishing order `< 12`
   (exact minimal total degrees `11`, `11`, `5` for `g(s,t,1)`, `g(1,t,u)`, `g(s,1,u)`).
4. At `[0:0:1]` (`u = 1`), under weight `w = ![94, 141, 42, 6]` (base weight `wb = ![42, 6]`),
   `g(s, t, 1)` has exact minimal weighted order `282` (attained at `s⁶ t⁵`),
   `Δ(s, t, 1)` has exact minimal weighted order `564` (attained at `s¹² t¹⁰`),
   `P = weierstrassTotalEq 0 g(s,t,1)` has exact minimal weighted order `282`,
   the Reid discrepancy is `a(E_w, X) = 1`, and `a(E_w, X, t · π^* Δ) = 1 - 564 * t`
   (forcing `lct ≤ 1 / 564`). -/
theorem explicit_cy3_P2_tangent_m7 :
    let f : MvPolynomial (Fin 3) ℂ := 0
    let g : MvPolynomial (Fin 3) ℂ := cy3P2TangentM7G
    let Δ : MvPolynomial (Fin 3) ℂ := weierstrassDiscriminant f g
    let g001 : MvPolynomial (Fin 2) ℂ := aeval ![X 0, X 1, 1] g
    let g100 : MvPolynomial (Fin 2) ℂ := aeval ![1, X 0, X 1] g
    let g010 : MvPolynomial (Fin 2) ℂ := aeval ![X 0, 1, X 1] g
    let w : Fin 4 → ℕ := ![94, 141, 42, 6]
    let wb : Fin 2 → ℕ := ![42, 6]
    let P001 : MvPolynomial (Fin 4) ℂ := weierstrassTotalEq 0 g001
    let Δ001 : MvPolynomial (Fin 2) ℂ := weierstrassDiscriminant 0 g001
    IsHomogeneous g 18 ∧
    IsHomogeneous Δ 36 ∧
    eval ![1, 1, 1] Δ = 972 ∧
    (∀ i : Fin 3, ¬ (X i ^ 6 ∣ g)) ∧
    (∀ p : MvPolynomial (Fin 3) ℂ, ¬ IsUnit p → ¬ (p ^ 6 ∣ g)) ∧
    (HasMinWeight (fun _ => 1) g001 11 ∧ ∃ m ∈ g001.support, Finsupp.weight (fun _ => 1) m = 11) ∧
    (HasMinWeight (fun _ => 1) g100 11 ∧ ∃ m ∈ g100.support, Finsupp.weight (fun _ => 1) m = 11) ∧
    (HasMinWeight (fun _ => 1) g010 5 ∧ ∃ m ∈ g010.support, Finsupp.weight (fun _ => 1) m = 5) ∧
    (HasMinWeight wb g001 282 ∧ ∃ m ∈ g001.support, Finsupp.weight wb m = 282) ∧
    (HasMinWeight wb Δ001 564 ∧ ∃ m ∈ Δ001.support, Finsupp.weight wb m = 564) ∧
    HasMinWeight w P001 282 ∧
    ((∑ i : Fin 4, w i : ℕ) : ℚ) - 282 = 1 ∧
    (∀ t : ℚ, ((∑ i : Fin 4, w i : ℕ) : ℚ) - 282 - t * 564 = 1 - 564 * t) ∧
    (∀ t : ℚ, 0 < 1 - 564 * t ↔ t < 1 / 564) := by
  intro f g Δ g001 g100 g010 w wb P001 Δ001
  have hX0 : IsHomogeneous (X 0 : MvPolynomial (Fin 3) ℂ) 1 := isHomogeneous_X ℂ 0
  have hX1 : IsHomogeneous (X 1 : MvPolynomial (Fin 3) ℂ) 1 := isHomogeneous_X ℂ 1
  have hX2 : IsHomogeneous (X 2 : MvPolynomial (Fin 3) ℂ) 1 := isHomogeneous_X ℂ 2
  have hg18 : IsHomogeneous g 18 := by
    have hf3a : IsHomogeneous (X 0 * X 2 ^ 6 : MvPolynomial (Fin 3) ℂ) 7 := by
      simpa using hX0.mul (hX2.pow 6)
    have hf3b : IsHomogeneous (X 1 ^ 7 : MvPolynomial (Fin 3) ℂ) 7 := by
      simpa using hX1.pow 7
    have hf3 : IsHomogeneous (X 0 * X 2 ^ 6 + X 1 ^ 7 : MvPolynomial (Fin 3) ℂ) 7 :=
      hf3a.add hf3b
    have hf4 : IsHomogeneous (X 0 + X 1 + X 2 : MvPolynomial (Fin 3) ℂ) 1 :=
      (hX0.add hX1).add hX2
    simpa [g, cy3P2TangentM7G] using (((hX0.pow 5).mul (hX1.pow 5)).mul hf3).mul hf4
  have hΔ36 : IsHomogeneous Δ 36 := by
    have hΔeq : Δ = C 27 * g ^ 2 := by
      simp [Δ, weierstrassDiscriminant, f, map_ofNat]
    rw [hΔeq]
    simpa using (isHomogeneous_C _ (27 : ℂ)).mul (hg18.pow 2)
  have hevΔ : eval ![1, 1, 1] Δ = 972 := by
    simp [Δ, weierstrassDiscriminant, f, g, cy3P2TangentM7G]
    norm_num
  have hno_Xi : ∀ i : Fin 3, ¬ (X i ^ 6 ∣ g) := fun i =>
    cy3P2TangentM7G_no_sixth_power_dvd (X i) (prime_X_mv i).not_isUnit
  -- Decompositions of the three dehomogenizations
  have hg001_eq : g001 = X 0 ^ 6 * X 1 ^ 5 +
      (X 0 ^ 5 * X 1 ^ 12 + X 0 ^ 5 * X 1 ^ 5 * (X 0 + X 1 ^ 7) * (X 0 + X 1)) := by
    simp [g001, g, cy3P2TangentM7G]
    ring
  have hg100_eq : g100 = X 0 ^ 5 * X 1 ^ 6 +
      (X 0 ^ 12 + X 0 ^ 5 * (X 1 ^ 6 + X 0 ^ 7) * (X 0 + X 1)) := by
    simp [g100, g, cy3P2TangentM7G]
    ring
  have hg010_eq : g010 = X 0 ^ 5 * 1 +
      (X 0 ^ 5 * X 0 * X 1 ^ 6 + X 0 ^ 5 * (X 0 * X 1 ^ 6 + 1) * (X 0 + X 1)) := by
    simp [g010, g, cy3P2TangentM7G]
    ring
  -- Helper weight facts on `MvPolynomial (Fin 2) ℂ`
  have hx0_1 : HasMinWeight (fun _ => 1) (X 0 : MvPolynomial (Fin 2) ℂ) 1 :=
    HasMinWeight.of_isWeightedHomogeneous (isWeightedHomogeneous_X ℂ _ 0)
  have hx1_1 : HasMinWeight (fun _ => 1) (X 1 : MvPolynomial (Fin 2) ℂ) 1 :=
    HasMinWeight.of_isWeightedHomogeneous (isWeightedHomogeneous_X ℂ _ 1)
  have h1_0 : HasMinWeight (fun _ => 1) (1 : MvPolynomial (Fin 2) ℂ) 0 :=
    HasMinWeight.of_isWeightedHomogeneous (isWeightedHomogeneous_one ℂ _)
  -- `[0:0:1]`: min total degree 11
  have h001_min : HasMinWeight (fun _ => 1) g001 11 := by
    rw [hg001_eq]
    have hlead : HasMinWeight (fun _ => 1) (X 0 ^ 6 * X 1 ^ 5 : MvPolynomial (Fin 2) ℂ) 11 := by
      simpa using (hx0_1.pow 6).mul (hx1_1.pow 5)
    have htail1 : HasMinWeight (fun _ => 1) (X 0 ^ 5 * X 1 ^ 12 : MvPolynomial (Fin 2) ℂ) 11 :=
      (by simpa using (hx0_1.pow 5).mul (hx1_1.pow 12) : HasMinWeight _ _ 17).mono (by decide)
    have htail2 : HasMinWeight (fun _ => 1)
        (X 0 ^ 5 * X 1 ^ 5 * (X 0 + X 1 ^ 7) * (X 0 + X 1) : MvPolynomial (Fin 2) ℂ) 11 := by
      have hf3 : HasMinWeight (fun _ => 1) (X 0 + X 1 ^ 7 : MvPolynomial (Fin 2) ℂ) 1 :=
        hx0_1.add ((by simpa using hx1_1.pow 7 : HasMinWeight _ _ 7).mono (by decide))
      have hf4 : HasMinWeight (fun _ => 1) (X 0 + X 1 : MvPolynomial (Fin 2) ℂ) 1 :=
        hx0_1.add hx1_1
      exact (by simpa using (((hx0_1.pow 5).mul (hx1_1.pow 5)).mul hf3).mul hf4 :
        HasMinWeight _ _ 12).mono (by decide)
    exact hlead.add (htail1.add htail2)
  have h001_att : ∃ m ∈ g001.support, Finsupp.weight (fun _ => 1) m = 11 := by
    set m0 : Fin 2 →₀ ℕ := Finsupp.single 0 6 + Finsupp.single 1 5
    refine ⟨m0, mem_support_iff.mpr ?_, weight_ones_pair 6 5⟩
    have htail : HasMinWeight (fun _ => 1)
        (X 0 ^ 5 * X 1 ^ 12 + X 0 ^ 5 * X 1 ^ 5 * (X 0 + X 1 ^ 7) * (X 0 + X 1) :
          MvPolynomial (Fin 2) ℂ) 12 := by
      have h1 : HasMinWeight (fun _ => 1) (X 0 ^ 5 * X 1 ^ 12 : MvPolynomial (Fin 2) ℂ) 12 :=
        (by simpa using (hx0_1.pow 5).mul (hx1_1.pow 12) : HasMinWeight _ _ 17).mono (by decide)
      have hf3 : HasMinWeight (fun _ => 1) (X 0 + X 1 ^ 7 : MvPolynomial (Fin 2) ℂ) 1 :=
        hx0_1.add ((by simpa using hx1_1.pow 7 : HasMinWeight _ _ 7).mono (by decide))
      have h2 : HasMinWeight (fun _ => 1)
          (X 0 ^ 5 * X 1 ^ 5 * (X 0 + X 1 ^ 7) * (X 0 + X 1) : MvPolynomial (Fin 2) ℂ) 12 := by
        simpa using (((hx0_1.pow 5).mul (hx1_1.pow 5)).mul hf3).mul (hx0_1.add hx1_1)
      exact h1.add h2
    rw [hg001_eq, mv_coeff_add, htail.coeff_eq_zero_of_lt (by rw [weight_ones_pair 6 5]; decide),
      add_zero, coeff_X0_pow_mul_X1_pow]
    simp [m0]
  -- `[1:0:0]`: min total degree 11
  have h100_min : HasMinWeight (fun _ => 1) g100 11 := by
    rw [hg100_eq]
    have hlead : HasMinWeight (fun _ => 1) (X 0 ^ 5 * X 1 ^ 6 : MvPolynomial (Fin 2) ℂ) 11 := by
      simpa using (hx0_1.pow 5).mul (hx1_1.pow 6)
    have htail1 : HasMinWeight (fun _ => 1) (X 0 ^ 12 : MvPolynomial (Fin 2) ℂ) 11 :=
      (by simpa using hx0_1.pow 12 : HasMinWeight _ _ 12).mono (by decide)
    have hf3 : HasMinWeight (fun _ => 1) (X 1 ^ 6 + X 0 ^ 7 : MvPolynomial (Fin 2) ℂ) 6 :=
      (by simpa using hx1_1.pow 6 : HasMinWeight _ _ 6).add
        ((by simpa using hx0_1.pow 7 : HasMinWeight _ _ 7).mono (by decide))
    have htail2 : HasMinWeight (fun _ => 1)
        (X 0 ^ 5 * (X 1 ^ 6 + X 0 ^ 7) * (X 0 + X 1) : MvPolynomial (Fin 2) ℂ) 11 :=
      (by simpa using ((hx0_1.pow 5).mul hf3).mul (hx0_1.add hx1_1) :
        HasMinWeight _ _ 12).mono (by decide)
    exact hlead.add (htail1.add htail2)
  have h100_att : ∃ m ∈ g100.support, Finsupp.weight (fun _ => 1) m = 11 := by
    set m0 : Fin 2 →₀ ℕ := Finsupp.single 0 5 + Finsupp.single 1 6
    refine ⟨m0, mem_support_iff.mpr ?_, weight_ones_pair 5 6⟩
    have hf3 : HasMinWeight (fun _ => 1) (X 1 ^ 6 + X 0 ^ 7 : MvPolynomial (Fin 2) ℂ) 6 :=
      (by simpa using hx1_1.pow 6 : HasMinWeight _ _ 6).add
        ((by simpa using hx0_1.pow 7 : HasMinWeight _ _ 7).mono (by decide))
    have htail : HasMinWeight (fun _ => 1)
        (X 0 ^ 12 + X 0 ^ 5 * (X 1 ^ 6 + X 0 ^ 7) * (X 0 + X 1) : MvPolynomial (Fin 2) ℂ) 12 :=
      (by simpa using hx0_1.pow 12 : HasMinWeight _ _ 12).add
        (by simpa using ((hx0_1.pow 5).mul hf3).mul (hx0_1.add hx1_1))
    rw [hg100_eq, mv_coeff_add, htail.coeff_eq_zero_of_lt (by rw [weight_ones_pair 5 6]; decide),
      add_zero, coeff_X0_pow_mul_X1_pow]
    simp [m0]
  -- `[0:1:0]`: min total degree 5
  have h010_min : HasMinWeight (fun _ => 1) g010 5 := by
    rw [hg010_eq]
    have hlead : HasMinWeight (fun _ => 1) (X 0 ^ 5 * 1 : MvPolynomial (Fin 2) ℂ) 5 := by
      simpa using (hx0_1.pow 5).mul h1_0
    have htail1 : HasMinWeight (fun _ => 1) (X 0 ^ 5 * X 0 * X 1 ^ 6 : MvPolynomial (Fin 2) ℂ) 5 :=
      (by simpa using ((hx0_1.pow 5).mul hx0_1).mul (hx1_1.pow 6) :
        HasMinWeight _ _ 12).mono (by decide)
    have hf3 : HasMinWeight (fun _ => 1) (X 0 * X 1 ^ 6 + 1 : MvPolynomial (Fin 2) ℂ) 0 :=
      ((by simpa using hx0_1.mul (hx1_1.pow 6) : HasMinWeight _ _ 7).mono (by decide)).add h1_0
    have htail2 : HasMinWeight (fun _ => 1)
        (X 0 ^ 5 * (X 0 * X 1 ^ 6 + 1) * (X 0 + X 1) : MvPolynomial (Fin 2) ℂ) 5 :=
      (by simpa using ((hx0_1.pow 5).mul hf3).mul (hx0_1.add hx1_1) :
        HasMinWeight _ _ 6).mono (by decide)
    exact hlead.add (htail1.add htail2)
  have h010_att : ∃ m ∈ g010.support, Finsupp.weight (fun _ => 1) m = 5 := by
    set m0 : Fin 2 →₀ ℕ := Finsupp.single 0 5 + Finsupp.single 1 0
    refine ⟨m0, mem_support_iff.mpr ?_, weight_ones_pair 5 0⟩
    have hf3 : HasMinWeight (fun _ => 1) (X 0 * X 1 ^ 6 + 1 : MvPolynomial (Fin 2) ℂ) 0 :=
      ((by simpa using hx0_1.mul (hx1_1.pow 6) : HasMinWeight _ _ 7).mono (by decide)).add h1_0
    have htail : HasMinWeight (fun _ => 1)
        (X 0 ^ 5 * X 0 * X 1 ^ 6 + X 0 ^ 5 * (X 0 * X 1 ^ 6 + 1) * (X 0 + X 1) :
          MvPolynomial (Fin 2) ℂ) 6 :=
      ((by simpa using ((hx0_1.pow 5).mul hx0_1).mul (hx1_1.pow 6) :
        HasMinWeight _ _ 12).mono (by decide)).add
        (by simpa using ((hx0_1.pow 5).mul hf3).mul (hx0_1.add hx1_1))
    rw [hg010_eq, mv_coeff_add, htail.coeff_eq_zero_of_lt (by rw [weight_ones_pair 5 0]; decide),
      add_zero]
    have hm1 : (X 0 ^ 5 * 1 : MvPolynomial (Fin 2) ℂ) = X 0 ^ 5 * X 1 ^ 0 := by simp
    rw [hm1, coeff_X0_pow_mul_X1_pow]
    simp [m0]
  -- `[0:0:1]` weighted order under `wb = ![42, 6]`
  have hxs_wb : HasMinWeight wb (X 0 : MvPolynomial (Fin 2) ℂ) 42 :=
    HasMinWeight.of_isWeightedHomogeneous (by simpa [wb] using isWeightedHomogeneous_X ℂ wb 0)
  have hxt_wb : HasMinWeight wb (X 1 : MvPolynomial (Fin 2) ℂ) 6 :=
    HasMinWeight.of_isWeightedHomogeneous (by simpa [wb] using isWeightedHomogeneous_X ℂ wb 1)
  have hwt_wb : ∀ a b : ℕ,
      Finsupp.weight wb (Finsupp.single 0 a + Finsupp.single 1 b) = 42 * a + 6 * b := by
    intro a b
    rw [map_add, Finsupp.weight_single, Finsupp.weight_single]
    simp [wb]
    ring
  have hg001_decomp : g001 =
      (X 0 ^ 6 * X 1 ^ 5 + X 0 ^ 5 * X 1 ^ 12) +
      X 0 ^ 5 * X 1 ^ 5 * (X 0 + X 1 ^ 7) * (X 0 + X 1) := by
    simp [g001, g, cy3P2TangentM7G]
    ring
  have hlead_282 : IsWeightedHomogeneous wb
      (X 0 ^ 6 * X 1 ^ 5 + X 0 ^ 5 * X 1 ^ 12 : MvPolynomial (Fin 2) ℂ) 282 := by
    have hs : IsWeightedHomogeneous wb (X 0 : MvPolynomial (Fin 2) ℂ) 42 := by
      simpa [wb] using isWeightedHomogeneous_X ℂ wb 0
    have ht : IsWeightedHomogeneous wb (X 1 : MvPolynomial (Fin 2) ℂ) 6 := by
      simpa [wb] using isWeightedHomogeneous_X ℂ wb 1
    have h1 : IsWeightedHomogeneous wb (X 0 ^ 6 * X 1 ^ 5 : MvPolynomial (Fin 2) ℂ) 282 := by
      simpa using (hs.pow 6).mul (ht.pow 5)
    have h2 : IsWeightedHomogeneous wb (X 0 ^ 5 * X 1 ^ 12 : MvPolynomial (Fin 2) ℂ) 282 := by
      simpa using (hs.pow 5).mul (ht.pow 12)
    exact h1.add h2
  have htail_288 : HasMinWeight wb
      (X 0 ^ 5 * X 1 ^ 5 * (X 0 + X 1 ^ 7) * (X 0 + X 1) : MvPolynomial (Fin 2) ℂ) 288 := by
    have hs : HasMinWeight wb (X 0 : MvPolynomial (Fin 2) ℂ) 42 := hxs_wb
    have ht : HasMinWeight wb (X 1 : MvPolynomial (Fin 2) ℂ) 6 := hxt_wb
    have hf3 : HasMinWeight wb (X 0 + X 1 ^ 7 : MvPolynomial (Fin 2) ℂ) 42 :=
      hs.add (by simpa using ht.pow 7)
    have hf4 : HasMinWeight wb (X 0 + X 1 : MvPolynomial (Fin 2) ℂ) 6 :=
      (hs.mono (by decide)).add ht
    simpa using (((hs.pow 5).mul (ht.pow 5)).mul hf3).mul hf4
  have hg001_wmin : HasMinWeight wb g001 282 := by
    rw [hg001_decomp]
    exact (HasMinWeight.of_isWeightedHomogeneous hlead_282).add (htail_288.mono (by decide))
  have hg001_watt : ∃ m ∈ g001.support, Finsupp.weight wb m = 282 := by
    set m0 : Fin 2 →₀ ℕ := Finsupp.single 0 6 + Finsupp.single 1 5
    have hmw : Finsupp.weight wb m0 = 282 := by rw [hwt_wb]
    refine ⟨m0, mem_support_iff.mpr ?_, hmw⟩
    rw [hg001_decomp, mv_coeff_add, htail_288.coeff_eq_zero_of_lt (by rw [hmw]; decide), add_zero,
      mv_coeff_add, coeff_X0_pow_mul_X1_pow, coeff_X0_pow_mul_X1_pow]
    have hne : Finsupp.single (0 : Fin 2) 5 + Finsupp.single 1 12 ≠ m0 := by
      intro h
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simp [m0] at this
    simp [m0, hne]
  have hΔ001_eq : Δ001 = C 27 * g001 ^ 2 := by
    simp [Δ001, weierstrassDiscriminant, map_ofNat]
  have hΔ001_wmin : HasMinWeight wb Δ001 564 := by
    rw [hΔ001_eq]
    simpa using (hg001_wmin.pow 2).C_mul (27 : ℂ)
  have hΔ001_watt : ∃ m ∈ Δ001.support, Finsupp.weight wb m = 564 := by
    set m0 : Fin 2 →₀ ℕ := Finsupp.single 0 12 + Finsupp.single 1 10
    have hmw : Finsupp.weight wb m0 = 564 := by rw [hwt_wb]
    refine ⟨m0, mem_support_iff.mpr ?_, hmw⟩
    set L : MvPolynomial (Fin 2) ℂ := X 0 ^ 6 * X 1 ^ 5 + X 0 ^ 5 * X 1 ^ 12
    set T : MvPolynomial (Fin 2) ℂ := X 0 ^ 5 * X 1 ^ 5 * (X 0 + X 1 ^ 7) * (X 0 + X 1)
    have hL282 : HasMinWeight wb L 282 := HasMinWeight.of_isWeightedHomogeneous hlead_282
    have hT564 : HasMinWeight wb (C 27 * (2 * L * T + T ^ 2)) 565 := by
      have h1 : HasMinWeight wb (2 * L * T) 570 := by
        have h2 : (2 : MvPolynomial (Fin 2) ℂ) = C 2 := (map_ofNat C 2).symm
        rw [h2, mul_assoc]
        exact (by simpa using hL282.mul htail_288 : HasMinWeight _ _ 570).C_mul 2
      have h2 : HasMinWeight wb (T ^ 2) 570 :=
        (by simpa using htail_288.pow 2 : HasMinWeight _ _ 576).mono (by decide)
      exact ((h1.add h2).mono (by decide)).C_mul (27 : ℂ)
    have hΔ_decomp : Δ001 = C 27 * L ^ 2 + C 27 * (2 * L * T + T ^ 2) := by
      rw [hΔ001_eq, hg001_decomp]
      ring
    rw [hΔ_decomp, mv_coeff_add, hT564.coeff_eq_zero_of_lt (by rw [hmw]; decide), add_zero,
      coeff_C_mul]
    have hL2 : L ^ 2 = X 0 ^ 12 * X 1 ^ 10 + (2 * (X 0 ^ 11 * X 1 ^ 17) + X 0 ^ 10 * X 1 ^ 24) := by
      simp only [L]; ring
    rw [hL2, mv_coeff_add, coeff_X0_pow_mul_X1_pow, mv_coeff_add]
    have hne1 : Finsupp.single (0 : Fin 2) 11 + Finsupp.single 1 17 ≠ m0 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [m0] at this
    have hne2 : Finsupp.single (0 : Fin 2) 10 + Finsupp.single 1 24 ≠ m0 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [m0] at this
    have hc1 : (2 * (X 0 ^ 11 * X 1 ^ 17) : MvPolynomial (Fin 2) ℂ).coeff m0 = 0 := by
      rw [show (2 : MvPolynomial (Fin 2) ℂ) = C 2 from (map_ofNat C 2).symm,
        coeff_C_mul, coeff_X0_pow_mul_X1_pow]
      simp [hne1]
    have hc2 : (X 0 ^ 10 * X 1 ^ 24 : MvPolynomial (Fin 2) ℂ).coeff m0 = 0 := by
      rw [coeff_X0_pow_mul_X1_pow]
      simp [hne2]
    rw [hc1, hc2]
    simp [m0]
  -- Total-space `P001` minimal weighted order 282
  have hP001_wmin : HasMinWeight w P001 282 := by
    have hlift : HasMinWeight w (baseLift g001) 282 := by
      have hsum : g001 = ∑ m ∈ g001.support, monomial m (g001.coeff m) := g001.as_sum
      rw [hsum, map_sum]
      have aux : ∀ s : Finset (Fin 2 →₀ ℕ), (∀ m ∈ s, m ∈ g001.support) →
          HasMinWeight w (∑ m ∈ s, baseLift (monomial m (g001.coeff m))) 282 := by
        intro s hs
        induction s using Finset.cons_induction with
        | empty =>
          intro m hm; simp at hm
        | cons a s ha ih =>
          rw [Finset.sum_cons]
          have hterm : HasMinWeight w (baseLift (monomial a (g001.coeff a))) 282 := by
            have hwt_a : 282 ≤ Finsupp.weight wb a := hg001_wmin a (hs a (Finset.mem_cons_self _ _))
            have hmon : baseLift (monomial a (g001.coeff a)) =
                C (g001.coeff a) *
                  ∏ i ∈ a.support, (X i.succ.succ : MvPolynomial (Fin 4) ℂ) ^ a i := by
              rw [monomial_eq, Finsupp.prod, map_mul, map_prod]
              simp only [baseLift, map_pow, aeval_C, aeval_X, algebraMap_eq]
            rw [hmon]
            have hprod_wt :
                IsWeightedHomogeneous w
                  (∏ i ∈ a.support, (X i.succ.succ : MvPolynomial (Fin 4) ℂ) ^ a i)
                  (∑ i ∈ a.support, a i * w i.succ.succ) := by
              refine Finset.induction_on a.support ?_ ?_
              · simp [isWeightedHomogeneous_one]
              · intro j t hjt iht
                rw [Finset.prod_insert hjt, Finset.sum_insert hjt]
                exact ((isWeightedHomogeneous_X ℂ w j.succ.succ).pow (a j)).mul iht
            have hdeg_eq : ∑ i ∈ a.support, a i * w i.succ.succ = Finsupp.weight wb a := by
              simp [Finsupp.weight_apply, Finsupp.sum, w, wb, smul_eq_mul]
            rw [hdeg_eq] at hprod_wt
            exact ((HasMinWeight.of_isWeightedHomogeneous hprod_wt).mono hwt_a).C_mul _
          exact hterm.add (ih fun m hm => hs m (Finset.mem_cons_of_mem hm))
      exact aux g001.support (fun _ h => h)
    have hy2 : HasMinWeight w (X 1 ^ 2 : MvPolynomial (Fin 4) ℂ) 282 :=
      HasMinWeight.of_isWeightedHomogeneous (by simpa [w] using (isWeightedHomogeneous_X ℂ w 1).pow 2)
    have hx3 : HasMinWeight w (X 0 ^ 3 : MvPolynomial (Fin 4) ℂ) 282 :=
      HasMinWeight.of_isWeightedHomogeneous (by simpa [w] using (isWeightedHomogeneous_X ℂ w 0).pow 3)
    have hPeq : P001 = X 1 ^ 2 - X 0 ^ 3 - baseLift g001 := by
      simp [P001, weierstrassTotalEq]
    rw [hPeq]
    exact (hy2.sub hx3).sub hlift
  have hwsum : ((∑ i : Fin 4, w i : ℕ) : ℚ) = 283 := by norm_num [w, Fin.sum_univ_four]
  refine ⟨hg18, hΔ36, hevΔ, hno_Xi, cy3P2TangentM7G_no_sixth_power_dvd,
    ⟨h001_min, h001_att⟩, ⟨h100_min, h100_att⟩, ⟨h010_min, h010_att⟩,
    ⟨hg001_wmin, hg001_watt⟩, ⟨hΔ001_wmin, hΔ001_watt⟩, hP001_wmin,
    by rw [hwsum]; norm_num, fun t => by rw [hwsum]; ring, ?_⟩
  intro t
  constructor <;> intro h <;> linarith

end TangentIIstarFamily

end BirkarProblem6.StringTheory

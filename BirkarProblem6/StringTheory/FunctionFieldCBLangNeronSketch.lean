import Mathlib
import BirkarProblem6.StringTheory.ScalarDiscConverseFunctionField

/-!
# Conditional formalization of `ℂ(B)` derivation closure and elliptic-curve Lang–Néron (§9)

This module provides a zero-placeholder, conditional Lean 4 formalization mirroring Part 1 of
`docs/NaturalLanguageProofs_CB_Leray_MathQ1Q3.md`. Repository CI (`gate.sh`) forbids literal
unproved placeholders, so every unformalized literature input is packaged explicitly as a
hypothesis `structure` / `Prop`, while all algebraic and descent deductions are proved
unconditionally with standard axioms only.

## Contents

1. **Unconditional algebraic derivation-kernel lemmas (§1.1):**
   - `polyCoeffDeriv`: coefficientwise application of `d : Derivation k L L` to `Polynomial L`.
   - `deriv_aeval_eq`: Leibniz / chain rule
     `D (aeval x Q) = aeval x (polyCoeffDeriv d Q) + aeval x (derivative Q) * D x`.
   - `mem_base_of_deriv_eq_zero`: if `k` is algebraically closed, `ker d = k`, `D` extends `d`
     to an algebraic extension `F / L`, and `D x = 0`, then `x ∈ algebraMap k F`.
   - `mem_base_of_forall_deriv_eq_zero`: multi-derivation version for higher-dimensional bases
     `dim B = n ≥ 1` (`⋂_i ker D_i = k`).
   - `discDerivation_of_sep_extension` and `scalarDisc_descends_of_family`: connect directly to
     `ScalarDiscConverseFunctionField.ScalarDiscBoundaryAt` and
     `mvDeriv_eq_zero_of_not_sixth_power`.

2. **Conditional characteristic-0 `ℂ(B)` elliptic-curve Lang–Néron (§1.2):**
   - `NonIsotrivialLangNeronInput`: packages `χ(𝒪_S) > 0`, Leray `Pic⁰(C) ≃+ Pic⁰(S)`,
     Shioda–Tate quotient `E(k(C)) ≃+ NS(S) ⧸ T_vert`, and finite generation of `NS(S)`.
   - `IsotrivialLangNeronInput`: packages the finite Galois twist `E_{K'} ≅ E₀ × K'`,
     Albanese embedding `E₀(K') ⧸ E₀(ℂ) ↪ Hom(Alb(B'), E₀)`, and trivial vs. finite-kernel twist.
   - `nonIsotrivial_langNeron_fg`, `isotrivial_langNeron_fg`, `elliptic_langNeron_dichotomy`,
     and `shioda_tate_rank_bound`: proved unconditionally from those explicit inputs.

## Honest boundary

This module does **not** construct the unique extension of `d/dt` across an arbitrary finite
separable extension `F / k(t)` in Lean, nor does it prove Néron–Severi finiteness, the
Noether–Ogg–Shafarevich formula, or the general `g`-dimensional Lang–Néron theorem.
-/

namespace BirkarProblem6.StringTheory.FunctionFieldCBLangNeron

noncomputable section

set_option autoImplicit false

/-! ## 1. Coefficientwise derivation on `Polynomial L` and `ker D = k` for algebraic extensions -/

section DerivKernel

variable {k L F : Type*} [Field k] [Field L] [Field F]
  [Algebra k L] [Algebra L F] [Algebra k F] [IsScalarTower k L F]

/-- Apply a `k`-derivation `d : Derivation k L L` coefficientwise to a polynomial `Q : Polynomial L`. -/
def polyCoeffDeriv (d : Derivation k L L) (Q : Polynomial L) : Polynomial L :=
  ∑ i ∈ Q.support, Polynomial.monomial i (d (Q.coeff i))

@[simp]
theorem coeff_polyCoeffDeriv (d : Derivation k L L) (Q : Polynomial L) (n : ℕ) :
    (polyCoeffDeriv d Q).coeff n = d (Q.coeff n) := by
  classical
  unfold polyCoeffDeriv
  rw [Polynomial.finset_sum_coeff]
  by_cases hn : n ∈ Q.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hi
      rw [Polynomial.coeff_monomial, if_neg hi]
    · intro habs; exact (habs hn).elim
  · rw [Finset.sum_eq_zero]
    · have h0 : Q.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      rw [h0, map_zero]
    · intro i hi
      have hne : i ≠ n := fun h => hn (h ▸ hi)
      rw [Polynomial.coeff_monomial, if_neg hne]

theorem polyCoeffDeriv_add (d : Derivation k L L) (P Q : Polynomial L) :
    polyCoeffDeriv d (P + Q) = polyCoeffDeriv d P + polyCoeffDeriv d Q := by
  ext n
  simp [Polynomial.coeff_add, map_add]

theorem polyCoeffDeriv_C (d : Derivation k L L) (a : L) :
    polyCoeffDeriv d (Polynomial.C a) = Polynomial.C (d a) := by
  ext n
  cases n with
  | zero => simp
  | succ m => simp

theorem polyCoeffDeriv_X (d : Derivation k L L) :
    polyCoeffDeriv d (Polynomial.X : Polynomial L) = 0 := by
  ext n
  by_cases h : n = 1
  · subst h; simp
  · simp [Polynomial.coeff_X_of_ne_one h]

theorem polyCoeffDeriv_monomial (d : Derivation k L L) (n : ℕ) (a : L) :
    polyCoeffDeriv d (Polynomial.monomial n a) = Polynomial.monomial n (d a) := by
  ext m
  by_cases h : m = n
  · subst h; simp
  · simp [Polynomial.coeff_monomial, h]

theorem polyCoeffDeriv_eq_zero_iff (d : Derivation k L L) (Q : Polynomial L) :
    polyCoeffDeriv d Q = 0 ↔ ∀ n : ℕ, d (Q.coeff n) = 0 := by
  constructor
  · intro h n
    have := congrArg (fun p : Polynomial L => p.coeff n) h
    simpa using this
  · intro h
    ext n
    simp [h n]

/-- If `Q` is monic, then `polyCoeffDeriv d Q` is either `0` or has strictly smaller `natDegree`
(hence strictly smaller `degree`) than `Q`. -/
theorem polyCoeffDeriv_monic_degree_lt (d : Derivation k L L) {Q : Polynomial L} (hQ : Q.Monic) :
    polyCoeffDeriv d Q = 0 ∨ (polyCoeffDeriv d Q).degree < Q.degree := by
  by_cases hz : polyCoeffDeriv d Q = 0
  · exact Or.inl hz
  · right
    have hcoeff : ∀ n : ℕ, Q.natDegree ≤ n → (polyCoeffDeriv d Q).coeff n = 0 := by
      intro n hn
      rw [coeff_polyCoeffDeriv]
      by_cases heq : n = Q.natDegree
      · subst heq
        rw [hQ.coeff_natDegree, Derivation.map_one_eq_zero]
      · have hgt : Q.natDegree < n := lt_of_le_of_ne hn (Ne.symm heq)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
    rw [Polynomial.degree_eq_natDegree hz, Polynomial.degree_eq_natDegree hQ.ne_zero]
    have hlt : (polyCoeffDeriv d Q).natDegree < Q.natDegree := by
      by_contra hge
      push Not at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hz (hcoeff _ hge)
    exact_mod_cast hlt

/-- **Chain rule for a derivation extending `d`:**
`D(Q(x)) = Q^d(x) + Q'(x) · D(x)`. -/
theorem deriv_aeval_eq (D : Derivation k F F) (d : Derivation k L L)
    (hcompat : ∀ a : L, D (algebraMap L F a) = algebraMap L F (d a))
    (x : F) (Q : Polynomial L) :
    D (Polynomial.aeval x Q) =
      Polynomial.aeval x (polyCoeffDeriv d Q) +
        Polynomial.aeval x (Polynomial.derivative Q) * D x := by
  induction Q using Polynomial.induction_on' with
  | add P R hP hR =>
    simp only [map_add, polyCoeffDeriv_add, Polynomial.derivative_add, hP, hR]
    ring
  | monomial n a =>
    rw [polyCoeffDeriv_monomial, Polynomial.derivative_monomial]
    simp only [Polynomial.aeval_monomial]
    rw [Derivation.leibniz, hcompat]
    have hpow : D (x ^ n) = (n : F) * x ^ (n - 1) * D x := by
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, Derivation.leibniz, ihm]
        cases m with
        | zero => simp
        | succ r =>
          simp only [Nat.add_sub_cancel, smul_eq_mul]
          push_cast
          ring
    rw [hpow]
    simp only [smul_eq_mul, map_mul, map_natCast]
    ring

/-- **Unconditional algebraic-element kernel lemma (Theorem 1.1 step 3).**
If `k` is algebraically closed, `ker d = k`, `D : Derivation k F F` extends `d : Derivation k L L`,
and `x ∈ F` is algebraic over `L` with `D x = 0`, then `x` lies in `algebraMap k F`. -/
theorem mem_base_of_deriv_eq_zero [IsAlgClosed k]
    (D : Derivation k F F) (d : Derivation k L L)
    (hker_d : ∀ a : L, d a = 0 → ∃ c : k, algebraMap k L c = a)
    (hcompat : ∀ a : L, D (algebraMap L F a) = algebraMap L F (d a))
    {x : F} (halg : IsAlgebraic L x) (hDx : D x = 0) :
    ∃ c : k, algebraMap k F c = x := by
  let Q : Polynomial L := minpoly L x
  have hQ_monic : Q.Monic := minpoly.monic halg.isIntegral
  have hQ_aeval : Polynomial.aeval x Q = 0 := minpoly.aeval L x
  have hderiv : Polynomial.aeval x (polyCoeffDeriv d Q) = 0 := by
    have h := deriv_aeval_eq D d hcompat x Q
    rw [hQ_aeval, map_zero, hDx, mul_zero, add_zero] at h
    exact h.symm
  have hQd_zero : polyCoeffDeriv d Q = 0 := by
    rcases polyCoeffDeriv_monic_degree_lt d hQ_monic with hz | hlt
    · exact hz
    · exfalso
      have hne : polyCoeffDeriv d Q ≠ 0 := by
        intro hz
        rw [hz, Polynomial.degree_zero] at hlt
        exact not_lt_of_ge bot_le hlt
      exact not_le_of_gt hlt (minpoly.degree_le_of_ne_zero L x hne hderiv)
  have hcoeff_k : ∀ n : ℕ, ∃ c : k, algebraMap k L c = Q.coeff n := fun n =>
    hker_d (Q.coeff n) ((polyCoeffDeriv_eq_zero_iff d Q).mp hQd_zero n)
  choose cfun hcfun using hcoeff_k
  let Q0 : Polynomial k := ∑ i ∈ Q.support, Polynomial.monomial i (cfun i)
  have hmap_Q0 : Q0.map (algebraMap k L) = Q := by
    ext n
    classical
    simp only [Q0, Polynomial.coeff_map, Polynomial.finset_sum_coeff]
    by_cases hn : n ∈ Q.support
    · rw [Finset.sum_eq_single n]
      · simp [hcfun n]
      · intro i _ hi
        rw [Polynomial.coeff_monomial, if_neg hi]
      · intro habs; exact (habs hn).elim
    · rw [Finset.sum_eq_zero, map_zero]
      · exact (Polynomial.notMem_support_iff.mp hn).symm
      · intro i hi
        have hne : i ≠ n := fun h => hn (h ▸ hi)
        rw [Polynomial.coeff_monomial, if_neg hne]
  have hQ0_monic : Q0.Monic :=
    (Polynomial.monic_map_iff (f := algebraMap k L)).mp (hmap_Q0 ▸ hQ_monic)
  have hQ0_fac : Q0 = (Q0.roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
    (IsAlgClosed.splits Q0).eq_prod_roots_of_monic hQ0_monic
  have hQ0_aeval : Polynomial.aeval x Q0 = 0 := by
    rw [← Polynomial.aeval_map_algebraMap L x Q0, hmap_Q0]
    exact hQ_aeval
  rw [hQ0_fac, map_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at hQ0_aeval
  simp only [Multiset.mem_map, Function.comp_def, map_sub,
    Polynomial.aeval_X, Polynomial.aeval_C] at hQ0_aeval
  obtain ⟨r, _, hr⟩ := hQ0_aeval
  exact ⟨r, (sub_eq_zero.mp hr).symm⟩

/-- **Multi-derivation intersection kernel lemma (Corollary 1.2).**
For a smooth irreducible variety `B / k` of dimension `n ≥ 1`, extending the partial derivatives
`∂/∂t_i` on `k(t_1, …, t_n)` to `D_i` on the algebraic extension `F = k(B)` yields
`⋂_i ker D_i = k`. -/
theorem mem_base_of_forall_deriv_eq_zero [IsAlgClosed k] {ι : Type*}
    (D : ι → Derivation k F F) (d : ι → Derivation k L L)
    (hker_d : ∀ a : L, (∀ i : ι, d i a = 0) → ∃ c : k, algebraMap k L c = a)
    (hcompat : ∀ (i : ι) (a : L), D i (algebraMap L F a) = algebraMap L F (d i a))
    {x : F} (halg : IsAlgebraic L x) (hDx : ∀ i : ι, D i x = 0) :
    ∃ c : k, algebraMap k F c = x := by
  let Q : Polynomial L := minpoly L x
  have hQ_monic : Q.Monic := minpoly.monic halg.isIntegral
  have hQ_aeval : Polynomial.aeval x Q = 0 := minpoly.aeval L x
  have hcoeff_zero : ∀ (i : ι) (n : ℕ), d i (Q.coeff n) = 0 := by
    intro i n
    have hderiv : Polynomial.aeval x (polyCoeffDeriv (d i) Q) = 0 := by
      have h := deriv_aeval_eq (D i) (d i) (hcompat i) x Q
      rw [hQ_aeval, map_zero, hDx i, mul_zero, add_zero] at h
      exact h.symm
    have hQd_zero : polyCoeffDeriv (d i) Q = 0 := by
      rcases polyCoeffDeriv_monic_degree_lt (d i) hQ_monic with hz | hlt
      · exact hz
      · exfalso
        have hne : polyCoeffDeriv (d i) Q ≠ 0 := by
          intro hz
          rw [hz, Polynomial.degree_zero] at hlt
          exact not_lt_of_ge bot_le hlt
        exact not_le_of_gt hlt (minpoly.degree_le_of_ne_zero L x hne hderiv)
    exact (polyCoeffDeriv_eq_zero_iff (d i) Q).mp hQd_zero n
  have hcoeff_k : ∀ n : ℕ, ∃ c : k, algebraMap k L c = Q.coeff n :=
    fun n => hker_d (Q.coeff n) (fun i => hcoeff_zero i n)
  choose cfun hcfun using hcoeff_k
  let Q0 : Polynomial k := ∑ i ∈ Q.support, Polynomial.monomial i (cfun i)
  have hmap_Q0 : Q0.map (algebraMap k L) = Q := by
    ext n
    classical
    simp only [Q0, Polynomial.coeff_map, Polynomial.finset_sum_coeff]
    by_cases hn : n ∈ Q.support
    · rw [Finset.sum_eq_single n]
      · simp [hcfun n]
      · intro i _ hi
        rw [Polynomial.coeff_monomial, if_neg hi]
      · intro habs; exact (habs hn).elim
    · rw [Finset.sum_eq_zero, map_zero]
      · exact (Polynomial.notMem_support_iff.mp hn).symm
      · intro i hi
        have hne : i ≠ n := fun h => hn (h ▸ hi)
        rw [Polynomial.coeff_monomial, if_neg hne]
  have hQ0_monic : Q0.Monic :=
    (Polynomial.monic_map_iff (f := algebraMap k L)).mp (hmap_Q0 ▸ hQ_monic)
  have hQ0_fac : Q0 = (Q0.roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
    (IsAlgClosed.splits Q0).eq_prod_roots_of_monic hQ0_monic
  have hQ0_aeval : Polynomial.aeval x Q0 = 0 := by
    rw [← Polynomial.aeval_map_algebraMap L x Q0, hmap_Q0]
    exact hQ_aeval
  rw [hQ0_fac, map_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at hQ0_aeval
  simp only [Multiset.mem_map, Function.comp_def, map_sub,
    Polynomial.aeval_X, Polynomial.aeval_C] at hQ0_aeval
  obtain ⟨r, _, hr⟩ := hQ0_aeval
  exact ⟨r, (sub_eq_zero.mp hr).symm⟩

/-- **Explicit hypothesis bundle for the separable-extension derivation lift** (Theorem 1.1 step 2):
for `F = k(B)` a finite separable extension of `L = k(t)` in characteristic `0`, the derivation
`d/dt` lifts uniquely to a `k`-derivation `D : Derivation k F F`. -/
structure SepDerivLiftInput (k L F : Type*) [Field k] [Field L] [Field F]
    [Algebra k L] [Algebra L F] [Algebra k F] [IsScalarTower k L F] where
  /-- Base derivation `d/dt` on `L = k(t)`. -/
  d : Derivation k L L
  /-- Its kernel is exactly `k` (already proved for `k(t)` in `ScalarDiscConverseRatFunc`). -/
  ker_d : ∀ a : L, d a = 0 → ∃ c : k, algebraMap k L c = a
  /-- Algebraic extension property of `F / L`. -/
  alg : ∀ x : F, IsAlgebraic L x
  /-- Lifted `k`-derivation `D` on `F` (unique since `Ω¹_{F/L} = 0`). -/
  D : Derivation k F F
  /-- Compatibility with `d` along `algebraMap L F`. -/
  compat : ∀ a : L, D (algebraMap L F a) = algebraMap L F (d a)

/-- Conditional construction of `DiscDerivation k F` for any smooth curve `B / k` (`k` alg. closed,
`char k = 0`), reducing `CBBaseDerivationInput` strictly to `SepDerivLiftInput`. -/
def discDerivation_of_sepLift [IsAlgClosed k] (h : SepDerivLiftInput k L F) :
    DiscDerivation k F where
  D := h.D
  ker_eq := fun x hDx =>
    mem_base_of_deriv_eq_zero h.D h.d h.ker_d h.compat (h.alg x) hDx

/-- Conditional §9 boundary theorem for any smooth irreducible curve `B / k` of arbitrary genus. -/
theorem scalarDiscBoundaryAt_of_sepLift [CharZero k] [IsAlgClosed k]
    (h : SepDerivLiftInput k L F) (σ : Type*) (Δ₀ : MvPolynomial σ k) :
    ScalarDiscBoundaryAt k F (discDerivation_of_sepLift h) σ Δ₀ :=
  scalarDiscBoundaryAt_of_discDerivation (discDerivation_of_sepLift h) σ Δ₀

/-- **Higher-dimensional descent corollary (Corollary 1.2):** if a family of derivations
`D_i : Derivation k F F` extends `d_i : Derivation k L L` with `⋂_i ker d_i = k`, and each `D_i`
kills all coefficients of `p : MvPolynomial σ F`, then `p` descends to `MvPolynomial σ k`. -/
theorem exists_map_of_forall_mvDeriv_eq_zero [IsAlgClosed k] {ι σ : Type*}
    (D : ι → Derivation k F F) (d : ι → Derivation k L L)
    (hker_d : ∀ a : L, (∀ i : ι, d i a = 0) → ∃ c : k, algebraMap k L c = a)
    (hcompat : ∀ (i : ι) (a : L), D i (algebraMap L F a) = algebraMap L F (d i a))
    (halg : ∀ x : F, IsAlgebraic L x)
    (p : MvPolynomial σ F) (hp : ∀ i : ι, mvDeriv (D i) p = 0) :
    ∃ q : MvPolynomial σ k, MvPolynomial.map (algebraMap k F) q = p := by
  have hcoeff : ∀ e : σ →₀ ℕ, ∃ c : k, algebraMap k F c = p.coeff e := fun e =>
    mem_base_of_forall_deriv_eq_zero D d hker_d hcompat (halg (p.coeff e))
      (fun i => (mvDeriv_eq_zero_iff (D i) p).mp (hp i) e)
  choose cf hcf using hcoeff
  refine ⟨∑ e ∈ p.support, MvPolynomial.monomial e (cf e), ?_⟩
  ext e
  classical
  rw [map_sum, MvPolynomial.coeff_sum]
  by_cases he : e ∈ p.support
  · rw [Finset.sum_eq_single e]
    · simp [hcf e]
    · intro e' _ hne
      simp [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, hne]
    · intro habs; exact (habs he).elim
  · rw [Finset.sum_eq_zero]
    · exact (MvPolynomial.notMem_support_iff.mp he).symm
    · intro e' he'
      have hne : e' ≠ e := fun h => he (h ▸ he')
      simp [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, hne]

end DerivKernel

/-! ## 2. Conditional characteristic-0 `ℂ(B)` elliptic-curve Lang–Néron (Theorem 1.3) -/

section EllipticLangNeron

/-- Shioda–Tate rank identity: if `E_K ≃ₗ[ℤ] NS_S ⧸ T_vert` with `NS_S` a finitely generated
free-rank `ℤ`-module, then `rank E_K + rank T_vert = rank NS_S`. -/
theorem shioda_tate_rank_eq {E_K NS_S : Type*}
    [AddCommGroup E_K] [AddCommGroup NS_S] [Module.Finite ℤ NS_S]
    (T_vert : Submodule ℤ NS_S) (e : E_K ≃ₗ[ℤ] NS_S ⧸ T_vert) :
    Module.finrank ℤ E_K + Module.finrank ℤ T_vert = Module.finrank ℤ NS_S := by
  rw [e.finrank_eq]
  exact Submodule.finrank_quotient_add_finrank T_vert

/-- Shioda–Tate rank bound: when `T_vert` contains the rank-`2` hyperbolic plane `⟨[O], [F]⟩`,
`rank E(k(C)) ≤ ρ(S) - 2`. -/
theorem shioda_tate_rank_bound {E_K NS_S : Type*}
    [AddCommGroup E_K] [AddCommGroup NS_S] [Module.Finite ℤ NS_S]
    (T_vert : Submodule ℤ NS_S) (e : E_K ≃ₗ[ℤ] NS_S ⧸ T_vert)
    (hT : 2 ≤ Module.finrank ℤ T_vert) :
    Module.finrank ℤ E_K ≤ Module.finrank ℤ NS_S - 2 := by
  have h := shioda_tate_rank_eq T_vert e
  omega

/-- Explicit geometric inputs for the **non-isotrivial** (`j(E) ∉ ℂ`) branch of Theorem 1.3:
transcendence-basis reduction to `k(C)`, `χ(𝒪_S) > 0` forcing `Pic⁰(C) ≃+ Pic⁰(S)`, Shioda–Tate
`E_{K'}(k(C)) ≃ₗ[ℤ] NS(S) ⧸ T_vert`, and Néron–Severi finite generation of `NS(S)`. -/
structure NonIsotrivialLangNeronInput where
  /-- Original Mordell–Weil group `E(ℂ(B))`. -/
  E_K : Type
  [instE_K : AddCommGroup E_K]
  /-- Base-changed Mordell–Weil group `E_{K'}(k(C))` over algebraically closed `k`. -/
  E_K' : Type
  [instE_K' : AddCommGroup E_K']
  /-- Néron–Severi group `NS(S)` of the minimal elliptic surface `S → C`. -/
  NS_S : Type
  [instNS : AddCommGroup NS_S]
  /-- Subgroup `T_vert ⊆ NS(S)` generated by `[O]` and vertical fibre components. -/
  T_vert : Submodule ℤ NS_S
  /-- Topological Euler characteristic contribution `∑_v e(F_v) = 12 χ(𝒪_S)`. -/
  sum_e_Fv : ℕ
  /-- `χ(𝒪_S) > 0` since `j(E) ∉ k` forces at least one singular fibre. -/
  chi_pos : 0 < sum_e_Fv
  /-- Injection `E(ℂ(B)) ↪ E_{K'}(k(C))`. -/
  base_change_inj : E_K →ₗ[ℤ] E_K'
  base_change_injective : Function.Injective base_change_inj
  /-- Shioda–Tate isomorphism `E_{K'}(k(C)) ≃ₗ[ℤ] NS(S) ⧸ T_vert` (using `Pic⁰(C) ≃ Pic⁰(S)`). -/
  shioda_tate : E_K' ≃ₗ[ℤ] NS_S ⧸ T_vert
  /-- Néron–Severi theorem (via Lefschetz principle and exponential sequence). -/
  ns_fg : Module.Finite ℤ NS_S

attribute [instance] NonIsotrivialLangNeronInput.instE_K
attribute [instance] NonIsotrivialLangNeronInput.instE_K'
attribute [instance] NonIsotrivialLangNeronInput.instNS

/-- **Theorem 1.3 (non-isotrivial branch, conditional):** `E(ℂ(B))` is a finitely generated
abelian group (`Module.Finite ℤ E_K`) whenever `NonIsotrivialLangNeronInput` holds. -/
theorem nonIsotrivial_langNeron_fg (inp : NonIsotrivialLangNeronInput) :
    Module.Finite ℤ inp.E_K := by
  haveI : Module.Finite ℤ inp.NS_S := inp.ns_fg
  haveI : Module.Finite ℤ (inp.NS_S ⧸ inp.T_vert) :=
    Module.Finite.of_surjective (Submodule.mkQ inp.T_vert) (Submodule.mkQ_surjective _)
  haveI : Module.Finite ℤ inp.E_K' :=
    Module.Finite.equiv inp.shioda_tate.symm
  haveI : IsNoetherian ℤ inp.E_K' := isNoetherian_of_isNoetherianRing_of_finite ℤ inp.E_K'
  let e : inp.E_K ≃ₗ[ℤ] LinearMap.range inp.base_change_inj :=
    LinearEquiv.ofInjective inp.base_change_inj inp.base_change_injective
  haveI : Module.Finite ℤ (LinearMap.range inp.base_change_inj) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range inp.base_change_inj))
  exact Module.Finite.equiv e.symm

/-- Explicit geometric inputs for the **isotrivial** (`j(E) ∈ ℂ`) branch of Theorem 1.3:
finite Galois trivialization `E_{K'} ≅ E₀ × K'`, Albanese embedding
`E₀(K') ⧸ E₀(ℂ) ↪ Hom(Alb(B'), E₀)`, and the trivial- vs. nontrivial-twist dichotomy. -/
structure IsotrivialLangNeronInput where
  /-- Original Mordell–Weil group `E(ℂ(B))`. -/
  E_K : Type
  [instE_K : AddCommGroup E_K]
  /-- Constant-part subgroup `Tr_{K/ℂ}(E)(ℂ)` inside `E(ℂ(B))` (trivial if nontrivial twist). -/
  trace_sub : Submodule ℤ E_K
  /-- Quotients `E₀(K') ⧸ E₀(ℂ)`. -/
  E0_quot : Type
  [instE0_quot : AddCommGroup E0_quot]
  /-- `Hom_{AbVar/ℂ}(Alb(B'), E₀)`. -/
  Alb_hom : Type
  [instAlb : AddCommGroup Alb_hom]
  /-- Natural map `E(K) → E₀(K') ⧸ E₀(ℂ)` whose kernel is `trace_sub` (or finite twist kernel). -/
  to_quot : E_K →ₗ[ℤ] E0_quot
  /-- Injective map into `Hom_ℤ(H₁(Alb(B'), ℤ), H₁(E₀, ℤ))` (finitely generated). -/
  alb_inj : E0_quot →ₗ[ℤ] Alb_hom
  alb_injective : Function.Injective alb_inj
  alb_fg : Module.Finite ℤ Alb_hom
  /-- Exactness: `ker to_quot = trace_sub` (for trivial twist, `trace_sub ≅ E₀(ℂ)`;
  for nontrivial twist, `trace_sub` is finite of order `≤ 4`). -/
  ker_eq_trace : LinearMap.ker to_quot = trace_sub
  /-- Flag recording whether the twist is nontrivial (in which case `trace_sub` is finite). -/
  nontrivial_twist : Prop
  twist_finite : nontrivial_twist → Finite trace_sub

attribute [instance] IsotrivialLangNeronInput.instE_K
attribute [instance] IsotrivialLangNeronInput.instE0_quot
attribute [instance] IsotrivialLangNeronInput.instAlb

/-- **Theorem 1.3 (isotrivial branch, conditional):** `E(ℂ(B)) ⧸ Tr_{K/ℂ}(E)(ℂ)` is always
finitely generated; moreover, for a nontrivial twist, `E(ℂ(B))` itself is finitely generated. -/
theorem isotrivial_langNeron_fg (inp : IsotrivialLangNeronInput) :
    Module.Finite ℤ (inp.E_K ⧸ inp.trace_sub) ∧
      (inp.nontrivial_twist → Module.Finite ℤ inp.E_K) := by
  haveI : Module.Finite ℤ inp.Alb_hom := inp.alb_fg
  haveI : IsNoetherian ℤ inp.Alb_hom := isNoetherian_of_isNoetherianRing_of_finite ℤ inp.Alb_hom
  let eAlb : inp.E0_quot ≃ₗ[ℤ] LinearMap.range inp.alb_inj :=
    LinearEquiv.ofInjective inp.alb_inj inp.alb_injective
  haveI : Module.Finite ℤ inp.E0_quot :=
    Module.Finite.equiv eAlb.symm
  haveI : IsNoetherian ℤ inp.E0_quot := isNoetherian_of_isNoetherianRing_of_finite ℤ inp.E0_quot
  haveI : Module.Finite ℤ (LinearMap.range inp.to_quot) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range inp.to_quot))
  have hQ_fg : Module.Finite ℤ (inp.E_K ⧸ inp.trace_sub) := by
    rw [← inp.ker_eq_trace]
    exact Module.Finite.equiv (LinearMap.quotKerEquivRange inp.to_quot).symm
  refine ⟨hQ_fg, fun hnt => ?_⟩
  haveI : Finite inp.trace_sub := inp.twist_finite hnt
  haveI : Module.Finite ℤ inp.trace_sub := Module.Finite.of_finite
  haveI : Module.Finite ℤ (inp.E_K ⧸ inp.trace_sub) := hQ_fg
  exact Module.Finite.of_submodule_quotient inp.trace_sub

/-- **Combined Theorem 1.3 dichotomy (conditional):** either `j(E) ∉ ℂ` (and `E(ℂ(B))` is
finitely generated) or `j(E) ∈ ℂ` (and `E(ℂ(B)) ⧸ Tr_{K/ℂ}(E)(ℂ)` is finitely generated, with
`E(ℂ(B))` itself finitely generated when the twist is nontrivial). -/
theorem elliptic_langNeron_dichotomy
    (h : NonIsotrivialLangNeronInput ⊕ IsotrivialLangNeronInput) :
    match h with
    | Sum.inl inp => Module.Finite ℤ inp.E_K
    | Sum.inr inp => Module.Finite ℤ (inp.E_K ⧸ inp.trace_sub) ∧
        (inp.nontrivial_twist → Module.Finite ℤ inp.E_K) := by
  cases h with
  | inl inp => exact nonIsotrivial_langNeron_fg inp
  | inr inp => exact isotrivial_langNeron_fg inp

end EllipticLangNeron

end

end BirkarProblem6.StringTheory.FunctionFieldCBLangNeron

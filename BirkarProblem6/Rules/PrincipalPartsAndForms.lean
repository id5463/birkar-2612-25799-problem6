import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Length
import Mathlib.Tactic
import BirkarProblem6.Core.NumericalData

/-!
# Principal Parts, Higher-Rank Jet Divisors, Twisted Forms, and Evaluation Bundles

Formalizes:
- Birkar `arXiv:2612.25799v1` §5.1–5.2 (`prop-relative-jet-divisors`, Theorem 1.3):
  exact binomial recurrences, hockey-stick sums, and inductive determinant
  formulas for `P_X^m(L)` and higher-rank `P_X^m(F)`.
- Part 4 (Twisted Differential Forms `Ω_X^[p] ⊗ O_X(kA)`), properly connected
  to Part 1 (`m`-jet evaluation of rank `C(d, p)`).
- Birkar §6.10 (`subsec-evaluation`, lines 6653–6717): the exact snake-lemma
  isomorphisms `ker γ_A ≃ₗ ker j_A¹` and `coker γ_A ≃ₗ coker j_A¹`, implying
  `length(coker γ_A) = length(coker j_A¹)` over any DVR (`D_{γ_A} = R₁(X, A)`).
-/

namespace BirkarProblem6.Rules

open scoped BigOperators Polynomial

/-! ## 1. Combinatorics of Principal Parts (`r_{d,m}` and `c_{d,m}`) -/

/-- Rank of `P_X^m(L)` on a variety of dimension `d`: `r_{d,m} = C(d + m, d)`. -/
def r (d m : ℕ) : ℕ := Nat.choose (d + m) d

/-- `K_X`-exponent in `det P_X^m(L)`: `c_{d,m} = C(d + m, d + 1)`. -/
def c (d m : ℕ) : ℕ := Nat.choose (d + m) (d + 1)

theorem r_pos (d m : ℕ) : 0 < r d m :=
  Nat.choose_pos (Nat.le_add_right d m)

theorem r_zero (d : ℕ) : r d 0 = 1 := by simp [r]

theorem c_zero (d : ℕ) : c d 0 = 0 := by simp [c]

theorem c_one (d : ℕ) : c d 1 = 1 := by simp [c]

theorem r_one (d : ℕ) : r d 1 = d + 1 := by
  simp [r, Nat.choose_succ_self_right]

/-- Exact recurrence from Birkar eq. (3089):
`r_{d, l+1} = r_{d, l} + C(d + l, d - 1)` for `d ≥ 1`. -/
theorem r_succ {d : ℕ} (hd : 1 ≤ d) (l : ℕ) :
    r d (l + 1) = r d l + Nat.choose (d + l) (d - 1) := by
  unfold r
  have h1 : d + (l + 1) = (d + l) + 1 := by omega
  have h2 : d = (d - 1).succ := by omega
  rw [h1]
  conv_lhs => rw [h2, Nat.choose_succ_succ]
  rw [← h2, Nat.add_comm]

/-- Exact recurrence from Birkar eq. (3091):
`c_{d, l+1} = c_{d, l} + C(d + l, d)`. -/
theorem c_succ (d l : ℕ) :
    c d (l + 1) = c d l + Nat.choose (d + l) d := by
  unfold c
  have h1 : d + (l + 1) = (d + l) + 1 := by omega
  rw [h1, Nat.choose_succ_succ, Nat.add_comm]

/-- Identity behind `c₁(Sym^l Ω¹) = (l / d) * rk(Sym^l Ω¹) * K_X`:
`d * C(d - 1 + l, d) = l * C(d - 1 + l, l)` for `d ≥ 1`. -/
theorem sym_det_exp_identity {d : ℕ} (hd : 1 ≤ d) (l : ℕ) :
    d * Nat.choose (d - 1 + l) d = l * Nat.choose (d - 1 + l) l := by
  cases l with
  | zero =>
    have hlt : d - 1 < d := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  | succ l' =>
    have h1 : d - 1 + (l' + 1) = d + l' := by omega
    rw [h1]
    have hsym : Nat.choose (d + l') d = Nat.choose (d + l') l' := by
      rw [← Nat.choose_symm (by omega : l' ≤ d + l')]
      congr 1; omega
    have hr := Nat.choose_succ_right_eq (d + l') l'
    have hsub : d + l' - l' = d := by omega
    rw [hsub, ← hsym] at hr
    linarith

/-- Hockey-stick sum of ranks of graded pieces `Sym^l Ω¹` (`0 ≤ l ≤ m`). -/
theorem sum_sym_rank {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    ∑ l ∈ Finset.range (m + 1), Nat.choose (d - 1 + l) (d - 1) = r d m := by
  induction m with
  | zero =>
    simp [r]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, r_succ hd m]
    congr 2; omega

/-- Hockey-stick sum of `K_X`-exponents of graded pieces `Sym^l Ω¹` (`0 ≤ l ≤ m`, `d ≥ 1`). -/
theorem sum_sym_det_exp {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    ∑ l ∈ Finset.range (m + 1), Nat.choose (d - 1 + l) d = c d m := by
  induction m with
  | zero =>
    have hlt : d - 1 < d := by omega
    simp [c, Nat.choose_eq_zero_of_lt hlt]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, c_succ d m]
    congr 2
    omega

/-! ## 2. Inductive Determinant Formula for Principal Parts (Birkar §5.2 & Part 1) -/

/-- For a rank-1 line bundle `L`, induction on the short exact sequence
`0 → Sym^l Ω¹ ⊗ L → P^l(L) → P^{l-1}(L) → 0` yields `det P^m(L) = r_{d,m} • L + c_{d,m} • K`. -/
theorem det_principalParts_rank1 {G : Type*} [AddCommGroup G]
    {d : ℕ} (hd : 1 ≤ d) (L K : G)
    (detP : ℕ → G)
    (h0 : detP 0 = L)
    (hstep : ∀ l : ℕ, detP (l + 1) =
      detP l + Nat.choose (d + l) (d - 1) • L + Nat.choose (d + l) d • K)
    (m : ℕ) :
    detP m = r d m • L + c d m • K := by
  induction m with
  | zero => simp [h0, r_zero, c_zero]
  | succ m ih =>
    rw [hstep m, ih, r_succ hd m, c_succ d m, add_smul, add_smul]
    abel

/-- Higher-rank (`rk F = s`) principal-parts determinant formula:
if `det F = a₀ • A + b₀ • K`, then
`det P^m(F) = (a₀ * r_{d,m}) • A + (b₀ * r_{d,m} + s * c_{d,m}) • K`. -/
theorem det_principalParts_rank_s {G : Type*} [AddCommGroup G]
    {d s a₀ b₀ : ℕ} (hd : 1 ≤ d) (A K : G)
    (detF : G) (hdetF : detF = a₀ • A + b₀ • K)
    (detPF : ℕ → G)
    (h0 : detPF 0 = detF)
    (hstep : ∀ l : ℕ, detPF (l + 1) =
      detPF l + Nat.choose (d + l) (d - 1) • detF + (s * Nat.choose (d + l) d) • K)
    (m : ℕ) :
    detPF m = (a₀ * r d m) • A + (b₀ * r d m + s * c d m) • K := by
  have h1 : detPF m = r d m • detF + (s * c d m) • K := by
    induction m with
    | zero => simp [h0, r_zero, c_zero]
    | succ m ih =>
      rw [hstep m, ih, r_succ hd m, c_succ d m, add_smul, mul_add, add_smul]
      abel
  rw [h1, hdetF, smul_add, smul_smul, smul_smul, add_smul]
  rw [mul_comm (r d m) a₀, mul_comm (r d m) b₀]
  abel

/-- Positivity of the `A`-coefficient for any higher-rank `m`-jet evaluation rule. -/
theorem jet_coeff_a_pos (d m a₀ : ℕ) (ha₀ : 0 < a₀) : 0 < a₀ * r d m :=
  Nat.mul_pos ha₀ (r_pos d m)

/-- Exact Birkar Theorem 1.3 numerical data for the `m`-jet evaluation rule on a
polarised klt minimal model of dimension `d` with zero boundary (`c = 0`, `v₀ = 1`). -/
noncomputable def jetTargetData (Ξ : Core.NumericalData) (m : ℕ) : Core.NumericalData :=
  Ξ.cokernelTarget 1 (by omega) (r Ξ.d m) (c Ξ.d m) (r_pos Ξ.d m)

theorem eval_jetTargetData_sigma (Ξ : Core.NumericalData) (m : ℕ) {t : ℚ}
    (hden : 1 + (c Ξ.d m : ℚ) * t ≠ 0) :
    (jetTargetData Ξ m).σ.eval t =
      (1 + (c Ξ.d m : ℚ) * t) ^ Ξ.d *
        Ξ.σ.eval ((r Ξ.d m : ℚ) * t / (1 + (c Ξ.d m : ℚ) * t)) :=
  Core.eval_targetVolumePoly Ξ.d (r Ξ.d m) (c Ξ.d m) Ξ.σ Ξ.hσ_deg hden

/-- Reconstructibility from `m`-jet divisor class (Birkar Theorem 1.3):
if `Cl(X)[r_{d,m}] = 0`, the jet divisor class `r_{d,m} A + c_{d,m} K_X` uniquely
determines the polarisation class `A`. -/
theorem jet_reconstruct_polarisation {G : Type*} [AddCommGroup G]
    {d m : ℕ} {A A' K R : G}
    (hA : R = r d m • A + c d m • K)
    (hA' : R = r d m • A' + c d m • K)
    (htors : ∀ x : G, r d m • x = 0 → x = 0) :
    A = A' := by
  have heq1 : r d m • A = R - c d m • K := eq_sub_of_add_eq hA.symm
  have heq2 : r d m • A' = R - c d m • K := eq_sub_of_add_eq hA'.symm
  exact Core.eq_of_nsmul_eq_of_torsion_free heq1 heq2 htors

/-! ## 3. Twisted Differential Forms (`Part 4` connected to `Part 1`) -/

/-- Exact exponent of `K_X` in `det(Ω_X^p) = ω_X^{C(d - 1, p - 1)}`. -/
def omegaFormDetExp (d p : ℕ) : ℕ := Nat.choose (d - 1) (p - 1)

/-- Exact exponent of `A` in `det(Ω_X^p ⊗ O_X(kA))`. -/
def twistFormDetExp (d p k : ℕ) : ℕ := k * Nat.choose d p

/-- Exact ratio identity behind `c₁(Ω^p) = (p / d) * rk(Ω^p) * K_X`:
`p * C(d, p) = d * C(d - 1, p - 1)` for `1 ≤ p ≤ d`. -/
theorem exterior_power_det_identity {d p : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d) :
    p * Nat.choose d p = d * omegaFormDetExp d p := by
  unfold omegaFormDetExp
  cases d with
  | zero => omega
  | succ d' =>
    cases p with
    | zero => omega
    | succ p' =>
      simpa [mul_comm] using (Nat.add_one_mul_choose_eq d' p').symm

theorem twisted_form_a_pos (d p k : ℕ) (hk : 1 ≤ k) (hpd : p ≤ d) :
    0 < twistFormDetExp d p k :=
  Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hk) (Nat.choose_pos hpd)

/-- **Composition of Part 4 into Part 1**:
Taking the `m`-jet evaluation bundle of `F = Ω_X^{[p]} ⊗ O_X(kA)` (rank `s = C(d, p)`)
produces exact determinant exponents:
- `a = k * C(d, p) * r_{d,m} > 0`
- `b = C(d - 1, p - 1) * r_{d,m} + C(d, p) * c_{d,m} ≥ 0`. -/
theorem twisted_form_jet_det {G : Type*} [AddCommGroup G]
    {d p k m : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hpd : p ≤ d)
    (A K : G) (detF : G)
    (hdetF : detF = twistFormDetExp d p k • A + omegaFormDetExp d p • K)
    (detPF : ℕ → G)
    (h0 : detPF 0 = detF)
    (hstep : ∀ l : ℕ, detPF (l + 1) =
      detPF l + Nat.choose (d + l) (d - 1) • detF +
        (Nat.choose d p * Nat.choose (d + l) d) • K) :
    detPF m = (twistFormDetExp d p k * r d m) • A +
        (omegaFormDetExp d p * r d m + Nat.choose d p * c d m) • K ∧
      0 < twistFormDetExp d p k * r d m :=
  ⟨det_principalParts_rank_s hd A K detF hdetF detPF h0 hstep m,
    jet_coeff_a_pos d m (twistFormDetExp d p k) (twisted_form_a_pos d p k hk hpd)⟩

/-! ## 4. Evaluation Bundles & Gaussian Map Snake Lemma (Birkar §6.10) -/

section EvaluationBundleSnake

variable {R M_A E ΩL P L : Type*}
  [CommRing R]
  [AddCommGroup M_A] [Module R M_A]
  [AddCommGroup E] [Module R E]
  [AddCommGroup ΩL] [Module R ΩL]
  [AddCommGroup P] [Module R P]
  [AddCommGroup L] [Module R L]

/-- Exact commutative diagram from Birkar §6.10 eq. `eq-evaluation-bundle`:
```
0 → M_A  → E → L → 0
     ↓γ     ↓j   ↓id
0 → Ω⊗L → P → L → 0
``` -/
structure EvalBundleDiagram
    (iM : M_A →ₗ[R] E) (ev : E →ₗ[R] L)
    (iΩ : ΩL →ₗ[R] P) (proj : P →ₗ[R] L)
    (γ : M_A →ₗ[R] ΩL) (j : E →ₗ[R] P) : Prop where
  iM_inj : Function.Injective iM
  ev_surj : Function.Surjective ev
  exact_top : LinearMap.range iM = LinearMap.ker ev
  iΩ_inj : Function.Injective iΩ
  proj_surj : Function.Surjective proj
  exact_bot : LinearMap.range iΩ = LinearMap.ker proj
  comm_left : iΩ.comp γ = j.comp iM
  comm_right : proj.comp j = ev

/-- **Birkar §6.10 (line 6710)**: `ker γ_A ≃ₗ[R] ker j_A¹`. -/
noncomputable def evalBundle_ker_equiv
    {iM : M_A →ₗ[R] E} {ev : E →ₗ[R] L}
    {iΩ : ΩL →ₗ[R] P} {proj : P →ₗ[R] L}
    {γ : M_A →ₗ[R] ΩL} {j : E →ₗ[R] P}
    (h : EvalBundleDiagram iM ev iΩ proj γ j) :
    LinearMap.ker γ ≃ₗ[R] LinearMap.ker j := by
  let g : LinearMap.ker γ →ₗ[R] LinearMap.ker j :=
    { toFun := fun x => ⟨iM x.1, by
        rw [LinearMap.mem_ker]
        have hc := LinearMap.congr_fun h.comm_left x.1
        simp only [LinearMap.comp_apply] at hc
        rw [← hc, LinearMap.mem_ker.mp x.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add iM x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul iM r x.1) }
  refine LinearEquiv.ofBijective g ⟨?_, ?_⟩
  · intro x y hxy
    exact Subtype.ext (h.iM_inj (congrArg Subtype.val hxy))
  · intro ⟨e, he⟩
    have hev : e ∈ LinearMap.ker ev := by
      rw [LinearMap.mem_ker, ← LinearMap.congr_fun h.comm_right e]
      simp [LinearMap.mem_ker.mp he]
    rw [← h.exact_top] at hev
    rcases hev with ⟨m, rfl⟩
    have hm : m ∈ LinearMap.ker γ := by
      rw [LinearMap.mem_ker]
      apply h.iΩ_inj
      have hc := LinearMap.congr_fun h.comm_left m
      simp only [LinearMap.comp_apply] at hc
      rw [hc, LinearMap.mem_ker.mp he, map_zero]
    exact ⟨⟨m, hm⟩, rfl⟩

/-- **Birkar §6.10 (line 6712)**: `coker γ_A ≃ₗ[R] coker j_A¹`. -/
noncomputable def evalBundle_coker_equiv
    {iM : M_A →ₗ[R] E} {ev : E →ₗ[R] L}
    {iΩ : ΩL →ₗ[R] P} {proj : P →ₗ[R] L}
    {γ : M_A →ₗ[R] ΩL} {j : E →ₗ[R] P}
    (h : EvalBundleDiagram iM ev iΩ proj γ j) :
    (ΩL ⧸ LinearMap.range γ) ≃ₗ[R] (P ⧸ LinearMap.range j) := by
  let f : ΩL →ₗ[R] (P ⧸ LinearMap.range j) :=
    (Submodule.mkQ (LinearMap.range j)).comp iΩ
  have hle : LinearMap.range γ ≤ LinearMap.ker f := by
    rintro _ ⟨m, rfl⟩
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (iΩ (γ m)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    have hc := LinearMap.congr_fun h.comm_left m
    simp only [LinearMap.comp_apply] at hc
    exact ⟨iM m, hc.symm⟩
  let fbar : (ΩL ⧸ LinearMap.range γ) →ₗ[R] (P ⧸ LinearMap.range j) :=
    Submodule.liftQ (LinearMap.range γ) f hle
  refine LinearEquiv.ofBijective fbar ⟨?_, ?_⟩
  · intro x y hxy
    refine Quotient.inductionOn₂' x y (fun ω₁ ω₂ => ?_) hxy
    intro heq
    have hdiff : iΩ (ω₁ - ω₂) ∈ LinearMap.range j := by
      have hf0 : f (ω₁ - ω₂) = 0 := by
        rw [map_sub]
        change fbar (Submodule.Quotient.mk ω₁) - fbar (Submodule.Quotient.mk ω₂) = 0
        exact sub_eq_zero.mpr heq
      exact (Submodule.Quotient.mk_eq_zero _).mp hf0
    rcases hdiff with ⟨e, he⟩
    have hev : e ∈ LinearMap.ker ev := by
      rw [LinearMap.mem_ker, ← LinearMap.congr_fun h.comm_right e]
      simp only [LinearMap.comp_apply, he]
      have hmem : iΩ (ω₁ - ω₂) ∈ LinearMap.ker proj := by
        rw [← h.exact_bot]; exact ⟨ω₁ - ω₂, rfl⟩
      exact LinearMap.mem_ker.mp hmem
    rw [← h.exact_top] at hev
    rcases hev with ⟨m, rfl⟩
    have hγm : γ m = ω₁ - ω₂ := by
      apply h.iΩ_inj
      have hc := LinearMap.congr_fun h.comm_left m
      simp only [LinearMap.comp_apply] at hc
      rw [hc, he]
    change Submodule.Quotient.mk ω₁ = Submodule.Quotient.mk ω₂
    rw [Submodule.Quotient.eq]
    exact ⟨m, hγm⟩
  · intro q
    refine Quotient.inductionOn' q (fun p => ?_)
    obtain ⟨e, he⟩ := h.ev_surj (proj p)
    have hkp : p - j e ∈ LinearMap.ker proj := by
      rw [LinearMap.mem_ker, map_sub]
      have hc := LinearMap.congr_fun h.comm_right e
      simp only [LinearMap.comp_apply] at hc
      rw [hc, he, sub_self]
    rw [← h.exact_bot] at hkp
    rcases hkp with ⟨ω, hω⟩
    refine ⟨Submodule.Quotient.mk ω, ?_⟩
    change Submodule.Quotient.mk (iΩ ω) = Submodule.Quotient.mk p
    rw [Submodule.Quotient.eq]
    exact ⟨-e, by simp [hω]⟩

/-- **Birkar §6.10 eq. (6716)**: `D_{γ_A} = R₁(X, A)` at every codimension-1 point
(equality of stalk cokernel lengths over any ring `R`, in particular any DVR `O_{X,E}`). -/
theorem evalBundle_coker_length_eq
    {iM : M_A →ₗ[R] E} {ev : E →ₗ[R] L}
    {iΩ : ΩL →ₗ[R] P} {proj : P →ₗ[R] L}
    {γ : M_A →ₗ[R] ΩL} {j : E →ₗ[R] P}
    (h : EvalBundleDiagram iM ev iΩ proj γ j) :
    Module.length R (ΩL ⧸ LinearMap.range γ) = Module.length R (P ⧸ LinearMap.range j) :=
  (evalBundle_coker_equiv h).length_eq

end EvaluationBundleSnake

end BirkarProblem6.Rules

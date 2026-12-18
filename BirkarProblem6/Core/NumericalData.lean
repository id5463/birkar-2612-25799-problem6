import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Union
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Numerical Data and Coefficient Calculus for Birkar's Functorial Divisor Rules

Formalizes the exact numerical transformation calculus of
Caucher Birkar, *Functorial divisor rules and moduli of polarised varieties*
(`arXiv:2612.25799v1`), Sections 2.3, 2.6, 3.1, 3.2 (`prop-rule-numerical-data`),
3.3 (`Torelli-type questions`), and 4.4 (`thm-cokernel-functorial-div-rules`).

Every theorem here is proved without `sorry` or custom axioms, fixing the
`Nat`-only, axiomless `ClassGroup` in the original draft.
-/

namespace BirkarProblem6.Core

open scoped Polynomial BigOperators

/-! ## Coefficient sets `Φ_c` -/

/-- The additive coefficient monoid `Φ_c := { n * c | n ∈ ℕ }` (Birkar §2.3). -/
def PhiSet (c : ℚ) : Set ℚ := { q | ∃ n : ℕ, q = n * c }

theorem zero_mem_phiSet (c : ℚ) : (0 : ℚ) ∈ PhiSet c := ⟨0, by simp⟩

theorem add_mem_phiSet {c x y : ℚ} (hx : x ∈ PhiSet c) (hy : y ∈ PhiSet c) :
    x + y ∈ PhiSet c := by
  rcases hx with ⟨m, rfl⟩
  rcases hy with ⟨n, rfl⟩
  exact ⟨m + n, by push_cast; ring⟩

theorem nsmul_mem_phiSet {c x : ℚ} (k : ℕ) (hx : x ∈ PhiSet c) :
    (k : ℚ) * x ∈ PhiSet c := by
  rcases hx with ⟨n, rfl⟩
  exact ⟨k * n, by push_cast; ring⟩

theorem self_mem_phiSet (c : ℚ) : c ∈ PhiSet c := ⟨1, by simp⟩

theorem nat_mem_phiSet_inv (v₀ m : ℕ) (_hv₀ : 0 < v₀) :
    (m : ℚ) ∈ PhiSet (1 / (v₀ : ℚ)) := by
  have hv : (v₀ : ℚ) ≠ 0 := by exact_mod_cast _hv₀.ne'
  refine ⟨m * v₀, ?_⟩
  push_cast
  field_simp [hv]

/-- If `c = u₀ / v₀` with `v₀ > 0`, then `c' = 1 / v₀` satisfies `c / c' = u₀ ∈ ℕ`
and `Φ_c ⊆ Φ_{c'}` (Birkar §4.4, `thm-cokernel-functorial-div-rules`). -/
theorem phiSet_subset_inv_denom {u₀ v₀ : ℕ} (_hv₀ : 0 < v₀) :
    PhiSet ((u₀ : ℚ) / (v₀ : ℚ)) ⊆ PhiSet (1 / (v₀ : ℚ)) := by
  intro q hq
  rcases hq with ⟨n, rfl⟩
  refine ⟨n * u₀, ?_⟩
  push_cast
  ring

theorem cokernel_boundary_coeff_mem_phiSet
    {u₀ v₀ m b n : ℕ} (hv₀ : 0 < v₀) :
    (m : ℚ) + (b : ℚ) * ((n : ℚ) * ((u₀ : ℚ) / (v₀ : ℚ))) ∈ PhiSet (1 / (v₀ : ℚ)) := by
  apply add_mem_phiSet (nat_mem_phiSet_inv v₀ m hv₀)
  exact nsmul_mem_phiSet b (phiSet_subset_inv_denom hv₀ ⟨n, rfl⟩)

/-- For the sum of two rules with denominators `v₁, v₂ > 0`, `1 / lcm(v₁, v₂)`
captures all coefficients of `D₁ + D₂` (Birkar Problem 5 common refinement). -/
theorem phiSet_subset_inv_lcm_left {v₁ v₂ : ℕ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    PhiSet (1 / (v₁ : ℚ)) ⊆ PhiSet (1 / (Nat.lcm v₁ v₂ : ℚ)) := by
  intro q hq
  rcases hq with ⟨n, rfl⟩
  have hdv : v₁ ∣ Nat.lcm v₁ v₂ := Nat.dvd_lcm_left v₁ v₂
  rcases hdv with ⟨k, hk⟩
  have hv1ne : (v₁ : ℚ) ≠ 0 := by exact_mod_cast hv₁.ne'
  have hlcmne : (Nat.lcm v₁ v₂ : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.lcm_pos hv₁ hv₂).ne'
  refine ⟨n * k, ?_⟩
  have hkQ : (Nat.lcm v₁ v₂ : ℚ) = (v₁ : ℚ) * (k : ℚ) := by exact_mod_cast hk
  push_cast
  field_simp [hv1ne, hlcmne]
  rw [hkQ]
  ring

theorem phiSet_subset_inv_lcm_right {v₁ v₂ : ℕ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    PhiSet (1 / (v₂ : ℚ)) ⊆ PhiSet (1 / (Nat.lcm v₁ v₂ : ℚ)) := by
  simpa [Nat.lcm_comm] using phiSet_subset_inv_lcm_left hv₂ hv₁

/-! ## Volume polynomials `σ'(t) = (1 + bt)^d σ(at / (1 + bt))` -/

/-- The homogenized polynomial `(1 + bt)^d σ(at / (1 + bt))` in `ℚ[t]`
for any `σ ∈ ℚ[t]` of degree at most `d` (Birkar §3.2 `prop-rule-numerical-data`). -/
noncomputable def targetVolumePoly (d : ℕ) (a b : ℚ) (σ : ℚ[X]) : ℚ[X] :=
  ∑ k ∈ Finset.range (d + 1),
    Polynomial.C (σ.coeff k) * (Polynomial.C a * Polynomial.X) ^ k *
      (1 + Polynomial.C b * Polynomial.X) ^ (d - k)

/-- Exact rational evaluation identity:
`targetVolumePoly(d, a, b, σ)(t) = (1 + b * t)^d * σ(a * t / (1 + b * t))`
whenever `σ.natDegree ≤ d` and `1 + b * t ≠ 0`. -/
theorem eval_targetVolumePoly (d : ℕ) (a b : ℚ) (σ : ℚ[X])
    (hdeg : σ.natDegree ≤ d) {t : ℚ} (hden : 1 + b * t ≠ 0) :
    (targetVolumePoly d a b σ).eval t =
      (1 + b * t) ^ d * σ.eval (a * t / (1 + b * t)) := by
  unfold targetVolumePoly
  rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one]
  have hpow : (1 + b * t) ^ d = (1 + b * t) ^ k * (1 + b * t) ^ (d - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkd]
  rw [div_pow, hpow]
  have hkne : (1 + b * t) ^ k ≠ 0 := pow_ne_zero k hden
  have hkne' : (1 + t * b) ^ k ≠ 0 := by rwa [mul_comm t b]
  field_simp [hkne, hkne']

/-- The degree of the transformed volume polynomial remains at most `d`. -/
theorem natDegree_targetVolumePoly_le (d : ℕ) (a b : ℚ) (σ : ℚ[X]) :
    (targetVolumePoly d a b σ).natDegree ≤ d := by
  unfold targetVolumePoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  calc
    (Polynomial.C (σ.coeff k) * (Polynomial.C a * Polynomial.X) ^ k *
        (1 + Polynomial.C b * Polynomial.X) ^ (d - k)).natDegree
        ≤ (Polynomial.C (σ.coeff k) * (Polynomial.C a * Polynomial.X) ^ k).natDegree +
            ((1 + Polynomial.C b * Polynomial.X) ^ (d - k)).natDegree :=
          Polynomial.natDegree_mul_le
    _ ≤ (Polynomial.C (σ.coeff k)).natDegree +
          ((Polynomial.C a * Polynomial.X) ^ k).natDegree +
          (d - k) * (1 + Polynomial.C b * Polynomial.X).natDegree := by
          gcongr
          · exact Polynomial.natDegree_mul_le
          · exact Polynomial.natDegree_pow_le
    _ ≤ 0 + k * (Polynomial.C a * Polynomial.X).natDegree + (d - k) * 1 := by
          gcongr
          · exact (Polynomial.natDegree_C _).le
          · exact Polynomial.natDegree_pow_le
          · compute_degree!
    _ ≤ 0 + k * 1 + (d - k) * 1 := by
          gcongr
          compute_degree!
    _ = d := by omega

/-- Identity rule `(a, b) = (1, 0)` preserves the volume polynomial. -/
theorem targetVolumePoly_id (d : ℕ) (σ : ℚ[X]) (hdeg : σ.natDegree ≤ d) :
    targetVolumePoly d 1 0 σ = σ := by
  unfold targetVolumePoly
  conv_rhs => rw [σ.as_sum_range' (d + 1) (Nat.lt_succ_of_le hdeg)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Polynomial.C_mul_X_pow_eq_monomial]

/-- Functoriality / composition law for Birkar volume polynomials:
applying rule `(a₂, b₂)` after rule `(a₁, b₁)` yields `(a₁ * a₂, b₁ * a₂ + b₂)`. -/
theorem targetVolumePoly_comp_eval (d : ℕ) (a₁ b₁ a₂ b₂ : ℚ) (σ : ℚ[X])
    (hdeg : σ.natDegree ≤ d) {t : ℚ}
    (h2 : 1 + b₂ * t ≠ 0) (h12 : 1 + (b₁ * a₂ + b₂) * t ≠ 0) :
    (targetVolumePoly d a₂ b₂ (targetVolumePoly d a₁ b₁ σ)).eval t =
      (targetVolumePoly d (a₁ * a₂) (b₁ * a₂ + b₂) σ).eval t := by
  have h1_id : (1 + b₂ * t) * (1 + b₁ * (a₂ * t / (1 + b₂ * t))) = 1 + (b₁ * a₂ + b₂) * t := by
    field_simp [h2]
    ring
  have h1 : 1 + b₁ * (a₂ * t / (1 + b₂ * t)) ≠ 0 := by
    intro hzero
    apply h12
    rw [← h1_id, hzero, mul_zero]
  rw [eval_targetVolumePoly d a₂ b₂ _ (natDegree_targetVolumePoly_le d a₁ b₁ σ) h2,
    eval_targetVolumePoly d a₁ b₁ σ hdeg h1,
    eval_targetVolumePoly d (a₁ * a₂) (b₁ * a₂ + b₂) σ hdeg h12]
  have harg :
      a₁ * (a₂ * t / (1 + b₂ * t)) / (1 + b₁ * (a₂ * t / (1 + b₂ * t))) =
        a₁ * a₂ * t / (1 + (b₁ * a₂ + b₂) * t) := by
    rw [← h1_id]
    have hmul_div : a₁ * (a₂ * t / (1 + b₂ * t)) = (a₁ * a₂ * t) / (1 + b₂ * t) := by ring
    rw [hmul_div, div_div, mul_comm (1 + b₂ * t)]
  have hfac :
      (1 + b₂ * t) ^ d * (1 + b₁ * (a₂ * t / (1 + b₂ * t))) ^ d =
        (1 + (b₁ * a₂ + b₂) * t) ^ d := by
    rw [← mul_pow, h1_id]
  rw [← mul_assoc, hfac, harg]

/-- Polynomial equality form of the composition law: proved by Zariski density
(agreement on all `t : ℚ` avoiding at most two poles). -/
theorem targetVolumePoly_comp (d : ℕ) (a₁ b₁ a₂ b₂ : ℚ) (σ : ℚ[X])
    (hdeg : σ.natDegree ≤ d) :
    targetVolumePoly d a₂ b₂ (targetVolumePoly d a₁ b₁ σ) =
      targetVolumePoly d (a₁ * a₂) (b₁ * a₂ + b₂) σ := by
  let p := targetVolumePoly d a₂ b₂ (targetVolumePoly d a₁ b₁ σ)
  let q := targetVolumePoly d (a₁ * a₂) (b₁ * a₂ + b₂) σ
  by_contra hne
  have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
  let bad : Set ℚ := { t | 1 + b₂ * t = 0 ∨ 1 + (b₁ * a₂ + b₂) * t = 0 }
  have hbad_fin : bad.Finite := by
    have h1 : ({ t : ℚ | 1 + b₂ * t = 0 }).Finite := by
      by_cases hb : b₂ = 0
      · simp [hb]
      · refine Set.Subsingleton.finite fun x hx y hy => ?_
        simp only [Set.mem_ofPred_eq] at hx hy
        have : b₂ * x = b₂ * y := by linarith
        exact mul_left_cancel₀ hb this
    have h2 : ({ t : ℚ | 1 + (b₁ * a₂ + b₂) * t = 0 }).Finite := by
      by_cases hb : b₁ * a₂ + b₂ = 0
      · simp [hb]
      · refine Set.Subsingleton.finite fun x hx y hy => ?_
        simp only [Set.mem_ofPred_eq] at hx hy
        have : (b₁ * a₂ + b₂) * x = (b₁ * a₂ + b₂) * y := by linarith
        exact mul_left_cancel₀ hb this
    exact h1.union h2
  have hroots : ∀ t ∈ badᶜ, t ∈ (p - q).roots := by
    intro t ht
    rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
    simp only [Set.mem_compl_iff, bad, Set.mem_ofPred_eq, not_or] at ht
    exact targetVolumePoly_comp_eval d a₁ b₁ a₂ b₂ σ hdeg ht.1 ht.2
  have hinf : (badᶜ : Set ℚ).Infinite := Set.Finite.infinite_compl hbad_fin
  exact hinf ((p - q).roots.toFinset.finite_toSet.subset fun t ht => by
    simpa [Multiset.mem_toFinset] using hroots t ht)

/-- Positivity of the transformed volume at `t > 0` whenever `a > 0`, `b ≥ 0`,
and `σ` is positive on small positive arguments. -/
theorem eval_targetVolumePoly_pos (d : ℕ) {a b : ℚ} (_ha : 0 < a) (hb : 0 ≤ b)
    (σ : ℚ[X]) (hdeg : σ.natDegree ≤ d) {t : ℚ} (ht : 0 < t)
    (hσ : 0 < σ.eval (a * t / (1 + b * t))) :
    0 < (targetVolumePoly d a b σ).eval t := by
  have hden : 0 < 1 + b * t := by nlinarith
  rw [eval_targetVolumePoly d a b σ hdeg hden.ne']
  exact mul_pos (pow_pos hden d) hσ

/-! ## Fibre volume sets `Γ_R = { a^r v | v ∈ Γ, 0 ≤ r ≤ d }` -/

/-- Transformed set of possible general-fibre volumes (Birkar §3.2). -/
def targetGamma (d : ℕ) (a : ℚ) (Γ : Finset ℚ) : Finset ℚ :=
  (Finset.range (d + 1)).biUnion fun r => Γ.image fun v => a ^ r * v

theorem mem_targetGamma_iff (d : ℕ) (a : ℚ) (Γ : Finset ℚ) (w : ℚ) :
    w ∈ targetGamma d a Γ ↔ ∃ r ≤ d, ∃ v ∈ Γ, a ^ r * v = w := by
  simp only [targetGamma, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Nat.lt_succ_iff]

theorem targetGamma_pos (d : ℕ) {a : ℚ} (ha : 0 < a) {Γ : Finset ℚ}
    (hΓ : ∀ v ∈ Γ, 0 < v) : ∀ w ∈ targetGamma d a Γ, 0 < w := by
  intro w hw
  rcases (mem_targetGamma_iff d a Γ w).mp hw with ⟨r, _, v, hv, rfl⟩
  exact mul_pos (pow_pos ha r) (hΓ v hv)

theorem targetGamma_one (d : ℕ) (Γ : Finset ℚ) : targetGamma d 1 Γ = Γ := by
  ext w
  rw [mem_targetGamma_iff]
  constructor
  · rintro ⟨_, _, v, hv, rfl⟩; simpa using hv
  · intro hw; exact ⟨0, Nat.zero_le d, w, hw, by simp⟩

/-! ## Numerical data packages `Ξ = (d, Φ_c, Γ, σ)` -/

/-- Numerical data `Ξ = (d, Φ_c, Γ, σ)` of a moduli functor of polarised or
stable minimal models (Birkar §2.3, §2.6). -/
structure NumericalData where
  d : ℕ
  c : ℚ
  hc : 0 ≤ c
  Γ : Finset ℚ
  hΓ_pos : ∀ v ∈ Γ, 0 < v
  σ : ℚ[X]
  hσ_deg : σ.natDegree ≤ d

/-- Transformed target data `Ξ' = (d, Φ_{c'}, Γ', σ')` (Birkar §3.2). -/
noncomputable def NumericalData.transform (Ξ : NumericalData)
    {a b c' : ℚ} (ha : 0 < a) (hc' : 0 ≤ c') : NumericalData where
  d := Ξ.d
  c := c'
  hc := hc'
  Γ := targetGamma Ξ.d a Ξ.Γ
  hΓ_pos := targetGamma_pos Ξ.d ha Ξ.hΓ_pos
  σ := targetVolumePoly Ξ.d a b Ξ.σ
  hσ_deg := natDegree_targetVolumePoly_le Ξ.d a b Ξ.σ

/-- Exact target data of Birkar §4.4 (`thm-cokernel-functorial-div-rules`):
writing `c = u₀ / v₀` with `v₀ > 0`, takes `c' = 1 / v₀`, `a > 0`, `b ≥ 0`. -/
noncomputable def NumericalData.cokernelTarget (Ξ : NumericalData)
    (v₀ : ℕ) (_hv₀ : 0 < v₀) (a b : ℕ) (ha : 0 < a) : NumericalData :=
  Ξ.transform (a := (a : ℚ)) (b := (b : ℚ)) (c' := 1 / (v₀ : ℚ))
    (by exact_mod_cast ha) (by positivity)

/-! ## Class group algebra over `ℚ` and torsion reconstructibility (§3.3) -/

/-- Boundary-adjusted divisor class identity (Birkar §4.3 (2)):
if `D_Φ = a • A + b • K` and `D = D_Φ + b • B` in a `ℚ`-vector space `G`
modeling `MCl(X/S)_ℚ`, then `D = a • A + b • (K + B)` and
`K + B + t • D = (1 + b * t) • (K + B + (a * t / (1 + b * t)) • A)`. -/
theorem boundary_adjusted_class {G : Type*} [AddCommGroup G] [Module ℚ G]
    {A K B D_Φ D : G} {a b t : ℚ}
    (hD_Φ : D_Φ = a • A + b • K)
    (hD : D = D_Φ + b • B)
    (hden : 1 + b * t ≠ 0) :
    K + B + t • D = (1 + b * t) • (K + B + (a * t / (1 + b * t)) • A) := by
  have h1 : D = a • A + b • (K + B) := by
    rw [hD, hD_Φ, smul_add]
    abel
  rw [h1, smul_add, smul_smul, smul_smul, smul_add (1 + b * t), smul_smul]
  have hcoeff : (1 + b * t) * (a * t / (1 + b * t)) = t * a := by
    field_simp [hden]
  rw [hcoeff, add_smul, one_smul]
  rw [mul_comm b t]
  abel

/-- Explicit relative ampleness predicate over `Z` given a submodule `T` of
`f`-numerically-trivial classes containing `K_X + B`. -/
theorem relative_ample_of_pos_coeff {G : Type*} [AddCommGroup G] [Module ℚ G]
    (isRelAmple : G → Prop)
    (T : Submodule ℚ G)
    (h_smul : ∀ {a : ℚ} {D : G}, 0 < a → isRelAmple D → isRelAmple (a • D))
    (h_add_triv : ∀ {D E : G}, isRelAmple D → E ∈ T → isRelAmple (D + E))
    {A KB D : G} {a b : ℚ}
    (ha : 0 < a) (hA : isRelAmple A) (hKB : KB ∈ T)
    (hD : D = a • A + b • KB) :
    isRelAmple D := by
  rw [hD]
  exact h_add_triv (h_smul ha hA) (T.smul_mem b hKB)

/-- Linear-equivalence torsion bound for reconstructibility (Birkar §3.3, lines 1365–1370):
if `q • A = C` and `q • A' = C` in `G` (modeling `Pic(X)` or `Cl(X)`), then
`q • (A - A') = 0`, so `A = A'` whenever `G` has no nonzero `q`-torsion. -/
theorem eq_of_nsmul_eq_of_torsion_free {G : Type*} [AddCommGroup G]
    {q : ℕ} {A A' C : G}
    (hA : q • A = C) (hA' : q • A' = C)
    (htors : ∀ x : G, q • x = 0 → x = 0) :
    A = A' := by
  have hsub : q • (A - A') = 0 := by
    rw [nsmul_sub, hA, hA', sub_self]
  exact sub_eq_zero.mp (htors (A - A') hsub)

theorem diff_mem_torsion_of_nsmul_eq {G : Type*} [AddCommGroup G]
    {q : ℕ} {A A' C : G}
    (hA : q • A = C) (hA' : q • A' = C) :
    q • (A - A') = 0 := by
  rw [nsmul_sub, hA, hA', sub_self]

end BirkarProblem6.Core

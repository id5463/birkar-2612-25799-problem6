import Mathlib
import BirkarProblem6.Core.NumericalData
import BirkarProblem6.Core.DivisorRule
import BirkarProblem6.StringTheory.Weierstrass7Brane

/-!
# Connecting `ℙ^n_ℂ` Elliptic CY `(n+1)`-Folds to Birkar's `Core/NumericalData` and `Core/DivisorRule`

Connects the minimal Weierstrass elliptic CY `(n+1)`-fold family `X → ℙ^n_ℂ`
(`d = n + 1`, `K_X = 0`, `L = -K_{ℙ^n} = 𝒪(n + 1)`, `Δ ~ 12(n + 1) H`,
`D_c = σ + c π^* Δ ~ σ + 12c(n + 1) π^* H`, `c > 1/12`) directly to Birkar
`arXiv:2612.25799v1`'s exact Lean core modules:
- `BirkarProblem6.Core.NumericalData` (`PhiSet`, `targetVolumePoly`, `targetGamma`,
  `NumericalData`, `NumericalData.transform`, `boundary_adjusted_class`,
  `phiSet_subset_inv_denom`, `phiSet_subset_inv_lcm_left/right`)
- `BirkarProblem6.Core.DivisorRule` (`reconstruction_criterion`,
  `slc_threshold_scale_equiv`)
- `BirkarProblem6.StringTheory.Weierstrass7Brane` (`weierstrassVolCoeff`,
  `weierstrassVolCoeff_pos`)

## Sections

1. **§1. Exact Birkar §3.2 volume polynomials `σ_Δ(t)` and `σ_pol(t)`**:
   closed-form polynomials for `(D_c + t π^* Δ)^{n+1} = D_{c+t}^{n+1}` (degree `≤ n < n + 1`
   since `(π^* Δ)^{n+1} = 0`) and `(D_c + t D_c)^{n+1} = v₀ (1 + t)^{n+1}`, exact
   `targetVolumePoly` transform/composition laws, `targetGamma` packages, and explicit
   specializations for K3 (`n = 1`, `v₀ = 6`), CY3 (`n = 2`, `v₀ = 63`), and CY4
   (`n = 3`, `v₀ = 960`) at `c = 1/6`.
2. **§2. Birkar §3.3 / §4.4 `reconstruction_criterion` and `boundary_adjusted_class` on
   `N¹(X) = ℚ σ ⊕ ℚ π^* H`**:
   polarization injectivity (`D_c = D_{c'} ↔ c = c'` and via `D_c · σ(ℓ)`), direct
   instantiation of `Core.reconstruction_criterion` and `Core.boundary_adjusted_class`,
   and explicit two-divisor `ℚ`-basis `{D_{c₁}, D_{c₂}}` (`c₁ ≠ c₂`) with closed-form
   inverse recovering `σ`, `π^* Δ`, and `π^* H`.
3. **§3. Birkar §3.3 `slc_threshold_scale_equiv`, volume differences, and `PhiSet` refinements**:
   scaling equivalences for K3 (`c = 1/6`, sharp `t = 1/10` from `BlowupLogDiscrepancy.lean`)
   and CY3 (`c = 1/6`, `t = 1/94` from the `1/564` tangent `m = 7` bound in
   `WeierstrassFermatAllDim.explicit_cy3_P2_tangent_m7`, recorded explicitly as a rational
   constant without importing that unbuilt file), exact `σ_Δ(t) - σ_pol(t)` comparisons,
   and `PhiSet` common refinements via `Core.phiSet_subset_inv_lcm_left/right`.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero proxy predicates.
-/

namespace BirkarProblem6.UsageB.EllipticPnBirkarCore

open scoped Polynomial BigOperators
open BirkarProblem6.Core BirkarProblem6.StringTheory

/-! ## 1. Exact Birkar §3.2 Volume Polynomials `σ_Δ(t)` and `σ_pol(t)` -/

/-- Exact Birkar §3.2 volume polynomial for `A = D_c`, `D = π^* Δ` on a minimal Weierstrass
elliptic CY `(n+1)`-fold over `ℙ^n_ℂ`:
`σ_Δ(t) = (D_c + t π^* Δ)^{n+1} = D_{c + t}^{n+1} = ((12(c+t))^{n+1} - (12(c+t)-1)^{n+1})(n+1)^n`. -/
noncomputable def ellipticPnVolPolyDelta (n : ℕ) (c : ℚ) : ℚ[X] :=
  Polynomial.C (((n : ℚ) + 1) ^ n) *
    ((Polynomial.C (12 * c) + Polynomial.C 12 * Polynomial.X) ^ (n + 1) -
      (Polynomial.C (12 * c - 1) + Polynomial.C 12 * Polynomial.X) ^ (n + 1))

/-- Exact Birkar §3.2 volume polynomial for `A = D_c`, `D = D_c`:
`σ_pol(t) = (D_c + t D_c)^{n+1} = v₀ (1 + t)^{n+1}` where `v₀ = D_c^{n+1}`. -/
noncomputable def ellipticPnVolPolyPol (n : ℕ) (c : ℚ) : ℚ[X] :=
  Polynomial.C (weierstrassVolCoeff (n + 1) c * ((n : ℚ) + 1) ^ n) *
    (1 + Polynomial.X) ^ (n + 1)

/-- Closed-form evaluation: `σ_Δ(t) = D_{c + t}^{n+1}` for all `n : ℕ`, `c, t : ℚ`. -/
theorem eval_ellipticPnVolPolyDelta (n : ℕ) (c t : ℚ) :
    (ellipticPnVolPolyDelta n c).eval t =
      weierstrassVolCoeff (n + 1) (c + t) * ((n : ℚ) + 1) ^ n := by
  unfold ellipticPnVolPolyDelta weierstrassVolCoeff
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- Closed-form evaluation: `σ_pol(t) = (1 + t)^{n+1} D_c^{n+1}`. -/
theorem eval_ellipticPnVolPolyPol (n : ℕ) (c t : ℚ) :
    (ellipticPnVolPolyPol n c).eval t =
      (1 + t) ^ (n + 1) * (weierstrassVolCoeff (n + 1) c * ((n : ℚ) + 1) ^ n) := by
  unfold ellipticPnVolPolyPol
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- Degree bound: `σ_Δ` has degree at most `n` (strictly less than `d = n + 1`,
reflecting `(π^* Δ)^{n+1} = 0`), because the `(12 t)^{n+1}` leading terms cancel! -/
theorem natDegree_ellipticPnVolPolyDelta_le (n : ℕ) (c : ℚ) :
    (ellipticPnVolPolyDelta n c).natDegree ≤ n := by
  let p : ℚ[X] := Polynomial.C (12 * c) + Polynomial.C 12 * Polynomial.X
  let q : ℚ[X] := Polynomial.C (12 * c - 1) + Polynomial.C 12 * Polynomial.X
  have hsub : p - q = 1 := by
    dsimp [p, q]
    have h1 : (Polynomial.C (12 * c) + Polynomial.C 12 * Polynomial.X) -
        (Polynomial.C (12 * c - 1) + Polynomial.C 12 * Polynomial.X) =
        Polynomial.C (12 * c - (12 * c - 1)) := by
      rw [map_sub]; ring
    rw [h1]
    norm_num
  have hgeom : p ^ (n + 1) - q ^ (n + 1) =
      ∑ j ∈ Finset.range (n + 1), p ^ j * q ^ (n - j) := by
    have h := geom_sum₂_mul p q (n + 1)
    rw [hsub, mul_one] at h
    exact h.symm
  have hp_deg : p.natDegree ≤ 1 := by dsimp [p]; compute_degree!
  have hq_deg : q.natDegree ≤ 1 := by dsimp [q]; compute_degree!
  have hdiff_deg : (p ^ (n + 1) - q ^ (n + 1)).natDegree ≤ n := by
    rw [hgeom]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc (p ^ j * q ^ (n - j)).natDegree
        ≤ (p ^ j).natDegree + (q ^ (n - j)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ j * p.natDegree + (n - j) * q.natDegree := by
          gcongr <;> exact Polynomial.natDegree_pow_le
      _ ≤ j * 1 + (n - j) * 1 := by gcongr
      _ = n := by omega
  change (Polynomial.C (((n : ℚ) + 1) ^ n) * (p ^ (n + 1) - q ^ (n + 1))).natDegree ≤ n
  calc (Polynomial.C (((n : ℚ) + 1) ^ n) * (p ^ (n + 1) - q ^ (n + 1))).natDegree
      ≤ (Polynomial.C (((n : ℚ) + 1) ^ n)).natDegree +
          (p ^ (n + 1) - q ^ (n + 1)).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + n := by gcongr; exact (Polynomial.natDegree_C _).le
    _ = n := by omega

/-- `σ_pol` has degree at most `n + 1`. -/
theorem natDegree_ellipticPnVolPolyPol_le (n : ℕ) (c : ℚ) :
    (ellipticPnVolPolyPol n c).natDegree ≤ n + 1 := by
  unfold ellipticPnVolPolyPol
  calc (Polynomial.C (weierstrassVolCoeff (n + 1) c * ((n : ℚ) + 1) ^ n) *
          (1 + Polynomial.X) ^ (n + 1)).natDegree
      ≤ (Polynomial.C (weierstrassVolCoeff (n + 1) c * ((n : ℚ) + 1) ^ n)).natDegree +
          ((1 + Polynomial.X) ^ (n + 1)).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + (n + 1) * (1 + Polynomial.X : ℚ[X]).natDegree := by
        gcongr
        · exact (Polynomial.natDegree_C _).le
        · exact Polynomial.natDegree_pow_le
    _ ≤ 0 + (n + 1) * 1 := by gcongr; compute_degree!
    _ = n + 1 := by omega

/-- **Exact `Core.targetVolumePoly` identities**:
1. Scaling `π^* Δ ↦ a • π^* Δ` (`b = 0`) sends `σ_Δ(t)` to `D_{c + a t}^{n+1}`.
2. Transforming `(A, π^* Δ) ↦ (A, a π^* Δ + b A)` yields
   `(1 + b t)^{n+1} · D_{c + a t / (1 + b t)}^{n+1}` whenever `1 + b t ≠ 0`.
3. `σ_pol` is literally `targetVolumePoly (n + 1) 1 1 (C v₀)`.
4. `targetVolumePoly_comp` gives the exact composition law for both `σ_Δ` and `σ_pol`. -/
theorem ellipticPn_targetVolumePoly_identities (n : ℕ) (c a b a₁ b₁ a₂ b₂ : ℚ) :
    (∀ t : ℚ, (targetVolumePoly (n + 1) a 0 (ellipticPnVolPolyDelta n c)).eval t =
      weierstrassVolCoeff (n + 1) (c + a * t) * ((n : ℚ) + 1) ^ n) ∧
    (∀ t : ℚ, 1 + b * t ≠ 0 →
      (targetVolumePoly (n + 1) a b (ellipticPnVolPolyDelta n c)).eval t =
        (1 + b * t) ^ (n + 1) *
          (weierstrassVolCoeff (n + 1) (c + a * t / (1 + b * t)) * ((n : ℚ) + 1) ^ n)) ∧
    (ellipticPnVolPolyPol n c =
      targetVolumePoly (n + 1) 1 1
        (Polynomial.C (weierstrassVolCoeff (n + 1) c * ((n : ℚ) + 1) ^ n))) ∧
    (targetVolumePoly (n + 1) a₂ b₂
        (targetVolumePoly (n + 1) a₁ b₁ (ellipticPnVolPolyDelta n c)) =
      targetVolumePoly (n + 1) (a₁ * a₂) (b₁ * a₂ + b₂) (ellipticPnVolPolyDelta n c)) ∧
    (targetVolumePoly (n + 1) a₂ b₂ (ellipticPnVolPolyPol n c) =
      Polynomial.C (weierstrassVolCoeff (n + 1) c * ((n : ℚ) + 1) ^ n) *
        (1 + Polynomial.C (a₂ + b₂) * Polynomial.X) ^ (n + 1)) := by
  have hdegΔ : (ellipticPnVolPolyDelta n c).natDegree ≤ n + 1 :=
    (natDegree_ellipticPnVolPolyDelta_le n c).trans (Nat.le_succ n)
  set v₀ : ℚ := weierstrassVolCoeff (n + 1) c * ((n : ℚ) + 1) ^ n
  have hCdeg : (Polynomial.C v₀ : ℚ[X]).natDegree ≤ n + 1 := by simp
  have hpol_eq : ellipticPnVolPolyPol n c = targetVolumePoly (n + 1) 1 1 (Polynomial.C v₀) := by
    unfold ellipticPnVolPolyPol targetVolumePoly
    rw [Finset.sum_range_succ']
    have hzero : ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((Polynomial.C v₀ : ℚ[X]).coeff (k + 1)) *
          (Polynomial.C (1 : ℚ) * Polynomial.X) ^ (k + 1) *
          (1 + Polynomial.C (1 : ℚ) * Polynomial.X) ^ (n + 1 - (k + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [Polynomial.coeff_C_succ]
    rw [hzero, zero_add]
    simp only [Polynomial.coeff_C_zero, pow_zero, mul_one, Nat.sub_zero, map_one, one_mul, v₀]
  refine ⟨?_, ?_, hpol_eq, targetVolumePoly_comp (n + 1) a₁ b₁ a₂ b₂ _ hdegΔ, ?_⟩
  · intro t
    rw [eval_targetVolumePoly (n + 1) a 0 _ hdegΔ (by norm_num)]
    simp [eval_ellipticPnVolPolyDelta]
  · intro t hden
    rw [eval_targetVolumePoly (n + 1) a b _ hdegΔ hden, eval_ellipticPnVolPolyDelta]
  · rw [hpol_eq, targetVolumePoly_comp (n + 1) 1 1 a₂ b₂ _ hCdeg]
    unfold targetVolumePoly
    rw [Finset.sum_range_succ']
    have hzero : ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((Polynomial.C v₀ : ℚ[X]).coeff (k + 1)) *
          (Polynomial.C (1 * a₂) * Polynomial.X) ^ (k + 1) *
          (1 + Polynomial.C (1 * a₂ + b₂) * Polynomial.X) ^ (n + 1 - (k + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [Polynomial.coeff_C_succ]
    rw [hzero, zero_add]
    simp

/-- `Core.NumericalData` package for `(X → ℙ^n, A = D_c, D = π^* Δ)` (`c > 1/12`). -/
noncomputable def ellipticPnNumericalDataDelta (n : ℕ) (c : ℚ) (hc : 1 / 12 < c) :
    NumericalData where
  d := n + 1
  c := c
  hc := by linarith
  Γ := {weierstrassVolCoeff (n + 1) c * ((n : ℚ) + 1) ^ n}
  hΓ_pos := by
    intro v hv
    rw [Finset.mem_singleton] at hv
    rw [hv]
    exact mul_pos (weierstrassVolCoeff_pos (Nat.succ_pos n) hc) (by positivity)
  σ := ellipticPnVolPolyDelta n c
  hσ_deg := (natDegree_ellipticPnVolPolyDelta_le n c).trans (Nat.le_succ n)

/-- `Core.NumericalData` package for `(X → ℙ^n, A = D_c, D = D_c)` (`c > 1/12`). -/
noncomputable def ellipticPnNumericalDataPol (n : ℕ) (c : ℚ) (hc : 1 / 12 < c) :
    NumericalData where
  d := n + 1
  c := c
  hc := by linarith
  Γ := {weierstrassVolCoeff (n + 1) c * ((n : ℚ) + 1) ^ n}
  hΓ_pos := by
    intro v hv
    rw [Finset.mem_singleton] at hv
    rw [hv]
    exact mul_pos (weierstrassVolCoeff_pos (Nat.succ_pos n) hc) (by positivity)
  σ := ellipticPnVolPolyPol n c
  hσ_deg := natDegree_ellipticPnVolPolyPol_le n c

/-- Transforming `ellipticPnNumericalDataDelta` produces strictly positive `targetGamma`
volumes `{ a^r v₀ | r ≤ n + 1 }` and the expected `targetVolumePoly` formula. -/
theorem ellipticPnNumericalDataDelta_transform_spec (n : ℕ) {c a b c' : ℚ}
    (hc : 1 / 12 < c) (ha : 0 < a) (hc' : 0 ≤ c') :
    let Ξ' := (ellipticPnNumericalDataDelta n c hc).transform (a := a) (b := b) ha hc'
    Ξ'.d = n + 1 ∧
    Ξ'.c = c' ∧
    (∀ w ∈ Ξ'.Γ, 0 < w ∧
      ∃ r ≤ n + 1, a ^ r * (weierstrassVolCoeff (n + 1) c * ((n : ℚ) + 1) ^ n) = w) ∧
    Ξ'.σ = targetVolumePoly (n + 1) a b (ellipticPnVolPolyDelta n c) := by
  intro Ξ'
  refine ⟨rfl, rfl, ?_, rfl⟩
  intro w hw
  refine ⟨Ξ'.hΓ_pos w hw, ?_⟩
  rcases (mem_targetGamma_iff (n + 1) a _ w).mp hw with ⟨r, hr, v, hv, rfl⟩
  change v ∈ ({weierstrassVolCoeff (n + 1) c * ((n : ℚ) + 1) ^ n} : Finset ℚ) at hv
  rw [Finset.mem_singleton] at hv
  exact ⟨r, hr, by rw [hv]⟩

/-- Explicit volume polynomials, `v₀ = D_{1/6}^{n+1}`, and `c' = 1 / v₀` for
K3 (`n = 1`), CY3 over `ℙ²` (`n = 2`), and CY4 over `ℙ³` (`n = 3`) at `c = 1/6`. -/
theorem ellipticPn_c16_volume_poly_specializations :
    -- K3 (n = 1): v₀ = 6, σ_Δ(t) = 48t + 6, σ_pol(t) = 6(1+t)² = 6t² + 12t + 6
    (ellipticPnVolPolyDelta 1 (1 / 6) =
        Polynomial.C 48 * Polynomial.X + Polynomial.C 6 ∧
      ellipticPnVolPolyPol 1 (1 / 6) =
        Polynomial.C 6 * (1 + Polynomial.X) ^ 2 ∧
      weierstrassVolCoeff 2 (1 / 6) * (2 : ℚ) ^ 1 = 6) ∧
    -- CY3 / ℙ² (n = 2): v₀ = 63, σ_Δ(t) = 3888t² + 972t + 63, σ_pol(t) = 63(1+t)³
    (ellipticPnVolPolyDelta 2 (1 / 6) =
        Polynomial.C 3888 * Polynomial.X ^ 2 + Polynomial.C 972 * Polynomial.X +
          Polynomial.C 63 ∧
      ellipticPnVolPolyPol 2 (1 / 6) =
        Polynomial.C 63 * (1 + Polynomial.X) ^ 3 ∧
      weierstrassVolCoeff 3 (1 / 6) * (3 : ℚ) ^ 2 = 63) ∧
    -- CY4 / ℙ³ (n = 3): v₀ = 960, σ_Δ(t) = 442368t³ + 165888t² + 21504t + 960, σ_pol(t) = 960(1+t)⁴
    (ellipticPnVolPolyDelta 3 (1 / 6) =
        Polynomial.C 442368 * Polynomial.X ^ 3 + Polynomial.C 165888 * Polynomial.X ^ 2 +
          Polynomial.C 21504 * Polynomial.X + Polynomial.C 960 ∧
      ellipticPnVolPolyPol 3 (1 / 6) =
        Polynomial.C 960 * (1 + Polynomial.X) ^ 4 ∧
      weierstrassVolCoeff 4 (1 / 6) * (4 : ℚ) ^ 3 = 960) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · apply Polynomial.funext; intro t; simp [eval_ellipticPnVolPolyDelta, weierstrassVolCoeff]; ring
  · unfold ellipticPnVolPolyPol weierstrassVolCoeff; norm_num
  · unfold weierstrassVolCoeff; norm_num
  · apply Polynomial.funext; intro t; simp [eval_ellipticPnVolPolyDelta, weierstrassVolCoeff]; ring
  · unfold ellipticPnVolPolyPol weierstrassVolCoeff; norm_num
  · unfold weierstrassVolCoeff; norm_num
  · apply Polynomial.funext; intro t; simp [eval_ellipticPnVolPolyDelta, weierstrassVolCoeff]; ring
  · unfold ellipticPnVolPolyPol weierstrassVolCoeff; norm_num
  · unfold weierstrassVolCoeff; norm_num

/-! ## 2. Birkar §3.3 / §4.4 `reconstruction_criterion`, `boundary_adjusted_class`, and Basis Recovery on `N¹(X) = ℚ × ℚ` -/

/-- The zero-section class `σ = (1, 0)` in `N¹(X)_ℚ = ℚ σ ⊕ ℚ π^* H`. -/
def sigmaClass : ℚ × ℚ := (1, 0)

/-- The base hyperplane pullback `π^* H = (0, 1)` in `N¹(X)_ℚ`. -/
def hyperplaneClass : ℚ × ℚ := (0, 1)

/-- The 7-brane pullback `π^* Δ = 12(n + 1) π^* H` in `N¹(X)_ℚ`. -/
def deltaClass (n : ℕ) : ℚ × ℚ := (0, 12 * ((n : ℚ) + 1))

/-- The F-theory Weierstrass class `D_c = σ + c π^* Δ = (1, 12c(n + 1))` in `N¹(X)_ℚ`. -/
def dcClass (n : ℕ) (c : ℚ) : ℚ × ℚ := (1, 12 * c * ((n : ℚ) + 1))

/-- Decomposition `D_c = σ + c • π^* Δ` inside `ℚ × ℚ`. -/
theorem dcClass_eq_sigma_add_delta (n : ℕ) (c : ℚ) :
    dcClass n c = sigmaClass + c • deltaClass n := by
  ext
  · simp [dcClass, sigmaClass, deltaClass]
  · simp [dcClass, sigmaClass, deltaClass]; ring

/-- Direct instantiation of `Core.boundary_adjusted_class` for `K_X = 0`, `B = σ`,
`D_Φ = a • D_c`, `D = D_Φ + b • σ`:
`σ + t • D = (1 + b t) • (σ + (a t / (1 + b t)) • D_c)`. -/
theorem ellipticPn_boundary_adjusted_class (n : ℕ) {c a b t : ℚ} (hden : 1 + b * t ≠ 0) :
    sigmaClass + t • (a • dcClass n c + b • sigmaClass) =
      (1 + b * t) • (sigmaClass + (a * t / (1 + b * t)) • dcClass n c) := by
  have h := boundary_adjusted_class (G := ℚ × ℚ)
    (A := dcClass n c) (K := (0 : ℚ × ℚ)) (B := sigmaClass)
    (D_Φ := a • dcClass n c + b • (0 : ℚ × ℚ))
    (D := (a • dcClass n c + b • (0 : ℚ × ℚ)) + b • sigmaClass)
    (a := a) (b := b) (t := t) rfl rfl hden
  simpa using h

/-- **Exact polarization parameter injectivity**: `D_c = D_{c'}` in `N¹(X)_ℚ` iff `c = c'`,
and equivalently `D_c · σ(ℓ) = D_{c'} · σ(ℓ)` iff `c = c'`. -/
theorem ellipticPn_dcClass_injective (n : ℕ) (c c' : ℚ) :
    (dcClass n c = dcClass n c' ↔ c = c') ∧
    ((12 * c - 1) * ((n : ℚ) + 1) = (12 * c' - 1) * ((n : ℚ) + 1) ↔ c = c') := by
  have hne : (12 : ℚ) * ((n : ℚ) + 1) ≠ 0 := by positivity
  have hpos : ((n : ℚ) + 1) ≠ 0 := by positivity
  constructor
  · constructor
    · intro h
      have h2 := congrArg Prod.snd h
      change 12 * c * ((n : ℚ) + 1) = 12 * c' * ((n : ℚ) + 1) at h2
      have : (12 * ((n : ℚ) + 1)) * c = (12 * ((n : ℚ) + 1)) * c' := by linarith
      exact mul_left_cancel₀ hne this
    · rintro rfl; rfl
  · constructor
    · intro h
      have h1 : 12 * c - 1 = 12 * c' - 1 := mul_right_cancel₀ hpos h
      linarith
    · rintro rfl; rfl

/-- Exact `Core.reconstruction_criterion` (Birkar Proposition 3.8) instantiation:
for any equivariant map carrying `c ↦ D_c` on `N¹(X)_ℚ = ℚ × ℚ`, reflecting equality
of `c` under all morphisms holds unconditionally because `dcClass n` is injective. -/
theorem ellipticPn_reconstruction_reflects (n : ℕ)
    {Pair : Type*} (HomPair : Pair → Pair → Type 0)
    (idPair : ∀ P, HomPair P P)
    (pullPol : ∀ {P' P}, HomPair P' P → ℚ → ℚ)
    (pullDiv : ∀ {P' P}, HomPair P' P → (ℚ × ℚ) → (ℚ × ℚ))
    (h_idPol : ∀ {P} (c : ℚ), pullPol (idPair P) c = c)
    (h_equiv : ∀ {P' P} (α : HomPair P' P) (c : ℚ),
      dcClass n (pullPol α c) = pullDiv α (dcClass n c)) :
    ∀ {P' P} (α : HomPair P' P) (c' c : ℚ),
      pullDiv α (dcClass n c) = dcClass n c' → pullPol α c = c' :=
  (reconstruction_criterion (Pol := fun _ => ℚ) (Div := fun _ => ℚ × ℚ)
    HomPair idPair pullPol pullDiv h_idPol (fun _ c => dcClass n c) h_equiv).mpr
    (fun _ c c' h => (ellipticPn_dcClass_injective n c c').1.mp h)

/-- **Two-divisor reconstruction on `N¹(X)_ℚ = ℚ σ ⊕ ℚ π^* H`**:
for any distinct `c₁ ≠ c₂`, `{D_{c₁}, D_{c₂}}` has nonzero determinant `12(n+1)(c₂ - c₁)`
and explicitly recovers `π^* Δ`, `σ`, and `π^* H` via the exact `2 × 2` inverse matrix. -/
theorem ellipticPn_two_divisor_recovery (n : ℕ) {c₁ c₂ : ℚ} (hne : c₁ ≠ c₂) :
    let M : Matrix (Fin 2) (Fin 2) ℚ :=
      ![![1, 1], ![12 * c₁ * ((n : ℚ) + 1), 12 * c₂ * ((n : ℚ) + 1)]]
    M.det = 12 * ((n : ℚ) + 1) * (c₂ - c₁) ∧
    M.det ≠ 0 ∧
    (1 / (c₂ - c₁)) • (dcClass n c₂ - dcClass n c₁) = deltaClass n ∧
    (c₂ / (c₂ - c₁)) • dcClass n c₁ - (c₁ / (c₂ - c₁)) • dcClass n c₂ = sigmaClass ∧
    (1 / (12 * ((n : ℚ) + 1) * (c₂ - c₁))) • (dcClass n c₂ - dcClass n c₁) =
      hyperplaneClass := by
  intro M
  have hsub : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  have hdet : M.det = 12 * ((n : ℚ) + 1) * (c₂ - c₁) := by
    rw [Matrix.det_fin_two]
    simp [M]
    ring
  have hdet_ne : M.det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hn) hsub
  refine ⟨hdet, hdet_ne, ?_, ?_, ?_⟩
  · ext
    · simp [dcClass, deltaClass]
    · simp [dcClass, deltaClass]; field_simp [hsub]
  · ext
    · simp [dcClass, sigmaClass]; field_simp [hsub]
    · simp [dcClass, sigmaClass]; field_simp [hsub]; ring
  · ext
    · simp [dcClass, hyperplaneClass]
    · simp [dcClass, hyperplaneClass]; field_simp [hsub, hn]

/-- For any distinct `c₁ ≠ c₂`, `{D_{c₁}, D_{c₂}}` is a genuine `ℚ`-basis of `ℚ × ℚ`
with explicit coordinate representation recovering any `u σ + v π^* H`. -/
theorem ellipticPn_two_divisor_span (n : ℕ) {c₁ c₂ : ℚ} (hne : c₁ ≠ c₂) (u v : ℚ) :
    let α₁ := (12 * c₂ * ((n : ℚ) + 1) * u - v) / (12 * ((n : ℚ) + 1) * (c₂ - c₁))
    let α₂ := (v - 12 * c₁ * ((n : ℚ) + 1) * u) / (12 * ((n : ℚ) + 1) * (c₂ - c₁))
    α₁ • dcClass n c₁ + α₂ • dcClass n c₂ = (u, v) := by
  intro α₁ α₂
  have hsub : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  ext <;> simp [α₁, α₂, dcClass] <;> field_simp [hsub, hn] <;> ring

/-! ## 3. Birkar §3.3 `slc_threshold_scale_equiv`, Volume Comparison, and `PhiSet` Refinements -/

/-- Direct instantiation of `Core.slc_threshold_scale_equiv` on `N¹(X)_ℚ = ℚ × ℚ`
for `(X, σ + t₁ π^* Δ)` vs `(X, σ + (t₁ / c)(c π^* Δ))`, with K3 (`c = 1/6, t₁ = 1/60`)
and CY3 (`c = 1/6, t₁ = 1/564`) specializations.
(Note: `1/564` is the tangent `m = 7` CY3 weighted blow-up upper bound proved in
`BirkarProblem6/StringTheory/WeierstrassFermatAllDim.lean`, `explicit_cy3_P2_tangent_m7`;
it is recorded here as an explicit rational constant without importing that unbuilt file.) -/
theorem ellipticPn_slc_threshold_scale_equiv (n : ℕ)
    (isSLC : (ℚ × ℚ) → Prop) {c : ℚ} (hc : c ≠ 0) (t₁ : ℚ) :
    (isSLC (sigmaClass + t₁ • deltaClass n) ↔
      isSLC (sigmaClass + (t₁ / c) • (c • deltaClass n))) ∧
    (isSLC (sigmaClass + (1 / 60 : ℚ) • deltaClass 1) ↔
      isSLC (sigmaClass + (1 / 10 : ℚ) • ((1 / 6 : ℚ) • deltaClass 1))) ∧
    (isSLC (sigmaClass + (1 / 564 : ℚ) • deltaClass 2) ↔
      isSLC (sigmaClass + (1 / 94 : ℚ) • ((1 / 6 : ℚ) • deltaClass 2))) := by
  refine ⟨slc_threshold_scale_equiv isSLC sigmaClass (deltaClass n) hc t₁, ?_, ?_⟩
  · have h := slc_threshold_scale_equiv isSLC sigmaClass (deltaClass 1)
      (q := (1 / 6 : ℚ)) (by norm_num) (1 / 60)
    norm_num at h
    exact h
  · have h := slc_threshold_scale_equiv isSLC sigmaClass (deltaClass 2)
      (q := (1 / 6 : ℚ)) (by norm_num) (1 / 564)
    norm_num at h
    exact h

/-- Exact K3 vs CY3 threshold comparison (`1/(60c)` vs `1/(564c)`):
for every `c > 1/12`, `0 < 1/(564c) < 1/(60c)` (ratio `564 / 60 = 47 / 5`),
and at `c = 1/6`, `1/94 < 1/10`. -/
theorem k3_vs_cy3_scaled_thresholds {c t : ℚ} (hc : 1 / 12 < c) :
    (0 < 1 - 60 * c * t ↔ t < 1 / (60 * c)) ∧
    (0 < 1 - 564 * c * t ↔ t < 1 / (564 * c)) ∧
    (1 / (564 * c) < 1 / (60 * c)) ∧
    ((1 / (60 * c)) / (1 / (564 * c)) = 47 / 5) ∧
    (1 / (564 * (1 / 6 : ℚ)) = 1 / 94 ∧ 1 / (60 * (1 / 6 : ℚ)) = 1 / 10 ∧
      (1 / 94 : ℚ) < 1 / 10) := by
  have hc_pos : 0 < c := by linarith
  have h60 : 0 < 60 * c := by linarith
  have h564 : 0 < 564 * c := by linarith
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · rw [lt_div_iff₀ h60]; constructor <;> intro h <;> linarith
  · rw [lt_div_iff₀ h564]; constructor <;> intro h <;> linarith
  · exact one_div_lt_one_div_of_lt h60 (by linarith)
  · field_simp [hc_pos.ne']; norm_num

/-- **Exact volume polynomial difference `σ_Δ(t) - σ_pol(t)` at `c = 1/6`**:
- K3 (`n = 1`): `σ_Δ(t) - σ_pol(t) = 6 t (6 - t)` (strictly positive on `(0, 6)`, zero at `t = 6`,
  and at `t = 1/10`: `σ_Δ(1/10) = 54/5 = 10.8 > 363/50 = 7.26 = σ_pol(1/10)`).
- CY3 (`n = 2`): `σ_Δ(t) - σ_pol(t) = 9 t (87 + 411 t - 7 t²)` (strictly positive at `t = 1/94`). -/
theorem c16_vol_delta_vs_pol (t : ℚ) :
    ((ellipticPnVolPolyDelta 1 (1 / 6)).eval t -
        (ellipticPnVolPolyPol 1 (1 / 6)).eval t = 6 * t * (6 - t)) ∧
    ((ellipticPnVolPolyDelta 2 (1 / 6)).eval t -
        (ellipticPnVolPolyPol 2 (1 / 6)).eval t = 9 * t * (87 + 411 * t - 7 * t ^ 2)) ∧
    ((ellipticPnVolPolyPol 1 (1 / 6)).eval (1 / 10) <
        (ellipticPnVolPolyDelta 1 (1 / 6)).eval (1 / 10)) ∧
    ((ellipticPnVolPolyPol 2 (1 / 6)).eval (1 / 94) <
        (ellipticPnVolPolyDelta 2 (1 / 6)).eval (1 / 94)) := by
  have h1 : ∀ s : ℚ, (ellipticPnVolPolyDelta 1 (1 / 6)).eval s -
      (ellipticPnVolPolyPol 1 (1 / 6)).eval s = 6 * s * (6 - s) := by
    intro s
    rw [eval_ellipticPnVolPolyDelta, eval_ellipticPnVolPolyPol]
    unfold weierstrassVolCoeff; ring
  have h2 : ∀ s : ℚ, (ellipticPnVolPolyDelta 2 (1 / 6)).eval s -
      (ellipticPnVolPolyPol 2 (1 / 6)).eval s = 9 * s * (87 + 411 * s - 7 * s ^ 2) := by
    intro s
    rw [eval_ellipticPnVolPolyDelta, eval_ellipticPnVolPolyPol]
    unfold weierstrassVolCoeff; ring
  refine ⟨h1 t, h2 t, ?_, ?_⟩
  · exact sub_pos.mp (by rw [h1 (1 / 10)]; norm_num)
  · exact sub_pos.mp (by rw [h2 (1 / 94)]; norm_num)

/-- **Exact `Core.PhiSet` common refinements** for K3 (`c = 1/6, v₀ = 6, t = 1/10`),
CY3 (`c = 1/6, v₀ = 63, t = 1/94`), and CY4 (`c = 1/6, v₀ = 960`), via
`Core.phiSet_subset_inv_lcm_left/right`. -/
theorem ellipticPn_c16_phiSet_refinements :
    -- K3: lcm(6, 10) = 30
    (PhiSet (1 / (6 : ℚ)) ⊆ PhiSet (1 / (30 : ℚ)) ∧
      PhiSet (1 / (10 : ℚ)) ⊆ PhiSet (1 / (30 : ℚ))) ∧
    -- CY3: lcm(6, 63) = 126 and lcm(6, 94) = 282
    (PhiSet (1 / (6 : ℚ)) ⊆ PhiSet (1 / (126 : ℚ)) ∧
      PhiSet (1 / (63 : ℚ)) ⊆ PhiSet (1 / (126 : ℚ)) ∧
      PhiSet (1 / (6 : ℚ)) ⊆ PhiSet (1 / (282 : ℚ)) ∧
      PhiSet (1 / (94 : ℚ)) ⊆ PhiSet (1 / (282 : ℚ))) ∧
    -- CY4: lcm(6, 960) = 960
    (PhiSet (1 / (6 : ℚ)) ⊆ PhiSet (1 / (960 : ℚ))) := by
  have hl1 : Nat.lcm 6 10 = 30 := by decide
  have hl2 : Nat.lcm 6 63 = 126 := by decide
  have hl3 : Nat.lcm 6 94 = 282 := by decide
  have hl4 : Nat.lcm 6 960 = 960 := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [hl1] using phiSet_subset_inv_lcm_left (v₁ := 6) (v₂ := 10) (by norm_num) (by norm_num)
  · simpa [hl1] using phiSet_subset_inv_lcm_right (v₁ := 6) (v₂ := 10) (by norm_num) (by norm_num)
  · simpa [hl2] using phiSet_subset_inv_lcm_left (v₁ := 6) (v₂ := 63) (by norm_num) (by norm_num)
  · simpa [hl2] using phiSet_subset_inv_lcm_right (v₁ := 6) (v₂ := 63) (by norm_num) (by norm_num)
  · simpa [hl3] using phiSet_subset_inv_lcm_left (v₁ := 6) (v₂ := 94) (by norm_num) (by norm_num)
  · simpa [hl3] using phiSet_subset_inv_lcm_right (v₁ := 6) (v₂ := 94) (by norm_num) (by norm_num)
  · simpa [hl4] using phiSet_subset_inv_lcm_left (v₁ := 6) (v₂ := 960) (by norm_num) (by norm_num)

end BirkarProblem6.UsageB.EllipticPnBirkarCore

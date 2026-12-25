import Mathlib
import BirkarProblem6.Core.NumericalData
import BirkarProblem6.Core.DivisorRule
import BirkarProblem6.Core.WeierstrassSectionDiscriminantRule
import BirkarProblem6.Core.WeierstrassPriceExample
import BirkarProblem6.StringTheory.Weierstrass7Brane
import BirkarProblem6.StringTheory.BlowupLogDiscrepancy
import BirkarProblem6.UsageB.EllipticPnBirkarCore

/-!
# §8.6 Numerical and Target Data Alignment for the Weierstrass Rule

This module aligns the numerical and target data of the section–discriminant rule
`D_c = σ + c π^* Δ = (1/k)(k σ + p π^* Δ)` (`c = p/k`, `c' = 1/k`) with
`Core.NumericalData` and `Core.PhiSet`, and instantiates the associated polynomial
objects on the `Φ_{1/k}` grid, on the 10 Kodaira fibre classes, and on the 10 smooth
del Pezzo base families. All results are unconditional theorems or structure values
built from already proved fields, with no change to existing structures.

## Naming correspondence (what exists in the repository)

* **`TargetNumericalData`**: no structure named `TargetNumericalData` exists in the
  repository. The target numerical data `Ξ' = (d, Φ_{c'}, Γ', σ')` of Birkar §2.3, §3.2
  and §4.4 is represented by `BirkarProblem6.Core.NumericalData` (fields `d`, `c`
  with `Φ_c = PhiSet c`, `Γ`, `σ`), and target packages are constructed by
  `NumericalData.transform` and `NumericalData.cokernelTarget`. We construct the
  Weierstrass target package `weierstrassTargetNumericalData` as a
  `Core.NumericalData` value with `c = c' = 1/k` and prove its field alignment.
* **`sigmaPoly`**: no declaration named `sigmaPoly` exists in the repository (verified
  by repository search). The closest polynomial objects are `NumericalData.σ : ℚ[X]`,
  `Core.targetVolumePoly`, and `ellipticPnVolPolyDelta` / `ellipticPnVolPolyPol` in
  `UsageB/EllipticPnBirkarCore.lean`. For `K_X = 0` and zero boundary `B_bdry = 0`,
  `vol(t D_c) = t^d D_c^d`, so the fixed-base target volume polynomial is
  `weierstrassVolPoly d c Lpow = C (weierstrassVolCoeff d c * Lpow) * X ^ d`, where
  `Lpow` is the fixed intersection number `(-K_B)^{d-1}` (`9` for `B = ℙ², d = 3`,
  `2` for `B = ℙ¹, d = 2`). For Kodaira fibre thresholds we use the linear
  discrepancy polynomial `kodairaLctPoly k = C k.fiberLct - C k.ordDelta * X`.
* **`Φ_{1/k}` grid**: `Core.PhiSet (1 / (k : ℚ))` is the coefficient monoid
  `{q | ∃ n : ℕ, q = n * (1/k)}`. Birkar's `Φ` constrains **boundary** coefficients
  `B_bdry` of stable minimal models; the arithmetic facts below prove that for
  `c = p/k` and `B_bdry = 0` the coefficients `{0, 1, p/k, (p/k)*m}` of `D_c` (and
  `c` itself) lie in `Φ_{1/k}` and that `Φ_{p/k} ⊆ Φ_{1/k}`. This arithmetic
  membership does not by itself prove boundary adjustment or scheme-level SMM
  membership when `B_bdry ≠ 0` (see manuscript `prop:phi-grid`).
* **Threshold normalization on the `c = 1/k` grid**: for `k > 0`,
  `c = 1/k > 1/12 ↔ 36 * (1/k) - 3 > 0 ↔ k < 12` (so `36c - 3 > 0` gives `k < 12`,
  not `k < 36`). For general `c = p/k`, `1/12 < p/k ↔ 0 < 36*(p/k) - 3` and
  `c > 1/12 ↔ k < 12*p` (the latter is `Core.sectionRule_ample_iff`).

## Two meanings of "10 族" (10 families) and what is proved

Both readings occurring in the repository and manuscript are instantiated:
1. **10 Kodaira fibre classes**: `I_0, I_n (n ≥ 1), II, III, IV, I_0^*, I_n^* (n ≥ 1),
   IV^*, III^*, II^*`, represented via `KodairaFiber` of `BlowupLogDiscrepancy.lean`
   (`KodairaFiber` has 8 constructors because `I n` and `I_star n` are parameterized
   by `n : ℕ`). For `I_0` (`I 0`), `ordDelta = 0` so `Rat` division gives
   `deltaLct = 1/0 = 0`; we therefore state the smooth-fibre facts (`ordDelta = 0`,
   `fiberLct = 1`, `¬ isSingular`, `kodairaLctPoly` identically `1`) rather than a
   fibre-pullback lct formula. For each of the 9 singular classes we prove exact
   `ordDelta`, `fiberLct`, `deltaLct` values, vanishing of `(kodairaLctPoly k).eval`
   at `deltaLct`, the `1/60` discriminant-lct lower bound (with sharpness `1/60` at
   `II^*`), and `Φ_{1/k_grid}` membership of the `D_{p/k_grid}` coefficient
   `(p/k_grid) * ordDelta`.
2. **10 smooth del Pezzo base families**: `K_B² ∈ {1, ..., 9}` with **two** families
   at `K_B² = 8` (`ℙ¹ × ℙ¹` and the one-point blow-up of `ℙ²`), giving 10 families
   total. `weierstrass_ten_delPezzo_target_spec` constructs the `NumericalData`
   target packages for every `K2` in `[1, 9]` and computes the 10 explicit CY3
   volumes at `c = 1/4` in family order
   `[ℙ², ℙ¹×ℙ¹, Bl₁ ℙ², dP₇, dP₆, dP₅, dP₄, dP₃, dP₂, dP₁]` with `K²` list
   `[9, 8, 8, 7, 6, 5, 4, 3, 2, 1]` and volume list
   `[171, 152, 152, 133, 114, 95, 76, 57, 38, 19]` (`D_{1/4}³ = 171` on `ℙ²`).

## What remains open (not claimed here)

* Single-polynomial `σ'(t)` and fixed finite `Γ'` require fixing `(-K_B)^{d-1}` on
  source and target (hence `Lpow` is an explicit parameter); geometric del Pezzo
  classification (`K² = 8` two families, `(-K_B)·C ≥ 1` / `≥ 3` bounds, ampleness
  of `-K_B`) is used here only as prose motivation for the numeric parameters.
* Scheme-level relative ampleness (`IsAmple`), global uniform `δ_3(B) > 0`, full klt/slc
  thresholds `t < min 1 (δ_3/c)` and family-local stability (A1(b)), boundary-adjusted
  `Φ_c / Φ_{c'}` matching for `B_bdry ≠ 0`, and quasi-finiteness for general `f ≠ 0`
  remain open and are not asserted by any theorem in this module.
-/

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

open scoped Polynomial BigOperators
open BirkarProblem6.Core
open BirkarProblem6.Rules (maxMinorIdeal)

/-! ## 1. The `Φ_{1/k}` grid and scaling `D_c = (1/k)(k σ + p π^* Δ)` -/

/-- Scaling arithmetic of `D_c = c' N` with `c' = 1/k`, `N = k σ + p π^* Δ`:
`(1/k) * k = 1`, `(1/k) * p = p/k`, and `c / c' = (p/k)/(1/k) = p` (an integer). -/
theorem weierstrass_divisor_scale_ratio (k p : ℕ) (hk : 0 < k) :
    (1 / (k : ℚ)) * (k : ℚ) = 1 ∧
    (1 / (k : ℚ)) * (p : ℚ) = (p : ℚ) / (k : ℚ) ∧
    ((p : ℚ) / (k : ℚ)) / (1 / (k : ℚ)) = (p : ℚ) := by
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨?_, by ring, ?_⟩
  · rw [one_div, inv_mul_cancel₀ hkq]
  · field_simp [hkq] <;> ring

/-- For `c = p/k` (`k > 0`), ampleness `1/12 < c` is equivalent to `36c - 3 > 0`
together with the integer inequality `k < 12*p` of `Core.sectionRule_ample_iff`. -/
theorem sectionRule_ample_iff_inv_grid (k p : ℕ) (hk : 0 < k) :
    ((1 : ℚ) / 12 < (p : ℚ) / (k : ℚ)) ↔
      (0 < 36 * ((p : ℚ) / (k : ℚ)) - 3 ∧ k < 12 * p) := by
  have h36 : ∀ x : ℚ, (0 < 36 * x - 3 ↔ (1 : ℚ) / 12 < x) := by
    intro x
    constructor <;> intro h <;> linarith
  have hamp : ((1 : ℚ) / 12 < (p : ℚ) / (k : ℚ)) ↔ k < 12 * p :=
    sectionRule_ample_iff k p hk
  constructor
  · intro h
    exact ⟨(h36 _).mpr h, hamp.mp h⟩
  · rintro ⟨h1, -⟩
    exact (h36 _).mp h1

/-- On the integer-scaling grid `c = 1/k` (`k ≥ 1`), `c > 1/12`, `36c - 3 > 0`, and
`k < 12` are all equivalent. -/
theorem sectionRule_ample_iff_self_inv (k : ℕ) (hk : 0 < k) :
    ((1 : ℚ) / 12 < 1 / (k : ℚ)) ↔
      (0 < 36 * (1 / (k : ℚ)) - 3 ∧ k < 12) := by
  have h := sectionRule_ample_iff_inv_grid k 1 hk
  simpa using h

/-- For `d ≥ 1` and `1 ≤ k < 12` (the ample range of `c = 1/k`), the self-intersection
coefficient `(12/k)^d - (12/k - 1)^d = weierstrassVolCoeff d (1/k)` is strictly positive. -/
theorem weierstrassVolCoeff_inv_pos_of_lt_twelve {d k : ℕ} (hd : 1 ≤ d) (hk : 0 < k)
    (hk12 : k < 12) :
    0 < weierstrassVolCoeff d (1 / (k : ℚ)) := by
  apply weierstrassVolCoeff_pos hd
  have hkq : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  rw [lt_div_iff₀ hkq]
  have hk12q : (k : ℚ) < 12 := by exact_mod_cast hk12
  linarith

/-- On the `c = 1/k` grid in dimension `d = 2`, positivity of
`weierstrassVolCoeff 2 (1/k) = 24/k - 1` holds **iff** `k < 24` (wider than the
ampleness range `k < 12`, since `D_c^2 = 48c - 2` is positive already for `c > 1/24`). -/
theorem weierstrassVolCoeff_two_inv_iff_lt_twenty_four {k : ℕ} (hk : 0 < k) :
    (0 < weierstrassVolCoeff 2 (1 / (k : ℚ))) ↔ k < 24 := by
  have hkq : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have hval : weierstrassVolCoeff 2 (1 / (k : ℚ)) = 24 / (k : ℚ) - 1 := by
    unfold weierstrassVolCoeff
    ring
  rw [hval]
  constructor
  · intro h
    have hdiv : (1 : ℚ) < 24 / (k : ℚ) := by linarith
    have hmul := (lt_div_iff₀ hkq).mp hdiv
    have h24 : (k : ℚ) < 24 := by linarith
    exact_mod_cast h24
  · intro h
    have h24 : (k : ℚ) < 24 := by exact_mod_cast h
    have hdiv : (1 : ℚ) < 24 / (k : ℚ) := by
      rw [lt_div_iff₀ hkq]
      linarith
    linarith

/-- `Φ_{1/k}` grid arithmetic for `D_c = σ + (p/k) π^* Δ` with `B_bdry = 0` and `k > 0`:
zero boundary coefficient `0`, section coefficient `1`, discriminant coefficient `p/k`,
multiplicity-`m` 7-brane coefficient `(p/k) * m`, the inclusion `Φ_{p/k} ⊆ Φ_{1/k}`,
and the §4.4 boundary-adjusted coefficient form `m' + b * (n' * (p/k))` (using the
given `b, n` in the stated conjunction) all belong to `Φ_{1/k}` (or hold as inclusion). -/
theorem weierstrass_coefficients_mem_phiSet_inv (k p m b n : ℕ) (hk : 0 < k) :
    (0 : ℚ) ∈ PhiSet (1 / (k : ℚ)) ∧
    (1 : ℚ) ∈ PhiSet (1 / (k : ℚ)) ∧
    ((p : ℚ) / (k : ℚ)) ∈ PhiSet (1 / (k : ℚ)) ∧
    ((p : ℚ) / (k : ℚ)) * (m : ℚ) ∈ PhiSet (1 / (k : ℚ)) ∧
    PhiSet ((p : ℚ) / (k : ℚ)) ⊆ PhiSet (1 / (k : ℚ)) ∧
    (m : ℚ) + (b : ℚ) * ((n : ℚ) * ((p : ℚ) / (k : ℚ))) ∈ PhiSet (1 / (k : ℚ)) := by
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨zero_mem_phiSet _, by simpa using nat_mem_phiSet_inv k 1 hk, ?_, ?_,
    phiSet_subset_inv_denom hk, ?_⟩
  · refine ⟨p, ?_⟩
    ring
  · refine ⟨p * m, ?_⟩
    push_cast
    field_simp [hkq] <;> ring
  · exact cokernel_boundary_coeff_mem_phiSet hk

/-! ## 2. Target volume polynomial `σ'` and `NumericalData` field alignment -/

/-- Fixed-base target volume polynomial `σ'(t) = t^d · D_c^d` for `K_X = 0`,
`B_bdry = 0`, with fixed base intersection factor `Lpow = (-K_B)^{d-1}`.
(Stand-in for the requested `sigmaPoly`, which does not exist under that name in
the repository; see module docstring.) -/
noncomputable def weierstrassVolPoly (d : ℕ) (c Lpow : ℚ) : ℚ[X] :=
  Polynomial.C (weierstrassVolCoeff d c * Lpow) * Polynomial.X ^ d

/-- Evaluation, degree bound (and exact degree `d` when the leading coefficient is
positive), and compatibility with `Core.targetVolumePoly` for `weierstrassVolPoly`. -/
theorem weierstrassVolPoly_spec (d : ℕ) (c Lpow : ℚ) :
    (∀ t : ℚ, (weierstrassVolPoly d c Lpow).eval t =
      t ^ d * (weierstrassVolCoeff d c * Lpow)) ∧
    (weierstrassVolPoly d c Lpow).natDegree ≤ d ∧
    (0 < weierstrassVolCoeff d c * Lpow → (weierstrassVolPoly d c Lpow).natDegree = d) ∧
    (∀ a b t : ℚ, 1 + b * t ≠ 0 →
      (targetVolumePoly d a b (weierstrassVolPoly d c Lpow)).eval t =
        (1 + b * t) ^ d * ((weierstrassVolCoeff d c * Lpow) * (a * t / (1 + b * t)) ^ d)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    simp only [weierstrassVolPoly, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] <;> ring
  · unfold weierstrassVolPoly
    exact Polynomial.natDegree_C_mul_X_pow_le _ _
  · intro hpos
    unfold weierstrassVolPoly
    exact Polynomial.natDegree_C_mul_X_pow d _ hpos.ne'
  · intro a b t hden
    have hdeg : (weierstrassVolPoly d c Lpow).natDegree ≤ d := by
      unfold weierstrassVolPoly
      exact Polynomial.natDegree_C_mul_X_pow_le _ _
    rw [eval_targetVolumePoly d a b _ hdeg hden]
    simp only [weierstrassVolPoly, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]

section TargetPackage

variable (d k p : ℕ) (Lpow : ℚ) (hd : 1 ≤ d) (hk : 0 < k)
  (hamp : (1 : ℚ) / 12 < (p : ℚ) / (k : ℚ)) (hL : 0 < Lpow)

/-- The Weierstrass rule's target numerical data package `Ξ' : Core.NumericalData`
(with `Φ_{c'} = Φ_{1/k}`, singleton `Γ' = {weierstrassVolCoeff d (p/k) * Lpow}`, and
`σ' = weierstrassVolPoly d (p/k) Lpow`). The `c` field of `NumericalData` is the
coefficient-grid parameter `c' = 1/k`. -/
noncomputable def weierstrassTargetNumericalData : NumericalData where
  d := d
  c := 1 / (k : ℚ)
  hc := div_nonneg zero_le_one (by exact_mod_cast hk.le)
  Γ := {weierstrassVolCoeff d ((p : ℚ) / (k : ℚ)) * Lpow}
  hΓ_pos := by
    intro v hv
    rw [Finset.mem_singleton] at hv
    rw [hv]
    exact mul_pos (weierstrassVolCoeff_pos hd hamp) hL
  σ := weierstrassVolPoly d ((p : ℚ) / (k : ℚ)) Lpow
  hσ_deg := by
    unfold weierstrassVolPoly
    exact Polynomial.natDegree_C_mul_X_pow_le _ _

/-- Field-by-field alignment of `weierstrassTargetNumericalData` with the target data
`Ξ' = (d, Φ_{1/k}, {D_c^d}, t^d D_c^d)`: `Ξ'.d = d`, `Ξ'.c = 1/k` with
`Φ_{Ξ'.c} = Φ_{1/k}`, `Ξ'.Γ` is the positive singleton volume `weierstrassVolCoeff d (p/k) * Lpow`,
`σ'(t) = t^d * (weierstrassVolCoeff d (p/k) * Lpow)`, and `σ'.natDegree = d`. -/
theorem weierstrassTargetNumericalData_fields :
    (weierstrassTargetNumericalData d k p Lpow hd hk hamp hL).d = d ∧
    (weierstrassTargetNumericalData d k p Lpow hd hk hamp hL).c = 1 / (k : ℚ) ∧
    PhiSet (weierstrassTargetNumericalData d k p Lpow hd hk hamp hL).c =
      PhiSet (1 / (k : ℚ)) ∧
    (weierstrassTargetNumericalData d k p Lpow hd hk hamp hL).Γ =
      {weierstrassVolCoeff d ((p : ℚ) / (k : ℚ)) * Lpow} ∧
    (∀ v ∈ (weierstrassTargetNumericalData d k p Lpow hd hk hamp hL).Γ, 0 < v) ∧
    (∀ t : ℚ, (weierstrassTargetNumericalData d k p Lpow hd hk hamp hL).σ.eval t =
      t ^ d * (weierstrassVolCoeff d ((p : ℚ) / (k : ℚ)) * Lpow)) ∧
    (weierstrassTargetNumericalData d k p Lpow hd hk hamp hL).σ.natDegree = d := by
  have hvol : 0 < weierstrassVolCoeff d ((p : ℚ) / (k : ℚ)) * Lpow :=
    mul_pos (weierstrassVolCoeff_pos hd hamp) hL
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact (weierstrassTargetNumericalData d k p Lpow hd hk hamp hL).hΓ_pos
  · intro t
    show (weierstrassVolPoly d ((p : ℚ) / (k : ℚ)) Lpow).eval t = _
    exact (weierstrassVolPoly_spec d ((p : ℚ) / (k : ℚ)) Lpow).1 t
  · show (weierstrassVolPoly d ((p : ℚ) / (k : ℚ)) Lpow).natDegree = d
    exact Polynomial.natDegree_C_mul_X_pow d _ hvol.ne'

end TargetPackage

/-- Alignment of `NumericalData.cokernelTarget` (Birkar §4.4 `c' = 1/v₀` construction)
with `Φ_{1/v₀}`, `targetGamma` and `targetVolumePoly`: all fields match `Ξ.transform`
definitionally and every transformed fibre volume in `Γ'` is strictly positive. -/
theorem weierstrass_cokernelTarget_alignment
    (Ξ : NumericalData) (v₀ a b : ℕ) (hv₀ : 0 < v₀) (ha : 0 < a) :
    (Ξ.cokernelTarget v₀ hv₀ a b ha).c = 1 / (v₀ : ℚ) ∧
    (Ξ.cokernelTarget v₀ hv₀ a b ha).d = Ξ.d ∧
    PhiSet (Ξ.cokernelTarget v₀ hv₀ a b ha).c = PhiSet (1 / (v₀ : ℚ)) ∧
    (Ξ.cokernelTarget v₀ hv₀ a b ha).Γ = targetGamma Ξ.d ((a : ℚ)) Ξ.Γ ∧
    (∀ w ∈ (Ξ.cokernelTarget v₀ hv₀ a b ha).Γ, 0 < w) ∧
    (Ξ.cokernelTarget v₀ hv₀ a b ha).σ =
      targetVolumePoly Ξ.d ((a : ℚ)) ((b : ℚ)) Ξ.σ := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl⟩
  exact (Ξ.cokernelTarget v₀ hv₀ a b ha).hΓ_pos

/-- Discriminant normalization alignment across all representations in the repo:
the short Weierstrass discriminant `weierstrassDiscriminant f g` is literally
`4 f³ + 27 g²`, equals the `5 × 5` Sylvester determinant `det (sylvesterCubic f g)`,
generates the Fitting ideal `Fitt_0 (coker sylvesterCubic)` (`maxMinorIdeal`), and is
`-1/16` times Mathlib's `WeierstrassCurve.Δ` (`W.Δ = -16 Δ_short`). -/
theorem weierstrass_discriminant_and_sylvester_alignment {R : Type*} [CommRing R]
    (f g : R) :
    weierstrassDiscriminant f g = 4 * f ^ 3 + 27 * g ^ 2 ∧
    (sylvesterCubic f g).det = weierstrassDiscriminant f g ∧
    maxMinorIdeal (sylvesterCubic f g) =
      Ideal.span ({4 * f ^ 3 + 27 * g ^ 2} : Set R) ∧
    (_root_.WeierstrassCurve.mk 0 0 0 f g).Δ =
      -16 * weierstrassDiscriminant f g := by
  refine ⟨rfl, det_sylvesterCubic f g, ?_, BirkarProblem6.StringTheory.WeierstrassCurve.Δ_short f g⟩
  rw [maxMinorIdeal_sylvesterCubic] <;> rfl

/-! ## 3A. Ten Kodaira fibre classes: `kodairaLctPoly` and `Φ_{1/k}` instantiations -/

/-- Linear log-canonical discrepancy polynomial of a Kodaira fibre `k`:
`a(t) = lct(X, F_v) - t * ord_v(Δ)`. For singular fibres its unique root is
`deltaLct k = lct(X, π^*Δ)`. (Polynomial instantiation object for the 10 Kodaira
classes; `sigmaPoly` does not exist under that name in the repository.) -/
noncomputable def kodairaLctPoly (k : KodairaFiber) : ℚ[X] :=
  Polynomial.C k.fiberLct - Polynomial.C (k.ordDelta : ℚ) * Polynomial.X

/-- Evaluation formula for `kodairaLctPoly`. -/
theorem kodairaLctPoly_eval (k : KodairaFiber) (t : ℚ) :
    (kodairaLctPoly k).eval t = k.fiberLct - t * (k.ordDelta : ℚ) := by
  unfold kodairaLctPoly
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] <;> ring

/-- Kodaira class 1/10: `I_0` (smooth fibre, `KodairaFiber.I 0`). `ordDelta = 0`,
`fiberLct = 1`, excluded from `isSingular`; `kodairaLctPoly` is the constant `1`. -/
theorem kodaira_I0_lct_and_grid (kgrid p : ℕ) (hkgrid : 0 < kgrid) :
    (KodairaFiber.I 0).ordDelta = 0 ∧
    (KodairaFiber.I 0).fiberLct = 1 ∧
    ¬ (KodairaFiber.I 0).isSingular ∧
    (∀ t : ℚ, (kodairaLctPoly (KodairaFiber.I 0)).eval t = 1) ∧
    (((p : ℚ) / (kgrid : ℚ)) * ((KodairaFiber.I 0).ordDelta : ℚ) ∈
      PhiSet (1 / (kgrid : ℚ))) := by
  refine ⟨rfl, rfl, by simp [KodairaFiber.isSingular], ?_, ?_⟩
  · intro t
    rw [kodairaLctPoly_eval]
    norm_num [KodairaFiber.fiberLct, KodairaFiber.ordDelta]
  · exact (weierstrass_coefficients_mem_phiSet_inv kgrid p _ 0 0 hkgrid).2.2.2.1

/-- Kodaira class 2/10: `I_n` (`n ≥ 1`, `KodairaFiber.I n`). `ordDelta = n`,
`fiberLct = 1`, `deltaLct = 1/n`, `kodairaLctPoly` vanishes at `deltaLct`,
`1/60 ≤ deltaLct` whenever `n ≤ 24`, and `Φ_{1/k_grid}` coefficient membership. -/
theorem kodaira_In_lct_and_grid (n kgrid p : ℕ) (hn : 1 ≤ n) (hkgrid : 0 < kgrid) :
    (KodairaFiber.I n).ordDelta = n ∧
    (KodairaFiber.I n).fiberLct = 1 ∧
    (KodairaFiber.I n).deltaLct = 1 / (n : ℚ) ∧
    (kodairaLctPoly (KodairaFiber.I n)).eval (KodairaFiber.I n).deltaLct = 0 ∧
    (n ≤ 24 → (1 : ℚ) / 60 ≤ (KodairaFiber.I n).deltaLct) ∧
    (((p : ℚ) / (kgrid : ℚ)) * ((KodairaFiber.I n).ordDelta : ℚ) ∈
      PhiSet (1 / (kgrid : ℚ))) := by
  have hnq : (n : ℚ) ≠ 0 := by
    have hn0 : n ≠ 0 := by omega
    exact_mod_cast hn0
  have hd : (KodairaFiber.I n).deltaLct = 1 / (n : ℚ) := by
    simp [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta]
  refine ⟨rfl, rfl, hd, ?_, ?_, ?_⟩
  · rw [kodairaLctPoly_eval, hd]
    have hf : (KodairaFiber.I n).fiberLct = (1 : ℚ) := rfl
    have ho : ((KodairaFiber.I n).ordDelta : ℚ) = (n : ℚ) := by
      simp [KodairaFiber.ordDelta]
    rw [hf, ho, one_div, inv_mul_cancel₀ hnq, sub_self]
  · intro hn24
    exact kodaira_delta_lct_ge_one_sixtieth (KodairaFiber.I n) hn hn24
  · exact (weierstrass_coefficients_mem_phiSet_inv kgrid p _ 0 0 hkgrid).2.2.2.1

/-- Kodaira class 3/10: `II` (`ord Δ = 2`, `lct = 5/6`, `deltaLct = 5/12`). -/
theorem kodaira_II_lct_and_grid (kgrid p : ℕ) (hkgrid : 0 < kgrid) :
    KodairaFiber.II.ordDelta = 2 ∧
    KodairaFiber.II.fiberLct = 5 / 6 ∧
    KodairaFiber.II.deltaLct = 5 / 12 ∧
    (kodairaLctPoly KodairaFiber.II).eval KodairaFiber.II.deltaLct = 0 ∧
    (1 : ℚ) / 60 ≤ KodairaFiber.II.deltaLct ∧
    (((p : ℚ) / (kgrid : ℚ)) * (KodairaFiber.II.ordDelta : ℚ) ∈
      PhiSet (1 / (kgrid : ℚ))) := by
  have hlct : (1 : ℚ) / 60 ≤ KodairaFiber.II.deltaLct :=
    kodaira_delta_lct_ge_one_sixtieth KodairaFiber.II
      (by simp [KodairaFiber.isSingular]) (by norm_num [KodairaFiber.ordDelta])
  refine ⟨rfl, rfl, ?_, ?_, hlct, ?_⟩
  · norm_num [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta]
  · rw [kodairaLctPoly_eval]
    norm_num [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta]
  · exact (weierstrass_coefficients_mem_phiSet_inv kgrid p _ 0 0 hkgrid).2.2.2.1

/-- Kodaira class 4/10: `III` (`ord Δ = 3`, `lct = 3/4`, `deltaLct = 1/4`). -/
theorem kodaira_III_lct_and_grid (kgrid p : ℕ) (hkgrid : 0 < kgrid) :
    KodairaFiber.III.ordDelta = 3 ∧
    KodairaFiber.III.fiberLct = 3 / 4 ∧
    KodairaFiber.III.deltaLct = 1 / 4 ∧
    (kodairaLctPoly KodairaFiber.III).eval KodairaFiber.III.deltaLct = 0 ∧
    (1 : ℚ) / 60 ≤ KodairaFiber.III.deltaLct ∧
    (((p : ℚ) / (kgrid : ℚ)) * (KodairaFiber.III.ordDelta : ℚ) ∈
      PhiSet (1 / (kgrid : ℚ))) := by
  have hlct : (1 : ℚ) / 60 ≤ KodairaFiber.III.deltaLct :=
    kodaira_delta_lct_ge_one_sixtieth KodairaFiber.III
      (by simp [KodairaFiber.isSingular]) (by norm_num [KodairaFiber.ordDelta])
  refine ⟨rfl, rfl, ?_, ?_, hlct, ?_⟩
  · norm_num [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta]
  · rw [kodairaLctPoly_eval]
    norm_num [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta]
  · exact (weierstrass_coefficients_mem_phiSet_inv kgrid p _ 0 0 hkgrid).2.2.2.1

/-- Kodaira class 5/10: `IV` (`ord Δ = 4`, `lct = 2/3`, `deltaLct = 1/6`). -/
theorem kodaira_IV_lct_and_grid (kgrid p : ℕ) (hkgrid : 0 < kgrid) :
    KodairaFiber.IV.ordDelta = 4 ∧
    KodairaFiber.IV.fiberLct = 2 / 3 ∧
    KodairaFiber.IV.deltaLct = 1 / 6 ∧
    (kodairaLctPoly KodairaFiber.IV).eval KodairaFiber.IV.deltaLct = 0 ∧
    (1 : ℚ) / 60 ≤ KodairaFiber.IV.deltaLct ∧
    (((p : ℚ) / (kgrid : ℚ)) * (KodairaFiber.IV.ordDelta : ℚ) ∈
      PhiSet (1 / (kgrid : ℚ))) := by
  have hlct : (1 : ℚ) / 60 ≤ KodairaFiber.IV.deltaLct :=
    kodaira_delta_lct_ge_one_sixtieth KodairaFiber.IV
      (by simp [KodairaFiber.isSingular]) (by norm_num [KodairaFiber.ordDelta])
  refine ⟨rfl, rfl, ?_, ?_, hlct, ?_⟩
  · norm_num [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta]
  · rw [kodairaLctPoly_eval]
    norm_num [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta]
  · exact (weierstrass_coefficients_mem_phiSet_inv kgrid p _ 0 0 hkgrid).2.2.2.1

/-- Kodaira class 6/10: `I_0^*` (`D_4`, `ord Δ = 6`, `lct = 1/2`, `deltaLct = 1/12`,
exactly the Weierstrass ampleness threshold value `1/12`). -/
theorem kodaira_I0_star_lct_and_grid (kgrid p : ℕ) (hkgrid : 0 < kgrid) :
    (KodairaFiber.I_star 0).ordDelta = 6 ∧
    (KodairaFiber.I_star 0).fiberLct = 1 / 2 ∧
    (KodairaFiber.I_star 0).deltaLct = 1 / 12 ∧
    (kodairaLctPoly (KodairaFiber.I_star 0)).eval (KodairaFiber.I_star 0).deltaLct = 0 ∧
    (1 : ℚ) / 60 ≤ (KodairaFiber.I_star 0).deltaLct ∧
    (((p : ℚ) / (kgrid : ℚ)) * ((KodairaFiber.I_star 0).ordDelta : ℚ) ∈
      PhiSet (1 / (kgrid : ℚ))) := by
  have hlct : (1 : ℚ) / 60 ≤ (KodairaFiber.I_star 0).deltaLct :=
    kodaira_delta_lct_ge_one_sixtieth (KodairaFiber.I_star 0)
      (by simp [KodairaFiber.isSingular]) (by norm_num [KodairaFiber.ordDelta])
  refine ⟨?_, rfl, ?_, ?_, hlct, ?_⟩
  · norm_num [KodairaFiber.ordDelta]
  · norm_num [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta]
  · rw [kodairaLctPoly_eval]
    norm_num [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta]
  · exact (weierstrass_coefficients_mem_phiSet_inv kgrid p _ 0 0 hkgrid).2.2.2.1

/-- Kodaira class 7/10: `I_n^*` (`n ≥ 1`, `ord Δ = n + 6`, `lct = 1/2`,
`deltaLct = (1/2)/(n+6)`, `1/60 ≤ deltaLct` for `n ≤ 18` i.e. `ord Δ ≤ 24`). -/
theorem kodaira_In_star_lct_and_grid (n kgrid p : ℕ) (hn : 1 ≤ n) (hkgrid : 0 < kgrid) :
    (KodairaFiber.I_star n).ordDelta = n + 6 ∧
    (KodairaFiber.I_star n).fiberLct = 1 / 2 ∧
    (KodairaFiber.I_star n).deltaLct = (1 / 2 : ℚ) / ((n : ℚ) + 6) ∧
    (kodairaLctPoly (KodairaFiber.I_star n)).eval (KodairaFiber.I_star n).deltaLct = 0 ∧
    (n ≤ 18 → (1 : ℚ) / 60 ≤ (KodairaFiber.I_star n).deltaLct) ∧
    (((p : ℚ) / (kgrid : ℚ)) * ((KodairaFiber.I_star n).ordDelta : ℚ) ∈
      PhiSet (1 / (kgrid : ℚ))) := by
  have hpos : (0 : ℚ) < (n : ℚ) + 6 := by positivity
  have hd : (KodairaFiber.I_star n).deltaLct = (1 / 2 : ℚ) / ((n : ℚ) + 6) := by
    simp [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta]
  refine ⟨rfl, rfl, hd, ?_, ?_, ?_⟩
  · rw [kodairaLctPoly_eval, hd]
    have hf : (KodairaFiber.I_star n).fiberLct = (1 / 2 : ℚ) := rfl
    have ho : ((KodairaFiber.I_star n).ordDelta : ℚ) = (n : ℚ) + 6 := by
      simp [KodairaFiber.ordDelta]
    rw [hf, ho]
    field_simp [ne_of_gt hpos] <;> ring
  · intro hn18
    apply kodaira_delta_lct_ge_one_sixtieth (KodairaFiber.I_star n)
      (by simp [KodairaFiber.isSingular])
    simp only [KodairaFiber.ordDelta]
    omega
  · exact (weierstrass_coefficients_mem_phiSet_inv kgrid p _ 0 0 hkgrid).2.2.2.1

/-- Kodaira class 8/10: `IV^*` (`E_6`, `ord Δ = 8`, `lct = 1/3`, `deltaLct = 1/24`). -/
theorem kodaira_IV_star_lct_and_grid (kgrid p : ℕ) (hkgrid : 0 < kgrid) :
    KodairaFiber.IV_star.ordDelta = 8 ∧
    KodairaFiber.IV_star.fiberLct = 1 / 3 ∧
    KodairaFiber.IV_star.deltaLct = 1 / 24 ∧
    (kodairaLctPoly KodairaFiber.IV_star).eval KodairaFiber.IV_star.deltaLct = 0 ∧
    (1 : ℚ) / 60 ≤ KodairaFiber.IV_star.deltaLct ∧
    (((p : ℚ) / (kgrid : ℚ)) * (KodairaFiber.IV_star.ordDelta : ℚ) ∈
      PhiSet (1 / (kgrid : ℚ))) := by
  have hlct : (1 : ℚ) / 60 ≤ KodairaFiber.IV_star.deltaLct :=
    kodaira_delta_lct_ge_one_sixtieth KodairaFiber.IV_star
      (by simp [KodairaFiber.isSingular]) (by norm_num [KodairaFiber.ordDelta])
  refine ⟨rfl, rfl, ?_, ?_, hlct, ?_⟩
  · norm_num [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta]
  · rw [kodairaLctPoly_eval]
    norm_num [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta]
  · exact (weierstrass_coefficients_mem_phiSet_inv kgrid p _ 0 0 hkgrid).2.2.2.1

/-- Kodaira class 9/10: `III^*` (`E_7`, `ord Δ = 9`, `lct = 1/4`, `deltaLct = 1/36`). -/
theorem kodaira_III_star_lct_and_grid (kgrid p : ℕ) (hkgrid : 0 < kgrid) :
    KodairaFiber.III_star.ordDelta = 9 ∧
    KodairaFiber.III_star.fiberLct = 1 / 4 ∧
    KodairaFiber.III_star.deltaLct = 1 / 36 ∧
    (kodairaLctPoly KodairaFiber.III_star).eval KodairaFiber.III_star.deltaLct = 0 ∧
    (1 : ℚ) / 60 ≤ KodairaFiber.III_star.deltaLct ∧
    (((p : ℚ) / (kgrid : ℚ)) * (KodairaFiber.III_star.ordDelta : ℚ) ∈
      PhiSet (1 / (kgrid : ℚ))) := by
  have hlct : (1 : ℚ) / 60 ≤ KodairaFiber.III_star.deltaLct :=
    kodaira_delta_lct_ge_one_sixtieth KodairaFiber.III_star
      (by simp [KodairaFiber.isSingular]) (by norm_num [KodairaFiber.ordDelta])
  refine ⟨rfl, rfl, ?_, ?_, hlct, ?_⟩
  · norm_num [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta]
  · rw [kodairaLctPoly_eval]
    norm_num [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta]
  · exact (weierstrass_coefficients_mem_phiSet_inv kgrid p _ 0 0 hkgrid).2.2.2.1

/-- Kodaira class 10/10: `II^*` (`E_8`, `ord Δ = 10`, `lct = 1/6`), the sharp extremal
fibre attaining `deltaLct = lct(X, π^*Δ) = 1/60`. -/
theorem kodaira_II_star_lct_and_grid (kgrid p : ℕ) (hkgrid : 0 < kgrid) :
    KodairaFiber.II_star.ordDelta = 10 ∧
    KodairaFiber.II_star.fiberLct = 1 / 6 ∧
    KodairaFiber.II_star.deltaLct = 1 / 60 ∧
    (kodairaLctPoly KodairaFiber.II_star).eval KodairaFiber.II_star.deltaLct = 0 ∧
    (1 : ℚ) / 60 ≤ KodairaFiber.II_star.deltaLct ∧
    (((p : ℚ) / (kgrid : ℚ)) * (KodairaFiber.II_star.ordDelta : ℚ) ∈
      PhiSet (1 / (kgrid : ℚ))) := by
  have hlct : (1 : ℚ) / 60 ≤ KodairaFiber.II_star.deltaLct :=
    kodaira_delta_lct_ge_one_sixtieth KodairaFiber.II_star
      (by simp [KodairaFiber.isSingular]) (by norm_num [KodairaFiber.ordDelta])
  refine ⟨rfl, rfl, kodaira_delta_lct_eq_one_sixtieth_II_star, ?_, hlct, ?_⟩
  · rw [kodairaLctPoly_eval]
    norm_num [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta]
  · exact (weierstrass_coefficients_mem_phiSet_inv kgrid p _ 0 0 hkgrid).2.2.2.1

/-! ## 3B. Ten smooth del Pezzo base families: CY3 target data and `c = 1/4` volumes -/

/-- Smooth del Pezzo base families have `K_B² ∈ {1, ..., 9}` with two families at
`K_B² = 8` (`ℙ¹ × ℙ¹` and the one-point blow-up of `ℙ²`), 10 families in total.
For CY3 (`d = 3`) over any base with fixed `K_B² = K2 ∈ [1, 9]` and any `c = p/k > 1/12`,
`weierstrassTargetNumericalData` gives a single-polynomial `NumericalData` target
package on the `Φ_{1/k}` grid with `Γ' = {weierstrassVolCoeff 3 (p/k) * K2}` and
`σ'(t) = t^3 · weierstrassVolCoeff 3 (p/k) * K2` of exact degree `3`.
At the canonical polarization `c = 1/4` (`12c = 3`, `weierstrassVolCoeff 3 (1/4) = 19`),
the 10 family volumes (`D_{1/4}³ = 19 * K²`) in the family order
`[ℙ², ℙ¹×ℙ¹, Bl₁ ℙ², dP₇, dP₆, dP₅, dP₄, dP₃, dP₂, dP₁]` are
`[171, 152, 152, 133, 114, 95, 76, 57, 38, 19]` (the first entry `171` matches
`Core.weierstrass_cy3_P2_quarter_volume`). Geometric del Pezzo classification and
`(-K_B²)` intersection bounds are not assumed as Lean geometry here; only the
numerical target packages and exact volume arithmetic are proved. -/
theorem weierstrass_ten_delPezzo_target_spec (k p : ℕ) (hk : 0 < k)
    (hamp : (1 : ℚ) / 12 < (p : ℚ) / (k : ℚ)) :
    (∀ K2 : ℚ, (1 : ℚ) ≤ K2 →
      ∃ Ξ' : NumericalData,
        Ξ'.d = 3 ∧
        Ξ'.c = 1 / (k : ℚ) ∧
        PhiSet Ξ'.c = PhiSet (1 / (k : ℚ)) ∧
        Ξ'.Γ = {weierstrassVolCoeff 3 ((p : ℚ) / (k : ℚ)) * K2} ∧
        (∀ v ∈ Ξ'.Γ, 0 < v) ∧
        (∀ t : ℚ, Ξ'.σ.eval t = t ^ 3 * (weierstrassVolCoeff 3 ((p : ℚ) / (k : ℚ)) * K2)) ∧
        Ξ'.σ.natDegree = 3) ∧
    (([9, 8, 8, 7, 6, 5, 4, 3, 2, 1] : List ℚ).map
        (fun K2 => weierstrassVolCoeff 3 (1 / 4 : ℚ) * K2) =
      [171, 152, 152, 133, 114, 95, 76, 57, 38, 19]) := by
  refine ⟨?_, ?_⟩
  · intro K2 hK2
    have hL : (0 : ℚ) < K2 := by linarith
    have hfields := weierstrassTargetNumericalData_fields 3 k p K2 (by norm_num) hk hamp hL
    exact ⟨weierstrassTargetNumericalData 3 k p K2 (by norm_num) hk hamp hL, hfields⟩
  · have h19 : weierstrassVolCoeff 3 (1 / 4 : ℚ) = 19 :=
      weierstrassVolCoeff_three_quarter.2
    rw [h19] <;> norm_num [List.map]

end BirkarProblem6.StringTheory

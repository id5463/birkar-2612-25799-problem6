import Mathlib
import BirkarProblem6.StringTheory.WeierstrassHigherDim
import BirkarProblem6.StringTheory.Cy3LctSharp
import BirkarProblem6.Vendor.AffineLogThresholds

/-!
# Weighted Valuation, Explicit Blow-up Charts, and Analytic Threshold Bounds for CY3 Models

This file bridges the pure `ℕ` arithmetic of `BirkarProblem6/StringTheory/Cy3LctSharp.lean` to
actual `MvPolynomial` weighted valuations, explicit 4D toric/weighted blow-up chart pullbacks,
and the analytic integrability formulation in `BirkarProblem6/Vendor/AffineLogThresholds.lean`.

## Contents and reuse record

1. **Weighted vanishing order `weightedOrd`, `AddValuation`, and initial form `initialForm`:**
   - Reuses Mathlib's `MvPowerSeries.weightedOrder` (from `Mathlib.RingTheory.MvPowerSeries.Order`,
     taking values in `ℕ∞`, which is definitionally `WithTop ℕ`) via `MvPolynomial.toMvPowerSeries`,
     `MvPolynomial.weightedHomogeneousComponent` / `MvPolynomial.IsWeightedHomogeneous`
     (from `Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous`), and `AddValuation.of`
     (from `Mathlib.RingTheory.Valuation.Basic`).
   - Proves exact equivalence with `p.support.inf (fun m => (Finsupp.weight w m : ℕ∞))`,
     multiplicativity `weightedOrd_mul_eq` over any integral domain (packaging `weightedOrd` as a
     genuine `AddValuation (MvPolynomial σ R) ℕ∞`), exact `weightedOrd_pow_eq`,
     `initialForm` properties (including `initialForm_mul`), and disjoint-support evaluation
     lemmas including `weightedOrd_weierstrass_eq_min`.
2. **Exact polynomial bridge for `II* + II* + I_2` (`g = s⁵ t⁵ (s + t)`):**
   - Exact equalities for `weightedOrd ![a, b, c, d]` on `gIIstarI2`, `ΔIIstarI2`, `PIIstarI2`
     for all `a b c d : ℕ`.
   - Polynomial-level ratio bound `cy3_IIstar_IIstar_I2_weightedOrd_ratio_ge` (`≥ 1/132`) and
     sharpness at `![22, 33, 6, 6]`.
3. **Exact polynomial bridge for `g_{13,11} = s¹³ + t¹¹`:**
   - Exact equalities for `weightedOrd ![a, b, c, d]` on `g13_11`, `Δ13_11`, `P13_11`
     for all `a b c d : ℕ`.
   - Polynomial-level ratio bound `cy3_s13_t11_weightedOrd_ratio_ge` (`≥ 1/1716`, via
     `weight_bound_13_11_via_pair`) and sharpness at `![286, 429, 66, 78]`.
   - Squarefreeness `g13_11Base_squarefree` (hence no non-unit `p` with `p^6 ∣ g13_11Base`)
     and isolated Jacobian singularity `P13_11_singular_iff_origin` (via
     `weierstrass_additive_singular_iff_dg_zero`). Note: we do NOT formalize Reid/Varchenko's
     theorem that `y² = x³ + s¹³ + t¹¹` is globally canonical/terminal.
4. **General three-line family `g = s^{e₁} t^{e₂} (s + t)^{e₃}`:**
   - Exact `weightedOrd` formulas linked directly to `three_line_family_le` and
     `weight_bound_of_le`.
5. **Explicit 4D weighted blow-up coordinate charts:**
   - `weightedChartAlgHom w k` on `MvPolynomial (Fin 4) R`, exact Jacobian determinant
     `C (w k : R) * X k ^ ((∑ i, w i) - 1)`, divisibility by `X k ^ weightedOrd w p`,
     strict transform / `initialForm` relation at `X k = 0`, and explicit `x, y, s, t`-chart
     pullbacks for both `II* + II* + I_2` at `![22, 33, 6, 6]` and `s¹³ + t¹¹` at
     `![286, 429, 66, 78]`.
6. **Analytic bridge to `Vendor/AffineLogThresholds.lean`:**
   - Weighted torus scaling of `eval` and `density`.
   - Exact Lebesgue nullity of zero sets of nonzero `MvPolynomial (Fin n) ℂ` polynomials.
   - General weighted-blow-up non-integrability bound `weighted_pair_integrableNear_bound` and
     `localThreshold_le_sum_div_weightedOrd`.
   - Direct corollaries forcing `t < 1/132` for `|PIIstarI2|^{-2} |ΔIIstarI2|^{-2t}` and
     `t < 1/1716` for `|P13_11|^{-2} |Δ13_11|^{-2t}` near `0 ∈ ℂ⁴`, plus
     `localThreshold_ΔIIstarI2_le_67_div_132` and `localThreshold_ΔIIstarI2Base_le_1_div_11`.
-/

namespace BirkarProblem6.StringTheory

open MvPolynomial

/-! ## 1. Weighted Vanishing Order, `AddValuation`, and Initial Form on `MvPolynomial` -/

section WeightedOrd

variable {σ R : Type*}

/-- True weighted vanishing order of a multivariate polynomial `p` under weights `w : σ → ℕ`,
taking values in `ℕ∞` (definitionally `WithTop ℕ`, with value `⊤` iff `p = 0`).
Defined by reusing Mathlib's `MvPowerSeries.weightedOrder` via `MvPolynomial.toMvPowerSeries`. -/
noncomputable def weightedOrd [CommSemiring R] (w : σ → ℕ) (p : MvPolynomial σ R) : ℕ∞ :=
  MvPowerSeries.weightedOrder w p.toMvPowerSeries

/-- `MvPolynomial.toMvPowerSeries` reflects zero (via equality of coefficients). -/
private theorem toMvPowerSeries_eq_zero_iff [CommSemiring R] (p : MvPolynomial σ R) :
    p.toMvPowerSeries = 0 ↔ p = 0 := by
  constructor
  · intro h
    ext m
    have := congrArg (MvPowerSeries.coeff m) h
    simpa [MvPolynomial.coeff_coe] using this
  · rintro rfl
    exact MvPolynomial.coe_zero

@[simp]
theorem weightedOrd_zero [CommSemiring R] (w : σ → ℕ) :
    weightedOrd w (0 : MvPolynomial σ R) = ⊤ := by
  rw [weightedOrd, MvPolynomial.coe_zero, MvPowerSeries.weightedOrder_zero]

@[simp]
theorem weightedOrd_eq_top_iff [CommSemiring R] (w : σ → ℕ) (p : MvPolynomial σ R) :
    weightedOrd w p = ⊤ ↔ p = 0 := by
  rw [weightedOrd, MvPowerSeries.weightedOrder_eq_top_iff, toMvPowerSeries_eq_zero_iff]

theorem weightedOrd_le_of_coeff_ne_zero [CommSemiring R] (w : σ → ℕ) {p : MvPolynomial σ R}
    {m : σ →₀ ℕ} (hm : p.coeff m ≠ 0) :
    weightedOrd w p ≤ (Finsupp.weight w m : ℕ∞) :=
  MvPowerSeries.weightedOrder_le w (by simpa [MvPolynomial.coeff_coe] using hm)

theorem weightedOrd_le_of_mem_support [CommSemiring R] (w : σ → ℕ) {p : MvPolynomial σ R}
    {m : σ →₀ ℕ} (hm : m ∈ p.support) :
    weightedOrd w p ≤ (Finsupp.weight w m : ℕ∞) :=
  weightedOrd_le_of_coeff_ne_zero w (mem_support_iff.mp hm)

theorem coeff_eq_zero_of_lt_weightedOrd [CommSemiring R] (w : σ → ℕ) {p : MvPolynomial σ R}
    {m : σ →₀ ℕ} (hm : (Finsupp.weight w m : ℕ∞) < weightedOrd w p) :
    p.coeff m = 0 := by
  have := MvPowerSeries.coeff_eq_zero_of_lt_weightedOrder w hm
  simpa [MvPolynomial.coeff_coe] using this

theorem le_weightedOrd_iff [CommSemiring R] (w : σ → ℕ) {p : MvPolynomial σ R} {d : ℕ∞} :
    d ≤ weightedOrd w p ↔ ∀ m ∈ p.support, d ≤ (Finsupp.weight w m : ℕ∞) := by
  constructor
  · intro hd m hm
    exact le_trans hd (weightedOrd_le_of_mem_support w hm)
  · intro h
    refine MvPowerSeries.le_weightedOrder w fun m hm => ?_
    by_contra hne
    have hmem : m ∈ p.support := mem_support_iff.mpr (by simpa [MvPolynomial.coeff_coe] using hne)
    exact not_le_of_gt hm (h m hmem)

/-- Exact characterization of `weightedOrd w p` as the `Finset.inf` of `Finsupp.weight w m`
over `m ∈ p.support` (with `⊤` on empty support). -/
theorem weightedOrd_eq_finset_inf [CommSemiring R] (w : σ → ℕ) (p : MvPolynomial σ R) :
    weightedOrd w p = p.support.inf fun m => (Finsupp.weight w m : ℕ∞) := by
  apply le_antisymm
  · exact Finset.le_inf fun m hm => weightedOrd_le_of_mem_support w hm
  · exact (le_weightedOrd_iff w).mpr fun m hm => Finset.inf_le hm

theorem weightedOrd_eq_nat_iff [CommSemiring R] (w : σ → ℕ) {p : MvPolynomial σ R} {n : ℕ} :
    weightedOrd w p = (n : ℕ∞) ↔
      (∃ m, p.coeff m ≠ 0 ∧ Finsupp.weight w m = n) ∧
        ∀ m, Finsupp.weight w m < n → p.coeff m = 0 := by
  have h := MvPowerSeries.weightedOrder_eq_nat w (f := p.toMvPowerSeries) (n := n)
  simpa only [weightedOrd, MvPolynomial.coeff_coe] using h

theorem weightedOrd_monomial [CommSemiring R] (w : σ → ℕ) (m : σ →₀ ℕ) (r : R)
    [Decidable (r = 0)] :
    weightedOrd w (monomial m r) = if r = 0 then ⊤ else (Finsupp.weight w m : ℕ∞) := by
  classical
  have hcoe : (monomial m r : MvPolynomial σ R).toMvPowerSeries = MvPowerSeries.monomial m r := by
    ext d
    change (monomial m r).coeff d = MvPowerSeries.coeff d (MvPowerSeries.monomial m r)
    rw [MvPolynomial.coeff_monomial, MvPowerSeries.coeff_monomial]
    by_cases h : m = d
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [weightedOrd, hcoe, MvPowerSeries.weightedOrder_monomial]

theorem weightedOrd_monomial_of_ne_zero [CommSemiring R] (w : σ → ℕ) (m : σ →₀ ℕ) {r : R}
    (hr : r ≠ 0) :
    weightedOrd w (monomial m r) = (Finsupp.weight w m : ℕ∞) := by
  classical
  rw [weightedOrd_monomial, ite_eq_right hr]

theorem weightedOrd_C [CommSemiring R] (w : σ → ℕ) (r : R) [Decidable (r = 0)] :
    weightedOrd w (C r : MvPolynomial σ R) = if r = 0 then ⊤ else 0 := by
  rw [C_apply, weightedOrd_monomial]
  simp

theorem weightedOrd_C_of_ne_zero [CommSemiring R] (w : σ → ℕ) {r : R} (hr : r ≠ 0) :
    weightedOrd w (C r : MvPolynomial σ R) = 0 := by
  classical
  rw [weightedOrd_C, ite_eq_right hr]

@[simp]
theorem weightedOrd_one [CommSemiring R] [Nontrivial R] (w : σ → ℕ) :
    weightedOrd w (1 : MvPolynomial σ R) = 0 := by
  rw [weightedOrd, MvPolynomial.coe_one, MvPowerSeries.weightedOrder_one]

@[simp]
theorem weightedOrd_X [CommSemiring R] [Nontrivial R] (w : σ → ℕ) (i : σ) :
    weightedOrd w (X i : MvPolynomial σ R) = (w i : ℕ∞) := by
  rw [X, weightedOrd_monomial_of_ne_zero w (Finsupp.single i 1) one_ne_zero]
  simp [Finsupp.weight_apply]

theorem weightedOrd_add_ge [CommSemiring R] (w : σ → ℕ) (p q : MvPolynomial σ R) :
    min (weightedOrd w p) (weightedOrd w q) ≤ weightedOrd w (p + q) := by
  rw [weightedOrd, weightedOrd, weightedOrd, MvPolynomial.coe_add]
  exact MvPowerSeries.min_weightedOrder_le_add w

theorem weightedOrd_add_eq_of_ne [CommSemiring R] (w : σ → ℕ) {p q : MvPolynomial σ R}
    (hne : weightedOrd w p ≠ weightedOrd w q) :
    weightedOrd w (p + q) = min (weightedOrd w p) (weightedOrd w q) := by
  rw [weightedOrd, MvPolynomial.coe_add]
  exact MvPowerSeries.weightedOrder_add_of_weightedOrder_ne w hne

@[simp]
theorem weightedOrd_neg [CommRing R] (w : σ → ℕ) (p : MvPolynomial σ R) :
    weightedOrd w (-p) = weightedOrd w p := by
  have hneg : (-p).toMvPowerSeries = -p.toMvPowerSeries := by
    ext m
    change (-p).coeff m = -(p.toMvPowerSeries.coeff m)
    rw [MvPolynomial.coeff_neg, MvPolynomial.coeff_coe]
  rw [weightedOrd, weightedOrd, hneg, MvPowerSeries.weightedOrder_neg]

theorem weightedOrd_sub_ge [CommRing R] (w : σ → ℕ) (p q : MvPolynomial σ R) :
    min (weightedOrd w p) (weightedOrd w q) ≤ weightedOrd w (p - q) := by
  rw [sub_eq_add_neg, ← weightedOrd_neg w q]
  exact weightedOrd_add_ge w p (-q)

theorem weightedOrd_mul_ge [CommSemiring R] (w : σ → ℕ) (p q : MvPolynomial σ R) :
    weightedOrd w p + weightedOrd w q ≤ weightedOrd w (p * q) := by
  rw [weightedOrd, weightedOrd, weightedOrd, MvPolynomial.coe_mul]
  exact MvPowerSeries.le_weightedOrder_mul w

theorem weightedOrd_pow_ge [CommSemiring R] (w : σ → ℕ) (p : MvPolynomial σ R) (n : ℕ) :
    n • weightedOrd w p ≤ weightedOrd w (p ^ n) := by
  rw [weightedOrd, weightedOrd, MvPolynomial.coe_pow]
  exact MvPowerSeries.le_weightedOrder_pow w n

theorem weightedOrd_eq_of_isWeightedHomogeneous [CommSemiring R] (w : σ → ℕ)
    {p : MvPolynomial σ R} {d : ℕ} (hp : p ≠ 0) (hh : IsWeightedHomogeneous w p d) :
    weightedOrd w p = (d : ℕ∞) := by
  rw [weightedOrd_eq_nat_iff]
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hp
  refine ⟨⟨m, hm, hh hm⟩, fun e he => hh.coeff_eq_zero e (ne_of_lt he)⟩

/-- Initial form of `p` with respect to weights `w : σ → ℕ`: the weighted homogeneous component
of minimal weight `(weightedOrd w p).toNat`. Equal to `0` when `p = 0`. -/
noncomputable def initialForm [CommSemiring R] (w : σ → ℕ) (p : MvPolynomial σ R) :
    MvPolynomial σ R :=
  MvPolynomial.weightedHomogeneousComponent w (weightedOrd w p).toNat p

@[simp]
theorem initialForm_zero [CommSemiring R] (w : σ → ℕ) :
    initialForm w (0 : MvPolynomial σ R) = 0 := by
  simp [initialForm]

theorem initialForm_isWeightedHomogeneous [CommSemiring R] (w : σ → ℕ) (p : MvPolynomial σ R) :
    IsWeightedHomogeneous w (initialForm w p) (weightedOrd w p).toNat :=
  MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (weightedOrd w p).toNat p

theorem initialForm_eq_sum_support_filter [CommSemiring R] (w : σ → ℕ) (p : MvPolynomial σ R) :
    initialForm w p =
      ∑ m ∈ p.support with Finsupp.weight w m = (weightedOrd w p).toNat, monomial m (p.coeff m) :=
  MvPolynomial.weightedHomogeneousComponent_apply (weightedOrd w p).toNat p

theorem coeff_initialForm [CommSemiring R] (w : σ → ℕ) (p : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (initialForm w p).coeff m =
      if Finsupp.weight w m = (weightedOrd w p).toNat then p.coeff m else 0 :=
  MvPolynomial.coeff_weightedHomogeneousComponent (weightedOrd w p).toNat p m

theorem initialForm_ne_zero [CommSemiring R] (w : σ → ℕ) {p : MvPolynomial σ R} (hp : p ≠ 0) :
    initialForm w p ≠ 0 := by
  have hfin : ((weightedOrd w p).toNat : ℕ∞) = weightedOrd w p :=
    (MvPowerSeries.ne_zero_iff_weightedOrder_finite w).mp (mt (toMvPowerSeries_eq_zero_iff p).mp hp)
  obtain ⟨m, hm, hwt⟩ := ((weightedOrd_eq_nat_iff w).mp hfin.symm).1
  intro hz
  have hc := congrArg (fun q : MvPolynomial σ R => q.coeff m) hz
  rw [coeff_initialForm, ite_eq_left hwt] at hc
  exact hm (by simpa using hc)

theorem initialForm_eq_self_of_isWeightedHomogeneous [CommSemiring R] (w : σ → ℕ)
    {p : MvPolynomial σ R} {d : ℕ} (hh : IsWeightedHomogeneous w p d) :
    initialForm w p = p := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [initialForm, weightedOrd_eq_of_isWeightedHomogeneous w hp hh, ENat.toNat_natCast]
    exact hh.weightedHomogeneousComponent_same

/-- Compatibility of `MvPolynomial.weightedHomogeneousComponent` with `MvPowerSeries`'s
component map under `toMvPowerSeries`. -/
private theorem toMvPowerSeries_weightedHomogeneousComponent [CommSemiring R] (w : σ → ℕ) (d : ℕ)
    (p : MvPolynomial σ R) :
    (MvPolynomial.weightedHomogeneousComponent w d p).toMvPowerSeries =
      MvPowerSeries.weightedHomogeneousComponent w d p.toMvPowerSeries := by
  ext m
  change (MvPolynomial.weightedHomogeneousComponent w d p).coeff m =
    MvPowerSeries.coeff m (MvPowerSeries.weightedHomogeneousComponent w d p.toMvPowerSeries)
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPowerSeries.coeff_weightedHomogeneousComponent,
      MvPolynomial.coeff_coe]

theorem weightedHomogeneousComponent_mul_of_le_weightedOrd_mvPoly [CommSemiring R] (w : σ → ℕ)
    {p q : MvPolynomial σ R} {a b : ℕ}
    (hp : (a : ℕ∞) ≤ weightedOrd w p) (hq : (b : ℕ∞) ≤ weightedOrd w q) :
    MvPolynomial.weightedHomogeneousComponent w (a + b) (p * q) =
      MvPolynomial.weightedHomogeneousComponent w a p *
        MvPolynomial.weightedHomogeneousComponent w b q := by
  apply MvPolynomial.ext
  intro m
  have h := congrArg (MvPowerSeries.coeff m)
    (MvPowerSeries.weightedHomogeneousComponent_mul_of_le_weightedOrder
      (f := p.toMvPowerSeries) (g := q.toMvPowerSeries) hp hq)
  rw [← MvPolynomial.coe_mul, ← toMvPowerSeries_weightedHomogeneousComponent,
      ← toMvPowerSeries_weightedHomogeneousComponent,
      ← toMvPowerSeries_weightedHomogeneousComponent, ← MvPolynomial.coe_mul] at h
  simpa only [MvPolynomial.coeff_coe] using h

/-- Over any integral domain, `weightedOrd w` is **strictly multiplicative** (additive on
valuations) for ALL weight vectors `w : σ → ℕ`, including weights with zero entries. -/
theorem weightedOrd_mul_eq [CommRing R] [IsDomain R] (w : σ → ℕ) (p q : MvPolynomial σ R) :
    weightedOrd w (p * q) = weightedOrd w p + weightedOrd w q := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  have hfp : ((weightedOrd w p).toNat : ℕ∞) = weightedOrd w p :=
    (MvPowerSeries.ne_zero_iff_weightedOrder_finite w).mp (mt (toMvPowerSeries_eq_zero_iff p).mp hp)
  have hfq : ((weightedOrd w q).toNat : ℕ∞) = weightedOrd w q :=
    (MvPowerSeries.ne_zero_iff_weightedOrder_finite w).mp (mt (toMvPowerSeries_eq_zero_iff q).mp hq)
  set dp := (weightedOrd w p).toNat
  set dq := (weightedOrd w q).toNat
  have hcomp : MvPolynomial.weightedHomogeneousComponent w (dp + dq) (p * q) =
      initialForm w p * initialForm w q :=
    weightedHomogeneousComponent_mul_of_le_weightedOrd_mvPoly w (le_of_eq hfp) (le_of_eq hfq)
  have hne : MvPolynomial.weightedHomogeneousComponent w (dp + dq) (p * q) ≠ 0 := by
    rw [hcomp]
    exact mul_ne_zero (initialForm_ne_zero w hp) (initialForm_ne_zero w hq)
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hne
  rw [MvPolynomial.coeff_weightedHomogeneousComponent] at hm
  split_ifs at hm with hwt
  · refine le_antisymm ?_ (weightedOrd_mul_ge w p q)
    rw [← hfp, ← hfq, ← Nat.cast_add, ← hwt]
    exact weightedOrd_le_of_coeff_ne_zero w hm
  · exact absurd rfl hm

/-- Over any integral domain, `weightedOrd w (p ^ n) = n • weightedOrd w p` for all `n : ℕ`. -/
theorem weightedOrd_pow_eq [CommRing R] [IsDomain R] (w : σ → ℕ) (p : MvPolynomial σ R) (n : ℕ) :
    weightedOrd w (p ^ n) = n • weightedOrd w p := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, weightedOrd_mul_eq, ih, succ_nsmul]

theorem weightedOrd_prod_eq [CommRing R] [IsDomain R] {ι : Type*} (w : σ → ℕ)
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    weightedOrd w (∏ i ∈ s, f i) = ∑ i ∈ s, weightedOrd w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, weightedOrd_mul_eq, ih]

/-- Over any integral domain, the initial form map is multiplicative. -/
theorem initialForm_mul [CommRing R] [IsDomain R] (w : σ → ℕ) (p q : MvPolynomial σ R) :
    initialForm w (p * q) = initialForm w p * initialForm w q := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  have hfp : ((weightedOrd w p).toNat : ℕ∞) = weightedOrd w p :=
    (MvPowerSeries.ne_zero_iff_weightedOrder_finite w).mp (mt (toMvPowerSeries_eq_zero_iff p).mp hp)
  have hfq : ((weightedOrd w q).toNat : ℕ∞) = weightedOrd w q :=
    (MvPowerSeries.ne_zero_iff_weightedOrder_finite w).mp (mt (toMvPowerSeries_eq_zero_iff q).mp hq)
  set dp := (weightedOrd w p).toNat
  set dq := (weightedOrd w q).toNat
  have htoNat : (weightedOrd w (p * q)).toNat = dp + dq := by
    rw [weightedOrd_mul_eq, ← hfp, ← hfq, ← Nat.cast_add, ENat.toNat_natCast]
  rw [initialForm, htoNat]
  exact weightedHomogeneousComponent_mul_of_le_weightedOrd_mvPoly w (le_of_eq hfp) (le_of_eq hfq)

/-- Over any integral domain, `weightedOrd w` is a genuine Mathlib `AddValuation` on
`MvPolynomial σ R` valued in `ℕ∞` (`= WithTop ℕ`). -/
noncomputable def weightedAddValuation [CommRing R] [IsDomain R] (w : σ → ℕ) :
    AddValuation (MvPolynomial σ R) ℕ∞ :=
  AddValuation.of (weightedOrd w) (weightedOrd_zero w) (weightedOrd_one w)
    (weightedOrd_add_ge w) (weightedOrd_mul_eq w)

@[simp]
theorem weightedAddValuation_apply [CommRing R] [IsDomain R] (w : σ → ℕ) (p : MvPolynomial σ R) :
    weightedAddValuation w p = weightedOrd w p := rfl

theorem weightedOrd_add_of_disjoint_support [CommSemiring R] (w : σ → ℕ)
    {p q : MvPolynomial σ R} (hdisj : Disjoint p.support q.support) :
    weightedOrd w (p + q) = min (weightedOrd w p) (weightedOrd w q) := by
  classical
  have hsup : (p + q).support = p.support ∪ q.support := by
    ext m
    constructor
    · exact fun hm => Finset.mem_of_subset (support_add (p := p) (q := q)) hm
    · intro hm
      rw [mem_support_iff]
      have hc : (p + q).coeff m = p.coeff m + q.coeff m := by
        rw [AddMonoidAlgebra.coeff_add]; rfl
      rw [hc]
      rcases Finset.mem_union.mp hm with hp | hq
      · have hq0 : q.coeff m = 0 := notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hp)
        rw [hq0, add_zero]; exact mem_support_iff.mp hp
      · have hp0 : p.coeff m = 0 := notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hq)
        rw [hp0, zero_add]; exact mem_support_iff.mp hq
  rw [weightedOrd_eq_finset_inf, hsup, Finset.inf_union,
      ← weightedOrd_eq_finset_inf, ← weightedOrd_eq_finset_inf]

/-- Exact `weightedOrd` for a finite sum of monomials with distinct exponents and nonzero
coefficients. -/
theorem weightedOrd_sum_monomial_of_injOn [CommSemiring R] {ι : Type*} (w : σ → ℕ)
    (s : Finset ι) (e : ι → σ →₀ ℕ) (r : ι → R)
    (hinj : Set.InjOn e s) (hr : ∀ i ∈ s, r i ≠ 0) :
    weightedOrd w (∑ i ∈ s, monomial (e i) (r i)) =
      s.inf fun i => (Finsupp.weight w (e i) : ℕ∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.inf_insert]
    have hdisj : Disjoint (monomial (e a) (r a)).support
        (∑ i ∈ s, monomial (e i) (r i)).support := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      have hma : m = e a := by
        simpa using Finset.mem_of_subset support_monomial_subset hm1
      subst hma
      have hm2' := Finset.mem_of_subset
        (support_sum (s := s) (f := fun i => monomial (e i) (r i))) hm2
      rw [Finset.mem_biUnion] at hm2'
      obtain ⟨i, hi, hmi⟩ := hm2'
      have heq : e a = e i := by
        simpa using Finset.mem_of_subset support_monomial_subset hmi
      exact ha ((hinj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) heq) ▸ hi)
    rw [weightedOrd_add_of_disjoint_support w hdisj,
        weightedOrd_monomial_of_ne_zero w (e a) (hr a (Finset.mem_insert_self a s)),
        ih (hinj.mono fun _ hx => Finset.mem_insert_of_mem hx)
           (fun i hi => hr i (Finset.mem_insert_of_mem hi))]

private theorem baseLift_monomial [CommRing R] (m : Fin 2 →₀ ℕ) (r : R) :
    baseLift (monomial m r) =
      monomial (m.mapDomain (fun i : Fin 2 => i.succ.succ)) r := by
  have h1 : baseLift (monomial m r) =
      C r * ∏ i ∈ m.support, (X i.succ.succ : MvPolynomial (Fin 4) R) ^ m i := by
    rw [monomial_eq, Finsupp.prod, map_mul, map_prod]
    simp [baseLift, map_pow, algebraMap_eq]
  rw [h1, monomial_eq, Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rfl

/-- `baseLift` preserves `weightedOrd` when fiber weights are `a, b` and base weights are `c, d`. -/
theorem weightedOrd_baseLift [CommRing R] (a b c d : ℕ) (g : MvPolynomial (Fin 2) R) :
    weightedOrd ![a, b, c, d] (baseLift g) = weightedOrd ![c, d] g := by
  have hinj_emb : Function.Injective (fun i : Fin 2 => i.succ.succ) := fun i j h =>
    Fin.succ_injective _ (Fin.succ_injective _ h)
  have hsum : baseLift g =
      ∑ m ∈ g.support, monomial (m.mapDomain (fun i : Fin 2 => i.succ.succ)) (g.coeff m) := by
    conv_lhs => rw [g.as_sum, map_sum]
    exact Finset.sum_congr rfl fun m _ => baseLift_monomial m (g.coeff m)
  rw [hsum, weightedOrd_sum_monomial_of_injOn _ _ _ _
        (fun _ _ _ _ h => Finsupp.mapDomain_injective hinj_emb h)
        (fun m hm => mem_support_iff.mp hm),
      weightedOrd_eq_finset_inf]
  refine Finset.inf_congr rfl fun m _ => ?_
  congr 1
  rw [Finsupp.weight_apply, Finsupp.weight_apply,
      Finsupp.sum_fintype _ _ (fun _ => by simp),
      Finsupp.sum_fintype _ _ (fun _ => by simp),
      Fin.sum_univ_four, Fin.sum_univ_two]
  have h0 : (Finsupp.mapDomain (fun i : Fin 2 => i.succ.succ) m) 0 = 0 :=
    Finsupp.mapDomain_of_notMem_range m 0 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
  have h1 : (Finsupp.mapDomain (fun i : Fin 2 => i.succ.succ) m) 1 = 0 :=
    Finsupp.mapDomain_of_notMem_range m 1 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
  have h2 : (Finsupp.mapDomain (fun i : Fin 2 => i.succ.succ) m) 2 = m 0 := by
    simpa using Finsupp.mapDomain_apply_of_injective hinj_emb m 0
  have h3 : (Finsupp.mapDomain (fun i : Fin 2 => i.succ.succ) m) 3 = m 1 := by
    simpa using Finsupp.mapDomain_apply_of_injective hinj_emb m 1
  rw [h0, h1, h2, h3]
  simp [smul_eq_mul]

/-- Every monomial in `baseLift g` has exponent `0` in `x` (`0`) and `y` (`1`). -/
private theorem baseLift_coeff_eq_zero_of_fiber_ne_zero [CommRing R] (g : MvPolynomial (Fin 2) R)
    {m : Fin 4 →₀ ℕ} (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) :
    (baseLift g).coeff m = 0 := by
  have hmap : baseLift g =
      ∑ e ∈ g.support, monomial (e.mapDomain (fun i : Fin 2 => i.succ.succ)) (g.coeff e) := by
    conv_lhs => rw [g.as_sum, map_sum]
    exact Finset.sum_congr rfl fun e _ => baseLift_monomial e (g.coeff e)
  rw [hmap, coeff_sum]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [coeff_monomial, ite_eq_right]
  intro heq
  rcases hm with h0 | h1
  · apply h0; rw [← heq]
    exact Finsupp.mapDomain_of_notMem_range e 0 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
  · apply h1; rw [← heq]
    exact Finsupp.mapDomain_of_notMem_range e 1 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)

/-- For ANY base polynomial `g ∈ R[s, t]` over a nontrivial commutative ring `R` and ANY weights
`a b c d : ℕ`, the weighted order of the Weierstrass equation `y² - x³ - g(s, t)` is the EXACT
minimum `min (min (2b) (3a)) (weightedOrd ![c, d] g)`. -/
theorem weightedOrd_weierstrass_eq_min [CommRing R] [Nontrivial R] (a b c d : ℕ)
    (g : MvPolynomial (Fin 2) R) :
    weightedOrd ![a, b, c, d] (X 1 ^ 2 - X 0 ^ 3 - baseLift g) =
      min (min ((2 * b : ℕ) : ℕ∞) ((3 * a : ℕ) : ℕ∞)) (weightedOrd ![c, d] g) := by
  have hmem_y : ∀ m, m ∈ (X 1 ^ 2 : MvPolynomial (Fin 4) R).support → m = Finsupp.single 1 2 := by
    intro m hm
    rw [mem_support_iff, MvPolynomial.X_pow_eq_monomial, coeff_monomial] at hm
    by_contra hne
    exact hm (ite_eq_right (Ne.symm hne))
  have hmem_x : ∀ m, m ∈ (X 0 ^ 3 : MvPolynomial (Fin 4) R).support → m = Finsupp.single 0 3 := by
    intro m hm
    rw [mem_support_iff, MvPolynomial.X_pow_eq_monomial, coeff_monomial] at hm
    by_contra hne
    exact hm (ite_eq_right (Ne.symm hne))
  have hdisj1 : Disjoint (X 1 ^ 2 : MvPolynomial (Fin 4) R).support
      (-(X 0 ^ 3 : MvPolynomial (Fin 4) R)).support := by
    rw [support_neg, Finset.disjoint_left]
    intro m hm1 hm2
    have h := (hmem_y m hm1).symm.trans (hmem_x m hm2)
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h
    simp at this
  have hdisj2 : Disjoint (X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 4) R).support
      (-baseLift g).support := by
    rw [support_neg, Finset.disjoint_left]
    intro m hm1 hm2
    rw [mem_support_iff] at hm2
    rcases Finset.mem_union.mp (Finset.mem_of_subset (support_sub _ _ _) hm1) with h1 | h2
    · exact hm2 (baseLift_coeff_eq_zero_of_fiber_ne_zero g (Or.inr (by simp [hmem_y m h1])))
    · exact hm2 (baseLift_coeff_eq_zero_of_fiber_ne_zero g (Or.inl (by simp [hmem_x m h2])))
  rw [show (X 1 ^ 2 - X 0 ^ 3 - baseLift g : MvPolynomial (Fin 4) R) =
        (X 1 ^ 2 - X 0 ^ 3) + (-baseLift g) from sub_eq_add_neg _ _,
      weightedOrd_add_of_disjoint_support _ hdisj2,
      show (X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 4) R) =
        X 1 ^ 2 + (-(X 0 ^ 3)) from sub_eq_add_neg _ _,
      weightedOrd_add_of_disjoint_support _ hdisj1,
      weightedOrd_neg, weightedOrd_neg, weightedOrd_baseLift]
  have hy2 : weightedOrd ![a, b, c, d] (X 1 ^ 2 : MvPolynomial (Fin 4) R) = ((2 * b : ℕ) : ℕ∞) := by
    rw [X_pow_eq_monomial, weightedOrd_monomial_of_ne_zero _ _ one_ne_zero]
    simp [Finsupp.weight_apply, smul_eq_mul]
  have hx3 : weightedOrd ![a, b, c, d] (X 0 ^ 3 : MvPolynomial (Fin 4) R) = ((3 * a : ℕ) : ℕ∞) := by
    rw [X_pow_eq_monomial, weightedOrd_monomial_of_ne_zero _ _ one_ne_zero]
    simp [Finsupp.weight_apply, smul_eq_mul]
  rw [hy2, hx3]

theorem weightedOrd_disc_of_f_zero (a b c d : ℕ) (g : MvPolynomial (Fin 2) ℚ) :
    weightedOrd ![a, b, c, d] (27 * baseLift g ^ 2) = 2 • weightedOrd ![c, d] g := by
  have h27 : (27 : MvPolynomial (Fin 4) ℚ) = C 27 := (map_ofNat C 27).symm
  rw [h27, weightedOrd_mul_eq, weightedOrd_C_of_ne_zero _ (by norm_num),
      zero_add, weightedOrd_pow_eq, weightedOrd_baseLift]

/-- Helper: partial derivative of `X k ^ m` in any `MvPolynomial σ R`. -/
private theorem pderiv_X_pow_aux [CommRing R] [DecidableEq σ] (j k : σ) (m : ℕ) :
    pderiv j (X k ^ m : MvPolynomial σ R) =
      if j = k then C (m : R) * X k ^ (m - 1) else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pderiv_mul, ih, pderiv_X]
    by_cases h : j = k
    · subst h
      simp only [ite_true, Pi.single_eq_same, mul_one, Nat.add_sub_cancel]
      cases m with
      | zero => simp
      | succ m' =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
        ring
    · simp [h]

end WeightedOrd

/-! ## 2. Exact Polynomial Bridge for the `II* + II* + I_2` Model (`g = s⁵ t⁵ (s + t)`) -/

section IIstarI2

/-- Base polynomial `s⁵ t⁵ (s + t) ∈ ℚ[s, t]`. -/
noncomputable def gIIstarI2Base : MvPolynomial (Fin 2) ℚ :=
  X 0 ^ 5 * X 1 ^ 5 * (X 0 + X 1)

/-- Lifted polynomial `s⁵ t⁵ (s + t) ∈ ℚ[x, y, s, t]` (`0=x, 1=y, 2=s, 3=t`). -/
noncomputable def gIIstarI2 : MvPolynomial (Fin 4) ℚ :=
  X 2 ^ 5 * X 3 ^ 5 * (X 2 + X 3)

/-- Weierstrass equation `y² - x³ - s⁵ t⁵ (s + t) ∈ ℚ[x, y, s, t]`. -/
noncomputable def PIIstarI2 : MvPolynomial (Fin 4) ℚ :=
  X 1 ^ 2 - X 0 ^ 3 - gIIstarI2

/-- Discriminant `Δ = 27 (s⁵ t⁵ (s + t))² ∈ ℚ[x, y, s, t]`. -/
noncomputable def ΔIIstarI2 : MvPolynomial (Fin 4) ℚ :=
  27 * gIIstarI2 ^ 2

theorem baseLift_gIIstarI2Base : baseLift gIIstarI2Base = gIIstarI2 := by
  simp [gIIstarI2Base, gIIstarI2, baseLift]

theorem PIIstarI2_eq_weierstrassTotalEq :
    PIIstarI2 = weierstrassTotalEq (0 : MvPolynomial (Fin 2) ℚ) gIIstarI2Base := by
  simp [PIIstarI2, weierstrassTotalEq, baseLift_gIIstarI2Base]

theorem ΔIIstarI2_eq_weierstrassDiscriminant :
    ΔIIstarI2 = baseLift (weierstrassDiscriminant (0 : MvPolynomial (Fin 2) ℚ) gIIstarI2Base) := by
  simp [ΔIIstarI2, weierstrassDiscriminant, baseLift_gIIstarI2Base, map_ofNat]

private theorem disjoint_support_X_pow {σ : Type*} {i j : σ} (hij : i ≠ j) {m n : ℕ}
    (hm : m ≠ 0) :
    Disjoint (X i ^ m : MvPolynomial σ ℚ).support (X j ^ n : MvPolynomial σ ℚ).support := by
  classical
  rw [Finset.disjoint_left]
  intro d hd1 hd2
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial] at hd1 hd2
  have h1 : d = Finsupp.single i m := by
    by_contra h; exact hd1 (ite_eq_right (Ne.symm h))
  have h2 : d = Finsupp.single j n := by
    by_contra h; exact hd2 (ite_eq_right (Ne.symm h))
  have := congrArg (fun f : σ →₀ ℕ => f i) (h1.symm.trans h2)
  simp [Finsupp.single_eq_of_ne hij] at this
  exact hm this

theorem weightedOrd_X2_add_X3 (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] (X 2 + X 3 : MvPolynomial (Fin 4) ℚ) = ((min c d : ℕ) : ℕ∞) := by
  have hdisj : Disjoint (X 2 : MvPolynomial (Fin 4) ℚ).support
      (X 3 : MvPolynomial (Fin 4) ℚ).support := by
    simpa using disjoint_support_X_pow (by decide : (2 : Fin 4) ≠ 3) (m := 1) (n := 1) one_ne_zero
  rw [weightedOrd_add_of_disjoint_support _ hdisj, weightedOrd_X, weightedOrd_X]
  simp only [Matrix.cons_val]
  norm_cast

/-- Exact `(c, d)`-weighted order of `gIIstarI2Base = s⁵ t⁵ (s + t)`. -/
theorem weightedOrd_gIIstarI2Base (c d : ℕ) :
    weightedOrd ![c, d] gIIstarI2Base = (wOrder c d : ℕ∞) := by
  have hdisj : Disjoint (X 0 : MvPolynomial (Fin 2) ℚ).support
      (X 1 : MvPolynomial (Fin 2) ℚ).support := by
    simpa using disjoint_support_X_pow (by decide : (0 : Fin 2) ≠ 1) (m := 1) (n := 1) one_ne_zero
  rw [gIIstarI2Base, weightedOrd_mul_eq, weightedOrd_mul_eq, weightedOrd_pow_eq, weightedOrd_pow_eq,
      weightedOrd_add_of_disjoint_support _ hdisj, weightedOrd_X, weightedOrd_X,
      cy3_IIstar_IIstar_I2_eq_three_line c d]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, nsmul_eq_mul, one_mul]
  norm_cast

/-- Exact `![a, b, c, d]`-weighted order of `gIIstarI2`. -/
theorem weightedOrd_gIIstarI2 (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] gIIstarI2 = (wOrder c d : ℕ∞) := by
  rw [← baseLift_gIIstarI2Base, weightedOrd_baseLift, weightedOrd_gIIstarI2Base]

/-- Exact `![a, b, c, d]`-weighted order of `ΔIIstarI2 = 27 gIIstarI2²`. -/
theorem weightedOrd_ΔIIstarI2 (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] ΔIIstarI2 = ((2 * wOrder c d : ℕ) : ℕ∞) := by
  rw [ΔIIstarI2, ← baseLift_gIIstarI2Base, weightedOrd_disc_of_f_zero, weightedOrd_gIIstarI2Base]
  simp only [nsmul_eq_mul]
  norm_cast

/-- Exact `![a, b, c, d]`-weighted order of `PIIstarI2 = y² - x³ - gIIstarI2`. -/
theorem weightedOrd_PIIstarI2 (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] PIIstarI2 =
      ((min (min (2 * b) (3 * a)) (wOrder c d) : ℕ) : ℕ∞) := by
  rw [PIIstarI2, ← baseLift_gIIstarI2Base, weightedOrd_weierstrass_eq_min,
      weightedOrd_gIIstarI2Base]
  norm_cast

theorem wDisc_eq_sum_sub_weightedOrd_PIIstarI2 (a b c d : ℕ) :
    (∑ i : Fin 4, (![a, b, c, d] : Fin 4 → ℕ) i) -
      (weightedOrd ![a, b, c, d] PIIstarI2).toNat = wDisc a b c d := by
  rw [weightedOrd_PIIstarI2, ENat.toNat_natCast, Fin.sum_univ_four]
  simp [wDisc]

/-- **Polynomial-level `1/132` lower bound for `II* + II* + I_2`.** -/
theorem cy3_IIstar_IIstar_I2_weightedOrd_ratio_ge (a b c d : ℕ)
    (hpos : 0 < (weightedOrd ![a, b, c, d] gIIstarI2).toNat)
    (hcanon : 1 ≤ (∑ i : Fin 4, (![a, b, c, d] : Fin 4 → ℕ) i) -
      (weightedOrd ![a, b, c, d] PIIstarI2).toNat) :
    (1 / 132 : ℚ) ≤
      (((∑ i : Fin 4, (![a, b, c, d] : Fin 4 → ℕ) i) -
        (weightedOrd ![a, b, c, d] PIIstarI2).toNat : ℕ) : ℚ) /
      ((weightedOrd ![a, b, c, d] ΔIIstarI2).toNat : ℚ) := by
  rw [weightedOrd_gIIstarI2, ENat.toNat_natCast] at hpos
  rw [wDisc_eq_sum_sub_weightedOrd_PIIstarI2] at hcanon ⊢
  rw [weightedOrd_ΔIIstarI2, ENat.toNat_natCast]
  push_cast
  exact cy3_IIstar_IIstar_I2_ratio_ge a b c d hpos hcanon

/-- Sharpness of `cy3_IIstar_IIstar_I2_weightedOrd_ratio_ge` at `w = ![22, 33, 6, 6]`. -/
theorem cy3_IIstar_IIstar_I2_weightedOrd_sharp :
    let w : Fin 4 → ℕ := ![22, 33, 6, 6]
    weightedOrd w gIIstarI2 = (66 : ℕ) ∧
    weightedOrd w PIIstarI2 = (66 : ℕ) ∧
    weightedOrd w ΔIIstarI2 = (132 : ℕ) ∧
    (∑ i : Fin 4, w i) - (weightedOrd w PIIstarI2).toNat = 1 ∧
    (((∑ i : Fin 4, w i) - (weightedOrd w PIIstarI2).toNat : ℕ) : ℚ) /
      ((weightedOrd w ΔIIstarI2).toNat : ℚ) = 1 / 132 ∧
    initialForm w PIIstarI2 = PIIstarI2 ∧
    initialForm w ΔIIstarI2 = ΔIIstarI2 := by
  intro w
  obtain ⟨hP, hΔ, _, _, _⟩ := cy3_IIstar_IIstar_I2_beats_K3_bound
  have hP' : IsWeightedHomogeneous w PIIstarI2 66 := by
    rw [PIIstarI2_eq_weierstrassTotalEq]; exact hP
  have hΔ' : IsWeightedHomogeneous w ΔIIstarI2 132 := by
    rw [ΔIIstarI2_eq_weierstrassDiscriminant]; exact hΔ
  refine ⟨?_, ?_, ?_, ?_, ?_,
    initialForm_eq_self_of_isWeightedHomogeneous w hP',
    initialForm_eq_self_of_isWeightedHomogeneous w hΔ'⟩
  · rw [weightedOrd_gIIstarI2]; norm_num [wOrder]
  · rw [weightedOrd_PIIstarI2]; norm_num [wOrder]
  · rw [weightedOrd_ΔIIstarI2]; norm_num [wOrder]
  · rw [weightedOrd_PIIstarI2]; norm_num [w, wOrder, Fin.sum_univ_four]
  · rw [weightedOrd_PIIstarI2, weightedOrd_ΔIIstarI2]; norm_num [w, wOrder, Fin.sum_univ_four]

end IIstarI2

/-! ## 3. Exact Polynomial Bridge and Isolated Singularity Check for `g_{13,11} = s¹³ + t¹¹` -/

section S13T11

/-- Base polynomial `s¹³ + t¹¹ ∈ ℚ[s, t]`. -/
noncomputable def g13_11Base : MvPolynomial (Fin 2) ℚ :=
  X 0 ^ 13 + X 1 ^ 11

/-- Lifted polynomial `s¹³ + t¹¹ ∈ ℚ[x, y, s, t]`. -/
noncomputable def g13_11 : MvPolynomial (Fin 4) ℚ :=
  X 2 ^ 13 + X 3 ^ 11

/-- Weierstrass equation `y² - x³ - (s¹³ + t¹¹) ∈ ℚ[x, y, s, t]`. -/
noncomputable def P13_11 : MvPolynomial (Fin 4) ℚ :=
  X 1 ^ 2 - X 0 ^ 3 - g13_11

/-- Discriminant `Δ = 27 (s¹³ + t¹¹)² ∈ ℚ[x, y, s, t]`. -/
noncomputable def Δ13_11 : MvPolynomial (Fin 4) ℚ :=
  27 * g13_11 ^ 2

theorem baseLift_g13_11Base : baseLift g13_11Base = g13_11 := by
  simp [g13_11Base, g13_11, baseLift]

theorem P13_11_eq_weierstrassTotalEq :
    P13_11 = weierstrassTotalEq (0 : MvPolynomial (Fin 2) ℚ) g13_11Base := by
  simp [P13_11, weierstrassTotalEq, baseLift_g13_11Base]

theorem Δ13_11_eq_weierstrassDiscriminant :
    Δ13_11 = baseLift (weierstrassDiscriminant (0 : MvPolynomial (Fin 2) ℚ) g13_11Base) := by
  simp [Δ13_11, weierstrassDiscriminant, baseLift_g13_11Base, map_ofNat]

/-- Exact `(c, d)`-weighted order of `g13_11Base = s¹³ + t¹¹`. -/
theorem weightedOrd_g13_11Base (c d : ℕ) :
    weightedOrd ![c, d] g13_11Base = ((min (13 * c) (11 * d) : ℕ) : ℕ∞) := by
  have hdisj := disjoint_support_X_pow (by decide : (0 : Fin 2) ≠ 1) (m := 13) (n := 11) (by decide)
  rw [g13_11Base, weightedOrd_add_of_disjoint_support _ hdisj,
      X_pow_eq_monomial, X_pow_eq_monomial,
      weightedOrd_monomial_of_ne_zero _ _ one_ne_zero,
      weightedOrd_monomial_of_ne_zero _ _ one_ne_zero]
  have h0 : Finsupp.weight ![c, d] (Finsupp.single (0 : Fin 2) 13) = 13 * c := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
    simp [smul_eq_mul]
  have h1 : Finsupp.weight ![c, d] (Finsupp.single (1 : Fin 2) 11) = 11 * d := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
    simp [smul_eq_mul]
  rw [h0, h1]
  norm_cast

/-- Exact `![a, b, c, d]`-weighted order of `g13_11`. -/
theorem weightedOrd_g13_11 (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] g13_11 = ((min (13 * c) (11 * d) : ℕ) : ℕ∞) := by
  rw [← baseLift_g13_11Base, weightedOrd_baseLift, weightedOrd_g13_11Base]

/-- Exact `![a, b, c, d]`-weighted order of `Δ13_11 = 27 g13_11²`. -/
theorem weightedOrd_Δ13_11 (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] Δ13_11 = ((2 * min (13 * c) (11 * d) : ℕ) : ℕ∞) := by
  rw [Δ13_11, ← baseLift_g13_11Base, weightedOrd_disc_of_f_zero, weightedOrd_g13_11Base]
  simp only [nsmul_eq_mul]
  norm_cast

/-- Exact `![a, b, c, d]`-weighted order of `P13_11 = y² - x³ - g13_11`. -/
theorem weightedOrd_P13_11 (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] P13_11 =
      ((min (min (2 * b) (3 * a)) (min (13 * c) (11 * d)) : ℕ) : ℕ∞) := by
  rw [P13_11, ← baseLift_g13_11Base, weightedOrd_weierstrass_eq_min, weightedOrd_g13_11Base]
  norm_cast

/-- **Polynomial-level `1/1716` lower bound for `s¹³ + t¹¹`**, deduced from
`weight_bound_13_11_via_pair`. -/
theorem cy3_s13_t11_weightedOrd_ratio_ge (a b c d : ℕ)
    (hpos : 0 < (weightedOrd ![a, b, c, d] g13_11).toNat)
    (hcanon : 1 ≤ (∑ i : Fin 4, (![a, b, c, d] : Fin 4 → ℕ) i) -
      (weightedOrd ![a, b, c, d] P13_11).toNat) :
    (1 / 1716 : ℚ) ≤
      (((∑ i : Fin 4, (![a, b, c, d] : Fin 4 → ℕ) i) -
        (weightedOrd ![a, b, c, d] P13_11).toNat : ℕ) : ℚ) /
      ((weightedOrd ![a, b, c, d] Δ13_11).toNat : ℚ) := by
  set n : ℕ := min (13 * c) (11 * d)
  rw [weightedOrd_g13_11, ENat.toNat_natCast] at hpos
  rw [weightedOrd_P13_11, ENat.toNat_natCast, Fin.sum_univ_four] at hcanon ⊢
  rw [weightedOrd_Δ13_11, ENat.toNat_natCast]
  have hsum : (![a, b, c, d] 0 + ![a, b, c, d] 1 + ![a, b, c, d] 2 + ![a, b, c, d] 3) =
      a + b + c + d := by simp
  rw [hsum] at hcanon ⊢
  have hbound : n ≤ 858 * (a + b + c + d - min (min (2 * b) (3 * a)) n) :=
    weight_bound_13_11_via_pair a b c d n (min_le_left _ _) (min_le_right _ _) hcanon
  have hnq : (n : ℚ) ≤ 858 * ((a + b + c + d - min (min (2 * b) (3 * a)) n : ℕ) : ℚ) := by
    exact_mod_cast hbound
  have hposq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hpos
  rw [Nat.cast_mul, Nat.cast_ofNat, le_div_iff₀ (by positivity)]
  linarith

/-- Sharpness of `cy3_s13_t11_weightedOrd_ratio_ge` at `w = ![286, 429, 66, 78]`. -/
theorem cy3_s13_t11_weightedOrd_sharp :
    let w : Fin 4 → ℕ := ![286, 429, 66, 78]
    weightedOrd w g13_11 = (858 : ℕ) ∧
    weightedOrd w P13_11 = (858 : ℕ) ∧
    weightedOrd w Δ13_11 = (1716 : ℕ) ∧
    (∑ i : Fin 4, w i) - (weightedOrd w P13_11).toNat = 1 ∧
    (((∑ i : Fin 4, w i) - (weightedOrd w P13_11).toNat : ℕ) : ℚ) /
      ((weightedOrd w Δ13_11).toNat : ℚ) = 1 / 1716 ∧
    initialForm w P13_11 = P13_11 ∧
    initialForm w Δ13_11 = Δ13_11 := by
  intro w
  obtain ⟨hP, hΔ, _, _, _⟩ := cy3_s13_t11_beats_132
  have hP' : IsWeightedHomogeneous w P13_11 858 := by
    rw [P13_11_eq_weierstrassTotalEq]; exact hP
  have hΔ' : IsWeightedHomogeneous w Δ13_11 1716 := by
    rw [Δ13_11_eq_weierstrassDiscriminant]; exact hΔ
  refine ⟨?_, ?_, ?_, ?_, ?_,
    initialForm_eq_self_of_isWeightedHomogeneous w hP',
    initialForm_eq_self_of_isWeightedHomogeneous w hΔ'⟩
  · rw [weightedOrd_g13_11]; norm_num
  · rw [weightedOrd_P13_11]; norm_num
  · rw [weightedOrd_Δ13_11]; norm_num
  · rw [weightedOrd_P13_11]; norm_num [w, Fin.sum_univ_four]
  · rw [weightedOrd_P13_11, weightedOrd_Δ13_11]; norm_num [w, Fin.sum_univ_four]

/-- Exact partial derivatives of `g13_11Base = s¹³ + t¹¹`. -/
theorem g13_11Base_pderiv :
    pderiv 0 g13_11Base = 13 * X 0 ^ 12 ∧ pderiv 1 g13_11Base = 11 * X 1 ^ 10 := by
  constructor
  · rw [g13_11Base, map_add, pderiv_X_pow_aux, pderiv_X_pow_aux]; simp [map_ofNat]
  · rw [g13_11Base, map_add, pderiv_X_pow_aux, pderiv_X_pow_aux]; simp [map_ofNat]

/-- Helper: `X i : MvPolynomial (Fin 2) ℚ` is prime (via evaluation quotient `ℚ[s,t] → ℚ[t]`). -/
private theorem prime_X_fin2 (i : Fin 2) : Prime (X i : MvPolynomial (Fin 2) ℚ) := by
  let e : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval fun j => if j = i then 0 else Polynomial.X
  have hker : ∀ p : MvPolynomial (Fin 2) ℚ, e p = 0 ↔ X i ∣ p := by
    intro p
    constructor
    · intro he
      have hcoeff0 : ∀ m : Fin 2 →₀ ℕ, m i = 0 → p.coeff m = 0 := by
        intro m hmi
        let k : ℕ := m (1 - i)
        have hsum_coeff : (e p).coeff k = p.coeff m := by
          conv_lhs => rw [p.as_sum, map_sum]
          rw [Polynomial.finsetSum_coeff]
          have hterm : ∀ d ∈ p.support,
              (e (monomial d (p.coeff d))).coeff k = if d = m then p.coeff d else 0 := by
            intro d _
            have hprod : e (monomial d (p.coeff d)) =
                Polynomial.C (p.coeff d) *
                  ∏ j : Fin 2, (if j = i then (0 : Polynomial ℚ) else Polynomial.X) ^ d j := by
              rw [monomial_eq, Finsupp.prod, map_mul, map_prod]
              simp only [e, aeval_C, map_pow, aeval_X, Polynomial.algebraMap_eq]
              congr 1
              refine Finset.prod_subset (Finset.subset_univ d.support) ?_
              intro j _ hj; simp [Finsupp.notMem_support_iff.mp hj]
            rw [hprod]
            fin_cases i
            · simp only [Fin.zero_eta, Fin.prod_univ_two, ite_true,
                ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Polynomial.coeff_C_mul]
              by_cases h0 : d 0 = 0
              · rw [h0, pow_zero, one_mul, Polynomial.coeff_X_pow]
                have hiff : (k = d 1) ↔ (d = m) := by
                  constructor
                  · intro hk
                    ext j; fin_cases j
                    · exact h0.trans hmi.symm
                    · exact hk.symm
                  · rintro rfl; rfl
                by_cases hk : k = d 1
                · rw [ite_eq_left hk, ite_eq_left (hiff.mp hk), mul_one]
                · rw [ite_eq_right hk, ite_eq_right (mt hiff.mpr hk), mul_zero]
              · have hne : d ≠ m := fun h => h0 (h ▸ hmi)
                rw [zero_pow h0, zero_mul, Polynomial.coeff_zero, mul_zero, ite_eq_right hne]
            · simp only [Fin.mk_one, Fin.prod_univ_two, ite_true,
                ite_eq_right (by decide : (0 : Fin 2) ≠ 1), Polynomial.coeff_C_mul]
              by_cases h1 : d 1 = 0
              · rw [h1, pow_zero, mul_one, Polynomial.coeff_X_pow]
                have hiff : (k = d 0) ↔ (d = m) := by
                  constructor
                  · intro hk
                    ext j; fin_cases j
                    · exact hk.symm
                    · exact h1.trans hmi.symm
                  · rintro rfl; rfl
                by_cases hk : k = d 0
                · rw [ite_eq_left hk, ite_eq_left (hiff.mp hk), mul_one]
                · rw [ite_eq_right hk, ite_eq_right (mt hiff.mpr hk), mul_zero]
              · have hne : d ≠ m := fun h => h1 (h ▸ hmi)
                rw [zero_pow h1, mul_zero, Polynomial.coeff_zero, mul_zero, ite_eq_right hne]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          split_ifs with hmem
          · rfl
          · exact (notMem_support_iff.mp hmem).symm
        rw [← hsum_coeff, he, Polynomial.coeff_zero]
      rw [p.as_sum]
      refine Finset.dvd_sum fun m hm => ?_
      have hmi : m i ≠ 0 := fun hz => mem_support_iff.mp hm (hcoeff0 m hz)
      refine ⟨monomial (m - Finsupp.single i 1) (p.coeff m), ?_⟩
      rw [X, monomial_mul_monomial, one_mul]
      have hexp : Finsupp.single i 1 + (m - Finsupp.single i 1) = m := by
        ext j
        by_cases hji : j = i
        · subst hji; simp; omega
        · simp [Finsupp.single_eq_of_ne hji]
      rw [hexp]
    · rintro ⟨q, rfl⟩
      simp [e, map_mul]
  refine ⟨MvPolynomial.X_ne_zero i, ?_, ?_⟩
  · intro hu
    have : IsUnit (0 : ℚ) := by simpa using hu.map (eval 0)
    exact not_isUnit_zero this
  · intro a b hab
    have h0 : e a * e b = 0 := by rw [← map_mul, (hker _).mpr hab]
    rcases mul_eq_zero.mp h0 with ha | hb
    · exact Or.inl ((hker a).mp ha)
    · exact Or.inr ((hker b).mp hb)

/-- `g13_11Base = s¹³ + t¹¹` is squarefree in `ℚ[s, t]`: no non-unit polynomial `p` satisfies
`p^2 ∣ g13_11Base`. In particular, there are NO `(4, 6)`-divisors (`p^6 ∣ g13_11Base`) anywhere
in `𝔸²_ℚ`! -/
theorem g13_11Base_squarefree : Squarefree g13_11Base := by
  intro p hp
  obtain ⟨q, hq⟩ := hp
  have hdvd0 : p ∣ (13 * X 0 ^ 12 : MvPolynomial (Fin 2) ℚ) := by
    have hpd := congrArg (pderiv 0) hq
    rw [g13_11Base_pderiv.1, show p * p * q = p * (p * q) by ring, pderiv_mul] at hpd
    rw [hpd]
    exact ⟨pderiv 0 p * q + pderiv 0 (p * q), by ring⟩
  have hdvd1 : p ∣ (11 * X 1 ^ 10 : MvPolynomial (Fin 2) ℚ) := by
    have hpd := congrArg (pderiv 1) hq
    rw [g13_11Base_pderiv.2, show p * p * q = p * (p * q) by ring, pderiv_mul] at hpd
    rw [hpd]
    exact ⟨pderiv 1 p * q + pderiv 1 (p * q), by ring⟩
  have hdvdX0 : p ∣ (X 0 ^ 12 : MvPolynomial (Fin 2) ℚ) := by
    obtain ⟨r, hr⟩ := hdvd0
    refine ⟨C (1 / 13 : ℚ) * r, ?_⟩
    have h1 : C (1 / 13 : ℚ) * ((13 : MvPolynomial (Fin 2) ℚ) * X 0 ^ 12) = X 0 ^ 12 := by
      rw [show (13 : MvPolynomial (Fin 2) ℚ) = C 13 from (map_ofNat C 13).symm,
          ← mul_assoc, ← map_mul]; norm_num
    calc (X 0 ^ 12 : MvPolynomial (Fin 2) ℚ)
        = C (1 / 13 : ℚ) * (13 * X 0 ^ 12) := h1.symm
      _ = C (1 / 13 : ℚ) * (p * r) := by rw [hr]
      _ = p * (C (1 / 13 : ℚ) * r) := by ring
  have hdvdX1 : p ∣ (X 1 ^ 10 : MvPolynomial (Fin 2) ℚ) := by
    obtain ⟨r, hr⟩ := hdvd1
    refine ⟨C (1 / 11 : ℚ) * r, ?_⟩
    have h1 : C (1 / 11 : ℚ) * ((11 : MvPolynomial (Fin 2) ℚ) * X 1 ^ 10) = X 1 ^ 10 := by
      rw [show (11 : MvPolynomial (Fin 2) ℚ) = C 11 from (map_ofNat C 11).symm,
          ← mul_assoc, ← map_mul]; norm_num
    calc (X 1 ^ 10 : MvPolynomial (Fin 2) ℚ)
        = C (1 / 11 : ℚ) * (11 * X 1 ^ 10) := h1.symm
      _ = C (1 / 11 : ℚ) * (p * r) := by rw [hr]
      _ = p * (C (1 / 11 : ℚ) * r) := by ring
  by_contra hnu
  have hp_ne : p ≠ 0 := by
    intro hz; rw [hz, zero_dvd_iff] at hdvdX0
    exact pow_ne_zero 12 (MvPolynomial.X_ne_zero 0) hdvdX0
  obtain ⟨r, hr_irr, hr_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hp_ne
  have hr_prime : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.mp hr_irr
  have h0 : r ∣ X 0 := hr_prime.dvd_of_dvd_pow (hr_dvd.trans hdvdX0)
  have h1 : r ∣ X 1 := hr_prime.dvd_of_dvd_pow (hr_dvd.trans hdvdX1)
  obtain ⟨u, hu⟩ := h0
  have hu_u : IsUnit u :=
    ((prime_X_fin2 0).irreducible.isUnit_or_isUnit hu).resolve_left hr_irr.not_isUnit
  have hX0_dvd_r : (X 0 : MvPolynomial (Fin 2) ℚ) ∣ r :=
    ⟨↑hu_u.unit⁻¹, by rw [hu, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
  obtain ⟨c, hc⟩ := hX0_dvd_r.trans h1
  have := congrArg (eval ![0, 1]) hc
  simp at this

theorem g13_11Base_not_dvd_sixth {p : MvPolynomial (Fin 2) ℚ} (hnu : ¬ IsUnit p) :
    ¬ p ^ 6 ∣ g13_11Base := by
  intro h
  have h2 : p * p ∣ g13_11Base := dvd_trans ⟨p ^ 4, by ring⟩ h
  exact hnu (g13_11Base_squarefree p h2)

theorem not_X_pow_six_dvd_g13_11 (i : Fin 4) : ¬ (X i ^ 6 : MvPolynomial (Fin 4) ℚ) ∣ g13_11 := by
  rintro ⟨q, hq⟩
  fin_cases i
  · have := congrArg (eval ![0, 0, 1, 0]) hq; simp [g13_11] at this
  · have := congrArg (eval ![0, 0, 1, 0]) hq; simp [g13_11] at this
  · have := congrArg (eval ![0, 0, 0, 1]) hq; simp [g13_11] at this
  · have := congrArg (eval ![0, 0, 1, 0]) hq; simp [g13_11] at this

/-- **Isolated singularity of `P13_11 = y² - x³ - (s¹³ + t¹¹)` over `ℚ`:**
via `weierstrass_additive_singular_iff_dg_zero`, the unique Jacobian-singular point of
`P13_11 = 0` in `𝔸⁴_ℚ` is the origin `(0, 0, 0, 0)`. -/
theorem P13_11_singular_iff_origin (x₀ y₀ s₀ t₀ : ℚ)
    (hP : eval (Fin.cons x₀ (Fin.cons y₀ ![s₀, t₀])) P13_11 = 0) :
    (∀ j : Fin 4, eval (Fin.cons x₀ (Fin.cons y₀ ![s₀, t₀])) (pderiv j P13_11) = 0) ↔
      x₀ = 0 ∧ y₀ = 0 ∧ s₀ = 0 ∧ t₀ = 0 := by
  rw [P13_11_eq_weierstrassTotalEq] at hP ⊢
  have hiff := weierstrass_additive_singular_iff_dg_zero (by norm_num) (by norm_num)
    (0 : MvPolynomial (Fin 2) ℚ) g13_11Base x₀ y₀ ![s₀, t₀] hP (by simp)
  dsimp only at hiff
  rw [hiff]
  constructor
  · rintro ⟨hx, hy, _, hdg⟩
    have h0 := hdg 0
    have h1 := hdg 1
    rw [g13_11Base_pderiv.1] at h0
    rw [g13_11Base_pderiv.2] at h1
    simp at h0 h1
    exact ⟨hx, hy, h0, h1⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨rfl, rfl, by simp [g13_11Base], fun i => ?_⟩
    fin_cases i
    · simp [g13_11Base_pderiv.1]
    · simp [g13_11Base_pderiv.2]

end S13T11

/-! ## 4. General Three-Line Family `g = s^{e₁} t^{e₂} (s + t)^{e₃}` -/

section ThreeLineFamily

/-- Base polynomial `s^{e₁} t^{e₂} (s + t)^{e₃} ∈ ℚ[s, t]`. -/
noncomputable def gThreeLineBase (e1 e2 e3 : ℕ) : MvPolynomial (Fin 2) ℚ :=
  X 0 ^ e1 * X 1 ^ e2 * (X 0 + X 1) ^ e3

/-- Lifted polynomial `s^{e₁} t^{e₂} (s + t)^{e₃} ∈ ℚ[x, y, s, t]`. -/
noncomputable def gThreeLine (e1 e2 e3 : ℕ) : MvPolynomial (Fin 4) ℚ :=
  X 2 ^ e1 * X 3 ^ e2 * (X 2 + X 3) ^ e3

/-- Weierstrass equation `y² - x³ - s^{e₁} t^{e₂} (s + t)^{e₃} ∈ ℚ[x, y, s, t]`. -/
noncomputable def PThreeLine (e1 e2 e3 : ℕ) : MvPolynomial (Fin 4) ℚ :=
  X 1 ^ 2 - X 0 ^ 3 - gThreeLine e1 e2 e3

/-- Discriminant `Δ = 27 (s^{e₁} t^{e₂} (s + t)^{e₃})² ∈ ℚ[x, y, s, t]`. -/
noncomputable def ΔThreeLine (e1 e2 e3 : ℕ) : MvPolynomial (Fin 4) ℚ :=
  27 * gThreeLine e1 e2 e3 ^ 2

theorem baseLift_gThreeLineBase (e1 e2 e3 : ℕ) :
    baseLift (gThreeLineBase e1 e2 e3) = gThreeLine e1 e2 e3 := by
  simp [gThreeLineBase, gThreeLine, baseLift]

theorem gIIstarI2_eq_gThreeLine : gIIstarI2 = gThreeLine 5 5 1 := by
  simp [gIIstarI2, gThreeLine]

/-- Exact `(c, d)`-weighted order of `s^{e₁} t^{e₂} (s + t)^{e₃}` for all `c d e₁ e₂ e₃ : ℕ`. -/
theorem weightedOrd_gThreeLineBase (c d e1 e2 e3 : ℕ) :
    weightedOrd ![c, d] (gThreeLineBase e1 e2 e3) =
      ((e1 * c + e2 * d + e3 * min c d : ℕ) : ℕ∞) := by
  have hdisj : Disjoint (X 0 : MvPolynomial (Fin 2) ℚ).support
      (X 1 : MvPolynomial (Fin 2) ℚ).support := by
    simpa using disjoint_support_X_pow (by decide : (0 : Fin 2) ≠ 1) (m := 1) (n := 1) one_ne_zero
  rw [gThreeLineBase, weightedOrd_mul_eq, weightedOrd_mul_eq,
      weightedOrd_pow_eq, weightedOrd_pow_eq, weightedOrd_pow_eq,
      weightedOrd_add_of_disjoint_support _ hdisj, weightedOrd_X, weightedOrd_X]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, nsmul_eq_mul]
  norm_cast

theorem weightedOrd_gThreeLine (a b c d e1 e2 e3 : ℕ) :
    weightedOrd ![a, b, c, d] (gThreeLine e1 e2 e3) =
      ((e1 * c + e2 * d + e3 * min c d : ℕ) : ℕ∞) := by
  rw [← baseLift_gThreeLineBase, weightedOrd_baseLift, weightedOrd_gThreeLineBase]

theorem weightedOrd_ΔThreeLine (a b c d e1 e2 e3 : ℕ) :
    weightedOrd ![a, b, c, d] (ΔThreeLine e1 e2 e3) =
      ((2 * (e1 * c + e2 * d + e3 * min c d) : ℕ) : ℕ∞) := by
  rw [ΔThreeLine, ← baseLift_gThreeLineBase, weightedOrd_disc_of_f_zero, weightedOrd_gThreeLineBase]
  simp only [nsmul_eq_mul]
  norm_cast

theorem weightedOrd_PThreeLine (a b c d e1 e2 e3 : ℕ) :
    weightedOrd ![a, b, c, d] (PThreeLine e1 e2 e3) =
      ((min (min (2 * b) (3 * a)) (e1 * c + e2 * d + e3 * min c d) : ℕ) : ℕ∞) := by
  rw [PThreeLine, ← baseLift_gThreeLineBase, weightedOrd_weierstrass_eq_min,
      weightedOrd_gThreeLineBase]
  norm_cast

/-- Direct bridge to `three_line_family_le` on the actual polynomial `gThreeLine`. -/
theorem three_line_family_weightedOrd_le (a b c d e1 e2 e3 : ℕ)
    (he1 : e1 ≤ 5) (he2 : e2 ≤ 5) (hsum : e1 + e2 + e3 ≤ 11) :
    (weightedOrd ![a, b, c, d] (gThreeLine e1 e2 e3)).toNat ≤ 6 * c + 5 * d ∧
      (weightedOrd ![a, b, c, d] (gThreeLine e1 e2 e3)).toNat ≤ 5 * c + 6 * d := by
  rw [weightedOrd_gThreeLine, ENat.toNat_natCast]
  exact three_line_family_le c d e1 e2 e3 he1 he2 hsum

/-- **Polynomial-level `1/132` lower bound for the entire three-line family**
`g = s^{e₁} t^{e₂} (s + t)^{e₃}` with `e₁, e₂ ≤ 5` and `e₁ + e₂ + e₃ ≤ 11`, linking directly
to `three_line_family_le` and `weight_bound_of_le`. -/
theorem three_line_family_weightedOrd_ratio_ge (a b c d e1 e2 e3 : ℕ)
    (he1 : e1 ≤ 5) (he2 : e2 ≤ 5) (hsum : e1 + e2 + e3 ≤ 11)
    (hpos : 0 < (weightedOrd ![a, b, c, d] (gThreeLine e1 e2 e3)).toNat)
    (hcanon : 1 ≤ (∑ i : Fin 4, (![a, b, c, d] : Fin 4 → ℕ) i) -
      (weightedOrd ![a, b, c, d] (PThreeLine e1 e2 e3)).toNat) :
    (1 / 132 : ℚ) ≤
      (((∑ i : Fin 4, (![a, b, c, d] : Fin 4 → ℕ) i) -
        (weightedOrd ![a, b, c, d] (PThreeLine e1 e2 e3)).toNat : ℕ) : ℚ) /
      ((weightedOrd ![a, b, c, d] (ΔThreeLine e1 e2 e3)).toNat : ℚ) := by
  set n : ℕ := e1 * c + e2 * d + e3 * min c d
  have hle := three_line_family_le c d e1 e2 e3 he1 he2 hsum
  rw [weightedOrd_gThreeLine, ENat.toNat_natCast] at hpos
  rw [weightedOrd_PThreeLine, ENat.toNat_natCast, Fin.sum_univ_four] at hcanon ⊢
  rw [weightedOrd_ΔThreeLine, ENat.toNat_natCast]
  have hws : (![a, b, c, d] 0 + ![a, b, c, d] 1 + ![a, b, c, d] 2 + ![a, b, c, d] 3) =
      a + b + c + d := by simp
  rw [hws] at hcanon ⊢
  have hbound : n ≤ 66 * (a + b + c + d - min (min (2 * b) (3 * a)) n) :=
    weight_bound_of_le a b c d n hle.1 hle.2 hcanon
  have hnq : (n : ℚ) ≤ 66 * ((a + b + c + d - min (min (2 * b) (3 * a)) n : ℕ) : ℚ) := by
    exact_mod_cast hbound
  have hposq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hpos
  rw [Nat.cast_mul, Nat.cast_ofNat, le_div_iff₀ (by positivity)]
  linarith

end ThreeLineFamily

/-! ## 5. Explicit 4D Weighted Blow-up Coordinate Charts & Jacobian Pullbacks -/

section WeightedCharts

/-- The `k`-th covering coordinate chart `φ_k : R[x₀, …, x₃] →ₐ[R] R[x₀, …, x₃]` of the
weighted blow-up of `𝔸⁴` with weights `w : Fin 4 → ℕ`:
`X k ↦ X k ^ (w k)`, and `X i ↦ X k ^ (w i) * X i` for `i ≠ k`. -/
noncomputable def weightedChartAlgHom {R : Type*} [CommRing R] (w : Fin 4 → ℕ) (k : Fin 4) :
    MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 4) R :=
  MvPolynomial.aeval fun i => if i = k then X k ^ w k else X k ^ w i * X i

/-- Exact Jacobian determinant of `weightedChartAlgHom w k` on `𝔸⁴`:
`det (∂_j (φ_k (X i))) = (w k) · X k ^ ((∑ i, w i) - 1)` whenever `1 ≤ w k`. -/
theorem weightedChartJacobianDet {R : Type*} [CommRing R] (w : Fin 4 → ℕ) (k : Fin 4)
    (hk : 1 ≤ w k) :
    Matrix.det (Matrix.of fun i j : Fin 4 =>
      pderiv j (weightedChartAlgHom (R := R) w k (X i))) =
      C (w k : R) * X k ^ ((∑ i : Fin 4, w i) - 1) := by
  have hdiag : ∀ i : Fin 4,
      pderiv i (weightedChartAlgHom (R := R) w k (X i)) =
        if i = k then C (w k : R) * X k ^ (w k - 1) else X k ^ w i := by
    intro i
    simp only [weightedChartAlgHom, aeval_X]
    by_cases hik : i = k
    · subst hik; rw [ite_eq_left rfl, pderiv_X_pow_aux, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hik, ite_eq_right hik, pderiv_mul, pderiv_X_pow_aux, ite_eq_right hik,
          pderiv_X, Pi.single_eq_same, zero_mul, zero_add, mul_one]
  have hoff : ∀ i j : Fin 4, i ≠ j → j ≠ k →
      pderiv j (weightedChartAlgHom (R := R) w k (X i)) = 0 := by
    intro i j hij hjk
    simp only [weightedChartAlgHom, aeval_X]
    by_cases hik : i = k
    · subst hik; rw [ite_eq_left rfl, pderiv_X_pow_aux, ite_eq_right hjk]
    · rw [ite_eq_right hik, pderiv_mul, pderiv_X_pow_aux, ite_eq_right hjk,
          pderiv_X, Pi.single_eq_of_ne hij, zero_mul, mul_zero, add_zero]
  have hdet_prod : ∀ (M : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R)),
      (∀ i j, i ≠ j → j ≠ k → M i j = 0) →
      M.det = ∏ i : Fin 4, M i i := by
    intro M hM
    rw [Matrix.det_apply]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 4))]
    · simp
    · intro σ _ hσ
      have hex : ∃ i : Fin 4, i ≠ k ∧ σ i ≠ i := by
        by_contra hall
        push Not at hall
        apply hσ
        apply Equiv.ext
        intro i
        by_cases hik : i = k
        · subst hik
          by_contra hne
          have hfix : σ (σ i) = σ i := hall (σ i) hne
          exact hne (σ.injective hfix)
        · exact hall i hik
      obtain ⟨i, hik, hne⟩ := hex
      have hprod0 : ∏ j : Fin 4, M (σ j) j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (hM (σ i) i hne hik)
      rw [hprod0, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdet_prod (Matrix.of fun i j : Fin 4 => pderiv j (weightedChartAlgHom (R := R) w k (X i)))
      (fun i j hij hjk => by simpa only [Matrix.of_apply] using hoff i j hij hjk)]
  simp only [Matrix.of_apply, hdiag, Fin.prod_univ_four, Fin.sum_univ_four]
  match k with
  | 0 =>
    simp only [Fin.isValue, ite_true, ite_eq_right (by decide : (1 : Fin 4) ≠ 0),
      ite_eq_right (by decide : (2 : Fin 4) ≠ 0), ite_eq_right (by decide : (3 : Fin 4) ≠ 0)]
    rw [show C (w 0 : R) * X (0 : Fin 4) ^ (w 0 - 1) * X 0 ^ w 1 * X 0 ^ w 2 * X 0 ^ w 3 =
          C (w 0 : R) * (X 0 ^ (w 0 - 1) * X 0 ^ w 1 * X 0 ^ w 2 * X 0 ^ w 3) by ring,
        ← pow_add, ← pow_add, ← pow_add,
        show w 0 - 1 + w 1 + w 2 + w 3 = w 0 + w 1 + w 2 + w 3 - 1 by omega]
  | 1 =>
    simp only [Fin.isValue, ite_true, ite_eq_right (by decide : (0 : Fin 4) ≠ 1),
      ite_eq_right (by decide : (2 : Fin 4) ≠ 1), ite_eq_right (by decide : (3 : Fin 4) ≠ 1)]
    rw [show X (1 : Fin 4) ^ w 0 * (C (w 1 : R) * X 1 ^ (w 1 - 1)) * X 1 ^ w 2 * X 1 ^ w 3 =
          C (w 1 : R) * (X 1 ^ w 0 * X 1 ^ (w 1 - 1) * X 1 ^ w 2 * X 1 ^ w 3) by ring,
        ← pow_add, ← pow_add, ← pow_add,
        show w 0 + (w 1 - 1) + w 2 + w 3 = w 0 + w 1 + w 2 + w 3 - 1 by omega]
  | 2 =>
    simp only [Fin.isValue, ite_true, ite_eq_right (by decide : (0 : Fin 4) ≠ 2),
      ite_eq_right (by decide : (1 : Fin 4) ≠ 2), ite_eq_right (by decide : (3 : Fin 4) ≠ 2)]
    rw [show X (2 : Fin 4) ^ w 0 * X 2 ^ w 1 * (C (w 2 : R) * X 2 ^ (w 2 - 1)) * X 2 ^ w 3 =
          C (w 2 : R) * (X 2 ^ w 0 * X 2 ^ w 1 * X 2 ^ (w 2 - 1) * X 2 ^ w 3) by ring,
        ← pow_add, ← pow_add, ← pow_add,
        show w 0 + w 1 + (w 2 - 1) + w 3 = w 0 + w 1 + w 2 + w 3 - 1 by omega]
  | 3 =>
    simp only [Fin.isValue, ite_true, ite_eq_right (by decide : (0 : Fin 4) ≠ 3),
      ite_eq_right (by decide : (1 : Fin 4) ≠ 3), ite_eq_right (by decide : (2 : Fin 4) ≠ 3)]
    rw [show X (3 : Fin 4) ^ w 0 * X 3 ^ w 1 * X 3 ^ w 2 * (C (w 3 : R) * X 3 ^ (w 3 - 1)) =
          C (w 3 : R) * (X 3 ^ w 0 * X 3 ^ w 1 * X 3 ^ w 2 * X 3 ^ (w 3 - 1)) by ring,
        ← pow_add, ← pow_add, ← pow_add,
        show w 0 + w 1 + w 2 + (w 3 - 1) = w 0 + w 1 + w 2 + w 3 - 1 by omega]

/-- Action of `weightedChartAlgHom w k` on a single monomial `r · X^m`. -/
theorem weightedChartAlgHom_monomial {R : Type*} [CommRing R] (w : Fin 4 → ℕ) (k : Fin 4)
    (m : Fin 4 →₀ ℕ) (r : R) :
    weightedChartAlgHom w k (monomial m r) =
      X k ^ Finsupp.weight w m * monomial (m.erase k) r := by
  rw [monomial_eq, Finsupp.prod, map_mul, map_prod]
  simp only [weightedChartAlgHom, aeval_C, map_pow, aeval_X, algebraMap_eq]
  have hprod : ∏ i ∈ m.support,
        (if i = k then X k ^ w k else X k ^ w i * X i : MvPolynomial (Fin 4) R) ^ m i =
      X k ^ (∑ i ∈ m.support, m i * w i) *
        ∏ i ∈ m.support.erase k, (X i : MvPolynomial (Fin 4) R) ^ m i := by
    have hsplit : ∀ i ∈ m.support,
        (if i = k then X k ^ w k else X k ^ w i * X i : MvPolynomial (Fin 4) R) ^ m i =
          X k ^ (m i * w i) * (if i = k then 1 else X i ^ m i) := by
      intro i _
      by_cases h : i = k
      · subst h; simp [← pow_mul, mul_comm]
      · simp [h, mul_pow, ← pow_mul, mul_comm]
    rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    by_cases hk : k ∈ m.support
    · rw [← Finset.mul_prod_erase _ _ hk, ite_eq_left rfl, one_mul]
      exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
    · rw [Finset.erase_eq_of_notMem hk]
      exact Finset.prod_congr rfl fun i hi =>
        ite_eq_right (fun h : i = k => hk (h ▸ hi))
  rw [hprod]
  have hwt : ∑ i ∈ m.support, m i * w i = Finsupp.weight w m := by
    simp [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [hwt]
  have hmon : monomial (m.erase k) r =
      C r * ∏ i ∈ m.support.erase k, (X i : MvPolynomial (Fin 4) R) ^ m i := by
    rw [monomial_eq, Finsupp.prod, Finsupp.support_erase]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Finsupp.erase_ne (Finset.ne_of_mem_erase hi)]
  rw [hmon]; ring

/-- **Universal weighted blow-up chart strict-transform theorem.**
If `weightedOrd w p = d`, then `weightedChartAlgHom w k p = X k ^ d * p_st`, where setting
`X k = 0` in `p_st` yields `(initialForm w p)` with `X k` set to `1`. -/
theorem weightedChartAlgHom_factor_initialForm {R : Type*} [CommRing R] (w : Fin 4 → ℕ) (k : Fin 4)
    {p : MvPolynomial (Fin 4) R} {d : ℕ} (hd : weightedOrd w p = (d : ℕ∞)) :
    ∃ p_st : MvPolynomial (Fin 4) R,
      weightedChartAlgHom w k p = X k ^ d * p_st ∧
      MvPolynomial.aeval (fun i => if i = k then (0 : MvPolynomial (Fin 4) R) else X i) p_st =
        MvPolynomial.aeval (fun i => if i = k then (1 : MvPolynomial (Fin 4) R) else X i)
          (initialForm w p) := by
  let p_st : MvPolynomial (Fin 4) R :=
    ∑ m ∈ p.support, X k ^ (Finsupp.weight w m - d) * monomial (m.erase k) (p.coeff m)
  refine ⟨p_st, ?_, ?_⟩
  · conv_lhs => rw [p.as_sum, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [weightedChartAlgHom_monomial, ← mul_assoc, ← pow_add]
    have hge : d ≤ Finsupp.weight w m := by
      have := weightedOrd_le_of_mem_support w hm
      rw [hd] at this
      exact_mod_cast this
    rw [Nat.add_sub_of_le hge]
  · have hinit : initialForm w p =
        ∑ m ∈ p.support with Finsupp.weight w m = d, monomial m (p.coeff m) := by
      rw [initialForm_eq_sum_support_filter, hd, ENat.toNat_natCast]
    rw [hinit]
    simp only [p_st, map_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hge : d ≤ Finsupp.weight w m := by
      have := weightedOrd_le_of_mem_support w hm
      rw [hd] at this
      exact_mod_cast this
    rw [map_mul, map_pow, aeval_X, ite_eq_left rfl]
    by_cases heq : Finsupp.weight w m = d
    · rw [heq, Nat.sub_self, pow_zero, one_mul, ite_eq_left rfl,
          monomial_eq, monomial_eq, Finsupp.prod, Finsupp.prod,
          map_mul, map_mul, map_prod, map_prod]
      simp only [aeval_C, map_pow, aeval_X]
      congr 1
      by_cases hkm : k ∈ m.support
      · rw [← Finset.mul_prod_erase m.support _ hkm, Finsupp.support_erase,
            ite_eq_left rfl, one_pow, one_mul]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hik : i ≠ k := Finset.ne_of_mem_erase hi
        rw [Finsupp.erase_ne hik, ite_eq_right hik, ite_eq_right hik]
      · rw [Finsupp.support_erase, Finset.erase_eq_of_notMem hkm]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hik : i ≠ k := fun h => hkm (h ▸ hi)
        rw [Finsupp.erase_ne hik, ite_eq_right hik, ite_eq_right hik]
    · have hpos : Finsupp.weight w m - d ≠ 0 := by omega
      rw [zero_pow hpos, zero_mul, ite_eq_right heq]

/-- **Exact `t`, `s`, `x`, `y`-chart blow-up pullbacks for `II* + II* + I_2` at `w = ![22, 33, 6, 6]`.** -/
theorem PIIstarI2_charts_at_22_33_6_6 :
    let w : Fin 4 → ℕ := ![22, 33, 6, 6]
    let J (k : Fin 4) := Matrix.det (Matrix.of fun i j : Fin 4 =>
      pderiv j (weightedChartAlgHom (R := ℚ) w k (X i)))
    (weightedChartAlgHom w 3 PIIstarI2 = X 3 ^ 66 * (X 1 ^ 2 - X 0 ^ 3 - X 2 ^ 5 * (X 2 + 1)) ∧
     weightedChartAlgHom w 3 ΔIIstarI2 = X 3 ^ 132 * (27 * (X 2 ^ 5 * (X 2 + 1)) ^ 2) ∧
     J 3 = C 6 * X 3 ^ 66) ∧
    (weightedChartAlgHom w 2 PIIstarI2 = X 2 ^ 66 * (X 1 ^ 2 - X 0 ^ 3 - X 3 ^ 5 * (1 + X 3)) ∧
     weightedChartAlgHom w 2 ΔIIstarI2 = X 2 ^ 132 * (27 * (X 3 ^ 5 * (1 + X 3)) ^ 2) ∧
     J 2 = C 6 * X 2 ^ 66) ∧
    (weightedChartAlgHom w 0 PIIstarI2 = X 0 ^ 66 * (X 1 ^ 2 - 1 - X 2 ^ 5 * X 3 ^ 5 * (X 2 + X 3)) ∧
     weightedChartAlgHom w 0 ΔIIstarI2 = X 0 ^ 132 * (27 * (X 2 ^ 5 * X 3 ^ 5 * (X 2 + X 3)) ^ 2) ∧
     J 0 = C 22 * X 0 ^ 66) ∧
    (weightedChartAlgHom w 1 PIIstarI2 = X 1 ^ 66 * (1 - X 0 ^ 3 - X 2 ^ 5 * X 3 ^ 5 * (X 2 + X 3)) ∧
     weightedChartAlgHom w 1 ΔIIstarI2 = X 1 ^ 132 * (27 * (X 2 ^ 5 * X 3 ^ 5 * (X 2 + X 3)) ^ 2) ∧
     J 1 = C 33 * X 1 ^ 66) ∧
    (∀ t : ℚ, (((∑ i : Fin 4, w i) - 1 : ℕ) : ℚ) - 66 + 1 - t * 132 = 1 - 132 * t) := by
  intro w J
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [PIIstarI2, gIIstarI2, weightedChartAlgHom, map_sub, map_add, map_mul, map_pow, aeval_X]; norm_num [w]; ring
  · simp only [ΔIIstarI2, gIIstarI2, weightedChartAlgHom, map_add, map_mul, map_pow, aeval_X, map_ofNat]; norm_num [w]; ring
  · simpa [J, w, Fin.sum_univ_four] using weightedChartJacobianDet (R := ℚ) w 3 (by norm_num [w])
  · simp only [PIIstarI2, gIIstarI2, weightedChartAlgHom, map_sub, map_add, map_mul, map_pow, aeval_X]; norm_num [w]; ring
  · simp only [ΔIIstarI2, gIIstarI2, weightedChartAlgHom, map_add, map_mul, map_pow, aeval_X, map_ofNat]; norm_num [w]; ring
  · simpa [J, w, Fin.sum_univ_four] using weightedChartJacobianDet (R := ℚ) w 2 (by norm_num [w])
  · simp only [PIIstarI2, gIIstarI2, weightedChartAlgHom, map_sub, map_add, map_mul, map_pow, aeval_X]; norm_num [w]; ring
  · simp only [ΔIIstarI2, gIIstarI2, weightedChartAlgHom, map_add, map_mul, map_pow, aeval_X, map_ofNat]; norm_num [w]; ring
  · simpa [J, w, Fin.sum_univ_four] using weightedChartJacobianDet (R := ℚ) w 0 (by norm_num [w])
  · simp only [PIIstarI2, gIIstarI2, weightedChartAlgHom, map_sub, map_add, map_mul, map_pow, aeval_X]; norm_num [w]; ring
  · simp only [ΔIIstarI2, gIIstarI2, weightedChartAlgHom, map_add, map_mul, map_pow, aeval_X, map_ofNat]; norm_num [w]; ring
  · simpa [J, w, Fin.sum_univ_four] using weightedChartJacobianDet (R := ℚ) w 1 (by norm_num [w])
  · intro t; norm_num [w, Fin.sum_univ_four]; ring

/-- **Exact `t`, `s`, `x`, `y`-chart blow-up pullbacks for `s¹³ + t¹¹` at `w = ![286, 429, 66, 78]`.** -/
theorem P13_11_charts_at_286_429_66_78 :
    let w : Fin 4 → ℕ := ![286, 429, 66, 78]
    let J (k : Fin 4) := Matrix.det (Matrix.of fun i j : Fin 4 =>
      pderiv j (weightedChartAlgHom (R := ℚ) w k (X i)))
    (weightedChartAlgHom w 3 P13_11 = X 3 ^ 858 * (X 1 ^ 2 - X 0 ^ 3 - (X 2 ^ 13 + 1)) ∧
     weightedChartAlgHom w 3 Δ13_11 = X 3 ^ 1716 * (27 * (X 2 ^ 13 + 1) ^ 2) ∧
     J 3 = C 78 * X 3 ^ 858) ∧
    (weightedChartAlgHom w 2 P13_11 = X 2 ^ 858 * (X 1 ^ 2 - X 0 ^ 3 - (1 + X 3 ^ 11)) ∧
     weightedChartAlgHom w 2 Δ13_11 = X 2 ^ 1716 * (27 * (1 + X 3 ^ 11) ^ 2) ∧
     J 2 = C 66 * X 2 ^ 858) ∧
    (weightedChartAlgHom w 0 P13_11 = X 0 ^ 858 * (X 1 ^ 2 - 1 - (X 2 ^ 13 + X 3 ^ 11)) ∧
     weightedChartAlgHom w 0 Δ13_11 = X 0 ^ 1716 * (27 * (X 2 ^ 13 + X 3 ^ 11) ^ 2) ∧
     J 0 = C 286 * X 0 ^ 858) ∧
    (weightedChartAlgHom w 1 P13_11 = X 1 ^ 858 * (1 - X 0 ^ 3 - (X 2 ^ 13 + X 3 ^ 11)) ∧
     weightedChartAlgHom w 1 Δ13_11 = X 1 ^ 1716 * (27 * (X 2 ^ 13 + X 3 ^ 11) ^ 2) ∧
     J 1 = C 429 * X 1 ^ 858) ∧
    (∀ t : ℚ, (((∑ i : Fin 4, w i) - 1 : ℕ) : ℚ) - 858 + 1 - t * 1716 = 1 - 1716 * t) := by
  intro w J
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [P13_11, g13_11, weightedChartAlgHom, map_sub, map_add, map_pow, aeval_X]; norm_num [w]; ring
  · simp only [Δ13_11, g13_11, weightedChartAlgHom, map_add, map_mul, map_pow, aeval_X, map_ofNat]; norm_num [w]; ring
  · simpa [J, w, Fin.sum_univ_four] using weightedChartJacobianDet (R := ℚ) w 3 (by norm_num [w])
  · simp only [P13_11, g13_11, weightedChartAlgHom, map_sub, map_add, map_pow, aeval_X]; norm_num [w]; ring
  · simp only [Δ13_11, g13_11, weightedChartAlgHom, map_add, map_mul, map_pow, aeval_X, map_ofNat]; norm_num [w]; ring
  · simpa [J, w, Fin.sum_univ_four] using weightedChartJacobianDet (R := ℚ) w 2 (by norm_num [w])
  · simp only [P13_11, g13_11, weightedChartAlgHom, map_sub, map_add, map_pow, aeval_X]; norm_num [w]; ring
  · simp only [Δ13_11, g13_11, weightedChartAlgHom, map_add, map_mul, map_pow, aeval_X, map_ofNat]; norm_num [w]; ring
  · simpa [J, w, Fin.sum_univ_four] using weightedChartJacobianDet (R := ℚ) w 0 (by norm_num [w])
  · simp only [P13_11, g13_11, weightedChartAlgHom, map_sub, map_add, map_pow, aeval_X]; norm_num [w]; ring
  · simp only [Δ13_11, g13_11, weightedChartAlgHom, map_add, map_mul, map_pow, aeval_X, map_ofNat]; norm_num [w]; ring
  · simpa [J, w, Fin.sum_univ_four] using weightedChartJacobianDet (R := ℚ) w 1 (by norm_num [w])
  · intro t; norm_num [w, Fin.sum_univ_four]; ring

end WeightedCharts

/-! ## 6. Analytic Bridge to `BirkarProblem6.Vendor.AffineLogThresholds` -/

section AnalyticBridge

open MeasureTheory Filter Topology
open scoped ENNReal
open BirkarProblem6.Vendor.AffineLogThresholds

/-- Weighted torus scaling action on `ℂⁿ`: `(t, z) ↦ (t^{w₀} z₀, …, t^{w_{n-1}} z_{n-1})`. -/
def weightedScaleℂ {n : ℕ} (w : Fin n → ℕ) (t : ℂ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i => t ^ w i * z i

theorem eval_weightedScaleℂ_monomial {n : ℕ} (w : Fin n → ℕ) (t : ℂ) (z : Fin n → ℂ)
    (m : Fin n →₀ ℕ) (r : ℂ) :
    eval (weightedScaleℂ w t z) (monomial m r) =
      t ^ Finsupp.weight w m * eval z (monomial m r) := by
  rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
  have hprod : ∏ i ∈ m.support, (weightedScaleℂ w t z i) ^ m i =
      t ^ (∑ i ∈ m.support, m i * w i) * ∏ i ∈ m.support, (z i) ^ m i := by
    simp only [weightedScaleℂ, mul_pow, ← pow_mul, mul_comm (w _) (m _),
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  have hwt : ∑ i ∈ m.support, m i * w i = Finsupp.weight w m := by
    simp [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [hwt]; ring

/-- Weighted homogeneity gives exact equivariance under `weightedScaleℂ`. -/
theorem eval_weightedScaleℂ_of_isWeightedHomogeneous {n d : ℕ} (w : Fin n → ℕ)
    {f : MvPolynomial (Fin n) ℂ} (hf : IsWeightedHomogeneous w f d) (t : ℂ) (z : Fin n → ℂ) :
    eval (weightedScaleℂ w t z) f = t ^ d * eval z f := by
  conv_lhs => rw [f.as_sum, map_sum]
  conv_rhs => rw [f.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_weightedScaleℂ_monomial, hf (mem_support_iff.mp hm)]

/-- Exact scaling law of `Vendor.AffineLogThresholds.density` under the weighted torus action. -/
theorem density_weightedScaleℂ_of_isWeightedHomogeneous {n d : ℕ} (w : Fin n → ℕ)
    {f : MvPolynomial (Fin n) ℂ} (hf : IsWeightedHomogeneous w f d) (c : ℝ)
    (t : ℂ) (z : Fin n → ℂ) :
    density f c (weightedScaleℂ w t z) =
      ‖t‖ ^ (-2 * c * (d : ℝ)) * density f c z := by
  simp only [density, eval_weightedScaleℂ_of_isWeightedHomogeneous w hf, norm_mul, norm_pow]
  rw [Real.mul_rpow (pow_nonneg (norm_nonneg t) d) (norm_nonneg _), ← Real.rpow_natCast ‖t‖ d,
      ← Real.rpow_mul (norm_nonneg t)]
  congr 2; ring

/-- Uniform upper bound `‖f(t^w z)‖ ≤ ‖t‖^{ord_w(f)} · ∑ |coeff m|` on the unit polydisc
`{z | ∀ i, ‖z i‖ ≤ 1}` for `‖t‖ ≤ 1`. -/
theorem norm_eval_weightedScaleℂ_le {n : ℕ} (w : Fin n → ℕ) (f : MvPolynomial (Fin n) ℂ)
    {t : ℂ} (ht : ‖t‖ ≤ 1) {z : Fin n → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖eval (weightedScaleℂ w t z) f‖ ≤
      ‖t‖ ^ (weightedOrd w f).toNat * ∑ m ∈ f.support, ‖f.coeff m‖ := by
  by_cases hf : f = 0
  · simp [hf]
  have hfin : ((weightedOrd w f).toNat : ℕ∞) = weightedOrd w f :=
    (MvPowerSeries.ne_zero_iff_weightedOrder_finite w).mp (mt (toMvPowerSeries_eq_zero_iff f).mp hf)
  conv_lhs => rw [f.as_sum, map_sum]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [eval_weightedScaleℂ_monomial, norm_mul, norm_pow, eval_monomial, norm_mul, Finsupp.prod]
  have hge : (weightedOrd w f).toNat ≤ Finsupp.weight w m := by
    have := weightedOrd_le_of_mem_support w hm
    rw [← hfin] at this
    exact_mod_cast this
  have ht_pow : ‖t‖ ^ Finsupp.weight w m ≤ ‖t‖ ^ (weightedOrd w f).toNat :=
    pow_le_pow_of_le_one (norm_nonneg t) ht hge
  have hz_prod : ‖∏ i ∈ m.support, z i ^ m i‖ ≤ 1 := by
    rw [norm_prod]
    induction m.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha_le : ‖z a ^ m a‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz a)
      calc ‖z a ^ m a‖ * ∏ i ∈ s, ‖z i ^ m i‖
          ≤ 1 * 1 := mul_le_mul ha_le ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  calc ‖t‖ ^ Finsupp.weight w m * (‖f.coeff m‖ * ‖∏ i ∈ m.support, z i ^ m i‖)
      ≤ ‖t‖ ^ (weightedOrd w f).toNat * (‖f.coeff m‖ * 1) := by gcongr
    _ = ‖t‖ ^ (weightedOrd w f).toNat * ‖f.coeff m‖ := by ring

/-- The zero set in `ℂⁿ` of any nonzero polynomial `f : MvPolynomial (Fin n) ℂ` has Lebesgue
measure zero. -/
theorem volume_zeroSet_mvPoly_eq_zero :
    ∀ {n : ℕ} {f : MvPolynomial (Fin n) ℂ}, f ≠ 0 →
      volume ({z : Fin n → ℂ | eval z f = 0}) = 0
  | 0, f, hf => by
    have heq : f = C (f.coeff 0) := eq_C_of_isEmpty f
    have hc : f.coeff 0 ≠ 0 := fun hz => hf (by rw [heq, hz, map_zero])
    have hset : {z : Fin 0 → ℂ | eval z f = 0} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [heq, eval_C]; exact hc
    rw [hset, measure_empty]
  | n + 1, f, hf => by
    let e := MvPolynomial.finSuccEquiv ℂ n
    let q : Polynomial (MvPolynomial (Fin n) ℂ) := e f
    have hq_ne : q ≠ 0 := fun hz => hf (e.injective (by simpa [q] using hz))
    have hlc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hZ0 : volume ({y : Fin n → ℂ | eval y q.leadingCoeff = 0}) = 0 :=
      volume_zeroSet_mvPoly_eq_zero hlc_ne
    have hmeas : MeasurableSet {z : Fin (n + 1) → ℂ | eval z f = 0} :=
      (isClosed_eq (MvPolynomial.continuous_eval f) continuous_const).measurableSet
    let eqv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
    have hpre_meas : MeasurableSet (eqv.symm ⁻¹' {z : Fin (n + 1) → ℂ | eval z f = 0}) :=
      eqv.symm.measurable hmeas
    have hvol_eq : volume ({z : Fin (n + 1) → ℂ | eval z f = 0}) =
        ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ)))
          (eqv.symm ⁻¹' {z : Fin (n + 1) → ℂ | eval z f = 0}) := by
      have h := hmp.symm.measure_preimage hmeas.nullMeasurableSet
      simpa only [Measure.volume_eq_prod] using h.symm
    rw [hvol_eq, Measure.prod_apply_symm hpre_meas]
    refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_right hpre_meas).aemeasurable).mpr ?_
    filter_upwards [compl_mem_ae_iff.mpr hZ0] with y hy
    have hslice : (fun x : ℂ => (x, y)) ⁻¹' (eqv.symm ⁻¹' {z : Fin (n + 1) → ℂ | eval z f = 0}) =
        {x : ℂ | eval (Fin.cons x y) f = 0} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have : eqv.symm (x, y) = Fin.cons x y := by
        ext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [this]
    change volume ((fun x : ℂ => (x, y)) ⁻¹'
      (eqv.symm ⁻¹' {z : Fin (n + 1) → ℂ | eval z f = 0})) = 0
    rw [hslice]
    let py : Polynomial ℂ := q.map (eval y)
    have hpy_ne : py ≠ 0 := by
      intro hz
      have hc0 := congrArg (fun p : Polynomial ℂ => p.coeff q.natDegree) hz
      simp [py, Polynomial.coeff_map, Polynomial.coeff_natDegree] at hc0
      exact hy hc0
    have hsub : {x : ℂ | eval (Fin.cons x y) f = 0} ⊆ (py.roots.toFinset : Set ℂ) := by
      intro x hx
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpy_ne, Polynomial.IsRoot]
      have hev : py.eval x = eval (Fin.cons x y) f :=
        (MvPolynomial.eval_eq_eval_mv_eval' y x f).symm
      rw [hev]; exact hx
    exact measure_mono_null hsub (py.roots.toFinset.finite_toSet.measure_zero volume)

/-- **General weighted-blow-up analytic pair non-integrability theorem.**
For any nonzero `P, Δ ∈ ℂ[z₀, …, z_{n-1}]` (`n > 0`), any strictly positive weight vector
`w : Fin n → ℕ`, and any `t ≥ 0`: if `|P(z)|⁻² |Δ(z)|⁻²ᵗ` is Lebesgue integrable on some
neighborhood of `0 ∈ ℂⁿ`, then `ord_w(P) + t · ord_w(Δ) < ∑ w_i`. -/
theorem weighted_pair_integrableNear_bound {n : ℕ} (hn : 0 < n) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    {P Δ : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) (hΔ : Δ ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    (hint : ∃ U : Set (Fin n → ℂ), U ∈ 𝓝 (0 : Fin n → ℂ) ∧
      IntegrableOn (fun z => ‖eval z P‖ ^ (-2 : ℝ) * ‖eval z Δ‖ ^ (-2 * t)) U volume) :
    ((weightedOrd w P).toNat : ℝ) + t * ((weightedOrd w Δ).toNat : ℝ) <
      (∑ i : Fin n, w i : ℝ) := by
  obtain ⟨U, hU, hIU⟩ := hint
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨δ, hδ_pos, hball⟩ := hU
  set ε : ℝ := min (δ / 2) 1
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) zero_lt_one
  have hε_le_one : ε ≤ 1 := min_le_right _ _
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  set dP : ℕ := (weightedOrd w P).toNat
  set dΔ : ℕ := (weightedOrd w Δ).toNat
  set W : ℕ := ∑ i : Fin n, w i
  set CP : ℝ := ∑ m ∈ P.support, ‖P.coeff m‖
  set CΔ : ℝ := ∑ m ∈ Δ.support, ‖Δ.coeff m‖
  have hCP_pos : 0 < CP := by
    obtain ⟨m, hm⟩ := exists_coeff_ne_zero hP
    exact Finset.sum_pos' (fun _ _ => norm_nonneg _) ⟨m, mem_support_iff.mpr hm, norm_pos_iff.mpr hm⟩
  have hCΔ_pos : 0 < CΔ := by
    obtain ⟨m, hm⟩ := exists_coeff_ne_zero hΔ
    exact Finset.sum_pos' (fun _ _ => norm_nonneg _) ⟨m, mem_support_iff.mpr hm, norm_pos_iff.mpr hm⟩
  let A : Set (Fin n → ℂ) :=
    {z | (∀ i, ‖z i‖ < 1) ∧ ∃ i, (1 / 2 : ℝ) ^ w i ≤ ‖z i‖}
  have hA_meas : MeasurableSet A := by
    have h1 : MeasurableSet {z : Fin n → ℂ | ∀ i, ‖z i‖ < 1} := by
      have : {z : Fin n → ℂ | ∀ i, ‖z i‖ < 1} = ⋂ i : Fin n, {z | ‖z i‖ < 1} := by
        ext z; simp
      rw [this]
      refine MeasurableSet.iInter fun i => ?_
      have hc : Continuous fun z : Fin n → ℂ => ‖z i‖ := continuous_norm.comp (continuous_apply i)
      exact (isOpen_lt hc continuous_const).measurableSet
    have h2 : MeasurableSet {z : Fin n → ℂ | ∃ i, (1 / 2 : ℝ) ^ w i ≤ ‖z i‖} := by
      have : {z : Fin n → ℂ | ∃ i, (1 / 2 : ℝ) ^ w i ≤ ‖z i‖} =
          ⋃ i : Fin n, {z | (1 / 2 : ℝ) ^ w i ≤ ‖z i‖} := by ext z; simp
      rw [this]
      refine MeasurableSet.iUnion fun i => ?_
      have hc : Continuous fun z : Fin n → ℂ => ‖z i‖ := continuous_norm.comp (continuous_apply i)
      exact (isClosed_le continuous_const hc).measurableSet
    exact h1.inter h2
  have hA_vol_pos : 0 < volume A := by
    let openBox : Set (Fin n → ℂ) :=
      Set.univ.pi fun i => Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | (1 / 2 : ℝ) ^ w i < ‖z‖}
    have hsub : openBox ⊆ A := by
      intro z hz
      exact ⟨fun i => by simpa [Metric.mem_ball] using (hz i trivial).1,
        ⟨⟨0, hn⟩, le_of_lt (hz _ trivial).2⟩⟩
    have hopen_ne : openBox.Nonempty := by
      refine ⟨fun i => (((1 / 2 : ℝ) ^ w i + 1) / 2 : ℝ), fun i _ => ?_⟩
      have hlt : (1 / 2 : ℝ) ^ w i < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (hw i))
      have hpos : 0 < (1 / 2 : ℝ) ^ w i := pow_pos (by norm_num) (w i)
      have hmid_pos : 0 < ((1 / 2 : ℝ) ^ w i + 1) / 2 := by linarith
      have hnorm : ‖((((1 / 2 : ℝ) ^ w i + 1) / 2 : ℝ) : ℂ)‖ = ((1 / 2 : ℝ) ^ w i + 1) / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hmid_pos.le]
      constructor
      · rw [Metric.mem_ball, dist_zero_right, hnorm]; linarith
      · rw [Set.mem_ofPred_eq, hnorm]; linarith
    have hopen : IsOpen openBox :=
      isOpen_set_pi Set.finite_univ fun _ _ =>
        Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
    exact lt_of_lt_of_le (hopen.measure_pos volume hopen_ne) (measure_mono hsub)
  let r_k : ℕ → ℝ := fun k => ε * (1 / 2 : ℝ) ^ k
  have hrk_pos : ∀ k, 0 < r_k k := fun k => mul_pos hε_pos (pow_pos (by norm_num) k)
  have hrk_le_one : ∀ k, r_k k ≤ 1 := fun k => by
    have h2 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc ε * (1 / 2 : ℝ) ^ k ≤ 1 * 1 := mul_le_mul hε_le_one h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  let A_k : ℕ → Set (Fin n → ℂ) := fun k => weightedScaleℂ w (r_k k : ℂ) '' A
  have hAk_meas : ∀ k, MeasurableSet (A_k k) := by
    intro k
    let e : (Fin n → ℂ) ≃ᵐ (Fin n → ℂ) :=
      (Homeomorph.piCongrRight fun i : Fin n =>
        Homeomorph.smulOfNeZero (r_k k ^ w i : ℝ) (ne_of_gt (pow_pos (hrk_pos k) (w i)))).toMeasurableEquiv
    have he : (e : (Fin n → ℂ) → (Fin n → ℂ)) = weightedScaleℂ w (r_k k : ℂ) := by
      ext z i; simp [e, weightedScaleℂ, Complex.real_smul]
    rw [show A_k k = e '' A from by simp [A_k, he]]
    exact e.measurableSet_image.mpr hA_meas
  have hAk_sub_U : ∀ k, A_k k ⊆ U := by
    intro k y hy
    obtain ⟨z, hz, rfl⟩ := hy
    apply hball
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ_pos]
    intro i
    simp only [weightedScaleℂ, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (hrk_pos k).le]
    have h1 : r_k k ^ w i ≤ r_k k := by
      simpa using pow_le_pow_of_le_one (hrk_pos k).le (hrk_le_one k) (hw i)
    have h2 : r_k k ≤ ε := mul_le_of_le_one_right hε_pos.le (pow_le_one₀ (by norm_num) (by norm_num))
    calc r_k k ^ w i * ‖z i‖
        ≤ r_k k ^ w i * 1 := by gcongr; exact (hz.1 i).le
      _ = r_k k ^ w i := mul_one _
      _ ≤ ε := h1.trans h2
      _ < δ := hε_lt_δ
  have hAk_disj_lt : ∀ j k : ℕ, j < k → Disjoint (A_k j) (A_k k) := by
    intro j k hlt
    rw [Set.disjoint_left]
    rintro y ⟨zj, hzj, rfl⟩ ⟨zk, hzk, heq⟩
    obtain ⟨i, hi⟩ := hzj.2
    have hcoord := congrArg norm (congrFun heq i)
    simp only [weightedScaleℂ, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (hrk_pos j).le, Real.norm_of_nonneg (hrk_pos k).le] at hcoord
    have h1 : r_k j ^ w i * (1 / 2 : ℝ) ^ w i ≤ r_k j ^ w i * ‖zj i‖ := by gcongr
    have h2 : r_k k ^ w i * ‖zk i‖ < r_k k ^ w i := by
      simpa using mul_lt_mul_of_pos_left (hzk.1 i) (pow_pos (hrk_pos k) (w i))
    have h3 : r_k k ^ w i ≤ r_k j ^ w i * (1 / 2 : ℝ) ^ w i := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (hrk_pos k).le ?_ (w i)
      simp only [r_k]
      rw [mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt) hε_pos.le
    linarith
  have hAk_disj : Pairwise (Function.onFun Disjoint A_k) := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact hAk_disj_lt j k hlt
    · exact (hAk_disj_lt k j hgt).symm
  have hZ_null : volume ({z : Fin n → ℂ | eval z (P * Δ) = 0}) = 0 :=
    volume_zeroSet_mvPoly_eq_zero (mul_ne_zero hP hΔ)
  let F : (Fin n → ℂ) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖eval z P‖ ^ (-2 : ℝ) * ‖eval z Δ‖ ^ (-2 * t))
  have hF_fin : ∫⁻ z in U, F z ∂volume < ⊤ := by
    have h := hIU.hasFiniteIntegral
    rw [HasFiniteIntegral] at h
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) h
    have hnn : 0 ≤ ‖eval z P‖ ^ (-2 : ℝ) * ‖eval z Δ‖ ^ (-2 * t) := by positivity
    rw [← ofReal_norm, Real.norm_of_nonneg hnn]
  have hsum_le : ∑' k : ℕ, ∫⁻ z in A_k k, F z ∂volume ≤ ∫⁻ z in U, F z ∂volume := by
    rw [← lintegral_iUnion hAk_meas hAk_disj]
    exact lintegral_mono_set (Set.iUnion_subset hAk_sub_U)
  let c0 : ℝ≥0∞ := ENNReal.ofReal (CP ^ (-2 : ℝ) * CΔ ^ (-2 * t)) * volume A
  have hc0_pos : 0 < c0 :=
    ENNReal.mul_pos
      (ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos
        (Real.rpow_pos_of_pos hCP_pos _) (Real.rpow_pos_of_pos hCΔ_pos _))))
      (ne_of_gt hA_vol_pos)
  have hAk_lower : ∀ k : ℕ,
      c0 * ENNReal.ofReal (r_k k ^ (2 * (W : ℝ) - 2 * (dP : ℝ) - 2 * t * (dΔ : ℝ))) ≤
        ∫⁻ z in A_k k, F z ∂volume := by
    intro k
    have hvol_k : volume (A_k k) = ENNReal.ofReal (r_k k ^ (2 * W)) * volume A := by
      let g : (i : Fin n) → ℂ → ℂ := fun i z => (r_k k ^ w i : ℝ) • z
      have hsmul : ∀ i : Fin n, Measure.map (g i) (volume : Measure ℂ) =
          ENNReal.ofReal ((r_k k ^ (2 * w i))⁻¹) • (volume : Measure ℂ) := by
        intro i
        have hp : 0 < r_k k ^ w i := pow_pos (hrk_pos k) (w i)
        rw [Measure.map_addHaar_smul (volume : Measure ℂ) (ne_of_gt hp)]
        simp [Complex.finrank_real_complex, ← pow_mul, mul_comm (w i) 2, abs_of_pos (hrk_pos k)]
      let e : (Fin n → ℂ) ≃ᵐ (Fin n → ℂ) :=
        (Homeomorph.piCongrRight fun i : Fin n =>
          Homeomorph.smulOfNeZero (r_k k ^ w i : ℝ) (ne_of_gt (pow_pos (hrk_pos k) (w i)))).toMeasurableEquiv
      have he_eq : (e : (Fin n → ℂ) → (Fin n → ℂ)) = fun z i => g i (z i) := by
        ext z i; simp [e, g]
      have hposW : 0 < r_k k ^ (2 * W) := pow_pos (hrk_pos k) (2 * W)
      have hmap_eq : ENNReal.ofReal (r_k k ^ (2 * W)) • Measure.map e (volume : Measure (Fin n → ℂ)) =
          (volume : Measure (Fin n → ℂ)) := by
        change ENNReal.ofReal (r_k k ^ (2 * W)) • Measure.map e (volume : Measure (Fin n → ℂ)) =
          Measure.pi fun _ : Fin n => (volume : Measure ℂ)
        refine (Measure.pi_eq (μ := fun _ : Fin n => (volume : Measure ℂ)) fun s hs => ?_).symm
        rw [Measure.smul_apply, smul_eq_mul,
            Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
        have hpre : e ⁻¹' Set.univ.pi s = Set.univ.pi fun i => g i ⁻¹' s i := by
          ext z; simp [he_eq]
        rw [hpre, show (volume : Measure (Fin n → ℂ)) = Measure.pi fun _ => volume from rfl,
            Measure.pi_pi]
        have hprod : ∏ i : Fin n, (volume : Measure ℂ) (g i ⁻¹' s i) =
            (∏ i : Fin n, ENNReal.ofReal ((r_k k ^ (2 * w i))⁻¹)) *
              ∏ i : Fin n, (volume : Measure ℂ) (s i) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hm := congrArg (fun μ : Measure ℂ => μ (s i)) (hsmul i)
          rw [Measure.map_apply (continuous_const_smul _).measurable (hs i),
              Measure.smul_apply, smul_eq_mul] at hm
          exact hm
        rw [hprod, ← mul_assoc, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity),
            Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum,
            ← ENNReal.ofReal_mul hposW.le, mul_inv_cancel₀ (ne_of_gt hposW),
            ENNReal.ofReal_one, one_mul]
      have he_im : A_k k = e '' A := by
        ext y; simp only [A_k, Set.mem_image]
        constructor
        · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, by ext i; simp [e, weightedScaleℂ, Complex.real_smul]⟩
        · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, by ext i; simp [e, weightedScaleℂ, Complex.real_smul]⟩
      have h1 := congrArg (fun μ : Measure (Fin n → ℂ) => μ (e '' A)) hmap_eq
      rw [Measure.smul_apply, smul_eq_mul,
          Measure.map_apply e.measurable (e.measurableSet_image.mpr hA_meas),
          e.preimage_image] at h1
      rw [he_im, ← h1]
    have hpt : ∀ᵐ y ∂(volume.restrict (A_k k)),
        ENNReal.ofReal (CP ^ (-2 : ℝ) * CΔ ^ (-2 * t) *
          r_k k ^ (-2 * (dP : ℝ) - 2 * t * (dΔ : ℝ))) ≤ F y := by
      filter_upwards [ae_restrict_mem (hAk_meas k),
        ae_restrict_of_ae (compl_mem_ae_iff.mpr hZ_null)] with y hy hynz
      obtain ⟨z, hz, rfl⟩ := hy
      have hnz : eval (weightedScaleℂ w (r_k k : ℂ) z) P ≠ 0 ∧
          eval (weightedScaleℂ w (r_k k : ℂ) z) Δ ≠ 0 := by
        rw [map_mul] at hynz; exact mul_ne_zero_iff.mp hynz
      have hrk_norm : ‖(r_k k : ℂ)‖ = r_k k := by
        rw [Complex.norm_real, Real.norm_of_nonneg (hrk_pos k).le]
      have hrk_norm_le : ‖(r_k k : ℂ)‖ ≤ 1 := by rw [hrk_norm]; exact hrk_le_one k
      have hP_le : ‖eval (weightedScaleℂ w (r_k k : ℂ) z) P‖ ≤ r_k k ^ dP * CP := by
        have h := norm_eval_weightedScaleℂ_le w P hrk_norm_le (fun i => (hz.1 i).le)
        rw [hrk_norm] at h; exact h
      have hΔ_le : ‖eval (weightedScaleℂ w (r_k k : ℂ) z) Δ‖ ≤ r_k k ^ dΔ * CΔ := by
        have h := norm_eval_weightedScaleℂ_le w Δ hrk_norm_le (fun i => (hz.1 i).le)
        rw [hrk_norm] at h; exact h
      apply ENNReal.ofReal_le_ofReal
      have hP_ge : (r_k k ^ dP * CP) ^ (-2 : ℝ) ≤
          ‖eval (weightedScaleℂ w (r_k k : ℂ) z) P‖ ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hnz.1) hP_le (by norm_num)
      have hΔ_ge : (r_k k ^ dΔ * CΔ) ^ (-2 * t) ≤
          ‖eval (weightedScaleℂ w (r_k k : ℂ) z) Δ‖ ^ (-2 * t) :=
        Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hnz.2) hΔ_le (by linarith)
      have hlhs : CP ^ (-2 : ℝ) * CΔ ^ (-2 * t) * r_k k ^ (-2 * (dP : ℝ) - 2 * t * (dΔ : ℝ)) =
          (r_k k ^ dP * CP) ^ (-2 : ℝ) * (r_k k ^ dΔ * CΔ) ^ (-2 * t) := by
        rw [Real.mul_rpow (pow_nonneg (hrk_pos k).le _) hCP_pos.le,
            Real.mul_rpow (pow_nonneg (hrk_pos k).le _) hCΔ_pos.le,
            ← Real.rpow_natCast (r_k k) dP, ← Real.rpow_natCast (r_k k) dΔ,
            ← Real.rpow_mul (hrk_pos k).le, ← Real.rpow_mul (hrk_pos k).le,
            show -2 * (dP : ℝ) - 2 * t * (dΔ : ℝ) = ((dP : ℝ) * -2) + ((dΔ : ℝ) * (-2 * t)) by ring,
            Real.rpow_add (hrk_pos k)]
        ring
      rw [hlhs]
      exact mul_le_mul hP_ge hΔ_ge (by positivity) (by positivity)
    calc c0 * ENNReal.ofReal (r_k k ^ (2 * (W : ℝ) - 2 * (dP : ℝ) - 2 * t * (dΔ : ℝ)))
        = ENNReal.ofReal (CP ^ (-2 : ℝ) * CΔ ^ (-2 * t) *
            r_k k ^ (-2 * (dP : ℝ) - 2 * t * (dΔ : ℝ))) *
            (ENNReal.ofReal (r_k k ^ (2 * W)) * volume A) := by
          simp only [c0]
          rw [mul_assoc, mul_comm (volume A), ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity),
              show (ENNReal.ofReal (CP ^ (-2 : ℝ) * CΔ ^ (-2 * t) *
                r_k k ^ (-2 * (dP : ℝ) - 2 * t * (dΔ : ℝ))) *
                (ENNReal.ofReal (r_k k ^ (2 * W)) * volume A)) =
                (ENNReal.ofReal (CP ^ (-2 : ℝ) * CΔ ^ (-2 * t) *
                  r_k k ^ (-2 * (dP : ℝ) - 2 * t * (dΔ : ℝ))) *
                ENNReal.ofReal (r_k k ^ (2 * W))) * volume A by ring,
              ← ENNReal.ofReal_mul (by positivity),
              mul_assoc (CP ^ (-2 : ℝ) * CΔ ^ (-2 * t)),
              ← Real.rpow_natCast (r_k k) (2 * W), ← Real.rpow_add (hrk_pos k),
              show 2 * (W : ℝ) - 2 * (dP : ℝ) - 2 * t * (dΔ : ℝ) =
                -2 * (dP : ℝ) - 2 * t * (dΔ : ℝ) + ((2 * W : ℕ) : ℝ) by push_cast; ring]
      _ = ∫⁻ _ in A_k k,
            ENNReal.ofReal (CP ^ (-2 : ℝ) * CΔ ^ (-2 * t) *
              r_k k ^ (-2 * (dP : ℝ) - 2 * t * (dΔ : ℝ))) ∂volume := by
          rw [setLIntegral_const, hvol_k]
      _ ≤ ∫⁻ z in A_k k, F z ∂volume := lintegral_mono_ae hpt
  by_contra hge
  push Not at hge
  have hW_eq : (W : ℝ) = ∑ i : Fin n, (w i : ℝ) := by simp [W]
  have hexp_le : 2 * (W : ℝ) - 2 * (dP : ℝ) - 2 * t * (dΔ : ℝ) ≤ 0 := by linarith
  have hconst_le : ∀ k : ℕ,
      c0 * ENNReal.ofReal (ε ^ (2 * (W : ℝ) - 2 * (dP : ℝ) - 2 * t * (dΔ : ℝ))) ≤
        ∫⁻ z in A_k k, F z ∂volume := by
    intro k
    refine le_trans ?_ (hAk_lower k)
    have hle : r_k k ≤ ε := mul_le_of_le_one_right hε_pos.le (pow_le_one₀ (by norm_num) (by norm_num))
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (hrk_pos k) hle hexp_le)) c0
  set c1 : ℝ≥0∞ := c0 * ENNReal.ofReal (ε ^ (2 * (W : ℝ) - 2 * (dP : ℝ) - 2 * t * (dΔ : ℝ)))
  have hc1_ne : c1 ≠ 0 :=
    ne_of_gt (ENNReal.mul_pos (ne_of_gt hc0_pos)
      (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε_pos _))))
  have htop : (∑' _ : ℕ, c1) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hc1_ne
  have hlt_top : (∑' _ : ℕ, c1) < ⊤ :=
    lt_of_le_of_lt ((ENNReal.tsum_le_tsum hconst_le).trans hsum_le) hF_fin
  rw [htop] at hlt_top
  exact lt_irrefl ⊤ hlt_top

/-- **Analytic upper bound on `Vendor.AffineLogThresholds.localThreshold` from ANY positive
weight vector `w : Fin n → ℕ`.** -/
theorem localThreshold_le_sum_div_weightedOrd {n : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    {f : MvPolynomial (Fin n) ℂ} (hf : f ≠ 0) (hd : 0 < (weightedOrd w f).toNat) :
    localThreshold f 0 ≤
      ENNReal.ofReal ((∑ i : Fin n, w i : ℝ) / ((weightedOrd w f).toNat : ℝ)) := by
  rw [localThreshold, ite_eq_right hf]
  refine sSup_le ?_
  rintro _ ⟨r, hr, rfl, U, hU, hIU⟩
  apply ENNReal.ofReal_le_ofReal
  have hn : 0 < n := by
    by_contra h0
    have hz : n = 0 := by omega
    subst hz
    have heq : f = C (f.coeff 0) := eq_C_of_isEmpty f
    have hc : f.coeff 0 ≠ 0 := fun h => hf (by rw [heq, h, map_zero])
    rw [heq, weightedOrd_C_of_ne_zero w hc] at hd
    simp at hd
  have hIU' : IntegrableOn (fun z =>
      ‖eval z (1 : MvPolynomial (Fin n) ℂ)‖ ^ (-2 : ℝ) * ‖eval z f‖ ^ (-2 * r)) U volume := by
    have hfun : (fun z => ‖eval z (1 : MvPolynomial (Fin n) ℂ)‖ ^ (-2 : ℝ) *
        ‖eval z f‖ ^ (-2 * r)) = density f r := by
      ext z; simp [density]
    rw [hfun]; exact hIU
  have h1 := weighted_pair_integrableNear_bound hn w hw
    (one_ne_zero : (1 : MvPolynomial (Fin n) ℂ) ≠ 0) hf hr ⟨U, hU, hIU'⟩
  have hord1 : (weightedOrd w (1 : MvPolynomial (Fin n) ℂ)).toNat = 0 := by simp
  rw [hord1, Nat.cast_zero, zero_add] at h1
  have hd_pos : (0 : ℝ) < ((weightedOrd w f).toNat : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hd_pos]
  linarith

/-- Mapping a polynomial from `ℚ` to `ℂ` preserves `weightedOrd`. -/
theorem weightedOrd_map_rat_complex {σ : Type*} (w : σ → ℕ) (p : MvPolynomial σ ℚ) :
    weightedOrd w (MvPolynomial.map (algebraMap ℚ ℂ) p) = weightedOrd w p := by
  rw [weightedOrd_eq_finset_inf, weightedOrd_eq_finset_inf]
  have hsup : (MvPolynomial.map (algebraMap ℚ ℂ) p).support = p.support := by
    ext m; simp [mem_support_iff, coeff_map]
  rw [hsup]

/-- **Analytic `1/132` upper bound for the pair `(𝔸⁴, PIIstarI2 + t · ΔIIstarI2)` at `0 ∈ ℂ⁴`**,
linking `weightedOrd` directly to `Vendor.AffineLogThresholds`! -/
theorem cy3_IIstar_IIstar_I2_analytic_pair_bound (t : ℝ) (ht : 0 ≤ t)
    (hint : ∃ U : Set (Fin 4 → ℂ), U ∈ 𝓝 (0 : Fin 4 → ℂ) ∧
      IntegrableOn (fun z =>
        ‖eval z (MvPolynomial.map (algebraMap ℚ ℂ) PIIstarI2)‖ ^ (-2 : ℝ) *
        ‖eval z (MvPolynomial.map (algebraMap ℚ ℂ) ΔIIstarI2)‖ ^ (-2 * t)) U volume) :
    t < 1 / 132 := by
  let w : Fin 4 → ℕ := ![22, 33, 6, 6]
  have hPne : MvPolynomial.map (algebraMap ℚ ℂ) PIIstarI2 ≠ 0 := fun hz => by
    have := congrArg (weightedOrd w) hz
    rw [weightedOrd_map_rat_complex, weightedOrd_PIIstarI2, weightedOrd_zero] at this
    exact ENat.natCast_ne_top _ this
  have hΔne : MvPolynomial.map (algebraMap ℚ ℂ) ΔIIstarI2 ≠ 0 := fun hz => by
    have := congrArg (weightedOrd w) hz
    rw [weightedOrd_map_rat_complex, weightedOrd_ΔIIstarI2, weightedOrd_zero] at this
    exact ENat.natCast_ne_top _ this
  have h := weighted_pair_integrableNear_bound (by decide) w (by intro i; fin_cases i <;> norm_num [w])
    hPne hΔne ht hint
  rw [weightedOrd_map_rat_complex, weightedOrd_map_rat_complex,
      weightedOrd_PIIstarI2, weightedOrd_ΔIIstarI2, ENat.toNat_natCast, ENat.toNat_natCast] at h
  norm_num [w, wOrder, Fin.sum_univ_four] at h
  linarith

/-- **Analytic `1/1716` upper bound for the pair `(𝔸⁴, P13_11 + t · Δ13_11)` at `0 ∈ ℂ⁴`**,
linking `weightedOrd` directly to `Vendor.AffineLogThresholds`! -/
theorem cy3_s13_t11_analytic_pair_bound (t : ℝ) (ht : 0 ≤ t)
    (hint : ∃ U : Set (Fin 4 → ℂ), U ∈ 𝓝 (0 : Fin 4 → ℂ) ∧
      IntegrableOn (fun z =>
        ‖eval z (MvPolynomial.map (algebraMap ℚ ℂ) P13_11)‖ ^ (-2 : ℝ) *
        ‖eval z (MvPolynomial.map (algebraMap ℚ ℂ) Δ13_11)‖ ^ (-2 * t)) U volume) :
    t < 1 / 1716 := by
  let w : Fin 4 → ℕ := ![286, 429, 66, 78]
  have hPne : MvPolynomial.map (algebraMap ℚ ℂ) P13_11 ≠ 0 := fun hz => by
    have := congrArg (weightedOrd w) hz
    rw [weightedOrd_map_rat_complex, weightedOrd_P13_11, weightedOrd_zero] at this
    exact ENat.natCast_ne_top _ this
  have hΔne : MvPolynomial.map (algebraMap ℚ ℂ) Δ13_11 ≠ 0 := fun hz => by
    have := congrArg (weightedOrd w) hz
    rw [weightedOrd_map_rat_complex, weightedOrd_Δ13_11, weightedOrd_zero] at this
    exact ENat.natCast_ne_top _ this
  have h := weighted_pair_integrableNear_bound (by decide) w (by intro i; fin_cases i <;> norm_num [w])
    hPne hΔne ht hint
  rw [weightedOrd_map_rat_complex, weightedOrd_map_rat_complex,
      weightedOrd_P13_11, weightedOrd_Δ13_11, ENat.toNat_natCast, ENat.toNat_natCast] at h
  norm_num [w, Fin.sum_univ_four] at h
  linarith

/-- Direct `localThreshold` upper bound on the ambient 4-space `𝔸⁴_ℂ` for `ΔIIstarI2`. -/
theorem localThreshold_ΔIIstarI2_le_67_div_132 :
    localThreshold (MvPolynomial.map (algebraMap ℚ ℂ) ΔIIstarI2) 0 ≤ ENNReal.ofReal (67 / 132) := by
  let w : Fin 4 → ℕ := ![22, 33, 6, 6]
  have hne : MvPolynomial.map (algebraMap ℚ ℂ) ΔIIstarI2 ≠ 0 := fun hz => by
    have := congrArg (weightedOrd w) hz
    rw [weightedOrd_map_rat_complex, weightedOrd_ΔIIstarI2, weightedOrd_zero] at this
    exact ENat.natCast_ne_top _ this
  have h := localThreshold_le_sum_div_weightedOrd w (by intro i; fin_cases i <;> norm_num [w])
    hne (by rw [weightedOrd_map_rat_complex, weightedOrd_ΔIIstarI2, ENat.toNat_natCast]; norm_num [wOrder])
  rw [weightedOrd_map_rat_complex, weightedOrd_ΔIIstarI2, ENat.toNat_natCast] at h
  convert h using 2
  norm_num [w, wOrder, Fin.sum_univ_four]

/-- Direct `localThreshold` upper bound on the base `𝔸²_ℂ` for the base discriminant
`27 (gIIstarI2Base)²`: `lct_0(𝔸²_ℂ, Δ_base) ≤ 1 / 11`. -/
theorem localThreshold_ΔIIstarI2Base_le_1_div_11 :
    localThreshold (MvPolynomial.map (algebraMap ℚ ℂ) (27 * gIIstarI2Base ^ 2)) 0 ≤
      ENNReal.ofReal (1 / 11) := by
  let w : Fin 2 → ℕ := ![1, 1]
  have hord : weightedOrd w (27 * gIIstarI2Base ^ 2) = (22 : ℕ) := by
    have h27 : (27 : MvPolynomial (Fin 2) ℚ) = C 27 := (map_ofNat C 27).symm
    rw [h27, weightedOrd_mul_eq, weightedOrd_C_of_ne_zero _ (by norm_num),
        zero_add, weightedOrd_pow_eq, weightedOrd_gIIstarI2Base]
    norm_num [wOrder]
  have hne : MvPolynomial.map (algebraMap ℚ ℂ) (27 * gIIstarI2Base ^ 2) ≠ 0 := fun hz => by
    have := congrArg (weightedOrd w) hz
    rw [weightedOrd_map_rat_complex, hord, weightedOrd_zero] at this
    exact ENat.natCast_ne_top _ this
  have h := localThreshold_le_sum_div_weightedOrd w (by intro i; fin_cases i <;> norm_num [w])
    hne (by rw [weightedOrd_map_rat_complex, hord, ENat.toNat_natCast]; norm_num)
  rw [weightedOrd_map_rat_complex, hord, ENat.toNat_natCast] at h
  convert h using 2
  norm_num [w, Fin.sum_univ_two]

end AnalyticBridge

end BirkarProblem6.StringTheory

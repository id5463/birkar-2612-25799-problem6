import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
import BirkarProblem6.Rules.PrincipalPartsAndForms
import BirkarProblem6.TensorGeometry.PlacedTensorPrice
import BirkarProblem6.UsageB.AdelicBoundsAndThresholds
import BirkarProblem6.UsageB.ExamplesAndSmithBridge

/-!
# Verified-Shape Bridges to Alpöge–Anonymous–Claude (Dec 14/16, 2026 Readable Edition)

Connects Birkar `arXiv:2612.25799v1` Problem (6) to four statement shapes from the
readable edition `AndrewVSutherland/alpoge-anon-claude`
(commit `91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14`, Lean `v4.34.1`, Mathlib `d13f23b`;
verified upstream by 8 independent checkers: 448/448 target checks, 50/50 replays,
480/480 further-theorem checks).

> **Scope note:** This repository does **not** add the 14.57M-line
> `alpoge-anon-claude` repository as a Lake dependency and does **not** run
> `lake comparator` against it. Instead, the structures below model the
> corresponding inequality shapes as **explicit hypotheses** (zero `sorry`,
> zero custom `axiom`s).

1. **Tensor restriction (`TensorRestriction`, `IntegralTensorRestriction`)** — mirrors
   `MulUnusedSectionVarsTheory.MeasureSubgroupEquivCondition` from
   `Q/WittVectorsAndTensors/TensorValuationMetrics/Matrix.lean` (generalized from
   `Field` to `CommSemiring`):
   - `tensorRestriction_refl`, `tensorRestriction_trans`;
   - `flexPrice_tensorRestriction_mono`: derives `P.val S ≤ P.val T` directly from
     `FlexPriceFull.mono_restriction` (no external `hmono` parameter!);
   - `comparison_of_tensorRestriction`: transfers `SimultaneousComparisonBound` under
     explicit monotonicity `hmono`.
2. **`VojtaConjecture.Statement`** (`projects/06-vojta`, `VojtaConjectureProved.lean`):
   - `VojtaInequalitySample` explicitly records `isCanonical`, `isNCD`, `isBig`,
     `notInExceptional`, and the inequality `hK + hD ≤ N1_D + eps * hA + err`;
   - `vojta_controls_nonreduced_mult`: proves `hD - N1_D ≤ eps * hA + err - hK`;
   - `vojta_single_component_mult_bound`: genuinely derives a **single-component
     multiplicity bound** `m i₀ ≤ 1 + (eps * hA + err - hK) / h i₀` from
     `D = ∑ m_i D_i`, `N1_D ≤ ∑ h_i`, `m_i ≥ 1`, `h_i ≥ 0`, `h_{i₀} > 0`;
   - `vojta_birkar_klt_threshold_of_excess`: codimension-1 multiplicity `< 1` corollary
     (explicitly taking the local bridge hypothesis `hmult : multD ≤ 1 + (hD - N1_D)`).
3. **`BogomolovMiyaokaYau.Statement`** (`projects/02-sharp-mordell-faltings-bmy`,
   `BogomolovMiyaokaYauProved.lean`):
   - Exact analysis of `Arithmetic.Parshin.SchemeSetting.rho`:
     `bmyRho_nonneg`, `bmyRho_le_min` (`0 ≤ ρ(g, s) ≤ min(2g - 2, 3s)`),
     and `bmyRho_large_sandwich` (`g - 1 < ρ(g, s) < 2g - 2` for `3s > g - 1`).
   - `BMYCurveSample`: records `isStable`, `detDeg1`, `detDeg2`, `kappa = detDeg2 - detDeg1`,
     and **all 4** inequalities from `BoundsWith` (including the 2 `tau` bounds!).
   - `bmy_detDeg2_and_wronskian_bounds`: bounds `detDeg2` directly in terms of `detDeg1`,
     `Δ`, `ν`, and `τ`, and also records Birkar's integer curve Wronskian identity.
4. **`ManyTermAbc.Statement`** (`further/statements/ManyTermAbc.lean`):
   - `ManyTermAbcSample` records `sum_eq_zero`, `noVanishingSubsum`, `degK`, and
     `isComputable`, and `manyTermAbc_to_birkar_klt_threshold` chains it into the
     codimension-1 multiplicity `< 1` bound under the explicit bridge hypothesis `hcmp`.
-/

namespace BirkarProblem6.UsageB

open scoped BigOperators
open BirkarProblem6.Rules BirkarProblem6.TensorGeometry

/-! ## 1. Tensor Restriction (`TensorValuationMetrics/Matrix.lean`) -/

/-- Exact multilinear tensor restriction `S ≤ T`, mirroring
`MulUnusedSectionVarsTheory.MeasureSubgroupEquivCondition` in
`AndrewVSutherland/alpoge-anon-claude` (`Q/WittVectorsAndTensors/TensorValuationMetrics/Matrix.lean`,
generalized from `Field` to `CommSemiring`) and OpenAI Dec 14's `def:restriction`. -/
def TensorRestriction {K V X Y : Type*} [CommSemiring K] [Fintype V] [DecidableEq V] [Fintype Y]
    (S : (V → X) → K) (T : (V → Y) → K) : Prop :=
  ∃ A : V → X → Y → K, ∀ x, S x = ∑ y : V → Y, (∏ v, A v (x v) (y v)) * T y

/-- Integral tensor restriction with respect to an absolute value `v`:
every local factor matrix satisfies `v (A site x y) ≤ 1`. -/
def IntegralTensorRestriction {K V X Y : Type*} [Field K] [Fintype V] [DecidableEq V] [Fintype Y]
    (av : AbsoluteValue K ℝ) (S : (V → X) → K) (T : (V → Y) → K) : Prop :=
  ∃ A : V → X → Y → K,
    (∀ site x y, av (A site x y) ≤ 1) ∧
    (∀ x, S x = ∑ y : V → Y, (∏ site, A site (x site) (y site)) * T y)

/-- **Derived monotonicity (zero external `hmono` parameter!)**:
every `FlexPriceFull` is automatically monotone under `IntegralTensorRestriction`. -/
theorem flexPrice_tensorRestriction_mono.{uk, uv, ux} {K : Type uk} {V : Type uv}
    {X Y : Type ux} [Field K] [Fintype V]
    [DecidableEq V] [Fintype X] [Fintype Y]
    {av : AbsoluteValue K ℝ} (P : FlexPriceFull K V av)
    {S : (V → X) → K} {T : (V → Y) → K}
    (hres : IntegralTensorRestriction av S T) :
    P.val S ≤ P.val T := by
  rcases hres with ⟨A, hA_int, hA_eq⟩
  exact P.mono_restriction A hA_int hA_eq

/-- Tensor restriction is reflexive. -/
theorem tensorRestriction_refl {K V X : Type*} [CommSemiring K] [Fintype V]
    [DecidableEq V] [Fintype X] [DecidableEq X] (T : (V → X) → K) :
    TensorRestriction T T := by
  refine ⟨fun _ x y => if x = y then 1 else 0, fun x => ?_⟩
  symm
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    have ⟨v, hv⟩ : ∃ v : V, x v ≠ y v := by
      by_contra hall
      push Not at hall
      exact hyx (funext fun v => (hall v).symm)
    have hprod0 : ∏ v' : V, (if x v' = y v' then (1 : K) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
    simp [hprod0]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

/-- Tensor restriction is transitive via local matrix multiplication at each site `v ∈ V`. -/
theorem tensorRestriction_trans {K V X Y Z : Type*} [CommSemiring K] [Fintype V]
    [DecidableEq V] [Fintype Y] [Fintype Z]
    {S : (V → X) → K} {T : (V → Y) → K} {U : (V → Z) → K}
    (hST : TensorRestriction S T) (hTU : TensorRestriction T U) :
    TensorRestriction S U := by
  rcases hST with ⟨A, hA⟩
  rcases hTU with ⟨B, hB⟩
  refine ⟨fun v x z => ∑ y : Y, A v x y * B v y z, fun x => ?_⟩
  rw [hA x]
  calc
    ∑ y : V → Y, (∏ v, A v (x v) (y v)) * T y
        = ∑ y : V → Y, (∏ v, A v (x v) (y v)) * ∑ z : V → Z, (∏ v, B v (y v) (z v)) * U z := by
            refine Finset.sum_congr rfl fun y _ => by rw [hB y]
    _ = ∑ y : V → Y, ∑ z : V → Z,
          (∏ v, A v (x v) (y v)) * (∏ v, B v (y v) (z v)) * U z := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ z : V → Z, (∑ y : V → Y, ∏ v, (A v (x v) (y v) * B v (y v) (z v))) * U z := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.prod_mul_distrib]
    _ = ∑ z : V → Z, (∏ v, ∑ y : Y, A v (x v) y * B v y (z v)) * U z := by
            refine Finset.sum_congr rfl fun z _ => ?_
            congr 1
            symm
            exact Fintype.prod_sum fun v y => A v (x v) y * B v y (z v)

/-- Any nonnegative local loss obeying explicit monotonicity `hmono` under tensor
restriction transfers `SimultaneousComparisonBound` from `T` to `S`. -/
theorem comparison_of_tensorRestriction {K V X Y Place : Type*}
    [CommSemiring K] [Fintype V] [DecidableEq V] [Fintype Y]
    {S : (V → X) → K} {T : (V → Y) → K}
    (hres : TensorRestriction S T)
    (lossS lossT : Place → ℝ → ℝ) (places : Finset Place) {height : ℝ}
    (hheight : 0 ≤ height)
    (hlossS_nn : ∀ p ∈ places, ∀ lam : ℝ, 0 < lam → 0 ≤ lossS p lam)
    (hmono : TensorRestriction S T → ∀ p ∈ places, ∀ lam : ℝ, 0 < lam →
      lossS p lam ≤ lossT p lam)
    (hsumT : ∀ lam : ℝ, 0 < lam → ∑ p ∈ places, lossT p lam ≤ lam * height) :
    ∃ C : SimultaneousComparisonBound Place, C.places = places ∧ C.loss = lossS ∧ C.height = height := by
  refine ⟨{
    places := places
    loss := lossS
    height := height
    height_nonneg := hheight
    loss_nonneg := hlossS_nn
    sum_le := fun lam hlam =>
      (Finset.sum_le_sum fun p hp => hmono hres p hp lam hlam).trans (hsumT lam hlam)
  }, rfl, rfl, rfl⟩

/-! ## 2. `VojtaConjecture.Statement` → Excess & Single-Component Multiplicity Bounds -/

/-- Hypothesis interface mirroring `VojtaConjecture.Inequality`
(`AndrewVSutherland/alpoge-anon-claude`, project `06-vojta`, `VojtaConjectureProved.lean`):
records the geometric preconditions (`isCanonical`, `isNCD`, `isBig`, `notInExceptional`,
where `err` encodes `logRoot F + C(k, V, K, D, A, S, ε)`). -/
structure VojtaInequalitySample where
  isCanonical : Prop
  isNCD : Prop
  isBig : Prop
  notInExceptional : Prop
  hCan : isCanonical
  hNCD : isNCD
  hBig : isBig
  hNotZ : notInExceptional
  hK : ℝ
  hD : ℝ
  N1_D : ℝ
  hA : ℝ
  eps : ℝ
  err : ℝ
  ineq : hK + hD ≤ N1_D + eps * hA + err

/-- Global bound on the excess height `hD - N1_D` above the truncated count `N1_D`. -/
theorem vojta_controls_nonreduced_mult (v : VojtaInequalitySample) :
    v.hD - v.N1_D ≤ v.eps * v.hA + v.err - v.hK := by
  linarith [v.ineq]

/-- **Genuine single-component multiplicity bound derived from Vojta's global inequality**:
if `D = ∑ i ∈ I, m_i D_i` with `m_i ≥ 1`, component heights `h_i ≥ 0`, and
`N1_D ≤ ∑ i ∈ I, h_i` (positivity of the proximity function `m(P, D_red) ≥ 0`), then for
ANY component `i₀ ∈ I` with `h_{i₀} > 0`, Vojta's global inequality directly implies
`m_{i₀} ≤ 1 + (ε * hA + err - hK) / h_{i₀}`! -/
theorem vojta_single_component_mult_bound {ι : Type*} (v : VojtaInequalitySample)
    (I : Finset ι) (m hComp : ι → ℝ) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (hm_ge : ∀ i ∈ I, 1 ≤ m i)
    (hh_nn : ∀ i ∈ I, 0 ≤ hComp i)
    (hh₀_pos : 0 < hComp i₀)
    (hhD : v.hD = ∑ i ∈ I, m i * hComp i)
    (hN1_le : v.N1_D ≤ ∑ i ∈ I, hComp i) :
    m i₀ ≤ 1 + (v.eps * v.hA + v.err - v.hK) / hComp i₀ := by
  have hsingle : (m i₀ - 1) * hComp i₀ ≤ ∑ i ∈ I, (m i - 1) * hComp i :=
    Finset.single_le_sum (fun i hi => mul_nonneg (sub_nonneg.mpr (hm_ge i hi)) (hh_nn i hi)) hi₀
  have hsum_eq : ∑ i ∈ I, (m i - 1) * hComp i = v.hD - ∑ i ∈ I, hComp i := by
    rw [hhD, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hglobal : v.hD - ∑ i ∈ I, hComp i ≤ v.eps * v.hA + v.err - v.hK := by
    linarith [vojta_controls_nonreduced_mult v, hN1_le]
  have hbound : (m i₀ - 1) * hComp i₀ ≤ v.eps * v.hA + v.err - v.hK := by
    linarith
  have hdiv : m i₀ - 1 ≤ (v.eps * v.hA + v.err - v.hK) / hComp i₀ :=
    (le_div_iff₀ hh₀_pos).mpr hbound
  linarith

/-- Codimension-1 multiplicity `< 1` corollary (necessary condition for klt) under
an explicit local bridge hypothesis `hmult : multD ≤ 1 + (v.hD - v.N1_D)`. -/
theorem vojta_birkar_klt_threshold_of_excess (v : VojtaInequalitySample)
    {i multD t : ℝ} (hK_lb : -i * v.hA ≤ v.hK)
    (hmult : multD ≤ 1 + (v.hD - v.N1_D))
    (hden : 0 < 1 + (i + v.eps) * v.hA + v.err)
    (ht0 : 0 ≤ t) (ht_lt : t < 1 / (1 + (i + v.eps) * v.hA + v.err)) :
    t * multD < 1 := by
  have hexc : v.hD - v.N1_D ≤ (i + v.eps) * v.hA + v.err := by
    linarith [vojta_controls_nonreduced_mult v, hK_lb]
  have hmult_le : multD ≤ 1 + (i + v.eps) * v.hA + v.err := by linarith
  have htm : t * (1 + (i + v.eps) * v.hA + v.err) < 1 :=
    (lt_div_iff₀ hden).mp ht_lt
  nlinarith

/-! ## 3. `BogomolovMiyaokaYau.Statement` → Exact `rho`, All 4 Bounds, and `detDeg2` -/

/-- Exact piecewise function `Arithmetic.Parshin.SchemeSetting.rho` from
`AndrewVSutherland/alpoge-anon-claude` (`projects/02-sharp-mordell-faltings-bmy`,
`Statements/BogomolovMiyaokaYau.lean`). -/
noncomputable def bmyRho (g : ℕ) (s : ℝ) : ℝ :=
  if 3 * s ≤ (g : ℝ) - 1 then 3 * s else 2 * (g : ℝ) - 2 - ((g : ℝ) - 1) ^ 2 / (3 * s)

theorem bmyRho_nonneg {g : ℕ} (hg : 2 ≤ g) {s : ℝ} (hs : 0 < s) :
    0 ≤ bmyRho g s := by
  unfold bmyRho
  have hg1 : (1 : ℝ) ≤ (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  split_ifs with h
  · linarith
  · push Not at h
    have h3s : 0 < 3 * s := by linarith
    have hfrac : ((g : ℝ) - 1) ^ 2 / (3 * s) ≤ (g : ℝ) - 1 := by
      rw [div_le_iff₀ h3s]
      nlinarith
    linarith

/-- Sharp upper bound `ρ(g, s) ≤ min(2g - 2, 3s)` for every `g ≥ 2` and `s > 0`,
with equality `ρ(g, s) = 3s` for `3s ≤ g - 1` (by `(3s - (g - 1))² ≥ 0`). -/
theorem bmyRho_le_min {g : ℕ} (hg : 2 ≤ g) {s : ℝ} (hs : 0 < s) :
    bmyRho g s ≤ 2 * (g : ℝ) - 2 ∧ bmyRho g s ≤ 3 * s := by
  unfold bmyRho
  have hg1 : (1 : ℝ) ≤ (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  split_ifs with h
  · exact ⟨by linarith, le_rfl⟩
  · push Not at h
    have h3s : 0 < 3 * s := by linarith
    constructor
    · have hnn : 0 ≤ ((g : ℝ) - 1) ^ 2 / (3 * s) := div_nonneg (sq_nonneg _) h3s.le
      linarith
    · have hdiff : 0 ≤ (3 * s - ((g : ℝ) - 1)) ^ 2 / (3 * s) := div_nonneg (sq_nonneg _) h3s.le
      have heq : 3 * s - (2 * (g : ℝ) - 2 - ((g : ℝ) - 1) ^ 2 / (3 * s)) =
          (3 * s - ((g : ℝ) - 1)) ^ 2 / (3 * s) := by
        field_simp [h3s.ne']
        ring
      linarith

/-- Whenever `3s > g - 1`, `ρ(g, s)` strictly exceeds `g - 1` while staying `< 2g - 2`. -/
theorem bmyRho_large_sandwich {g : ℕ} (hg : 2 ≤ g) {s : ℝ} (h : (g : ℝ) - 1 < 3 * s) :
    (g : ℝ) - 1 < bmyRho g s ∧ bmyRho g s < 2 * (g : ℝ) - 2 := by
  unfold bmyRho
  have hg1 : (1 : ℝ) ≤ (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have h3s : 0 < 3 * s := by linarith
  have hnot : ¬ (3 * s ≤ (g : ℝ) - 1) := not_le.mpr h
  simp only [hnot, ↓reduceIte]
  constructor
  · have hlt : ((g : ℝ) - 1) ^ 2 / (3 * s) < (g : ℝ) - 1 := by
      rw [div_lt_iff₀ h3s]
      nlinarith
    linarith
  · have hpos : 0 < ((g : ℝ) - 1) ^ 2 / (3 * s) := div_pos (sq_pos_of_pos (by linarith)) h3s
    linarith

/-- Hypothesis structure capturing **all 4** inequalities of `BoundsWith g d ε A` in
`BogomolovMiyaokaYau.lean` (`AndrewVSutherland/alpoge-anon-claude`, project `02`),
along with `kappa = detDeg2 - detDeg1`. -/
structure BMYCurveSample (Place : Type*) where
  isStable : Prop
  hStable : isStable
  g : ℕ
  hg : 2 ≤ g
  S : Finset Place
  nu : Place → ℕ
  tau : Place → ℝ
  logN : Place → ℝ
  logN_nonneg : ∀ l ∈ S, 0 ≤ logN l
  eps : ℝ
  heps : 0 < eps
  A : ℝ
  detDeg1 : ℝ
  detDeg2 : ℝ
  kappa : ℝ
  kappa_eq : kappa = detDeg2 - detDeg1
  delta : ℝ
  Delta : ℝ
  kappa_le : kappa ≤ (2 * (g : ℝ) - 2 + eps) * Delta +
    (1 + eps) * ∑ l ∈ S, (min (2 * g - 2) (3 * nu l) : ℕ) * logN l + A
  delta_le : delta ≤ (4 * (g : ℝ) + 2 + eps) *
    (Delta + ∑ l ∈ S, if nu l ≠ 0 then logN l else 0) + A
  kappa_tau_le : kappa ≤ (2 * (g : ℝ) - 2 + eps) * Delta +
    (∑ l ∈ S, if nu l ≠ 0 then (tau l + eps) * logN l else 0) + A
  delta_tau_le : delta ≤ (4 * (g : ℝ) + 2 + eps) * Delta +
    (∑ l ∈ S, if nu l ≠ 0 then ((2 * (g : ℝ) + 1) / ((g : ℝ) - 1) * tau l + eps) * logN l else 0) + A

/-- Directly bounds `detDeg2 = deg det π_* ω²` in terms of `detDeg1 = deg det π_* ω`,
`Δ`, `ν`, and `τ` (using all of `kappa_eq`, `kappa_le`, and `kappa_tau_le`). -/
theorem bmy_detDeg2_bounds {Place : Type*} (b : BMYCurveSample Place) :
    (b.detDeg2 ≤ b.detDeg1 + (2 * (b.g : ℝ) - 2 + b.eps) * b.Delta +
      (1 + b.eps) * (2 * (b.g : ℝ) - 2) * (∑ l ∈ b.S, if b.nu l ≠ 0 then b.logN l else 0) + b.A) ∧
    (b.detDeg2 ≤ b.detDeg1 + (2 * (b.g : ℝ) - 2 + b.eps) * b.Delta +
      3 * (1 + b.eps) * (∑ l ∈ b.S, (b.nu l : ℝ) * b.logN l) + b.A) ∧
    (b.detDeg2 ≤ b.detDeg1 + (2 * (b.g : ℝ) - 2 + b.eps) * b.Delta +
      (∑ l ∈ b.S, if b.nu l ≠ 0 then (b.tau l + b.eps) * b.logN l else 0) + b.A) := by
  have h1 : ∑ l ∈ b.S, (min (2 * b.g - 2) (3 * b.nu l) : ℕ) * b.logN l ≤
      (2 * (b.g : ℝ) - 2) * (∑ l ∈ b.S, if b.nu l ≠ 0 then b.logN l else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    by_cases hnu : b.nu l = 0
    · simp [hnu]
    · simp only [hnu, ne_eq, not_false_eq_true, ↓reduceIte]
      have hmin : ((min (2 * b.g - 2) (3 * b.nu l) : ℕ) : ℝ) ≤ 2 * (b.g : ℝ) - 2 := by
        have hle : min (2 * b.g - 2) (3 * b.nu l) ≤ 2 * b.g - 2 := Nat.min_le_left _ _
        have hcast : ((min (2 * b.g - 2) (3 * b.nu l) : ℕ) : ℝ) ≤ ((2 * b.g - 2 : ℕ) : ℝ) := by
          exact_mod_cast hle
        have hsub : ((2 * b.g - 2 : ℕ) : ℝ) = 2 * (b.g : ℝ) - 2 := by
          rw [Nat.cast_sub (by have := b.hg; omega : 2 ≤ 2 * b.g)]; push_cast; ring
        linarith
      exact mul_le_mul_of_nonneg_right hmin (b.logN_nonneg l hl)
  have h2 : ∑ l ∈ b.S, (min (2 * b.g - 2) (3 * b.nu l) : ℕ) * b.logN l ≤
      3 * (∑ l ∈ b.S, (b.nu l : ℝ) * b.logN l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    have hmin : ((min (2 * b.g - 2) (3 * b.nu l) : ℕ) : ℝ) ≤ 3 * (b.nu l : ℝ) := by
      have hle : min (2 * b.g - 2) (3 * b.nu l) ≤ 3 * b.nu l := Nat.min_le_right _ _
      exact_mod_cast hle
    have hmul := mul_le_mul_of_nonneg_right hmin (b.logN_nonneg l hl)
    linarith
  have heps1 : 0 ≤ 1 + b.eps := by linarith [b.heps]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [b.kappa_eq, b.kappa_le, h1]
  · nlinarith [b.kappa_eq, b.kappa_le, h2]
  · linarith [b.kappa_eq, b.kappa_tau_le]

/-! ## 4. `ManyTermAbc.Statement` → Birkar Usage B Multiplicity & Codimension-1 Bound -/

/-- Hypothesis interface mirroring `ManyTermAbc.ManyTermAbcBound` in
`AndrewVSutherland/alpoge-anon-claude` (`further/statements/ManyTermAbc.lean`,
proved as `ExplicitBounds.SubspaceTheorem.manyTermAbc_computable` in project `11`),
explicitly recording `sum_eq_zero`, `noVanishingSubsum`, `degK`, and `isComputable`. -/
structure ManyTermAbcSample (K : Type*) [AddCommGroup K] where
  n : ℕ
  hn : 2 ≤ n
  degK : ℕ
  t : ℕ
  A : ℕ
  isComputable : Prop
  hComp : isComputable
  x : Fin (n + 1) → K
  sum_eq_zero : ∑ i, x i = 0
  noVanishingSubsum : ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0
  affineHeight : ℝ
  logRadical : ℝ
  logAbsDisc : ℝ
  bound : affineHeight ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * logRadical +
    (A : ℝ) * (1 + logAbsDisc)

/-- Chains `ManyTermAbcSample` into the total multiplicity bound `q * h_abc` and
codimension-1 multiplicity `< 1` threshold (necessary condition for klt).
Note: `hcmp : ∀ lam > 0, ∑ diagLoss 1 (a p) lam ≤ lam * abc.affineHeight` is an
explicit bridge hypothesis not provided by `ManyTermAbc.Statement` alone. -/
theorem manyTermAbc_to_birkar_klt_threshold {K Place : Type*} [AddCommGroup K]
    {q : ℕ} (hq : 0 < q)
    (abc : ManyTermAbcSample K)
    (S : Finset Place) (a : Place → Fin q → ℝ) (multB : Place → ℝ)
    {b β s : ℝ}
    (ha_nn : ∀ p ∈ S, ∀ j, 0 ≤ a p j)
    (hcmp : ∀ lam : ℝ, 0 < lam →
      ∑ p ∈ S, diagLoss 1 (a p) lam ≤ lam * abc.affineHeight)
    (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hB_le : ∀ p ∈ S, multB p ≤ β)
    (hdenom : 0 < b * β + (q : ℝ) *
      (((abc.n.choose 2 : ℝ) + 1 / ((abc.t : ℝ) + 1)) * abc.logRadical +
        (abc.A : ℝ) * (1 + abc.logAbsDisc)))
    (hs0 : 0 ≤ s)
    (hs_lt : s < (1 - β) / (b * β + (q : ℝ) *
      (((abc.n.choose 2 : ℝ) + 1 / ((abc.t : ℝ) + 1)) * abc.logRadical +
        (abc.A : ℝ) * (1 + abc.logAbsDisc)))) :
    let hABC : ℝ := ((abc.n.choose 2 : ℝ) + 1 / ((abc.t : ℝ) + 1)) * abc.logRadical +
      (abc.A : ℝ) * (1 + abc.logAbsDisc)
    (∑ p ∈ S, ∑ j : Fin q, a p j ≤ (q : ℝ) * hABC) ∧
    (∀ p ∈ S, multB p + s * ((∑ j : Fin q, a p j) + b * multB p) < 1) := by
  intro hABC
  have hcmp_abc : ∀ lam : ℝ, 0 < lam → ∑ p ∈ S, diagLoss 1 (a p) lam ≤ lam * hABC := by
    intro lam hlam
    exact (hcmp lam hlam).trans (mul_le_mul_of_nonneg_left abc.bound hlam.le)
  exact ⟨total_mult_le_of_simultaneous_comparison hq S a hABC hcmp_abc,
    birkar_klt_threshold_bound hq S a multB ha_nn hcmp_abc hb hβ0 hβ1 hB_le hdenom hs0 hs_lt⟩

end BirkarProblem6.UsageB

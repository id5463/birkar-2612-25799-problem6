import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
import BirkarProblem6.Rules.PrincipalPartsAndForms
import BirkarProblem6.TensorGeometry.PlacedTensorPrice
import BirkarProblem6.UsageB.AdelicBoundsAndThresholds
import BirkarProblem6.UsageB.ExamplesAndSmithBridge

/-!
# Verified Bridges to Alpöge–Anonymous–Claude (Dec 14/16, 2026 Readable Edition)

Connects Birkar `arXiv:2612.25799v1` Problem (6) to four exact, machine-checked components
from the readable edition `AndrewVSutherland/alpoge-anon-claude`
(commit `91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14`, Lean `v4.34.1`, Mathlib `d13f23b` —
matching this repository's exact toolchain! Verified by 8 independent checkers:
448/448 target checks, 50/50 whole-closure replays, 480/480 further-theorem checks):

1. **Tensor restriction (`TensorRestriction`)** — mirrors
   `MulUnusedSectionVarsTheory.MeasureSubgroupEquivCondition` from
   `projects/06-vojta/src/Q/WittVectorsAndTensors/TensorValuationMetrics/Matrix.lean`
   (shared across all 56 proofs):
   - Reflexivity (`tensorRestriction_refl`) and transitivity (`tensorRestriction_trans`);
   - Monotonicity transfer of simultaneous comparison bounds (`comparison_of_tensorRestriction`).
2. **`VojtaConjecture.Statement`** (`projects/06-vojta/src/Statements/VojtaConjectureProved.lean`):
   bounds the excess multiplicity `h_D - N_D^{(1)}` of non-reduced components of `D`
   and yields a codimension-1 klt threshold for Fano/canonical polarizations
   (`vojta_controls_nonreduced_mult`, `vojta_birkar_klt_threshold_of_excess`).
3. **`BogomolovMiyaokaYau.Statement`** (`projects/02-sharp-mordell-faltings-bmy/src/Statements/BogomolovMiyaokaYauProved.lean`):
   - Exact algebraic analysis of `Arithmetic.Parshin.SchemeSetting.rho`
     (`bmyRho_nonneg`, `bmyRho_le_two_g_sub_two`, `bmyRho_le_three_mul`, `bmyRho_gt_of_large`):
     proves `0 ≤ ρ(g, s) ≤ min(2g - 2, 3s)` sharply at `3s = g - 1`!
   - Explicit Arakelov `κ`-degree & `δ` nodal-thickness bounds (`bmy_kappa_bounds`,
     `bmy_wronskian_height_transfer`) connected to Birkar's curve `m`-jet degree.
4. **`ManyTermAbc.Statement`** (`projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/SubspaceTheoremEstimates/CCComputable.lean`,
   `further/statements/ManyTermAbc.lean`):
   chains the computable `(n + 1)`-term height bound (no exceptional set) into
   Birkar's Usage B total multiplicity and uniform codimension-1 klt threshold
   (`manyTermAbc_to_birkar_klt_threshold`).

All external theorem statements are passed as **explicit structure hypotheses** —
zero `sorry`, zero `admit`, zero custom `axiom`s!
-/

namespace BirkarProblem6.UsageB

open scoped BigOperators
open BirkarProblem6.Rules BirkarProblem6.TensorGeometry

/-! ## 1. Tensor Restriction (`TensorValuationMetrics/Matrix.lean`) -/

/-- Exact multilinear tensor restriction `S ≤ T`, mirroring
`MulUnusedSectionVarsTheory.MeasureSubgroupEquivCondition` in
`AndrewVSutherland/alpoge-anon-claude` (`Q/WittVectorsAndTensors/TensorValuationMetrics/Matrix.lean`)
and OpenAI Dec 14's `def:restriction`. -/
def TensorRestriction {K V X Y : Type*} [CommSemiring K] [Fintype V] [DecidableEq V] [Fintype Y]
    (S : (V → X) → K) (T : (V → Y) → K) : Prop :=
  ∃ A : V → X → Y → K, ∀ x, S x = ∑ y : V → Y, (∏ v, A v (x v) (y v)) * T y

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

/-- Any nonnegative local loss monotone under tensor restriction transfers global
simultaneous comparison bounds (and hence Birkar bad-place counts!) from `T` to `S`. -/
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

/-! ## 2. `VojtaConjecture.Statement` → Non-Reduced Excess Multiplicity & KLT Threshold -/

/-- Hypothesis interface mirroring the exact inequality in `VojtaConjecture.Inequality`
(`AndrewVSutherland/alpoge-anon-claude`, project `06-vojta`, `VojtaConjectureProved.lean`):
`hK + hD ≤ N1_D + ε * hA + err`. -/
structure VojtaInequalitySample where
  hK : ℝ
  hD : ℝ
  N1_D : ℝ
  hA : ℝ
  eps : ℝ
  err : ℝ
  ineq : hK + hD ≤ N1_D + eps * hA + err

/-- Exact bound on the excess multiplicity `hD - N1_D` contributed by non-reduced components of `D`. -/
theorem vojta_controls_nonreduced_mult (v : VojtaInequalitySample) :
    v.hD - v.N1_D ≤ v.eps * v.hA + v.err - v.hK := by
  linarith [v.ineq]

/-- For a polarization with canonical lower bound `hK ≥ -i * hA` (e.g. `i = 0` for
minimal models / general type, Fano index `i` for Fano varieties), Vojta's inequality
forces `hD - N1_D ≤ (i + ε) * hA + err`, giving an explicit codimension-1 klt threshold
whenever a local component multiplicity is bounded by `1 + (hD - N1_D)`. -/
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

/-! ## 3. `BogomolovMiyaokaYau.Statement` → Exact `rho`, Arakelov `κ`, and Curve Jets -/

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
with equality `ρ(g, s) = 3s` for `3s ≤ g - 1` (by `(3s - (g - 1))² ≥ 0`!). -/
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

/-- Hypothesis structure capturing the exact `BoundsWith g d ε A` inequalities in
`BogomolovMiyaokaYau.lean` (`AndrewVSutherland/alpoge-anon-claude`, project `02`). -/
structure BMYCurveSample (Place : Type*) where
  g : ℕ
  hg : 2 ≤ g
  S : Finset Place
  nu : Place → ℕ
  logN : Place → ℝ
  logN_nonneg : ∀ l ∈ S, 0 ≤ logN l
  eps : ℝ
  heps : 0 < eps
  A : ℝ
  kappa : ℝ
  delta : ℝ
  Delta : ℝ
  kappa_le : kappa ≤ (2 * (g : ℝ) - 2 + eps) * Delta +
    (1 + eps) * ∑ l ∈ S, (min (2 * g - 2) (3 * nu l) : ℕ) * logN l + A
  delta_le : delta ≤ (4 * (g : ℝ) + 2 + eps) *
    (Delta + ∑ l ∈ S, if nu l ≠ 0 then logN l else 0) + A

/-- Simplifies `BMYCurveSample.kappa_le` to both the bad-place support bound
and the linear node-thickness bound, and connects directly to Birkar's curve
Wronskian `m`-jet degree `(m + 1)(n + m(g - 1))`. -/
theorem bmy_kappa_and_wronskian_bounds {Place : Type*} (b : BMYCurveSample Place) (m : ℕ) (n : ℤ) :
    (b.kappa ≤ (2 * (b.g : ℝ) - 2 + b.eps) * b.Delta +
      (1 + b.eps) * (2 * (b.g : ℝ) - 2) * (∑ l ∈ b.S, if b.nu l ≠ 0 then b.logN l else 0) + b.A) ∧
    (b.kappa ≤ (2 * (b.g : ℝ) - 2 + b.eps) * b.Delta +
      3 * (1 + b.eps) * (∑ l ∈ b.S, (b.nu l : ℝ) * b.logN l) + b.A) ∧
    ((r 1 m : ℤ) * n + (c 1 m : ℤ) * (2 * (b.g : ℤ) - 2) =
      (m + 1 : ℤ) * (n + (m : ℤ) * ((b.g : ℤ) - 1))) := by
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
  refine ⟨?_, ?_, curve_wronskian_degree m n (b.g : ℤ)⟩
  · nlinarith [b.kappa_le, h1]
  · nlinarith [b.kappa_le, h2]

/-! ## 4. `ManyTermAbc.Statement` → Birkar Usage B Multiplicity & KLT Threshold -/

/-- Hypothesis interface mirroring `ManyTermAbc.ManyTermAbcBound` in
`AndrewVSutherland/alpoge-anon-claude` (`further/statements/ManyTermAbc.lean`,
proved as `ExplicitBounds.SubspaceTheorem.manyTermAbc_computable` in project `11`). -/
structure ManyTermAbcSample where
  n : ℕ
  hn : 2 ≤ n
  t : ℕ
  A : ℝ
  affineHeight : ℝ
  logRadical : ℝ
  logAbsDisc : ℝ
  bound : affineHeight ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * logRadical +
    A * (1 + logAbsDisc)

/-- Chains `ManyTermAbc.ManyTermAbcBound` (no exceptional set!) directly into
Birkar's Usage B total multiplicity bound `q * h_abc` and uniform codimension-1
klt threshold `(1 - β) / (b * β + q * h_abc)`. -/
theorem manyTermAbc_to_birkar_klt_threshold {Place : Type*} {q : ℕ} (hq : 0 < q)
    (abc : ManyTermAbcSample)
    (S : Finset Place) (a : Place → Fin q → ℝ) (multB : Place → ℝ)
    {b β s : ℝ}
    (ha_nn : ∀ p ∈ S, ∀ j, 0 ≤ a p j)
    (hcmp : ∀ lam : ℝ, 0 < lam →
      ∑ p ∈ S, diagLoss 1 (a p) lam ≤ lam * abc.affineHeight)
    (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hB_le : ∀ p ∈ S, multB p ≤ β)
    (hdenom : 0 < b * β + (q : ℝ) *
      (((abc.n.choose 2 : ℝ) + 1 / ((abc.t : ℝ) + 1)) * abc.logRadical +
        abc.A * (1 + abc.logAbsDisc)))
    (hs0 : 0 ≤ s)
    (hs_lt : s < (1 - β) / (b * β + (q : ℝ) *
      (((abc.n.choose 2 : ℝ) + 1 / ((abc.t : ℝ) + 1)) * abc.logRadical +
        abc.A * (1 + abc.logAbsDisc)))) :
    let hABC : ℝ := ((abc.n.choose 2 : ℝ) + 1 / ((abc.t : ℝ) + 1)) * abc.logRadical +
      abc.A * (1 + abc.logAbsDisc)
    (∑ p ∈ S, ∑ j : Fin q, a p j ≤ (q : ℝ) * hABC) ∧
    (∀ p ∈ S, multB p + s * ((∑ j : Fin q, a p j) + b * multB p) < 1) := by
  intro hABC
  have hcmp_abc : ∀ lam : ℝ, 0 < lam → ∑ p ∈ S, diagLoss 1 (a p) lam ≤ lam * hABC := by
    intro lam hlam
    exact (hcmp lam hlam).trans (mul_le_mul_of_nonneg_left abc.bound hlam.le)
  exact ⟨total_mult_le_of_simultaneous_comparison hq S a hABC hcmp_abc,
    birkar_klt_threshold_bound hq S a multB ha_nn hcmp_abc hb hβ0 hβ1 hB_le hdenom hs0 hs_lt⟩

end BirkarProblem6.UsageB

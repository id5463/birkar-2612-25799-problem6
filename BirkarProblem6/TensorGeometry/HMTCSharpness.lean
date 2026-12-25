import Mathlib
import BirkarProblem6.TensorGeometry.PlacedTensorPrice
import BirkarProblem6.TensorGeometry.GeneralHMTCBridge
import BirkarProblem6.TensorGeometry.Codim2WeightedPrice

/-!
# Sharpness of the Abstract HMTC Extremal Threshold and Concrete Weierstrass Slack

Unconditionally proves that the abstract codimension-1 threshold
`t₀ = (1 - β) / (b * β + q * H₀)` and bad-place cardinality bound `bad.card ≤ q * H₀`
in `GeneralHMTCBridge.uniform_family_codim1_klt_threshold` are **exactly sharp** on the
`PriceInput` interface (even for single-member, single-place families `Unit, Unit` and
every positive site width `w > 0`), and contrasts them honestly with the concrete
presentation slack for Weierstrass Sylvester matrices.

Main proved results (zero `sorry`, zero custom axioms):
1. `diagLoss_const` & `diagLoss_const_sum`:
   for any `q > 0`, `w > 0`, `c : ℝ`, and `lam : ℝ`,
   `diagLoss w (fun _ : Fin q => c) lam = lam * c`.
2. `extremalPriceInput` & `hmtc_threshold_extremal_witness`:
   explicit `PriceInput Unit Unit q` witness attaining `diagLoss` equality for all
   `lam > 0`, `multB () () + t₀ * ((∑ j, P.exp () () j) + b * multB () ()) = 1`,
   and failing strict `< 1` for every `t ≥ t₀`.
3. `hmtc_threshold_sharp_iff`, `hmtc_threshold_isLUB_and_sSup`, &
   `hmtc_lc_threshold_isGreatest`:
   exact `iff`, `Set.Ico`, `IsLUB`, `sSup`, and `IsGreatest` characterizations of `t₀`
   on `PriceInput Unit Unit q` (with the forward direction holding for arbitrary
   `Family Place : Type*` via `uniform_family_codim1_klt_threshold`).
4. `badPlaceExtremalPriceInput`, `bad_place_bound_sharp`,
   `badPlaceIntegralPriceInput`, & `bad_place_bound_sharp_integral`:
   exact sharpness of `bad.card ≤ q * H₀` for every `q > 0`, `w > 0`, and `N : ℕ`
   (`H₀ = N / q`), both with uniform exponents `1 / q` (exact `diagLoss` equality for
   all `lam > 0`) and with `{0, 1}`-valued integral exponents (via Jensen).
5. `weierstrass_iiStar_sylvester_nonsharp`,
   `weierstrass_bounded_family_diag_vs_sylvester_slack`, &
   `weierstrass_sylvester_vs_disc_asymptotic_ratio`:
   honest non-sharpness / presentation-slack theorems for concrete Weierstrass
   Sylvester matrices:
   - at `r = 2, m ≥ 1`, `H_entry = 36m + 30` gives `1 / (180m + 150) = (2/5) · 1 / (72m + 60)`
     (ratio `5/2`), strictly below the exact codim-2 threshold `1 / (72m + 60)`;
   - for bounded short Weierstrass cubics `|f|, |g| ≤ M` (`M ≥ 1`),
     `4 M³ + 27 M² ≤ 31 M³`, `log |Δ| ≤ 3 log M + log 31 < 5 · log (sqrt (29 + 7 M²))`,
     so the `q = 5` Sylvester bound is strictly more conservative than the `q = 1`
     diagonal `Δ` bound, with asymptotic ratio `5 / 3` as `M → +∞`.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.TensorGeometry

open scoped BigOperators
open Filter Topology
open BirkarProblem6.StringTheory
open BirkarProblem6.UsageB

/-! ## §1. Exact Constant-Exponent `diagLoss` Identity -/

/-- For a constant exponent vector `fun _ : Fin q => c`, `diagLoss` is strictly linear
in `lam` and independent of the width `w > 0` and rank `q > 0`:
`diagLoss w (fun _ : Fin q => c) lam = lam * c`. -/
theorem diagLoss_const {q : ℕ} (hq : 0 < q) {w : ℝ} (hw : 0 < w) (c lam : ℝ) :
    diagLoss w (fun _ : Fin q => c) lam = lam * c := by
  unfold diagLoss
  have h : softR w (fun _ : Fin q => -lam * c) = -lam * c + w * Real.log q :=
    softR_const hq hw (-lam * c)
  change w * Real.log q - softR w (fun _ : Fin q => -lam * c) = lam * c
  rw [h]
  ring

/-- Summed version of `diagLoss_const` over any finite set of places `S`. -/
theorem diagLoss_const_sum {Place : Type*} {q : ℕ} (hq : 0 < q) {w : ℝ} (hw : 0 < w)
    (S : Finset Place) (c lam : ℝ) :
    ∑ _p ∈ S, diagLoss w (fun _ : Fin q => c) lam = lam * ((S.card : ℝ) * c) := by
  simp only [diagLoss_const hq hw c lam, Finset.sum_const, nsmul_eq_mul]
  ring

/-! ## §2. Exact Sharpness of `t₀ = (1 - β) / (b * β + q * H₀)` on `PriceInput` -/

/-- Explicit single-member, single-place extremal `PriceInput Unit Unit q` witness
with constant exponent `H₀`, height `H₀`, and positive width `w`. -/
def extremalPriceInput {q : ℕ} (hq : 0 < q) {w H₀ : ℝ} (hw : 0 < w) (hH₀ : 0 ≤ H₀) :
    PriceInput Unit Unit q where
  places := fun _ => {()}
  exp := fun _ _ _ => H₀
  exp_nonneg := fun _ _ _ _ => hH₀
  height := fun _ => H₀
  height_nonneg := fun _ => hH₀
  width := w
  width_pos := hw
  comparison := fun _ lam _ => by
    simp only [Finset.sum_singleton, diagLoss_const hq hw H₀ lam, le_refl]

/-- **Extremal witness theorem for `uniform_family_codim1_klt_threshold`**:
for every `q > 0`, `w > 0`, `H₀ ≥ 0`, `b ≥ 0`, `β ∈ [0, 1)` with `b * β + q * H₀ > 0`,
`extremalPriceInput hq hw hH₀` with `multB () () = β` satisfies:
- `UniformFamilyHeightBound P H₀`,
- exact comparison equality `∑ p ∈ P.places (), diagLoss P.width (P.exp () p) lam = lam * P.height ()`
  for every `lam > 0`,
- exact boundary equality `multB () () + t₀ * ((∑ j, P.exp () () j) + b * multB () ()) = 1`
  at `t₀ = (1 - β) / (b * β + q * H₀)`, and
- failure of strict `< 1` for every `t ≥ t₀`. -/
theorem hmtc_threshold_extremal_witness {q : ℕ} (hq : 0 < q)
    {w H₀ b β : ℝ} (hw : 0 < w) (hH₀ : 0 ≤ H₀)
    (_hb : 0 ≤ b) (_hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hdenom : 0 < b * β + (q : ℝ) * H₀) :
    let P : PriceInput Unit Unit q := extremalPriceInput hq hw hH₀
    let multB : Unit → Unit → ℝ := fun _ _ => β
    let t₀ : ℝ := (1 - β) / (b * β + (q : ℝ) * H₀)
    P.places () = {()} ∧
    (∀ j : Fin q, P.exp () () j = H₀) ∧
    P.height () = H₀ ∧
    P.width = w ∧
    multB () () = β ∧
    0 < t₀ ∧
    UniformFamilyHeightBound P H₀ ∧
    (∀ x p, p ∈ P.places x → multB x p ≤ β) ∧
    (∀ lam : ℝ, 0 < lam →
      ∑ p ∈ P.places (), diagLoss P.width (P.exp () p) lam = lam * P.height ()) ∧
    multB () () + t₀ * ((∑ j : Fin q, P.exp () () j) + b * multB () ()) = 1 ∧
    (∀ t : ℝ, t₀ ≤ t →
      ¬ (multB () () + t * ((∑ j : Fin q, P.exp () () j) + b * multB () ()) < 1)) := by
  intro P multB t₀
  have ht₀_pos : 0 < t₀ := div_pos (sub_pos.mpr hβ1) hdenom
  have hsum_exp : ∑ j : Fin q, P.exp () () j = (q : ℝ) * H₀ := by
    simp only [P, extremalPriceInput, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have heq_one : multB () () + t₀ * ((∑ j : Fin q, P.exp () () j) + b * multB () ()) = 1 := by
    rw [hsum_exp]
    dsimp only [multB, t₀]
    have hdenom' : β * b + (q : ℝ) * H₀ ≠ 0 := by linarith
    field_simp [hdenom']
    ring
  refine ⟨rfl, fun _ => rfl, rfl, rfl, rfl, ht₀_pos, ⟨hH₀, fun _ => le_rfl⟩,
    fun _ _ _ => le_rfl, ?_, heq_one, ?_⟩
  · intro lam _
    simp only [P, extremalPriceInput, Finset.sum_singleton, diagLoss_const hq hw H₀ lam]
  · intro t ht
    rw [hsum_exp]
    change ¬ (β + t * ((q : ℝ) * H₀ + b * β) < 1)
    rw [add_comm ((q : ℝ) * H₀) (b * β)]
    have hmul : (1 - β) ≤ t * (b * β + (q : ℝ) * H₀) := (div_le_iff₀ hdenom).mp ht
    linarith

/-! ## §3. Exact `iff`, `IsLUB`, `sSup`, and `IsGreatest` Characterizations -/

/-- **Exact sharpness characterization of `t₀` on the abstract `PriceInput` interface**:
for any `t ≥ 0`, `t < (1 - β) / (b * β + q * H₀)` holds if and only if every
`PriceInput Unit Unit q` with `UniformFamilyHeightBound P H₀` and every `multB ≤ β`
satisfies the strict codimension-1 inequality `< 1`.

Note: the forward direction holds for arbitrary `Family Place : Type*` by
`uniform_family_codim1_klt_threshold`, so `Unit, Unit` already achieves the exact
infimum of valid upper thresholds. -/
theorem hmtc_threshold_sharp_iff {q : ℕ} (hq : 0 < q)
    {H₀ b β t : ℝ} (hH₀ : 0 ≤ H₀) (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hdenom : 0 < b * β + (q : ℝ) * H₀) (ht0 : 0 ≤ t) :
    t < (1 - β) / (b * β + (q : ℝ) * H₀) ↔
      ∀ (P : PriceInput Unit Unit q) (multB : Unit → Unit → ℝ),
        UniformFamilyHeightBound P H₀ →
        (∀ x p, p ∈ P.places x → multB x p ≤ β) →
        ∀ x, ∀ p ∈ P.places x,
          multB x p + t * ((∑ j : Fin q, P.exp x p j) + b * multB x p) < 1 := by
  constructor
  · intro ht_lt P multB hU hB_le x p hp
    obtain ⟨t₀, ht₀_eq, _ht₀_pos, hbound, _hbad⟩ :=
      uniform_family_codim1_klt_threshold hq P hU hb hβ0 hβ1 hdenom multB hB_le
    exact hbound x p hp t ht0 (by rwa [ht₀_eq])
  · intro hall
    by_contra hnot
    push Not at hnot
    let P : PriceInput Unit Unit q := extremalPriceInput hq zero_lt_one hH₀
    let multB : Unit → Unit → ℝ := fun _ _ => β
    have hU : UniformFamilyHeightBound P H₀ := ⟨hH₀, fun _ => le_rfl⟩
    have hB : ∀ x p, p ∈ P.places x → multB x p ≤ β := fun _ _ _ => le_rfl
    have hp : () ∈ P.places () := Finset.mem_singleton_self ()
    have hlt := hall P multB hU hB () () hp
    have hsum : ∑ j : Fin q, P.exp () () j = (q : ℝ) * H₀ := by
      simp only [P, extremalPriceInput, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum] at hlt
    change β + t * ((q : ℝ) * H₀ + b * β) < 1 at hlt
    rw [add_comm ((q : ℝ) * H₀) (b * β)] at hlt
    have hmul : (1 - β) ≤ t * (b * β + (q : ℝ) * H₀) := (div_le_iff₀ hdenom).mp hnot
    linarith

/-- The set of all `t ≥ 0` universally enforcing `< 1` over `PriceInput Unit Unit q`
with `UniformFamilyHeightBound P H₀` and `multB ≤ β` equals `Set.Ico 0 t₀`, has
`IsLUB S t₀`, and satisfies `sSup S = t₀`. -/
theorem hmtc_threshold_isLUB_and_sSup {q : ℕ} (hq : 0 < q)
    {H₀ b β : ℝ} (hH₀ : 0 ≤ H₀) (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hdenom : 0 < b * β + (q : ℝ) * H₀) :
    let S : Set ℝ :=
      {t : ℝ | 0 ≤ t ∧
        ∀ (P : PriceInput Unit Unit q) (multB : Unit → Unit → ℝ),
          UniformFamilyHeightBound P H₀ →
          (∀ x p, p ∈ P.places x → multB x p ≤ β) →
          ∀ x, ∀ p ∈ P.places x,
            multB x p + t * ((∑ j : Fin q, P.exp x p j) + b * multB x p) < 1}
    let t₀ : ℝ := (1 - β) / (b * β + (q : ℝ) * H₀)
    S = Set.Ico 0 t₀ ∧ IsLUB S t₀ ∧ sSup S = t₀ := by
  intro S t₀
  have ht₀_pos : 0 < t₀ := div_pos (sub_pos.mpr hβ1) hdenom
  have hS_eq : S = Set.Ico 0 t₀ := by
    ext t
    constructor
    · rintro ⟨ht0, hall⟩
      exact ⟨ht0, (hmtc_threshold_sharp_iff hq hH₀ hb hβ0 hβ1 hdenom ht0).mpr hall⟩
    · rintro ⟨ht0, hlt⟩
      exact ⟨ht0, (hmtc_threshold_sharp_iff hq hH₀ hb hβ0 hβ1 hdenom ht0).mp hlt⟩
  have hLUB : IsLUB S t₀ := by
    refine ⟨?_, ?_⟩
    · intro t ht
      rw [hS_eq] at ht
      exact ht.2.le
    · intro u hu
      by_contra hlt
      push Not at hlt
      let t : ℝ := max 0 ((u + t₀) / 2)
      have ht_mem : t ∈ S := by
        rw [hS_eq]
        exact ⟨le_max_left _ _, max_lt ht₀_pos (by linarith)⟩
      have ht_le_u : t ≤ u := hu ht_mem
      have hu_lt_t : u < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      linarith
  have hSup : sSup S = t₀ := by
    have hne : S.Nonempty := ⟨0, by rw [hS_eq]; exact ⟨le_rfl, ht₀_pos⟩⟩
    have hbdd : BddAbove S := ⟨t₀, hLUB.1⟩
    exact le_antisymm (csSup_le hne hLUB.1) (hLUB.2 fun t ht => le_csSup hbdd ht)
  exact ⟨hS_eq, hLUB, hSup⟩

/-- Closed (`≤ 1`, codimension-1 lc) counterpart: the set of all `t ≥ 0` universally
enforcing `≤ 1` over `PriceInput Unit Unit q` with `UniformFamilyHeightBound P H₀`
and `multB ≤ β` equals `Set.Icc 0 t₀`, has `IsGreatest S t₀`, and satisfies `sSup S = t₀`. -/
theorem hmtc_lc_threshold_isGreatest {q : ℕ} (hq : 0 < q)
    {H₀ b β : ℝ} (hH₀ : 0 ≤ H₀) (hb : 0 ≤ b) (_hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hdenom : 0 < b * β + (q : ℝ) * H₀) :
    let S : Set ℝ :=
      {t : ℝ | 0 ≤ t ∧
        ∀ (P : PriceInput Unit Unit q) (multB : Unit → Unit → ℝ),
          UniformFamilyHeightBound P H₀ →
          (∀ x p, p ∈ P.places x → multB x p ≤ β) →
          ∀ x, ∀ p ∈ P.places x,
            multB x p + t * ((∑ j : Fin q, P.exp x p j) + b * multB x p) ≤ 1}
    let t₀ : ℝ := (1 - β) / (b * β + (q : ℝ) * H₀)
    S = Set.Icc 0 t₀ ∧ IsGreatest S t₀ ∧ sSup S = t₀ := by
  intro S t₀
  have ht₀_pos : 0 < t₀ := div_pos (sub_pos.mpr hβ1) hdenom
  have hvalid : ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → t ∈ S := by
    intro t ht0 ht_le
    refine ⟨ht0, fun P multB hU hB_le x p hp => ?_⟩
    have htot : ∑ p' ∈ P.places x, ∑ j : Fin q, P.exp x p' j ≤ (q : ℝ) * H₀ :=
      total_mult_le_of_width_comparison hq P.width_pos (P.places x) (P.exp x) H₀
        fun lam hlam => (P.comparison x lam hlam).trans (mul_le_mul_of_nonneg_left (hU.2 x) hlam.le)
    have hD_le : ∑ j : Fin q, P.exp x p j ≤ (q : ℝ) * H₀ :=
      (Finset.single_le_sum
        (fun p' hp' => Finset.sum_nonneg fun j _ => P.exp_nonneg x p' hp' j) hp).trans htot
    have hBp : multB x p ≤ β := hB_le x p hp
    have htb : 0 ≤ t * b := mul_nonneg ht0 hb
    have hstep : multB x p + t * ((∑ j : Fin q, P.exp x p j) + b * multB x p) ≤
        β + t * (b * β + (q : ℝ) * H₀) := by nlinarith
    have hmul : t * (b * β + (q : ℝ) * H₀) ≤ 1 - β := (le_div_iff₀ hdenom).mp ht_le
    linarith
  have hle_of_mem : ∀ t ∈ S, t ≤ t₀ := by
    rintro t ⟨_, hall⟩
    let P : PriceInput Unit Unit q := extremalPriceInput hq zero_lt_one hH₀
    let multB : Unit → Unit → ℝ := fun _ _ => β
    have hU : UniformFamilyHeightBound P H₀ := ⟨hH₀, fun _ => le_rfl⟩
    have hB : ∀ x p, p ∈ P.places x → multB x p ≤ β := fun _ _ _ => le_rfl
    have hle := hall P multB hU hB () () (Finset.mem_singleton_self ())
    have hsum : ∑ j : Fin q, P.exp () () j = (q : ℝ) * H₀ := by
      simp only [P, extremalPriceInput, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum] at hle
    change β + t * ((q : ℝ) * H₀ + b * β) ≤ 1 at hle
    rw [add_comm ((q : ℝ) * H₀) (b * β)] at hle
    exact (le_div_iff₀ hdenom).mpr (by linarith)
  have hS_eq : S = Set.Icc 0 t₀ := by
    ext t
    exact ⟨fun ht => ⟨ht.1, hle_of_mem t ht⟩, fun ⟨ht0, ht_le⟩ => hvalid t ht0 ht_le⟩
  have hG : IsGreatest S t₀ := ⟨hvalid t₀ ht₀_pos.le le_rfl, hle_of_mem⟩
  have hSup : sSup S = t₀ := le_antisymm (csSup_le ⟨t₀, hG.1⟩ hG.2) (le_csSup ⟨t₀, hG.2⟩ hG.1)
  exact ⟨hS_eq, hG, hSup⟩

/-! ## §4. Exact Sharpness of the Bad-Place Cardinality Bound `bad.card ≤ q * H₀` -/

/-- Explicit `PriceInput Unit (Fin N) q` witness attaining `bad.card = N = q * H₀`
with constant exponent `1 / q` at every place `p : Fin N` and height `H₀ = N / q`.
Achieves exact `diagLoss` equality for every `lam > 0`. -/
def badPlaceExtremalPriceInput {q : ℕ} (hq : 0 < q) (N : ℕ) {w : ℝ} (hw : 0 < w) :
    PriceInput Unit (Fin N) q where
  places := fun _ => Finset.univ
  exp := fun _ _ _ => 1 / (q : ℝ)
  exp_nonneg := fun _ _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg q)
  height := fun _ => (N : ℝ) / (q : ℝ)
  height_nonneg := fun _ => div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg q)
  width := w
  width_pos := hw
  comparison := fun _ lam _ => by
    rw [diagLoss_const_sum hq hw Finset.univ (1 / (q : ℝ)) lam]
    simp only [Finset.card_univ, Fintype.card_fin, mul_one_div, le_refl]

/-- **Exact sharpness of `bad.card ≤ q * H₀`**:
for every `q > 0`, `N : ℕ`, and `w > 0`, setting `H₀ = (N : ℝ) / q` gives a
`PriceInput Unit (Fin N) q` with `UniformFamilyHeightBound P H₀`, exact comparison
equality `∑ p : Fin N, diagLoss w (exp () p) lam = ∑ p : Fin N, lam * (1 / q) = lam * (N / q)`
for every `lam > 0`, and exact bad-place cardinality `bad.card = N` with `(N : ℝ) = q * H₀`. -/
theorem bad_place_bound_sharp {q : ℕ} (hq : 0 < q) (N : ℕ) {w : ℝ} (hw : 0 < w) :
    let H₀ : ℝ := (N : ℝ) / (q : ℝ)
    let P : PriceInput Unit (Fin N) q := badPlaceExtremalPriceInput hq N hw
    P.places () = Finset.univ ∧
    (∀ p : Fin N, ∀ j : Fin q, P.exp () p j = 1 / (q : ℝ)) ∧
    (∀ p : Fin N, ∑ j : Fin q, P.exp () p j = 1) ∧
    P.height () = H₀ ∧
    P.width = w ∧
    UniformFamilyHeightBound P H₀ ∧
    (∀ lam : ℝ, 0 < lam →
      ∑ p ∈ P.places (), diagLoss P.width (P.exp () p) lam =
        ∑ _p : Fin N, lam * (1 / (q : ℝ)) ∧
      ∑ p ∈ P.places (), diagLoss P.width (P.exp () p) lam = lam * P.height ()) ∧
    ((P.places ()).filter fun p => (1 : ℝ) ≤ ∑ j : Fin q, P.exp () p j).card = N ∧
    ((((P.places ()).filter fun p => (1 : ℝ) ≤ ∑ j : Fin q, P.exp () p j).card : ℝ) =
      (q : ℝ) * H₀) := by
  intro H₀ P
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsum_exp : ∀ p : Fin N, ∑ j : Fin q, P.exp () p j = 1 := by
    intro p
    simp only [P, badPlaceExtremalPriceInput, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hq_pos.ne']
  have hfilt : ((P.places ()).filter fun p => (1 : ℝ) ≤ ∑ j : Fin q, P.exp () p j) =
      Finset.univ := by
    apply Finset.filter_true_of_mem
    intro p _
    rw [hsum_exp p]
  have hcard : ((P.places ()).filter fun p => (1 : ℝ) ≤ ∑ j : Fin q, P.exp () p j).card = N := by
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hcardR :
      (((P.places ()).filter fun p => (1 : ℝ) ≤ ∑ j : Fin q, P.exp () p j).card : ℝ) =
        (q : ℝ) * H₀ := by
    rw [hcard]
    dsimp only [H₀]
    field_simp [hq_pos.ne']
  refine ⟨rfl, fun _ _ => rfl, hsum_exp, rfl, rfl,
    ⟨div_nonneg (Nat.cast_nonneg N) hq_pos.le, fun _ => le_rfl⟩, ?_, hcard, hcardR⟩
  intro lam _
  constructor
  · exact Finset.sum_congr rfl fun _ _ => diagLoss_const hq hw (1 / (q : ℝ)) lam
  · dsimp only [P, badPlaceExtremalPriceInput]
    rw [diagLoss_const_sum hq hw Finset.univ (1 / (q : ℝ)) lam]
    simp only [Finset.card_univ, Fintype.card_fin, mul_one_div]

/-- Integral (`{0, 1}`-valued) exponent witness attaining `bad.card = N = q * H₀`
via Jensen's inequality (`diagLoss_le_mean_mul_lam`). -/
def badPlaceIntegralPriceInput {q : ℕ} (hq : 0 < q) (N : ℕ) {w : ℝ} (hw : 0 < w) :
    PriceInput Unit (Fin N) q where
  places := fun _ => Finset.univ
  exp := fun _ _ j => if j.val = 0 then 1 else 0
  exp_nonneg := fun _ _ _ j => by by_cases h : j.val = 0 <;> simp [h]
  height := fun _ => (N : ℝ) / (q : ℝ)
  height_nonneg := fun _ => div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg q)
  width := w
  width_pos := hw
  comparison := fun _ lam _ => by
    have hsum : ∑ j : Fin q, (if j.val = 0 then (1 : ℝ) else 0) = 1 := by
      have h0 : (⟨0, hq⟩ : Fin q) ∈ (Finset.univ : Finset (Fin q)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0]
      have hrest : ∑ j ∈ Finset.univ.erase (⟨0, hq⟩ : Fin q),
          (if j.val = 0 then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hne : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp hj).1 (Fin.ext hv)
        simp [hne]
      rw [hrest, add_zero]
      simp
    calc
      ∑ _p : Fin N, diagLoss w (fun j : Fin q => if j.val = 0 then (1 : ℝ) else 0) lam
          ≤ ∑ _p : Fin N,
              lam * ((∑ j : Fin q, (if j.val = 0 then (1 : ℝ) else 0)) / (q : ℝ)) :=
            Finset.sum_le_sum fun _ _ => diagLoss_le_mean_mul_lam hq hw _ lam
      _ = ∑ _p : Fin N, lam * (1 / (q : ℝ)) := by rw [hsum]
      _ = lam * ((N : ℝ) / (q : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring

/-- Even restricting to `{0, 1}`-valued exponents, `bad.card = N = q * H₀` is attained
for every `q > 0`, `N : ℕ`, and `w > 0` (the comparison inequality is strict whenever
`q ≥ 2` and `lam > 0`, while its `λ → 0⁺` derivative is exact). -/
theorem bad_place_bound_sharp_integral {q : ℕ} (hq : 0 < q) (N : ℕ) {w : ℝ} (hw : 0 < w) :
    let H₀ : ℝ := (N : ℝ) / (q : ℝ)
    let P : PriceInput Unit (Fin N) q := badPlaceIntegralPriceInput hq N hw
    UniformFamilyHeightBound P H₀ ∧
    (∀ p : Fin N, ∑ j : Fin q, P.exp () p j = 1) ∧
    ((P.places ()).filter fun p => (1 : ℝ) ≤ ∑ j : Fin q, P.exp () p j).card = N ∧
    ((((P.places ()).filter fun p => (1 : ℝ) ≤ ∑ j : Fin q, P.exp () p j).card : ℝ) =
      (q : ℝ) * H₀) := by
  intro H₀ P
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsum_exp : ∀ p : Fin N, ∑ j : Fin q, P.exp () p j = 1 := by
    intro p
    change ∑ j : Fin q, (if j.val = 0 then (1 : ℝ) else 0) = 1
    have h0 : (⟨0, hq⟩ : Fin q) ∈ (Finset.univ : Finset (Fin q)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    have hrest : ∑ j ∈ Finset.univ.erase (⟨0, hq⟩ : Fin q),
        (if j.val = 0 then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hne : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp hj).1 (Fin.ext hv)
      simp [hne]
    rw [hrest, add_zero]
    simp
  have hfilt : ((P.places ()).filter fun p => (1 : ℝ) ≤ ∑ j : Fin q, P.exp () p j) =
      Finset.univ := by
    apply Finset.filter_true_of_mem
    intro p _
    rw [hsum_exp p]
  have hcard : ((P.places ()).filter fun p => (1 : ℝ) ≤ ∑ j : Fin q, P.exp () p j).card = N := by
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hcardR :
      (((P.places ()).filter fun p => (1 : ℝ) ≤ ∑ j : Fin q, P.exp () p j).card : ℝ) =
        (q : ℝ) * H₀ := by
    rw [hcard]
    dsimp only [H₀]
    field_simp [hq_pos.ne']
  exact ⟨⟨div_nonneg (Nat.cast_nonneg N) hq_pos.le, fun _ => le_rfl⟩, hsum_exp, hcard, hcardR⟩

/-! ## §5. Honest Non-Sharpness / Presentation Slack for Weierstrass Sylvester Matrices -/

/-- **Honest non-sharpness for `r`-fold `II*` (`r = 2`, `q = 5`, `m ≥ 1`)**:
while `t₀ = 1 / (5 * (36m + 30)) = 1 / (180m + 150)` is *exactly* sharp on the abstract
`PriceInput` interface (witnessed by `extremalPriceInput`), it is **strictly worse**
than the exact codimension-2 threshold `1 / (72m + 60)` by the exact factor `2 / 5`
(reciprocal ratio `5 / 2`, matching `presentation_slack_12H_vs_30H (6m + 5)`).
In particular, `t_mid = 1 / (108m + 90)` breaks the abstract `PriceInput` guarantee
yet stays strictly inside the exact codim-2 klt region (`codimTwoPairLogDisc m t_mid = 1/3 > 0`). -/
theorem weierstrass_iiStar_sylvester_nonsharp (m : ℕ) (hm : 1 ≤ m) {w : ℝ} (hw : 0 < w) :
    let H_entry : ℝ := 36 * (m : ℝ) + 30
    let H_codim2 : ℝ := 72 * (m : ℝ) + 60
    let t_syl : ℝ := (1 - (0 : ℝ)) / (0 * 0 + (5 : ℝ) * H_entry)
    let t_codim2 : ℝ := 1 / H_codim2
    let t_mid : ℚ := 1 / (108 * (m : ℚ) + 90)
    (∀ i j : Fin 5, ∃ d ≤ 36 * m + 30,
      MvPolynomial.IsWeightedHomogeneous (rFoldIIstarBaseWeight 2 m)
        (rFoldIIstarSylvester 2 m (by decide) i j) d) ∧
    weightedOrd (tangentIIstarWeight m)
      (baseLift (weierstrassDiscriminant (0 : MvPolynomial (Fin 2) ℚ) (tangentIIstarG m))) =
        ((72 * m + 60 : ℕ) : ℕ∞) ∧
    (t_syl = 1 / (180 * (m : ℝ) + 150)) ∧
    (((5 : ℝ) * H_entry) / H_codim2 = 5 / 2) ∧
    (t_syl = (2 / 5 : ℝ) * t_codim2) ∧
    (t_syl < t_codim2) ∧
    (12 * (6 * m + 5) = 72 * m + 60 ∧ 30 * (6 * m + 5) = 180 * m + 150 ∧
      (1 : ℚ) / (30 * ((6 * m + 5 : ℕ) : ℚ)) = (2 / 5 : ℚ) * (1 / (12 * ((6 * m + 5 : ℕ) : ℚ)))) ∧
    (1 / (180 * (m : ℝ) + 150) < (t_mid : ℝ) ∧ (t_mid : ℝ) < t_codim2 ∧
      codimTwoPairLogDisc m t_mid = 1 / 3 ∧ 0 < codimTwoPairLogDisc m t_mid) ∧
    (∃ P : PriceInput Unit Unit 5,
      P.width = w ∧
      UniformFamilyHeightBound P H_entry ∧
      ¬ (0 + (t_mid : ℝ) * ((∑ j : Fin 5, P.exp () () j) + 0 * 0) < 1)) := by
  intro H_entry H_codim2 t_syl t_codim2 t_mid
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmQ_nn : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
  have hH_entry_nn : 0 ≤ H_entry := by dsimp only [H_entry]; linarith
  have hcodim2_pos : 0 < H_codim2 := by dsimp only [H_codim2]; linarith
  have h180_pos : (0 : ℝ) < 180 * (m : ℝ) + 150 := by linarith
  have h108_pos : (0 : ℝ) < 108 * (m : ℝ) + 90 := by linarith
  have h108Q_pos : (0 : ℚ) < 108 * (m : ℚ) + 90 := by linarith
  have ht_syl_eq : t_syl = 1 / (180 * (m : ℝ) + 150) := by
    dsimp only [t_syl, H_entry]
    congr 1 <;> ring
  have hratio : ((5 : ℝ) * H_entry) / H_codim2 = 5 / 2 := by
    dsimp only [H_entry, H_codim2]
    field_simp [hcodim2_pos.ne']
    ring
  have ht_factor : t_syl = (2 / 5 : ℝ) * t_codim2 := by
    rw [ht_syl_eq]
    dsimp only [t_codim2, H_codim2]
    field_simp [hcodim2_pos.ne', h180_pos.ne']
    ring
  have ht_lt : t_syl < t_codim2 := by
    rw [ht_syl_eq]
    exact one_div_lt_one_div_of_lt hcodim2_pos (by dsimp only [H_codim2]; linarith)
  have hmid_cast : (t_mid : ℝ) = 1 / (108 * (m : ℝ) + 90) := by
    dsimp only [t_mid]
    push_cast
    rfl
  have hdisc_mid : codimTwoPairLogDisc m t_mid = 1 / 3 := by
    rw [codimTwoPairLogDisc_eq]
    dsimp only [t_mid]
    field_simp [h108Q_pos.ne']
    ring
  have hmid_lo : 1 / (180 * (m : ℝ) + 150) < (t_mid : ℝ) := by
    rw [hmid_cast]
    exact one_div_lt_one_div_of_lt h108_pos (by linarith)
  have hmid_hi : (t_mid : ℝ) < t_codim2 := by
    rw [hmid_cast]
    exact one_div_lt_one_div_of_lt hcodim2_pos (by dsimp only [H_codim2]; linarith)
  refine ⟨(rFoldIIstarSylvester_entry_weighted_le 2 m (by decide) (by omega)).1,
    (codim2_weighted_diagLoss_and_sylvester_consistency m hm hw).1,
    ht_syl_eq, hratio, ht_factor, ht_lt,
    ⟨by ring, by ring, (presentation_slack_12H_vs_30H (6 * m + 5)).2.2.2 (by omega)⟩,
    ⟨hmid_lo, hmid_hi, hdisc_mid, by linarith⟩, ?_⟩
  let P : PriceInput Unit Unit 5 := extremalPriceInput (by decide : 0 < 5) hw hH_entry_nn
  refine ⟨P, rfl, ⟨hH_entry_nn, fun _ => le_rfl⟩, ?_⟩
  have hsum : ∑ j : Fin 5, P.exp () () j = 5 * H_entry := by
    simp only [P, extremalPriceInput, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  rw [hsum, hmid_cast]
  have hval : 0 + 1 / (108 * (m : ℝ) + 90) * (5 * H_entry + 0 * 0) = 5 / 3 := by
    dsimp only [H_entry]
    field_simp [h108_pos.ne']
    ring
  linarith

/-- **Honest slack comparison for bounded short Weierstrass cubics `|f|, |g| ≤ M` (`M ≥ 1`)**:
the abstract `q = 5` Sylvester threshold `1 / (5 * H₀)` with
`H₀ = log (sqrt (29 + 7 * M²))` (from `exists_bounded_weierstrass_priceInput M`) is strictly
more conservative than the `q = 1` diagonal discriminant threshold
`1 / (3 * log M + log 31)` because:
1. `4 M³ + 27 M² ≤ 31 M³` for all `M ≥ 1`, so `|Δ(f, g)| ≤ 4 M³ + 27 M² ≤ 31 M³` and
   `log |Δ(f, g)| ≤ 3 log M + log 31 = log (31 M³)`;
2. `log (31 M³) < (5 / 2) log (29 + 7 M²) = 5 * H₀` for all `M ≥ 1`
   (indeed `(31 M³)² = 961 M⁶ < 16807 M¹⁰ = (7 M²)⁵ ≤ (29 + 7 M²)⁵`), hence
   `1 / (5 * H₀) < 1 / (3 * log M + log 31)`. -/
theorem weierstrass_bounded_family_diag_vs_sylvester_slack (M : ℕ) (hM : 1 ≤ M) :
    let Fam := { fg : ℤ × ℤ //
      weierstrassDiscriminant fg.1 fg.2 ≠ 0 ∧ |fg.1| ≤ (M : ℤ) ∧ |fg.2| ≤ (M : ℤ) }
    let H₀ : ℝ := Real.log (Real.sqrt (29 + 7 * (M : ℝ) ^ 2))
    let HΔ : ℝ := 3 * Real.log (M : ℝ) + Real.log 31
    (4 * (M : ℝ) ^ 3 + 27 * (M : ℝ) ^ 2 ≤ 31 * (M : ℝ) ^ 3) ∧
    (∀ x : Fam,
      |((weierstrassDiscriminant x.1.1 x.1.2 : ℤ) : ℝ)| ≤ 4 * (M : ℝ) ^ 3 + 27 * (M : ℝ) ^ 2 ∧
      |((weierstrassDiscriminant x.1.1 x.1.2 : ℤ) : ℝ)| ≤ 31 * (M : ℝ) ^ 3 ∧
      Real.log |((weierstrassDiscriminant x.1.1 x.1.2 : ℤ) : ℝ)| ≤ HΔ) ∧
    (Real.log (31 * (M : ℝ) ^ 3) = HΔ) ∧
    (5 * H₀ = (5 / 2 : ℝ) * Real.log (29 + 7 * (M : ℝ) ^ 2)) ∧
    (HΔ < 5 * H₀) ∧
    (1 / (5 * H₀) < 1 / HΔ) ∧
    (∃ (P_syl : PriceInput Fam ℕ 5) (P_diag : PriceInput Fam ℕ 1),
      P_syl.width = 1 ∧ P_diag.width = 1 ∧
      UniformFamilyHeightBound P_syl H₀ ∧
      UniformFamilyHeightBound P_diag HΔ ∧
      (∀ x : Fam, ∀ p ∈ P_syl.places x, ∀ t : ℝ, 0 ≤ t → t < 1 / (5 * H₀) →
        t * (∑ j : Fin 5, P_syl.exp x p j) < 1) ∧
      (∀ x : Fam, ∀ p ∈ P_diag.places x, ∀ t : ℝ, 0 ≤ t → t < 1 / HΔ →
        t * (∑ j : Fin 1, P_diag.exp x p j) < 1)) := by
  intro Fam H₀ HΔ
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le zero_lt_one hM1
  have hpoly_le : 4 * (M : ℝ) ^ 3 + 27 * (M : ℝ) ^ 2 ≤ 31 * (M : ℝ) ^ 3 := by
    have hM2_le_M3 : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by
      calc (M : ℝ) ^ 2 = (M : ℝ) ^ 2 * 1 := by ring
        _ ≤ (M : ℝ) ^ 2 * (M : ℝ) := mul_le_mul_of_nonneg_left hM1 (sq_nonneg _)
        _ = (M : ℝ) ^ 3 := by ring
    linarith
  have hlog_31M3 : Real.log (31 * (M : ℝ) ^ 3) = HΔ := by
    rw [Real.log_mul (by norm_num : (31 : ℝ) ≠ 0) (pow_ne_zero 3 hM_pos.ne'), Real.log_pow]
    dsimp only [HΔ]
    push_cast
    ring
  have h5H0 : 5 * H₀ = (5 / 2 : ℝ) * Real.log (29 + 7 * (M : ℝ) ^ 2) := by
    dsimp only [H₀]
    rw [Real.log_sqrt (by positivity : (0 : ℝ) ≤ 29 + 7 * (M : ℝ) ^ 2)]
    ring
  have hHΔ_lt : HΔ < 5 * H₀ := by
    have hM6_le_M10 : (M : ℝ) ^ 6 ≤ (M : ℝ) ^ 10 := by
      have h1 : (1 : ℝ) ≤ (M : ℝ) ^ 4 := one_le_pow₀ hM1
      calc (M : ℝ) ^ 6 = (M : ℝ) ^ 6 * 1 := by ring
        _ ≤ (M : ℝ) ^ 6 * (M : ℝ) ^ 4 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (M : ℝ) ^ 10 := by ring
    have hpow_lt : (31 * (M : ℝ) ^ 3) ^ 2 < (29 + 7 * (M : ℝ) ^ 2) ^ 5 := by
      have hs1 : (31 * (M : ℝ) ^ 3) ^ 2 = 961 * (M : ℝ) ^ 6 := by ring
      have hs2 : (7 * (M : ℝ) ^ 2) ^ 5 = 16807 * (M : ℝ) ^ 10 := by ring
      have hs3 : (7 * (M : ℝ) ^ 2) ^ 5 ≤ (29 + 7 * (M : ℝ) ^ 2) ^ 5 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 5
      have hM6_pos : (0 : ℝ) < (M : ℝ) ^ 6 := by positivity
      linarith
    have hlog_lt : Real.log ((31 * (M : ℝ) ^ 3) ^ 2) < Real.log ((29 + 7 * (M : ℝ) ^ 2) ^ 5) :=
      Real.log_lt_log (by positivity) hpow_lt
    rw [Real.log_pow, Real.log_pow] at hlog_lt
    push_cast at hlog_lt
    linarith [hlog_31M3, h5H0]
  have hHΔ_pos : 0 < HΔ := by
    have hlog31 : (0 : ℝ) < Real.log 31 := Real.log_pos (by norm_num)
    have hlogM : (0 : ℝ) ≤ Real.log (M : ℝ) := Real.log_nonneg hM1
    dsimp only [HΔ]
    linarith
  have h5H0_pos : 0 < 5 * H₀ := lt_trans hHΔ_pos hHΔ_lt
  have ht_lt : 1 / (5 * H₀) < 1 / HΔ := one_div_lt_one_div_of_lt hHΔ_pos hHΔ_lt
  have hΔ_bound : ∀ x : Fam,
      |((weierstrassDiscriminant x.1.1 x.1.2 : ℤ) : ℝ)| ≤ 4 * (M : ℝ) ^ 3 + 27 * (M : ℝ) ^ 2 ∧
      |((weierstrassDiscriminant x.1.1 x.1.2 : ℤ) : ℝ)| ≤ 31 * (M : ℝ) ^ 3 ∧
      Real.log |((weierstrassDiscriminant x.1.1 x.1.2 : ℤ) : ℝ)| ≤ HΔ := by
    intro x
    have hcast : ((weierstrassDiscriminant x.1.1 x.1.2 : ℤ) : ℝ) =
        4 * (x.1.1 : ℝ) ^ 3 + 27 * (x.1.2 : ℝ) ^ 2 := by
      simp [weierstrassDiscriminant]
    have hf_le := abs_le.mp (show |(x.1.1 : ℝ)| ≤ (M : ℝ) by exact_mod_cast x.2.2.1)
    have hg_le := abs_le.mp (show |(x.1.2 : ℝ)| ≤ (M : ℝ) by exact_mod_cast x.2.2.2)
    have hf_sq : (x.1.1 : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
      have hprod : 0 ≤ ((M : ℝ) - (x.1.1 : ℝ)) * ((M : ℝ) + (x.1.1 : ℝ)) :=
        mul_nonneg (by linarith [hf_le.2]) (by linarith [hf_le.1])
      linarith
    have hg_sq : (x.1.2 : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
      have hprod : 0 ≤ ((M : ℝ) - (x.1.2 : ℝ)) * ((M : ℝ) + (x.1.2 : ℝ)) :=
        mul_nonneg (by linarith [hg_le.2]) (by linarith [hg_le.1])
      linarith
    have hf_cube_le : (x.1.1 : ℝ) ^ 3 ≤ (M : ℝ) ^ 3 := by
      calc (x.1.1 : ℝ) ^ 3 = (x.1.1 : ℝ) * (x.1.1 : ℝ) ^ 2 := by ring
        _ ≤ (M : ℝ) * (x.1.1 : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hf_le.2 (sq_nonneg _)
        _ ≤ (M : ℝ) * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hf_sq hM_nn
        _ = (M : ℝ) ^ 3 := by ring
    have hf_cube_ge : -(M : ℝ) ^ 3 ≤ (x.1.1 : ℝ) ^ 3 := by
      calc -(M : ℝ) ^ 3 = -(M : ℝ) * (M : ℝ) ^ 2 := by ring
        _ ≤ -(M : ℝ) * (x.1.1 : ℝ) ^ 2 := by linarith [mul_le_mul_of_nonneg_left hf_sq hM_nn]
        _ ≤ (x.1.1 : ℝ) * (x.1.1 : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hf_le.1 (sq_nonneg _)
        _ = (x.1.1 : ℝ) ^ 3 := by ring
    have hΔ_le : |((weierstrassDiscriminant x.1.1 x.1.2 : ℤ) : ℝ)| ≤
        4 * (M : ℝ) ^ 3 + 27 * (M : ℝ) ^ 2 := by
      rw [hcast]
      exact abs_le.mpr ⟨by linarith [hf_cube_ge, hg_sq, sq_nonneg (x.1.2 : ℝ)],
        by linarith [hf_cube_le, hg_sq]⟩
    have hΔ_le31 : |((weierstrassDiscriminant x.1.1 x.1.2 : ℤ) : ℝ)| ≤ 31 * (M : ℝ) ^ 3 :=
      hΔ_le.trans hpoly_le
    have hΔ_pos : (0 : ℝ) < |((weierstrassDiscriminant x.1.1 x.1.2 : ℤ) : ℝ)| :=
      abs_pos.mpr (by exact_mod_cast x.2.1)
    have hlog_le : Real.log |((weierstrassDiscriminant x.1.1 x.1.2 : ℤ) : ℝ)| ≤ HΔ := by
      rw [← hlog_31M3]
      exact Real.log_le_log hΔ_pos hΔ_le31
    exact ⟨hΔ_le, hΔ_le31, hlog_le⟩
  obtain ⟨P_syl, hPsyl_w, hU_syl⟩ := exists_bounded_weierstrass_priceInput M
  let P_diag : PriceInput Fam ℕ 1 := {
    places := fun x => (weierstrassDiscriminant x.1.1 x.1.2).natAbs.primeFactors
    exp := fun x p _ =>
      ((weierstrassDiscriminant x.1.1 x.1.2).natAbs.factorization p : ℝ) * Real.log p
    exp_nonneg := fun x p hp _ =>
      mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
    height := fun x => Real.log |((weierstrassDiscriminant x.1.1 x.1.2 : ℤ) : ℝ)|
    height_nonneg := fun x => by
      apply Real.log_nonneg
      have hN_eq : ((weierstrassDiscriminant x.1.1 x.1.2).natAbs : ℝ) =
          |((weierstrassDiscriminant x.1.1 x.1.2 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
      have h1 : (1 : ℝ) ≤ ((weierstrassDiscriminant x.1.1 x.1.2).natAbs : ℝ) := by
        exact_mod_cast Int.natAbs_pos.mpr x.2.1
      rw [← hN_eq]
      exact h1
    width := 1
    width_pos := zero_lt_one
    comparison := fun x lam _ => by
      set N : ℕ := (weierstrassDiscriminant x.1.1 x.1.2).natAbs
      have hN_pos : 0 < N := Int.natAbs_pos.mpr x.2.1
      have hN_eq : (N : ℝ) = |((weierstrassDiscriminant x.1.1 x.1.2 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
      apply le_of_eq
      calc
        ∑ p ∈ N.primeFactors,
            diagLoss 1 (fun _ : Fin 1 => (N.factorization p : ℝ) * Real.log p) lam
            = ∑ p ∈ N.primeFactors, lam * ((N.factorization p : ℝ) * Real.log p) :=
              Finset.sum_congr rfl fun _ _ => diagLoss_const zero_lt_one zero_lt_one _ lam
        _ = lam * ∑ p ∈ N.primeFactors, (N.factorization p : ℝ) * Real.log p :=
              (Finset.mul_sum _ _ _).symm
        _ = lam * Real.log (N : ℝ) := by rw [sum_factorization_mul_log_eq_log hN_pos]
        _ = lam * Real.log |((weierstrassDiscriminant x.1.1 x.1.2 : ℤ) : ℝ)| := by rw [hN_eq]
  }
  have hU_diag : UniformFamilyHeightBound P_diag HΔ := ⟨hHΔ_pos.le, fun x => (hΔ_bound x).2.2⟩
  refine ⟨hpoly_le, hΔ_bound, hlog_31M3, h5H0, hHΔ_lt, ht_lt,
    P_syl, P_diag, hPsyl_w, rfl, hU_syl, hU_diag, ?_, ?_⟩
  · obtain ⟨t₀_syl, ht₀_syl_eq, _, hsyl_b, _⟩ :=
      uniform_family_codim1_klt_threshold (by decide : 0 < 5) P_syl hU_syl
        (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) zero_lt_one
        (by linarith [h5H0_pos] : 0 < 0 * 0 + (5 : ℝ) * H₀)
        (fun _ _ => 0) (fun _ _ _ => le_rfl)
    have hteq : t₀_syl = 1 / (5 * H₀) := by rw [ht₀_syl_eq]; congr 1 <;> ring
    intro x p hp t ht0 ht_lt_t
    simpa using hsyl_b x p hp t ht0 (hteq.symm ▸ ht_lt_t)
  · obtain ⟨t₀_diag, ht₀_diag_eq, _, hdiag_b, _⟩ :=
      uniform_family_codim1_klt_threshold (by decide : 0 < 1) P_diag hU_diag
        (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) zero_lt_one
        (by rw [Nat.cast_one]; linarith [hHΔ_pos] : 0 < 0 * 0 + ((1 : ℕ) : ℝ) * HΔ)
        (fun _ _ => 0) (fun _ _ _ => le_rfl)
    have hteq : t₀_diag = 1 / HΔ := by rw [ht₀_diag_eq]; congr 1 <;> ring
    intro x p hp t ht0 ht_lt_t
    simpa using hdiag_b x p hp t ht0 (hteq.symm ▸ ht_lt_t)

/-- Exact asymptotic ratio `5 / 3` between the `q = 5` Sylvester exponent budget
`5 * log (sqrt (29 + 7 M²)) ~ 5 log M` and the `q = 1` discriminant exponent budget
`3 log M + log 31 ~ 3 log M` as `M → +∞`. -/
theorem weierstrass_sylvester_vs_disc_asymptotic_ratio :
    Tendsto
      (fun M : ℝ =>
        (5 * Real.log (Real.sqrt (29 + 7 * M ^ 2))) / (3 * Real.log M + Real.log 31))
      atTop (𝓝 (5 / 3)) := by
  have hlog_atTop : Tendsto Real.log atTop atTop :=
    tendsto_atTop.2 fun b => by
      filter_upwards [eventually_ge_atTop (Real.exp b)] with x hx
      have h := Real.log_le_log (Real.exp_pos b) hx
      rwa [Real.log_exp] at h
  have hlog31_pos : (0 : ℝ) < Real.log 31 := Real.log_pos (by norm_num)
  have h1 : Tendsto (fun M : ℝ => Real.log 31 / Real.log M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  have h2 : Tendsto (fun M : ℝ => ((5 / 2 : ℝ) * Real.log 36) / Real.log M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  have hden : Tendsto (fun M : ℝ => 3 + Real.log 31 / Real.log M) atTop (𝓝 (3 + 0)) :=
    tendsto_const_nhds.add h1
  have hnum : Tendsto (fun M : ℝ => 5 + ((5 / 2 : ℝ) * Real.log 36) / Real.log M)
      atTop (𝓝 (5 + 0)) :=
    tendsto_const_nhds.add h2
  have hlow : Tendsto (fun M : ℝ => (5 : ℝ) / (3 + Real.log 31 / Real.log M))
      atTop (𝓝 (5 / 3)) := by
    have h := (tendsto_const_nhds (x := (5 : ℝ))).div hden (by norm_num : (3 : ℝ) + 0 ≠ 0)
    simpa [Pi.div_def] using h
  have hup : Tendsto
      (fun M : ℝ =>
        (5 + ((5 / 2 : ℝ) * Real.log 36) / Real.log M) / (3 + Real.log 31 / Real.log M))
      atTop (𝓝 (5 / 3)) := by
    have h := hnum.div hden (by norm_num : (3 : ℝ) + 0 ≠ 0)
    simpa [Pi.div_def] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with M hM
    have hM_pos : 0 < M := by linarith
    have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
    have hden_pos : 0 < 3 * Real.log M + Real.log 31 := by linarith
    have hsq : M ≤ Real.sqrt (29 + 7 * M ^ 2) :=
      (Real.le_sqrt hM_pos.le (by positivity)).mpr (by nlinarith)
    have hnum_le : 5 * Real.log M ≤ 5 * Real.log (Real.sqrt (29 + 7 * M ^ 2)) := by
      linarith [Real.log_le_log hM_pos hsq]
    have hden_eq : (3 + Real.log 31 / Real.log M) * Real.log M =
        3 * Real.log M + Real.log 31 := by
      rw [add_mul, div_mul_cancel₀ _ hlogM_pos.ne']
    have hrew : (5 : ℝ) / (3 + Real.log 31 / Real.log M) =
        (5 * Real.log M) / (3 * Real.log M + Real.log 31) := by
      rw [← hden_eq, mul_div_mul_right _ _ hlogM_pos.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right hnum_le hden_pos.le
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with M hM
    have hM_pos : 0 < M := by linarith
    have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
    have hden_pos : 0 < 3 * Real.log M + Real.log 31 := by linarith
    have hle36 : 29 + 7 * M ^ 2 ≤ 36 * M ^ 2 := by nlinarith
    have hlog36 := Real.log_le_log (by positivity : (0 : ℝ) < 29 + 7 * M ^ 2) hle36
    rw [Real.log_mul (by norm_num : (36 : ℝ) ≠ 0) (pow_ne_zero 2 hM_pos.ne'),
        Real.log_pow] at hlog36
    push_cast at hlog36
    have hsqrt : Real.log (Real.sqrt (29 + 7 * M ^ 2)) = Real.log (29 + 7 * M ^ 2) / 2 :=
      Real.log_sqrt (by positivity : (0 : ℝ) ≤ 29 + 7 * M ^ 2)
    have hnum_le : 5 * Real.log (Real.sqrt (29 + 7 * M ^ 2)) ≤
        5 * Real.log M + (5 / 2 : ℝ) * Real.log 36 := by
      linarith
    have hnum_eq : (5 + ((5 / 2 : ℝ) * Real.log 36) / Real.log M) * Real.log M =
        5 * Real.log M + (5 / 2 : ℝ) * Real.log 36 := by
      rw [add_mul, div_mul_cancel₀ _ hlogM_pos.ne']
    have hden_eq : (3 + Real.log 31 / Real.log M) * Real.log M =
        3 * Real.log M + Real.log 31 := by
      rw [add_mul, div_mul_cancel₀ _ hlogM_pos.ne']
    have hrew : (5 + ((5 / 2 : ℝ) * Real.log 36) / Real.log M) /
        (3 + Real.log 31 / Real.log M) =
        (5 * Real.log M + (5 / 2 : ℝ) * Real.log 36) / (3 * Real.log M + Real.log 31) := by
      rw [← hnum_eq, ← hden_eq, mul_div_mul_right _ _ hlogM_pos.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right hnum_le hden_pos.le

end BirkarProblem6.TensorGeometry

end

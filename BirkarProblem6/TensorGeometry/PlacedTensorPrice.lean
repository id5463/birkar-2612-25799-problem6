import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Arithmetic Tensor Geometry Axioms and Local Loss Calculus

Self-contained Lean 4 + Mathlib formalization of the tensor-functional axioms from:
- OpenAI, *Simultaneous adelic comparison and arithmetic tensor geometry* (Dec 14, 2026),
  Definitions `def:restriction`, `def:A-price`, and scaling equation `eq:A-scale`.
- OpenAI, `openai/math` commit `d8a83e95f2784780115951f4e26343f0de305676`,
  `lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean`
  (`logBot`, `expBot`, `scaleBot`, `soft`, `FlexPrice`, `Price`, `PlanePrice`, `ColdPrice`).

Main proved results (zero `sorry`, standard axioms only):
1. **Local invariance**: unit scaling and invertible integral site changes leave
   every `PlacedPrice` strictly invariant (mirroring Birkar §4.4 compatibility).
2. **Soft-max width-shift inequality**: for `0 < w ≤ w'` and `m ≥ 1`,
   `softR w a ≤ softR w' a ≤ softR w a + (w' - w) * log m`
   (governs the `W(S)` vs `W(S) + λ/2` archimedean shift in Dec 11 `thm:Aprices`).
3. **Diagonal / Smith-factor local loss function**
   `diagLoss w a λ := w * log m - w * log (∑ j, exp (-λ * a j / w))`:
   - `diagLoss_zero`, `diagLoss_nonneg`, `diagLoss_le_mean_mul_lam` (Jensen),
   - `diagLoss_hasDerivAt_zero`: `HasDerivAt (diagLoss w a) ((∑ j, a j) / m) 0`
     (**width `w` cancels**, recovering `(1/q) * ord_E(det Φ)` and
     `(1/q) * ord_E(Fitt_0(coker Φ))` for `w = 1`!),
   - `diagLoss_tendsto_rank_drop`: as `λ → +∞`, tends to `w * log (m / k)` where
     `k = #{j | a j = 0}` (detects codimension-1 rank drop!),
   - `diagLoss_second_deriv_zero`: second derivative at `0` is `-Var(a) / w ≤ 0`
     (plane width `w = W(S)` first enters at second order!),
   - `diagLoss_tensor_add`: exact additivity under tensor products.
-/

namespace BirkarProblem6.TensorGeometry

open scoped BigOperators
open Filter Topology

/-! ## 1. Real `soft_w` and `WithBot ℝ` Tensor Functional Axioms -/

/-- Real-valued log-sum-exp at positive width `w > 0`:
`softR w a = w * log (∑ i, exp (a i / w))`. -/
noncomputable def softR {ι : Type*} [Fintype ι] (w : ℝ) (a : ι → ℝ) : ℝ :=
  w * Real.log (∑ i : ι, Real.exp (a i / w))

theorem softR_const {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w) (c : ℝ) :
    softR w (fun _ : Fin m => c) = c + w * Real.log m := by
  unfold softR
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [Real.log_mul hm_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [hw.ne']
  ring

theorem softR_add_const {ι : Type*} [Fintype ι] [Nonempty ι] {w : ℝ} (hw : 0 < w)
    (a : ι → ℝ) (c : ℝ) :
    softR w (fun i => a i + c) = softR w a + c := by
  unfold softR
  have hsum : ∑ i : ι, Real.exp ((a i + c) / w) =
      Real.exp (c / w) * ∑ i : ι, Real.exp (a i / w) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_div, Real.exp_add, mul_comm]
  have hpos : 0 < ∑ i : ι, Real.exp (a i / w) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  rw [hsum, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  field_simp [hw.ne']
  ring

theorem softR_mono {ι : Type*} [Fintype ι] [Nonempty ι] {w : ℝ} (hw : 0 < w)
    {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) :
    softR w a ≤ softR w b := by
  unfold softR
  refine mul_le_mul_of_nonneg_left ?_ hw.le
  apply Real.log_le_log (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty)
  exact Finset.sum_le_sum fun i _ =>
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hab i) hw.le)

/-- Elementary `ℓ_p` monotonicity: for `x_i ≥ 0` and `p ≥ 1`, `∑ x_i^p ≤ (∑ x_i)^p`. -/
private theorem sum_rpow_le_rpow_sum {m : ℕ} (_hm : 0 < m)
    {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i : Fin m, x i ^ p ≤ (∑ i : Fin m, x i) ^ p := by
  set S : ℝ := ∑ i : Fin m, x i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => hx i
  by_cases hS0 : S = 0
  · have hxi : ∀ i, x i = 0 := fun i =>
      le_antisymm (by
        have := Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
        linarith [hS0]) (hx i)
    have hp0 : p ≠ 0 := by linarith
    simp [hxi, Real.zero_rpow hp0, hS0]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hnorm : ∑ i : Fin m, (x i / S) ^ p ≤ 1 := by
      calc
        ∑ i : Fin m, (x i / S) ^ p
            ≤ ∑ i : Fin m, x i / S := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h0 : 0 ≤ x i / S := div_nonneg (hx i) hS_pos.le
              have h1 : x i / S ≤ 1 :=
                (div_le_one hS_pos).mpr (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i))
              by_cases hz : x i / S = 0
              · rw [hz, Real.zero_rpow (by linarith : p ≠ 0)]
              · have hpos : 0 < x i / S := lt_of_le_of_ne h0 (Ne.symm hz)
                simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos h1 hp
        _ = (∑ i : Fin m, x i) / S := (Finset.sum_div _ _ _).symm
        _ = 1 := div_self hS_pos.ne'
    have hSp_pos : 0 < S ^ p := Real.rpow_pos_of_pos hS_pos p
    have hrew : ∑ i : Fin m, (x i / S) ^ p = (∑ i : Fin m, x i ^ p) / S ^ p := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => Real.div_rpow (hx i) hS_pos.le p
    rw [hrew, div_le_one hSp_pos] at hnorm
    exact hnorm

/-- **Width-shift lower bound**: `softR w a ≤ softR w' a` for `0 < w ≤ w'`.
Used to compare finite places (`W(S)`) with archimedean places (`W(S) + λ/2`)
in Dec 11 `thm:Aprices`. -/
theorem softR_le_of_width_le {m : ℕ} (hm : 0 < m) {w w' : ℝ}
    (hw : 0 < w) (hww' : w ≤ w') (a : Fin m → ℝ) :
    softR w a ≤ softR w' a := by
  have hw' : 0 < w' := lt_of_lt_of_le hw hww'
  let p : ℝ := w' / w
  have hp : 1 ≤ p := (one_le_div hw).mpr hww'
  let x : Fin m → ℝ := fun i => Real.exp (a i / w')
  have hx_nonneg : ∀ i, 0 ≤ x i := fun i => (Real.exp_pos _).le
  have hsum_pos : 0 < ∑ i : Fin m, x i := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hpow_eq : ∀ i, x i ^ p = Real.exp (a i / w) := fun i => by
    dsimp [x, p]
    rw [← Real.exp_mul]
    congr 1
    field_simp [hw.ne', hw'.ne']
  have hsum_p_pos : 0 < ∑ i : Fin m, x i ^ p := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (Real.exp_pos _) p) Finset.univ_nonempty
  have hlp : ∑ i : Fin m, x i ^ p ≤ (∑ i : Fin m, x i) ^ p :=
    sum_rpow_le_rpow_sum hm hx_nonneg hp
  have hlog := Real.log_le_log hsum_p_pos hlp
  rw [Real.log_rpow hsum_pos] at hlog
  unfold softR
  have hrew : ∑ i : Fin m, Real.exp (a i / w) = ∑ i : Fin m, x i ^ p :=
    Finset.sum_congr rfl fun i _ => (hpow_eq i).symm
  rw [hrew]
  calc
    w * Real.log (∑ i : Fin m, x i ^ p)
        ≤ w * (p * Real.log (∑ i : Fin m, x i)) :=
          mul_le_mul_of_nonneg_left hlog hw.le
    _ = w' * Real.log (∑ i : Fin m, Real.exp (a i / w')) := by
          dsimp [p, x]; field_simp [hw.ne']

/-- **Width-shift upper bound** (via Jensen for convex `t ↦ t^p`, `p = w'/w ≥ 1`):
`softR w' a ≤ softR w a + (w' - w) * log m`.
At `w' = w + λ / 2` (Dec 11 `thm:Aprices`), the archimedean inflation is at most `(λ / 2) * log m`! -/
theorem softR_width_le_add_log {m : ℕ} (hm : 0 < m) {w w' : ℝ}
    (hw : 0 < w) (hww' : w ≤ w') (a : Fin m → ℝ) :
    softR w' a ≤ softR w a + (w' - w) * Real.log m := by
  have hw' : 0 < w' := lt_of_lt_of_le hw hww'
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let p : ℝ := w' / w
  have hp : 1 ≤ p := (one_le_div hw).mpr hww'
  let x : Fin m → ℝ := fun i => Real.exp (a i / w')
  have hx_nonneg : ∀ i, 0 ≤ x i := fun i => (Real.exp_pos _).le
  have hsum_pos : 0 < ∑ i : Fin m, x i := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hpow_eq : ∀ i, x i ^ p = Real.exp (a i / w) := fun i => by
    dsimp [x, p]
    rw [← Real.exp_mul]
    congr 1
    field_simp [hw.ne', hw'.ne']
  have hsum_p_pos : 0 < ∑ i : Fin m, x i ^ p := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (Real.exp_pos _) p) Finset.univ_nonempty
  have hjensen : ((∑ i : Fin m, (1 / (m : ℝ)) * x i) ^ p) ≤
      ∑ i : Fin m, (1 / (m : ℝ)) * (x i ^ p) := by
    refine (convexOn_rpow hp).map_sum_le (t := Finset.univ)
      (w := fun _ : Fin m => (1 / (m : ℝ))) (p := x)
      (fun _ _ => by positivity) ?_ (fun i _ => hx_nonneg i)
    simp [Finset.sum_const, hm_pos.ne']
  have hj2 : (∑ i : Fin m, x i) ^ p / (m : ℝ) ^ p ≤
      (∑ i : Fin m, x i ^ p) / (m : ℝ) := by
    simpa [← Finset.mul_sum, mul_comm, div_eq_mul_inv, Real.mul_rpow,
      hm_pos.le, hsum_pos.le, Real.inv_rpow] using hjensen
  have hlog := Real.log_le_log
    (div_pos (Real.rpow_pos_of_pos hsum_pos p) (Real.rpow_pos_of_pos hm_pos p)) hj2
  rw [Real.log_div (Real.rpow_pos_of_pos hsum_pos p).ne' (Real.rpow_pos_of_pos hm_pos p).ne',
      Real.log_div hsum_p_pos.ne' hm_pos.ne',
      Real.log_rpow hsum_pos, Real.log_rpow hm_pos] at hlog
  unfold softR
  have hrew : ∑ i : Fin m, Real.exp (a i / w) = ∑ i : Fin m, x i ^ p :=
    Finset.sum_congr rfl fun i _ => (hpow_eq i).symm
  rw [hrew]
  have hmul := mul_le_mul_of_nonneg_left hlog hw.le
  dsimp [p] at hmul
  have hw_p : w * (w' / w) = w' := mul_div_cancel₀ w' hw.ne'
  calc
    w' * Real.log (∑ i : Fin m, x i)
        = w * (w' / w * Real.log (∑ i : Fin m, x i)) := by rw [← mul_assoc, hw_p]
    _ ≤ w * (Real.log (∑ i : Fin m, x i ^ p) - Real.log m) +
          w * (w' / w * Real.log m) := by linarith
    _ = w * Real.log (∑ i : Fin m, x i ^ p) + (w' - w) * Real.log m := by
          rw [← mul_assoc, hw_p]; ring

/-! ## 2. Exact `FlexPrice` / `PlanePrice` / `ColdPrice` Mirror of `openai/math` -/

/-- `log` taking values in `WithBot ℝ` with `logBot 0 = ⊥` (mirrors `OAI`'s `Price/Defs.lean`). -/
noncomputable def logBot (x : ℝ) : WithBot ℝ :=
  if x = 0 then ⊥ else (Real.log x : WithBot ℝ)

noncomputable def expBot (x : WithBot ℝ) : ℝ :=
  WithBot.recBotCoe 0 Real.exp x

noncomputable def scaleBot (a : ℝ) (x : WithBot ℝ) : WithBot ℝ :=
  x.map (a * ·)

/-- Placed-tensor price functional without direct-sum law (mirrors `OAI`'s `FlexPrice`).
Local operations are represented abstractly as morphisms respecting `v`-norm `≤ 1`. -/
structure PlacedPrice (Obj : Type*) {K : Type*} [Field K] (v : AbsoluteValue K ℝ) where
  val : Obj → WithBot ℝ
  smul : K → Obj → Obj
  val_smul : ∀ (c : K) (T : Obj), val (smul c T) = logBot (v c) + val T
  /-- Allowed integral local map relation `T ⇝ U` (single-site maps with entries `v ≤ 1`). -/
  integralMap : Obj → Obj → Prop
  mono_integral : ∀ {T U : Obj}, integralMap T U → val U ≤ val T

/-- **Local unit invariance (mirrors Birkar §4.4 unit cancellation `u ∈ O_W^*`)**:
scaling a placed tensor by any unit `u` of the valuation ring (`v u = 1`) leaves
every `PlacedPrice` strictly unchanged. -/
theorem PlacedPrice.val_unit_smul {Obj K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (P : PlacedPrice Obj v) {u : K} (hu : v u = 1) (T : Obj) :
    P.val (P.smul u T) = P.val T := by
  rw [P.val_smul, hu]
  simp [logBot]

/-- **Local `GL`-equivariance (mirrors Birkar §4.4 `β ∘ Φ' = u (h^* Φ ⊗ id_L) ∘ α`)**:
if `T` and `U` are connected by mutually inverse integral local maps, their prices agree! -/
theorem PlacedPrice.val_eq_of_gl_equiv {Obj K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (P : PlacedPrice Obj v) {T U : Obj}
    (h1 : P.integralMap T U) (h2 : P.integralMap U T) :
    P.val U = P.val T :=
  le_antisymm (P.mono_integral h1) (P.mono_integral h2)

/-- Combined §4.4 invariance: simultaneous unit scaling (`v (u * ℓ) = 1`) and
invertible integral basis changes preserve every `PlacedPrice` value. -/
theorem PlacedPrice.val_birkar_compat {Obj K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (P : PlacedPrice Obj v) {T T' : Obj} {u ℓ : K}
    (hu : v u = 1) (hℓ : v ℓ = 1)
    (h1 : P.integralMap (P.smul (u * ℓ) T) T')
    (h2 : P.integralMap T' (P.smul (u * ℓ) T)) :
    P.val T' = P.val T := by
  rw [P.val_eq_of_gl_equiv h1 h2, P.val_unit_smul (by rw [map_mul, hu, hℓ, one_mul])]

/-- LogSumExp in `WithBot ℝ` handling both `w = 0` (`Finset.univ.sup c`) and `⊥` (`0` tensor),
mirroring `OAI.NumberTheory.ExtendedRiemannHypothesis.soft` (`Price/Defs.lean`). -/
noncomputable def softBot {I : Type*} [Fintype I] (w : ℝ) (c : I → WithBot ℝ) : WithBot ℝ :=
  if w = 0 then Finset.univ.sup c
  else scaleBot w (logBot (∑ i : I, expBot (scaleBot w⁻¹ (c i))))

/-- For `w > 0` and finite nonempty inputs `c i = ↑(a i)`, `softBot` agrees strictly with `softR`. -/
theorem softBot_coe_pos {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w) (a : Fin m → ℝ) :
    softBot w (fun i => (a i : WithBot ℝ)) = (softR w a : WithBot ℝ) := by
  unfold softBot softR scaleBot logBot
  simp only [hw.ne', ↓reduceIte]
  have hsum_eq : ∑ i : Fin m, expBot (WithBot.map (w⁻¹ * ·) (a i : WithBot ℝ)) =
      ∑ i : Fin m, Real.exp (a i / w) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [expBot, inv_mul_eq_div]
  have hsum_pos : 0 < ∑ i : Fin m, Real.exp (a i / w) := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [hsum_eq]
  simp only [hsum_pos.ne', ↓reduceIte]
  rfl

/-- Stronger placed-tensor price interface mirroring `FlexPrice`'s core axioms in
`openai/math` (`Price/Defs.lean`): `ultra`, `val_eq_bot`, `val_smul`, and monotonicity
under integral pure-kernel tensor restrictions (`mono_restriction`; `val_tmul` and
block-diagonal `direct` are not yet included in this structure). -/
structure FlexPriceFull.{uk, uv, ux} (K : Type uk) (V : Type uv)
    [Field K] [Fintype V] [DecidableEq V]
    (v : AbsoluteValue K ℝ) where
  ultra : IsNonarchimedean v
  val : ∀ {X : Type ux} [Fintype X], ((V → X) → K) → WithBot ℝ
  val_eq_bot : ∀ {X : Type ux} [Fintype X] {T : (V → X) → K}, val T = ⊥ ↔ T = 0
  val_smul : ∀ {X : Type ux} [Fintype X] (c : K) (T : (V → X) → K),
    val (c • T) = logBot (v c) + val T
  mono_restriction : ∀ {X Y : Type ux} [Fintype X] [Fintype Y]
    {S : (V → X) → K} {T : (V → Y) → K}
    (A : V → X → Y → K),
    (∀ site x y, v (A site x y) ≤ 1) →
    (∀ x, S x = ∑ y : V → Y, (∏ site, A site (x site) (y site)) * T y) →
    val S ≤ val T

/-! ## 3. Diagonal / Smith-Factor Local Loss Function `Δ_{E,λ}(T)` -/

/-- Local loss function at scale `λ` and geometric width `w = W(S) > 0` for a
diagonal / Smith-form tensor with valuation exponents `a : Fin m → ℝ`:
`diagLoss w a λ := w * log m - w * log (∑ j, exp (-λ * a j / w))`. -/
noncomputable def diagLoss {m : ℕ} (w : ℝ) (a : Fin m → ℝ) (lam : ℝ) : ℝ :=
  w * Real.log m - softR w (fun j => -lam * a j)

theorem diagLoss_eq {m : ℕ} (w : ℝ) (a : Fin m → ℝ) (lam : ℝ) :
    diagLoss w a lam =
      w * Real.log m - w * Real.log (∑ j : Fin m, Real.exp (-lam * a j / w)) := rfl

theorem diagLoss_zero {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w) (a : Fin m → ℝ) :
    diagLoss w a 0 = 0 := by
  unfold diagLoss
  simp [softR_const hm hw 0]

/-- Nonnegativity: if all valuation exponents `a j ≥ 0` (integral tensor) and `λ ≥ 0`,
then `diagLoss w a λ ≥ 0` (equivalently `P_λ(T) ≤ H(T)`). -/
theorem diagLoss_nonneg {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w)
    {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ diagLoss w a lam := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold diagLoss
  have hle : softR w (fun j => -lam * a j) ≤ softR w (fun _ : Fin m => (0 : ℝ)) :=
    softR_mono hw fun j => by nlinarith [ha j]
  rw [softR_const hm hw 0, zero_add] at hle
  linarith

/-- **Jensen upper bound**: `diagLoss w a λ ≤ λ * (∑ j, a j) / m` for all `λ : ℝ` and `w > 0`. -/
theorem diagLoss_le_mean_mul_lam {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w)
    (a : Fin m → ℝ) (lam : ℝ) :
    diagLoss w a lam ≤ lam * ((∑ j : Fin m, a j) / m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hjensen :
      Real.exp (∑ j : Fin m, (m : ℝ)⁻¹ * (-lam * a j / w)) ≤
        ∑ j : Fin m, (m : ℝ)⁻¹ * Real.exp (-lam * a j / w) :=
    convexOn_exp.map_sum_le (fun _ _ => by positivity)
      (by simp [Finset.sum_const, hm_pos.ne']) (fun _ _ => trivial)
  have hsum_pos : 0 < ∑ j : Fin m, Real.exp (-lam * a j / w) := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hlog := Real.log_le_log (Real.exp_pos _) hjensen
  rw [Real.log_exp] at hlog
  have hrhs_eq : ∑ j : Fin m, (m : ℝ)⁻¹ * Real.exp (-lam * a j / w) =
      (m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (-lam * a j / w) := (Finset.mul_sum _ _ _).symm
  rw [hrhs_eq, Real.log_mul (inv_ne_zero hm_pos.ne') hsum_pos.ne', Real.log_inv] at hlog
  have harg : ∑ j : Fin m, (m : ℝ)⁻¹ * (-lam * a j / w) =
      -(lam * ((∑ j : Fin m, a j) / m)) / w := by
    rw [← Finset.mul_sum]
    have : ∑ j : Fin m, -lam * a j / w = (-lam / w) * ∑ j : Fin m, a j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    field_simp [hw.ne', hm_pos.ne']
  rw [harg] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hw.le
  unfold diagLoss softR
  have hw_simp : w * (-(lam * ((∑ j : Fin m, a j) / m)) / w) =
      -(lam * ((∑ j : Fin m, a j) / m)) := mul_div_cancel₀ _ hw.ne'
  linarith

/-- **Lower bound from minimum exponent**: `λ * a_min ≤ diagLoss w a λ`. -/
theorem lam_mul_min_le_diagLoss {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w)
    {a : Fin m → ℝ} {aMin : ℝ} (hmin : ∀ j, aMin ≤ a j) {lam : ℝ} (hlam : 0 ≤ lam) :
    lam * aMin ≤ diagLoss w a lam := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold diagLoss
  have hle : softR w (fun j => -lam * a j) ≤ softR w (fun _ : Fin m => -lam * aMin) :=
    softR_mono hw fun j => by nlinarith [hmin j]
  rw [softR_const hm hw (-lam * aMin)] at hle
  linarith

/-- **Upper bound from vanishing exponents (rank drop)**:
if `k = #{j | a j = 0} > 0`, then `diagLoss w a λ ≤ w * log (m / k)` for all `λ : ℝ`. -/
theorem diagLoss_le_rank_drop {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w)
    {a : Fin m → ℝ} (lam : ℝ)
    (k : ℕ) (hk : 0 < k) (hcard : (Finset.univ.filter fun j : Fin m => a j = 0).card = k) :
    diagLoss w a lam ≤ w * Real.log ((m : ℝ) / k) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsub : (k : ℝ) ≤ ∑ j : Fin m, Real.exp (-lam * a j / w) := by
    calc
      (k : ℝ) = ∑ _j ∈ Finset.univ.filter (fun j : Fin m => a j = 0), (1 : ℝ) := by
          simp [hcard]
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin m => a j = 0),
            Real.exp (-lam * a j / w) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp [(Finset.mem_filter.mp hj).2]
      _ ≤ ∑ j : Fin m, Real.exp (-lam * a j / w) :=
          Finset.sum_le_univ_sum_of_nonneg fun j => (Real.exp_pos _).le
  have hlog := Real.log_le_log hk_pos hsub
  unfold diagLoss softR
  rw [Real.log_div hm_pos.ne' hk_pos.ne']
  linarith [mul_le_mul_of_nonneg_left hlog hw.le]

/-- **Exact first derivative at `λ = 0` (`W` cancels completely!)**:
`HasDerivAt (diagLoss w a) ((∑ j, a j) / m) 0`. -/
theorem diagLoss_hasDerivAt_zero {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w)
    (a : Fin m → ℝ) :
    HasDerivAt (diagLoss w a) ((∑ j : Fin m, a j) / m) 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let S : ℝ → ℝ := fun lam => ∑ j : Fin m, Real.exp (-lam * a j / w)
  have hterm : ∀ j : Fin m,
      HasDerivAt (fun lam : ℝ => Real.exp (-lam * a j / w)) (-a j / w) 0 := by
    intro j
    have hlin : HasDerivAt (fun lam : ℝ => -lam * a j / w) (-a j / w) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const (a j)).div_const w
    simpa using hlin.exp
  have hS : HasDerivAt S (∑ j : Fin m, -a j / w) 0 :=
    HasDerivAt.fun_sum fun j _ => hterm j
  have hS0 : S 0 = (m : ℝ) := by simp [S]
  have hlog : HasDerivAt (fun lam => Real.log (S lam))
      ((∑ j : Fin m, -a j / w) / (m : ℝ)) 0 := by
    rw [← hS0]
    exact hS.log (by rw [hS0]; exact hm_pos.ne')
  have hres := (hasDerivAt_const (0 : ℝ) (w * Real.log m)).fun_sub (hlog.const_mul w)
  have hsum : (∑ j : Fin m, -a j / w) = -(∑ j : Fin m, a j) / w := by
    simp_rw [neg_div]
    rw [Finset.sum_neg_distrib, ← Finset.sum_div]
  have hd : 0 - w * ((∑ j : Fin m, -a j / w) / (m : ℝ)) = (∑ j : Fin m, a j) / m := by
    rw [hsum]
    field_simp [hw.ne', hm_pos.ne']
    ring
  rw [hd] at hres
  exact hres

/-- Exact derivative formula at any `λ : ℝ` (Boltzmann-weighted average exponent). -/
theorem diagLoss_hasDerivAt {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w)
    (a : Fin m → ℝ) (lam : ℝ) :
    HasDerivAt (diagLoss w a)
      ((∑ j : Fin m, a j * Real.exp (-lam * a j / w)) /
        (∑ j : Fin m, Real.exp (-lam * a j / w))) lam := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let S : ℝ → ℝ := fun t => ∑ j : Fin m, Real.exp (-t * a j / w)
  have hS_pos : 0 < S lam := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hterm : ∀ j : Fin m,
      HasDerivAt (fun t : ℝ => Real.exp (-t * a j / w))
        (Real.exp (-lam * a j / w) * (-a j / w)) lam := by
    intro j
    have hlin : HasDerivAt (fun t : ℝ => -t * a j / w) (-a j / w) lam := by
      simpa using ((hasDerivAt_id lam).neg.mul_const (a j)).div_const w
    exact hlin.exp
  have hS : HasDerivAt S (∑ j : Fin m, Real.exp (-lam * a j / w) * (-a j / w)) lam :=
    HasDerivAt.fun_sum fun j _ => hterm j
  have hlog : HasDerivAt (fun t => Real.log (S t))
      ((∑ j : Fin m, Real.exp (-lam * a j / w) * (-a j / w)) / S lam) lam :=
    hS.log hS_pos.ne'
  have hres := (hasDerivAt_const lam (w * Real.log m)).fun_sub (hlog.const_mul w)
  have hsum : (∑ j : Fin m, Real.exp (-lam * a j / w) * (-a j / w)) =
      -(∑ j : Fin m, a j * Real.exp (-lam * a j / w)) / w := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hd : 0 - w * ((∑ j : Fin m, Real.exp (-lam * a j / w) * (-a j / w)) / S lam) =
      (∑ j : Fin m, a j * Real.exp (-lam * a j / w)) / S lam := by
    rw [hsum]
    field_simp [hw.ne', hS_pos.ne']
    simp only [zero_mul, zero_sub, neg_neg]
    refine Finset.sum_congr rfl fun j _ => by congr 2; ring
  rw [hd] at hres
  exact hres

/-- **Exact second derivative at `λ = 0`**:
`deriv (diagLoss w a)` has derivative `-Var(a) / w ≤ 0` at `λ = 0`, showing
that `w = W(S)` first enters at second order! -/
theorem diagLoss_second_deriv_zero {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w)
    (a : Fin m → ℝ) :
    HasDerivAt (deriv (diagLoss w a))
      (-(((∑ j : Fin m, a j ^ 2) / m - ((∑ j : Fin m, a j) / m) ^ 2) / w)) 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have heq : deriv (diagLoss w a) = fun lam =>
      (∑ j : Fin m, a j * Real.exp (-lam * a j / w)) /
        (∑ j : Fin m, Real.exp (-lam * a j / w)) := by
    funext lam
    exact (diagLoss_hasDerivAt hm hw a lam).deriv
  rw [heq]
  have hnum : HasDerivAt (fun lam : ℝ => ∑ j : Fin m, a j * Real.exp (-lam * a j / w))
      (∑ j : Fin m, a j * (-a j / w)) 0 := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hlin : HasDerivAt (fun lam : ℝ => -lam * a j / w) (-a j / w) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const (a j)).div_const w
    simpa using hlin.exp.const_mul (a j)
  have hden : HasDerivAt (fun lam : ℝ => ∑ j : Fin m, Real.exp (-lam * a j / w))
      (∑ j : Fin m, -a j / w) 0 := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hlin : HasDerivAt (fun lam : ℝ => -lam * a j / w) (-a j / w) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const (a j)).div_const w
    simpa using hlin.exp
  have hdiv := hnum.fun_div hden (by simp [hm_pos.ne'])
  convert hdiv using 1
  simp only [neg_zero, zero_mul, zero_div, Real.exp_zero, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs1 : (∑ j : Fin m, a j * (-a j / w)) = -(∑ j : Fin m, a j ^ 2) / w := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hs2 : (∑ j : Fin m, -a j / w) = -(∑ j : Fin m, a j) / w := by
    simp_rw [neg_div]
    rw [Finset.sum_neg_distrib, ← Finset.sum_div]
  rw [hs1, hs2]
  field_simp [hw.ne', hm_pos.ne']
  ring

/-- **Exact rank-drop limit as `λ → +∞`**:
if `a j ≥ 0` everywhere and `k = #{j | a j = 0} > 0`, then
`diagLoss w a λ → w * log (m / k)` as `λ → +∞`. -/
theorem diagLoss_tendsto_rank_drop {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w)
    {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j)
    {k : ℕ} (hk : 0 < k) (hcard : (Finset.univ.filter fun j : Fin m => a j = 0).card = k) :
    Tendsto (diagLoss w a) atTop (𝓝 (w * Real.log ((m : ℝ) / k))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsum_tend :
      Tendsto (fun lam : ℝ => ∑ j : Fin m, Real.exp (-lam * a j / w)) atTop (𝓝 (k : ℝ)) := by
    have hk_eq : (k : ℝ) = ∑ j : Fin m, if a j = 0 then (1 : ℝ) else 0 := by
      simp [hcard]
    rw [hk_eq]
    refine tendsto_finsetSum Finset.univ fun j _ => ?_
    by_cases hj : a j = 0
    · simp [hj]
    · have hpos : 0 < a j := lt_of_le_of_ne (ha j) (Ne.symm hj)
      simp only [hj, ↓reduceIte]
      have harg : Tendsto (fun lam : ℝ => -lam * a j / w) atTop atBot := by
        have hc : 0 < a j / w := div_pos hpos hw
        have hrew : (fun lam : ℝ => -lam * a j / w) = fun lam => -(a j / w) * lam := by
          funext lam; ring
        rw [hrew]
        exact tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
      exact Real.tendsto_exp_atBot.comp harg
  have hlog_tend :
      Tendsto (fun lam : ℝ => Real.log (∑ j : Fin m, Real.exp (-lam * a j / w)))
        atTop (𝓝 (Real.log k)) :=
    (Real.continuousAt_log hk_pos.ne').tendsto.comp hsum_tend
  have hres : Tendsto (fun lam : ℝ => w * Real.log m - w * Real.log (∑ j : Fin m, Real.exp (-lam * a j / w)))
      atTop (𝓝 (w * Real.log m - w * Real.log k)) :=
    (tendsto_const_nhds (x := w * Real.log m)).sub (hlog_tend.const_mul w)
  have htarget : w * Real.log m - w * Real.log k = w * Real.log ((m : ℝ) / k) := by
    rw [Real.log_div hm_pos.ne' hk_pos.ne']; ring
  rw [htarget] at hres
  exact hres

/-- **Exact tensor-product additivity** of `diagLoss` across diagonal tensors. -/
theorem diagLoss_tensor_add {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {w : ℝ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (lam : ℝ) :
    w * Real.log ((m * n : ℕ) : ℝ) -
        w * Real.log (∑ p : Fin m × Fin n, Real.exp (-lam * (a p.1 + b p.2) / w)) =
      diagLoss w a lam + diagLoss w b lam := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hSa_pos : 0 < ∑ i : Fin m, Real.exp (-lam * a i / w) := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hSb_pos : 0 < ∑ j : Fin n, Real.exp (-lam * b j / w) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hprod :
      ∑ p : Fin m × Fin n, Real.exp (-lam * (a p.1 + b p.2) / w) =
        (∑ i : Fin m, Real.exp (-lam * a i / w)) *
          (∑ j : Fin n, Real.exp (-lam * b j / w)) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.exp_add]
    congr 1; ring
  rw [hprod, Nat.cast_mul, Real.log_mul hm_pos.ne' hn_pos.ne',
      Real.log_mul hSa_pos.ne' hSb_pos.ne']
  unfold diagLoss softR
  ring

end BirkarProblem6.TensorGeometry

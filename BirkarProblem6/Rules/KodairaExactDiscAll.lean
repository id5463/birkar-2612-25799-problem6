import Mathlib
import BirkarProblem6.Rules.KodairaExactDiscValuation

/-!
# Exact Discriminant Valuation `v_π(Δ)` for `I_n*` (`n ≥ 1`) and All Kodaira Types (`2, 3 ∈ Rˣ`)

Completes `BirkarProblem6.Rules.KodairaExactDiscValuation` (which proved exact `v_π(Δ)` for the
six rigid additive Kodaira types `II, III, IV, IV*, III*, II*` and `I₀*` on short Weierstrass
models) to **all Kodaira types**, including the entire non-rigid additive series `I_n*` (`n ≥ 1`)
on **arbitrary** (not necessarily short-form) Weierstrass curves over any DVR `(R, π)` with
`IsUnit (2 : R)` and `IsUnit (3 : R)`:

1. **`isType_Istar_pos_exact_ord_delta`** (general Weierstrass curves, NO short-form assumption,
   NO Hensel's lemma, NO perfect residue field):
   for every `n ≥ 1` and every `V : WeierstrassCurve R`,
   `IsType π V (.Istar n) → π ^ (n + 6) ∣ V.Δ ∧ ¬ π ^ (n + 7) ∣ V.Δ`.
   Proof: complete the square `(s, t) = (-a₁/2, -a₃/2)` to reduce to `a₁ = a₃ = 0`; `¬ Depth 7`
   forces `v_π(a₂) = 1`; for odd `n = 2k + 1`, `¬ Star (2k + 2)` forces `v_π(a₆) = 2k + 4`, so
   `-64 a₂³ a₆` dominates `W.Δ` with exact valuation `2k + 7 = n + 6`; for even `n = 2k` (`k ≥ 1`),
   `¬ Star (2k + 1)` forces `v_π(a₄² - 4 a₂ a₆) = 2k + 4` (else shifting `r = -π^{k+1} a₄/(2 a₂)`
   achieves `Star (2k + 1)`), so `16 a₂² (a₄² - 4 a₂ a₆)` dominates `W.Δ` with exact valuation
   `2k + 6 = n + 6`.
2. **`isType_I0_short_iff`** and **`isType_I_pos_short_iff`**: exact short-form characterizations
   of `I₀` and `I_n` (`n ≥ 1`).
3. **`isType_Istar_pos_short_val_f_g`**: for every short model `V = mk 0 0 0 f g` of type `I_n*`
   (`n ≥ 1`), `v_π(f) = 2`, `v_π(g) = 3`, and `v_π(Δ) = n + 6` (so `j = 1728 · 4 f³ / Δ` has exact
   pole order `n = v_π(Δ) - 6`).
4. **`short_isType_exact_ord_delta`**: **Unified exact `v_π(Δ) = (toKodairaFiber T).ordDelta`
   theorem for every single `T : Kodaira`** (`I n`, `II`, `III`, `IV`, `Istar n`, `IVstar`,
   `Obj13`, `IIstar`) on short Weierstrass models over any DVR with `2, 3 ∈ Rˣ`.
5. **Converse / sharpness corollaries**:
   - `short_ord_delta_not_rigid_additive` (`v_π(Δ) ∈ {1, 5, 7, 11}` excludes all six rigid
     additive types);
   - `short_ord_delta_ten_additive_iff_IIstar` (`v_π(Δ) = 10 ∧ π³ ∣ f ↔ T = .IIstar`);
   - `short_isType_delta_lct_sharp` (links directly to `isType_delta_lct_bound`: every bad-reduction
     short model with `v_π(Δ) ≤ 24` satisfies `1 / 60 ≤ deltaLct`, with exact `v_π(Δ) = ordDelta T`,
     and attains `1 / 60` iff `T = .IIstar`).

## Honest scope

Requires `IsUnit (2 : R)` and `IsUnit (3 : R)` (residue characteristic `≠ 2, 3`). No char 2/3
equality is claimed.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Rules.KodairaExactDiscAll

open WeierstrassCurve IsLocalRing
open BirkarProblem6.Ports.Gln.Kodaira
open BirkarProblem6.Rules.KodairaStratifiedBridge
open BirkarProblem6.Rules.KodairaExactDiscValuation
open BirkarProblem6.StringTheory

section GeneralDVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {π : R} (hπ : Irreducible π)
variable (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))

private theorem dvd_iff_of_unit_mul' {u x y : R} (hu : IsUnit u) : x ∣ u * y ↔ x ∣ y := by
  obtain ⟨w, rfl⟩ := hu
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨((w⁻¹ : Rˣ) : R) * z, ?_⟩
    calc y = ((w⁻¹ : Rˣ) : R) * (w * y) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((w⁻¹ : Rˣ) : R) * (x * z) := by rw [hz]
      _ = x * (((w⁻¹ : Rˣ) : R) * z) := by ring
  · exact fun h => dvd_mul_of_dvd_right h (w : R)

include hπ in
private theorem isUnit_of_not_dvd {x : R} (hx : ¬ π ∣ x) : IsUnit x := by
  apply IsLocalRing.notMem_maximalIdeal.mp
  intro hm
  apply hx
  rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
  exact hm

include hπ in
private theorem not_pow_succ_dvd_of_exact_sum {e : ℕ} {lead rest : R}
    (h1 : π ^ e ∣ lead) (h2 : ¬ π ^ (e + 1) ∣ lead) (hr : π ^ (e + 1) ∣ rest) :
    π ^ e ∣ lead + rest ∧ ¬ π ^ (e + 1) ∣ lead + rest := by
  refine ⟨dvd_add h1 ((pow_dvd_pow π (Nat.le_succ e)).trans hr), fun hsum => h2 ?_⟩
  have := dvd_sub hsum hr
  simpa using this

private theorem pow_dvd_mul_add' {a b : ℕ} {x y : R} (ha : π ^ a ∣ x) (hb : π ^ b ∣ y) :
    π ^ (a + b) ∣ x * y := by
  rw [pow_add]
  exact mul_dvd_mul ha hb

private theorem pow_dvd_pow_mul' {a k : ℕ} {x : R} (hx : π ^ a ∣ x) :
    π ^ (k * a) ∣ x ^ k := by
  rw [mul_comm, pow_mul]
  exact pow_dvd_pow_of_dvd hx k

private theorem dvd_of_le_pow {a b : ℕ} {x : R} (hab : a ≤ b) (hx : π ^ b ∣ x) :
    π ^ a ∣ x :=
  (pow_dvd_pow π hab).trans hx

include hπ in
private theorem delta_eq_of_a1_a3_zero (W : WeierstrassCurve R) (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) :
    W.Δ = -64 * W.a₂ ^ 3 * W.a₆ + 16 * W.a₂ ^ 2 * W.a₄ ^ 2 -
      64 * W.a₄ ^ 3 - 432 * W.a₆ ^ 2 + 288 * W.a₂ * W.a₄ * W.a₆ := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha₁, ha₃]
  ring

include hπ h2 in
/-- **Exact discriminant valuation for all `I_n*` (`n ≥ 1`)** on arbitrary Weierstrass curves
over any DVR `(R, π)` with `IsUnit (2 : R)` (note: `IsUnit 3` is not even needed here!). -/
theorem isType_Istar_pos_exact_ord_delta {V : WeierstrassCurve R} {n : ℕ} (hn : 1 ≤ n)
    (ht : IsType π V (.Istar n)) :
    π ^ (n + 6) ∣ V.Δ ∧ ¬ π ^ (n + 7) ∣ V.Δ := by
  have hstar : Star π V n := (ht.2.2 n).2 rfl |>.1
  have hnot_succ : ¬ Star π V (n + 1) := (ht.2.2 n).2 rfl |>.2
  have hnot_d7 : ¬ Depth π V 7 := ht.2.1
  obtain ⟨γ, hγ1, hγ2, hγ3, hγ4, hγ6⟩ := hstar
  set W := γ • V
  -- Complete the square `(s, t) = (-W.a₁ / 2, -W.a₃ / 2)` to kill `a₁` and `a₃`.
  let inv2 : R := (h2.unit⁻¹ : Rˣ)
  have h2inv : 2 * inv2 = 1 := by
    change (h2.unit : R) * ((h2.unit⁻¹ : Rˣ) : R) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  let γ₀ : VariableChange R := ⟨1, 0, -inv2 * W.a₁, -inv2 * W.a₃⟩
  set W' := γ₀ • W
  have hΔ_eq : ∀ (x : ℕ), π ^ x ∣ V.Δ ↔ π ^ x ∣ W'.Δ := fun x => by
    have h1 : W' = (γ₀ * γ) • V := (mul_smul γ₀ γ V).symm
    rw [h1, WeierstrassCurve.variableChange_Δ, ← Units.val_pow_eq_pow_val, Units.dvd_mul_left]
  have hW'_a1 : W'.a₁ = 0 := by
    dsimp only [W', γ₀]
    simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination -W.a₁ * h2inv
  have hW'_a3 : W'.a₃ = 0 := by
    dsimp only [W', γ₀]
    simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul, zero_mul, add_zero]
    linear_combination -W.a₃ * h2inv
  have hW'_a2 : π ^ 1 ∣ W'.a₂ := by
    have heq : W'.a₂ = W.a₂ + inv2 * W.a₁ ^ 2 - inv2 ^ 2 * W.a₁ ^ 2 := by
      dsimp only [W', γ₀]
      simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul]
      ring
    rw [heq]
    have ha1_sq : π ^ 1 ∣ W.a₁ ^ 2 := dvd_of_le_pow (by decide : 1 ≤ 2) (pow_dvd_pow_mul' hγ1)
    exact dvd_sub (dvd_add hγ2 (dvd_mul_of_dvd_right ha1_sq _)) (dvd_mul_of_dvd_right ha1_sq _)
  have hW'_a4 : π ^ ((n + 5) / 2) ∣ W'.a₄ := by
    have heq : W'.a₄ = W.a₄ + 2 * inv2 * (W.a₁ * W.a₃) - 2 * inv2 ^ 2 * (W.a₁ * W.a₃) := by
      dsimp only [W', γ₀]
      simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul]
      ring
    rw [heq]
    have h13 : π ^ ((n + 5) / 2) ∣ W.a₁ * W.a₃ :=
      dvd_of_le_pow (by omega : (n + 5) / 2 ≤ 1 + (n + 4) / 2) (pow_dvd_mul_add' hγ1 hγ3)
    exact dvd_sub (dvd_add hγ4 (dvd_mul_of_dvd_right h13 _)) (dvd_mul_of_dvd_right h13 _)
  have hW'_a6 : π ^ (n + 3) ∣ W'.a₆ := by
    have heq : W'.a₆ = W.a₆ + inv2 * W.a₃ ^ 2 - inv2 ^ 2 * W.a₃ ^ 2 := by
      dsimp only [W', γ₀]
      simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul]
      ring
    rw [heq]
    have h3sq : π ^ (n + 3) ∣ W.a₃ ^ 2 :=
      dvd_of_le_pow (by omega : n + 3 ≤ 2 * ((n + 4) / 2)) (pow_dvd_pow_mul' hγ3)
    exact dvd_sub (dvd_add hγ6 (dvd_mul_of_dvd_right h3sq _)) (dvd_mul_of_dvd_right h3sq _)
  -- `¬ Depth π V 7` forces `¬ π ^ 2 ∣ W'.a₂`.
  have hW'_a2_not2 : ¬ π ^ 2 ∣ W'.a₂ := by
    intro h2d
    apply hnot_d7
    refine ⟨γ₀ * γ, ?_, ?_, ?_, ?_, ?_⟩
    · show π ^ 1 ∣ ((γ₀ * γ) • V).a₁
      rw [mul_smul, show γ₀ • γ • V = W' from rfl, hW'_a1]; exact dvd_zero _
    · show π ^ 2 ∣ ((γ₀ * γ) • V).a₂
      rw [mul_smul, show γ₀ • γ • V = W' from rfl]; exact h2d
    · show π ^ 2 ∣ ((γ₀ * γ) • V).a₃
      rw [mul_smul, show γ₀ • γ • V = W' from rfl, hW'_a3]; exact dvd_zero _
    · show π ^ 3 ∣ ((γ₀ * γ) • V).a₄
      rw [mul_smul, show γ₀ • γ • V = W' from rfl]
      exact dvd_of_le_pow (by omega : 3 ≤ (n + 5) / 2) hW'_a4
    · show π ^ 4 ∣ ((γ₀ * γ) • V).a₆
      rw [mul_smul, show γ₀ • γ • V = W' from rfl]
      exact dvd_of_le_pow (by omega : 4 ≤ n + 3) hW'_a6
  obtain ⟨u2, hu2⟩ : ∃ u2 : R, W'.a₂ = π * u2 := by simpa only [pow_one] using hW'_a2
  have hu2_ndvd : ¬ π ∣ u2 := fun ⟨q, hq⟩ => hW'_a2_not2 ⟨q, by rw [hu2, hq, pow_two]; ring⟩
  have hu2_unit : IsUnit u2 := isUnit_of_not_dvd hπ hu2_ndvd
  have hW'_Δ : W'.Δ = -64 * W'.a₂ ^ 3 * W'.a₆ + 16 * W'.a₂ ^ 2 * W'.a₄ ^ 2 -
      64 * W'.a₄ ^ 3 - 432 * W'.a₆ ^ 2 + 288 * W'.a₂ * W'.a₄ * W'.a₆ :=
    delta_eq_of_a1_a3_zero hπ W' hW'_a1 hW'_a3
  rw [hΔ_eq (n + 6), hΔ_eq (n + 7)]
  -- Split `n` by parity: `n = 2k + 1` (odd) vs `n = 2k` (`k ≥ 1`, even).
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- Even case: `n = 2k` with `k ≥ 1`.
    have hk_pos : 1 ≤ k := by omega
    have hn_eq : n = 2 * k := by omega
    subst hn_eq
    have ha4_k : π ^ (k + 2) ∣ W'.a₄ := by
      have : (2 * k + 5) / 2 = k + 2 := by omega
      rwa [this] at hW'_a4
    have ha6_k : π ^ (2 * k + 3) ∣ W'.a₆ := hW'_a6
    obtain ⟨c4, hc4⟩ := ha4_k
    obtain ⟨c6, hc6⟩ := ha6_k
    -- `¬ Star (2k + 1)` forces `¬ π ∣ (c4² - 4 u2 c6)`.
    have hdisc_ndvd : ¬ π ∣ (c4 ^ 2 - 4 * u2 * c6) := by
      intro hd
      apply hnot_succ
      let u2inv : R := (hu2_unit.unit⁻¹ : Rˣ)
      have hu2_mul : u2 * u2inv = 1 := by
        change (hu2_unit.unit : R) * ((hu2_unit.unit⁻¹ : Rˣ) : R) = 1
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      let r0 : R := -inv2 * u2inv * c4
      let γ₁ : VariableChange R := ⟨1, π ^ (k + 1) * r0, 0, 0⟩
      refine ⟨γ₁ * (γ₀ * γ), ?_, ?_, ?_, ?_, ?_⟩
      · show π ^ ((2 * k + 1 + 11) / 12) ∣ ((γ₁ * (γ₀ * γ)) • V).a₁
        rw [mul_smul, show (γ₀ * γ) • V = W' from rfl]
        simp only [γ₁, variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
          hW'_a1, mul_zero, add_zero]
        exact dvd_zero _
      · show π ^ 1 ∣ ((γ₁ * (γ₀ * γ)) • V).a₂
        rw [mul_smul, show (γ₀ * γ) • V = W' from rfl]
        simp only [γ₁, variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
          hW'_a1, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), pow_one]
        exact dvd_add (by rw [hu2]; exact dvd_mul_right _ _)
          (dvd_mul_of_dvd_right (dvd_of_le_pow (by omega : 1 ≤ k + 1) (dvd_mul_right _ _)) 3)
      · show π ^ ((2 * k + 1 + 4) / 2) ∣ ((γ₁ * (γ₀ * γ)) • V).a₃
        rw [mul_smul, show (γ₀ * γ) • V = W' from rfl]
        simp only [γ₁, variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
          hW'_a1, hW'_a3, mul_zero, add_zero]
        exact dvd_zero _
      · show π ^ ((2 * k + 1 + 5) / 2) ∣ ((γ₁ * (γ₀ * γ)) • V).a₄
        have hidx : (2 * k + 1 + 5) / 2 = k + 3 := by omega
        rw [hidx, mul_smul, show (γ₀ * γ) • V = W' from rfl]
        have heq : (γ₁ • W').a₄ = 3 * π ^ (2 * k + 2) * r0 ^ 2 := by
          dsimp only [γ₁]
          simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
            hW'_a1, hW'_a3, mul_zero, sub_zero]
          rw [hc4, hu2]
          have hlin2 : c4 + 2 * u2 * r0 = 0 := by
            have h2u : 2 * inv2 * (u2 * u2inv) = 1 := by rw [h2inv, hu2_mul, mul_one]
            dsimp only [r0]
            linear_combination -c4 * h2u
          calc π ^ (k + 2) * c4 + 2 * (π ^ (k + 1) * r0) * (π * u2) +
                3 * (π ^ (k + 1) * r0) ^ 2
              = π ^ (k + 2) * (c4 + 2 * u2 * r0) + 3 * π ^ (2 * k + 2) * r0 ^ 2 := by ring
            _ = 3 * π ^ (2 * k + 2) * r0 ^ 2 := by rw [hlin2]; ring
        rw [heq]
        have hdvd_pow : π ^ (k + 3) ∣ π ^ (2 * k + 2) := pow_dvd_pow π (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd_pow 3) _
      · show π ^ (2 * k + 1 + 3) ∣ ((γ₁ * (γ₀ * γ)) • V).a₆
        have hidx : 2 * k + 1 + 3 = 2 * k + 4 := by omega
        rw [hidx, mul_smul, show (γ₀ * γ) • V = W' from rfl]
        have heq : (γ₁ • W').a₆ = π ^ (2 * k + 3) * (c6 + r0 * c4 + r0 ^ 2 * u2) +
            π ^ (3 * k + 3) * r0 ^ 3 := by
          dsimp only [γ₁]
          simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
            hW'_a1, hW'_a3, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)]
          rw [hc6, hc4, hu2]; ring
        rw [heq]
        have hquad : π ∣ c6 + r0 * c4 + r0 ^ 2 * u2 := by
          have h4u_unit : IsUnit (4 * u2) := (isUnit_4' h2).mul hu2_unit
          have h4u_eq : 4 * u2 * (c6 + r0 * c4 + r0 ^ 2 * u2) = -(c4 ^ 2 - 4 * u2 * c6) := by
            have h2r : 2 * u2 * r0 = -c4 := by
              have h2u : 2 * inv2 * (u2 * u2inv) = 1 := by rw [h2inv, hu2_mul, mul_one]
              dsimp only [r0]
              linear_combination -c4 * h2u
            linear_combination (2 * u2 * r0 + c4) * h2r
          exact (dvd_iff_of_unit_mul' h4u_unit).mp (h4u_eq ▸ dvd_neg.mpr hd)
        have hterm1 : π ^ (2 * k + 4) ∣ π ^ (2 * k + 3) * (c6 + r0 * c4 + r0 ^ 2 * u2) := by
          rw [show 2 * k + 4 = (2 * k + 3) + 1 by omega, pow_succ]
          exact mul_dvd_mul_left _ hquad
        have hterm2 : π ^ (2 * k + 4) ∣ π ^ (3 * k + 3) * r0 ^ 3 :=
          dvd_mul_of_dvd_left (pow_dvd_pow π (by omega)) _
        exact dvd_add hterm1 hterm2
    -- Now `16 a₂² (a₄² - 4 a₂ a₆) = π^{2k+6} * (16 u2² (c4² - 4 u2 c6))` strictly dominates `W'.Δ`.
    have hsplit : W'.Δ = π ^ (2 * k + 6) * (16 * u2 ^ 2 * (c4 ^ 2 - 4 * u2 * c6)) +
        (-64 * W'.a₄ ^ 3 - 432 * W'.a₆ ^ 2 + 288 * W'.a₂ * W'.a₄ * W'.a₆) := by
      rw [hW'_Δ, hu2, hc4, hc6]; ring
    rw [hsplit]
    have hcoeff_unit : IsUnit (16 * u2 ^ 2) := by
      rw [show (16 : R) = 2 ^ 4 by norm_num]
      exact (h2.pow 4).mul (hu2_unit.pow 2)
    have hlead_ndvd : ¬ π ^ (2 * k + 7) ∣ π ^ (2 * k + 6) * (16 * u2 ^ 2 * (c4 ^ 2 - 4 * u2 * c6)) := by
      intro h
      have h1 : π ∣ 16 * u2 ^ 2 * (c4 ^ 2 - 4 * u2 * c6) := by
        rw [show 2 * k + 7 = (2 * k + 6) + 1 by omega, pow_succ] at h
        exact (mul_dvd_mul_iff_left (pow_ne_zero (2 * k + 6) hπ.ne_zero)).mp h
      exact hdisc_ndvd ((dvd_iff_of_unit_mul' hcoeff_unit).mp h1)
    have hrest_dvd : π ^ (2 * k + 7) ∣
        (-64 * W'.a₄ ^ 3 - 432 * W'.a₆ ^ 2 + 288 * W'.a₂ * W'.a₄ * W'.a₆) := by
      have ha4_k' : π ^ (k + 2) ∣ W'.a₄ := ⟨c4, hc4⟩
      have ha6_k' : π ^ (2 * k + 3) ∣ W'.a₆ := ⟨c6, hc6⟩
      have t1 : π ^ (2 * k + 7) ∣ -64 * W'.a₄ ^ 3 :=
        dvd_mul_of_dvd_right (dvd_of_le_pow (by omega : 2 * k + 7 ≤ 3 * (k + 2))
          (pow_dvd_pow_mul' ha4_k')) _
      have t2 : π ^ (2 * k + 7) ∣ 432 * W'.a₆ ^ 2 :=
        dvd_mul_of_dvd_right (dvd_of_le_pow (by omega : 2 * k + 7 ≤ 2 * (2 * k + 3))
          (pow_dvd_pow_mul' ha6_k')) _
      have t3 : π ^ (2 * k + 7) ∣ 288 * W'.a₂ * W'.a₄ * W'.a₆ := by
        rw [show 288 * W'.a₂ * W'.a₄ * W'.a₆ = 288 * (W'.a₂ * (W'.a₄ * W'.a₆)) by ring]
        exact dvd_mul_of_dvd_right (dvd_of_le_pow (by omega : 2 * k + 7 ≤ 1 + ((k + 2) + (2 * k + 3)))
          (pow_dvd_mul_add' hW'_a2 (pow_dvd_mul_add' ha4_k' ha6_k'))) _
      exact dvd_add (dvd_sub t1 t2) t3
    exact not_pow_succ_dvd_of_exact_sum hπ (dvd_mul_right _ _) hlead_ndvd hrest_dvd
  · -- Odd case: `n = 2k + 1` (`k : ℕ`).
    subst hk
    have ha4_k : π ^ (k + 3) ∣ W'.a₄ := by
      have : (2 * k + 1 + 5) / 2 = k + 3 := by omega
      rwa [this] at hW'_a4
    have ha6_k : π ^ (2 * k + 4) ∣ W'.a₆ := by
      have : 2 * k + 1 + 3 = 2 * k + 4 := by omega
      rwa [this] at hW'_a6
    -- `¬ Star (2k + 2)` forces `¬ π^{2k+5} ∣ W'.a₆`.
    have ha6_not : ¬ π ^ (2 * k + 5) ∣ W'.a₆ := by
      intro ha6_big
      apply hnot_succ
      refine ⟨γ₀ * γ, ?_, ?_, ?_, ?_, ?_⟩
      · show π ^ 1 ∣ ((γ₀ * γ) • V).a₁
        rw [mul_smul, show (γ₀ * γ) • V = W' from rfl, hW'_a1]; exact dvd_zero _
      · show π ^ 1 ∣ ((γ₀ * γ) • V).a₂
        rw [mul_smul, show (γ₀ * γ) • V = W' from rfl]; exact hW'_a2
      · show π ^ ((2 * k + 1 + 1 + 4) / 2) ∣ ((γ₀ * γ) • V).a₃
        rw [mul_smul, show (γ₀ * γ) • V = W' from rfl, hW'_a3]; exact dvd_zero _
      · show π ^ ((2 * k + 1 + 1 + 5) / 2) ∣ ((γ₀ * γ) • V).a₄
        rw [mul_smul, show (γ₀ * γ) • V = W' from rfl]
        have : (2 * k + 1 + 1 + 5) / 2 = k + 3 := by omega
        rwa [this]
      · show π ^ (2 * k + 1 + 1 + 3) ∣ ((γ₀ * γ) • V).a₆
        rw [mul_smul, show (γ₀ * γ) • V = W' from rfl]
        have : 2 * k + 1 + 1 + 3 = 2 * k + 5 := by omega
        rwa [this]
    obtain ⟨c6, hc6⟩ := ha6_k
    have hc6_ndvd : ¬ π ∣ c6 := fun ⟨q, hq⟩ => ha6_not ⟨q, by rw [hc6, hq, pow_succ]; ring⟩
    have hsplit : W'.Δ = π ^ (2 * k + 7) * (-64 * u2 ^ 3 * c6) +
        (16 * W'.a₂ ^ 2 * W'.a₄ ^ 2 - 64 * W'.a₄ ^ 3 - 432 * W'.a₆ ^ 2 +
          288 * W'.a₂ * W'.a₄ * W'.a₆) := by
      rw [hW'_Δ, hu2, hc6]; ring
    rw [show 2 * k + 1 + 6 = 2 * k + 7 by omega, show 2 * k + 1 + 7 = 2 * k + 8 by omega, hsplit]
    have hcoeff_unit : IsUnit (-64 * u2 ^ 3) := by
      rw [show (64 : R) = 2 ^ 6 by norm_num]
      exact (h2.pow 6).neg.mul (hu2_unit.pow 3)
    have hlead_ndvd : ¬ π ^ (2 * k + 8) ∣ π ^ (2 * k + 7) * (-64 * u2 ^ 3 * c6) := by
      intro h
      have h1 : π ∣ -64 * u2 ^ 3 * c6 := by
        rw [show 2 * k + 8 = (2 * k + 7) + 1 by omega, pow_succ] at h
        exact (mul_dvd_mul_iff_left (pow_ne_zero (2 * k + 7) hπ.ne_zero)).mp h
      exact hc6_ndvd ((dvd_iff_of_unit_mul' hcoeff_unit).mp h1)
    have hrest_dvd : π ^ (2 * k + 8) ∣
        (16 * W'.a₂ ^ 2 * W'.a₄ ^ 2 - 64 * W'.a₄ ^ 3 - 432 * W'.a₆ ^ 2 +
          288 * W'.a₂ * W'.a₄ * W'.a₆) := by
      have ha6_k' : π ^ (2 * k + 4) ∣ W'.a₆ := ⟨c6, hc6⟩
      have t1 : π ^ (2 * k + 8) ∣ 16 * W'.a₂ ^ 2 * W'.a₄ ^ 2 := by
        rw [mul_assoc]
        exact dvd_mul_of_dvd_right (dvd_of_le_pow (by omega : 2 * k + 8 ≤ 2 * 1 + 2 * (k + 3))
          (pow_dvd_mul_add' (pow_dvd_pow_mul' hW'_a2) (pow_dvd_pow_mul' ha4_k))) _
      have t2 : π ^ (2 * k + 8) ∣ 64 * W'.a₄ ^ 3 :=
        dvd_mul_of_dvd_right (dvd_of_le_pow (by omega : 2 * k + 8 ≤ 3 * (k + 3))
          (pow_dvd_pow_mul' ha4_k)) _
      have t3 : π ^ (2 * k + 8) ∣ 432 * W'.a₆ ^ 2 :=
        dvd_mul_of_dvd_right (dvd_of_le_pow (by omega : 2 * k + 8 ≤ 2 * (2 * k + 4))
          (pow_dvd_pow_mul' ha6_k')) _
      have t4 : π ^ (2 * k + 8) ∣ 288 * W'.a₂ * W'.a₄ * W'.a₆ := by
        rw [show 288 * W'.a₂ * W'.a₄ * W'.a₆ = 288 * (W'.a₂ * (W'.a₄ * W'.a₆)) by ring]
        exact dvd_mul_of_dvd_right (dvd_of_le_pow (by omega : 2 * k + 8 ≤ 1 + ((k + 3) + (2 * k + 4)))
          (pow_dvd_mul_add' hW'_a2 (pow_dvd_mul_add' ha4_k ha6_k'))) _
      exact dvd_add (dvd_sub (dvd_sub t1 t2) t3) t4
    exact not_pow_succ_dvd_of_exact_sum hπ (dvd_mul_right _ _) hlead_ndvd hrest_dvd

/-! ## Short-form characterizations for `I₀`, `I_n`, `I_n*`, and unified all-Kodaira theorem -/

private theorem short_disc_eq' (f g : R) :
    (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ = -(16 : R) * (4 * f ^ 3 + 27 * g ^ 2) := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private theorem isUnit_neg16' (h2 : IsUnit (2 : R)) : IsUnit (-(16 : R)) := by
  rw [show (16 : R) = (2 : R) ^ 4 by norm_num]; exact (h2.pow 4).neg

private theorem isUnit_4' (h2 : IsUnit (2 : R)) : IsUnit (4 : R) := by
  rw [show (4 : R) = (2 : R) ^ 2 by norm_num]; exact h2.pow 2

private theorem isUnit_27' (h3 : IsUnit (3 : R)) : IsUnit (27 : R) := by
  rw [show (27 : R) = (3 : R) ^ 3 by norm_num]; exact h3.pow 3

include hπ h2 h3 in
/-- Short-form good reduction `I₀`: `IsType π (mk 0 0 0 f g) (.I 0) ↔ ¬ π ∣ Δ`. -/
theorem isType_I0_short_iff (f g : R) :
    IsType π (WeierstrassCurve.mk (0 : R) 0 0 f g) (.I 0) ↔
      ¬ π ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ := by
  constructor
  · intro ht
    simpa using ((ht.2.2 0).1 rfl).2
  · intro hndvd
    refine ⟨⟨1, by norm_num [Kodaira.depth], by norm_num [Kodaira.depth],
      by norm_num [Kodaira.depth], by norm_num [Kodaira.depth],
      by norm_num [Kodaira.depth]⟩, ?_, ?_⟩
    · intro hd
      have := dvd_Δ_of_depth hd
      exact hndvd (by simpa [Kodaira.depth] using this)
    · intro m
      refine ⟨fun hm => ?_, fun hm => by cases hm⟩
      cases hm
      exact ⟨by simp, by simpa using hndvd⟩

include hπ h2 h3 in
/-- Short-form multiplicative reduction `I_n` (`n ≥ 1`):
`IsType π (mk 0 0 0 f g) (.I n) ↔ ¬ π ∣ f ∧ ¬ π ∣ g ∧ π ^ n ∣ Δ ∧ ¬ π ^ (n + 1) ∣ Δ`. -/
theorem isType_I_pos_short_iff {n : ℕ} (hn : 1 ≤ n) (f g : R) :
    IsType π (WeierstrassCurve.mk (0 : R) 0 0 f g) (.I n) ↔
      ¬ π ∣ f ∧ ¬ π ∣ g ∧
        π ^ n ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ ∧
        ¬ π ^ (n + 1) ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ := by
  set V := WeierstrassCurve.mk (0 : R) 0 0 f g
  have hd1 : ¬ Depth π V 1 ↔ ¬ (π ∣ f ∧ π ∣ g) := by
    rw [depth_short_iff h2 h3 f g 1]; norm_num
  have hfg_of_dvd : π ∣ V.Δ → (π ∣ f ↔ π ∣ g) := fun hd => by
    rw [short_disc_eq'] at hd
    have hsum : π ∣ 4 * f ^ 3 + 27 * g ^ 2 := (dvd_iff_of_unit_mul' (isUnit_neg16' h2)).mp hd
    constructor
    · intro hf
      have h4 : π ∣ 4 * f ^ 3 := dvd_mul_of_dvd_right (dvd_pow hf (by decide)) 4
      have h27 : π ∣ 27 * g ^ 2 := by simpa using dvd_sub hsum h4
      exact hπ.prime.dvd_of_dvd_pow ((dvd_iff_of_unit_mul' (isUnit_27' h3)).mp h27)
    · intro hg
      have h27 : π ∣ 27 * g ^ 2 := dvd_mul_of_dvd_right (dvd_pow hg (by decide)) 27
      have h4 : π ∣ 4 * f ^ 3 := by simpa using dvd_sub hsum h27
      exact hπ.prime.dvd_of_dvd_pow ((dvd_iff_of_unit_mul' (isUnit_4' h2)).mp h4)
  constructor
  · intro ht
    obtain ⟨hdn, hdns⟩ := (ht.2.2 n).1 rfl
    have hbad : π ∣ V.Δ := by simpa only [pow_one] using dvd_of_le_pow hn hdn
    have hnot_fg : ¬ (π ∣ f ∧ π ∣ g) := hd1.mp ht.2.1
    have hnf : ¬ π ∣ f := fun hf => hnot_fg ⟨hf, (hfg_of_dvd hbad).mp hf⟩
    have hng : ¬ π ∣ g := fun hg => hnot_fg ⟨(hfg_of_dvd hbad).mpr hg, hg⟩
    exact ⟨hnf, hng, hdn, hdns⟩
  · rintro ⟨hnf, _, hdn, hdns⟩
    refine ⟨⟨1, by norm_num [Kodaira.depth], by norm_num [Kodaira.depth],
        by norm_num [Kodaira.depth], by norm_num [Kodaira.depth],
        by norm_num [Kodaira.depth]⟩,
      hd1.mpr (fun h => hnf h.1), ?_⟩
    intro m
    refine ⟨fun hm => ?_, fun hm => by cases hm⟩
    cases hm
    exact ⟨hdn, hdns⟩

include hπ h2 h3 in
/-- For every short Weierstrass model `V = mk 0 0 0 f g` of type `I_n*` (`n ≥ 1`) over a DVR
with `2, 3 ∈ Rˣ`, `v_π(f) = 2`, `v_π(g) = 3`, and `v_π(Δ) = n + 6` (so `j = 1728 · 4 f³ / Δ`
has exact pole order `n`). -/
theorem isType_Istar_pos_short_val_f_g {f g : R} {n : ℕ} (hn : 1 ≤ n)
    (ht : IsType π (WeierstrassCurve.mk (0 : R) 0 0 f g) (.Istar n)) :
    (π ^ 2 ∣ f ∧ ¬ π ^ 3 ∣ f) ∧
      (π ^ 3 ∣ g ∧ ¬ π ^ 4 ∣ g) ∧
      (π ^ (n + 6) ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ ∧
        ¬ π ^ (n + 7) ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ) := by
  set V := WeierstrassCurve.mk (0 : R) 0 0 f g
  obtain ⟨hΔn, hΔns⟩ := isType_Istar_pos_exact_ord_delta hπ h2 hn ht
  have ⟨hf2, hg3⟩ : π ^ 2 ∣ f ∧ π ^ 3 ∣ g := by
    have := (depth_short_iff h2 h3 f g 6).mp ht.1; norm_num at this; exact this
  have hΔ7 : π ^ 7 ∣ V.Δ := dvd_of_le_pow (by omega : 7 ≤ n + 6) hΔn
  have hsum7 : π ^ 7 ∣ 4 * f ^ 3 + 27 * g ^ 2 := by
    rw [short_disc_eq'] at hΔ7
    exact (dvd_iff_of_unit_mul' (isUnit_neg16' h2)).mp hΔ7
  have hnot_d7 : ¬ (π ^ 3 ∣ f ∧ π ^ 4 ∣ g) := by
    intro h
    exact ht.2.1 ((depth_short_iff h2 h3 f g 7).mpr (by norm_num; exact h))
  have hnf3 : ¬ π ^ 3 ∣ f := fun hf3 => by
    have h4 : π ^ 7 ∣ 4 * f ^ 3 :=
      dvd_mul_of_dvd_right (dvd_of_le_pow (by decide : 7 ≤ 3 * 3) (pow_dvd_pow_mul' hf3)) 4
    have h27 : π ^ 7 ∣ 27 * g ^ 2 := by simpa using dvd_sub hsum7 h4
    have hg2 : π ^ 7 ∣ g ^ 2 := (dvd_iff_of_unit_mul' (isUnit_27' h3)).mp h27
    obtain ⟨g0, rfl⟩ := hg3
    have h1 : π ∣ g0 ^ 2 := by
      rw [show (π ^ 3 * g0) ^ 2 = π ^ 6 * g0 ^ 2 by ring,
          show (7 : ℕ) = 6 + 1 by rfl, pow_succ] at hg2
      exact (mul_dvd_mul_iff_left (pow_ne_zero 6 hπ.ne_zero)).mp hg2
    have hg4 : π ^ 4 ∣ π ^ 3 * g0 := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]
      exact mul_dvd_mul_left _ (hπ.prime.dvd_of_dvd_pow h1)
    exact hnot_d7 ⟨hf3, hg4⟩
  have hng4 : ¬ π ^ 4 ∣ g := fun hg4 => by
    have h27 : π ^ 7 ∣ 27 * g ^ 2 :=
      dvd_mul_of_dvd_right (dvd_of_le_pow (by decide : 7 ≤ 2 * 4) (pow_dvd_pow_mul' hg4)) 27
    have h4 : π ^ 7 ∣ 4 * f ^ 3 := by simpa using dvd_sub hsum7 h27
    have hf3_dvd : π ^ 7 ∣ f ^ 3 := (dvd_iff_of_unit_mul' (isUnit_4' h2)).mp h4
    obtain ⟨f0, rfl⟩ := hf2
    have h1 : π ∣ f0 ^ 3 := by
      rw [show (π ^ 2 * f0) ^ 3 = π ^ 6 * f0 ^ 3 by ring,
          show (7 : ℕ) = 6 + 1 by rfl, pow_succ] at hf3_dvd
      exact (mul_dvd_mul_iff_left (pow_ne_zero 6 hπ.ne_zero)).mp hf3_dvd
    have hf3 : π ^ 3 ∣ π ^ 2 * f0 := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
      exact mul_dvd_mul_left _ (hπ.prime.dvd_of_dvd_pow h1)
    exact hnf3 hf3
  exact ⟨⟨hf2, hnf3⟩, ⟨hg3, hng4⟩, ⟨hΔn, hΔns⟩⟩

include hπ h2 h3 in
/-- **Complete exact `v_π(Δ)` equality for ALL Kodaira types `T : Kodaira`** on short Weierstrass
models over any DVR `(R, π)` with `IsUnit (2 : R)` and `IsUnit (3 : R)`:
`π ^ (toKodairaFiber T).ordDelta ∣ V.Δ ∧ ¬ π ^ ((toKodairaFiber T).ordDelta + 1) ∣ V.Δ`. -/
theorem short_isType_exact_ord_delta {f g : R} {T : Kodaira}
    (ht : IsType π (WeierstrassCurve.mk (0 : R) 0 0 f g) T) :
    π ^ (toKodairaFiber T).ordDelta ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ ∧
      ¬ π ^ ((toKodairaFiber T).ordDelta + 1) ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ := by
  cases T with
  | I n =>
    exact (ht.2.2 n).1 rfl
  | II =>
    exact isType_II_exact_ord_delta hπ h2 h3 ht
  | III =>
    exact isType_III_exact_ord_delta hπ h2 h3 ht
  | IV =>
    exact isType_IV_exact_ord_delta hπ h2 h3 ht
  | Istar n =>
    cases n with
    | zero =>
      have hstar : Star π (WeierstrassCurve.mk (0 : R) 0 0 f g) 0 := ((ht.2.2 0).2 rfl).1
      have hns : ¬ Star π (WeierstrassCurve.mk (0 : R) 0 0 f g) 1 := ((ht.2.2 0).2 rfl).2
      have h6 : π ^ 6 ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ := dvd_Δ_of_star hstar
      -- Use `ord_delta_six_iff_of_star` from `KodairaExactDiscValuation`.
      have hnot7 : ¬ π ^ 7 ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ := fun h7 => by
        obtain ⟨hf2, hg3⟩ : π ^ 2 ∣ f ∧ π ^ 3 ∣ g := by
          have := (depth_short_iff h2 h3 f g 6).mp ht.1; norm_num at this; exact this
        have hnot_d7 : ¬ (π ^ 3 ∣ f ∧ π ^ 4 ∣ g) := fun h =>
          ht.2.1 ((depth_short_iff h2 h3 f g 7).mpr (by norm_num; exact h))
        obtain ⟨f0, hf0⟩ := hf2
        obtain ⟨g0, hg0⟩ := hg3
        have hdvd_p : π ∣ 4 * f0 ^ 3 + 27 * g0 ^ 2 := by
          rw [short_disc_eq', hf0, hg0,
              show 4 * (π ^ 2 * f0) ^ 3 + 27 * (π ^ 3 * g0) ^ 2 =
                π ^ 6 * (4 * f0 ^ 3 + 27 * g0 ^ 2) by ring] at h7
          have h1 := (dvd_iff_of_unit_mul' (isUnit_neg16' h2)).mp h7
          rw [show (7 : ℕ) = 6 + 1 by rfl, pow_succ] at h1
          exact (mul_dvd_mul_iff_left (pow_ne_zero 6 hπ.ne_zero)).mp h1
        have hf0_ndvd : ¬ π ∣ f0 := fun ⟨q, hq⟩ => by
          have hf3 : π ^ 3 ∣ f := ⟨q, by rw [hf0, hq]; ring⟩
          have h4 : π ∣ 4 * f0 ^ 3 := dvd_mul_of_dvd_right (dvd_pow ⟨q, hq⟩ (by decide)) 4
          have h27 : π ∣ 27 * g0 ^ 2 := by simpa using dvd_sub hdvd_p h4
          have hg4 : π ^ 4 ∣ g := by
            obtain ⟨q', hq'⟩ := hπ.prime.dvd_of_dvd_pow ((dvd_iff_of_unit_mul' (isUnit_27' h3)).mp h27)
            exact ⟨q', by rw [hg0, hq']; ring⟩
          exact hnot_d7 ⟨hf3, hg4⟩
        -- Over `(R, π)` with `2 ∈ Rˣ`, `4 f₀³ + 27 g₀² ≡ 0 (mod π)` gives double root `r₀ = -3 g₀ / (2 f₀)`.
        have hf0_unit : IsUnit f0 := isUnit_of_not_dvd hπ hf0_ndvd
        let inv2 : R := (h2.unit⁻¹ : Rˣ)
        let invf : R := (hf0_unit.unit⁻¹ : Rˣ)
        have h2inv : 2 * inv2 = 1 := by
          change (h2.unit : R) * ((h2.unit⁻¹ : Rˣ) : R) = 1
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        have hfinv : f0 * invf = 1 := by
          change (hf0_unit.unit : R) * ((hf0_unit.unit⁻¹ : Rˣ) : R) = 1
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        let r0 : R := -3 * g0 * inv2 * invf
        have h2fr : 2 * f0 * r0 = -3 * g0 := by
          have h2u : 2 * inv2 * (f0 * invf) = 1 := by rw [h2inv, hfinv, mul_one]
          dsimp only [r0]
          linear_combination -3 * g0 * h2u
        let γ₁ : VariableChange R := ⟨1, π * r0, 0, 0⟩
        apply hns
        refine ⟨γ₁, ?_, ?_, ?_, ?_, ?_⟩
        · show π ^ 1 ∣ (γ₁ • WeierstrassCurve.mk 0 0 0 f g).a₁
          simp [γ₁, variableChange_def]
        · show π ^ 1 ∣ (γ₁ • WeierstrassCurve.mk 0 0 0 f g).a₂
          simp only [γ₁, variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
            mul_zero, sub_zero, zero_add, zero_pow (by decide : 2 ≠ 0), pow_one]
          exact dvd_mul_of_dvd_right (dvd_mul_right _ _) 3
        · show π ^ 2 ∣ (γ₁ • WeierstrassCurve.mk 0 0 0 f g).a₃
          simp [γ₁, variableChange_def]
        · show π ^ 3 ∣ (γ₁ • WeierstrassCurve.mk 0 0 0 f g).a₄
          simp only [γ₁, variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
            mul_zero, sub_zero, add_zero]
          rw [hf0, show π ^ 2 * f0 + 3 * (π * r0) ^ 2 = π ^ 2 * (f0 + 3 * r0 ^ 2) by ring,
            show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
          refine mul_dvd_mul_left (π ^ 2) ?_
          have hu : IsUnit (4 * f0 ^ 2) := (isUnit_4' h2).mul (hf0_unit.pow 2)
          have heq : 4 * f0 ^ 2 * (f0 + 3 * r0 ^ 2) = 4 * f0 ^ 3 + 27 * g0 ^ 2 := by
            linear_combination 3 * (2 * f0 * r0 - 3 * g0) * h2fr
          exact (dvd_iff_of_unit_mul' hu).mp (heq ▸ hdvd_p)
        · show π ^ 4 ∣ (γ₁ • WeierstrassCurve.mk 0 0 0 f g).a₆
          simp only [γ₁, variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
            mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
          rw [hg0, hf0,
            show π ^ 3 * g0 + π * r0 * (π ^ 2 * f0) + (π * r0) ^ 3 =
              π ^ 3 * (g0 + r0 * f0 + r0 ^ 3) by ring,
            show (4 : ℕ) = 3 + 1 by rfl, pow_succ]
          refine mul_dvd_mul_left (π ^ 3) ?_
          have hu : IsUnit (8 * f0 ^ 3) := by
            rw [show (8 : R) = 2 ^ 3 by norm_num]
            exact (h2.pow 3).mul (hf0_unit.pow 3)
          have heq : 8 * f0 ^ 3 * (g0 + r0 * f0 + r0 ^ 3) = -g0 * (4 * f0 ^ 3 + 27 * g0 ^ 2) := by
            linear_combination (4 * f0 ^ 3 + (2 * f0 * r0) ^ 2 - 3 * g0 * (2 * f0 * r0) + 9 * g0 ^ 2) * h2fr
          exact (dvd_iff_of_unit_mul' hu).mp (heq ▸ dvd_mul_of_dvd_right hdvd_p (-g0))
      exact ⟨h6, hnot7⟩
    | succ m =>
      exact isType_Istar_pos_exact_ord_delta hπ h2 (Nat.succ_pos m) ht
  | IVstar =>
    exact isType_IVstar_exact_ord_delta hπ h2 h3 ht
  | Obj13 =>
    exact isType_IIIstar_exact_ord_delta hπ h2 h3 ht
  | IIstar =>
    exact isType_IIstar_exact_ord_delta hπ h2 h3 ht

include hπ h2 h3 in
/-- Valuations `v_π(Δ) ∈ {1, 5, 7, 11}` are **impossible** for all six rigid additive Kodaira
types on short Weierstrass models over DVRs with `2, 3 ∈ Rˣ`. -/
theorem short_ord_delta_not_rigid_additive {f g : R} {T : Kodaira} {e : ℕ}
    (he : e = 1 ∨ e = 5 ∨ e = 7 ∨ e = 11)
    (ht : IsType π (WeierstrassCurve.mk (0 : R) 0 0 f g) T)
    (h1 : π ^ e ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ)
    (h2' : ¬ π ^ (e + 1) ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ) :
    T ≠ .II ∧ T ≠ .III ∧ T ≠ .IV ∧ T ≠ .IVstar ∧ T ≠ .Obj13 ∧ T ≠ .IIstar := by
  obtain ⟨hd, hds⟩ := short_isType_exact_ord_delta hπ h2 h3 ht
  have heq : (toKodairaFiber T).ordDelta = e := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hds (dvd_of_le_pow (by omega : (toKodairaFiber T).ordDelta + 1 ≤ e) h1)
    · exact h2' (dvd_of_le_pow (by omega : e + 1 ≤ (toKodairaFiber T).ordDelta) hd)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;>
    simp only [toKodairaFiber, KodairaFiber.ordDelta] at heq <;> omega

include hπ h2 h3 in
/-- **Sharp converse for `II*` (`deltaLct = 1 / 60`)**: for any short Weierstrass model with
`IsType π V T` over a DVR with `2, 3 ∈ Rˣ`, `v_π(Δ) = 10 ∧ π³ ∣ f ↔ T = .IIstar`. -/
theorem short_ord_delta_ten_additive_iff_IIstar {f g : R} {T : Kodaira}
    (ht : IsType π (WeierstrassCurve.mk (0 : R) 0 0 f g) T) :
    (π ^ 10 ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ ∧
      ¬ π ^ 11 ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ ∧
      π ^ 3 ∣ f) ↔ T = .IIstar := by
  constructor
  · rintro ⟨h10, h11, hf3⟩
    obtain ⟨hd, hds⟩ := short_isType_exact_ord_delta hπ h2 h3 ht
    have hord : (toKodairaFiber T).ordDelta = 10 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hds (dvd_of_le_pow (by omega : (toKodairaFiber T).ordDelta + 1 ≤ 10) h10)
      · exact h11 (dvd_of_le_pow (by omega : 11 ≤ (toKodairaFiber T).ordDelta) hd)
    cases T with
    | I n =>
      change n = 10 at hord; subst hord
      exact ((isType_I_pos_short_iff hπ h2 h3 (by decide) f g).mp ht).1
        (by simpa only [pow_one] using dvd_of_le_pow (by decide : 1 ≤ 3) hf3) |>.elim
    | II => norm_num [toKodairaFiber, KodairaFiber.ordDelta] at hord
    | III => norm_num [toKodairaFiber, KodairaFiber.ordDelta] at hord
    | IV => norm_num [toKodairaFiber, KodairaFiber.ordDelta] at hord
    | Istar n =>
      change n + 6 = 10 at hord
      have hn : n = 4 := by omega
      subst hn
      exact ((isType_Istar_pos_short_val_f_g hπ h2 h3 (by decide) ht).1.2 hf3).elim
    | IVstar => norm_num [toKodairaFiber, KodairaFiber.ordDelta] at hord
    | Obj13 => norm_num [toKodairaFiber, KodairaFiber.ordDelta] at hord
    | IIstar => rfl
  · rintro rfl
    obtain ⟨h10, h11⟩ := isType_IIstar_exact_ord_delta hπ h2 h3 ht
    have ⟨hf4, _⟩ := (isType_IIstar_short_iff h2 h3 f g).mp ht
    exact ⟨h10, h11, dvd_of_le_pow (by decide : 3 ≤ 4) hf4⟩

include hπ h2 h3 in
/-- **Unified exact-valuation + threshold-sharpness theorem**: every bad-reduction short
Weierstrass model with `IsType π V T` and `¬ π ^ 25 ∣ V.Δ` over a DVR with `2, 3 ∈ Rˣ` has exact
`v_π(Δ) = (toKodairaFiber T).ordDelta ≤ 24`, satisfies `1 / 60 ≤ (toKodairaFiber T).deltaLct`,
and attains `1 / 60` **iff** `T = .IIstar` (equivalently `v_π(Δ) = 10 ∧ π³ ∣ f`). -/
theorem short_isType_delta_lct_sharp {f g : R} {T : Kodaira}
    (ht : IsType π (WeierstrassCurve.mk (0 : R) 0 0 f g) T)
    (hbad : π ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ)
    (hbound : ¬ π ^ 25 ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ) :
    π ^ (toKodairaFiber T).ordDelta ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ ∧
      ¬ π ^ ((toKodairaFiber T).ordDelta + 1) ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ ∧
      (toKodairaFiber T).ordDelta ≤ 24 ∧
      (1 / 60 : ℚ) ≤ (toKodairaFiber T).deltaLct ∧
      ((toKodairaFiber T).deltaLct = 1 / 60 ↔ T = .IIstar) := by
  obtain ⟨hd, hds⟩ := short_isType_exact_ord_delta hπ h2 h3 ht
  obtain ⟨_, hord, hlct, hiff⟩ := isType_delta_lct_bound ht hbad hbound
  exact ⟨hd, hds, hord, hlct, hiff⟩

end GeneralDVR

end BirkarProblem6.Rules.KodairaExactDiscAll

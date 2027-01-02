import Mathlib
import BirkarProblem6.Rules.WeierstrassKodairaStratifiedBridge

/-!
# Exact Short-Form Discriminant Valuation `v_π(Δ)` for All Seven Additive Kodaira Types

Extends `BirkarProblem6.Rules.KodairaStratifiedBridge` (which proved `depth_short_iff`, the 7-row
short-form Tate–Kodaira dictionary, and `short_IIstar_attains_one_sixtieth` giving
`π¹⁰ ∣ V.Δ ∧ π¹¹ ∤ V.Δ` for `II*`) to **all seven additive Kodaira rows** on a short Weierstrass
model `V = WeierstrassCurve.mk (0 : R) 0 0 f g` over any DVR `(R, π)` with `IsUnit (2 : R)` and
`IsUnit (3 : R)`:

| Type | Exact short-form condition | Exact discriminant valuation | `deltaLct` |
|------|---------------------------|-----------------------------|------------|
| `II` | `π ∣ f ∧ π ∣ g ∧ π² ∤ g` | `π² ∣ V.Δ ∧ π³ ∤ V.Δ` (`ord = 2`) | `1/12` (or `5/6` smooth-total-space) |
| `III` | `π ∣ f ∧ π² ∤ f ∧ π² ∣ g` | `π³ ∣ V.Δ ∧ π⁴ ∤ V.Δ` (`ord = 3`) | `1/18` |
| `IV` | `π² ∣ f ∧ π² ∣ g ∧ π³ ∤ g` | `π⁴ ∣ V.Δ ∧ π⁵ ∤ V.Δ` (`ord = 4`) | `1/24` |
| `I₀*` | `π² ∣ f ∧ π³ ∣ g ∧ π⁷ ∤ V.Δ` | `π⁶ ∣ V.Δ ∧ π⁷ ∤ V.Δ` (`ord = 6`) | `1/36` |
| `I_n*` | `π² ∣ f ∧ π³ ∣ g ∧ (π³ ∤ f ∨ π⁴ ∤ g)` | `π⁶ ∣ V.Δ` (`ord ≥ 6`) | `≤ 1/36` |
| `IV*` | `π³ ∣ f ∧ π⁴ ∣ g ∧ π⁵ ∤ g` | `π⁸ ∣ V.Δ ∧ π⁹ ∤ V.Δ` (`ord = 8`) | `1/48` |
| `III*` | `π³ ∣ f ∧ π⁴ ∤ f ∧ π⁵ ∣ g` | `π⁹ ∣ V.Δ ∧ π¹⁰ ∤ V.Δ` (`ord = 9`) | `1/54` |
| `II*` | `π⁴ ∣ f ∧ π⁵ ∣ g ∧ π⁶ ∤ g` | `π¹⁰ ∣ V.Δ ∧ π¹¹ ∤ V.Δ` (`ord = 10`) | `1/60` |

## Honest scope

Everything here requires `IsUnit (2 : R)` and `IsUnit (3 : R)` (residue characteristic `≠ 2, 3`),
where wild ramification is absent and `V.Δ = -16 * (4 f³ + 27 g²)` has exact leading valuation
given by `min (3 v_π(f), 2 v_π(g))` whenever `3 v_π(f) ≠ 2 v_π(g)`. No char 2/3 equality is claimed.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Rules.KodairaExactDiscValuation

open WeierstrassCurve IsLocalRing
open BirkarProblem6.Ports.Gln.Kodaira
open BirkarProblem6.Rules.KodairaStratifiedBridge

section ShortDiscExact

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {π : R} (hπ : Irreducible π)
variable (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))

private theorem short_disc_eq (f g : R) :
    (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ = -(16 : R) * (4 * f ^ 3 + 27 * g ^ 2) := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private theorem isUnit_neg16 (h2 : IsUnit (2 : R)) : IsUnit (-(16 : R)) := by
  have h16 : (16 : R) = (2 : R) ^ 4 := by norm_num
  rw [h16]
  exact (h2.pow 4).neg

private theorem isUnit_4 (h2 : IsUnit (2 : R)) : IsUnit (4 : R) := by
  have h4 : (4 : R) = (2 : R) ^ 2 := by norm_num
  rw [h4]
  exact h2.pow 2

private theorem isUnit_27 (h3 : IsUnit (3 : R)) : IsUnit (27 : R) := by
  have h27 : (27 : R) = (3 : R) ^ 3 := by norm_num
  rw [h27]
  exact h3.pow 3

private theorem dvd_iff_of_unit_mul {u x y : R} (hu : IsUnit u) : x ∣ u * y ↔ x ∣ y := by
  obtain ⟨w, rfl⟩ := hu
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨((w⁻¹ : Rˣ) : R) * z, ?_⟩
    calc y = ((w⁻¹ : Rˣ) : R) * (w * y) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((w⁻¹ : Rˣ) : R) * (x * z) := by rw [hz]
      _ = x * (((w⁻¹ : Rˣ) : R) * z) := by ring
  · exact dvd_mul_of_dvd_right

include hπ in
private theorem not_pow_succ_dvd_of_not_dvd {a : ℕ} {x : R}
    (hx : π ^ a ∣ x) (hns : ¬ π ^ (a + 1) ∣ x) {e : ℕ} {u : R} (hu : IsUnit u) (he : e ≥ 1) :
    π ^ (e * a) ∣ u * x ^ e ∧ ¬ π ^ (e * a + 1) ∣ u * x ^ e := by
  obtain ⟨x₀, rfl⟩ := hx
  have hx0_ndvd : ¬ π ∣ x₀ := fun ⟨q, hq⟩ => hns ⟨q, by rw [hq, pow_succ]; ring⟩
  have hpow : u * (π ^ a * x₀) ^ e = π ^ (e * a) * (u * x₀ ^ e) := by
    rw [mul_pow, ← pow_mul, mul_comm a e]; ring
  rw [hpow]
  refine ⟨dvd_mul_right _ _, ?_⟩
  intro hdvd
  have h1 : π ∣ u * x₀ ^ e := by
    rw [pow_succ] at hdvd
    exact (mul_dvd_mul_iff_left (pow_ne_zero (e * a) hπ.ne_zero)).mp hdvd
  have h2 : π ∣ x₀ ^ e := (dvd_iff_of_unit_mul hu).mp h1
  exact hx0_ndvd (hπ.prime.dvd_of_dvd_pow h2)

include hπ in
/-- When `27 g²` strictly dominates `4 f³` (`π^{2b + 1} ∣ f³` and `v_π(g) = b`),
`π^{2b} ∣ V.Δ ∧ π^{2b + 1} ∤ V.Δ`. -/
private theorem exact_ord_of_g_dom (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    {f g : R} {b : ℕ} (hf : π ^ (2 * b + 1) ∣ f ^ 3)
    (hg : π ^ b ∣ g) (hgs : ¬ π ^ (b + 1) ∣ g) :
    let V := WeierstrassCurve.mk (0 : R) 0 0 f g
    π ^ (2 * b) ∣ V.Δ ∧ ¬ π ^ (2 * b + 1) ∣ V.Δ := by
  dsimp only
  rw [short_disc_eq, dvd_iff_of_unit_mul (isUnit_neg16 h2),
    dvd_iff_of_unit_mul (isUnit_neg16 h2)]
  have ⟨hd27, hnd27⟩ := not_pow_succ_dvd_of_not_dvd hπ hg hgs (isUnit_27 h3) (by decide : 2 ≥ 1)
  have hd4 : π ^ (2 * b) ∣ 4 * f ^ 3 :=
    dvd_mul_of_dvd_right ((pow_dvd_pow π (Nat.le_succ (2 * b))).trans hf) 4
  have hd4s : π ^ (2 * b + 1) ∣ 4 * f ^ 3 := dvd_mul_of_dvd_right hf 4
  refine ⟨dvd_add hd4 hd27, fun hsum => hnd27 ?_⟩
  have := dvd_sub hsum hd4s
  simpa using this

include hπ in
/-- When `4 f³` strictly dominates `27 g²` (`π^{3a + 1} ∣ g²` and `v_π(f) = a`),
`π^{3a} ∣ V.Δ ∧ π^{3a + 1} ∤ V.Δ`. -/
private theorem exact_ord_of_f_dom (h2 : IsUnit (2 : R))
    {f g : R} {a : ℕ} (hg : π ^ (3 * a + 1) ∣ g ^ 2)
    (hf : π ^ a ∣ f) (hfs : ¬ π ^ (a + 1) ∣ f) :
    let V := WeierstrassCurve.mk (0 : R) 0 0 f g
    π ^ (3 * a) ∣ V.Δ ∧ ¬ π ^ (3 * a + 1) ∣ V.Δ := by
  dsimp only
  rw [short_disc_eq, dvd_iff_of_unit_mul (isUnit_neg16 h2),
    dvd_iff_of_unit_mul (isUnit_neg16 h2)]
  have ⟨hd4, hnd4⟩ := not_pow_succ_dvd_of_not_dvd hπ hf hfs (isUnit_4 h2) (by decide : 3 ≥ 1)
  have hd27 : π ^ (3 * a) ∣ 27 * g ^ 2 :=
    dvd_mul_of_dvd_right ((pow_dvd_pow π (Nat.le_succ (3 * a))).trans hg) 27
  have hd27s : π ^ (3 * a + 1) ∣ 27 * g ^ 2 := dvd_mul_of_dvd_right hg 27
  refine ⟨dvd_add hd4 hd27, fun hsum => hnd4 ?_⟩
  have := dvd_sub hsum hd27s
  simpa using this

include hπ h2 h3 in
/-- **Type `II`**: exact short-form criterion yields `v_π(Δ) = 2` (`π² ∣ Δ ∧ π³ ∤ Δ`). -/
theorem isType_II_exact_ord_delta {f g : R} (ht : IsType π (WeierstrassCurve.mk 0 0 0 f g) .II) :
    π ^ 2 ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ ∧
      ¬ π ^ 3 ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ := by
  obtain ⟨hf, hg, hgs⟩ := (isType_II_short_iff h2 h3 f g).mp ht
  have hf3 : π ^ 3 ∣ f ^ 3 := by
    have := pow_dvd_pow_of_dvd hf 3; simpa using this
  simpa using exact_ord_of_g_dom hπ h2 h3 (b := 1) hf3 (by simpa using hg) hgs

include hπ h2 h3 in
/-- **Type `III`**: exact short-form criterion yields `v_π(Δ) = 3` (`π³ ∣ Δ ∧ π⁴ ∤ Δ`). -/
theorem isType_III_exact_ord_delta {f g : R} (ht : IsType π (WeierstrassCurve.mk 0 0 0 f g) .III) :
    π ^ 3 ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ ∧
      ¬ π ^ 4 ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ := by
  obtain ⟨hf, hfs, hg⟩ := (isType_III_short_iff h2 h3 f g).mp ht
  have hg2 : π ^ 4 ∣ g ^ 2 := by
    have := pow_dvd_pow_of_dvd hg 2; simpa [← pow_mul] using this
  simpa using exact_ord_of_f_dom hπ h2 (a := 1) hg2 (by simpa using hf) hfs

include hπ h2 h3 in
/-- **Type `IV`**: exact short-form criterion yields `v_π(Δ) = 4` (`π⁴ ∣ Δ ∧ π⁵ ∤ Δ`). -/
theorem isType_IV_exact_ord_delta {f g : R} (ht : IsType π (WeierstrassCurve.mk 0 0 0 f g) .IV) :
    π ^ 4 ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ ∧
      ¬ π ^ 5 ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ := by
  obtain ⟨hf, hg, hgs⟩ := (isType_IV_short_iff h2 h3 f g).mp ht
  have hf3 : π ^ 5 ∣ f ^ 3 :=
    (pow_dvd_pow π (by decide : 5 ≤ 6)).trans (by simpa [← pow_mul] using pow_dvd_pow_of_dvd hf 3)
  simpa using exact_ord_of_g_dom hπ h2 h3 (b := 2) hf3 hg hgs

include hπ h2 h3 in
/-- **Type `I_n*` lower bound**: any `π² ∣ f ∧ π³ ∣ g` satisfies `π⁶ ∣ V.Δ`, and exact equality
`v_π(Δ) = 6` (`π⁷ ∤ V.Δ`) holds iff `4 f₂³ + 27 g₃²` is a unit in `R` (`f = π² f₂`, `g = π³ g₃`). -/
theorem ord_delta_six_iff_of_star {f₂ g₃ : R} :
    let V := WeierstrassCurve.mk (0 : R) 0 0 (π ^ 2 * f₂) (π ^ 3 * g₃)
    π ^ 6 ∣ V.Δ ∧ (¬ π ^ 7 ∣ V.Δ ↔ IsUnit (4 * f₂ ^ 3 + 27 * g₃ ^ 2)) := by
  dsimp only
  rw [short_disc_eq, dvd_iff_of_unit_mul (isUnit_neg16 h2),
    dvd_iff_of_unit_mul (isUnit_neg16 h2)]
  have hfac : 4 * (π ^ 2 * f₂) ^ 3 + 27 * (π ^ 3 * g₃) ^ 2 =
      π ^ 6 * (4 * f₂ ^ 3 + 27 * g₃ ^ 2) := by ring
  rw [hfac]
  refine ⟨dvd_mul_right _ _, ?_⟩
  rw [show π ^ 7 = π ^ 6 * π by ring, mul_dvd_mul_iff_left (pow_ne_zero 6 hπ.ne_zero)]
  constructor
  · intro hnd
    by_contra hnu
    have hmem : 4 * f₂ ^ 3 + 27 * g₃ ^ 2 ∈ IsLocalRing.maximalIdeal R :=
      IsLocalRing.mem_maximalIdeal (R := R) |>.mpr hnu
    have hmax : IsLocalRing.maximalIdeal R = Ideal.span {π} :=
      IsDiscreteValuationRing.irreducible_iff_uniformizer π |>.mp hπ
    rw [hmax, Ideal.mem_span_singleton] at hmem
    exact hnd hmem
  · intro hu hd; exact hπ.not_isUnit (isUnit_of_dvd_unit hd hu)

include hπ h2 h3 in
/-- **Type `IV*`**: exact short-form criterion yields `v_π(Δ) = 8` (`π⁸ ∣ Δ ∧ π⁹ ∤ Δ`). -/
theorem isType_IVstar_exact_ord_delta {f g : R}
    (ht : IsType π (WeierstrassCurve.mk 0 0 0 f g) .IVstar) :
    π ^ 8 ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ ∧
      ¬ π ^ 9 ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ := by
  obtain ⟨hf, hg, hgs⟩ := (isType_IVstar_short_iff h2 h3 f g).mp ht
  have hf3 : π ^ 9 ∣ f ^ 3 := by simpa [← pow_mul] using pow_dvd_pow_of_dvd hf 3
  simpa using exact_ord_of_g_dom hπ h2 h3 (b := 4) hf3 hg hgs

include hπ h2 h3 in
/-- **Type `III*`**: exact short-form criterion yields `v_π(Δ) = 9` (`π⁹ ∣ Δ ∧ π¹⁰ ∤ Δ`). -/
theorem isType_IIIstar_exact_ord_delta {f g : R}
    (ht : IsType π (WeierstrassCurve.mk 0 0 0 f g) .Obj13) :
    π ^ 9 ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ ∧
      ¬ π ^ 10 ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ := by
  obtain ⟨hf, hfs, hg⟩ := (isType_IIIstar_short_iff h2 h3 f g).mp ht
  have hg2 : π ^ 10 ∣ g ^ 2 := by simpa [← pow_mul] using pow_dvd_pow_of_dvd hg 2
  simpa using exact_ord_of_f_dom hπ h2 (a := 3) hg2 hf hfs

include hπ h2 h3 in
/-- **Type `II*`**: exact short-form criterion yields `v_π(Δ) = 10` (`π¹⁰ ∣ Δ ∧ π¹¹ ∤ Δ`). -/
theorem isType_IIstar_exact_ord_delta {f g : R}
    (ht : IsType π (WeierstrassCurve.mk 0 0 0 f g) .IIstar) :
    π ^ 10 ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ ∧
      ¬ π ^ 11 ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ := by
  obtain ⟨hf, hg, hgs⟩ := (isType_IIstar_short_iff h2 h3 f g).mp ht
  have hf3 : π ^ 11 ∣ f ^ 3 :=
    (pow_dvd_pow π (by decide : 11 ≤ 12)).trans (by simpa [← pow_mul] using pow_dvd_pow_of_dvd hf 3)
  simpa using exact_ord_of_g_dom hπ h2 h3 (b := 5) hf3 hg hgs

include hπ h2 h3 in
/-- **Unified 6-row rigid-additive exact `v_π(Δ)` summary**: for every short Weierstrass model
over a DVR with `2, 3 ∈ Rˣ`, each rigid additive Kodaira type `T ∈ {II, III, IV, IV*, III*, II*}`
has exact discriminant valuation `v_π(Δ) = ordDelta T` (equal to `2, 3, 4, 8, 9, 10`) and
`1 / 60 ≤ deltaLct (toKodairaFiber T)`. -/
theorem rigid_additive_exact_ord_and_bound {f g : R} {T : Kodaira}
    (hT : T ∈ ({.II, .III, .IV, .IVstar, .Obj13, .IIstar} : Finset Kodaira))
    (ht : IsType π (WeierstrassCurve.mk 0 0 0 f g) T) :
    π ^ (toKodairaFiber T).ordDelta ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ ∧
      ¬ π ^ ((toKodairaFiber T).ordDelta + 1) ∣ (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ ∧
      (1 / 60 : ℚ) ≤ (toKodairaFiber T).deltaLct := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h1, h2'⟩ := isType_II_exact_ord_delta hπ h2 h3 ht
    exact ⟨h1, h2', by norm_num [toKodairaFiber, KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta]⟩
  · obtain ⟨h1, h2'⟩ := isType_III_exact_ord_delta hπ h2 h3 ht
    exact ⟨h1, h2', by norm_num [toKodairaFiber, KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta]⟩
  · obtain ⟨h1, h2'⟩ := isType_IV_exact_ord_delta hπ h2 h3 ht
    exact ⟨h1, h2', by norm_num [toKodairaFiber, KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta]⟩
  · obtain ⟨h1, h2'⟩ := isType_IVstar_exact_ord_delta hπ h2 h3 ht
    exact ⟨h1, h2', by norm_num [toKodairaFiber, KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta]⟩
  · obtain ⟨h1, h2'⟩ := isType_IIIstar_exact_ord_delta hπ h2 h3 ht
    exact ⟨h1, h2', by norm_num [toKodairaFiber, KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta]⟩
  · obtain ⟨h1, h2'⟩ := isType_IIstar_exact_ord_delta hπ h2 h3 ht
    exact ⟨h1, h2', by norm_num [toKodairaFiber, KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta]⟩

end ShortDiscExact

end BirkarProblem6.Rules.KodairaExactDiscValuation

import Mathlib
import BirkarProblem6.Ports.Gln.Kodaira.ThresholdBridge
import BirkarProblem6.Rules.WeierstrassKodairaStrata

/-!
# Bridge Between Global Short-Form `KodairaStrata` and Tate's `Depth` / `IsType`

Connects the global characteristic-free projective-space strata in
`BirkarProblem6.Rules.KodairaStrata` (`depthProjLocus`, `shortDelta`, `kodairaII .. kodairaIIstar`)
with the local DVR Tate-algorithm predicates in `BirkarProblem6.Ports.Gln.Kodaira`
(`Depth`, `IsType`, `toKodairaFiber`, `kodaira_delta_lct_eq_one_sixtieth_iff`):

1. **General char-free discriminant depth theorem on `ℙ^m_R`
   (`depthProjLocus_subset_multProjLocus_shortDelta`)**:
   for **any** commutative ring `R`, any `m : ℕ`, any forms `F, G`, and any `a, b : ℕ`,
   `depthProjLocus F G a b ⊆ multProjLocus (shortDelta F G) (min (3 * a) (2 * b))` —
   proved via the multivariate Taylor shift `mvTaylor` over the quotient ring
   `MvPolynomial _ R ⧸ b.asHomogeneousIdeal.toIdeal`.
   (In particular, at `(a, b) = (4, 5)` this gives `shortDelta`-depth `≥ 10`, matching `II*`!)
2. **Exact short-form `Depth` characterization over DVRs with `IsUnit 2` and `IsUnit 3`
   (`depth_short_iff`)**:
   for `V = WeierstrassCurve.mk (0 : R) 0 0 f g` and every `e : ℕ`:
   `Depth π V e ↔ π ^ ((4 * e + 11) / 12) ∣ f ∧ π ^ ((6 * e + 11) / 12) ∣ g`.
   (The forward direction uses invariance of `b₂, b₄, b₆` under `WeierstrassCurve.VariableChange`
   to show `π ^ j ∣ r` and then cancels `4 r²` / `4 f r + 4 r³`.)
3. **Exact 7-row short-form Kodaira dictionary & exact `v_π(Δ)` equality when `2, 3 ∈ Rˣ`**:
   - `isType_II_short_iff`, `isType_III_short_iff`, `isType_IV_short_iff`,
     `isType_IVstar_short_iff`, `isType_IIIstar_short_iff`, `isType_IIstar_short_iff`,
     `not_depth_12_short_iff` (matching `KodairaStrata`'s exact depth cuts!).
   - `short_IIstar_attains_one_sixtieth`: for a short model `y² = x³ + f x + g` over a DVR with
     `2, 3 ∈ Rˣ`, `π⁴ ∣ f ∧ π⁵ ∣ g ∧ π⁶ ∤ g` implies `IsType π V .IIstar`,
     exact discriminant valuation `π¹⁰ ∣ V.Δ ∧ π¹¹ ∤ V.Δ`, and `deltaLct = 1 / 60`.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Rules.KodairaStratifiedBridge

open WeierstrassCurve IsLocalRing
open BirkarProblem6.Rules
open BirkarProblem6.Rules.KodairaStrata
open BirkarProblem6.Rules.MultStratification
open BirkarProblem6.Ports.Gln.Kodaira
open BirkarProblem6.StringTheory

/-! ## 1. Char-free `shortDelta` depth bound on `ℙ^m_R` -/

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem mvTaylor_coeff_pow_eq_zero_of_lt {σ A : Type*} [CommRing A] [DecidableEq σ]
    (a : σ → A) (p : MvPolynomial σ A) (d : ℕ)
    (hp : ∀ α : σ →₀ ℕ, α.degree < d → (mvTaylor a p).coeff α = 0) :
    ∀ (n : ℕ) (α : σ →₀ ℕ), α.degree < n * d → (mvTaylor a (p ^ n)).coeff α = 0
  | 0, α, hα => by omega
  | n + 1, α, hα => by
    rw [pow_succ, map_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ⟨β, γ⟩ hmem => ?_
    have hsum : β + γ = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
    have hdeg : β.degree + γ.degree = α.degree := by rw [← map_add, hsum]
    by_cases hγ : γ.degree < d
    · rw [hp γ hγ, mul_zero]
    · rw [mvTaylor_coeff_pow_eq_zero_of_lt a p d hp n β (by rw [Nat.succ_mul] at hα; omega), zero_mul]

universe u

/-- **General char-free discriminant depth theorem**: on `depthProjLocus F G a b ⊆ ℙ^m_R`,
the short discriminant `shortDelta F G = 4 F³ + 27 G²` has multiplicity `≥ min (3 * a) (2 * b)`. -/
theorem depthProjLocus_subset_multProjLocus_shortDelta {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (a b : ℕ) :
    depthProjLocus F G a b ⊆ multProjLocus (shortDelta F G) (min (3 * a) (2 * b)) := by
  intro pt hpt p hp
  obtain ⟨α, hα, rfl⟩ := hp
  let I : Ideal (MvPolynomial (ULift.{u} (Fin (m + 1))) R) := pt.asHomogeneousIdeal.toIdeal
  let q : MvPolynomial (ULift.{u} (Fin (m + 1))) R →+*
      MvPolynomial (ULift.{u} (Fin (m + 1))) R ⧸ I := Ideal.Quotient.mk I
  let φ : R →+* MvPolynomial (ULift.{u} (Fin (m + 1))) R ⧸ I := q.comp MvPolynomial.C
  let ev0 : ULift.{u} (Fin (m + 1)) → MvPolynomial (ULift.{u} (Fin (m + 1))) R ⧸ I :=
    fun i => q (MvPolynomial.X i)
  have hmem_iff : ∀ f : MvPolynomial (ULift.{u} (Fin (m + 1))) R,
      f ∈ I ↔ MvPolynomial.eval ev0 (MvPolynomial.map φ f) = 0 := by
    intro f
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hev : ∀ g : MvPolynomial (ULift.{u} (Fin (m + 1))) R,
        MvPolynomial.eval ev0 (MvPolynomial.map φ g) = q g := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C r => simp [MvPolynomial.map_C, φ, MvPolynomial.eval_C]
      | add x y ihx ihy => simp [map_add, ihx, ihy]
      | mul_X x i ihx => simp [map_mul, ihx, ev0, MvPolynomial.eval_X]
    rw [hev f]
  have hF0 : ∀ β : ULift.{u} (Fin (m + 1)) →₀ ℕ, β.degree < a →
      (mvTaylor ev0 (MvPolynomial.map φ F)).coeff β = 0 := by
    intro β hβ
    rw [mvTaylor_coeff, mvHasseDeriv_map]
    exact (hmem_iff _).mp (hpt (Or.inl ⟨β, hβ, rfl⟩))
  have hG0 : ∀ β : ULift.{u} (Fin (m + 1)) →₀ ℕ, β.degree < b →
      (mvTaylor ev0 (MvPolynomial.map φ G)).coeff β = 0 := by
    intro β hβ
    rw [mvTaylor_coeff, mvHasseDeriv_map]
    exact (hmem_iff _).mp (hpt (Or.inr ⟨β, hβ, rfl⟩))
  change mvHasseDeriv α (shortDelta F G) ∈ I
  rw [hmem_iff, ← mvHasseDeriv_map, ← mvTaylor_coeff]
  have hmapD : MvPolynomial.map φ (shortDelta F G) =
      MvPolynomial.C (φ 4) * (MvPolynomial.map φ F) ^ 3 +
        MvPolynomial.C (φ 27) * (MvPolynomial.map φ G) ^ 2 := by
    simp [shortDelta, map_add, map_mul, map_pow, MvPolynomial.map_C]
  rw [hmapD, map_add, map_mul, map_mul, MvPolynomial.coeff_add,
    show mvTaylor ev0 (MvPolynomial.C (φ 4)) = MvPolynomial.C (φ 4) by simp [mvTaylor],
    show mvTaylor ev0 (MvPolynomial.C (φ 27)) = MvPolynomial.C (φ 27) by simp [mvTaylor],
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
    mvTaylor_coeff_pow_eq_zero_of_lt ev0 _ a hF0 3 α (by omega),
    mvTaylor_coeff_pow_eq_zero_of_lt ev0 _ b hG0 2 α (by omega)]
  simp

/-! ## 2. Exact short-form `Depth` characterization over DVRs with `2, 3 ∈ Rˣ` -/

section ShortFormDVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private theorem dvd_of_unit_mul_dvd {π x : R} {u : R} {k : ℕ} (hu : IsUnit u)
    (h : π ^ k ∣ u * x) : π ^ k ∣ x := by
  obtain ⟨v, rfl⟩ := hu
  simpa [← mul_assoc] using dvd_mul_of_dvd_right h (↑v⁻¹ : R)

/-- **Exact short-form `Depth` characterization** over any DVR with `IsUnit 2` and `IsUnit 3`:
`Depth π (mk 0 0 0 f g) e ↔ π ^ ((4*e+11)/12) ∣ f ∧ π ^ ((6*e+11)/12) ∣ g`. -/
theorem depth_short_iff {π : R} (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (f g : R) (e : ℕ) :
    Depth π (WeierstrassCurve.mk (0 : R) 0 0 f g) e ↔
      π ^ ((4 * e + 11) / 12) ∣ f ∧ π ^ ((6 * e + 11) / 12) ∣ g := by
  set i := (e + 11) / 12
  set j := (2 * e + 11) / 12
  set k := (3 * e + 11) / 12
  set l := (4 * e + 11) / 12
  set m := (6 * e + 11) / 12
  constructor
  · rintro ⟨γ, ha₁, ha₂, ha₃, ha₄, ha₆⟩
    set W := γ • WeierstrassCurve.mk (0 : R) 0 0 f g
    have hW_b₂ : π ^ j ∣ W.b₂ := by
      rw [WeierstrassCurve.b₂]
      exact dvd_add ((pow_dvd_pow π (by omega : j ≤ 2 * i)).trans
        (by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd ha₁ 2))
        (dvd_mul_of_dvd_right ha₂ 4)
    have hW_b₄ : π ^ l ∣ W.b₄ := by
      rw [WeierstrassCurve.b₄]
      refine dvd_add (dvd_mul_of_dvd_right ha₄ 2) ?_
      exact (pow_dvd_pow π (by omega : l ≤ i + k)).trans (by rw [pow_add]; exact mul_dvd_mul ha₁ ha₃)
    have hW_b₆ : π ^ m ∣ W.b₆ := by
      rw [WeierstrassCurve.b₆]
      refine dvd_add ((pow_dvd_pow π (by omega : m ≤ 2 * k)).trans
        (by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd ha₃ 2))
        (dvd_mul_of_dvd_right ha₆ 4)
    -- `W.b₂ = u⁻² * (12 r)`, so `π ^ j ∣ r`.
    have hb₂_eq : (γ.u : R) ^ 2 * W.b₂ = 12 * γ.r := by
      dsimp only [W]
      rw [WeierstrassCurve.variableChange_b₂, ← mul_assoc, ← Units.val_pow_eq_pow_val,
        ← Units.val_pow_eq_pow_val, ← Units.val_mul, show γ.u ^ 2 * (γ.u⁻¹) ^ 2 = 1 by
          rw [← mul_pow, mul_inv_cancel, one_pow], Units.val_one, one_mul]
      simp [WeierstrassCurve.b₂]
    have hr : π ^ j ∣ γ.r := by
      have h12 : IsUnit (12 : R) := by
        rw [show (12 : R) = 2 * 2 * 3 by norm_num]
        exact (h2.mul h2).mul h3
      exact dvd_of_unit_mul_dvd h12 (hb₂_eq ▸ dvd_mul_of_dvd_right hW_b₂ _)
    -- `W.b₄ = u⁻⁴ * (2 f + 6 r²)`, so `π ^ l ∣ f`.
    have hb₄_eq : (γ.u : R) ^ 4 * W.b₄ = 2 * f + 6 * γ.r ^ 2 := by
      dsimp only [W]
      rw [WeierstrassCurve.variableChange_b₄, ← mul_assoc, ← Units.val_pow_eq_pow_val,
        ← Units.val_pow_eq_pow_val, ← Units.val_mul, show γ.u ^ 4 * (γ.u⁻¹) ^ 4 = 1 by
          rw [← mul_pow, mul_inv_cancel, one_pow], Units.val_one, one_mul]
      simp [WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    have hf : π ^ l ∣ f := by
      have hsum : π ^ l ∣ 2 * f + 6 * γ.r ^ 2 := hb₄_eq ▸ dvd_mul_of_dvd_right hW_b₄ _
      have hr2 : π ^ l ∣ 6 * γ.r ^ 2 :=
        dvd_mul_of_dvd_right ((pow_dvd_pow π (by omega : l ≤ 2 * j)).trans
          (by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hr 2)) 6
      exact dvd_of_unit_mul_dvd h2 ((dvd_add_left hr2).mp hsum)
    -- `W.b₆ = u⁻⁶ * (4 g + 4 f r + 4 r³)`, so `π ^ m ∣ g`.
    have hb₆_eq : (γ.u : R) ^ 6 * W.b₆ = 4 * g + 4 * f * γ.r + 4 * γ.r ^ 3 := by
      dsimp only [W]
      rw [WeierstrassCurve.variableChange_b₆, ← mul_assoc, ← Units.val_pow_eq_pow_val,
        ← Units.val_pow_eq_pow_val, ← Units.val_mul, show γ.u ^ 6 * (γ.u⁻¹) ^ 6 = 1 by
          rw [← mul_pow, mul_inv_cancel, one_pow], Units.val_one, one_mul]
      simp [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
      ring
    have hg : π ^ m ∣ g := by
      have hsum : π ^ m ∣ 4 * g + 4 * f * γ.r + 4 * γ.r ^ 3 :=
        hb₆_eq ▸ dvd_mul_of_dvd_right hW_b₆ _
      have hfr : π ^ m ∣ 4 * f * γ.r := by
        rw [mul_assoc]
        exact dvd_mul_of_dvd_right ((pow_dvd_pow π (by omega : m ≤ l + j)).trans
          (by rw [pow_add]; exact mul_dvd_mul hf hr)) 4
      have hr3 : π ^ m ∣ 4 * γ.r ^ 3 :=
        dvd_mul_of_dvd_right ((pow_dvd_pow π (by omega : m ≤ 3 * j)).trans
          (by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hr 3)) 4
      have h4g : π ^ m ∣ 4 * g := by
        have h1 : π ^ m ∣ 4 * g + 4 * f * γ.r := (dvd_add_left hr3).mp hsum
        exact (dvd_add_left hfr).mp h1
      have h4 : IsUnit (4 : R) := by
        rw [show (4 : R) = 2 * 2 by norm_num]; exact h2.mul h2
      exact dvd_of_unit_mul_dvd h4 h4g
    exact ⟨hf, hg⟩
  · rintro ⟨hf, hg⟩
    exact ⟨1, by simp, by simp, by simp, by simpa using hf, by simpa using hg⟩

/-- Exact short-form minimality condition (`¬ Depth π V 12 ↔ π⁴ ∤ f ∨ π⁶ ∤ g`). -/
theorem not_depth_12_short_iff {π : R} (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (f g : R) :
    ¬ Depth π (WeierstrassCurve.mk (0 : R) 0 0 f g) 12 ↔ ¬ π ^ 4 ∣ f ∨ ¬ π ^ 6 ∣ g := by
  rw [depth_short_iff h2 h3 f g 12]
  norm_num
  tauto

/-- Exact short-form `II` criterion (`ord f ≥ 1, ord g = 1`). -/
theorem isType_II_short_iff {π : R} (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (f g : R) :
    IsType π (WeierstrassCurve.mk (0 : R) 0 0 f g) .II ↔
      π ∣ f ∧ π ∣ g ∧ ¬ π ^ 2 ∣ g := by
  rw [IsType, show Kodaira.II.depth = 2 from rfl, show 2 + 1 = 3 from rfl, depth_short_iff h2 h3 f g 2, depth_short_iff h2 h3 f g 3]
  simp only [reduceCtorEq, false_implies, and_true, forall_const, pow_one]
  norm_num
  tauto

/-- Exact short-form `III` criterion (`ord f = 1, ord g ≥ 2`). -/
theorem isType_III_short_iff {π : R} (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (f g : R) :
    IsType π (WeierstrassCurve.mk (0 : R) 0 0 f g) .III ↔
      π ∣ f ∧ ¬ π ^ 2 ∣ f ∧ π ^ 2 ∣ g := by
  rw [IsType, show Kodaira.III.depth = 3 from rfl, show 3 + 1 = 4 from rfl, depth_short_iff h2 h3 f g 3, depth_short_iff h2 h3 f g 4]
  simp only [reduceCtorEq, false_implies, and_true, forall_const, pow_one]
  norm_num
  tauto

/-- Exact short-form `IV` criterion (`ord f ≥ 2, ord g = 2`). -/
theorem isType_IV_short_iff {π : R} (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (f g : R) :
    IsType π (WeierstrassCurve.mk (0 : R) 0 0 f g) .IV ↔
      π ^ 2 ∣ f ∧ π ^ 2 ∣ g ∧ ¬ π ^ 3 ∣ g := by
  rw [IsType, show Kodaira.IV.depth = 4 from rfl, show 4 + 1 = 5 from rfl, depth_short_iff h2 h3 f g 4, depth_short_iff h2 h3 f g 5]
  simp only [reduceCtorEq, false_implies, and_true, forall_const]
  norm_num
  tauto

/-- Exact short-form `IV*` criterion (`ord f ≥ 3, ord g = 4`). -/
theorem isType_IVstar_short_iff {π : R} (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (f g : R) :
    IsType π (WeierstrassCurve.mk (0 : R) 0 0 f g) .IVstar ↔
      π ^ 3 ∣ f ∧ π ^ 4 ∣ g ∧ ¬ π ^ 5 ∣ g := by
  rw [IsType, show Kodaira.IVstar.depth = 8 from rfl, show 8 + 1 = 9 from rfl, depth_short_iff h2 h3 f g 8, depth_short_iff h2 h3 f g 9]
  simp only [reduceCtorEq, false_implies, and_true, forall_const]
  norm_num
  tauto

/-- Exact short-form `III*` criterion (`ord f = 3, ord g ≥ 5`). -/
theorem isType_IIIstar_short_iff {π : R} (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (f g : R) :
    IsType π (WeierstrassCurve.mk (0 : R) 0 0 f g) .Obj13 ↔
      π ^ 3 ∣ f ∧ ¬ π ^ 4 ∣ f ∧ π ^ 5 ∣ g := by
  rw [IsType, show Kodaira.Obj13.depth = 9 from rfl, show 9 + 1 = 10 from rfl, depth_short_iff h2 h3 f g 9, depth_short_iff h2 h3 f g 10]
  simp only [reduceCtorEq, false_implies, and_true, forall_const]
  norm_num
  tauto

/-- Exact short-form `II*` criterion (`ord f ≥ 4, ord g = 5`). -/
theorem isType_IIstar_short_iff {π : R} (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (f g : R) :
    IsType π (WeierstrassCurve.mk (0 : R) 0 0 f g) .IIstar ↔
      π ^ 4 ∣ f ∧ π ^ 5 ∣ g ∧ ¬ π ^ 6 ∣ g := by
  rw [IsType, show Kodaira.IIstar.depth = 10 from rfl, show 10 + 1 = 11 from rfl, depth_short_iff h2 h3 f g 10, depth_short_iff h2 h3 f g 11]
  simp only [reduceCtorEq, false_implies, and_true, forall_const]
  norm_num
  tauto

/-- **Exact `v_π(Δ) = 10` and `deltaLct = 1/60` for short-form `II*`** when `2, 3 ∈ Rˣ`. -/
theorem short_IIstar_attains_one_sixtieth {π : R} (hπ : Irreducible π)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (f g : R) (hf : π ^ 4 ∣ f) (hg : π ^ 5 ∣ g) (hg6 : ¬ π ^ 6 ∣ g) :
    let V := WeierstrassCurve.mk (0 : R) 0 0 f g
    IsType π V .IIstar ∧
    π ^ 10 ∣ V.Δ ∧ ¬ π ^ 11 ∣ V.Δ ∧
    (toKodairaFiber .IIstar).deltaLct = (1 : ℚ) / 60 := by
  intro V
  have hT : IsType π V .IIstar := (isType_IIstar_short_iff h2 h3 f g).mpr ⟨hf, hg, hg6⟩
  have hΔ_eq : V.Δ = -16 * (4 * f ^ 3 + 27 * g ^ 2) := by
    simp [V, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have h10 : π ^ 10 ∣ V.Δ := isType_dvd_ordDelta_Δ hT
  have h11 : ¬ π ^ 11 ∣ V.Δ := by
    intro hd
    have h16 : IsUnit (-16 : R) := by
      rw [show (-16 : R) = -((2 * 2) * (2 * 2)) by norm_num]
      exact ((h2.mul h2).mul (h2.mul h2)).neg
    have hsum : π ^ 11 ∣ 4 * f ^ 3 + 27 * g ^ 2 := dvd_of_unit_mul_dvd h16 (hΔ_eq ▸ hd)
    have h4f : π ^ 11 ∣ 4 * f ^ 3 :=
      dvd_mul_of_dvd_right ((pow_dvd_pow π (by norm_num : 11 ≤ 12)).trans
        (by rw [show (12 : ℕ) = 4 * 3 by norm_num, pow_mul]; exact pow_dvd_pow_of_dvd hf 3)) 4
    have h27g2 : π ^ 11 ∣ 27 * g ^ 2 := (dvd_add_right h4f).mp hsum
    have h27 : IsUnit (27 : R) := by
      rw [show (27 : R) = 3 * 3 * 3 by norm_num]; exact (h3.mul h3).mul h3
    have hg2 : π ^ 11 ∣ g ^ 2 := dvd_of_unit_mul_dvd h27 h27g2
    obtain ⟨q, hq⟩ := hg
    rw [hq, mul_pow, show (π ^ 5) ^ 2 = π ^ 10 by ring, show (11 : ℕ) = 10 + 1 by norm_num,
      pow_add, pow_one] at hg2
    have hq2 : π ∣ q ^ 2 := (mul_dvd_mul_iff_left (pow_ne_zero 10 hπ.ne_zero)).mp hg2
    obtain ⟨r, hr⟩ := hπ.prime.dvd_of_dvd_pow hq2
    exact hg6 ⟨r, by rw [hq, hr]; ring⟩
  exact ⟨hT, h10, h11, (kodaira_delta_lct_eq_one_sixtieth_iff _ (by simp [toKodairaFiber, KodairaFiber.isSingular]) (by simp [toKodairaFiber, KodairaFiber.ordDelta])).mpr rfl⟩

end ShortFormDVR

end BirkarProblem6.Rules.KodairaStratifiedBridge

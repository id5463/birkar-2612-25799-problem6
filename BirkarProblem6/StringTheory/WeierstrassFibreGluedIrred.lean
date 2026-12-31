import Mathlib
import BirkarProblem6.StringTheory.WeierstrassFibreIrreducible
import BirkarProblem6.StringTheory.WeierstrassSchemeDemarkingModel

/-!
# Topological irreducibility of every scheme-theoretic fibre of `weierstrassCY3` over every point of `ℙ²_k`

This module closes the remaining fibre-irreducibility boundary recorded in `docs/FutureWork.md`
and `WeierstrassFibreIrreducible.lean`:

1. **All base points (arbitrary residue field `κ(p)`, including non-`k`-rational and non-closed
   points):** `weierstrass_fibreIntegralAt_residueField` proves that over every scheme point
   `p : ↥(ProjectiveSpace k (Fin 3))` in chart `i`, the affine fibre ring over the residue field
   `κ(p) = q.asIdeal.ResidueField` is an integral domain (no `Δ ≠ 0`, no char restriction).
2. **Chart `(i, 1)` infinity-chart fibre polynomial is irreducible:**
   `weierstrassInfCurvePoly_irreducible` proves `z - x³ - a·x·z² - b·z³ ∈ K[x, z]` is irreducible
   over every field `K` (by localizing at `z` and transporting from
   `weierstrassAffineCurvePoly_irreducible`), and `weierstrassInfCurveRing_isDomain` deduces
   primality.
3. **Generic-point specialization inside the nine-chart glued threefold `X_{f,g}`:**
   For every point `p ∈ ℙ²_k` lying in chart `i` at prime `q : PrimeSpectrum (MvPolynomial (Fin 2) k)`,
   the extended prime `η₂ = q · R(i, 2)` lies in `π ⁻¹' {p}` and satisfies:
   - Chart `(i, 0)` has NO fibre points outside chart `(i, 2)` (`z = 0` gives `-1 = 0`).
   - Chart `(i, 1)` has generic fibre prime `η₁ = q · R(i, 1)` which satisfies `z ∉ η₁` (so
     `ι(i, 1)(η₁) = ι(i, 2)(η₂)`) and `η₁ ≤ P` for every fibre prime `P` in chart `(i, 1)`.
   - Every fibre prime `P` in chart `(i, 2)` satisfies `η₂ ≤ P`.
   Hence `π ⁻¹' {p} ⊆ closure {ι(i, 2)(η₂)}`, and therefore:
   **`weierstrass_fibre_isIrreducible : IsIrreducible ((weierstrassPiP2 k 3 hf hg).base ⁻¹' {p})`**.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace BirkarProblem6.StringTheory.WeierstrassScheme

/-! ## 1. A generic point gives irreducibility -/

/-- If `η ∈ S` and `S ⊆ closure {η}` in any topological space, then `S` is irreducible. -/
theorem isIrreducible_of_subset_closure_singleton {X : Type*} [TopologicalSpace X]
    {S : Set X} {η : X} (hη : η ∈ S) (hsub : S ⊆ closure {η}) : IsIrreducible S := by
  refine ⟨⟨η, hη⟩, fun U V hU hV hUS hVS => ?_⟩
  obtain ⟨x, hxS, hxU⟩ := hUS
  obtain ⟨y, hyS, hyV⟩ := hVS
  have hηU : η ∈ U := by
    have := (mem_closure_iff.mp (hsub hxS)) U hU hxU
    obtain ⟨z, hzU, hz⟩ := this
    rwa [Set.mem_singleton_iff.mp hz] at hzU
  have hηV : η ∈ V := by
    have := (mem_closure_iff.mp (hsub hyS)) V hV hyV
    obtain ⟨z, hzV, hz⟩ := this
    rwa [Set.mem_singleton_iff.mp hz] at hzV
  exact ⟨η, hη, hηU, hηV⟩

/-! ## 2. Irreducibility of the infinity-chart fibre polynomial `z - x³ - a·x·z² - b·z³` -/

/-- The fibre polynomial in the infinity chart `(i, 1)` (`y ≠ 0`): `x₁ - x₀³ - a·x₀·x₁² - b·x₁³`
(where `x₀ = x/y`, `x₁ = z/y`). -/
def weierstrassInfCurvePoly (K : Type*) [CommRing K] (a b : K) : MvPolynomial (Fin 2) K :=
  MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3 -
    MvPolynomial.C a * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 -
    MvPolynomial.C b * MvPolynomial.X 1 ^ 3

/-- Evaluating `weierstrassInfCurvePoly` at `x₁ = 0` gives `-x₀³`. -/
theorem weierstrassInfCurvePoly_eval_z_zero (K : Type*) [CommRing K] (a b : K) :
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, (0 : Polynomial K)]
      (weierstrassInfCurvePoly K a b) = -(Polynomial.X ^ 3) := by
  simp [weierstrassInfCurvePoly]

/-- `X 1` does not divide `weierstrassInfCurvePoly K a b` over any field `K`. -/
theorem X_one_not_dvd_weierstrassInfCurvePoly (K : Type*) [Field K] (a b : K) :
    ¬ (MvPolynomial.X (1 : Fin 2) ∣ weierstrassInfCurvePoly K a b) := by
  rintro ⟨q, hq⟩
  have hev := congrArg
    (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, (0 : Polynomial K)]) hq
  rw [weierstrassInfCurvePoly_eval_z_zero, map_mul] at hev
  have hX1 : MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, (0 : Polynomial K)]
      (MvPolynomial.X 1) = 0 := by simp
  rw [hX1, zero_mul] at hev
  have hne : (Polynomial.X : Polynomial K) ^ 3 ≠ 0 := pow_ne_zero 3 Polynomial.X_ne_zero
  exact hne (neg_eq_zero.mp hev)

/-- `weierstrassInfCurvePoly K a b` is not a unit in `K[x₀, x₁]`. -/
theorem weierstrassInfCurvePoly_not_isUnit (K : Type*) [Field K] (a b : K) :
    ¬ IsUnit (weierstrassInfCurvePoly K a b) := by
  intro hu
  have h0 : MvPolynomial.eval (fun _ : Fin 2 => (0 : K)) (weierstrassInfCurvePoly K a b) = 0 := by
    simp [weierstrassInfCurvePoly]
  have hunit := hu.map (MvPolynomial.eval (fun _ : Fin 2 => (0 : K)))
  rw [h0] at hunit
  exact not_isUnit_zero hunit

private theorem mvPoly_prime_X1 (K : Type*) [Field K] :
    Prime (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) := by
  rw [← Ideal.span_singleton_prime (MvPolynomial.X_ne_zero (1 : Fin 2))]
  let ev0 : MvPolynomial (Fin 2) K →+* Polynomial K :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0]
  have hker : RingHom.ker ev0 = Ideal.span {MvPolynomial.X (1 : Fin 2)} := by
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker] at hp
      let e : MvPolynomial (Fin 2) K ≃+* Polynomial (Polynomial K) :=
        (MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)).toRingEquiv.trans
          ((MvPolynomial.finSuccEquiv K 1).toRingEquiv.trans
            (Polynomial.mapEquiv
              ((MvPolynomial.renameEquiv K finOneEquiv).toRingEquiv.trans
                (MvPolynomial.uniqueAlgEquiv K Unit).toRingEquiv)))
      have h1 : e (MvPolynomial.X 1) = Polynomial.X := by
        change (Polynomial.mapEquiv _)
          ((MvPolynomial.finSuccEquiv K 1)
            ((MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)) (MvPolynomial.X 1))) = _
        simp only [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_right,
          MvPolynomial.finSuccEquiv_X_zero, Polynomial.mapEquiv_apply, Polynomial.map_X]
      have h0 : e (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
        change (Polynomial.mapEquiv _)
          ((MvPolynomial.finSuccEquiv K 1)
            ((MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)) (MvPolynomial.X 0))) = _
        simp only [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_left]
        change Polynomial.map _ ((MvPolynomial.finSuccEquiv K 1) (MvPolynomial.X (Fin.succ 0))) = _
        rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
        simp [MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.renameEquiv_apply,
          MvPolynomial.rename_X, finOneEquiv]
      have hC : ∀ c : K, e (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
        intro c
        change (Polynomial.mapEquiv _)
          ((MvPolynomial.finSuccEquiv K 1)
            ((MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)) (MvPolynomial.C c))) = _
        simp only [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
          MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
          Polynomial.mapEquiv_apply, Polynomial.map_C]
        simp [MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.renameEquiv_apply,
          MvPolynomial.rename_C]
      have he_eval : ∀ q : MvPolynomial (Fin 2) K, (e q).coeff 0 = ev0 q := by
        intro q
        have hh : ((Polynomial.evalRingHom 0).comp e.toRingHom) = ev0 := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [hC, ev0]
          · intro idx; fin_cases idx
            · simp [h0, ev0]
            · simp [h1, ev0]
        simpa [Polynomial.coeff_zero_eq_eval_zero] using RingHom.congr_fun hh q
      have hX_div : Polynomial.X ∣ e p :=
        Polynomial.X_dvd_iff.mpr (by rw [he_eval, hp])
      obtain ⟨r, hr⟩ := hX_div
      have he_eq : e p = e (MvPolynomial.X 1 * e.symm r) := by
        rw [map_mul, RingEquiv.apply_symm_apply, h1, hr]
      rw [Ideal.mem_span_singleton]
      exact ⟨e.symm r, e.injective he_eq⟩
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simp [ev0]
  rw [← hker]
  exact RingHom.ker_isPrime ev0

private theorem mvPoly_prime_X0 (K : Type*) [Field K] :
    Prime (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) := by
  let sw := (MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)).toMulEquiv
  have h : sw (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X 0 := by
    change MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X 1) = MvPolynomial.X 0
    simp
  rw [← h]
  exact (MulEquiv.prime_iff sw).mpr (mvPoly_prime_X1 K)

private theorem infCurve_unit_of_locAway (K : Type*) [Field K] (a b : K)
    {r : MvPolynomial (Fin 2) K} (hr : r ∣ weierstrassInfCurvePoly K a b)
    (huv : IsUnit (algebraMap (MvPolynomial (Fin 2) K)
      (Localization.Away (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)) r)) :
    IsUnit r := by
  let L1 := Localization.Away (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)
  obtain ⟨v, hv⟩ := huv.exists_right_inv
  obtain ⟨⟨num, ⟨_, m, rfl⟩⟩, hm⟩ :=
    IsLocalization.surj (Submonoid.powers (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)) v
  have hmul : algebraMap (MvPolynomial (Fin 2) K) L1 (r * num) =
      algebraMap (MvPolynomial (Fin 2) K) L1 (MvPolynomial.X (1 : Fin 2) ^ m) := by
    rw [map_mul, ← hm, ← mul_assoc, hv, one_mul]
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) K) L1) :=
    IsLocalization.injective L1 (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero (1 : Fin 2))))
  have hr_dvd : r ∣ MvPolynomial.X (1 : Fin 2) ^ m := ⟨num, (hinj hmul).symm⟩
  obtain ⟨n, hn⟩ := (dvd_prime_pow (mvPoly_prime_X1 K) m).mp hr_dvd
  rcases n with _ | t
  · rw [pow_zero] at hn
    exact associated_one_iff_isUnit.mp hn.2
  · exfalso
    apply X_one_not_dvd_weierstrassInfCurvePoly K a b
    have hX_dvd_r : MvPolynomial.X (1 : Fin 2) ∣ r := by
      rw [hn.2.dvd_iff_dvd_right]
      exact dvd_pow_self _ (Nat.succ_ne_zero t)
    exact hX_dvd_r.trans hr

/-- **Irreducibility of the infinity-chart fibre polynomial over every field `K`**, obtained by
inverting `X 1` and comparing with `weierstrassAffineCurvePoly`. -/
theorem weierstrassInfCurvePoly_irreducible (K : Type) [Field K] (a b : K) :
    Irreducible (weierstrassInfCurvePoly K a b) := by
  refine ⟨weierstrassInfCurvePoly_not_isUnit K a b, fun p q hpq => ?_⟩
  let L1 := Localization.Away (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)
  let L2 := Localization.Away (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K)
  have hmul1 : IsLocalization.Away.invSelf (S := L1)
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) *
      algebraMap (MvPolynomial (Fin 2) K) L1 (MvPolynomial.X 1) = 1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf (S := L1)
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)
  have hmul2 : IsLocalization.Away.invSelf (S := L2)
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) *
      algebraMap (MvPolynomial (Fin 2) K) L2 (MvPolynomial.X 0) = 1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf (S := L2)
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K)
  let ev12 : MvPolynomial (Fin 2) K →+* L2 :=
    MvPolynomial.eval₂Hom ((algebraMap (MvPolynomial (Fin 2) K) L2).comp MvPolynomial.C)
      ![algebraMap (MvPolynomial (Fin 2) K) L2 (MvPolynomial.X 1) *
          IsLocalization.Away.invSelf (S := L2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K),
        IsLocalization.Away.invSelf (S := L2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K)]
  have hev12_u : IsUnit (ev12 (MvPolynomial.X (1 : Fin 2))) := by
    change IsUnit (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X (1 : Fin 2)))
    rw [MvPolynomial.eval₂Hom_X']
    exact isUnit_iff_exists_inv.mpr ⟨algebraMap (MvPolynomial (Fin 2) K) L2 (MvPolynomial.X 0), by
      simpa [mul_comm] using hmul2⟩
  let φ12 : L1 →+* L2 := Localization.awayLift ev12 (MvPolynomial.X (1 : Fin 2)) hev12_u
  let ev21 : MvPolynomial (Fin 2) K →+* L1 :=
    MvPolynomial.eval₂Hom ((algebraMap (MvPolynomial (Fin 2) K) L1).comp MvPolynomial.C)
      ![IsLocalization.Away.invSelf (S := L1) (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K),
        algebraMap (MvPolynomial (Fin 2) K) L1 (MvPolynomial.X 0) *
          IsLocalization.Away.invSelf (S := L1) (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)]
  have hev21_u : IsUnit (ev21 (MvPolynomial.X (0 : Fin 2))) := by
    change IsUnit (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X (0 : Fin 2)))
    rw [MvPolynomial.eval₂Hom_X']
    exact isUnit_iff_exists_inv.mpr ⟨algebraMap (MvPolynomial (Fin 2) K) L1 (MvPolynomial.X 1), by
      simpa [mul_comm] using hmul1⟩
  let φ21 : L2 →+* L1 := Localization.awayLift ev21 (MvPolynomial.X (0 : Fin 2)) hev21_u
  have hφ12_X0 : φ12 (algebraMap (MvPolynomial (Fin 2) K) L1 (MvPolynomial.X (0 : Fin 2))) =
      algebraMap (MvPolynomial (Fin 2) K) L2 (MvPolynomial.X 1) *
        IsLocalization.Away.invSelf (S := L2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) := by
    simp [φ12, ev12, IsLocalization.Away.lift_eq]
  have hφ12_X1 : φ12 (algebraMap (MvPolynomial (Fin 2) K) L1 (MvPolynomial.X (1 : Fin 2))) =
      IsLocalization.Away.invSelf (S := L2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) := by
    simp [φ12, ev12, IsLocalization.Away.lift_eq]
  have hφ21_X0 : φ21 (algebraMap (MvPolynomial (Fin 2) K) L2 (MvPolynomial.X (0 : Fin 2))) =
      IsLocalization.Away.invSelf (S := L1) (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) := by
    simp [φ21, ev21, IsLocalization.Away.lift_eq]
  have hφ21_X1 : φ21 (algebraMap (MvPolynomial (Fin 2) K) L2 (MvPolynomial.X (1 : Fin 2))) =
      algebraMap (MvPolynomial (Fin 2) K) L1 (MvPolynomial.X 0) *
        IsLocalization.Away.invSelf (S := L1) (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) := by
    simp [φ21, ev21, IsLocalization.Away.lift_eq]
  have hφ21_inv : φ21 (IsLocalization.Away.invSelf (S := L2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K)) =
      algebraMap (MvPolynomial (Fin 2) K) L1 (MvPolynomial.X 1) := by
    have h0 := congrArg φ21 hmul2
    rw [map_mul, map_one, hφ21_X0] at h0
    calc φ21 (IsLocalization.Away.invSelf (S := L2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K))
        = φ21 (IsLocalization.Away.invSelf (S := L2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K)) *
            (IsLocalization.Away.invSelf (S := L1) (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) *
              algebraMap (MvPolynomial (Fin 2) K) L1 (MvPolynomial.X 1)) := by rw [hmul1, mul_one]
      _ = (φ21 (IsLocalization.Away.invSelf (S := L2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K)) *
            IsLocalization.Away.invSelf (S := L1) (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)) *
            algebraMap (MvPolynomial (Fin 2) K) L1 (MvPolynomial.X 1) := by ring
      _ = algebraMap (MvPolynomial (Fin 2) K) L1 (MvPolynomial.X 1) := by rw [h0, one_mul]
  have hφ12_inv : φ12 (IsLocalization.Away.invSelf (S := L1) (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)) =
      algebraMap (MvPolynomial (Fin 2) K) L2 (MvPolynomial.X 0) := by
    have h0 := congrArg φ12 hmul1
    rw [map_mul, map_one, hφ12_X1] at h0
    calc φ12 (IsLocalization.Away.invSelf (S := L1) (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K))
        = φ12 (IsLocalization.Away.invSelf (S := L1) (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)) *
            (IsLocalization.Away.invSelf (S := L2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) *
              algebraMap (MvPolynomial (Fin 2) K) L2 (MvPolynomial.X 0)) := by rw [hmul2, mul_one]
      _ = (φ12 (IsLocalization.Away.invSelf (S := L1) (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)) *
            IsLocalization.Away.invSelf (S := L2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K)) *
            algebraMap (MvPolynomial (Fin 2) K) L2 (MvPolynomial.X 0) := by ring
      _ = algebraMap (MvPolynomial (Fin 2) K) L2 (MvPolynomial.X 0) := by rw [h0, one_mul]
  have h12_21 : φ21.comp φ12 = RingHom.id L1 := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K))
    apply MvPolynomial.ringHom_ext
    · intro c; simp [φ12, φ21, ev12, ev21, IsLocalization.Away.lift_eq]
    · intro r; fin_cases r
      · change φ21 (φ12 (algebraMap (MvPolynomial (Fin 2) K) L1 (MvPolynomial.X (0 : Fin 2)))) = _
        rw [hφ12_X0, map_mul, hφ21_X1, hφ21_inv, mul_assoc, hmul1, mul_one]; rfl
      · change φ21 (φ12 (algebraMap (MvPolynomial (Fin 2) K) L1 (MvPolynomial.X (1 : Fin 2)))) = _
        rw [hφ12_X1, hφ21_inv]; rfl
  have h21_12 : φ12.comp φ21 = RingHom.id L2 := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K))
    apply MvPolynomial.ringHom_ext
    · intro c; simp [φ12, φ21, ev12, ev21, IsLocalization.Away.lift_eq]
    · intro r; fin_cases r
      · change φ12 (φ21 (algebraMap (MvPolynomial (Fin 2) K) L2 (MvPolynomial.X (0 : Fin 2)))) = _
        rw [hφ21_X0, hφ12_inv]; rfl
      · change φ12 (φ21 (algebraMap (MvPolynomial (Fin 2) K) L2 (MvPolynomial.X (1 : Fin 2)))) = _
        rw [hφ21_X1, map_mul, hφ12_X0, hφ12_inv, mul_assoc, hmul2, mul_one]; rfl
  let e12 : L1 ≃+* L2 := RingEquiv.ofRingHom φ12 φ21 h21_12 h12_21
  have hpoly_map : φ12 (algebraMap (MvPolynomial (Fin 2) K) L1 (weierstrassInfCurvePoly K a b)) =
      (IsLocalization.Away.invSelf (S := L2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K)) ^ 3 *
        algebraMap (MvPolynomial (Fin 2) K) L2 (weierstrassAffineCurvePoly K a b) := by
    simp only [weierstrassInfCurvePoly, weierstrassAffineCurvePoly, φ12, ev12,
      IsLocalization.Away.lift_eq, map_sub, map_add, map_mul, map_pow,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : IsLocalization.Away.invSelf (S := L2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ 3 *
        algebraMap (MvPolynomial (Fin 2) K) L2 (MvPolynomial.X 0) ^ 2 =
        IsLocalization.Away.invSelf (S := L2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) := by
      calc _ = IsLocalization.Away.invSelf (S := L2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) *
            (IsLocalization.Away.invSelf (S := L2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) *
              algebraMap (MvPolynomial (Fin 2) K) L2 (MvPolynomial.X 0)) ^ 2 := by ring
        _ = IsLocalization.Away.invSelf (S := L2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) := by
          rw [hmul2]; ring
    linear_combination -hsq
  have haff_prime : Prime (weierstrassAffineCurvePoly K a b) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (weierstrassAffineCurvePoly_irreducible K a b)
  have haff_not_dvd : ¬ (weierstrassAffineCurvePoly K a b ∣ MvPolynomial.X (0 : Fin 2)) := by
    rintro ⟨r, hr⟩
    have hX0_prime : Prime (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) :=
      mvPoly_prime_X0 K
    rcases hX0_prime.irreducible.isUnit_or_isUnit hr with hu | hr_u
    · exact haff_prime.not_isUnit hu
    · have h0' := congrArg
        (MvPolynomial.eval₂Hom Polynomial.C ![(0 : Polynomial K), Polynomial.X]) hr
      simp [weierstrassAffineCurvePoly] at h0'
      have hd1 : (-(Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b :
          Polynomial K)).natDegree = 3 := by
        rw [Polynomial.natDegree_neg]
        compute_degree!
      have hnz : (-(Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b :
          Polynomial K)) ≠ 0 := fun hz => by
        have := congrArg Polynomial.natDegree hz
        rw [hd1, Polynomial.natDegree_zero] at this
        omega
      have hnz' : -Polynomial.C b + (-(Polynomial.C a * Polynomial.X) + -Polynomial.X ^ 3) ≠ 0 := by
        rw [show -Polynomial.C b + (-(Polynomial.C a * Polynomial.X) + -Polynomial.X ^ 3) =
            -(Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) by ring]
        exact hnz
      have hr0 : MvPolynomial.eval₂Hom Polynomial.C ![(0 : Polynomial K), Polynomial.X] r = 0 :=
        h0'.symm.resolve_right hnz'
      have hru := hr_u.map
        (MvPolynomial.eval₂Hom Polynomial.C ![(0 : Polynomial K), Polynomial.X])
      rw [hr0] at hru
      exact not_isUnit_zero hru
  have haff_L2_prime : Prime (algebraMap (MvPolynomial (Fin 2) K) L2
      (weierstrassAffineCurvePoly K a b)) := by
    have hP := IsLocalization.isPrime_of_isPrime_disjoint
      (Submonoid.powers (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K)) L2
      (Ideal.span {weierstrassAffineCurvePoly K a b})
      (Ideal.isPrime_span_singleton_of_prime haff_prime)
      (by
        rw [Set.disjoint_left]
        rintro _ ⟨m, rfl⟩ hmem
        change (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ m ∈
          Ideal.span {weierstrassAffineCurvePoly K a b} at hmem
        rw [Ideal.mem_span_singleton] at hmem
        exact haff_not_dvd (haff_prime.dvd_of_dvd_pow hmem))
    have heq : Ideal.map (algebraMap (MvPolynomial (Fin 2) K) L2)
        (Ideal.span {weierstrassAffineCurvePoly K a b}) =
        Ideal.span {algebraMap (MvPolynomial (Fin 2) K) L2 (weierstrassAffineCurvePoly K a b)} := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [heq] at hP
    have hne : algebraMap (MvPolynomial (Fin 2) K) L2 (weierstrassAffineCurvePoly K a b) ≠ 0 := by
      intro hz
      have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) K) L2) :=
        IsLocalization.injective L2 (Submonoid.powers_le.mpr
          (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero (0 : Fin 2))))
      exact haff_prime.ne_zero (hinj (by simpa using hz))
    exact (Ideal.span_singleton_prime hne).mp hP
  have hinf_L1_prime : Prime (algebraMap (MvPolynomial (Fin 2) K) L1
      (weierstrassInfCurvePoly K a b)) := by
    have hunit_inv : IsUnit
        ((IsLocalization.Away.invSelf (S := L2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K)) ^ 3) :=
      (isUnit_iff_exists_inv.mpr ⟨algebraMap (MvPolynomial (Fin 2) K) L2 (MvPolynomial.X 0), hmul2⟩).pow 3
    have hp2 : Prime (e12 (algebraMap (MvPolynomial (Fin 2) K) L1 (weierstrassInfCurvePoly K a b))) := by
      change Prime (φ12 (algebraMap (MvPolynomial (Fin 2) K) L1 (weierstrassInfCurvePoly K a b)))
      rw [hpoly_map]
      exact (associated_unit_mul_left _ _ hunit_inv).prime_iff.mpr haff_L2_prime
    refine ⟨fun hz => hp2.1 (by rw [hz, map_zero]), fun hu => hp2.2.1 (hu.map e12), ?_⟩
    intro u v ⟨w, hw⟩
    have hd : e12 (algebraMap (MvPolynomial (Fin 2) K) L1 (weierstrassInfCurvePoly K a b)) ∣
        e12 u * e12 v := ⟨e12 w, by rw [← map_mul, ← map_mul, hw]⟩
    rcases hp2.2.2 (e12 u) (e12 v) hd with ⟨t, ht⟩ | ⟨t, ht⟩
    · left; refine ⟨e12.symm t, e12.injective ?_⟩; simpa [map_mul] using ht
    · right; refine ⟨e12.symm t, e12.injective ?_⟩; simpa [map_mul] using ht
  have hfac_L1 : algebraMap (MvPolynomial (Fin 2) K) L1 (weierstrassInfCurvePoly K a b) =
      algebraMap (MvPolynomial (Fin 2) K) L1 p * algebraMap (MvPolynomial (Fin 2) K) L1 q := by
    rw [← map_mul, ← hpq]
  rcases hinf_L1_prime.irreducible.isUnit_or_isUnit hfac_L1 with h | h
  · exact Or.inl (infCurve_unit_of_locAway K a b ⟨q, hpq⟩ h)
  · exact Or.inr (infCurve_unit_of_locAway K a b ⟨p, hpq.trans (mul_comm p q)⟩ h)

/-- The infinity-chart fibre ring `K[x₀, x₁] / (x₁ - x₀³ - a·x₀·x₁² - b·x₁³)` is a domain over
every field `K`. -/
theorem weierstrassInfCurveRing_isDomain (K : Type) [Field K] (a b : K) :
    IsDomain (MvPolynomial (Fin 2) K ⧸ Ideal.span {weierstrassInfCurvePoly K a b}) :=
  Ideal.Quotient.isDomain
    (hI := Ideal.isPrime_span_singleton_of_prime
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (weierstrassInfCurvePoly_irreducible K a b)))

/-! ## 3. Generic base-change primality for chart `(i, 1)` and `(i, 2)` fibres -/

/-- The chart-`(i, 1)` dehomogenized Weierstrass equation is `x₃ - x₂³ - f_i·x₂·x₃² - g_i·x₃³`. -/
theorem weierstrassChartPoly_one (k : Type) [CommRing k] {f g : MvPolynomial (Fin 3) k}
    (i : Fin 3) :
    weierstrassChartPoly k f g (i, 1) =
      MvPolynomial.X 3 - MvPolynomial.X 2 ^ 3 -
        baseIncl k (dehomP2 k i f) * MvPolynomial.X 2 * MvPolynomial.X 3 ^ 2 -
        baseIncl k (dehomP2 k i g) * MvPolynomial.X 3 ^ 3 := by
  have h10 : fiberElem k 1 0 = (MvPolynomial.X (2 : Fin 4) : MvPolynomial (Fin 4) k) := by
    rw [fiberElem, show (0 : Fin 3) = (p2OtherIdx 1 0).1 from rfl, fiberDehom_X_other]
    rfl
  have h12 : fiberElem k 1 2 = (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) k) := by
    rw [fiberElem, show (2 : Fin 3) = (p2OtherIdx 1 1).1 from rfl, fiberDehom_X_other]
    rfl
  dsimp only [weierstrassChartPoly]
  rw [h10, h12, fiberElem_self]
  ring

/-- The chart-`(i, 0)` dehomogenized Weierstrass equation is `x₂²·x₃ - 1 - f_i·x₃² - g_i·x₃³`. -/
theorem weierstrassChartPoly_zero (k : Type) [CommRing k] {f g : MvPolynomial (Fin 3) k}
    (i : Fin 3) :
    weierstrassChartPoly k f g (i, 0) =
      MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 - 1 -
        baseIncl k (dehomP2 k i f) * MvPolynomial.X 3 ^ 2 -
        baseIncl k (dehomP2 k i g) * MvPolynomial.X 3 ^ 3 := by
  have h01 : fiberElem k 0 1 = (MvPolynomial.X (2 : Fin 4) : MvPolynomial (Fin 4) k) := by
    rw [fiberElem, show (1 : Fin 3) = (p2OtherIdx 0 0).1 from rfl, fiberDehom_X_other]
    rfl
  have h02 : fiberElem k 0 2 = (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) k) := by
    rw [fiberElem, show (2 : Fin 3) = (p2OtherIdx 0 1).1 from rfl, fiberDehom_X_other]
    rfl
  dsimp only [weierstrassChartPoly]
  rw [h01, h02, fiberElem_self]
  ring

/-- Ring equivalence `k[s, t, x₂, x₃] ≃ₐ[k] MvPolynomial (Fin 2) (MvPolynomial (Fin 2) k)`
separating the base variables `(x₀, x₁)` from the fibre variables `(x₂, x₃)`. -/
def baseFiberSplitEquiv (k : Type) [CommRing k] :
    MvPolynomial (Fin 4) k ≃ₐ[k] MvPolynomial (Fin 2) (MvPolynomial (Fin 2) k) :=
  let toF : MvPolynomial (Fin 4) k →+* MvPolynomial (Fin 2) (MvPolynomial (Fin 2) k) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
      ![MvPolynomial.C (MvPolynomial.X 0), MvPolynomial.C (MvPolynomial.X 1),
        MvPolynomial.X 0, MvPolynomial.X 1]
  let fromF : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) k) →+* MvPolynomial (Fin 4) k :=
    MvPolynomial.eval₂Hom
      (MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1])
      ![MvPolynomial.X 2, MvPolynomial.X 3]
  have h1 : toF.comp fromF = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro p
      have hc : (toF.comp fromF).comp MvPolynomial.C = MvPolynomial.C := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [toF, fromF]
        · intro i; fin_cases i <;> simp [toF, fromF]
      exact RingHom.congr_fun hc p
    · intro i; fin_cases i <;> simp [toF, fromF]
  have h2 : fromF.comp toF = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [toF, fromF]
    · intro i; fin_cases i <;> simp [toF, fromF]
  AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom toF fromF h1 h2) (fun c => by
    simp [RingEquiv.ofRingHom_apply, toF, MvPolynomial.algebraMap_eq])

/-- If `P ∈ A[u][v]` is monic over an integral domain `A` with fraction field `K`, then
`A[u][v] ⧸ (P) →+* K[u][v] ⧸ (P_K)` is injective (polynomial division by a monic polynomial). -/
private theorem mem_span_of_map_mem_span_monic {A K : Type} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] (hinj : Function.Injective (algebraMap A K))
    {P : Polynomial (Polynomial A)} (hP : P.Monic) {h : Polynomial (Polynomial A)}
    (hdiv : Polynomial.map (Polynomial.mapRingHom (algebraMap A K)) P ∣
      Polynomial.map (Polynomial.mapRingHom (algebraMap A K)) h) :
    h ∈ Ideal.span ({P} : Set (Polynomial (Polynomial A))) := by
  let φ : Polynomial (Polynomial A) →+* Polynomial (Polynomial K) :=
    Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap A K))
  have hφ_inj : Function.Injective φ :=
    Polynomial.map_injective _ (Polynomial.map_injective _ hinj)
  have hsplit : h = h %ₘ P + P * (h /ₘ P) := (Polynomial.modByMonic_add_div h P).symm
  have hmod_div : φ P ∣ φ (h %ₘ P) := by
    have h1 := congrArg φ hsplit
    rw [map_add, map_mul] at h1
    have hd1 : φ P ∣ φ h := hdiv
    have hd2 : φ P ∣ φ P * φ (h /ₘ P) := dvd_mul_right _ _
    rw [h1] at hd1
    exact (dvd_add_left hd2).mp hd1
  have hmod_zero : h %ₘ P = 0 := by
    by_contra hne
    have hφ_ne : φ (h %ₘ P) ≠ 0 := fun hz => hne (hφ_inj (by simpa using hz))
    have hdeg_le : (φ P).natDegree ≤ (φ (h %ₘ P)).natDegree :=
      Polynomial.natDegree_le_of_dvd hmod_div hφ_ne
    have hdeg_lt : (h %ₘ P).natDegree < P.natDegree := by
      have hlt := Polynomial.degree_modByMonic_lt h hP
      have hPne : P ≠ 0 := hP.ne_zero
      rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hPne] at hlt
      exact WithBot.coe_lt_coe.mp hlt
    have hP_deg : (φ P).natDegree = P.natDegree :=
      hP.natDegree_map _
    have hr_deg : (φ (h %ₘ P)).natDegree ≤ (h %ₘ P).natDegree :=
      Polynomial.natDegree_map_le
    omega
  rw [hsplit, hmod_zero, zero_add, Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

/-- Ring isomorphism `k[s, t, x₂, x₃] ≃+* (k[s, t])[u][v]` (`u = x₂`, `v = x₃`). -/
def baseFiberPolyEquiv (k : Type) [CommRing k] :
    MvPolynomial (Fin 4) k ≃+* Polynomial (Polynomial (MvPolynomial (Fin 2) k)) :=
  (baseFiberSplitEquiv k).toRingEquiv.trans
    ((MvPolynomial.renameEquiv (MvPolynomial (Fin 2) k) (Equiv.swap (0 : Fin 2) 1)).toRingEquiv.trans
      ((MvPolynomial.finSuccEquiv (MvPolynomial (Fin 2) k) 1).toRingEquiv.trans
        (Polynomial.mapEquiv
          ((MvPolynomial.renameEquiv (MvPolynomial (Fin 2) k) finOneEquiv).toRingEquiv.trans
            (MvPolynomial.uniqueAlgEquiv (MvPolynomial (Fin 2) k) Unit).toRingEquiv))))

/-- **Generic primality of `q · R + (Q)`** whenever `Q` is associated to a monic polynomial in
`v` over `(k[s, t])[u]` (or in `u` over `(k[s, t])[v]`) and its fibre quotient over `κ(q)` is a
domain. -/
private theorem baseFiber_extended_isPrime_of_monic (k : Type) [Field k]
    (q : Ideal (MvPolynomial (Fin 2) k)) [hq : q.IsPrime]
    (e : MvPolynomial (Fin 4) k ≃+* Polynomial (Polynomial (MvPolynomial (Fin 2) k)))
    (he_base : ∀ a : MvPolynomial (Fin 2) k,
      e (baseIncl k a) = Polynomial.C (Polynomial.C a))
    (Q : MvPolynomial (Fin 4) k)
    (hQ_monic : (Polynomial.map (Polynomial.mapRingHom (Ideal.Quotient.mk q)) (e Q)).Monic)
    (hdom : IsDomain (Polynomial (Polynomial q.ResidueField) ⧸
      Ideal.span {Polynomial.map (Polynomial.mapRingHom
        ((algebraMap (MvPolynomial (Fin 2) k ⧸ q) q.ResidueField).comp (Ideal.Quotient.mk q))) (e Q)})) :
    (Ideal.map (baseIncl k) q ⊔ Ideal.span {Q}).IsPrime := by
  let A := MvPolynomial (Fin 2) k ⧸ q
  haveI : IsDomain A := Ideal.Quotient.isDomain q
  let K := q.ResidueField
  let qHom : MvPolynomial (Fin 2) k →+* A := Ideal.Quotient.mk q
  let aK : A →+* K := algebraMap A K
  let πK : MvPolynomial (Fin 2) k →+* K := aK.comp qHom
  let φA : Polynomial (Polynomial (MvPolynomial (Fin 2) k)) →+* Polynomial (Polynomial A) :=
    Polynomial.mapRingHom (Polynomial.mapRingHom qHom)
  let φK : Polynomial (Polynomial A) →+* Polynomial (Polynomial K) :=
    Polynomial.mapRingHom (Polynomial.mapRingHom aK)
  have hφ_comp : φK.comp φA = Polynomial.mapRingHom (Polynomial.mapRingHom πK) := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply MvPolynomial.ringHom_ext
        · intro c; simp [φK, φA, πK, aK, qHom, Polynomial.coe_mapRingHom]
        · intro x; simp [φK, φA, πK, aK, qHom, Polynomial.coe_mapRingHom]
      · simp [φK, φA, πK, aK, qHom, Polynomial.coe_mapRingHom]
    · simp [φK, φA, Polynomial.coe_mapRingHom]
  let ev : MvPolynomial (Fin 4) k →+* Polynomial (Polynomial K) ⧸
      Ideal.span {φK (φA (e Q))} :=
    (Ideal.Quotient.mk _).comp (φK.comp (φA.comp e.toRingHom))
  have hker : RingHom.ker ev = Ideal.map (baseIncl k) q ⊔ Ideal.span {Q} := by
    apply le_antisymm
    · intro P hP
      rw [RingHom.mem_ker] at hP
      change Ideal.Quotient.mk _ (φK (φA (e P))) = 0 at hP
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hP
      have hmemA :=
        mem_span_of_map_mem_span_monic (IsFractionRing.injective A K) hQ_monic hP
      obtain ⟨rA, hrA⟩ : φA (e Q) ∣ φA (e P) := by
        simpa only [φA, Polynomial.coe_mapRingHom, Ideal.mem_span_singleton] using hmemA
      have hsurj : Function.Surjective φA :=
        Polynomial.map_surjective _ (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective)
      obtain ⟨r, hr⟩ := hsurj rA
      have hdiff : φA (e (P - Q * e.symm r)) = 0 := by
        rw [map_sub, map_mul, RingEquiv.apply_symm_apply, map_sub, map_mul, hr, hrA, sub_self]
      have hkerA : ∀ G : Polynomial (Polynomial (MvPolynomial (Fin 2) k)),
          φA G = 0 → e.symm G ∈ Ideal.map (baseIncl k) q := by
        intro G hG
        have hG_coeff : ∀ i j : ℕ, ((G.coeff i).coeff j) ∈ q := by
          intro i j
          have hc := congrArg (fun p : Polynomial (Polynomial A) => (p.coeff i).coeff j) hG
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          simpa [φA, Polynomial.coe_mapRingHom, Polynomial.coeff_map, qHom] using hc
        have hG_sum : G = ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support,
            Polynomial.C (Polynomial.C ((G.coeff i).coeff j)) *
              Polynomial.C (Polynomial.X ^ j) * Polynomial.X ^ i := by
          conv_lhs => rw [G.as_sum_support_C_mul_X_pow]
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rw [(G.coeff i).as_sum_support_C_mul_X_pow]
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_pow]
        rw [hG_sum, map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_sum]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [map_mul, map_mul]
        have hbase_mem : e.symm (Polynomial.C (Polynomial.C ((G.coeff i).coeff j))) ∈
            Ideal.map (baseIncl k) q := by
          have heq : e.symm (Polynomial.C (Polynomial.C ((G.coeff i).coeff j))) =
              baseIncl k ((G.coeff i).coeff j) :=
            e.injective (by rw [RingEquiv.apply_symm_apply, he_base])
          rw [heq]
          exact Ideal.mem_map_of_mem (baseIncl k) (hG_coeff i j)
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hbase_mem)
      have hmem_q : P - Q * e.symm r ∈ Ideal.map (baseIncl k) q := by
        simpa using hkerA (e (P - Q * e.symm r)) hdiff
      have hmem_Q : Q * e.symm r ∈ Ideal.span ({Q} : Set (MvPolynomial (Fin 4) k)) :=
        Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
      have hP_eq : P = (P - Q * e.symm r) + Q * e.symm r := by ring
      rw [hP_eq]
      exact Submodule.add_mem _ (Ideal.mem_sup_left hmem_q) (Ideal.mem_sup_right hmem_Q)
    · refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro a ha
        change Ideal.Quotient.mk _ (φK (φA (e (baseIncl k a)))) = 0
        rw [he_base]
        have h0 : aK (qHom a) = 0 := by
          change aK (Ideal.Quotient.mk q a) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
        change Ideal.Quotient.mk _
          (Polynomial.map (Polynomial.mapRingHom aK)
            (Polynomial.map (Polynomial.mapRingHom qHom) (Polynomial.C (Polynomial.C a)))) = 0
        simp [Polynomial.map_C, Polynomial.coe_mapRingHom, h0]
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [← hker]
  haveI : IsDomain (Polynomial (Polynomial K) ⧸ Ideal.span {φK (φA (e Q))}) := by
    have heq : φK (φA (e Q)) = Polynomial.map (Polynomial.mapRingHom πK) (e Q) :=
      RingHom.congr_fun hφ_comp (e Q)
    rw [heq]; exact hdom
  exact RingHom.ker_isPrime ev

/-- Swap outer and inner variables in `Polynomial (Polynomial R)`. -/
def polySwapEquiv (R : Type) [CommRing R] :
    Polynomial (Polynomial R) ≃+* Polynomial (Polynomial R) :=
  let swap : Polynomial (Polynomial R) →+* Polynomial (Polynomial R) :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) Polynomial.X)
      (Polynomial.C Polynomial.X)
  have hinv : swap.comp swap = RingHom.id _ := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · ext x; simp [swap]
      · simp [swap]
    · simp [swap]
  RingEquiv.ofRingHom swap swap hinv hinv

/-- **Integrality over ALL base points (arbitrary residue field `κ(p)`)**: for every scheme
point `p : ↥(ProjectiveSpace k (Fin 3))`, every base chart `i`, and every prime `q` of
`k[s, t]` mapping to `p`, the fibre coordinate ring over the residue field `κ(p) = q.asIdeal.ResidueField`
is an integral domain (no `k`-rationality, closedness, characteristic, or `Δ ≠ 0` hypothesis). -/
theorem weierstrass_fibreIntegralAt_residueField (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (i : Fin 3)
    (q : PrimeSpectrum (MvPolynomial (Fin 2) k)) :
    let K := q.asIdeal.ResidueField
    let πK : MvPolynomial (Fin 2) k →+* K :=
      (algebraMap (MvPolynomial (Fin 2) k ⧸ q.asIdeal) K).comp (Ideal.Quotient.mk q.asIdeal)
    IsDomain (weierstrassAffineFibreRing K (πK (dehomP2 k i f)) (πK (dehomP2 k i g))) :=
  weierstrassAffineFibreRing_isDomain _ _ _

private theorem baseFiberSplitEquiv_baseIncl (k : Type) [CommRing k]
    (r : MvPolynomial (Fin 2) k) :
    baseFiberSplitEquiv k (baseIncl k r) = MvPolynomial.C r := by
  have hh : (baseFiberSplitEquiv k).toRingHom.comp (baseIncl k) = MvPolynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [baseFiberSplitEquiv, baseIncl]
    · intro s; fin_cases s <;> simp [baseFiberSplitEquiv, baseIncl]
  exact RingHom.congr_fun hh r

private theorem baseFiberSplitEquiv_X2 (k : Type) [CommRing k] :
    baseFiberSplitEquiv k (MvPolynomial.X 2) = MvPolynomial.X 0 := by
  simp [baseFiberSplitEquiv]

private theorem baseFiberSplitEquiv_X3 (k : Type) [CommRing k] :
    baseFiberSplitEquiv k (MvPolynomial.X 3) = MvPolynomial.X 1 := by
  simp [baseFiberSplitEquiv]

private theorem baseFiberPolyEquiv_baseIncl (k : Type) [CommRing k]
    (r : MvPolynomial (Fin 2) k) :
    baseFiberPolyEquiv k (baseIncl k r) = Polynomial.C (Polynomial.C r) := by
  change (Polynomial.mapEquiv _)
    ((MvPolynomial.finSuccEquiv (MvPolynomial (Fin 2) k) 1)
      ((MvPolynomial.renameEquiv _ (Equiv.swap (0 : Fin 2) 1))
        (baseFiberSplitEquiv k (baseIncl k r)))) = _
  rw [baseFiberSplitEquiv_baseIncl]
  simp only [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
    MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
    Polynomial.mapEquiv_apply, Polynomial.map_C]
  simp [MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]

private theorem baseFiberPolyEquiv_X2 (k : Type) [CommRing k] :
    baseFiberPolyEquiv k (MvPolynomial.X 2) = Polynomial.C Polynomial.X := by
  change (Polynomial.mapEquiv _)
    ((MvPolynomial.finSuccEquiv (MvPolynomial (Fin 2) k) 1)
      ((MvPolynomial.renameEquiv _ (Equiv.swap (0 : Fin 2) 1))
        (baseFiberSplitEquiv k (MvPolynomial.X 2)))) = _
  rw [baseFiberSplitEquiv_X2]
  simp only [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_left]
  change Polynomial.map _ ((MvPolynomial.finSuccEquiv (MvPolynomial (Fin 2) k) 1)
    (MvPolynomial.X (Fin.succ 0))) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  simp [MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, finOneEquiv]

private theorem baseFiberPolyEquiv_X3 (k : Type) [CommRing k] :
    baseFiberPolyEquiv k (MvPolynomial.X 3) = Polynomial.X := by
  change (Polynomial.mapEquiv _)
    ((MvPolynomial.finSuccEquiv (MvPolynomial (Fin 2) k) 1)
      ((MvPolynomial.renameEquiv _ (Equiv.swap (0 : Fin 2) 1))
        (baseFiberSplitEquiv k (MvPolynomial.X 3)))) = _
  rw [baseFiberSplitEquiv_X3]
  simp only [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_right,
    MvPolynomial.finSuccEquiv_X_zero, Polynomial.mapEquiv_apply, Polynomial.map_X]

private lemma wf_glueData_ι_isOpenImmersion (D : Scheme.GlueData.{0}) (p : D.J) :
    IsOpenImmersion (D.ι p) := inferInstance

private local instance wf_weierstrassGlue_ι_isOpenImmersion (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (p : Fin 3 × Fin 3) :
    IsOpenImmersion ((weierstrassGlue k 3 hf hg).ι p) :=
  wf_glueData_ι_isOpenImmersion (weierstrassGlue k 3 hf hg) p

set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem fibre_mem_weierstrassU9_iff (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (p0 q0 : Fin 3 × Fin 3)
    (y0 : PrimeSpectrum (MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g q0)) :
    (weierstrassGlue k 3 hf hg).ι q0 y0 ∈ ((weierstrassGlue k 3 hf hg).ι p0).opensRange ↔
      Ideal.Quotient.mk (weierstrassIdeal k f g q0) (bundleElem k q0 p0) ∉ y0.asIdeal :=
  ((bundleGlueSpec k 3).quotient (weierstrassIdeal k f g)
      (weierstrassIdeal_compat k 3 hf hg)).mem_opensRange_ι_iff
    ((bundleGlueSpec k 3).quotient_hcocycle (bundleGlueSpec_hcocycle k 3)
      (weierstrassIdeal k f g) (weierstrassIdeal_compat k 3 hf hg)) p0 q0 y0

set_option maxRecDepth 4000 in
/-- **Main theorem: topological irreducibility of EVERY fibre of `weierstrassCY3` inside the
nine-chart glued threefold `X_{f,g}`.** Holds for every field `k` (arbitrary characteristic),
every homogeneous `f` (deg 12), `g` (deg 18) (smooth, nodal, and cuspidal fibres alike), and every
scheme point `p : ↥(ProjectiveSpace k (Fin 3))` (including non-`k`-rational and non-closed points). -/
theorem weierstrass_fibre_isIrreducible (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (p : ↥(ProjectiveSpace k (Fin 3))) :
    IsIrreducible ((weierstrassPiP2 k 3 hf hg).base ⁻¹' {p}) := by
  let π := weierstrassPiP2 k 3 hf hg
  let X := weierstrassCY3 k hf hg
  let D := weierstrassGlue k 3 hf hg
  let P2D := p2Glue k
  haveI : ∀ i : Fin 3, IsOpenImmersion (P2D.ι i) := fun i => wf_glueData_ι_isOpenImmersion P2D i
  haveI : ∀ c : Fin 3 × Fin 3, IsOpenImmersion (D.ι c) := fun c => wf_glueData_ι_isOpenImmersion D c
  -- Find a base chart `i` containing `p`:
  obtain ⟨i, q, hq⟩ : ∃ (i : Fin 3) (q : PrimeSpectrum (MvPolynomial (Fin 2) k)),
      p = (p2GlueToProjectiveSpace k).base (P2D.ι i q) := by
    obtain ⟨p', rfl⟩ := (p2GlueToProjectiveSpace k).surjective p
    obtain ⟨i, q, rfl⟩ := P2D.ι_jointly_surjective p'
    exact ⟨i, q, rfl⟩
  let A := MvPolynomial (Fin 2) k ⧸ q.asIdeal
  haveI : IsDomain A := Ideal.Quotient.isDomain q.asIdeal
  let K := q.asIdeal.ResidueField
  let qHom : MvPolynomial (Fin 2) k →+* A := Ideal.Quotient.mk q.asIdeal
  let πK : MvPolynomial (Fin 2) k →+* K := (algebraMap A K).comp qHom
  let a := πK (dehomP2 k i f)
  let b := πK (dehomP2 k i g)
  let e2 := baseFiberPolyEquiv k
  have he2_base : ∀ r : MvPolynomial (Fin 2) k,
      e2 (baseIncl k r) = Polynomial.C (Polynomial.C r) := baseFiberPolyEquiv_baseIncl k
  have he2_X2 : e2 (MvPolynomial.X 2) = Polynomial.C Polynomial.X := baseFiberPolyEquiv_X2 k
  have he2_X3 : e2 (MvPolynomial.X 3) = Polynomial.X := baseFiberPolyEquiv_X3 k
  have hQ2_eq : e2 (weierstrassChartPoly k f g (i, 2)) =
      Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 +
        Polynomial.C (dehomP2 k i f) * Polynomial.X + Polynomial.C (dehomP2 k i g)) := by
    rw [weierstrassChartPoly_two]
    simp only [map_sub, map_mul, map_pow, he2_X2, he2_X3, he2_base,
      Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow]
    ring
  have hη2_prime : (Ideal.map (baseIncl k) q.asIdeal ⊔
      Ideal.span {weierstrassChartPoly k f g (i, 2)}).IsPrime := by
    refine baseFiber_extended_isPrime_of_monic k q.asIdeal e2 he2_base
      (weierstrassChartPoly k f g (i, 2)) ?_ ?_
    · rw [hQ2_eq]
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      exact Polynomial.monic_X_pow_sub_C _ (by decide)
    · rw [hQ2_eq]
      have hmap : Polynomial.map (Polynomial.mapRingHom πK)
          (Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 +
            Polynomial.C (dehomP2 k i f) * Polynomial.X + Polynomial.C (dehomP2 k i g))) =
          weierstrassAffineFibrePoly K a b := by
        simp [weierstrassAffineFibrePoly, a, b, Polynomial.map_sub, Polynomial.map_add,
          Polynomial.map_mul, Polynomial.map_pow]
      rw [hmap]
      exact weierstrassAffineFibreRing_isDomain K a b
  -- Swap `x₂, x₃` to make chart `(i, 1)` equation `-x₂³ + x₃ - ...` monic of degree 3 in `x₂`!
  let e1 := e2.trans (polySwapEquiv (MvPolynomial (Fin 2) k))
  have he1_base : ∀ r : MvPolynomial (Fin 2) k,
      e1 (baseIncl k r) = Polynomial.C (Polynomial.C r) := by
    intro r
    dsimp only [e1, RingEquiv.trans_apply]
    rw [he2_base]
    simp [polySwapEquiv, RingEquiv.ofRingHom_apply]
  have he1_X2 : e1 (MvPolynomial.X 2) = Polynomial.X := by
    dsimp only [e1, RingEquiv.trans_apply]
    rw [he2_X2]
    simp [polySwapEquiv, RingEquiv.ofRingHom_apply]
  have he1_X3 : e1 (MvPolynomial.X 3) = Polynomial.C Polynomial.X := by
    dsimp only [e1, RingEquiv.trans_apply]
    rw [he2_X3]
    simp [polySwapEquiv, RingEquiv.ofRingHom_apply]
  have hQ1_eq : e1 (-weierstrassChartPoly k f g (i, 1)) =
      Polynomial.X ^ 3 + (Polynomial.C (Polynomial.C (dehomP2 k i f) * Polynomial.X ^ 2) *
        Polynomial.X +
      Polynomial.C (Polynomial.C (dehomP2 k i g) * Polynomial.X ^ 3 - Polynomial.X)) := by
    rw [map_neg, weierstrassChartPoly_one]
    simp only [map_sub, map_mul, map_pow, map_neg, he1_X2, he1_X3, he1_base,
      Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow]
    ring
  have hη1_prime : (Ideal.map (baseIncl k) q.asIdeal ⊔
      Ideal.span {weierstrassChartPoly k f g (i, 1)}).IsPrime := by
    have hspan_neg : Ideal.span {-weierstrassChartPoly k f g (i, 1)} =
        Ideal.span {weierstrassChartPoly k f g (i, 1)} :=
      Ideal.span_singleton_neg _
    rw [← hspan_neg]
    refine baseFiber_extended_isPrime_of_monic k q.asIdeal e1 he1_base
      (-weierstrassChartPoly k f g (i, 1)) ?_ ?_
    · rw [hQ1_eq]
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C]
      exact Polynomial.monic_X_pow_add (by
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide)
        · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide))
    · have hring : Polynomial (Polynomial K) ⧸
          Ideal.span {Polynomial.map (Polynomial.mapRingHom πK)
            (e1 (-weierstrassChartPoly k f g (i, 1)))} ≃+*
          MvPolynomial (Fin 2) K ⧸ Ideal.span {weierstrassInfCurvePoly K a b} := by
        let eqv : Polynomial (Polynomial K) ≃+* MvPolynomial (Fin 2) K :=
          (Polynomial.mapEquiv
            ((MvPolynomial.renameEquiv K finOneEquiv).toRingEquiv.trans
              (MvPolynomial.uniqueAlgEquiv K Unit).toRingEquiv).symm).trans
            (MvPolynomial.finSuccEquiv K 1).symm.toRingEquiv
        have heqv_X : eqv Polynomial.X = MvPolynomial.X 0 := by
          apply (MvPolynomial.finSuccEquiv K 1).injective
          simp [eqv, Polynomial.mapEquiv, MvPolynomial.finSuccEquiv_X_zero]
        have heqv_CX : eqv (Polynomial.C Polynomial.X) = MvPolynomial.X 1 := by
          apply (MvPolynomial.finSuccEquiv K 1).injective
          change (MvPolynomial.finSuccEquiv K 1)
              ((MvPolynomial.finSuccEquiv K 1).symm
                (Polynomial.map _ (Polynomial.C Polynomial.X))) =
            (MvPolynomial.finSuccEquiv K 1) (MvPolynomial.X (Fin.succ 0))
          rw [AlgEquiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
          congr 1
          apply ((MvPolynomial.renameEquiv K finOneEquiv).trans
            (MvPolynomial.uniqueAlgEquiv K Unit)).injective
          simp [MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_X]
        have heqv_CC : ∀ c : K, eqv (Polynomial.C (Polynomial.C c)) = MvPolynomial.C c := by
          intro c
          apply (MvPolynomial.finSuccEquiv K 1).injective
          change (MvPolynomial.finSuccEquiv K 1)
              ((MvPolynomial.finSuccEquiv K 1).symm
                (Polynomial.map _ (Polynomial.C (Polynomial.C c)))) =
            (MvPolynomial.finSuccEquiv K 1) (MvPolynomial.C c)
          rw [AlgEquiv.apply_symm_apply, Polynomial.map_C]
          simp only [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
          congr 1
          apply ((MvPolynomial.renameEquiv K finOneEquiv).trans
            (MvPolynomial.uniqueAlgEquiv K Unit)).injective
          simp [MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_C]
        refine Ideal.quotientEquiv _ _ eqv ?_
        rw [Ideal.map_span, Set.image_singleton]
        have hval : eqv (Polynomial.map (Polynomial.mapRingHom πK)
            (e1 (-weierstrassChartPoly k f g (i, 1)))) = -weierstrassInfCurvePoly K a b := by
          rw [hQ1_eq]
          simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_C, Polynomial.coe_mapRingHom,
            map_add, map_sub, map_mul, map_pow, heqv_X, heqv_CX, heqv_CC,
            weierstrassInfCurvePoly, a, b]
          ring
        change Ideal.span {weierstrassInfCurvePoly K a b} =
          Ideal.span {eqv (Polynomial.map (Polynomial.mapRingHom πK)
            (e1 (-weierstrassChartPoly k f g (i, 1))))}
        rw [hval, Ideal.span_singleton_neg]
      haveI := weierstrassInfCurveRing_isDomain K a b
      exact hring.isDomain_iff.mpr inferInstance
  -- Define the quotient prime ideals `η2` and `η1` inside charts `(i, 2)` and `(i, 1)`.
  let η2 : PrimeSpectrum (MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g (i, 2)) :=
    ⟨Ideal.map (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)))
        (Ideal.map (baseIncl k) q.asIdeal ⊔ Ideal.span {weierstrassChartPoly k f g (i, 2)}),
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
        rw [Ideal.mk_ker]; exact le_sup_right)⟩
  let η1 : PrimeSpectrum (MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g (i, 1)) :=
    ⟨Ideal.map (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)))
        (Ideal.map (baseIncl k) q.asIdeal ⊔ Ideal.span {weierstrassChartPoly k f g (i, 1)}),
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
        rw [Ideal.mk_ker]; exact le_sup_right)⟩
  -- Helper: a chart `(j, α)` point maps to `p` iff its base comap equals `q` (in chart `j`).
  have hpi_chart : ∀ (j α : Fin 3)
      (w : PrimeSpectrum (MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g (j, α))),
      π.base (D.ι (j, α) w) =
        (p2GlueToProjectiveSpace k).base (P2D.ι j
          (PrimeSpectrum.comap ((Ideal.Quotient.mk (weierstrassIdeal k f g (j, α))).comp
            (baseIncl k)) w)) := by
    intro j α w
    have hcomp : D.ι (j, α) ≫ weierstrassPiP2 k 3 hf hg =
        Spec.map (CommRingCat.ofHom
          ((Ideal.Quotient.mk (weierstrassIdeal k f g (j, α))).comp (baseIncl k))) ≫
          P2D.ι j ≫ p2GlueToProjectiveSpace k := by
      dsimp only [weierstrassPiP2, P2D, D]
      rw [← Category.assoc, weierstrassGlue_ι_pi]
      exact Category.assoc _ _ _
    exact congrArg (fun m => m.base w) hcomp
  have hcomap_ext : ∀ (α : Fin 3)
      (hP : (Ideal.map (baseIncl k) q.asIdeal ⊔
        Ideal.span {weierstrassChartPoly k f g (i, α)}).IsPrime)
      (hdisj : ∀ r : MvPolynomial (Fin 2) k,
        baseIncl k r ∈ Ideal.map (baseIncl k) q.asIdeal ⊔
          Ideal.span {weierstrassChartPoly k f g (i, α)} → r ∈ q.asIdeal),
      PrimeSpectrum.comap ((Ideal.Quotient.mk (weierstrassIdeal k f g (i, α))).comp (baseIncl k))
        ⟨Ideal.map (Ideal.Quotient.mk (weierstrassIdeal k f g (i, α)))
          (Ideal.map (baseIncl k) q.asIdeal ⊔ Ideal.span {weierstrassChartPoly k f g (i, α)}),
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]; exact le_sup_right)⟩ = q := by
    intro α hP hdisj
    ext r
    change Ideal.Quotient.mk _ (baseIncl k r) ∈
      Ideal.map (Ideal.Quotient.mk _) (Ideal.map (baseIncl k) q.asIdeal ⊔ _) ↔ r ∈ q.asIdeal
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · rintro ⟨x, hx, heqx⟩
      have hdiff : x - baseIncl k r ∈ weierstrassIdeal k f g (i, α) :=
        Ideal.Quotient.eq.mp heqx
      have hba : baseIncl k r ∈ Ideal.map (baseIncl k) q.asIdeal ⊔
          Ideal.span {weierstrassChartPoly k f g (i, α)} := by
        have hdiff' : x - baseIncl k r ∈ Ideal.map (baseIncl k) q.asIdeal ⊔
            Ideal.span {weierstrassChartPoly k f g (i, α)} :=
          Ideal.mem_sup_right hdiff
        simpa using Submodule.sub_mem _ hx hdiff'
      exact hdisj r hba
    · intro hr
      exact ⟨baseIncl k r, Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hr), rfl⟩
  let ev1 : MvPolynomial (Fin 4) k →+* MvPolynomial (Fin 2) K ⧸
      Ideal.span {weierstrassInfCurvePoly K a b} :=
    (Ideal.Quotient.mk _).comp ((MvPolynomial.map πK).comp (baseFiberSplitEquiv k).toRingHom)
  have hker1 : Ideal.map (baseIncl k) q.asIdeal ⊔
      Ideal.span {weierstrassChartPoly k f g (i, 1)} ≤ RingHom.ker ev1 := by
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]; intro s hs
      change ev1 (baseIncl k s) = 0
      have hs0 : πK s = 0 := by
        change algebraMap A K (Ideal.Quotient.mk q.asIdeal s) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hs, map_zero]
      change Ideal.Quotient.mk _ (MvPolynomial.map πK (baseFiberSplitEquiv k (baseIncl k s))) = 0
      rw [baseFiberSplitEquiv_baseIncl, MvPolynomial.map_C, hs0, map_zero, map_zero]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      change Ideal.Quotient.mk _
        (MvPolynomial.map πK (baseFiberSplitEquiv k (weierstrassChartPoly k f g (i, 1)))) = 0
      rw [weierstrassChartPoly_one]
      refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ?_)
      rw [Set.mem_singleton_iff]
      simp only [map_sub, map_mul, map_pow, baseFiberSplitEquiv_X2, baseFiberSplitEquiv_X3,
        baseFiberSplitEquiv_baseIncl, MvPolynomial.map_X, MvPolynomial.map_C]
      simp only [weierstrassInfCurvePoly, a, b]
  -- `X 3 ∉ η1.asIdeal` because `X 3` is nonzero in the domain `K[x, z] / (weierstrassInfCurvePoly)`.
  have hX3_not_η1 : Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (MvPolynomial.X 3) ∉
      η1.asIdeal := by
    intro hmem
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem
    obtain ⟨x, hx, heqx⟩ := hmem
    have hX3_mem : (MvPolynomial.X 3 : MvPolynomial (Fin 4) k) ∈
        Ideal.map (baseIncl k) q.asIdeal ⊔ Ideal.span {weierstrassChartPoly k f g (i, 1)} := by
      have hdiff : x - MvPolynomial.X 3 ∈ Ideal.map (baseIncl k) q.asIdeal ⊔
          Ideal.span {weierstrassChartPoly k f g (i, 1)} :=
        Ideal.mem_sup_right (Ideal.Quotient.eq.mp heqx)
      simpa using Submodule.sub_mem _ hx hdiff
    have hzero : ev1 (MvPolynomial.X 3) = 0 := hker1 hX3_mem
    have hX1_mem : MvPolynomial.X (1 : Fin 2) ∈ Ideal.span {weierstrassInfCurvePoly K a b} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hval : ev1 (MvPolynomial.X 3) =
          Ideal.Quotient.mk (Ideal.span {weierstrassInfCurvePoly K a b}) (MvPolynomial.X 1) := by
        change Ideal.Quotient.mk _ (MvPolynomial.map πK (baseFiberSplitEquiv k (MvPolynomial.X 3))) = _
        rw [baseFiberSplitEquiv_X3, MvPolynomial.map_X]
      rw [← hval]
      exact hzero
    have hdvd : weierstrassInfCurvePoly K a b ∣ MvPolynomial.X (1 : Fin 2) :=
      Ideal.mem_span_singleton.mp hX1_mem
    obtain ⟨r, hr⟩ := hdvd
    have hX1_prime : Prime (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) :=
      mvPoly_prime_X1 K
    have hunit_or := hX1_prime.irreducible.isUnit_or_isUnit hr
    rcases hunit_or with hu | hru
    · exact weierstrassInfCurvePoly_not_isUnit K a b hu
    · exact X_one_not_dvd_weierstrassInfCurvePoly K a b
        ⟨(↑(hru.unit⁻¹) : MvPolynomial (Fin 2) K), by
          have hr_inv : r * (↑(hru.unit⁻¹) : MvPolynomial (Fin 2) K) = 1 := by
            have := congrArg (· * (↑(hru.unit⁻¹) : MvPolynomial (Fin 2) K)) hru.unit_spec
            simpa only [← Units.val_mul, mul_inv_cancel, Units.val_one] using this.symm
          calc weierstrassInfCurvePoly K a b
              = weierstrassInfCurvePoly K a b * 1 := (mul_one _).symm
            _ = weierstrassInfCurvePoly K a b * (r * ↑(hru.unit⁻¹)) := by rw [hr_inv]
            _ = (weierstrassInfCurvePoly K a b * r) * ↑(hru.unit⁻¹) := (mul_assoc _ _ _).symm
            _ = MvPolynomial.X 1 * ↑(hru.unit⁻¹) := by rw [← hr]⟩
  -- `π (D.ι (i, 2) η2) = p` and `π (D.ι (i, 1) η1) = p`.
  have hη2_pi : π.base (D.ι (i, 2) η2) = p := by
    rw [hpi_chart i 2 η2, hq]; congr 2
    exact hcomap_ext 2 hη2_prime (fun r hr => by
      by_contra hnot
      have hne : πK r ≠ 0 := fun hz => hnot (by
        have h1 : qHom r = 0 := IsFractionRing.injective A K (by simpa [πK] using hz)
        exact Ideal.Quotient.eq_zero_iff_mem.mp h1)
      let ev2 : MvPolynomial (Fin 4) k →+* MvPolynomial (Fin 2) K ⧸
          Ideal.span {weierstrassAffineCurvePoly K a b} :=
        (Ideal.Quotient.mk _).comp
          ((MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)).toRingHom.comp
            ((MvPolynomial.map πK).comp (baseFiberSplitEquiv k).toRingHom))
      have hker2 : Ideal.map (baseIncl k) q.asIdeal ⊔
          Ideal.span {weierstrassChartPoly k f g (i, 2)} ≤ RingHom.ker ev2 := by
        refine sup_le ?_ ?_
        · rw [Ideal.map_le_iff_le_comap]; intro s hs
          change ev2 (baseIncl k s) = 0
          have hs0 : πK s = 0 := by
            change algebraMap A K (Ideal.Quotient.mk q.asIdeal s) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hs, map_zero]
          change Ideal.Quotient.mk _
            ((MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1))
              (MvPolynomial.map πK (baseFiberSplitEquiv k (baseIncl k s)))) = 0
          rw [baseFiberSplitEquiv_baseIncl, MvPolynomial.map_C, hs0, map_zero, map_zero, map_zero]
        · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
          change Ideal.Quotient.mk _
            ((MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1))
              (MvPolynomial.map πK (baseFiberSplitEquiv k (weierstrassChartPoly k f g (i, 2))))) = 0
          rw [weierstrassChartPoly_two]
          refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ?_)
          rw [Set.mem_singleton_iff]
          simp only [map_sub, map_add, map_mul, map_pow, baseFiberSplitEquiv_X2, baseFiberSplitEquiv_X3,
            baseFiberSplitEquiv_baseIncl, MvPolynomial.map_X, MvPolynomial.map_C,
            MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, MvPolynomial.rename_C,
            Equiv.swap_apply_left, Equiv.swap_apply_right, weierstrassAffineCurvePoly, a, b]
          ring
      have h0 : ev2 (baseIncl k r) = 0 := hker2 hr
      have hC_mem : MvPolynomial.C (πK r) ∈ Ideal.span {weierstrassAffineCurvePoly K a b} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have hval : ev2 (baseIncl k r) =
            Ideal.Quotient.mk (Ideal.span {weierstrassAffineCurvePoly K a b})
              (MvPolynomial.C (πK r)) := by
          change Ideal.Quotient.mk _
            ((MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1))
              (MvPolynomial.map πK (baseFiberSplitEquiv k (baseIncl k r)))) = _
          rw [baseFiberSplitEquiv_baseIncl, MvPolynomial.map_C]
          simp [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
        rw [← hval]; exact h0
      have hunit : IsUnit (MvPolynomial.C (πK r) : MvPolynomial (Fin 2) K) :=
        (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C
      have htop : Ideal.span {weierstrassAffineCurvePoly K a b} = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ hC_mem hunit
      exact (Ideal.isPrime_span_singleton_of_prime
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp
          (weierstrassAffineCurvePoly_irreducible K a b))).ne_top htop)
  have hη1_pi : π.base (D.ι (i, 1) η1) = p := by
    rw [hpi_chart i 1 η1, hq]; congr 2
    exact hcomap_ext 1 hη1_prime (fun r hr => by
      by_contra hnot
      have hne : πK r ≠ 0 := fun hz => hnot (by
        have h1 : qHom r = 0 := IsFractionRing.injective A K (by simpa [πK] using hz)
        exact Ideal.Quotient.eq_zero_iff_mem.mp h1)
      have h0 : ev1 (baseIncl k r) = 0 := hker1 hr
      have hC_mem : MvPolynomial.C (πK r) ∈ Ideal.span {weierstrassInfCurvePoly K a b} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have hval : ev1 (baseIncl k r) =
            Ideal.Quotient.mk (Ideal.span {weierstrassInfCurvePoly K a b})
              (MvPolynomial.C (πK r)) := by
          change Ideal.Quotient.mk _ (MvPolynomial.map πK (baseFiberSplitEquiv k (baseIncl k r))) = _
          rw [baseFiberSplitEquiv_baseIncl, MvPolynomial.map_C]
        rw [← hval]; exact h0
      have hunit : IsUnit (MvPolynomial.C (πK r) : MvPolynomial (Fin 2) K) :=
        (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C
      have htop : Ideal.span {weierstrassInfCurvePoly K a b} = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ hC_mem hunit
      exact (Ideal.isPrime_span_singleton_of_prime
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp
          (weierstrassInfCurvePoly_irreducible K a b))).ne_top htop)
  let η : X := D.ι (i, 2) η2
  -- Show any chart `(i, 2)` point lying over `p` has `η2 ≤ w`, hence lies in `closure {η}`.
  have hchart2_cl : ∀ w : PrimeSpectrum (MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g (i, 2)),
      π.base (D.ι (i, 2) w) = p → D.ι (i, 2) w ∈ closure {η} := by
    intro w hw
    rw [hpi_chart i 2 w, hq] at hw
    haveI : IsIso (p2GlueToProjectiveSpace k) := inferInstance
    have hw_q : PrimeSpectrum.comap ((Ideal.Quotient.mk _).comp (baseIncl k)) w = q :=
      (P2D.ι i).isOpenEmbedding.injective
        ((p2GlueToProjectiveSpace k).isOpenEmbedding.injective hw)
    have hle : η2.asIdeal ≤ w.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro r hr
        have : r ∈ (PrimeSpectrum.comap ((Ideal.Quotient.mk _).comp (baseIncl k)) w).asIdeal := by
          rw [hw_q]; exact hr
        exact this
      · rw [Ideal.span_singleton_le_iff_mem]
        change Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
          (weierstrassChartPoly k f g (i, 2)) ∈ w.asIdeal
        have hzero : Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
            (weierstrassChartPoly k f g (i, 2)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
        rw [hzero]
        exact w.asIdeal.zero_mem
    have hspec : w ∈ closure ({η2} : Set _) :=
      specializes_iff_mem_closure.mp ((PrimeSpectrum.le_iff_specializes η2 w).mp hle)
    have hcl := image_closure_subset_closure_image (D.ι (i, 2)).continuous ⟨w, hspec, rfl⟩
    convert hcl using 2
    exact Set.image_singleton.symm
  have hmem_Q := fibre_mem_weierstrassU9_iff k hf hg
  have hsub : π.base ⁻¹' {p} ⊆ closure {η} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
    obtain ⟨⟨j, α⟩, y0, rfl⟩ := D.ι_jointly_surjective x
    let y : PrimeSpectrum (MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g (j, α)) := y0
    have hmem_i : D.ι (j, α) y ∈ (D.ι (i, α)).opensRange := by
      have hbase_mem : baseElem k j i ∉ y.asIdeal.comap
          ((Ideal.Quotient.mk _).comp (baseIncl k)) := by
        have hpy : (p2GlueToProjectiveSpace k).base (P2D.ι j
            (PrimeSpectrum.comap ((Ideal.Quotient.mk _).comp (baseIncl k)) y)) = p := by
          rw [← hx]; exact (hpi_chart j α y).symm
        rw [hq] at hpy
        haveI : IsIso (p2GlueToProjectiveSpace k) := inferInstance
        have hj_in_i : P2D.ι j
            (PrimeSpectrum.comap ((Ideal.Quotient.mk _).comp (baseIncl k)) y) ∈
            (P2D.ι i).opensRange :=
          ⟨q, ((p2GlueToProjectiveSpace k).isOpenEmbedding.injective hpy).symm⟩
        exact ((p2GlueSpec k).mem_opensRange_ι_iff (p2GlueSpec_hcocycle k) i j _).mp hj_in_i
      refine (hmem_Q (i, α) (j, α) y).mpr ?_
      change Ideal.Quotient.mk _ (baseIncl k (baseElem k j i) * fiberElem k α α) ∉ y.asIdeal
      rw [fiberElem_self, mul_one]
      exact hbase_mem
    obtain ⟨w0, hw⟩ := hmem_i
    let w : PrimeSpectrum (MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g (i, α)) := w0
    change D.ι (i, α) w = D.ι (j, α) y at hw
    rw [← hw] at hx ⊢
    have hα : α = 0 ∨ α = 1 ∨ α = 2 := by fin_cases α <;> simp
    rcases hα with rfl | rfl | rfl
    · have hX3 : Ideal.Quotient.mk (weierstrassIdeal k f g (i, 0)) (MvPolynomial.X 3) ∉
          w.asIdeal := by
        intro hz
        have hrel : Ideal.Quotient.mk (weierstrassIdeal k f g (i, 0))
            (weierstrassChartPoly k f g (i, 0)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
        rw [weierstrassChartPoly_zero] at hrel
        have hmem0 : Ideal.Quotient.mk (weierstrassIdeal k f g (i, 0))
            (MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 - 1 -
              baseIncl k (dehomP2 k i f) * MvPolynomial.X 3 ^ 2 -
              baseIncl k (dehomP2 k i g) * MvPolynomial.X 3 ^ 3) ∈ w.asIdeal := by
          rw [hrel]; exact w.asIdeal.zero_mem
        simp only [map_sub, map_mul, map_pow, map_one] at hmem0
        have h1 : (1 : MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g (i, 0)) ∈ w.asIdeal := by
          let mk0 := Ideal.Quotient.mk (weierstrassIdeal k f g (i, 0))
          have ht1 : mk0 (MvPolynomial.X 2) ^ 2 * mk0 (MvPolynomial.X 3) ∈ w.asIdeal :=
            w.asIdeal.mul_mem_left (mk0 (MvPolynomial.X 2) ^ 2) hz
          have ht2 : mk0 (baseIncl k (dehomP2 k i f)) * mk0 (MvPolynomial.X 3) ^ 2 ∈ w.asIdeal := by
            rw [sq, ← mul_assoc]
            exact w.asIdeal.mul_mem_left (mk0 (baseIncl k (dehomP2 k i f)) * mk0 (MvPolynomial.X 3)) hz
          have ht3 : mk0 (baseIncl k (dehomP2 k i g)) * mk0 (MvPolynomial.X 3) ^ 3 ∈ w.asIdeal := by
            rw [pow_succ, ← mul_assoc]
            exact w.asIdeal.mul_mem_left (mk0 (baseIncl k (dehomP2 k i g)) * mk0 (MvPolynomial.X 3) ^ 2) hz
          have hsub_mem := w.asIdeal.sub_mem (w.asIdeal.sub_mem (w.asIdeal.sub_mem ht1 hmem0) ht2) ht3
          convert hsub_mem using 1
          dsimp only [mk0]
          ring
        exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      have hin2 : D.ι (i, 0) w ∈ (D.ι (i, 2)).opensRange :=
        (hmem_Q (i, 2) (i, 0) w).mpr (by
          change Ideal.Quotient.mk _ (baseIncl k (baseElem k i i) * fiberElem k 0 2) ∉ w.asIdeal
          have hbe : baseElem k i i = 1 := by simp [baseElem]
          have hfe : fiberElem k 0 2 = MvPolynomial.X 3 := by
            rw [fiberElem, show (2 : Fin 3) = (p2OtherIdx 0 1).1 from rfl, fiberDehom_X_other]; rfl
          rw [hbe, hfe, map_one, one_mul]; exact hX3)
      obtain ⟨w2, hw2⟩ := hin2
      change D.ι (i, 2) w2 = D.ι (i, 0) w at hw2
      rw [← hw2] at hx ⊢
      exact hchart2_cl w2 hx
    · -- Chart `(i, 1)`: `η1 ≤ w`, and `D.ι (i, 1) η1 ∈ closure {η}` via chart `(i, 2)`!
      have hin2 : D.ι (i, 1) η1 ∈ (D.ι (i, 2)).opensRange :=
        (hmem_Q (i, 2) (i, 1) η1).mpr (by
          change Ideal.Quotient.mk _ (baseIncl k (baseElem k i i) * fiberElem k 1 2) ∉ η1.asIdeal
          have hbe : baseElem k i i = 1 := by simp [baseElem]
          have hfe : fiberElem k 1 2 = MvPolynomial.X 3 := by
            rw [fiberElem, show (2 : Fin 3) = (p2OtherIdx 1 1).1 from rfl, fiberDehom_X_other]; rfl
          rw [hbe, hfe, map_one, one_mul]; exact hX3_not_η1)
      obtain ⟨η1_in2, hη1_eq⟩ := hin2
      have hη1_cl : D.ι (i, 1) η1 ∈ closure {η} := by
        rw [← hη1_eq]
        exact hchart2_cl η1_in2 (by rw [hη1_eq]; exact hη1_pi)
      rw [hpi_chart i 1 w, hq] at hx
      haveI : IsIso (p2GlueToProjectiveSpace k) := inferInstance
      have hw_q : PrimeSpectrum.comap ((Ideal.Quotient.mk _).comp (baseIncl k)) w = q :=
        (P2D.ι i).isOpenEmbedding.injective
          ((p2GlueToProjectiveSpace k).isOpenEmbedding.injective hx)
      have hle : η1.asIdeal ≤ w.asIdeal := by
        rw [Ideal.map_le_iff_le_comap]
        refine sup_le ?_ ?_
        · rw [Ideal.map_le_iff_le_comap]
          intro r hr
          have : r ∈ (PrimeSpectrum.comap ((Ideal.Quotient.mk _).comp (baseIncl k)) w).asIdeal := by
            rw [hw_q]; exact hr
          exact this
        · rw [Ideal.span_singleton_le_iff_mem]
          change Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
            (weierstrassChartPoly k f g (i, 1)) ∈ w.asIdeal
          have hzero : Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
              (weierstrassChartPoly k f g (i, 1)) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
          rw [hzero]
          exact w.asIdeal.zero_mem
      have hspec : w ∈ closure ({η1} : Set _) :=
        specializes_iff_mem_closure.mp ((PrimeSpectrum.le_iff_specializes η1 w).mp hle)
      have hcl1 : D.ι (i, 1) w ∈ closure {D.ι (i, 1) η1} := by
        have h := image_closure_subset_closure_image (D.ι (i, 1)).continuous ⟨w, hspec, rfl⟩
        convert h using 2
        exact Set.image_singleton.symm
      exact closure_minimal (Set.singleton_subset_iff.mpr hη1_cl) isClosed_closure hcl1
    · exact hchart2_cl w hx
  exact isIrreducible_of_subset_closure_singleton hη2_pi hsub

end BirkarProblem6.StringTheory.WeierstrassScheme

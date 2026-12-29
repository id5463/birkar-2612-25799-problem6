import Mathlib
import BirkarProblem6.StringTheory.BlrScheme
import BirkarProblem6.StringTheory.WeierstrassSchemeDemarkingModel

/-!
# Glued scheme `Bl_1 ℙ² = 𝔽₁`, `L^m` transition units, blowdown compatibility, and `h⁰(Bl_1 ℙ², L) = 9`

This module closes the remaining `Bl_1 ℙ²` items from `docs/FutureWork.md` (Tier 1 backlog T1-c),
building directly on `BirkarProblem6.StringTheory.BlrScheme`:

1. **Ring-level chart transitions and glued scheme `blBase k`:**
   `blPhi k i j : Localization.Away (blElem k j i) →+* Localization.Away (blElem k i j)` lifts
   the exponent-level transition matrices `BlrScheme.blChg` to the localization rings via a uniform
   integer-power helper `intPow`. We prove `blPhi_self`, `blPhi_inv`, `blGlueSpec_hunit_e`, and the
   triple-overlap cocycle `blGlueSpec_hcocycle`, assembling the Mathlib `Scheme.GlueData`
   (`blGlue k`), the scheme `blBase k : Scheme.{0}`, and the chart-membership criterion
   `bl_mem_opensRange_ι_iff` (`AffineGlueSpec.mem_opensRange_ι_iff`).
2. **Chart-level blowdown compatibility:**
   `blBlowdown_comp_blPhi` proves that the four blowdown homomorphisms `blBlowdown k i` agree on
   every pairwise overlap `U_i ∩ U_j` up to the homogeneous rescaling unit `blRescaleUnit k i j` of
   `𝒪(1)`.
3. **Line-bundle transition units of `L^m = (π^*𝒪(3) - E)^m`:**
   `blLmUnit k i j m : (Localization.Away (blElem k i j))ˣ` gives the explicit transition units
   `s_j / s_i` (with local generators `s_0 = x₀^{3m}`, `s_1 = x₀^m x₂^{2m}`, `s_2 = x₁^{3m}`,
   `s_3 = x₁^m x₂^{2m}`), together with `blLmUnit_self`, `blLmUnit_coe`, and `blLmUnit_cocycle`.
4. **Affine-vs-projective vanishing comparison at `[0:0:1]`:**
   `vanishesAtPoint_001_iff_mem_blCentre_pow` proves that for every field `k` (arbitrary
   characteristic), every homogeneous `F` of degree `D`, and every `m : ℕ`,
   `VanishesAtPoint ![0, 0, 1] m F ↔ F ∈ blCentre k ^ m`, upgrading
   `blBlowdown_dvd_exceptional` directly to `BlSection` (`blBlowdown_dvd_exceptional_of_blSection`).
5. **Exact classical count `h⁰(Bl_1 ℙ², L) = 9`:**
   For any single nonzero centre `p : Fin 3 → k`, `blSectionSubmodule_one_one_eq_ker` identifies
   `blSectionSubmodule ![p] 1` with the kernel of the surjective evaluation functional on
   `homogeneousSubmodule (Fin 3) k 3`, and rank-nullity proves
   `blSectionSubmodule_one_one_finrank : Module.finrank k (blSectionSubmodule ![p] 1) = 9` and
   `blSection_finrank_one_one_eq_blTwistH0_sub_one : Module.finrank k (blSectionSubmodule ![p] 1) = blTwistH0 k 1 - 1`.

Honest scope note: `Bl_r ℙ²` for `r ≥ 2` is non-toric and remains at the linear-system level of
`ScalarDiscConverseDelPezzo.lean` / `BlrScheme.lean`; identifying the geometric global sections
`H⁰(blBase k, L^m)` with `blSectionSubmodule ![ ![0,0,1] ] m` is recorded as a follow-up item.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MvPolynomial

namespace BirkarProblem6.StringTheory.BlrScheme

open BirkarProblem6.StringTheory.WeierstrassScheme

/-! ## 1. Integer powers with an explicit inverse witness -/

/-- Integer power of `x` in a commutative ring using `u` for negative exponents. -/
def intPow {A : Type} [CommRing A] (x u : A) (n : ℤ) : A :=
  if 0 ≤ n then x ^ n.toNat else u ^ (-n).toNat

@[simp]
theorem intPow_zero {A : Type} [CommRing A] (x u : A) : intPow x u 0 = 1 := by
  simp [intPow]

@[simp]
theorem intPow_one {A : Type} [CommRing A] (x u : A) : intPow x u 1 = x := by
  simp [intPow]

theorem intPow_neg_one {A : Type} [CommRing A] (x u : A) : intPow x u (-1) = u := by
  simp [intPow]

theorem intPow_of_nonneg {A : Type} [CommRing A] (x u : A) {n : ℤ} (hn : 0 ≤ n) :
    intPow x u n = x ^ n.toNat := by
  simp [intPow, hn]

theorem intPow_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x u : A) (n : ℤ) :
    f (intPow x u n) = intPow (f x) (f u) n := by
  unfold intPow
  split_ifs <;> simp only [map_pow]

/-- If `u * x = 1`, `intPow x u n` coincides with `((Units.mk ...)^n : A)`. -/
theorem intPow_eq_zpow {A : Type} [CommRing A] {x u : A} (hux : u * x = 1) (n : ℤ) :
    intPow x u n = ((⟨x, u, by rw [mul_comm]; exact hux, hux⟩ : Aˣ) ^ n : A) := by
  let ux : Aˣ := ⟨x, u, by rw [mul_comm]; exact hux, hux⟩
  unfold intPow
  split_ifs with hn
  · lift n to ℕ using hn
    simp only [Int.toNat_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
  · have hpos : 0 < -n := by omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, -n = (m : ℤ) := ⟨(-n).toNat, (Int.toNat_of_nonneg hpos.le).symm⟩
    have hn_eq : n = -(m : ℤ) := by omega
    rw [hn_eq]
    simp only [neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast]
    have hinv : ((ux⁻¹ : Aˣ) : A) = u := rfl
    rw [← inv_pow, Units.val_pow_eq_pow_val, hinv]

theorem intPow_add {A : Type} [CommRing A] {x u : A} (hux : u * x = 1) (m n : ℤ) :
    intPow x u (m + n) = intPow x u m * intPow x u n := by
  rw [intPow_eq_zpow hux, intPow_eq_zpow hux, intPow_eq_zpow hux, zpow_add, Units.val_mul]

theorem intPow_add_nonneg {A : Type} [CommRing A] (x u : A) {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    intPow x u (m + n) = intPow x u m * intPow x u n := by
  rw [intPow_of_nonneg _ _ (add_nonneg hm hn), intPow_of_nonneg _ _ hm, intPow_of_nonneg _ _ hn,
    Int.toNat_add hm hn, pow_add]

theorem intPow_mul_nonneg {A : Type} [CommRing A] (x u v : A) {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    intPow (intPow x u m) v n = intPow x u (m * n) := by
  rw [intPow_of_nonneg _ _ hn, intPow_of_nonneg _ _ hm,
    intPow_of_nonneg _ _ (mul_nonneg hm hn), Int.toNat_mul hm hn, ← pow_mul]

theorem intPow_zpow_mul {A : Type} [CommRing A] {x u : A} (hux : u * x = 1) (m n : ℤ) :
    intPow (intPow x u m) (intPow x u (-m)) n = intPow x u (m * n) := by
  let ux : Aˣ := ⟨x, u, by rw [mul_comm]; exact hux, hux⟩
  have h1 : intPow x u m = ((ux ^ m : Aˣ) : A) := intPow_eq_zpow hux m
  have h2 : intPow x u (-m) = ((ux ^ (-m) : Aˣ) : A) := intPow_eq_zpow hux (-m)
  have hinv : intPow x u (-m) * intPow x u m = 1 := by
    rw [h1, h2, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  rw [intPow_eq_zpow hux (m * n), intPow_eq_zpow hinv n]
  have hu : (⟨intPow x u m, intPow x u (-m), by rw [mul_comm]; exact hinv, hinv⟩ : Aˣ) = ux ^ m := by
    ext
    exact h1
  rw [hu, ← zpow_mul]

theorem intPow_isUnit {A : Type} [CommRing A] {x u : A} (hux : u * x = 1) (n : ℤ) :
    IsUnit (intPow x u n) := by
  rw [intPow_eq_zpow hux]
  exact Units.isUnit _

private theorem eq_of_mul_eq_one {A : Type} [CommRing A] {x y z : A}
    (hxy : x * y = 1) (hxz : x * z = 1) : y = z := by
  calc y = y * (x * z) := by rw [hxz, mul_one]
    _ = (x * y) * z := by ring
    _ = z := by rw [hxy, one_mul]

private theorem intPow_pair_eq {A : Type} [CommRing A] {x₀ u₀ x₁ u₁ y : A}
    {a b k : ℤ}
    (h0 : k < 0 → u₀ * x₀ = 1)
    (h1 : k < 0 → u₁ * x₁ = 1)
    (ha : a < 0 → u₀ * x₀ = 1)
    (hb : b < 0 → u₁ * x₁ = 1)
    (hy : k < 0 → y * (intPow x₀ u₀ a * intPow x₁ u₁ b) = 1) :
    intPow (intPow x₀ u₀ a * intPow x₁ u₁ b) y k =
      intPow x₀ u₀ (k * a) * intPow x₁ u₁ (k * b) := by
  by_cases hk : 0 ≤ k
  · rw [intPow_of_nonneg _ _ hk, mul_pow]
    have hpow : ∀ (x u : A) (e : ℤ), (e < 0 → u * x = 1) →
        (intPow x u e) ^ k.toNat = intPow x u (k * e) := by
      intro x u e he
      by_cases hee : 0 ≤ e
      · rw [intPow_of_nonneg x u hee, intPow_of_nonneg x u (mul_nonneg hk hee),
          ← pow_mul, mul_comm e.toNat k.toNat, ← Int.toNat_mul hk hee]
      · have heneg : e < 0 := lt_of_not_ge hee
        have hux := he heneg
        rw [intPow_eq_zpow hux e, intPow_eq_zpow hux (k * e)]
        lift k to ℕ using hk
        simp only [Int.toNat_natCast, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    rw [hpow x₀ u₀ a ha, hpow x₁ u₁ b hb]
  · have hkneg : k < 0 := lt_of_not_ge hk
    have hu0 := h0 hkneg
    have hu1 := h1 hkneg
    have hprod_inv :
        (intPow x₀ u₀ (-a) * intPow x₁ u₁ (-b)) *
          (intPow x₀ u₀ a * intPow x₁ u₁ b) = 1 := by
      calc (intPow x₀ u₀ (-a) * intPow x₁ u₁ (-b)) *
              (intPow x₀ u₀ a * intPow x₁ u₁ b)
          = (intPow x₀ u₀ (-a) * intPow x₀ u₀ a) *
              (intPow x₁ u₁ (-b) * intPow x₁ u₁ b) := by ring
        _ = intPow x₀ u₀ (-a + a) * intPow x₁ u₁ (-b + b) := by
              rw [← intPow_add hu0, ← intPow_add hu1]
        _ = 1 := by simp
    have hy_eq : y = intPow x₀ u₀ (-a) * intPow x₁ u₁ (-b) :=
      eq_of_mul_eq_one (by rw [mul_comm]; exact hy hkneg) (by rw [mul_comm]; exact hprod_inv)
    have hm : 0 ≤ -k := by omega
    rw [intPow, if_neg hk, hy_eq, mul_pow]
    have hpow_neg : ∀ (x u : A) (e : ℤ), u * x = 1 →
        (intPow x u (-e)) ^ (-k).toNat = intPow x u (k * e) := by
      intro x u e hux
      rw [intPow_eq_zpow hux (-e), intPow_eq_zpow hux (k * e),
        ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
      have hexp : (-e) * ↑(-k).toNat = k * e := by
        rw [Int.toNat_of_nonneg hm]
        ring
      rw [hexp]
    rw [hpow_neg x₀ u₀ a hu0, hpow_neg x₁ u₁ b hu1]

private theorem intPow_prod_add {A : Type} [CommRing A] {x u : A}
    {a b c d : ℤ}
    (hu : (a < 0 ∨ b < 0 ∨ c < 0 ∨ d < 0) → u * x = 1) :
    intPow x u (a * b) * intPow x u (c * d) = intPow x u (a * b + c * d) := by
  by_cases hneg : a < 0 ∨ b < 0 ∨ c < 0 ∨ d < 0
  · exact (intPow_add (hu hneg) _ _).symm
  · push Not at hneg
    rcases hneg with ⟨ha, hb, hc, hd⟩
    exact (intPow_add_nonneg x u (mul_nonneg ha hb) (mul_nonneg hc hd)).symm

/-! ## 2. Ring-level chart transitions for `Bl_1 ℙ² = 𝔽₁` -/

/-- The complementary coordinate index in `Fin 2`. -/
def blOther : Fin 2 → Fin 2 := fun s => if s = 0 then 1 else 0

/-- The factor of `blElem k i j` corresponding to coordinate `s : Fin 2`. -/
def blFac (k : Type) [CommRing k] (i j : Fin 4) (s : Fin 2) : MvPolynomial (Fin 2) k :=
  if s = 0 then blBaseFac k i j else blFibFac k i j

theorem blFac_mul_other (k : Type) [CommRing k] (i j : Fin 4) (s : Fin 2) :
    blFac k i j s * blFac k i j (blOther s) = blElem k i j := by
  fin_cases s
  · simp [blFac, blOther, blElem]
  · simp [blFac, blOther, blElem, mul_comm]

/-- Predicate asserting that coordinate `s` is inverted on `D(blElem k i j)`. -/
def blInverted (i j : Fin 4) (s : Fin 2) : Prop :=
  (s = 0 ∧ blBase i ≠ blBase j) ∨ (s = 1 ∧ blFib i ≠ blFib j)

instance (i j : Fin 4) (s : Fin 2) : Decidable (blInverted i j s) := by
  unfold blInverted; infer_instance

theorem blInverted_symm {i j : Fin 4} {s : Fin 2} (h : blInverted i j s) :
    blInverted j i s := by
  rcases h with ⟨hs, hb⟩ | ⟨hs, hf⟩
  · exact Or.inl ⟨hs, hb.symm⟩
  · exact Or.inr ⟨hs, hf.symm⟩

theorem blInverted_trans {i j l : Fin 4} {s : Fin 2} (h : blInverted j l s) :
    blInverted i j s ∨ blInverted i l s := by
  rcases h with ⟨rfl, hb⟩ | ⟨rfl, hf⟩
  · by_cases h1 : blBase i = blBase j
    · exact Or.inr (Or.inl ⟨rfl, by rw [h1]; exact hb⟩)
    · exact Or.inl (Or.inl ⟨rfl, h1⟩)
  · by_cases h1 : blFib i = blFib j
    · exact Or.inr (Or.inr ⟨rfl, by rw [h1]; exact hf⟩)
    · exact Or.inl (Or.inr ⟨rfl, h1⟩)

theorem blFac_eq_X_of_inverted (k : Type) [CommRing k] (i j : Fin 4) (s : Fin 2)
    (hs : blInverted i j s) : blFac k i j s = MvPolynomial.X s := by
  rcases hs with ⟨rfl, hb⟩ | ⟨rfl, hf⟩
  · simp [blFac, blBaseFac, hb]
  · simp [blFac, blFibFac, hf]

private theorem blInvSelf_mul (k : Type) [CommRing k] (i j : Fin 4) :
    IsLocalization.Away.invSelf (S := Localization.Away (blElem k i j)) (blElem k i j) *
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k i j)) (blElem k i j) = 1 := by
  rw [mul_comm]
  exact IsLocalization.Away.mul_invSelf (blElem k i j)

/-- Candidate inverse of coordinate `X s` on `D(blElem k i j)` (valid when `blInverted i j s`). -/
noncomputable def blInvX (k : Type) [CommRing k] (i j : Fin 4) (s : Fin 2) :
    Localization.Away (blElem k i j) :=
  IsLocalization.Away.invSelf (S := Localization.Away (blElem k i j)) (blElem k i j) *
    algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k i j))
      (blFac k i j (blOther s))

theorem blInvX_mul (k : Type) [CommRing k] (i j : Fin 4) (s : Fin 2)
    (hs : blInverted i j s) :
    blInvX k i j s *
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k i j)) (MvPolynomial.X s) = 1 := by
  rw [← blFac_eq_X_of_inverted k i j s hs, blInvX, mul_assoc, ← map_mul,
    mul_comm (blFac k i j _), blFac_mul_other k i j s, blInvSelf_mul k i j]

/-- Integer power of coordinate `X s` in `Localization.Away (blElem k i j)`. -/
noncomputable def blXPow (k : Type) [CommRing k] (i j : Fin 4) (s : Fin 2) (n : ℤ) :
    Localization.Away (blElem k i j) :=
  intPow (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k i j)) (MvPolynomial.X s))
    (blInvX k i j s) n

/-- Image of chart-`j` coordinate `X r` on the overlap `D(blElem k i j) ⊂ U_i`. -/
noncomputable def blCoord (k : Type) [CommRing k] (i j : Fin 4) (r : Fin 2) :
    Localization.Away (blElem k i j) :=
  blXPow k i j 0 (blChg i j r 0) * blXPow k i j 1 (blChg i j r 1)

/-- Substitution homomorphism pulling chart-`j` polynomials back to `D(blElem k i j)`. -/
noncomputable def blSub (k : Type) [CommRing k] (i j : Fin 4) :
    MvPolynomial (Fin 2) k →+* Localization.Away (blElem k i j) :=
  MvPolynomial.eval₂Hom
    ((algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k i j))).comp MvPolynomial.C)
    (blCoord k i j)

private theorem blChg_zero_one_eq_zero (i j : Fin 4) : blChg i j 0 1 = 0 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem blChg_one_zero_ne_imp_base_ne (i j : Fin 4) (h : blChg i j 1 0 ≠ 0) :
    blBase i ≠ blBase j := by
  fin_cases i <;> fin_cases j <;> first | decide | exact absurd rfl h

theorem blXPow_isUnit_of_inverted (k : Type) [CommRing k] (i j : Fin 4) (s : Fin 2)
    (hs : blInverted i j s) (n : ℤ) : IsUnit (blXPow k i j s n) :=
  intPow_isUnit (blInvX_mul k i j s hs) n

theorem blCoord_isUnit_of_inverted (k : Type) [CommRing k] (i j : Fin 4) (r : Fin 2)
    (hr : blInverted i j r) : IsUnit (blCoord k i j r) := by
  have h0 : IsUnit (blXPow k i j 0 (blChg i j r 0)) := by
    by_cases hz : blChg i j r 0 = 0
    · simp [blXPow, hz]
    · have hinv0 : blInverted i j 0 := by
        fin_cases r
        · exact hr
        · exact Or.inl ⟨rfl, blChg_one_zero_ne_imp_base_ne i j hz⟩
      exact blXPow_isUnit_of_inverted k i j 0 hinv0 _
  have h1 : IsUnit (blXPow k i j 1 (blChg i j r 1)) := by
    fin_cases r
    · simp [blXPow, blChg_zero_one_eq_zero]
    · exact blXPow_isUnit_of_inverted k i j 1 hr _
  exact h0.mul h1

/-- `blElem k j i` becomes a unit under `blSub k i j`. -/
theorem blSub_elem_isUnit (k : Type) [CommRing k] (i j : Fin 4) :
    IsUnit (blSub k i j (blElem k j i)) := by
  rw [blElem, map_mul]
  refine IsUnit.mul ?_ ?_
  · by_cases hb : blBase j = blBase i
    · simp [blBaseFac, hb]
    · rw [show blBaseFac k j i = MvPolynomial.X 0 from by simp [blBaseFac, hb]]
      change IsUnit (blCoord k i j 0)
      exact blCoord_isUnit_of_inverted k i j 0 (Or.inl ⟨rfl, Ne.symm hb⟩)
  · by_cases hf : blFib j = blFib i
    · simp [blFibFac, hf]
    · rw [show blFibFac k j i = MvPolynomial.X 1 from by simp [blFibFac, hf]]
      change IsUnit (blCoord k i j 1)
      exact blCoord_isUnit_of_inverted k i j 1 (Or.inr ⟨rfl, Ne.symm hf⟩)

/-- **Ring-level chart transition of `Bl_1 ℙ²`**:
`Localization.Away (blElem k j i) →+* Localization.Away (blElem k i j)`. -/
noncomputable def blPhi (k : Type) [CommRing k] (i j : Fin 4) :
    Localization.Away (blElem k j i) →+* Localization.Away (blElem k i j) :=
  Localization.awayLift (blSub k i j) (blElem k j i) (blSub_elem_isUnit k i j)

theorem blPhi_alg (k : Type) [CommRing k] (i j : Fin 4) (z : MvPolynomial (Fin 2) k) :
    blPhi k i j (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k j i)) z) =
      blSub k i j z :=
  IsLocalization.Away.lift_eq (blElem k j i) (blSub_elem_isUnit k i j) z

theorem blPhi_algebraMap_X (k : Type) [CommRing k] (i j : Fin 4) (r : Fin 2) :
    blPhi k i j (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k j i))
      (MvPolynomial.X r)) = blCoord k i j r := by
  rw [blPhi_alg]
  simp [blSub]

theorem blPhi_algebraMap_C (k : Type) [CommRing k] (i j : Fin 4) (c : k) :
    blPhi k i j (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k j i))
      (MvPolynomial.C c)) =
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k i j)) (MvPolynomial.C c) := by
  rw [blPhi_alg]
  simp [blSub]

/-- Uniform evaluation of a monomial `blXPow k j l 0 e₀ * blXPow k j l 1 e₁` under any ring
homomorphism `f : Localization.Away (blElem k j l) →+* B` matching `blChg i j` on `X 0, X 1`. -/
private theorem blPhi_comp_coord_general {k : Type} [CommRing k] {B : Type} [CommRing B]
    (i j l : Fin 4)
    (f : Localization.Away (blElem k j l) →+* B)
    (x u : Fin 2 → B)
    (hux : ∀ s : Fin 2, blInverted i j s ∨ blInverted j l s → u s * x s = 1)
    (hfX : ∀ r : Fin 2,
      f (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X r)) =
        intPow (x 0) (u 0) (blChg i j r 0) * intPow (x 1) (u 1) (blChg i j r 1))
    (e₀ e₁ : ℤ)
    (he₀ : e₀ < 0 → blInverted j l 0)
    (he₁ : e₁ < 0 → blInverted j l 1) :
    f (blXPow k j l 0 e₀ * blXPow k j l 1 e₁) =
      intPow (x 0) (u 0) (e₀ * blChg i j 0 0 + e₁ * blChg i j 1 0) *
        intPow (x 1) (u 1) (e₀ * blChg i j 0 1 + e₁ * blChg i j 1 1) := by
  have hfactor : ∀ (r : Fin 2) (e : ℤ), (e < 0 → blInverted j l r) →
      f (blXPow k j l r e) =
        intPow (x 0) (u 0) (e * blChg i j r 0) * intPow (x 1) (u 1) (e * blChg i j r 1) := by
    intro r e he
    have haux : ∀ (s : Fin 2), blChg i j r s ≠ 0 → blInverted i j s ∨ blInverted j l s := by
      intro s hs
      by_cases hr : r = s
      · subst hr; by_cases hinv : blInverted j l r
        · exact Or.inr hinv
        · exact Or.inl (by
            fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases r <;> simp_all [blInverted, blChg, blBase, blFib])
      · fin_cases r <;> fin_cases s
        · exact absurd rfl hr
        · exact absurd (blChg_zero_one_eq_zero i j) hs
        · exact Or.inl (Or.inl ⟨rfl, blChg_one_zero_ne_imp_base_ne i j hs⟩)
        · exact absurd rfl hr
    unfold blXPow
    rw [intPow_map, hfX r]
    by_cases he_nn : 0 ≤ e
    · rw [intPow_of_nonneg _ _ he_nn, mul_pow]
      have hpow : ∀ (s : Fin 2),
          (intPow (x s) (u s) (blChg i j r s)) ^ e.toNat =
            intPow (x s) (u s) (e * blChg i j r s) := by
        intro s
        by_cases hsn : 0 ≤ blChg i j r s
        · rw [intPow_of_nonneg _ _ hsn, intPow_of_nonneg _ _ (mul_nonneg he_nn hsn),
            ← pow_mul, mul_comm (blChg i j r s).toNat e.toNat, ← Int.toNat_mul he_nn hsn]
        · have hsneg : blChg i j r s < 0 := lt_of_not_ge hsn
          have hus := hux s (Or.inl (blChg_neg_only i j r s hsneg))
          rw [intPow_eq_zpow hus, intPow_eq_zpow hus, ← Units.val_pow_eq_pow_val,
            ← zpow_natCast, ← zpow_mul, Int.toNat_of_nonneg he_nn]
      rw [hpow 0, hpow 1]
    · have hneg : e < 0 := lt_of_not_ge he_nn
      have hinv := he hneg
      have hstep : ∀ (s : Fin 2),
          intPow (x s) (u s) (-blChg i j r s) * intPow (x s) (u s) (blChg i j r s) = 1 := by
        intro s
        by_cases hsz : blChg i j r s = 0
        · simp [hsz]
        · have haux' : blInverted i j s ∨ blInverted j l s := by
            by_cases hr : r = s
            · subst hr; exact Or.inr hinv
            · fin_cases r <;> fin_cases s
              · exact absurd rfl hr
              · exact absurd (blChg_zero_one_eq_zero i j) hsz
              · exact Or.inl (Or.inl ⟨rfl, blChg_one_zero_ne_imp_base_ne i j hsz⟩)
              · exact absurd rfl hr
          rw [← intPow_add (hux s haux'), neg_add_cancel, intPow_zero]
      have hinv_eq :
          (intPow (x 0) (u 0) (-blChg i j r 0) * intPow (x 1) (u 1) (-blChg i j r 1)) *
            (intPow (x 0) (u 0) (blChg i j r 0) * intPow (x 1) (u 1) (blChg i j r 1)) = 1 := by
        calc _ = (intPow (x 0) (u 0) (-blChg i j r 0) * intPow (x 0) (u 0) (blChg i j r 0)) *
                 (intPow (x 1) (u 1) (-blChg i j r 1) * intPow (x 1) (u 1) (blChg i j r 1)) := by ring
          _ = 1 := by rw [hstep 0, hstep 1, mul_one]
      have hf_eq : f (blInvX k j l r) =
          intPow (x 0) (u 0) (-blChg i j r 0) * intPow (x 1) (u 1) (-blChg i j r 1) := by
        have h0 := congrArg f (blInvX_mul k j l r hinv)
        rw [map_mul, map_one, hfX r] at h0
        exact eq_of_mul_eq_one (by rw [mul_comm]; exact h0) (by rw [mul_comm]; exact hinv_eq)
      have hpow_neg : ∀ (s : Fin 2),
          (intPow (x s) (u s) (-blChg i j r s)) ^ (-e).toNat =
            intPow (x s) (u s) (e * blChg i j r s) := by
        intro s
        by_cases hsz : blChg i j r s = 0
        · simp [hsz]
        · have haux' : blInverted i j s ∨ blInverted j l s := by
            by_cases hr : r = s
            · subst hr; exact Or.inr hinv
            · fin_cases r <;> fin_cases s
              · exact absurd rfl hr
              · exact absurd (blChg_zero_one_eq_zero i j) hsz
              · exact Or.inl (Or.inl ⟨rfl, blChg_one_zero_ne_imp_base_ne i j hsz⟩)
              · exact absurd rfl hr
          rw [intPow_eq_zpow (hux s haux'), intPow_eq_zpow (hux s haux'),
            ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
            Int.toNat_of_nonneg (by omega)]
          congr 2; ring
      rw [intPow, if_neg he_nn, hf_eq, mul_pow, hpow_neg 0, hpow_neg 1]
  rw [map_mul, hfactor 0 e₀ he₀, hfactor 1 e₁ he₁]
  have hre :
      (intPow (x 0) (u 0) (e₀ * blChg i j 0 0) * intPow (x 1) (u 1) (e₀ * blChg i j 0 1)) *
        (intPow (x 0) (u 0) (e₁ * blChg i j 1 0) * intPow (x 1) (u 1) (e₁ * blChg i j 1 1)) =
      (intPow (x 0) (u 0) (e₀ * blChg i j 0 0) * intPow (x 0) (u 0) (e₁ * blChg i j 1 0)) *
        (intPow (x 1) (u 1) (e₀ * blChg i j 0 1) * intPow (x 1) (u 1) (e₁ * blChg i j 1 1)) := by ring
  rw [hre]
  congr 1
  · by_cases h0 : blInverted i j 0 ∨ blInverted j l 0
    · exact (intPow_add (hux 0 h0) _ _).symm
    · have ha0 : 0 ≤ blChg i j 0 0 := by
        by_contra hc; exact h0 (Or.inl (blChg_neg_only i j 0 0 (lt_of_not_ge hc)))
      have ha1 : 0 ≤ blChg i j 1 0 := by
        by_contra hc; exact h0 (Or.inl (blChg_neg_only i j 1 0 (lt_of_not_ge hc)))
      have he0n : 0 ≤ e₀ := by
        by_contra hc; exact h0 (Or.inr (he₀ (lt_of_not_ge hc)))
      have he1n : 0 ≤ e₁ := by
        by_cases hz : blChg i j 1 0 = 0
        · simp [hz]
        · exact absurd (Or.inl (Or.inl ⟨rfl, blChg_one_zero_ne_imp_base_ne i j hz⟩)) h0
      exact (intPow_add_nonneg (x 0) (u 0) (mul_nonneg he0n ha0) (mul_nonneg he1n ha1)).symm
  · by_cases h1 : blInverted i j 1 ∨ blInverted j l 1
    · exact (intPow_add (hux 1 h1) _ _).symm
    · have hb1 : 0 ≤ blChg i j 1 1 := by
        by_contra hc; exact h1 (Or.inl (blChg_neg_only i j 1 1 (lt_of_not_ge hc)))
      have he1n : 0 ≤ e₁ := by
        by_contra hc; exact h1 (Or.inr (he₁ (lt_of_not_ge hc)))
      simp only [blChg_zero_one_eq_zero, mul_zero, zero_add, intPow_zero, one_mul]

/-- Pairwise transition composition `blPhi k i j` composed with `blPhi k j i` is the identity. -/
theorem blPhi_inv (k : Type) [CommRing k] (i j : Fin 4) :
    (blPhi k i j).comp (blPhi k j i) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (M := Submonoid.powers (blElem k i j))
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, RingHom.id_apply, blPhi_algebraMap_C]
  · intro r
    simp only [RingHom.comp_apply, RingHom.id_apply, blPhi_algebraMap_X]
    change blPhi k i j (blXPow k j i 0 (blChg j i r 0) * blXPow k j i 1 (blChg j i r 1)) =
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k i j)) (MvPolynomial.X r)
    rw [blPhi_comp_coord_general i j i (blPhi k i j)
      (fun s => algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X s))
      (fun s => blInvX k i j s)
      (fun s hs => blInvX_mul k i j s (hs.elim id blInverted_symm))
      (fun r' => blPhi_algebraMap_X k i j r')
      (blChg j i r 0) (blChg j i r 1)
      (fun h => blChg_neg_only j i r 0 h)
      (fun h => blChg_neg_only j i r 1 h)]
    rw [← blChg_comp i j i r 0, ← blChg_comp i j i r 1, blChg_self i r 0, blChg_self i r 1]
    fin_cases r <;> simp

/-- Self-transition is the identity ring homomorphism. -/
theorem blPhi_self (k : Type) [CommRing k] (i : Fin 4) :
    blPhi k i i = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (M := Submonoid.powers (blElem k i i))
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, RingHom.id_apply, blPhi_algebraMap_C]
  · intro r
    simp only [RingHom.comp_apply, RingHom.id_apply, blPhi_algebraMap_X, blCoord, blChg_self]
    fin_cases r <;> simp [blXPow]

/-- On `D(blElem k i j * blElem k i l)`, `X s` has an inverse whenever `blInverted i j s` or
`blInverted i l s`. -/
private theorem blTriple_invX_exists (k : Type) [CommRing k] (i j l : Fin 4) (s : Fin 2)
    (hs : blInverted i j s ∨ blInverted i l s) :
    ∃ u : Localization.Away (blElem k i j * blElem k i l),
      u * algebraMap (MvPolynomial (Fin 2) k)
        (Localization.Away (blElem k i j * blElem k i l)) (MvPolynomial.X s) = 1 := by
  rcases hs with hij | hil
  · refine ⟨IsLocalization.Away.awayToAwayRight (S := Localization.Away (blElem k i j))
      (P := Localization.Away (blElem k i j * blElem k i l)) (blElem k i j) (blElem k i l)
      (blInvX k i j s), ?_⟩
    have h0 := congrArg
      (IsLocalization.Away.awayToAwayRight (S := Localization.Away (blElem k i j))
        (P := Localization.Away (blElem k i j * blElem k i l)) (blElem k i j) (blElem k i l))
      (blInvX_mul k i j s hij)
    simpa only [map_mul, map_one, IsLocalization.Away.awayToAwayRight_eq] using h0
  · refine ⟨IsLocalization.Away.awayToAwayLeft (S := Localization.Away (blElem k i l))
      (P := Localization.Away (blElem k i j * blElem k i l)) (blElem k i l) (blElem k i j)
      (blInvX k i l s), ?_⟩
    have h0 := congrArg
      (IsLocalization.Away.awayToAwayLeft (S := Localization.Away (blElem k i l))
        (P := Localization.Away (blElem k i j * blElem k i l)) (blElem k i l) (blElem k i j))
      (blInvX_mul k i l s hil)
    simpa only [map_mul, map_one, IsLocalization.Away.awayToAwayLeft_eq] using h0

/-- On `D(blElem k i j * blElem k i l)`, the pulled-back generator `blElem k j l` is a unit. -/
theorem blGlueSpec_hunit_e (k : Type) [CommRing k] (i j l : Fin 4) :
    IsUnit
      (IsLocalization.Away.awayToAwayRight (S := Localization.Away (blElem k i j))
        (P := Localization.Away (blElem k i j * blElem k i l)) (blElem k i j) (blElem k i l)
        (blPhi k i j (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k j i))
          (blElem k j l)))) := by
  let rR := IsLocalization.Away.awayToAwayRight (S := Localization.Away (blElem k i j))
    (P := Localization.Away (blElem k i j * blElem k i l)) (blElem k i j) (blElem k i l)
  let alg := algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k i j * blElem k i l))
  have hunitX : ∀ s : Fin 2, blInverted i j s ∨ blInverted j l s → IsUnit (alg (MvPolynomial.X s)) := by
    intro s hs
    have hs' : blInverted i j s ∨ blInverted i l s :=
      hs.elim Or.inl blInverted_trans
    obtain ⟨u, hu⟩ := blTriple_invX_exists k i j l s hs'
    exact isUnit_iff_exists_inv.mpr ⟨u, by rw [mul_comm]; exact hu⟩
  have hunitCoord : ∀ r : Fin 2, blInverted j l r → IsUnit (rR (blCoord k i j r)) := by
    intro r hr
    change IsUnit (rR (blXPow k i j 0 (blChg i j r 0) * blXPow k i j 1 (blChg i j r 1)))
    rw [map_mul]
    have hpow_u : ∀ s : Fin 2, IsUnit (rR (blXPow k i j s (blChg i j r s))) := by
      intro s
      by_cases hsz : blChg i j r s = 0
      · simp [blXPow, hsz]
      · have hs' : blInverted i j s ∨ blInverted j l s := by
          by_cases hrs : r = s
          · subst hrs; exact Or.inr hr
          · fin_cases r <;> fin_cases s
            · exact absurd rfl hrs
            · exact absurd (blChg_zero_one_eq_zero i j) hsz
            · exact Or.inl (Or.inl ⟨rfl, blChg_one_zero_ne_imp_base_ne i j hsz⟩)
            · exact absurd rfl hrs
        obtain ⟨u, hu⟩ := blTriple_invX_exists k i j l s (hs'.elim Or.inl blInverted_trans)
        have hmap : rR (blXPow k i j s (blChg i j r s)) =
            intPow (alg (MvPolynomial.X s)) u (blChg i j r s) := by
          unfold blXPow
          rw [intPow_map]
          have hx : rR (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X s)) =
              alg (MvPolynomial.X s) := IsLocalization.Away.awayToAwayRight_eq _ _ _
          rw [hx]
          by_cases hpos : 0 ≤ blChg i j r s
          · rw [intPow_of_nonneg _ _ hpos, intPow_of_nonneg _ _ hpos]
          · have hinv_ij : blInverted i j s := blChg_neg_only i j r s (lt_of_not_ge hpos)
            have h0 := congrArg rR (blInvX_mul k i j s hinv_ij)
            rw [map_mul, map_one, hx] at h0
            have heq := eq_of_mul_eq_one (by rw [mul_comm]; exact h0) (by rw [mul_comm]; exact hu)
            rw [heq]
        rw [hmap]
        exact intPow_isUnit hu _
    exact (hpow_u 0).mul (hpow_u 1)
  rw [blElem, map_mul, map_mul]
  refine IsUnit.mul ?_ ?_
  · by_cases hb : blBase j = blBase l
    · simp [blBaseFac, hb]
    · rw [show blBaseFac k j l = MvPolynomial.X 0 from by simp [blBaseFac, hb],
        blPhi_algebraMap_X]
      exact hunitCoord 0 (Or.inl ⟨rfl, hb⟩)
  · by_cases hf : blFib j = blFib l
    · simp [blFibFac, hf]
    · rw [show blFibFac k j l = MvPolynomial.X 1 from by simp [blFibFac, hf],
        blPhi_algebraMap_X]
      exact hunitCoord 1 (Or.inr ⟨rfl, hf⟩)

/-- **The four-chart affine gluing specification of `Bl_1 ℙ² = 𝔽₁`**. -/
abbrev blGlueSpec (k : Type) [CommRing k] : AffineGlueSpec where
  J := Fin 4
  R _ := MvPolynomial (Fin 2) k
  e i j := blElem k i j
  e_self i := by
    change IsUnit (blElem k i i)
    rw [blElem_self]
    exact isUnit_one
  φ i j := blPhi k i j
  φ_self i := blPhi_self k i
  φ_inv i j := blPhi_inv k i j
  hunit_e i j l := blGlueSpec_hunit_e k i j l

/-- **Triple-overlap cocycle law of `Bl_1 ℙ² = 𝔽₁`**: the three chart transitions compose to the
identity on every triple overlap. -/
theorem blGlueSpec_hcocycle (k : Type) [CommRing k]
    (i j l : (blGlueSpec k).J) (z : (blGlueSpec k).R i) :
    (blGlueSpec k).tripleTrans i j l
      ((blGlueSpec k).tripleTrans j l i
        ((blGlueSpec k).tripleTrans l i j
          (algebraMap ((blGlueSpec k).R i)
            (Localization.Away ((blGlueSpec k).e i j * (blGlueSpec k).e i l)) z))) =
      algebraMap ((blGlueSpec k).R i)
        (Localization.Away ((blGlueSpec k).e i j * (blGlueSpec k).e i l)) z := by
  let S := blGlueSpec k
  let B := Localization.Away (blElem k i j * blElem k i l)
  let alg : MvPolynomial (Fin 2) k →+* B := algebraMap (MvPolynomial (Fin 2) k) B
  let rR : Localization.Away (blElem k i j) →+* B :=
    IsLocalization.Away.awayToAwayRight (S := Localization.Away (blElem k i j))
      (P := B) (blElem k i j) (blElem k i l)
  let t1 : Localization.Away (blElem k l i) →+* B :=
    (S.tripleTrans i j l).comp ((S.tripleTrans j l i).comp
      (IsLocalization.Away.awayToAwayLeft (S := Localization.Away (blElem k l i))
        (P := Localization.Away (blElem k l i * blElem k l j)) (blElem k l i) (blElem k l j)))
  let t2 : Localization.Away (blElem k j l) →+* B :=
    (S.tripleTrans i j l).comp
      (IsLocalization.Away.awayToAwayLeft (S := Localization.Away (blElem k j l))
        (P := Localization.Away (blElem k j l * blElem k j i)) (blElem k j l) (blElem k j i))
  let u : Fin 2 → B := fun s =>
    if h : blInverted i j s ∨ blInverted i l s then
      Classical.choose (blTriple_invX_exists k i j l s h)
    else 0
  have hu : ∀ s : Fin 2, blInverted i j s ∨ blInverted i l s → u s * alg (MvPolynomial.X s) = 1 := by
    intro s hs
    simp only [u, dif_pos hs]
    exact Classical.choose_spec (blTriple_invX_exists k i j l s hs)
  have ht2_X : ∀ r : Fin 2,
      t2 (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X r)) =
        intPow (alg (MvPolynomial.X 0)) (u 0) (blChg i j r 0) *
          intPow (alg (MvPolynomial.X 1)) (u 1) (blChg i j r 1) := by
    intro r
    dsimp only [t2]
    simp only [RingHom.comp_apply, IsLocalization.Away.awayToAwayLeft_eq]
    rw [S.tripleTrans_algebraMap i j l (MvPolynomial.X r)]
    change rR (blPhi k i j (algebraMap _ _ (MvPolynomial.X r))) = _
    rw [blPhi_algebraMap_X, blCoord, map_mul]
    have hp : ∀ s : Fin 2,
        rR (blXPow k i j s (blChg i j r s)) =
          intPow (alg (MvPolynomial.X s)) (u s) (blChg i j r s) := by
      intro s
      unfold blXPow
      rw [intPow_map]
      have hx : rR (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X s)) =
          alg (MvPolynomial.X s) := IsLocalization.Away.awayToAwayRight_eq _ _ _
      rw [hx]
      by_cases hpos : 0 ≤ blChg i j r s
      · rw [intPow_of_nonneg _ _ hpos, intPow_of_nonneg _ _ hpos]
      · have hinv : blInverted i j s := blChg_neg_only i j r s (lt_of_not_ge hpos)
        have h0 := congrArg rR (blInvX_mul k i j s hinv)
        rw [map_mul, map_one, hx] at h0
        have heq := eq_of_mul_eq_one (by rw [mul_comm]; exact h0)
          (by rw [mul_comm]; exact hu s (Or.inl hinv))
        rw [heq]
    rw [hp 0, hp 1]
  have ht1_X : ∀ r : Fin 2,
      t1 (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X r)) =
        intPow (alg (MvPolynomial.X 0)) (u 0) (blChg i l r 0) *
          intPow (alg (MvPolynomial.X 1)) (u 1) (blChg i l r 1) := by
    intro r
    dsimp only [t1]
    simp only [RingHom.comp_apply, IsLocalization.Away.awayToAwayLeft_eq]
    rw [S.tripleTrans_algebraMap j l i (MvPolynomial.X r)]
    change (S.tripleTrans i j l)
      (IsLocalization.Away.awayToAwayRight (S := Localization.Away (blElem k j l))
        (P := Localization.Away (blElem k j l * blElem k j i)) (blElem k j l) (blElem k j i)
        (blPhi k j l (algebraMap _ _ (MvPolynomial.X r)))) = _
    -- rewrite using tripleTrans_comp_left? Here we use awayToAwayRight directly via blPhi_comp_coord_general
    have hcomp : ((S.tripleTrans i j l).comp
        (IsLocalization.Away.awayToAwayRight (S := Localization.Away (blElem k j l))
          (P := Localization.Away (blElem k j l * blElem k j i)) (blElem k j l) (blElem k j i))) =
        t2 := by
      apply IsLocalization.ringHom_ext (M := Submonoid.powers (blElem k j l))
      ext a
      dsimp only [t2]
      simp only [RingHom.comp_apply, IsLocalization.Away.awayToAwayRight_eq,
        IsLocalization.Away.awayToAwayLeft_eq]
    have hstep := RingHom.congr_fun hcomp
      (blPhi k j l (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X r)))
    change ((S.tripleTrans i j l).comp _) _ = t2 (blPhi k j l (algebraMap _ _ (MvPolynomial.X r))) at hstep
    rw [hstep, blPhi_algebraMap_X]
    change t2 (blXPow k j l 0 (blChg j l r 0) * blXPow k j l 1 (blChg j l r 1)) = _
    rw [blPhi_comp_coord_general i j l t2 (fun s => alg (MvPolynomial.X s)) u
      (fun s hs => hu s (hs.elim Or.inl blInverted_trans))
      ht2_X (blChg j l r 0) (blChg j l r 1)
      (fun h => blChg_neg_only j l r 0 h)
      (fun h => blChg_neg_only j l r 1 h)]
    rw [← blChg_comp i j l r 0, ← blChg_comp i j l r 1]
  have hhom :
      ((S.tripleTrans i j l).comp ((S.tripleTrans j l i).comp (S.tripleTrans l i j))).comp alg =
        alg := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply]
      rw [S.tripleTrans_algebraMap l i j (C c), blPhi_algebraMap_C]
      rw [show (IsLocalization.Away.awayToAwayRight (S := Localization.Away (blElem k l i))
          (P := Localization.Away (blElem k l i * blElem k l j)) (blElem k l i) (blElem k l j))
          (algebraMap (MvPolynomial (Fin 2) k) _ (C c)) =
          algebraMap (MvPolynomial (Fin 2) k) _ (C c) from
        IsLocalization.Away.awayToAwayRight_eq _ _ _]
      rw [S.tripleTrans_algebraMap j l i (C c), blPhi_algebraMap_C]
      rw [show (IsLocalization.Away.awayToAwayRight (S := Localization.Away (blElem k j l))
          (P := Localization.Away (blElem k j l * blElem k j i)) (blElem k j l) (blElem k j i))
          (algebraMap (MvPolynomial (Fin 2) k) _ (C c)) =
          algebraMap (MvPolynomial (Fin 2) k) _ (C c) from
        IsLocalization.Away.awayToAwayRight_eq _ _ _]
      rw [S.tripleTrans_algebraMap i j l (C c), blPhi_algebraMap_C]
      exact IsLocalization.Away.awayToAwayRight_eq _ _ _
    · intro r
      simp only [RingHom.comp_apply]
      rw [S.tripleTrans_algebraMap l i j (MvPolynomial.X r)]
      have hcomp1 : ((S.tripleTrans i j l).comp ((S.tripleTrans j l i).comp
          (IsLocalization.Away.awayToAwayRight (S := Localization.Away (blElem k l i))
            (P := Localization.Away (blElem k l i * blElem k l j)) (blElem k l i) (blElem k l j)))) =
          t1 := by
        apply IsLocalization.ringHom_ext (M := Submonoid.powers (blElem k l i))
        ext a
        dsimp only [t1]
        simp only [RingHom.comp_apply, IsLocalization.Away.awayToAwayRight_eq,
          IsLocalization.Away.awayToAwayLeft_eq]
      have hstep := RingHom.congr_fun hcomp1
        (blPhi k l i (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X r)))
      change (S.tripleTrans i j l) ((S.tripleTrans j l i) (_ _)) =
        t1 (blPhi k l i (algebraMap _ _ (MvPolynomial.X r))) at hstep
      rw [hstep, blPhi_algebraMap_X]
      change t1 (blXPow k l i 0 (blChg l i r 0) * blXPow k l i 1 (blChg l i r 1)) = _
      rw [blPhi_comp_coord_general i l i t1 (fun s => alg (MvPolynomial.X s)) u
        (fun s hs => hu s (hs.elim Or.inr (fun h => Or.inr (blInverted_symm h))))
        ht1_X (blChg l i r 0) (blChg l i r 1)
        (fun h => blChg_neg_only l i r 0 h)
        (fun h => blChg_neg_only l i r 1 h)]
      rw [← blChg_comp i l i r 0, ← blChg_comp i l i r 1, blChg_self i r 0, blChg_self i r 1]
      fin_cases r <;> simp
  exact RingHom.congr_fun hhom z

/-- **The glued `Scheme.GlueData` of `Bl_1 ℙ² = 𝔽₁`**. -/
abbrev blGlue (k : Type) [CommRing k] : Scheme.GlueData.{0} :=
  (blGlueSpec k).toGlueData (blGlueSpec_hcocycle k)

/-- **The scheme `Bl_1 ℙ² = 𝔽₁` over `k`**, glued from the four affine charts of `blGlue`. -/
abbrev blBase (k : Type) [CommRing k] : Scheme.{0} := (blGlue k).glued

/-- **Chart membership criterion for `Bl_1 ℙ²`**: a point `y` of chart `q` lies in chart `p` iff
the overlap generator `blElem k q p` does not vanish at `y`. -/
theorem bl_mem_opensRange_ι_iff (k : Type) [CommRing k] (p q : Fin 4)
    (y : PrimeSpectrum (MvPolynomial (Fin 2) k)) :
    (blGlue k).ι q y ∈ ((blGlue k).ι p).opensRange ↔ blElem k q p ∉ y.asIdeal :=
  (blGlueSpec k).mem_opensRange_ι_iff (blGlueSpec_hcocycle k) p q y

/-! ## 3. Blowdown compatibility on overlaps -/

/-- Exponent of `T = x₁/x₀` in the dehomogenizing coordinate `x_{u(i)}` of chart `i`. -/
def blScaleExpT (i : Fin 4) : ℤ :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 0

/-- Exponent of `Z = x₂/x₀` in the dehomogenizing coordinate `x_{u(i)}` of chart `i`. -/
def blScaleExpZ (i : Fin 4) : ℤ :=
  match i with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1

/-- Exponent of chart-`i` coordinate `X s` in the `𝒪(1)` rescaling factor `x_{u(i)} / x_{u(j)}`. -/
def blRescaleChg (i j : Fin 4) (s : Fin 2) : ℤ :=
  blInvMat i 0 s * (blScaleExpT i - blScaleExpT j) +
    blInvMat i 1 s * (blScaleExpZ i - blScaleExpZ j)

theorem blRescaleChg_neg_only (i j : Fin 4) (s : Fin 2) (h : blRescaleChg i j s < 0) :
    blInverted i j s := by
  fin_cases i <;> fin_cases j <;> fin_cases s <;>
    first | decide | exact absurd h (by decide)

/-- The unit `x_{u(i)} / x_{u(j)}` in `Localization.Away (blElem k i j)`. -/
noncomputable def blRescaleUnit (k : Type) [CommRing k] (i j : Fin 4) :
    (Localization.Away (blElem k i j))ˣ :=
  Units.mkOfMulEqOne
    (blXPow k i j 0 (blRescaleChg i j 0) * blXPow k i j 1 (blRescaleChg i j 1))
    (blXPow k i j 0 (-blRescaleChg i j 0) * blXPow k i j 1 (-blRescaleChg i j 1))
    (by
      have hstep : ∀ s : Fin 2,
          blXPow k i j s (blRescaleChg i j s) * blXPow k i j s (-blRescaleChg i j s) = 1 := by
        intro s
        by_cases hsz : blRescaleChg i j s = 0
        · simp [blXPow, hsz]
        · have hinv : blInverted i j s := by
            fin_cases i <;> fin_cases j <;> fin_cases s <;>
              first | decide | exact absurd rfl hsz
          rw [blXPow, ← intPow_add (blInvX_mul k i j s hinv), add_neg_cancel, intPow_zero]
      calc _ = (blXPow k i j 0 (blRescaleChg i j 0) * blXPow k i j 0 (-blRescaleChg i j 0)) *
               (blXPow k i j 1 (blRescaleChg i j 1) * blXPow k i j 1 (-blRescaleChg i j 1)) := by ring
        _ = 1 := by rw [hstep 0, hstep 1, mul_one])

/-- Helper checking `blPhi k i j (blBlowdown k j (X r)) = blRescaleUnit * blBlowdown k i (X r)`. -/
private theorem blBlowdown_coord_compat (k : Type) [CommRing k] (i j : Fin 4) (r : Fin 3) :
    blPhi k i j (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k j i))
      (blBlowdownCoord k j r)) =
      (blRescaleUnit k i j : Localization.Away (blElem k i j)) *
        algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k i j))
          (blBlowdownCoord k i r) := by
  have hcheck : ∀ (a b : Fin 4) (c : Fin 3) (e₀ e₁ f₀ f₁ : ℤ),
      blBlowdownCoord k b c = MvPolynomial.X 0 ^ e₀.toNat * MvPolynomial.X 1 ^ e₁.toNat →
      blBlowdownCoord k a c = MvPolynomial.X 0 ^ f₀.toNat * MvPolynomial.X 1 ^ f₁.toNat →
      0 ≤ e₀ → 0 ≤ e₁ → 0 ≤ f₀ → 0 ≤ f₁ →
      e₀ * blChg a b 0 0 + e₁ * blChg a b 1 0 = blRescaleChg a b 0 + f₀ →
      e₀ * blChg a b 0 1 + e₁ * blChg a b 1 1 = blRescaleChg a b 1 + f₁ →
      blPhi k a b (algebraMap (MvPolynomial (Fin 2) k) _ (blBlowdownCoord k b c)) =
        (blRescaleUnit k a b : Localization.Away (blElem k a b)) *
          algebraMap (MvPolynomial (Fin 2) k) _ (blBlowdownCoord k a c) := by
    intro a b c e₀ e₁ f₀ f₁ hb ha he0 he1 hf0 hf1 h0 h1
    rw [hb, ha, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow]
    have hL : blPhi k a b (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 0) ^ e₀.toNat *
        algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 1) ^ e₁.toNat) =
        blPhi k a b (blXPow k b a 0 e₀ * blXPow k b a 1 e₁) := by
      simp only [blXPow, intPow_of_nonneg _ _ he0, intPow_of_nonneg _ _ he1]
    rw [map_mul, map_pow, map_pow, ← hL]
    -- use blPhi_comp_coord_general directly
    have hstep := blPhi_comp_coord_general a b a (blPhi k a b)
      (fun s => algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X s))
      (fun s => blInvX k a b s)
      (fun s hs => blInvX_mul k a b s (hs.elim id blInverted_symm))
      (fun r' => blPhi_algebraMap_X k a b r')
      e₀ e₁ (fun h => absurd he0 (not_le.mpr h)) (fun h => absurd he1 (not_le.mpr h))
    rw [show blPhi k a b (algebraMap _ _ (MvPolynomial.X 0) ^ e₀.toNat *
        algebraMap _ _ (MvPolynomial.X 1) ^ e₁.toNat) =
        blPhi k a b (blXPow k b a 0 e₀ * blXPow k b a 1 e₁) from by
      simp only [blXPow, intPow_of_nonneg _ _ he0, intPow_of_nonneg _ _ he1]]
    rw [hstep, h0, h1]
    change _ = (blXPow k a b 0 (blRescaleChg a b 0) * blXPow k a b 1 (blRescaleChg a b 1)) * _
    have hs_add : ∀ (s : Fin 2) (f : ℤ), 0 ≤ f →
        intPow (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k a b))
          (MvPolynomial.X s)) (blInvX k a b s) (blRescaleChg a b s + f) =
          blXPow k a b s (blRescaleChg a b s) *
            algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X s) ^ f.toNat := by
      intro s f hf
      by_cases hneg : blRescaleChg a b s < 0
      · rw [blXPow, intPow_add (blInvX_mul k a b s (blRescaleChg_neg_only a b s hneg)),
          intPow_of_nonneg _ _ hf]
      · rw [blXPow, intPow_add_nonneg _ _ (le_of_not_gt hneg) hf, intPow_of_nonneg _ _ hf]
    rw [hs_add 0 f₀ hf0, hs_add 1 f₁ hf1]
    ring
  let bde0 : Fin 4 → Fin 3 → ℤ := fun a c =>
    match a, c with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0
    | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 0
    | 3, 0 => 1 | 3, 1 => 0 | 3, 2 => 0
  let bde1 : Fin 4 → Fin 3 → ℤ := fun a c =>
    match a, c with
    | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 1
    | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1
    | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 0
  have he0_nn : ∀ a c, 0 ≤ bde0 a c := by intro a c; fin_cases a <;> fin_cases c <;> decide
  have he1_nn : ∀ a c, 0 ≤ bde1 a c := by intro a c; fin_cases a <;> fin_cases c <;> decide
  have hform : ∀ a c, blBlowdownCoord k a c =
      MvPolynomial.X 0 ^ (bde0 a c).toNat * MvPolynomial.X 1 ^ (bde1 a c).toNat := by
    intro a c; fin_cases a <;> fin_cases c <;> simp [blBlowdownCoord, bde0, bde1]
  have hrel0 : ∀ a b c,
      bde0 b c * blChg a b 0 0 + bde1 b c * blChg a b 1 0 = blRescaleChg a b 0 + bde0 a c := by
    intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  have hrel1 : ∀ a b c,
      bde0 b c * blChg a b 0 1 + bde1 b c * blChg a b 1 1 = blRescaleChg a b 1 + bde1 a c := by
    intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  exact hcheck i j r (bde0 j r) (bde1 j r) (bde0 i r) (bde1 i r)
    (hform j r) (hform i r) (he0_nn j r) (he1_nn j r) (he0_nn i r) (he1_nn i r)
    (hrel0 i j r) (hrel1 i j r)

/-- **Blowdown compatibility on overlaps**: for every homogeneous polynomial `F` of degree `d`,
the pullback of `blBlowdown k j F` along `blPhi k i j` equals `blRescaleUnit k i j ^ d` times
`blBlowdown k i F`. -/
theorem blBlowdown_comp_blPhi (k : Type) [CommRing k] (i j : Fin 4) {d : ℕ}
    {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous d) :
    blPhi k i j (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k j i))
      (blBlowdown k j F)) =
      (blRescaleUnit k i j : Localization.Away (blElem k i j)) ^ d *
        algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k i j))
          (blBlowdown k i F) := by
  let L := (blPhi k i j).comp
    ((algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k j i))).comp
      (blBlowdown k j))
  let R0 := (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (blElem k i j))).comp
    (blBlowdown k i)
  let u : Localization.Away (blElem k i j) := blRescaleUnit k i j
  rw [show F = ∑ m ∈ F.support, MvPolynomial.monomial m (F.coeff m) from
    (MvPolynomial.support_sum_monomial_coeff F).symm]
  simp only [map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : Finsupp.degree m = d := hF (MvPolynomial.mem_support_iff.mp hm)
  have hmon : ∀ (f : MvPolynomial (Fin 3) k →+* Localization.Away (blElem k i j)),
      f (MvPolynomial.monomial m (F.coeff m)) =
        f (MvPolynomial.C (F.coeff m)) * ∏ r : Fin 3, f (MvPolynomial.X r) ^ m r := by
    intro f
    rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd, Finsupp.prod_fintype _ _ (by simp)]
    simp only [map_pow]
  change L (MvPolynomial.monomial m (F.coeff m)) = u ^ d * R0 (MvPolynomial.monomial m (F.coeff m))
  rw [hmon L, hmon R0]
  have hC : L (MvPolynomial.C (F.coeff m)) = R0 (MvPolynomial.C (F.coeff m)) := by
    simp only [L, R0, RingHom.comp_apply, blBlowdown_C, blPhi_algebraMap_C]
  have hprod : ∏ r : Fin 3, L (MvPolynomial.X r) ^ m r =
      u ^ (∑ r : Fin 3, m r) * ∏ r : Fin 3, R0 (MvPolynomial.X r) ^ m r := by
    calc ∏ r : Fin 3, L (MvPolynomial.X r) ^ m r
        = ∏ r : Fin 3, (u * R0 (MvPolynomial.X r)) ^ m r := by
            refine Finset.prod_congr rfl fun r _ => ?_
            simp only [L, R0, RingHom.comp_apply, blBlowdown_X]
            rw [blBlowdown_coord_compat k i j r]
      _ = ∏ r : Fin 3, (u ^ m r * R0 (MvPolynomial.X r) ^ m r) := by
            refine Finset.prod_congr rfl fun r _ => mul_pow _ _ _
      _ = (∏ r : Fin 3, u ^ m r) * ∏ r : Fin 3, R0 (MvPolynomial.X r) ^ m r :=
            Finset.prod_mul_distrib
      _ = u ^ (∑ r : Fin 3, m r) * ∏ r : Fin 3, R0 (MvPolynomial.X r) ^ m r := by
            rw [Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ r : Fin 3, m r = d := by
    rw [← hdeg, Finsupp.degree, Finsupp.sum_fintype _ _ (by simp)]
  rw [hC, hprod, hsum]
  ring

/-! ## 4. Line-bundle transition units of `L^m = (π^*𝒪(3) - E)^m` on `Bl_1 ℙ²` -/

/-- Exponent of `T = x₁/x₀` in the chart-`i` trivializing generator `s_i` of `L = π^*𝒪(3) - E`.
Explicitly `s_0 = x₀³`, `s_1 = x₀ x₂²`, `s_2 = x₁³`, `s_3 = x₁ x₂²`. -/
def blLExpT (i : Fin 4) : ℤ :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 3
  | 3 => 1

/-- Exponent of `Z = x₂/x₀` in the chart-`i` trivializing generator `s_i` of `L = π^*𝒪(3) - E`. -/
def blLExpZ (i : Fin 4) : ℤ :=
  match i with
  | 0 => 0
  | 1 => 2
  | 2 => 0
  | 3 => 2

/-- Exponent of chart-`i` coordinate `X s` in the transition ratio `s_j / s_i` of `L`. -/
def blLChg (i j : Fin 4) (s : Fin 2) : ℤ :=
  blInvMat i 0 s * (blLExpT j - blLExpT i) + blInvMat i 1 s * (blLExpZ j - blLExpZ i)

theorem blLChg_self (i : Fin 4) (s : Fin 2) : blLChg i i s = 0 := by
  fin_cases i <;> fin_cases s <;> decide

theorem blLChg_cocycle (i j l : Fin 4) (s : Fin 2) :
    blLChg i l s =
      blLChg i j s + (blLChg j l 0 * blChg i j 0 s + blLChg j l 1 * blChg i j 1 s) := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases s <;> decide

theorem blLChg_ne_imp_inverted (i j : Fin 4) (s : Fin 2) (h : blLChg i j s ≠ 0) :
    blInverted i j s := by
  fin_cases i <;> fin_cases j <;> fin_cases s <;>
    first | decide | exact absurd rfl h

/-- **Chart transition unit of `L^m = (π^*𝒪(3) - E)^m`** on `U_i ∩ U_j ⊂ Bl_1 ℙ²`:
`(s_j / s_i)^m ∈ k[U_i ∩ U_j]ˣ`. -/
noncomputable def blLmUnit (k : Type) [CommRing k] (i j : Fin 4) (m : ℤ) :
    (Localization.Away (blElem k i j))ˣ :=
  Units.mkOfMulEqOne
    (blXPow k i j 0 (m * blLChg i j 0) * blXPow k i j 1 (m * blLChg i j 1))
    (blXPow k i j 0 (-(m * blLChg i j 0)) * blXPow k i j 1 (-(m * blLChg i j 1)))
    (by
      have hstep : ∀ s : Fin 2,
          blXPow k i j s (m * blLChg i j s) * blXPow k i j s (-(m * blLChg i j s)) = 1 := by
        intro s
        by_cases hsz : blLChg i j s = 0
        · simp [blXPow, hsz]
        · rw [blXPow, ← intPow_add (blInvX_mul k i j s (blLChg_ne_imp_inverted i j s hsz)),
            add_neg_cancel, intPow_zero]
      calc _ = (blXPow k i j 0 (m * blLChg i j 0) * blXPow k i j 0 (-(m * blLChg i j 0))) *
               (blXPow k i j 1 (m * blLChg i j 1) * blXPow k i j 1 (-(m * blLChg i j 1))) := by ring
        _ = 1 := by rw [hstep 0, hstep 1, mul_one])

theorem blLmUnit_coe (k : Type) [CommRing k] (i j : Fin 4) (m : ℤ) :
    (blLmUnit k i j m : Localization.Away (blElem k i j)) =
      blXPow k i j 0 (m * blLChg i j 0) * blXPow k i j 1 (m * blLChg i j 1) :=
  rfl

theorem blLmUnit_self (k : Type) [CommRing k] (i : Fin 4) (m : ℤ) :
    blLmUnit k i i m = 1 := by
  ext
  simp [blLmUnit_coe, blLChg_self]

/-- **Triple-overlap Čech 1-cocycle law for `L^m`** on `Bl_1 ℙ²`:
`g_{ij} · φ_{ij}(g_{jl}) = g_{il}` in `Localization.Away (blElem k i j * blElem k i l)`. -/
theorem blLmUnit_cocycle (k : Type) [CommRing k] (i j l : Fin 4) (m : ℤ) :
    IsLocalization.Away.awayToAwayRight (S := Localization.Away (blElem k i j))
        (P := Localization.Away (blElem k i j * blElem k i l)) (blElem k i j) (blElem k i l)
        (blLmUnit k i j m : Localization.Away (blElem k i j)) *
      (blGlueSpec k).tripleTrans i j l
        (IsLocalization.Away.awayToAwayLeft (S := Localization.Away (blElem k j l))
          (P := Localization.Away (blElem k j l * blElem k j i)) (blElem k j l) (blElem k j i)
          (blLmUnit k j l m : Localization.Away (blElem k j l))) =
      IsLocalization.Away.awayToAwayLeft (S := Localization.Away (blElem k i l))
        (P := Localization.Away (blElem k i j * blElem k i l)) (blElem k i l) (blElem k i j)
        (blLmUnit k i l m : Localization.Away (blElem k i l)) := by
  let S := blGlueSpec k
  let B := Localization.Away (blElem k i j * blElem k i l)
  let alg : MvPolynomial (Fin 2) k →+* B := algebraMap (MvPolynomial (Fin 2) k) B
  let rR : Localization.Away (blElem k i j) →+* B :=
    IsLocalization.Away.awayToAwayRight (S := Localization.Away (blElem k i j))
      (P := B) (blElem k i j) (blElem k i l)
  let rL : Localization.Away (blElem k i l) →+* B :=
    IsLocalization.Away.awayToAwayLeft (S := Localization.Away (blElem k i l))
      (P := B) (blElem k i l) (blElem k i j)
  let t2 : Localization.Away (blElem k j l) →+* B :=
    (S.tripleTrans i j l).comp
      (IsLocalization.Away.awayToAwayLeft (S := Localization.Away (blElem k j l))
        (P := Localization.Away (blElem k j l * blElem k j i)) (blElem k j l) (blElem k j i))
  let u : Fin 2 → B := fun s =>
    if h : blInverted i j s ∨ blInverted i l s then
      Classical.choose (blTriple_invX_exists k i j l s h)
    else 0
  have hu : ∀ s : Fin 2, blInverted i j s ∨ blInverted i l s → u s * alg (MvPolynomial.X s) = 1 := by
    intro s hs
    simp only [u, dif_pos hs]
    exact Classical.choose_spec (blTriple_invX_exists k i j l s hs)
  have hmapR : ∀ s e, (e ≠ 0 → blInverted i j s) →
      rR (blXPow k i j s e) = intPow (alg (MvPolynomial.X s)) (u s) e := by
    intro s e he
    by_cases hez : e = 0
    · simp [blXPow, hez]
    · unfold blXPow; rw [intPow_map]
      have hx : rR (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X s)) = alg (MvPolynomial.X s) :=
        IsLocalization.Away.awayToAwayRight_eq _ _ _
      rw [hx]
      have h0 := congrArg rR (blInvX_mul k i j s (he hez))
      rw [map_mul, map_one, hx] at h0
      rw [eq_of_mul_eq_one (by rw [mul_comm]; exact h0) (by rw [mul_comm]; exact hu s (Or.inl (he hez)))]
  have hmapL : ∀ s e, (e ≠ 0 → blInverted i l s) →
      rL (blXPow k i l s e) = intPow (alg (MvPolynomial.X s)) (u s) e := by
    intro s e he
    by_cases hez : e = 0
    · simp [blXPow, hez]
    · unfold blXPow; rw [intPow_map]
      have hx : rL (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X s)) = alg (MvPolynomial.X s) :=
        IsLocalization.Away.awayToAwayLeft_eq _ _ _
      rw [hx]
      have h0 := congrArg rL (blInvX_mul k i l s (he hez))
      rw [map_mul, map_one, hx] at h0
      rw [eq_of_mul_eq_one (by rw [mul_comm]; exact h0) (by rw [mul_comm]; exact hu s (Or.inr (he hez)))]
  have ht2_X : ∀ r : Fin 2,
      t2 (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X r)) =
        intPow (alg (MvPolynomial.X 0)) (u 0) (blChg i j r 0) *
          intPow (alg (MvPolynomial.X 1)) (u 1) (blChg i j r 1) := by
    intro r
    dsimp only [t2]
    simp only [RingHom.comp_apply, IsLocalization.Away.awayToAwayLeft_eq]
    rw [S.tripleTrans_algebraMap i j l (MvPolynomial.X r)]
    change rR (blPhi k i j (algebraMap _ _ (MvPolynomial.X r))) = _
    rw [blPhi_algebraMap_X, blCoord, map_mul]
    have hp : ∀ s : Fin 2,
        rR (blXPow k i j s (blChg i j r s)) =
          intPow (alg (MvPolynomial.X s)) (u s) (blChg i j r s) := by
      intro s
      unfold blXPow; rw [intPow_map]
      have hx : rR (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X s)) = alg (MvPolynomial.X s) :=
        IsLocalization.Away.awayToAwayRight_eq _ _ _
      rw [hx]
      by_cases hpos : 0 ≤ blChg i j r s
      · rw [intPow_of_nonneg _ _ hpos, intPow_of_nonneg _ _ hpos]
      · have hinv := blChg_neg_only i j r s (lt_of_not_ge hpos)
        have h0 := congrArg rR (blInvX_mul k i j s hinv)
        rw [map_mul, map_one, hx] at h0
        rw [eq_of_mul_eq_one (by rw [mul_comm]; exact h0) (by rw [mul_comm]; exact hu s (Or.inl hinv))]
    rw [hp 0, hp 1]
  have h1 : rR (blLmUnit k i j m : Localization.Away (blElem k i j)) =
      intPow (alg (MvPolynomial.X 0)) (u 0) (m * blLChg i j 0) *
        intPow (alg (MvPolynomial.X 1)) (u 1) (m * blLChg i j 1) := by
    rw [blLmUnit_coe, map_mul,
      hmapR 0 _ (fun h => blLChg_ne_imp_inverted i j 0 (fun hz => h (by simp [hz]))),
      hmapR 1 _ (fun h => blLChg_ne_imp_inverted i j 1 (fun hz => h (by simp [hz])))]
  have h3 : rL (blLmUnit k i l m : Localization.Away (blElem k i l)) =
      intPow (alg (MvPolynomial.X 0)) (u 0) (m * blLChg i l 0) *
        intPow (alg (MvPolynomial.X 1)) (u 1) (m * blLChg i l 1) := by
    rw [blLmUnit_coe, map_mul,
      hmapL 0 _ (fun h => blLChg_ne_imp_inverted i l 0 (fun hz => h (by simp [hz]))),
      hmapL 1 _ (fun h => blLChg_ne_imp_inverted i l 1 (fun hz => h (by simp [hz])))]
  have h2 : t2 (blLmUnit k j l m : Localization.Away (blElem k j l)) =
      intPow (alg (MvPolynomial.X 0)) (u 0)
        (m * (blLChg j l 0 * blChg i j 0 0 + blLChg j l 1 * blChg i j 1 0)) *
      intPow (alg (MvPolynomial.X 1)) (u 1)
        (m * (blLChg j l 0 * blChg i j 0 1 + blLChg j l 1 * blChg i j 1 1)) := by
    rw [blLmUnit_coe]
    rw [blPhi_comp_coord_general i j l t2 (fun s => alg (MvPolynomial.X s)) u
      (fun s hs => hu s (hs.elim Or.inl blInverted_trans))
      ht2_X (m * blLChg j l 0) (m * blLChg j l 1)
      (fun h => blLChg_ne_imp_inverted j l 0 (fun hz => by simp [hz] at h))
      (fun h => blLChg_ne_imp_inverted j l 1 (fun hz => by simp [hz] at h))]
    congr 2 <;> ring
  change rR _ * t2 _ = rL _
  rw [h1, h2, h3]
  have hmul : ∀ (s : Fin 2) (a b : ℤ),
      (a ≠ 0 ∨ b ≠ 0 → blInverted i j s ∨ blInverted i l s) →
      intPow (alg (MvPolynomial.X s)) (u s) a * intPow (alg (MvPolynomial.X s)) (u s) b =
        intPow (alg (MvPolynomial.X s)) (u s) (a + b) := by
    intro s a b hne
    by_cases h0 : a = 0
    · simp [h0]
    · exact (intPow_add (hu s (hne (Or.inl h0))) a b).symm
  calc (intPow (alg (MvPolynomial.X 0)) (u 0) (m * blLChg i j 0) *
          intPow (alg (MvPolynomial.X 1)) (u 1) (m * blLChg i j 1)) *
        (intPow (alg (MvPolynomial.X 0)) (u 0)
            (m * (blLChg j l 0 * blChg i j 0 0 + blLChg j l 1 * blChg i j 1 0)) *
          intPow (alg (MvPolynomial.X 1)) (u 1)
            (m * (blLChg j l 0 * blChg i j 0 1 + blLChg j l 1 * blChg i j 1 1)))
      = (intPow (alg (MvPolynomial.X 0)) (u 0) (m * blLChg i j 0) *
          intPow (alg (MvPolynomial.X 0)) (u 0)
            (m * (blLChg j l 0 * blChg i j 0 0 + blLChg j l 1 * blChg i j 1 0))) *
        (intPow (alg (MvPolynomial.X 1)) (u 1) (m * blLChg i j 1) *
          intPow (alg (MvPolynomial.X 1)) (u 1)
            (m * (blLChg j l 0 * blChg i j 0 1 + blLChg j l 1 * blChg i j 1 1))) := by ring
    _ = intPow (alg (MvPolynomial.X 0)) (u 0) (m * blLChg i l 0) *
        intPow (alg (MvPolynomial.X 1)) (u 1) (m * blLChg i l 1) := by
          congr 1
          · rw [hmul 0 _ _ (by
              intro hor
              by_cases h0 : blLChg i j 0 = 0
              · by_cases h1 : blLChg i l 0 = 0
                · exfalso
                  have hsum := blLChg_cocycle i j l 0
                  have hzero : blLChg j l 0 * blChg i j 0 0 + blLChg j l 1 * blChg i j 1 0 = 0 := by
                    omega
                  rcases hor with ha | hb
                  · exact ha (by simp [h0])
                  · exact hb (by simp [hzero])
                · exact Or.inr (blLChg_ne_imp_inverted i l 0 h1)
              · exact Or.inl (blLChg_ne_imp_inverted i j 0 h0))]
            congr 1
            rw [blLChg_cocycle i j l 0]; ring
          · rw [hmul 1 _ _ (by
              intro hor
              by_cases h0 : blLChg i j 1 = 0
              · by_cases h1 : blLChg i l 1 = 0
                · exfalso
                  have hsum := blLChg_cocycle i j l 1
                  have hzero : blLChg j l 0 * blChg i j 0 1 + blLChg j l 1 * blChg i j 1 1 = 0 := by
                    omega
                  rcases hor with ha | hb
                  · exact ha (by simp [h0])
                  · exact hb (by simp [hzero])
                · exact Or.inr (blLChg_ne_imp_inverted i l 1 h1)
              · exact Or.inl (blLChg_ne_imp_inverted i j 1 h0))]
            congr 1
            rw [blLChg_cocycle i j l 1]; ring

/-! ## 5. Affine-vs-projective vanishing comparison at `[0:0:1]` -/

/-- Clean forward direction of `mem_blCentre_pow_iff` by induction on `m`. -/
theorem coeff_eq_zero_of_mem_blCentre_pow (k : Type) [CommRing k] :
    ∀ (m : ℕ) {F : MvPolynomial (Fin 3) k}, F ∈ blCentre k ^ m →
      ∀ d : Fin 3 →₀ ℕ, d 0 + d 1 < m → F.coeff d = 0 := by
  intro m
  induction m with
  | zero => intro _ _ _ hd; omega
  | succ n ih =>
    intro F hF
    rw [pow_succ'] at hF
    refine Submodule.mul_induction_on hF ?_ ?_
    · intro a ha b hb d hd
      rw [blCentre] at ha
      refine Submodule.span_induction (p := fun x _ => ∀ d : Fin 3 →₀ ℕ,
          d 0 + d 1 < n + 1 → (x * b).coeff d = 0) ?_ ?_ ?_ ?_ ha d hd
      · intro g hg d' hd'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl
        · rw [MvPolynomial.coeff_X_mul']
          split_ifs with h0
          · refine ih hb (d' - Finsupp.single 0 1) ?_
            have h0pos : 1 ≤ d' 0 := by
              have := h0 (0 : Fin 3); simp at this; omega
            simp only [Finsupp.sub_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0)]
            omega
          · rfl
        · rw [MvPolynomial.coeff_X_mul']
          split_ifs with h1
          · refine ih hb (d' - Finsupp.single 1 1) ?_
            have h1pos : 1 ≤ d' 1 := by
              have := h1 (1 : Fin 3); simp at this; omega
            simp only [Finsupp.sub_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1)]
            omega
          · rfl
      · intro _ _; simp
      · intro x y _ _ hx hy d' hd'; rw [add_mul, map_add]; simp [hx d' hd', hy d' hd']
      · intro r x _ hx d' hd'
        rw [smul_eq_mul, mul_assoc, MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp_eq := Finset.mem_antidiagonal.mp hp
        have hle : p.2 0 + p.2 1 ≤ d' 0 + d' 1 := by
          have h0 : p.1 0 + p.2 0 = d' 0 := congrArg (fun f : Fin 3 →₀ ℕ => f 0) hp_eq
          have h1 : p.1 1 + p.2 1 = d' 1 := congrArg (fun f : Fin 3 →₀ ℕ => f 1) hp_eq
          omega
        rw [hx p.2 (lt_of_le_of_lt hle hd'), mul_zero]
    · intro x y hx hy d hd; rw [map_add]; simp [hx d hd, hy d hd]

/-- Membership in `blCentre k ^ m = (X 0, X 1)^m` is equivalent to vanishing of every monomial
coefficient with `d 0 + d 1 < m`. -/
theorem mem_blCentre_pow_iff (k : Type) [CommRing k] (m : ℕ) (F : MvPolynomial (Fin 3) k) :
    F ∈ blCentre k ^ m ↔ ∀ d : Fin 3 →₀ ℕ, d 0 + d 1 < m → F.coeff d = 0 := by
  constructor
  · exact coeff_eq_zero_of_mem_blCentre_pow k m
  · intro h
    rw [show F = ∑ d ∈ F.support, MvPolynomial.monomial d (F.coeff d) from
      (MvPolynomial.support_sum_monomial_coeff F).symm]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hge : m ≤ d 0 + d 1 := by
      by_contra hlt
      exact (MvPolynomial.mem_support_iff.mp hd) (h d (lt_of_not_ge hlt))
    have hmon_mem : ∀ a b c : ℕ, m ≤ a + b →
        MvPolynomial.X (0 : Fin 3) ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c ∈
          (blCentre k : Ideal (MvPolynomial (Fin 3) k)) ^ m := by
      intro a b c hab
      have h0mem : (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) ∈ blCentre k :=
        Ideal.subset_span (by simp)
      have h1mem : (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) ∈ blCentre k :=
        Ideal.subset_span (by simp)
      have hpow0 : MvPolynomial.X (0 : Fin 3) ^ a ∈ blCentre k ^ a := Ideal.pow_mem_pow h0mem a
      have hpow1 : MvPolynomial.X (1 : Fin 3) ^ b ∈ blCentre k ^ b := Ideal.pow_mem_pow h1mem b
      have hmul : MvPolynomial.X (0 : Fin 3) ^ a * MvPolynomial.X 1 ^ b ∈ blCentre k ^ (a + b) := by
        rw [pow_add]
        exact Ideal.mul_mem_mul hpow0 hpow1
      have hle : blCentre k ^ (a + b) ≤ blCentre k ^ m := Ideal.pow_le_pow_right hab
      exact Ideal.mul_mem_right _ _ (hle hmul)
    rw [MvPolynomial.monomial_eq]
    have hprod : (d.prod fun i e => (MvPolynomial.X i : MvPolynomial (Fin 3) k) ^ e) =
        MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2 := by
      rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
    rw [hprod]
    exact Ideal.mul_mem_left _ _ (hmon_mem (d 0) (d 1) (d 2) hge)

/-- **Affine-vs-projective vanishing comparison at `[0 : 0 : 1]`**:
for every field `k` (arbitrary characteristic), every homogeneous polynomial `F` of degree `D`,
and every `m : ℕ`, `VanishesAtPoint ![0, 0, 1] m F ↔ F ∈ blCentre k ^ m`. -/
theorem vanishesAtPoint_001_iff_mem_blCentre_pow (k : Type) [Field k] {D : ℕ}
    {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous D) (m : ℕ) :
    VanishesAtPoint (![0, 0, 1] : Fin 3 → k) m F ↔ F ∈ blCentre k ^ m := by
  let p0 : Fin 3 → k := ![0, 0, 1]
  have hshift_eval : ∀ (d : Fin 3 →₀ ℕ),
      (shiftAtPoint p0 (MvPolynomial.monomial d (F.coeff d))) =
        MvPolynomial.C (F.coeff d) * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 *
          (MvPolynomial.X 2 + 1) ^ d 2 := by
    intro d
    rw [MvPolynomial.monomial_eq, map_mul, shiftAtPoint_C, map_finsuppProd,
      Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
    simp only [map_pow, shiftAtPoint_X, p0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_zero, add_zero, map_one]
    ring
  have hcoeff_0 : ∀ d : Fin 3 →₀ ℕ, d 2 = 0 →
      (shiftAtPoint p0 F).coeff d = F.coeff (d + Finsupp.single 2 (D - (d 0 + d 1))) := by
    intro d hd2
    have hcoeff_term : ∀ e ∈ F.support,
        (shiftAtPoint p0 (MvPolynomial.monomial e (F.coeff e))).coeff d =
          if e 0 = d 0 ∧ e 1 = d 1 then F.coeff e else 0 := by
      intro e he
      rw [hshift_eval e]
      have hconst : ((MvPolynomial.X 2 + 1 : MvPolynomial (Fin 3) k) ^ e 2) =
          1 + MvPolynomial.X 2 * (∑ j ∈ Finset.range (e 2),
            (MvPolynomial.X 2 + 1 : MvPolynomial (Fin 3) k) ^ j) := by
        induction e 2 with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, ih, Finset.sum_range_succ, pow_succ]
          ring
      have hlin : (MvPolynomial.C (F.coeff e) * MvPolynomial.X 0 ^ e 0 *
            MvPolynomial.X 1 ^ e 1 * (MvPolynomial.X 2 + 1) ^ e 2) =
          MvPolynomial.monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) (F.coeff e) +
            MvPolynomial.X 2 * (MvPolynomial.C (F.coeff e) * MvPolynomial.X 0 ^ e 0 *
              MvPolynomial.X 1 ^ e 1 * (∑ j ∈ Finset.range (e 2),
                (MvPolynomial.X 2 + 1 : MvPolynomial (Fin 3) k) ^ j)) := by
        rw [hconst, MvPolynomial.monomial_eq]
        have hprod : ((Finsupp.single (0 : Fin 3) (e 0) + Finsupp.single 1 (e 1)).prod
            fun i n => (MvPolynomial.X i : MvPolynomial (Fin 3) k) ^ n) =
            MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 := by
          rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
          simp [Finsupp.single_eq_of_ne]
        rw [hprod]
        ring
      rw [hlin, map_add, MvPolynomial.coeff_X_mul']
      have hnot2 : ¬ (∀ i : Fin 3, (Finsupp.single (2 : Fin 3) 1) i ≤ d i) := by
        intro hall
        have := hall 2
        simp [hd2] at this
      rw [if_neg hnot2, add_zero, MvPolynomial.coeff_monomial]
      have heq_iff : (Finsupp.single (0 : Fin 3) (e 0) + Finsupp.single 1 (e 1) = d) ↔
          (e 0 = d 0 ∧ e 1 = d 1) := by
        constructor
        · intro heq
          exact ⟨by simpa [Finsupp.single_eq_of_ne] using congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq,
            by simpa [Finsupp.single_eq_of_ne] using congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq⟩
        · rintro ⟨h0, h1⟩
          ext i
          fin_cases i <;> simp [Finsupp.single_eq_of_ne, h0, h1, hd2]
      by_cases hc : e 0 = d 0 ∧ e 1 = d 1
      · rw [if_pos (heq_iff.mpr hc), if_pos hc]
      · rw [if_neg (fun heq => hc (heq_iff.mp heq)), if_neg hc]
    rw [show F = ∑ e ∈ F.support, MvPolynomial.monomial e (F.coeff e) from
      (MvPolynomial.support_sum_monomial_coeff F).symm, map_sum, map_sum]
    have hsum : ∑ e ∈ F.support, (shiftAtPoint p0 (MvPolynomial.monomial e (F.coeff e))).coeff d =
        ∑ e ∈ F.support, if e 0 = d 0 ∧ e 1 = d 1 then F.coeff e else 0 :=
      Finset.sum_congr rfl hcoeff_term
    rw [hsum]
    let target := d + Finsupp.single 2 (D - (d 0 + d 1))
    by_cases hle : d 0 + d 1 ≤ D
    · have huniq : ∀ e ∈ F.support, (e 0 = d 0 ∧ e 1 = d 1) → e = target := by
        intro e he ⟨h0, h1⟩
        have hdeg : e 0 + e 1 + e 2 = D := by
          have := hF (MvPolynomial.mem_support_iff.mp he)
          rw [Finsupp.degree, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
          exact this
        ext i
        fin_cases i
        · simp [target, Finsupp.single_eq_of_ne, h0]
        · simp [target, Finsupp.single_eq_of_ne, h1]
        · simp [target, hd2]; omega
      by_cases ht : target ∈ F.support
      · rw [Finset.sum_eq_single target]
        · have ht0 : target 0 = d 0 ∧ target 1 = d 1 := by
            simp [target, Finsupp.single_eq_of_ne]
          exact if_pos ht0
        · intro e he hne
          exact if_neg fun hc => hne (huniq e he hc)
        · intro hnot; exact absurd ht hnot
      · have hz : F.coeff target = 0 := MvPolynomial.notMem_support_iff.mp ht
        rw [hz]
        refine Finset.sum_eq_zero fun e he => ?_
        exact if_neg fun hc => ht (by rwa [← huniq e he hc])
    · have hz : F.coeff target = 0 := by
        by_contra hne
        have hdeg := hF hne
        rw [Finsupp.degree, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at hdeg
        simp [target, Finsupp.single_eq_of_ne, hd2] at hdeg
        omega
      rw [hz]
      refine Finset.sum_eq_zero fun e he => ?_
      refine if_neg fun ⟨h0, h1⟩ => hle ?_
      have hdeg := hF (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.degree, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at hdeg
      omega
  constructor
  · intro hvan
    rw [show F = ∑ d ∈ F.support, MvPolynomial.monomial d (F.coeff d) from
      (MvPolynomial.support_sum_monomial_coeff F).symm]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hdeg : d 0 + d 1 + d 2 = D := by
      have := hF (MvPolynomial.mem_support_iff.mp hd)
      rw [Finsupp.degree, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
      exact this
    have hge : m ≤ d 0 + d 1 := by
      by_contra hlt
      let d' : Fin 3 →₀ ℕ := Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1)
      have hd'_deg : Finsupp.degree d' < m := by
        rw [Finsupp.degree, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
        simp [d', Finsupp.single_eq_of_ne]
        omega
      have h0 : (shiftAtPoint p0 F).coeff d' = 0 := hvan d' hd'_deg
      have hce := hcoeff_0 d' (by simp [d', Finsupp.single_eq_of_ne])
      have hteq : d' + Finsupp.single 2 (D - (d' 0 + d' 1)) = d := by
        ext i
        fin_cases i <;> simp [d', Finsupp.single_eq_of_ne] <;> omega
      rw [hteq, h0] at hce
      exact (MvPolynomial.mem_support_iff.mp hd) hce.symm
    have h0mem : (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) ∈ blCentre k :=
      Ideal.subset_span (by simp)
    have h1mem : (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) ∈ blCentre k :=
      Ideal.subset_span (by simp)
    have hmul : MvPolynomial.X (0 : Fin 3) ^ d 0 * MvPolynomial.X 1 ^ d 1 ∈
        blCentre k ^ (d 0 + d 1) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h0mem (d 0)) (Ideal.pow_mem_pow h1mem (d 1))
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hge hmul))
  · intro hmem d hd
    rw [show F = ∑ e ∈ F.support, MvPolynomial.monomial e (F.coeff e) from
      (MvPolynomial.support_sum_monomial_coeff F).symm, map_sum, map_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    have he_ge : m ≤ e 0 + e 1 := by
      by_contra hlt
      exact (MvPolynomial.mem_support_iff.mp he)
        (coeff_eq_zero_of_mem_blCentre_pow k m hmem e (lt_of_not_ge hlt))
    rw [hshift_eval e]
    have hfac : (MvPolynomial.C (F.coeff e) * MvPolynomial.X 0 ^ e 0 *
          MvPolynomial.X 1 ^ e 1 * (MvPolynomial.X 2 + 1) ^ e 2) =
        MvPolynomial.monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) (F.coeff e) *
          (MvPolynomial.X 2 + 1) ^ e 2 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
      simp [Finsupp.single_eq_of_ne]
    rw [hfac, MvPolynomial.coeff_monomial_mul']
    split_ifs with hle
    · exfalso
      have h0 : e 0 ≤ d 0 := by simpa [Finsupp.single_eq_of_ne] using hle 0
      have h1 : e 1 ≤ d 1 := by simpa [Finsupp.single_eq_of_ne] using hle 1
      have hdeg : Finsupp.degree d = d 0 + d 1 + d 2 := by
        rw [Finsupp.degree, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
      omega
    · rfl

/-- **Upgraded exceptional-divisor bridge for `BlSection`**: every section of
`blSectionSubmodule ![ ![0, 0, 1] ] m` pulls back on the blowup charts `1` and `3` to a polynomial
divisible by `(X 1)^m`. -/
theorem blBlowdown_dvd_exceptional_of_blSection (k : Type) [Field k] (i : Fin 4)
    (hi : i = 1 ∨ i = 3) (m : ℕ)
    (F : blSectionSubmodule (k := k) (pts := ![ ![0, 0, 1] ]) m) :
    (MvPolynomial.X 1) ^ m ∣ blBlowdown k i F.val := by
  have hmem := (mem_blSectionSubmodule (k := k) (pts := ![ ![0, 0, 1] ]) m F.val).mp F.property
  have hcentre : F.val ∈ blCentre k ^ m :=
    (vanishesAtPoint_001_iff_mem_blCentre_pow k hmem.1 m).mp (by
      simpa using hmem.2 0)
  exact blBlowdown_dvd_exceptional k i hi m hcentre

/-! ## 6. Exact classical count `h⁰(Bl_1 ℙ², L) = 9` -/

/-- Evaluation of a polynomial at `p` equals the constant term of `shiftAtPoint p F`. -/
theorem shiftAtPoint_coeff_zero (k : Type) [Field k] (p : Fin 3 → k)
    (F : MvPolynomial (Fin 3) k) :
    (shiftAtPoint p F).coeff 0 = MvPolynomial.eval p F := by
  have heq : (MvPolynomial.eval (0 : Fin 3 → k)).comp (shiftAtPoint p).toRingHom =
      MvPolynomial.eval p := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp
  have h0 : (shiftAtPoint p F).coeff 0 = MvPolynomial.eval (0 : Fin 3 → k) (shiftAtPoint p F) :=
    (MvPolynomial.coeff_zero_eq_eval_zero _).symm
  rw [h0]
  exact RingHom.congr_fun heq F

/-- `VanishesAtPoint p 1 F ↔ MvPolynomial.eval p F = 0`. -/
theorem vanishesAtPoint_one_iff_eval_eq_zero (k : Type) [Field k] (p : Fin 3 → k)
    (F : MvPolynomial (Fin 3) k) :
    VanishesAtPoint p 1 F ↔ MvPolynomial.eval p F = 0 := by
  constructor
  · intro h
    rw [← shiftAtPoint_coeff_zero]
    exact h 0 (by simp)
  · intro h d hd
    have hd0 : d = 0 := by
      have hdeg : Finsupp.degree d = 0 := Nat.lt_one_iff.mp hd
      ext i
      have hle : d i ≤ Finsupp.degree d := by
        rw [Finsupp.degree]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp)
      omega
    rw [hd0, shiftAtPoint_coeff_zero]
    exact h

/-- The evaluation `k`-linear functional on degree-`3` homogeneous polynomials in 3 variables. -/
noncomputable def blCubicEval (k : Type) [Field k] (p : Fin 3 → k) :
    MvPolynomial.homogeneousSubmodule (Fin 3) k 3 →ₗ[k] k where
  toFun F := MvPolynomial.eval p F.val
  map_add' F G := by simp
  map_smul' c F := by simp [smul_eq_mul]

/-- The image of `blSectionSubmodule ![p] 1` inside `homogeneousSubmodule (Fin 3) k 3` is
exactly `LinearMap.ker (blCubicEval k p)`. -/
theorem blSectionSubmodule_one_one_equiv_ker (k : Type) [Field k] (p : Fin 3 → k) :
    Nonempty (blSectionSubmodule (k := k) (pts := ![p]) 1 ≃ₗ[k] LinearMap.ker (blCubicEval k p)) := by
  refine ⟨{
    toFun := fun F =>
      ⟨⟨F.val, ((mem_blSectionSubmodule _ 1 F.val).mp F.property).1⟩, by
        rw [LinearMap.mem_ker]
        exact (vanishesAtPoint_one_iff_eval_eq_zero k p F.val).mp
          (((mem_blSectionSubmodule _ 1 F.val).mp F.property).2 0)⟩
    invFun := fun G =>
      ⟨G.val.val, (mem_blSectionSubmodule _ 1 G.val.val).mpr
        ⟨G.val.property, fun i => by
          fin_cases i
          exact (vanishesAtPoint_one_iff_eval_eq_zero k p G.val.val).mpr
            (LinearMap.mem_ker.mp G.property)⟩⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }⟩

/-- **`h⁰(Bl_1 ℙ², L) = 9`**: for every field `k` and every nonzero centre `p : Fin 3 → k`,
the linear system of plane cubics vanishing at `p` has dimension `9` (and equals
`blTwistH0 k 1 - 1`). -/
theorem blSectionSubmodule_one_one_finrank (k : Type) [Field k] {p : Fin 3 → k} (hp : p ≠ 0) :
    Module.finrank k (blSectionSubmodule (k := k) (pts := ![p]) 1) = 9 := by
  obtain ⟨e⟩ := blSectionSubmodule_one_one_equiv_ker k p
  rw [e.finrank_eq]
  have hsurj : Function.Surjective (blCubicEval k p) := by
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, p i ≠ 0 := by
      by_contra h
      push Not at h
      exact hp (funext h)
    intro c
    have hmem : MvPolynomial.C (c * (p i ^ 3)⁻¹) * MvPolynomial.X i ^ 3 ∈
        MvPolynomial.homogeneousSubmodule (Fin 3) k 3 := by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      have hX : (MvPolynomial.X i : MvPolynomial (Fin 3) k).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X k i
      have hXp : ((MvPolynomial.X i : MvPolynomial (Fin 3) k) ^ 3).IsHomogeneous 3 := by
        simpa using hX.pow 3
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (c * (p i ^ 3)⁻¹)).mul hXp
    refine ⟨⟨_, hmem⟩, ?_⟩
    simp only [blCubicEval, LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_pow,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    field_simp [pow_ne_zero 3 hi]
  have hrn := LinearMap.finrank_range_add_finrank_ker (blCubicEval k p)
  have hrange : Module.finrank k (LinearMap.range (blCubicEval k p)) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hdom : Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 3) k 3) = 10 := by
    rw [MvPolynomial.finrank_homogeneousSubmodule_eq]
    simp only [Fintype.card_fin]
    decide
  omega

/-- **Exact dock of `h⁰(Bl_1 ℙ², L) = 9` to `Sheaf.H`**:
`h⁰(Bl_1 ℙ², L) = h⁰(ℙ²_k, 𝒪(3)) - 1 = blTwistH0 k 1 - 1`. -/
theorem blSection_finrank_one_one_eq_blTwistH0_sub_one (k : Type) [Field k]
    {p : Fin 3 → k} (hp : p ≠ 0) :
    Module.finrank k (blSectionSubmodule (k := k) (pts := ![p]) 1) = blTwistH0 k 1 - 1 := by
  rw [blSectionSubmodule_one_one_finrank k hp, blTwistH0_eq]
  decide

end BirkarProblem6.StringTheory.BlrScheme

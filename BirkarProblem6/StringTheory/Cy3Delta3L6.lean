import Mathlib
import BirkarProblem6.StringTheory.Cy3Delta3Value

/-!
# L6: Unconditional `δ₃(ℙ²) > 1/60` on the Entire Bounded `(4, 6)`-Minimal Class (Including Cancellation)

`StringTheory/Cy3Delta3Value.lean` proved L1–L5: on the `(4, 6)`-minimal bounded class
`deg f ≤ 12`, `deg g ≤ 18`, `Δ = 4 f³ + 27 g² ≠ 0`, `¬(ord₀ f ≥ 4 ∧ ord₀ g ≥ 6)`, every positive
weight `(a, b, c, d)` on the **non-cancelling** branch (`ν ≤ 2n` or `ν ≤ 3x`) satisfies
`A / ν > 1/60`, and the local family `(0, t⁵)` has `A / ν = (j + 1) / (60 j) ↓ 1/60`.

Its honest-scope section identified the single remaining local item **L6**: removing the
non-cancellation hypothesis `ν ≤ min (3x) (2n)` inside the bounded class `deg f ≤ 12`,
`deg g ≤ 18`. This module proves **L6 unconditionally** (in fact with the strict bound
`1/60 < A / ν` for every weight `(a, b, c, d)` with `1 ≤ c`, `1 ≤ d`, `1 ≤ A`, `0 < ν`,
including all cancelling pairs `3x = 2n < ν`), via three self-contained ingredients:

1. **Univariate Mason–Stothers (`mason_stothers`)** over any `[Field K] [CharZero K]`:
   proved directly from the Wronskian `a * b' - a' * b` and `polyRad p := ∏ q ∈ normalizedFactors p, q`,
   yielding `max (deg a) (max (deg b) (deg c)) < deg (polyRad a) + deg (polyRad b) + deg (polyRad c)`
   for pairwise coprime nonzero `a, b, c` with `a + b + c = 0` not all constant.
2. **Sharp `t`-order discriminant bound (`disc_not_X_pow_31_dvd`)**:
   over any `[Field K] [CharZero K]` (in particular `K = ℚ(s)`), any `f, g ∈ K[t]` with
   `deg f ≤ 12`, `deg g ≤ 18`, `Δ = 4 f³ + 27 g² ≠ 0`, and `¬(t⁴ ∣ f ∧ t⁶ ∣ g)` satisfy
   `¬(t³¹ ∣ Δ)` — proved via Mason–Stothers plus polynomial reversal `revM` for the sharp
   `(u, v) = (2, 3), (deg f₀, deg g₀) = (10, 15)` case (`ord_t Δ ≤ 6 + 24 = 30`).
3. **Unconditional `L6` (`delta3_L6_unconditional`)**:
   for any `f, g ∈ ℚ[s, t]` with `f.totalDegree ≤ 12`, `g.totalDegree ≤ 18`, `Δ ≠ 0`,
   `(4, 6)`-minimal at `(0, 0)` (`ord₀ f ≤ 3 ∨ ord₀ g ≤ 5`), and any weight `(a, b, c, d)` with
   `1 ≤ c`, `1 ≤ d`, `1 ≤ A := wLogDisc a b c d M`, `0 < ν := (ord_w Δ).toNat` (where
   `M = min (min (2b) (3a)) (min (x + a) n)`), we have **`(1 / 60 : ℚ) < A / ν`** with
   **no non-cancellation hypothesis**.

Combining `delta3_L6_unconditional` with `Cy3Delta3Value.delta3_witness_limit` yields
`delta3_exact_infimum`: `1/60` is the exact strict infimum of `A / ν` over the entire bounded
`(4, 6)`-minimal class (including all cancelling pairs).

## Honest scope

Like `Cy3Delta3Value.lean`, this is at the **weighted-blow-up level** at the origin of `𝔸²`
(`ℚ[s, t] ⊂ ℚ[x, y, s, t]` with positive integral weights `(a, b, c, d)`): exact statements about
`weightedOrd`, `wLogDisc`, and their `ℚ`-ratios. It does not formalize scheme-level `IsKlt`/`IsLc`
or general (non-monomial) divisorial valuations.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.StringTheory.Cy3Delta3L6

open MvPolynomial Polynomial
open BirkarProblem6.StringTheory

/-! ## 1. Univariate Mason–Stothers over characteristic-zero fields -/

section MasonStothers

open scoped Classical

/-- The squarefree radical of a polynomial: product of its distinct normalized irreducible
factors. -/
def polyRad {K : Type*} [Field K] (p : Polynomial K) : Polynomial K :=
  ∏ q ∈ (UniqueFactorizationMonoid.normalizedFactors p).toFinset, q

theorem polyRad_ne_zero {K : Type*} [Field K] (p : Polynomial K) : polyRad p ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun q hq => ?_
  have hmem := Multiset.mem_toFinset.mp hq
  exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hmem).ne_zero

theorem polyRad_dvd_self {K : Type*} [Field K] {p : Polynomial K} (hp : p ≠ 0) :
    polyRad p ∣ p := by
  have hle : (UniqueFactorizationMonoid.normalizedFactors p).toFinset.val ≤
      UniqueFactorizationMonoid.normalizedFactors p :=
    Multiset.dedup_le _
  have hdvd : ((UniqueFactorizationMonoid.normalizedFactors p).toFinset.val).prod ∣
      (UniqueFactorizationMonoid.normalizedFactors p).prod :=
    Multiset.prod_dvd_prod_of_le hle
  rw [polyRad, Finset.prod_eq_multiset_prod]
  simpa only [Multiset.map_id'] using hdvd.trans (UniqueFactorizationMonoid.prod_normalizedFactors hp).dvd

theorem polyRad_natDegree_le {K : Type*} [Field K] {p : Polynomial K} (hp : p ≠ 0) :
    (polyRad p).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_le_of_dvd (polyRad_dvd_self hp) hp

private theorem normalizedFactors_toFinset_subset_of_dvd {K : Type*} [Field K]
    {a b : Polynomial K} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ∣ b) :
    (UniqueFactorizationMonoid.normalizedFactors a).toFinset ⊆
      (UniqueFactorizationMonoid.normalizedFactors b).toFinset := by
  have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors ha hb).mp h
  intro q hq
  exact Multiset.mem_toFinset.mpr (Multiset.subset_of_le hle (Multiset.mem_toFinset.mp hq))

theorem polyRad_dvd_of_dvd {K : Type*} [Field K]
    {a b : Polynomial K} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ∣ b) :
    polyRad a ∣ polyRad b :=
  Finset.prod_dvd_prod_of_subset _ _ id (normalizedFactors_toFinset_subset_of_dvd ha hb h)

theorem polyRad_dvd_of_dvd_pow {K : Type*} [Field K]
    {a b : Polynomial K} {n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ∣ b ^ n) :
    polyRad a ∣ polyRad b := by
  have hsub : (UniqueFactorizationMonoid.normalizedFactors a).toFinset ⊆
      (UniqueFactorizationMonoid.normalizedFactors b).toFinset := by
    have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      ha (pow_ne_zero n hb)).mp h
    rw [UniqueFactorizationMonoid.normalizedFactors_pow] at hle
    intro q hq
    have hm := Multiset.subset_of_le hle (Multiset.mem_toFinset.mp hq)
    exact Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_nsmul hm)
  exact Finset.prod_dvd_prod_of_subset _ _ id hsub

theorem polyRad_mul_dvd {K : Type*} [Field K]
    {a b : Polynomial K} (ha : a ≠ 0) (hb : b ≠ 0) :
    polyRad (a * b) ∣ polyRad a * polyRad b := by
  have hsub : (UniqueFactorizationMonoid.normalizedFactors (a * b)).toFinset ⊆
      (UniqueFactorizationMonoid.normalizedFactors a).toFinset ∪
        (UniqueFactorizationMonoid.normalizedFactors b).toFinset := by
    rw [UniqueFactorizationMonoid.normalizedFactors_mul ha hb]
    intro q hq
    simp only [Multiset.mem_toFinset, Multiset.mem_add, Finset.mem_union] at hq ⊢
    exact hq
  calc polyRad (a * b)
      ∣ ∏ q ∈ (UniqueFactorizationMonoid.normalizedFactors a).toFinset ∪
          (UniqueFactorizationMonoid.normalizedFactors b).toFinset, q :=
        Finset.prod_dvd_prod_of_subset _ _ id hsub
    _ ∣ (∏ q ∈ (UniqueFactorizationMonoid.normalizedFactors a).toFinset, q) *
          (∏ q ∈ (UniqueFactorizationMonoid.normalizedFactors b).toFinset, q) := by
        rw [← Finset.prod_union_inter]
        exact dvd_mul_right _ _
    _ = polyRad a * polyRad b := rfl

theorem polyRad_X_pow_natDegree_le {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    (polyRad (Polynomial.X ^ n : Polynomial K)).natDegree ≤ 1 := by
  have hne : (Polynomial.X ^ n : Polynomial K) ≠ 0 := pow_ne_zero n Polynomial.X_ne_zero
  have hdvd : polyRad (Polynomial.X ^ n : Polynomial K) ∣ polyRad (Polynomial.X : Polynomial K) :=
    polyRad_dvd_of_dvd_pow hne Polynomial.X_ne_zero dvd_rfl
  exact (Polynomial.natDegree_le_of_dvd hdvd (polyRad_ne_zero _)).trans
    ((polyRad_natDegree_le Polynomial.X_ne_zero).trans (by simp))

private theorem pow_pred_dvd_derivative {K : Type*} [Field K] (q r : Polynomial K) (k : ℕ) :
    q ^ (k - 1) ∣ Polynomial.derivative (q ^ k * r) := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Nat.add_sub_cancel]
    refine dvd_add ?_ ?_
    · refine dvd_mul_of_dvd_left ?_ _
      refine dvd_mul_of_dvd_left ?_ _
      exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (pow_dvd_pow q (Nat.le_succ k)) _

/-- Key divisibility for Mason–Stothers: `p ∣ polyRad p * gcd p p'`. -/
theorem self_dvd_polyRad_mul_gcd_derivative {K : Type*} [Field K] {p : Polynomial K} (hp : p ≠ 0) :
    p ∣ polyRad p * EuclideanDomain.gcd p (Polynomial.derivative p) := by
  by_cases hd0 : Polynomial.derivative p = 0
  · rw [hd0, EuclideanDomain.gcd_zero_right]
    exact dvd_mul_left p (polyRad p)
  set g := EuclideanDomain.gcd p (Polynomial.derivative p)
  have hg_ne : g ≠ 0 := fun hz => hp (EuclideanDomain.gcd_eq_zero_iff.mp hz).1
  have hr_ne : polyRad p ≠ 0 := polyRad_ne_zero p
  refine (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
    hp (mul_ne_zero hr_ne hg_ne)).mpr ?_
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hr_ne hg_ne, Multiset.le_iff_count]
  intro q
  by_cases hq : q ∈ UniqueFactorizationMonoid.normalizedFactors p
  · set k := (UniqueFactorizationMonoid.normalizedFactors p).count q
    have hk_pos : 1 ≤ k := Multiset.count_pos.mpr hq
    have hq_norm : normalize q = q := UniqueFactorizationMonoid.normalize_normalized_factor q hq
    have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
    have hrep : Multiset.replicate k q ≤ UniqueFactorizationMonoid.normalizedFactors p :=
      Multiset.le_count_iff_replicate_le.mp le_rfl
    have hqk_dvd : q ^ k ∣ p := by
      have := Multiset.prod_dvd_prod_of_le hrep
      rw [Multiset.prod_replicate] at this
      exact this.trans (UniqueFactorizationMonoid.prod_normalizedFactors hp).dvd
    obtain ⟨r, hr⟩ := hqk_dvd
    have hqk1_der : q ^ (k - 1) ∣ Polynomial.derivative p := by
      rw [hr]; exact pow_pred_dvd_derivative q r k
    have hqk1_g : q ^ (k - 1) ∣ g :=
      EuclideanDomain.dvd_gcd ((pow_dvd_pow q (Nat.sub_le k 1)).trans ⟨r, hr⟩) hqk1_der
    have hq_rad : q ∣ polyRad p :=
      Finset.dvd_prod_of_mem id (Multiset.mem_toFinset.mpr hq)
    have hnf_q : UniqueFactorizationMonoid.normalizedFactors q = {q} := by
      rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hq_irr, hq_norm]
    have hcount_rad : 1 ≤ (UniqueFactorizationMonoid.normalizedFactors (polyRad p)).count q := by
      have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        hq_irr.ne_zero hr_ne).mp hq_rad
      have hc := Multiset.le_iff_count.mp hle q
      rwa [hnf_q, Multiset.count_singleton_self] at hc
    have hcount_g : k - 1 ≤ (UniqueFactorizationMonoid.normalizedFactors g).count q := by
      have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero (k - 1) hq_irr.ne_zero) hg_ne).mp hqk1_g
      rw [UniqueFactorizationMonoid.normalizedFactors_pow, hnf_q] at hle
      have hc := Multiset.le_iff_count.mp hle q
      simpa using hc
    rw [Multiset.count_add]
    omega
  · rw [Multiset.count_eq_zero.mpr hq]
    exact Nat.zero_le _

private theorem isCoprime_of_add_eq_zero {K : Type*} [Field K] {a b c : Polynomial K}
    (hsum : a + b + c = 0) (hab : IsCoprime a b) : IsCoprime a c := by
  obtain ⟨u, v, huv⟩ := hab
  refine ⟨u - v, -v, ?_⟩
  have hc : c = -(a + b) := by linear_combination hsum
  rw [hc]
  linear_combination huv

private theorem mason_stothers_one {K : Type*} [Field K] [CharZero K]
    {a b c : Polynomial K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hsum : a + b + c = 0)
    (hab : IsCoprime a b)
    (hnonconst : 0 < a.natDegree ∨ 0 < b.natDegree ∨ 0 < c.natDegree) :
    c.natDegree < (polyRad a).natDegree + (polyRad b).natDegree + (polyRad c).natDegree := by
  have hac : IsCoprime a c := isCoprime_of_add_eq_zero hsum hab
  have hbc : IsCoprime b c := isCoprime_of_add_eq_zero (by linear_combination hsum) hab.symm
  let W : Polynomial K := a * Polynomial.derivative b - Polynomial.derivative a * b
  have hW_ne : W ≠ 0 := by
    intro hW0
    have heq : a * Polynomial.derivative b = Polynomial.derivative a * b := sub_eq_zero.mp hW0
    have ha_dvd : a ∣ Polynomial.derivative a :=
      hab.dvd_of_dvd_mul_right ⟨Polynomial.derivative b, heq.symm⟩
    have hdeg0 : ∀ p : Polynomial K, Polynomial.derivative p = 0 → p.natDegree = 0 := by
      intro p hp
      by_contra hn
      have hp0 : p ≠ 0 := fun hz => hn (by simp [hz])
      have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
      have hc := congrArg (fun q : Polynomial K => q.coeff (p.natDegree - 1)) hp
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn),
        Polynomial.coeff_zero, ← Polynomial.leadingCoeff] at hc
      have hcast : ((p.natDegree - 1 : ℕ) : K) + 1 = (p.natDegree : K) := by
        exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)
      rw [hcast] at hc
      exact mul_ne_zero hlc (Nat.cast_ne_zero.mpr hn) hc
    have hda : Polynomial.derivative a = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd ha_dvd hne
      have hlt := Polynomial.natDegree_derivative_lt (p := a) (by
        intro h0; exact hne (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0]; simp))
      omega
    have hdb : Polynomial.derivative b = 0 := by
      rw [hda, zero_mul] at heq
      exact (mul_eq_zero.mp heq).resolve_left ha
    have hdc : Polynomial.derivative c = 0 := by
      have hc_eq : c = -(a + b) := by linear_combination hsum
      rw [hc_eq, Polynomial.derivative_neg, Polynomial.derivative_add, hda, hdb, add_zero, neg_zero]
    have hna : a.natDegree = 0 := hdeg0 a hda
    have hnb : b.natDegree = 0 := hdeg0 b hdb
    have hnc : c.natDegree = 0 := hdeg0 c hdc
    rcases hnonconst with h | h | h <;> omega
  let ga := EuclideanDomain.gcd a (Polynomial.derivative a)
  let gb := EuclideanDomain.gcd b (Polynomial.derivative b)
  let gc := EuclideanDomain.gcd c (Polynomial.derivative c)
  have hga_ne : ga ≠ 0 := fun hz => ha (EuclideanDomain.gcd_eq_zero_iff.mp hz).1
  have hgb_ne : gb ≠ 0 := fun hz => hb (EuclideanDomain.gcd_eq_zero_iff.mp hz).1
  have hgc_ne : gc ≠ 0 := fun hz => hc (EuclideanDomain.gcd_eq_zero_iff.mp hz).1
  have hga_W : ga ∣ W :=
    dvd_sub (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _) _)
  have hgb_W : gb ∣ W :=
    dvd_sub (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
  have hW_c : W = -(a * Polynomial.derivative c - Polynomial.derivative a * c) := by
    have hc_eq : c = -(a + b) := by linear_combination hsum
    rw [hc_eq, Polynomial.derivative_neg, Polynomial.derivative_add]
    dsimp [W]; ring
  have hgc_W : gc ∣ W := by
    rw [hW_c]
    exact dvd_neg.mpr (dvd_sub
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _))
  have hcop_dvd : ∀ {x y x' y' : Polynomial K}, IsCoprime x y → x' ∣ x → y' ∣ y →
      IsCoprime x' y' := fun ⟨u, v, huv⟩ ⟨a1, ha1⟩ ⟨b1, hb1⟩ =>
    ⟨u * a1, v * b1, by rw [ha1, hb1] at huv; linear_combination huv⟩
  have hcop_ab : IsCoprime ga gb :=
    hcop_dvd hab (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)
  have hcop_abc : IsCoprime (ga * gb) gc :=
    (hcop_dvd hac (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)).mul_left
      (hcop_dvd hbc (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _))
  have hg_dvd_W : ga * gb * gc ∣ W :=
    hcop_abc.mul_dvd (hcop_ab.mul_dvd hga_W hgb_W) hgc_W
  have hdeg_g_le_W : ga.natDegree + gb.natDegree + gc.natDegree ≤ W.natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd hg_dvd_W hW_ne
    rwa [Polynomial.natDegree_mul (mul_ne_zero hga_ne hgb_ne) hgc_ne,
      Polynomial.natDegree_mul hga_ne hgb_ne] at hle
  have hW_deg : W.natDegree + 1 ≤ a.natDegree + b.natDegree := by
    have hle1 : (a * Polynomial.derivative b).natDegree + 1 ≤ a.natDegree + b.natDegree := by
      by_cases hdb : Polynomial.derivative b = 0
      · rw [hdb, mul_zero, Polynomial.natDegree_zero]
        have hda : Polynomial.derivative a ≠ 0 := fun h0 =>
          hW_ne (by dsimp [W]; rw [hdb, h0]; ring)
        have ha1 : 0 < a.natDegree := by
          by_contra h0; push Not at h0
          exact hda (by rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)]; simp)
        omega
      · rw [Polynomial.natDegree_mul ha hdb]
        have hlt := Polynomial.natDegree_derivative_lt (p := b) (by
          intro h0; exact hdb (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0]; simp))
        omega
    have hle2 : (Polynomial.derivative a * b).natDegree + 1 ≤ a.natDegree + b.natDegree := by
      by_cases hda : Polynomial.derivative a = 0
      · rw [hda, zero_mul, Polynomial.natDegree_zero]
        have hdb : Polynomial.derivative b ≠ 0 := fun h0 =>
          hW_ne (by dsimp [W]; rw [hda, h0]; ring)
        have hb1 : 0 < b.natDegree := by
          by_contra h0; push Not at h0
          exact hdb (by rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)]; simp)
        omega
      · rw [Polynomial.natDegree_mul hda hb]
        have hlt := Polynomial.natDegree_derivative_lt (p := a) (by
          intro h0; exact hda (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0]; simp))
        omega
    have hab_pos : 1 ≤ a.natDegree + b.natDegree := by
      by_contra h0; push Not at h0
      exact hW_ne (by
        dsimp [W]
        rw [Polynomial.eq_C_of_natDegree_eq_zero (p := a) (by omega),
          Polynomial.eq_C_of_natDegree_eq_zero (p := b) (by omega)]
        simp)
    have hmax : W.natDegree ≤ max (a * Polynomial.derivative b).natDegree (Polynomial.derivative a * b).natDegree :=
      Polynomial.natDegree_sub_le (a * Polynomial.derivative b) (Polynomial.derivative a * b)
    rcases le_max_iff.mp hmax with h | h <;> omega
  have ha_deg : a.natDegree ≤ (polyRad a).natDegree + ga.natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd (self_dvd_polyRad_mul_gcd_derivative ha)
      (mul_ne_zero (polyRad_ne_zero a) hga_ne)
    rwa [Polynomial.natDegree_mul (polyRad_ne_zero a) hga_ne] at hle
  have hb_deg : b.natDegree ≤ (polyRad b).natDegree + gb.natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd (self_dvd_polyRad_mul_gcd_derivative hb)
      (mul_ne_zero (polyRad_ne_zero b) hgb_ne)
    rwa [Polynomial.natDegree_mul (polyRad_ne_zero b) hgb_ne] at hle
  have hc_deg : c.natDegree ≤ (polyRad c).natDegree + gc.natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd (self_dvd_polyRad_mul_gcd_derivative hc)
      (mul_ne_zero (polyRad_ne_zero c) hgc_ne)
    rwa [Polynomial.natDegree_mul (polyRad_ne_zero c) hgc_ne] at hle
  omega

/-- **Univariate Mason–Stothers theorem** over any characteristic-zero field. -/
theorem mason_stothers {K : Type*} [Field K] [CharZero K]
    {a b c : Polynomial K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hsum : a + b + c = 0)
    (hab : IsCoprime a b)
    (hnonconst : 0 < a.natDegree ∨ 0 < b.natDegree ∨ 0 < c.natDegree) :
    max a.natDegree (max b.natDegree c.natDegree) <
      (polyRad a).natDegree + (polyRad b).natDegree + (polyRad c).natDegree := by
  have hac : IsCoprime a c := isCoprime_of_add_eq_zero hsum hab
  have hbc : IsCoprime b c := isCoprime_of_add_eq_zero (by linear_combination hsum) hab.symm
  have hc_lt := mason_stothers_one ha hb hc hsum hab hnonconst
  have ha_lt := mason_stothers_one hb hc ha (by linear_combination hsum) hbc
    (by rcases hnonconst with h | h | h <;> tauto)
  have hb_lt := mason_stothers_one hc ha hb (by linear_combination hsum) hac.symm
    (by rcases hnonconst with h | h | h <;> tauto)
  omega

end MasonStothers

/-! ## 2. Degree-`M` polynomial reversal and sharp `t`-order discriminant bound (`≤ 30`) -/

section SharpDiscOrder

open scoped Classical

/-- Degree-`M` reversal `∑_{i=0}^M p_{M-i} X^i` (for polynomials of degree `≤ M`). -/
def revM {K : Type*} [CommRing K] (M : ℕ) (p : Polynomial K) : Polynomial K :=
  ∑ i ∈ Finset.range (M + 1), Polynomial.C (p.coeff (M - i)) * Polynomial.X ^ i

theorem revM_coeff {K : Type*} [CommRing K] (M : ℕ) (p : Polynomial K) (i : ℕ) :
    (revM M p).coeff i = if i ≤ M then p.coeff (M - i) else 0 := by
  rw [revM, Polynomial.finset_sum_coeff]
  by_cases hi : i ≤ M
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Polynomial.coeff_X_pow, Ne.symm hji]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg hi, Finset.sum_eq_zero]
    intro j hj
    have hjM : j ≤ M := by have := Finset.mem_range.mp hj; omega
    simp [Polynomial.coeff_X_pow, show i ≠ j by omega]

theorem revM_add {K : Type*} [CommRing K] (M : ℕ) (p q : Polynomial K) :
    revM M (p + q) = revM M p + revM M q := by
  ext i; simp [revM_coeff]; split_ifs <;> simp

theorem revM_zero {K : Type*} [CommRing K] (M : ℕ) : revM M (0 : Polynomial K) = 0 := by
  ext i; simp [revM_coeff]

theorem revM_one {K : Type*} [CommRing K] (M : ℕ) :
    revM M (1 : Polynomial K) = Polynomial.X ^ M := by
  ext i
  rw [revM_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  by_cases hi : i ≤ M
  · simp only [if_pos hi]
    by_cases heq : i = M
    · subst heq; simp
    · simp [heq, show M - i ≠ 0 by omega]
  · simp [hi, show i ≠ M by omega]

theorem revM_natDegree_le {K : Type*} [CommRing K] (M : ℕ) (p : Polynomial K) :
    (revM M p).natDegree ≤ M := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [revM_coeff, if_neg (by omega)]

theorem revM_mul {K : Type*} [CommRing K] {m n : ℕ} {p q : Polynomial K}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    revM (m + n) (p * q) = revM m p * revM n q := by
  ext i
  rw [revM_coeff, Polynomial.coeff_mul]
  by_cases hi : i ≤ m + n
  · rw [if_pos hi, Polynomial.coeff_mul]
    have hR0 : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (revM m p).coeff x.1 * (revM n q).coeff x.2) =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i,
          (if x.1 ≤ m then p.coeff (m - x.1) else 0) * (if x.2 ≤ n then q.coeff (n - x.2) else 0) :=
      Finset.sum_congr rfl fun x _ => by rw [revM_coeff, revM_coeff]
    rw [hR0]
    -- Keep only terms `(a, b)` with `a ≤ m` and `b ≤ n`
    have hL : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (m + n - i), p.coeff x.1 * q.coeff x.2) =
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (m + n - i)).filter (fun x => x.1 ≤ m ∧ x.2 ≤ n),
          p.coeff x.1 * q.coeff x.2 := by
      refine (Finset.sum_filter_of_ne ?_).symm
      intro x _ hne
      constructor
      · by_contra hgt; push Not at hgt
        exact hne (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < x.1), zero_mul])
      · by_contra hgt; push Not at hgt
        exact hne (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < x.2), mul_zero])
    have hR : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal i,
          (if x.1 ≤ m then p.coeff (m - x.1) else 0) * (if x.2 ≤ n then q.coeff (n - x.2) else 0)) =
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal i).filter (fun x => x.1 ≤ m ∧ x.2 ≤ n),
          p.coeff (m - x.1) * q.coeff (n - x.2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : x.1 ≤ m <;> by_cases h2 : x.2 ≤ n <;> simp [h1, h2]
    rw [hL, hR]
    refine Finset.sum_bij (fun x _ => (m - x.1, n - x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx₁ hx₂
      simp only [Prod.mk.injEq] at heq
      ext <;> omega
    · intro y hy
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hy
      refine ⟨(m - y.1, n - y.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]; omega
      · ext <;> omega
    · intro x hx
      simp only [Finset.mem_filter] at hx
      rw [Nat.sub_sub_self hx.2.1, Nat.sub_sub_self hx.2.2]
  · rw [ite_eq_right hi, Polynomial.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [revM_coeff, revM_coeff]
    by_cases h1 : x.1 ≤ m
    · rw [if_pos h1, if_neg (by omega : ¬ x.2 ≤ n), mul_zero]
    · rw [if_neg h1, zero_mul]

theorem revM_pow {K : Type*} [CommRing K] {m : ℕ} {p : Polynomial K} (hp : p.natDegree ≤ m) :
    ∀ k : ℕ, revM (k * m) (p ^ k) = (revM m p) ^ k
  | 0 => by simp [revM_one]
  | k + 1 => by
    rw [show (k + 1) * m = k * m + m by ring, pow_succ, pow_succ,
      revM_mul (by
        calc (p ^ k).natDegree ≤ k * p.natDegree := Polynomial.natDegree_pow_le
          _ ≤ k * m := Nat.mul_le_mul_left k hp) hp,
      revM_pow hp k]

set_option maxHeartbeats 400000 in
theorem isCoprime_revM {K : Type*} [Field K] {M : ℕ} {A B : Polynomial K}
    (hA_deg : A.natDegree = M) (hB_deg : B.natDegree = M)
    (hcop : IsCoprime A B) :
    IsCoprime (revM M A) (revM M B) := by
  have ⟨u, v, huv⟩ := hcop
  let K' := max u.natDegree v.natDegree
  have hcomb : revM K' u * revM M A + revM K' v * revM M B = Polynomial.X ^ (K' + M) := by
    rw [← revM_mul (le_max_left _ _) (le_of_eq hA_deg),
      ← revM_mul (le_max_right _ _) (le_of_eq hB_deg),
      ← revM_add, huv, revM_one]
  let g := EuclideanDomain.gcd (revM M A) (revM M B)
  have hg_Xpow : g ∣ Polynomial.X ^ (K' + M) := by
    rw [← hcomb]
    exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
  have hA_ndvd_or : A = 0 ∨ ¬ Polynomial.X ∣ revM M A := by
    by_cases hA0 : A = 0
    · exact Or.inl hA0
    · refine Or.inr ?_
      rw [Polynomial.X_dvd_iff, revM_coeff, if_pos (Nat.zero_le M), Nat.sub_zero,
        ← hA_deg, ← Polynomial.leadingCoeff]
      exact Polynomial.leadingCoeff_ne_zero.mpr hA0
  rcases hA_ndvd_or with hA0 | hA_ndvd
  · have hM0 : M = 0 := by simpa [hA0] using hA_deg.symm
    have hBu : IsUnit B := isCoprime_zero_left.mp (hA0 ▸ hcop)
    have hB0 : B.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hBu
    have hAr : revM M A = 0 := by rw [hA0, revM_zero]
    have hBr : revM M B = B := by
      rw [hM0]
      ext i
      rw [revM_coeff]
      by_cases hi : i = 0
      · subst hi; simp
      · rw [ite_eq_right (by omega : ¬ i ≤ 0)]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    rw [hAr, hBr]
    exact isCoprime_zero_left.mpr hBu
  have hg_ndvd : ¬ Polynomial.X ∣ g := fun hd => hA_ndvd (hd.trans (EuclideanDomain.gcd_dvd_left _ _))
  have hg_cop : IsCoprime g (Polynomial.X ^ (K' + M)) :=
    (Polynomial.irreducible_X.coprime_iff_not_dvd.mpr hg_ndvd).symm.pow_right
  have hg_unit : IsUnit g := isUnit_of_dvd_one (hg_cop.dvd_of_dvd_mul_right (by simpa using hg_Xpow))
  obtain ⟨w, hw⟩ := hg_unit
  refine ⟨((w⁻¹ : (Polynomial K)ˣ) : Polynomial K) * EuclideanDomain.gcdA (revM M A) (revM M B),
    ((w⁻¹ : (Polynomial K)ˣ) : Polynomial K) * EuclideanDomain.gcdB (revM M A) (revM M B), ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab (revM M A) (revM M B)
  have hwinv : ((w⁻¹ : (Polynomial K)ˣ) : Polynomial K) * g = 1 := by
    rw [← hw]; exact Units.inv_mul w
  calc (((w⁻¹ : (Polynomial K)ˣ) : Polynomial K) * EuclideanDomain.gcdA (revM M A) (revM M B)) *
          revM M A +
        (((w⁻¹ : (Polynomial K)ˣ) : Polynomial K) * EuclideanDomain.gcdB (revM M A) (revM M B)) *
          revM M B
      = ((w⁻¹ : (Polynomial K)ˣ) : Polynomial K) *
          (revM M A * EuclideanDomain.gcdA (revM M A) (revM M B) +
            revM M B * EuclideanDomain.gcdB (revM M A) (revM M B)) := by ring
    _ = ((w⁻¹ : (Polynomial K)ˣ) : Polynomial K) * g := by rw [← hbez]
    _ = 1 := hwinv

private theorem coeff_zero_ne_zero_of_not_X_dvd {K : Type*} [Field K] {p : Polynomial K}
    (hp : ¬ Polynomial.X ∣ p) : p.coeff 0 ≠ 0 :=
  mt Polynomial.X_dvd_iff.mpr hp

private theorem not_X_dvd_of_coeff_zero_ne_zero {K : Type*} [Field K] {p : Polynomial K}
    (h0 : p.coeff 0 ≠ 0) : ¬ Polynomial.X ∣ p :=
  mt Polynomial.X_dvd_iff.mp h0

private theorem X_pow_factor_of_ne_zero {K : Type*} [Field K] {p : Polynomial K} (hp : p ≠ 0) :
    ∃ (u : ℕ) (p₀ : Polynomial K), p₀ ≠ 0 ∧ ¬ Polynomial.X ∣ p₀ ∧
      p = Polynomial.X ^ u * p₀ ∧ u + p₀.natDegree = p.natDegree := by
  let u := p.rootMultiplicity 0
  have hdvd : (Polynomial.X - Polynomial.C (0 : K)) ^ u ∣ p := Polynomial.pow_rootMultiplicity_dvd p 0
  simp only [map_zero, sub_zero] at hdvd
  obtain ⟨p₀, hp₀⟩ := hdvd
  have hp₀_ne : p₀ ≠ 0 := fun hz => hp (by rw [hp₀, hz, mul_zero])
  have hndvd : ¬ Polynomial.X ∣ p₀ := by
    intro hX
    obtain ⟨q, hq⟩ := hX
    have h1 : (Polynomial.X - Polynomial.C (0 : K)) ^ (u + 1) ∣ p := by
      refine ⟨q, ?_⟩
      simp only [map_zero, sub_zero, pow_succ]
      rw [hp₀, hq]; ring
    have hle := (Polynomial.le_rootMultiplicity_iff hp).mpr h1
    omega
  have hdeg : u + p₀.natDegree = p.natDegree := by
    have := congrArg Polynomial.natDegree hp₀
    rw [Polynomial.natDegree_mul (pow_ne_zero u Polynomial.X_ne_zero) hp₀_ne,
      Polynomial.natDegree_X_pow] at this
    exact this.symm
  exact ⟨u, p₀, hp₀_ne, hndvd, hp₀, hdeg⟩

/-- Core Mason–Stothers bound on `ord_X(4 f₀³ + 27 g₀²)` when `X ∤ f₀` and `X ∤ g₀`. -/
private theorem disc_not_X_pow_bound_basic {K : Type*} [Field K] [CharZero K]
    {f₀ g₀ : Polynomial K} (hf : f₀ ≠ 0) (hg : g₀ ≠ 0)
    (hfX : ¬ Polynomial.X ∣ f₀) (hgX : ¬ Polynomial.X ∣ g₀)
    (hD : 4 * f₀ ^ 3 + 27 * g₀ ^ 2 ≠ 0) :
    ¬ Polynomial.X ^ (f₀.natDegree + g₀.natDegree + 1) ∣ (4 * f₀ ^ 3 + 27 * g₀ ^ 2) := by
  intro hdvd
  set m := f₀.natDegree + g₀.natDegree + 1
  have h4_ne : (4 * f₀ ^ 3 : Polynomial K) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 hf)
  have h27_ne : (27 * g₀ ^ 2 : Polynomial K) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hg)
  let h := EuclideanDomain.gcd (4 * f₀ ^ 3) (27 * g₀ ^ 2)
  have hh_ne : h ≠ 0 := fun hz => h4_ne (EuclideanDomain.gcd_eq_zero_iff.mp hz).1
  obtain ⟨A, hA⟩ := EuclideanDomain.gcd_dvd_left (4 * f₀ ^ 3) (27 * g₀ ^ 2)
  obtain ⟨B, hB⟩ := EuclideanDomain.gcd_dvd_right (4 * f₀ ^ 3) (27 * g₀ ^ 2)
  have hA_ne : A ≠ 0 := fun hz => h4_ne (by rw [hA, hz, mul_zero])
  have hB_ne : B ≠ 0 := fun hz => h27_ne (by rw [hB, hz, mul_zero])
  let C : Polynomial K := -(A + B)
  have hsum : A + B + C = 0 := by dsimp [C]; ring
  have hDC : 4 * f₀ ^ 3 + 27 * g₀ ^ 2 = -(h * C) := by
    dsimp [C]; rw [mul_neg, mul_add, ← hA, ← hB]; ring
  have hC_ne : C ≠ 0 := fun hz => hD (by rw [hDC, hz, mul_zero, neg_zero])
  have hcop : IsCoprime A B := by
    have hgu : h * (EuclideanDomain.gcdA (4 * f₀ ^ 3) (27 * g₀ ^ 2) * A +
        EuclideanDomain.gcdB (4 * f₀ ^ 3) (27 * g₀ ^ 2) * B) = h * 1 := by
      have hbez := EuclideanDomain.gcd_eq_gcd_ab (4 * f₀ ^ 3) (27 * g₀ ^ 2)
      calc h * (EuclideanDomain.gcdA (4 * f₀ ^ 3) (27 * g₀ ^ 2) * A +
              EuclideanDomain.gcdB (4 * f₀ ^ 3) (27 * g₀ ^ 2) * B)
          = (4 * f₀ ^ 3) * EuclideanDomain.gcdA (4 * f₀ ^ 3) (27 * g₀ ^ 2) +
            (27 * g₀ ^ 2) * EuclideanDomain.gcdB (4 * f₀ ^ 3) (27 * g₀ ^ 2) := by
              calc h * (EuclideanDomain.gcdA (4 * f₀ ^ 3) (27 * g₀ ^ 2) * A +
                      EuclideanDomain.gcdB (4 * f₀ ^ 3) (27 * g₀ ^ 2) * B)
                  = (h * A) * EuclideanDomain.gcdA (4 * f₀ ^ 3) (27 * g₀ ^ 2) +
                    (h * B) * EuclideanDomain.gcdB (4 * f₀ ^ 3) (27 * g₀ ^ 2) := by ring
                _ = _ := by rw [← hA, ← hB]
        _ = h := hbez.symm
        _ = h * 1 := (mul_one h).symm
    exact ⟨EuclideanDomain.gcdA (4 * f₀ ^ 3) (27 * g₀ ^ 2),
      EuclideanDomain.gcdB (4 * f₀ ^ 3) (27 * g₀ ^ 2), mul_left_cancel₀ hh_ne hgu⟩
  have hh_ndvdX : ¬ Polynomial.X ∣ h := by
    intro hXh
    have hX4 : Polynomial.X ∣ (4 * f₀ ^ 3 : Polynomial K) :=
      hXh.trans (EuclideanDomain.gcd_dvd_left _ _)
    have h0 := coeff_zero_ne_zero_of_not_X_dvd hfX
    exact not_X_dvd_of_coeff_zero_ne_zero (by
      rw [show (4 * f₀ ^ 3 : Polynomial K) = Polynomial.C (4 : K) * f₀ ^ 3 by
            rw [← map_ofNat Polynomial.C 4],
        Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 3 h0)) hX4
  have hXm_C : Polynomial.X ^ m ∣ C := by
    have hcop_hX : IsCoprime (Polynomial.X ^ m : Polynomial K) h :=
      (Polynomial.irreducible_X.coprime_iff_not_dvd.mpr hh_ndvdX).pow_left
    have hXm_hC : Polynomial.X ^ m ∣ h * C := by
      have : -(h * C) = 4 * f₀ ^ 3 + 27 * g₀ ^ 2 := hDC.symm
      exact dvd_neg.mp (this ▸ hdvd)
    exact hcop_hX.dvd_of_dvd_mul_left hXm_hC
  obtain ⟨r, hr⟩ := hXm_C
  have hr_ne : r ≠ 0 := fun hz => hC_ne (by rw [hr, hz, mul_zero])
  have hC_deg : C.natDegree = m + r.natDegree := by
    rw [hr, Polynomial.natDegree_mul (pow_ne_zero m Polynomial.X_ne_zero) hr_ne,
      Polynomial.natDegree_X_pow]
  have hnonconst : 0 < A.natDegree ∨ 0 < B.natDegree ∨ 0 < C.natDegree := by
    right; right; omega
  have hms := mason_stothers hA_ne hB_ne hC_ne hsum hcop hnonconst
  have hradA : (polyRad A).natDegree ≤ f₀.natDegree := by
    have hd : A ∣ f₀ ^ 3 := by
      refine ⟨(4 : K)⁻¹ • h, ?_⟩
      have h4inv : (4 : K) ≠ 0 := by norm_num
      calc f₀ ^ 3 = Polynomial.C ((4 : K)⁻¹) * (4 * f₀ ^ 3) := by
            rw [← map_ofNat Polynomial.C 4, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h4inv,
              map_one, one_mul]
        _ = Polynomial.C ((4 : K)⁻¹) * (h * A) := by rw [hA]
        _ = A * ((4 : K)⁻¹ • h) := by rw [Polynomial.smul_eq_C_mul]; ring
    exact (Polynomial.natDegree_le_of_dvd (polyRad_dvd_of_dvd_pow hA_ne hf hd)
      (polyRad_ne_zero _)).trans (polyRad_natDegree_le hf)
  have hradB : (polyRad B).natDegree ≤ g₀.natDegree := by
    have hd : B ∣ g₀ ^ 2 := by
      refine ⟨(27 : K)⁻¹ • h, ?_⟩
      have h27inv : (27 : K) ≠ 0 := by norm_num
      calc g₀ ^ 2 = Polynomial.C ((27 : K)⁻¹) * (27 * g₀ ^ 2) := by
            rw [← map_ofNat Polynomial.C 27, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h27inv,
              map_one, one_mul]
        _ = Polynomial.C ((27 : K)⁻¹) * (h * B) := by rw [hB]
        _ = B * ((27 : K)⁻¹ • h) := by rw [Polynomial.smul_eq_C_mul]; ring
    exact (Polynomial.natDegree_le_of_dvd (polyRad_dvd_of_dvd_pow hB_ne hg hd)
      (polyRad_ne_zero _)).trans (polyRad_natDegree_le hg)
  have hradC : (polyRad C).natDegree ≤ 1 + r.natDegree := by
    have hm_pos : 1 ≤ m := by omega
    have hmul := polyRad_mul_dvd (pow_ne_zero m Polynomial.X_ne_zero) hr_ne
    rw [← hr] at hmul
    exact (Polynomial.natDegree_le_of_dvd hmul (mul_ne_zero (polyRad_ne_zero _) (polyRad_ne_zero _))).trans
      (by
        rw [Polynomial.natDegree_mul (polyRad_ne_zero _) (polyRad_ne_zero _)]
        exact Nat.add_le_add (polyRad_X_pow_natDegree_le hm_pos) (polyRad_natDegree_le hr_ne))
  have hC_le_max : C.natDegree ≤ max A.natDegree B.natDegree := by
    dsimp [C]
    rw [Polynomial.natDegree_neg]
    exact Polynomial.natDegree_add_le A B
  have : max A.natDegree B.natDegree <
      (polyRad A).natDegree + (polyRad B).natDegree + (polyRad C).natDegree := by
    omega
  omega

/-- Sharp Mason–Stothers bound via reversal `revM` when `deg f₀ = 10` and `deg g₀ = 15`. -/
private theorem disc_not_X_pow_25_dvd_of_10_15 {K : Type*} [Field K] [CharZero K]
    {f₀ g₀ : Polynomial K} (hf : f₀ ≠ 0) (hg : g₀ ≠ 0)
    (hfX : ¬ Polynomial.X ∣ f₀) (hgX : ¬ Polynomial.X ∣ g₀)
    (hf_deg : f₀.natDegree = 10) (hg_deg : g₀.natDegree = 15)
    (hD : 4 * f₀ ^ 3 + 27 * g₀ ^ 2 ≠ 0) :
    ¬ Polynomial.X ^ 25 ∣ (4 * f₀ ^ 3 + 27 * g₀ ^ 2) := by
  intro hdvd
  have h4_ne : (4 * f₀ ^ 3 : Polynomial K) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 hf)
  have h27_ne : (27 * g₀ ^ 2 : Polynomial K) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hg)
  let h := EuclideanDomain.gcd (4 * f₀ ^ 3) (27 * g₀ ^ 2)
  have hh_ne : h ≠ 0 := fun hz => h4_ne (EuclideanDomain.gcd_eq_zero_iff.mp hz).1
  obtain ⟨A, hA⟩ := EuclideanDomain.gcd_dvd_left (4 * f₀ ^ 3) (27 * g₀ ^ 2)
  obtain ⟨B, hB⟩ := EuclideanDomain.gcd_dvd_right (4 * f₀ ^ 3) (27 * g₀ ^ 2)
  have hA_ne : A ≠ 0 := fun hz => h4_ne (by rw [hA, hz, mul_zero])
  have hB_ne : B ≠ 0 := fun hz => h27_ne (by rw [hB, hz, mul_zero])
  let C : Polynomial K := -(A + B)
  have hsum : A + B + C = 0 := by dsimp [C]; ring
  have hDC : 4 * f₀ ^ 3 + 27 * g₀ ^ 2 = -(h * C) := by
    dsimp [C]; rw [mul_neg, mul_add, ← hA, ← hB]; ring
  have hC_ne : C ≠ 0 := fun hz => hD (by rw [hDC, hz, mul_zero, neg_zero])
  have hdeg4 : (4 * f₀ ^ 3 : Polynomial K).natDegree = 30 := by
    rw [show (4 * f₀ ^ 3 : Polynomial K) = Polynomial.C (4 : K) * f₀ ^ 3 by
          rw [← map_ofNat Polynomial.C 4],
      Polynomial.natDegree_C_mul (by norm_num : (4 : K) ≠ 0),
      Polynomial.natDegree_pow, hf_deg]
  have hdeg27 : (27 * g₀ ^ 2 : Polynomial K).natDegree = 30 := by
    rw [show (27 * g₀ ^ 2 : Polynomial K) = Polynomial.C (27 : K) * g₀ ^ 2 by
          rw [← map_ofNat Polynomial.C 27],
      Polynomial.natDegree_C_mul (by norm_num : (27 : K) ≠ 0),
      Polynomial.natDegree_pow, hg_deg]
  have hh_le30 : h.natDegree ≤ 30 := by
    have := congrArg Polynomial.natDegree hA
    rw [hdeg4, Polynomial.natDegree_mul hh_ne hA_ne] at this; omega
  set M := 30 - h.natDegree
  have hA_deg : A.natDegree = M := by
    have := congrArg Polynomial.natDegree hA
    rw [hdeg4, Polynomial.natDegree_mul hh_ne hA_ne] at this; omega
  have hB_deg : B.natDegree = M := by
    have := congrArg Polynomial.natDegree hB
    rw [hdeg27, Polynomial.natDegree_mul hh_ne hB_ne] at this; omega
  have hcop : IsCoprime A B := by
    have hgu : h * (EuclideanDomain.gcdA (4 * f₀ ^ 3) (27 * g₀ ^ 2) * A +
        EuclideanDomain.gcdB (4 * f₀ ^ 3) (27 * g₀ ^ 2) * B) = h * 1 := by
      have hbez := EuclideanDomain.gcd_eq_gcd_ab (4 * f₀ ^ 3) (27 * g₀ ^ 2)
      calc h * (EuclideanDomain.gcdA (4 * f₀ ^ 3) (27 * g₀ ^ 2) * A +
              EuclideanDomain.gcdB (4 * f₀ ^ 3) (27 * g₀ ^ 2) * B)
          = (4 * f₀ ^ 3) * EuclideanDomain.gcdA (4 * f₀ ^ 3) (27 * g₀ ^ 2) +
            (27 * g₀ ^ 2) * EuclideanDomain.gcdB (4 * f₀ ^ 3) (27 * g₀ ^ 2) := by
              calc h * (EuclideanDomain.gcdA (4 * f₀ ^ 3) (27 * g₀ ^ 2) * A +
                      EuclideanDomain.gcdB (4 * f₀ ^ 3) (27 * g₀ ^ 2) * B)
                  = (h * A) * EuclideanDomain.gcdA (4 * f₀ ^ 3) (27 * g₀ ^ 2) +
                    (h * B) * EuclideanDomain.gcdB (4 * f₀ ^ 3) (27 * g₀ ^ 2) := by ring
                _ = _ := by rw [← hA, ← hB]
        _ = h := hbez.symm
        _ = h * 1 := (mul_one h).symm
    exact ⟨EuclideanDomain.gcdA (4 * f₀ ^ 3) (27 * g₀ ^ 2),
      EuclideanDomain.gcdB (4 * f₀ ^ 3) (27 * g₀ ^ 2), mul_left_cancel₀ hh_ne hgu⟩
  have hX_ndvd_h : ¬ Polynomial.X ∣ h := by
    intro hXh
    have hX4 : Polynomial.X ∣ (4 * f₀ ^ 3 : Polynomial K) :=
      hXh.trans (EuclideanDomain.gcd_dvd_left _ _)
    exact not_X_dvd_of_coeff_zero_ne_zero (by
      rw [show (4 * f₀ ^ 3 : Polynomial K) = Polynomial.C (4 : K) * f₀ ^ 3 by
            rw [← map_ofNat Polynomial.C 4],
        Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 3 (coeff_zero_ne_zero_of_not_X_dvd hfX))) hX4
  have hX25_C : Polynomial.X ^ 25 ∣ C :=
    (Polynomial.irreducible_X.coprime_iff_not_dvd.mpr hX_ndvd_h).pow_left.dvd_of_dvd_mul_left
      (dvd_neg.mp ((hDC.symm) ▸ hdvd))
  have hM_ge25 : 25 ≤ M := by
    have h1 := Polynomial.natDegree_le_of_dvd hX25_C hC_ne
    rw [Polynomial.natDegree_X_pow] at h1
    have h2 : C.natDegree ≤ M := by
      dsimp [C]; rw [Polynomial.natDegree_neg]
      exact (Polynomial.natDegree_add_le A B).trans (by rw [hA_deg, hB_deg, max_self])
    omega
  -- Reverse all three at degree `M`!
  let Ar := revM M A
  let Br := revM M B
  let Cr := revM M C
  have hsum_r : Ar + Br + Cr = 0 := by
    dsimp [Ar, Br, Cr]
    rw [← revM_add, ← revM_add, hsum, revM_zero]
  have hcop_r : IsCoprime Ar Br := isCoprime_revM hA_deg hB_deg hcop
  have hA0_ne : A.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_not_X_dvd fun hXA =>
    not_X_dvd_of_coeff_zero_ne_zero (by
      rw [show (4 * f₀ ^ 3 : Polynomial K) = Polynomial.C (4 : K) * f₀ ^ 3 by
            rw [← map_ofNat Polynomial.C 4],
        Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 3 (coeff_zero_ne_zero_of_not_X_dvd hfX)))
      (hA ▸ dvd_mul_of_dvd_right hXA h)
  have hB0_ne : B.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_not_X_dvd fun hXB =>
    not_X_dvd_of_coeff_zero_ne_zero (by
      rw [show (27 * g₀ ^ 2 : Polynomial K) = Polynomial.C (27 : K) * g₀ ^ 2 by
            rw [← map_ofNat Polynomial.C 27],
        Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (coeff_zero_ne_zero_of_not_X_dvd hgX)))
      (hB ▸ dvd_mul_of_dvd_right hXB h)
  have hAr_deg : Ar.natDegree = M := by
    apply le_antisymm (revM_natDegree_le M A)
    exact Polynomial.le_natDegree_of_ne_zero (by
      dsimp [Ar]; rw [revM_coeff, if_pos le_rfl, Nat.sub_self]; exact hA0_ne)
  have hBr_deg : Br.natDegree = M := by
    apply le_antisymm (revM_natDegree_le M B)
    exact Polynomial.le_natDegree_of_ne_zero (by
      dsimp [Br]; rw [revM_coeff, if_pos le_rfl, Nat.sub_self]; exact hB0_ne)
  have hAr_ne : Ar ≠ 0 := fun hz => by rw [hz, Polynomial.natDegree_zero] at hAr_deg; omega
  have hBr_ne : Br ≠ 0 := fun hz => by rw [hz, Polynomial.natDegree_zero] at hBr_deg; omega
  have hCr_ne : Cr ≠ 0 := by
    intro hz
    have hcoeff : ∀ j ≤ M, C.coeff j = 0 := fun j hj => by
      have := congrArg (fun p : Polynomial K => p.coeff (M - j)) hz
      simp only [Cr, revM_coeff, Polynomial.coeff_zero] at this
      rwa [if_pos (by omega), Nat.sub_sub_self hj] at this
    have hC_le : C.natDegree ≤ M := by
      dsimp [C]; rw [Polynomial.natDegree_neg]
      exact (Polynomial.natDegree_add_le A B).trans (by rw [hA_deg, hB_deg, max_self])
    exact hC_ne (Polynomial.ext fun j => by
      by_cases hj : j ≤ M
      · exact hcoeff j hj
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  have hms := mason_stothers hAr_ne hBr_ne hCr_ne hsum_r hcop_r (Or.inl (by omega))
  -- Bound `deg (polyRad Ar) ≤ 10`, `deg (polyRad Br) ≤ 15`, `deg (polyRad Cr) ≤ M - 25`.
  have hAr_dvd : Ar ∣ (revM 10 f₀) ^ 3 := by
    have hrev_h : revM h.natDegree h * Ar = Polynomial.C (4 : K) * (revM 10 f₀) ^ 3 := by
      have h1 : revM (h.natDegree + M) (h * A) = revM h.natDegree h * Ar :=
        revM_mul le_rfl (le_of_eq hA_deg)
      have h2 : revM 30 (4 * f₀ ^ 3) = Polynomial.C (4 : K) * (revM 10 f₀) ^ 3 := by
        rw [show (30 : ℕ) = 3 * 10 by norm_num, ← revM_pow (le_of_eq hf_deg) 3]
        ext i; rw [revM_coeff, Polynomial.coeff_C_mul, revM_coeff]
        split_ifs
        · rw [show (4 * f₀ ^ 3 : Polynomial K) = Polynomial.C (4 : K) * f₀ ^ 3 by
              rw [← map_ofNat Polynomial.C 4], Polynomial.coeff_C_mul]
        · ring
      rw [← h1, show h.natDegree + M = 30 by omega, ← hA, h2]
    refine ⟨(4 : K)⁻¹ • revM h.natDegree h, ?_⟩
    have h4inv : (4 : K) ≠ 0 := by norm_num
    calc (revM 10 f₀) ^ 3 = Polynomial.C ((4 : K)⁻¹) * (Polynomial.C (4 : K) * (revM 10 f₀) ^ 3) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h4inv, map_one, one_mul]
      _ = Polynomial.C ((4 : K)⁻¹) * (revM h.natDegree h * Ar) := by rw [hrev_h]
      _ = Ar * ((4 : K)⁻¹ • revM h.natDegree h) := by rw [Polynomial.smul_eq_C_mul]; ring
  have hBr_dvd : Br ∣ (revM 15 g₀) ^ 2 := by
    have hrev_h : revM h.natDegree h * Br = Polynomial.C (27 : K) * (revM 15 g₀) ^ 2 := by
      have h1 : revM (h.natDegree + M) (h * B) = revM h.natDegree h * Br :=
        revM_mul le_rfl (le_of_eq hB_deg)
      have h2 : revM 30 (27 * g₀ ^ 2) = Polynomial.C (27 : K) * (revM 15 g₀) ^ 2 := by
        rw [show (30 : ℕ) = 2 * 15 by norm_num, ← revM_pow (le_of_eq hg_deg) 2]
        ext i; rw [revM_coeff, Polynomial.coeff_C_mul, revM_coeff]
        split_ifs
        · rw [show (27 * g₀ ^ 2 : Polynomial K) = Polynomial.C (27 : K) * g₀ ^ 2 by
              rw [← map_ofNat Polynomial.C 27], Polynomial.coeff_C_mul]
        · ring
      rw [← h1, show h.natDegree + M = 30 by omega, ← hB, h2]
    refine ⟨(27 : K)⁻¹ • revM h.natDegree h, ?_⟩
    have h27inv : (27 : K) ≠ 0 := by norm_num
    calc (revM 15 g₀) ^ 2 = Polynomial.C ((27 : K)⁻¹) * (Polynomial.C (27 : K) * (revM 15 g₀) ^ 2) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h27inv, map_one, one_mul]
      _ = Polynomial.C ((27 : K)⁻¹) * (revM h.natDegree h * Br) := by rw [hrev_h]
      _ = Br * ((27 : K)⁻¹ • revM h.natDegree h) := by rw [Polynomial.smul_eq_C_mul]; ring
  have hrev_f_ne : revM 10 f₀ ≠ 0 := by
    intro hz
    have := congrArg (fun p : Polynomial K => p.coeff 10) hz
    rw [revM_coeff, if_pos le_rfl, Nat.sub_self, Polynomial.coeff_zero] at this
    exact coeff_zero_ne_zero_of_not_X_dvd hfX this
  have hrev_g_ne : revM 15 g₀ ≠ 0 := by
    intro hz
    have := congrArg (fun p : Polynomial K => p.coeff 15) hz
    rw [revM_coeff, if_pos le_rfl, Nat.sub_self, Polynomial.coeff_zero] at this
    exact coeff_zero_ne_zero_of_not_X_dvd hgX this
  have hradAr : (polyRad Ar).natDegree ≤ 10 :=
    (Polynomial.natDegree_le_of_dvd (polyRad_dvd_of_dvd_pow hAr_ne hrev_f_ne hAr_dvd)
      (polyRad_ne_zero _)).trans
      ((polyRad_natDegree_le hrev_f_ne).trans (revM_natDegree_le 10 f₀))
  have hradBr : (polyRad Br).natDegree ≤ 15 :=
    (Polynomial.natDegree_le_of_dvd (polyRad_dvd_of_dvd_pow hBr_ne hrev_g_ne hBr_dvd)
      (polyRad_ne_zero _)).trans
      ((polyRad_natDegree_le hrev_g_ne).trans (revM_natDegree_le 15 g₀))
  have hCr_deg : Cr.natDegree ≤ M - 25 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    dsimp [Cr]; rw [revM_coeff]
    split_ifs with hiM
    · obtain ⟨q, hq⟩ := hX25_C
      rw [hq, Polynomial.coeff_X_pow_mul']
      rw [if_neg (by omega)]
    · rfl
  have hradCr : (polyRad Cr).natDegree ≤ M - 25 :=
    (polyRad_natDegree_le hCr_ne).trans hCr_deg
  omega

/-- **Sharp `t`-order discriminant bound**: over any characteristic-zero field `K`,
`deg f ≤ 12`, `deg g ≤ 18`, `4 f³ + 27 g² ≠ 0`, and `¬(X⁴ ∣ f ∧ X⁶ ∣ g)` force
`¬(X³¹ ∣ 4 f³ + 27 g²)`. -/
theorem disc_not_X_pow_31_dvd {K : Type*} [Field K] [CharZero K]
    (f g : Polynomial K)
    (hf_deg : f.natDegree ≤ 12) (hg_deg : g.natDegree ≤ 18)
    (hΔ : 4 * f ^ 3 + 27 * g ^ 2 ≠ 0)
    (hmin : ¬ (Polynomial.X ^ 4 ∣ f ∧ Polynomial.X ^ 6 ∣ g)) :
    ¬ Polynomial.X ^ 31 ∣ (4 * f ^ 3 + 27 * g ^ 2) := by
  by_cases hf0 : f = 0
  · subst hf0
    have hg0 : g ≠ 0 := fun hz => hΔ (by simp [weierstrassDiscriminant, hz])
    have hg_ndvd : ¬ Polynomial.X ^ 6 ∣ g := fun hd => hmin ⟨dvd_zero _, hd⟩
    obtain ⟨v, g₀, hg₀_ne, hg₀X, hg_eq, _⟩ := X_pow_factor_of_ne_zero hg0
    have hv : v ≤ 5 := by
      by_contra hgt; push Not at hgt
      exact hg_ndvd (hg_eq ▸ dvd_mul_of_dvd_left (pow_dvd_pow Polynomial.X hgt) g₀)
    intro hdvd
    have hX11 : Polynomial.X ^ (2 * v + 1) ∣ 27 * g₀ ^ 2 * Polynomial.X ^ (2 * v) := by
      have h1 : 4 * (0 : Polynomial K) ^ 3 + 27 * g ^ 2 =
          27 * g₀ ^ 2 * Polynomial.X ^ (2 * v) := by rw [hg_eq]; ring
      rw [← h1]
      exact (pow_dvd_pow Polynomial.X (by omega : 2 * v + 1 ≤ 31)).trans hdvd
    rw [pow_succ, mul_comm (Polynomial.X ^ (2 * v)) Polynomial.X] at hX11
    have hX : Polynomial.X ∣ 27 * g₀ ^ 2 :=
      (mul_dvd_mul_iff_right (pow_ne_zero (2 * v) Polynomial.X_ne_zero)).mp hX11
    exact not_X_dvd_of_coeff_zero_ne_zero (by
      rw [show (27 * g₀ ^ 2 : Polynomial K) = Polynomial.C (27 : K) * g₀ ^ 2 by
            rw [← map_ofNat Polynomial.C 27],
        Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (coeff_zero_ne_zero_of_not_X_dvd hg₀X))) hX
  by_cases hg0 : g = 0
  · subst hg0
    have hf_ndvd : ¬ Polynomial.X ^ 4 ∣ f := fun hd => hmin ⟨hd, dvd_zero _⟩
    obtain ⟨u, f₀, hf₀_ne, hf₀X, hf_eq, _⟩ := X_pow_factor_of_ne_zero hf0
    have hu : u ≤ 3 := by
      by_contra hgt; push Not at hgt
      exact hf_ndvd (hf_eq ▸ dvd_mul_of_dvd_left (pow_dvd_pow Polynomial.X hgt) f₀)
    intro hdvd
    have hX10 : Polynomial.X ^ (3 * u + 1) ∣ 4 * f₀ ^ 3 * Polynomial.X ^ (3 * u) := by
      have h1 : 4 * f ^ 3 + 27 * (0 : Polynomial K) ^ 2 =
          4 * f₀ ^ 3 * Polynomial.X ^ (3 * u) := by rw [hf_eq]; ring
      rw [← h1]
      exact (pow_dvd_pow Polynomial.X (by omega : 3 * u + 1 ≤ 31)).trans hdvd
    rw [pow_succ, mul_comm (Polynomial.X ^ (3 * u)) Polynomial.X] at hX10
    have hX : Polynomial.X ∣ 4 * f₀ ^ 3 :=
      (mul_dvd_mul_iff_right (pow_ne_zero (3 * u) Polynomial.X_ne_zero)).mp hX10
    exact not_X_dvd_of_coeff_zero_ne_zero (by
      rw [show (4 * f₀ ^ 3 : Polynomial K) = Polynomial.C (4 : K) * f₀ ^ 3 by
            rw [← map_ofNat Polynomial.C 4],
        Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 3 (coeff_zero_ne_zero_of_not_X_dvd hf₀X))) hX
  obtain ⟨u, f₀, hf₀_ne, hf₀X, hf_eq, hf_d⟩ := X_pow_factor_of_ne_zero hf0
  obtain ⟨v, g₀, hg₀_ne, hg₀X, hg_eq, hg_d⟩ := X_pow_factor_of_ne_zero hg0
  have huv_min : u ≤ 3 ∨ v ≤ 5 := by
    by_contra h; push Not at h
    exact hmin ⟨hf_eq ▸ dvd_mul_of_dvd_left (pow_dvd_pow Polynomial.X (by omega)) f₀,
      hg_eq ▸ dvd_mul_of_dvd_left (pow_dvd_pow Polynomial.X (by omega)) g₀⟩
  by_cases hlt : 3 * u < 2 * v
  · have hu : u ≤ 3 := by omega
    intro hdvd
    have hfac : 4 * f ^ 3 + 27 * g ^ 2 =
        (4 * f₀ ^ 3 + 27 * Polynomial.X ^ (2 * v - 3 * u) * g₀ ^ 2) * Polynomial.X ^ (3 * u) := by
      rw [hf_eq, hg_eq, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        show u * 3 = 3 * u by ring, show v * 2 = 2 * v by ring]
      have hpow : (Polynomial.X : Polynomial K) ^ (2 * v) =
          Polynomial.X ^ (2 * v - 3 * u) * Polynomial.X ^ (3 * u) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow]; ring
    have hX : Polynomial.X ∣ (4 * f₀ ^ 3 + 27 * Polynomial.X ^ (2 * v - 3 * u) * g₀ ^ 2) := by
      have h1 := (pow_dvd_pow Polynomial.X (by omega : 3 * u + 1 ≤ 31)).trans hdvd
      rw [hfac, pow_succ, mul_comm (Polynomial.X ^ (3 * u)) Polynomial.X] at h1
      exact (mul_dvd_mul_iff_right (pow_ne_zero (3 * u) Polynomial.X_ne_zero)).mp h1
    exact not_X_dvd_of_coeff_zero_ne_zero (by
      rw [Polynomial.coeff_add,
        show (4 * f₀ ^ 3 : Polynomial K) = Polynomial.C (4 : K) * f₀ ^ 3 by
          rw [← map_ofNat Polynomial.C 4],
        Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero,
        show (27 * Polynomial.X ^ (2 * v - 3 * u) * g₀ ^ 2 : Polynomial K) =
          Polynomial.X ^ (2 * v - 3 * u) * (27 * g₀ ^ 2) by ring,
        Polynomial.coeff_X_pow_mul', if_neg (by omega), add_zero]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 3 (coeff_zero_ne_zero_of_not_X_dvd hf₀X))) hX
  by_cases hgt : 2 * v < 3 * u
  · have hv : v ≤ 5 := by omega
    intro hdvd
    have hfac : 4 * f ^ 3 + 27 * g ^ 2 =
        (4 * Polynomial.X ^ (3 * u - 2 * v) * f₀ ^ 3 + 27 * g₀ ^ 2) * Polynomial.X ^ (2 * v) := by
      rw [hf_eq, hg_eq, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        show u * 3 = 3 * u by ring, show v * 2 = 2 * v by ring]
      have hpow : (Polynomial.X : Polynomial K) ^ (3 * u) =
          Polynomial.X ^ (3 * u - 2 * v) * Polynomial.X ^ (2 * v) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow]; ring
    have hX : Polynomial.X ∣ (4 * Polynomial.X ^ (3 * u - 2 * v) * f₀ ^ 3 + 27 * g₀ ^ 2) := by
      have h1 := (pow_dvd_pow Polynomial.X (by omega : 2 * v + 1 ≤ 31)).trans hdvd
      rw [hfac, pow_succ, mul_comm (Polynomial.X ^ (2 * v)) Polynomial.X] at h1
      exact (mul_dvd_mul_iff_right (pow_ne_zero (2 * v) Polynomial.X_ne_zero)).mp h1
    exact not_X_dvd_of_coeff_zero_ne_zero (by
      rw [Polynomial.coeff_add,
        show (4 * Polynomial.X ^ (3 * u - 2 * v) * f₀ ^ 3 : Polynomial K) =
          Polynomial.X ^ (3 * u - 2 * v) * (4 * f₀ ^ 3) by ring,
        Polynomial.coeff_X_pow_mul', if_neg (by omega), zero_add,
        show (27 * g₀ ^ 2 : Polynomial K) = Polynomial.C (27 : K) * g₀ ^ 2 by
          rw [← map_ofNat Polynomial.C 27],
        Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (coeff_zero_ne_zero_of_not_X_dvd hg₀X))) hX
  have heq : 3 * u = 2 * v := by omega
  have hcases : (u = 0 ∧ v = 0) ∨ (u = 2 ∧ v = 3) := by omega
  have hD_ne : 4 * f₀ ^ 3 + 27 * g₀ ^ 2 ≠ 0 := by
    intro hz
    apply hΔ
    rw [hf_eq, hg_eq, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    rw [show u * 3 = 2 * v by omega, show v * 2 = 2 * v by omega]
    calc 4 * (Polynomial.X ^ (2 * v) * f₀ ^ 3) + 27 * (Polynomial.X ^ (2 * v) * g₀ ^ 2)
        = Polynomial.X ^ (2 * v) * (4 * f₀ ^ 3 + 27 * g₀ ^ 2) := by ring
      _ = 0 := by rw [hz, mul_zero]
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hnb := disc_not_X_pow_bound_basic hf₀_ne hg₀_ne hf₀X hg₀X hD_ne
    intro hdvd
    have h1 : 4 * f ^ 3 + 27 * g ^ 2 = 4 * f₀ ^ 3 + 27 * g₀ ^ 2 := by
      rw [hf_eq, hg_eq]; simp
    exact hnb ((pow_dvd_pow Polynomial.X (by omega : f₀.natDegree + g₀.natDegree + 1 ≤ 31)).trans
      (h1 ▸ hdvd))
  · intro hdvd
    have hfac : 4 * f ^ 3 + 27 * g ^ 2 = Polynomial.X ^ 6 * (4 * f₀ ^ 3 + 27 * g₀ ^ 2) := by
      rw [hf_eq, hg_eq]; ring
    rw [hfac, show (31 : ℕ) = 6 + 25 by norm_num, pow_add] at hdvd
    have h25 : Polynomial.X ^ 25 ∣ 4 * f₀ ^ 3 + 27 * g₀ ^ 2 :=
      (mul_dvd_mul_iff_left (pow_ne_zero 6 Polynomial.X_ne_zero)).mp hdvd
    by_cases h1015 : f₀.natDegree = 10 ∧ g₀.natDegree = 15
    · exact disc_not_X_pow_25_dvd_of_10_15 hf₀_ne hg₀_ne hf₀X hg₀X h1015.1 h1015.2 hD_ne h25
    · have hnb := disc_not_X_pow_bound_basic hf₀_ne hg₀_ne hf₀X hg₀X hD_ne
      exact hnb ((pow_dvd_pow Polynomial.X (by omega : f₀.natDegree + g₀.natDegree + 1 ≤ 25)).trans h25)

end SharpDiscOrder

/-! ## 3. Embedding `ℚ[s, t] → ℚ(s)[t]` and unconditional `L6` (`1/60 < A / ν`) -/

section UnconditionalL6

open scoped Classical

abbrev KRat : Type := FractionRing (Polynomial ℚ)

/-- View `p(s, t) ∈ ℚ[s, t]` as a univariate polynomial in `t` over `ℚ(s)`. -/
def toKt : MvPolynomial (Fin 2) ℚ →+* Polynomial KRat :=
  MvPolynomial.eval₂Hom
    (Polynomial.C.comp ((algebraMap (Polynomial ℚ) KRat).comp Polynomial.C))
    ![Polynomial.C (algebraMap (Polynomial ℚ) KRat Polynomial.X), Polynomial.X]

/-- Extract the coefficient of `t^j` of `p(s, t)` as a polynomial in `ℚ[s]`. -/
def sliceT (p : MvPolynomial (Fin 2) ℚ) (j : ℕ) : Polynomial ℚ :=
  ∑ m ∈ p.support.filter (fun m => m 1 = j), Polynomial.monomial (m 0) (p.coeff m)

theorem sliceT_coeff (p : MvPolynomial (Fin 2) ℚ) (i j : ℕ) :
    (sliceT p j).coeff i = p.coeff (Finsupp.single 0 i + Finsupp.single 1 j) := by
  rw [sliceT, Polynomial.finset_sum_coeff]
  let m0 : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
  by_cases hm0 : m0 ∈ p.support.filter (fun m => m 1 = j)
  · rw [Finset.sum_eq_single m0]
    · rw [Polynomial.coeff_monomial, if_pos (by simp [m0])]
    · intro m hm hne
      have hm1 : m 1 = j := (Finset.mem_filter.mp hm).2
      have hmi : m 0 ≠ i := fun hi => hne (by ext k; fin_cases k <;> simp [m0, hi, hm1])
      rw [Polynomial.coeff_monomial, if_neg hmi]
    · intro hnot; exact (hnot hm0).elim
  · rw [Finset.sum_eq_zero]
    · symm
      by_contra hne
      exact hm0 (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hne, by simp [m0]⟩)
    · intro m hm
      have hm1 : m 1 = j := (Finset.mem_filter.mp hm).2
      have hmi : m 0 ≠ i := fun hi =>
        hm0 (by
          have : m = m0 := by ext k; fin_cases k <;> simp [m0, hi, hm1]
          rwa [← this])
      rw [Polynomial.coeff_monomial, if_neg hmi]

theorem sliceT_ne_zero_iff (p : MvPolynomial (Fin 2) ℚ) (j : ℕ) :
    sliceT p j ≠ 0 ↔ ∃ m ∈ p.support, m 1 = j := by
  constructor
  · intro hne
    by_contra h
    push Not at h
    apply hne
    ext i
    rw [sliceT_coeff, Polynomial.coeff_zero]
    by_contra hc
    exact h _ (MvPolynomial.mem_support_iff.mpr hc) (by simp)
  · rintro ⟨m, hm, hm1⟩ hz
    have := congrArg (fun q : Polynomial ℚ => q.coeff (m 0)) hz
    rw [sliceT_coeff, Polynomial.coeff_zero] at this
    have heq : Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 j = m := by
      ext k; fin_cases k <;> simp [hm1]
    rw [heq] at this
    exact MvPolynomial.mem_support_iff.mp hm this

theorem toKt_coeff (p : MvPolynomial (Fin 2) ℚ) (j : ℕ) :
    (toKt p).coeff j = algebraMap (Polynomial ℚ) KRat (sliceT p j) := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum, Polynomial.finset_sum_coeff, sliceT, map_sum]
  have hterm : ∀ m : Fin 2 →₀ ℕ,
      (toKt (MvPolynomial.monomial m (p.coeff m))).coeff j =
        if m 1 = j then algebraMap (Polynomial ℚ) KRat (Polynomial.monomial (m 0) (p.coeff m))
        else 0 := by
    intro m
    have hm : MvPolynomial.monomial m (p.coeff m) =
        MvPolynomial.C (p.coeff m) * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 := by
      rw [show (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ m 0 =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (m 0)) 1 by
              rw [show (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ m 0 =
                MvPolynomial.C 1 * MvPolynomial.X 0 ^ m 0 by simp,
                MvPolynomial.C_mul_X_pow_eq_monomial],
          show (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ m 1 =
            MvPolynomial.monomial (Finsupp.single (1 : Fin 2) (m 1)) 1 by
              rw [show (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ m 1 =
                MvPolynomial.C 1 * MvPolynomial.X 1 ^ m 1 by simp,
                MvPolynomial.C_mul_X_pow_eq_monomial],
          mul_assoc, MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one]
      exact congrArg (fun s => MvPolynomial.monomial s (p.coeff m)) (by ext k; fin_cases k <;> simp)
    rw [hm, map_mul, map_mul, map_pow, map_pow]
    simp only [toKt, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      ← map_pow, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h1 : m 1 = j
    · rw [if_pos h1.symm, if_pos h1, mul_one]
      rw [show Polynomial.monomial (m 0) (p.coeff m) = Polynomial.C (p.coeff m) * Polynomial.X ^ m 0 by
        exact Polynomial.C_mul_X_pow_eq_monomial.symm, map_mul, map_pow]
    · rw [if_neg (Ne.symm h1), if_neg h1, mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_filter]

theorem toKt_coeff_ne_zero_iff (p : MvPolynomial (Fin 2) ℚ) (j : ℕ) :
    (toKt p).coeff j ≠ 0 ↔ ∃ m ∈ p.support, m 1 = j := by
  rw [toKt_coeff]
  have hinj : Function.Injective (algebraMap (Polynomial ℚ) KRat) :=
    IsFractionRing.injective (Polynomial ℚ) KRat
  rw [show (algebraMap (Polynomial ℚ) KRat (sliceT p j) ≠ 0) ↔ sliceT p j ≠ 0 from
    not_congr ⟨fun h => hinj (by simpa using h), fun h => by rw [h, map_zero]⟩]
  exact sliceT_ne_zero_iff p j

theorem toKt_ne_zero {p : MvPolynomial (Fin 2) ℚ} (hp : p ≠ 0) : toKt p ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hp
  intro hz
  have hc := (toKt_coeff_ne_zero_iff p (m 1)).mpr ⟨m, hm, rfl⟩
  rw [hz, Polynomial.coeff_zero] at hc
  exact hc rfl

theorem toKt_natDegree_le_totalDegree (p : MvPolynomial (Fin 2) ℚ) :
    (toKt p).natDegree ≤ p.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  by_contra hne
  obtain ⟨m, hm, rfl⟩ := (toKt_coeff_ne_zero_iff p j).mp hne
  have hle : m 0 + m 1 ≤ p.totalDegree := by
    have h1 := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm
    have h2 : (m.sum fun _ e => e) = m 0 + m 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    exact h2 ▸ h1
  omega

/-- **Univariate consequence in `ℚ[s, t]`**: every `(4, 6)`-minimal bounded pair has a nonzero
monomial of `Δ` with `t`-degree `≤ 30`. -/
theorem exists_disc_coeff_t_le_30 {f g : MvPolynomial (Fin 2) ℚ}
    (hf_deg : f.totalDegree ≤ 12) (hg_deg : g.totalDegree ≤ 18)
    (hΔ : weierstrassDiscriminant f g ≠ 0)
    (hmin : weightedOrd ![1, 1] f ≤ ((3 : ℕ) : ℕ∞) ∨ weightedOrd ![1, 1] g ≤ ((5 : ℕ) : ℕ∞)) :
    ∃ m ∈ (weierstrassDiscriminant f g).support, m 1 ≤ 30 := by
  have hΔ_kt : 4 * (toKt f) ^ 3 + 27 * (toKt g) ^ 2 ≠ 0 := by
    have : toKt (weierstrassDiscriminant f g) = 4 * (toKt f) ^ 3 + 27 * (toKt g) ^ 2 := by
      simp [weierstrassDiscriminant, map_add, map_mul, map_pow, map_ofNat]
    rw [← this]; exact toKt_ne_zero hΔ
  have hmin_kt : ¬ (Polynomial.X ^ 4 ∣ toKt f ∧ Polynomial.X ^ 6 ∣ toKt g) := by
    rintro ⟨h4, h6⟩
    rcases hmin with hf3 | hg5
    · have hge : ((4 : ℕ) : ℕ∞) ≤ weightedOrd ![1, 1] f := by
        refine (le_weightedOrd_iff ![1, 1]).mpr fun m hm => ?_
        have hne : (toKt f).coeff (m 1) ≠ 0 := (toKt_coeff_ne_zero_iff f (m 1)).mpr ⟨m, hm, rfl⟩
        have hm1 : 4 ≤ m 1 := by
          by_contra hlt; push Not at hlt
          obtain ⟨q, hq⟩ := h4
          exact hne (by rw [hq, Polynomial.coeff_X_pow_mul', if_neg (by omega)])
        have hwt : Finsupp.weight ![1, 1] m = m 0 + m 1 := by
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]; simp
        rw [hwt, ENat.natCast_le_natCast]; omega
      have := ENat.natCast_le_natCast.mp (le_trans hge hf3); omega
    · have hge : ((6 : ℕ) : ℕ∞) ≤ weightedOrd ![1, 1] g := by
        refine (le_weightedOrd_iff ![1, 1]).mpr fun m hm => ?_
        have hne : (toKt g).coeff (m 1) ≠ 0 := (toKt_coeff_ne_zero_iff g (m 1)).mpr ⟨m, hm, rfl⟩
        have hm1 : 6 ≤ m 1 := by
          by_contra hlt; push Not at hlt
          obtain ⟨q, hq⟩ := h6
          exact hne (by rw [hq, Polynomial.coeff_X_pow_mul', if_neg (by omega)])
        have hwt : Finsupp.weight ![1, 1] m = m 0 + m 1 := by
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]; simp
        rw [hwt, ENat.natCast_le_natCast]; omega
      have := ENat.natCast_le_natCast.mp (le_trans hge hg5); omega
  have hndvd := disc_not_X_pow_31_dvd (toKt f) (toKt g)
    ((toKt_natDegree_le_totalDegree f).trans hf_deg)
    ((toKt_natDegree_le_totalDegree g).trans hg_deg)
    hΔ_kt hmin_kt
  have hex : ∃ j ≤ 30, (toKt (weierstrassDiscriminant f g)).coeff j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hndvd
    rw [show 4 * (toKt f) ^ 3 + 27 * (toKt g) ^ 2 = toKt (weierstrassDiscriminant f g) by
      simp [weierstrassDiscriminant, map_add, map_mul, map_pow, map_ofNat]]
    refine ⟨∑ j ∈ Finset.range ((toKt (weierstrassDiscriminant f g)).natDegree + 1),
      if 31 ≤ j then Polynomial.C ((toKt (weierstrassDiscriminant f g)).coeff j) *
        Polynomial.X ^ (j - 31) else 0, ?_⟩
    ext k
    rw [Polynomial.coeff_X_pow_mul', Polynomial.finset_sum_coeff]
    by_cases hk : 31 ≤ k
    · rw [if_pos hk, Finset.sum_eq_single k]
      · simp [hk]
      · intro j _ hjk
        split_ifs with hj
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
        · simp
      · intro hnot
        have hlt : (toKt (weierstrassDiscriminant f g)).natDegree < k := by
          rw [Finset.mem_range] at hnot; omega
        simp [hk, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    · rw [if_neg hk]
      exact hall k (by omega)
  obtain ⟨j, hj30, hne⟩ := hex
  obtain ⟨m, hm, hm1⟩ := (toKt_coeff_ne_zero_iff (weierstrassDiscriminant f g) j).mp hne
  exact ⟨m, hm, hm1 ▸ hj30⟩

private theorem disc_totalDegree_le_36 {f g : MvPolynomial (Fin 2) ℚ}
    (hf : f.totalDegree ≤ 12) (hg : g.totalDegree ≤ 18) :
    (weierstrassDiscriminant f g).totalDegree ≤ 36 := by
  rw [weierstrassDiscriminant]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h4 : (4 : MvPolynomial (Fin 2) ℚ).totalDegree = 0 := by
      rw [show (4 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C (4 : ℚ) by
        exact (map_ofNat MvPolynomial.C 4).symm, MvPolynomial.totalDegree_C]
    have hpow := (MvPolynomial.totalDegree_pow f 3)
    omega
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h27 : (27 : MvPolynomial (Fin 2) ℚ).totalDegree = 0 := by
      rw [show (27 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C (27 : ℚ) by
        exact (map_ofNat MvPolynomial.C 27).symm, MvPolynomial.totalDegree_C]
    have hpow := (MvPolynomial.totalDegree_pow g 2)
    omega

/-- **Universal discriminant weight bound when `c ≤ d`**: `ord_w(Δ) ≤ 30 d + 6 c`. -/
theorem weightedOrd_disc_le_30d_add_6c {f g : MvPolynomial (Fin 2) ℚ} {c d : ℕ}
    (hcd : c ≤ d) (hf : f.totalDegree ≤ 12) (hg : g.totalDegree ≤ 18)
    (hΔ : weierstrassDiscriminant f g ≠ 0)
    (hmin : weightedOrd ![1, 1] f ≤ ((3 : ℕ) : ℕ∞) ∨ weightedOrd ![1, 1] g ≤ ((5 : ℕ) : ℕ∞)) :
    weightedOrd ![c, d] (weierstrassDiscriminant f g) ≤ ((30 * d + 6 * c : ℕ) : ℕ∞) := by
  obtain ⟨m, hm, hm1⟩ := exists_disc_coeff_t_le_30 hf hg hΔ hmin
  have hle_wt := weightedOrd_le_of_coeff_ne_zero ![c, d] (MvPolynomial.mem_support_iff.mp hm)
  have hdeg36 := disc_totalDegree_le_36 hf hg
  have hsum : m 0 + m 1 ≤ 36 := by
    have h1 := (Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm).trans hdeg36
    have h2 : (m.sum fun _ e => e) = m 0 + m 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    exact h2 ▸ h1
  have hwt : Finsupp.weight ![c, d] m = m 0 * c + m 1 * d := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
    simp [smul_eq_mul]
  have hbound : m 0 * c + m 1 * d ≤ 30 * d + 6 * c := by nlinarith
  exact hle_wt.trans (ENat.natCast_le_natCast.mpr (by omega))

private theorem coeff_s0_eq (p : MvPolynomial (Fin 2) ℚ) (j : ℕ) :
    (sliceT p j).coeff 0 = p.coeff (Finsupp.single 1 j) := by
  rw [sliceT_coeff]; simp

/-- Evaluate `s = 0`: `eval0 p ∈ ℚ[t]`. -/
def evalS0 : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X]

theorem evalS0_coeff (p : MvPolynomial (Fin 2) ℚ) (j : ℕ) :
    (evalS0 p).coeff j = p.coeff (Finsupp.single 1 j) := by
  rw [MvPolynomial.as_sum p, map_sum, Polynomial.finset_sum_coeff, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : MvPolynomial.monomial m (p.coeff m) =
      MvPolynomial.C (p.coeff m) * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 := by
    rw [show (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ m 0 =
          MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (m 0)) 1 by
            rw [show (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ m 0 =
              MvPolynomial.C 1 * MvPolynomial.X 0 ^ m 0 by simp,
              MvPolynomial.C_mul_X_pow_eq_monomial],
        show (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ m 1 =
          MvPolynomial.monomial (Finsupp.single (1 : Fin 2) (m 1)) 1 by
            rw [show (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ m 1 =
              MvPolynomial.C 1 * MvPolynomial.X 1 ^ m 1 by simp,
              MvPolynomial.C_mul_X_pow_eq_monomial],
        mul_assoc, MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one]
    exact congrArg (fun s => MvPolynomial.monomial s (p.coeff m)) (by ext k; fin_cases k <;> simp)
  rw [hm, map_mul, map_mul, map_pow, map_pow]
  simp only [evalS0, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [← hm, MvPolynomial.coeff_monomial]
  by_cases h0 : m 0 = 0
  · rw [h0, pow_zero, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h1 : m 1 = j
    · have hm_eq : m = Finsupp.single 1 j := by ext k; fin_cases k <;> simp [h0, h1]
      rw [if_pos h1.symm, if_pos hm_eq, mul_one]
    · have hm_ne : m ≠ Finsupp.single 1 j := fun he => h1 (by rw [he]; simp)
      rw [if_neg (Ne.symm h1), if_neg hm_ne, mul_zero]
  · rw [zero_pow h0, mul_zero, zero_mul, Polynomial.coeff_zero]
    have hm_ne : m ≠ Finsupp.single 1 j := fun he => h0 (by rw [he]; simp)
    rw [if_neg hm_ne]

/-- Extract the coefficient of `s^i` as a polynomial in `ℚ[t]`. -/
def sliceS (p : MvPolynomial (Fin 2) ℚ) (i : ℕ) : Polynomial ℚ :=
  ∑ m ∈ p.support.filter (fun m => m 0 = i), Polynomial.monomial (m 1) (p.coeff m)

theorem sliceS_coeff (p : MvPolynomial (Fin 2) ℚ) (i j : ℕ) :
    (sliceS p i).coeff j = p.coeff (Finsupp.single 0 i + Finsupp.single 1 j) := by
  rw [sliceS, Polynomial.finset_sum_coeff]
  let m0 : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
  by_cases hm0 : m0 ∈ p.support.filter (fun m => m 0 = i)
  · rw [Finset.sum_eq_single m0]
    · rw [Polynomial.coeff_monomial, if_pos (by simp [m0])]
    · intro m hm hne
      have hm0' : m 0 = i := (Finset.mem_filter.mp hm).2
      have hmj : m 1 ≠ j := fun hj => hne (by ext k; fin_cases k <;> simp [m0, hm0', hj])
      rw [Polynomial.coeff_monomial, if_neg hmj]
    · intro hnot; exact (hnot hm0).elim
  · rw [Finset.sum_eq_zero]
    · symm; by_contra hne
      exact hm0 (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hne, by simp [m0]⟩)
    · intro m hm
      have hm0' : m 0 = i := (Finset.mem_filter.mp hm).2
      have hmj : m 1 ≠ j := fun hj =>
        hm0 (by
          have : m = m0 := by ext k; fin_cases k <;> simp [m0, hm0', hj]
          rwa [← this])
      rw [Polynomial.coeff_monomial, if_neg hmj]

private theorem coeff_mul_s_bound (p q : MvPolynomial (Fin 2) ℚ) (i j : ℕ)
    (h : (p * q).coeff (Finsupp.single 0 i + Finsupp.single 1 j) ≠ 0) :
    ∃ i₁ i₂ j₁ j₂ : ℕ, i₁ + i₂ = i ∧ j₁ + j₂ = j ∧
      p.coeff (Finsupp.single 0 i₁ + Finsupp.single 1 j₁) ≠ 0 ∧
      q.coeff (Finsupp.single 0 i₂ + Finsupp.single 1 j₂) ≠ 0 := by
  rw [MvPolynomial.coeff_mul] at h
  obtain ⟨⟨m₁, m₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hadd : m₁ + m₂ = Finsupp.single 0 i + Finsupp.single 1 j := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
  have hm1_eq : m₁ = Finsupp.single 0 (m₁ 0) + Finsupp.single 1 (m₁ 1) := by
    ext k; fin_cases k <;> simp
  have hm2_eq : m₂ = Finsupp.single 0 (m₂ 0) + Finsupp.single 1 (m₂ 1) := by
    ext k; fin_cases k <;> simp
  refine ⟨m₁ 0, m₂ 0, m₁ 1, m₂ 1, ?_, ?_, ?_, ?_⟩
  · have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hadd; simpa using this
  · have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hadd; simpa using this
  · rw [← hm1_eq]; exact (mul_ne_zero_iff.mp hne).1
  · rw [← hm2_eq]; exact (mul_ne_zero_iff.mp hne).2

private theorem exists_monomial_le_of_ord0_le (k : ℕ) {p : MvPolynomial (Fin 2) ℚ}
    (h : weightedOrd ![1, 1] p ≤ ((k : ℕ) : ℕ∞)) :
    ∃ m : Fin 2 →₀ ℕ, p.coeff m ≠ 0 ∧ m 0 + m 1 ≤ k := by
  by_contra hcon
  push Not at hcon
  have hgt : ((k + 1 : ℕ) : ℕ∞) ≤ weightedOrd ![1, 1] p := by
    refine (le_weightedOrd_iff ![1, 1]).mpr fun m hm => ?_
    have hwt : Finsupp.weight ![1, 1] m = m 0 + m 1 := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]; simp
    rw [hwt, ENat.natCast_le_natCast]
    exact hcon m (MvPolynomial.mem_support_iff.mp hm)
  have := ENat.natCast_le_natCast.mp (le_trans hgt h); omega

private theorem disc_s0_coeff_le {f g : MvPolynomial (Fin 2) ℚ} {d c ν : ℕ}
    (hΔν : weightedOrd ![c, d] (weierstrassDiscriminant f g) = (ν : ℕ∞))
    {j : ℕ} (hj : (evalS0 (weierstrassDiscriminant f g)).coeff j ≠ 0) :
    ν ≤ j * d := by
  rw [evalS0_coeff] at hj
  have hle := weightedOrd_le_of_coeff_ne_zero ![c, d] hj
  rw [hΔν] at hle
  have hwt : Finsupp.weight ![c, d] (Finsupp.single 1 j) = j * d := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
    simp [smul_eq_mul]
  rw [hwt] at hle
  exact ENat.natCast_le_natCast.mp hle

set_option maxHeartbeats 800000 in
private theorem fin_mul_bound_of_c_le_d
    {f g : MvPolynomial (Fin 2) ℚ} {a b c d M x n ν : ℕ}
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hcd : c ≤ d)
    (hf_deg : f.totalDegree ≤ 12) (hg_deg : g.totalDegree ≤ 18)
    (hΔ : weierstrassDiscriminant f g ≠ 0)
    (hmin : weightedOrd ![1, 1] f ≤ ((3 : ℕ) : ℕ∞) ∨ weightedOrd ![1, 1] g ≤ ((5 : ℕ) : ℕ∞))
    (hfx : weightedOrd ![c, d] f = (x : ℕ∞))
    (hgn : weightedOrd ![c, d] g = (n : ℕ∞))
    (hΔν : weightedOrd ![c, d] (weierstrassDiscriminant f g) = (ν : ℕ∞))
    (hM : M = min (min (2 * b) (3 * a)) (min (x + a) n))
    (hcanon : 1 ≤ wLogDisc a b c d M)
    (hνpos : 0 < ν) :
    ν < 60 * wLogDisc a b c d M := by
  set A := wLogDisc a b c d M
  have h6A : 6 * (c + d) ≤ 6 * A + M :=
    six_mul_wLogDisc_add_M_ge a b c d M hcanon
      (by rw [hM]; exact (min_le_left _ _).trans (min_le_right _ _))
      (by rw [hM]; exact (min_le_left _ _).trans (min_le_left _ _))
  have hMn : M ≤ n := by rw [hM]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hMxa : M ≤ x + a := by rw [hM]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hM2b : M ≤ 2 * b := by rw [hM]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hM3a : M ≤ 3 * a := by rw [hM]; exact (min_le_left _ _).trans (min_le_right _ _)
  have h4A : 4 * (c + d) ≤ 4 * A + x := by
    have hA_eq : A = a + b + c + d - M := rfl
    have hAle : M ≤ a + b + c + d := by
      by_contra hlt; push Not at hlt
      have : A = 0 := Nat.sub_eq_zero_of_le (le_of_lt hlt)
      omega
    omega
  have hν_global : ν ≤ 30 * d + 6 * c := by
    have := weightedOrd_disc_le_30d_add_6c hcd hf_deg hg_deg hΔ hmin
    rw [hΔν] at this; exact ENat.natCast_le_natCast.mp this
  have hle_x : ∀ (m : Fin 2 →₀ ℕ), f.coeff m ≠ 0 → x ≤ m 0 * c + m 1 * d := fun m hm => by
    have h := weightedOrd_le_of_coeff_ne_zero ![c, d] hm
    rw [hfx] at h
    have hwt : Finsupp.weight ![c, d] m = m 0 * c + m 1 * d := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
      simp [smul_eq_mul]
    rw [hwt] at h; exact ENat.natCast_le_natCast.mp h
  have hle_n : ∀ (m : Fin 2 →₀ ℕ), g.coeff m ≠ 0 → n ≤ m 0 * c + m 1 * d := fun m hm => by
    have h := weightedOrd_le_of_coeff_ne_zero ![c, d] hm
    rw [hgn] at h
    have hwt : Finsupp.weight ![c, d] m = m 0 * c + m 1 * d := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
      simp [smul_eq_mul]
    rw [hwt] at h; exact ENat.natCast_le_natCast.mp h
  have hle_ν : ∀ (m : Fin 2 →₀ ℕ), (weierstrassDiscriminant f g).coeff m ≠ 0 →
      ν ≤ m 0 * c + m 1 * d := fun m hm => by
    have h := weightedOrd_le_of_coeff_ne_zero ![c, d] hm
    rw [hΔν] at h
    have hwt : Finsupp.weight ![c, d] m = m 0 * c + m 1 * d := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
      simp [smul_eq_mul]
    rw [hwt] at h; exact ENat.natCast_le_natCast.mp h
  -- Non-cancelling cases: `3*x < 2*n` or `2*n < 3*x`
  have hdisc4 : weightedOrd ![c, d] (4 * f ^ 3 : MvPolynomial (Fin 2) ℚ) = ((3 * x : ℕ) : ℕ∞) := by
    rw [show (4 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C (4 : ℚ) from
          (map_ofNat MvPolynomial.C 4).symm,
      weightedOrd_mul_eq, weightedOrd_C_of_ne_zero _ (by norm_num), zero_add,
      weightedOrd_pow_eq, hfx]
    simp only [nsmul_eq_mul]; norm_cast
  have hdisc27 : weightedOrd ![c, d] (27 * g ^ 2 : MvPolynomial (Fin 2) ℚ) = ((2 * n : ℕ) : ℕ∞) := by
    rw [show (27 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C (27 : ℚ) from
          (map_ofNat MvPolynomial.C 27).symm,
      weightedOrd_mul_eq, weightedOrd_C_of_ne_zero _ (by norm_num), zero_add,
      weightedOrd_pow_eq, hgn]
    simp only [nsmul_eq_mul]; norm_cast
  by_cases hlt : 3 * x < 2 * n
  · have hν_eq : ν = 3 * x := by
      have hne : weightedOrd ![c, d] (4 * f ^ 3 : MvPolynomial (Fin 2) ℚ) ≠
          weightedOrd ![c, d] (27 * g ^ 2 : MvPolynomial (Fin 2) ℚ) := by
        rw [hdisc4, hdisc27]; intro h; have := ENat.natCast_inj.mp h; omega
      have h := weightedOrd_add_eq_of_ne ![c, d] hne
      rw [show (4 * f ^ 3 + 27 * g ^ 2 : MvPolynomial (Fin 2) ℚ) = weierstrassDiscriminant f g from rfl,
        hΔν, hdisc4, hdisc27, min_eq_left (ENat.natCast_le_natCast.mpr (by omega))] at h
      exact ENat.natCast_inj.mp h
    have hx_bound : 3 * x ≤ 10 * d := by
      rcases hmin with hf3 | hg5
      · have := ord0_le_three_imp_ord_le c d x hf3 hfx; rw [max_eq_right hcd] at this; omega
      · have := ord0_le_five_imp_ord_le c d n hg5 hgn; rw [max_eq_right hcd] at this; omega
    obtain ⟨E, hE⟩ : ∃ E : ℕ, E = a + b + c + d - M := ⟨_, rfl⟩
    have hAE : A = E := hE.symm
    have hsum_w : a + b + c + d = E + M := by
      have : 1 ≤ E := by rw [← hAE]; exact hcanon
      omega
    rw [hAE] at h6A ⊢
    by_cases hcase : 2 * M ≤ 3 * x <;> omega
  by_cases hgt : 2 * n < 3 * x
  · have hν_eq : ν = 2 * n := by
      have hne : weightedOrd ![c, d] (4 * f ^ 3 : MvPolynomial (Fin 2) ℚ) ≠
          weightedOrd ![c, d] (27 * g ^ 2 : MvPolynomial (Fin 2) ℚ) := by
        rw [hdisc4, hdisc27]; intro h; have := ENat.natCast_inj.mp h; omega
      have h := weightedOrd_add_eq_of_ne ![c, d] hne
      rw [show (4 * f ^ 3 + 27 * g ^ 2 : MvPolynomial (Fin 2) ℚ) = weierstrassDiscriminant f g from rfl,
        hΔν, hdisc4, hdisc27, min_eq_right (ENat.natCast_le_natCast.mpr (by omega))] at h
      exact ENat.natCast_inj.mp h
    have hn_bound : n ≤ 5 * d := by
      rcases hmin with hf3 | hg5
      · have := ord0_le_three_imp_ord_le c d x hf3 hfx; rw [max_eq_right hcd] at this; omega
      · have := ord0_le_five_imp_ord_le c d n hg5 hgn; rw [max_eq_right hcd] at this; omega
    omega
  -- Cancelling regime: `3 * x = 2 * n`!
  have hcancel : 3 * x = 2 * n := by omega
  have hs0_g : ∀ (v : ℕ), (evalS0 g).coeff v ≠ 0 →
      (∀ v' < v, (evalS0 g).coeff v' = 0) →
      (∀ u', 3 * u' ≤ 2 * v → (evalS0 f).coeff u' = 0) →
      ν ≤ 2 * v * d := by
    intro v hv hvmin hfzero
    refine disc_s0_coeff_le hΔν (j := 2 * v) ?_
    have hev : evalS0 (weierstrassDiscriminant f g) =
        4 * (evalS0 f) ^ 3 + 27 * (evalS0 g) ^ 2 := by
      simp [weierstrassDiscriminant, map_add, map_mul, map_pow, map_ofNat]
    rw [hev, Polynomial.coeff_add]
    have h4z : (4 * (evalS0 f) ^ 3).coeff (2 * v) = 0 := by
      rw [show (4 * (evalS0 f) ^ 3 : Polynomial ℚ) = Polynomial.C (4 : ℚ) * (evalS0 f) ^ 3 by
            rw [← map_ofNat Polynomial.C 4], Polynomial.coeff_C_mul]
      suffices ((evalS0 f) ^ 3).coeff (2 * v) = 0 by rw [this, mul_zero]
      rw [pow_succ, pow_two, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ⟨p1, p2⟩ hp => ?_
      rw [Polynomial.coeff_mul]
      have hp12 : p1 + p2 = 2 * v := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases h1 : 3 * p2 ≤ 2 * v
      · rw [hfzero p2 h1, mul_zero]
      · dsimp only
        have hsq : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal p1,
            (evalS0 f).coeff x.1 * (evalS0 f).coeff x.2) = 0 := by
          refine Finset.sum_eq_zero fun ⟨q1, q2⟩ hq => ?_
          have hq12 : q1 + q2 = p1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
          by_cases hq1 : 3 * q1 ≤ 2 * v
          · rw [hfzero q1 hq1, zero_mul]
          · rw [hfzero q2 (by omega), mul_zero]
        rw [hsq, zero_mul]
    have h27ne : (27 * (evalS0 g) ^ 2).coeff (2 * v) ≠ 0 := by
      rw [show (27 * (evalS0 g) ^ 2 : Polynomial ℚ) = Polynomial.C (27 : ℚ) * (evalS0 g) ^ 2 by
            rw [← map_ofNat Polynomial.C 27], Polynomial.coeff_C_mul, pow_two, Polynomial.coeff_mul]
      rw [Finset.sum_eq_single (v, v)]
      · exact mul_ne_zero (by norm_num) (mul_ne_zero hv hv)
      · intro ⟨a1, a2⟩ ha hne
        have ha12 : a1 + a2 = 2 * v := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
        by_cases h1 : a1 < v
        · rw [hvmin a1 h1, zero_mul]
        · have h2 : a2 < v := by
            by_contra hge; push Not at hge
            exact hne (by ext <;> omega)
          rw [hvmin a2 h2, mul_zero]
      · intro hnot; exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim
    rw [h4z, zero_add]; exact h27ne
  have hs0_f : ∀ (u : ℕ), (evalS0 f).coeff u ≠ 0 →
      (∀ u' < u, (evalS0 f).coeff u' = 0) →
      (∀ v', 2 * v' ≤ 3 * u → (evalS0 g).coeff v' = 0) →
      ν ≤ 3 * u * d := by
    intro u hu humin hgzero
    refine disc_s0_coeff_le hΔν (j := 3 * u) ?_
    have hev : evalS0 (weierstrassDiscriminant f g) =
        4 * (evalS0 f) ^ 3 + 27 * (evalS0 g) ^ 2 := by
      simp [weierstrassDiscriminant, map_add, map_mul, map_pow, map_ofNat]
    rw [hev, Polynomial.coeff_add]
    have h27z : (27 * (evalS0 g) ^ 2).coeff (3 * u) = 0 := by
      rw [show (27 * (evalS0 g) ^ 2 : Polynomial ℚ) = Polynomial.C (27 : ℚ) * (evalS0 g) ^ 2 by
            rw [← map_ofNat Polynomial.C 27], Polynomial.coeff_C_mul, pow_two, Polynomial.coeff_mul]
      suffices (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (3 * u),
          (evalS0 g).coeff x.1 * (evalS0 g).coeff x.2) = 0 by
        rw [this, mul_zero]
      refine Finset.sum_eq_zero fun ⟨a1, a2⟩ ha => ?_
      have ha12 : a1 + a2 = 3 * u := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
      by_cases h1 : 2 * a1 ≤ 3 * u
      · rw [hgzero a1 h1, zero_mul]
      · rw [hgzero a2 (by omega), mul_zero]
    have h4ne : (4 * (evalS0 f) ^ 3).coeff (3 * u) ≠ 0 := by
      rw [show (4 * (evalS0 f) ^ 3 : Polynomial ℚ) = Polynomial.C (4 : ℚ) * (evalS0 f) ^ 3 by
            rw [← map_ofNat Polynomial.C 4], Polynomial.coeff_C_mul,
        pow_succ, pow_two, Polynomial.coeff_mul]
      rw [Finset.sum_eq_single (2 * u, u)]
      · rw [Polynomial.coeff_mul, Finset.sum_eq_single (u, u)]
        · exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero hu hu) hu)
        · intro ⟨q1, q2⟩ hq hne
          have hq12 : q1 + q2 = 2 * u := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
          by_cases h1 : q1 < u
          · rw [humin q1 h1, zero_mul]
          · rw [humin q2 (by by_contra h; exact hne (by ext <;> omega)), mul_zero]
        · intro hnot; exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim
      · intro ⟨p1, p2⟩ hp hne
        have hp12 : p1 + p2 = 3 * u := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        by_cases hp2 : p2 < u
        · rw [humin p2 hp2, mul_zero]
        · have hp1 : p1 < 2 * u := by
            by_contra h; exact hne (by ext <;> omega)
          have hsq : ((evalS0 f) * (evalS0 f)).coeff p1 = 0 := by
            rw [Polynomial.coeff_mul]
            refine Finset.sum_eq_zero fun ⟨q1, q2⟩ hq => ?_
            have hq12 : q1 + q2 = p1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
            by_cases h1 : q1 < u
            · rw [humin q1 h1, zero_mul]
            · rw [humin q2 (by omega), mul_zero]
          rw [hsq, zero_mul]
      · intro hnot; exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim
    rw [h27z, add_zero]; exact h4ne
  have hcase_s0 : (∃ u ≤ 3, (evalS0 f).coeff u ≠ 0) ∨ (∃ v ≤ 4, (evalS0 g).coeff v ≠ 0) →
      ν < 60 * A := by
    intro hor
    by_cases hg3 : ∃ v ≤ 3, (evalS0 g).coeff v ≠ 0
    · obtain ⟨v, hv, hgv⟩ := hg3
      rw [evalS0_coeff] at hgv
      have := hle_n (Finsupp.single 1 v) hgv; simp at this; nlinarith
    · push Not at hg3
      by_cases hf2 : ∃ u ≤ 2, (evalS0 f).coeff u ≠ 0
      · obtain ⟨u, hu, hfu⟩ := hf2
        have hex_f : ∃ k : ℕ, (evalS0 f).coeff k ≠ 0 := ⟨u, hfu⟩
        let u0 := Nat.find hex_f
        have hu0_spec : (evalS0 f).coeff u0 ≠ 0 := Nat.find_spec hex_f
        have hu0_le : u0 ≤ 2 := (Nat.find_min' hex_f hfu).trans hu
        have humin : ∀ u' < u0, (evalS0 f).coeff u' = 0 := fun u' hu' => by
          by_contra h; exact Nat.find_min hex_f hu' h
        have hν6 : ν ≤ 6 * d :=
          (hs0_f u0 hu0_spec humin (fun v' hv' => hg3 v' (by omega))).trans (by nlinarith)
        rw [evalS0_coeff] at hu0_spec
        have hx2 := hle_x (Finsupp.single 1 u0) hu0_spec; simp at hx2
        have h2d : u0 * d ≤ 2 * d := Nat.mul_le_mul_right d hu0_le
        omega
      · push Not at hf2
        by_cases hg4 : (evalS0 g).coeff 4 ≠ 0
        · have hν8 : ν ≤ 8 * d :=
            (hs0_g 4 hg4 (fun v' hv' => hg3 v' (by omega))
              (fun u' hu' => hf2 u' (by omega))).trans (by norm_num)
          rw [evalS0_coeff] at hg4
          have hn4 := hle_n (Finsupp.single 1 4) hg4; simp at hn4; omega
        · push Not at hg4
          have hf3 : (evalS0 f).coeff 3 ≠ 0 := by
            rcases hor with ⟨u, hu, hfu⟩ | ⟨v, hv, hgv⟩
            · by_cases h3 : u = 3
              · rwa [← h3]
              · exact absurd hfu (by rw [hf2 u (by omega)]; exact not_not.mpr rfl)
            · by_cases h4 : v = 4
              · exact absurd (h4 ▸ hgv) (by rw [hg4]; exact not_not.mpr rfl)
              · exact absurd hgv (by rw [hg3 v (by omega)]; exact not_not.mpr rfl)
          have hν9 : ν ≤ 9 * d :=
            (hs0_f 3 hf3 (fun u' hu' => hf2 u' (by omega)) (fun v' hv' => by
              by_cases h4 : v' = 4
              · rw [h4]; exact hg4
              · exact hg3 v' (by omega))).trans (by norm_num)
          rw [evalS0_coeff] at hf3
          have hx3 := hle_x (Finsupp.single 1 3) hf3; simp at hx3; omega
  -- Now finish ALL monomials of `f` (`i + j ≤ 3`) and `g` (`i + j ≤ 5`)!
  rcases hmin with hf3 | hg5
  · obtain ⟨m, hm, hsum⟩ := exists_monomial_le_of_ord0_le 3 hf3
    have hxm := hle_x m hm
    by_cases hj2 : m 1 ≤ 2
    · nlinarith
    · have hj3 : m 1 = 3 := by omega
      have hi0 : m 0 = 0 := by omega
      have hmeq : m = Finsupp.single 1 3 := by ext k; fin_cases k <;> simp [hi0, hj3]
      exact hcase_s0 (Or.inl ⟨3, le_rfl, by rw [evalS0_coeff, ← hmeq]; exact hm⟩)
  · obtain ⟨m, hm, hsum⟩ := exists_monomial_le_of_ord0_le 5 hg5
    have hnm := hle_n m hm
    by_cases hj3 : m 1 ≤ 3
    · nlinarith
    by_cases hj0 : m 0 = 0 ∧ m 1 = 4
    · have hmeq : m = Finsupp.single 1 4 := by ext k; fin_cases k <;> simp [hj0.1, hj0.2]
      exact hcase_s0 (Or.inr ⟨4, le_rfl, by rw [evalS0_coeff, ← hmeq]; exact hm⟩)
    by_cases h5 : m 0 = 0 ∧ m 1 = 5
    · -- `t⁵` in `g`: either `ord_t(f₀) ≤ 3` or `ord_t(g₀) ≤ 4` (done by `hcase_s0`),
      -- or `ord_t(Δ₀) = 10` ⇒ `ν ≤ 10 d` and `n ≤ 5 d` ⇒ `60 A ≥ 60 c + 10 d > 10 d ≥ ν`!
      by_cases hs0 : (∃ u ≤ 3, (evalS0 f).coeff u ≠ 0) ∨ (∃ v ≤ 4, (evalS0 g).coeff v ≠ 0)
      · exact hcase_s0 hs0
      · push Not at hs0
        have hmeq : m = Finsupp.single 1 5 := by ext k; fin_cases k <;> simp [h5.1, h5.2]
        have hg5_ne : (evalS0 g).coeff 5 ≠ 0 := by rw [evalS0_coeff, ← hmeq]; exact hm
        have hν10 : ν ≤ 10 * d :=
          (hs0_g 5 hg5_ne (fun v' hv' => hs0.2 v' (by omega))
            (fun u' hu' => hs0.1 u' (by omega))).trans (by norm_num)
        have hn5 : n ≤ 5 * d := by simpa [h5.1, h5.2] using hnm
        omega
    · -- Remaining unique monomial: `m = (1, 4)` (`s t⁴` in `g`)!
      have hi1 : m 0 = 1 := by omega
      have hj4 : m 1 = 4 := by omega
      by_cases hs0 : (∃ u ≤ 3, (evalS0 f).coeff u ≠ 0) ∨ (∃ v ≤ 4, (evalS0 g).coeff v ≠ 0)
      · exact hcase_s0 hs0
      · push Not at hs0
        -- Check `f` has no `(1, ≤ 2)` or `(2, 0)` and `g` has no `(2, ≤ 3)`, else `ω` wins directly!
        by_cases hf12 : ∃ j ≤ 2, f.coeff (Finsupp.single 0 1 + Finsupp.single 1 j) ≠ 0
        · obtain ⟨j, hj, hfj⟩ := hf12
          have hxj := hle_x _ hfj; simp at hxj
          have hjd : j * d ≤ 2 * d := Nat.mul_le_mul_right d hj
          omega
        by_cases hf20 : f.coeff (Finsupp.single 0 2) ≠ 0
        · have hx2 := hle_x _ hf20; simp at hx2
          omega
        by_cases hg23 : ∃ j ≤ 3, g.coeff (Finsupp.single 0 2 + Finsupp.single 1 j) ≠ 0
        · obtain ⟨j, hj, hgj⟩ := hg23
          have hnj := hle_n _ hgj; simp at hnj
          have hjd : j * d ≤ 3 * d := Nat.mul_le_mul_right d hj
          omega
        push Not at hf12 hf20 hg23
        -- Let `u := min { j ≤ 4 | g.coeff (1, j) ≠ 0 }`; then `Δ.coeff (2, 2*u) = 27 * (g.coeff (1, u))² ≠ 0`!
        have hm_eq : m = Finsupp.single 0 1 + Finsupp.single 1 4 := by
          ext k; fin_cases k <;> simp [hi1, hj4]
        have hg14 : (sliceS g 1).coeff 4 ≠ 0 := by rw [sliceS_coeff, ← hm_eq]; exact hm
        have hex_g : ∃ k : ℕ, (sliceS g 1).coeff k ≠ 0 := ⟨4, hg14⟩
        let u := Nat.find hex_g
        have hu_ne : (sliceS g 1).coeff u ≠ 0 := Nat.find_spec hex_g
        have hu_le : u ≤ 4 := Nat.find_min' hex_g hg14
        have hu_min : ∀ j < u, (sliceS g 1).coeff j = 0 := fun j hj => by
          by_contra h; exact Nat.find_min hex_g hj h
        have hΔ2u : (weierstrassDiscriminant f g).coeff
            (Finsupp.single 0 2 + Finsupp.single 1 (2 * u)) ≠ 0 := by
          rw [weierstrassDiscriminant, MvPolynomial.coeff_add]
          have hf_zero : (4 * f ^ 3).coeff (Finsupp.single 0 2 + Finsupp.single 1 (2 * u)) = 0 := by
            rw [show (4 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C (4 : ℚ) from
                  (map_ofNat MvPolynomial.C 4).symm, MvPolynomial.coeff_C_mul]
            suffices (f ^ 3).coeff (Finsupp.single 0 2 + Finsupp.single 1 (2 * u)) = 0 by
              rw [this, mul_zero]
            by_contra hne
            rw [pow_succ, pow_two] at hne
            obtain ⟨i1, i2, j1, j2, hi12, hj12, h12, h2⟩ := coeff_mul_s_bound _ _ 2 (2 * u) hne
            obtain ⟨a1, a2, b1, b2, ha12, hb12, ha1, ha2⟩ := coeff_mul_s_bound _ _ i1 j1 h12
            have hf_s0 : ∀ b ≤ 3, f.coeff (Finsupp.single 0 0 + Finsupp.single 1 b) = 0 := by
              intro b hb; simpa [evalS0_coeff] using hs0.1 b hb
            have hf_s1 : ∀ b ≤ 2, f.coeff (Finsupp.single 0 1 + Finsupp.single 1 b) = 0 := hf12
            have hf_s2 : f.coeff (Finsupp.single 0 2 + Finsupp.single 1 0) = 0 := by simpa using hf20
            have hb1_ge : (a1 = 0 → 4 ≤ b1) ∧ (a1 = 1 → 3 ≤ b1) ∧ (a1 = 2 → 1 ≤ b1) :=
              ⟨fun h => by by_contra hlt; exact ha1 (by rw [h]; exact hf_s0 b1 (by omega)),
               fun h => by by_contra hlt; exact ha1 (by rw [h]; exact hf_s1 b1 (by omega)),
               fun h => by by_contra hlt; exact ha1 (by rw [h, show b1 = 0 by omega]; exact hf_s2)⟩
            have hb2_ge : (a2 = 0 → 4 ≤ b2) ∧ (a2 = 1 → 3 ≤ b2) ∧ (a2 = 2 → 1 ≤ b2) :=
              ⟨fun h => by by_contra hlt; exact ha2 (by rw [h]; exact hf_s0 b2 (by omega)),
               fun h => by by_contra hlt; exact ha2 (by rw [h]; exact hf_s1 b2 (by omega)),
               fun h => by by_contra hlt; exact ha2 (by rw [h, show b2 = 0 by omega]; exact hf_s2)⟩
            have hj2_ge : (i2 = 0 → 4 ≤ j2) ∧ (i2 = 1 → 3 ≤ j2) ∧ (i2 = 2 → 1 ≤ j2) :=
              ⟨fun h => by by_contra hlt; exact h2 (by rw [h]; exact hf_s0 j2 (by omega)),
               fun h => by by_contra hlt; exact h2 (by rw [h]; exact hf_s1 j2 (by omega)),
               fun h => by by_contra hlt; exact h2 (by rw [h, show j2 = 0 by omega]; exact hf_s2)⟩
            omega
          have hg_ne : (27 * g ^ 2).coeff (Finsupp.single 0 2 + Finsupp.single 1 (2 * u)) ≠ 0 := by
            rw [show (27 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C (27 : ℚ) from
                  (map_ofNat MvPolynomial.C 27).symm, MvPolynomial.coeff_C_mul, pow_two,
              MvPolynomial.coeff_mul]
            let target := (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 u,
              Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 u)
            rw [Finset.sum_eq_single target]
            · rw [← sliceS_coeff g 1 u]
              exact mul_ne_zero (by norm_num) (mul_ne_zero hu_ne hu_ne)
            · intro ⟨p1, p2⟩ hp hne
              have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
              have hi_sum : p1 0 + p2 0 = 2 := by
                have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hadd
                rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply] at h0
                simpa using h0
              have hj_sum : p1 1 + p2 1 = 2 * u := by
                have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hadd
                rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply] at h1
                simpa using h1
              have hp1_eq : p1 = Finsupp.single 0 (p1 0) + Finsupp.single 1 (p1 1) := by
                ext k; fin_cases k <;> simp
              have hp2_eq : p2 = Finsupp.single 0 (p2 0) + Finsupp.single 1 (p2 1) := by
                ext k; fin_cases k <;> simp
              have h0_zero : ∀ b ≤ 4, g.coeff (Finsupp.single 0 0 + Finsupp.single 1 b) = 0 := by
                intro b hb; simpa [evalS0_coeff] using hs0.2 b hb
              by_cases hp10 : p1 0 = 0
              · by_cases h1 : p1 1 ≤ 4
                · rw [hp1_eq, hp10, h0_zero (p1 1) h1, zero_mul]
                · rw [hp2_eq, show p2 0 = 2 by omega, hg23 (p2 1) (by omega), mul_zero]
              by_cases hp10_2 : p1 0 = 2
              · by_cases h1 : p1 1 ≤ 3
                · rw [hp1_eq, hp10_2, hg23 (p1 1) h1, zero_mul]
                · rw [hp2_eq, show p2 0 = 0 by omega, h0_zero (p2 1) (by omega), mul_zero]
              · have h11 : p1 0 = 1 ∧ p2 0 = 1 := by omega
                have hj_ne : p1 1 ≠ u ∨ p2 1 ≠ u := by
                  by_contra h; push Not at h
                  exact hne (Prod.ext
                    (by ext k; fin_cases k <;> simp [target, h11.1, h.1])
                    (by ext k; fin_cases k <;> simp [target, h11.2, h.2]))
                rcases hj_ne with h1 | h2
                · by_cases hlt' : p1 1 < u
                  · rw [hp1_eq, h11.1, ← sliceS_coeff, hu_min _ hlt', zero_mul]
                  · rw [hp2_eq, h11.2, ← sliceS_coeff, hu_min _ (by omega), mul_zero]
                · by_cases hlt' : p2 1 < u
                  · rw [hp2_eq, h11.2, ← sliceS_coeff, hu_min _ hlt', mul_zero]
                  · rw [hp1_eq, h11.1, ← sliceS_coeff, hu_min _ (by omega), zero_mul]
            · intro hnot
              exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by ext k; fin_cases k <;> simp [target]; omega))).elim
          rw [hf_zero, zero_add]; exact hg_ne
        have hν_le := hle_ν _ hΔ2u
        simp at hν_le
        have hn14 : n ≤ c + 4 * d := by simpa [hi1, hj4] using hnm
        have hud : 2 * u * d ≤ 8 * d := Nat.mul_le_mul_right d (by omega)
        omega

/-- Swap variables `s ↔ t` in `ℚ[s, t]`. -/
private def swapST : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)

private theorem swapST_totalDegree (p : MvPolynomial (Fin 2) ℚ) :
    (swapST p).totalDegree = p.totalDegree := by
  have hle : ∀ q : MvPolynomial (Fin 2) ℚ, (swapST q).totalDegree ≤ q.totalDegree := fun q => by
    have := MvPolynomial.totalDegree_rename_le (Equiv.swap (0 : Fin 2) 1) q
    exact this
  refine le_antisymm (hle p) ?_
  have hinv : swapST (swapST p) = p := by
    induction p using MvPolynomial.induction_on with
    | C r => simp [swapST]
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul_X a i iha =>
      have hX : ∀ j : Fin 2, swapST (MvPolynomial.X j) = MvPolynomial.X (Equiv.swap (0 : Fin 2) 1 j) :=
        fun j => by simp [swapST]
      calc swapST (swapST (a * MvPolynomial.X i))
          = swapST (swapST a * MvPolynomial.X (Equiv.swap (0 : Fin 2) 1 i)) := by
              rw [map_mul, hX]
        _ = swapST (swapST a) * MvPolynomial.X (Equiv.swap (0 : Fin 2) 1 (Equiv.swap 0 1 i)) := by
              rw [map_mul, hX]
        _ = a * MvPolynomial.X i := by rw [iha, Equiv.swap_apply_self]
  have h := hle (swapST p); rwa [hinv] at h

private theorem weightedOrd_swapST (c d : ℕ) (p : MvPolynomial (Fin 2) ℚ) :
    weightedOrd ![d, c] (swapST p) = weightedOrd ![c, d] p := by
  have hcoeff : ∀ m : Fin 2 →₀ ℕ,
      (swapST p).coeff (Finsupp.mapDomain (Equiv.swap 0 1) m) = p.coeff m := fun m => by
    change (MvPolynomial.rename (Equiv.swap 0 1) p).coeff _ = _
    exact MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap 0 1).injective p m
  have hwt : ∀ m : Fin 2 →₀ ℕ,
      Finsupp.weight ![d, c] (Finsupp.mapDomain (Equiv.swap 0 1) m) =
        Finsupp.weight ![c, d] m := fun m => by
    rw [Finsupp.weight_apply, Finsupp.weight_apply,
      Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp),
      Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m 0 = m 1 := by
      simpa using Finsupp.mapDomain_apply (Equiv.swap (0 : Fin 2) 1).injective m 1
    have h1 : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m 1 = m 0 := by
      simpa using Finsupp.mapDomain_apply (Equiv.swap (0 : Fin 2) 1).injective m 0
    simp [h0, h1, smul_eq_mul, add_comm]
  apply le_antisymm
  · refine (le_weightedOrd_iff ![c, d]).mpr fun m hm => ?_
    have hmem : Finsupp.mapDomain (Equiv.swap 0 1) m ∈ (swapST p).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact MvPolynomial.mem_support_iff.mp hm)
    rw [← hwt m]
    exact weightedOrd_le_of_coeff_ne_zero ![d, c] (MvPolynomial.mem_support_iff.mp hmem)
  · refine (le_weightedOrd_iff ![d, c]).mpr fun m hm => ?_
    let m' := Finsupp.mapDomain (Equiv.swap 0 1) m
    have hinv : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m' = m := by
      rw [show m' = Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m from rfl,
        ← Finsupp.mapDomain_comp, (show (Equiv.swap (0 : Fin 2) 1) ∘ (Equiv.swap 0 1) = id by funext x; exact Equiv.swap_apply_self 0 1 x), Finsupp.mapDomain_id]
    have hmem : m' ∈ p.support :=
      MvPolynomial.mem_support_iff.mpr (by
        have := hcoeff m'
        rw [hinv] at this
        exact this ▸ MvPolynomial.mem_support_iff.mp hm)
    have h := weightedOrd_le_of_coeff_ne_zero ![c, d] (MvPolynomial.mem_support_iff.mp hmem)
    rwa [← hwt m', hinv] at h

/-- **L6 (Unconditional `δ₃(ℙ²) > 1/60`)**: for **every** bounded `(4, 6)`-minimal Weierstrass
model `(f, g) ∈ ℚ[s, t]²` (`deg f ≤ 12`, `deg g ≤ 18`, `Δ ≠ 0`, `ord₀ f ≤ 3 ∨ ord₀ g ≤ 5`) and
**every** integral weight `(a, b, c, d)` with `1 ≤ c`, `1 ≤ d`, `1 ≤ A := wLogDisc a b c d M`,
and `0 < ν := (ord_w Δ).toNat` — with **no non-cancellation hypothesis** — we have:

    (1 / 60 : ℚ) < A / ν. -/
theorem delta3_L6_unconditional (f g : MvPolynomial (Fin 2) ℚ) (a b c d : ℕ)
    (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hf_deg : f.totalDegree ≤ 12) (hg_deg : g.totalDegree ≤ 18)
    (hΔ : weierstrassDiscriminant f g ≠ 0)
    (hmin : weightedOrd ![1, 1] f ≤ ((3 : ℕ) : ℕ∞) ∨ weightedOrd ![1, 1] g ≤ ((5 : ℕ) : ℕ∞))
    (hcanon : 1 ≤ wLogDisc a b c d
      (min (min (2 * b) (3 * a))
        (min ((weightedOrd ![c, d] f).toNat + a) (weightedOrd ![c, d] g).toNat)))
    (hνpos : 0 < (weightedOrd ![c, d] (weierstrassDiscriminant f g)).toNat) :
    (1 / 60 : ℚ) <
      (wLogDisc a b c d
        (min (min (2 * b) (3 * a))
          (min ((weightedOrd ![c, d] f).toNat + a) (weightedOrd ![c, d] g).toNat)) : ℚ) /
      ((weightedOrd ![c, d] (weierstrassDiscriminant f g)).toNat : ℚ) := by
  set ν := (weightedOrd ![c, d] (weierstrassDiscriminant f g)).toNat
  have hΔν : weightedOrd ![c, d] (weierstrassDiscriminant f g) = (ν : ℕ∞) := by
    have hne_top : weightedOrd ![c, d] (weierstrassDiscriminant f g) ≠ ⊤ :=
      fun ht => hΔ ((weightedOrd_eq_top_iff ![c, d] _).mp ht)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
    rw [show ν = k by dsimp [ν]; rw [← hk]; simp, ← hk]
  suffices hlt : ν < 60 * wLogDisc a b c d
      (min (min (2 * b) (3 * a))
        (min ((weightedOrd ![c, d] f).toNat + a) (weightedOrd ![c, d] g).toNat)) by
    have hνq : (0 : ℚ) < (ν : ℚ) := by exact_mod_cast hνpos
    rw [lt_div_iff₀ hνq]
    have hltq : (ν : ℚ) < 60 * (wLogDisc a b c d
        (min (min (2 * b) (3 * a))
          (min ((weightedOrd ![c, d] f).toNat + a) (weightedOrd ![c, d] g).toNat)) : ℚ) := by
      exact_mod_cast hlt
    linarith
  by_cases hf0 : f = 0
  · subst hf0
    have hg0 : g ≠ 0 := fun hz => hΔ (by simp [weierstrassDiscriminant, hz])
    set n := (weightedOrd ![c, d] g).toNat
    have hgn : weightedOrd ![c, d] g = (n : ℕ∞) := by
      have hnt : weightedOrd ![c, d] g ≠ ⊤ := fun ht => hg0 ((weightedOrd_eq_top_iff ![c, d] _).mp ht)
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hnt
      rw [show n = k by dsimp [n]; rw [← hk]; simp, ← hk]
    have hg5 : weightedOrd ![1, 1] g ≤ ((5 : ℕ) : ℕ∞) := by
      rcases hmin with hf3 | hg5
      · rw [weightedOrd_zero] at hf3; simp at hf3
      · exact hg5
    have hΔ_eq : weierstrassDiscriminant (0 : MvPolynomial (Fin 2) ℚ) g = 27 * g ^ 2 := by
      rw [weierstrassDiscriminant]; ring
    have hν_eq : ν = 2 * n := by
      have h := hΔν
      rw [hΔ_eq, show (27 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C (27 : ℚ) from
            (map_ofNat MvPolynomial.C 27).symm,
        weightedOrd_mul_eq, weightedOrd_C_of_ne_zero _ (by norm_num), zero_add,
        weightedOrd_pow_eq, hgn] at h
      simp only [nsmul_eq_mul] at h
      exact ENat.natCast_inj.mp (by exact_mod_cast h.symm)
    have hM_le : min (min (2 * b) (3 * a)) (min ((weightedOrd ![c, d] (0 : MvPolynomial (Fin 2) ℚ)).toNat + a) n) ≤ n :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h6A := six_mul_wLogDisc_add_M_ge a b c d _ hcanon
      ((min_le_left _ _).trans (min_le_right _ _))
      ((min_le_left _ _).trans (min_le_left _ _))
    have hn_le : n ≤ 5 * max c d := ord0_le_five_imp_ord_le c d n hg5 hgn
    have hmax : max c d + min c d = c + d := by rcases le_total c d with h | h <;> simp [h] <;> omega
    have hmin1 : 1 ≤ min c d := le_min hc hd
    omega
  by_cases hg0 : g = 0
  · subst hg0
    set x := (weightedOrd ![c, d] f).toNat
    have hfx : weightedOrd ![c, d] f = (x : ℕ∞) := by
      have hnt : weightedOrd ![c, d] f ≠ ⊤ := fun ht => hf0 ((weightedOrd_eq_top_iff ![c, d] _).mp ht)
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hnt
      rw [show x = k by dsimp [x]; rw [← hk]; simp, ← hk]
    have hf3 : weightedOrd ![1, 1] f ≤ ((3 : ℕ) : ℕ∞) := by
      rcases hmin with hf3 | hg5
      · exact hf3
      · rw [weightedOrd_zero] at hg5; simp at hg5
    have hΔ_eq : weierstrassDiscriminant f (0 : MvPolynomial (Fin 2) ℚ) = 4 * f ^ 3 := by
      rw [weierstrassDiscriminant]; ring
    have hν_eq : ν = 3 * x := by
      have h := hΔν
      rw [hΔ_eq, show (4 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C (4 : ℚ) from
            (map_ofNat MvPolynomial.C 4).symm,
        weightedOrd_mul_eq, weightedOrd_C_of_ne_zero _ (by norm_num), zero_add,
        weightedOrd_pow_eq, hfx] at h
      simp only [nsmul_eq_mul] at h
      exact ENat.natCast_inj.mp (by exact_mod_cast h.symm)
    have hM_le : min (min (2 * b) (3 * a)) (min (x + a) (weightedOrd ![c, d] (0 : MvPolynomial (Fin 2) ℚ)).toNat) ≤ x + a :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h6A := six_mul_wLogDisc_add_M_ge a b c d _ hcanon
      ((min_le_left _ _).trans (min_le_right _ _))
      ((min_le_left _ _).trans (min_le_left _ _))
    have hx_le : x ≤ 3 * max c d := ord0_le_three_imp_ord_le c d x hf3 hfx
    have hmax : max c d + min c d = c + d := by rcases le_total c d with h | h <;> simp [h] <;> omega
    have hmin1 : 1 ≤ min c d := le_min hc hd
    set M := min (min (2 * b) (3 * a)) (min (x + a) (weightedOrd ![c, d] (0 : MvPolynomial (Fin 2) ℚ)).toNat)
    obtain ⟨E, hE⟩ : ∃ E : ℕ, E = a + b + c + d - M := ⟨_, rfl⟩
    have hAE : wLogDisc a b c d M = E := hE.symm
    have hsum_w : a + b + c + d = E + M := by
      have : 1 ≤ E := by rw [← hAE]; exact hcanon
      omega
    have hM2b : M ≤ 2 * b := (min_le_left _ _).trans (min_le_left _ _)
    rw [hAE] at h6A ⊢
    by_cases hcase : 2 * M ≤ 3 * x <;> omega
  set x := (weightedOrd ![c, d] f).toNat
  set n := (weightedOrd ![c, d] g).toNat
  have hfx : weightedOrd ![c, d] f = (x : ℕ∞) := by
    have hnt : weightedOrd ![c, d] f ≠ ⊤ := fun ht => hf0 ((weightedOrd_eq_top_iff ![c, d] _).mp ht)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hnt
    rw [show x = k by dsimp [x]; rw [← hk]; simp, ← hk]
  have hgn : weightedOrd ![c, d] g = (n : ℕ∞) := by
    have hnt : weightedOrd ![c, d] g ≠ ⊤ := fun ht => hg0 ((weightedOrd_eq_top_iff ![c, d] _).mp ht)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hnt
    rw [show n = k by dsimp [n]; rw [← hk]; simp, ← hk]
  rcases le_total c d with hcd | hdc
  · exact fin_mul_bound_of_c_le_d hc hd hcd hf_deg hg_deg hΔ hmin hfx hgn hΔν rfl hcanon hνpos
  · have hΔ_swap : weierstrassDiscriminant (swapST f) (swapST g) =
        swapST (weierstrassDiscriminant f g) := by
      simp [weierstrassDiscriminant, map_add, map_mul, map_pow, map_ofNat]
    have hΔ_s_ne : weierstrassDiscriminant (swapST f) (swapST g) ≠ 0 := by
      rw [hΔ_swap]; intro hz; exact hΔ (swapST.injective (by simpa using hz))
    have hmin_s : weightedOrd ![1, 1] (swapST f) ≤ ((3 : ℕ) : ℕ∞) ∨
        weightedOrd ![1, 1] (swapST g) ≤ ((5 : ℕ) : ℕ∞) := by
      rwa [weightedOrd_swapST 1 1 f, weightedOrd_swapST 1 1 g]
    have hcanon_s : 1 ≤ wLogDisc a b d c (min (min (2 * b) (3 * a)) (min (x + a) n)) := by
      simpa [wLogDisc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcanon
    have hres := fin_mul_bound_of_c_le_d hd hc hdc
      (by rwa [swapST_totalDegree]) (by rwa [swapST_totalDegree]) hΔ_s_ne hmin_s
      (by rwa [weightedOrd_swapST c d f]) (by rwa [weightedOrd_swapST c d g])
      (by rw [hΔ_swap, weightedOrd_swapST c d]; exact hΔν) rfl hcanon_s hνpos
    simpa [wLogDisc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

/-- **Exact strict infimum `δ₃(ℙ²) = 1/60`** over the entire bounded `(4, 6)`-minimal class
(including all cancelling pairs): every bounded `(4, 6)`-minimal pair and weight has
`A / ν > 1/60`, and the local family `(0, t⁵)` approaches `1/60` arbitrarily closely. -/
theorem delta3_exact_infimum :
    (∀ (f g : MvPolynomial (Fin 2) ℚ) (a b c d : ℕ),
      1 ≤ c → 1 ≤ d → f.totalDegree ≤ 12 → g.totalDegree ≤ 18 →
      weierstrassDiscriminant f g ≠ 0 →
      (weightedOrd ![1, 1] f ≤ ((3 : ℕ) : ℕ∞) ∨ weightedOrd ![1, 1] g ≤ ((5 : ℕ) : ℕ∞)) →
      1 ≤ wLogDisc a b c d
        (min (min (2 * b) (3 * a))
          (min ((weightedOrd ![c, d] f).toNat + a) (weightedOrd ![c, d] g).toNat)) →
      0 < (weightedOrd ![c, d] (weierstrassDiscriminant f g)).toNat →
      (1 / 60 : ℚ) <
        (wLogDisc a b c d
          (min (min (2 * b) (3 * a))
            (min ((weightedOrd ![c, d] f).toNat + a) (weightedOrd ![c, d] g).toNat)) : ℚ) /
        ((weightedOrd ![c, d] (weierstrassDiscriminant f g)).toNat : ℚ)) ∧
    (∀ ε : ℚ, 0 < ε → ∃ j : ℕ, 0 < j ∧
      (wLogDisc (10 * j) (15 * j) 1 (6 * j)
          (min (min (2 * (15 * j)) (3 * (10 * j))) (5 * (6 * j))) : ℚ) /
        ((60 * j : ℕ) : ℚ) < (1 / 60 : ℚ) + ε) := by
  refine ⟨fun f g a b c d hc hd hf hg hΔ hmin hcanon hνpos =>
    delta3_L6_unconditional f g a b c d hc hd hf hg hΔ hmin hcanon hνpos,
    fun ε hε => ?_⟩
  obtain ⟨j, hj, hlt⟩ := delta3_witness_limit ε hε
  exact ⟨j, hj, by rwa [delta3_witness_ratio j]⟩

end UnconditionalL6

end BirkarProblem6.StringTheory.Cy3Delta3L6


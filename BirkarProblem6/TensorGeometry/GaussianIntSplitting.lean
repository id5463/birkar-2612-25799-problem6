import Mathlib
import BirkarProblem6.TensorGeometry.HMTCNumberFieldInstances

/-!
# Prime-ideal splitting and residue-field-weighted product formula in `ℤ[i]`

This module closes the `ℤ[i]` prime-ideal / splitting boundary noted in `docs/FutureWork.md` and
`HMTCNumberFieldInstances.lean`:

1. **Norm bridge:** `gaussianIntNorm_eq_normSq` identifies `GaussianInt.norm ⟨a, b⟩` with
   `HMTCNumberFieldInstances.gaussianNormSq a b = a² + b²`, and `gaussianInt_prime_of_norm_prime`
   proves that every Gaussian integer of rational-prime norm is prime in `ℤ[i]`.
2. **Ramification of `2`:** `gaussian_two_ramified` proves `2 = -i * (1 + i)²` with `1 + i` prime,
   `N(1 + i) = 2`, and `Ideal.span {2} = Ideal.span {1 + i} ^ 2`.
3. **Splitting of `p ≡ 1 [MOD 4]`:** `gaussian_split_of_mod_four_eq_one` proves (via Mathlib's
   `Nat.Prime.sq_add_sq`) that `p = π * π̄` with `π = a + bi`, `π̄ = a - bi` **non-associate**
   Gaussian primes of norm `p`, `Ideal.span {p} = Ideal.span {π} * Ideal.span {π̄}`, and
   `Ideal.span {π} ≠ Ideal.span {π̄}`.
4. **Inertia of `p ≡ 3 [MOD 4]`:** `gaussian_inert_of_mod_four_eq_three` proves that `(p : ℤ[i])`
   is prime in `ℤ[i]` of norm `p²` (residue degree `f = 2`).
5. **Residue-field-weighted Gaussian-prime product formula:**
   `gaussian_prime_product_formula` proves that for every nonzero `α : GaussianInt`,
   `∑ π ∈ (normalizedFactors α).toFinset, (normalizedFactors α).count π * log N(π) = log N(α)`,
   and `gaussian_prime_product_eq_norm_formula` proves exact equality with
   `HMTCNumberFieldInstances.gaussian_norm_product_formula` (the sum over rational primes `p ∣ N(α)`).
-/

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace BirkarProblem6.TensorGeometry

/-! ## 1. Norm bridge and primality criterion -/

/-- Squared norm of a Gaussian integer as a natural number. -/
def gaussianIntNormNat (α : GaussianInt) : ℕ := α.norm.natAbs

theorem gaussianIntNorm_eq_normSq (a b : ℤ) :
    (⟨a, b⟩ : GaussianInt).norm = (a ^ 2 + b ^ 2 : ℤ) := by
  rw [Zsqrtd.norm_def]
  ring

theorem gaussianIntNorm_nonneg (α : GaussianInt) : 0 ≤ α.norm := by
  rw [Zsqrtd.norm_def]
  nlinarith [sq_nonneg α.re, sq_nonneg α.im]

theorem gaussianIntNormNat_eq_normSq (a b : ℤ) :
    gaussianIntNormNat ⟨a, b⟩ = gaussianNormSq a b := by
  unfold gaussianIntNormNat gaussianNormSq
  rw [gaussianIntNorm_eq_normSq]
  have h1 : (a.natAbs : ℤ) ^ 2 = a ^ 2 := by
    rw [Int.natCast_natAbs, sq_abs]
  have h2 : (b.natAbs : ℤ) ^ 2 = b ^ 2 := by
    rw [Int.natCast_natAbs, sq_abs]
  have hcast : ((a.natAbs ^ 2 + b.natAbs ^ 2 : ℕ) : ℤ) = a ^ 2 + b ^ 2 := by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, h1, h2]
  exact Int.natAbs_eq_iff.mpr (Or.inl hcast.symm)

theorem gaussianIntNormNat_cast_int (α : GaussianInt) :
    (gaussianIntNormNat α : ℤ) = α.norm := by
  exact Int.natAbs_of_nonneg (gaussianIntNorm_nonneg α)

theorem gaussianIntNormNat_mul (α β : GaussianInt) :
    gaussianIntNormNat (α * β) = gaussianIntNormNat α * gaussianIntNormNat β := by
  unfold gaussianIntNormNat
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]

theorem gaussianIntNormNat_pos {α : GaussianInt} (hα : α ≠ 0) :
    0 < gaussianIntNormNat α := by
  refine Int.natAbs_pos.mpr fun hn => hα ?_
  have h1 : α.re ^ 2 + α.im ^ 2 = 0 := by
    rw [← gaussianIntNorm_eq_normSq]; exact hn
  ext
  · change α.re = 0; nlinarith [sq_nonneg α.re, sq_nonneg α.im]
  · change α.im = 0; nlinarith [sq_nonneg α.re, sq_nonneg α.im]

theorem gaussianInt_isUnit_iff_normNat_eq_one (α : GaussianInt) :
    IsUnit α ↔ gaussianIntNormNat α = 1 := by
  rw [Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff]
  constructor
  · rintro (h | h)
    · simp [gaussianIntNormNat, h]
    · exfalso; have := gaussianIntNorm_nonneg α; omega
  · intro h
    left
    rw [← gaussianIntNormNat_cast_int, h]
    rfl

theorem gaussianIntNormNat_eq_of_associated {α β : GaussianInt} (h : Associated α β) :
    gaussianIntNormNat α = gaussianIntNormNat β := by
  obtain ⟨u, rfl⟩ := h
  rw [gaussianIntNormNat_mul, (gaussianInt_isUnit_iff_normNat_eq_one u).mp u.isUnit, mul_one]

/-- Every Gaussian integer whose norm is a rational prime is prime in `ℤ[i]`. -/
theorem gaussianInt_prime_of_norm_prime {α : GaussianInt}
    (hp : Nat.Prime (gaussianIntNormNat α)) : Prime α := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨fun hu => hp.ne_one ((gaussianInt_isUnit_iff_normNat_eq_one α).mp hu), fun x y hxy => ?_⟩
  have hmul : gaussianIntNormNat α = gaussianIntNormNat x * gaussianIntNormNat y := by
    rw [hxy, gaussianIntNormNat_mul]
  rcases hp.isUnit_or_isUnit hmul with hx | hy
  · left
    exact (gaussianInt_isUnit_iff_normNat_eq_one x).mpr (Nat.isUnit_iff.mp hx)
  · right
    exact (gaussianInt_isUnit_iff_normNat_eq_one y).mpr (Nat.isUnit_iff.mp hy)

/-- The complete list of units of `ℤ[i]`: `{1, -1, i, -i}`. -/
theorem gaussianInt_unit_cases {u : GaussianInt} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have h1 : u.re ^ 2 + u.im ^ 2 = 1 := by
    rw [← gaussianIntNorm_eq_normSq]
    have := (gaussianInt_isUnit_iff_normNat_eq_one u).mp hu
    rw [← gaussianIntNormNat_cast_int, this]
    rfl
  have hre_le : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by
    have : u.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg u.im]
    have h1' : -1 ≤ u.re := by nlinarith
    have h2' : u.re ≤ 1 := by nlinarith
    omega
  have him_le : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by
    have : u.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg u.re]
    have h1' : -1 ≤ u.im := by nlinarith
    have h2' : u.im ≤ 1 := by nlinarith
    omega
  rcases hre_le with hr | hr | hr <;> rcases him_le with hi | hi | hi <;>
    simp_all [Zsqrtd.ext_iff]

/-! ## 2. Ramification, splitting, and inertia of rational primes in `ℤ[i]` -/

/-- **`2` ramifies in `ℤ[i]`**: `2 = -i * (1 + i)²`, `1 + i` is prime of norm `2`, and
`(2) = (1 + i)²` as ideals of `ℤ[i]`. -/
theorem gaussian_two_ramified :
    let π : GaussianInt := ⟨1, 1⟩
    Prime π ∧
      gaussianIntNormNat π = 2 ∧
      (2 : GaussianInt) = ⟨0, -1⟩ * π ^ 2 ∧
      Ideal.span ({(2 : GaussianInt)} : Set GaussianInt) = Ideal.span {π} ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply gaussianInt_prime_of_norm_prime
    have hn : gaussianIntNormNat ⟨1, 1⟩ = 2 := by
      rw [gaussianIntNormNat_eq_normSq]; decide
    rw [hn]; exact Nat.prime_two
  · rw [gaussianIntNormNat_eq_normSq]; decide
  · ext <;> simp [pow_two]
  · have hu : IsUnit (⟨0, -1⟩ : GaussianInt) := by
      rw [gaussianInt_isUnit_iff_normNat_eq_one, gaussianIntNormNat_eq_normSq]; decide
    have hfac : (2 : GaussianInt) = ⟨0, -1⟩ * (⟨1, 1⟩ : GaussianInt) ^ 2 := by
      ext <;> simp [pow_two]
    rw [hfac, Ideal.span_singleton_mul_left_unit hu, Ideal.span_singleton_pow]

/-- **`p ≡ 1 [MOD 4]` splits in `ℤ[i]`**: `p = π * π̄` with `π = a + bi`, `π̄ = a - bi`
non-associate Gaussian primes of norm `p`, and `(p) = (π)(π̄)` with `(π) ≠ (π̄)`. -/
theorem gaussian_split_of_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) :
    ∃ π π' : GaussianInt,
      Prime π ∧ Prime π' ∧
      gaussianIntNormNat π = p ∧ gaussianIntNormNat π' = p ∧
      (p : GaussianInt) = π * π' ∧
      ¬ Associated π π' ∧
      Ideal.span ({(p : GaussianInt)} : Set GaussianInt) = Ideal.span {π} * Ideal.span {π'} ∧
      Ideal.span ({π} : Set GaussianInt) ≠ Ideal.span {π'} := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (show p % 4 ≠ 3 by omega)
  let π : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
  let π' : GaussianInt := ⟨(a : ℤ), -(b : ℤ)⟩
  have hn1 : gaussianIntNormNat π = p := by
    rw [gaussianIntNormNat_eq_normSq]
    unfold gaussianNormSq
    simpa [Int.natAbs_natCast] using hab
  have hn2 : gaussianIntNormNat π' = p := by
    rw [gaussianIntNormNat_eq_normSq]
    unfold gaussianNormSq
    simpa [Int.natAbs_neg, Int.natAbs_natCast] using hab
  have hprod : (p : GaussianInt) = π * π' := by
    ext
    · change (p : ℤ) = (a : ℤ) * (a : ℤ) + (-1) * (b : ℤ) * (-(b : ℤ))
      have : ((a ^ 2 + b ^ 2 : ℕ) : ℤ) = (p : ℤ) := by exact_mod_cast hab
      linarith
    · simp [π, π']; ring
  have hnot_assoc : ¬ Associated π π' := by
    rintro ⟨u, hu⟩
    have ha_pos : 0 < a := by
      by_contra h0; push Not at h0
      have haz : a = 0 := by omega
      rw [haz, zero_pow (by decide), zero_add] at hab
      have hsq : b * b = p := by simpa [pow_two] using hab
      have := hp.eq_one_or_self_of_dvd b ⟨b, hsq.symm⟩
      rcases this with rfl | rfl
      · simp at hsq; exact hp.ne_one hsq.symm
      · nlinarith [hp.two_le]
    have hb_pos : 0 < b := by
      by_contra h0; push Not at h0
      have hbz : b = 0 := by omega
      rw [hbz, zero_pow (by decide), add_zero] at hab
      have hsq : a * a = p := by simpa [pow_two] using hab
      have := hp.eq_one_or_self_of_dvd a ⟨a, hsq.symm⟩
      rcases this with rfl | rfl
      · simp at hsq; exact hp.ne_one hsq.symm
      · nlinarith [hp.two_le]
    have hab_ne : a ≠ b := by
      intro heq; subst heq
      have h2 : 2 * a ^ 2 = p := by linarith
      have h2dvd : 2 ∣ p := ⟨a ^ 2, h2.symm⟩
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd |>.symm
      omega
    rcases gaussianInt_unit_cases u.isUnit with h | h | h | h
    · have him := congrArg Zsqrtd.im hu; simp [π, π', h] at him; omega
    · have hre := congrArg Zsqrtd.re hu; simp [π, π', h] at hre; omega
    · have hre := congrArg Zsqrtd.re hu; have him := congrArg Zsqrtd.im hu
      simp [π, π', h] at hre him; omega
    · have hre := congrArg Zsqrtd.re hu; have him := congrArg Zsqrtd.im hu
      simp [π, π', h] at hre him; omega
  have hideal_ne : Ideal.span ({π} : Set GaussianInt) ≠ Ideal.span {π'} := fun heq =>
    hnot_assoc (Ideal.span_singleton_eq_span_singleton.mp heq)
  refine ⟨π, π', gaussianInt_prime_of_norm_prime (hn1 ▸ hp),
    gaussianInt_prime_of_norm_prime (hn2 ▸ hp), hn1, hn2, hprod, hnot_assoc, ?_, hideal_ne⟩
  rw [hprod, Ideal.span_singleton_mul_span_singleton]

/-- **`p ≡ 3 [MOD 4]` is inert in `ℤ[i]`**: `(p : ℤ[i])` is prime of norm `p²`. -/
theorem gaussian_inert_of_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3) :
    Prime (p : GaussianInt) ∧ gaussianIntNormNat (p : GaussianInt) = p ^ 2 := by
  have hn : gaussianIntNormNat (p : GaussianInt) = p ^ 2 := by
    rw [show (p : GaussianInt) = ⟨(p : ℤ), 0⟩ from by ext <;> simp,
      gaussianIntNormNat_eq_normSq]
    unfold gaussianNormSq
    simp [Int.natAbs_natCast]
  refine ⟨?_, hn⟩
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨fun hu => ?_, fun x y hxy => ?_⟩
  · have := (gaussianInt_isUnit_iff_normNat_eq_one (p : GaussianInt)).mp hu
    rw [hn] at this
    nlinarith [hp.two_le]
  · have hmul : p ^ 2 = gaussianIntNormNat x * gaussianIntNormNat y := by
      rw [← hn, hxy, gaussianIntNormNat_mul]
    have hno_p : ∀ z : GaussianInt, gaussianIntNormNat z ≠ p := by
      intro z hz
      have hsq : z.re.natAbs ^ 2 + z.im.natAbs ^ 2 = p := by
        rw [← gaussianNormSq, ← gaussianIntNormNat_eq_normSq]; exact hz
      have hmod4 : ∀ n : ℕ, (n ^ 2) % 4 = 0 ∨ (n ^ 2) % 4 = 1 := fun n => by
        have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
        have hc : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases hc with h | h
        · left
          have hn2 : n = 2 * (n / 2) := by omega
          rw [hn2, show (2 * (n / 2)) ^ 2 = 4 * (n / 2) ^ 2 by ring]; omega
        · right
          have hn2 : n = 2 * (n / 2) + 1 := by omega
          rw [hn2, show (2 * (n / 2) + 1) ^ 2 = 4 * ((n / 2) ^ 2 + n / 2) + 1 by ring]; omega
      rcases hmod4 z.re.natAbs with h1 | h1 <;> rcases hmod4 z.im.natAbs with h2 | h2 <;> omega
    have hcases : gaussianIntNormNat x = 1 ∨ gaussianIntNormNat x = p ∨
        gaussianIntNormNat x = p ^ 2 := by
      have hdvd : gaussianIntNormNat x ∣ p ^ 2 := ⟨gaussianIntNormNat y, hmul⟩
      obtain ⟨k, hk, hxk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      interval_cases k
      · exact Or.inl (by simpa using hxk)
      · exact Or.inr (Or.inl (by simpa using hxk))
      · exact Or.inr (Or.inr (by simpa using hxk))
    rcases hcases with hx1 | hxp | hxp2
    · exact Or.inl ((gaussianInt_isUnit_iff_normNat_eq_one x).mpr hx1)
    · exact absurd hxp (hno_p x)
    · right
      have hy1 : gaussianIntNormNat y = 1 := by
        rw [hxp2] at hmul
        exact mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) (by simpa using hmul.symm)
      exact (gaussianInt_isUnit_iff_normNat_eq_one y).mpr hy1

/-! ## 3. Residue-field-weighted Gaussian-prime product formula -/

/-- **Gaussian-prime product formula with residue-field norm weights**:
for any prime factorization `F` of a nonzero `α : GaussianInt`,
`∑_{π ∈ F} count π F · log N(π) = log N(α)`,
where `N(π) = |N_{ℚ(i)/ℚ}(π)| = p^{f(π)}` is the size of the residue field `ℤ[i] / (π)`. -/
theorem gaussian_prime_product_formula_of_factors {α : GaussianInt} {F : Multiset GaussianInt}
    (hprime : ∀ π ∈ F, Prime π) (hprod_assoc : Associated F.prod α) :
    letI := Classical.decEq GaussianInt
    ∑ π ∈ F.toFinset, (F.count π : ℝ) * Real.log (gaussianIntNormNat π : ℝ) =
      Real.log (gaussianIntNormNat α : ℝ) := by
  classical
  have hnorm_prod : gaussianIntNormNat α = (F.map gaussianIntNormNat).prod := by
    rw [← gaussianIntNormNat_eq_of_associated hprod_assoc]
    clear hprod_assoc hprime
    induction F using Multiset.induction_on with
    | empty =>
      simp [gaussianIntNormNat, Zsqrtd.norm_def]
    | cons π s ih =>
      simp [Multiset.prod_cons, gaussianIntNormNat_mul, ih]
  have hlog_prod : ∀ M : Multiset GaussianInt, (∀ π ∈ M, π ≠ 0) →
      Real.log (((M.map gaussianIntNormNat).prod : ℕ) : ℝ) =
        ∑ π ∈ M.toFinset, (M.count π : ℝ) * Real.log (gaussianIntNormNat π : ℝ) := by
    intro M hne
    induction M using Multiset.induction_on with
    | empty => simp
    | cons π s ih =>
      have hπ_ne : π ≠ 0 := hne π (Multiset.mem_cons_self π s)
      have hs_ne : ∀ x ∈ s, x ≠ 0 := fun x hx => hne x (Multiset.mem_cons_of_mem hx)
      have hπ_pos : (0 : ℝ) < (gaussianIntNormNat π : ℝ) := by
        exact_mod_cast gaussianIntNormNat_pos hπ_ne
      have hs_pos : (0 : ℝ) < (((s.map gaussianIntNormNat).prod : ℕ) : ℝ) := by
        have hpos : 0 < (s.map gaussianIntNormNat).prod :=
          Multiset.prod_pos fun n hn => by
            obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hn
            exact gaussianIntNormNat_pos (hs_ne x hx)
        exact_mod_cast hpos
      rw [Multiset.map_cons, Multiset.prod_cons, Nat.cast_mul,
        Real.log_mul hπ_pos.ne' hs_pos.ne', ih hs_ne]
      by_cases hmem : π ∈ s.toFinset
      · have hfin : (π ::ₘ s).toFinset = s.toFinset := by
          ext x; simp only [Multiset.mem_toFinset, Multiset.mem_cons]
          exact ⟨fun hx => hx.elim (fun h => h ▸ Multiset.mem_toFinset.mp hmem) id, Or.inr⟩
        rw [hfin]
        rw [← Finset.add_sum_erase s.toFinset _ hmem,
          ← Finset.add_sum_erase s.toFinset _ hmem]
        have hcount : (π ::ₘ s).count π = s.count π + 1 := Multiset.count_cons_self π s
        have hrest : ∑ x ∈ s.toFinset.erase π,
            (((π ::ₘ s).count x : ℕ) : ℝ) * Real.log (gaussianIntNormNat x : ℝ) =
            ∑ x ∈ s.toFinset.erase π,
              ((s.count x : ℕ) : ℝ) * Real.log (gaussianIntNormNat x : ℝ) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
        rw [hcount, hrest, Nat.cast_add, Nat.cast_one]
        ring
      · have hnot : π ∉ s := fun hm => hmem (Multiset.mem_toFinset.mpr hm)
        rw [Multiset.toFinset_cons, Finset.sum_insert hmem]
        have hcount : (π ::ₘ s).count π = 1 := by
          rw [Multiset.count_cons_self, Multiset.count_eq_zero.mpr hnot]
        have hrest : ∑ x ∈ s.toFinset,
            (((π ::ₘ s).count x : ℕ) : ℝ) * Real.log (gaussianIntNormNat x : ℝ) =
            ∑ x ∈ s.toFinset,
              ((s.count x : ℕ) : ℝ) * Real.log (gaussianIntNormNat x : ℝ) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne_x : x ≠ π := fun heq => hmem (heq ▸ hx)
          rw [Multiset.count_cons_of_ne hne_x]
        rw [hcount, hrest, Nat.cast_one, one_mul]
  rw [hnorm_prod]
  have heq : ∀ (d1 d2 c1 c2 : DecidableEq GaussianInt),
      ∑ π ∈ @Multiset.toFinset GaussianInt d1 F,
        ((@Multiset.count GaussianInt c1 π F : ℕ) : ℝ) * Real.log (gaussianIntNormNat π : ℝ) =
      ∑ π ∈ @Multiset.toFinset GaussianInt d2 F,
        ((@Multiset.count GaussianInt c2 π F : ℕ) : ℝ) * Real.log (gaussianIntNormNat π : ℝ) := by
    intro d1 d2 c1 c2
    obtain rfl : d1 = d2 := Subsingleton.elim _ _
    obtain rfl : c1 = c2 := Subsingleton.elim _ _
    rfl
  exact (heq _ _ _ _).trans (hlog_prod F fun π hπ => (hprime π hπ).ne_zero).symm

/-- **Existential Gaussian-prime product formula** (needs no `NormalizationMonoid` instance):
every nonzero `α : GaussianInt` admits a prime factorization `F` whose residue-field-weighted
log sum equals `log N(α)`. -/
theorem gaussian_prime_product_formula {α : GaussianInt} (hα : α ≠ 0) :
    letI := Classical.decEq GaussianInt
    ∃ F : Multiset GaussianInt,
      (∀ π ∈ F, Prime π) ∧ Associated F.prod α ∧
      ∑ π ∈ F.toFinset, (F.count π : ℝ) * Real.log (gaussianIntNormNat π : ℝ) =
        Real.log (gaussianIntNormNat α : ℝ) := by
  classical
  obtain ⟨F, hprime, hprod⟩ := UniqueFactorizationMonoid.exists_prime_factors α hα
  refine ⟨F, hprime, hprod, ?_⟩
  exact gaussian_prime_product_formula_of_factors hprime hprod

/-- **Agreement between the Gaussian-prime product formula and `HMTCNumberFieldInstances.gaussian_norm_product_formula`**:
for every nonzero `α = a + bi ∈ ℤ[i]`, any prime factorization `F` of `α` satisfies that the
residue-field-weighted sum over Gaussian primes equals `∑_{p ∣ N(α)} v_p(N(α)) log p`. -/
theorem gaussian_prime_product_eq_norm_formula (a b : ℤ)
    (h : gaussianNormSq a b ≠ 0) :
    letI := Classical.decEq GaussianInt
    let α : GaussianInt := ⟨a, b⟩
    ∃ F : Multiset GaussianInt,
      (∀ π ∈ F, Prime π) ∧ Associated F.prod α ∧
      ∑ π ∈ F.toFinset, (F.count π : ℝ) * Real.log (gaussianIntNormNat π : ℝ) =
        ∑ p ∈ gaussianNormPlaces a b, gaussianPlaceExp a b p := by
  classical
  have hα : (⟨a, b⟩ : GaussianInt) ≠ 0 := by
    intro hz
    have hre : a = 0 := congrArg Zsqrtd.re hz
    have him : b = 0 := congrArg Zsqrtd.im hz
    exact h ((gaussianNormSq_eq_zero_iff a b).mpr ⟨hre, him⟩)
  obtain ⟨F, hprime, hprod, hsum⟩ := gaussian_prime_product_formula hα
  refine ⟨F, hprime, hprod, ?_⟩
  rw [hsum, gaussian_norm_product_formula h, gaussianIntNormNat_eq_normSq]

end BirkarProblem6.TensorGeometry

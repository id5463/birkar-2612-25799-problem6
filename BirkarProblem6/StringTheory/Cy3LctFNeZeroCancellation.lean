import BirkarProblem6.StringTheory.Cy3LctExhaustive3444
import BirkarProblem6.StringTheory.Cy3LctFNeZeroFamilies

/-!
# The `f ≠ 0` cancellation case (`M_B ≠ 0`): the leading-cancellation regime

For the weighted blow-up model at a point of the base (the `𝔸⁴` model
`y² = x³ + f(s,t)·x + g(s,t)` of `Cy3LctFNeZeroFamilies.lean` and
`Cy3LctExhaustive3444.lean`), the `f ≠ 0` weighted order of the discriminant
`Δ = 4 f³ + 27 g²` is *not* unconditionally `min (3·ord f) (2·ord g)`.
`weightedOrd_disc_min_of_ne` covers the case `3•ord f ≠ 2•ord g`: there the two summands of `Δ`
have different weighted orders and cannot cancel.  This module treats the remaining **cancellation
regime** `3·ord f = 2·ord g =: N` ("`M_B ≠ 0`" in the notation of
`docs/FTheoryEllipticRuleAndLctAudit.md` §12.2), where `ord_w(Δ) ≥ N` may be *strictly* larger
than `N` because the initial forms of `4f³` and `27g²` cancel.

## 1. The exact criterion: initial forms, not orders

`disc_decomp_eq` splits `Δ` along the `initialForm`-decomposition `f = F + f'`, `g = G + g'`
(`F = initialForm f`, `f' = f − F`, `G = initialForm g`, `g' = g − G`):

    Δ = (4 F³ + 27 G²) + (12 F² f' + 12 F f'² + 4 f'³ + 54 G g' + 27 g'²),

and `disc_rest_gt` proves that the second bracket has weighted order **strictly larger** than
`min (3·ord f) (2·ord g)`; the input is `weightedOrd_sub_initialForm_gt`
(`p − initialForm p` sits strictly above `p` in weighted order).  Consequences:

* `weightedOrd_disc_eq_min_of_initialForm_ne` — **non-cancellation**: if
  `4 F³ + 27 G² ≠ 0`, then `ord_w(Δ) = min (3·ord f) (2·ord g)` exactly.  This is the hypothesis
  under which the closed-form engines of `Cy3LctFNeZeroFamilies.lean`
  (`fNeZero_weight_bound`, `fNeZero_ratio_lower_bound`, `monomial_weight_bound`) apply to a
  *general* pair `(f, g)` rather than to a monomial pair.
* `weightedOrd_disc_gt_min_of_initialForm_eq` — **cancellation**: if `3·ord f = 2·ord g = N` and
  `4 F³ + 27 G² = 0`, then `N < ord_w(Δ)`: the order is *strictly* raised, so the naive ratio
  `a(E_w)/N` over-estimates `a(E_w)/ord_w(Δ)`.
* `weightedOrd_disc_ge_min` — the unconditional inequality
  `min (3•ord f) (2•ord g) ≤ ord_w(Δ)`: cancellation can only raise the order, never lower it.

## 2. What the cancellation regime can and cannot give

* **No uniform bound exists.** `fNeZero_cancellation_ratio_unbounded` exhibits, for every `K`, a
  pair `(f, g) = (−3 s² + s^m, 2 s³)` with `3•ord f = 2•ord g` at the weight `(2, 0)`, whose
  weighted blow-up at `(2, 3, 2, 0)` has log discrepancy `7 − 6 = 1` while its discriminant order
  exceeds `K`.  Hence there is **no** constant `C` with `a(E_w)/ord_w(Δ) ≥ 1/C` for all cancelling
  `(f, g)`: any such bound must bound the *cancellation slack* `ord_w(Δ) − N`.
* **Reduction theorem** `fNeZero_ratio_of_disc_le`: if `ν = ord_w(Δ)` satisfies the slack bound
  `ν ≤ λ · min (3·ord f) (2·ord g)` (in the `f`-term regime `min = 3·ord f`), then the ratio bound
  transfers with the factor `λ`:
  `a(E)/ord_E(Δ) ≥ (4(α+β) − αβ) / (12 α β λ)` (so `1/(756 λ)` at `(α, β) = (7, 9)`), under the
  canonical discrepancy condition `1 ≤ a + b + c + d − min (min (2b) (3a)) (ord f + a)`.
  The **exact missing hypothesis** for a general `f ≠ 0` bound is therefore a bound on the
  cancellation slack `λ`; nothing in the weighted-order calculus implies one (first bullet).
* **Second-order structure** `weightedOrd_disc_ge_second_order`: when the initial forms cancel the
  pair has the shape `f = −3 H² + f'`, `g = 2 H³ + g'`, and
  `Δ = 108 H⁴ f' + 108 H³ g' − 36 H² f'² + 4 f'³ + 27 g'²`
  (`weierstrassDiscriminant_cancel_decomp`, exact algebra), so with `k = ord H`, `x' = ord f'`,
  `y' = ord g'` one gets the *second-order* lower bound
  `ord_w(Δ) ≥ min (min (min (4k + x') (3k + y')) (2k + 2x')) (min (3x') (2y'))`,
  i.e. the naive order `6k` is replaced by the order of the *next* pair of initial forms.

## 3. Two explicit families with identical `(ord f, ord g)` and different sharp ratios

With `u = s + t` (`weightedOrd_X0_add_X1`: `ord_w(u) = min c d`, `weightedOrd_X0_add_X1_pow`:
`ord_w(u^k) = k · min c d`):

* **D1 (no cancellation)** `f = −3u²`, `g = u³`: `ord f = 2 min c d`, `ord g = 3 min c d`,
  `Δ = −81 u⁶` has `ord_w(Δ) = 6 min c d` (`weightedOrd_Δ_D1`), and the sharp weighted-blow-up
  ratio is `1/4` (`lct_fNeZero_D1_ratio_ge`, attained at `w = ![2,3,2,2]`, `lct_fNeZero_D1_sharp`).
* **D2 (cancellation)** `f = 3u²(u − 1)`, `g = 2u³`: `ord f = 2 min c d`, `ord g = 3 min c d` (the
  *same* orders, hence the *same* equation order and the *same* log discrepancy at every weight),
  but the initial forms cancel, `Δ = 108 u�7 (u² − 3u + 3)` has `ord_w(Δ) = 7 min c d`
  (`weightedOrd_Δ_D2`) and the sharp ratio drops to `3/14` (`lct_fNeZero_D2_ratio_ge`, attained at
  `w = ![2,3,2,2]`, `lct_fNeZero_D2_sharp`).
* `cancellation_changes_answer_D`: the two families have equal equation orders and discrepancy at
  every weight, but `ord_w(Δ)` differs (`6 min c d < 7 min c d` for `min c d > 0`) and the sharp
  ratios differ (`1/4 > 3/14`, factor `6/7`).  This is the honest content of "`M_B ≠ 0` costs a
  factor": when `3·ord f = 2·ord g` the naive `min (3·ord f) (2·ord g)` engine over-estimates the
  ratio by `6/7` already on this two-parameter pair.

## 4. The hypothesis package in the shape of gln `Disc`

`structure NoLeadingCancel` mirrors the shape of `structure Disc` of
`BirkarProblem6/Ports/Gln/Kodaira/CoordinateScaling.lean` (the unit × uniformizer law `Disc.pi`,
the multiplicativity law `Disc.mul`, and the reduction-straightening law `Disc.approx`, as
recorded in `I:\birkar-paper-draft\gln-notes.md` and `scout-notes.md` §2.6): it bundles the two
finite weighted orders of `f` and `g` with the leading-coefficient non-cancellation
`4 F³ + 27 G² ≠ 0`.  Unlike gln's `Disc`, whose laws are hypotheses, the `mul` and `approx` fields
here are **theorems** (`weightedOrd_mul_eq`, `weightedOrd_sub_initialForm_gt`), so the package is
*inhabited* (`noLeadingCancel_D1`) and its only non-trivial content is exactly the
non-cancellation condition.  `NoLeadingCancel.ord_eq` converts an inhabitant into the exact order
formula `ord_w(Δ) = 3·ord f`, which is what the engines consume.

## 5. Honest scope

* Everything is at the **weighted-blow-up level** at a point of the base (`ℚ[s,t] ⊂ ℚ[x,y,s,t]`
  with integer weights `(a,b,c,d)`), in the same exact-`weightedOrd` style as
  `Cy3LctFNeZeroFamilies.lean` and `Cy3LctExhaustive3444.lean`: no scheme-level `IsKlt`/`IsLc`
  statement, and nothing about general divisorial valuations.
* Not proved, and not claimed: a `δ`-lct bound for general `f ≠ 0` **with** cancellation (this is
  the open point of `docs/FTheoryEllipticRuleAndLctAudit.md` §12.2); whether a cancelling pair can
  beat `1/3444`; any global `ℙ²` statement.  The reduction theorem reduces all of that to the single
  missing input: a bound on the cancellation slack `ord_w(Δ) − min (3·ord f) (2·ord g)`.
* The classification of cancelling initial forms (`4 F³ + 27 G² = 0` over `ℚ` forces
  `F = −3 H²`, `G = 2 H³` for a weighted-homogeneous `H`) is *used* through the explicit
  factorisations `weierstrassDiscriminant_cancel_decomp` and the D2 family, but it is not proved as
  a general classification theorem (that would need a UFD argument in `ℚ[s,t]`).
* No `sorry`, no new axioms: every declaration depends only on `propext`, `Classical.choice`,
  `Quot.sound`.
-/

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

open MvPolynomial

/-! ## 0. The two algebraic identities behind the initial-form decomposition -/

section AlgebraicIdentities

/-- **Initial-form decomposition of `Δ = 4 f³ + 27 g²`.**  For any `F, f', G, g'` in a commutative
ring, `Δ` of `(F + f', G + g')` splits into the leading term `4 F³ + 27 G²` and five remainder
terms. -/
theorem weierstrassDiscriminant_add_decomp {R : Type*} [CommRing R] (F fr G gr : R) :
    weierstrassDiscriminant (F + fr) (G + gr) =
      (4 * F ^ 3 + 27 * G ^ 2)
        + (12 * F ^ 2 * fr + 12 * F * fr ^ 2 + 4 * fr ^ 3 + 54 * G * gr + 27 * gr ^ 2) := by
  rw [weierstrassDiscriminant]
  ring

/-- **Cancellation decomposition.**  A pair with cancelling initial forms has the shape
`f = −3 H² + f'`, `g = 2 H³ + g'`, and then

    Δ = 108 H⁴ f' + 108 H³ g' − 36 H² f'² + 4 f'³ + 27 g'². -/
theorem weierstrassDiscriminant_cancel_decomp {R : Type*} [CommRing R] (H f' g' : R) :
    weierstrassDiscriminant (-3 * H ^ 2 + f') (2 * H ^ 3 + g') =
      108 * H ^ 4 * f' + 108 * H ^ 3 * g' - 36 * H ^ 2 * f' ^ 2 + 4 * f' ^ 3 + 27 * g' ^ 2 := by
  rw [weierstrassDiscriminant]
  ring

end AlgebraicIdentities

/-! ## 1. Weighted-order toolkit for the initial-form decomposition -/

section CancellationToolkit

/-- The support of a monomial with coefficient `1` is the singleton of its exponent. -/
private theorem support_monomial_one_fin2 (m : Fin 2 →₀ ℕ) :
    (monomial m (1 : ℚ) : MvPolynomial (Fin 2) ℚ).support = {m} := by
  classical
  rw [MvPolynomial.support_monomial]
  simp

/-- `X i ∈ ℚ[s, t]` is the monomial with exponent `single i 1`. -/
private theorem X_eq_monomial_one_fin2 (i : Fin 2) :
    (X i : MvPolynomial (Fin 2) ℚ) = monomial (Finsupp.single i 1) (1 : ℚ) := by
  simpa using (MvPolynomial.X_pow_eq_monomial (R := ℚ) (n := i) (e := 1))

/-- `min` of two casts into `ℕ∞` is the cast of the `ℕ`-minimum. -/
private theorem min_cast_nat_fin2 (u v : ℕ) :
    min ((u : ℕ) : ℕ∞) ((v : ℕ) : ℕ∞) = ((min u v : ℕ) : ℕ∞) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h]
    exact min_eq_left (by exact_mod_cast h)
  · rw [min_eq_right h]
    exact min_eq_right (by exact_mod_cast h)

/-- A nonzero numeral has weighted order `0` for every weight. -/
private theorem weightedOrd_numeral {w : Fin 2 → ℕ} {n : ℕ} [n.AtLeastTwo]
    (hn : (OfNat.ofNat n : ℚ) ≠ 0) :
    weightedOrd w (OfNat.ofNat n : MvPolynomial (Fin 2) ℚ) = 0 := by
  have h : (OfNat.ofNat n : MvPolynomial (Fin 2) ℚ) = C (OfNat.ofNat n : ℚ) :=
    (map_ofNat C n).symm
  rw [h]
  exact weightedOrd_C_of_ne_zero _ hn

/-- A polynomial with nonzero constant term has weighted order `0` for every weight. -/
private theorem weightedOrd_eq_zero_of_constantCoeff {w : Fin 2 → ℕ}
    {p : MvPolynomial (Fin 2) ℚ} (h : p.constantCoeff ≠ 0) : weightedOrd w p = 0 := by
  refine le_antisymm ?_ zero_le
  have hc : p.coeff (0 : Fin 2 →₀ ℕ) ≠ 0 := by
    rw [← MvPolynomial.constantCoeff_eq]
    exact h
  have hle : weightedOrd w p ≤ (Finsupp.weight w (0 : Fin 2 →₀ ℕ) : ℕ∞) :=
    weightedOrd_le_of_coeff_ne_zero w (m := (0 : Fin 2 →₀ ℕ)) hc
  have h0 : (Finsupp.weight w (0 : Fin 2 →₀ ℕ) : ℕ∞) = 0 := by simp
  rwa [h0] at hle

/-- `n • (k : ℕ∞) = (n k : ℕ∞)`. -/
private theorem nsmul_natCast_eq (n k : ℕ) :
    n • ((k : ℕ) : ℕ∞) = ((n * k : ℕ) : ℕ∞) := by
  simp only [nsmul_eq_mul]
  norm_cast

/-- A sum of two casts into `ℕ∞` is the cast of the sum. -/
private theorem natCast_add_natCast (u v : ℕ) :
    ((u : ℕ) : ℕ∞) + ((v : ℕ) : ℕ∞) = ((u + v : ℕ) : ℕ∞) := by
  rw [← ENat.natCast_add]

/-- `2 • a ≠ ⊤` for finite `a`. -/
private theorem two_smul_ne_top {a : ℕ∞} (ha : a ≠ ⊤) : (2 : ℕ) • a ≠ ⊤ := by
  obtain ⟨n, hna⟩ := ENat.ne_top_iff_exists.mp ha
  rw [← hna, nsmul_natCast_eq 2 n]
  exact ENat.natCast_ne_top _

/-- `2 •` is strictly monotone on finite `ℕ∞`. -/
private theorem two_smul_lt_two_smul {a b : ℕ∞} (ha : a ≠ ⊤) (h : a < b) :
    (2 : ℕ) • a < (2 : ℕ) • b := by
  rw [two_nsmul, two_nsmul]
  exact ENat.add_lt_add_of_le_of_lt ha (le_of_lt h) h

/-- `3 •` is strictly monotone on finite `ℕ∞`. -/
private theorem three_smul_lt_three_smul {a b : ℕ∞} (ha : a ≠ ⊤) (h : a < b) :
    (3 : ℕ) • a < (3 : ℕ) • b := by
  have h2 : (2 : ℕ) • a < (2 : ℕ) • b := two_smul_lt_two_smul ha h
  have h3a : (3 : ℕ) • a = (2 : ℕ) • a + a := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul]
    simp
  have h3b : (3 : ℕ) • b = (2 : ℕ) • b + b := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul]
    simp
  rw [h3a, h3b]
  exact ENat.add_lt_add_of_lt_of_le ha h2 (le_of_lt h)

/-- **The weighted order of an initial form is the weighted order.** -/
theorem weightedOrd_initialForm (c d : ℕ) (p : MvPolynomial (Fin 2) ℚ) :
    weightedOrd ![c, d] (initialForm ![c, d] p) = weightedOrd ![c, d] p := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [weightedOrd_eq_of_isWeightedHomogeneous ![c, d] (initialForm_ne_zero ![c, d] hp)
      (initialForm_isWeightedHomogeneous ![c, d] p)]
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
      (fun htop => hp ((weightedOrd_eq_top_iff ![c, d] p).mp htop))
    rw [← hm, ENat.toNat_natCast]

/-- **`p − initialForm p` sits strictly above `p` in weighted order.**  The `Disc.approx`-shaped
reduction-straightening law: everything outside the initial form has strictly larger weighted
order. -/
theorem weightedOrd_sub_initialForm_gt (c d : ℕ) {p : MvPolynomial (Fin 2) ℚ} (hp : p ≠ 0) :
    weightedOrd ![c, d] p < weightedOrd ![c, d] (p - initialForm ![c, d] p) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (weightedOrd ![c, d] p).toNat := ⟨_, rfl⟩
  have hval : ((n : ℕ) : ℕ∞) = weightedOrd ![c, d] p := by
    rw [hn]
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
      (fun htop => hp ((weightedOrd_eq_top_iff ![c, d] p).mp htop))
    rw [← hm, ENat.toNat_natCast]
  rw [← hval]
  refine lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n)) ?_
  refine (le_weightedOrd_iff ![c, d]).mpr ?_
  intro m hm
  rw [ENat.natCast_le_natCast]
  have hcoeff : (p - initialForm ![c, d] p).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [MvPolynomial.coeff_sub, coeff_initialForm, ← hn] at hcoeff
  by_cases hwt : Finsupp.weight ![c, d] m = n
  · rw [if_pos hwt, sub_self] at hcoeff
    exact absurd rfl hcoeff
  · rw [if_neg hwt, sub_zero] at hcoeff
    have hmem : m ∈ p.support := mem_support_iff.mpr hcoeff
    have hle : weightedOrd ![c, d] p ≤ ((Finsupp.weight ![c, d] m : ℕ) : ℕ∞) :=
      weightedOrd_le_of_mem_support ![c, d] hmem
    rw [← hval, ENat.natCast_le_natCast] at hle
    omega

/-- **`(c, d)`-weighted order of `s + t` is `min c d`.** -/
theorem weightedOrd_X0_add_X1 (c d : ℕ) :
    weightedOrd ![c, d] (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) = ((min c d : ℕ) : ℕ∞) := by
  have hdisj : Disjoint (X 0 : MvPolynomial (Fin 2) ℚ).support
      (X 1 : MvPolynomial (Fin 2) ℚ).support := by
    rw [X_eq_monomial_one_fin2 0, X_eq_monomial_one_fin2 1, Finset.disjoint_left]
    intro m h1 h2
    rw [support_monomial_one_fin2] at h1 h2
    rw [Finset.mem_singleton] at h1 h2
    have h := congrArg (fun g : Fin 2 →₀ ℕ => g 0) (h1.symm.trans h2)
    simp at h
  rw [weightedOrd_add_of_disjoint_support _ hdisj, weightedOrd_X, weightedOrd_X,
    min_cast_nat_fin2]
  simp

/-- **`(c, d)`-weighted order of `(s + t)^k` is `k · min c d`.** -/
theorem weightedOrd_X0_add_X1_pow (c d k : ℕ) :
    weightedOrd ![c, d] ((X 0 + X 1 : MvPolynomial (Fin 2) ℚ) ^ k) =
      ((k * min c d : ℕ) : ℕ∞) := by
  rw [weightedOrd_pow_eq, weightedOrd_X0_add_X1]
  simp only [nsmul_eq_mul]
  norm_cast

/-- A nonzero numeral times a `k`-th power: `ord_w(n · p^k) = k • ord_w p`. -/
private theorem weightedOrd_numeral_mul_pow (c d : ℕ) {n : ℕ} [n.AtLeastTwo]
    (hn : (OfNat.ofNat n : ℚ) ≠ 0) (p : MvPolynomial (Fin 2) ℚ) (k : ℕ) :
    weightedOrd ![c, d] (OfNat.ofNat n * p ^ k : MvPolynomial (Fin 2) ℚ) =
      k • weightedOrd ![c, d] p := by
  rw [weightedOrd_mul_eq, weightedOrd_numeral (n := n) hn, zero_add, weightedOrd_pow_eq]

/-- Lower bound for a five-term sum. -/
private theorem weightedOrd_five_add_ge (w : Fin 2 → ℕ) {n : ℕ∞}
    (p q r s u : MvPolynomial (Fin 2) ℚ)
    (hp : n ≤ weightedOrd w p) (hq : n ≤ weightedOrd w q) (hr : n ≤ weightedOrd w r)
    (hs : n ≤ weightedOrd w s) (hu : n ≤ weightedOrd w u) :
    n ≤ weightedOrd w (((p + q) + r) + s + u) := by
  have h1 : n ≤ weightedOrd w (p + q) := le_trans (le_min hp hq) (weightedOrd_add_ge w p q)
  have h2 : n ≤ weightedOrd w ((p + q) + r) :=
    le_trans (le_min h1 hr) (weightedOrd_add_ge w (p + q) r)
  have h3 : n ≤ weightedOrd w (((p + q) + r) + s) :=
    le_trans (le_min h2 hs) (weightedOrd_add_ge w ((p + q) + r) s)
  exact le_trans (le_min h3 hu) (weightedOrd_add_ge w (((p + q) + r) + s) u)

/-- Strict lower bound for a five-term sum. -/
private theorem weightedOrd_five_add_gt (w : Fin 2 → ℕ) {n : ℕ∞}
    (p q r s u : MvPolynomial (Fin 2) ℚ)
    (hp : n < weightedOrd w p) (hq : n < weightedOrd w q) (hr : n < weightedOrd w r)
    (hs : n < weightedOrd w s) (hu : n < weightedOrd w u) :
    n < weightedOrd w (((p + q) + r) + s + u) := by
  have h1 : n < weightedOrd w (p + q) :=
    lt_of_lt_of_le (lt_min hp hq) (weightedOrd_add_ge w p q)
  have h2 : n < weightedOrd w ((p + q) + r) :=
    lt_of_lt_of_le (lt_min h1 hr) (weightedOrd_add_ge w (p + q) r)
  have h3 : n < weightedOrd w (((p + q) + r) + s) :=
    lt_of_lt_of_le (lt_min h2 hs) (weightedOrd_add_ge w ((p + q) + r) s)
  exact lt_of_lt_of_le (lt_min h3 hu) (weightedOrd_add_ge w (((p + q) + r) + s) u)

end CancellationToolkit

/-! ## 2. The cancellation criterion for `Δ = 4 f³ + 27 g²` -/

section CancellationCriterion

/-- **Unconditional lower bound.**  The weighted order of `Δ = 4 f³ + 27 g²` is at least
`min (3·ord f) (2·ord g)`: leading cancellation can only raise the order. -/
theorem weightedOrd_disc_ge_min (c d : ℕ) (f g : MvPolynomial (Fin 2) ℚ) :
    min ((3 : ℕ) • weightedOrd ![c, d] f) ((2 : ℕ) • weightedOrd ![c, d] g) ≤
      weightedOrd ![c, d] (weierstrassDiscriminant f g) := by
  have hΔ : weierstrassDiscriminant f g = 4 * f ^ 3 + 27 * g ^ 2 := rfl
  have h4 : weightedOrd ![c, d] (4 * f ^ 3 : MvPolynomial (Fin 2) ℚ) =
      (3 : ℕ) • weightedOrd ![c, d] f := by
    have hnum : (4 : MvPolynomial (Fin 2) ℚ) = C (4 : ℚ) := (map_ofNat C 4).symm
    rw [hnum, weightedOrd_mul_eq, weightedOrd_C_of_ne_zero _ (by norm_num), zero_add,
      weightedOrd_pow_eq]
  have h27 : weightedOrd ![c, d] (27 * g ^ 2 : MvPolynomial (Fin 2) ℚ) =
      (2 : ℕ) • weightedOrd ![c, d] g := by
    have hnum : (27 : MvPolynomial (Fin 2) ℚ) = C (27 : ℚ) := (map_ofNat C 27).symm
    rw [hnum, weightedOrd_mul_eq, weightedOrd_C_of_ne_zero _ (by norm_num), zero_add,
      weightedOrd_pow_eq]
  have hge := weightedOrd_add_ge ![c, d] (4 * f ^ 3 : MvPolynomial (Fin 2) ℚ)
    (27 * g ^ 2 : MvPolynomial (Fin 2) ℚ)
  rw [h4, h27] at hge
  rw [hΔ]
  exact hge

/-- **Weighted order of the leading discriminant term.**  With `ord f = x`, `ord g = y`, the term
`4 F³ + 27 G²` built from the initial forms has weighted order exactly `min (3x) (2y)` when it is
nonzero. -/
private theorem weightedOrd_cancLead (c d x y : ℕ) {f g : MvPolynomial (Fin 2) ℚ}
    (hfx : weightedOrd ![c, d] f = (x : ℕ∞)) (hgy : weightedOrd ![c, d] g = (y : ℕ∞))
    (hne : 4 * (initialForm ![c, d] f) ^ 3 + 27 * (initialForm ![c, d] g) ^ 2 ≠ 0) :
    weightedOrd ![c, d] (4 * (initialForm ![c, d] f) ^ 3 + 27 * (initialForm ![c, d] g) ^ 2) =
      ((min (3 * x) (2 * y) : ℕ) : ℕ∞) := by
  have hF : IsWeightedHomogeneous ![c, d] (initialForm ![c, d] f) x := by
    have h := initialForm_isWeightedHomogeneous ![c, d] f
    rwa [hfx, ENat.toNat_natCast] at h
  have hG : IsWeightedHomogeneous ![c, d] (initialForm ![c, d] g) y := by
    have h := initialForm_isWeightedHomogeneous ![c, d] g
    rwa [hgy, ENat.toNat_natCast] at h
  have hA : IsWeightedHomogeneous ![c, d] (4 * (initialForm ![c, d] f) ^ 3) (3 * x) := by
    have h := (hF.pow 3).C_mul (4 : ℚ)
    rwa [map_ofNat C 4] at h
  have hB : IsWeightedHomogeneous ![c, d] (27 * (initialForm ![c, d] g) ^ 2) (2 * y) := by
    have h := (hG.pow 2).C_mul (27 : ℚ)
    rwa [map_ofNat C 27] at h
  by_cases hordxy : 3 * x = 2 * y
  · have hhom : IsWeightedHomogeneous ![c, d]
        (4 * (initialForm ![c, d] f) ^ 3 + 27 * (initialForm ![c, d] g) ^ 2) (3 * x) := by
      have hB' : IsWeightedHomogeneous ![c, d] (27 * (initialForm ![c, d] g) ^ 2) (3 * x) := by
        have h := hB
        rw [← hordxy] at h
        exact h
      exact hA.add hB'
    rw [weightedOrd_eq_of_isWeightedHomogeneous ![c, d] hne hhom, min_eq_left (le_of_eq hordxy)]
  · have h4 : weightedOrd ![c, d] (4 * (initialForm ![c, d] f) ^ 3) = ((3 * x : ℕ) : ℕ∞) := by
      rw [weightedOrd_numeral_mul_pow c d (n := 4) (by norm_num) (initialForm ![c, d] f) 3,
        weightedOrd_initialForm, hfx, nsmul_natCast_eq 3 x]
    have h27 : weightedOrd ![c, d] (27 * (initialForm ![c, d] g) ^ 2) = ((2 * y : ℕ) : ℕ∞) := by
      rw [weightedOrd_numeral_mul_pow c d (n := 27) (by norm_num) (initialForm ![c, d] g) 2,
        weightedOrd_initialForm, hgy, nsmul_natCast_eq 2 y]
    have hneord : weightedOrd ![c, d] (4 * (initialForm ![c, d] f) ^ 3) ≠
        weightedOrd ![c, d] (27 * (initialForm ![c, d] g) ^ 2) := by
      rw [h4, h27]
      intro hcontra
      exact hordxy (ENat.natCast_inj.mp hcontra)
    rw [weightedOrd_add_eq_of_ne ![c, d] hneord, h4, h27, min_cast_nat_fin2]

/-- **The initial-form decomposition of the discriminant.**  With `F = initialForm f`,
`G = initialForm g`, `f' = f − F`, `g' = g − G`:

    Δ = (4 F³ + 27 G²) + (12 F² f' + 12 F f'² + 4 f'³ + 54 G g' + 27 g'²). -/
theorem disc_decomp_eq (c d : ℕ) (f g : MvPolynomial (Fin 2) ℚ) :
    weierstrassDiscriminant f g =
      (4 * (initialForm ![c, d] f) ^ 3 + 27 * (initialForm ![c, d] g) ^ 2)
        + (12 * (initialForm ![c, d] f) ^ 2 * (f - initialForm ![c, d] f)
          + 12 * (initialForm ![c, d] f) * (f - initialForm ![c, d] f) ^ 2
          + 4 * (f - initialForm ![c, d] f) ^ 3
          + 54 * (initialForm ![c, d] g) * (g - initialForm ![c, d] g)
          + 27 * (g - initialForm ![c, d] g) ^ 2) := by
  have h := weierstrassDiscriminant_add_decomp (R := MvPolynomial (Fin 2) ℚ)
    (initialForm ![c, d] f) (f - initialForm ![c, d] f)
    (initialForm ![c, d] g) (g - initialForm ![c, d] g)
  have h1 : initialForm ![c, d] f + (f - initialForm ![c, d] f) = f := by ring
  have h2 : initialForm ![c, d] g + (g - initialForm ![c, d] g) = g := by ring
  rw [h1, h2] at h
  exact h

/-- **The remainder of the initial-form decomposition sits strictly above
`min (3·ord f) (2·ord g)`.** -/
private theorem disc_rest_gt (c d x y : ℕ) {f g : MvPolynomial (Fin 2) ℚ}
    (hfx : weightedOrd ![c, d] f = (x : ℕ∞)) (hgy : weightedOrd ![c, d] g = (y : ℕ∞)) :
    ((min (3 * x) (2 * y) : ℕ) : ℕ∞) <
      weightedOrd ![c, d]
        (12 * (initialForm ![c, d] f) ^ 2 * (f - initialForm ![c, d] f)
          + 12 * (initialForm ![c, d] f) * (f - initialForm ![c, d] f) ^ 2
          + 4 * (f - initialForm ![c, d] f) ^ 3
          + 54 * (initialForm ![c, d] g) * (g - initialForm ![c, d] g)
          + 27 * (g - initialForm ![c, d] g) ^ 2) := by
  set F : MvPolynomial (Fin 2) ℚ := initialForm ![c, d] f with hF
  set G : MvPolynomial (Fin 2) ℚ := initialForm ![c, d] g with hG
  set fr : MvPolynomial (Fin 2) ℚ := f - F with hfr
  set gr : MvPolynomial (Fin 2) ℚ := g - G with hgr
  have hFord : weightedOrd ![c, d] F = (x : ℕ∞) := by
    rw [hF]
    exact (weightedOrd_initialForm c d f).trans hfx
  have hGord : weightedOrd ![c, d] G = (y : ℕ∞) := by
    rw [hG]
    exact (weightedOrd_initialForm c d g).trans hgy
  have hfne : f ≠ 0 := by
    rintro rfl
    rw [weightedOrd_zero] at hfx
    exact ENat.natCast_ne_top x hfx.symm
  have hgne : g ≠ 0 := by
    rintro rfl
    rw [weightedOrd_zero] at hgy
    exact ENat.natCast_ne_top y hgy.symm
  have hfrgt : (x : ℕ∞) < weightedOrd ![c, d] fr := by
    rw [hfr, hF, ← hfx]
    exact weightedOrd_sub_initialForm_gt c d hfne
  have hgrgt : (y : ℕ∞) < weightedOrd ![c, d] gr := by
    rw [hgr, hG, ← hgy]
    exact weightedOrd_sub_initialForm_gt c d hgne
  have hxne : ((x : ℕ) : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top x
  have hyne : ((y : ℕ) : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top y
  have hx2ne : (2 : ℕ) • ((x : ℕ) : ℕ∞) ≠ ⊤ := two_smul_ne_top hxne
  have hy2ne : (2 : ℕ) • ((y : ℕ) : ℕ∞) ≠ ⊤ := two_smul_ne_top hyne
  have ht1 : weightedOrd ![c, d] (12 * F ^ 2 * fr) =
      (2 : ℕ) • ((x : ℕ) : ℕ∞) + weightedOrd ![c, d] fr := by
    rw [weightedOrd_mul_eq, weightedOrd_mul_eq, weightedOrd_numeral (n := 12) (by norm_num),
      zero_add, weightedOrd_pow_eq, hFord]
  have ht2 : weightedOrd ![c, d] (12 * F * fr ^ 2) =
      ((x : ℕ) : ℕ∞) + (2 : ℕ) • weightedOrd ![c, d] fr := by
    rw [weightedOrd_mul_eq, weightedOrd_mul_eq, weightedOrd_numeral (n := 12) (by norm_num),
      zero_add, hFord, weightedOrd_pow_eq]
  have ht3 : weightedOrd ![c, d] (4 * fr ^ 3) = (3 : ℕ) • weightedOrd ![c, d] fr := by
    rw [weightedOrd_mul_eq, weightedOrd_numeral (n := 4) (by norm_num), zero_add,
      weightedOrd_pow_eq]
  have ht4 : weightedOrd ![c, d] (54 * G * gr) =
      ((y : ℕ) : ℕ∞) + weightedOrd ![c, d] gr := by
    rw [weightedOrd_mul_eq, weightedOrd_mul_eq, weightedOrd_numeral (n := 54) (by norm_num),
      zero_add, hGord]
  have ht5 : weightedOrd ![c, d] (27 * gr ^ 2) = (2 : ℕ) • weightedOrd ![c, d] gr := by
    rw [weightedOrd_mul_eq, weightedOrd_numeral (n := 27) (by norm_num), zero_add,
      weightedOrd_pow_eq]
  have hmn1 : ((min (3 * x) (2 * y) : ℕ) : ℕ∞) ≤ ((3 * x : ℕ) : ℕ∞) :=
    ENat.natCast_le_natCast.mpr (min_le_left _ _)
  have hmn2 : ((min (3 * x) (2 * y) : ℕ) : ℕ∞) ≤ ((2 * y : ℕ) : ℕ∞) :=
    ENat.natCast_le_natCast.mpr (min_le_right _ _)
  have hb1 : ((3 * x : ℕ) : ℕ∞) < weightedOrd ![c, d] (12 * F ^ 2 * fr) := by
    rw [ht1]
    have heq : (2 : ℕ) • ((x : ℕ) : ℕ∞) + ((x : ℕ) : ℕ∞) = ((3 * x : ℕ) : ℕ∞) := by
      rw [nsmul_natCast_eq 2 x, natCast_add_natCast, show 2 * x + x = 3 * x from by omega]
    rw [← heq]
    exact (ENat.add_lt_add_iff_left hx2ne).mpr hfrgt
  have hb2 : ((3 * x : ℕ) : ℕ∞) < weightedOrd ![c, d] (12 * F * fr ^ 2) := by
    rw [ht2]
    have h2f : (2 : ℕ) • ((x : ℕ) : ℕ∞) < (2 : ℕ) • weightedOrd ![c, d] fr :=
      two_smul_lt_two_smul hxne hfrgt
    have heq : ((x : ℕ) : ℕ∞) + (2 : ℕ) • ((x : ℕ) : ℕ∞) = ((3 * x : ℕ) : ℕ∞) := by
      rw [nsmul_natCast_eq 2 x, natCast_add_natCast, show x + 2 * x = 3 * x from by omega]
    rw [← heq]
    exact (ENat.add_lt_add_iff_left hxne).mpr h2f
  have hb3 : ((3 * x : ℕ) : ℕ∞) < weightedOrd ![c, d] (4 * fr ^ 3) := by
    rw [ht3]
    have h := three_smul_lt_three_smul hxne hfrgt
    rwa [nsmul_natCast_eq 3 x] at h
  have hb4 : ((2 * y : ℕ) : ℕ∞) < weightedOrd ![c, d] (54 * G * gr) := by
    rw [ht4]
    have heq : ((y : ℕ) : ℕ∞) + ((y : ℕ) : ℕ∞) = ((2 * y : ℕ) : ℕ∞) := by
      rw [natCast_add_natCast, show y + y = 2 * y from by omega]
    rw [← heq]
    exact (ENat.add_lt_add_iff_left hyne).mpr hgrgt
  have hb5 : ((2 * y : ℕ) : ℕ∞) < weightedOrd ![c, d] (27 * gr ^ 2) := by
    rw [ht5]
    have h := two_smul_lt_two_smul hyne hgrgt
    rwa [nsmul_natCast_eq 2 y] at h
  exact weightedOrd_five_add_gt ![c, d] (12 * F ^ 2 * fr) (12 * F * fr ^ 2) (4 * fr ^ 3)
    (54 * G * gr) (27 * gr ^ 2) (lt_of_le_of_lt hmn1 hb1) (lt_of_le_of_lt hmn1 hb2)
    (lt_of_le_of_lt hmn1 hb3) (lt_of_le_of_lt hmn2 hb4) (lt_of_le_of_lt hmn2 hb5)

/-- **Non-cancellation: the discriminant order is `min (3·ord f) (2·ord g)`.**  If the initial
forms satisfy `4 F³ + 27 G² ≠ 0`, the two summands of `Δ = 4f³ + 27g²` do not cancel at the
leading level and `ord_w(Δ) = min (3·ord f) (2·ord g)` exactly. -/
theorem weightedOrd_disc_eq_min_of_initialForm_ne (c d x y : ℕ) {f g : MvPolynomial (Fin 2) ℚ}
    (hfx : weightedOrd ![c, d] f = (x : ℕ∞)) (hgy : weightedOrd ![c, d] g = (y : ℕ∞))
    (hne : 4 * (initialForm ![c, d] f) ^ 3 + 27 * (initialForm ![c, d] g) ^ 2 ≠ 0) :
    weightedOrd ![c, d] (weierstrassDiscriminant f g) = ((min (3 * x) (2 * y) : ℕ) : ℕ∞) := by
  have hlead := weightedOrd_cancLead c d x y hfx hgy hne
  have hgt := disc_rest_gt c d x y hfx hgy
  rw [disc_decomp_eq c d f g]
  set R : MvPolynomial (Fin 2) ℚ :=
      12 * (initialForm ![c, d] f) ^ 2 * (f - initialForm ![c, d] f)
        + 12 * (initialForm ![c, d] f) * (f - initialForm ![c, d] f) ^ 2
        + 4 * (f - initialForm ![c, d] f) ^ 3
        + 54 * (initialForm ![c, d] g) * (g - initialForm ![c, d] g)
        + 27 * (g - initialForm ![c, d] g) ^ 2 with hR
  have hneord : weightedOrd ![c, d]
        (4 * (initialForm ![c, d] f) ^ 3 + 27 * (initialForm ![c, d] g) ^ 2) ≠
      weightedOrd ![c, d] R := by
    rw [hlead]
    exact ne_of_lt hgt
  rw [weightedOrd_add_eq_of_ne ![c, d] hneord, hlead]
  exact min_eq_left (le_of_lt hgt)

/-- **Cancellation raises the order strictly.**  If `3·ord f = 2·ord g` and the initial forms
cancel (`4 F³ + 27 G² = 0`), then `ord_w(Δ) > 3·ord f`: the naive `min (3·ord f) (2·ord g)` is a
*strict* lower bound, so the ratio computed from `min` over-estimates `a(E_w)/ord_w(Δ)`. -/
theorem weightedOrd_disc_gt_min_of_initialForm_eq (c d x y : ℕ) {f g : MvPolynomial (Fin 2) ℚ}
    (hfx : weightedOrd ![c, d] f = (x : ℕ∞)) (hgy : weightedOrd ![c, d] g = (y : ℕ∞))
    (hord : 3 * x = 2 * y)
    (hcancel : 4 * (initialForm ![c, d] f) ^ 3 + 27 * (initialForm ![c, d] g) ^ 2 = 0) :
    ((3 * x : ℕ) : ℕ∞) < weightedOrd ![c, d] (weierstrassDiscriminant f g) := by
  have hgt := disc_rest_gt c d x y hfx hgy
  rw [disc_decomp_eq c d f g, hcancel, zero_add]
  rwa [show ((min (3 * x) (2 * y) : ℕ) : ℕ∞) = ((3 * x : ℕ) : ℕ∞) by rw [← hord, min_self]] at hgt

end CancellationCriterion

/-! ## 3. The second-order lower bound in the cancellation regime -/

section SecondOrder

/-- **Second-order lower bound.**  When the initial forms cancel, the pair has the shape
`f = −3 H² + f'`, `g = 2 H³ + g'`; with `ord H = k`, `ord f' = x'`, `ord g' = y'` one has

    ord_w(Δ) ≥ min (min (min (min (4k + x') (3k + y')) (2k + 2x')) (3x')) (2y'),

which replaces the naive order `6k` by the order of the *next* pair of initial forms. -/
theorem weightedOrd_disc_ge_second_order (c d k x' y' : ℕ) {H f' g' : MvPolynomial (Fin 2) ℚ}
    (hH : weightedOrd ![c, d] H = (k : ℕ∞)) (hx' : weightedOrd ![c, d] f' = (x' : ℕ∞))
    (hy' : weightedOrd ![c, d] g' = (y' : ℕ∞)) :
    ((min (min (min (min (4 * k + x') (3 * k + y')) (2 * k + 2 * x')) (3 * x')) (2 * y') : ℕ)
        : ℕ∞) ≤
      weightedOrd ![c, d] (weierstrassDiscriminant (-3 * H ^ 2 + f') (2 * H ^ 3 + g')) := by
  rw [weierstrassDiscriminant_cancel_decomp, sub_eq_add_neg]
  have h1 : weightedOrd ![c, d] (108 * H ^ 4 * f') = ((4 * k + x' : ℕ) : ℕ∞) := by
    rw [weightedOrd_mul_eq, weightedOrd_mul_eq, weightedOrd_numeral (n := 108) (by norm_num),
      zero_add, weightedOrd_pow_eq, hH, hx', nsmul_natCast_eq 4 k, natCast_add_natCast]
  have h2 : weightedOrd ![c, d] (108 * H ^ 3 * g') = ((3 * k + y' : ℕ) : ℕ∞) := by
    rw [weightedOrd_mul_eq, weightedOrd_mul_eq, weightedOrd_numeral (n := 108) (by norm_num),
      zero_add, weightedOrd_pow_eq, hH, hy', nsmul_natCast_eq 3 k, natCast_add_natCast]
  have h3 : weightedOrd ![c, d] (-(36 * H ^ 2 * f' ^ 2)) = ((2 * k + 2 * x' : ℕ) : ℕ∞) := by
    rw [weightedOrd_neg, weightedOrd_mul_eq, weightedOrd_mul_eq,
      weightedOrd_numeral (n := 36) (by norm_num), zero_add, weightedOrd_pow_eq,
      weightedOrd_pow_eq, hH, hx', nsmul_natCast_eq 2 k, nsmul_natCast_eq 2 x',
      natCast_add_natCast]
  have h4 : weightedOrd ![c, d] (4 * f' ^ 3) = ((3 * x' : ℕ) : ℕ∞) := by
    rw [weightedOrd_mul_eq, weightedOrd_numeral (n := 4) (by norm_num), zero_add,
      weightedOrd_pow_eq, hx', nsmul_natCast_eq 3 x']
  have h5 : weightedOrd ![c, d] (27 * g' ^ 2) = ((2 * y' : ℕ) : ℕ∞) := by
    rw [weightedOrd_mul_eq, weightedOrd_numeral (n := 27) (by norm_num), zero_add,
      weightedOrd_pow_eq, hy', nsmul_natCast_eq 2 y']
  refine weightedOrd_five_add_ge ![c, d] (108 * H ^ 4 * f') (108 * H ^ 3 * g')
    (-(36 * H ^ 2 * f' ^ 2)) (4 * f' ^ 3) (27 * g' ^ 2) ?_ ?_ ?_ ?_ ?_
  · rw [h1]; exact ENat.natCast_le_natCast.mpr (by omega)
  · rw [h2]; exact ENat.natCast_le_natCast.mpr (by omega)
  · rw [h3]; exact ENat.natCast_le_natCast.mpr (by omega)
  · rw [h4]; exact ENat.natCast_le_natCast.mpr (by omega)
  · rw [h5]; exact ENat.natCast_le_natCast.mpr (by omega)

end SecondOrder

/-! ## 4. The ratio transfer theorem (the exact missing hypothesis) -/

section RatioTransfer

/-- **Reduction theorem for the cancellation regime.**  Let `x` be the `(c, d)`-weighted order of
`f` (so the `f`-term engine applies when `x ≤ α c`, `x ≤ β d`), `E = a + b + c + d −
min (min (2b) (3a)) (x + a)` the log discrepancy, and `ν = ord_w(Δ)`.  If the *cancellation slack*
is bounded by `ν ≤ λ · 3x` (`λ = 1` is the non-cancellation case), then

    a(E)/ord_E(Δ) ≥ (4(α+β) − αβ) / (12 α β λ),

i.e. `1/(756 λ)` at `(α, β) = (7, 9)`.  This identifies the missing hypothesis of the general
`f ≠ 0` cancellation bound: a bound on `ν / min (3·ord f) (2·ord g)`. -/
theorem fNeZero_ratio_of_disc_le (α β a b c d x ν lam : ℕ) (hα : 0 < α) (hβ : 0 < β)
    (hx : 0 < x) (hnc : x ≤ α * c) (hnd : x ≤ β * d)
    (hcanon : 1 ≤ a + b + c + d - min (min (2 * b) (3 * a)) (x + a))
    (hle : ν ≤ lam * (3 * x)) :
    ((4 * (α + β) - α * β : ℕ) : ℚ) * (ν : ℚ) ≤
      ((a + b + c + d - min (min (2 * b) (3 * a)) (x + a) : ℕ) : ℚ) *
        (12 * (α : ℚ) * (β : ℚ) * (lam : ℚ)) := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = a + b + c + d - min (min (2 * b) (3 * a)) (x + a) := ⟨_, rfl⟩
  have h := fNeZero_weight_bound α β a b c d x hnc hnd hcanon
  rw [← hE] at h
  set K : ℕ := 4 * (α + β) - α * β with hK
  have h1 : K * ν ≤ K * (lam * (3 * x)) := mul_le_mul_right hle K
  have h2 : K * (lam * (3 * x)) = 3 * lam * (x * K) := by rw [hK]; ring
  have h3 : 3 * lam * (x * K) ≤ 3 * lam * (4 * (α * β * E)) := mul_le_mul_right h (3 * lam)
  have h4 : 3 * lam * (4 * (α * β * E)) = E * (12 * (α * β * lam)) := by ring
  have hnat : K * ν ≤ E * (12 * (α * β * lam)) := by omega
  rw [← hE]
  calc ((K : ℕ) : ℚ) * (ν : ℚ) = ((K * ν : ℕ) : ℚ) := by push_cast <;> ring
    _ ≤ ((E * (12 * (α * β * lam)) : ℕ) : ℚ) := by exact_mod_cast hnat
    _ = (E : ℚ) * (12 * (α : ℚ) * (β : ℚ) * (lam : ℚ)) := by push_cast <;> ring

end RatioTransfer

/-! ## 5. Two explicit cancellation-regime families with the same `(ord f, ord g)` -/

section CancellationFamilies

/-- **Family D1 (no cancellation)**: `f = −3 (s + t)²`. -/
noncomputable def fD1Base : MvPolynomial (Fin 2) ℚ := -3 * (X 0 + X 1) ^ 2

/-- **Family D1 (no cancellation)**: `g = (s + t)³`. -/
noncomputable def gD1Base : MvPolynomial (Fin 2) ℚ := (X 0 + X 1) ^ 3

/-- **Family D2 (cancellation)**: `f = 3 (s + t)² ((s + t) − 1)`. -/
noncomputable def fD2Base : MvPolynomial (Fin 2) ℚ := 3 * (X 0 + X 1) ^ 2 * (X 0 + X 1 - 1)

/-- **Family D2 (cancellation)**: `g = 2 (s + t)³`. -/
noncomputable def gD2Base : MvPolynomial (Fin 2) ℚ := 2 * (X 0 + X 1) ^ 3

/-- The `(c, d)`-weighted order of `fD1Base = −3 (s + t)²` is `2 min c d`. -/
theorem weightedOrd_fD1Base (c d : ℕ) :
    weightedOrd ![c, d] fD1Base = ((2 * min c d : ℕ) : ℕ∞) := by
  rw [fD1Base, weightedOrd_mul_eq, weightedOrd_neg, weightedOrd_numeral (n := 3) (by norm_num),
    zero_add, weightedOrd_pow_eq, weightedOrd_X0_add_X1, nsmul_natCast_eq 2 (min c d)]

/-- The `(c, d)`-weighted order of `gD1Base = (s + t)³` is `3 min c d`. -/
theorem weightedOrd_gD1Base (c d : ℕ) :
    weightedOrd ![c, d] gD1Base = ((3 * min c d : ℕ) : ℕ∞) := by
  rw [gD1Base, weightedOrd_pow_eq, weightedOrd_X0_add_X1, nsmul_natCast_eq 3 (min c d)]

/-- The `(c, d)`-weighted order of `fD2Base = 3 (s + t)² ((s + t) − 1)` is `2 min c d`: the
factor `(s + t) − 1` has nonzero constant term, hence order `0`. -/
theorem weightedOrd_fD2Base (c d : ℕ) :
    weightedOrd ![c, d] fD2Base = ((2 * min c d : ℕ) : ℕ∞) := by
  have hc1 : (X 0 + X 1 - 1 : MvPolynomial (Fin 2) ℚ).constantCoeff ≠ 0 := by
    have h : (X 0 + X 1 - 1 : MvPolynomial (Fin 2) ℚ).constantCoeff = -1 := by
      simp [MvPolynomial.constantCoeff_X]
    rw [h]
    norm_num
  have hu1 : weightedOrd ![c, d] (X 0 + X 1 - 1 : MvPolynomial (Fin 2) ℚ) = 0 :=
    weightedOrd_eq_zero_of_constantCoeff hc1
  rw [fD2Base, weightedOrd_mul_eq, weightedOrd_mul_eq, weightedOrd_numeral (n := 3) (by norm_num),
    zero_add, weightedOrd_pow_eq, weightedOrd_X0_add_X1, nsmul_natCast_eq 2 (min c d), hu1,
    add_zero]

/-- The `(c, d)`-weighted order of `gD2Base = 2 (s + t)³` is `3 min c d`. -/
theorem weightedOrd_gD2Base (c d : ℕ) :
    weightedOrd ![c, d] gD2Base = ((3 * min c d : ℕ) : ℕ∞) := by
  rw [gD2Base, weightedOrd_mul_eq, weightedOrd_numeral (n := 2) (by norm_num), zero_add,
    weightedOrd_pow_eq, weightedOrd_X0_add_X1, nsmul_natCast_eq 3 (min c d)]

/-- The D1 discriminant is `−81 (s + t)⁶` (no cancellation: `4(−3)³ + 27·1² = −81`). -/
theorem discD1_eq :
    weierstrassDiscriminant fD1Base gD1Base = -81 * (X 0 + X 1) ^ 6 := by
  rw [weierstrassDiscriminant, fD1Base, gD1Base]
  ring

/-- The D2 discriminant is `108 (s + t)⁷ ((s + t)² − 3(s + t) + 3)`: the initial forms cancel and
the remaining terms are pulled out of `u⁶` exactly. -/
theorem discD2_eq :
    weierstrassDiscriminant fD2Base gD2Base =
      108 * (X 0 + X 1) ^ 7 * ((X 0 + X 1) ^ 2 - 3 * (X 0 + X 1) + 3) := by
  rw [weierstrassDiscriminant, fD2Base, gD2Base]
  ring

/-- **`ord_w(Δ_D1) = 6 min c d`.** -/
theorem weightedOrd_Δ_D1 (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] (baseLift (weierstrassDiscriminant fD1Base gD1Base)) =
      ((6 * min c d : ℕ) : ℕ∞) := by
  rw [weightedOrd_baseLift, discD1_eq, weightedOrd_mul_eq, weightedOrd_neg,
    weightedOrd_numeral (n := 81) (by norm_num), zero_add, weightedOrd_pow_eq,
    weightedOrd_X0_add_X1, nsmul_natCast_eq 6 (min c d)]

/-- **`ord_w(Δ_D2) = 7 min c d`** — one full `min c d` more than the naive
`min (3·ord f) (2·ord g) = 6 min c d`: the leading cancellation raises the discriminant order. -/
theorem weightedOrd_Δ_D2 (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] (baseLift (weierstrassDiscriminant fD2Base gD2Base)) =
      ((7 * min c d : ℕ) : ℕ∞) := by
  have hc3 : ((X 0 + X 1) ^ 2 - 3 * (X 0 + X 1) + 3 : MvPolynomial (Fin 2) ℚ).constantCoeff ≠ 0 := by
    have h3 : ((3 : MvPolynomial (Fin 2) ℚ)).constantCoeff = 3 := by
      rw [show (3 : MvPolynomial (Fin 2) ℚ) = C (3 : ℚ) from (map_ofNat C 3).symm]
      exact MvPolynomial.constantCoeff_C (3 : ℚ)
    have h : ((X 0 + X 1) ^ 2 - 3 * (X 0 + X 1) + 3 : MvPolynomial (Fin 2) ℚ).constantCoeff = 3 := by
      simp [MvPolynomial.constantCoeff_X, h3]
    rw [h]
    norm_num
  have hunit : weightedOrd ![c, d]
      ((X 0 + X 1) ^ 2 - 3 * (X 0 + X 1) + 3 : MvPolynomial (Fin 2) ℚ) = 0 :=
    weightedOrd_eq_zero_of_constantCoeff hc3
  rw [weightedOrd_baseLift, discD2_eq, weightedOrd_mul_eq, weightedOrd_mul_eq,
    weightedOrd_numeral (n := 108) (by norm_num), zero_add, weightedOrd_pow_eq,
    weightedOrd_X0_add_X1, nsmul_natCast_eq 7 (min c d), hunit, add_zero]

/-- Exact `![a, b, c, d]`-weighted order of the D1 (and D2) Weierstrass equation: both families
have `ord f = 2 min c d`, `ord g = 3 min c d`, so the equation order is
`min (min (min (2b) (3a)) (2 min c d + a)) (3 min c d)`. -/
theorem weightedOrd_P_D1 (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] (weierstrassTotalEq fD1Base gD1Base) =
      ((min (min (min (2 * b) (3 * a)) (2 * min c d + a)) (3 * min c d) : ℕ) : ℕ∞) := by
  rw [weightedOrd_weierstrassTotalEq_eq_min, weightedOrd_fD1Base, weightedOrd_gD1Base]
  norm_cast

/-- Exact `![a, b, c, d]`-weighted order of the D2 Weierstrass equation (same formula as D1). -/
theorem weightedOrd_P_D2 (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] (weierstrassTotalEq fD2Base gD2Base) =
      ((min (min (min (2 * b) (3 * a)) (2 * min c d + a)) (3 * min c d) : ℕ) : ℕ∞) := by
  rw [weightedOrd_weierstrassTotalEq_eq_min, weightedOrd_fD2Base, weightedOrd_gD2Base]
  norm_cast

/-- Arithmetic core shared by the two families: whenever the equation order `m` satisfies
`m ≤ 3a`, `m ≤ 2b`, `m ≤ 2r + a`, `m ≤ 3r`, the log discrepancy dominates `(3/2) r`. -/
private theorem cancellation_D_ratio_core (a b c d m r : ℕ) (hm3a : m ≤ 3 * a) (hm2b : m ≤ 2 * b)
    (hmxa : m ≤ 2 * r + a) (hmr : m ≤ 3 * r) (hcd : 2 * r ≤ c + d)
    (hXm : m ≤ a + b + c + d) :
    3 * r ≤ 2 * (a + b + c + d - m) := by
  omega

/-- **Family D1 (no cancellation): `a(E)/ord_E(Δ) ≥ 1/4`.** -/
theorem lct_fNeZero_D1_ratio_ge (a b c d : ℕ) (hpos : 0 < min c d)
    (hcanon : 1 ≤ (a + b + c + d) -
      (weightedOrd ![a, b, c, d] (weierstrassTotalEq fD1Base gD1Base)).toNat) :
    (1 / 4 : ℚ) ≤
      (((a + b + c + d) -
        (weightedOrd ![a, b, c, d] (weierstrassTotalEq fD1Base gD1Base)).toNat : ℕ) : ℚ) /
      (((weightedOrd ![a, b, c, d]
        (baseLift (weierstrassDiscriminant fD1Base gD1Base))).toNat : ℕ) : ℚ) := by
  rw [weightedOrd_P_D1, ENat.toNat_natCast] at hcanon ⊢
  rw [weightedOrd_Δ_D1, ENat.toNat_natCast]
  set r : ℕ := min c d with hr
  set m : ℕ := min (min (min (2 * b) (3 * a)) (2 * r + a)) (3 * r) with hm
  set E : ℕ := a + b + c + d - m with hE
  have hcanon' : 1 ≤ E := by
    rw [hE, hm, hr]
    exact hcanon
  have hcore : 3 * r ≤ 2 * E := by
    refine cancellation_D_ratio_core a b c d m r ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hm]; exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    · rw [hm]; exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    · rw [hm]; exact le_trans (min_le_left _ _) (min_le_right _ _)
    · rw [hm]; exact min_le_right _ _
    · rw [hr]; omega
    · omega
  have hrpos : 0 < r := by rw [hr]; exact hpos
  have hdpos : (0 : ℚ) < ((6 * r : ℕ) : ℚ) := by
    have : 0 < 6 * r := Nat.mul_pos (by norm_num) hrpos
    exact_mod_cast this
  have hq : ((6 * r : ℕ) : ℚ) = 6 * (r : ℚ) := by push_cast <;> ring
  rw [le_div_iff₀ hdpos, hq]
  have hcq : (3 : ℚ) * (r : ℚ) ≤ 2 * (E : ℚ) := by exact_mod_cast hcore
  linarith

/-- **Family D2 (cancellation): `a(E)/ord_E(Δ) ≥ 3/14`.**  The same equation order and the same
discrepancy as D1, but the discriminant order is `7 min c d` instead of `6 min c d`. -/
theorem lct_fNeZero_D2_ratio_ge (a b c d : ℕ) (hpos : 0 < min c d)
    (hcanon : 1 ≤ (a + b + c + d) -
      (weightedOrd ![a, b, c, d] (weierstrassTotalEq fD2Base gD2Base)).toNat) :
    (3 / 14 : ℚ) ≤
      (((a + b + c + d) -
        (weightedOrd ![a, b, c, d] (weierstrassTotalEq fD2Base gD2Base)).toNat : ℕ) : ℚ) /
      (((weightedOrd ![a, b, c, d]
        (baseLift (weierstrassDiscriminant fD2Base gD2Base))).toNat : ℕ) : ℚ) := by
  rw [weightedOrd_P_D2, ENat.toNat_natCast] at hcanon ⊢
  rw [weightedOrd_Δ_D2, ENat.toNat_natCast]
  set r : ℕ := min c d with hr
  set m : ℕ := min (min (min (2 * b) (3 * a)) (2 * r + a)) (3 * r) with hm
  set E : ℕ := a + b + c + d - m with hE
  have hcanon' : 1 ≤ E := by
    rw [hE, hm, hr]
    exact hcanon
  have hcore : 3 * r ≤ 2 * E := by
    refine cancellation_D_ratio_core a b c d m r ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hm]; exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    · rw [hm]; exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    · rw [hm]; exact le_trans (min_le_left _ _) (min_le_right _ _)
    · rw [hm]; exact min_le_right _ _
    · rw [hr]; omega
    · omega
  have hrpos : 0 < r := by rw [hr]; exact hpos
  have hdpos : (0 : ℚ) < ((7 * r : ℕ) : ℚ) := by
    have : 0 < 7 * r := Nat.mul_pos (by norm_num) hrpos
    exact_mod_cast this
  have hq : ((7 * r : ℕ) : ℚ) = 7 * (r : ℚ) := by push_cast <;> ring
  rw [le_div_iff₀ hdpos, hq]
  have hcq : (3 : ℚ) * (r : ℚ) ≤ 2 * (E : ℚ) := by exact_mod_cast hcore
  linarith

/-- **Sharpness of D1 at `w = ![2, 3, 2, 2]`**: the weighted blow-up of the `𝔸⁴` model at
`(2, 3, 2, 2)` has `ord_w(P) = 6`, `ord_w(Δ) = 12`, log discrepancy `2 + 3 + 2 + 2 − 6 = 3`, and
ratio exactly `1/4`. -/
theorem lct_fNeZero_D1_sharp :
    let w : Fin 4 → ℕ := ![2, 3, 2, 2]
    weightedOrd w (weierstrassTotalEq fD1Base gD1Base) = (6 : ℕ∞) ∧
    weightedOrd w (baseLift (weierstrassDiscriminant fD1Base gD1Base)) = (12 : ℕ∞) ∧
    (∑ i : Fin 4, w i) - (weightedOrd w (weierstrassTotalEq fD1Base gD1Base)).toNat = 3 ∧
    (((∑ i : Fin 4, w i) -
        (weightedOrd w (weierstrassTotalEq fD1Base gD1Base)).toNat : ℕ) : ℚ) /
      (((weightedOrd w (baseLift (weierstrassDiscriminant fD1Base gD1Base))).toNat : ℕ) : ℚ) =
      1 / 4 := by
  intro w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [weightedOrd_P_D1]; norm_num
  · rw [weightedOrd_Δ_D1 2 3 2 2]; norm_num
  · rw [weightedOrd_P_D1]; norm_num [w, Fin.sum_univ_four]
  · rw [weightedOrd_P_D1, weightedOrd_Δ_D1 2 3 2 2]; norm_num [w, Fin.sum_univ_four]

/-- **Sharpness of D2 at `w = ![2, 3, 2, 2]`**: `ord_w(P) = 6`, `ord_w(Δ) = 14`, discrepancy `3`
and ratio `3/14` — the same weight that is sharp for D1. -/
theorem lct_fNeZero_D2_sharp :
    let w : Fin 4 → ℕ := ![2, 3, 2, 2]
    weightedOrd w (weierstrassTotalEq fD2Base gD2Base) = (6 : ℕ∞) ∧
    weightedOrd w (baseLift (weierstrassDiscriminant fD2Base gD2Base)) = (14 : ℕ∞) ∧
    (∑ i : Fin 4, w i) - (weightedOrd w (weierstrassTotalEq fD2Base gD2Base)).toNat = 3 ∧
    (((∑ i : Fin 4, w i) -
        (weightedOrd w (weierstrassTotalEq fD2Base gD2Base)).toNat : ℕ) : ℚ) /
      (((weightedOrd w (baseLift (weierstrassDiscriminant fD2Base gD2Base))).toNat : ℕ) : ℚ) =
      3 / 14 := by
  intro w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [weightedOrd_P_D2]; norm_num
  · rw [weightedOrd_Δ_D2 2 3 2 2]; norm_num
  · rw [weightedOrd_P_D2]; norm_num [w, Fin.sum_univ_four]
  · rw [weightedOrd_P_D2, weightedOrd_Δ_D2 2 3 2 2]; norm_num [w, Fin.sum_univ_four]

/-- **Leading cancellation changes the answer at equal orders.**  The two families D1 and D2 have
the *same* weighted orders of `f` and `g`, hence the *same* equation order and log discrepancy at
every weight, but their discriminant orders differ (`6 min c d` versus `7 min c d` for
`min c d > 0`) and their sharp weighted-blow-up ratios differ (`1/4` versus `3/14`).  So with
`3•ord f = 2•ord g` the naive `min (3·ord f) (2·ord g)` computation over-estimates the ratio. -/
theorem cancellation_changes_answer_D (a b c d : ℕ) (hpos : 0 < min c d) :
    weightedOrd ![a, b, c, d] (weierstrassTotalEq fD1Base gD1Base) =
        weightedOrd ![a, b, c, d] (weierstrassTotalEq fD2Base gD2Base) ∧
    weightedOrd ![a, b, c, d] (baseLift (weierstrassDiscriminant fD1Base gD1Base)) =
        ((6 * min c d : ℕ) : ℕ∞) ∧
    weightedOrd ![a, b, c, d] (baseLift (weierstrassDiscriminant fD2Base gD2Base)) =
        ((7 * min c d : ℕ) : ℕ∞) ∧
    ((6 * min c d : ℕ) : ℕ∞) < ((7 * min c d : ℕ) : ℕ∞) ∧
    (1 / 4 : ℚ) > (3 / 14 : ℚ) := by
  refine ⟨?_, weightedOrd_Δ_D1 a b c d, weightedOrd_Δ_D2 a b c d, ?_, by norm_num⟩
  · rw [weightedOrd_P_D1, weightedOrd_P_D2]
  · exact ENat.natCast_lt_natCast.mpr (by omega)

end CancellationFamilies

/-! ## 6. The cancellation slack is unbounded (no uniform ratio bound) -/

section CancellationObstruction

/-- The cancelling family `f_m = −3 s² + s^m` (`m ≥ 3`), written in the two base variables. -/
private noncomputable def slackF (m : ℕ) : MvPolynomial (Fin 2) ℚ := -3 * X 0 ^ 2 + X 0 ^ m

/-- Its partner `g = 2 s³`. -/
private noncomputable def slackG : MvPolynomial (Fin 2) ℚ := 2 * X 0 ^ 3

/-- Weighted order of `s` under the base weight `(c, 0)`. -/
private theorem weightedOrd_X0_fin2 (c : ℕ) :
    weightedOrd ![c, 0] (X 0 : MvPolynomial (Fin 2) ℚ) = ((c : ℕ) : ℕ∞) := by
  rw [weightedOrd_X]
  simp

/-- `ord_{(c,0)}(2 s³) = 3c`. -/
private theorem weightedOrd_slackG (c : ℕ) :
    weightedOrd ![c, 0] slackG = ((3 * c : ℕ) : ℕ∞) := by
  rw [slackG, weightedOrd_mul_eq, weightedOrd_numeral (n := 2) (by norm_num), zero_add,
    weightedOrd_pow_eq, weightedOrd_X0_fin2, nsmul_natCast_eq 3 c]

/-- `ord_{(c,0)}(−3 s² + s^m) = 2c` for `c > 0` and `m ≥ 3` (the two summands have distinct
orders `2c < 3c ≤ m c`). -/
private theorem weightedOrd_slackF (m c : ℕ) (hc : 0 < c) (hm : 3 ≤ m) :
    weightedOrd ![c, 0] (slackF m) = ((2 * c : ℕ) : ℕ∞) := by
  have hA : weightedOrd ![c, 0] (-3 * X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) = ((2 * c : ℕ) : ℕ∞) := by
    rw [weightedOrd_mul_eq, weightedOrd_neg, weightedOrd_numeral (n := 3) (by norm_num), zero_add,
      weightedOrd_pow_eq, weightedOrd_X0_fin2, nsmul_natCast_eq 2 c]
  have hB : weightedOrd ![c, 0] (X 0 ^ m : MvPolynomial (Fin 2) ℚ) = ((m * c : ℕ) : ℕ∞) := by
    rw [weightedOrd_pow_eq, weightedOrd_X0_fin2, nsmul_natCast_eq m c]
  have hlt : 2 * c < m * c := by
    have hsum : m * c = (m - 2) * c + 2 * c := by
      rw [← Nat.add_mul, show (m - 2) + 2 = m from by omega]
    have hpos : 0 < (m - 2) * c := Nat.mul_pos (by omega) hc
    omega
  have hne : weightedOrd ![c, 0] (-3 * X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) ≠
      weightedOrd ![c, 0] (X 0 ^ m : MvPolynomial (Fin 2) ℚ) := by
    rw [hA, hB]
    exact ne_of_lt (ENat.natCast_lt_natCast.mpr hlt)
  rw [slackF, weightedOrd_add_eq_of_ne ![c, 0] hne, hA, hB]
  exact min_eq_left (ENat.natCast_le_natCast.mpr (le_of_lt hlt))

/-- Weighted order of the slack family's Weierstrass equation at the weight `(2, 3, 2, 0)`. -/
private theorem weightedOrd_P_slack (m : ℕ) (hm : 3 ≤ m) :
    weightedOrd ![2, 3, 2, 0] (weierstrassTotalEq (slackF m) slackG) =
      ((min (min (min (2 * 3) (3 * 2)) (2 * 2 + 2)) (3 * 2) : ℕ) : ℕ∞) := by
  rw [weightedOrd_weierstrassTotalEq_eq_min, weightedOrd_slackF m 2 (by norm_num) hm,
    weightedOrd_slackG 2]
  norm_cast

/-- Lower bound for the slack family's discriminant order at the base weight `(c, 0)`:
`ord(Δ) ≥ (4 + m) c`.  Only the `≥` direction is needed (it is what makes the ratio small). -/
private theorem weightedOrd_disc_slack (m c : ℕ) (hc : 0 < c) (hm : 2 ≤ m) :
    (((4 + m) * c : ℕ) : ℕ∞) ≤
      weightedOrd ![c, 0] (weierstrassDiscriminant (slackF m) slackG) := by
  have hXc : weightedOrd ![c, 0] (X 0 : MvPolynomial (Fin 2) ℚ) = ((c : ℕ) : ℕ∞) :=
    weightedOrd_X0_fin2 c
  have hAeq : (108 * X 0 ^ 4 * X 0 ^ m : MvPolynomial (Fin 2) ℚ) = 108 * X 0 ^ (4 + m) := by
    rw [pow_add]
    ring
  have hBeq : (36 * X 0 ^ 2 * (X 0 ^ m) ^ 2 : MvPolynomial (Fin 2) ℚ) =
      36 * X 0 ^ (2 + 2 * m) := by
    rw [show (2 + 2 * m : ℕ) = 2 + m * 2 by ring, pow_add, ← pow_mul]
    ring
  have hCeq : (4 * (X 0 ^ m) ^ 3 : MvPolynomial (Fin 2) ℚ) = 4 * X 0 ^ (3 * m) := by
    rw [show (3 * m : ℕ) = m * 3 by ring, ← pow_mul]
  have hA : weightedOrd ![c, 0] (108 * X 0 ^ 4 * X 0 ^ m : MvPolynomial (Fin 2) ℚ) =
      (((4 + m) * c : ℕ) : ℕ∞) := by
    rw [hAeq, weightedOrd_mul_eq, weightedOrd_numeral (n := 108) (by norm_num), zero_add,
      weightedOrd_pow_eq, hXc, nsmul_natCast_eq (4 + m) c]
  have hB : weightedOrd ![c, 0] (36 * X 0 ^ 2 * (X 0 ^ m) ^ 2 : MvPolynomial (Fin 2) ℚ) =
      (((2 + 2 * m) * c : ℕ) : ℕ∞) := by
    rw [hBeq, weightedOrd_mul_eq, weightedOrd_numeral (n := 36) (by norm_num), zero_add,
      weightedOrd_pow_eq, hXc, nsmul_natCast_eq (2 + 2 * m) c]
  have hC : weightedOrd ![c, 0] (4 * (X 0 ^ m) ^ 3 : MvPolynomial (Fin 2) ℚ) =
      (((3 * m) * c : ℕ) : ℕ∞) := by
    rw [hCeq, weightedOrd_mul_eq, weightedOrd_numeral (n := 4) (by norm_num), zero_add,
      weightedOrd_pow_eq, hXc, nsmul_natCast_eq (3 * m) c]
  have hΔ : weierstrassDiscriminant (slackF m) slackG =
      (108 * X 0 ^ 4 * X 0 ^ m - 36 * X 0 ^ 2 * (X 0 ^ m) ^ 2)
        + 4 * (X 0 ^ m) ^ 3 := by
    rw [weierstrassDiscriminant, slackF, slackG]
    ring
  rw [hΔ]
  have hadd := weightedOrd_add_ge ![c, 0]
    (108 * X 0 ^ 4 * X 0 ^ m - 36 * X 0 ^ 2 * (X 0 ^ m) ^ 2 : MvPolynomial (Fin 2) ℚ)
    (4 * (X 0 ^ m) ^ 3 : MvPolynomial (Fin 2) ℚ)
  have hsub := weightedOrd_sub_ge ![c, 0]
    (108 * X 0 ^ 4 * X 0 ^ m : MvPolynomial (Fin 2) ℚ)
    (36 * X 0 ^ 2 * (X 0 ^ m) ^ 2 : MvPolynomial (Fin 2) ℚ)
  rw [hA, hB] at hsub
  rw [hC] at hadd
  have hl1 : (((4 + m) * c : ℕ) : ℕ∞) ≤ (((2 + 2 * m) * c : ℕ) : ℕ∞) := by
    refine ENat.natCast_le_natCast.mpr ?_
    rw [Nat.mul_comm (4 + m) c, Nat.mul_comm (2 + 2 * m) c]
    exact mul_le_mul_right (by omega) c
  have hl2 : (((4 + m) * c : ℕ) : ℕ∞) ≤ (((3 * m) * c : ℕ) : ℕ∞) := by
    refine ENat.natCast_le_natCast.mpr ?_
    rw [Nat.mul_comm (4 + m) c, Nat.mul_comm (3 * m) c]
    exact mul_le_mul_right (by omega) c
  have hAB : min (((4 + m) * c : ℕ) : ℕ∞) (((2 + 2 * m) * c : ℕ) : ℕ∞) ≤
      weightedOrd ![c, 0] (108 * X 0 ^ 4 * X 0 ^ m - 36 * X 0 ^ 2 * (X 0 ^ m) ^ 2) := hsub
  have hX : (((4 + m) * c : ℕ) : ℕ∞) ≤
      weightedOrd ![c, 0] (108 * X 0 ^ 4 * X 0 ^ m - 36 * X 0 ^ 2 * (X 0 ^ m) ^ 2) :=
    le_trans (le_min le_rfl hl1) hAB
  exact le_trans (le_min hX hl2) hadd

/-- **No uniform lower bound in the cancellation regime.**  For every `K` there is a pair
`(f, g) = (−3 s² + s^m, 2 s³)` with `m ≥ 3` such that: at the base weight `(2, 0)` the
cancellation regime `3·ord f = 2·ord g` holds; at the weight `(2, 3, 2, 0)` the equation order is
`6`, so the log discrepancy is `7 − 6 = 1`; and the discriminant order is at least `8 + 2m > K`.
Hence `a(E_w)/ord_w(Δ) = 1/ord_w(Δ)` is arbitrarily small and no constant `C` with
`a(E_w)/ord_w(Δ) ≥ 1/C` can hold for all cancelling pairs. -/
theorem fNeZero_cancellation_ratio_unbounded (K : ℕ) :
    ∃ m : ℕ, 3 ≤ m ∧ K < 8 + 2 * m ∧
      (3 : ℕ) • weightedOrd ![2, 0] (slackF m) = (2 : ℕ) • weightedOrd ![2, 0] slackG ∧
      (7 - (weightedOrd ![2, 3, 2, 0]
        (weierstrassTotalEq (slackF m) slackG)).toNat) = 1 ∧
      ((8 + 2 * m : ℕ) : ℕ∞) ≤
        weightedOrd ![2, 3, 2, 0] (baseLift (weierstrassDiscriminant (slackF m) slackG)) := by
  refine ⟨K + 3, by omega, by omega, ?_, ?_, ?_⟩
  · rw [weightedOrd_slackF (K + 3) 2 (by norm_num) (by omega), weightedOrd_slackG 2,
      nsmul_natCast_eq 3 (2 * 2), nsmul_natCast_eq 2 (3 * 2)]
    exact ENat.natCast_inj.mpr (by norm_num)
  · rw [weightedOrd_P_slack (K + 3) (by omega), ENat.toNat_natCast]
  · rw [weightedOrd_baseLift]
    have h : ((8 + 2 * (K + 3) : ℕ) : ℕ∞) = (((4 + (K + 3)) * 2 : ℕ) : ℕ∞) := by
      congr 1
      omega
    rw [h]
    exact weightedOrd_disc_slack (K + 3) 2 (by norm_num) (by omega)

end CancellationObstruction

/-! ## 7. The no-cancellation hypothesis package (gln `Disc` shape) -/

section DiscShape

/-- **The `f ≠ 0` no-cancellation hypothesis, in the shape of gln's `Disc`.**

`structure Disc` in `BirkarProblem6/Ports/Gln/Kodaira/CoordinateScaling.lean` bundles a
divisibility-indexed `ℤ`-filtration `J` on `A[X]` with the unit × uniformizer law `Disc.pi`
(`C (f π) * (1 − C Φ * θ) ∈ J (f π)` with `1 − Φ θ` a unit), the multiplicativity law `Disc.mul`
and the reduction-straightening law `Disc.approx`.  Here the same three law shapes are stated for
the weighted-order filtration of `ℚ[s, t]`: `lead` is the `Disc.pi` analogue (the leading
discriminant coefficient `4 F³ + 27 G²` does not cancel: a *unit* at the leading weighted level),
`mul` is the `Disc.mul` analogue and `approx` the `Disc.approx` analogue.  The two latter are
**provable in general** here (`weightedOrd_mul_eq`, `weightedOrd_sub_initialForm_gt`), so they are
recorded as fields only to keep the hypothesis package in the `Disc` shape; the non-trivial content
is exactly `lead`, together with the two finite weighted orders `ordf`, `ordg`.  The package is
inhabited (`noLeadingCancel_D1`). -/
structure NoLeadingCancel (c d x y : ℕ) (f g : MvPolynomial (Fin 2) ℚ) : Prop where
  /-- The `(c, d)`-weighted order of `f` is the prescribed finite value `x`. -/
  ordf : weightedOrd ![c, d] f = (x : ℕ∞)
  /-- The `(c, d)`-weighted order of `g` is the prescribed finite value `y`. -/
  ordg : weightedOrd ![c, d] g = (y : ℕ∞)
  /-- `Disc.pi` analogue: the leading discriminant term `4 F³ + 27 G²` does not cancel. -/
  lead : 4 * (initialForm ![c, d] f) ^ 3 + 27 * (initialForm ![c, d] g) ^ 2 ≠ 0
  /-- `Disc.mul` analogue: weighted order is additive on products. -/
  mul : ∀ p q : MvPolynomial (Fin 2) ℚ,
      weightedOrd ![c, d] (p * q) = weightedOrd ![c, d] p + weightedOrd ![c, d] q
  /-- `Disc.approx` analogue: every nonzero `p` is its initial form plus something of strictly
  larger weighted order. -/
  approx : ∀ p : MvPolynomial (Fin 2) ℚ, p ≠ 0 →
      weightedOrd ![c, d] p < weightedOrd ![c, d] (p - initialForm ![c, d] p)

/-- An inhabitant of the hypothesis package yields the exact discriminant order
`ord_w(Δ) = 3·ord f` in the cancellation-order regime `3x = 2y`. -/
theorem NoLeadingCancel.ord_eq {c d x y : ℕ} {f g : MvPolynomial (Fin 2) ℚ}
    (h : NoLeadingCancel c d x y f g) (hord : 3 * x = 2 * y) :
    weightedOrd ![c, d] (weierstrassDiscriminant f g) = ((3 * x : ℕ) : ℕ∞) := by
  rw [weightedOrd_disc_eq_min_of_initialForm_ne c d x y h.ordf h.ordg h.lead, ← hord, min_self]

/-- `s + t` is weighted homogeneous of degree `k` for the weights `(k, k)`. -/
private theorem isWeightedHomogeneous_X0_add_X1_kk (k : ℕ) :
    IsWeightedHomogeneous ![k, k] (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) k := by
  have h0 : IsWeightedHomogeneous ![k, k] (X 0 : MvPolynomial (Fin 2) ℚ) k := by
    simpa using isWeightedHomogeneous_X (R := ℚ) (w := (![k, k] : Fin 2 → ℕ)) (i := (0 : Fin 2))
  have h1 : IsWeightedHomogeneous ![k, k] (X 1 : MvPolynomial (Fin 2) ℚ) k := by
    simpa using isWeightedHomogeneous_X (R := ℚ) (w := (![k, k] : Fin 2 → ℕ)) (i := (1 : Fin 2))
  exact h0.add h1

/-- `initialForm ![1, 1] fD1Base = fD1Base` (`−3 (s + t)²` is `(1,1)`-weighted homogeneous). -/
private theorem initialForm_fD1Base : initialForm ![1, 1] fD1Base = fD1Base := by
  have h : IsWeightedHomogeneous ![1, 1] fD1Base 2 := by
    have hu := isWeightedHomogeneous_X0_add_X1_kk 1
    have h2 := (hu.pow 2).C_mul (-3 : ℚ)
    have hC : (-3 : MvPolynomial (Fin 2) ℚ) = C (-3 : ℚ) := by
      rw [map_neg C 3, map_ofNat C 3]
    rw [fD1Base, hC]
    simpa using h2
  exact initialForm_eq_self_of_isWeightedHomogeneous ![1, 1] h

/-- `initialForm ![1, 1] gD1Base = gD1Base` (`(s + t)³` is `(1,1)`-weighted homogeneous). -/
private theorem initialForm_gD1Base : initialForm ![1, 1] gD1Base = gD1Base := by
  have h : IsWeightedHomogeneous ![1, 1] gD1Base 3 := by
    have hu := isWeightedHomogeneous_X0_add_X1_kk 1
    have h3 := hu.pow 3
    rw [gD1Base]
    simpa using h3
  exact initialForm_eq_self_of_isWeightedHomogeneous ![1, 1] h

/-- **The hypothesis package is inhabited**: family D1 satisfies `NoLeadingCancel` at
`(c, d) = (1, 1)`, `(x, y) = (2, 3)`. -/
theorem noLeadingCancel_D1 : NoLeadingCancel 1 1 2 3 fD1Base gD1Base :=
  { ordf := by rw [weightedOrd_fD1Base]; norm_num
    ordg := by rw [weightedOrd_gD1Base]; norm_num
    lead := by
      rw [initialForm_fD1Base, initialForm_gD1Base]
      have hΔt : 4 * fD1Base ^ 3 + 27 * gD1Base ^ 2 = weierstrassDiscriminant fD1Base gD1Base :=
        rfl
      rw [hΔt, discD1_eq]
      have hXu : weightedOrd ![1, 1] (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) = ((1 : ℕ) : ℕ∞) := by
        rw [weightedOrd_X0_add_X1]
        norm_num
      have hu_ne : (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
        intro h0
        rw [h0, weightedOrd_zero] at hXu
        exact ENat.natCast_ne_top 1 hXu.symm
      exact mul_ne_zero (by norm_num) (pow_ne_zero 6 hu_ne)
    mul := fun p q => weightedOrd_mul_eq ![1, 1] p q
    approx := fun p hp => weightedOrd_sub_initialForm_gt 1 1 hp }

end DiscShape

end BirkarProblem6.StringTheory

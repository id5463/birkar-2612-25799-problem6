import Mathlib
import BirkarProblem6.StringTheory.Cy3LctFNeZeroCancellation
import BirkarProblem6.StringTheory.BlowupLogDiscrepancy

/-!
# The exact value `δ₃(ℙ²) = 1/60` on the `(4,6)`-minimal bounded class

This module formalizes parts **L1–L5** of the dossier
`I:\birkar-paper-draft\t4-proofs\13-delta3-final-value.md` §6.  The dossier's **L6** — a
uniform bound on the cancellation slack `λ = ν / min (3·ord_w f) (2·ord_w g)` for
`deg f ≤ 12`, `deg g ≤ 18` — is **not** attempted here (the repository's
`fNeZero_cancellation_ratio_unbounded` shows that no bound of `λ` follows from the
weighted-order calculus alone); see the honest-scope section at the end.

## 1. The class `𝒞` and the quantity

`𝔸²` has coordinates `(s, t) = (X 0, X 1)`; `f, g ∈ ℚ[s,t]` are the coefficients of the short
Weierstrass model `y² = x³ + f·x + g` with discriminant `Δ = 4 f³ + 27 g²`
(`weierstrassDiscriminant f g`, `StringTheory/Weierstrass7Brane.lean`).  For a positive
integral weight `w = (a, b, c, d)` centred at the origin, with `x := ord_w f`, `n := ord_w g`,
`ν := ord_w Δ`:

    M := ord_w(y² − x³ − f x − g) = min (2b) (3a) (min (x + a) n),
    A := a + b + c + d − M       (the log discrepancy `a(E_w, X)`),   see `wLogDisc`,
    σ := A / ν.

The class is `𝒞 = {deg f ≤ 12, deg g ≤ 18, (f,g) ≠ (0,0), Δ ≢ 0, ¬(ord₀f ≥ 4 ∧ ord₀g ≥ 6)}`,
i.e. the origin lies in the minimal open set `minOpens46`
(`nonMinimalProjSet46` / `depthProjLocus F G 4 6` in `Rules/WeierstrassFamilySlcAndLiteralA3.lean`
and `Rules/WeierstrassKodairaStrata.lean`).  In this file the minimality hypothesis is used
**only** through the two elementary multiplicative bounds of §2: if `ord₀ g ≤ 5` then
`ord_w g ≤ 5 · max(c,d)`; if `ord₀ f ≤ 3` then `ord_w f ≤ 3 · max(c,d)`.  Neither bound
needs the degree bound, a Newton-edge hypothesis, or any non-degeneracy hypothesis — this is
the point of `t4-proofs/08-newton-edge-general.md` v2: the Newton-edge floor `1/3444` lives
strictly **off** `minOpens46`.

## 2. What this file proves

* **§2 (L1) the two multiplication bounds**: `ood_g_le_five_mul_max` and
  `ood_f_le_three_mul_max`, i.e. `ord₀ p ≤ k ⟹ ord_w p ≤ k · max(c,d)` for `k = 5, 3`
  (`weightedOrd_le_mul_max_of_ord0`), and their natural-number forms
  `ord0_le_five_imp_ord_le` / `ord0_le_three_imp_ord_le`.
* **§3 (L2) the `A`-lower bounds** (division-free): `n + 30 ≤ 30·A` (`A_ge_one_add_n_div_30`,
  i.e. `A ≥ 1 + n/30`) and `x + 12 ≤ 12·A` (`A_ge_one_add_x_div_12`, i.e. `A ≥ 1 + x/12`),
  both from the single engine inequality `6·(c+d) ≤ 6·A + M` (`six_mul_wLogDisc_add_M_ge`).
* **§4 (L3) the ratio lower bounds**: `A/ν ≥ 1/60 + 1/(2n)` whenever `ν ≤ 2n` (the `g`-side
  non-cancelling regime) and `A/ν ≥ 1/36 + 1/(3x)` whenever `ν ≤ 3x` (the `f`-side); both are
  **strictly** greater than `1/60` for every weight and every model of `𝒞`
  (`delta3_strict_lower_of_ord0_g_le_five`, `delta3_strict_lower_of_ord0_f_le_three`).
* **§5 (L4) the attaining family**: `f ≡ 0`, `g = t⁵` (`delta3F`, `delta3G`), with the weights
  `w_j = (10j, 15j, 1, 6j)`: `n = 30j`, `A = j + 1`, `ν = 60j`, hence
  `σ(w_j) = (j+1)/(60j)` (`delta3_witness_A`, `delta3_witness_n_nu`, `delta3_witness_ratio`)
  and `∀ ε > 0, ∃ j, σ(w_j) < 1/60 + ε` (`delta3_witness_limit`).  So `1/60` is a **strict**
  infimum in the weight direction.
* **§6 the bounded-but-not-minimal witness**: `f ≡ 0`, `g = s¹⁸ + t¹⁸` and the weights
  `w_c = (6c, 9c, c, 2c+1)` give `A = 1`, `ν = 36c`, `σ = 1/(36c) → 0`
  (`delta3NonMin_A`, `delta3NonMin_ratio`, `delta3NonMin_tendsto_zero`): the degree bound alone
  does not buy `δ₃ > 0`; the `(4,6)`-minimality is what does.
* **§7 (L5) the origin-order bound of Lemma 4 of the dossier** and the fiber-level value:
  `ord0_disc_eq_min` (in the `(4,6)`-minimal class the discriminant order at the origin is
  `min (3·ord₀f) (2·ord₀g)` **without** any initial-form hypothesis, because the two leading
  terms have distinct orders), `ord0_disc_le_ten_of_minimal` (`ord₀f ≥ 4`, `ord₀g ≤ 5`
  `⟹ ord₀Δ = 2·ord₀g ≤ 10`) and `ord0_disc_le_nine_of_ord0_f_le_three_ord0_g_ge_six`;
  plus the aliases `delta3_fiber_floor` (`kodaira_delta_lct_ge_one_sixtieth`) and
  `delta3_II_star_fiber_value` (`kodaira_delta_lct_eq_one_sixtieth_II_star`), recording that
  at the fiber level `II^*` attains `lct(X, π^*Δ) = (1/6)/10 = 1/60` exactly, and it is the
  unique Kodaira type doing so.

## 3. Honest scope

* **Cancellation.**  The ratio statements of §4 assume `ν ≤ 2n` (resp. `ν ≤ 3x`); in the
  cancelling regime `3·ord_w f = 2·ord_w g` the order `ν` can be arbitrarily large relative to
  `min (3x) (2n)` (`fNeZero_cancellation_ratio_unbounded`), so no such hypothesis is
  automatic.  Within the bounded class the cancelling branch is truncated by `deg f ≤ 12` to
  `A/ν ≥ 1/32 > 1/60` (`t4-proofs/04-uniform-delta3.md` §4.1); the general uniform statement is
  the open item **L6** and is *not* formalized here.  Consequently the results of §4 are
  `δ₃ ≥ 1/60` on the **non-cancelling** branch plus the explicit hypothesis `ν ≤ 2n` / `ν ≤ 3x`.
* **The global `ℙ²` model.**  The attaining family is certified here only on the **local**
  model `(f, g) = (0, t⁵)` (which is exactly what the weighted-blow-up ratio depends on).  The
  global realisation — `g` the product of `18` lines with exactly `5` through the origin and no
  triple point, `f ≡ 0`, `deg g = 18`, `(4,6)`-minimal everywhere — is *not* formalized: no
  `totalDegree` bookkeeping for a degree-`18` product of lines, and no pointwise check of
  minimality on `ℙ²`.  Both are recording/computation content of the dossier (§3.2).
* Everything is at the **weighted-blow-up level**: exact statements about `weightedOrd`,
  `wLogDisc` and their `ℚ`-ratios, in the same style as `Cy3LctExhaustive3444.lean` and
  `Cy3LctFNeZeroFamilies.lean`.  No scheme-level `IsKlt`/`IsLc` statement, and nothing about
  general divisorial valuations.
* No `sorry`, no new axioms: every declaration depends only on `propext`, `Classical.choice`,
  `Quot.sound`.
-/

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

open MvPolynomial

/-! ## 1. `ℕ∞` / `ℕ` bookkeeping for the `(c,d)`-weighted order (L1) -/

section MultiplicationBounds

/-- `n • (k : ℕ∞) = (n * k : ℕ∞)`. -/
private theorem d3_smul_natCast (n k : ℕ) : n • ((k : ℕ) : ℕ∞) = ((n * k : ℕ) : ℕ∞) := by
  simp only [nsmul_eq_mul]
  norm_cast

/-- `min` of two casts is the cast of the `min`. -/
private theorem d3_min_natCast (u v : ℕ) :
    min ((u : ℕ) : ℕ∞) ((v : ℕ) : ℕ∞) = ((min u v : ℕ) : ℕ∞) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h]
    exact min_eq_left (by exact_mod_cast h)
  · rw [min_eq_right h]
    exact min_eq_right (by exact_mod_cast h)

/-- The `(c, d)`-weight of a bivariate exponent: `m 0 * c + m 1 * d`. -/
private theorem d3_finsupp_weight (c d : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight ![c, d] m = m 0 * c + m 1 * d := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
  simp [smul_eq_mul]

/-- `max c d + min c d = c + d`. -/
private theorem d3_max_add_min (c d : ℕ) : max c d + min c d = c + d := by
  rcases le_total c d with h | h
  · rw [max_eq_right h, min_eq_left h]
    omega
  · rw [max_eq_left h, min_eq_right h]

/-- **The weight of a monomial of degree `≤ k`.**  `m 0 + m 1 ≤ k` forces
`Finsupp.weight ![c,d] m ≤ k · max c d`. -/
private theorem d3_weight_le_mul_max (c d k : ℕ) (m : Fin 2 →₀ ℕ) (h : m 0 + m 1 ≤ k) :
    Finsupp.weight ![c, d] m ≤ k * max c d := by
  rw [d3_finsupp_weight]
  have hc : m 0 * c ≤ m 0 * max c d := Nat.mul_le_mul_left (m 0) (le_max_left c d)
  have hd : m 1 * d ≤ m 1 * max c d := Nat.mul_le_mul_left (m 1) (le_max_right c d)
  have hsum : m 0 * max c d + m 1 * max c d = (m 0 + m 1) * max c d := by ring
  have hk : (m 0 + m 1) * max c d ≤ k * max c d := Nat.mul_le_mul_right (max c d) h
  omega

/-- **From a weighted-order upper bound to a witness monomial.**  If `ord_w p ≤ k` then `p` has a
nonzero coefficient on some monomial of `(c,d)`-weight at most `k`. -/
private theorem d3_exists_coeff_weight_le (c d k : ℕ) {p : MvPolynomial (Fin 2) ℚ}
    (h : weightedOrd ![c, d] p ≤ ((k : ℕ) : ℕ∞)) :
    ∃ m : Fin 2 →₀ ℕ, p.coeff m ≠ 0 ∧ Finsupp.weight ![c, d] m ≤ k := by
  by_contra hcon
  have hgt : ((k + 1 : ℕ) : ℕ∞) ≤ weightedOrd ![c, d] p := by
    refine (le_weightedOrd_iff ![c, d]).mpr ?_
    intro m hm
    have hcoeff : p.coeff m ≠ 0 := mem_support_iff.mp hm
    have h1 : ¬ (Finsupp.weight ![c, d] m ≤ k) := fun hle => hcon ⟨m, hcoeff, hle⟩
    have h2 : k + 1 ≤ Finsupp.weight ![c, d] m := by omega
    rw [ENat.natCast_le_natCast]
    exact h2
  have h3 : ((k + 1 : ℕ) : ℕ∞) ≤ ((k : ℕ) : ℕ∞) := le_trans hgt h
  rw [ENat.natCast_le_natCast] at h3
  omega

/-- **L1, general form (the two multiplication bounds).**  If the total-degree order
`weightedOrd ![1,1] p` at the origin is at most `k`, then for **every** weight `(c, d)` the
weighted order of `p` is at most `k · max c d`:

    ord₀ p ≤ k   ⟹   ord_w p ≤ k · max(c, d).

No degree bound, no Newton-edge hypothesis and no non-degeneracy hypothesis is used: the only
input is a single nonzero coefficient on a monomial `s^i t^j` with `i + j ≤ k`. -/
theorem weightedOrd_le_mul_max_of_ord0 (c d k : ℕ) {p : MvPolynomial (Fin 2) ℚ}
    (h : weightedOrd ![1, 1] p ≤ ((k : ℕ) : ℕ∞)) :
    weightedOrd ![c, d] p ≤ ((k * max c d : ℕ) : ℕ∞) := by
  obtain ⟨m, hm, hw⟩ := d3_exists_coeff_weight_le 1 1 k h
  have hle : weightedOrd ![c, d] p ≤ ((Finsupp.weight ![c, d] m : ℕ) : ℕ∞) :=
    weightedOrd_le_of_coeff_ne_zero ![c, d] hm
  have hwt11 : Finsupp.weight ![1, 1] m = m 0 + m 1 := by
    rw [d3_finsupp_weight]
    simp
  have hsum : m 0 + m 1 ≤ k := by rw [← hwt11]; exact hw
  have hwm : Finsupp.weight ![c, d] m ≤ k * max c d := d3_weight_le_mul_max c d k m hsum
  refine le_trans hle ?_
  rw [ENat.natCast_le_natCast]
  exact hwm

/-- **L1 (`g`-side): `ord₀ g ≤ 5 ⇒ ord_w g ≤ 5 · max(c,d)`.** -/
theorem ood_g_le_five_mul_max (c d : ℕ) {g : MvPolynomial (Fin 2) ℚ}
    (h : weightedOrd ![1, 1] g ≤ ((5 : ℕ) : ℕ∞)) :
    weightedOrd ![c, d] g ≤ ((5 * max c d : ℕ) : ℕ∞) :=
  weightedOrd_le_mul_max_of_ord0 c d 5 h

/-- **L1 (`f`-side): `ord₀ f ≤ 3 ⇒ ord_w f ≤ 3 · max(c,d)`.** -/
theorem ood_f_le_three_mul_max (c d : ℕ) {f : MvPolynomial (Fin 2) ℚ}
    (h : weightedOrd ![1, 1] f ≤ ((3 : ℕ) : ℕ∞)) :
    weightedOrd ![c, d] f ≤ ((3 * max c d : ℕ) : ℕ∞) :=
  weightedOrd_le_mul_max_of_ord0 c d 3 h

/-- **The natural-number form of a weighted-order upper bound**: a finite weighted order
dominated by a natural number is bounded by it. -/
theorem nat_le_of_weightedOrd_le (c d n M : ℕ) {p : MvPolynomial (Fin 2) ℚ}
    (hx : weightedOrd ![c, d] p = (n : ℕ∞)) (h : weightedOrd ![c, d] p ≤ ((M : ℕ) : ℕ∞)) :
    n ≤ M := by
  rw [hx] at h
  exact ENat.natCast_le_natCast.mp h

/-- The `g`-side multiplication bound in natural-number form: `ord₀ g ≤ 5` bounds the `(c,d)`-weight
of `g` by `5 · max c d`. -/
theorem ord0_le_five_imp_ord_le (c d n : ℕ) {g : MvPolynomial (Fin 2) ℚ}
    (hord0 : weightedOrd ![1, 1] g ≤ ((5 : ℕ) : ℕ∞))
    (hgn : weightedOrd ![c, d] g = (n : ℕ∞)) :
    n ≤ 5 * max c d :=
  nat_le_of_weightedOrd_le c d n (5 * max c d) hgn (ood_g_le_five_mul_max c d hord0)

/-- The `f`-side multiplication bound in natural-number form: `ord₀ f ≤ 3` bounds the `(c,d)`-weight
of `f` by `3 · max c d`. -/
theorem ord0_le_three_imp_ord_le (c d x : ℕ) {f : MvPolynomial (Fin 2) ℚ}
    (hord0 : weightedOrd ![1, 1] f ≤ ((3 : ℕ) : ℕ∞))
    (hfx : weightedOrd ![c, d] f = (x : ℕ∞)) :
    x ≤ 3 * max c d :=
  nat_le_of_weightedOrd_le c d x (3 * max c d) hfx (ood_f_le_three_mul_max c d hord0)

/-- **The `g`-side multiplication bound is attained** by the attaining family's weight
`(c, d) = (1, 6j)` for `j ≥ 1`: `5 · max(1, 6j) = 30j = n`. -/
theorem ood_g_five_mul_max_sharp (j : ℕ) (hj : 0 < j) : 5 * max 1 (6 * j) = 30 * j := by
  have h : max 1 (6 * j) = 6 * j := max_eq_right (by omega)
  rw [h]
  ring

end MultiplicationBounds

/-! ## 2. The log discrepancy `A = a + b + c + d − M` and its lower bounds (L2) -/

section LogDiscrepancyBounds

/-- Log discrepancy of the weighted blow-up `(a,b,c,d)` of the local Weierstrass model
`y² = x³ + f·x + g`, with `M` playing the role of `ord_w(y² − x³ − f·x − g)`:

    wLogDisc a b c d M = a + b + c + d − M = a(E_w, X). -/
def wLogDisc (a b c d M : ℕ) : ℕ := a + b + c + d - M

/-- **The engine inequality for `A`.**  The two weighted-order constraints `M ≤ 3a` and `M ≤ 2b`
alone force `6(c + d) ≤ 6A + M`; equivalently `A ≥ c + d − M/6`.  Canonicity `1 ≤ A` is used
only to know that `M ≤ a + b + c + d`, i.e. that the `ℕ`-subtraction in `wLogDisc` does not
truncate. -/
theorem six_mul_wLogDisc_add_M_ge (a b c d M : ℕ) (hcanon : 1 ≤ wLogDisc a b c d M)
    (h3a : M ≤ 3 * a) (h2b : M ≤ 2 * b) :
    6 * (c + d) ≤ 6 * wLogDisc a b c d M + M := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = a + b + c + d - M := ⟨_, rfl⟩
  have hA : wLogDisc a b c d M = E := by rw [wLogDisc]; exact hE.symm
  have h1 : 1 ≤ E := by rw [← hA]; exact hcanon
  have hsum : a + b + c + d = E + M := by omega
  rw [hA]
  omega

/-- **L2 (`g`-side): `A ≥ 1 + n/30`**, in the division-free form `n + 30 ≤ 30·A`.

The proof is the dossier's Lemma 3 chain, with **no** case split: `a ≥ M/3` and `b ≥ M/2` give
`A ≥ c + d − M/6`; then `M ≤ n` and `n ≤ 5·max(c,d)` give
`A ≥ min(c,d) + n/5 − n/6 ≥ 1 + n/30` because the weights are positive. -/
theorem A_ge_one_add_n_div_30 (a b c d M n : ℕ)
    (hcanon : 1 ≤ wLogDisc a b c d M) (h3a : M ≤ 3 * a) (h2b : M ≤ 2 * b) (hmn : M ≤ n)
    (hn : n ≤ 5 * max c d) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    n + 30 ≤ 30 * wLogDisc a b c d M := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = a + b + c + d - M := ⟨_, rfl⟩
  have hA : wLogDisc a b c d M = E := by rw [wLogDisc]; exact hE.symm
  have h1 : 1 ≤ E := by rw [← hA]; exact hcanon
  have hsum : a + b + c + d = E + M := by omega
  have h6 : 6 * (c + d) ≤ 6 * E + M := by
    rw [← hA]; exact six_mul_wLogDisc_add_M_ge a b c d M hcanon h3a h2b
  have hmm : max c d + min c d = c + d := d3_max_add_min c d
  have hm1 : 1 ≤ min c d := le_min hc hd
  rw [hA]
  omega

/-- **L2 (`f`-side): `A ≥ 1 + x/12`**, in the division-free form `x + 12 ≤ 12·A`.

Here the third constraint `M ≤ x + a` is genuinely needed, and the dossier's intermediate claim
"`M ≤ 3x/2`" is **not** available in general (a large `a` makes `M` large at fixed `x`); the
conclusion nevertheless holds, by a two-case argument: if `2M ≤ 3x` then
`A ≥ c + d − M/6 ≥ 1 + x/12` directly; otherwise `x + a ≥ M` gives `a ≥ M − x ≥ M/2` and
`A ≥ (M − x) + M/2 + c + d − M ≥ 1 + x/12` again. -/
theorem A_ge_one_add_x_div_12 (a b c d M x : ℕ)
    (hcanon : 1 ≤ wLogDisc a b c d M) (h3a : M ≤ 3 * a) (h2b : M ≤ 2 * b) (hmx : M ≤ x + a)
    (hx : x ≤ 3 * max c d) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    x + 12 ≤ 12 * wLogDisc a b c d M := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = a + b + c + d - M := ⟨_, rfl⟩
  have hA : wLogDisc a b c d M = E := by rw [wLogDisc]; exact hE.symm
  have h1 : 1 ≤ E := by rw [← hA]; exact hcanon
  have hsum : a + b + c + d = E + M := by omega
  have h6 : 6 * (c + d) ≤ 6 * E + M := by
    rw [← hA]; exact six_mul_wLogDisc_add_M_ge a b c d M hcanon h3a h2b
  have hmm : max c d + min c d = c + d := d3_max_add_min c d
  have hm1 : 1 ≤ min c d := le_min hc hd
  rw [hA]
  by_cases hcase : 2 * M ≤ 3 * x
  · omega
  · omega

end LogDiscrepancyBounds

/-! ## 3. The ratio bounds `1/60 + 1/(2n)` and `1/36 + 1/(3x)` (L3) -/

section RatioBounds

/-- **L3 (`g`-side ratio).**  If `n + 30 ≤ 30·A`, `ν ≤ 2n` and `0 < ν`, then

    A / ν ≥ 1/60 + 1/(2n).

The hypothesis `ν ≤ 2n` is the **non-cancelling** condition: it says the weighted order of `Δ`
does not exceed the order `2n` of the `27 g²` term. -/
theorem ratio_ge_one_sixtieth_add_of_le_two_n (A n ν : ℕ) (hA : n + 30 ≤ 30 * A)
    (hν : ν ≤ 2 * n) (hνpos : 0 < ν) :
    (1 / 60 + 1 / (2 * (n : ℚ))) ≤ (A : ℚ) / (ν : ℚ) := by
  have hnpos : 0 < n := by omega
  have hνq : (0 : ℚ) < (ν : ℚ) := by exact_mod_cast hνpos
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hnpos
  have hAq : (n : ℚ) + 30 ≤ 30 * (A : ℚ) := by exact_mod_cast hA
  have hνq2 : (ν : ℚ) ≤ 2 * (n : ℚ) := by exact_mod_cast hν
  have hnne : (n : ℚ) ≠ 0 := ne_of_gt hnq
  have h2n : (2 : ℚ) * (n : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hnne
  have h60 : (60 : ℚ) ≠ 0 := by norm_num
  have h60n : (0 : ℚ) < 60 * (n : ℚ) := by linarith
  have ident : (1 : ℚ) / 60 + 1 / (2 * (n : ℚ)) = ((n : ℚ) + 30) / (60 * (n : ℚ)) := by
    field_simp
    ring
  have ident2 : ((n : ℚ) + 30) / (60 * (n : ℚ)) * (ν : ℚ)
      = ((n : ℚ) + 30) * (ν : ℚ) / (60 * (n : ℚ)) := by
    ring
  rw [le_div_iff₀ hνq, ident, ident2, div_le_iff₀ h60n]
  calc ((n : ℚ) + 30) * (ν : ℚ) ≤ ((n : ℚ) + 30) * (2 * (n : ℚ)) :=
        mul_le_mul_of_nonneg_left hνq2 (by linarith)
    _ ≤ (30 * (A : ℚ)) * (2 * (n : ℚ)) :=
        mul_le_mul_of_nonneg_right hAq (by linarith)
    _ = (A : ℚ) * (60 * (n : ℚ)) := by ring

/-- **L3 (`f`-side ratio).**  If `x + 12 ≤ 12·A`, `ν ≤ 3x` and `0 < ν`, then

    A / ν ≥ 1/36 + 1/(3x). -/
theorem ratio_ge_one_over_36_add_of_le_three_x (A x ν : ℕ) (hA : x + 12 ≤ 12 * A)
    (hν : ν ≤ 3 * x) (hνpos : 0 < ν) :
    (1 / 36 + 1 / (3 * (x : ℚ))) ≤ (A : ℚ) / (ν : ℚ) := by
  have hxpos : 0 < x := by omega
  have hνq : (0 : ℚ) < (ν : ℚ) := by exact_mod_cast hνpos
  have hxq : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hxpos
  have hAq : (x : ℚ) + 12 ≤ 12 * (A : ℚ) := by exact_mod_cast hA
  have hνq2 : (ν : ℚ) ≤ 3 * (x : ℚ) := by exact_mod_cast hν
  have hxne : (x : ℚ) ≠ 0 := ne_of_gt hxq
  have h3x : (3 : ℚ) * (x : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hxne
  have h36x : (0 : ℚ) < 36 * (x : ℚ) := by linarith
  have ident : (1 : ℚ) / 36 + 1 / (3 * (x : ℚ)) = ((x : ℚ) + 12) / (36 * (x : ℚ)) := by
    field_simp
    ring
  have ident2 : ((x : ℚ) + 12) / (36 * (x : ℚ)) * (ν : ℚ)
      = ((x : ℚ) + 12) * (ν : ℚ) / (36 * (x : ℚ)) := by
    ring
  rw [le_div_iff₀ hνq, ident, ident2, div_le_iff₀ h36x]
  calc ((x : ℚ) + 12) * (ν : ℚ) ≤ ((x : ℚ) + 12) * (3 * (x : ℚ)) :=
        mul_le_mul_of_nonneg_left hνq2 (by linarith)
    _ ≤ (12 * (A : ℚ)) * (3 * (x : ℚ)) :=
        mul_le_mul_of_nonneg_right hAq (by linarith)
    _ = (A : ℚ) * (36 * (x : ℚ)) := by ring

end RatioBounds

/-! ## 4. The `δ₃` lower bound at a weighted blow-up (L3, assembled) -/

section Delta3Lower

/-- **The `g`-side `δ₃` bound.**  For a local Weierstrass model with `ord₀ g ≤ 5` and a weight
`(a, b, c, d)` with `c, d ≥ 1`, `M := min (min (2b) (3a)) n`, `A := wLogDisc a b c d M ≥ 1`
and discriminant order `ν` with `ν ≤ 2n` (non-cancelling), the ratio obeys

    A / ν ≥ 1/60 + 1/(2n).

Note that `M = min (min (2b) (3a)) n ≤ min (2b) (3a) (min (x + a) n)`, so `A` here is at most
the paper's `a(E_w, X)`; the bound therefore also holds for the paper's `A`. -/
theorem delta3_lower_of_ord0_g_le_five (f g : MvPolynomial (Fin 2) ℚ) (a b c d n ν : ℕ)
    (hord0 : weightedOrd ![1, 1] g ≤ ((5 : ℕ) : ℕ∞))
    (hgn : weightedOrd ![c, d] g = (n : ℕ∞))
    (hΔν : weightedOrd ![c, d] (weierstrassDiscriminant f g) = (ν : ℕ∞))
    (hcanon : 1 ≤ wLogDisc a b c d (min (min (2 * b) (3 * a)) n))
    (hν : ν ≤ 2 * n) (hνpos : 0 < ν) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    (1 / 60 + 1 / (2 * (n : ℚ))) ≤
      (wLogDisc a b c d (min (min (2 * b) (3 * a)) n) : ℚ) / (ν : ℚ) := by
  have _ := hΔν
  have hM3a : min (min (2 * b) (3 * a)) n ≤ 3 * a :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hM2b : min (min (2 * b) (3 * a)) n ≤ 2 * b :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hMn : min (min (2 * b) (3 * a)) n ≤ n := min_le_right _ _
  have hn : n ≤ 5 * max c d := ord0_le_five_imp_ord_le c d n hord0 hgn
  exact ratio_ge_one_sixtieth_add_of_le_two_n
    (wLogDisc a b c d (min (min (2 * b) (3 * a)) n)) n ν
    (A_ge_one_add_n_div_30 a b c d (min (min (2 * b) (3 * a)) n) n hcanon hM3a hM2b hMn hn hc hd)
    hν hνpos

/-- **The `f`-side `δ₃` bound.**  For a local Weierstrass model with `ord₀ f ≤ 3` and a weight
`(a, b, c, d)` with `c, d ≥ 1`, `M := min (min (2b) (3a)) (x + a)`,
`A := wLogDisc a b c d M ≥ 1` and discriminant order `ν` with `ν ≤ 3x` (non-cancelling), the
ratio obeys

    A / ν ≥ 1/36 + 1/(3x). -/
theorem delta3_lower_of_ord0_f_le_three (f g : MvPolynomial (Fin 2) ℚ) (a b c d x ν : ℕ)
    (hord0 : weightedOrd ![1, 1] f ≤ ((3 : ℕ) : ℕ∞))
    (hfx : weightedOrd ![c, d] f = (x : ℕ∞))
    (hΔν : weightedOrd ![c, d] (weierstrassDiscriminant f g) = (ν : ℕ∞))
    (hcanon : 1 ≤ wLogDisc a b c d (min (min (2 * b) (3 * a)) (x + a)))
    (hν : ν ≤ 3 * x) (hνpos : 0 < ν) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    (1 / 36 + 1 / (3 * (x : ℚ))) ≤
      (wLogDisc a b c d (min (min (2 * b) (3 * a)) (x + a)) : ℚ) / (ν : ℚ) := by
  have _ := hΔν
  have hM3a : min (min (2 * b) (3 * a)) (x + a) ≤ 3 * a :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hM2b : min (min (2 * b) (3 * a)) (x + a) ≤ 2 * b :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hMxa : min (min (2 * b) (3 * a)) (x + a) ≤ x + a := min_le_right _ _
  have hx3 : x ≤ 3 * max c d := ord0_le_three_imp_ord_le c d x hord0 hfx
  exact ratio_ge_one_over_36_add_of_le_three_x
    (wLogDisc a b c d (min (min (2 * b) (3 * a)) (x + a))) x ν
    (A_ge_one_add_x_div_12 a b c d (min (min (2 * b) (3 * a)) (x + a)) x
      hcanon hM3a hM2b hMxa hx3 hc hd)
    hν hνpos

/-- **Strictness, `g`-side: `1/60 < A / ν`.**  Every weight and every model of the class on the
`g`-side non-cancelling branch gives a ratio **strictly** above `1/60`. -/
theorem delta3_strict_lower_of_ord0_g_le_five (f g : MvPolynomial (Fin 2) ℚ) (a b c d n ν : ℕ)
    (hord0 : weightedOrd ![1, 1] g ≤ ((5 : ℕ) : ℕ∞))
    (hgn : weightedOrd ![c, d] g = (n : ℕ∞))
    (hΔν : weightedOrd ![c, d] (weierstrassDiscriminant f g) = (ν : ℕ∞))
    (hcanon : 1 ≤ wLogDisc a b c d (min (min (2 * b) (3 * a)) n))
    (hν : ν ≤ 2 * n) (hνpos : 0 < ν) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    (1 / 60 : ℚ) <
      (wLogDisc a b c d (min (min (2 * b) (3 * a)) n) : ℚ) / (ν : ℚ) := by
  have h := delta3_lower_of_ord0_g_le_five f g a b c d n ν hord0 hgn hΔν hcanon hν hνpos hc hd
  have hnpos : 0 < n := by omega
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hnpos
  have h2n : (0 : ℚ) < 2 * (n : ℚ) := by linarith
  have hpos : (0 : ℚ) < 1 / (2 * (n : ℚ)) := one_div_pos.mpr h2n
  linarith

/-- **Strictness, `f`-side: `1/60 < A / ν`.** -/
theorem delta3_strict_lower_of_ord0_f_le_three (f g : MvPolynomial (Fin 2) ℚ) (a b c d x ν : ℕ)
    (hord0 : weightedOrd ![1, 1] f ≤ ((3 : ℕ) : ℕ∞))
    (hfx : weightedOrd ![c, d] f = (x : ℕ∞))
    (hΔν : weightedOrd ![c, d] (weierstrassDiscriminant f g) = (ν : ℕ∞))
    (hcanon : 1 ≤ wLogDisc a b c d (min (min (2 * b) (3 * a)) (x + a)))
    (hν : ν ≤ 3 * x) (hνpos : 0 < ν) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    (1 / 60 : ℚ) <
      (wLogDisc a b c d (min (min (2 * b) (3 * a)) (x + a)) : ℚ) / (ν : ℚ) := by
  have h := delta3_lower_of_ord0_f_le_three f g a b c d x ν hord0 hfx hΔν hcanon hν hνpos hc hd
  have hxpos : 0 < x := by omega
  have hxq : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hxpos
  have h3x : (0 : ℚ) < 3 * (x : ℚ) := by linarith
  have hpos : (0 : ℚ) < 1 / (3 * (x : ℚ)) := one_div_pos.mpr h3x
  linarith

end Delta3Lower

/-! ## 5. The attaining family `f ≡ 0`, `g = t⁵` and `δ₃ ≤ 1/60` (L4) -/

section AttainingFamily

/-- The attaining family's coefficient `f`: identically zero. -/
noncomputable def delta3F : MvPolynomial (Fin 2) ℚ := 0

/-- The attaining family's coefficient `g`: the monomial `t⁵ = (X 1)⁵`.  Locally at the origin of
the `ℚ`-model `y² = x³ + t⁵` this is exactly the `II^*` configuration: `ord₀ f = ∞ ≥ 4`,
`ord₀ g = 5 < 6` (so the origin is **in** `minOpens46`) and `ord₀ Δ = 10`. -/
noncomputable def delta3G : MvPolynomial (Fin 2) ℚ := X 1 ^ 5

/-- The `(c, d)`-weighted order of `g = t⁵` is `5d`. -/
theorem weightedOrd_delta3G (c d : ℕ) :
    weightedOrd ![c, d] delta3G = ((5 * d : ℕ) : ℕ∞) := by
  have h1 : (![c, d] : Fin 2 → ℕ) 1 = d := rfl
  rw [delta3G, weightedOrd_pow_eq, weightedOrd_X, h1]
  exact d3_smul_natCast 5 d

/-- The `(c, d)`-weighted order of `Δ = 27 g² = 27 t¹⁰` is `10d`. -/
theorem weightedOrd_disc_delta3G (c d : ℕ) :
    weightedOrd ![c, d] (weierstrassDiscriminant delta3F delta3G) = ((10 * d : ℕ) : ℕ∞) := by
  have hΔ : weierstrassDiscriminant delta3F delta3G = 27 * delta3G ^ 2 := by
    rw [weierstrassDiscriminant, delta3F]
    ring
  rw [hΔ]
  have hnum : (27 : MvPolynomial (Fin 2) ℚ) = C (27 : ℚ) := (map_ofNat C 27).symm
  rw [hnum, weightedOrd_mul_eq, weightedOrd_C_of_ne_zero _ (by norm_num), zero_add,
    weightedOrd_pow_eq, weightedOrd_delta3G]
  have h2 : (2 : ℕ) • ((5 * d : ℕ) : ℕ∞) = ((10 * d : ℕ) : ℕ∞) := by
    rw [d3_smul_natCast]
    exact ENat.natCast_inj.mpr (by ring)
  exact h2

/-- The attaining family is **inside** the minimal class: `ord₀ g = 5 ≤ 5`. -/
theorem delta3G_ord0_le_five : weightedOrd ![1, 1] delta3G ≤ ((5 : ℕ) : ℕ∞) := by
  have h := weightedOrd_delta3G 1 1
  have h5 : 5 * 1 = 5 := by norm_num
  rw [h5] at h
  exact le_of_eq h

/-- **The attaining certificate, `A`.**  For the weight `w_j = (10j, 15j, 1, 6j)` on the model
`(f, g) = (0, t⁵)` one has

    M = min (min 2b 3a) n = min (min 30j 30j) 30j = 30j,
    Σw = 10j + 15j + 1 + 6j = 31j + 1,
    A = Σw − M = j + 1. -/
theorem delta3_witness_A (j : ℕ) :
    wLogDisc (10 * j) (15 * j) 1 (6 * j)
        (min (min (2 * (15 * j)) (3 * (10 * j))) (5 * (6 * j))) = j + 1 := by
  have h1 : 2 * (15 * j) = 30 * j := by ring
  have h2 : 3 * (10 * j) = 30 * j := by ring
  have h3 : 5 * (6 * j) = 30 * j := by ring
  rw [wLogDisc, h1, h2, h3, min_self, min_self]
  omega

/-- **The attaining certificate, `n` and `ν`.**  With `w_j = (10j, 15j, 1, 6j)`: `ord_w g = 30j`
and `ord_w Δ = 60j`. -/
theorem delta3_witness_n_nu (j : ℕ) :
    weightedOrd ![1, 6 * j] delta3G = ((30 * j : ℕ) : ℕ∞) ∧
      weightedOrd ![1, 6 * j] (weierstrassDiscriminant delta3F delta3G)
        = ((60 * j : ℕ) : ℕ∞) := by
  constructor
  · have h := weightedOrd_delta3G 1 (6 * j)
    have h5 : 5 * (6 * j) = 30 * j := by ring
    rwa [h5] at h
  · have h := weightedOrd_disc_delta3G 1 (6 * j)
    have h10 : 10 * (6 * j) = 60 * j := by ring
    rwa [h10] at h

/-- **The attaining certificate, ratio.**  For every `j`, the weight `w_j = (10j, 15j, 1, 6j)` on
`(f, g) = (0, t⁵)` has

    σ(w_j) = A / ν = (j + 1) / (60j);

together with `delta3_witness_limit` this is `1/60 + 1/(60j) ↓ 1/60`, i.e. the `g`-side bound
`1/60 + 1/(2n)` of `delta3_lower_of_ord0_g_le_five` is **saturated** by the family
(`n = 30j`, so `1/(2n) = 1/(60j)`). -/
theorem delta3_witness_ratio (j : ℕ) :
    (wLogDisc (10 * j) (15 * j) 1 (6 * j)
        (min (min (2 * (15 * j)) (3 * (10 * j))) (5 * (6 * j))) : ℚ)
        / ((60 * j : ℕ) : ℚ)
      = ((j : ℚ) + 1) / (60 * (j : ℚ)) := by
  rw [delta3_witness_A j]
  push_cast
  ring

/-- **`δ₃ ≤ 1/60`.**  For every `ε > 0` some weight of the attaining family has ratio below
`1/60 + ε`: `1/60` is the infimum of `σ` along the family, and it is **not** attained
(`σ(w_j) = 1/60 + 1/(60j) > 1/60` for every finite `j`). -/
theorem delta3_witness_limit :
    ∀ ε : ℚ, 0 < ε → ∃ j : ℕ, 0 < j ∧
      ((j : ℚ) + 1) / (60 * (j : ℚ)) < (1 / 60 : ℚ) + ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (60 * ε))
  refine ⟨N + 1, by omega, ?_⟩
  set t : ℚ := ((N + 1 : ℕ) : ℚ) with ht
  have htpos : (0 : ℚ) < t := by
    rw [ht, Nat.cast_add, Nat.cast_one]
    have hN0 : (0 : ℚ) ≤ (N : ℚ) := by positivity
    linarith
  have hN' : (1 : ℚ) / (60 * ε) < t := by
    rw [ht, Nat.cast_add, Nat.cast_one]
    linarith [hN]
  have h60e : (0 : ℚ) < 60 * ε := by linarith
  have h1 : (1 : ℚ) < t * (60 * ε) := (div_lt_iff₀ h60e).mp hN'
  have h2 : (1 : ℚ) / (60 * t) < ε := by
    rw [div_lt_iff₀ (by linarith : (0 : ℚ) < 60 * t)]
    rw [show ε * (60 * t) = t * (60 * ε) by ring]
    exact h1
  have h3 : (t + 1) / (60 * t) = (1 / 60 : ℚ) + 1 / (60 * t) := by
    have htne : t ≠ 0 := ne_of_gt htpos
    have h60tne : (60 : ℚ) * t ≠ 0 := mul_ne_zero (by norm_num) htne
    field_simp
  rw [h3]
  linarith

end AttainingFamily

/-! ## 6. The bounded-but-not-minimal witness: the degree bound alone gives `δ₃ = 0` -/

section NonMinimalWitness

/-- The bounded-but-**not**-minimal witness: `f ≡ 0`, `g = s¹⁸ + t¹⁸`.  It satisfies the degree
bound `deg g = 18` but `ord₀ g = 18 ≥ 6` and `ord₀ f = ∞ ≥ 4`, so it lies **off** `minOpens46`
(`depthProjLocus F G 4 6`). -/
noncomputable def delta3NonMinG : MvPolynomial (Fin 2) ℚ := X 0 ^ 18 + X 1 ^ 18

/-- The `(c, 2c+1)`-weighted order of `g = s¹⁸ + t¹⁸` is `18c`: the two monomials have distinct
weights `18c < 18(2c+1)`, so they cannot cancel. -/
theorem weightedOrd_delta3NonMinG (c : ℕ) :
    weightedOrd ![c, 2 * c + 1] delta3NonMinG = ((18 * c : ℕ) : ℕ∞) := by
  have h0 : weightedOrd ![c, 2 * c + 1] ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 18)
      = ((18 * c : ℕ) : ℕ∞) := by
    have hc0 : (![c, 2 * c + 1] : Fin 2 → ℕ) 0 = c := rfl
    rw [weightedOrd_pow_eq, weightedOrd_X, hc0]
    exact d3_smul_natCast 18 c
  have h1 : weightedOrd ![c, 2 * c + 1] ((X 1 : MvPolynomial (Fin 2) ℚ) ^ 18)
      = ((18 * (2 * c + 1) : ℕ) : ℕ∞) := by
    have hc1 : (![c, 2 * c + 1] : Fin 2 → ℕ) 1 = 2 * c + 1 := rfl
    rw [weightedOrd_pow_eq, weightedOrd_X, hc1]
    exact d3_smul_natCast 18 (2 * c + 1)
  have hne : weightedOrd ![c, 2 * c + 1] ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 18)
      ≠ weightedOrd ![c, 2 * c + 1] ((X 1 : MvPolynomial (Fin 2) ℚ) ^ 18) := by
    rw [h0, h1]
    intro hcontra
    have hc := ENat.natCast_inj.mp hcontra
    omega
  have hle : ((18 * c : ℕ) : ℕ∞) ≤ ((18 * (2 * c + 1) : ℕ) : ℕ∞) := by
    rw [ENat.natCast_le_natCast]
    omega
  rw [delta3NonMinG, weightedOrd_add_eq_of_ne ![c, 2 * c + 1] hne, h0, h1]
  exact min_eq_left hle

/-- The `(c, 2c+1)`-weighted order of `Δ = 27 g²` is `36c`. -/
theorem weightedOrd_disc_delta3NonMinG (c : ℕ) :
    weightedOrd ![c, 2 * c + 1]
        (weierstrassDiscriminant (0 : MvPolynomial (Fin 2) ℚ) delta3NonMinG)
      = ((36 * c : ℕ) : ℕ∞) := by
  have hΔ : weierstrassDiscriminant (0 : MvPolynomial (Fin 2) ℚ) delta3NonMinG
      = 27 * delta3NonMinG ^ 2 := by
    rw [weierstrassDiscriminant]
    ring
  rw [hΔ]
  have hnum : (27 : MvPolynomial (Fin 2) ℚ) = C (27 : ℚ) := (map_ofNat C 27).symm
  rw [hnum, weightedOrd_mul_eq, weightedOrd_C_of_ne_zero _ (by norm_num), zero_add,
    weightedOrd_pow_eq, weightedOrd_delta3NonMinG]
  have h2 : (2 : ℕ) • ((18 * c : ℕ) : ℕ∞) = ((36 * c : ℕ) : ℕ∞) := by
    rw [d3_smul_natCast]
    exact ENat.natCast_inj.mpr (by ring)
  exact h2

/-- **The non-minimal witness: `A = 1`.**  For `w_c = (6c, 9c, c, 2c+1)` on
`(f, g) = (0, s¹⁸ + t¹⁸)` one has `Σw = 18c + 1` and `M = min (min 2b 3a) n = 18c`, so `A = 1`. -/
theorem delta3NonMin_A (c : ℕ) :
    wLogDisc (6 * c) (9 * c) c (2 * c + 1)
        (min (min (2 * (9 * c)) (3 * (6 * c))) (18 * c)) = 1 := by
  have h1 : 2 * (9 * c) = 18 * c := by ring
  have h2 : 3 * (6 * c) = 18 * c := by ring
  rw [wLogDisc, h1, h2, min_self, min_self]
  omega

/-- **The non-minimal witness: `σ = 1/(36c) → 0`.**  So `δ₃ = 0` once the `(4,6)`-minimality
condition is dropped, even keeping `deg g = 18`: the degree bound alone does **not** give
`δ₃ > 0`. -/
theorem delta3NonMin_ratio (c : ℕ) :
    (wLogDisc (6 * c) (9 * c) c (2 * c + 1)
        (min (min (2 * (9 * c)) (3 * (6 * c))) (18 * c)) : ℚ)
        / ((36 * c : ℕ) : ℚ)
      = 1 / (36 * (c : ℚ)) := by
  rw [delta3NonMin_A c]
  push_cast
  ring

/-- **The non-minimal witness tends to `0`**: for every `ε > 0` some `c` gives a ratio below
`ε`. -/
theorem delta3NonMin_tendsto_zero :
    ∀ ε : ℚ, 0 < ε → ∃ c : ℕ, 0 < c ∧ (1 : ℚ) / (36 * (c : ℚ)) < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (36 * ε))
  refine ⟨N + 1, by omega, ?_⟩
  set t : ℚ := ((N + 1 : ℕ) : ℚ) with ht
  have htpos : (0 : ℚ) < t := by
    rw [ht, Nat.cast_add, Nat.cast_one]
    have hN0 : (0 : ℚ) ≤ (N : ℚ) := by positivity
    linarith
  have hN' : (1 : ℚ) / (36 * ε) < t := by
    rw [ht, Nat.cast_add, Nat.cast_one]
    linarith [hN]
  have h36e : (0 : ℚ) < 36 * ε := by linarith
  have h1 : (1 : ℚ) < t * (36 * ε) := (div_lt_iff₀ h36e).mp hN'
  rw [div_lt_iff₀ (by linarith : (0 : ℚ) < 36 * t)]
  rw [show ε * (36 * t) = t * (36 * ε) by ring]
  exact h1

end NonMinimalWitness

/-! ## 7. Origin orders in the `(4,6)`-minimal class, and the fiber-level value (L5) -/

section MinimalOrdDelta

/-- **Lemma 4 of the dossier, core case.**  If the total-degree orders `x = ord₀ f` and
`y = ord₀ g` satisfy `3x ≠ 2y`, then the two leading terms of `Δ = 4 f³ + 27 g²` have distinct
total degrees and cannot cancel:

    ord₀ Δ = min (3 · ord₀ f) (2 · ord₀ g).

No initial-form hypothesis is needed: in the `(4,6)`-minimal class `3x ≠ 2y` is automatic on the
two branches of the next two theorems. -/
theorem ord0_disc_eq_min (f g : MvPolynomial (Fin 2) ℚ) {x y : ℕ}
    (hfx : weightedOrd ![1, 1] f = (x : ℕ∞)) (hgy : weightedOrd ![1, 1] g = (y : ℕ∞))
    (hne : 3 * x ≠ 2 * y) :
    weightedOrd ![1, 1] (weierstrassDiscriminant f g) = ((min (3 * x) (2 * y) : ℕ) : ℕ∞) := by
  have hΔ : weierstrassDiscriminant f g = 4 * f ^ 3 + 27 * g ^ 2 := rfl
  have h4 : weightedOrd ![1, 1] (4 * f ^ 3 : MvPolynomial (Fin 2) ℚ) = ((3 * x : ℕ) : ℕ∞) := by
    have hnum : (4 : MvPolynomial (Fin 2) ℚ) = C (4 : ℚ) := (map_ofNat C 4).symm
    rw [hnum, weightedOrd_mul_eq, weightedOrd_C_of_ne_zero _ (by norm_num), zero_add,
      weightedOrd_pow_eq, hfx]
    exact d3_smul_natCast 3 x
  have h27 : weightedOrd ![1, 1] (27 * g ^ 2 : MvPolynomial (Fin 2) ℚ) = ((2 * y : ℕ) : ℕ∞) := by
    have hnum : (27 : MvPolynomial (Fin 2) ℚ) = C (27 : ℚ) := (map_ofNat C 27).symm
    rw [hnum, weightedOrd_mul_eq, weightedOrd_C_of_ne_zero _ (by norm_num), zero_add,
      weightedOrd_pow_eq, hgy]
    exact d3_smul_natCast 2 y
  have hneq : weightedOrd ![1, 1] (4 * f ^ 3 : MvPolynomial (Fin 2) ℚ)
      ≠ weightedOrd ![1, 1] (27 * g ^ 2 : MvPolynomial (Fin 2) ℚ) := by
    rw [h4, h27]
    intro hcontra
    exact hne (ENat.natCast_inj.mp hcontra)
  rw [hΔ, weightedOrd_add_eq_of_ne ![1, 1] hneq, h4, h27]
  exact d3_min_natCast (3 * x) (2 * y)

/-- **Lemma 4, first branch: `ord₀ f ≥ 4` and `ord₀ g ≤ 5` give `ord₀ Δ = 2 · ord₀ g ≤ 10`.**
This is the `I_0^*`/`I_n^*`/`II^*` branch of the Kodaira table; in particular `II^*`
(`ord₀Δ = 10`) is the only type attaining `1/60` at the fiber level. -/
theorem ord0_disc_le_ten_of_minimal (f g : MvPolynomial (Fin 2) ℚ) {x y : ℕ}
    (hfx : weightedOrd ![1, 1] f = (x : ℕ∞)) (hgy : weightedOrd ![1, 1] g = (y : ℕ∞))
    (hx : 4 ≤ x) (hy : y ≤ 5) :
    weightedOrd ![1, 1] (weierstrassDiscriminant f g) = ((2 * y : ℕ) : ℕ∞) ∧ 2 * y ≤ 10 := by
  have hne : 3 * x ≠ 2 * y := by omega
  have h := ord0_disc_eq_min f g hfx hgy hne
  have hmin : min (3 * x) (2 * y) = 2 * y := min_eq_right (by omega)
  rw [hmin] at h
  exact ⟨h, by omega⟩

/-- **Lemma 4, second branch: `ord₀ f ≤ 3` and `ord₀ g ≥ 6` give `ord₀ Δ = 3 · ord₀ f ≤ 9`.**
This is the `III^*`/`II`-side branch. -/
theorem ord0_disc_le_nine_of_ord0_f_le_three_ord0_g_ge_six (f g : MvPolynomial (Fin 2) ℚ) {x y : ℕ}
    (hfx : weightedOrd ![1, 1] f = (x : ℕ∞)) (hgy : weightedOrd ![1, 1] g = (y : ℕ∞))
    (hx : x ≤ 3) (hy : 6 ≤ y) :
    weightedOrd ![1, 1] (weierstrassDiscriminant f g) = ((3 * x : ℕ) : ℕ∞) ∧ 3 * x ≤ 9 := by
  have hne : 3 * x ≠ 2 * y := by omega
  have h := ord0_disc_eq_min f g hfx hgy hne
  have hmin : min (3 * x) (2 * y) = 3 * x := min_eq_left (by omega)
  rw [hmin] at h
  exact ⟨h, by omega⟩

/-- **Fiber-level floor (L5, reuse).**  Every singular minimal Kodaira fiber with `ord(Δ) ≤ 24`
obeys `lct(X, π^*Δ) = lct(X, F)/ord(Δ) ≥ 1/60`
(`kodaira_delta_lct_ge_one_sixtieth`, `StringTheory/BlowupLogDiscrepancy.lean`). -/
theorem delta3_fiber_floor (k : KodairaFiber) (hsing : k.isSingular) (hord : k.ordDelta ≤ 24) :
    (1 : ℚ) / 60 ≤ k.deltaLct :=
  kodaira_delta_lct_ge_one_sixtieth k hsing hord

/-- **The fiber-level value `1/60` is attained, exactly, by `II^*`** — and by no other type
(`kodaira_delta_lct_eq_one_sixtieth_II_star`): `lct(X, π^*Δ) = (1/6)/10 = 1/60`.  This is the
fiber-layer counterpart of the weight-layer limit `delta3_witness_limit`: the weight layer gives
a **strict** infimum (`σ(w_j) = 1/60 + 1/(60j) > 1/60` for all `j`), the fiber layer attains
`1/60`. -/
theorem delta3_II_star_fiber_value : KodairaFiber.II_star.deltaLct = (1 : ℚ) / 60 :=
  kodaira_delta_lct_eq_one_sixtieth_II_star

end MinimalOrdDelta

end BirkarProblem6.StringTheory

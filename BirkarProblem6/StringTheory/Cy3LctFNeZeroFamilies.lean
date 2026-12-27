import Mathlib
import BirkarProblem6.StringTheory.Cy3WeightedBlowupLct

/-!
# Explicit `δ`-lct lower bounds for `f ≠ 0` Weierstrass CY3 families

The `f = 0` side of the Weierstrass CY3 model `X : y² = x³ + f(s,t)x + g(s,t)`
(`Δ = 4f³ + 27g²`) is covered by `weightedOrd_weierstrass_eq_min` and
`weightedOrd_disc_of_f_zero` (`Cy3WeightedBlowupLct.lean`): for `f = 0` the discriminant is
`27 g²`, so `ord_E(Δ) = 2 · ord_E(g)` and every weighted-blow-up ratio depends only on the
`g`-order.  This module supplies the missing `f ≠ 0` side.

## 1. The two arithmetic engines (closed forms)

For weights `(a, b, c, d)` on `(x, y, s, t)` the `f ≠ 0` equation `y² - x³ - f x - g` has
weighted order

  `m = min (min (2b) (3a)) (min (f_ord + a) (g_ord))`

where `f_ord` is the `(c, d)`-order of `f` and `g_ord` that of `g`; the log discrepancy of
the weighted blow-up is `E = a + b + c + d - m`.  Then `ord_w(Δ) ≥ min (3 f_ord) (2 g_ord)`
(with equality whenever the initial forms do not cancel), and `E / ord_w(Δ)` is bounded
below by the following two engines.

* `fNeZero_weight_bound` (**`f`-term engine**): if `x ≤ α c` and `x ≤ β d` then

    `x * (4 (α + β) - α β) ≤ 4 α β E`,

  i.e. `a(E)/ord_E(Δ) ≥ (4(α+β) - αβ) / (12 α β)` when `ord_E(Δ) = 3x`
  (`fNeZero_ratio_lower_bound`).  The `f = 0` counterpart `weight_bound_pair`
  (`Cy3LctSharp.lean`) has `6` in place of `4`, because the new constraint `m ≤ x + a`
  replaces `m ≤ n`: `1/6` becomes `1/4`.

* `monomial_weight_bound` (**monomial `(f, g)` engine**): for `f = s^p`, `g = t^q`
  (`f_ord = pc`, `g_ord = qd`, `ord_w(Δ) = min (3pc) (2qd)`) one has

    `min (3 p c) (2 q d) * (6 p + 4 q - p q) ≤ 12 p q E`,

  i.e. `a(E)/ord_E(Δ) ≥ (6p + 4q - pq) / (12 p q)`.

## 2. The three explicit `f ≠ 0` families

* **Family A** `f = s⁷ + t⁹`, `g = 0` (`PA79F`, `ΔA79F = 4(s⁷+t⁹)³`):
  `ord_w(Δ) = 3 min(7c, 9d)`, sharp value `1/756 = 1/(12·7·9)`, attained at
  `(a,b,c,d) = (126,189,36,28)` with `E = 1` (`lct_fNeZero_A79_sharp`).
  For the `f = 0` model with the *same* monomials (`PA79Zero = y² - x³ - (s⁷+t⁹)`) the sharp
  value is `11/252`, attained at `(42,63,18,14)` with `E = 11`, `ord(Δ) = 252`
  (`lct_fZero_A79_sharp`): **`f ≠ 0` changes the answer by the factor `33`**
  (`fNeZero_changes_answer_A79`).  The paper's `1/3444` is the `f = 0` formula
  `12pq/(6(p+q) - pq)` at `(p,q) = (7,41)` (`fZero_sharp_formula_7_41`); there the `f ≠ 0`
  formula `12pq/(4(p+q)-pq)` degenerates because `4(7+41) < 7·41`.

* **Family B** `f = s¹¹`, `g = t⁹` (`PB119F`, `ΔB119F = 4 s³³ + 27 t¹⁸`):
  `ord_w(Δ) = min(33c, 18d)`, sharp value `1/396`, attained at `(66,99,12,22)` with `E = 1`
  (`lct_fNeZero_B119_sharp`).  The small instance `f = s⁴`, `g = t⁶` (order pattern
  `ord f = 4`, `ord g = 6`, `ord Δ = 12` of `I₆^*`) has sharp value `1/12`, attained at
  `(2,3,1,1)` (`lct_fNeZero_B46_sharp`).

* **Family C** `f = 1` (a unit at the origin), `g = s⁷ + t⁹` (`ΔUnitC = 4 + 27(s⁷+t⁹)²`):
  `weightedOrd w Δ = 0` for **every** weight (`weightedOrd_disc_fUnit`), so with `f(0) ≠ 0`
  there is no `δ`-lct constraint at the origin at all, whereas the `f = 0` model with the
  same `g` has `ord_w(Δ) = 2 min(7c, 9d) > 0` (`weightedOrd_ΔA79Zero`).

## 3. Honest scope

* Every lower bound here concerns **weighted blow-ups centred at the origin of `𝔸⁴`** (the
  local model at a point of the base): the bounds hold for all integer weight vectors `w`
  with canonical discrepancy `1 ≤ E`, and the matching upper bound is the `localThreshold`
  bound coming from `weighted_pair_integrableNear_bound` at the sharp weight
  (`lct_fNeZero_A79_analytic_pair_bound`, giving `t < 1/756`).  The sharp values
  `1/756`, `1/396`, `1/12` are exact infima **over weighted blow-ups**; they are not proved
  `δ`-lct values of `X_{f,g}`, and nothing is claimed about general divisorial valuations.
* No global statement (all points of `ℙ²`, minimality, global `klt`, `δ₃(ℙ²) > 0`, or the
  `1/3444` reduced-`f = 0` lower bound of the paper notes) is proved here; the `1/3444`
  material appears only as the pure arithmetic identity `fZero_sharp_formula_7_41`.
* No `sorry`, no new axioms: all declarations depend only on `propext`,
  `Classical.choice`, `Quot.sound`.
-/

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

open MvPolynomial

/-! ## 1. Arithmetic engines for `f ≠ 0` weighted blow-ups -/

section ArithmeticEngines

/-- **`f`-term engine (core, abstract `m`).**  For natural numbers with `m ≤ 3a`, `m ≤ 2b`,
`m ≤ x + a`, `m ≤ a + b + c + d` and the base bounds `x ≤ α c`, `x ≤ β d`, one has
`x (4(α+β) - αβ) ≤ 4 α β (a + b + c + d - m)`.  This is the `f ≠ 0` analogue of the core
of `weight_bound_pair`, the new constraint `m ≤ x + a` replacing `m ≤ n`. -/
theorem fNeZero_weight_bound_core (α β a b c d x m : ℕ)
    (hm3a : m ≤ 3 * a) (hm2b : m ≤ 2 * b) (hmxa : m ≤ x + a)
    (hXm : m ≤ a + b + c + d) (hnc : x ≤ α * c) (hnd : x ≤ β * d) :
    x * (4 * (α + β) - α * β) ≤ 4 * (α * β * (a + b + c + d - m)) := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = a + b + c + d - m := ⟨_, rfl⟩
  rw [← hE]
  have hXeq : a + b + c + d = m + E := by omega
  set M : ℕ := α * β * m with hM
  set EE : ℕ := α * β * E with hEE
  set XX : ℕ := α * β * x with hXX
  set S : ℕ := (α + β) * x with hS
  have h1 : 5 * m ≤ 6 * (a + b) := by omega
  have h2 : S ≤ α * β * (c + d) := by
    have hc' : β * x ≤ α * β * c := by
      calc β * x ≤ β * (α * c) := Nat.mul_le_mul_left β hnc
        _ = α * β * c := by ring
    have hd' : α * x ≤ α * β * d := by
      calc α * x ≤ α * (β * d) := Nat.mul_le_mul_left α hnd
        _ = α * β * d := by ring
    calc S = (α + β) * x := hS
      _ = α * x + β * x := by ring
      _ ≤ α * β * d + α * β * c := Nat.add_le_add hd' hc'
      _ = α * β * (c + d) := by ring
  have hA : 6 * S ≤ M + 6 * EE := by
    have hb : 5 * M ≤ 6 * (α * β * (a + b)) := by
      have h := Nat.mul_le_mul_left (α * β) h1
      calc 5 * M = α * β * (5 * m) := by rw [hM]; ring
        _ ≤ α * β * (6 * (a + b)) := h
        _ = 6 * (α * β * (a + b)) := by ring
    have hcd : 6 * S ≤ 6 * (α * β * (c + d)) := by
      rw [hS]; exact Nat.mul_le_mul_left 6 h2
    have htot : 5 * M + 6 * S ≤ 6 * (α * β * (a + b + c + d)) := by
      calc 5 * M + 6 * S
          ≤ 6 * (α * β * (a + b)) + 6 * (α * β * (c + d)) := Nat.add_le_add hb hcd
        _ = 6 * (α * β * (a + b + c + d)) := by ring
    rw [hXeq] at htot
    have hexp : 6 * (α * β * (m + E)) = 6 * M + 6 * EE := by
      rw [hM, hEE]; ring
    rw [hexp] at htot
    omega
  have hB : M + 2 * S ≤ 2 * EE + 2 * XX := by
    have hb2 : M ≤ 2 * (α * β * b) := by
      have h := Nat.mul_le_mul_left (α * β) hm2b
      calc M = α * β * m := hM
        _ ≤ α * β * (2 * b) := h
        _ = 2 * (α * β * b) := by ring
    have hcd2 : 2 * S ≤ 2 * (α * β * (c + d)) := by
      rw [hS]; exact Nat.mul_le_mul_left 2 h2
    have hlo : 2 * (α * β * a) + M + 2 * S ≤
        2 * (α * β * a) + 2 * (α * β * b) + 2 * (α * β * (c + d)) := by omega
    have hup : 2 * (α * β * a) + M + 2 * S ≤ 2 * (α * β * (m + E)) := by
      calc 2 * (α * β * a) + M + 2 * S
          ≤ 2 * (α * β * a) + 2 * (α * β * b) + 2 * (α * β * (c + d)) := hlo
        _ = 2 * (α * β * (a + b + c + d)) := by ring
        _ = 2 * (α * β * (m + E)) := by rw [hXeq]
    have hxa : M ≤ XX + α * β * a := by
      have h := Nat.mul_le_mul_left (α * β) hmxa
      calc M = α * β * m := hM
        _ ≤ α * β * (x + a) := h
        _ = α * β * x + α * β * a := by ring
        _ = XX + α * β * a := by rw [hXX]
    have hexp2 : 2 * (α * β * (m + E)) = 2 * M + 2 * EE := by
      rw [hM, hEE]; ring
    rw [hexp2] at hup
    omega
  have h5 : 8 * S ≤ 8 * EE + 2 * XX := by omega
  have hstep : 4 * S ≤ 4 * EE + XX := by omega
  rcases le_total (α * β) (4 * (α + β)) with hle | hgt
  · have hsplit : 4 * (α + β) = (4 * (α + β) - α * β) + α * β := by omega
    have h1' : x * (4 * (α + β)) = x * (4 * (α + β) - α * β) + x * (α * β) := by
      conv_lhs => rw [hsplit]
      rw [mul_add]
    have h2' : x * (α * β) = XX := by rw [hXX]; ring
    have h3' : x * (4 * (α + β)) = 4 * S := by rw [hS]; ring
    have hGX : x * (4 * (α + β) - α * β) + XX = 4 * S := by
      rw [← h2', ← h3']; exact h1'.symm
    omega
  · have hz : 4 * (α + β) - α * β = 0 := by omega
    rw [hz, Nat.mul_zero]
    exact Nat.zero_le _

/-- **`f`-term engine.**  For weights `(a,b,c,d)` whose `f`-order `x` satisfies `x ≤ α c`
and `x ≤ β d`, the weighted blow-up with discrepancy
`E = a + b + c + d - min (min (2b) (3a)) (x + a)` satisfies
`x * (4 (α + β) - α β) ≤ 4 α β E`. -/
theorem fNeZero_weight_bound (α β a b c d x : ℕ)
    (hnc : x ≤ α * c) (hnd : x ≤ β * d)
    (hcanon : 1 ≤ a + b + c + d - min (min (2 * b) (3 * a)) (x + a)) :
    x * (4 * (α + β) - α * β) ≤
      4 * (α * β * (a + b + c + d - min (min (2 * b) (3 * a)) (x + a))) := by
  set m : ℕ := min (min (2 * b) (3 * a)) (x + a) with hm
  have hmX : m ≤ a + b + c + d := by omega
  refine fNeZero_weight_bound_core α β a b c d x m ?_ ?_ ?_ hmX hnc hnd
  · rw [hm]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  · rw [hm]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  · rw [hm]; exact min_le_right _ _

/-- **Closed-form `f`-term ratio bound.**  If `0 < α`, `0 < β`, `0 < x` and `x ≤ α c`,
`x ≤ β d`, then every weighted blow-up with canonical discrepancy `1 ≤ E` satisfies
`a(E)/ord_E(Δ) ≥ (4(α+β) - αβ)/(12 α β)` (with `ord_E(Δ) = 3x`). -/
theorem fNeZero_ratio_lower_bound (α β a b c d x : ℕ) (hα : 0 < α) (hβ : 0 < β)
    (hx : 0 < x) (hnc : x ≤ α * c) (hnd : x ≤ β * d)
    (hcanon : 1 ≤ a + b + c + d - min (min (2 * b) (3 * a)) (x + a)) :
    ((4 * (α + β) - α * β : ℕ) : ℚ) * ((3 * x : ℕ) : ℚ) ≤
      ((a + b + c + d - min (min (2 * b) (3 * a)) (x + a) : ℕ) : ℚ) *
        (12 * (α : ℚ) * (β : ℚ)) := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = a + b + c + d - min (min (2 * b) (3 * a)) (x + a) := ⟨_, rfl⟩
  have h := fNeZero_weight_bound α β a b c d x hnc hnd hcanon
  rw [← hE] at h
  have hcast : (x : ℚ) * ((4 * (α + β) - α * β : ℕ) : ℚ) ≤
      4 * ((α : ℚ) * (β : ℚ) * (E : ℚ)) := by exact_mod_cast h
  have hx3 : ((3 * x : ℕ) : ℚ) = 3 * (x : ℚ) := by push_cast; ring
  rw [← hE, hx3]
  nlinarith [hcast]

/-- **`f`-term engine at `(α, β) = (7, 9)`.**  Sharp instance: `x ≤ 7c`, `x ≤ 9d` gives
`3x ≤ 756 E`, i.e. `a(E)/ord_E(Δ) ≥ 1/756`. -/
theorem fNeZero_weight_bound_7_9 (a b c d x : ℕ)
    (hnc : x ≤ 7 * c) (hnd : x ≤ 9 * d)
    (hcanon : 1 ≤ a + b + c + d - min (min (2 * b) (3 * a)) (x + a)) :
    3 * x ≤ 756 * (a + b + c + d - min (min (2 * b) (3 * a)) (x + a)) := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = a + b + c + d - min (min (2 * b) (3 * a)) (x + a) := ⟨_, rfl⟩
  have h := fNeZero_weight_bound 7 9 a b c d x hnc hnd hcanon
  rw [← hE] at h
  have h1 : 4 * (7 + 9) - 7 * 9 = 1 := by norm_num
  have h2 : 4 * (7 * 9 * E) = 252 * E := by ring
  rw [h1, Nat.mul_one, h2] at h
  rw [← hE]
  omega

/-- **Monomial `(f, g)` engine (core, abstract `m`).**  For `f = s^p`, `g = t^q` the
orders are `x = p c` and `y = q d`, the discriminant order is `min (3x) (2y)`, and
`m ≤ 3a`, `m ≤ 2b`, `m ≤ x + a`, `m ≤ y` give
`min (3 p c) (2 q d) * (6p + 4q - pq) ≤ 12 p q (a + b + c + d - m)`. -/
theorem monomial_weight_bound_core (p q a b c d m : ℕ)
    (hm3a : m ≤ 3 * a) (hm2b : m ≤ 2 * b) (hmxa : m ≤ p * c + a) (hmy : m ≤ q * d)
    (hXm : m ≤ a + b + c + d) :
    min (3 * (p * c)) (2 * (q * d)) * (6 * p + 4 * q - p * q) ≤
      12 * (p * q * (a + b + c + d - m)) := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = a + b + c + d - m := ⟨_, rfl⟩
  rw [← hE]
  have hXeq : a + b + c + d = m + E := by omega
  set x : ℕ := p * c with hx
  set y : ℕ := q * d with hy
  set K : ℕ := 6 * p + 4 * q - p * q with hK
  set PE : ℕ := p * q * E with hPE
  set Pm : ℕ := p * q * m with hPm
  set Px : ℕ := p * q * x with hPx
  have hRHS : 12 * (p * q * E) = 12 * PE := by rw [hPE]
  have hLHS : min (3 * (p * c)) (2 * (q * d)) = min (3 * x) (2 * y) := by rw [hx, hy]
  rcases le_total (3 * x) (2 * y) with hI | hII
  · -- Case I: discriminant order `3 x = 3 p c`
    have hmin : min (3 * x) (2 * y) = 3 * x := min_eq_left hI
    rw [hLHS, hmin, hRHS]
    rcases le_total (p * q) (6 * p + 4 * q) with hKle | hKgt
    · have hKsplit : 6 * p + 4 * q = K + p * q := by omega
      have hIa : x * (6 * q) + x * (9 * p) ≤ 6 * PE + Pm := by
        have h1 : 5 * Pm ≤ 6 * (p * q * (a + b)) := by
          have h3 : 2 * Pm ≤ 6 * (p * q * a) := by
            have h := Nat.mul_le_mul_left (2 * p * q) hm3a
            calc 2 * Pm = 2 * p * q * m := by rw [hPm]; ring
              _ ≤ 2 * p * q * (3 * a) := h
              _ = 6 * (p * q * a) := by ring
          have h2' : 3 * Pm ≤ 6 * (p * q * b) := by
            have h := Nat.mul_le_mul_left (3 * p * q) hm2b
            calc 3 * Pm = 3 * p * q * m := by rw [hPm]; ring
              _ ≤ 3 * p * q * (2 * b) := h
              _ = 6 * (p * q * b) := by ring
          calc 5 * Pm = 2 * Pm + 3 * Pm := by ring
            _ ≤ 6 * (p * q * a) + 6 * (p * q * b) := Nat.add_le_add h3 h2'
            _ = 6 * (p * q * (a + b)) := by ring
        have hcd : x * (6 * q) + x * (9 * p) ≤ 6 * (p * q * (c + d)) := by
          have hc6 : 6 * q * x = 6 * (p * q * c) := by rw [hx]; ring
          have hd9 : 9 * p * x ≤ 6 * (p * q * d) := by
            have h := Nat.mul_le_mul_left (3 * p) hI
            calc 9 * p * x = 3 * p * (3 * x) := by ring
              _ ≤ 3 * p * (2 * y) := h
              _ = 6 * (p * q * d) := by rw [hy]; ring
          have hsplit2 : x * (6 * q) + x * (9 * p) = 6 * q * x + 9 * p * x := by ring
          rw [hsplit2, hc6]
          calc 6 * (p * q * c) + 9 * p * x ≤ 6 * (p * q * c) + 6 * (p * q * d) :=
              Nat.add_le_add le_rfl hd9
            _ = 6 * (p * q * (c + d)) := by ring
        have hmono : 6 * (p * q * (c + d)) ≤ 6 * (p * q * (m + E)) := by
          have hle : c + d ≤ m + E := by omega
          have h1' := Nat.mul_le_mul_left (p * q) hle
          exact Nat.mul_le_mul_left 6 h1'
        have hIA : 5 * Pm + (x * (6 * q) + x * (9 * p)) ≤ 6 * Pm + 6 * PE := by
          calc 5 * Pm + (x * (6 * q) + x * (9 * p))
              ≤ 6 * (p * q * (a + b)) + 6 * (p * q * (c + d)) := Nat.add_le_add h1 hcd
            _ = 6 * (p * q * (a + b + c + d)) := by ring
            _ = 6 * (p * q * (m + E)) := by rw [hXeq]
            _ = 6 * Pm + 6 * PE := by rw [hPm, hPE]; ring
        omega
      have hIb : Pm + (x * (2 * q) + x * (3 * p)) ≤ 2 * Px + 2 * PE := by
        have h2b : Pm ≤ 2 * (p * q * b) := by
          have h := Nat.mul_le_mul_left (p * q) hm2b
          calc Pm = p * q * m := hPm
            _ ≤ p * q * (2 * b) := h
            _ = 2 * (p * q * b) := by ring
        have hcd : x * (2 * q) + x * (3 * p) ≤ 2 * (p * q * (c + d)) := by
          have hc2 : 2 * q * x = 2 * (p * q * c) := by rw [hx]; ring
          have hd3 : 3 * p * x ≤ 2 * (p * q * d) := by
            have h := Nat.mul_le_mul_left p hI
            calc 3 * p * x = p * (3 * x) := by ring
              _ ≤ p * (2 * y) := h
              _ = 2 * (p * q * d) := by rw [hy]; ring
          have hsplit2 : x * (2 * q) + x * (3 * p) = 2 * q * x + 3 * p * x := by ring
          rw [hsplit2, hc2]
          calc 2 * (p * q * c) + 3 * p * x ≤ 2 * (p * q * c) + 2 * (p * q * d) :=
              Nat.add_le_add le_rfl hd3
            _ = 2 * (p * q * (c + d)) := by ring
        have hxa : Pm ≤ Px + p * q * a := by
          have h := Nat.mul_le_mul_left (p * q) hmxa
          calc Pm = p * q * m := hPm
            _ ≤ p * q * (p * c + a) := h
            _ = p * q * (p * c) + p * q * a := by rw [mul_add]
            _ = Px + p * q * a := by rw [← hx, ← hPx]
        have hlo : 2 * (p * q * a) + Pm + (x * (2 * q) + x * (3 * p)) ≤
            2 * (p * q * a) + 2 * (p * q * b) + 2 * (p * q * (c + d)) := by omega
        have hup : 2 * (p * q * a) + Pm + (x * (2 * q) + x * (3 * p)) ≤
            2 * (p * q * (m + E)) := by
          calc 2 * (p * q * a) + Pm + (x * (2 * q) + x * (3 * p))
              ≤ 2 * (p * q * a) + 2 * (p * q * b) + 2 * (p * q * (c + d)) := hlo
            _ = 2 * (p * q * (a + b + c + d)) := by ring
            _ = 2 * (p * q * (m + E)) := by rw [hXeq]
        have hexp2 : 2 * (p * q * (m + E)) = 2 * Pm + 2 * PE := by rw [hPm, hPE]; ring
        rw [hexp2] at hup
        omega
      have h8 : x * (6 * q) + x * (2 * q) = x * (8 * q) := by rw [← mul_add]; ring
      have h12 : x * (9 * p) + x * (3 * p) = x * (12 * p) := by rw [← mul_add]; ring
      have hcomb : x * (8 * q) + x * (12 * p) ≤ 8 * PE + 2 * Px := by omega
      have h2 : x * (8 * q) + x * (12 * p) = 2 * (x * (6 * p + 4 * q)) := by ring
      rw [h2] at hcomb
      have hcomb2 : x * (6 * p + 4 * q) ≤ 4 * PE + Px := by omega
      have hgoalsplit : x * (6 * p + 4 * q) = x * K + Px := by
        calc x * (6 * p + 4 * q) = x * (K + p * q) := by rw [hKsplit]
          _ = x * K + x * (p * q) := by rw [mul_add]
          _ = x * K + Px := by
              have h' : x * (p * q) = Px := by rw [hPx]; ring
              rw [h']
      rw [hgoalsplit] at hcomb2
      have hgoal : 3 * x * K = 3 * (x * K) := by ring
      rw [hgoal]
      omega
    · have hz : K = 0 := by omega
      rw [hz, Nat.mul_zero]
      exact Nat.zero_le _
  · -- Case II: discriminant order `2 y = 2 q d`
    have hmin : min (3 * x) (2 * y) = 2 * y := min_eq_right hII
    rw [hLHS, hmin, hRHS]
    have hhab : 5 * Pm ≤ 6 * (p * q * (a + b)) := by
      have h3 : 2 * Pm ≤ 6 * (p * q * a) := by
        have h := Nat.mul_le_mul_left (2 * p * q) hm3a
        calc 2 * Pm = 2 * p * q * m := by rw [hPm]; ring
          _ ≤ 2 * p * q * (3 * a) := h
          _ = 6 * (p * q * a) := by ring
      have h2' : 3 * Pm ≤ 6 * (p * q * b) := by
        have h := Nat.mul_le_mul_left (3 * p * q) hm2b
        calc 3 * Pm = 3 * p * q * m := by rw [hPm]; ring
          _ ≤ 3 * p * q * (2 * b) := h
          _ = 6 * (p * q * b) := by ring
      calc 5 * Pm = 2 * Pm + 3 * Pm := by ring
        _ ≤ 6 * (p * q * a) + 6 * (p * q * b) := Nat.add_le_add h3 h2'
        _ = 6 * (p * q * (a + b)) := by ring
    have hcd : y * (4 * q) + y * (6 * p) ≤ 6 * (p * q * (c + d)) := by
      have hc4 : y * (4 * q) ≤ 6 * (p * q * c) := by
        have h := Nat.mul_le_mul_left (2 * q) hII
        calc y * (4 * q) = 2 * q * (2 * y) := by rw [hy]; ring
          _ ≤ 2 * q * (3 * x) := h
          _ = 6 * (p * q * c) := by rw [hx]; ring
      have h2' : y * (6 * p) = 6 * (p * q * d) := by rw [hy]; ring
      calc y * (4 * q) + y * (6 * p) = y * (4 * q) + 6 * (p * q * d) := by rw [h2']
        _ ≤ 6 * (p * q * c) + 6 * (p * q * d) := Nat.add_le_add hc4 le_rfl
        _ = 6 * (p * q * (c + d)) := by ring
    have htot : 5 * Pm + (y * (4 * q) + y * (6 * p)) ≤ 6 * (p * q * (m + E)) := by
      calc 5 * Pm + (y * (4 * q) + y * (6 * p))
          ≤ 6 * (p * q * (a + b)) + 6 * (p * q * (c + d)) := Nat.add_le_add hhab hcd
        _ = 6 * (p * q * (a + b + c + d)) := by ring
        _ = 6 * (p * q * (m + E)) := by rw [hXeq]
    have hexp : 6 * (p * q * (m + E)) = 6 * Pm + 6 * PE := by rw [hPm, hPE]; ring
    rw [hexp] at htot
    have hmy' : Pm ≤ p * q * y := by
      have h := Nat.mul_le_mul_left (p * q) hmy
      calc Pm = p * q * m := hPm
        _ ≤ p * q * (q * d) := h
        _ = p * q * y := by rw [hy]
    have hsum : y * (4 * q + 6 * p) ≤ 6 * PE + Pm := by
      have hsplit3 : y * (4 * q + 6 * p) = y * (4 * q) + y * (6 * p) := by rw [mul_add]
      rw [hsplit3]
      omega
    rcases le_total (p * q) (6 * p + 4 * q) with hKle | hKgt
    · have hKsplit : 6 * p + 4 * q = K + p * q := by omega
      have hstep : y * (6 * p + 4 * q) ≤ 6 * PE + Pm := by
        have hcomm : y * (4 * q + 6 * p) = y * (6 * p + 4 * q) := by ring
        rw [hcomm] at hsum
        exact hsum
      have hgoalsplit : y * (6 * p + 4 * q) = y * K + p * q * y := by
        calc y * (6 * p + 4 * q) = y * (K + p * q) := by rw [hKsplit]
          _ = y * K + y * (p * q) := by rw [mul_add]
          _ = y * K + p * q * y := by ring
      rw [hgoalsplit] at hstep
      have hgoal2 : 2 * y * K = 2 * (y * K) := by ring
      rw [hgoal2]
      omega
    · have hz : K = 0 := by omega
      rw [hz, Nat.mul_zero]
      exact Nat.zero_le _

/-- **Monomial `(f, g)` engine.**  For `f = s^p`, `g = t^q` and weights `(a,b,c,d)` with
canonical discrepancy `E = a + b + c + d - min (min (2b) (3a)) (min (p c + a) (q d)) ≥ 1`,
the discriminant order `min (3 p c) (2 q d)` satisfies
`min (3 p c) (2 q d) * (6p + 4q - pq) ≤ 12 p q E`. -/
theorem monomial_weight_bound (p q a b c d : ℕ)
    (hcanon : 1 ≤ a + b + c + d - min (min (2 * b) (3 * a)) (min (p * c + a) (q * d))) :
    min (3 * (p * c)) (2 * (q * d)) * (6 * p + 4 * q - p * q) ≤
      12 * (p * q * (a + b + c + d -
        min (min (2 * b) (3 * a)) (min (p * c + a) (q * d)))) := by
  set m : ℕ := min (min (2 * b) (3 * a)) (min (p * c + a) (q * d)) with hm
  have hmX : m ≤ a + b + c + d := by omega
  refine monomial_weight_bound_core p q a b c d m ?_ ?_ ?_ ?_ hmX
  · rw [hm]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  · rw [hm]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  · rw [hm]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  · rw [hm]; exact le_trans (min_le_right _ _) (min_le_right _ _)

/-- **Monomial engine at `(p, q) = (11, 9)`**: `min (33c) (18d) ≤ 396 E`. -/
theorem monomial_weight_bound_11_9 (a b c d : ℕ)
    (hcanon : 1 ≤ a + b + c + d - min (min (2 * b) (3 * a)) (min (11 * c + a) (9 * d))) :
    min (33 * c) (18 * d) ≤
      396 * (a + b + c + d - min (min (2 * b) (3 * a)) (min (11 * c + a) (9 * d))) := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ,
      E = a + b + c + d - min (min (2 * b) (3 * a)) (min (11 * c + a) (9 * d)) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = min (33 * c) (18 * d) := ⟨_, rfl⟩
  have h := monomial_weight_bound 11 9 a b c d hcanon
  rw [← hE] at h
  have h3 : min (3 * (11 * c)) (2 * (9 * d)) = m := by
    have ha : 3 * (11 * c) = 33 * c := by ring
    have hb : 2 * (9 * d) = 18 * d := by ring
    rw [ha, hb]
    exact hm.symm
  have h1 : 6 * 11 + 4 * 9 - 11 * 9 = 3 := by norm_num
  have h2 : 12 * (11 * 9 * E) = 1188 * E := by ring
  rw [h3, h1, h2] at h
  rw [← hm, ← hE]
  omega

/-- **Monomial engine at `(p, q) = (4, 6)`**: the sharp bound reduces to `min c d ≤ E`. -/
theorem monomial_weight_bound_4_6 (a b c d : ℕ)
    (hcanon : 1 ≤ a + b + c + d - min (min (2 * b) (3 * a)) (min (4 * c + a) (6 * d))) :
    min c d ≤ a + b + c + d - min (min (2 * b) (3 * a)) (min (4 * c + a) (6 * d)) := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ,
      E = a + b + c + d - min (min (2 * b) (3 * a)) (min (4 * c + a) (6 * d)) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = min c d := ⟨_, rfl⟩
  have h := monomial_weight_bound 4 6 a b c d hcanon
  rw [← hE] at h
  have h3 : min (3 * (4 * c)) (2 * (6 * d)) = 12 * m := by
    rcases le_total c d with hcd | hcd
    · rw [hm, min_eq_left hcd]
      have h1' : 3 * (4 * c) ≤ 2 * (6 * d) := by omega
      rw [min_eq_left h1']
      ring
    · rw [hm, min_eq_right hcd]
      have h2' : 2 * (6 * d) ≤ 3 * (4 * c) := by omega
      rw [min_eq_right h2']
      ring
  have h1 : 6 * 4 + 4 * 6 - 4 * 6 = 24 := by norm_num
  have h2 : 12 * (4 * 6 * E) = 288 * E := by ring
  rw [h3, h1, h2] at h
  rw [← hm, ← hE]
  omega

/-- **`f = 0` comparison engine at `(p, q) = (7, 9)`**: for the model `y² = x³ + g` with
`g = s⁷ + t⁹` the `g`-order `n = min (7c) (9d)` satisfies `11 n ≤ 126 E`, i.e.
`a(E)/ord_E(Δ) ≥ 11/252` (since `ord_E(Δ) = 2n`).  This is `weight_bound_pair` of
`Cy3LctSharp.lean` instantiated at `(7, 9)`. -/
theorem fZero_weight_bound_7_9 (a b c d : ℕ)
    (hcanon : 1 ≤ a + b + c + d - min (min (2 * b) (3 * a)) (min (7 * c) (9 * d))) :
    11 * min (7 * c) (9 * d) ≤
      126 * (a + b + c + d - min (min (2 * b) (3 * a)) (min (7 * c) (9 * d))) := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ,
      E = a + b + c + d - min (min (2 * b) (3 * a)) (min (7 * c) (9 * d)) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = min (7 * c) (9 * d) := ⟨_, rfl⟩
  have h := weight_bound_pair 7 9 a b c d (min (7 * c) (9 * d))
    (min_le_left _ _) (min_le_right _ _) hcanon
  rw [← hE, ← hm] at h
  have h1 : 6 * (7 + 9) - 7 * 9 = 33 := by norm_num
  have h2 : 6 * 7 * 9 = 378 := by norm_num
  rw [h1, h2] at h
  rw [← hE, ← hm]
  omega

end ArithmeticEngines

/-! ## 2. Monomial bookkeeping shared by the three families -/

section MonomialBookkeeping

/-- The support of a monomial with coefficient `1` is the singleton of its exponent. -/
private theorem support_monomial_one_rat (m : Fin 4 →₀ ℕ) :
    (monomial m (1 : ℚ) : MvPolynomial (Fin 4) ℚ).support = {m} := by
  classical
  rw [MvPolynomial.support_monomial]
  simp

/-- `X i * X j ^ e` is the monomial with exponent `single i 1 + single j e`. -/
private theorem X_mul_X_pow_monomial (i j : Fin 4) (e : ℕ) :
    (X i * X j ^ e : MvPolynomial (Fin 4) ℚ) =
      monomial (Finsupp.single i 1 + Finsupp.single j e) (1 : ℚ) := by
  have hX : (X i : MvPolynomial (Fin 4) ℚ) = monomial (Finsupp.single i 1) (1 : ℚ) := by
    simpa using (MvPolynomial.X_pow_eq_monomial (R := ℚ) (n := i) (e := 1))
  rw [hX, MvPolynomial.X_pow_eq_monomial, monomial_mul_monomial, mul_one]

/-- `min` of two casts into `ℕ∞` is the cast of the `ℕ`-minimum. -/
private theorem min_cast_nat (u v : ℕ) :
    min ((u : ℕ) : ℕ∞) ((v : ℕ) : ℕ∞) = ((min u v : ℕ) : ℕ∞) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h]
    have h' : ((u : ℕ) : ℕ∞) ≤ ((v : ℕ) : ℕ∞) := by exact_mod_cast h
    exact (min_eq_left h').symm
  · rw [min_eq_right h]
    have h' : ((v : ℕ) : ℕ∞) ≤ ((u : ℕ) : ℕ∞) := by exact_mod_cast h
    exact (min_eq_right h').symm

/-- `min (a + u) (a + v) = min u v + a`. -/
private theorem min_add_add_eq (a u v : ℕ) : min (a + u) (a + v) = min u v + a := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, min_eq_left (by omega : a + u ≤ a + v)]
    omega
  · rw [min_eq_right h, min_eq_right (by omega : a + v ≤ a + u)]
    omega

end MonomialBookkeeping

/-! ## 3. Family A: `f = s⁷ + t⁹`, `g = 0` (`f ≠ 0`) versus `f = 0`, `g = s⁷ + t⁹` -/

section FamilyA

/-- Base polynomial `s⁷ + t⁹ ∈ ℚ[s, t]`. -/
noncomputable def fA79Base : MvPolynomial (Fin 2) ℚ := X 0 ^ 7 + X 1 ^ 9

/-- Its lift `s⁷ + t⁹ ∈ ℚ[x, y, s, t]`. -/
noncomputable def fA79 : MvPolynomial (Fin 4) ℚ := X 2 ^ 7 + X 3 ^ 9

theorem baseLift_fA79Base : baseLift fA79Base = fA79 := by
  simp [fA79Base, fA79, baseLift]

/-- The `(c, d)`-weighted order of `s⁷ + t⁹` is `min (7c) (9d)`. -/
theorem weightedOrd_fA79Base (c d : ℕ) :
    weightedOrd ![c, d] fA79Base = ((min (7 * c) (9 * d) : ℕ) : ℕ∞) := by
  classical
  have hdisj : Disjoint (X 0 ^ 7 : MvPolynomial (Fin 2) ℚ).support
      (X 1 ^ 9 : MvPolynomial (Fin 2) ℚ).support := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    rw [mem_support_iff, MvPolynomial.X_pow_eq_monomial, coeff_monomial] at h1 h2
    have ha : m = Finsupp.single 0 7 := by
      by_contra h
      exact h1 (ite_eq_right (Ne.symm h))
    have hb : m = Finsupp.single 1 9 := by
      by_contra h
      exact h2 (ite_eq_right (Ne.symm h))
    have hc := congrArg (fun f : Fin 2 →₀ ℕ => f 0) (ha.symm.trans hb)
    simp at hc
  rw [fA79Base, weightedOrd_add_of_disjoint_support _ hdisj,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      weightedOrd_monomial_of_ne_zero _ _ one_ne_zero,
      weightedOrd_monomial_of_ne_zero _ _ one_ne_zero]
  have h0 : Finsupp.weight ![c, d] (Finsupp.single (0 : Fin 2) 7) = 7 * c := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
    simp [smul_eq_mul]
  have h1 : Finsupp.weight ![c, d] (Finsupp.single (1 : Fin 2) 9) = 9 * d := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
    simp [smul_eq_mul]
  rw [h0, h1, min_cast_nat]

/-- The `f ≠ 0` total equation `y² - x³ - (s⁷ + t⁹) x` over `ℚ[x, y, s, t]`. -/
noncomputable def PA79F : MvPolynomial (Fin 4) ℚ :=
  X 1 ^ 2 - X 0 ^ 3 - X 0 * X 2 ^ 7 - X 0 * X 3 ^ 9

theorem PA79F_eq_weierstrassTotalEq : PA79F = weierstrassTotalEq fA79Base 0 := by
  have h0 : baseLift (0 : MvPolynomial (Fin 2) ℚ) = 0 := map_zero _
  rw [PA79F, weierstrassTotalEq, baseLift_fA79Base, fA79, h0]
  ring

/-- The discriminant `Δ = 4 (s⁷ + t⁹)³` of the `f ≠ 0` family A model. -/
noncomputable def ΔA79F : MvPolynomial (Fin 4) ℚ := 4 * (X 2 ^ 7 + X 3 ^ 9) ^ 3

theorem ΔA79F_eq_weierstrassDiscriminant :
    ΔA79F = baseLift (weierstrassDiscriminant fA79Base 0) := by
  have hd : weierstrassDiscriminant fA79Base (0 : MvPolynomial (Fin 2) ℚ) =
      4 * fA79Base ^ 3 := by
    rw [weierstrassDiscriminant]; ring
  rw [ΔA79F, hd, map_mul, map_pow, baseLift_fA79Base, fA79, map_ofNat baseLift 4]

/-- Exact `![a, b, c, d]`-weighted order of the `f ≠ 0` family A equation:
`min (min (2b) (3a)) (min (7c) (9d) + a)`. -/
theorem weightedOrd_PA79F (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] PA79F =
      ((min (min (2 * b) (3 * a)) (min (7 * c) (9 * d) + a) : ℕ) : ℕ∞) := by
  classical
  have hs1 : (X 1 ^ 2 : MvPolynomial (Fin 4) ℚ).support = {Finsupp.single 1 2} := by
    rw [MvPolynomial.X_pow_eq_monomial]; exact support_monomial_one_rat _
  have hs2 : (X 0 ^ 3 : MvPolynomial (Fin 4) ℚ).support = {Finsupp.single 0 3} := by
    rw [MvPolynomial.X_pow_eq_monomial]; exact support_monomial_one_rat _
  have hs3 : (X 0 * X 2 ^ 7 : MvPolynomial (Fin 4) ℚ).support =
      {Finsupp.single 0 1 + Finsupp.single 2 7} := by
    rw [X_mul_X_pow_monomial]; exact support_monomial_one_rat _
  have hs4 : (X 0 * X 3 ^ 9 : MvPolynomial (Fin 4) ℚ).support =
      {Finsupp.single 0 1 + Finsupp.single 3 9} := by
    rw [X_mul_X_pow_monomial]; exact support_monomial_one_rat _
  have h12 : Finsupp.single (1 : Fin 4) 2 ≠ Finsupp.single (0 : Fin 4) 3 := by
    intro h
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
    simp at this
  have h13 : Finsupp.single (1 : Fin 4) 2 ≠
      Finsupp.single (0 : Fin 4) 1 + Finsupp.single (2 : Fin 4) 7 := by
    intro h
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h
    simp at this
  have h14 : Finsupp.single (1 : Fin 4) 2 ≠
      Finsupp.single (0 : Fin 4) 1 + Finsupp.single (3 : Fin 4) 9 := by
    intro h
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h
    simp at this
  have h23 : Finsupp.single (0 : Fin 4) 3 ≠
      Finsupp.single (0 : Fin 4) 1 + Finsupp.single (2 : Fin 4) 7 := by
    intro h
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
    simp at this
  have h24 : Finsupp.single (0 : Fin 4) 3 ≠
      Finsupp.single (0 : Fin 4) 1 + Finsupp.single (3 : Fin 4) 9 := by
    intro h
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
    simp at this
  have h34 : Finsupp.single (0 : Fin 4) 1 + Finsupp.single (2 : Fin 4) 7 ≠
      Finsupp.single (0 : Fin 4) 1 + Finsupp.single (3 : Fin 4) 9 := by
    intro h
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 2) h
    simp at this
  have w1 : weightedOrd ![a, b, c, d] (X 1 ^ 2 : MvPolynomial (Fin 4) ℚ) = ((2 * b : ℕ) : ℕ∞) := by
    rw [MvPolynomial.X_pow_eq_monomial, weightedOrd_monomial_of_ne_zero _ _ one_ne_zero]
    simp [Finsupp.weight_apply, smul_eq_mul]
  have w2 : weightedOrd ![a, b, c, d] (X 0 ^ 3 : MvPolynomial (Fin 4) ℚ) = ((3 * a : ℕ) : ℕ∞) := by
    rw [MvPolynomial.X_pow_eq_monomial, weightedOrd_monomial_of_ne_zero _ _ one_ne_zero]
    simp [Finsupp.weight_apply, smul_eq_mul]
  have w3 : weightedOrd ![a, b, c, d] (X 0 * X 2 ^ 7 : MvPolynomial (Fin 4) ℚ) =
      ((a + 7 * c : ℕ) : ℕ∞) := by
    rw [weightedOrd_mul_eq, weightedOrd_X, weightedOrd_pow_eq, weightedOrd_X]
    simp only [nsmul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_cast
  have w4 : weightedOrd ![a, b, c, d] (X 0 * X 3 ^ 9 : MvPolynomial (Fin 4) ℚ) =
      ((a + 9 * d : ℕ) : ℕ∞) := by
    rw [weightedOrd_mul_eq, weightedOrd_X, weightedOrd_pow_eq, weightedOrd_X]
    simp only [nsmul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_cast
  have hd12 : Disjoint (X 1 ^ 2 : MvPolynomial (Fin 4) ℚ).support (-(X 0 ^ 3 : MvPolynomial (Fin 4) ℚ)).support := by
    rw [support_neg, hs1, hs2, Finset.disjoint_left]
    intro m h1 h2
    rw [Finset.mem_singleton] at h1 h2
    exact h12 (h1.symm.trans h2)
  have hdAB : Disjoint (X 1 ^ 2 + (-(X 0 ^ 3)) : MvPolynomial (Fin 4) ℚ).support
      (-(X 0 * X 2 ^ 7 : MvPolynomial (Fin 4) ℚ)).support := by
    rw [support_neg, hs3, Finset.disjoint_left]
    intro m h1 h2
    rw [Finset.mem_singleton] at h2
    have hmem := support_add (p := (X 1 ^ 2 : MvPolynomial (Fin 4) ℚ)) (q := -(X 0 ^ 3)) h1
    rw [support_neg, hs1, hs2] at hmem
    rcases Finset.mem_union.mp hmem with h | h
    · rw [Finset.mem_singleton] at h
      exact h13 (h.symm.trans h2)
    · rw [Finset.mem_singleton] at h
      exact h23 (h.symm.trans h2)
  have hdABC : Disjoint ((X 1 ^ 2 + (-(X 0 ^ 3))) + (-(X 0 * X 2 ^ 7)) :
      MvPolynomial (Fin 4) ℚ).support (-(X 0 * X 3 ^ 9 : MvPolynomial (Fin 4) ℚ)).support := by
    rw [support_neg, hs4, Finset.disjoint_left]
    intro m h1 h2
    rw [Finset.mem_singleton] at h2
    have hmem := support_add (p := ((X 1 ^ 2 + (-(X 0 ^ 3))) : MvPolynomial (Fin 4) ℚ))
      (q := -(X 0 * X 2 ^ 7)) h1
    rcases Finset.mem_union.mp hmem with h | h
    · have hmem2 := support_add (p := (X 1 ^ 2 : MvPolynomial (Fin 4) ℚ)) (q := -(X 0 ^ 3)) h
      rw [support_neg, hs1, hs2] at hmem2
      rcases Finset.mem_union.mp hmem2 with h' | h'
      · rw [Finset.mem_singleton] at h'
        exact h14 (h'.symm.trans h2)
      · rw [Finset.mem_singleton] at h'
        exact h24 (h'.symm.trans h2)
    · rw [support_neg, hs3, Finset.mem_singleton] at h
      exact h34 (h.symm.trans h2)
  have hA : weightedOrd ![a, b, c, d] (X 1 ^ 2 + (-(X 0 ^ 3)) : MvPolynomial (Fin 4) ℚ) =
      min ((2 * b : ℕ) : ℕ∞) ((3 * a : ℕ) : ℕ∞) := by
    rw [weightedOrd_add_of_disjoint_support _ hd12, weightedOrd_neg, w1, w2]
  have hAB : weightedOrd ![a, b, c, d]
      ((X 1 ^ 2 + (-(X 0 ^ 3))) + (-(X 0 * X 2 ^ 7)) : MvPolynomial (Fin 4) ℚ) =
      min (min ((2 * b : ℕ) : ℕ∞) ((3 * a : ℕ) : ℕ∞)) ((a + 7 * c : ℕ) : ℕ∞) := by
    rw [weightedOrd_add_of_disjoint_support _ hdAB, weightedOrd_neg, hA, w3]
  have hP : PA79F = ((X 1 ^ 2 + (-(X 0 ^ 3))) + (-(X 0 * X 2 ^ 7))) +
      (-(X 0 * X 3 ^ 9)) := by
    rw [PA79F]; ring
  rw [hP, weightedOrd_add_of_disjoint_support _ hdABC, weightedOrd_neg, hAB, w4, min_assoc,
      min_cast_nat, min_cast_nat, min_cast_nat, min_add_add_eq]

/-- Exact `![a, b, c, d]`-weighted order of the family A discriminant:
`3 min (7c) (9d)`. -/
theorem weightedOrd_ΔA79F (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] ΔA79F = ((3 * min (7 * c) (9 * d) : ℕ) : ℕ∞) := by
  have h4 : (4 : MvPolynomial (Fin 4) ℚ) = C 4 := (map_ofNat C 4).symm
  have hg : weightedOrd ![a, b, c, d] (X 2 ^ 7 + X 3 ^ 9 : MvPolynomial (Fin 4) ℚ) =
      ((min (7 * c) (9 * d) : ℕ) : ℕ∞) := by
    rw [← fA79, ← baseLift_fA79Base, weightedOrd_baseLift, weightedOrd_fA79Base]
  rw [ΔA79F, h4, weightedOrd_mul_eq, weightedOrd_C_of_ne_zero _ (by norm_num), zero_add,
      weightedOrd_pow_eq, hg]
  simp only [nsmul_eq_mul]
  norm_cast

/-- **`f ≠ 0` family A: `1/756` lower bound** for every weighted blow-up with canonical
discrepancy at `(f, g) = (s⁷ + t⁹, 0)`. -/
theorem lct_fNeZero_A79_ratio_ge (a b c d : ℕ) (hpos : 0 < min (7 * c) (9 * d))
    (hcanon : 1 ≤ a + b + c + d - min (min (2 * b) (3 * a)) (min (7 * c) (9 * d) + a)) :
    (1 / 756 : ℚ) ≤
      ((a + b + c + d - min (min (2 * b) (3 * a)) (min (7 * c) (9 * d) + a) : ℕ) : ℚ) /
        ((3 * min (7 * c) (9 * d) : ℕ) : ℚ) := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ,
      E = a + b + c + d - min (min (2 * b) (3 * a)) (min (7 * c) (9 * d) + a) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 3 * min (7 * c) (9 * d) := ⟨_, rfl⟩
  have h := fNeZero_weight_bound_7_9 a b c d (min (7 * c) (9 * d))
    (min_le_left _ _) (min_le_right _ _) hcanon
  rw [← hE, ← hn] at h
  have hnpos : 0 < n := by
    rw [hn]; exact Nat.mul_pos (by norm_num) hpos
  rw [← hE, ← hn]
  rw [le_div_iff₀ (by exact_mod_cast hnpos : (0 : ℚ) < (n : ℚ))]
  have hq : (n : ℚ) ≤ 756 * (E : ℚ) := by exact_mod_cast h
  linarith

/-- **Sharpness of family A at `w = ![126, 189, 36, 28]`**: the discrepancy is `1` and the
discriminant order is `756`, so the ratio is exactly `1/756`. -/
theorem lct_fNeZero_A79_sharp :
    let w : Fin 4 → ℕ := ![126, 189, 36, 28]
    weightedOrd w PA79F = (378 : ℕ) ∧
    weightedOrd w ΔA79F = (756 : ℕ) ∧
    (∑ i : Fin 4, w i) - (weightedOrd w PA79F).toNat = 1 ∧
    (((∑ i : Fin 4, w i) - (weightedOrd w PA79F).toNat : ℕ) : ℚ) /
      ((weightedOrd w ΔA79F).toNat : ℚ) = 1 / 756 := by
  intro w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [weightedOrd_PA79F]; norm_num [w]
  · rw [weightedOrd_ΔA79F]; norm_num [w]
  · rw [weightedOrd_PA79F]; norm_num [w, Fin.sum_univ_four]
  · rw [weightedOrd_PA79F, weightedOrd_ΔA79F, ENat.toNat_natCast, ENat.toNat_natCast]
    norm_num [w, Fin.sum_univ_four]

/-- The `f = 0` comparison model `y² - x³ - (s⁷ + t⁹)` (same monomials, `f = 0`). -/
noncomputable def PA79Zero : MvPolynomial (Fin 4) ℚ := X 1 ^ 2 - X 0 ^ 3 - X 2 ^ 7 - X 3 ^ 9

/-- The `f = 0` discriminant `Δ = 27 (s⁷ + t⁹)²`. -/
noncomputable def ΔA79Zero : MvPolynomial (Fin 4) ℚ := 27 * (X 2 ^ 7 + X 3 ^ 9) ^ 2

theorem PA79Zero_eq_weierstrassTotalEq : PA79Zero = weierstrassTotalEq 0 fA79Base := by
  have h0 : baseLift (0 : MvPolynomial (Fin 2) ℚ) = 0 := map_zero _
  rw [PA79Zero, weierstrassTotalEq, h0, baseLift_fA79Base, fA79]
  ring

theorem ΔA79Zero_eq_weierstrassDiscriminant :
    ΔA79Zero = baseLift (weierstrassDiscriminant 0 fA79Base) := by
  have hd : weierstrassDiscriminant (0 : MvPolynomial (Fin 2) ℚ) fA79Base =
      27 * fA79Base ^ 2 := by
    rw [weierstrassDiscriminant]; ring
  rw [ΔA79Zero, hd, map_mul, map_pow, baseLift_fA79Base, fA79, map_ofNat baseLift 27]

/-- Exact weighted order of the `f = 0` family A equation (via
`weightedOrd_weierstrass_eq_min`): `min (min (2b) (3a)) (min (7c) (9d))`. -/
theorem weightedOrd_PA79Zero (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] PA79Zero =
      ((min (min (2 * b) (3 * a)) (min (7 * c) (9 * d)) : ℕ) : ℕ∞) := by
  have hP : PA79Zero = X 1 ^ 2 - X 0 ^ 3 - baseLift fA79Base := by
    rw [PA79Zero, baseLift_fA79Base, fA79]; ring
  rw [hP, weightedOrd_weierstrass_eq_min (R := ℚ) (a := a) (b := b) (c := c) (d := d)
        (g := fA79Base), weightedOrd_fA79Base, min_cast_nat, min_cast_nat]

/-- Exact weighted order of the `f = 0` family A discriminant (via
`weightedOrd_disc_of_f_zero`): `2 min (7c) (9d)`. -/
theorem weightedOrd_ΔA79Zero (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] ΔA79Zero = ((2 * min (7 * c) (9 * d) : ℕ) : ℕ∞) := by
  have hΔ : ΔA79Zero = 27 * baseLift fA79Base ^ 2 := by
    rw [ΔA79Zero, baseLift_fA79Base, fA79]
  rw [hΔ, weightedOrd_disc_of_f_zero (a := a) (b := b) (c := c) (d := d) (g := fA79Base),
      weightedOrd_fA79Base]
  simp only [nsmul_eq_mul]
  norm_cast

/-- **`f = 0` family A: `11/252` lower bound** for the same monomials with `f = 0`. -/
theorem lct_fZero_A79_ratio_ge (a b c d : ℕ) (hpos : 0 < min (7 * c) (9 * d))
    (hcanon : 1 ≤ a + b + c + d - min (min (2 * b) (3 * a)) (min (7 * c) (9 * d))) :
    (11 / 252 : ℚ) ≤
      ((a + b + c + d - min (min (2 * b) (3 * a)) (min (7 * c) (9 * d)) : ℕ) : ℚ) /
        ((2 * min (7 * c) (9 * d) : ℕ) : ℚ) := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ,
      E = a + b + c + d - min (min (2 * b) (3 * a)) (min (7 * c) (9 * d)) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * min (7 * c) (9 * d) := ⟨_, rfl⟩
  have h := fZero_weight_bound_7_9 a b c d hcanon
  rw [← hE] at h
  have hnpos : 0 < n := by
    rw [hn]; exact Nat.mul_pos (by norm_num) hpos
  have hm0 : (n : ℚ) = 2 * ((min (7 * c) (9 * d) : ℕ) : ℚ) := by
    rw [hn]; push_cast; ring
  have hcast : (11 : ℚ) * ((min (7 * c) (9 * d) : ℕ) : ℚ) ≤ 126 * (E : ℚ) := by
    exact_mod_cast h
  rw [← hE, ← hn]
  rw [le_div_iff₀ (by exact_mod_cast hnpos : (0 : ℚ) < (n : ℚ))]
  rw [hm0]
  linarith

/-- **Sharpness of the `f = 0` family A bound at `w = ![42, 63, 18, 14]`**: discrepancy `11`,
discriminant order `252`, ratio `11/252`. -/
theorem lct_fZero_A79_sharp :
    let w : Fin 4 → ℕ := ![42, 63, 18, 14]
    weightedOrd w PA79Zero = (126 : ℕ) ∧
    weightedOrd w ΔA79Zero = (252 : ℕ) ∧
    (∑ i : Fin 4, w i) - (weightedOrd w PA79Zero).toNat = 11 ∧
    (((∑ i : Fin 4, w i) - (weightedOrd w PA79Zero).toNat : ℕ) : ℚ) /
      ((weightedOrd w ΔA79Zero).toNat : ℚ) = 11 / 252 := by
  intro w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [weightedOrd_PA79Zero]; norm_num [w]
  · rw [weightedOrd_ΔA79Zero]; norm_num [w]
  · rw [weightedOrd_PA79Zero]; norm_num [w, Fin.sum_univ_four]
  · rw [weightedOrd_PA79Zero, weightedOrd_ΔA79Zero, ENat.toNat_natCast, ENat.toNat_natCast]
    norm_num [w, Fin.sum_univ_four]

/-- **`f ≠ 0` changes the answer.**  For the same monomials `s⁷ + t⁹` the sharp weighted
blow-up ratio is `11/252` when `f = 0` (`g = s⁷ + t⁹`) and `1/756` when `f = s⁷ + t⁹, g = 0`
— a factor `33`. -/
theorem fNeZero_changes_answer_A79 :
    (1 / 756 : ℚ) < 11 / 252 ∧ (33 : ℚ) * (1 / 756) = 11 / 252 ∧
    (11 / 252 : ℚ) / (1 / 756) = 33 := by
  norm_num

/-- The `f = 0` sharp formula `12pq/(6(p+q) - pq)` reproduces the paper's `1/3444` at
`(p, q) = (7, 41)` (reduced `f = 0` Newton edge `(0, 41)-(7, 0)`), and there the `f ≠ 0`
formula `12pq/(4(p+q) - pq)` degenerates (`4(7+41) < 7·41`), so no positive lower bound
results from the `f`-term engine in that range. -/
theorem fZero_sharp_formula_7_41 :
    12 * 7 * 41 = 3444 ∧ 6 * (7 + 41) - 7 * 41 = 1 ∧ 4 * (7 + 41) < 7 * 41 := by
  norm_num

end FamilyA

/-! ## 4. Family B: nonzero monomials `f = s^p`, `g = t^q` -/

section FamilyB119

/-- The `f ≠ 0` family B equation with `(p, q) = (11, 9)`: `y² - x³ - s¹¹ x - t⁹`. -/
noncomputable def PB119F : MvPolynomial (Fin 4) ℚ :=
  X 1 ^ 2 - X 0 ^ 3 - X 0 * X 2 ^ 11 - X 3 ^ 9

/-- Its discriminant `4 s³³ + 27 t¹⁸`. -/
noncomputable def ΔB119F : MvPolynomial (Fin 4) ℚ := 4 * X 2 ^ 33 + 27 * X 3 ^ 18

/-- Exact weighted order of `PB119F`: `min (min (2b) (3a)) (min (11c + a) (9d))`. -/
theorem weightedOrd_PB119F (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] PB119F =
      ((min (min (2 * b) (3 * a)) (min (11 * c + a) (9 * d)) : ℕ) : ℕ∞) := by
  classical
  have hs1 : (X 1 ^ 2 : MvPolynomial (Fin 4) ℚ).support = {Finsupp.single 1 2} := by
    rw [MvPolynomial.X_pow_eq_monomial]; exact support_monomial_one_rat _
  have hs2 : (X 0 ^ 3 : MvPolynomial (Fin 4) ℚ).support = {Finsupp.single 0 3} := by
    rw [MvPolynomial.X_pow_eq_monomial]; exact support_monomial_one_rat _
  have hs3 : (X 0 * X 2 ^ 11 : MvPolynomial (Fin 4) ℚ).support =
      {Finsupp.single 0 1 + Finsupp.single 2 11} := by
    rw [X_mul_X_pow_monomial]; exact support_monomial_one_rat _
  have hs4 : (X 3 ^ 9 : MvPolynomial (Fin 4) ℚ).support = {Finsupp.single 3 9} := by
    rw [MvPolynomial.X_pow_eq_monomial]; exact support_monomial_one_rat _
  have h13 : Finsupp.single (1 : Fin 4) 2 ≠
      Finsupp.single (0 : Fin 4) 1 + Finsupp.single (2 : Fin 4) 11 := by
    intro h
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h
    simp at this
  have h23 : Finsupp.single (0 : Fin 4) 3 ≠
      Finsupp.single (0 : Fin 4) 1 + Finsupp.single (2 : Fin 4) 11 := by
    intro h
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
    simp at this
  have h14 : Finsupp.single (1 : Fin 4) 2 ≠ Finsupp.single (3 : Fin 4) 9 := by
    intro h
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h
    simp at this
  have h24 : Finsupp.single (0 : Fin 4) 3 ≠ Finsupp.single (3 : Fin 4) 9 := by
    intro h
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
    simp at this
  have h34 : Finsupp.single (0 : Fin 4) 1 + Finsupp.single (2 : Fin 4) 11 ≠
      Finsupp.single (3 : Fin 4) 9 := by
    intro h
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 2) h
    simp at this
  have hd12 : Disjoint (X 1 ^ 2 : MvPolynomial (Fin 4) ℚ).support (-(X 0 ^ 3 : MvPolynomial (Fin 4) ℚ)).support := by
    rw [support_neg, hs1, hs2, Finset.disjoint_left]
    intro m h1 h2
    rw [Finset.mem_singleton] at h1 h2
    have hc := congrArg (fun f : Fin 4 →₀ ℕ => f 0) (h1.symm.trans h2)
    simp at hc
  have w1 : weightedOrd ![a, b, c, d] (X 1 ^ 2 : MvPolynomial (Fin 4) ℚ) = ((2 * b : ℕ) : ℕ∞) := by
    rw [MvPolynomial.X_pow_eq_monomial, weightedOrd_monomial_of_ne_zero _ _ one_ne_zero]
    simp [Finsupp.weight_apply, smul_eq_mul]
  have w2 : weightedOrd ![a, b, c, d] (X 0 ^ 3 : MvPolynomial (Fin 4) ℚ) = ((3 * a : ℕ) : ℕ∞) := by
    rw [MvPolynomial.X_pow_eq_monomial, weightedOrd_monomial_of_ne_zero _ _ one_ne_zero]
    simp [Finsupp.weight_apply, smul_eq_mul]
  have w3 : weightedOrd ![a, b, c, d] (X 0 * X 2 ^ 11 : MvPolynomial (Fin 4) ℚ) =
      ((a + 11 * c : ℕ) : ℕ∞) := by
    rw [weightedOrd_mul_eq, weightedOrd_X, weightedOrd_pow_eq, weightedOrd_X]
    simp only [nsmul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_cast
  have w4 : weightedOrd ![a, b, c, d] (X 3 ^ 9 : MvPolynomial (Fin 4) ℚ) = ((9 * d : ℕ) : ℕ∞) := by
    rw [MvPolynomial.X_pow_eq_monomial, weightedOrd_monomial_of_ne_zero _ _ one_ne_zero]
    simp [Finsupp.weight_apply, smul_eq_mul]
  have hA : weightedOrd ![a, b, c, d] (X 1 ^ 2 + (-(X 0 ^ 3)) : MvPolynomial (Fin 4) ℚ) =
      min ((2 * b : ℕ) : ℕ∞) ((3 * a : ℕ) : ℕ∞) := by
    rw [weightedOrd_add_of_disjoint_support _ hd12, weightedOrd_neg, w1, w2]
  have hdAB : Disjoint (X 1 ^ 2 + (-(X 0 ^ 3)) : MvPolynomial (Fin 4) ℚ).support
      (-(X 0 * X 2 ^ 11 : MvPolynomial (Fin 4) ℚ)).support := by
    rw [support_neg, hs3, Finset.disjoint_left]
    intro m h1 h2
    rw [Finset.mem_singleton] at h2
    have hmem := support_add (p := (X 1 ^ 2 : MvPolynomial (Fin 4) ℚ)) (q := -(X 0 ^ 3)) h1
    rw [support_neg, hs1, hs2] at hmem
    rcases Finset.mem_union.mp hmem with h | h
    · rw [Finset.mem_singleton] at h
      exact h13 (h.symm.trans h2)
    · rw [Finset.mem_singleton] at h
      exact h23 (h.symm.trans h2)
  have hAB : weightedOrd ![a, b, c, d]
      ((X 1 ^ 2 + (-(X 0 ^ 3))) + (-(X 0 * X 2 ^ 11)) : MvPolynomial (Fin 4) ℚ) =
      min (min ((2 * b : ℕ) : ℕ∞) ((3 * a : ℕ) : ℕ∞)) ((a + 11 * c : ℕ) : ℕ∞) := by
    rw [weightedOrd_add_of_disjoint_support _ hdAB, weightedOrd_neg, hA, w3]
  have hdABC : Disjoint ((X 1 ^ 2 + (-(X 0 ^ 3))) + (-(X 0 * X 2 ^ 11)) :
      MvPolynomial (Fin 4) ℚ).support (-(X 3 ^ 9 : MvPolynomial (Fin 4) ℚ)).support := by
    rw [support_neg, hs4, Finset.disjoint_left]
    intro m h1 h2
    rw [Finset.mem_singleton] at h2
    have hmem := support_add (p := ((X 1 ^ 2 + (-(X 0 ^ 3))) : MvPolynomial (Fin 4) ℚ))
      (q := -(X 0 * X 2 ^ 11)) h1
    rcases Finset.mem_union.mp hmem with h | h
    · have hmem2 := support_add (p := (X 1 ^ 2 : MvPolynomial (Fin 4) ℚ)) (q := -(X 0 ^ 3)) h
      rw [support_neg, hs1, hs2] at hmem2
      rcases Finset.mem_union.mp hmem2 with h' | h'
      · rw [Finset.mem_singleton] at h'
        exact h14 (h'.symm.trans h2)
      · rw [Finset.mem_singleton] at h'
        exact h24 (h'.symm.trans h2)
    · rw [support_neg, hs3, Finset.mem_singleton] at h
      exact h34 (h.symm.trans h2)
  have hP : PB119F = ((X 1 ^ 2 + (-(X 0 ^ 3))) + (-(X 0 * X 2 ^ 11))) + (-(X 3 ^ 9)) := by
    rw [PB119F]; ring
  rw [hP, weightedOrd_add_of_disjoint_support _ hdABC, weightedOrd_neg, hAB, w4, min_assoc,
      min_cast_nat, min_cast_nat, min_cast_nat, add_comm a (11 * c)]

/-- Exact weighted order of `ΔB119F = 4 s³³ + 27 t¹⁸`: `min (33c) (18d)`. -/
theorem weightedOrd_ΔB119F (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] ΔB119F = ((min (33 * c) (18 * d) : ℕ) : ℕ∞) := by
  classical
  have h4 : (4 : MvPolynomial (Fin 4) ℚ) = C 4 := (map_ofNat C 4).symm
  have h27 : (27 : MvPolynomial (Fin 4) ℚ) = C 27 := (map_ofNat C 27).symm
  have t1 : weightedOrd ![a, b, c, d] (4 * X 2 ^ 33 : MvPolynomial (Fin 4) ℚ) =
      ((33 * c : ℕ) : ℕ∞) := by
    rw [h4, weightedOrd_mul_eq, weightedOrd_C_of_ne_zero _ (by norm_num), zero_add,
        weightedOrd_pow_eq, weightedOrd_X]
    simp only [nsmul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_cast
  have t2 : weightedOrd ![a, b, c, d] (27 * X 3 ^ 18 : MvPolynomial (Fin 4) ℚ) =
      ((18 * d : ℕ) : ℕ∞) := by
    rw [h27, weightedOrd_mul_eq, weightedOrd_C_of_ne_zero _ (by norm_num), zero_add,
        weightedOrd_pow_eq, weightedOrd_X]
    simp only [nsmul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_cast
  have hs1 : (4 * X 2 ^ 33 : MvPolynomial (Fin 4) ℚ).support = {Finsupp.single 2 33} := by
    have hmono : (4 * X 2 ^ 33 : MvPolynomial (Fin 4) ℚ) = monomial (Finsupp.single 2 33) 4 := by
      rw [h4, MvPolynomial.X_pow_eq_monomial, C_mul_monomial, mul_one]
    rw [hmono, MvPolynomial.support_monomial]
    simp
  have hs2 : (27 * X 3 ^ 18 : MvPolynomial (Fin 4) ℚ).support = {Finsupp.single 3 18} := by
    have hmono : (27 * X 3 ^ 18 : MvPolynomial (Fin 4) ℚ) = monomial (Finsupp.single 3 18) 27 := by
      rw [h27, MvPolynomial.X_pow_eq_monomial, C_mul_monomial, mul_one]
    rw [hmono, MvPolynomial.support_monomial]
    simp
  have hdisj : Disjoint (4 * X 2 ^ 33 : MvPolynomial (Fin 4) ℚ).support
      (27 * X 3 ^ 18 : MvPolynomial (Fin 4) ℚ).support := by
    rw [hs1, hs2, Finset.disjoint_left]
    intro m h1 h2
    rw [Finset.mem_singleton] at h1 h2
    have hc := congrArg (fun f : Fin 4 →₀ ℕ => f 2) (h1.symm.trans h2)
    simp at hc
  rw [ΔB119F, weightedOrd_add_of_disjoint_support _ hdisj, t1, t2, min_cast_nat]

/-- **Family B `(p, q) = (11, 9)`: `1/396` lower bound** for every weighted blow-up with
canonical discrepancy. -/
theorem lct_fNeZero_B119_ratio_ge (a b c d : ℕ) (hpos : 0 < min (33 * c) (18 * d))
    (hcanon : 1 ≤ a + b + c + d - min (min (2 * b) (3 * a)) (min (11 * c + a) (9 * d))) :
    (1 / 396 : ℚ) ≤
      ((a + b + c + d - min (min (2 * b) (3 * a)) (min (11 * c + a) (9 * d)) : ℕ) : ℚ) /
        ((min (33 * c) (18 * d) : ℕ) : ℚ) := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ,
      E = a + b + c + d - min (min (2 * b) (3 * a)) (min (11 * c + a) (9 * d)) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = min (33 * c) (18 * d) := ⟨_, rfl⟩
  have h := monomial_weight_bound_11_9 a b c d hcanon
  rw [← hE, ← hn] at h
  have hnpos : 0 < n := by rw [hn]; exact hpos
  rw [← hE, ← hn]
  rw [le_div_iff₀ (by exact_mod_cast hnpos : (0 : ℚ) < (n : ℚ))]
  have hq : (n : ℚ) ≤ 396 * (E : ℚ) := by exact_mod_cast h
  linarith

/-- **Sharpness of family B `(11, 9)` at `w = ![66, 99, 12, 22]`**: discrepancy `1`,
discriminant order `396`, ratio `1/396`. -/
theorem lct_fNeZero_B119_sharp :
    let w : Fin 4 → ℕ := ![66, 99, 12, 22]
    weightedOrd w PB119F = (198 : ℕ) ∧
    weightedOrd w ΔB119F = (396 : ℕ) ∧
    (∑ i : Fin 4, w i) - (weightedOrd w PB119F).toNat = 1 ∧
    (((∑ i : Fin 4, w i) - (weightedOrd w PB119F).toNat : ℕ) : ℚ) /
      ((weightedOrd w ΔB119F).toNat : ℚ) = 1 / 396 := by
  intro w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [weightedOrd_PB119F]; norm_num [w]
  · rw [weightedOrd_ΔB119F]; norm_num [w]
  · rw [weightedOrd_PB119F]; norm_num [w, Fin.sum_univ_four]
  · rw [weightedOrd_PB119F, weightedOrd_ΔB119F, ENat.toNat_natCast, ENat.toNat_natCast]
    norm_num [w, Fin.sum_univ_four]

end FamilyB119

/-! ## 5. Family B, small instance `f = s⁴`, `g = t⁶` (`ord f = 4, ord g = 6, ord Δ = 12`) -/

section FamilyB46

/-- The `f ≠ 0` equation `y² - x³ - s⁴ x - t⁶` (order pattern `(4, 6, 12)`). -/
noncomputable def PB46F : MvPolynomial (Fin 4) ℚ :=
  X 1 ^ 2 - X 0 ^ 3 - X 0 * X 2 ^ 4 - X 3 ^ 6

/-- Its discriminant `4 s¹² + 27 t¹²`. -/
noncomputable def ΔB46F : MvPolynomial (Fin 4) ℚ := 4 * X 2 ^ 12 + 27 * X 3 ^ 12

/-- Exact weighted order of `PB46F`: `min (min (2b) (3a)) (min (4c + a) (6d))`. -/
theorem weightedOrd_PB46F (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] PB46F =
      ((min (min (2 * b) (3 * a)) (min (4 * c + a) (6 * d)) : ℕ) : ℕ∞) := by
  classical
  have hs1 : (X 1 ^ 2 : MvPolynomial (Fin 4) ℚ).support = {Finsupp.single 1 2} := by
    rw [MvPolynomial.X_pow_eq_monomial]; exact support_monomial_one_rat _
  have hs2 : (X 0 ^ 3 : MvPolynomial (Fin 4) ℚ).support = {Finsupp.single 0 3} := by
    rw [MvPolynomial.X_pow_eq_monomial]; exact support_monomial_one_rat _
  have hs3 : (X 0 * X 2 ^ 4 : MvPolynomial (Fin 4) ℚ).support =
      {Finsupp.single 0 1 + Finsupp.single 2 4} := by
    rw [X_mul_X_pow_monomial]; exact support_monomial_one_rat _
  have hs4 : (X 3 ^ 6 : MvPolynomial (Fin 4) ℚ).support = {Finsupp.single 3 6} := by
    rw [MvPolynomial.X_pow_eq_monomial]; exact support_monomial_one_rat _
  have h13 : Finsupp.single (1 : Fin 4) 2 ≠
      Finsupp.single (0 : Fin 4) 1 + Finsupp.single (2 : Fin 4) 4 := by
    intro h
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h
    simp at this
  have h23 : Finsupp.single (0 : Fin 4) 3 ≠
      Finsupp.single (0 : Fin 4) 1 + Finsupp.single (2 : Fin 4) 4 := by
    intro h
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
    simp at this
  have h14 : Finsupp.single (1 : Fin 4) 2 ≠ Finsupp.single (3 : Fin 4) 6 := by
    intro h
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h
    simp at this
  have h24 : Finsupp.single (0 : Fin 4) 3 ≠ Finsupp.single (3 : Fin 4) 6 := by
    intro h
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
    simp at this
  have h34 : Finsupp.single (0 : Fin 4) 1 + Finsupp.single (2 : Fin 4) 4 ≠
      Finsupp.single (3 : Fin 4) 6 := by
    intro h
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 2) h
    simp at this
  have hd12 : Disjoint (X 1 ^ 2 : MvPolynomial (Fin 4) ℚ).support (-(X 0 ^ 3 : MvPolynomial (Fin 4) ℚ)).support := by
    rw [support_neg, hs1, hs2, Finset.disjoint_left]
    intro m h1 h2
    rw [Finset.mem_singleton] at h1 h2
    have hc := congrArg (fun f : Fin 4 →₀ ℕ => f 0) (h1.symm.trans h2)
    simp at hc
  have w1 : weightedOrd ![a, b, c, d] (X 1 ^ 2 : MvPolynomial (Fin 4) ℚ) = ((2 * b : ℕ) : ℕ∞) := by
    rw [MvPolynomial.X_pow_eq_monomial, weightedOrd_monomial_of_ne_zero _ _ one_ne_zero]
    simp [Finsupp.weight_apply, smul_eq_mul]
  have w2 : weightedOrd ![a, b, c, d] (X 0 ^ 3 : MvPolynomial (Fin 4) ℚ) = ((3 * a : ℕ) : ℕ∞) := by
    rw [MvPolynomial.X_pow_eq_monomial, weightedOrd_monomial_of_ne_zero _ _ one_ne_zero]
    simp [Finsupp.weight_apply, smul_eq_mul]
  have w3 : weightedOrd ![a, b, c, d] (X 0 * X 2 ^ 4 : MvPolynomial (Fin 4) ℚ) =
      ((a + 4 * c : ℕ) : ℕ∞) := by
    rw [weightedOrd_mul_eq, weightedOrd_X, weightedOrd_pow_eq, weightedOrd_X]
    simp only [nsmul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_cast
  have w4 : weightedOrd ![a, b, c, d] (X 3 ^ 6 : MvPolynomial (Fin 4) ℚ) = ((6 * d : ℕ) : ℕ∞) := by
    rw [MvPolynomial.X_pow_eq_monomial, weightedOrd_monomial_of_ne_zero _ _ one_ne_zero]
    simp [Finsupp.weight_apply, smul_eq_mul]
  have hA : weightedOrd ![a, b, c, d] (X 1 ^ 2 + (-(X 0 ^ 3)) : MvPolynomial (Fin 4) ℚ) =
      min ((2 * b : ℕ) : ℕ∞) ((3 * a : ℕ) : ℕ∞) := by
    rw [weightedOrd_add_of_disjoint_support _ hd12, weightedOrd_neg, w1, w2]
  have hdAB : Disjoint (X 1 ^ 2 + (-(X 0 ^ 3)) : MvPolynomial (Fin 4) ℚ).support
      (-(X 0 * X 2 ^ 4 : MvPolynomial (Fin 4) ℚ)).support := by
    rw [support_neg, hs3, Finset.disjoint_left]
    intro m h1 h2
    rw [Finset.mem_singleton] at h2
    have hmem := support_add (p := (X 1 ^ 2 : MvPolynomial (Fin 4) ℚ)) (q := -(X 0 ^ 3)) h1
    rw [support_neg, hs1, hs2] at hmem
    rcases Finset.mem_union.mp hmem with h | h
    · rw [Finset.mem_singleton] at h
      exact h13 (h.symm.trans h2)
    · rw [Finset.mem_singleton] at h
      exact h23 (h.symm.trans h2)
  have hAB : weightedOrd ![a, b, c, d]
      ((X 1 ^ 2 + (-(X 0 ^ 3))) + (-(X 0 * X 2 ^ 4)) : MvPolynomial (Fin 4) ℚ) =
      min (min ((2 * b : ℕ) : ℕ∞) ((3 * a : ℕ) : ℕ∞)) ((a + 4 * c : ℕ) : ℕ∞) := by
    rw [weightedOrd_add_of_disjoint_support _ hdAB, weightedOrd_neg, hA, w3]
  have hdABC : Disjoint ((X 1 ^ 2 + (-(X 0 ^ 3))) + (-(X 0 * X 2 ^ 4)) :
      MvPolynomial (Fin 4) ℚ).support (-(X 3 ^ 6 : MvPolynomial (Fin 4) ℚ)).support := by
    rw [support_neg, hs4, Finset.disjoint_left]
    intro m h1 h2
    rw [Finset.mem_singleton] at h2
    have hmem := support_add (p := ((X 1 ^ 2 + (-(X 0 ^ 3))) : MvPolynomial (Fin 4) ℚ))
      (q := -(X 0 * X 2 ^ 4)) h1
    rcases Finset.mem_union.mp hmem with h | h
    · have hmem2 := support_add (p := (X 1 ^ 2 : MvPolynomial (Fin 4) ℚ)) (q := -(X 0 ^ 3)) h
      rw [support_neg, hs1, hs2] at hmem2
      rcases Finset.mem_union.mp hmem2 with h' | h'
      · rw [Finset.mem_singleton] at h'
        exact h14 (h'.symm.trans h2)
      · rw [Finset.mem_singleton] at h'
        exact h24 (h'.symm.trans h2)
    · rw [support_neg, hs3, Finset.mem_singleton] at h
      exact h34 (h.symm.trans h2)
  have hP : PB46F = ((X 1 ^ 2 + (-(X 0 ^ 3))) + (-(X 0 * X 2 ^ 4))) + (-(X 3 ^ 6)) := by
    rw [PB46F]; ring
  rw [hP, weightedOrd_add_of_disjoint_support _ hdABC, weightedOrd_neg, hAB, w4, min_assoc,
      min_cast_nat, min_cast_nat, min_cast_nat, add_comm a (4 * c)]

/-- Exact weighted order of `ΔB46F = 4 s¹² + 27 t¹²`: `12 min c d`. -/
theorem weightedOrd_ΔB46F (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] ΔB46F = ((12 * min c d : ℕ) : ℕ∞) := by
  classical
  have h4 : (4 : MvPolynomial (Fin 4) ℚ) = C 4 := (map_ofNat C 4).symm
  have h27 : (27 : MvPolynomial (Fin 4) ℚ) = C 27 := (map_ofNat C 27).symm
  have t1 : weightedOrd ![a, b, c, d] (4 * X 2 ^ 12 : MvPolynomial (Fin 4) ℚ) =
      ((12 * c : ℕ) : ℕ∞) := by
    rw [h4, weightedOrd_mul_eq, weightedOrd_C_of_ne_zero _ (by norm_num), zero_add,
        weightedOrd_pow_eq, weightedOrd_X]
    simp only [nsmul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_cast
  have t2 : weightedOrd ![a, b, c, d] (27 * X 3 ^ 12 : MvPolynomial (Fin 4) ℚ) =
      ((12 * d : ℕ) : ℕ∞) := by
    rw [h27, weightedOrd_mul_eq, weightedOrd_C_of_ne_zero _ (by norm_num), zero_add,
        weightedOrd_pow_eq, weightedOrd_X]
    simp only [nsmul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_cast
  have hs1 : (4 * X 2 ^ 12 : MvPolynomial (Fin 4) ℚ).support = {Finsupp.single 2 12} := by
    have hmono : (4 * X 2 ^ 12 : MvPolynomial (Fin 4) ℚ) = monomial (Finsupp.single 2 12) 4 := by
      rw [h4, MvPolynomial.X_pow_eq_monomial, C_mul_monomial, mul_one]
    rw [hmono, MvPolynomial.support_monomial]
    simp
  have hs2 : (27 * X 3 ^ 12 : MvPolynomial (Fin 4) ℚ).support = {Finsupp.single 3 12} := by
    have hmono : (27 * X 3 ^ 12 : MvPolynomial (Fin 4) ℚ) = monomial (Finsupp.single 3 12) 27 := by
      rw [h27, MvPolynomial.X_pow_eq_monomial, C_mul_monomial, mul_one]
    rw [hmono, MvPolynomial.support_monomial]
    simp
  have hdisj : Disjoint (4 * X 2 ^ 12 : MvPolynomial (Fin 4) ℚ).support
      (27 * X 3 ^ 12 : MvPolynomial (Fin 4) ℚ).support := by
    rw [hs1, hs2, Finset.disjoint_left]
    intro m h1 h2
    rw [Finset.mem_singleton] at h1 h2
    have hc := congrArg (fun f : Fin 4 →₀ ℕ => f 2) (h1.symm.trans h2)
    simp at hc
  have hmin12 : min (12 * c) (12 * d) = 12 * min c d := by
    rcases le_total c d with hcd | hcd
    · rw [min_eq_left hcd, min_eq_left (by omega : 12 * c ≤ 12 * d)]
    · rw [min_eq_right hcd, min_eq_right (by omega : 12 * d ≤ 12 * c)]
  rw [ΔB46F, weightedOrd_add_of_disjoint_support _ hdisj, t1, t2, min_cast_nat, hmin12]

/-- **Family B `(p, q) = (4, 6)`: `1/12` lower bound** for every weighted blow-up with
canonical discrepancy (equivalently `min c d ≤ E`). -/
theorem lct_fNeZero_B46_ratio_ge (a b c d : ℕ) (hpos : 0 < min c d)
    (hcanon : 1 ≤ a + b + c + d - min (min (2 * b) (3 * a)) (min (4 * c + a) (6 * d))) :
    (1 / 12 : ℚ) ≤
      ((a + b + c + d - min (min (2 * b) (3 * a)) (min (4 * c + a) (6 * d)) : ℕ) : ℚ) /
        ((12 * min c d : ℕ) : ℚ) := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ,
      E = a + b + c + d - min (min (2 * b) (3 * a)) (min (4 * c + a) (6 * d)) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 12 * min c d := ⟨_, rfl⟩
  have h := monomial_weight_bound_4_6 a b c d hcanon
  rw [← hE] at h
  have hnpos : 0 < n := by
    rw [hn]; exact Nat.mul_pos (by norm_num) hpos
  have hm : ((n : ℚ)) = 12 * ((min c d : ℕ) : ℚ) := by rw [hn]; push_cast; ring
  have hcast : ((min c d : ℕ) : ℚ) ≤ (E : ℚ) := by exact_mod_cast h
  rw [← hE, ← hn]
  rw [le_div_iff₀ (by exact_mod_cast hnpos : (0 : ℚ) < (n : ℚ))]
  rw [hm]
  linarith

/-- **Sharpness of family B `(4, 6)` at `w = ![2, 3, 1, 1]`**: discrepancy `1`, discriminant
order `12`, ratio `1/12`. -/
theorem lct_fNeZero_B46_sharp :
    let w : Fin 4 → ℕ := ![2, 3, 1, 1]
    weightedOrd w PB46F = (6 : ℕ) ∧
    weightedOrd w ΔB46F = (12 : ℕ) ∧
    (∑ i : Fin 4, w i) - (weightedOrd w PB46F).toNat = 1 ∧
    (((∑ i : Fin 4, w i) - (weightedOrd w PB46F).toNat : ℕ) : ℚ) /
      ((weightedOrd w ΔB46F).toNat : ℚ) = 1 / 12 := by
  intro w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [weightedOrd_PB46F]; norm_num [w]
  · rw [weightedOrd_ΔB46F]; norm_num [w]
  · rw [weightedOrd_PB46F]; norm_num [w, Fin.sum_univ_four]
  · rw [weightedOrd_PB46F, weightedOrd_ΔB46F, ENat.toNat_natCast, ENat.toNat_natCast]
    norm_num [w, Fin.sum_univ_four]

end FamilyB46

/-! ## 6. Family C: `f = 1` (a unit at the origin) — the discriminant order collapses to `0` -/

section FamilyC

/-- The discriminant `Δ = 4 + 27 (s⁷ + t⁹)²` of the model with `f = 1` and `g = s⁷ + t⁹`. -/
noncomputable def ΔUnitC : MvPolynomial (Fin 4) ℚ := 4 + 27 * (X 2 ^ 7 + X 3 ^ 9) ^ 2

theorem ΔUnitC_eq_weierstrassDiscriminant :
    ΔUnitC = baseLift (weierstrassDiscriminant (1 : MvPolynomial (Fin 2) ℚ) fA79Base) := by
  have hd : weierstrassDiscriminant (1 : MvPolynomial (Fin 2) ℚ) fA79Base =
      4 + 27 * fA79Base ^ 2 := by
    rw [weierstrassDiscriminant]; ring
  have hlift : baseLift (4 + 27 * fA79Base ^ 2) = 4 + 27 * (X 2 ^ 7 + X 3 ^ 9) ^ 2 := by
    rw [map_add, map_mul, map_pow, baseLift_fA79Base, fA79, map_ofNat baseLift 4,
      map_ofNat baseLift 27]
  rw [ΔUnitC, hd, hlift]

/-- **Family C: the `f ≠ 0` discriminant has weighted order `0` for every weight.**  With
`f(0) = 1 ≠ 0` the origin is not a singular point of the model at all, so there is no
`δ`-lct constraint there; contrast `weightedOrd_ΔA79Zero`, where `f = 0` and the same `g`
gives order `2 min (7c) (9d)`. -/
theorem weightedOrd_disc_fUnit (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] ΔUnitC = 0 := by
  have hcoeff : ΔUnitC.coeff 0 = 4 := by
    have h1 : constantCoeff ΔUnitC = 4 := by
      rw [ΔUnitC]
      simp [map_add, map_mul, map_pow, map_ofNat, constantCoeff_X]
    rw [← MvPolynomial.constantCoeff_eq, h1]
  have hle : weightedOrd ![a, b, c, d] ΔUnitC ≤ ((0 : ℕ) : ℕ∞) := by
    have h := weightedOrd_le_of_coeff_ne_zero (![a, b, c, d] : Fin 4 → ℕ)
      (p := ΔUnitC) (m := (0 : Fin 4 →₀ ℕ)) (by rw [hcoeff]; norm_num)
    have h0 : Finsupp.weight (![a, b, c, d] : Fin 4 → ℕ) (0 : Fin 4 →₀ ℕ) = 0 := by
      rw [Finsupp.weight_apply]; simp
    rw [h0] at h
    simpa using h
  exact le_antisymm hle (by simp)

end FamilyC

/-! ## 7. Matching analytic upper bound and summary -/

section AnalyticBridge

open MeasureTheory Filter Topology

/-- **Analytic `1/756` upper bound for the family A pair `(𝔸⁴, PA79F + t · ΔA79F)` at
`0 ∈ ℂ⁴`**, linking `weightedOrd` directly to `Vendor.AffineLogThresholds`: if the meromorphic
density `‖PA79F‖^{-2} ‖ΔA79F‖^{-2t}` is integrable near the origin then `t < 1/756`.  Together
with `lct_fNeZero_A79_ratio_ge` this pins the weighted-blow-up value at the origin to exactly
`1/756`. -/
theorem lct_fNeZero_A79_analytic_pair_bound (t : ℝ) (ht : 0 ≤ t)
    (hint : ∃ U : Set (Fin 4 → ℂ), U ∈ 𝓝 (0 : Fin 4 → ℂ) ∧
      IntegrableOn (fun z =>
        ‖eval z (MvPolynomial.map (algebraMap ℚ ℂ) PA79F)‖ ^ (-2 : ℝ) *
        ‖eval z (MvPolynomial.map (algebraMap ℚ ℂ) ΔA79F)‖ ^ (-2 * t)) U volume) :
    t < 1 / 756 := by
  let w : Fin 4 → ℕ := ![126, 189, 36, 28]
  have hPne : MvPolynomial.map (algebraMap ℚ ℂ) PA79F ≠ 0 := fun hz => by
    have := congrArg (weightedOrd w) hz
    rw [weightedOrd_map_rat_complex, weightedOrd_PA79F, weightedOrd_zero] at this
    exact ENat.natCast_ne_top _ this
  have hΔne : MvPolynomial.map (algebraMap ℚ ℂ) ΔA79F ≠ 0 := fun hz => by
    have := congrArg (weightedOrd w) hz
    rw [weightedOrd_map_rat_complex, weightedOrd_ΔA79F, weightedOrd_zero] at this
    exact ENat.natCast_ne_top _ this
  have h := weighted_pair_integrableNear_bound (by decide : 0 < 4) w
    (by intro i; fin_cases i <;> norm_num [w]) hPne hΔne ht hint
  rw [weightedOrd_map_rat_complex, weightedOrd_map_rat_complex, weightedOrd_PA79F,
      weightedOrd_ΔA79F, ENat.toNat_natCast, ENat.toNat_natCast] at h
  norm_num [w, Fin.sum_univ_four] at h
  linarith

end AnalyticBridge

end BirkarProblem6.StringTheory

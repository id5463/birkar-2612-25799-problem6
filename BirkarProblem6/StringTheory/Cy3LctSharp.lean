import Mathlib

/-!
# Sharpness of `lct ≤ 1/132` for the `II* II* I_2` Weierstrass CY3 model

`cy3_IIstar_IIstar_I2_beats_K3_bound` (in `WeierstrassHigherDim.lean`) exhibits the
weighted blow-up with weights `(a,b,c,d) = (22, 33, 6, 6)` of the model
`X : y² - x³ - s⁵ t⁵ (s + t) = 0` (so `f = 0`, `g = s⁵t⁵(s+t)`) and shows

    a(E_w, X) = 1,      ord_w(Δ) = 132,     hence   lct(X, π^*Δ) ≤ 1/132.

This file proves the **converse inequality for the same model**: for EVERY
weighted blow-up `(a,b,c,d)` for which the model is canonical (`a(E) ≥ 1`), the
ratio `a(E)/ord_E(Δ)` is at least `1/132`.

Setup (see `weierstrassTotalEq`, `weierstrassDiscriminant`):

* `f = 0`,  `g = s⁵ t⁵ (s + t)` in coordinates `s = X 0`, `t = X 1`;
* under the weight `(c, d)` on `(s, t)`, `ord_w(g) = min (6c + 5d) (5c + 6d) =: n`,
  and `ord_w(Δ) = ord_w(27 g²) = 2n`;
* with the weight `(a, b)` on `(x, y)` (model `y² - x³ - g` near the origin),
  the weighted order of the equation is `L = min (2b) (3a) (n)` and the log
  discrepancy of the exceptional divisor is `aE = a + b + c + d - L`.

Main result: `n ≤ 66 * aE` whenever `1 ≤ aE`, equivalently
`2n ≤ 132 * aE`, i.e. `aE / ord_E(Δ) ≥ 1/132`.
(The extremal case is `(a,b,c,d) = (22,33,6,6)`: `n = 66`, `aE = 1`, ratio `1/132`.)
-/

namespace BirkarProblem6.StringTheory

/-- **Sharp lower bound for the `II* II* I_2` model.**  For any positive integer
weights `(a,b,c,d)` (on `x, y, s, t`) with `1 ≤ aE`, the weight-`(c,d)` order
`n = min (6c+5d) (5c+6d)` of `g = s⁵t⁵(s+t)` is at most `66·aE`. -/
theorem cy3_IIstar_IIstar_I2_weight_bound (a b c d : ℕ)
    (hcanon : 1 ≤ a + b + c + d - min (min (2 * b) (3 * a)) (min (6 * c + 5 * d) (5 * c + 6 * d))) :
    min (6 * c + 5 * d) (5 * c + 6 * d) ≤
      66 * (a + b + c + d - min (min (2 * b) (3 * a)) (min (6 * c + 5 * d) (5 * c + 6 * d))) := by
  set n : ℕ := min (6 * c + 5 * d) (5 * c + 6 * d) with hn
  set m : ℕ := min (2 * b) (3 * a) with hm
  set L : ℕ := min m n with hL
  have hn1 : n ≤ 6 * c + 5 * d := by rw [hn]; exact min_le_left _ _
  have hn2 : n ≤ 5 * c + 6 * d := by rw [hn]; exact min_le_right _ _
  have h11 : 2 * n ≤ 11 * (c + d) := by omega
  have h2b : m ≤ 2 * b := by rw [hm]; exact min_le_left _ _
  have h3a : m ≤ 3 * a := by rw [hm]; exact min_le_right _ _
  have key : 66 * L + n ≤ 66 * (a + b + c + d) := by
    rcases le_total n m with hnm | hmn
    · have hLn : L = n := by rw [hL]; exact min_eq_right hnm
      have h2 : n ≤ 2 * b := le_trans hnm h2b
      have h3 : n ≤ 3 * a := le_trans hnm h3a
      omega
    · have hLm : L = m := by rw [hL]; exact min_eq_left hmn
      by_cases h23 : 2 * b ≤ 3 * a
      · have hm2 : m = 2 * b := by rw [hm]; exact min_eq_left h23
        omega
      · have hm3 : m = 3 * a := by
          rw [hm]; exact min_eq_right (le_of_not_ge h23)
        omega
  omega

/-- In rational terms: for every canonical weight `(a,b,c,d)` the ratio
`a(E)/ord_E(Δ) = aE / (2n)` is at least `1/132`. -/
theorem cy3_IIstar_IIstar_I2_ratio_ge (a b c d : ℕ)
    (hpos : 0 < min (6 * c + 5 * d) (5 * c + 6 * d))
    (hcanon : 1 ≤ a + b + c + d - min (min (2 * b) (3 * a)) (min (6 * c + 5 * d) (5 * c + 6 * d))) :
    (1 / 132 : ℚ) ≤
      ((a + b + c + d - min (min (2 * b) (3 * a)) (min (6 * c + 5 * d) (5 * c + 6 * d))) : ℚ) /
        (2 * (min (6 * c + 5 * d) (5 * c + 6 * d) : ℚ)) := by
  have h := cy3_IIstar_IIstar_I2_weight_bound a b c d hcanon
  have h2 : (2 * (min (6 * c + 5 * d) (5 * c + 6 * d)) : ℕ) ≤
      132 * (a + b + c + d - min (min (2 * b) (3 * a)) (min (6 * c + 5 * d) (5 * c + 6 * d))) := by
    omega
  have hq : ((2 * (min (6 * c + 5 * d) (5 * c + 6 * d)) : ℕ) : ℚ) ≤
      132 * ((a + b + c + d - min (min (2 * b) (3 * a)) (min (6 * c + 5 * d) (5 * c + 6 * d))) : ℚ) := by
    exact_mod_cast h2
  have hd : (0 : ℚ) < 2 * (min (6 * c + 5 * d) (5 * c + 6 * d) : ℚ) := by
    have : (0 : ℕ) < min (6 * c + 5 * d) (5 * c + 6 * d) := hpos
    have hcast : (0 : ℚ) < (min (6 * c + 5 * d) (5 * c + 6 * d) : ℚ) := by exact_mod_cast this
    linarith
  rw [div_le_iff₀ hd]
  have : (1 / 132 : ℚ) * (2 * (min (6 * c + 5 * d) (5 * c + 6 * d) : ℚ)) =
      ((2 * (min (6 * c + 5 * d) (5 * c + 6 * d) : ℕ)) : ℚ) / 132 := by
    push_cast
    ring
  rw [this]
  linarith

end BirkarProblem6.StringTheory

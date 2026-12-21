import Mathlib
import BirkarProblem6.StringTheory.WeierstrassHigherDim

/-!
# Sharpness of `lct ≤ 1/132` for the `II* II* I_2` Weierstrass CY3 model

`cy3_IIstar_IIstar_I2_beats_K3_bound` (in `WeierstrassHigherDim.lean`) exhibits the
weighted blow-up with weights `(a,b,c,d) = (22, 33, 6, 6)` of the model
`X : y² - x³ - s⁵ t⁵ (s + t) = 0` (so `f = 0`, `g = s⁵t⁵(s+t)`) and shows

    a(E_w, X) = 1,      ord_w(Δ) = 132,     hence   lct(X, π^*Δ) ≤ 1/132.

This file proves the **converse inequality for the same model**: for EVERY
weighted blow-up `(a,b,c,d)` for which the model is canonical (`a(E) ≥ 1`), the
ratio `a(E)/ord_E(Δ)` is at least `1/132`.

Setup.  Under the weight `(c, d)` on `(s, t)`:

* `ord_w(g) = min (6c + 5d) (5c + 6d) =: wOrder c d`,
* `ord_w(Δ) = ord_w(27 g²) = 2 · wOrder c d`,

and with the weight `(a, b)` on `(x, y)` the weighted order of the equation
`y² - x³ - g` is `min (2b) (3a) (wOrder c d)`, so the log discrepancy of the
exceptional divisor is

    wDisc a b c d = a + b + c + d - min (min (2b) (3a)) (wOrder c d).

Main result: `wOrder c d ≤ 66 * wDisc a b c d` whenever `1 ≤ wDisc` (canonical),
equivalently `wDisc / (2 · wOrder) ≥ 1/132`.
(The extremal case is `(a,b,c,d) = (22,33,6,6)`: `wOrder = 66`, `wDisc = 1`, ratio `1/132`.)
-/

namespace BirkarProblem6.StringTheory

/-- Weight-`(c,d)` order of `g = s⁵t⁵(s+t)` at the origin. -/
def wOrder (c d : ℕ) : ℕ := min (6 * c + 5 * d) (5 * c + 6 * d)

/-- Log discrepancy of the weighted blow-up with weights `(a,b,c,d)` of the
model `y² - x³ - g`, `g = s⁵t⁵(s+t)` at the origin:
`a + b + c + d - min (2b) (3a) (wOrder c d)`. -/
def wDisc (a b c d : ℕ) : ℕ :=
  a + b + c + d - min (min (2 * b) (3 * a)) (wOrder c d)

/-- **Generalized weight bound.**  If an integer `n` is bounded by both
`6c+5d` and `5c+6d` (i.e. by the `g`-orders of the two branches of
`s⁵t⁵(s+t)`), then it satisfies `n ≤ 66·aE` whenever `1 ≤ aE`,
where `aE = a+b+c+d − min(2b,3a,n)`. -/
theorem weight_bound_of_le (a b c d n : ℕ) (hn1 : n ≤ 6 * c + 5 * d)
    (hn2 : n ≤ 5 * c + 6 * d) (hcanon : 1 ≤ a + b + c + d - min (min (2 * b) (3 * a)) n) :
    n ≤ 66 * (a + b + c + d - min (min (2 * b) (3 * a)) n) := by
  set m : ℕ := min (2 * b) (3 * a) with hm
  set L : ℕ := min m n with hL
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
      · have hm3 : m = 3 * a := by rw [hm]; exact min_eq_right (le_of_not_ge h23)
        omega
  have hLX : L ≤ a + b + c + d := by omega
  have h66 : 66 * L ≤ 66 * (a + b + c + d) := by omega
  rw [Nat.mul_sub_left_distrib]
  omega

/-- **Three-line family** `g = s^{e1} t^{e2} (s+t)^{e3}` with `e1,e2,e3 ≤ 5` and
`e1+e2+e3 ≤ 11`: the two elementary bounds on the `(c,d)`-weight order
`n = e1·c + e2·d + e3·min(c,d)`. -/
theorem three_line_family_le (c d e1 e2 e3 : ℕ) (he1 : e1 ≤ 5) (he2 : e2 ≤ 5)
    (hsum : e1 + e2 + e3 ≤ 11) :
    e1 * c + e2 * d + e3 * min c d ≤ 6 * c + 5 * d ∧
      e1 * c + e2 * d + e3 * min c d ≤ 5 * c + 6 * d := by
  rcases le_total c d with hcd | hdc
  · -- c ≤ d : write d = c + k
    have hmin : min c d = c := min_eq_left hcd
    set k : ℕ := d - c with hk
    have hd : d = c + k := by omega
    have h1 : (e1 + e2 + e3) * c ≤ 11 * c := Nat.mul_le_mul_right c hsum
    have h2 : e2 * k ≤ 5 * k := Nat.mul_le_mul_right k he2
    have hrew : e1 * c + e2 * (c + k) + e3 * c = (e1 + e2 + e3) * c + e2 * k := by ring
    have hstep : e1 * c + e2 * d + e3 * min c d = (e1 + e2 + e3) * c + e2 * k := by
      rw [hmin, hd, hrew]
    have hup : e1 * c + e2 * d + e3 * min c d ≤ 11 * c + 5 * k := by
      rw [hstep]; exact add_le_add h1 h2
    constructor
    · rw [hd] at hup ⊢; omega
    · rw [hd] at hup ⊢; omega
  · -- d ≤ c : write c = d + k
    have hmin : min c d = d := min_eq_right hdc
    set k : ℕ := c - d with hk
    have hc : c = d + k := by omega
    have h1 : (e1 + e2 + e3) * d ≤ 11 * d := Nat.mul_le_mul_right d hsum
    have h2 : e1 * k ≤ 5 * k := Nat.mul_le_mul_right k he1
    have hrew : e1 * (d + k) + e2 * d + e3 * d = (e1 + e2 + e3) * d + e1 * k := by ring
    have hstep : e1 * c + e2 * d + e3 * min c d = (e1 + e2 + e3) * d + e1 * k := by
      rw [hmin, hc, hrew]
    have hup : e1 * c + e2 * d + e3 * min c d ≤ 11 * d + 5 * k := by
      rw [hstep]; exact add_le_add h1 h2
    constructor
    · rw [hc] at hup ⊢; omega
    · rw [hc] at hup ⊢; omega

/-- **Three-line family — the `1/132` lower bound.**  For `e1,e2,e3 ≤ 5` with
`e1+e2+e3 ≤ 11`, the `(c,d)`-weight order of `g = s^e1 t^e2 (s+t)^e3` is bounded
by `66·aE` for every canonical weight. -/
theorem three_line_family_weight_bound (a b c d e1 e2 e3 : ℕ) (he1 : e1 ≤ 5)
    (he2 : e2 ≤ 5) (hsum : e1 + e2 + e3 ≤ 11)
    (hcanon : 1 ≤ a + b + c + d -
      min (min (2 * b) (3 * a)) (e1 * c + e2 * d + e3 * min c d)) :
    e1 * c + e2 * d + e3 * min c d ≤
      66 * (a + b + c + d - min (min (2 * b) (3 * a)) (e1 * c + e2 * d + e3 * min c d)) := by
  have h := three_line_family_le c d e1 e2 e3 he1 he2 hsum
  exact weight_bound_of_le a b c d _ h.1 h.2 hcanon

/-- The `II* II* I_2` model `g = s⁵t⁵(s+t)` is the case `(e1,e2,e3) = (5,5,1)`. -/
theorem cy3_IIstar_IIstar_I2_eq_three_line (c d : ℕ) :
    wOrder c d = 5 * c + 5 * d + 1 * min c d := by
  unfold wOrder
  by_cases hcd : c ≤ d
  · have hmin : min c d = c := min_eq_left hcd
    rw [hmin]; omega
  · have hcd' : d ≤ c := le_of_not_ge hcd
    have hmin : min c d = d := min_eq_right hcd'
    rw [hmin]; omega

/-- **Sharp lower bound for the `II* II* I_2` model.**  For any positive integer
weights `(a,b,c,d)` (on `x, y, s, t`) with `1 ≤ wDisc`, the weight-`(c,d)` order
of `g = s⁵t⁵(s+t)` is at most `66 · wDisc`. -/
theorem cy3_IIstar_IIstar_I2_weight_bound (a b c d : ℕ)
    (hcanon : 1 ≤ wDisc a b c d) : wOrder c d ≤ 66 * wDisc a b c d := by
  unfold wOrder wDisc at *
  set n : ℕ := min (6 * c + 5 * d) (5 * c + 6 * d) with hn
  set m : ℕ := min (2 * b) (3 * a) with hm
  set L : ℕ := min m n with hL
  change n ≤ 66 * (a + b + c + d - L)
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
      · have hm3 : m = 3 * a := by rw [hm]; exact min_eq_right (le_of_not_ge h23)
        omega
  -- from 1 ≤ X - L we get L ≤ X: then 66 * (X - L) = 66*X - 66*L and we are done
  have hLX : L ≤ a + b + c + d := by omega
  have h66 : 66 * L ≤ 66 * (a + b + c + d) := by omega
  rw [Nat.mul_sub_left_distrib]
  omega

/-- In rational terms: for every canonical weight `(a,b,c,d)` the ratio
`wDisc / (2 · wOrder) = a(E)/ord_E(Δ)` is at least `1/132`. -/
theorem cy3_IIstar_IIstar_I2_ratio_ge (a b c d : ℕ) (hpos : 0 < wOrder c d)
    (hcanon : 1 ≤ wDisc a b c d) :
    (1 / 132 : ℚ) ≤ (wDisc a b c d : ℚ) / (2 * (wOrder c d : ℚ)) := by
  have hbound : wOrder c d ≤ 66 * wDisc a b c d :=
    cy3_IIstar_IIstar_I2_weight_bound a b c d hcanon
  have hnq : (wOrder c d : ℚ) ≤ 66 * (wDisc a b c d : ℚ) := by exact_mod_cast hbound
  have hposq : (0 : ℚ) < (wOrder c d : ℚ) := by exact_mod_cast hpos
  rw [le_div_iff₀ (by positivity)]
  linarith


/-! ## 5. Beyond the three-line family: a general `(α, β)` degree bound

The three-line family of the preceding sections satisfies the two elementary bounds
`n ≤ 6c + 5d` and `n ≤ 5c + 6d` (`three_line_family_le`), and `weight_bound_of_le`
turns them into `n ≤ 66 · aE`.

The theorems below add a second, independent family of bounds.  Suppose

    n ≤ α · c      and      n ≤ β · d

for two exponents `α, β` with `C := 6(α+β) − αβ > 0`.  Then

    n · C  ≤  6 α β · aE

whenever `1 ≤ aE = a+b+c+d − min(min (2b) (3a)) n`.  The engine is the elementary
inequality `6 · min(min (2b) (3a)) n ≤ n + 6a + 6b` (`min_weight_excess_le`).

The case `(α, β) = (13, 11)` has `C = 1` and gives `n ≤ 858 · aE`, i.e. the ratio
bound `aE / (2n) ≥ 1/1716`, much sharper than the `1/132` of the three-line family.
It is attained by the two-monomial model `g = s¹³ + t¹¹` at the weight
`(a,b,c,d) = (286, 429, 66, 78)`: there `aE = 1` and `ord_E(Δ) = 1716`.
-/

open MvPolynomial

/-- **Engine of the weight bound.**  For `L := min (min (2b) (3a)) n`,
`6·L ≤ n + 6a + 6b` (equivalently `6·(L − a − b) ≤ n`). -/
theorem min_weight_excess_le (a b n : ℕ) :
    6 * min (min (2 * b) (3 * a)) n ≤ n + 6 * a + 6 * b := by
  have h1 : min (min (2 * b) (3 * a)) n ≤ 2 * b :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have h2 : min (min (2 * b) (3 * a)) n ≤ 3 * a :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have h3 : min (min (2 * b) (3 * a)) n ≤ n := min_le_right _ _
  omega

/-- **`(13, 11)` weight bound.**  `n ≤ 13c` and `n ≤ 11d` together with canonicality
`1 ≤ aE` give `n ≤ 858 · aE`. -/
theorem weight_bound_13_11 (a b c d n : ℕ)
    (hn1 : n ≤ 13 * c) (hn2 : n ≤ 11 * d)
    (hcanon : 1 ≤ a + b + c + d - min (min (2 * b) (3 * a)) n) :
    n ≤ 858 * (a + b + c + d - min (min (2 * b) (3 * a)) n) := by
  set L : ℕ := min (min (2 * b) (3 * a)) n with hL
  have h1 : 6 * L ≤ n + 6 * a + 6 * b := by
    rw [hL]; exact min_weight_excess_le a b n
  have h2 : 24 * n ≤ 143 * (c + d) := by omega
  have h3 : 144 * n ≤ 858 * (c + d) := by omega
  have h4 : L ≤ a + b + c + d := by omega
  have h5 : 858 * L ≤ 858 * (a + b + c + d) := by omega
  rw [Nat.mul_sub_left_distrib]
  omega

/-- In rational terms: `aE / (2n) ≥ 1/1716` under the `(13, 11)` bounds. -/
theorem weight_ratio_13_11 (a b c d n : ℕ) (hpos : 0 < n)
    (hn1 : n ≤ 13 * c) (hn2 : n ≤ 11 * d)
    (hcanon : 1 ≤ a + b + c + d - min (min (2 * b) (3 * a)) n) :
    (1 / 1716 : ℚ) ≤ ((a + b + c + d - min (min (2 * b) (3 * a)) n : ℕ) : ℚ) / (2 * (n : ℚ)) := by
  have hbound := weight_bound_13_11 a b c d n hn1 hn2 hcanon
  have hnq : (n : ℚ) ≤ 858 * ((a + b + c + d - min (min (2 * b) (3 * a)) n : ℕ) : ℚ) := by
    exact_mod_cast hbound
  have hposq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hpos
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **A two-monomial model beating `1/132`.**  For the Weierstrass equation
`y² − x³ − (s¹³ + t¹¹)` (`f = 0`, `g = s¹³ + t¹¹`) and the weight
`w = (286, 429, 66, 78)`:
`P = y² − x³ − g` is weighted-homogeneous of degree `858`, `Δ = 27 g²` of degree `1716`,
`a(E_w, X) = (∑ w) − 858 = 1`, hence `lct(X, π^* Δ) ≤ 1/1716 < 1/132`. -/
theorem cy3_s13_t11_beats_132 :
    let w : Fin 4 → ℕ := ![286, 429, 66, 78]
    let f : MvPolynomial (Fin 2) ℚ := 0
    let g : MvPolynomial (Fin 2) ℚ := X 0 ^ 13 + X 1 ^ 11
    let P : MvPolynomial (Fin 4) ℚ := weierstrassTotalEq f g
    let Δ : MvPolynomial (Fin 4) ℚ := baseLift (weierstrassDiscriminant f g)
    IsWeightedHomogeneous w P 858 ∧
    IsWeightedHomogeneous w Δ 1716 ∧
    ((∑ i : Fin 4, w i : ℕ) : ℚ) - 858 = 1 ∧
    (∀ t : ℚ, (((∑ i : Fin 4, w i : ℕ) : ℚ) - 858 - t * 1716 > 0 ↔ t < 1 / 1716)) ∧
    (1 / 1716 : ℚ) < 1 / 132 := by
  intro w f g P Δ
  have hs : IsWeightedHomogeneous w (X 2 : MvPolynomial (Fin 4) ℚ) 66 := by
    simpa [w] using isWeightedHomogeneous_X ℚ w (2 : Fin 4)
  have ht : IsWeightedHomogeneous w (X 3 : MvPolynomial (Fin 4) ℚ) 78 := by
    simpa [w] using isWeightedHomogeneous_X ℚ w (3 : Fin 4)
  have hg' : IsWeightedHomogeneous w
      (X 2 ^ 13 + X 3 ^ 11 : MvPolynomial (Fin 4) ℚ) 858 := by
    have h1 : IsWeightedHomogeneous w (X 2 ^ 13 : MvPolynomial (Fin 4) ℚ) 858 := by
      have := hs.pow 13
      simpa using this
    have h2 : IsWeightedHomogeneous w (X 3 ^ 11 : MvPolynomial (Fin 4) ℚ) 858 := by
      have := ht.pow 11
      simpa using this
    exact h1.add h2
  refine ⟨?_, ?_, by norm_num [w, Fin.sum_univ_four], ?_, by norm_num⟩
  · have hy2 : IsWeightedHomogeneous w (X 1 ^ 2 : MvPolynomial (Fin 4) ℚ) 858 := by
      simpa [w] using (isWeightedHomogeneous_X ℚ w (1 : Fin 4)).pow 2
    have hx3 : IsWeightedHomogeneous w (X 0 ^ 3 : MvPolynomial (Fin 4) ℚ) 858 := by
      simpa [w] using (isWeightedHomogeneous_X ℚ w (0 : Fin 4)).pow 3
    have hP_eq : P = X 1 ^ 2 - X 0 ^ 3 - (X 2 ^ 13 + X 3 ^ 11) := by
      simp [P, weierstrassTotalEq, f, g, baseLift]
    rw [hP_eq]
    exact (hy2.sub hx3).sub hg'
  · have hΔ_eq : Δ = C 27 * (X 2 ^ 13 + X 3 ^ 11) ^ 2 := by
      simp [Δ, weierstrassDiscriminant, f, g, baseLift, map_ofNat]
    rw [hΔ_eq]
    have h := (isWeightedHomogeneous_C w (27 : ℚ)).mul (hg'.pow 2)
    simpa using h
  · intro t
    have hsum : ((∑ i : Fin 4, w i : ℕ) : ℚ) = 859 := by norm_num [w, Fin.sum_univ_four]
    rw [hsum]; constructor <;> intro h <;> linarith

end BirkarProblem6.StringTheory

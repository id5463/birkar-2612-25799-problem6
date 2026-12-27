import Mathlib
import BirkarProblem6.StringTheory.Cy3LctSharp
import BirkarProblem6.StringTheory.Cy3WeightedBlowupLct

/-!
# The `1/3444` exhaustive weighted-blow-up bound and explicit `f ≠ 0` families

## 1. What is proved here, and what is only a computation note

`docs/FTheoryEllipticRuleAndLctAudit.md` §12.2 records an exhaustive computation over the
Newton-edge lattice of singular points of reduced degree-`18` plane curves: maximizing the
sharpness index `N / (6(a + b) − N)` (where `N = a·b` is the product of the two edge
endpoints and `6(a + b) − N ≥ 1` is the non-vacuity condition) over all admissible edges
gives the global maximum `287`, attained **uniquely** at `(a, b) = (41, 7)`
(equivalently `(7, 41)`), with `N = 287`, `6(a + b) − N = 1`.  Since `12 · 287 = 3444`,
this is the `1/3444` threshold of the reduced `f = 0` Weierstrass CY3 family.

This file **replaces that `162,392`-node enumeration by theorems**:

* `newton_edge_3444_le` — the exhaustive inequality: for EVERY Newton edge `(α, β)` with
  `6 ≤ α`, `6 ≤ β`, Kouchnirenko–Milnor bound `(α − 1)(β − 1) ≤ 289 = 17²` (degree `18`)
  and non-vacuity `αβ < 6(α + β)` (i.e. `6(a + b) − N ≥ 1`), one has
  `48·αβ ≤ 287·(α + β)`, equivalently `N/(6(a + b) − N) ≤ 287`.  No enumeration, no
  boundedness theorem.
* `newton_edge_3444_extremal` — equality holds **only** at `(α, β) = (41, 7)` and
  `(7, 41)`.
* `weight_ratio_ge_3444_of_newton_edge` — for every canonical weight `(a, b, c, d)` and
  every weighted order `n` dominated by such an edge, the `delta`-lct ratio of the
  weighted blow-up satisfies `aE / (2n) ≥ 1/3444`, where
  `aE = a + b + c + d − min (min (2b) (3a)) n` is the log discrepancy of the weighted
  blow-up of `y² = x³ + g` and `2n` is the weighted order of `Δ = 27 g²`.
* `weight_bound_7_41`, `weight_ratio_7_41` — the `(7, 41)` specializations, through the
  general engine `weight_bound_pair` of `Cy3LctSharp.lean`.

The **`1/3444` certificate** for the local initial-form model `y² = x³ + (v⁷ + t⁴¹)` is
`cy3_v7_t41_local_model` + `cy3_v7_t41_sharp`, at the sharp weight `(574, 861, 246, 42)`:

    w(x) = 574, w(y) = 861, w(v) = 246, w(t) = 42,
    3·574 = 2·861 = 7·246 = 41·42 = 1722,      ∑w = 1723,
    a(E_w, X) = 1723 − 1722 = 1,               ord_w(Δ) = 2·1722 = 3444,
    a(E_w, X) / ord_w(Δ) = 1/3444   (attained equality).

The rationality identities behind it are `cy3_v7_t41_weight_certificate`:
`1/7 + 1/41 = 48/287 = 1/6 + 1/1722` and `(1/2)(48/287 − 1/6) = 1/3444`.

## 2. Explicit `f ≠ 0` families (no cancellation of `4f³` against `27g²`)

`weightedOrd_disc_min_of_ne` is the general no-cancellation discriminant-order theorem:
whenever the `(c, d)`-weighted orders of `f³` and `g²` differ, they cannot cancel in
`Δ = 4f³ + 27g²`, so the weighted order of `Δ` is exactly their minimum.
`weightedOrd_weierstrassTotalEq_eq_min` gives the exact weighted order of the *general*
short Weierstrass equation `y² − x³ − f x − g` (the four monomial groups are separated by
their `(x, y)`-exponents `(0,2)`, `(3,0)`, `(1,0)`, `(0,0)`, so there is never any
cancellation).

Three explicit families follow, each with (i) exact weighted orders of `f`, `g`, `P`, `Δ`,
(ii) an **exhaustive** `delta`-lct lower bound valid for **all** positive weights and
(iii) a weight at which the bound is **attained**:

* **F1 (`4f³` does not dominate)** `f = v² + t³`, `g = v³⁰ + t³⁰`:
  bound `7/36`, attained at `w = (6, 9, 6, 4)` with `a(E) = 7`, `ord_w(Δ) = 36`
  (`= (1/3)(lct(f) − 1/4)` with `lct(v² + t³) = 1/2 + 1/3 = 5/6`).
* **F2 (`27g²` dominates)** `f = v³t³`, `g = v⁴ + t⁷`:
  bound `19/168`, attained at `w = (28, 42, 21, 12)` with `a(E) = 19`, `ord_w(Δ) = 168`
  (`= (1/2)(lct(g) − 1/6)` with `lct(v⁴ + t⁷) = 1/4 + 1/7 = 11/28`).
* **F3 (`4f³` does not dominate, extremal `1/1140`)** `f = v⁵ + t¹⁹`, `g = v⁵⁰ + t⁵⁰`:
  bound `1/1140`, attained at `w = (190, 285, 76, 20)` with `a(E) = 1`, `ord_w(Δ) = 1140`.
  `newton_edge_f_1140_le` is the matching exhaustive `f`-side inequality
  `72·αβ ≤ 285·(α + β)`, i.e. `1/1140` is the sharp `f`-side value recorded in §12.2.

## 3. Honest scope (what is NOT formalized)

* The coordinate change `v = s − t² − t³`, the explicit degree-`18` polynomial
  `g_{3444} ∈ ℤ[s,t,u]`, its Gröbner / global smoothness certificates, the Bézout argument
  and the sharpness of the threshold over the *global* surface `ℙ²` are the computation-note
  content of §12.1; they are **not** formalized here.  What is formalized is the local
  weighted-blow-up certificate for the initial-form model `v⁷ + t⁴¹` (which is what the
  `1/3444` ratio depends on) plus the exhaustive Newton-edge inequality.
* Nothing here proves `lct(X, π^*Δ) ≥ 1/3444` for **general** `f ≠ 0` **with cancellation**
  (`M_B ≠ 0`): whether a nonzero `f` with cancellation can beat `1/3444` is exactly the
  open point recorded in §12.2.  F1–F3 are the *no-cancellation* regime, and their bounds
  are proved for weighted-blow-up centres only.
* No scheme-level `IsKlt`/`IsLc` statement is produced: every result is an exact `ℕ`/`ℚ`
  statement about weighted orders, log discrepancies and their ratios, in the same style as
  `Cy3LctSharp.lean` and `Cy3WeightedBlowupLct.lean`.
-/

namespace BirkarProblem6.StringTheory

open MvPolynomial

/-! ## 1. The exhaustive Newton-edge engine (`N / (6(a + b) − N) ≤ 287`) -/

section NewtonEdgeExhaustive

/-- Elementary `ℕ`-fact: `u·v = 35` with `u, v ≥ 1` forces `u + v ≤ 36`. -/
private theorem add_le_of_mul_eq_35 (u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) (huv : u * v = 35) :
    u + v ≤ 36 := by
  obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, (Nat.sub_add_cancel hu).symm⟩
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, (Nat.sub_add_cancel hv).symm⟩
  have h : u' * v' + u' + v' + 1 = 35 := by rw [← huv]; ring
  have hnn : 0 ≤ u' * v' := Nat.zero_le _
  omega

/-- **The exhaustive Newton-edge inequality** (formal counterpart of the `162,392`-node
enumeration of `docs/FTheoryEllipticRuleAndLctAudit.md` §12.2, item 1).

For a Newton edge `(0, α)`–`(β, 0)` of a reduced plane curve at a singular point with
`6 ≤ α`, `6 ≤ β`, Kouchnirenko–Milnor bound `(α − 1)(β − 1) ≤ 289 = 17²` and non-vacuous
`1/6`-threshold (`αβ < 6(α + β)`, i.e. `6(a + b) − N ≥ 1` for `N = αβ`), the sharpness
index `N / (6(a + b) − N)` is at most `287`, in the division-free form
`48·αβ ≤ 287·(α + β)`. -/
theorem newton_edge_3444_le (α β : ℕ) (hα : 6 ≤ α) (hβ : 6 ≤ β)
    (hmilnor : (α - 1) * (β - 1) ≤ 289) (hnonvac : α * β < 6 * (α + β)) :
    48 * (α * β) ≤ 287 * (α + β) := by
  obtain ⟨u, rfl⟩ : ∃ u, α = u + 6 := ⟨α - 6, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, β = v + 6 := ⟨β - 6, by omega⟩
  have hmil : (u + 5) * (v + 5) ≤ 289 := by
    have h1 : u + 6 - 1 = u + 5 := by omega
    have h2 : v + 6 - 1 = v + 5 := by omega
    simpa [h1, h2] using hmilnor
  have hmil' : u * v + 5 * (u + v) ≤ 264 := by
    have hexp : (u + 5) * (v + 5) = u * v + 5 * (u + v) + 25 := by ring
    omega
  have hnm : (u + 6) * (v + 6) = u * v + 6 * (u + v) + 36 := by ring
  have hnv : 6 * ((u + 6) + (v + 6)) = 6 * (u + v) + 72 := by ring
  have hsumb : (u + 6) + (v + 6) = u + v + 12 := by ring
  have huv35 : u * v ≤ 35 := by omega
  have hsum52 : u + v ≤ 52 := by omega
  have hcore : 48 * (u * v) + (u + v) ≤ 1716 := by
    rcases le_or_gt (u * v) 34 with h | h
    · omega
    · have huv35' : u * v = 35 := by omega
      have hu1 : 1 ≤ u := by
        rcases u with _ | u'
        · exact absurd huv35' (by simp)
        · omega
      have hv1 : 1 ≤ v := by
        rcases v with _ | v'
        · exact absurd huv35' (by simp)
        · omega
      have := add_le_of_mul_eq_35 u v hu1 hv1 huv35'
      omega
  have hgoal : 48 * ((u + 6) * (v + 6)) = 48 * (u * v) + 288 * (u + v) + 1728 := by
    rw [hnm]; ring
  rw [hgoal, hsumb]
  omega

/-- **Extremal uniqueness.**  Among all Newton edges satisfying the hypotheses of
`newton_edge_3444_le`, equality `48·αβ = 287·(α + β)` holds only for `(α, β) = (41, 7)`
and `(7, 41)` (there `N = 287`, `6(a + b) − N = 1`). -/
theorem newton_edge_3444_extremal (α β : ℕ) (hα : 6 ≤ α) (hβ : 6 ≤ β)
    (hmilnor : (α - 1) * (β - 1) ≤ 289) (hnonvac : α * β < 6 * (α + β))
    (heq : 48 * (α * β) = 287 * (α + β)) :
    (α = 41 ∧ β = 7) ∨ (α = 7 ∧ β = 41) := by
  obtain ⟨u, rfl⟩ : ∃ u, α = u + 6 := ⟨α - 6, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, β = v + 6 := ⟨β - 6, by omega⟩
  have hmil : (u + 5) * (v + 5) ≤ 289 := by
    have h1 : u + 6 - 1 = u + 5 := by omega
    have h2 : v + 6 - 1 = v + 5 := by omega
    simpa [h1, h2] using hmilnor
  have hmil' : u * v + 5 * (u + v) ≤ 264 := by
    have hexp : (u + 5) * (v + 5) = u * v + 5 * (u + v) + 25 := by ring
    omega
  have hnm : (u + 6) * (v + 6) = u * v + 6 * (u + v) + 36 := by ring
  have hnv : 6 * ((u + 6) + (v + 6)) = 6 * (u + v) + 72 := by ring
  have hsumb : (u + 6) + (v + 6) = u + v + 12 := by ring
  have huv35 : u * v ≤ 35 := by omega
  have hsum52 : u + v ≤ 52 := by omega
  have hgoal : 48 * ((u + 6) * (v + 6)) = 48 * (u * v) + 288 * (u + v) + 1728 := by
    rw [hnm]; ring
  rw [hgoal, hsumb] at heq
  have heq' : 48 * (u * v) + (u + v) = 1716 := by omega
  have huv : u * v = 35 := by
    rcases le_or_gt (u * v) 34 with h | h
    · omega
    · omega
  have hsum : u + v = 36 := by omega
  have hu1 : 1 ≤ u := by
    rcases u with _ | u'
    · exact absurd huv (by simp)
    · omega
  have hv1 : 1 ≤ v := by
    rcases v with _ | v'
    · exact absurd huv (by simp)
    · omega
  obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, (Nat.sub_add_cancel hu1).symm⟩
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, (Nat.sub_add_cancel hv1).symm⟩
  have hprod : u' * v' = 0 := by
    have h : u' * v' + u' + v' + 1 = 35 := by rw [← huv]; ring
    omega
  rcases Nat.mul_eq_zero.mp hprod with h0 | h0
  · right
    have hv' : v' = 34 := by omega
    exact ⟨by omega, by omega⟩
  · left
    have hu' : u' = 34 := by omega
    exact ⟨by omega, by omega⟩

/-- **`(7, 41)` weighted-order bound** (`6(7 + 41) − 7·41 = 1`, `6·7·41 = 1722`): the
specialization of `weight_bound_pair` at the extremal Newton edge. -/
theorem weight_bound_7_41 (a b c d n : ℕ) (hnc : n ≤ 7 * c) (hnd : n ≤ 41 * d)
    (hcanon : 1 ≤ a + b + c + d - min (min (2 * b) (3 * a)) n) :
    n ≤ 1722 * (a + b + c + d - min (min (2 * b) (3 * a)) n) := by
  have h := weight_bound_pair 7 41 a b c d n hnc hnd hcanon
  have h1 : 6 * (7 + 41) - 7 * 41 = 1 := by norm_num
  have h2 : 6 * 7 * 41 = 1722 := by norm_num
  rw [h1, h2] at h
  rw [Nat.mul_one] at h
  exact h

/-- **`(7, 41)` ratio bound**: `aE / (2n) ≥ 1/3444`. -/
theorem weight_ratio_7_41 (a b c d n : ℕ) (hnc : n ≤ 7 * c) (hnd : n ≤ 41 * d)
    (hpos : 0 < n)
    (hcanon : 1 ≤ a + b + c + d - min (min (2 * b) (3 * a)) n) :
    (1 / 3444 : ℚ) ≤ ((a + b + c + d - min (min (2 * b) (3 * a)) n : ℕ) : ℚ) / (2 * (n : ℚ)) := by
  have hbound := weight_bound_7_41 a b c d n hnc hnd hcanon
  have hnq : (n : ℚ) ≤ 1722 * ((a + b + c + d - min (min (2 * b) (3 * a)) n : ℕ) : ℚ) := by
    exact_mod_cast hbound
  have hposq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hpos
  rw [le_div_iff₀ (by linarith : (0 : ℚ) < 2 * (n : ℚ))]
  linarith

/-- **The exhaustive `1/3444` lower bound.**  For EVERY Newton edge `(α, β)` satisfying
`6 ≤ α`, `6 ≤ β`, `(α − 1)(β − 1) ≤ 289` and `αβ < 6(α + β)`, and for every weight
`(a, b, c, d)` with log discrepancy `aE = a + b + c + d − min(min(2b)(3a)) n ≥ 1` whose
`g`-order `n` is dominated by the edge (`n ≤ α·c`, `n ≤ β·d`), the `delta`-lct ratio obeys
`aE / (2n) ≥ 1/3444`.  This is the `1/3444` (reduced `f = 0`) threshold, with no
enumeration and no boundedness theorem. -/
theorem weight_ratio_ge_3444_of_newton_edge (α β a b c d n : ℕ)
    (hα : 6 ≤ α) (hβ : 6 ≤ β) (hmilnor : (α - 1) * (β - 1) ≤ 289)
    (hnonvac : α * β < 6 * (α + β))
    (hnc : n ≤ α * c) (hnd : n ≤ β * d) (hpos : 0 < n)
    (hcanon : 1 ≤ a + b + c + d - min (min (2 * b) (3 * a)) n) :
    (1 / 3444 : ℚ) ≤ ((a + b + c + d - min (min (2 * b) (3 * a)) n : ℕ) : ℚ) / (2 * (n : ℚ)) := by
  set C : ℕ := 6 * (α + β) - α * β with hCdef
  have hCpos : 0 < C := by rw [hCdef]; omega
  have hpair : n * C ≤ 6 * α * β * (a + b + c + d - min (min (2 * b) (3 * a)) n) := by
    have h := weight_bound_pair α β a b c d n hnc hnd hcanon
    rw [← hCdef] at h
    exact h
  have hN := newton_edge_3444_le α β hα hβ hmilnor hnonvac
  have hCeq : 1722 * C + 1722 * (α * β) = 10332 * (α + β) := by
    have hsplit : 1722 * C = 1722 * (6 * (α + β)) - 1722 * (α * β) := by
      rw [hCdef, Nat.mul_sub_left_distrib]
    have hle0 : 1722 * (α * β) ≤ 1722 * (6 * (α + β)) :=
      Nat.mul_le_mul_left 1722 (le_of_lt hnonvac)
    have h6 : 1722 * (6 * (α + β)) = 10332 * (α + β) := by ring
    rw [hsplit, Nat.sub_add_cancel hle0, h6]
  have hle' : 1728 * (α * β) ≤ 10332 * (α + β) := by
    have h := Nat.mul_le_mul_left 36 hN
    have h1 : 36 * (48 * (α * β)) = 1728 * (α * β) := by ring
    have h2 : 36 * (287 * (α + β)) = 10332 * (α + β) := by ring
    rwa [h1, h2] at h
  have h6N' : 6 * (α * β) ≤ 1722 * C := by omega
  have h6N : 6 * α * β ≤ 1722 * C := by simpa [Nat.mul_assoc] using h6N'
  have h3 : n * C ≤ 1722 * C * (a + b + c + d - min (min (2 * b) (3 * a)) n) := by
    calc n * C ≤ 6 * α * β * (a + b + c + d - min (min (2 * b) (3 * a)) n) := hpair
      _ ≤ 1722 * C * (a + b + c + d - min (min (2 * b) (3 * a)) n) :=
        Nat.mul_le_mul_right _ h6N
  have h4 : n * C ≤ 1722 * (a + b + c + d - min (min (2 * b) (3 * a)) n) * C := by
    have hcomm : 1722 * C * (a + b + c + d - min (min (2 * b) (3 * a)) n)
        = 1722 * (a + b + c + d - min (min (2 * b) (3 * a)) n) * C := by ring
    rwa [hcomm] at h3
  have h5 : n ≤ 1722 * (a + b + c + d - min (min (2 * b) (3 * a)) n) :=
    Nat.le_of_mul_le_mul_right h4 hCpos
  have hnq : (n : ℚ) ≤ 1722 * ((a + b + c + d - min (min (2 * b) (3 * a)) n : ℕ) : ℚ) := by
    exact_mod_cast h5
  have hposq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hpos
  rw [le_div_iff₀ (by linarith : (0 : ℚ) < 2 * (n : ℚ))]
  linarith

end NewtonEdgeExhaustive

/-! ## 2. The `1/3444` model `y² = x³ + (v⁷ + t⁴¹)` at the sharp weight `(574, 861, 246, 42)` -/

section S7T41

/-- Base polynomial `v⁷ + t⁴¹ ∈ ℚ[v, t]`. -/
noncomputable def g7_41Base : MvPolynomial (Fin 2) ℚ :=
  X 0 ^ 7 + X 1 ^ 41

/-- Lifted polynomial `v⁷ + t⁴¹ ∈ ℚ[x, y, v, t]`. -/
noncomputable def g7_41 : MvPolynomial (Fin 4) ℚ :=
  X 2 ^ 7 + X 3 ^ 41

/-- Weierstrass equation `y² − x³ − (v⁷ + t⁴¹) ∈ ℚ[x, y, v, t]`. -/
noncomputable def P7_41 : MvPolynomial (Fin 4) ℚ :=
  X 1 ^ 2 - X 0 ^ 3 - g7_41

/-- Discriminant `Δ = 27 (v⁷ + t⁴¹)² ∈ ℚ[x, y, v, t]`. -/
noncomputable def Δ7_41 : MvPolynomial (Fin 4) ℚ :=
  27 * g7_41 ^ 2

theorem baseLift_g7_41Base : baseLift g7_41Base = g7_41 := by
  simp [g7_41Base, g7_41, baseLift]

theorem P7_41_eq_weierstrassTotalEq :
    P7_41 = weierstrassTotalEq (0 : MvPolynomial (Fin 2) ℚ) g7_41Base := by
  simp [P7_41, weierstrassTotalEq, baseLift_g7_41Base]

theorem Δ7_41_eq_weierstrassDiscriminant :
    Δ7_41 = baseLift (weierstrassDiscriminant (0 : MvPolynomial (Fin 2) ℚ) g7_41Base) := by
  simp [Δ7_41, weierstrassDiscriminant, baseLift_g7_41Base, map_ofNat]

/-- `X i ^ m` and `X j ^ n` (with `i ≠ j`, `m ≠ 0`) have disjoint supports. -/
private theorem disjoint_support_X_pow_aux {σ : Type*} {i j : σ} (hij : i ≠ j) {m n : ℕ}
    (hm : m ≠ 0) :
    Disjoint (X i ^ m : MvPolynomial σ ℚ).support (X j ^ n : MvPolynomial σ ℚ).support := by
  classical
  rw [Finset.disjoint_left]
  intro d hd1 hd2
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial] at hd1 hd2
  have h1 : d = Finsupp.single i m := by
    by_contra h; exact hd1 (ite_eq_right (Ne.symm h))
  have h2 : d = Finsupp.single j n := by
    by_contra h; exact hd2 (ite_eq_right (Ne.symm h))
  have := congrArg (fun f : σ →₀ ℕ => f i) (h1.symm.trans h2)
  simp [Finsupp.single_eq_of_ne hij] at this
  exact hm this

/-- Coercion `ℕ → ℕ∞` commutes with `min`. -/
private theorem cast_min_nat (x y : ℕ) :
    ((min x y : ℕ) : ℕ∞) = min ((x : ℕ) : ℕ∞) ((y : ℕ) : ℕ∞) := by
  rcases le_total x y with h | h
  · have h' : ((x : ℕ) : ℕ∞) ≤ ((y : ℕ) : ℕ∞) := WithTop.coe_le_coe.mpr h
    rw [min_eq_left h, min_eq_left h']
  · have h' : ((y : ℕ) : ℕ∞) ≤ ((x : ℕ) : ℕ∞) := WithTop.coe_le_coe.mpr h
    rw [min_eq_right h, min_eq_right h']

/-- Exact `(c, d)`-weighted order of `g7_41Base = v⁷ + t⁴¹`. -/
theorem weightedOrd_g7_41Base (c d : ℕ) :
    weightedOrd ![c, d] g7_41Base = ((min (7 * c) (41 * d) : ℕ) : ℕ∞) := by
  have hdisj := disjoint_support_X_pow_aux (by decide : (0 : Fin 2) ≠ 1) (m := 7) (n := 41)
    (by decide)
  rw [g7_41Base, weightedOrd_add_of_disjoint_support _ hdisj,
      X_pow_eq_monomial, X_pow_eq_monomial,
      weightedOrd_monomial_of_ne_zero _ _ one_ne_zero,
      weightedOrd_monomial_of_ne_zero _ _ one_ne_zero]
  have h0 : Finsupp.weight ![c, d] (Finsupp.single (0 : Fin 2) 7) = 7 * c := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
    simp [smul_eq_mul]
  have h1 : Finsupp.weight ![c, d] (Finsupp.single (1 : Fin 2) 41) = 41 * d := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
    simp [smul_eq_mul]
  rw [h0, h1]
  norm_cast

/-- Exact `![a, b, c, d]`-weighted order of `g7_41`. -/
theorem weightedOrd_g7_41 (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] g7_41 = ((min (7 * c) (41 * d) : ℕ) : ℕ∞) := by
  rw [← baseLift_g7_41Base, weightedOrd_baseLift, weightedOrd_g7_41Base]

/-- Exact `![a, b, c, d]`-weighted order of `Δ7_41 = 27 g7_41²`. -/
theorem weightedOrd_Δ7_41 (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] Δ7_41 = ((2 * min (7 * c) (41 * d) : ℕ) : ℕ∞) := by
  rw [Δ7_41, ← baseLift_g7_41Base, weightedOrd_disc_of_f_zero, weightedOrd_g7_41Base]
  simp only [nsmul_eq_mul]
  norm_cast

/-- Exact `![a, b, c, d]`-weighted order of `P7_41 = y² − x³ − (v⁷ + t⁴¹)`. -/
theorem weightedOrd_P7_41 (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] P7_41 =
      ((min (min (2 * b) (3 * a)) (min (7 * c) (41 * d)) : ℕ) : ℕ∞) := by
  rw [P7_41, ← baseLift_g7_41Base, weightedOrd_weierstrass_eq_min, weightedOrd_g7_41Base]
  norm_cast

/-- **The arithmetic certificate for `1/3444`.**  All the `ℚ`/`ℕ` identities of the note:
`1/7 + 1/41 = 48/287 = 1/6 + 1/1722`, `(1/2)(48/287 − 1/6) = 1/3444`; the weight identities
`3·574 = 2·861 = 7·246 = 41·42 = 1722` for `w = (574, 861, 246, 42)`; `∑w = 1723`,
`a(E_w) = 1723 − 1722 = 1`, `ord_w(Δ) = 2·1722 = 3444 = 12·287`; and the monotone sequence
`1/3444 < 1/1716 < 1/132`. -/
theorem cy3_v7_t41_weight_certificate :
    let w : Fin 4 → ℕ := ![574, 861, 246, 42]
    3 * 574 = 1722 ∧ 2 * 861 = 1722 ∧ 7 * 246 = 1722 ∧ 41 * 42 = 1722 ∧
    (∑ i : Fin 4, w i) = 1723 ∧ 1723 - 1722 = 1 ∧ 2 * 1722 = 3444 ∧ 12 * 287 = 3444 ∧
    6 * (7 + 41) - 7 * 41 = 1 ∧ 6 * 7 * 41 = 1722 ∧ 7 * 41 = 287 ∧
    ((1 : ℚ) / 7 + 1 / 41 = 48 / 287) ∧ ((48 : ℚ) / 287 = 1 / 6 + 1 / 1722) ∧
    ((1 / 2 : ℚ) * (48 / 287 - 1 / 6) = 1 / 3444) ∧
    (1 / 3444 : ℚ) < 1 / 1716 ∧ (1 / 1716 : ℚ) < 1 / 132 ∧
    (∀ t : ℚ, 1 - 3444 * t > 0 ↔ t < 1 / 3444) := by
  intro w
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num [w, Fin.sum_univ_four],
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro t; constructor <;> intro h <;> linarith

/-- **The `1/3444` weighted-blow-up certificate for the local model `y² = x³ + (v⁷ + t⁴¹)`.**

At the weight `w = (574, 861, 246, 42)` (on `x, y, v, t`) the equation `P7_41` is weighted
homogeneous of degree `1722` and `Δ7_41` of degree `3444`; the log discrepancy is
`a(E_w, X) = (∑ w) − 1722 = 1723 − 1722 = 1`, so the pair `(X, t·Δ)` is klt exactly for
`t < 1/3444`, and `1/3444 < 1/1716` (the `s¹³ + t¹¹` threshold). -/
theorem cy3_v7_t41_local_model :
    let w : Fin 4 → ℕ := ![574, 861, 246, 42]
    IsWeightedHomogeneous w P7_41 1722 ∧
    IsWeightedHomogeneous w Δ7_41 3444 ∧
    ((∑ i : Fin 4, w i : ℕ) : ℚ) - 1722 = 1 ∧
    (∀ t : ℚ, (((∑ i : Fin 4, w i : ℕ) : ℚ) - 1722 - t * 3444 > 0 ↔ t < 1 / 3444)) ∧
    (1 / 3444 : ℚ) < 1 / 1716 := by
  intro w
  have hs : IsWeightedHomogeneous w (X 2 : MvPolynomial (Fin 4) ℚ) 246 := by
    simpa [w] using isWeightedHomogeneous_X ℚ w (2 : Fin 4)
  have ht : IsWeightedHomogeneous w (X 3 : MvPolynomial (Fin 4) ℚ) 42 := by
    simpa [w] using isWeightedHomogeneous_X ℚ w (3 : Fin 4)
  have hg' : IsWeightedHomogeneous w (X 2 ^ 7 + X 3 ^ 41 : MvPolynomial (Fin 4) ℚ) 1722 := by
    have h1 : IsWeightedHomogeneous w (X 2 ^ 7 : MvPolynomial (Fin 4) ℚ) 1722 := by
      have := hs.pow 7
      simpa using this
    have h2 : IsWeightedHomogeneous w (X 3 ^ 41 : MvPolynomial (Fin 4) ℚ) 1722 := by
      have := ht.pow 41
      simpa using this
    exact h1.add h2
  refine ⟨?_, ?_, by norm_num [w, Fin.sum_univ_four], ?_, by norm_num⟩
  · have hy2 : IsWeightedHomogeneous w (X 1 ^ 2 : MvPolynomial (Fin 4) ℚ) 1722 := by
      simpa [w] using (isWeightedHomogeneous_X ℚ w (1 : Fin 4)).pow 2
    have hx3 : IsWeightedHomogeneous w (X 0 ^ 3 : MvPolynomial (Fin 4) ℚ) 1722 := by
      simpa [w] using (isWeightedHomogeneous_X ℚ w (0 : Fin 4)).pow 3
    have hP_eq : P7_41 = X 1 ^ 2 - X 0 ^ 3 - (X 2 ^ 7 + X 3 ^ 41) := by
      simp [P7_41, g7_41]
    rw [hP_eq]
    exact (hy2.sub hx3).sub hg'
  · have hΔ_eq : Δ7_41 = C 27 * (X 2 ^ 7 + X 3 ^ 41) ^ 2 := by
      simp [Δ7_41, g7_41, map_ofNat]
    rw [hΔ_eq]
    have h := (isWeightedHomogeneous_C w (27 : ℚ)).mul (hg'.pow 2)
    simpa using h
  · intro t
    have hsum : ((∑ i : Fin 4, w i : ℕ) : ℚ) = 1723 := by norm_num [w, Fin.sum_univ_four]
    rw [hsum]; constructor <;> intro h <;> linarith

/-- **Sharpness of the `1/3444` certificate.**  At `w = (574, 861, 246, 42)` the exact
weighted orders are `ord_w(g) = ord_w(P) = 1722` and `ord_w(Δ) = 3444`, the log discrepancy
is `a(E_w, X) = 1`, the ratio is **exactly** `1/3444`, and `P7_41`, `Δ7_41` are their own
initial forms (there is no cancellation at the minimal weight). -/
theorem cy3_v7_t41_sharp :
    let w : Fin 4 → ℕ := ![574, 861, 246, 42]
    weightedOrd w g7_41 = (1722 : ℕ∞) ∧
    weightedOrd w P7_41 = (1722 : ℕ∞) ∧
    weightedOrd w Δ7_41 = (3444 : ℕ∞) ∧
    (∑ i : Fin 4, w i) - (weightedOrd w P7_41).toNat = 1 ∧
    (((∑ i : Fin 4, w i) - (weightedOrd w P7_41).toNat : ℕ) : ℚ) /
      ((weightedOrd w Δ7_41).toNat : ℚ) = 1 / 3444 ∧
    initialForm w P7_41 = P7_41 ∧
    initialForm w Δ7_41 = Δ7_41 := by
  intro w
  obtain ⟨hP, hΔ, _, _, _⟩ := cy3_v7_t41_local_model
  refine ⟨?_, ?_, ?_, ?_, ?_,
    initialForm_eq_self_of_isWeightedHomogeneous w hP,
    initialForm_eq_self_of_isWeightedHomogeneous w hΔ⟩
  · rw [weightedOrd_g7_41]; norm_num
  · rw [weightedOrd_P7_41]; norm_num
  · rw [weightedOrd_Δ7_41]; norm_num
  · rw [weightedOrd_P7_41]; norm_num [w, Fin.sum_univ_four]
  · rw [weightedOrd_P7_41, weightedOrd_Δ7_41]; norm_num [w, Fin.sum_univ_four]

/-- **Polynomial-level `1/3444` lower bound for `g = v⁷ + t⁴¹`.**  For every weight
`(a, b, c, d)` whose `g`-order is positive and whose log discrepancy
`aE = a + b + c + d − ord_w(P7_41)` is at least `1`, the `delta`-lct ratio
`aE / ord_w(Δ7_41)` is at least `1/3444`.  (This is the extremal Newton edge
`(α, β) = (7, 41)` of `newton_edge_3444_le` / `newton_edge_3444_extremal`.) -/
theorem cy3_v7_t41_weightedOrd_ratio_ge (a b c d : ℕ)
    (hpos : 0 < (weightedOrd ![a, b, c, d] g7_41).toNat)
    (hcanon : 1 ≤ (∑ i : Fin 4, (![a, b, c, d] : Fin 4 → ℕ) i) -
      (weightedOrd ![a, b, c, d] P7_41).toNat) :
    (1 / 3444 : ℚ) ≤
      (((∑ i : Fin 4, (![a, b, c, d] : Fin 4 → ℕ) i) -
        (weightedOrd ![a, b, c, d] P7_41).toNat : ℕ) : ℚ) /
      ((weightedOrd ![a, b, c, d] Δ7_41).toNat : ℚ) := by
  set n : ℕ := min (7 * c) (41 * d) with hndef
  rw [weightedOrd_g7_41, ENat.toNat_natCast] at hpos
  rw [weightedOrd_P7_41, ENat.toNat_natCast, Fin.sum_univ_four] at hcanon ⊢
  rw [weightedOrd_Δ7_41, ENat.toNat_natCast]
  have hsum : (![a, b, c, d] : Fin 4 → ℕ) 0 + (![a, b, c, d] : Fin 4 → ℕ) 1 +
      (![a, b, c, d] : Fin 4 → ℕ) 2 + (![a, b, c, d] : Fin 4 → ℕ) 3 = a + b + c + d := by simp
  rw [hsum] at hcanon ⊢
  rw [← hndef]
  rw [← hndef] at hpos
  have h2n : ((2 * n : ℕ) : ℚ) = 2 * (n : ℚ) := by push_cast; ring
  rw [h2n]
  have hbound : n ≤ 1722 * (a + b + c + d - min (min (2 * b) (3 * a)) n) :=
    weight_bound_7_41 a b c d n (min_le_left _ _) (min_le_right _ _) hcanon
  have hnq : (n : ℚ) ≤ 1722 * ((a + b + c + d - min (min (2 * b) (3 * a)) n : ℕ) : ℚ) := by
    exact_mod_cast hbound
  have hposq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hpos
  rw [le_div_iff₀ (by linarith : (0 : ℚ) < 2 * (n : ℚ))]
  linarith

end S7T41

/-! ## 3. General `f ≠ 0` weighted orders (no cancellation) -/

section FNeZero

/-- `baseLift` of a base monomial is the corresponding monomial in `ℚ[x, y, v, t]`. -/
private theorem baseLift_monomial_aux (m : Fin 2 →₀ ℕ) (r : ℚ) :
    baseLift (monomial m r) =
      monomial (m.mapDomain (fun i : Fin 2 => i.succ.succ)) r := by
  have h1 : baseLift (monomial m r) =
      C r * ∏ i ∈ m.support, (X i.succ.succ : MvPolynomial (Fin 4) ℚ) ^ m i := by
    rw [monomial_eq, Finsupp.prod, map_mul, map_prod]
    simp [baseLift, map_pow, algebraMap_eq]
  rw [h1, monomial_eq,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rfl

/-- A monomial of `baseLift f` has zero `x`- and `y`-exponent. -/
private theorem baseLift_coeff_eq_zero_of_fiber_ne_zero_aux (g : MvPolynomial (Fin 2) ℚ)
    {m : Fin 4 →₀ ℕ} (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) : (baseLift g).coeff m = 0 := by
  have hmap : baseLift g =
      ∑ e ∈ g.support, monomial (e.mapDomain (fun i : Fin 2 => i.succ.succ)) (g.coeff e) := by
    conv_lhs => rw [g.as_sum, map_sum]
    exact Finset.sum_congr rfl fun e _ => baseLift_monomial_aux e (g.coeff e)
  rw [hmap, coeff_sum]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [coeff_monomial, ite_eq_right]
  intro heq
  rcases hm with h0 | h1
  · apply h0; rw [← heq]
    exact Finsupp.mapDomain_of_notMem_range e 0 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
  · apply h1; rw [← heq]
    exact Finsupp.mapDomain_of_notMem_range e 1 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)

/-- Every monomial of `baseLift g` has zero `x`- and `y`-exponent. -/
private theorem mem_support_baseLift_fiber (g : MvPolynomial (Fin 2) ℚ) {m : Fin 4 →₀ ℕ}
    (hm : m ∈ (baseLift g).support) : m 0 = 0 ∧ m 1 = 0 := by
  by_contra h
  rw [not_and_or] at h
  rcases h with h0 | h1
  · exact mem_support_iff.mp hm (baseLift_coeff_eq_zero_of_fiber_ne_zero_aux g (Or.inl h0))
  · exact mem_support_iff.mp hm (baseLift_coeff_eq_zero_of_fiber_ne_zero_aux g (Or.inr h1))

/-- Every monomial of `baseLift f * X 0` has `x`-exponent `1` and `y`-exponent `0`. -/
private theorem mem_support_baseLift_mul_X0 (f : MvPolynomial (Fin 2) ℚ) {m : Fin 4 →₀ ℕ}
    (hm : m ∈ (baseLift f * X 0 : MvPolynomial (Fin 4) ℚ).support) : m 0 = 1 ∧ m 1 = 0 := by
  have hsub := support_mul (baseLift f) (X 0 : MvPolynomial (Fin 4) ℚ) hm
  rw [Finset.mem_add] at hsub
  obtain ⟨p, hp, q, hq, hpq⟩ := hsub
  rw [support_X] at hq
  have hq' : q = Finsupp.single (0 : Fin 4) 1 := Finset.mem_singleton.mp hq
  have hp' := mem_support_baseLift_fiber f hp
  subst hq'
  constructor
  · rw [← hpq, Finsupp.add_apply, Finsupp.single_eq_same, hp'.1]
  · rw [← hpq, Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0), hp'.2]
    norm_num

/-- Monomials of `X 1^2 − X 0^3` have `(x, y)`-exponents `(0, 2)` or `(3, 0)`. -/
private theorem mem_support_X1sq_sub_X0cu (d : Fin 4 →₀ ℕ)
    (hd : d ∈ (X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 4) ℚ).support) :
    (d 0 = 0 ∧ d 1 = 2) ∨ (d 0 = 3 ∧ d 1 = 0) := by
  have hdu : d ∈ (X 1 ^ 2 : MvPolynomial (Fin 4) ℚ).support ∪
      (X 0 ^ 3 : MvPolynomial (Fin 4) ℚ).support :=
    Finset.mem_of_subset (support_sub (p := (X 1 ^ 2 : MvPolynomial (Fin 4) ℚ))
      (q := (X 0 ^ 3 : MvPolynomial (Fin 4) ℚ))) hd
  rcases Finset.mem_union.mp hdu with h | h
  · left
    rw [support_X_pow] at h
    have hd1 : d = Finsupp.single (1 : Fin 4) 2 := Finset.mem_singleton.mp h
    subst hd1
    constructor
    · rw [Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1)]
    · exact Finsupp.single_eq_same
  · right
    rw [support_X_pow] at h
    have hd2 : d = Finsupp.single (0 : Fin 4) 3 := Finset.mem_singleton.mp h
    subst hd2
    constructor
    · exact Finsupp.single_eq_same
    · rw [Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0)]

/-- **Exact weighted order of the general short Weierstrass equation**
`y² − x³ − f x − g` in `ℚ[x, y, v, t]`: the four monomial groups are separated by their
`(x, y)`-exponents `(0, 2)`, `(3, 0)`, `(1, 0)`, `(0, 0)`, so there is never any cancellation
and the weighted order is exactly
`min (min (min (2b) (3a)) (ord_{c,d}(f) + a)) (ord_{c,d}(g))`. -/
theorem weightedOrd_weierstrassTotalEq_eq_min (a b c d : ℕ) (f g : MvPolynomial (Fin 2) ℚ) :
    weightedOrd ![a, b, c, d] (weierstrassTotalEq f g) =
      min (min (min ((2 * b : ℕ) : ℕ∞) ((3 * a : ℕ) : ℕ∞))
            (weightedOrd ![c, d] f + ((a : ℕ) : ℕ∞))) (weightedOrd ![c, d] g) := by
  have hP : weierstrassTotalEq f g =
      (X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 4) ℚ) + (-(baseLift f * X 0)) + (-(baseLift g)) := by
    simp only [weierstrassTotalEq]
    ring
  have hdisj1 : Disjoint ((X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 4) ℚ)).support
      (-(baseLift f * X 0)).support := by
    rw [support_neg, Finset.disjoint_left]
    intro d hd1 hd2
    obtain ⟨hf0, hf1⟩ := mem_support_baseLift_mul_X0 f hd2
    rcases mem_support_X1sq_sub_X0cu d hd1 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · omega
    · omega
  have hdisj2 : Disjoint (((X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 4) ℚ) +
      (-(baseLift f * X 0))).support) (-(baseLift g)).support := by
    rw [support_neg, Finset.disjoint_left]
    intro d hd1 hd2
    obtain ⟨hg0, hg1⟩ := mem_support_baseLift_fiber g hd2
    have hd1' : d ∈ (X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 4) ℚ).support ∪
        (-(baseLift f * X 0)).support :=
      Finset.mem_of_subset
        (support_add (p := (X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 4) ℚ))
          (q := -(baseLift f * X 0 : MvPolynomial (Fin 4) ℚ))) hd1
    rcases Finset.mem_union.mp hd1' with h | h
    · rcases mem_support_X1sq_sub_X0cu d h with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · omega
      · omega
    · rw [support_neg] at h
      obtain ⟨hf0, hf1⟩ := mem_support_baseLift_mul_X0 f h
      omega
  have h0 : weightedOrd ![a, b, c, d] (X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 4) ℚ) =
      min ((2 * b : ℕ) : ℕ∞) ((3 * a : ℕ) : ℕ∞) := by
    have hb0 : baseLift (0 : MvPolynomial (Fin 2) ℚ) = (0 : MvPolynomial (Fin 4) ℚ) := by simp
    have h := weightedOrd_weierstrass_eq_min (R := ℚ) a b c d (0 : MvPolynomial (Fin 2) ℚ)
    rw [hb0, sub_zero, weightedOrd_zero] at h
    rw [min_eq_left (le_top :
      (min ((2 * b : ℕ) : ℕ∞) ((3 * a : ℕ) : ℕ∞)) ≤ ⊤)] at h
    exact h
  have h1 : weightedOrd ![a, b, c, d] (baseLift f * X 0 : MvPolynomial (Fin 4) ℚ) =
      weightedOrd ![c, d] f + ((a : ℕ) : ℕ∞) := by
    rw [weightedOrd_mul_eq, weightedOrd_baseLift, weightedOrd_X]
    simp
  have h2 : weightedOrd ![a, b, c, d] (baseLift g : MvPolynomial (Fin 4) ℚ) =
      weightedOrd ![c, d] g := weightedOrd_baseLift a b c d g
  rw [hP, weightedOrd_add_of_disjoint_support _ hdisj2,
    weightedOrd_add_of_disjoint_support _ hdisj1,
    weightedOrd_neg, weightedOrd_neg, h0, h1, h2]

/-- **No-cancellation discriminant order for `f ≠ 0`.**  If the `(c, d)`-weighted orders of
`f³` and `g²` differ, they cannot cancel in `Δ = 4f³ + 27g²`, so
`ord(Δ) = min (3·ord(f)) (2·ord(g))`.  (General-`f` analogue of
`weightedOrd_disc_of_f_zero`.) -/
theorem weightedOrd_disc_min_of_ne (a b c d : ℕ) {f g : MvPolynomial (Fin 2) ℚ}
    (hne : (3 : ℕ) • weightedOrd ![c, d] f ≠ (2 : ℕ) • weightedOrd ![c, d] g) :
    weightedOrd ![a, b, c, d] (baseLift (weierstrassDiscriminant f g)) =
      min ((3 : ℕ) • weightedOrd ![c, d] f) ((2 : ℕ) • weightedOrd ![c, d] g) := by
  have hbl : baseLift (weierstrassDiscriminant f g) =
      4 * baseLift f ^ 3 + 27 * baseLift g ^ 2 := by
    rw [weierstrassDiscriminant]
    simp only [map_add, map_mul, map_pow, map_ofNat]
  have h4 : (4 : MvPolynomial (Fin 4) ℚ) = C 4 := (map_ofNat C 4).symm
  have h27 : (27 : MvPolynomial (Fin 4) ℚ) = C 27 := (map_ofNat C 27).symm
  have hA : weightedOrd ![a, b, c, d] (4 * baseLift f ^ 3 : MvPolynomial (Fin 4) ℚ) =
      (3 : ℕ) • weightedOrd ![c, d] f := by
    rw [h4, weightedOrd_mul_eq, weightedOrd_C_of_ne_zero _ (by norm_num), zero_add,
      weightedOrd_pow_eq, weightedOrd_baseLift]
  have hB : weightedOrd ![a, b, c, d] (27 * baseLift g ^ 2 : MvPolynomial (Fin 4) ℚ) =
      (2 : ℕ) • weightedOrd ![c, d] g := by
    rw [h27, weightedOrd_mul_eq, weightedOrd_C_of_ne_zero _ (by norm_num), zero_add,
      weightedOrd_pow_eq, weightedOrd_baseLift]
  have hne' : weightedOrd ![a, b, c, d] (4 * baseLift f ^ 3 : MvPolynomial (Fin 4) ℚ) ≠
      weightedOrd ![a, b, c, d] (27 * baseLift g ^ 2 : MvPolynomial (Fin 4) ℚ) := by
    rw [hA, hB]; exact hne
  rw [hbl, weightedOrd_add_eq_of_ne _ hne', hA, hB]

end FNeZero

/-! ## 4. Explicit `f ≠ 0` families

Each family `X` consists of base polynomials `fX`, `gX` in `ℚ[v, t]` and the model
`y² = x³ + fX·x + gX`, with exact weighted orders (`weightedOrd_fXBase`,
`weightedOrd_gXBase`, `weightedOrd_P_X`, `weightedOrd_Δ_X`), an exhaustive `delta`-lct
lower bound valid for all positive weights (`cy3_fne0_X_ratio_ge`), and a weight attaining
it (`cy3_fne0_X_sharp`). -/

section FamilyF1

/-- F1 coefficient `f = v² + t³` (`lct = 1/2 + 1/3 = 5/6`; the `4f³` branch). -/
noncomputable def fF1Base : MvPolynomial (Fin 2) ℚ := X 0 ^ 2 + X 1 ^ 3

/-- F1 coefficient `g = v³⁰ + t³⁰` (order `30·min(c,d)`, always beating `(3/2)·min(2c,3d)`,
so `27g²` never competes with `4f³`). -/
noncomputable def gF1Base : MvPolynomial (Fin 2) ℚ := X 0 ^ 30 + X 1 ^ 30

theorem weightedOrd_fF1Base (c d : ℕ) :
    weightedOrd ![c, d] fF1Base = ((min (2 * c) (3 * d) : ℕ) : ℕ∞) := by
  have hdisj := disjoint_support_X_pow_aux (by decide : (0 : Fin 2) ≠ 1) (m := 2) (n := 3)
    (by decide)
  rw [fF1Base, weightedOrd_add_of_disjoint_support _ hdisj,
      X_pow_eq_monomial, X_pow_eq_monomial,
      weightedOrd_monomial_of_ne_zero _ _ one_ne_zero,
      weightedOrd_monomial_of_ne_zero _ _ one_ne_zero]
  have h0 : Finsupp.weight ![c, d] (Finsupp.single (0 : Fin 2) 2) = 2 * c := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
    simp [smul_eq_mul]
  have h1 : Finsupp.weight ![c, d] (Finsupp.single (1 : Fin 2) 3) = 3 * d := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
    simp [smul_eq_mul]
  rw [h0, h1]
  norm_cast

theorem weightedOrd_gF1Base (c d : ℕ) :
    weightedOrd ![c, d] gF1Base = ((min (30 * c) (30 * d) : ℕ) : ℕ∞) := by
  have hdisj := disjoint_support_X_pow_aux (by decide : (0 : Fin 2) ≠ 1) (m := 30) (n := 30)
    (by decide)
  rw [gF1Base, weightedOrd_add_of_disjoint_support _ hdisj,
      X_pow_eq_monomial, X_pow_eq_monomial,
      weightedOrd_monomial_of_ne_zero _ _ one_ne_zero,
      weightedOrd_monomial_of_ne_zero _ _ one_ne_zero]
  have h0 : Finsupp.weight ![c, d] (Finsupp.single (0 : Fin 2) 30) = 30 * c := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
    simp [smul_eq_mul]
  have h1 : Finsupp.weight ![c, d] (Finsupp.single (1 : Fin 2) 30) = 30 * d := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
    simp [smul_eq_mul]
  rw [h0, h1]
  exact (cast_min_nat (30 * c) (30 * d)).symm

/-- Exact `![a, b, c, d]`-weighted order of the F1 Weierstrass equation. -/
theorem weightedOrd_P_F1 (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] (weierstrassTotalEq fF1Base gF1Base) =
      ((min (min (min (2 * b) (3 * a)) (min (2 * c) (3 * d) + a))
        (min (30 * c) (30 * d)) : ℕ) : ℕ∞) := by
  rw [weightedOrd_weierstrassTotalEq_eq_min, weightedOrd_fF1Base, weightedOrd_gF1Base]
  norm_cast

/-- Exact `![a, b, c, d]`-weighted order of the F1 discriminant
`Δ = 4(v² + t³)³ + 27(v³⁰ + t³⁰)²`: there is no cancellation, and `4f³` dominates. -/
theorem weightedOrd_Δ_F1 (a b c d : ℕ) (hc : 0 < c) (hd : 0 < d) :
    weightedOrd ![a, b, c, d] (baseLift (weierstrassDiscriminant fF1Base gF1Base)) =
      ((3 * min (2 * c) (3 * d) : ℕ) : ℕ∞) := by
  have hf := weightedOrd_fF1Base c d
  have hg := weightedOrd_gF1Base c d
  have h3 : (3 : ℕ) • ((min (2 * c) (3 * d) : ℕ) : ℕ∞) =
      ((3 * min (2 * c) (3 * d) : ℕ) : ℕ∞) := by
    simp only [nsmul_eq_mul]; norm_cast
  have h2 : (2 : ℕ) • ((min (30 * c) (30 * d) : ℕ) : ℕ∞) =
      ((2 * min (30 * c) (30 * d) : ℕ) : ℕ∞) := by
    simp only [nsmul_eq_mul]; norm_cast
  have hlt : 3 * min (2 * c) (3 * d) < 2 * min (30 * c) (30 * d) := by
    rcases le_total c d with h | h
    · have h2' : 2 * c ≤ 3 * d := by omega
      have h3' : 30 * c ≤ 30 * d := by omega
      rw [min_eq_left h2', min_eq_left h3']
      omega
    · have h3' : 30 * d ≤ 30 * c := by omega
      have h4 : min (2 * c) (3 * d) ≤ 3 * d := min_le_right _ _
      rw [min_eq_right h3']
      omega
  have hne : (3 : ℕ) • weightedOrd ![c, d] fF1Base ≠ (2 : ℕ) • weightedOrd ![c, d] gF1Base := by
    rw [hf, hg, h3, h2]
    intro hcontra
    have hc' := congrArg ENat.toNat hcontra
    rw [ENat.toNat_natCast, ENat.toNat_natCast] at hc'
    omega
  rw [weightedOrd_disc_min_of_ne a b c d hne, hf, hg, h3, h2]
  exact min_eq_left (by exact_mod_cast le_of_lt hlt)

/-- **F1 exhaustive `delta`-lct lower bound: `aE / ord_w(Δ) ≥ 7/36`.**  For every weight
`(a, b, c, d)` with `c, d > 0` whose log discrepancy is at least `1`, the ratio of
`a(E_w, X)` to `ord_w(Δ)` is at least `7/36 = (1/3)(lct(f) − 1/4)` with
`lct(v² + t³) = 5/6`. -/
theorem cy3_fne0_F1_ratio_ge (a b c d : ℕ) (hc : 0 < c) (hd : 0 < d)
    (hcanon : 1 ≤ (a + b + c + d) -
      (weightedOrd ![a, b, c, d] (weierstrassTotalEq fF1Base gF1Base)).toNat) :
    (7 / 36 : ℚ) ≤
      (((a + b + c + d) -
        (weightedOrd ![a, b, c, d] (weierstrassTotalEq fF1Base gF1Base)).toNat : ℕ) : ℚ) /
      (((weightedOrd ![a, b, c, d]
        (baseLift (weierstrassDiscriminant fF1Base gF1Base))).toNat : ℕ) : ℚ) := by
  rw [weightedOrd_P_F1, ENat.toNat_natCast] at hcanon ⊢
  rw [weightedOrd_Δ_F1 a b c d hc hd, ENat.toNat_natCast]
  set M : ℕ := min (2 * c) (3 * d) with hMdef
  set mg : ℕ := min (30 * c) (30 * d) with hmgdef
  set L : ℕ := min (min (min (2 * b) (3 * a)) (M + a)) mg with hLdef
  have hL1 : L ≤ 2 * b := by
    rw [hLdef]; exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hL2 : L ≤ 3 * a := by
    rw [hLdef]; exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hL3 : L ≤ M + a := by rw [hLdef]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hM2c : M ≤ 2 * c := by rw [hMdef]; exact min_le_left _ _
  have hM3d : M ≤ 3 * d := by rw [hMdef]; exact min_le_right _ _
  have hLle : L ≤ a + b + c + d := by omega
  have hkey : 4 * ((a + b + c + d) - L) + M ≥ 4 * (c + d) := by omega
  have hMsum : 6 * (c + d) ≥ 5 * M := by omega
  have hfin : 12 * ((a + b + c + d) - L) ≥ 7 * M := by omega
  have hMpos : 0 < M := by
    rw [hMdef]
    rcases le_total (2 * c) (3 * d) with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega
  have h3pos : (0 : ℚ) < 3 * (M : ℚ) := by
    have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hMpos
    linarith
  have h3M : ((3 * M : ℕ) : ℚ) = 3 * (M : ℚ) := by push_cast; ring
  rw [h3M, le_div_iff₀ h3pos]
  have hfinq : 7 * (M : ℚ) ≤ 12 * (((a + b + c + d) - L : ℕ) : ℚ) := by exact_mod_cast hfin
  linarith

/-- **F1 sharpness**: at `w = (6, 9, 6, 4)` the F1 model has `ord_w(P) = 18`,
`ord_w(Δ) = 36`, `a(E_w, X) = (6 + 9 + 6 + 4) − 18 = 7`, and the ratio is exactly `7/36`. -/
theorem cy3_fne0_F1_sharp :
    let w : Fin 4 → ℕ := ![6, 9, 6, 4]
    weightedOrd w (weierstrassTotalEq fF1Base gF1Base) = (18 : ℕ∞) ∧
    weightedOrd w (baseLift (weierstrassDiscriminant fF1Base gF1Base)) = (36 : ℕ∞) ∧
    (∑ i : Fin 4, w i) - (weightedOrd w (weierstrassTotalEq fF1Base gF1Base)).toNat = 7 ∧
    (((∑ i : Fin 4, w i) -
        (weightedOrd w (weierstrassTotalEq fF1Base gF1Base)).toNat : ℕ) : ℚ) /
      (((weightedOrd w (baseLift (weierstrassDiscriminant fF1Base gF1Base))).toNat : ℕ) : ℚ) =
      7 / 36 := by
  intro w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [weightedOrd_P_F1]; norm_num
  · rw [weightedOrd_Δ_F1 6 9 6 4 (by norm_num) (by norm_num)]; norm_num
  · rw [weightedOrd_P_F1]; norm_num [w, Fin.sum_univ_four]
  · rw [weightedOrd_P_F1, weightedOrd_Δ_F1 6 9 6 4 (by norm_num) (by norm_num)]
    norm_num [w, Fin.sum_univ_four]

end FamilyF1

section FamilyF2

/-- F2 coefficient `f = v³ t³` (order `3(c + d)`, always beating `(3/2)·min(4c, 7d)`, so
`27g²` dominates). -/
noncomputable def fF2Base : MvPolynomial (Fin 2) ℚ := X 0 ^ 3 * X 1 ^ 3

/-- F2 coefficient `g = v⁴ + t⁷` (`lct = 1/4 + 1/7 = 11/28`; the `27g²` branch). -/
noncomputable def gF2Base : MvPolynomial (Fin 2) ℚ := X 0 ^ 4 + X 1 ^ 7

theorem weightedOrd_fF2Base (c d : ℕ) :
    weightedOrd ![c, d] fF2Base = ((3 * c + 3 * d : ℕ) : ℕ∞) := by
  rw [fF2Base, weightedOrd_mul_eq, weightedOrd_pow_eq, weightedOrd_pow_eq,
    weightedOrd_X, weightedOrd_X]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, nsmul_eq_mul]
  norm_cast

theorem weightedOrd_gF2Base (c d : ℕ) :
    weightedOrd ![c, d] gF2Base = ((min (4 * c) (7 * d) : ℕ) : ℕ∞) := by
  have hdisj := disjoint_support_X_pow_aux (by decide : (0 : Fin 2) ≠ 1) (m := 4) (n := 7)
    (by decide)
  rw [gF2Base, weightedOrd_add_of_disjoint_support _ hdisj,
      X_pow_eq_monomial, X_pow_eq_monomial,
      weightedOrd_monomial_of_ne_zero _ _ one_ne_zero,
      weightedOrd_monomial_of_ne_zero _ _ one_ne_zero]
  have h0 : Finsupp.weight ![c, d] (Finsupp.single (0 : Fin 2) 4) = 4 * c := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
    simp [smul_eq_mul]
  have h1 : Finsupp.weight ![c, d] (Finsupp.single (1 : Fin 2) 7) = 7 * d := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
    simp [smul_eq_mul]
  rw [h0, h1]
  norm_cast

/-- Exact `![a, b, c, d]`-weighted order of the F2 Weierstrass equation. -/
theorem weightedOrd_P_F2 (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] (weierstrassTotalEq fF2Base gF2Base) =
      ((min (min (min (2 * b) (3 * a)) (3 * c + 3 * d + a))
        (min (4 * c) (7 * d)) : ℕ) : ℕ∞) := by
  rw [weightedOrd_weierstrassTotalEq_eq_min, weightedOrd_fF2Base, weightedOrd_gF2Base]
  norm_cast

/-- Exact `![a, b, c, d]`-weighted order of the F2 discriminant
`Δ = 4(v³t³)³ + 27(v⁴ + t⁷)²`: there is no cancellation, and `27g²` dominates. -/
theorem weightedOrd_Δ_F2 (a b c d : ℕ) (hc : 0 < c) (hd : 0 < d) :
    weightedOrd ![a, b, c, d] (baseLift (weierstrassDiscriminant fF2Base gF2Base)) =
      ((2 * min (4 * c) (7 * d) : ℕ) : ℕ∞) := by
  have hf := weightedOrd_fF2Base c d
  have hg := weightedOrd_gF2Base c d
  have h3 : (3 : ℕ) • ((3 * c + 3 * d : ℕ) : ℕ∞) =
      ((3 * (3 * c + 3 * d) : ℕ) : ℕ∞) := by
    simp only [nsmul_eq_mul]; norm_cast
  have h2 : (2 : ℕ) • ((min (4 * c) (7 * d) : ℕ) : ℕ∞) =
      ((2 * min (4 * c) (7 * d) : ℕ) : ℕ∞) := by
    simp only [nsmul_eq_mul]; norm_cast
  have hlt : 2 * min (4 * c) (7 * d) < 3 * (3 * c + 3 * d) := by
    rcases le_total c d with h | h
    · have h1' : 4 * c ≤ 7 * d := by omega
      rw [min_eq_left h1']
      omega
    · have h1' : min (4 * c) (7 * d) ≤ 7 * d := min_le_right _ _
      omega
  have hne : (3 : ℕ) • weightedOrd ![c, d] fF2Base ≠ (2 : ℕ) • weightedOrd ![c, d] gF2Base := by
    rw [hf, hg, h3, h2]
    intro hcontra
    have hc' := congrArg ENat.toNat hcontra
    rw [ENat.toNat_natCast, ENat.toNat_natCast] at hc'
    omega
  rw [weightedOrd_disc_min_of_ne a b c d hne, hf, hg, h3, h2]
  exact min_eq_right (by exact_mod_cast le_of_lt hlt)

/-- **F2 exhaustive `delta`-lct lower bound: `aE / ord_w(Δ) ≥ 19/168`.**  For every weight
`(a, b, c, d)` with `c, d > 0` whose log discrepancy is at least `1`, the ratio of
`a(E_w, X)` to `ord_w(Δ)` is at least `19/168 = (1/2)(lct(g) − 1/6)` with
`lct(v⁴ + t⁷) = 11/28` (deduced from `weight_bound_pair 4 7`). -/
theorem cy3_fne0_F2_ratio_ge (a b c d : ℕ) (hc : 0 < c) (hd : 0 < d)
    (hcanon : 1 ≤ (a + b + c + d) -
      (weightedOrd ![a, b, c, d] (weierstrassTotalEq fF2Base gF2Base)).toNat) :
    (19 / 168 : ℚ) ≤
      (((a + b + c + d) -
        (weightedOrd ![a, b, c, d] (weierstrassTotalEq fF2Base gF2Base)).toNat : ℕ) : ℚ) /
      (((weightedOrd ![a, b, c, d]
        (baseLift (weierstrassDiscriminant fF2Base gF2Base))).toNat : ℕ) : ℚ) := by
  rw [weightedOrd_P_F2, ENat.toNat_natCast] at hcanon ⊢
  rw [weightedOrd_Δ_F2 a b c d hc hd, ENat.toNat_natCast]
  set mg : ℕ := min (4 * c) (7 * d) with hmgdef
  set L : ℕ := min (min (min (2 * b) (3 * a)) (3 * c + 3 * d + a)) mg with hLdef
  have hLle : L ≤ min (min (2 * b) (3 * a)) mg := by
    refine le_min ?_ ?_
    · rw [hLdef]; exact le_trans (min_le_left _ _) (min_le_left _ _)
    · rw [hLdef]; exact min_le_right _ _
  have hcanon' : 1 ≤ a + b + c + d - min (min (2 * b) (3 * a)) mg := by omega
  have hpair := weight_bound_pair 4 7 a b c d mg (by rw [hmgdef]; exact min_le_left _ _)
    (by rw [hmgdef]; exact min_le_right _ _) hcanon'
  have h38 : 6 * (4 + 7) - 4 * 7 = 38 := by norm_num
  have h168 : 6 * 4 * 7 = 168 := by norm_num
  rw [h38, h168] at hpair
  have hsub : (a + b + c + d) - min (min (2 * b) (3 * a)) mg ≤
      (a + b + c + d) - L := by omega
  have hfin : 38 * mg ≤ 168 * ((a + b + c + d) - L) := by omega
  have hmgpos : 0 < mg := by
    rw [hmgdef]
    rcases le_total (4 * c) (7 * d) with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega
  have h2pos : (0 : ℚ) < 2 * (mg : ℚ) := by
    have hq : (0 : ℚ) < (mg : ℚ) := by exact_mod_cast hmgpos
    linarith
  have h2mg : ((2 * mg : ℕ) : ℚ) = 2 * (mg : ℚ) := by push_cast; ring
  rw [h2mg, le_div_iff₀ h2pos]
  have hfinq : 38 * (mg : ℚ) ≤ 168 * (((a + b + c + d) - L : ℕ) : ℚ) := by exact_mod_cast hfin
  linarith

/-- **F2 sharpness**: at `w = (28, 42, 21, 12)` the F2 model has `ord_w(P) = 84`,
`ord_w(Δ) = 168`, `a(E_w, X) = (28 + 42 + 21 + 12) − 84 = 19`, and the ratio is exactly
`19/168`. -/
theorem cy3_fne0_F2_sharp :
    let w : Fin 4 → ℕ := ![28, 42, 21, 12]
    weightedOrd w (weierstrassTotalEq fF2Base gF2Base) = (84 : ℕ∞) ∧
    weightedOrd w (baseLift (weierstrassDiscriminant fF2Base gF2Base)) = (168 : ℕ∞) ∧
    (∑ i : Fin 4, w i) - (weightedOrd w (weierstrassTotalEq fF2Base gF2Base)).toNat = 19 ∧
    (((∑ i : Fin 4, w i) -
        (weightedOrd w (weierstrassTotalEq fF2Base gF2Base)).toNat : ℕ) : ℚ) /
      (((weightedOrd w (baseLift (weierstrassDiscriminant fF2Base gF2Base))).toNat : ℕ) : ℚ) =
      19 / 168 := by
  intro w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [weightedOrd_P_F2]; norm_num
  · rw [weightedOrd_Δ_F2 28 42 21 12 (by norm_num) (by norm_num)]; norm_num
  · rw [weightedOrd_P_F2]; norm_num [w, Fin.sum_univ_four]
  · rw [weightedOrd_P_F2, weightedOrd_Δ_F2 28 42 21 12 (by norm_num) (by norm_num)]
    norm_num [w, Fin.sum_univ_four]

end FamilyF2

section FamilyF3

/-- F3 coefficient `f = v⁵ + t¹⁹` (`lct = 1/5 + 1/19 = 24/95`; the extremal `4f³` branch). -/
noncomputable def fF3Base : MvPolynomial (Fin 2) ℚ := X 0 ^ 5 + X 1 ^ 19

/-- F3 coefficient `g = v⁵⁰ + t⁵⁰` (order `50·min(c,d)`, always beating `
(3/2)·min(5c, 19d)`). -/
noncomputable def gF3Base : MvPolynomial (Fin 2) ℚ := X 0 ^ 50 + X 1 ^ 50

theorem weightedOrd_fF3Base (c d : ℕ) :
    weightedOrd ![c, d] fF3Base = ((min (5 * c) (19 * d) : ℕ) : ℕ∞) := by
  have hdisj := disjoint_support_X_pow_aux (by decide : (0 : Fin 2) ≠ 1) (m := 5) (n := 19)
    (by decide)
  rw [fF3Base, weightedOrd_add_of_disjoint_support _ hdisj,
      X_pow_eq_monomial, X_pow_eq_monomial,
      weightedOrd_monomial_of_ne_zero _ _ one_ne_zero,
      weightedOrd_monomial_of_ne_zero _ _ one_ne_zero]
  have h0 : Finsupp.weight ![c, d] (Finsupp.single (0 : Fin 2) 5) = 5 * c := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
    simp [smul_eq_mul]
  have h1 : Finsupp.weight ![c, d] (Finsupp.single (1 : Fin 2) 19) = 19 * d := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
    simp [smul_eq_mul]
  rw [h0, h1]
  norm_cast

theorem weightedOrd_gF3Base (c d : ℕ) :
    weightedOrd ![c, d] gF3Base = ((min (50 * c) (50 * d) : ℕ) : ℕ∞) := by
  have hdisj := disjoint_support_X_pow_aux (by decide : (0 : Fin 2) ≠ 1) (m := 50) (n := 50)
    (by decide)
  rw [gF3Base, weightedOrd_add_of_disjoint_support _ hdisj,
      X_pow_eq_monomial, X_pow_eq_monomial,
      weightedOrd_monomial_of_ne_zero _ _ one_ne_zero,
      weightedOrd_monomial_of_ne_zero _ _ one_ne_zero]
  have h0 : Finsupp.weight ![c, d] (Finsupp.single (0 : Fin 2) 50) = 50 * c := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
    simp [smul_eq_mul]
  have h1 : Finsupp.weight ![c, d] (Finsupp.single (1 : Fin 2) 50) = 50 * d := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
    simp [smul_eq_mul]
  rw [h0, h1]
  exact (cast_min_nat (50 * c) (50 * d)).symm

/-- Exact `![a, b, c, d]`-weighted order of the F3 Weierstrass equation. -/
theorem weightedOrd_P_F3 (a b c d : ℕ) :
    weightedOrd ![a, b, c, d] (weierstrassTotalEq fF3Base gF3Base) =
      ((min (min (min (2 * b) (3 * a)) (min (5 * c) (19 * d) + a))
        (min (50 * c) (50 * d)) : ℕ) : ℕ∞) := by
  rw [weightedOrd_weierstrassTotalEq_eq_min, weightedOrd_fF3Base, weightedOrd_gF3Base]
  norm_cast

/-- Exact `![a, b, c, d]`-weighted order of the F3 discriminant: no cancellation, and
`4f³` dominates. -/
theorem weightedOrd_Δ_F3 (a b c d : ℕ) (hc : 0 < c) (hd : 0 < d) :
    weightedOrd ![a, b, c, d] (baseLift (weierstrassDiscriminant fF3Base gF3Base)) =
      ((3 * min (5 * c) (19 * d) : ℕ) : ℕ∞) := by
  have hf := weightedOrd_fF3Base c d
  have hg := weightedOrd_gF3Base c d
  have h3 : (3 : ℕ) • ((min (5 * c) (19 * d) : ℕ) : ℕ∞) =
      ((3 * min (5 * c) (19 * d) : ℕ) : ℕ∞) := by
    simp only [nsmul_eq_mul]; norm_cast
  have h2 : (2 : ℕ) • ((min (50 * c) (50 * d) : ℕ) : ℕ∞) =
      ((2 * min (50 * c) (50 * d) : ℕ) : ℕ∞) := by
    simp only [nsmul_eq_mul]; norm_cast
  have hlt : 3 * min (5 * c) (19 * d) < 2 * min (50 * c) (50 * d) := by
    rcases le_total c d with h | h
    · have h1' : 5 * c ≤ 19 * d := by omega
      have h2' : 50 * c ≤ 50 * d := by omega
      rw [min_eq_left h1', min_eq_left h2']
      omega
    · have h1' : min (5 * c) (19 * d) ≤ 19 * d := min_le_right _ _
      have h2' : 50 * d ≤ 50 * c := by omega
      rw [min_eq_right h2']
      omega
  have hne : (3 : ℕ) • weightedOrd ![c, d] fF3Base ≠ (2 : ℕ) • weightedOrd ![c, d] gF3Base := by
    rw [hf, hg, h3, h2]
    intro hcontra
    have hc' := congrArg ENat.toNat hcontra
    rw [ENat.toNat_natCast, ENat.toNat_natCast] at hc'
    omega
  rw [weightedOrd_disc_min_of_ne a b c d hne, hf, hg, h3, h2]
  exact min_eq_left (by exact_mod_cast le_of_lt hlt)

/-- **F3 exhaustive `delta`-lct lower bound: `aE / ord_w(Δ) ≥ 1/1140`.**  For every weight
`(a, b, c, d)` with `c, d > 0` whose log discrepancy is at least `1`, the ratio of
`a(E_w, X)` to `ord_w(Δ)` is at least `1/1140 = (1/3)(lct(f) − 1/4)` with
`lct(v⁵ + t¹⁹) = 24/95`; this is the `1/1140` of §12.2. -/
theorem cy3_fne0_F3_ratio_ge (a b c d : ℕ) (hc : 0 < c) (hd : 0 < d)
    (hcanon : 1 ≤ (a + b + c + d) -
      (weightedOrd ![a, b, c, d] (weierstrassTotalEq fF3Base gF3Base)).toNat) :
    (1 / 1140 : ℚ) ≤
      (((a + b + c + d) -
        (weightedOrd ![a, b, c, d] (weierstrassTotalEq fF3Base gF3Base)).toNat : ℕ) : ℚ) /
      (((weightedOrd ![a, b, c, d]
        (baseLift (weierstrassDiscriminant fF3Base gF3Base))).toNat : ℕ) : ℚ) := by
  rw [weightedOrd_P_F3, ENat.toNat_natCast] at hcanon ⊢
  rw [weightedOrd_Δ_F3 a b c d hc hd, ENat.toNat_natCast]
  set M : ℕ := min (5 * c) (19 * d) with hMdef
  set mg := min (50 * c) (50 * d) with hmgdef
  set L : ℕ := min (min (min (2 * b) (3 * a)) (M + a)) mg with hLdef
  have hL1 : L ≤ 2 * b := by
    rw [hLdef]; exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hL2 : L ≤ 3 * a := by
    rw [hLdef]; exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hL3 : L ≤ M + a := by rw [hLdef]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hM5c : M ≤ 5 * c := by rw [hMdef]; exact min_le_left _ _
  have hM19d : M ≤ 19 * d := by rw [hMdef]; exact min_le_right _ _
  have hLle : L ≤ a + b + c + d := by omega
  have hkey : 4 * ((a + b + c + d) - L) + M ≥ 4 * (c + d) := by omega
  have h95 : 95 * (c + d) ≥ 24 * M := by omega
  have hfin : 380 * ((a + b + c + d) - L) ≥ M := by omega
  have hMpos : 0 < M := by
    rw [hMdef]
    rcases le_total (5 * c) (19 * d) with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega
  have h3pos : (0 : ℚ) < 3 * (M : ℚ) := by
    have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hMpos
    linarith
  have h3M : ((3 * M : ℕ) : ℚ) = 3 * (M : ℚ) := by push_cast; ring
  rw [h3M, le_div_iff₀ h3pos]
  have hfinq : (M : ℚ) ≤ 380 * (((a + b + c + d) - L : ℕ) : ℚ) := by exact_mod_cast hfin
  linarith

/-- **F3 sharpness**: at `w = (190, 285, 76, 20)` the F3 model has `ord_w(P) = 570`,
`ord_w(Δ) = 1140`, `a(E_w, X) = (190 + 285 + 76 + 20) − 570 = 1`, and the ratio is exactly
`1/1140`. -/
theorem cy3_fne0_F3_sharp :
    let w : Fin 4 → ℕ := ![190, 285, 76, 20]
    weightedOrd w (weierstrassTotalEq fF3Base gF3Base) = (570 : ℕ∞) ∧
    weightedOrd w (baseLift (weierstrassDiscriminant fF3Base gF3Base)) = (1140 : ℕ∞) ∧
    (∑ i : Fin 4, w i) - (weightedOrd w (weierstrassTotalEq fF3Base gF3Base)).toNat = 1 ∧
    (((∑ i : Fin 4, w i) -
        (weightedOrd w (weierstrassTotalEq fF3Base gF3Base)).toNat : ℕ) : ℚ) /
      (((weightedOrd w (baseLift (weierstrassDiscriminant fF3Base gF3Base))).toNat : ℕ) : ℚ) =
      1 / 1140 := by
  intro w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [weightedOrd_P_F3]; norm_num
  · rw [weightedOrd_Δ_F3 190 285 76 20 (by norm_num) (by norm_num)]; norm_num
  · rw [weightedOrd_P_F3]; norm_num [w, Fin.sum_univ_four]
  · rw [weightedOrd_P_F3, weightedOrd_Δ_F3 190 285 76 20 (by norm_num) (by norm_num)]
    norm_num [w, Fin.sum_univ_four]

/-- Elementary core for the `f`-side exhaustive inequality: for `u, v ≥ 1` with `u·v ≤ 15`,
`24·u·v + u + v ≤ 376`. -/
private theorem f_edge_core (u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) (huv : u * v ≤ 15) :
    24 * (u * v) + u + v ≤ 376 := by
  obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, (Nat.sub_add_cancel hu).symm⟩
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, (Nat.sub_add_cancel hv).symm⟩
  have hval : (u' + 1) * (v' + 1) ≤ 15 := huv
  have hexp : (u' + 1) * (v' + 1) = u' * v' + u' + v' + 1 := by ring
  have hsum : u' + 1 + (v' + 1) ≤ (u' + 1) * (v' + 1) + 1 := by
    rw [hexp]; omega
  omega

/-- **The exhaustive `f`-side Newton-edge inequality (`1/1140`).**  For every Newton edge
`(0, α)`–`(β, 0)` with `5 ≤ α`, `5 ≤ β` and non-vacuous `αβ < 4(α + β)` (i.e.
`4(a + b) − N ≥ 1`), the `f`-branch ratio obeys `(4(α + β) − αβ)/(12·αβ) ≥ 1/1140`, in the
division-free form `72·αβ ≤ 285·(α + β)`; equality holds at `(α, β) = (5, 19)` and
`(19, 5)`. -/
theorem newton_edge_f_1140_le (α β : ℕ) (hα : 5 ≤ α) (hβ : 5 ≤ β)
    (hnonvac : α * β < 4 * (α + β)) :
    72 * (α * β) ≤ 285 * (α + β) := by
  obtain ⟨u, rfl⟩ : ∃ u, α = u + 4 := ⟨α - 4, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, β = v + 4 := ⟨β - 4, by omega⟩
  have hu1 : 1 ≤ u := by omega
  have hv1 : 1 ≤ v := by omega
  have hprod : (u + 4) * (v + 4) = u * v + 4 * (u + v) + 16 := by ring
  have hsum : (u + 4) + (v + 4) = u + v + 8 := by ring
  have huv : u * v ≤ 15 := by
    have h := hnonvac
    rw [hprod, show 4 * ((u + 4) + (v + 4)) = 4 * (u + v + 8) by ring] at h
    omega
  have hcore := f_edge_core u v hu1 hv1 huv
  have hgoal : 72 * ((u + 4) * (v + 4)) = 72 * (u * v) + 288 * (u + v) + 1152 := by
    rw [hprod]; ring
  rw [hgoal, hsum]
  omega

end FamilyF3

end BirkarProblem6.StringTheory

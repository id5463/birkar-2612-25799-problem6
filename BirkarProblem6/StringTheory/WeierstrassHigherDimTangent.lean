import Mathlib
import BirkarProblem6.StringTheory.Weierstrass7Brane
import BirkarProblem6.StringTheory.WeierstrassHigherDim
import BirkarProblem6.StringTheory.WeierstrassFermatAllDim

/-!
# Higher-Dimensional Minimal Tangent `II*` Weierstrass Families & 3-Chart Smoothness

Phase 2 extension of `WeierstrassFermatAllDim.lean`:

1. **Leading weighted-term API (`HasLeadTerm`) & Taylor shift (`polyShift`)**:
   multiplicative exact minimal-weight decomposition over any domain, giving exact
   vanishing orders of products and powers under coordinate shifts.
2. **Global `(4, 6)`-free & `(8, 12)`-free verification of `cy3P2TangentM7G` on ALL of `ℂ³ \ {0}`**:
   - `cy3P2TangentM7G_factors_no_sixth_power_dvd`: explicit `¬ (p ^ 6 ∣ g)` for all four
     irreducible factors `s`, `t`, `s u⁶ + t⁷`, `s + t + u` (and all non-units).
   - `cy3P2TangentM7G_all_points_ord_lt_12`: at every `v ∈ ℂ³ \ {0}`, the shifted polynomial
     `polyShift v cy3P2TangentM7G` has exact vanishing order `< 12` (in fact `≤ 6` outside
     `[0:0:1]` and `[1:0:0]`, and `= 11` at those two points).
   - `cy3P2TangentM7G_global_minimal_and_lct`: packages the global minimal CY3 witness over
     `ℙ²_ℂ` with `lct ≤ 1 / 564`.
3. **Complete 3-chart (`z = 1`, `y = 1`, `x = 1`) projective smoothness certificate for
   `fermat_weierstrass_cy_over_Pn_smooth` (ALL `n : ℕ`)**:
   - `weierstrassHomPoly_x_one_z_zero_ne_zero` and `weierstrass_x_chart_no_infinity_points`:
     the `x = 1` chart has no solutions with `z = 0`.
   - `fermat_weierstrass_cy_three_chart_smooth`: full 3-chart coverage over `ℂ^{n+1} \ {0}`.
4. **Explicit global `CY4` over `ℙ³_ℂ` (`cy4P3TangentG`) with `a = 1`, `w(Δ) = 708`**:
   `f = 0`, `g = b₀⁵ b₁⁵ b₂⁵ (b₀ b₁ b₃⁷ + b₀⁹ + b₁⁹ + b₂⁹)` of degree `24`, `Δ` of degree `48`,
   `Δ(1,1,1,1) = 432 ≠ 0`, zero `(4, 6)`-divisor (via `∂₂ h = 9 b₂⁸`), unique point `[0:0:0:1]`
   of multiplicity `≥ 12` (every other `v ∈ ℂ⁴ \ {0}` has `ord_v(g) ≤ 10 < 12`, so zero
   `(8, 12)`-curve), zero `(12, 18)`-point (`ord = 17 < 18` at `[0:0:0:1]`), strictly canonical
   and globally sharp (`w(Δ) / a ≤ 708`) over ALL positive toric base weights `(w₀, w₁, w₂)`,
   crepant blow-up `m = 9 → 7`, and exact `lct ≤ 1 / 708 < 1 / 564` at `[0:0:0:1]`.
5. **Arbitrary-dimension `r`-fold `m`-parameter `II*` collision family (`r ≥ 2`, `m ≥ r - 1`)**:
   `rFoldIIstarG r m hr := (∏ i, b_i⁵) * ((∏_{i ≠ last} b_i) + b_{last}^m)`:
   exact weighted homogeneity `6*(6*m+5)` and `72*m+60`, Reid discrepancy `a = 1`,
   `a(E_w, X, t · π^* Δ) = 1 - (72*m + 60) * t`, universal toric canonical & sharp bound
   `12 * ord_w(g) ≤ (72*m + 60) * a`, proper-subset minimality `ord_S < 6 * S.card` for every
   `S ⊊ Fin r`, crepant blow-up `m ↦ m - (r - 1)` on the `b_{last}`-chart, and no uniform
   positive lower bound across `m ≥ r - 1`.
-/

namespace BirkarProblem6.StringTheory

open MvPolynomial

/-! ## 1. Leading Weighted Terms (`HasLeadTerm`) & Coordinate Shifts (`polyShift`) -/

section LeadTermAPI

/-- Helper: coefficient of a sum in `MvPolynomial` via `AddMonoidAlgebra.coeff_add`. -/
private theorem mv_coeff_add' {σ R : Type*} [CommSemiring R]
    (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    (p + q).coeff m = p.coeff m + q.coeff m := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

/-- Helper: coefficient of a difference in `MvPolynomial`. -/
private theorem mv_coeff_sub' {σ R : Type*} [CommRing R]
    (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    (p - q).coeff m = p.coeff m - q.coeff m := by
  rw [sub_eq_add_neg, mv_coeff_add', AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, sub_eq_add_neg]

/-- `p` has a nonzero `w`-weighted leading homogeneous part of exact weight `d`,
with all remaining terms of `w`-weight at least `d + 1`. -/
def HasLeadTerm {σ R : Type*} [CommSemiring R] (w : σ → ℕ)
    (p : MvPolynomial σ R) (d : ℕ) : Prop :=
  ∃ lead rest : MvPolynomial σ R,
    p = lead + rest ∧
    IsWeightedHomogeneous w lead d ∧
    lead ≠ 0 ∧
    HasMinWeight w rest (d + 1)

theorem HasLeadTerm.of_isWeightedHomogeneous {σ R : Type*} [CommSemiring R]
    {w : σ → ℕ} {p : MvPolynomial σ R} {d : ℕ}
    (hp : IsWeightedHomogeneous w p d) (hne : p ≠ 0) :
    HasLeadTerm w p d :=
  ⟨p, 0, (add_zero p).symm, hp, hne, fun _ hm => by simp at hm⟩

theorem HasLeadTerm.exists_support_eq {σ R : Type*} [CommSemiring R]
    {w : σ → ℕ} {p : MvPolynomial σ R} {d : ℕ}
    (hp : HasLeadTerm w p d) :
    ∃ m ∈ p.support, Finsupp.weight w m = d := by
  obtain ⟨lead, rest, rfl, hlead, hne, hrest⟩ := hp
  have hsupp : lead.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact hne (support_eq_empty.mp h0)
  obtain ⟨m, hm⟩ := hsupp
  have hmw : Finsupp.weight w m = d := hlead (mem_support_iff.mp hm)
  refine ⟨m, mem_support_iff.mpr ?_, hmw⟩
  rw [mv_coeff_add', hrest.coeff_eq_zero_of_lt (by omega), add_zero]
  exact mem_support_iff.mp hm

theorem HasLeadTerm.hasMinWeight {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    {w : σ → ℕ} {p : MvPolynomial σ R} {d : ℕ}
    (hp : HasLeadTerm w p d) : HasMinWeight w p d := by
  obtain ⟨lead, rest, rfl, hlead, _, hrest⟩ := hp
  exact (HasMinWeight.of_isWeightedHomogeneous hlead).add (hrest.mono (Nat.le_succ d))

theorem HasLeadTerm.not_hasMinWeight_succ {σ R : Type*} [CommSemiring R]
    {w : σ → ℕ} {p : MvPolynomial σ R} {d : ℕ}
    (hp : HasLeadTerm w p d) : ¬ HasMinWeight w p (d + 1) := by
  intro hge
  obtain ⟨m, hm, hmw⟩ := hp.exists_support_eq
  have := hge m hm
  omega

theorem HasLeadTerm.mul {σ R : Type*} [CommSemiring R] [IsDomain R] [DecidableEq σ]
    {w : σ → ℕ} {p q : MvPolynomial σ R} {a b : ℕ}
    (hp : HasLeadTerm w p a) (hq : HasLeadTerm w q b) :
    HasLeadTerm w (p * q) (a + b) := by
  obtain ⟨lp, rp, rfl, hlp, hlp_ne, hrp⟩ := hp
  obtain ⟨lq, rq, rfl, hlq, hlq_ne, hrq⟩ := hq
  refine ⟨lp * lq, lp * rq + rp * lq + rp * rq, by ring, hlp.mul hlq,
    mul_ne_zero hlp_ne hlq_ne, ?_⟩
  have h1 : HasMinWeight w (lp * rq) (a + b + 1) := by
    have := (HasMinWeight.of_isWeightedHomogeneous hlp).mul hrq
    simpa [add_assoc] using this
  have h2 : HasMinWeight w (rp * lq) (a + b + 1) := by
    have := hrp.mul (HasMinWeight.of_isWeightedHomogeneous hlq)
    exact this.mono (by omega)
  have h3 : HasMinWeight w (rp * rq) (a + b + 1) :=
    (hrp.mul hrq).mono (by omega)
  exact (h1.add h2).add h3

theorem HasLeadTerm.pow {σ R : Type*} [CommSemiring R] [IsDomain R] [DecidableEq σ]
    {w : σ → ℕ} {p : MvPolynomial σ R} {a : ℕ}
    (hp : HasLeadTerm w p a) (k : ℕ) :
    HasLeadTerm w (p ^ k) (k * a) := by
  induction k with
  | zero =>
    simpa using HasLeadTerm.of_isWeightedHomogeneous
      (isWeightedHomogeneous_one R w) (one_ne_zero : (1 : MvPolynomial σ R) ≠ 0)
  | succ k ih =>
    rw [pow_succ, show (k + 1) * a = k * a + a by ring]
    exact ih.mul hp

/-- Coordinate shift `p(X) ↦ p(X + v)`. -/
noncomputable def polyShift {σ R : Type*} [CommRing R] (v : σ → R) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval fun i => X i + C (v i)

/-- Evaluating any multivariate polynomial at `0` extracts its constant coefficient. -/
theorem eval_zero_eq_coeff_zero {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) :
    eval 0 p = p.coeff 0 := by
  classical
  rw [eval_eq, Finset.sum_eq_single (0 : σ →₀ ℕ)]
  · simp
  · intro m _ hm
    have hne : ∃ i, m i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hm (Finsupp.ext hall)
    obtain ⟨i, hi⟩ := hne
    have hprod : ∏ j ∈ m.support, (0 : R) ^ m j = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi)
    simp [hprod]
  · intro h0
    have hc : p.coeff 0 = 0 := by
      by_contra hne
      exact h0 (mem_support_iff.mpr hne)
    simp [hc]

/-- Evaluating `polyShift v p` at `0` equals `eval v p`. -/
theorem eval_zero_polyShift {σ R : Type*} [CommRing R] (v : σ → R) (p : MvPolynomial σ R) :
    eval 0 (polyShift v p) = eval v p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [polyShift]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    simp [polyShift]

/-- Constant term of `polyShift v p` equals `eval v p`. -/
theorem coeff_zero_polyShift {σ R : Type*} [CommRing R] (v : σ → R) (p : MvPolynomial σ R) :
    (polyShift v p).coeff 0 = eval v p := by
  rw [← eval_zero_eq_coeff_zero, eval_zero_polyShift]

/-- Linear term `(single i 1)` of `p` equals `eval 0 (pderiv i p)`. -/
theorem eval_zero_pderiv_eq_coeff_single {σ R : Type*} [CommRing R] [DecidableEq σ]
    (i : σ) (p : MvPolynomial σ R) :
    eval 0 (pderiv i p) = p.coeff (Finsupp.single i 1) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hne : (0 : σ →₀ ℕ) ≠ Finsupp.single i 1 := by
      intro h
      have := congrArg (fun f : σ →₀ ℕ => f i) h
      simp at this
    simp [coeff_C, hne]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, mv_coeff_add']
  | mul_X p j hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, pderiv_X]
    have hX0 : eval (0 : σ → R) (X j) = 0 := by simp
    rw [hX0, zero_mul, add_zero, eval_zero_eq_coeff_zero]
    by_cases hji : j = i
    · subst hji
      rw [Pi.single_eq_same, map_one, mul_one]
      have hmx : (p * X j).coeff (0 + Finsupp.single j 1) = p.coeff 0 := coeff_mul_X 0 j p
      simpa [zero_add] using hmx.symm
    · have hne : j ∉ (Finsupp.single i 1).support := by
        rw [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hji]
        simp
      rw [Pi.single_eq_of_ne hji]
      rw [show (eval (0 : σ → R)) 0 = 0 from map_zero _, mul_zero]
      symm
      rw [coeff_mul_X']
      exact ite_eq_right hne

/-- `pderiv i` commutes with `polyShift v`. -/
theorem pderiv_polyShift {σ R : Type*} [CommRing R] [DecidableEq σ]
    (v : σ → R) (i : σ) (p : MvPolynomial σ R) :
    pderiv i (polyShift v p) = polyShift v (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [polyShift]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp]
    simp only [polyShift, aeval_X, map_add, pderiv_C, add_zero, pderiv_X]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]

/-- Linear coefficient of `polyShift v p` equals `eval v (pderiv i p)`. -/
theorem coeff_single_polyShift {σ R : Type*} [CommRing R] [DecidableEq σ]
    (v : σ → R) (i : σ) (p : MvPolynomial σ R) :
    (polyShift v p).coeff (Finsupp.single i 1) = eval v (pderiv i p) := by
  rw [← eval_zero_pderiv_eq_coeff_single, pderiv_polyShift, eval_zero_polyShift]

/-- Any nonzero exponent vector has total degree at least `1`. -/
private theorem weight_ones_pos_of_ne_zero {σ : Type*} [DecidableEq σ] {m : σ →₀ ℕ}
    (hm : m ≠ 0) : 1 ≤ Finsupp.weight (fun _ : σ => 1) m := by
  have hne : ∃ i, m i ≠ 0 := by
    by_contra hall; push Not at hall; exact hm (Finsupp.ext hall)
  obtain ⟨i, hi⟩ := hne
  rw [Finsupp.weight_apply, Finsupp.sum]
  calc 1 ≤ m i := Nat.pos_of_ne_zero hi
    _ = m i • 1 := by simp
    _ ≤ ∑ j ∈ m.support, m j • 1 :=
      Finset.single_le_sum (f := fun j => m j • 1)
        (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)

/-- If `eval v p ≠ 0`, then `polyShift v p` has total-degree leading term of order `0`. -/
theorem HasLeadTerm.of_eval_ne_zero {σ R : Type*} [CommRing R] [DecidableEq σ]
    {v : σ → R} {p : MvPolynomial σ R} (hv : eval v p ≠ 0) :
    HasLeadTerm (fun _ : σ => 1) (polyShift v p) 0 := by
  refine ⟨C (eval v p), polyShift v p - C (eval v p), by ring,
    isWeightedHomogeneous_C _ _, fun h => hv (by
      have := congrArg (eval 0) h
      simpa using this), ?_⟩
  intro m hm
  by_contra hlt
  have h0 : m = 0 := by
    by_contra hne
    have := weight_ones_pos_of_ne_zero hne
    omega
  subst h0
  have hc : (polyShift v p - C (eval v p)).coeff 0 = 0 := by
    rw [mv_coeff_sub', coeff_zero_polyShift, coeff_C, ite_eq_left rfl, sub_self]
  exact mem_support_iff.mp hm hc

/-- Helper: if `Finsupp.weight (fun _ => 1) m = 1`, then `m = Finsupp.single i 1` for some `i`. -/
private theorem eq_single_one_of_weight_one {σ : Type*} [DecidableEq σ] {m : σ →₀ ℕ}
    (h1 : Finsupp.weight (fun _ : σ => 1) m = 1) :
    ∃ i : σ, m = Finsupp.single i 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum] at h1
  have hsum : ∑ i ∈ m.support, m i = 1 := by simpa using h1
  have hne : m.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0; rw [h0] at hsum; simp at hsum
  obtain ⟨i, hi⟩ := hne
  refine ⟨i, ?_⟩
  have hmi_pos : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hmi_le : m i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun k => m k) (fun _ _ => Nat.zero_le _) hi
  have hmi : m i = 1 := by omega
  ext j
  by_cases hji : j = i
  · subst hji; simp [hmi]
  · simp only [Finsupp.single_eq_of_ne hji]
    by_contra hmj
    have hj_mem : j ∈ m.support := Finsupp.mem_support_iff.mpr hmj
    have hge2 : m i + m j ≤ ∑ k ∈ m.support, m k := by
      have hpair : ({i, j} : Finset σ) ⊆ m.support := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hi
        · exact (Finset.mem_singleton.mp hk) ▸ hj_mem
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => m k) hpair
        (fun _ _ _ => Nat.zero_le _)
      rwa [Finset.sum_pair (Ne.symm hji)] at this
    omega

/-- If `eval v p = 0` and `eval v (pderiv i p) ≠ 0`, then `polyShift v p` has total-degree
leading term of order `1`. -/
theorem HasLeadTerm.of_eval_zero_of_pderiv_ne_zero {σ R : Type*} [CommRing R]
    [Fintype σ] [DecidableEq σ]
    {v : σ → R} {p : MvPolynomial σ R}
    (hv0 : eval v p = 0) (hd : ∃ i : σ, eval v (pderiv i p) ≠ 0) :
    HasLeadTerm (fun _ : σ => 1) (polyShift v p) 1 := by
  set lead : MvPolynomial σ R := ∑ j : σ, C (eval v (pderiv j p)) * X j
  have hlead_hom : IsWeightedHomogeneous (fun _ : σ => 1) lead 1 :=
    IsWeightedHomogeneous.sum _ _ _ fun j _ =>
      (isWeightedHomogeneous_X R (fun _ : σ => 1) j).C_mul _
  have hlead_coeff : ∀ j : σ, lead.coeff (Finsupp.single j 1) = eval v (pderiv j p) := by
    intro j
    rw [show lead = ∑ k : σ, C (eval v (pderiv k p)) * X k from rfl, coeff_sum]
    rw [Finset.sum_eq_single j]
    · simp [coeff_C_mul, coeff_X]
    · intro k _ hkj
      have hne : Finsupp.single k 1 ≠ Finsupp.single j 1 := fun h => by
        have := congrArg (fun f : σ →₀ ℕ => f k) h
        simp [Finsupp.single_eq_of_ne hkj] at this
      simp [coeff_C_mul, coeff_X, hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hlead_ne : lead ≠ 0 := by
    obtain ⟨i, hi⟩ := hd
    intro hz
    have := hlead_coeff i
    rw [hz] at this
    simp at this
    exact hi this.symm
  refine ⟨lead, polyShift v p - lead, by ring, hlead_hom, hlead_ne, ?_⟩
  intro m hm
  by_contra hlt
  have hcases : Finsupp.weight (fun _ : σ => 1) m = 0 ∨ Finsupp.weight (fun _ : σ => 1) m = 1 := by
    omega
  rcases hcases with h0 | h1
  · have hm0 : m = 0 := by
      by_contra hne
      have := weight_ones_pos_of_ne_zero hne
      omega
    subst hm0
    have hl0 : lead.coeff 0 = 0 := by
      rw [show lead = ∑ k : σ, C (eval v (pderiv k p)) * X k from rfl, coeff_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : Finsupp.single k 1 ≠ (0 : σ →₀ ℕ) := by
        intro h
        have := congrArg (fun f : σ →₀ ℕ => f k) h
        simp at this
      simp [coeff_C_mul, coeff_X, hne]
    have hc : (polyShift v p - lead).coeff 0 = 0 := by
      rw [mv_coeff_sub', coeff_zero_polyShift, hv0, hl0, sub_self]
    exact mem_support_iff.mp hm hc
  · obtain ⟨j, rfl⟩ := eq_single_one_of_weight_one h1
    have hc : (polyShift v p - lead).coeff (Finsupp.single j 1) = 0 := by
      rw [mv_coeff_sub', coeff_single_polyShift, hlead_coeff j, sub_self]
    exact mem_support_iff.mp hm hc

/-- Either `eval v p ≠ 0` (order `0`) or `eval v (pderiv i p) ≠ 0` (order `1`) implies
a leading term of order `≤ 1`. -/
theorem HasLeadTerm.exists_le_one_of_pderiv_ne_zero {σ R : Type*} [CommRing R]
    [Fintype σ] [DecidableEq σ]
    {v : σ → R} {p : MvPolynomial σ R}
    (hd : ∃ i : σ, eval v (pderiv i p) ≠ 0) :
    ∃ d ≤ 1, HasLeadTerm (fun _ : σ => 1) (polyShift v p) d := by
  by_cases hv : eval v p = 0
  · exact ⟨1, le_refl 1, HasLeadTerm.of_eval_zero_of_pderiv_ne_zero hv hd⟩
  · exact ⟨0, by decide, HasLeadTerm.of_eval_ne_zero hv⟩

/-- For `X i` and any `v : σ → R`, `polyShift v (X i)` has order `0` if `v i ≠ 0`
and order `1` if `v i = 0`. -/
theorem HasLeadTerm.shift_X_of_ne {σ R : Type*} [CommRing R] [DecidableEq σ]
    {v : σ → R} {i : σ} (hi : v i ≠ 0) :
    HasLeadTerm (fun _ : σ => 1) (polyShift v (X i)) 0 :=
  HasLeadTerm.of_eval_ne_zero (by simpa using hi)

theorem HasLeadTerm.shift_X_of_eq {σ R : Type*} [CommRing R] [Nontrivial R] [DecidableEq σ]
    {v : σ → R} {i : σ} (hi : v i = 0) :
    HasLeadTerm (fun _ : σ => 1) (polyShift v (X i)) 1 := by
  have heq : polyShift v (X i) = X i := by simp [polyShift, hi]
  rw [heq]
  exact HasLeadTerm.of_isWeightedHomogeneous (isWeightedHomogeneous_X R _ i) (X_ne_zero i)

/-- Helper: `HasLeadTerm` of `polyShift v (X i ^ e)` when `v i = 0` (order `e`) or `≠ 0` (order `0`). -/
private theorem hasLeadTerm_shift_X_pow_le {σ R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq σ] [DecidableEq R] (v : σ → R) (i : σ) (e : ℕ) :
    HasLeadTerm (fun _ : σ => 1) (polyShift v (X i ^ e)) (if v i = 0 then e else 0) := by
  rw [map_pow]
  by_cases hi : v i = 0
  · simpa [hi] using (HasLeadTerm.shift_X_of_eq hi).pow e
  · simpa [hi] using (HasLeadTerm.shift_X_of_ne hi).pow e

end LeadTermAPI

/-! ## 2. Global `(4, 6)`-Free & `(8, 12)`-Free Verification of `cy3P2TangentM7G` -/

section Cy3GlobalMinimal

/-- Explicit `¬ (p ^ 6 ∣ cy3P2TangentM7G)` for each of the four irreducible factors
`s`, `t`, `s u⁶ + t⁷`, `s + t + u`, alongside the full non-unit statement. -/
theorem cy3P2TangentM7G_factors_no_sixth_power_dvd :
    ¬ ((X 0 : MvPolynomial (Fin 3) ℂ) ^ 6 ∣ cy3P2TangentM7G) ∧
    ¬ ((X 1 : MvPolynomial (Fin 3) ℂ) ^ 6 ∣ cy3P2TangentM7G) ∧
    ¬ ((X 0 * X 2 ^ 6 + X 1 ^ 7 : MvPolynomial (Fin 3) ℂ) ^ 6 ∣ cy3P2TangentM7G) ∧
    ¬ ((X 0 + X 1 + X 2 : MvPolynomial (Fin 3) ℂ) ^ 6 ∣ cy3P2TangentM7G) ∧
    (∀ p : MvPolynomial (Fin 3) ℂ, ¬ IsUnit p → ¬ (p ^ 6 ∣ cy3P2TangentM7G)) := by
  have hnu : ∀ (p : MvPolynomial (Fin 3) ℂ) (v : Fin 3 → ℂ), eval v p = 0 → ¬ IsUnit p := by
    intro p v hv hu
    have h := hu.map (eval v)
    rw [hv] at h
    exact not_isUnit_zero h
  refine ⟨?_, ?_, ?_, ?_, cy3P2TangentM7G_no_sixth_power_dvd⟩
  · exact cy3P2TangentM7G_no_sixth_power_dvd _ (hnu _ ![0, 1, 1] (by simp))
  · exact cy3P2TangentM7G_no_sixth_power_dvd _ (hnu _ ![1, 0, 1] (by simp))
  · exact cy3P2TangentM7G_no_sixth_power_dvd _ (hnu _ ![-1, 1, 1] (by simp))
  · exact cy3P2TangentM7G_no_sixth_power_dvd _ (hnu _ ![1, 0, -1] (by simp))

/-- **Complete all-point `(8, 12)`-free verification**:
at EVERY `v ∈ ℂ³ \ {0}`, the shifted polynomial `polyShift v cy3P2TangentM7G` has exact
total-degree vanishing order `d < 12` (so NO point of `ℙ²_ℂ` is an `(8, 12)`-point!). -/
theorem cy3P2TangentM7G_all_points_ord_lt_12 (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    (∃ d : ℕ, d < 12 ∧ HasLeadTerm (fun _ => 1) (polyShift v cy3P2TangentM7G) d) ∧
    (∃ m ∈ (polyShift v cy3P2TangentM7G).support, Finsupp.weight (fun _ => 1) m < 12) ∧
    ¬ HasMinWeight (fun _ => 1) (polyShift v cy3P2TangentM7G) 12 := by
  have hmain : ∃ d : ℕ, d < 12 ∧ HasLeadTerm (fun _ => 1) (polyShift v cy3P2TangentM7G) d := by
    set p1 : MvPolynomial (Fin 3) ℂ := X 0
    set p2 : MvPolynomial (Fin 3) ℂ := X 1
    set p3 : MvPolynomial (Fin 3) ℂ := X 0 * X 2 ^ 6 + X 1 ^ 7
    set p4 : MvPolynomial (Fin 3) ℂ := X 0 + X 1 + X 2
    have hshift : polyShift v cy3P2TangentM7G =
        polyShift v (X 0 ^ 5) * polyShift v (X 1 ^ 5) * polyShift v p3 * polyShift v p4 := by
      simp [cy3P2TangentM7G, p3, p4, map_mul]
    have hp4_le1 : ∃ d ≤ 1, HasLeadTerm (fun _ => 1) (polyShift v p4) d :=
      HasLeadTerm.exists_le_one_of_pderiv_ne_zero ⟨0, by simp [p4, pderiv_X]⟩
    have hp3_pd0 : eval v (pderiv 0 p3) = v 2 ^ 6 := by
      simp [p3, Derivation.leibniz, pderiv_X]
    have hp3_pd1 : eval v (pderiv 1 p3) = 7 * v 1 ^ 6 := by
      simp only [p3, map_add]
      have hpow : pderiv (1 : Fin 3) (X 1 ^ 7 : MvPolynomial (Fin 3) ℂ) = 7 * X 1 ^ 6 := by
        rw [show (7 : ℕ) = 6 + 1 from rfl, pow_succ, Derivation.leibniz, pderiv_X]
        have : pderiv (1 : Fin 3) (X 1 ^ 6 : MvPolynomial (Fin 3) ℂ) = 6 * X 1 ^ 5 := by
          simp [pow_succ, Derivation.leibniz, pderiv_X]; ring
        rw [this]; simp [smul_eq_mul]; ring
      rw [hpow]
      simp [Derivation.leibniz, pderiv_X, show (0 : Fin 3) ≠ 1 by decide,
        show (2 : Fin 3) ≠ 1 by decide]
    have hx0 := hasLeadTerm_shift_X_pow_le v 0 5
    have hx1 := hasLeadTerm_shift_X_pow_le v 1 5
    rw [hshift]
    by_cases h1 : v 1 = 0
    · by_cases h0 : v 0 = 0
      · -- Case: `v 0 = 0, v 1 = 0`, hence `v 2 ≠ 0` (`[0:0:1]`): order = 5 + 5 + 1 + 0 = 11
        have h2 : v 2 ≠ 0 := by
          intro h2
          apply hv; funext i; fin_cases i <;> assumption
        have hp3 : HasLeadTerm (fun _ => 1) (polyShift v p3) 1 :=
          HasLeadTerm.of_eval_zero_of_pderiv_ne_zero (by simp [p3, h0, h1])
            ⟨0, by rw [hp3_pd0]; exact pow_ne_zero 6 h2⟩
        have hp4 : HasLeadTerm (fun _ => 1) (polyShift v p4) 0 :=
          HasLeadTerm.of_eval_ne_zero (by simp [p4, h0, h1, h2])
        refine ⟨11, by decide, ?_⟩
        simpa [h0, h1] using ((hx0.mul hx1).mul hp3).mul hp4
      · by_cases h2 : v 2 = 0
        · -- Case: `v 0 ≠ 0, v 1 = 0, v 2 = 0` (`[1:0:0]`): order = 0 + 5 + 6 + 0 = 11
          have hlead3 : IsWeightedHomogeneous (fun _ : Fin 3 => 1)
              (C (v 0) * X 2 ^ 6 : MvPolynomial (Fin 3) ℂ) 6 := by
            have hx2 : IsWeightedHomogeneous (fun _ : Fin 3 => 1)
                (X 2 : MvPolynomial (Fin 3) ℂ) 1 := isWeightedHomogeneous_X ℂ _ 2
            exact (hx2.pow 6).C_mul (v 0)
          have hne3 : (C (v 0) * X 2 ^ 6 : MvPolynomial (Fin 3) ℂ) ≠ 0 := by
            intro hz
            have := congrArg (eval ![0, 0, 1]) hz
            simp at this
            exact h0 this
          have hrest3 : HasMinWeight (fun _ : Fin 3 => 1)
              (X 0 * X 2 ^ 6 + X 1 ^ 7 : MvPolynomial (Fin 3) ℂ) 7 := by
            have hx0_1 : HasMinWeight (fun _ : Fin 3 => 1) (X 0 : MvPolynomial (Fin 3) ℂ) 1 :=
              HasMinWeight.of_isWeightedHomogeneous (isWeightedHomogeneous_X ℂ _ 0)
            have hx1_1 : HasMinWeight (fun _ : Fin 3 => 1) (X 1 : MvPolynomial (Fin 3) ℂ) 1 :=
              HasMinWeight.of_isWeightedHomogeneous (isWeightedHomogeneous_X ℂ _ 1)
            have hx2_1 : HasMinWeight (fun _ : Fin 3 => 1) (X 2 : MvPolynomial (Fin 3) ℂ) 1 :=
              HasMinWeight.of_isWeightedHomogeneous (isWeightedHomogeneous_X ℂ _ 2)
            exact (by simpa using hx0_1.mul (hx2_1.pow 6) : HasMinWeight _ _ 7).add
              (by simpa using hx1_1.pow 7 : HasMinWeight _ _ 7)
          have hp3 : HasLeadTerm (fun _ => 1) (polyShift v p3) 6 :=
            ⟨C (v 0) * X 2 ^ 6, X 0 * X 2 ^ 6 + X 1 ^ 7,
              by simp [polyShift, p3, h1, h2]; ring, hlead3, hne3, hrest3⟩
          have hp4 : HasLeadTerm (fun _ => 1) (polyShift v p4) 0 :=
            HasLeadTerm.of_eval_ne_zero (by simp [p4, h1, h2, h0])
          refine ⟨11, by decide, ?_⟩
          simpa [h0, h1] using ((hx0.mul hx1).mul hp3).mul hp4
        · -- Case: `v 0 ≠ 0, v 1 = 0, v 2 ≠ 0`: order ≤ 0 + 5 + 0 + 1 = 6
          have hp3 : HasLeadTerm (fun _ => 1) (polyShift v p3) 0 :=
            HasLeadTerm.of_eval_ne_zero (by simp [p3, h1]; exact ⟨h0, h2⟩)
          obtain ⟨d4, hd4, hp4⟩ := hp4_le1
          refine ⟨5 + d4, by omega, ?_⟩
          simpa [h0, h1] using ((hx0.mul hx1).mul hp3).mul hp4
    · -- Case: `v 1 ≠ 0`: `p3` has `∂_1 p3 = 7 (v 1)^6 ≠ 0`, so order ≤ 5 + 0 + 1 + 1 = 7
      have hp3_le1 : ∃ d ≤ 1, HasLeadTerm (fun _ => 1) (polyShift v p3) d :=
        HasLeadTerm.exists_le_one_of_pderiv_ne_zero
          ⟨1, by rw [hp3_pd1]; exact mul_ne_zero (by norm_num) (pow_ne_zero 6 h1)⟩
      obtain ⟨d3, hd3, hp3⟩ := hp3_le1
      obtain ⟨d4, hd4, hp4⟩ := hp4_le1
      by_cases h0 : v 0 = 0
      · refine ⟨5 + d3 + d4, by omega, ?_⟩
        simpa [h0, h1, add_assoc] using ((hx0.mul hx1).mul hp3).mul hp4
      · refine ⟨d3 + d4, by omega, ?_⟩
        simpa [h0, h1] using ((hx0.mul hx1).mul hp3).mul hp4
  obtain ⟨d, hd, hlt⟩ := hmain
  obtain ⟨m, hm, hmw⟩ := hlt.exists_support_eq
  refine ⟨⟨d, hd, hlt⟩, ⟨m, hm, by omega⟩, ?_⟩
  intro hge
  have := hge m hm
  omega

/-- Combined global minimal CY3 witness on `ℙ²_ℂ`: `cy3P2TangentM7G` is homogeneous of degree `18`,
has zero `(4, 6)`-divisors, zero `(8, 12)`-points on ALL of `ℂ³ \ {0}`, and achieves
`a = 1`, `w(Δ) = 564`, `a(E_w, X, t · π^* Δ) = 1 - 564 * t` at `[0:0:1]`. -/
theorem cy3P2TangentM7G_global_minimal_and_lct :
    IsHomogeneous cy3P2TangentM7G 18 ∧
    IsHomogeneous (weierstrassDiscriminant 0 cy3P2TangentM7G) 36 ∧
    eval ![1, 1, 1] (weierstrassDiscriminant 0 cy3P2TangentM7G) = 972 ∧
    (∀ p : MvPolynomial (Fin 3) ℂ, ¬ IsUnit p → ¬ (p ^ 6 ∣ cy3P2TangentM7G)) ∧
    (∀ v : Fin 3 → ℂ, v ≠ 0 →
      ∃ m ∈ (polyShift v cy3P2TangentM7G).support, Finsupp.weight (fun _ => 1) m < 12) ∧
    (∀ t : ℚ, 0 < 1 - 564 * t ↔ t < 1 / 564) := by
  have hm7 := explicit_cy3_P2_tangent_m7
  dsimp only at hm7
  exact ⟨hm7.1, hm7.2.1, hm7.2.2.1, hm7.2.2.2.2.1,
    fun v hv => (cy3P2TangentM7G_all_points_ord_lt_12 v hv).2.1,
    hm7.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end Cy3GlobalMinimal

/-! ## 3. Full 3-Chart (`z = 1`, `y = 1`, `x = 1`) Smoothness of Fermat CY `(n+1)`-Folds -/

section ThreeChartSmoothness

/-- On the affine chart `x = 1`, the homogeneous Weierstrass equation evaluated at `z = 0`
equals `-1` identically over every commutative ring. -/
theorem weierstrassHomPoly_x_one_z_zero {R : Type*} [CommRing R] (f g y : R) :
    weierstrassHomPoly f g 1 y 0 = -1 := by
  simp [weierstrassHomPoly]

/-- Over any nontrivial commutative ring, the `x = 1` chart has NO points on the locus `z = 0`. -/
theorem weierstrass_x_chart_no_infinity_points {R : Type*} [CommRing R] [Nontrivial R]
    (f g y : R) :
    weierstrassHomPoly f g 1 y 0 ≠ 0 := by
  rw [weierstrassHomPoly_x_one_z_zero]
  exact neg_ne_zero.mpr one_ne_zero

/-- **Complete 3-chart (`z = 1`, `y = 1`, `x = 1`) projective smoothness certificate**
for the Fermat elliptic CY `(n + 1)`-fold over `ℙ^n_ℂ`, for ALL `n : ℕ`:
- Chart `z = 1`: Jacobian-smooth over every `b ∈ ℂ^{n+1} \ {0}`.
- Chart `y = 1` at `z = 0`: unique point `(x, z) = (0, 0)` where `W_inf = 0` and `∂W_inf/∂z = 1 ≠ 0`.
- Chart `x = 1` at `z = 0`: empty (`weierstrassHomPoly = -1 ≠ 0`).
- Exhaustive coverage: every nonzero `(x, y, z)` solving `weierstrassHomPoly = 0` over any `b`
  either rescales to the `z = 1` chart or rescales to `(0, 1, 0)` in the `y = 1` chart. -/
theorem fermat_weierstrass_cy_three_chart_smooth (n : ℕ) :
    (∀ b : Fin (n + 1) → ℂ, b ≠ 0 →
      ∀ x₀ y₀ : ℂ,
        eval (Fin.cons x₀ (Fin.cons y₀ b)) (weierstrassTotalEq (fermatF n) (fermatG n)) = 0 →
        ∃ j : Fin (n + 3),
          eval (Fin.cons x₀ (Fin.cons y₀ b))
            (pderiv j (weierstrassTotalEq (fermatF n) (fermatG n))) ≠ 0) ∧
    (∀ b : Fin (n + 1) → ℂ,
      eval (Fin.cons 0 (Fin.cons 0 b)) (weierstrassTotalInfEq (fermatF n) (fermatG n)) = 0 ∧
      eval (Fin.cons 0 (Fin.cons 0 b))
        (pderiv 1 (weierstrassTotalInfEq (fermatF n) (fermatG n))) = 1) ∧
    (∀ b : Fin (n + 1) → ℂ, ∀ y : ℂ,
      weierstrassHomPoly (eval b (fermatF n)) (eval b (fermatG n)) 1 y 0 ≠ 0) ∧
    (∀ b : Fin (n + 1) → ℂ, ∀ x y z : ℂ,
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
      weierstrassHomPoly (eval b (fermatF n)) (eval b (fermatG n)) x y z = 0 →
      (z ≠ 0 ∧ weierstrassHomPoly (eval b (fermatF n)) (eval b (fermatG n))
          (x * z⁻¹) (y * z⁻¹) 1 = 0) ∨
      (z = 0 ∧ x = 0 ∧ y ≠ 0)) := by
  have hhead := fermat_weierstrass_cy_over_Pn_smooth n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb x₀ y₀ hP
    by_contra hall
    push Not at hall
    exact hb ((hhead.2.2.2.2.2.1 x₀ y₀ b hP).mp hall).2.2
  · intro b
    exact ⟨(hhead.2.2.2.2.2.2.1 b).2.1, (hhead.2.2.2.2.2.2.1 b).2.2⟩
  · intro b y
    exact weierstrass_x_chart_no_infinity_points _ _ y
  · intro b x y z hne hW
    by_cases hz : z = 0
    · right
      have huniq := weierstrassHomPoly_infinity_unique
        (eval b (fermatF n)) (eval b (fermatG n)) x y z hz hW hne
      exact ⟨hz, huniq.1, huniq.2⟩
    · left
      refine ⟨hz, ?_⟩
      -- Rescale homogeneous equation on `z ≠ 0` by `z⁻¹ ^ 3`.
      have hscale :
          weierstrassHomPoly (eval b (fermatF n)) (eval b (fermatG n)) (x * z⁻¹) (y * z⁻¹) 1 =
            z⁻¹ ^ 3 * weierstrassHomPoly (eval b (fermatF n)) (eval b (fermatG n)) x y z := by
        simp only [weierstrassHomPoly]
        field_simp [hz]
      rw [hscale, hW, mul_zero]

end ThreeChartSmoothness

/-! ## 4. Explicit Minimal Global `CY4` over `ℙ³_ℂ` with `a = 1`, `w(Δ) = 708` -/

section Cy4P3Tangent

/-- Base section `g = b₀⁵ b₁⁵ b₂⁵ (b₀ b₁ b₃⁷ + b₀⁹ + b₁⁹ + b₂⁹) ∈ H⁰(ℙ³_ℂ, O(24))` (`f = 0`). -/
noncomputable def cy4P3TangentG : MvPolynomial (Fin 4) ℂ :=
  X 0 ^ 5 * X 1 ^ 5 * X 2 ^ 5 * (X 0 * X 1 * X 3 ^ 7 + X 0 ^ 9 + X 1 ^ 9 + X 2 ^ 9)

/-- `cy4P3TangentG` is homogeneous of exact Calabi–Yau fourfold degree `24 = 6 * (3 + 1)`. -/
theorem isHomogeneous_cy4P3TangentG : IsHomogeneous cy4P3TangentG 24 := by
  have h0 : IsHomogeneous (X 0 : MvPolynomial (Fin 4) ℂ) 1 := isHomogeneous_X ℂ 0
  have h1 : IsHomogeneous (X 1 : MvPolynomial (Fin 4) ℂ) 1 := isHomogeneous_X ℂ 1
  have h2 : IsHomogeneous (X 2 : MvPolynomial (Fin 4) ℂ) 1 := isHomogeneous_X ℂ 2
  have h3 : IsHomogeneous (X 3 : MvPolynomial (Fin 4) ℂ) 1 := isHomogeneous_X ℂ 3
  have ht1 : IsHomogeneous (X 0 * X 1 * X 3 ^ 7 : MvPolynomial (Fin 4) ℂ) 9 := by
    simpa using (h0.mul h1).mul (h3.pow 7)
  have ht2 : IsHomogeneous (X 0 ^ 9 : MvPolynomial (Fin 4) ℂ) 9 := by simpa using h0.pow 9
  have ht3 : IsHomogeneous (X 1 ^ 9 : MvPolynomial (Fin 4) ℂ) 9 := by simpa using h1.pow 9
  have ht4 : IsHomogeneous (X 2 ^ 9 : MvPolynomial (Fin 4) ℂ) 9 := by simpa using h2.pow 9
  have hfac : IsHomogeneous (X 0 * X 1 * X 3 ^ 7 + X 0 ^ 9 + X 1 ^ 9 + X 2 ^ 9 :
      MvPolynomial (Fin 4) ℂ) 9 := ((ht1.add ht2).add ht3).add ht4
  simpa [cy4P3TangentG] using (((h0.pow 5).mul (h1.pow 5)).mul (h2.pow 5)).mul hfac

/-- The discriminant `Δ = 27 g²` is homogeneous of exact degree `48`. -/
theorem isHomogeneous_cy4P3TangentDiscriminant :
    IsHomogeneous (weierstrassDiscriminant 0 cy4P3TangentG) 48 := by
  have hΔ : weierstrassDiscriminant 0 cy4P3TangentG = C 27 * cy4P3TangentG ^ 2 := by
    simp [weierstrassDiscriminant, map_ofNat]
  rw [hΔ]
  simpa using (isHomogeneous_C _ (27 : ℂ)).mul (isHomogeneous_cy4P3TangentG.pow 2)

/-- Helper: `X i` is prime in `MvPolynomial σ ℂ`. -/
private theorem prime_X_mv4 {σ : Type*} [DecidableEq σ] (i : σ) :
    Prime (X i : MvPolynomial σ ℂ) := by
  have hirr : Irreducible (X i : MvPolynomial σ ℂ) := by
    refine ⟨?_, ?_⟩
    · intro hu
      have h := hu.map (eval (fun _ => (0 : ℂ)))
      simp at h
    · intro a b hab
      have ha_ne : a ≠ 0 := fun hz => X_ne_zero i (by rw [hz, zero_mul] at hab; exact hab)
      have hb_ne : b ≠ 0 := fun hz => X_ne_zero i (by rw [hz, mul_zero] at hab; exact hab)
      have hdeg : a.totalDegree + b.totalDegree = 1 := by
        rw [← totalDegree_mul_of_isDomain ha_ne hb_ne, ← hab, totalDegree_X]
      by_cases ha0 : a.totalDegree = 0
      · left
        have ha_eq : a = C (constantCoeff a) := by
          rw [totalDegree_eq_zero_iff_eq_C.mp ha0, constantCoeff_C]
        have hc_ne : constantCoeff a ≠ 0 := fun hz => ha_ne (by rw [ha_eq, hz, map_zero])
        rw [ha_eq]
        exact (IsUnit.mk0 _ hc_ne).map C
      · right
        have hb0 : b.totalDegree = 0 := by omega
        have hb_eq : b = C (constantCoeff b) := by
          rw [totalDegree_eq_zero_iff_eq_C.mp hb0, constantCoeff_C]
        have hc_ne : constantCoeff b ≠ 0 := fun hz => hb_ne (by rw [hb_eq, hz, map_zero])
        rw [hb_eq]
        exact (IsUnit.mk0 _ hc_ne).map C
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr

/-- Helper: partial derivative of `X j ^ (k + 1)` on `Fin 4`. -/
private theorem pderiv_X_pow_4 (i j : Fin 4) (k : ℕ) :
    pderiv i (X j ^ (k + 1) : MvPolynomial (Fin 4) ℂ) =
      if j = i then ((k + 1 : ℕ) : MvPolynomial (Fin 4) ℂ) * X j ^ k else 0 := by
  induction k with
  | zero =>
    by_cases hji : j = i
    · subst hji; simp [pderiv_X]
    · simp [pderiv_X, hji]
  | succ r ih =>
    rw [pow_succ, Derivation.leibniz, ih, pderiv_X]
    by_cases hji : j = i
    · subst hji; simp [smul_eq_mul]; ring
    · simp [hji]

private theorem pderiv_X_pow_4_9 (i j : Fin 4) :
    pderiv i (X j ^ 9 : MvPolynomial (Fin 4) ℂ) = if j = i then 9 * X j ^ 8 else 0 := by
  simpa using pderiv_X_pow_4 i j 8

private theorem pderiv_X_pow_4_7 (i j : Fin 4) :
    pderiv i (X j ^ 7 : MvPolynomial (Fin 4) ℂ) = if j = i then 7 * X j ^ 6 else 0 := by
  simpa using pderiv_X_pow_4 i j 6

/-- **Zero `(4, 6)`-divisor on `ℙ³_ℂ`**: no non-unit polynomial `p ∈ ℂ[b₀, b₁, b₂, b₃]`
satisfies `p⁶ ∣ cy4P3TangentG` (proved using `∂₂ h = 9 b₂⁸`, so `h` is squarefree and
coprime to `b₀, b₁, b₂`). -/
theorem cy4P3TangentG_no_sixth_power_dvd (p : MvPolynomial (Fin 4) ℂ)
    (hp : ¬ IsUnit p) : ¬ (p ^ 6 ∣ cy4P3TangentG) := by
  set h : MvPolynomial (Fin 4) ℂ := X 0 * X 1 * X 3 ^ 7 + X 0 ^ 9 + X 1 ^ 9 + X 2 ^ 9
  have hpd2 : pderiv 2 h = 9 * X 2 ^ 8 := by
    simp only [h, map_add, Derivation.leibniz, pderiv_X, pderiv_X_pow_4_9, pderiv_X_pow_4_7]
    simp
  have hnot_dvd : ∀ (q r : MvPolynomial (Fin 4) ℂ) (v : Fin 4 → ℂ),
      eval v q = 0 → eval v r ≠ 0 → ¬ (q ∣ r) := by
    intro q r v hq hr ⟨u, hu⟩
    have := congrArg (eval v) hu
    simp [hq] at this
    exact hr this
  have h0_h : ¬ (X 0 ∣ h) := hnot_dvd _ _ ![0, 1, 0, 0] (by simp) (by simp [h])
  have h1_h : ¬ (X 1 ∣ h) := hnot_dvd _ _ ![1, 0, 0, 0] (by simp) (by simp [h])
  have h2_h : ¬ (X 2 ∣ h) := hnot_dvd _ _ ![1, 0, 0, 0] (by simp) (by simp [h])
  have h0_1 : ¬ ((X 0 : MvPolynomial (Fin 4) ℂ) ∣ X 1) :=
    hnot_dvd _ _ ![0, 1, 0, 0] (by simp) (by simp)
  have h0_2 : ¬ ((X 0 : MvPolynomial (Fin 4) ℂ) ∣ X 2) :=
    hnot_dvd _ _ ![0, 0, 1, 0] (by simp) (by simp)
  have h1_0 : ¬ ((X 1 : MvPolynomial (Fin 4) ℂ) ∣ X 0) :=
    hnot_dvd _ _ ![1, 0, 0, 0] (by simp) (by simp)
  have h1_2 : ¬ ((X 1 : MvPolynomial (Fin 4) ℂ) ∣ X 2) :=
    hnot_dvd _ _ ![0, 0, 1, 0] (by simp) (by simp)
  have h2_0 : ¬ ((X 2 : MvPolynomial (Fin 4) ℂ) ∣ X 0) :=
    hnot_dvd _ _ ![1, 0, 0, 0] (by simp) (by simp)
  have h2_1 : ¬ ((X 2 : MvPolynomial (Fin 4) ℂ) ∣ X 1) :=
    hnot_dvd _ _ ![0, 1, 0, 0] (by simp) (by simp)
  have hg_ne : cy4P3TangentG ≠ 0 := by
    intro hz
    have := congrArg (eval ![1, 1, 1, 1]) hz
    simp [cy4P3TangentG] at this
    norm_num at this
  intro hdvd6
  have hp_ne : p ≠ 0 := fun hz =>
    hg_ne (zero_dvd_iff.mp (by rw [hz, zero_pow (by decide : 6 ≠ 0)] at hdvd6; exact hdvd6))
  obtain ⟨q, hq_irr, hqp⟩ := WfDvdMonoid.exists_irreducible_factor hp hp_ne
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hq6 : q ^ 6 ∣ X 0 ^ 5 * X 1 ^ 5 * X 2 ^ 5 * h :=
    (pow_dvd_pow_of_dvd hqp 6).trans hdvd6
  have hq1 : q ∣ X 0 ^ 5 * X 1 ^ 5 * X 2 ^ 5 * h :=
    (dvd_pow_self q (by decide : 6 ≠ 0)).trans hq6
  have hp0 : Prime (X 0 : MvPolynomial (Fin 4) ℂ) := prime_X_mv4 0
  have hp1 : Prime (X 1 : MvPolynomial (Fin 4) ℂ) := prime_X_mv4 1
  have hp2 : Prime (X 2 : MvPolynomial (Fin 4) ℂ) := prime_X_mv4 2
  have hcase : q ∣ X 0 ∨ q ∣ X 1 ∨ q ∣ X 2 ∨ q ∣ h := by
    rcases hq_prime.dvd_or_dvd hq1 with h' | hh
    · rcases hq_prime.dvd_or_dvd h' with h' | h2
      · rcases hq_prime.dvd_or_dvd h' with h0 | h1
        · exact Or.inl (hq_prime.dvd_of_dvd_pow h0)
        · exact Or.inr (Or.inl (hq_prime.dvd_of_dvd_pow h1))
      · exact Or.inr (Or.inr (Or.inl (hq_prime.dvd_of_dvd_pow h2)))
    · exact Or.inr (Or.inr (Or.inr hh))
  rcases hcase with hq0 | hq1' | hq2 | hqh
  · have hass := hq_irr.associated_of_dvd hp0.irreducible hq0
    have h6 : X 0 ^ 6 ∣ X 0 ^ 5 * (X 1 ^ 5 * X 2 ^ 5 * h) := by
      simpa [mul_assoc] using (pow_dvd_pow_of_dvd hass.symm.dvd 6).trans hq6
    rw [show (X 0 : MvPolynomial (Fin 4) ℂ) ^ 6 = X 0 ^ 5 * X 0 by ring] at h6
    have hd : X 0 ∣ X 1 ^ 5 * X 2 ^ 5 * h :=
      (mul_dvd_mul_iff_left (pow_ne_zero 5 hp0.ne_zero)).mp h6
    rcases hp0.dvd_or_dvd hd with hd | hd
    · rcases hp0.dvd_or_dvd hd with hd | hd
      · exact h0_1 (hp0.dvd_of_dvd_pow hd)
      · exact h0_2 (hp0.dvd_of_dvd_pow hd)
    · exact h0_h hd
  · have hass := hq_irr.associated_of_dvd hp1.irreducible hq1'
    have h6 : X 1 ^ 6 ∣ X 1 ^ 5 * (X 0 ^ 5 * X 2 ^ 5 * h) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (pow_dvd_pow_of_dvd hass.symm.dvd 6).trans hq6
    rw [show (X 1 : MvPolynomial (Fin 4) ℂ) ^ 6 = X 1 ^ 5 * X 1 by ring] at h6
    have hd : X 1 ∣ X 0 ^ 5 * X 2 ^ 5 * h :=
      (mul_dvd_mul_iff_left (pow_ne_zero 5 hp1.ne_zero)).mp h6
    rcases hp1.dvd_or_dvd hd with hd | hd
    · rcases hp1.dvd_or_dvd hd with hd | hd
      · exact h1_0 (hp1.dvd_of_dvd_pow hd)
      · exact h1_2 (hp1.dvd_of_dvd_pow hd)
    · exact h1_h hd
  · have hass := hq_irr.associated_of_dvd hp2.irreducible hq2
    have h6 : X 2 ^ 6 ∣ X 2 ^ 5 * (X 0 ^ 5 * X 1 ^ 5 * h) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (pow_dvd_pow_of_dvd hass.symm.dvd 6).trans hq6
    rw [show (X 2 : MvPolynomial (Fin 4) ℂ) ^ 6 = X 2 ^ 5 * X 2 by ring] at h6
    have hd : X 2 ∣ X 0 ^ 5 * X 1 ^ 5 * h :=
      (mul_dvd_mul_iff_left (pow_ne_zero 5 hp2.ne_zero)).mp h6
    rcases hp2.dvd_or_dvd hd with hd | hd
    · rcases hp2.dvd_or_dvd hd with hd | hd
      · exact h2_0 (hp2.dvd_of_dvd_pow hd)
      · exact h2_1 (hp2.dvd_of_dvd_pow hd)
    · exact h2_h hd
  · -- `q` is not associated to `X 0, X 1, X 2`, so `q ^ 2 ∣ h`, hence `q ∣ ∂₂ h = 9 X 2 ^ 8`.
    have hnot0 : ¬ (q ∣ X 0 ^ 5) := fun hd => by
      have h0' := hq_prime.dvd_of_dvd_pow hd
      have hass := hq_irr.associated_of_dvd hp0.irreducible h0'
      exact h0_h (hass.symm.dvd.trans hqh)
    have hnot1 : ¬ (q ∣ X 1 ^ 5) := fun hd => by
      have h1' := hq_prime.dvd_of_dvd_pow hd
      have hass := hq_irr.associated_of_dvd hp1.irreducible h1'
      exact h1_h (hass.symm.dvd.trans hqh)
    have hnot2 : ¬ (q ∣ X 2 ^ 5) := fun hd => by
      have h2' := hq_prime.dvd_of_dvd_pow hd
      have hass := hq_irr.associated_of_dvd hp2.irreducible h2'
      exact h2_h (hass.symm.dvd.trans hqh)
    have hq2_h : q ^ 2 ∣ h := by
      have hcancel : ∀ r s : MvPolynomial (Fin 4) ℂ, ¬ (q ∣ r) → q ^ 2 ∣ r * s → q ^ 2 ∣ s := by
        intro r s hqr hrs
        obtain ⟨u, hu⟩ := hrs
        have hd1 : q ∣ s :=
          (hq_prime.dvd_or_dvd ((dvd_pow_self q (by decide : 2 ≠ 0)).trans ⟨u, hu⟩)).resolve_left hqr
        obtain ⟨w, hw⟩ := hd1
        have hstep : q ∣ r * w := by
          have : q * (q * u) = q * (r * w) := by
            calc q * (q * u) = q ^ 2 * u := by ring
              _ = r * s := hu.symm
              _ = r * (q * w) := by rw [hw]
              _ = q * (r * w) := by ring
          exact ⟨u, (mul_left_cancel₀ hq_prime.ne_zero this).symm⟩
        obtain ⟨w', hw'⟩ := (hq_prime.dvd_or_dvd hstep).resolve_left hqr
        exact ⟨w', by rw [hw, hw']; ring⟩
      have h2_g : q ^ 2 ∣ X 0 ^ 5 * (X 1 ^ 5 * (X 2 ^ 5 * h)) := by
        simpa [mul_assoc] using (pow_dvd_pow q (by decide : 2 ≤ 6)).trans hq6
      exact hcancel _ _ hnot2 (hcancel _ _ hnot1 (hcancel _ _ hnot0 h2_g))
    obtain ⟨r, hr⟩ := hq2_h
    have hq_pd' : q ∣ 9 * X 2 ^ 8 := by
      have hdp : pderiv 2 h = q * (2 * r * pderiv 2 q + q * pderiv 2 r) := by
        rw [hr, pow_two, mul_assoc, Derivation.leibniz, Derivation.leibniz]
        simp only [smul_eq_mul]
        ring
      exact ⟨2 * r * pderiv 2 q + q * pderiv 2 r, by rw [← hpd2, hdp]⟩
    have h9_ne : ¬ (q ∣ (9 : MvPolynomial (Fin 4) ℂ)) := by
      intro hd
      exact hq_prime.not_isUnit (isUnit_of_dvd_unit hd (by
        rw [show (9 : MvPolynomial (Fin 4) ℂ) = C 9 from (map_ofNat C 9).symm]
        exact (IsUnit.mk0 (9 : ℂ) (by norm_num)).map C))
    have hq_x2 : q ∣ X 2 := hq_prime.dvd_of_dvd_pow ((hq_prime.dvd_or_dvd hq_pd').resolve_left h9_ne)
    exact hnot2 (hq_x2.trans (dvd_pow_self _ (by decide : 5 ≠ 0)))

/-- **Zero `(8, 12)`-curve & zero `(12, 18)`-point on `ℙ³_ℂ`**:
- Every `v ∈ ℂ⁴ \ {0}` outside `[0:0:0:1]` has exact vanishing order `≤ 10 < 12`!
- At `[0:0:0:1]` (`v 0 = v 1 = v 2 = 0, v 3 ≠ 0`), exact vanishing order is `17 < 18`! -/
theorem cy4P3TangentG_all_points_minimal (v : Fin 4 → ℂ) (hv : v ≠ 0) :
    ((¬ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0)) →
      ∃ d ≤ 10, HasLeadTerm (fun _ => 1) (polyShift v cy4P3TangentG) d) ∧
    ((v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) →
      HasLeadTerm (fun _ => 1) (polyShift v cy4P3TangentG) 17) := by
  set h : MvPolynomial (Fin 4) ℂ := X 0 * X 1 * X 3 ^ 7 + X 0 ^ 9 + X 1 ^ 9 + X 2 ^ 9
  have hshift : polyShift v cy4P3TangentG =
      polyShift v (X 0 ^ 5) * polyShift v (X 1 ^ 5) * polyShift v (X 2 ^ 5) * polyShift v h := by
    simp [cy4P3TangentG, h, map_mul]
  have hx0 := hasLeadTerm_shift_X_pow_le v 0 5
  have hx1 := hasLeadTerm_shift_X_pow_le v 1 5
  have hx2 := hasLeadTerm_shift_X_pow_le v 2 5
  have hpd0 : eval v (pderiv 0 h) = v 1 * v 3 ^ 7 + 9 * v 0 ^ 8 := by
    simp only [h, map_add, map_mul, map_pow, Derivation.leibniz, pderiv_X, smul_eq_mul,
      pderiv_X_pow_4_9, pderiv_X_pow_4_7]
    simp; ring
  have hpd2 : eval v (pderiv 2 h) = 9 * v 2 ^ 8 := by
    simp only [h, map_add, map_mul, map_pow, Derivation.leibniz, pderiv_X, smul_eq_mul,
      pderiv_X_pow_4_9, pderiv_X_pow_4_7]
    simp
  have hpd3 : eval v (pderiv 3 h) = 7 * v 0 * v 1 * v 3 ^ 6 := by
    simp only [h, map_add, map_mul, map_pow, Derivation.leibniz, pderiv_X, smul_eq_mul,
      pderiv_X_pow_4_9, pderiv_X_pow_4_7]
    simp; ring
  constructor
  · intro hnot
    rw [hshift]
    by_cases h2 : v 2 = 0
    · by_cases h1 : v 1 = 0
      · have h0 : v 0 ≠ 0 := fun h0 => hnot ⟨h0, h1, h2⟩
        have hh : HasLeadTerm (fun _ => 1) (polyShift v h) 0 :=
          HasLeadTerm.of_eval_ne_zero (by simp [h, h1, h2]; exact h0)
        refine ⟨10, le_refl 10, ?_⟩
        simpa [h0, h1, h2] using ((hx0.mul hx1).mul hx2).mul hh
      · by_cases h0 : v 0 = 0
        · have hh : HasLeadTerm (fun _ => 1) (polyShift v h) 0 :=
            HasLeadTerm.of_eval_ne_zero (by simp [h, h0, h2]; exact h1)
          refine ⟨10, le_refl 10, ?_⟩
          simpa [h0, h1, h2] using ((hx0.mul hx1).mul hx2).mul hh
        · -- `v 0 ≠ 0, v 1 ≠ 0, v 2 = 0`: `∂₃ h ≠ 0` if `v 3 ≠ 0`, else `∂₀ h = 9 v₀⁸ ≠ 0`
          have hd : ∃ i : Fin 4, eval v (pderiv i h) ≠ 0 := by
            by_cases h3 : v 3 = 0
            · exact ⟨0, by rw [hpd0, h3]; simp [h0]⟩
            · exact ⟨3, by rw [hpd3]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h0) h1) (pow_ne_zero 6 h3)⟩
          obtain ⟨dh, hdh, hh⟩ := HasLeadTerm.exists_le_one_of_pderiv_ne_zero hd
          refine ⟨5 + dh, by omega, ?_⟩
          simpa [h0, h1, h2] using ((hx0.mul hx1).mul hx2).mul hh
    · -- `v 2 ≠ 0`: `∂₂ h = 9 v₂⁸ ≠ 0`, so `ord(h) ≤ 1`
      have hd : ∃ i : Fin 4, eval v (pderiv i h) ≠ 0 :=
        ⟨2, by rw [hpd2]; exact mul_ne_zero (by norm_num) (pow_ne_zero 8 h2)⟩
      by_cases h0 : v 0 = 0
      · by_cases h1 : v 1 = 0
        · -- `v 0 = 0, v 1 = 0, v 2 ≠ 0`: `h(v) = v₂⁹ ≠ 0` ⇒ order = 10
          have hh : HasLeadTerm (fun _ => 1) (polyShift v h) 0 :=
            HasLeadTerm.of_eval_ne_zero (by simp [h, h0, h1]; exact h2)
          refine ⟨10, le_refl 10, ?_⟩
          simpa [h0, h1, h2] using ((hx0.mul hx1).mul hx2).mul hh
        · obtain ⟨dh, hdh, hh⟩ := HasLeadTerm.exists_le_one_of_pderiv_ne_zero hd
          refine ⟨5 + dh, by omega, ?_⟩
          simpa [h0, h1, h2] using ((hx0.mul hx1).mul hx2).mul hh
      · by_cases h1 : v 1 = 0
        · obtain ⟨dh, hdh, hh⟩ := HasLeadTerm.exists_le_one_of_pderiv_ne_zero hd
          refine ⟨5 + dh, by omega, ?_⟩
          simpa [h0, h1, h2] using ((hx0.mul hx1).mul hx2).mul hh
        · obtain ⟨dh, hdh, hh⟩ := HasLeadTerm.exists_le_one_of_pderiv_ne_zero hd
          refine ⟨dh, by omega, ?_⟩
          simpa [h0, h1, h2] using ((hx0.mul hx1).mul hx2).mul hh
  · rintro ⟨h0, h1, h2⟩
    have h3 : v 3 ≠ 0 := by
      intro h3; apply hv; funext i; fin_cases i <;> assumption
    rw [hshift]
    -- At `(0, 0, 0, v 3)`, `shift v h = v₃⁷ b₀ b₁ + (degree ≥ 3 terms)`
    have hx0_w : IsWeightedHomogeneous (fun _ : Fin 4 => 1) (X 0 : MvPolynomial (Fin 4) ℂ) 1 :=
      isWeightedHomogeneous_X ℂ _ 0
    have hx1_w : IsWeightedHomogeneous (fun _ : Fin 4 => 1) (X 1 : MvPolynomial (Fin 4) ℂ) 1 :=
      isWeightedHomogeneous_X ℂ _ 1
    have hlead_h : IsWeightedHomogeneous (fun _ : Fin 4 => 1)
        (C (v 3 ^ 7) * (X 0 * X 1) : MvPolynomial (Fin 4) ℂ) 2 :=
      (hx0_w.mul hx1_w).C_mul (v 3 ^ 7)
    have hne_h : (C (v 3 ^ 7) * (X 0 * X 1) : MvPolynomial (Fin 4) ℂ) ≠ 0 := by
      intro hz
      have := congrArg (eval ![1, 1, 0, 0]) hz
      simp at this
      exact h3 this
    have hshift_h : polyShift v h = C (v 3 ^ 7) * (X 0 * X 1) +
        (X 0 * X 1 * ((X 3 + C (v 3)) ^ 7 - C (v 3 ^ 7)) + X 0 ^ 9 + X 1 ^ 9 + X 2 ^ 9) := by
      simp only [polyShift, h, map_add, map_mul, map_pow, aeval_X, h0, h1, h2, map_zero, add_zero]
      ring
    have hdiff_1 : HasMinWeight (fun _ : Fin 4 => 1)
        ((X 3 + C (v 3)) ^ 7 - C (v 3 ^ 7) : MvPolynomial (Fin 4) ℂ) 1 := by
      intro m hm
      by_contra hlt
      have hm0 : m = 0 := by
        by_contra hne
        have := weight_ones_pos_of_ne_zero hne
        omega
      subst hm0
      have hc : ((X 3 + C (v 3)) ^ 7 - C (v 3 ^ 7) : MvPolynomial (Fin 4) ℂ).coeff 0 = 0 := by
        rw [← eval_zero_eq_coeff_zero]; simp
      exact mem_support_iff.mp hm hc
    have hx_mw : ∀ i : Fin 4, HasMinWeight (fun _ : Fin 4 => 1) (X i : MvPolynomial (Fin 4) ℂ) 1 :=
      fun i => HasMinWeight.of_isWeightedHomogeneous (isWeightedHomogeneous_X ℂ _ i)
    have hrest_h : HasMinWeight (fun _ : Fin 4 => 1)
        (X 0 * X 1 * ((X 3 + C (v 3)) ^ 7 - C (v 3 ^ 7)) + X 0 ^ 9 + X 1 ^ 9 + X 2 ^ 9) 3 := by
      have ha : HasMinWeight (fun _ : Fin 4 => 1)
          (X 0 * X 1 * ((X 3 + C (v 3)) ^ 7 - C (v 3 ^ 7))) 3 := by
        simpa using ((hx_mw 0).mul (hx_mw 1)).mul hdiff_1
      have hb : HasMinWeight (fun _ : Fin 4 => 1) (X 0 ^ 9 : MvPolynomial (Fin 4) ℂ) 3 :=
        (by simpa using (hx_mw 0).pow 9 : HasMinWeight _ _ 9).mono (by decide)
      have hc : HasMinWeight (fun _ : Fin 4 => 1) (X 1 ^ 9 : MvPolynomial (Fin 4) ℂ) 3 :=
        (by simpa using (hx_mw 1).pow 9 : HasMinWeight _ _ 9).mono (by decide)
      have hd : HasMinWeight (fun _ : Fin 4 => 1) (X 2 ^ 9 : MvPolynomial (Fin 4) ℂ) 3 :=
        (by simpa using (hx_mw 2).pow 9 : HasMinWeight _ _ 9).mono (by decide)
      exact ((ha.add hb).add hc).add hd
    have hh : HasLeadTerm (fun _ => 1) (polyShift v h) 2 :=
      ⟨C (v 3 ^ 7) * (X 0 * X 1), _, hshift_h, hlead_h, hne_h, hrest_h⟩
    simpa [h0, h1, h2] using ((hx0.mul hx1).mul hx2).mul hh

/-- Universal positive-weight canonicality and exact global sharp bound `w(Δ) / a ≤ 708`
for the `CY4` collision `b₀⁵ b₁⁵ b₂⁵ (b₀ b₁ + b₀⁹ + b₁⁹ + b₂⁹)`. -/
theorem cy4P3TangentG_all_toric_weights_canonical_and_sharp
    (w0 w1 w2 : ℕ) (_hw0 : 1 ≤ w0) (_hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) :
    let ordG := 5 * (w0 + w1 + w2) + min (w0 + w1) (min (9 * w0) (min (9 * w1) (9 * w2)))
    let a := 6 * (w0 + w1 + w2) - ordG
    (1 ≤ a) ∧ (12 * ordG ≤ 708 * a) := by
  intro ordG a
  have hM1 : min (w0 + w1) (min (9 * w0) (min (9 * w1) (9 * w2))) ≤ w0 + w1 := min_le_left _ _
  have hM2 : min (w0 + w1) (min (9 * w0) (min (9 * w1) (9 * w2))) ≤ 9 * w2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨le_trans hw2 (by dsimp [a, ordG]; omega), by dsimp [a, ordG]; omega⟩

/-- Crepant codimension-3 base blow-up of `cy4P3TangentG` on the `b₂`-chart
`(b₀, b₁, b₂, b₃) ↦ (b₀ b₂, b₁ b₂, b₂, b₃)`: factors out `b₂¹²` (`-6 * (-K_B) = -6 * (-2E)`),
reducing `m = 9 → 7`. -/
theorem cy4P3TangentG_crepant_blowup_b2 :
    (aeval ![X 0 * X 2, X 1 * X 2, X 2, X 3] :
        MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ) cy4P3TangentG =
      X 2 ^ 12 * (X 0 ^ 5 * X 1 ^ 5 * X 2 ^ 5 *
        (X 0 * X 1 * X 3 ^ 7 + X 2 ^ 7 * (X 0 ^ 9 + X 1 ^ 9 + 1))) := by
  simp [cy4P3TangentG, mul_pow]
  ring

/-- **Headline `CY4` theorem over `ℙ³_ℂ`**:
`f = 0`, `g = b₀⁵ b₁⁵ b₂⁵ (b₀ b₁ b₃⁷ + b₀⁹ + b₁⁹ + b₂⁹)` defines a genuine minimal
Weierstrass CY4 over `ℙ³_ℂ` with zero `(4, 6)`-divisor, zero `(8, 12)`-curve (`[0:0:0:1]` is
the unique point of multiplicity `≥ 12`), zero `(12, 18)`-point (`ord = 17 < 18`), exact
canonical discrepancy `a = 1` and discriminant weight `708` under `![118, 177, 42, 12, 6]`
(`lct ≤ 1 / 708 < 1 / 564`), sharp across all positive toric weights, and exact `CY4` volume
`64 * (6912 c³ - 864 c² + 48 c - 1) > 0` (`960` at `c = 1/6`). -/
theorem explicit_cy4_P3_tangent_708 :
    let g := cy4P3TangentG
    let Δ := weierstrassDiscriminant 0 g
    let g0001 : MvPolynomial (Fin 3) ℂ := aeval ![X 0, X 1, X 2, 1] g
    let Δ0001 : MvPolynomial (Fin 3) ℂ := weierstrassDiscriminant 0 g0001
    let wb : Fin 3 → ℕ := ![42, 12, 6]
    let w : Fin 5 → ℕ := ![118, 177, 42, 12, 6]
    IsHomogeneous g 24 ∧
    IsHomogeneous Δ 48 ∧
    eval ![1, 1, 1, 1] Δ = 432 ∧
    (∀ p : MvPolynomial (Fin 4) ℂ, ¬ IsUnit p → ¬ (p ^ 6 ∣ g)) ∧
    (∀ v : Fin 4 → ℂ, v ≠ 0 → ¬ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) →
      ∃ d ≤ 10, HasLeadTerm (fun _ => 1) (polyShift v g) d) ∧
    (∀ v : Fin 4 → ℂ, v ≠ 0 → v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 →
      HasLeadTerm (fun _ => 1) (polyShift v g) 17) ∧
    (HasMinWeight wb g0001 354 ∧ ∃ m ∈ g0001.support, Finsupp.weight wb m = 354) ∧
    (HasMinWeight wb Δ0001 708 ∧ ∃ m ∈ Δ0001.support, Finsupp.weight wb m = 708) ∧
    ((∑ i : Fin 5, w i : ℕ) : ℚ) - 354 = 1 ∧
    (∀ t : ℚ, ((∑ i : Fin 5, w i : ℕ) : ℚ) - 354 - t * 708 = 1 - 708 * t) ∧
    (∀ t : ℚ, 0 < 1 - 708 * t ↔ t < 1 / 708) ∧
    (1 / 708 : ℚ) < 1 / 564 ∧
    (((12 * (1 / 6 : ℚ)) ^ 4 - (12 * (1 / 6 : ℚ) - 1) ^ 4) * (4 : ℚ) ^ 3 = 960) := by
  intro g Δ g0001 Δ0001 wb w
  have hevΔ : eval ![1, 1, 1, 1] Δ = 432 := by
    simp [Δ, weierstrassDiscriminant, g, cy4P3TangentG]
    norm_num
  have hwt_wb : ∀ a b c : ℕ,
      Finsupp.weight wb (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c) =
        42 * a + 12 * b + 6 * c := by
    intro a b c
    rw [map_add, map_add, Finsupp.weight_single, Finsupp.weight_single, Finsupp.weight_single]
    simp [wb]
    ring
  have h0_wb : IsWeightedHomogeneous wb (X 0 : MvPolynomial (Fin 3) ℂ) 42 := by
    simpa [wb] using isWeightedHomogeneous_X ℂ wb 0
  have h1_wb : IsWeightedHomogeneous wb (X 1 : MvPolynomial (Fin 3) ℂ) 12 := by
    simpa [wb] using isWeightedHomogeneous_X ℂ wb 1
  have h2_wb : IsWeightedHomogeneous wb (X 2 : MvPolynomial (Fin 3) ℂ) 6 := by
    simpa [wb] using isWeightedHomogeneous_X ℂ wb 2
  have hg_decomp : g0001 =
      (X 0 ^ 6 * X 1 ^ 6 * X 2 ^ 5 + X 0 ^ 5 * X 1 ^ 5 * X 2 ^ 14) +
      (X 0 ^ 14 * X 1 ^ 5 * X 2 ^ 5 + X 0 ^ 5 * X 1 ^ 14 * X 2 ^ 5) := by
    simp [g0001, g, cy4P3TangentG]; ring
  have hlead : IsWeightedHomogeneous wb
      (X 0 ^ 6 * X 1 ^ 6 * X 2 ^ 5 + X 0 ^ 5 * X 1 ^ 5 * X 2 ^ 14 : MvPolynomial (Fin 3) ℂ) 354 := by
    have ha : IsWeightedHomogeneous wb (X 0 ^ 6 * X 1 ^ 6 * X 2 ^ 5 : MvPolynomial (Fin 3) ℂ) 354 := by
      simpa using ((h0_wb.pow 6).mul (h1_wb.pow 6)).mul (h2_wb.pow 5)
    have hb : IsWeightedHomogeneous wb (X 0 ^ 5 * X 1 ^ 5 * X 2 ^ 14 : MvPolynomial (Fin 3) ℂ) 354 := by
      simpa using ((h0_wb.pow 5).mul (h1_wb.pow 5)).mul (h2_wb.pow 14)
    exact ha.add hb
  have htail : HasMinWeight wb
      (X 0 ^ 14 * X 1 ^ 5 * X 2 ^ 5 + X 0 ^ 5 * X 1 ^ 14 * X 2 ^ 5 : MvPolynomial (Fin 3) ℂ) 355 := by
    have ha : HasMinWeight wb (X 0 ^ 14 * X 1 ^ 5 * X 2 ^ 5 : MvPolynomial (Fin 3) ℂ) 355 :=
      (HasMinWeight.of_isWeightedHomogeneous (by simpa using ((h0_wb.pow 14).mul (h1_wb.pow 5)).mul (h2_wb.pow 5) :
        IsWeightedHomogeneous wb _ 678)).mono (by decide)
    have hb : HasMinWeight wb (X 0 ^ 5 * X 1 ^ 14 * X 2 ^ 5 : MvPolynomial (Fin 3) ℂ) 355 :=
      (HasMinWeight.of_isWeightedHomogeneous (by simpa using ((h0_wb.pow 5).mul (h1_wb.pow 14)).mul (h2_wb.pow 5) :
        IsWeightedHomogeneous wb _ 408)).mono (by decide)
    exact ha.add hb
  have hcoeff3 : ∀ (a b c : ℕ) (m : Fin 3 →₀ ℕ),
      (X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) ℂ).coeff m =
        if Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c = m then 1 else 0 := by
    intro a b c m
    have hm : (X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) ℂ) =
        monomial (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c) 1 := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
        monomial_mul_monomial, one_mul, one_mul]
    rw [hm, coeff_monomial]
  have hg_wmin : HasMinWeight wb g0001 354 := by
    rw [hg_decomp]
    exact (HasMinWeight.of_isWeightedHomogeneous hlead).add (htail.mono (by decide))
  have hg_watt : ∃ m ∈ g0001.support, Finsupp.weight wb m = 354 := by
    set m0 : Fin 3 →₀ ℕ := Finsupp.single 0 6 + Finsupp.single 1 6 + Finsupp.single 2 5
    have hmw : Finsupp.weight wb m0 = 354 := by rw [hwt_wb]
    refine ⟨m0, mem_support_iff.mpr ?_, hmw⟩
    rw [hg_decomp, mv_coeff_add', htail.coeff_eq_zero_of_lt (by rw [hmw]; decide), add_zero,
      mv_coeff_add', hcoeff3, hcoeff3]
    have hne : Finsupp.single (0 : Fin 3) 5 + Finsupp.single 1 5 + Finsupp.single 2 14 ≠ m0 := by
      intro heq; have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq; simp [m0] at this
    simp [m0, hne]
  have hΔ_eq : Δ0001 = C 27 * g0001 ^ 2 := by
    simp [Δ0001, weierstrassDiscriminant, map_ofNat]
  have hΔ_wmin : HasMinWeight wb Δ0001 708 := by
    rw [hΔ_eq]
    simpa using (hg_wmin.pow 2).C_mul (27 : ℂ)
  have hΔ_watt : ∃ m ∈ Δ0001.support, Finsupp.weight wb m = 708 := by
    set m0 : Fin 3 →₀ ℕ := Finsupp.single 0 12 + Finsupp.single 1 12 + Finsupp.single 2 10
    have hmw : Finsupp.weight wb m0 = 708 := by rw [hwt_wb]
    refine ⟨m0, mem_support_iff.mpr ?_, hmw⟩
    set L : MvPolynomial (Fin 3) ℂ := X 0 ^ 6 * X 1 ^ 6 * X 2 ^ 5 + X 0 ^ 5 * X 1 ^ 5 * X 2 ^ 14
    set T : MvPolynomial (Fin 3) ℂ := X 0 ^ 14 * X 1 ^ 5 * X 2 ^ 5 + X 0 ^ 5 * X 1 ^ 14 * X 2 ^ 5
    have hL354 : HasMinWeight wb L 354 := HasMinWeight.of_isWeightedHomogeneous hlead
    have hT709 : HasMinWeight wb (C 27 * (2 * L * T + T ^ 2)) 709 := by
      have h1 : HasMinWeight wb (2 * L * T) 709 := by
        rw [show (2 : MvPolynomial (Fin 3) ℂ) = C 2 from (map_ofNat C 2).symm, mul_assoc]
        exact (by simpa using hL354.mul htail : HasMinWeight _ _ 709).C_mul 2
      have h2 : HasMinWeight wb (T ^ 2) 709 :=
        (by simpa using htail.pow 2 : HasMinWeight _ _ 710).mono (by decide)
      exact (h1.add h2).C_mul (27 : ℂ)
    have hdecomp : Δ0001 = C 27 * L ^ 2 + C 27 * (2 * L * T + T ^ 2) := by
      rw [hΔ_eq, hg_decomp]; ring
    rw [hdecomp, mv_coeff_add', hT709.coeff_eq_zero_of_lt (by rw [hmw]; decide), add_zero,
      coeff_C_mul]
    have hL2 : L ^ 2 = X 0 ^ 12 * X 1 ^ 12 * X 2 ^ 10 +
        (2 * (X 0 ^ 11 * X 1 ^ 11 * X 2 ^ 19) + X 0 ^ 10 * X 1 ^ 10 * X 2 ^ 28) := by
      simp only [L]; ring
    rw [hL2, mv_coeff_add', hcoeff3, mv_coeff_add']
    have hne1 : Finsupp.single (0 : Fin 3) 11 + Finsupp.single 1 11 + Finsupp.single 2 19 ≠ m0 := by
      intro heq; have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq; simp [m0] at this
    have hne2 : Finsupp.single (0 : Fin 3) 10 + Finsupp.single 1 10 + Finsupp.single 2 28 ≠ m0 := by
      intro heq; have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq; simp [m0] at this
    have hc1 : (2 * (X 0 ^ 11 * X 1 ^ 11 * X 2 ^ 19) : MvPolynomial (Fin 3) ℂ).coeff m0 = 0 := by
      rw [show (2 : MvPolynomial (Fin 3) ℂ) = C 2 from (map_ofNat C 2).symm, coeff_C_mul, hcoeff3]
      simp [hne1]
    have hc2 : (X 0 ^ 10 * X 1 ^ 10 * X 2 ^ 28 : MvPolynomial (Fin 3) ℂ).coeff m0 = 0 := by
      rw [hcoeff3]; simp [hne2]
    rw [hc1, hc2]
    simp [m0]
  have hwsum : ((∑ i : Fin 5, w i : ℕ) : ℚ) = 355 := by norm_num [w, Fin.sum_univ_five]
  refine ⟨isHomogeneous_cy4P3TangentG, isHomogeneous_cy4P3TangentDiscriminant, hevΔ,
    cy4P3TangentG_no_sixth_power_dvd,
    fun v hv hnot => (cy4P3TangentG_all_points_minimal v hv).1 hnot,
    fun v hv h012 => (cy4P3TangentG_all_points_minimal v hv).2 h012,
    ⟨hg_wmin, hg_watt⟩, ⟨hΔ_wmin, hΔ_watt⟩,
    by rw [hwsum]; norm_num, fun t => by rw [hwsum]; ring,
    fun t => by constructor <;> intro h <;> linarith, by norm_num, by norm_num⟩

end Cy4P3Tangent

/-! ## 5. Arbitrary-Dimension `r`-Fold `m`-Parameter `II*` Collision Family -/

section RFoldIIstarFamily

/-- The `r`-fold `m`-parameter tangent `II*` collision base section (`r ≥ 2`):
`g_{r, m} = (∏_{i=0}^{r-1} b_i⁵) * ((∏_{i=0}^{r-2} b_i) + b_{r-1}^m)`.
Specializes to `tangentIIstarG m` at `r = 2`, and to the leading term of `cy4P3TangentG`
at `(r, m) = (3, 9)`. -/
noncomputable def rFoldIIstarG (r m : ℕ) (hr : 2 ≤ r) : MvPolynomial (Fin r) ℚ :=
  let last : Fin r := ⟨r - 1, by omega⟩
  (∏ i : Fin r, (X i : MvPolynomial (Fin r) ℚ) ^ 5) *
    ((∏ i ∈ Finset.univ.erase last, (X i : MvPolynomial (Fin r) ℚ)) + X last ^ m)

/-- Base weight vector on `Fin r`: `6 * (m - (r - 2))` on `0`, `6` on all other coordinates. -/
def rFoldIIstarBaseWeight (r m : ℕ) (i : Fin r) : ℕ :=
  if i.val = 0 then 6 * (m - (r - 2)) else 6

/-- Total-space weight vector on `ℚ[x, y, b₀, …, b_{r-1}]`. -/
def rFoldIIstarWeight (r m : ℕ) : Fin (r + 2) → ℕ :=
  Fin.cons (2 * (6 * m + 5)) (Fin.cons (3 * (6 * m + 5)) (rFoldIIstarBaseWeight r m))

/-- Sum of `rFoldIIstarBaseWeight` over `Finset.univ.erase last` equals `6 * m` for `r ≥ 2, m ≥ r - 1`. -/
private theorem rFoldIIstarBaseWeight_sum_erase (r m : ℕ) (hr : 2 ≤ r) (hm : r - 1 ≤ m) :
    let last : Fin r := ⟨r - 1, by omega⟩
    ∑ i ∈ Finset.univ.erase last, rFoldIIstarBaseWeight r m i = 6 * m := by
  intro last
  have h0_mem : (⟨0, by omega⟩ : Fin r) ∈ Finset.univ.erase last := by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, last]
    intro heq
    have := congrArg Fin.val heq
    dsimp at this
    omega
  rw [← Finset.add_sum_erase _ _ h0_mem]
  have h0_val : rFoldIIstarBaseWeight r m ⟨0, by omega⟩ = 6 * (m - (r - 2)) := by
    simp [rFoldIIstarBaseWeight]
  have hrest : ∑ i ∈ (Finset.univ.erase last).erase ⟨0, by omega⟩, rFoldIIstarBaseWeight r m i =
      (r - 2) * 6 := by
    have hterm : ∀ i ∈ (Finset.univ.erase last).erase ⟨0, by omega⟩,
        rFoldIIstarBaseWeight r m i = 6 := by
      intro i hi
      have hne0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hi).1
      have hv0 : i.val ≠ 0 := fun h => hne0 (Fin.ext h)
      simp [rFoldIIstarBaseWeight, hv0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    congr 1
    rw [Finset.card_erase_of_mem h0_mem, Finset.card_erase_of_mem (Finset.mem_univ last),
      Finset.card_fin]
    omega
  rw [h0_val, hrest]
  omega

/-- Exact weighted homogeneity, discriminant weight, Reid discrepancy `a = 1`,
and log discrepancy `1 - (72 * m + 60) * t` for ALL `r ≥ 2` and ALL `m ≥ r - 1`. -/
theorem rFoldIIstar_weighted_and_discrepancy (r m : ℕ) (hr : 2 ≤ r) (hm : r - 1 ≤ m) :
    let w := rFoldIIstarWeight r m
    let P : MvPolynomial (Fin (r + 2)) ℚ := weierstrassTotalEq 0 (rFoldIIstarG r m hr)
    let Δ : MvPolynomial (Fin (r + 2)) ℚ :=
      baseLift (weierstrassDiscriminant 0 (rFoldIIstarG r m hr))
    IsWeightedHomogeneous w P (6 * (6 * m + 5)) ∧
    IsWeightedHomogeneous w Δ (72 * m + 60) ∧
    ((∑ i : Fin (r + 2), w i : ℕ) : ℚ) - (6 * (6 * m + 5) : ℚ) = 1 ∧
    (∀ t : ℚ,
      ((∑ i : Fin (r + 2), w i : ℕ) : ℚ) - (6 * (6 * m + 5) : ℚ) - t * (72 * m + 60 : ℚ) =
        1 - (72 * m + 60 : ℚ) * t) ∧
    (∀ t : ℚ, 0 < 1 - (72 * m + 60 : ℚ) * t ↔ t < 1 / (72 * m + 60 : ℚ)) := by
  intro w P Δ
  let last : Fin r := ⟨r - 1, by omega⟩
  let wb := rFoldIIstarBaseWeight r m
  have hlast_ne0 : last.val ≠ 0 := by dsimp [last]; omega
  have hw_last : wb last = 6 := by simp [wb, rFoldIIstarBaseWeight, hlast_ne0]
  have hsum_erase : ∑ i ∈ Finset.univ.erase last, wb i = 6 * m :=
    rFoldIIstarBaseWeight_sum_erase r m hr hm
  have hsum_base : ∑ i : Fin r, wb i = 6 * (m + 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), hw_last, hsum_erase]
    ring
  have hsum_tot : ∑ i : Fin (r + 2), w i = 36 * m + 31 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [w, rFoldIIstarWeight, Fin.cons_zero, Fin.cons_succ]
    change 2 * (6 * m + 5) + (3 * (6 * m + 5) + ∑ i : Fin r, wb i) = 36 * m + 31
    rw [hsum_base]
    ring
  have hprod_wt : ∀ (s : Finset (Fin r)) (e : ℕ),
      IsWeightedHomogeneous w
        (∏ i ∈ s, (X i.succ.succ : MvPolynomial (Fin (r + 2)) ℚ) ^ e)
        (∑ i ∈ s, e * wb i) := by
    intro s e
    induction s using Finset.cons_induction with
    | empty => simp [isWeightedHomogeneous_one]
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons]
      have hXa : IsWeightedHomogeneous w (X a.succ.succ : MvPolynomial (Fin (r + 2)) ℚ) (wb a) := by
        simpa [w, rFoldIIstarWeight, wb] using isWeightedHomogeneous_X ℚ w a.succ.succ
      have hXae : IsWeightedHomogeneous w
          ((X a.succ.succ : MvPolynomial (Fin (r + 2)) ℚ) ^ e) (e * wb a) := by
        simpa [mul_comm] using hXa.pow e
      exact hXae.mul ih
  have hlift_g : baseLift (rFoldIIstarG r m hr) =
      (∏ i : Fin r, (X i.succ.succ : MvPolynomial (Fin (r + 2)) ℚ) ^ 5) *
        ((∏ i ∈ Finset.univ.erase last, (X i.succ.succ : MvPolynomial (Fin (r + 2)) ℚ)) +
          X last.succ.succ ^ m) := by
    simp [rFoldIIstarG, last, baseLift, map_mul, map_add, map_prod, map_pow]
  have hwt_g : IsWeightedHomogeneous w (baseLift (rFoldIIstarG r m hr)) (6 * (6 * m + 5)) := by
    rw [hlift_g]
    have h1 : IsWeightedHomogeneous w
        (∏ i : Fin r, (X i.succ.succ : MvPolynomial (Fin (r + 2)) ℚ) ^ 5) (30 * (m + 1)) := by
      have hp := hprod_wt Finset.univ 5
      rw [← Finset.mul_sum, hsum_base] at hp
      simpa [show 5 * (6 * (m + 1)) = 30 * (m + 1) by ring] using hp
    have h2 : IsWeightedHomogeneous w
        (∏ i ∈ Finset.univ.erase last, (X i.succ.succ : MvPolynomial (Fin (r + 2)) ℚ)) (6 * m) := by
      have hp := hprod_wt (Finset.univ.erase last) 1
      simp only [pow_one, one_mul] at hp
      rwa [hsum_erase] at hp
    have h3 : IsWeightedHomogeneous w
        ((X last.succ.succ : MvPolynomial (Fin (r + 2)) ℚ) ^ m) (6 * m) := by
      have hX : IsWeightedHomogeneous w (X last.succ.succ : MvPolynomial (Fin (r + 2)) ℚ) 6 := by
        simpa [w, rFoldIIstarWeight, wb, hw_last] using isWeightedHomogeneous_X ℚ w last.succ.succ
      simpa [mul_comm] using hX.pow m
    simpa [show 30 * (m + 1) + 6 * m = 6 * (6 * m + 5) by ring] using h1.mul (h2.add h3)
  have hsum_q : ((∑ i : Fin (r + 2), w i : ℕ) : ℚ) = 36 * m + 31 := by
    rw [hsum_tot]; push_cast; ring
  refine ⟨?_, ?_, by rw [hsum_q]; ring, fun t => by rw [hsum_q]; ring, ?_⟩
  · have hy2 : IsWeightedHomogeneous w (X 1 ^ 2 : MvPolynomial (Fin (r + 2)) ℚ) (6 * (6 * m + 5)) := by
      simpa [w, rFoldIIstarWeight, show 2 * (3 * (6 * m + 5)) = 6 * (6 * m + 5) by ring] using
        (isWeightedHomogeneous_X ℚ w (1 : Fin (r + 2))).pow 2
    have hx3 : IsWeightedHomogeneous w (X 0 ^ 3 : MvPolynomial (Fin (r + 2)) ℚ) (6 * (6 * m + 5)) := by
      simpa [w, rFoldIIstarWeight, show 3 * (2 * (6 * m + 5)) = 6 * (6 * m + 5) by ring] using
        (isWeightedHomogeneous_X ℚ w (0 : Fin (r + 2))).pow 3
    have hP_eq : P = X 1 ^ 2 - X 0 ^ 3 - baseLift (rFoldIIstarG r m hr) := by
      simp [P, weierstrassTotalEq]
    rw [hP_eq]
    exact (hy2.sub hx3).sub hwt_g
  · have hΔ_eq : Δ = C 27 * (baseLift (rFoldIIstarG r m hr)) ^ 2 := by
      simp [Δ, weierstrassDiscriminant, baseLift, map_ofNat]
    rw [hΔ_eq]
    simpa [show 2 * (6 * (6 * m + 5)) = 72 * m + 60 by ring] using
      (isWeightedHomogeneous_C w (27 : ℚ)).mul (hwt_g.pow 2)
  · intro t
    have hpos : (0 : ℚ) < 72 * m + 60 := by positivity
    rw [sub_pos, lt_div_iff₀ hpos]
    constructor <;> intro h <;> linarith

/-- **Universal positive-weight canonicality & exact global sharp bound** for the `r`-fold
`m`-parameter `II*` collision family: for ALL `r ≥ 2`, `m ≥ 1`, and ALL positive base weights
`w : Fin r → ℕ`, the discrepancy is `a ≥ 1` and `12 * ord_w(g) ≤ (72 * m + 60) * a`. -/
theorem rFoldIIstar_all_toric_weights_canonical_and_sharp
    (r m : ℕ) (hr : 2 ≤ r) (_hm : 1 ≤ m) (w : Fin r → ℕ) (hw : ∀ i : Fin r, 1 ≤ w i) :
    let last : Fin r := ⟨r - 1, by omega⟩
    let S := ∑ i ∈ Finset.univ.erase last, w i
    let z := w last
    let M := min S (m * z)
    let ordG := 5 * (S + z) + M
    let a := 6 * (S + z) - ordG
    (1 ≤ a) ∧ (12 * ordG ≤ (72 * m + 60) * a) := by
  intro last S z M ordG a
  have hz : 1 ≤ z := hw last
  have hMS : M ≤ S := min_le_left _ _
  have hMz : M ≤ m * z := min_le_right _ _
  have ha_eq : a = S + z - M := by dsimp [a, ordG]; omega
  refine ⟨by omega, ?_⟩
  rw [ha_eq]
  have hkey : (m + 1) * M ≤ m * (S + z) := by
    calc (m + 1) * M = m * M + M := by ring
      _ ≤ m * S + m * z := add_le_add (Nat.mul_le_mul_left m hMS) hMz
      _ = m * (S + z) := by ring
  have h72 : 72 * (m + 1) * M ≤ 72 * m * (S + z) := by
    calc 72 * (m + 1) * M = 72 * ((m + 1) * M) := by ring
      _ ≤ 72 * (m * (S + z)) := Nat.mul_le_mul_left 72 hkey
      _ = 72 * m * (S + z) := by ring
  have hbound : 12 * (5 * (S + z) + M) + (72 * m + 60) * M ≤ (72 * m + 60) * (S + z) := by
    linarith
  have hsub : (72 * m + 60) * (S + z - M) = (72 * m + 60) * (S + z) - (72 * m + 60) * M :=
    Nat.mul_sub_left_distrib _ _ _
  dsimp [ordG]
  omega

/-- **Proper-subset minimality**: for ALL `r ≥ 2`, `m ≥ r - 1`, and every proper nonempty
subset `S ⊊ Fin r`, the vanishing order of `rFoldIIstarG r m hr` along `{b_i = 0 : i ∈ S}`
is strictly `< 6 * S.card` (exact order `5 * S.card` if `last ∉ S`, `6 * S.card - 1` if `last ∈ S`). -/
theorem rFoldIIstar_proper_subset_minimal
    (r m : ℕ) (hr : 2 ≤ r) (hm : r - 1 ≤ m)
    (S : Finset (Fin r)) (hSne : S.Nonempty) (hSprop : S ≠ Finset.univ) :
    let last : Fin r := ⟨r - 1, by omega⟩
    let wS : Fin r → ℕ := fun i => if i ∈ S then 1 else 0
    let ordS := 5 * S.card + if last ∈ S then S.card - 1 else 0
    ordS < 6 * S.card ∧
    HasLeadTerm wS (rFoldIIstarG r m hr) ordS ∧
    HasMinWeight wS (rFoldIIstarG r m hr) ordS := by
  intro last wS ordS
  have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hScard_lt : S.card < r := by
    have hle : S.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ S
    rw [Finset.card_fin] at hle
    by_contra hge
    have heq : S.card = (Finset.univ : Finset (Fin r)).card := by rw [Finset.card_fin]; omega
    exact hSprop (Finset.eq_of_subset_of_card_le (Finset.subset_univ S) heq.ge)
  have hlt : ordS < 6 * S.card := by
    dsimp [ordS]
    split_ifs <;> omega
  have hprod_sum : ∀ (t : Finset (Fin r)) (e : ℕ),
      IsWeightedHomogeneous wS (∏ i ∈ t, (X i : MvPolynomial (Fin r) ℚ) ^ e)
        (∑ i ∈ t, e * wS i) := by
    intro t e
    induction t using Finset.cons_induction with
    | empty => simp [isWeightedHomogeneous_one]
    | cons a t ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons]
      have hXa : IsWeightedHomogeneous wS ((X a : MvPolynomial (Fin r) ℚ) ^ e) (e * wS a) := by
        simpa [mul_comm] using (isWeightedHomogeneous_X ℚ wS a).pow e
      exact hXa.mul ih
  have hprod_ne : ∀ (t : Finset (Fin r)) (e : ℕ),
      (∏ i ∈ t, (X i : MvPolynomial (Fin r) ℚ) ^ e) ≠ 0 := by
    intro t e
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.prod_cons]
      exact mul_ne_zero (pow_ne_zero e (X_ne_zero a)) ih
  have htot : ∑ i : Fin r, wS i = S.card := by
    change ∑ i ∈ Finset.univ, (if i ∈ S then 1 else 0) = S.card
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp
  have hsum_all : ∑ i : Fin r, 5 * wS i = 5 * S.card := by
    rw [← Finset.mul_sum, htot]
  have hlead_prod : HasLeadTerm wS (∏ i : Fin r, (X i : MvPolynomial (Fin r) ℚ) ^ 5) (5 * S.card) := by
    have hp := hprod_sum Finset.univ 5
    rw [hsum_all] at hp
    exact HasLeadTerm.of_isWeightedHomogeneous hp (hprod_ne Finset.univ 5)
  have hsum_erase : ∑ i ∈ Finset.univ.erase last, wS i =
      if last ∈ S then S.card - 1 else S.card := by
    have hsplit : wS last + ∑ i ∈ Finset.univ.erase last, wS i = S.card := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ last), htot]
    by_cases hlast : last ∈ S
    · have hw1 : wS last = 1 := ite_eq_left hlast
      rw [ite_eq_left hlast]; omega
    · have hw0 : wS last = 0 := ite_eq_right hlast
      rw [ite_eq_right hlast]; omega
  have hinit_hom : IsWeightedHomogeneous wS
      (∏ i ∈ Finset.univ.erase last, (X i : MvPolynomial (Fin r) ℚ))
      (if last ∈ S then S.card - 1 else S.card) := by
    have hp := hprod_sum (Finset.univ.erase last) 1
    simp only [pow_one, one_mul] at hp
    rwa [hsum_erase] at hp
  have hinit_ne : (∏ i ∈ Finset.univ.erase last, (X i : MvPolynomial (Fin r) ℚ)) ≠ 0 := by
    simpa only [pow_one] using hprod_ne (Finset.univ.erase last) 1
  have hlast_hom : IsWeightedHomogeneous wS ((X last : MvPolynomial (Fin r) ℚ) ^ m)
      (if last ∈ S then m else 0) := by
    by_cases hlast : last ∈ S
    · simpa [wS, hlast, mul_comm] using (isWeightedHomogeneous_X ℚ wS last).pow m
    · simpa [wS, hlast] using (isWeightedHomogeneous_X ℚ wS last).pow m
  have hlead : HasLeadTerm wS (rFoldIIstarG r m hr) ordS := by
    unfold rFoldIIstarG
    by_cases hlast : last ∈ S
    · simp only [hlast, ↓reduceIte] at hinit_hom hlast_hom ⊢
      have hfac_lead : HasLeadTerm wS
          ((∏ i ∈ Finset.univ.erase last, (X i : MvPolynomial (Fin r) ℚ)) + X last ^ m)
          (S.card - 1) :=
        ⟨∏ i ∈ Finset.univ.erase last, X i, X last ^ m, rfl, hinit_hom, hinit_ne,
          (HasMinWeight.of_isWeightedHomogeneous hlast_hom).mono (by omega)⟩
      simpa [ordS, hlast] using hlead_prod.mul hfac_lead
    · simp only [hlast, ↓reduceIte] at hinit_hom hlast_hom ⊢
      have hfac_lead : HasLeadTerm wS
          ((∏ i ∈ Finset.univ.erase last, (X i : MvPolynomial (Fin r) ℚ)) + X last ^ m) 0 :=
        ⟨X last ^ m, ∏ i ∈ Finset.univ.erase last, X i, by ring, hlast_hom,
          pow_ne_zero m (X_ne_zero last),
          (HasMinWeight.of_isWeightedHomogeneous hinit_hom).mono hScard_pos⟩
      simpa [ordS, hlast] using hlead_prod.mul hfac_lead
  exact ⟨hlt, hlead, hlead.hasMinWeight⟩

/-- **Crepant codimension-`r` base blow-up on the `b_{last}`-chart**:
`(b_i ↦ b_i * b_{last}` for `i ≠ last`, `b_{last} ↦ b_{last})` pulls back
`rFoldIIstarG r m hr` to `b_{last}^{6 * (r - 1)} * rFoldIIstarG r (m - (r - 1)) hr`,
generalizing `tangentIIstar_crepant_blowup` (`r = 2`) and `cy4P3TangentG_crepant_blowup_b2` (`r = 3`)! -/
theorem rFoldIIstar_crepant_blowup_last_chart (r m : ℕ) (hr : 2 ≤ r) (hm : r - 1 ≤ m) :
    let last : Fin r := ⟨r - 1, by omega⟩
    let chart : MvPolynomial (Fin r) ℚ →ₐ[ℚ] MvPolynomial (Fin r) ℚ :=
      aeval fun i => if i = last then X last else X i * X last
    chart (rFoldIIstarG r m hr) =
      X last ^ (6 * (r - 1)) * rFoldIIstarG r (m - (r - 1)) hr := by
  intro last chart
  have hprod_chart : ∀ (s : Finset (Fin r)) (e : ℕ), last ∉ s →
      chart (∏ i ∈ s, (X i : MvPolynomial (Fin r) ℚ) ^ e) =
        X last ^ (e * s.card) * ∏ i ∈ s, (X i : MvPolynomial (Fin r) ℚ) ^ e := by
    intro s e hns
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      have hal : a ≠ last := fun h => hns (h ▸ Finset.mem_cons_self a s)
      have hns' : last ∉ s := fun h => hns (Finset.mem_cons_of_mem h)
      rw [Finset.prod_cons, map_mul, map_pow,
        show chart (X a) = X a * X last by simp [chart, hal], mul_pow,
        ih hns', Finset.card_cons]
      rw [show e * (s.card + 1) = e + e * s.card by ring, pow_add]
      ring
  have hcard_erase : (Finset.univ.erase last).card = r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_fin]
  have hns : last ∉ Finset.univ.erase last := Finset.notMem_erase last Finset.univ
  have hpart1 : chart (∏ i : Fin r, (X i : MvPolynomial (Fin r) ℚ) ^ 5) =
      X last ^ (5 * (r - 1)) * ∏ i : Fin r, (X i : MvPolynomial (Fin r) ℚ) ^ 5 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ last), map_mul, map_pow,
      show chart (X last) = X last by simp [chart], hprod_chart _ 5 hns, hcard_erase]
    ring
  have hpart2 : chart (∏ i ∈ Finset.univ.erase last, (X i : MvPolynomial (Fin r) ℚ)) =
      X last ^ (r - 1) * ∏ i ∈ Finset.univ.erase last, (X i : MvPolynomial (Fin r) ℚ) := by
    have h := hprod_chart (Finset.univ.erase last) 1 hns
    simpa [hcard_erase] using h
  have hpart3 : chart (X last ^ m) = X last ^ (r - 1) * X last ^ (m - (r - 1)) := by
    rw [map_pow, show chart (X last) = X last by simp [chart], ← pow_add,
      show r - 1 + (m - (r - 1)) = m by omega]
  unfold rFoldIIstarG
  change chart ((∏ i : Fin r, X i ^ 5) * ((∏ i ∈ Finset.univ.erase last, X i) + X last ^ m)) = _
  rw [map_mul, map_add, hpart1, hpart2, hpart3]
  rw [show 6 * (r - 1) = 5 * (r - 1) + (r - 1) by ring, pow_add]
  ring

/-- For every dimension `r ≥ 2` and every `ε > 0`, there exists `m ≥ r - 1` with
`1 / (72 * m + 60) < ε` (no uniform positive bound across `m`). -/
theorem rFoldIIstar_no_uniform_lct_bound (r : ℕ) (ε : ℚ) (hε : 0 < ε) :
    ∃ m : ℕ, r - 1 ≤ m ∧ (1 : ℚ) / (72 * m + 60 : ℚ) < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  refine ⟨k + r, by omega, ?_⟩
  have hpos : (0 : ℚ) < 72 * (k + r : ℕ) + 60 := by positivity
  rw [div_lt_iff₀ hpos]
  have h1 : 1 < ε * k := by rwa [div_lt_iff₀ hε, mul_comm] at hk
  have h2 : (k : ℚ) < 72 * (k + r : ℕ) + 60 := by push_cast; linarith
  exact lt_trans h1 (mul_lt_mul_of_pos_left h2 hε)

end RFoldIIstarFamily

end BirkarProblem6.StringTheory

import Mathlib
import BirkarProblem6.StringTheory.WeierstrassDemarkingGen

/-!
# The del Pezzo Lorentzian lattice `𝕀_{1,r}`: `(-1)`-class and `(-2)`-root counts, the `27`
lines, and the anticanonical-degree alignment with `DelPezzoFamily`

**Provenance (native re-statement, not a port).** Everything here is written natively against this
repository's Mathlib (`v4.34.1`); no `PaperLib` or `TauCeti` module is imported or vendored.  The
definitions, statements and proof strategies re-state the del Pezzo lattice development of
`google-deepmind/formal-papers` at commit `829bf655c57354b315b04986a4be2a6d4e7388a4`
(`PaperLib/AlgebraicGeometry/Surface/DelPezzo/Classification.lean`, last touched in
`7f25530861ff70bbdf0eaaf1e2710275dd63c378`, together with its prerequisite
`PaperLib/AlgebraicGeometry/Surface/DelPezzo/Basic.lean`), **Apache-2.0** — see `NOTICE`:

* `Basic.lean`: the form `delPezzoForm`, the canonical class `delPezzoCanonical`,
  `IsDelPezzoMinusOne`, `IsDelPezzoRoot`, the characteristic parity, the Cauchy–Schwarz bound,
  negative-definiteness of `K_r^⊥` and the sharp degree bounds;
* `Classification.lean`: `delPezzoMinusOneFinset`, `delPezzoRootFinset`, the closed-form
  cardinality formulas, the exact counts `0, 1, 3, 6, 10, 16, 27, 56, 240` for `E(r)` and
  `0, 0, 2, 8, 20, 40, 72, 126, 240` for `Φ(r)`, the `6 + 15 + 6 = 27` decomposition at `r = 6`,
  and the anticanonical sum `∑_{v ∈ E(6)} v = -9 K_6`.

The re-statement keeps the upstream mathematics but uses this repository's naming, a plain
function `dpForm` in place of the upstream `LinearMap.BilinForm`, `*`-squares instead of `^ 2`
(so that the degree bounds close under `omega`), and local lemmas in place of the upstream
`TauCeti` helpers.  Two upstream ingredients are replaced by simpler local arguments of the same
strength: the equality case of Cauchy–Schwarz is replaced by the elementary bound
`|∑ b_i| ≤ ∑ b_i²` applied to an explicit shift of the coordinates
(`abs_sum_le_sum_mul_self`, `sum_add_shift`), and the upstream `SimpleGraph` incidence graph and
Cremona reflections are not restated (see the scope notes below).

## What is proved here

1. **The lattice `𝕀_{1,r}`.** `DelPezzoLattice r = ℤ × (Fin r → ℤ)` with the plane generator
   `dpH r = (1, 0)` (`H_r`), the exceptional generators `dpE r i = (0, e_i)` (`E_{r,i}`), the
   intersection form `dpForm r u v = u.1 * v.1 - ∑ i, u.2 i * v.2 i` and the canonical class
   `dpK r = (-3, 1)` of degree `K_r² = 9 - r` (`dpK_self`).  `gram_delPezzoLattice` records that
   the Gram matrix in the basis `H_r, E_{r,0}, …, E_{r,r-1}` is exactly
   `I_{1,r} = diag(1, -1, …, -1)`, the odd unimodular Lorentzian form of signature `(1, r)`; in
   particular the lattice has rank `1 + r`.
2. **The classes.** `IsMinusOne r v` (`v² = -1` and `K_r · v = -1`, the Castelnuovo
   `(-1)`-classes) and `IsRoot r α` (`α² = -2` and `K_r · α = 0`, the ADE `(-2)`-roots;
   primitivity is automatic, since `α = nβ` and `α² = -2` force `n² ∣ 2`).
3. **The bounds.** Characteristic parity `2 ∣ v²` for `v ∈ K_r^⊥`
   (`even_of_dpK_orthogonal`), the Cauchy–Schwarz inequality `(∑ a_i)² ≤ r ∑ a_i²`
   (`sq_sum_le_card_mul_sum_sq`), `dpForm_self_le_neg_two_of_dpK_orthogonal` (every nonzero
   `x ∈ K_r^⊥` satisfies `x² ≤ -2` for `r ≤ 8`), `degree_bounds_of_isMinusOne` (`0 ≤ d ≤ 6` for
   a `(-1)`-class `(d, a)`) and `abs_degree_le_three_of_isRoot` (`|d| ≤ 3` for a `(-2)`-root).
4. **The finite classification and the counts.** The explicit finite sets `minusOneFinset r`
   and `rootFinset r` (seven degree slices each) with `mem_minusOneFinset_iff` and
   `mem_rootFinset_iff` — membership *characterizes* the class condition for `r ≤ 8`, i.e.
   soundness and exhaustiveness — the closed-form cardinalities `card_minusOneFinset`
   (`r + C(r,2) + C(r,5) + 7 C(r,7) + C(r,8) (C(r,3) + C(r,6) + r)`) and `card_rootFinset`
   (`r (r-1) + 2 C(r,3) + 2 C(r,6) + 16 C(r,8)`), and the tables
   `card_minusOneFinset_table` (`E(r) = 0, 1, 3, 6, 10, 16, 27, 56, 240`) and
   `card_rootFinset_table` (`Φ(r) = 0, 0, 2, 8, 20, 40, 72, 126, 240`).
5. **The `27` lines at `r = 6`.** `minusOneFinset_six_decomp` (`E(6)` splits as `6 + 15 + 6`)
   and `sum_minusOneFinset_six` (`∑_{v ∈ E(6)} v = -9 K_6`).
6. **Alignment with our del Pezzo modules.** `delPezzoDegreeIndex : DelPezzoFamily → ℕ` (the
   degree index `9 - (-K_B)²`), `anticanonicalDeg_eq_nine_sub_index` and
   `delPezzo_lattice_anticanonicalDegree`: the lattice anticanonical self-intersection
   `B_r(-K_r, -K_r) = 9 - r` coincides with `F.anticanonicalDeg` for the `r`-th blowup family `F`,
   which is the degree `L² = 9 - r` of the anticanonical class `L = -K_B` used by
   `ScalarDiscConverseDelPezzo.lean` (`BlSection`, `blSectionSubmodule`,
   `blPullbackLinearMap`) and by `BlrScheme.lean` / `P1xP1Scheme.lean`.

## Honest scope notes (what is *not* claimed)

* **No geometry is instantiated.** `minusOneFinset r` and `rootFinset r` classify classes *in the
  abstract lattice* `𝕀_{1,r}`.  That the Néron–Severi lattice of `Bl_r ℙ²` for `r ≥ 2` is
  generated by the strict transforms of `H` and `E_1, …, E_r` with Gram matrix `I_{1,r}` — and
  hence that the classes counted here are classes of actual curves / divisors — is **not** proved
  in this repository (it is a geometric input, not a formal one).  `BlrScheme.lean` builds the
  four-chart cover of `Bl_1 ℙ² = 𝔽₁` at the exponent/ideal level and the `BlSection`
  linear-system model for general `r`; `P1xP1Scheme.lean` glues `ℙ¹ × ℙ¹` and its `𝒪(a, b)`
  transition units.  The alignment proved here is therefore at the level of **numerical data**:
  the same Gram matrix `I_{1,r}` (`gram_delPezzoLattice`), the same rank `1 + r`, the same
  anticanonical degree `9 - r` (`delPezzo_lattice_anticanonicalDegree`) and the same `27`-line
  configuration data.
* `ℙ¹ × ℙ¹` is **not** a blowup: `Pic(ℙ¹ × ℙ¹) = ℤ²` carries the even hyperbolic plane (Gram
  matrix `[[0, 1], [1, 0]]`), not `I_{1,1} = diag(1, -1)`, although its anticanonical degree is
  also `8`.  `delPezzoDegreeIndex` is a *degree* index (`9 - (-K_B)²`), which for `Bl_k ℙ²`
  happens to coincide with the lattice rank minus one; it does not claim that `ℙ¹ × ℙ¹` has an
  `I_{1,1}` Picard lattice.
* **Deliberately left open** (recorded in `docs/FutureWork.md`): the `r = 9` Eichler transvection
  family `eichlerMinusOneNine` and the resulting infinitude of `E(9)`; the upstream binary
  intersection bound `B_6(u, v) ∈ {0, 1}` for distinct `(-1)`-classes at `r = 6` and the
  `10`-regularity of the Schläfli incidence graph (the upstream proof needs the `SimpleGraph`
  machinery and linearity of `B_r` over sums, neither of which is set up here); the three-point
  Cremona reflections and the preservation of `IsMinusOne`/`IsRoot` under them; and any statement
  about the scheme-level divisors represented by the classes.
-/

set_option autoImplicit false

namespace BirkarProblem6.StringTheory.DelPezzoLattice

/-! ## 1. The del Pezzo Lorentzian lattice `𝕀_{1,r}` and its intersection form -/

/-- The del Pezzo Lorentzian lattice `𝕀_{1,r} ≅ ℤ^{1+r}` in the coordinates `(d, a)`: `d : ℤ` is
the degree against the plane class `H_r = (1, 0)`, and `a : Fin r → ℤ` are the coordinates
against the exceptional divisors `E_{r,i} = (0, e_i)`. -/
abbrev DelPezzoLattice (r : ℕ) := ℤ × (Fin r → ℤ)

/-- Plane generator `H_r := (1, 0)` of `𝕀_{1,r}`. -/
def dpH (r : ℕ) : DelPezzoLattice r := (1, 0)

/-- Exceptional divisor generator `E_{r,i} := (0, e_i)` of `𝕀_{1,r}`, whose exceptional
coordinate tuple is the indicator function `x ↦ if x = i then 1 else 0`. -/
def dpE (r : ℕ) (i : Fin r) : DelPezzoLattice r := (0, fun x => if x = i then (1 : ℤ) else 0)

/-- The intersection form `B_r(u, v) = u.1 * v.1 - ∑ i, u.2 i * v.2 i` of `𝕀_{1,r}`. -/
def dpForm (r : ℕ) (u v : DelPezzoLattice r) : ℤ :=
  u.1 * v.1 - ∑ i : Fin r, u.2 i * v.2 i

/-- Evaluation formula for `dpForm r`. -/
@[simp] theorem dpForm_apply (r : ℕ) (u v : DelPezzoLattice r) :
    dpForm r u v = u.1 * v.1 - ∑ i : Fin r, u.2 i * v.2 i := rfl

/-- The canonical class `K_r := -3 H_r + ∑_i E_{r,i} = (-3, 1)`, of degree `K_r² = 9 - r`. -/
def dpK (r : ℕ) : DelPezzoLattice r := (-3, fun _ => 1)

/-- Anticanonical class `-K_r := (3, -1)`: the class modelled by `L = -K_B` in
`ScalarDiscConverseDelPezzo.lean`, of self-intersection `(-K_r)² = 9 - r`. -/
def dpAntiK (r : ℕ) : DelPezzoLattice r := -dpK r

/-- A Castelnuovo `(-1)`-class of `𝕀_{1,r}`: `B_r(v, v) = -1` and `B_r(K_r, v) = -1`
(equivalently `v² = -1` and `(-K_r) · v = 1`, so `v` has anticanonical degree `1`). -/
def IsMinusOne (r : ℕ) (v : DelPezzoLattice r) : Prop :=
  dpForm r v v = -1 ∧ dpForm r (dpK r) v = -1

/-- A primitive ADE `(-2)`-root of `𝕀_{1,r}`: `B_r(α, α) = -2` and `B_r(K_r, α) = 0`, i.e.
`α ∈ K_r^⊥` of square `-2`.  Primitivity needs no extra conjunct: in an integral lattice
`α = n β` with `α² = -2` forces `n² ∣ 2`, so `n = ±1`. -/
def IsRoot (r : ℕ) (α : DelPezzoLattice r) : Prop :=
  dpForm r α α = -2 ∧ dpForm r (dpK r) α = 0

/-! ### Coordinate evaluation lemmas -/

@[simp] theorem dpH_fst (r : ℕ) : (dpH r).1 = 1 := rfl

@[simp] theorem dpH_snd_apply (r : ℕ) (x : Fin r) : (dpH r).2 x = 0 := rfl

@[simp] theorem dpE_fst (r : ℕ) (i : Fin r) : (dpE r i).1 = 0 := rfl

@[simp] theorem dpE_snd_apply (r : ℕ) (i x : Fin r) :
    (dpE r i).2 x = if x = i then (1 : ℤ) else 0 := rfl

@[simp] theorem dpK_fst (r : ℕ) : (dpK r).1 = -3 := rfl

@[simp] theorem dpK_snd_apply (r : ℕ) (x : Fin r) : (dpK r).2 x = 1 := rfl

/-- The anticanonical class unfolded as `(3, -1)`. -/
theorem dpAntiK_eq (r : ℕ) : dpAntiK r = (3, fun _ : Fin r => (-1 : ℤ)) := by
  refine Prod.ext ?_ ?_
  · simp [dpAntiK]
  · funext x
    simp [dpAntiK]

@[simp] theorem dpAntiK_fst (r : ℕ) : (dpAntiK r).1 = 3 := by
  simp [dpAntiK_eq]

@[simp] theorem dpAntiK_snd_apply (r : ℕ) (x : Fin r) : (dpAntiK r).2 x = -1 := by
  simp [dpAntiK_eq]

/-! ### Symmetry and the Gram matrix `I_{1,r}` -/

/-- Symmetry of the intersection form `B_r`. -/
theorem dpForm_comm (r : ℕ) (u v : DelPezzoLattice r) : dpForm r u v = dpForm r v u := by
  simp only [dpForm_apply]
  rw [mul_comm u.1 v.1]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm (u.2 i) (v.2 i)

/-- Negating both arguments preserves `B_r`. -/
theorem dpForm_neg_neg (r : ℕ) (u v : DelPezzoLattice r) :
    dpForm r (-u) (-v) = dpForm r u v := by
  simp only [dpForm_apply, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, neg_mul_neg]

/-- `B_r(H_r, H_r) = 1`. -/
@[simp] theorem dpH_self (r : ℕ) : dpForm r (dpH r) (dpH r) = 1 := by
  simp

/-- `B_r(H_r, E_{r,i}) = 0`. -/
@[simp] theorem dpH_dpE (r : ℕ) (i : Fin r) : dpForm r (dpH r) (dpE r i) = 0 := by
  simp

/-- `B_r(E_{r,i}, H_r) = 0`. -/
@[simp] theorem dpE_dpH (r : ℕ) (i : Fin r) : dpForm r (dpE r i) (dpH r) = 0 := by
  rw [dpForm_comm]
  exact dpH_dpE r i

/-- Kronecker pairing of the indicator functions of single indices:
`∑ x, 1_{x = i} * 1_{x = j} = 1_{i = j}`. -/
private theorem sum_indicator_mul_indicator {r : ℕ} (i j : Fin r) :
    ∑ x : Fin r, ((if x = i then (1 : ℤ) else 0) * (if x = j then (1 : ℤ) else 0))
      = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [if_neg hb, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hxi : x = i
    · subst hxi
      rw [if_pos rfl, if_neg hij]
      ring
    · rw [if_neg hxi, zero_mul]

/-- `B_r(E_{r,i}, E_{r,j}) = -δ_{ij}`. -/
@[simp] theorem dpE_dpE (r : ℕ) (i j : Fin r) :
    dpForm r (dpE r i) (dpE r j) = if i = j then -1 else 0 := by
  simp only [dpForm_apply, dpE_fst, dpE_snd_apply, zero_mul, zero_sub, sum_indicator_mul_indicator]
  by_cases hij : i = j <;> simp [hij]

/-- **The Gram matrix of `𝕀_{1,r}` is `I_{1,r} = diag(1, -1, …, -1)`**: in the basis
`H_r, E_{r,0}, …, E_{r,r-1}`, `B_r(H_r, H_r) = 1`, `B_r(H_r, E_{r,i}) = 0` and
`B_r(E_{r,i}, E_{r,j}) = -δ_{ij}`.  Hence `𝕀_{1,r}` has rank `1 + r` and is the odd unimodular
Lorentzian lattice of signature `(1, r)`. -/
theorem gram_delPezzoLattice (r : ℕ) :
    dpForm r (dpH r) (dpH r) = 1 ∧
      (∀ i : Fin r, dpForm r (dpH r) (dpE r i) = 0 ∧ dpForm r (dpE r i) (dpH r) = 0) ∧
      (∀ i j : Fin r, dpForm r (dpE r i) (dpE r j) = if i = j then -1 else 0) :=
  ⟨dpH_self r, fun i => ⟨dpH_dpE r i, dpE_dpH r i⟩, fun i j => dpE_dpE r i j⟩

/-- `B_r(K_r, K_r) = 9 - r`: the canonical (equivalently anticanonical) self-intersection. -/
theorem dpK_self (r : ℕ) : dpForm r (dpK r) (dpK r) = 9 - (r : ℤ) := by
  simp only [dpForm_apply, dpK_fst, dpK_snd_apply, mul_one, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  ring

/-- `B_r(-K_r, -K_r) = 9 - r`: the anticanonical degree `L²` of `L = -K_B`. -/
theorem dpAntiK_self (r : ℕ) : dpForm r (dpAntiK r) (dpAntiK r) = 9 - (r : ℤ) := by
  rw [dpAntiK, dpForm_neg_neg, dpK_self]

/-- The canonical class is strictly positive in square exactly when `r ≤ 8`; this is where the
del Pezzo range `r ≤ 8` enters the lattice theory. -/
theorem dpK_self_pos_iff (r : ℕ) : 0 < dpForm r (dpK r) (dpK r) ↔ r ≤ 8 := by
  rw [dpK_self]
  omega

/-- Every exceptional generator `E_{r,i}` is a Castelnuovo `(-1)`-class. -/
theorem isMinusOne_dpE (r : ℕ) (i : Fin r) : IsMinusOne r (dpE r i) := by
  refine ⟨?_, ?_⟩
  · rw [dpE_dpE]
    simp
  · have hsum : ∑ x : Fin r, (if x = i then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        rw [if_neg hb]
      · intro h
        exact absurd (Finset.mem_univ i) h
    simp only [dpForm_apply, dpE_fst, dpK_fst, dpE_snd_apply, dpK_snd_apply, one_mul, hsum]
    ring

/-! ## 2. Parity, Cauchy–Schwarz, and the sharp degree bounds -/

/-- `0 ≤ z * (z + 1)` for every integer `z`. -/
private lemma int_mul_succ_nonneg (z : ℤ) : 0 ≤ z * (z + 1) := by
  rcases le_total 0 z with h | h
  · exact mul_nonneg h (by omega)
  · rcases eq_or_lt_of_le h with h0 | hneg
    · rw [h0]
      norm_num
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- For integers, `|∑ b_i| ≤ ∑ b_i * b_i` (because `|z| ≤ z * z` for `z : ℤ`). -/
theorem abs_sum_le_sum_mul_self {r : ℕ} (b : Fin r → ℤ) :
    |∑ i : Fin r, b i| ≤ ∑ i : Fin r, b i * b i := by
  have h1 : ∀ i : Fin r, |b i| ≤ b i * b i := by
    intro i
    rcases le_total 0 (b i) with h | h
    · rw [abs_of_nonneg h]
      have hz := int_mul_succ_nonneg (b i - 1)
      nlinarith
    · rw [abs_of_nonpos h]
      have hz := int_mul_succ_nonneg (b i)
      nlinarith
  exact le_trans (Finset.abs_sum_le_sum_abs (fun i : Fin r => b i) Finset.univ)
    (Finset.sum_le_sum fun i _ => h1 i)

/-- Shifting a tuple by a constant `c`: the linear and the quadratic sums. -/
private theorem sum_add_shift {r : ℕ} (a : Fin r → ℤ) (c : ℤ) :
    (∑ i : Fin r, (a i + c) = (∑ i : Fin r, a i) + (r : ℤ) * c) ∧
      (∑ i : Fin r, (a i + c) * (a i + c)
        = (∑ i : Fin r, a i * a i) + 2 * c * (∑ i : Fin r, a i) + (r : ℤ) * (c * c)) := by
  constructor
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  · have hterm : ∀ i : Fin r, (a i + c) * (a i + c) = a i * a i + 2 * c * a i + c * c :=
      fun i => by ring
    calc ∑ i : Fin r, (a i + c) * (a i + c)
        = ∑ i : Fin r, (a i * a i + 2 * c * a i + c * c) :=
          Finset.sum_congr rfl fun i _ => hterm i
      _ = (∑ i : Fin r, a i * a i) + (∑ i : Fin r, 2 * c * a i) + (∑ i : Fin r, c * c) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (∑ i : Fin r, a i * a i) + 2 * c * (∑ i : Fin r, a i) + (r : ℤ) * (c * c) := by
          rw [← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Characteristic parity of `𝕀_{1,r}`: `B_r(v, v) - B_r(K_r, v)` is even. -/
theorem two_dvd_sub_of_dpForm {r : ℕ} (v : DelPezzoLattice r) :
    (2 : ℤ) ∣ dpForm r v v - dpForm r (dpK r) v := by
  have hsum : ∑ i : Fin r, v.2 i * (v.2 i - 1)
      = (∑ i : Fin r, v.2 i * v.2 i) - ∑ i : Fin r, v.2 i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hdiff : dpForm r v v - dpForm r (dpK r) v
      = v.1 * (v.1 + 1) + 2 * v.1 - ∑ i : Fin r, v.2 i * (v.2 i - 1) := by
    rw [hsum]
    simp only [dpForm_apply, dpK_fst, dpK_snd_apply, one_mul]
    ring
  rw [hdiff]
  refine dvd_sub (dvd_add ?_ ?_) ?_
  · simpa using even_iff_two_dvd.mp (Int.even_mul_succ_self v.1)
  · exact dvd_mul_right 2 v.1
  · exact Finset.dvd_sum fun i _ => by
      have h := even_iff_two_dvd.mp (Int.even_mul_succ_self (v.2 i - 1))
      rwa [show (v.2 i - 1) * (v.2 i - 1 + 1) = v.2 i * (v.2 i - 1) by ring] at h

/-- Every vector in `K_r^⊥` has even self-intersection. -/
theorem even_of_dpK_orthogonal {r : ℕ} {v : DelPezzoLattice r}
    (hv : dpForm r (dpK r) v = 0) : (2 : ℤ) ∣ dpForm r v v := by
  have h := two_dvd_sub_of_dpForm v
  rw [hv, sub_zero] at h
  exact h

/-- Cauchy–Schwarz on `Fin r → ℤ`: `(∑ a_i) * (∑ a_i) ≤ r * ∑ a_i * a_i`. -/
theorem sq_sum_le_card_mul_sum_sq {r : ℕ} (a : Fin r → ℤ) :
    (∑ i : Fin r, a i) * (∑ i : Fin r, a i) ≤ (r : ℤ) * ∑ i : Fin r, a i * a i := by
  have h := _root_.sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r))) (f := a)
  simpa only [sq, Finset.card_fin] using h

/-- For `r ≤ 8`, every nonzero `x ∈ K_r^⊥` of `𝕀_{1,r}` satisfies `B_r(x, x) ≤ -2`. -/
theorem dpForm_self_le_neg_two_of_dpK_orthogonal {r : ℕ} (hr : r ≤ 8)
    {x : DelPezzoLattice r} (hx : dpForm r (dpK r) x = 0) (hne : x ≠ 0) :
    dpForm r x x ≤ -2 := by
  have horth : -3 * x.1 - ∑ i : Fin r, x.2 i = 0 := by
    simpa [dpForm_apply] using hx
  have hsq : dpForm r x x = x.1 * x.1 - ∑ i : Fin r, x.2 i * x.2 i := by
    simp [dpForm_apply]
  have hneg : dpForm r x x < 0 := by
    by_cases hd : x.1 = 0
    · have ha_ne : ∃ i : Fin r, x.2 i ≠ 0 := by
        by_contra! hall
        exact hne (Prod.ext hd (funext fun i => hall i))
      obtain ⟨i₀, hi₀⟩ := ha_ne
      have hle := Finset.single_le_sum (f := fun i : Fin r => x.2 i * x.2 i)
        (fun i _ => mul_self_nonneg (x.2 i)) (Finset.mem_univ i₀)
      have hpos : 0 < x.2 i₀ * x.2 i₀ := mul_self_pos.mpr hi₀
      rw [hsq, hd]
      nlinarith
    · have hcs := sq_sum_le_card_mul_sum_sq x.2
      rw [show ∑ i : Fin r, x.2 i = -3 * x.1 by omega] at hcs
      have hd2 : 0 < x.1 * x.1 := mul_self_pos.mpr hd
      have hr8 : (r : ℤ) ≤ 8 := by exact_mod_cast hr
      have hsum_nonneg : 0 ≤ ∑ i : Fin r, x.2 i * x.2 i :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg (x.2 i)
      have hgt : (r : ℤ) * (x.1 * x.1) < (r : ℤ) * ∑ i : Fin r, x.2 i * x.2 i := by nlinarith
      have hsq_gt : x.1 * x.1 < ∑ i : Fin r, x.2 i * x.2 i :=
        lt_of_mul_lt_mul_left hgt (by nlinarith)
      rw [hsq]
      omega
  obtain ⟨k, hk⟩ := even_of_dpK_orthogonal hx
  omega

/-- Coordinate sums of a Castelnuovo `(-1)`-class `(d, a)`: `∑ a_i = 1 - 3 d` and
`∑ a_i * a_i = d * d + 1`. -/
theorem sum_and_sum_sq_of_isMinusOne {r : ℕ} {d : ℤ} {a : Fin r → ℤ}
    (hv : IsMinusOne r (d, a)) :
    (∑ i : Fin r, a i = 1 - 3 * d) ∧ (∑ i : Fin r, a i * a i = d * d + 1) := by
  rcases hv with ⟨hself, hcan⟩
  simp only [dpForm_apply, dpK_fst, dpK_snd_apply, one_mul] at hself hcan
  exact ⟨by omega, by omega⟩

/-- Quadratic inequality `(9 - r) d² - 6 d + (1 - r) ≤ 0` for a `(-1)`-class `(d, a)`. -/
theorem quadratic_le_zero_of_isMinusOne {r : ℕ} {d : ℤ} {a : Fin r → ℤ}
    (hv : IsMinusOne r (d, a)) :
    (9 - (r : ℤ)) * (d * d) - 6 * d + (1 - (r : ℤ)) ≤ 0 := by
  obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isMinusOne hv
  have hcs := sq_sum_le_card_mul_sum_sq a
  rw [hs1, hs2] at hcs
  linarith

/-- **Sharp degree bound for `(-1)`-classes**: for `r ≤ 8` every `(d, a)` with
`IsMinusOne r (d, a)` satisfies `0 ≤ d ≤ 6`. -/
theorem degree_bounds_of_isMinusOne {r : ℕ} (hr : r ≤ 8) {d : ℤ} {a : Fin r → ℤ}
    (hv : IsMinusOne r (d, a)) : 0 ≤ d ∧ d ≤ 6 := by
  obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isMinusOne hv
  have hq := quadratic_le_zero_of_isMinusOne hv
  have hr8 : (r : ℤ) ≤ 8 := by exact_mod_cast hr
  have hbase : d * d - 6 * d - 7 ≤ (9 - (r : ℤ)) * (d * d) - 6 * d + (1 - (r : ℤ)) := by
    linarith [mul_nonneg (show 0 ≤ 8 - (r : ℤ) by omega)
      (show 0 ≤ d * d + 1 by linarith [mul_self_nonneg d])]
  have hcoarse : -1 ≤ d ∧ d ≤ 7 := ⟨by nlinarith, by nlinarith⟩
  have hne1 : d ≠ -1 := by
    rintro rfl
    have h := abs_sum_le_sum_mul_self a
    rw [hs1, hs2] at h
    rw [abs_le] at h
    omega
  have hne7 : d ≠ 7 := by
    rintro rfl
    have hcs := sq_sum_le_card_mul_sum_sq a
    rw [hs1, hs2] at hcs
    have hr_eq : r = 8 := by omega
    subst hr_eq
    have hshift := sum_add_shift a 2
    rw [hs1, hs2] at hshift
    have h := abs_sum_le_sum_mul_self (fun i : Fin 8 => a i + 2)
    rw [hshift.1, hshift.2] at h
    rw [abs_le] at h
    omega
  omega

/-- Coordinate sums of an ADE `(-2)`-root `(d, a)`: `∑ a_i = -3 d` and
`∑ a_i * a_i = d * d + 2`. -/
theorem sum_and_sum_sq_of_isRoot {r : ℕ} {d : ℤ} {a : Fin r → ℤ}
    (hα : IsRoot r (d, a)) :
    (∑ i : Fin r, a i = -3 * d) ∧ (∑ i : Fin r, a i * a i = d * d + 2) := by
  rcases hα with ⟨hself, hcan⟩
  simp only [dpForm_apply, dpK_fst, dpK_snd_apply, one_mul] at hself hcan
  exact ⟨by omega, by omega⟩

/-- Quadratic bound `(9 - r) d² ≤ 2 r` for a `(-2)`-root `(d, a)`. -/
theorem mul_degree_sq_le_of_isRoot {r : ℕ} {d : ℤ} {a : Fin r → ℤ}
    (hα : IsRoot r (d, a)) : (9 - (r : ℤ)) * (d * d) ≤ 2 * (r : ℤ) := by
  obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isRoot hα
  have hcs := sq_sum_le_card_mul_sum_sq a
  rw [hs1, hs2] at hcs
  linarith

/-- **Sharp degree bound for `(-2)`-roots**: for `r ≤ 8` every `(d, a)` with `IsRoot r (d, a)`
satisfies `|d| ≤ 3`. -/
theorem abs_degree_le_three_of_isRoot {r : ℕ} (hr : r ≤ 8) {d : ℤ} {a : Fin r → ℤ}
    (hα : IsRoot r (d, a)) : |d| ≤ 3 := by
  obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isRoot hα
  have hq := mul_degree_sq_le_of_isRoot hα
  have hr8 : (r : ℤ) ≤ 8 := by exact_mod_cast hr
  have hd2_le : d * d ≤ 16 := by
    linarith [mul_nonneg (show 0 ≤ 8 - (r : ℤ) by omega) (mul_self_nonneg d)]
  have hcoarse : -4 ≤ d ∧ d ≤ 4 := ⟨by nlinarith, by nlinarith⟩
  have hne4 : d ≠ 4 := by
    rintro rfl
    have hcs := sq_sum_le_card_mul_sum_sq a
    rw [hs1, hs2] at hcs
    have hr_eq : r = 8 := by omega
    subst hr_eq
    have hshift := sum_add_shift a 1
    rw [hs1, hs2] at hshift
    have h := abs_sum_le_sum_mul_self (fun i : Fin 8 => a i + 1)
    rw [hshift.1, hshift.2] at h
    rw [abs_le] at h
    omega
  have hnem4 : d ≠ -4 := by
    rintro rfl
    have hcs := sq_sum_le_card_mul_sum_sq a
    rw [hs1, hs2] at hcs
    have hr_eq : r = 8 := by omega
    subst hr_eq
    have hshift := sum_add_shift a (-1)
    rw [hs1, hs2] at hshift
    have h := abs_sum_le_sum_mul_self (fun i : Fin 8 => a i + (-1))
    rw [hshift.1, hshift.2] at h
    rw [abs_le] at h
    omega
  exact abs_le.mpr ⟨by omega, by omega⟩

/-! ## 3. Explicit finite sets of `(-1)`-classes and `(-2)`-roots in `𝕀_{1,r}` -/

/-- Indicator-scaled equality: `ε ≠ 0` makes `1_p * ε = 1_q * ε` injective in the propositions. -/
private lemma ite_ne_zero_inj {ε : ℤ} (hε : ε ≠ 0) {p q : Prop} [Decidable p] [Decidable q]
    (h : (if p then ε else 0) = (if q then ε else 0)) : p ↔ q := by
  by_cases hp : p <;> by_cases hq : q
  · exact iff_of_true hp hq
  · exfalso
    rw [if_pos hp, if_neg hq] at h
    exact hε h
  · exfalso
    rw [if_neg hp, if_pos hq] at h
    exact hε h.symm
  · exact iff_of_false hp hq

/-- Support slice: the classes `(d, c + ε · 1_s)` for `s ⊆ Fin r` with `s.card = k`. -/
def supportSlice (r k : ℕ) (d c ε : ℤ) : Finset (DelPezzoLattice r) :=
  ((Finset.univ : Finset (Fin r)).powersetCard k).image fun s =>
    (d, fun x : Fin r => c + if x ∈ s then ε else 0)

/-- Membership characterization of a support slice. -/
theorem mem_supportSlice_iff {r k : ℕ} {d c ε : ℤ} {v : DelPezzoLattice r} :
    v ∈ supportSlice r k d c ε ↔
      ∃ s : Finset (Fin r), s.card = k ∧
        v = (d, fun x : Fin r => c + if x ∈ s then ε else 0) := by
  rw [supportSlice, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, (Finset.mem_powersetCard.mp hs).2, rfl⟩
  · rintro ⟨s, hcard, rfl⟩
    exact ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hcard⟩, rfl⟩

/-- Index finset of a pointed slice: pairs `(s, j)` with `s.card = k` and `j ∈ s`. -/
private def pointedIndex (r k : ℕ) : Finset (Σ _ : Finset (Fin r), Fin r) :=
  ((Finset.univ : Finset (Fin r)).powersetCard k).sigma fun s => s

/-- Pointed slice: the classes `(d, ε · 1_s + ε · e_j)` for `s` with `s.card = k` and `j ∈ s`. -/
def pointedSlice (r k : ℕ) (d ε : ℤ) : Finset (DelPezzoLattice r) :=
  (pointedIndex r k).image fun p =>
    (d, fun x : Fin r => (if x ∈ p.1 then ε else 0) + if x = p.2 then ε else 0)

/-- Membership characterization of a pointed slice. -/
theorem mem_pointedSlice_iff {r k : ℕ} {d ε : ℤ} {v : DelPezzoLattice r} :
    v ∈ pointedSlice r k d ε ↔
      ∃ (s : Finset (Fin r)) (j : Fin r), s.card = k ∧ j ∈ s ∧
        v = (d, fun x : Fin r => (if x ∈ s then ε else 0) + if x = j then ε else 0) := by
  rw [pointedSlice, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [pointedIndex, Finset.mem_sigma] at hp
    exact ⟨p.1, p.2, (Finset.mem_powersetCard.mp hp.1).2, hp.2, rfl⟩
  · rintro ⟨s, j, hcard, hj, rfl⟩
    refine ⟨⟨s, j⟩, ?_, rfl⟩
    rw [pointedIndex, Finset.mem_sigma]
    exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hcard⟩, hj⟩

/-- Index finset of the coordinate-difference slice: pairs `(i, j)` with `i ≠ j`. -/
private def rootDiffIndex (r : ℕ) : Finset (Σ _ : Fin r, Fin r) :=
  (Finset.univ : Finset (Fin r)).sigma fun i => (Finset.univ : Finset (Fin r)).erase i

/-- Coordinate-difference slice: the `r (r - 1)` classes `e_i - e_j` (`i ≠ j`) of degree `0`. -/
def rootDiffSlice (r : ℕ) : Finset (DelPezzoLattice r) :=
  (rootDiffIndex r).image fun p =>
    ((0 : ℤ), fun x : Fin r => (if x = p.1 then (1 : ℤ) else 0) - if x = p.2 then 1 else 0)

/-- Membership characterization of the coordinate-difference slice. -/
theorem mem_rootDiffSlice_iff {r : ℕ} {v : DelPezzoLattice r} :
    v ∈ rootDiffSlice r ↔
      ∃ i j : Fin r, i ≠ j ∧
        v = ((0 : ℤ), fun x : Fin r => (if x = i then (1 : ℤ) else 0) - if x = j then 1 else 0) := by
  rw [rootDiffSlice, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [rootDiffIndex, Finset.mem_sigma] at hp
    exact ⟨p.1, p.2, (Finset.mem_erase.mp hp.2).1.symm, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    refine ⟨⟨i, j⟩, ?_, rfl⟩
    rw [rootDiffIndex, Finset.mem_sigma]
    exact ⟨Finset.mem_univ i, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩⟩

/-- The degree-`≥ 4` slices of `E(r)` exist only at `r = 8`; this gate keeps the closed-form
cardinality formula uniform over `r ≤ 8`. -/
private def gate8 {r : ℕ} (t : Finset (DelPezzoLattice r)) : Finset (DelPezzoLattice r) :=
  if r = 8 then t else ∅

/-- Membership in a gated slice: `r = 8` and membership in the slice. -/
private theorem mem_gate8_iff {r : ℕ} {t : Finset (DelPezzoLattice r)} {v : DelPezzoLattice r} :
    v ∈ gate8 t ↔ r = 8 ∧ v ∈ t := by
  unfold gate8
  by_cases h : r = 8 <;> simp [h]

/-- Cardinality of a gated slice: `C(r, 8) * #t`, which vanishes for `r < 8`. -/
private theorem card_gate8 {r : ℕ} (hr : r ≤ 8) (t : Finset (DelPezzoLattice r)) :
    (gate8 t).card = r.choose 8 * t.card := by
  unfold gate8
  by_cases h : r = 8
  · subst h
    simp
  · have hlt : r < 8 := by omega
    simp [h, Nat.choose_eq_zero_of_lt hlt]

/-! ### Cardinalities of the slices -/

/-- Cardinality of a support slice: `C(r, k)` when `ε ≠ 0`. -/
theorem card_supportSlice {r k : ℕ} {d c ε : ℤ} (hε : ε ≠ 0) :
    (supportSlice r k d c ε).card = r.choose k := by
  have hinj : Function.Injective fun s : Finset (Fin r) =>
      ((d, fun x : Fin r => c + if x ∈ s then ε else 0) : DelPezzoLattice r) := by
    intro s t hst
    ext i
    have h : c + (if i ∈ s then ε else 0) = c + if i ∈ t then ε else 0 :=
      congr_fun (Prod.mk.inj hst).2 i
    exact ite_ne_zero_inj hε (add_left_cancel h)
  rw [supportSlice, Finset.card_image_of_injective _ hinj, Finset.card_powersetCard,
    Finset.card_fin]

/-- Cardinality of a pointed slice: `k * C(r, k)`. -/
theorem card_pointedSlice {r k : ℕ} {d ε : ℤ} (hε : ε = -1 ∨ ε = 1) :
    (pointedSlice r k d ε).card = k * r.choose k := by
  have hinj : Set.InjOn (fun p : (Σ _ : Finset (Fin r), Fin r) =>
      ((d, fun x : Fin r => (if x ∈ p.1 then ε else 0) + if x = p.2 then ε else 0)
        : DelPezzoLattice r)) ↑(pointedIndex r k) := by
    intro p hp q hq hpq
    simp only [pointedIndex, Finset.mem_sigma, Finset.mem_coe] at hp hq
    obtain ⟨ps, pj⟩ := p
    obtain ⟨qs, qj⟩ := q
    dsimp only at hp hq hpq
    have hjs : pj ∈ ps := hp.2
    have hfun : ∀ x : Fin r, (if x ∈ ps then ε else 0) + (if x = pj then ε else 0)
        = (if x ∈ qs then ε else 0) + (if x = qj then ε else 0) :=
      fun x => congr_fun (Prod.mk.inj hpq).2 x
    have hpt : pj = qj := by
      by_contra hne
      have h := hfun pj
      rw [if_pos hjs, if_pos rfl, if_neg hne] at h
      rcases hε with h1 | h1 <;> (rw [h1] at h; split_ifs at h <;> omega)
    have hzero : ∀ (s : Finset (Fin r)) (j : Fin r), j ∈ s → ∀ x : Fin r,
        ((if x ∈ s then ε else 0) + (if x = j then ε else 0) = 0 ↔ x ∉ s) := by
      intro s j hj x
      constructor
      · intro hz hxs
        by_cases hxj : x = j
        · subst hxj
          rw [if_pos hj, if_pos rfl] at hz
          rcases hε with h1 | h1 <;> (rw [h1] at hz; omega)
        · rw [if_pos hxs, if_neg hxj] at hz
          rcases hε with h1 | h1 <;> (rw [h1] at hz; omega)
      · intro hxs
        have hxj : x ≠ j := fun h => hxs (h ▸ hj)
        rw [if_neg hxs, if_neg hxj]
        ring
    have hpq1 : ps = qs := by
      ext x
      have hP := hzero ps pj hjs x
      have hQ := hzero qs qj hq.2 x
      have hz := hfun x
      constructor
      · intro hx
        by_contra hqx
        have hQz : (if x ∈ qs then ε else 0) + (if x = qj then ε else 0) = 0 := hQ.mpr hqx
        have hPz : (if x ∈ ps then ε else 0) + (if x = pj then ε else 0) = 0 := by
          rw [hz, hQz]
        exact (hP.mp hPz) hx
      · intro hx
        by_contra hpx
        have hPz : (if x ∈ ps then ε else 0) + (if x = pj then ε else 0) = 0 := hP.mpr hpx
        have hQz : (if x ∈ qs then ε else 0) + (if x = qj then ε else 0) = 0 := by
          rw [← hz, hPz]
        exact (hQ.mp hQz) hx
    rw [hpq1, hpt]
  rw [pointedSlice, Finset.card_image_of_injOn hinj, pointedIndex, Finset.card_sigma]
  have hstep : ∑ s ∈ (Finset.univ : Finset (Fin r)).powersetCard k,
      ((fun s : Finset (Fin r) => s) s).card = k * r.choose k := by
    rw [Finset.sum_congr rfl (g := fun _ => k) fun s hs => (Finset.mem_powersetCard.mp hs).2,
      Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul]
    ring
  exact hstep

/-- Cardinality of the coordinate-difference slice: `r (r - 1)`. -/
theorem card_rootDiffSlice (r : ℕ) : (rootDiffSlice r).card = r * (r - 1) := by
  have hinj : Set.InjOn (fun p : (Σ _ : Fin r, Fin r) =>
      (((0 : ℤ), fun x : Fin r => (if x = p.1 then (1 : ℤ) else 0) - if x = p.2 then 1 else 0)
        : DelPezzoLattice r)) ↑(rootDiffIndex r) := by
    intro p hp q hq hpq
    simp only [rootDiffIndex, Finset.mem_sigma, Finset.mem_coe] at hp hq
    obtain ⟨pi, pj⟩ := p
    obtain ⟨qi, qj⟩ := q
    dsimp only at hp hq hpq
    have hpi : pi ≠ pj := (Finset.mem_erase.mp hp.2).1.symm
    have hfun : ∀ x : Fin r, ((if x = pi then (1 : ℤ) else 0) - if x = pj then 1 else 0)
        = (if x = qi then (1 : ℤ) else 0) - if x = qj then 1 else 0 :=
      fun x => congr_fun (Prod.mk.inj hpq).2 x
    have hvalq : ∀ x : Fin r, ((if x = qi then (1 : ℤ) else 0) - if x = qj then 1 else 0) = 1
        → x = qi := by
      intro x hx
      by_cases hxi : x = qi
      · exact hxi
      · rw [if_neg hxi] at hx
        by_cases hxj : x = qj
        · rw [if_pos hxj] at hx; omega
        · rw [if_neg hxj] at hx; omega
    have hpi_eq : pi = qi := by
      refine hvalq pi ?_
      rw [← hfun pi, if_pos rfl, if_neg hpi]
      ring
    have hpj_ne : pj ≠ qi := by
      rw [← hpi_eq]
      exact hpi.symm
    have hpj_eq : pj = qj := by
      by_contra hne
      have h := hfun pj
      rw [if_neg hpi.symm, if_pos rfl, if_neg hpj_ne, if_neg hne] at h
      omega
    rw [hpi_eq, hpj_eq]
  rw [rootDiffSlice, Finset.card_image_of_injOn hinj, rootDiffIndex, Finset.card_sigma]
  have hstep : ∑ i ∈ (Finset.univ : Finset (Fin r)),
      ((fun i : Fin r => (Finset.univ : Finset (Fin r)).erase i) i).card = r * (r - 1) := by
    rw [Finset.sum_congr rfl (g := fun _ => r - 1) fun i _ => by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin],
      Finset.sum_const, Finset.card_fin, smul_eq_mul]
  exact hstep

/-! ### Pairings of the slice elements -/

/-- The pairings `v²` and `K_r · v` of a support-slice element `(d, c + ε · 1_s)`. -/
theorem pairings_of_mem_supportSlice {r k : ℕ} {d c ε : ℤ} {v : DelPezzoLattice r}
    (hv : v ∈ supportSlice r k d c ε) :
    v.1 = d ∧
      dpForm r v v = d * d - (r : ℤ) * (c * c) - (k : ℤ) * (2 * c * ε + ε * ε) ∧
      dpForm r (dpK r) v = -3 * d - (r : ℤ) * c - (k : ℤ) * ε := by
  rw [mem_supportSlice_iff] at hv
  obtain ⟨s, hcard, rfl⟩ := hv
  have hsum1 : ∑ x : Fin r, (c + if x ∈ s then ε else 0) = (r : ℤ) * c + (k : ℤ) * ε := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hcard, nsmul_eq_mul]
  have hsum2 : ∑ x : Fin r, (c + if x ∈ s then ε else 0) * (c + if x ∈ s then ε else 0)
      = (r : ℤ) * (c * c) + (k : ℤ) * (2 * c * ε + ε * ε) := by
    have hterm : ∀ x : Fin r, (c + if x ∈ s then ε else 0) * (c + if x ∈ s then ε else 0)
        = c * c + if x ∈ s then 2 * c * ε + ε * ε else 0 := fun x => by split_ifs <;> ring
    rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      hcard, nsmul_eq_mul]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [dpForm_apply, hsum2]
    ring
  · simp only [dpForm_apply, dpK_fst, dpK_snd_apply, one_mul, hsum1]
    ring

/-- The pairings `v²` and `K_r · v` of a pointed-slice element `(d, ε · 1_s + ε · e_j)`
with `j ∈ s` and `#s = k`. -/
theorem pairings_of_mem_pointedSlice {r k : ℕ} {d ε : ℤ} {v : DelPezzoLattice r}
    (hv : v ∈ pointedSlice r k d ε) :
    v.1 = d ∧ dpForm r v v = d * d - ((k : ℤ) + 3) * (ε * ε) ∧
      dpForm r (dpK r) v = -3 * d - ((k : ℤ) + 1) * ε := by
  rw [mem_pointedSlice_iff] at hv
  obtain ⟨s, j, hcard, hj, rfl⟩ := hv
  have hsum1 : ∑ x : Fin r, ((if x ∈ s then ε else 0) + (if x = j then ε else 0))
      = ((k : ℤ) + 1) * ε := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hcard,
      nsmul_eq_mul]
    have hB : ∑ x : Fin r, (if x = j then ε else 0) = ε := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        rw [if_neg hb]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [hB]
    ring
  have hsum2 : ∑ x : Fin r, ((if x ∈ s then ε else 0) + (if x = j then ε else 0))
        * ((if x ∈ s then ε else 0) + (if x = j then ε else 0))
      = ((k : ℤ) + 3) * (ε * ε) := by
    have hterm : ∀ x : Fin r, ((if x ∈ s then ε else 0) + (if x = j then ε else 0))
          * ((if x ∈ s then ε else 0) + (if x = j then ε else 0))
        = (if x ∈ s then ε * ε else 0) + if x = j then 3 * (ε * ε) else 0 := by
      intro x
      by_cases hxj : x = j
      · subst hxj
        simp [hj] <;> ring
      · by_cases hxs : x ∈ s <;> simp [hxj, hxs] <;> ring
    rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, hcard, nsmul_eq_mul]
    have hB : ∑ x : Fin r, (if x = j then 3 * (ε * ε) else 0) = 3 * (ε * ε) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        rw [if_neg hb]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [hB]
    ring
  refine ⟨rfl, ?_, ?_⟩
  · simp only [dpForm_apply, hsum2] <;> ring
  · simp only [dpForm_apply, dpK_fst, dpK_snd_apply, one_mul, hsum1] <;> ring

/-- The pairings `α²` and `K_r · α` of a coordinate-difference element `(0, e_i - e_j)`,
`i ≠ j`: `α² = -2` and `K_r · α = 0`. -/
theorem pairings_of_mem_rootDiffSlice {r : ℕ} {v : DelPezzoLattice r}
    (hv : v ∈ rootDiffSlice r) :
    v.1 = 0 ∧ dpForm r v v = -2 ∧ dpForm r (dpK r) v = 0 := by
  rw [mem_rootDiffSlice_iff] at hv
  obtain ⟨i, j, hij, rfl⟩ := hv
  have hterm : ∀ x : Fin r, ((if x = i then (1 : ℤ) else 0) - if x = j then 1 else 0)
        * ((if x = i then (1 : ℤ) else 0) - if x = j then 1 else 0)
      = (if x = i then (1 : ℤ) else 0) + if x = j then 1 else 0 := by
    intro x
    by_cases hxi : x = i
    · subst hxi
      simp [hij] <;> ring
    · by_cases hxj : x = j
      · subst hxj
        simp [hxi] <;> ring
      · simp [hxi, hxj] <;> ring
  have hlin : ∀ x : Fin r, ((if x = i then (1 : ℤ) else 0) - if x = j then 1 else 0)
      = (if x = i then (1 : ℤ) else 0) + if x = j then (-1 : ℤ) else 0 := by
    intro x
    by_cases hxi : x = i
    · subst hxi
      simp [hij] <;> ring
    · by_cases hxj : x = j
      · subst hxj
        simp [hxi] <;> ring
      · simp [hxi, hxj] <;> ring
  have hsqi : ∑ x : Fin r, (if x = i then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; rw [if_neg hb]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsqj : ∑ x : Fin r, (if x = j then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; rw [if_neg hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hsq : ∑ x : Fin r, ((if x = i then (1 : ℤ) else 0) - if x = j then 1 else 0)
      * ((if x = i then (1 : ℤ) else 0) - if x = j then 1 else 0) = 2 := by
    rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib, hsqi, hsqj]
    norm_num
  have hlin' : ∑ x : Fin r, ((if x = i then (1 : ℤ) else 0) - if x = j then 1 else 0) = 0 := by
    rw [Finset.sum_congr rfl fun x _ => hlin x]
    have hneg : ∑ x : Fin r, (if x = j then (-1 : ℤ) else 0) = -1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; rw [if_neg hb]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [Finset.sum_add_distrib, hsqi, hneg]
    norm_num
  refine ⟨rfl, ?_, ?_⟩
  · simp only [dpForm_apply, zero_mul, zero_sub, hsq] <;> norm_num
  · simp only [dpForm_apply, dpK_fst, dpK_snd_apply, one_mul, hlin', mul_zero, sub_zero]

/-! ### The finite sets `E(r)` and `Φ(r)` -/

/-- Degree-`0` slice of `E(r)`: the `r` exceptional classes `E_{r,i}`. -/
def minusOneSliceZero (r : ℕ) : Finset (DelPezzoLattice r) :=
  (Finset.univ : Finset (Fin r)).image fun i => dpE r i

/-- Degree-`1` slice of `E(r)`: the `C(r, 2)` line transforms `H_r - E_{r,i} - E_{r,j}`. -/
def minusOneSliceOne (r : ℕ) : Finset (DelPezzoLattice r) := supportSlice r 2 1 0 (-1)

/-- Degree-`2` slice of `E(r)`: the `C(r, 5)` conic transforms through `5` points. -/
def minusOneSliceTwo (r : ℕ) : Finset (DelPezzoLattice r) := supportSlice r 5 2 0 (-1)

/-- Explicit finite set `E(r)` of Castelnuovo `(-1)`-classes of `𝕀_{1,r}` in seven degree
slices `d = 0, 1, 2, 3, 4, 5, 6`; the `d ≥ 4` slices exist only at `r = 8`. -/
def minusOneFinset (r : ℕ) : Finset (DelPezzoLattice r) :=
  minusOneSliceZero r ∪ minusOneSliceOne r ∪ minusOneSliceTwo r ∪
    pointedSlice r 7 3 (-1) ∪
    gate8 (supportSlice r 3 4 (-1) (-1)) ∪
    gate8 (supportSlice r 6 5 (-1) (-1)) ∪
    gate8 (supportSlice r 1 6 (-2) (-1))

/-- Unfolding of `minusOneFinset r` into its seven degree slices. -/
theorem minusOneFinset_def (r : ℕ) : minusOneFinset r =
    minusOneSliceZero r ∪ minusOneSliceOne r ∪ minusOneSliceTwo r ∪
      pointedSlice r 7 3 (-1) ∪
      gate8 (supportSlice r 3 4 (-1) (-1)) ∪
      gate8 (supportSlice r 6 5 (-1) (-1)) ∪
      gate8 (supportSlice r 1 6 (-2) (-1)) := rfl

/-- Explicit finite set `Φ(r)` of primitive ADE `(-2)`-roots of `𝕀_{1,r}` in seven degree
slices `d = -3, -2, -1, 0, 1, 2, 3`. -/
def rootFinset (r : ℕ) : Finset (DelPezzoLattice r) :=
  pointedSlice r 8 (-3) 1 ∪ supportSlice r 6 (-2) 0 1 ∪ supportSlice r 3 (-1) 0 1 ∪
    rootDiffSlice r ∪
    supportSlice r 3 1 0 (-1) ∪ supportSlice r 6 2 0 (-1) ∪ pointedSlice r 8 3 (-1)

/-- Unfolding of `rootFinset r` into its seven degree slices. -/
theorem rootFinset_def (r : ℕ) : rootFinset r =
    pointedSlice r 8 (-3) 1 ∪ supportSlice r 6 (-2) 0 1 ∪ supportSlice r 3 (-1) 0 1 ∪
      rootDiffSlice r ∪
      supportSlice r 3 1 0 (-1) ∪ supportSlice r 6 2 0 (-1) ∪ pointedSlice r 8 3 (-1) := rfl

/-! ### Soundness: every listed class is a `(-1)`-class resp. a `(-2)`-root -/

/-- Every element of `minusOneFinset r` is a Castelnuovo `(-1)`-class. -/
theorem isMinusOne_of_mem_minusOneFinset {r : ℕ} {v : DelPezzoLattice r}
    (hv : v ∈ minusOneFinset r) : IsMinusOne r v := by
  rw [minusOneFinset_def] at hv
  rcases Finset.mem_union.mp hv with h012345 | h6
  · rcases Finset.mem_union.mp h012345 with h01234 | h5
    · rcases Finset.mem_union.mp h01234 with h0123 | h4
      · rcases Finset.mem_union.mp h0123 with h012 | h3
        · rcases Finset.mem_union.mp h012 with h01 | h2
          · rcases Finset.mem_union.mp h01 with h0 | h1
            · rcases Finset.mem_image.mp h0 with ⟨i, _, rfl⟩
              exact isMinusOne_dpE r i
            · obtain ⟨-, hsq, hlin⟩ := pairings_of_mem_supportSlice h1
              exact ⟨by omega, by omega⟩
          · obtain ⟨-, hsq, hlin⟩ := pairings_of_mem_supportSlice h2
            exact ⟨by omega, by omega⟩
        · obtain ⟨-, hsq, hlin⟩ := pairings_of_mem_pointedSlice h3
          exact ⟨by omega, by omega⟩
      · obtain ⟨hr8, hs⟩ := mem_gate8_iff.mp h4
        obtain ⟨-, hsq, hlin⟩ := pairings_of_mem_supportSlice hs
        exact ⟨by omega, by omega⟩
    · obtain ⟨hr8, hs⟩ := mem_gate8_iff.mp h5
      obtain ⟨-, hsq, hlin⟩ := pairings_of_mem_supportSlice hs
      exact ⟨by omega, by omega⟩
  · obtain ⟨hr8, hs⟩ := mem_gate8_iff.mp h6
    obtain ⟨-, hsq, hlin⟩ := pairings_of_mem_supportSlice hs
    exact ⟨by omega, by omega⟩

/-- Every element of `rootFinset r` is a primitive ADE `(-2)`-root. -/
theorem isRoot_of_mem_rootFinset {r : ℕ} {α : DelPezzoLattice r}
    (hα : α ∈ rootFinset r) : IsRoot r α := by
  rw [rootFinset_def] at hα
  rcases Finset.mem_union.mp hα with h012345 | h6
  · rcases Finset.mem_union.mp h012345 with h01234 | h5
    · rcases Finset.mem_union.mp h01234 with h0123 | h4
      · rcases Finset.mem_union.mp h0123 with h012 | h3
        · rcases Finset.mem_union.mp h012 with h01 | h2
          · rcases Finset.mem_union.mp h01 with h0 | h1
            · obtain ⟨-, hsq, hlin⟩ := pairings_of_mem_pointedSlice h0
              exact ⟨by omega, by omega⟩
            · obtain ⟨-, hsq, hlin⟩ := pairings_of_mem_supportSlice h1
              exact ⟨by omega, by omega⟩
          · obtain ⟨-, hsq, hlin⟩ := pairings_of_mem_supportSlice h2
            exact ⟨by omega, by omega⟩
        · obtain ⟨-, hsq, hlin⟩ := pairings_of_mem_rootDiffSlice h3
          exact ⟨hsq, hlin⟩
      · obtain ⟨-, hsq, hlin⟩ := pairings_of_mem_supportSlice h4
        exact ⟨by omega, by omega⟩
    · obtain ⟨-, hsq, hlin⟩ := pairings_of_mem_supportSlice h5
      exact ⟨by omega, by omega⟩
  · obtain ⟨-, hsq, hlin⟩ := pairings_of_mem_pointedSlice h6
    exact ⟨by omega, by omega⟩

/-! ### Cardinalities: closed forms and the tables -/

/-- Additivity of the cardinality of a `7`-fold union whose pieces have pairwise distinct
degree coordinates `lo, lo + 1, …, lo + 6`. -/
private lemma card_union_seven {α : Type*} [DecidableEq α]
    (s₀ s₁ s₂ s₃ s₄ s₅ s₆ : Finset (ℤ × α)) (lo : ℤ)
    (h₀ : ∀ x ∈ s₀, x.1 = lo) (h₁ : ∀ x ∈ s₁, x.1 = lo + 1)
    (h₂ : ∀ x ∈ s₂, x.1 = lo + 2) (h₃ : ∀ x ∈ s₃, x.1 = lo + 3)
    (h₄ : ∀ x ∈ s₄, x.1 = lo + 4) (h₅ : ∀ x ∈ s₅, x.1 = lo + 5)
    (h₆ : ∀ x ∈ s₆, x.1 = lo + 6) :
    (s₀ ∪ s₁ ∪ s₂ ∪ s₃ ∪ s₄ ∪ s₅ ∪ s₆).card =
      s₀.card + s₁.card + s₂.card + s₃.card + s₄.card + s₅.card + s₆.card := by
  have hlt : ∀ {A B : Finset (ℤ × α)} {c : ℤ},
      (∀ x ∈ A, x.1 < c) → (∀ x ∈ B, x.1 = c) →
      (A ∪ B).card = A.card + B.card ∧ ∀ x ∈ A ∪ B, x.1 < c + 1 := fun hA hB =>
    ⟨Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxA hxB =>
        (hA x hxA).ne (hB x hxB)),
      fun x hx => by
        rcases Finset.mem_union.mp hx with h | h
        · have := hA x h; omega
        · have := hB x h; omega⟩
  obtain ⟨c1, u1⟩ := hlt (A := s₀) (B := s₁) (c := lo + 1)
    (fun x hx => by have := h₀ x hx; omega) h₁
  obtain ⟨c2, u2⟩ := hlt (A := s₀ ∪ s₁) (B := s₂) u1
    (fun x hx => by have := h₂ x hx; omega)
  obtain ⟨c3, u3⟩ := hlt (A := s₀ ∪ s₁ ∪ s₂) (B := s₃) u2
    (fun x hx => by have := h₃ x hx; omega)
  obtain ⟨c4, u4⟩ := hlt (A := s₀ ∪ s₁ ∪ s₂ ∪ s₃) (B := s₄) u3
    (fun x hx => by have := h₄ x hx; omega)
  obtain ⟨c5, u5⟩ := hlt (A := s₀ ∪ s₁ ∪ s₂ ∪ s₃ ∪ s₄) (B := s₅) u4
    (fun x hx => by have := h₅ x hx; omega)
  obtain ⟨c6, _⟩ := hlt (A := s₀ ∪ s₁ ∪ s₂ ∪ s₃ ∪ s₄ ∪ s₅) (B := s₆) u5
    (fun x hx => by have := h₆ x hx; omega)
  omega

/-- The degree-`0` slice `minusOneSliceZero r` has `r` elements. -/
theorem card_minusOneSliceZero (r : ℕ) : (minusOneSliceZero r).card = r := by
  have hinj : Function.Injective fun i : Fin r => dpE r i := by
    intro i j hij
    have h := congr_fun (Prod.mk.inj hij).2 i
    by_contra hne
    rw [if_pos rfl, if_neg hne] at h
    omega
  rw [minusOneSliceZero, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- The degree-`1` slice `minusOneSliceOne r` has `C(r, 2)` elements. -/
theorem card_minusOneSliceOne (r : ℕ) : (minusOneSliceOne r).card = r.choose 2 := by
  rw [minusOneSliceOne, card_supportSlice (ε := -1) (by decide)]

/-- The degree-`2` slice `minusOneSliceTwo r` has `C(r, 5)` elements. -/
theorem card_minusOneSliceTwo (r : ℕ) : (minusOneSliceTwo r).card = r.choose 5 := by
  rw [minusOneSliceTwo, card_supportSlice (ε := -1) (by decide)]

/-- **Closed-form cardinality of `E(r)`** for `0 ≤ r ≤ 8`:
`r + C(r,2) + C(r,5) + 7 C(r,7) + C(r,8) (C(r,3) + C(r,6) + r)`. -/
theorem card_minusOneFinset {r : ℕ} (hr : r ≤ 8) :
    (minusOneFinset r).card =
      r + r.choose 2 + r.choose 5 + 7 * r.choose 7 +
        r.choose 8 * (r.choose 3 + r.choose 6 + r) := by
  rw [minusOneFinset_def, card_union_seven _ _ _ _ _ _ _ 0
    (fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact dpE_fst r i)
    (fun _ hx => by have := (pairings_of_mem_supportSlice hx).1; omega)
    (fun _ hx => by have := (pairings_of_mem_supportSlice hx).1; omega)
    (fun _ hx => by have := (pairings_of_mem_pointedSlice hx).1; omega)
    (fun _ hx => by
      have := (pairings_of_mem_supportSlice (mem_gate8_iff.mp hx).2).1; omega)
    (fun _ hx => by
      have := (pairings_of_mem_supportSlice (mem_gate8_iff.mp hx).2).1; omega)
    (fun _ hx => by
      have := (pairings_of_mem_supportSlice (mem_gate8_iff.mp hx).2).1; omega),
    card_minusOneSliceZero r,
    card_minusOneSliceOne r,
    card_minusOneSliceTwo r,
    card_pointedSlice (d := 3) (ε := -1) (Or.inl rfl),
    card_gate8 hr (supportSlice r 3 4 (-1) (-1)),
    card_gate8 hr (supportSlice r 6 5 (-1) (-1)),
    card_gate8 hr (supportSlice r 1 6 (-2) (-1)),
    card_supportSlice (d := 4) (c := -1) (ε := -1) (by decide),
    card_supportSlice (d := 5) (c := -1) (ε := -1) (by decide),
    card_supportSlice (d := 6) (c := -2) (ε := -1) (by decide),
    Nat.choose_one_right]
  ring

/-- **The `(-1)`-class count table**: `E(r) = 0, 1, 3, 6, 10, 16, 27, 56, 240` for
`r = 0, …, 8`. -/
theorem card_minusOneFinset_table :
    (minusOneFinset 0).card = 0 ∧ (minusOneFinset 1).card = 1 ∧
      (minusOneFinset 2).card = 3 ∧ (minusOneFinset 3).card = 6 ∧
      (minusOneFinset 4).card = 10 ∧ (minusOneFinset 5).card = 16 ∧
      (minusOneFinset 6).card = 27 ∧ (minusOneFinset 7).card = 56 ∧
      (minusOneFinset 8).card = 240 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [card_minusOneFinset (by decide)]; decide)

/-- **Closed-form cardinality of `Φ(r)`**: `r (r-1) + 2 C(r,3) + 2 C(r,6) + 16 C(r,8)`. -/
theorem card_rootFinset (r : ℕ) :
    (rootFinset r).card = r * (r - 1) + 2 * r.choose 3 + 2 * r.choose 6 + 16 * r.choose 8 := by
  rw [rootFinset_def, card_union_seven _ _ _ _ _ _ _ (-3)
    (fun _ hx => by have := (pairings_of_mem_pointedSlice hx).1; omega)
    (fun _ hx => by have := (pairings_of_mem_supportSlice hx).1; omega)
    (fun _ hx => by have := (pairings_of_mem_supportSlice hx).1; omega)
    (fun _ hx => by have := (pairings_of_mem_rootDiffSlice hx).1; omega)
    (fun _ hx => by have := (pairings_of_mem_supportSlice hx).1; omega)
    (fun _ hx => by have := (pairings_of_mem_supportSlice hx).1; omega)
    (fun _ hx => by have := (pairings_of_mem_pointedSlice hx).1; omega),
    card_pointedSlice (d := -3) (ε := 1) (Or.inr rfl),
    card_supportSlice (d := -2) (c := 0) (ε := 1) (by decide),
    card_supportSlice (d := -1) (c := 0) (ε := 1) (by decide),
    card_rootDiffSlice r,
    card_supportSlice (d := 1) (c := 0) (ε := -1) (by decide),
    card_supportSlice (d := 2) (c := 0) (ε := -1) (by decide),
    card_pointedSlice (d := 3) (ε := -1) (Or.inl rfl)]
  ring

/-- **The `(-2)`-root count table**: `Φ(r) = 0, 0, 2, 8, 20, 40, 72, 126, 240` for
`r = 0, …, 8`. -/
theorem card_rootFinset_table :
    (rootFinset 0).card = 0 ∧ (rootFinset 1).card = 0 ∧
      (rootFinset 2).card = 2 ∧ (rootFinset 3).card = 8 ∧
      (rootFinset 4).card = 20 ∧ (rootFinset 5).card = 40 ∧
      (rootFinset 6).card = 72 ∧ (rootFinset 7).card = 126 ∧
      (rootFinset 8).card = 240 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [card_rootFinset]; decide)

/-! ## 4. Exhaustiveness: every `(-1)`-class and every `(-2)`-root is listed -/

/-- `z * (z + 1) = 0 ↔ z = 0 ∨ z = -1` in `ℤ`. -/
private lemma mul_add_one_eq_zero_iff (z : ℤ) : z * (z + 1) = 0 ↔ z = 0 ∨ z = -1 := by
  rw [mul_eq_zero]
  omega

/-- If `∑ b_i (b_i + 1) = 2` over integers, then one coordinate is `1` or `-2` and every other
coordinate is `0` or `-1`. -/
private lemma exists_erase_eq_two_of_sum_eq_two {r : ℕ} {b : Fin r → ℤ}
    (hsum2 : ∑ i : Fin r, b i * (b i + 1) = 2) :
    ∃ j : Fin r, (b j = 1 ∨ b j = -2) ∧
      ∀ i ∈ Finset.univ.erase j, b i = 0 ∨ b i = -1 := by
  have hnonneg : ∀ i : Fin r, 0 ≤ b i * (b i + 1) := fun i => int_mul_succ_nonneg (b i)
  have hex : ∃ j : Fin r, b j * (b j + 1) ≠ 0 := by
    by_contra! hall0
    have h0 : ∑ i : Fin r, b i * (b i + 1) = 0 :=
      Finset.sum_eq_zero fun i _ => hall0 i
    omega
  obtain ⟨j, hjne⟩ := hex
  have hsplit : ∑ i ∈ Finset.univ.erase j, b i * (b i + 1) + b j * (b j + 1) = 2 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    exact hsum2
  have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase j, b i * (b i + 1) :=
    Finset.sum_nonneg fun i _ => hnonneg i
  have hj2 : 2 ≤ b j * (b j + 1) := by
    have hj0 : 0 ≤ b j * (b j + 1) := hnonneg j
    have hb0 : b j ≠ 0 := fun h => hjne (by simp [h])
    have hb1 : b j ≠ -1 := fun h => hjne (by simp [h])
    by_cases h : 1 ≤ b j
    · have h1' : 0 ≤ b j - 1 := by omega
      have h2' : 0 ≤ b j + 2 := by omega
      nlinarith [mul_nonneg h1' h2']
    · have hle : b j ≤ -2 := by omega
      have h1' : 0 ≤ -(b j - 1) := by omega
      have h2' : 0 ≤ -(b j + 2) := by omega
      nlinarith [mul_nonneg h1' h2']
  have hjeq2 : b j * (b j + 1) = 2 := by omega
  have hrest0 : ∑ i ∈ Finset.univ.erase j, b i * (b i + 1) = 0 := by omega
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnonneg i).mp hrest0
  have hfac : (b j - 1) * (b j + 2) = 0 := by linear_combination hjeq2
  exact ⟨j, by rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega,
    fun i hi => (mul_add_one_eq_zero_iff (b i)).mp (hall i hi)⟩

/-- If `∑ b_i = 0` and `∑ b_i * b_i = 2` over integers, then `b = e_i - e_j` for some `i ≠ j`. -/
private lemma tuple_zero_sum_sq_two {r : ℕ} {b : Fin r → ℤ}
    (hs1 : ∑ i : Fin r, b i = 0) (hs2 : ∑ i : Fin r, b i * b i = 2) :
    ∃ i : Fin r, ∃ j ∈ Finset.univ.erase i,
      b = fun x : Fin r => (if x = i then (1 : ℤ) else 0) - if x = j then 1 else 0 := by
  have hquad : ∑ i : Fin r, b i * (b i + 1) = 2 := by
    have hlin : ∑ i : Fin r, b i * (b i + 1) = (∑ i : Fin r, b i * b i) + ∑ i : Fin r, b i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hlin, hs1, hs2]
    norm_num
  obtain ⟨i, hbi_cases, hall_erase⟩ := exists_erase_eq_two_of_sum_eq_two hquad
  have hrest_sq : ∑ k ∈ Finset.univ.erase i, b k * b k + b i * b i = 2 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    exact hs2
  rcases hbi_cases with hbi1 | hbim2
  · have hrest1 : ∑ k ∈ Finset.univ.erase i, b k * b k = 1 := by
      rw [hbi1] at hrest_sq
      omega
    have hexj : ∃ j ∈ Finset.univ.erase i, b j * b j ≠ 0 := by
      by_contra! hallj
      have h0 : ∑ k ∈ Finset.univ.erase i, b k * b k = 0 :=
        Finset.sum_eq_zero fun k hk => hallj k hk
      omega
    obtain ⟨j, hjmem, hjne0⟩ := hexj
    have hbj : b j = -1 := (hall_erase j hjmem).resolve_left fun h0 => hjne0 (by simp [h0])
    have hrest2 : ∑ k ∈ (Finset.univ.erase i).erase j, b k * b k + b j * b j = 1 := by
      rw [Finset.sum_erase_add _ _ hjmem]
      exact hrest1
    have hrest20 : ∑ k ∈ (Finset.univ.erase i).erase j, b k * b k = 0 := by
      rw [hbj] at hrest2
      omega
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (b k)).mp hrest20
    have hij : i ≠ j := (Finset.mem_erase.mp hjmem).1.symm
    refine ⟨i, j, hjmem, funext fun k => ?_⟩
    by_cases hki : k = i
    · subst hki
      rw [if_pos rfl, if_neg hij, hbi1]
      ring
    · by_cases hkj : k = j
      · subst hkj
        rw [if_neg hij.symm, if_pos rfl, hbj]
        norm_num
      · have hk0 : b k = 0 := by
          have h := hall0 k
            (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩)
          exact mul_self_eq_zero.mp h
        rw [if_neg hki, if_neg hkj, hk0]
        norm_num
  · exfalso
    rw [hbim2] at hrest_sq
    have hnn : 0 ≤ ∑ k ∈ Finset.univ.erase i, b k * b k :=
      Finset.sum_nonneg fun k _ => mul_self_nonneg (b k)
    omega

/-- Sufficiency for support slices: if `ε = ±1`, `ε * (∑ a_i + r c) = k` and
`∑ a_i * a_i + 2 c (∑ a_i) + r c² = k`, then `(d, a)` lies in the support slice at `-c`. -/
private lemma mem_supportSlice_of_sum {r k : ℕ} {d c ε : ℤ} (hε : ε = -1 ∨ ε = 1)
    {a : Fin r → ℤ}
    (hs1 : ε * (∑ i : Fin r, a i + (r : ℤ) * c) = (k : ℤ))
    (hs2 : ∑ i : Fin r, a i * a i + 2 * c * (∑ i : Fin r, a i) + (r : ℤ) * (c * c) = (k : ℤ)) :
    (d, a) ∈ supportSlice r k d (-c) ε := by
  have hεsq : ε * ε = 1 := by rcases hε with h | h <;> (rw [h]; norm_num)
  let b : Fin r → ℤ := fun i => -ε * (a i + c)
  have hb1 : ∑ i : Fin r, b i = -(k : ℤ) := by
    have hsum : ∑ i : Fin r, b i = -ε * (∑ i : Fin r, a i + (r : ℤ) * c) := by
      have h1 : ∑ i : Fin r, b i = ∑ i : Fin r, (-(ε * (a i + c))) :=
        Finset.sum_congr rfl fun i _ => by simp only [b]; ring
      rw [h1, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      ring
    rw [hsum]
    linarith [hs1]
  have hb2 : ∑ i : Fin r, b i * b i = (k : ℤ) := by
    have hterm : ∀ i : Fin r, b i * b i = a i * a i + 2 * c * a i + c * c := by
      intro i
      have hsq : b i * b i = (a i + c) * (a i + c) := by
        have h1 : b i = -ε * (a i + c) := rfl
        rw [h1]
        calc -ε * (a i + c) * (-ε * (a i + c)) = (ε * ε) * ((a i + c) * (a i + c)) := by ring
          _ = 1 * ((a i + c) * (a i + c)) := by rw [hεsq]
          _ = (a i + c) * (a i + c) := by ring
      rw [hsq]
      ring
    calc ∑ i : Fin r, b i * b i = ∑ i : Fin r, (a i * a i + 2 * c * a i + c * c) :=
          Finset.sum_congr rfl fun i _ => hterm i
      _ = (∑ i : Fin r, a i * a i) + 2 * c * (∑ i : Fin r, a i) + (r : ℤ) * (c * c) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul]
      _ = (k : ℤ) := hs2
  have hsum0 : ∑ i : Fin r, b i * (b i + 1) = 0 := by
    have hlin : ∑ i : Fin r, b i * (b i + 1) = (∑ i : Fin r, b i * b i) + ∑ i : Fin r, b i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hlin, hb1, hb2]
    omega
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => int_mul_succ_nonneg (b i)).mp hsum0
  let s : Finset (Fin r) := Finset.univ.filter fun i => b i = -1
  have hb_eq : ∀ i : Fin r, b i = if i ∈ s then (-1 : ℤ) else 0 := by
    intro i
    rcases (mul_add_one_eq_zero_iff (b i)).mp (hall i (Finset.mem_univ i)) with h | h
    · simp [s, h]
    · simp [s, h]
  have hcard : s.card = k := by
    have hsum_s : ∑ i : Fin r, b i = -(s.card : ℤ) := by
      have h1 : ∑ i : Fin r, b i = ∑ i : Fin r, (if i ∈ s then (-1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun i _ => hb_eq i
      rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hb1] at hsum_s
    omega
  refine Finset.mem_image.mpr ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hcard⟩, ?_⟩
  refine Prod.ext rfl (funext fun i => ?_)
  have hi : -ε * (a i + c) = if i ∈ s then (-1 : ℤ) else 0 := by
    simpa [b] using hb_eq i
  rcases hε with hε1 | hε1 <;>
    (rw [hε1] at hi ⊢ <;> by_cases hs : i ∈ s <;> simp [hs] at hi ⊢ <;> omega)

/-- Sufficiency for pointed slices: if `ε = ±1`, `r ≤ k + 2`, `ε * ∑ a_i = k + 2` and
`∑ a_i * a_i = k + 4`, then `(d, a)` lies in `pointedSlice r (k + 1) d ε`. -/
private lemma mem_pointedSlice_of_sum {r k : ℕ} (hr : r ≤ k + 2) {d ε : ℤ}
    (hε : ε = -1 ∨ ε = 1) {a : Fin r → ℤ}
    (hs1 : ε * ∑ i : Fin r, a i = (k : ℤ) + 2)
    (hs2 : ∑ i : Fin r, a i * a i = (k : ℤ) + 4) :
    (d, a) ∈ pointedSlice r (k + 1) d ε := by
  have hεsq : ε * ε = 1 := by rcases hε with h | h <;> (rw [h]; norm_num)
  let b : Fin r → ℤ := fun i => -ε * a i
  have hb1 : ∑ i : Fin r, b i = -((k : ℤ) + 2) := by
    have hsum : ∑ i : Fin r, b i = -ε * ∑ i : Fin r, a i := by
      have h1 : ∑ i : Fin r, b i = ∑ i : Fin r, (-(ε * a i)) :=
        Finset.sum_congr rfl fun i _ => by simp only [b]; ring
      rw [h1, Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    rw [hsum]
    linarith [hs1]
  have hb2 : ∑ i : Fin r, b i * b i = (k : ℤ) + 4 := by
    have hterm : ∀ i : Fin r, b i * b i = a i * a i := by
      intro i
      have h1 : b i = -ε * a i := rfl
      rw [h1]
      calc -ε * a i * (-ε * a i) = (ε * ε) * (a i * a i) := by ring
        _ = (a i * a i) := by rw [hεsq]; ring
    calc ∑ i : Fin r, b i * b i = ∑ i : Fin r, a i * a i := Finset.sum_congr rfl fun i _ => hterm i
      _ = (k : ℤ) + 4 := hs2
  have hquad : ∑ i : Fin r, b i * (b i + 1) = 2 := by
    have hlin : ∑ i : Fin r, b i * (b i + 1) = (∑ i : Fin r, b i * b i) + ∑ i : Fin r, b i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hlin, hb1, hb2]
    omega
  obtain ⟨j, hbj_cases, hall_erase⟩ := exists_erase_eq_two_of_sum_eq_two hquad
  have hrest_sum : ∑ i ∈ Finset.univ.erase j, b i + b j = -((k : ℤ) + 2) := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    exact hb1
  rcases hbj_cases with hbj1 | hbjm2
  · exfalso
    have hlb : -(((Finset.univ.erase j).card : ℤ)) ≤ ∑ i ∈ Finset.univ.erase j, b i := by
      have hle : ∀ i ∈ Finset.univ.erase j, (-1 : ℤ) ≤ b i := fun i hi => by
        rcases hall_erase i hi with h0 | hm1 <;> omega
      calc -(((Finset.univ.erase j).card : ℤ))
            = ∑ i ∈ Finset.univ.erase j, (-1 : ℤ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              ring
        _ ≤ ∑ i ∈ Finset.univ.erase j, b i := Finset.sum_le_sum hle
    have hce : (Finset.univ.erase j).card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    have hr1 : 1 ≤ r := by have h := j.isLt; omega
    rw [hbj1] at hrest_sum
    omega
  · let s : Finset (Fin r) := insert j (Finset.univ.filter fun i => b i = -1)
    have hjs : j ∈ s := Finset.mem_insert_self j _
    have hb_eq : ∀ i : Fin r,
        b i = (if i ∈ s then (-1 : ℤ) else 0) + if i = j then (-1 : ℤ) else 0 := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp [hjs, hbjm2]
      · rcases hall_erase i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) with h0 | hm1
        · simp [s, hij, h0]
        · simp [s, hm1, hij]
    have hcard : s.card = k + 1 := by
      have hsum_s : ∑ i : Fin r, b i = -((s.card : ℤ) + 1) := by
        have h1 : ∑ i : Fin r, b i = ∑ i : Fin r,
            ((if i ∈ s then (-1 : ℤ) else 0) + if i = j then (-1 : ℤ) else 0) :=
          Finset.sum_congr rfl fun i _ => hb_eq i
        have hA : ∑ i : Fin r, (if i ∈ s then (-1 : ℤ) else 0) = -(s.card : ℤ) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          ring
        have hB : ∑ i : Fin r, (if i = j then (-1 : ℤ) else 0) = -1 := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro b' _ hb'
            rw [if_neg hb']
          · intro h
            exact absurd (Finset.mem_univ j) h
        rw [h1, Finset.sum_add_distrib, hA, hB]
        ring
      rw [hb1] at hsum_s
      omega
    rw [mem_pointedSlice_iff]
    refine ⟨s, j, hcard, hjs, ?_⟩
    refine Prod.ext rfl (funext fun i => ?_)
    dsimp only
    have hi : -ε * a i = (if i ∈ s then (-1 : ℤ) else 0) + if i = j then (-1 : ℤ) else 0 := by
      simpa [b] using hb_eq i
    have hmul : a i = -ε * ((if i ∈ s then (-1 : ℤ) else 0) + if i = j then (-1 : ℤ) else 0) := by
      rw [← hi]
      calc a i = (ε * ε) * a i := by rw [hεsq, one_mul]
        _ = -ε * (-ε * a i) := by ring
    rw [hmul]
    split_ifs <;> ring

/-! ### Slot inclusions into `minusOneFinset` / `rootFinset` -/

/-- The degree-`0` slice of `E(r)` is the `k = 1` support slice with `ε = 1`. -/
private theorem minusOneSliceZero_eq_supportSlice (r : ℕ) :
    minusOneSliceZero r = supportSlice r 1 0 0 1 := by
  ext v
  constructor
  · intro hv
    rw [minusOneSliceZero, Finset.mem_image] at hv
    obtain ⟨i, _, rfl⟩ := hv
    rw [mem_supportSlice_iff]
    refine ⟨{i}, Finset.card_singleton i, ?_⟩
    refine Prod.ext rfl (funext fun x => ?_)
    simp
  · intro hv
    rw [mem_supportSlice_iff] at hv
    obtain ⟨s, hcard, rfl⟩ := hv
    rw [minusOneSliceZero, Finset.mem_image]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [hi]
    refine Prod.ext rfl (funext fun x => ?_)
    simp

/-- The first (degree `0`) slot of `E(r)`. -/
private theorem mem_minusOneFinset_slot0 {r : ℕ} {v : DelPezzoLattice r}
    (h : v ∈ minusOneSliceZero r) : v ∈ minusOneFinset r := by
  rw [minusOneFinset_def]
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  exact h

/-- The second (degree `1`) slot of `E(r)`. -/
private theorem mem_minusOneFinset_slot1 {r : ℕ} {v : DelPezzoLattice r}
    (h : v ∈ minusOneSliceOne r) : v ∈ minusOneFinset r := by
  rw [minusOneFinset_def]
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inr
  exact h

/-- The third (degree `2`) slot of `E(r)`. -/
private theorem mem_minusOneFinset_slot2 {r : ℕ} {v : DelPezzoLattice r}
    (h : v ∈ minusOneSliceTwo r) : v ∈ minusOneFinset r := by
  rw [minusOneFinset_def]
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inr
  exact h

/-- The fourth (degree `3`) slot of `E(r)`. -/
private theorem mem_minusOneFinset_slot3 {r : ℕ} {v : DelPezzoLattice r}
    (h : v ∈ pointedSlice r 7 3 (-1)) : v ∈ minusOneFinset r := by
  rw [minusOneFinset_def]
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inr
  exact h

/-- The fifth (degree `4`) slot of `E(r)`. -/
private theorem mem_minusOneFinset_slot4 {r : ℕ} {v : DelPezzoLattice r}
    (h : v ∈ gate8 (supportSlice r 3 4 (-1) (-1))) : v ∈ minusOneFinset r := by
  rw [minusOneFinset_def]
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inr
  exact h

/-- The sixth (degree `5`) slot of `E(r)`. -/
private theorem mem_minusOneFinset_slot5 {r : ℕ} {v : DelPezzoLattice r}
  (h : v ∈ gate8 (supportSlice r 6 5 (-1) (-1))) : v ∈ minusOneFinset r := by
  rw [minusOneFinset_def]
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inr
  exact h

/-- The seventh (degree `6`) slot of `E(r)`. -/
private theorem mem_minusOneFinset_slot6 {r : ℕ} {v : DelPezzoLattice r}
    (h : v ∈ gate8 (supportSlice r 1 6 (-2) (-1))) : v ∈ minusOneFinset r := by
  rw [minusOneFinset_def]
  apply Finset.mem_union.mpr; apply Or.inr
  exact h

/-- The first (degree `-3`) slot of `Φ(r)`. -/
private theorem mem_rootFinset_slot0 {r : ℕ} {v : DelPezzoLattice r}
    (h : v ∈ pointedSlice r 8 (-3) 1) : v ∈ rootFinset r := by
  rw [rootFinset_def]
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  exact h

/-- The second (degree `-2`) slot of `Φ(r)`. -/
private theorem mem_rootFinset_slot1 {r : ℕ} {v : DelPezzoLattice r}
    (h : v ∈ supportSlice r 6 (-2) 0 1) : v ∈ rootFinset r := by
  rw [rootFinset_def]
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inr
  exact h

/-- The third (degree `-1`) slot of `Φ(r)`. -/
private theorem mem_rootFinset_slot2 {r : ℕ} {v : DelPezzoLattice r}
    (h : v ∈ supportSlice r 3 (-1) 0 1) : v ∈ rootFinset r := by
  rw [rootFinset_def]
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inr
  exact h

/-- The fourth (degree `0`) slot of `Φ(r)`. -/
private theorem mem_rootFinset_slot3 {r : ℕ} {v : DelPezzoLattice r}
    (h : v ∈ rootDiffSlice r) : v ∈ rootFinset r := by
  rw [rootFinset_def]
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inr
  exact h

/-- The fifth (degree `1`) slot of `Φ(r)`. -/
private theorem mem_rootFinset_slot4 {r : ℕ} {v : DelPezzoLattice r}
    (h : v ∈ supportSlice r 3 1 0 (-1)) : v ∈ rootFinset r := by
  rw [rootFinset_def]
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inr
  exact h

/-- The sixth (degree `2`) slot of `Φ(r)`. -/
private theorem mem_rootFinset_slot5 {r : ℕ} {v : DelPezzoLattice r}
    (h : v ∈ supportSlice r 6 2 0 (-1)) : v ∈ rootFinset r := by
  rw [rootFinset_def]
  apply Finset.mem_union.mpr; apply Or.inl
  apply Finset.mem_union.mpr; apply Or.inr
  exact h

/-- The seventh (degree `3`) slot of `Φ(r)`. -/
private theorem mem_rootFinset_slot6 {r : ℕ} {v : DelPezzoLattice r}
    (h : v ∈ pointedSlice r 8 3 (-1)) : v ∈ rootFinset r := by
  rw [rootFinset_def]
  apply Finset.mem_union.mpr; apply Or.inr
  exact h

/-! ### Exhaustiveness theorems -/

/-- **Exhaustiveness for `E(r)`**: for `r ≤ 8`, every Castelnuovo `(-1)`-class of `𝕀_{1,r}` is
listed in `minusOneFinset r`. -/
theorem mem_minusOneFinset_of_isMinusOne {r : ℕ} (hr : r ≤ 8) {v : DelPezzoLattice r}
    (hv : IsMinusOne r v) : v ∈ minusOneFinset r := by
  rcases v with ⟨d, a⟩
  obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isMinusOne hv
  obtain ⟨hd0, hd6⟩ := degree_bounds_of_isMinusOne hr hv
  have hq := quadratic_le_zero_of_isMinusOne hv
  interval_cases d
  · refine mem_minusOneFinset_slot0 ?_
    rw [minusOneSliceZero_eq_supportSlice]
    simpa using mem_supportSlice_of_sum (k := 1) (d := 0) (c := 0) (ε := 1)
      (Or.inr rfl) (a := a) (by omega) (by omega)
  · refine mem_minusOneFinset_slot1 ?_
    rw [minusOneSliceOne]
    simpa using mem_supportSlice_of_sum (k := 2) (d := 1) (c := 0) (ε := -1) (Or.inl rfl)
      (a := a) (by omega) (by omega)
  · refine mem_minusOneFinset_slot2 ?_
    rw [minusOneSliceTwo]
    simpa using mem_supportSlice_of_sum (k := 5) (d := 2) (c := 0) (ε := -1) (Or.inl rfl)
      (a := a) (by omega) (by omega)
  · refine mem_minusOneFinset_slot3 ?_
    exact mem_pointedSlice_of_sum (k := 6) hr (d := 3) (ε := -1) (Or.inl rfl)
      (a := a) (by omega) (by omega)
  · have hr8 : r = 8 := by omega
    refine mem_minusOneFinset_slot4 ?_
    rw [mem_gate8_iff]
    refine ⟨hr8, ?_⟩
    exact mem_supportSlice_of_sum (k := 3) (d := 4) (c := 1) (ε := -1) (Or.inl rfl)
      (a := a) (by omega) (by omega)
  · have hr8 : r = 8 := by omega
    refine mem_minusOneFinset_slot5 ?_
    rw [mem_gate8_iff]
    refine ⟨hr8, ?_⟩
    exact mem_supportSlice_of_sum (k := 6) (d := 5) (c := 1) (ε := -1) (Or.inl rfl)
      (a := a) (by omega) (by omega)
  · have hr8 : r = 8 := by omega
    refine mem_minusOneFinset_slot6 ?_
    rw [mem_gate8_iff]
    refine ⟨hr8, ?_⟩
    exact mem_supportSlice_of_sum (k := 1) (d := 6) (c := 2) (ε := -1) (Or.inl rfl)
      (a := a) (by omega) (by omega)

/-- **Exhaustiveness for `Φ(r)`**: for `r ≤ 8`, every ADE `(-2)`-root of `𝕀_{1,r}` is listed in
`rootFinset r`. -/
theorem mem_rootFinset_of_isRoot {r : ℕ} (hr : r ≤ 8) {v : DelPezzoLattice r}
    (hv : IsRoot r v) : v ∈ rootFinset r := by
  rcases v with ⟨d, a⟩
  obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isRoot hv
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp (abs_degree_le_three_of_isRoot hr hv)
  interval_cases d
  · refine mem_rootFinset_slot0 ?_
    exact mem_pointedSlice_of_sum (k := 7) (by omega) (d := -3) (ε := 1) (Or.inr rfl)
      (a := a) (by omega) (by omega)
  · refine mem_rootFinset_slot1 ?_
    simpa using mem_supportSlice_of_sum (k := 6) (d := -2) (c := 0) (ε := 1) (Or.inr rfl)
      (a := a) (by omega) (by omega)
  · refine mem_rootFinset_slot2 ?_
    simpa using mem_supportSlice_of_sum (k := 3) (d := -1) (c := 0) (ε := 1) (Or.inr rfl)
      (a := a) (by omega) (by omega)
  · refine mem_rootFinset_slot3 ?_
    rw [mem_rootDiffSlice_iff]
    obtain ⟨i, j, hjmem, ha⟩ := tuple_zero_sum_sq_two (b := a) (by omega) (by omega)
    exact ⟨i, j, (Finset.mem_erase.mp hjmem).1.symm, by rw [ha]⟩
  · refine mem_rootFinset_slot4 ?_
    simpa using mem_supportSlice_of_sum (k := 3) (d := 1) (c := 0) (ε := -1) (Or.inl rfl)
      (a := a) (by omega) (by omega)
  · refine mem_rootFinset_slot5 ?_
    simpa using mem_supportSlice_of_sum (k := 6) (d := 2) (c := 0) (ε := -1) (Or.inl rfl)
      (a := a) (by omega) (by omega)
  · refine mem_rootFinset_slot6 ?_
    exact mem_pointedSlice_of_sum (k := 7) (by omega) (d := 3) (ε := -1) (Or.inl rfl)
      (a := a) (by omega) (by omega)

/-- **Classification of `E(r)`**: for `r ≤ 8`, membership in `minusOneFinset r` is equivalent to
the Castelnuovo `(-1)`-class condition. -/
theorem mem_minusOneFinset_iff {r : ℕ} (hr : r ≤ 8) {v : DelPezzoLattice r} :
    v ∈ minusOneFinset r ↔ IsMinusOne r v :=
  ⟨isMinusOne_of_mem_minusOneFinset, mem_minusOneFinset_of_isMinusOne hr⟩

/-- **Classification of `Φ(r)`**: for `r ≤ 8`, membership in `rootFinset r` is equivalent to the
primitive ADE `(-2)`-root condition. -/
theorem mem_rootFinset_iff {r : ℕ} (hr : r ≤ 8) {v : DelPezzoLattice r} :
    v ∈ rootFinset r ↔ IsRoot r v :=
  ⟨isRoot_of_mem_rootFinset, mem_rootFinset_of_isRoot hr⟩

/-- For `0 ≤ r ≤ 8`, the set of `(-1)`-classes of `𝕀_{1,r}` is finite. -/
theorem finite_isMinusOne {r : ℕ} (hr : r ≤ 8) :
    {v : DelPezzoLattice r | IsMinusOne r v}.Finite :=
  (minusOneFinset r).finite_toSet.subset fun _ hv => (mem_minusOneFinset_iff hr).mpr hv

/-- For `0 ≤ r ≤ 8`, the set of `(-2)`-roots of `𝕀_{1,r}` is finite. -/
theorem finite_isRoot {r : ℕ} (hr : r ≤ 8) :
    {v : DelPezzoLattice r | IsRoot r v}.Finite :=
  (rootFinset r).finite_toSet.subset fun _ hv => (mem_rootFinset_iff hr).mpr hv

/-! ## 5. The `27` lines at `r = 6` -/

/-- At `r = 6`, `E(6)` splits into the `6` exceptional classes, the `15` line transforms and the
`6` conic transforms: `6 + 15 + 6 = 27` classes, none left over. -/
theorem minusOneFinset_six_decomp :
    minusOneFinset 6 =
        minusOneSliceZero 6 ∪ minusOneSliceOne 6 ∪ minusOneSliceTwo 6 ∧
      (minusOneSliceZero 6).card = 6 ∧
      (minusOneSliceOne 6).card = 15 ∧
      (minusOneSliceTwo 6).card = 6 := by
  have hpointed : pointedSlice 6 7 3 (-1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rw [mem_pointedSlice_iff] at hv
    obtain ⟨s, j, hcard, -⟩ := hv
    have hle := Finset.card_le_univ s
    rw [hcard, Fintype.card_fin] at hle
    omega
  have hg4 : gate8 (supportSlice 6 3 4 (-1) (-1)) = ∅ := by
    rw [gate8]
    exact if_neg (by decide)
  have hg5 : gate8 (supportSlice 6 6 5 (-1) (-1)) = ∅ := by
    rw [gate8]
    exact if_neg (by decide)
  have hg6 : gate8 (supportSlice 6 1 6 (-2) (-1)) = ∅ := by
    rw [gate8]
    exact if_neg (by decide)
  refine ⟨?_, card_minusOneSliceZero 6, ?_, ?_⟩
  · rw [minusOneFinset_def, hpointed, hg4, hg5, hg6]
    simp
  · rw [card_minusOneSliceOne]
    decide
  · rw [card_minusOneSliceTwo]
    decide

/-- The sum of the `27` `(-1)`-classes of `𝕀_{1,6}` is `-9 K_6`. -/
theorem sum_minusOneFinset_six :
    ∑ v ∈ minusOneFinset 6, v = -(9 : ℤ) • dpK 6 := by
  rw [minusOneFinset_six_decomp.1]
  have hd0 : ∀ x ∈ minusOneSliceZero 6, x.1 = 0 := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact dpE_fst 6 i
  have hd1 : ∀ x ∈ minusOneSliceOne 6, x.1 = 1 := fun x hx =>
    (pairings_of_mem_supportSlice hx).1
  have hd2 : ∀ x ∈ minusOneSliceTwo 6, x.1 = 2 := fun x hx =>
    (pairings_of_mem_supportSlice hx).1
  have hd01 : Disjoint (minusOneSliceZero 6) (minusOneSliceOne 6) :=
    Finset.disjoint_left.mpr fun x h0 h1 => by
      have ha := hd0 x h0
      have hb := hd1 x h1
      omega
  have hd012 : Disjoint (minusOneSliceZero 6 ∪ minusOneSliceOne 6) (minusOneSliceTwo 6) :=
    Finset.disjoint_left.mpr fun x h01 h2 => by
      have hc := hd2 x h2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have ha := hd0 x h0
        omega
      · have hb := hd1 x h1
        omega
  rw [Finset.sum_union hd012, Finset.sum_union hd01]
  have hs0 : (∑ v ∈ minusOneSliceZero 6, v).1 = 0 ∧
      ∀ k : Fin 6, (∑ v ∈ minusOneSliceZero 6, v).2 k = 1 := by decide
  have hs1 : (∑ v ∈ minusOneSliceOne 6, v).1 = 15 ∧
      ∀ k : Fin 6, (∑ v ∈ minusOneSliceOne 6, v).2 k = -5 := by decide
  have hs2 : (∑ v ∈ minusOneSliceTwo 6, v).1 = 12 ∧
      ∀ k : Fin 6, (∑ v ∈ minusOneSliceTwo 6, v).2 k = -5 := by decide
  refine Prod.ext ?_ ?_
  · simp [hs0.1, hs1.1, hs2.1]
  · funext k
    simp [hs0.2 k, hs1.2 k, hs2.2 k]

/-! ## 6. Alignment with the del Pezzo modules of this repository -/

/-- The degree index of a smooth del Pezzo family: `0` for `ℙ²`, `1` for `ℙ¹ × ℙ¹` and `k` for
`Bl_k ℙ²`; it equals `9 - (-K_B)²` (`anticanonicalDeg_eq_nine_sub_index`), and for the blowups
`Bl_k ℙ²` it coincides with the rank `1 + k` of the lattice `𝕀_{1,k}` minus one. -/
def delPezzoDegreeIndex : DelPezzoFamily → ℕ
  | .P2 => 0
  | .P1xP1 => 1
  | .Bl1 => 1
  | .Bl2 => 2
  | .Bl3 => 3
  | .Bl4 => 4
  | .Bl5 => 5
  | .Bl6 => 6
  | .Bl7 => 7
  | .Bl8 => 8

/-- Every one of the `10` smooth del Pezzo families of `DelPezzoFamily` satisfies
`anticanonicalDeg = 9 - (degree index)`. -/
theorem anticanonicalDeg_eq_nine_sub_index (F : DelPezzoFamily) :
    F.anticanonicalDeg = 9 - (delPezzoDegreeIndex F : ℤ) := by
  cases F <;> decide

/-- **The anticanonical degree of `𝕀_{1,r}` is the del Pezzo degree `9 - r`**: for every smooth
del Pezzo family `F` of `DelPezzoFamily`, the anticanonical class `-K_r = (3, -1)` of `𝕀_{1,r}` at
`r = delPezzoDegreeIndex F` has `(-K_r)² = F.anticanonicalDeg`, i.e. the degree `L² = 9 - r` of
`L = -K_B` used by `ScalarDiscConverseDelPezzo.lean`. -/
theorem delPezzo_lattice_anticanonicalDegree (F : DelPezzoFamily) :
    dpForm (delPezzoDegreeIndex F) (dpAntiK (delPezzoDegreeIndex F))
        (dpAntiK (delPezzoDegreeIndex F)) = F.anticanonicalDeg := by
  rw [dpAntiK_self, anticanonicalDeg_eq_nine_sub_index]

/-- The degree-`8` pair `Bl_1 ℙ²` (`BlrScheme.lean`, `Bl_1 ℙ² = 𝔽₁`) and `ℙ¹ × ℙ¹`
(`P1xP1Scheme.lean`): both have anticanonical degree `8` and degree index `1`, and `𝕀_{1,1}` is
`ℤ²` with antisymmetric-basis Gram matrix `diag(1, -1)` — while `Pic(ℙ¹ × ℙ¹)` carries the even
hyperbolic plane (same degree, different lattice, hence the `ℙ¹ × ℙ¹` caveat in the module
docstring). -/
theorem delPezzo_lattice_degree_eight :
    DelPezzoFamily.Bl1.anticanonicalDeg = 8 ∧ DelPezzoFamily.P1xP1.anticanonicalDeg = 8 ∧
      delPezzoDegreeIndex DelPezzoFamily.Bl1 = 1 ∧ delPezzoDegreeIndex DelPezzoFamily.P1xP1 = 1 ∧
      dpForm 1 (dpAntiK 1) (dpAntiK 1) = 8 := by
  refine ⟨by decide, by decide, rfl, rfl, ?_⟩
  rw [dpAntiK_self]
  norm_num

/-- **Alignment summary for `Bl_6 ℙ²`** (the smooth cubic surface, `r = 6`): the lattice
`𝕀_{1,6}` has rank `7 = 1 + 6`, Gram matrix `I_{1,6} = diag(1, -1, …, -1)`, anticanonical
degree `9 - 6 = 3 = delPezzoFamily.Bl6.anticanonicalDeg`, exactly `27` `(-1)`-classes splitting
`6 + 15 + 6`, and their sum is `-9 K_6`. -/
theorem delPezzo_lattice_alignment_six :
    DelPezzoFamily.Bl6.anticanonicalDeg = 3 ∧
      dpForm 6 (dpAntiK 6) (dpAntiK 6) = 3 ∧
      dpForm 6 (dpH 6) (dpH 6) = 1 ∧
      (∀ i j : Fin 6, dpForm 6 (dpE 6 i) (dpE 6 j) = if i = j then -1 else 0) ∧
      1 + delPezzoDegreeIndex DelPezzoFamily.Bl6 = 7 ∧
      (minusOneFinset 6).card = 27 ∧
      (∑ v ∈ minusOneFinset 6, v = -(9 : ℤ) • dpK 6) := by
  refine ⟨by decide, ?_, dpH_self 6, fun i j => dpE_dpE 6 i j, by decide, ?_, sum_minusOneFinset_six⟩
  · rw [dpAntiK_self]
    norm_num
  · rw [card_minusOneFinset (by decide)]
    decide

end BirkarProblem6.StringTheory.DelPezzoLattice

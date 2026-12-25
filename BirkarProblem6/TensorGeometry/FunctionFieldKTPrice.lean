import Mathlib
import BirkarProblem6.TensorGeometry.PlacedTensorPrice
import BirkarProblem6.TensorGeometry.GeneralHMTCBridge
import BirkarProblem6.StringTheory.Weierstrass7Brane

/-!
# Global 1-Dimensional Function-Field `k(t)` Product Formula & Elliptic-Surface HMTC Package

Unconditionally proves the global 1-dimensional function-field (`ℙ¹_k`, base dimension `dim B = 1`)
counterpart to the number-field `ColdPrice` bridge — requiring **no archimedean analysis**, since
the unique place at infinity of `k(t)` is nonarchimedean with valuation `ord_∞(P / Q) = deg Q - deg P`.

Main proved results (zero `sorry`, zero `admit`, zero custom axioms):

1. **Global product formula over `k[t]` and `k(t)` (for ANY field `k` with `[DecidableEq k]`)**:
   - `normalizedFactors_natDegree_sum` & `sum_count_mul_natDegree_eq`: exact degree conservation
     `((normalizedFactors P).map natDegree).sum = ∑ p ∈ bad, count p * deg p = P.natDegree`
     for every nonzero `P : k[X]` (using `Polynomial.leadingCoeff_mul_prod_normalizedFactors`).
   - `emultiplicity_eq_count_normalizedFactors_of_mem` &
     `count_normalizedFactors_eq_emultiplicity_toNat` (plus monic irreducible version for all `p`):
     exact match between `Multiset.count p (normalizedFactors P)` and `emultiplicity p P`.
   - `global_kT_product_formula_poly`, `global_kT_product_formula_poly_real`, and
     `global_kT_product_formula_poly_emultiplicity`:
     `∑ p ∈ bad, count p * deg p + ordInfPoly P = 0` with `ordInfPoly P := -(P.natDegree : ℤ)`.
   - `global_kT_product_formula_rat` & `global_kT_product_formula_ratFunc` (with rescaling invariance
     `ordFiniteRat_mul_left`, `ordInfRat_mul_left`): exact product formula on `ℙ¹_k` for every
     nonzero rational function `x ∈ (RatFunc k)×`.
   - `normalizedFactors_count_mul`, `normalizedFactors_count_prod`, and
     `normalizedFactors_count_zero_of_not_mem`: multiplicativity across products and vanishing
     outside the finite support `(normalizedFactors P).toFinset`.

2. **Global `k(t)` simultaneous `diagLoss` comparison & bad-place count**:
   - Scalar `q = 1`: exact equality `∑ p ∈ bad, diagLoss w (fun _ => count p * deg p) lam = lam * P.natDegree`
     for every `w > 0` and every `lam : ℝ`, bad-place count `bad.card ≤ P.natDegree`, weighted
     degree sum `∑ p ∈ bad, deg p ≤ P.natDegree`, and full all-closed-points coverage.
   - General rank-`q` polynomial matrices `M : Matrix (Fin q) (Fin q) k[X]` (`M.det ≠ 0`,
     entry degree `≤ D`): `poly_matrix_det_natDegree_le` (`M.det.natDegree ≤ q * D`),
     global multiplicity sum `≤ q * D`, global `diagLoss` simultaneous comparison `≤ lam * D`
     for every `w > 0` and `lam ≥ 0` (exact `1/q` cancellation in `diagLoss_le_mean_mul_lam`),
     full all-closed-points coverage, intrinsic SNF version `global_kT_matrix_snf_comparison`
     reusing `Rules.exists_snf_factors_of_nonzero_minor` over the PID `k[X]`, and the
     `polyMatrixPriceInput` witness with `UniformFamilyHeightBound P D`.

3. **Global Weierstrass elliptic surfaces over `ℙ¹_k` (`d = 2`, height `n`)**:
   - `EllipticSurfaceFam k n`, `global_weierstrass_disc_natDegree_le` (`Δ.natDegree ≤ 12 * n`),
     `ordInfElliptic n Δ := (12 * n : ℤ) - (Δ.natDegree : ℤ)`,
     `global_weierstrass_kT_degree_identity` (`0 ≤ ordInfElliptic n Δ` and
     `∑_{finite p} count p * deg p + ordInfElliptic n Δ = 12 * n`, giving `12` for rational
     elliptic surfaces `n = 1` and `24` for K3 surfaces `n = 2`),
     `global_weierstrass_kT_bad_fiber_card_le` (`≤ 12 * n`, `≤ 12`, `≤ 24`),
     and concrete sharpness witness `explicit_k3_global_kT_product_formula` (`14 + 10 = 24`).
   - Explicit `PriceInput` instances over the entire family `EllipticSurfaceFam k n`:
     - sharp `q = 1` `weierstrassSurfacePriceInput` (`width = 1`, `height = 12 * n`),
     - Sylvester `q = 5` `exists_weierstrass_sylvester_surface_priceInput`
       (`width = 1`, `height = 6 * n`, total `5 * 6n = 30n` vs `12n`, exact `2/5` slack in
       `weierstrass_kT_presentation_slack`).
   - `weierstrass_surface_uniform_codim1_threshold`: plugs `weierstrassSurfacePriceInput`
     directly into `uniform_family_codim1_klt_threshold` to obtain the unconditional uniform
     global codimension-1 threshold `t₀ = (1 - β) / (b * β + 12 * n)` simultaneously across
     every surface `x ∈ EllipticSurfaceFam k n` and **all** closed points of `ℙ¹_k`
     (including the fiber at `∞`), plus the `B = 0` specialization `t₀ = 1 / (12 * n)`.

## Honest scope note

- This module closes the **1-dimensional base (`dim B = 1`)** global function-field case
  (`k(t)` / `ℙ¹_k`, elliptic surfaces / K3, `d = 2`) with no archimedean analysis needed.
- It does **not** close higher-dimensional function fields (`dim B ≥ 2`, e.g. `ℂ(B)` for
  `B = ℙ²` elliptic CY3), which require polarization intersection degrees `D · H^{d-2}` or
  curve slicing.
- The algebraic discriminant `weierstrassDiscriminant f g = 4 f³ + 27 g² = det (sylvesterCubic f g)`
  holds over any field `k`; identifying `-16 * Δ` with the full elliptic-surface discriminant
  (`WeierstrassCurve.Δ_short`) uses short Weierstrass form (requiring `char k ∉ {2, 3}` for
  general elliptic surfaces).
- As with `uniform_family_codim1_klt_threshold`, the threshold theorem controls **codimension-1
  multiplicities only** — not full `klt`/`slc` or codimension-2 `(4, 6)` loci (see
  `GeneralHMTCBridge.lean` §4 for the formal separation theorem).
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.TensorGeometry

open scoped BigOperators Matrix Polynomial
open BirkarProblem6.Rules
open BirkarProblem6.UsageB
open BirkarProblem6.StringTheory

/-! ## §1. Global Product Formula over `k[t]` and `k(t)` (`ℙ¹_k`) -/

/-- Valuation at infinity of a polynomial `P ∈ k[t]`: `ord_∞(P) := -deg(P)`. -/
def ordInfPoly {k : Type*} [CommRing k] (P : k[X]) : ℤ :=
  -(P.natDegree : ℤ)

/-- Every element of `UniqueFactorizationMonoid.normalizedFactors P` (for nonzero `P : k[X]`)
is monic, irreducible, and divides `P`. -/
theorem mem_normalizedFactors_monic_and_irred {k : Type*} [Field k] [DecidableEq k]
    {P p : k[X]} (hP : P ≠ 0) (hp : p ∈ UniqueFactorizationMonoid.normalizedFactors P) :
    Irreducible p ∧ p.Monic ∧ p ∣ P :=
  (Polynomial.mem_normalizedFactors_iff hP).mp hp

/-- **Exact degree conservation over `k[t]`** for any field `k` and any nonzero `P : k[X]`:
the sum of degrees (with multiplicity) of all normalized (monic irreducible) factors equals
`P.natDegree`. -/
theorem normalizedFactors_natDegree_sum {k : Type*} [Field k] [DecidableEq k]
    {P : k[X]} (hP : P ≠ 0) :
    ((UniqueFactorizationMonoid.normalizedFactors P).map Polynomial.natDegree).sum =
      P.natDegree := by
  have hfac : Polynomial.C P.leadingCoeff *
      (UniqueFactorizationMonoid.normalizedFactors P).prod = P :=
    Polynomial.leadingCoeff_mul_prod_normalizedFactors P
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hdeg := congrArg Polynomial.natDegree hfac
  rw [Polynomial.natDegree_C_mul hlc,
      Polynomial.natDegree_multiset_prod _
        (UniqueFactorizationMonoid.zero_notMem_normalizedFactors P)] at hdeg
  exact hdeg

/-- Finset form of exact degree conservation over all finite monic irreducible closed points
`p ∈ (normalizedFactors P).toFinset`. -/
theorem sum_count_mul_natDegree_eq {k : Type*} [Field k] [DecidableEq k]
    {P : k[X]} (hP : P ≠ 0) :
    ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors P).toFinset,
      (UniqueFactorizationMonoid.normalizedFactors P).count p * p.natDegree = P.natDegree := by
  have h := Finset.sum_multiset_map_count
    (UniqueFactorizationMonoid.normalizedFactors P) Polynomial.natDegree
  simp only [nsmul_eq_mul, Nat.cast_id] at h
  rw [← h, normalizedFactors_natDegree_sum hP]

/-- For every monic irreducible polynomial `p : k[X]` and nonzero `P : k[X]`,
`emultiplicity p P` equals `(normalizedFactors P).count p` in `ℕ∞`. -/
theorem emultiplicity_eq_count_normalizedFactors_of_monic_irred
    {k : Type*} [Field k] [DecidableEq k]
    {P p : k[X]} (hP : P ≠ 0) (hp : Irreducible p) (hmon : p.Monic) :
    emultiplicity p P =
      (((UniqueFactorizationMonoid.normalizedFactors P).count p : ℕ) : ℕ∞) := by
  have h := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hp hP
  rwa [hmon.normalize_eq_self] at h

/-- For every monic irreducible `p : k[X]` and nonzero `P : k[X]`,
`(normalizedFactors P).count p = (emultiplicity p P).toNat`. -/
theorem count_normalizedFactors_eq_emultiplicity_toNat_of_monic_irred
    {k : Type*} [Field k] [DecidableEq k]
    {P p : k[X]} (hP : P ≠ 0) (hp : Irreducible p) (hmon : p.Monic) :
    (UniqueFactorizationMonoid.normalizedFactors P).count p = (emultiplicity p P).toNat := by
  rw [emultiplicity_eq_count_normalizedFactors_of_monic_irred hP hp hmon, ENat.toNat_natCast]

/-- For every `p ∈ normalizedFactors P` (nonzero `P : k[X]`), `emultiplicity p P` matches
`(normalizedFactors P).count p` in `ℕ∞`. -/
theorem emultiplicity_eq_count_normalizedFactors_of_mem
    {k : Type*} [Field k] [DecidableEq k]
    {P p : k[X]} (hP : P ≠ 0) (hp : p ∈ UniqueFactorizationMonoid.normalizedFactors P) :
    emultiplicity p P =
      (((UniqueFactorizationMonoid.normalizedFactors P).count p : ℕ) : ℕ∞) := by
  have h := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
    (UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp) hP
  rwa [UniqueFactorizationMonoid.normalize_normalized_factor p hp] at h

/-- For every `p ∈ normalizedFactors P` (nonzero `P : k[X]`),
`(normalizedFactors P).count p = (emultiplicity p P).toNat`. -/
theorem count_normalizedFactors_eq_emultiplicity_toNat
    {k : Type*} [Field k] [DecidableEq k]
    {P p : k[X]} (hP : P ≠ 0) (hp : p ∈ UniqueFactorizationMonoid.normalizedFactors P) :
    (UniqueFactorizationMonoid.normalizedFactors P).count p = (emultiplicity p P).toNat := by
  rw [emultiplicity_eq_count_normalizedFactors_of_mem hP hp, ENat.toNat_natCast]

/-- **Global `ℙ¹_k` product formula for any nonzero polynomial `P ∈ k[t]`** (in `ℤ`):
the degree-weighted sum of all finite monic irreducible valuations plus `ord_∞(P) = -deg(P)`
equals `0`. -/
theorem global_kT_product_formula_poly {k : Type*} [Field k] [DecidableEq k]
    {P : k[X]} (hP : P ≠ 0) :
    ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors P).toFinset,
      ((UniqueFactorizationMonoid.normalizedFactors P).count p : ℤ) * (p.natDegree : ℤ) +
        ordInfPoly P = 0 := by
  have hnat := sum_count_mul_natDegree_eq hP
  have hint :
      (∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors P).toFinset,
        ((UniqueFactorizationMonoid.normalizedFactors P).count p : ℤ) * (p.natDegree : ℤ)) =
      (P.natDegree : ℤ) := by
    exact_mod_cast hnat
  unfold ordInfPoly
  linarith

/-- Real-valued weighted form of the global `ℙ¹_k` product formula for any nonzero `P ∈ k[t]`. -/
theorem global_kT_product_formula_poly_real {k : Type*} [Field k] [DecidableEq k]
    {P : k[X]} (hP : P ≠ 0) :
    ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors P).toFinset,
      (((UniqueFactorizationMonoid.normalizedFactors P).count p * p.natDegree : ℕ) : ℝ) +
        (-(P.natDegree : ℝ)) = 0 := by
  have hnat := sum_count_mul_natDegree_eq hP
  have hR :
      (∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors P).toFinset,
        (((UniqueFactorizationMonoid.normalizedFactors P).count p * p.natDegree : ℕ) : ℝ)) =
      (P.natDegree : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Global `ℙ¹_k` product formula expressed directly in terms of `(emultiplicity p P).toNat`. -/
theorem global_kT_product_formula_poly_emultiplicity {k : Type*} [Field k] [DecidableEq k]
    {P : k[X]} (hP : P ≠ 0) :
    ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors P).toFinset,
      ((emultiplicity p P).toNat : ℤ) * (p.natDegree : ℤ) + ordInfPoly P = 0 := by
  have hrew :
      ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors P).toFinset,
        ((emultiplicity p P).toNat : ℤ) * (p.natDegree : ℤ) =
      ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors P).toFinset,
        ((UniqueFactorizationMonoid.normalizedFactors P).count p : ℤ) * (p.natDegree : ℤ) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [count_normalizedFactors_eq_emultiplicity_toNat hP (Multiset.mem_toFinset.mp hp)]
  rw [hrew]
  exact global_kT_product_formula_poly hP

/-- Multiplicativity of `normalizedFactors` counts across nonzero products `P * Q`. -/
theorem normalizedFactors_count_mul {k : Type*} [Field k] [DecidableEq k]
    {P Q p : k[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (UniqueFactorizationMonoid.normalizedFactors (P * Q)).count p =
      (UniqueFactorizationMonoid.normalizedFactors P).count p +
        (UniqueFactorizationMonoid.normalizedFactors Q).count p := by
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hP hQ, Multiset.count_add]

/-- Multiplicativity of `normalizedFactors` counts across finite nonzero products `∏ j, d j`. -/
theorem normalizedFactors_count_prod {k : Type*} [Field k] [DecidableEq k] {q : ℕ}
    (d : Fin q → k[X]) (hd : ∀ j, d j ≠ 0) (p : k[X]) :
    (UniqueFactorizationMonoid.normalizedFactors (∏ j : Fin q, d j)).count p =
      ∑ j : Fin q, (UniqueFactorizationMonoid.normalizedFactors (d j)).count p := by
  induction q with
  | zero =>
    rw [Fin.prod_univ_zero, Fin.sum_univ_zero,
        UniqueFactorizationMonoid.normalizedFactors_one, Multiset.count_zero]
  | succ q ih =>
    have htail : ∏ i : Fin q, d i.succ ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hd i.succ
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ,
        normalizedFactors_count_mul (hd 0) htail,
        ih (fun i => d i.succ) (fun i => hd i.succ)]

/-- Outside `(normalizedFactors P).toFinset`, the factor multiplicity is identically `0`. -/
theorem normalizedFactors_count_zero_of_not_mem {k : Type*} [Field k] [DecidableEq k]
    {P p : k[X]} (hnot : p ∉ (UniqueFactorizationMonoid.normalizedFactors P).toFinset) :
    (UniqueFactorizationMonoid.normalizedFactors P).count p = 0 :=
  Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hnot)

/-- Finite-place valuation `ord_p(P / Q) = ord_p(P) - ord_p(Q)` for nonzero `P, Q ∈ k[t]`. -/
def ordFiniteRat {k : Type*} [Field k] [DecidableEq k] (P Q p : k[X]) : ℤ :=
  ((UniqueFactorizationMonoid.normalizedFactors P).count p : ℤ) -
    ((UniqueFactorizationMonoid.normalizedFactors Q).count p : ℤ)

/-- Infinite-place valuation `ord_∞(P / Q) = deg Q - deg P` for nonzero `P, Q ∈ k[t]`. -/
def ordInfRat {k : Type*} [CommRing k] (P Q : k[X]) : ℤ :=
  (Q.natDegree : ℤ) - (P.natDegree : ℤ)

/-- Rescaling invariance of `ordFiniteRat` under `(P, Q) ↦ (R * P, R * Q)` for nonzero `R`. -/
theorem ordFiniteRat_mul_left {k : Type*} [Field k] [DecidableEq k]
    {R P Q p : k[X]} (hR : R ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ordFiniteRat (R * P) (R * Q) p = ordFiniteRat P Q p := by
  unfold ordFiniteRat
  rw [normalizedFactors_count_mul hR hP, normalizedFactors_count_mul hR hQ]
  push_cast
  ring

/-- Rescaling invariance of `ordInfRat` under `(P, Q) ↦ (R * P, R * Q)` for nonzero `R`. -/
theorem ordInfRat_mul_left {k : Type*} [Field k]
    {R P Q : k[X]} (hR : R ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ordInfRat (R * P) (R * Q) = ordInfRat P Q := by
  have hRP : (R * P).natDegree = R.natDegree + P.natDegree :=
    Polynomial.natDegree_mul'
      (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hR)
        (Polynomial.leadingCoeff_ne_zero.mpr hP))
  have hRQ : (R * Q).natDegree = R.natDegree + Q.natDegree :=
    Polynomial.natDegree_mul'
      (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hR)
        (Polynomial.leadingCoeff_ne_zero.mpr hQ))
  unfold ordInfRat
  rw [hRP, hRQ]
  push_cast
  ring

/-- **Global `ℙ¹_k` product formula for rational functions `P / Q ∈ k(t)×`** (represented by
arbitrary nonzero polynomials `P, Q ∈ k[t]`). -/
theorem global_kT_product_formula_rat {k : Type*} [Field k] [DecidableEq k]
    {P Q : k[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    let S := (UniqueFactorizationMonoid.normalizedFactors P).toFinset ∪
      (UniqueFactorizationMonoid.normalizedFactors Q).toFinset
    ∑ p ∈ S, ordFiniteRat P Q p * (p.natDegree : ℤ) + ordInfRat P Q = 0 := by
  intro S
  have hsumP :
      ∑ p ∈ S, ((UniqueFactorizationMonoid.normalizedFactors P).count p : ℤ) * (p.natDegree : ℤ) =
        (P.natDegree : ℤ) := by
    have hsub :
        ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors P).toFinset,
          ((UniqueFactorizationMonoid.normalizedFactors P).count p : ℤ) * (p.natDegree : ℤ) =
        ∑ p ∈ S,
          ((UniqueFactorizationMonoid.normalizedFactors P).count p : ℤ) * (p.natDegree : ℤ) := by
      refine Finset.sum_subset Finset.subset_union_left fun p _ hnot => ?_
      simp [normalizedFactors_count_zero_of_not_mem hnot]
    rw [← hsub]
    have h := global_kT_product_formula_poly hP
    unfold ordInfPoly at h
    linarith
  have hsumQ :
      ∑ p ∈ S, ((UniqueFactorizationMonoid.normalizedFactors Q).count p : ℤ) * (p.natDegree : ℤ) =
        (Q.natDegree : ℤ) := by
    have hsub :
        ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors Q).toFinset,
          ((UniqueFactorizationMonoid.normalizedFactors Q).count p : ℤ) * (p.natDegree : ℤ) =
        ∑ p ∈ S,
          ((UniqueFactorizationMonoid.normalizedFactors Q).count p : ℤ) * (p.natDegree : ℤ) := by
      refine Finset.sum_subset Finset.subset_union_right fun p _ hnot => ?_
      simp [normalizedFactors_count_zero_of_not_mem hnot]
    rw [← hsub]
    have h := global_kT_product_formula_poly hQ
    unfold ordInfPoly at h
    linarith
  have hsplit :
      ∑ p ∈ S, ordFiniteRat P Q p * (p.natDegree : ℤ) =
        (∑ p ∈ S,
          ((UniqueFactorizationMonoid.normalizedFactors P).count p : ℤ) * (p.natDegree : ℤ)) -
        (∑ p ∈ S,
          ((UniqueFactorizationMonoid.normalizedFactors Q).count p : ℤ) * (p.natDegree : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold ordFiniteRat
    ring
  rw [hsplit, hsumP, hsumQ]
  unfold ordInfRat
  ring

/-- **Global `ℙ¹_k` product formula for any nonzero `x : RatFunc k`**. -/
theorem global_kT_product_formula_ratFunc {k : Type*} [Field k] [DecidableEq k]
    {x : RatFunc k} (hx : x ≠ 0) :
    let S := (UniqueFactorizationMonoid.normalizedFactors x.num).toFinset ∪
      (UniqueFactorizationMonoid.normalizedFactors x.denom).toFinset
    ∑ p ∈ S, ordFiniteRat x.num x.denom p * (p.natDegree : ℤ) + ordInfRat x.num x.denom = 0 :=
  global_kT_product_formula_rat (RatFunc.num_ne_zero hx) (RatFunc.denom_ne_zero x)

/-! ## §2. Global `k(t)` Simultaneous `diagLoss` Comparison & Bad-Place Count -/

/-- For rank `1`, `diagLoss` is strictly linear in `lam` and independent of the width `w > 0`. -/
theorem diagLoss_fin_one {w : ℝ} (hw : 0 < w) (a lam : ℝ) :
    diagLoss w (fun _ : Fin 1 => a) lam = lam * a := by
  unfold diagLoss softR
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_sub, Fin.sum_univ_one, Real.log_exp]
  have h : w * (-lam * a / w) = -(lam * a) := by
    rw [mul_div_cancel₀ _ hw.ne']
    ring
  linarith

/-- **Scalar (`q = 1`) exact global `k(t)` `diagLoss` equality**:
summing over all finite monic irreducible factors `bad = (normalizedFactors P).toFinset` gives
exactly `lam * P.natDegree` for every width `w > 0` and every `lam : ℝ`. -/
theorem global_kT_scalar_diagLoss_eq {k : Type*} [Field k] [DecidableEq k]
    {P : k[X]} (hP : P ≠ 0) {w : ℝ} (hw : 0 < w) (lam : ℝ) :
    let bad := (UniqueFactorizationMonoid.normalizedFactors P).toFinset
    ∑ p ∈ bad,
      diagLoss w
        (fun _ : Fin 1 =>
          (((UniqueFactorizationMonoid.normalizedFactors P).count p * p.natDegree : ℕ) : ℝ))
        lam =
      lam * (P.natDegree : ℝ) := by
  intro bad
  calc
    ∑ p ∈ bad,
        diagLoss w
          (fun _ : Fin 1 =>
            (((UniqueFactorizationMonoid.normalizedFactors P).count p * p.natDegree : ℕ) : ℝ))
          lam
        = ∑ p ∈ bad,
            lam *
              (((UniqueFactorizationMonoid.normalizedFactors P).count p * p.natDegree : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun p _ => diagLoss_fin_one hw _ lam
    _ = lam * ∑ p ∈ bad,
          (((UniqueFactorizationMonoid.normalizedFactors P).count p * p.natDegree : ℕ) : ℝ) :=
          (Finset.mul_sum _ _ _).symm
    _ = lam * (P.natDegree : ℝ) := by
          congr 1
          exact_mod_cast sum_count_mul_natDegree_eq hP

/-- **Scalar (`q = 1`) all-closed-points coverage**: for every finite set `S : Finset k[X]`,
places outside `bad = (normalizedFactors P).toFinset` contribute `0`, and the total loss is
at most `lam * P.natDegree` (for `w > 0`, `lam ≥ 0`). -/
theorem global_kT_scalar_all_places_le {k : Type*} [Field k] [DecidableEq k]
    {P : k[X]} (hP : P ≠ 0) (S : Finset k[X]) {w lam : ℝ} (hw : 0 < w) (hlam : 0 ≤ lam) :
    let bad := (UniqueFactorizationMonoid.normalizedFactors P).toFinset
    (∑ p ∈ S,
        diagLoss w
          (fun _ : Fin 1 =>
            (((UniqueFactorizationMonoid.normalizedFactors P).count p * p.natDegree : ℕ) : ℝ))
          lam =
      ∑ p ∈ S ∩ bad,
        diagLoss w
          (fun _ : Fin 1 =>
            (((UniqueFactorizationMonoid.normalizedFactors P).count p * p.natDegree : ℕ) : ℝ))
          lam) ∧
    (∑ p ∈ S,
        diagLoss w
          (fun _ : Fin 1 =>
            (((UniqueFactorizationMonoid.normalizedFactors P).count p * p.natDegree : ℕ) : ℝ))
          lam ≤
      lam * (P.natDegree : ℝ)) := by
  intro bad
  have heq :
      ∑ p ∈ S,
          diagLoss w
            (fun _ : Fin 1 =>
              (((UniqueFactorizationMonoid.normalizedFactors P).count p * p.natDegree : ℕ) : ℝ))
            lam =
        ∑ p ∈ S ∩ bad,
          diagLoss w
            (fun _ : Fin 1 =>
              (((UniqueFactorizationMonoid.normalizedFactors P).count p * p.natDegree : ℕ) : ℝ))
            lam := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun p hp hnot => ?_
    have hnp : p ∉ bad := fun hb => hnot (Finset.mem_inter.mpr ⟨hp, hb⟩)
    rw [normalizedFactors_count_zero_of_not_mem hnp]
    simp [diagLoss_fin_one hw]
  refine ⟨heq, ?_⟩
  rw [heq]
  calc
    ∑ p ∈ S ∩ bad,
        diagLoss w
          (fun _ : Fin 1 =>
            (((UniqueFactorizationMonoid.normalizedFactors P).count p * p.natDegree : ℕ) : ℝ))
          lam
        ≤ ∑ p ∈ bad,
            diagLoss w
              (fun _ : Fin 1 =>
                (((UniqueFactorizationMonoid.normalizedFactors P).count p * p.natDegree : ℕ) : ℝ))
              lam :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun p _ _ =>
            diagLoss_nonneg (by decide : 0 < 1) hw (fun _ => Nat.cast_nonneg _) hlam
    _ = lam * (P.natDegree : ℝ) := global_kT_scalar_diagLoss_eq hP hw lam

/-- **Weighted singular-point degree bound** and **bad-place cardinality bound** for any nonzero
`P : k[X]`: every irreducible factor has `1 ≤ p.natDegree` and `1 ≤ count p`. -/
theorem global_kT_scalar_bad_card_le {k : Type*} [Field k] [DecidableEq k]
    {P : k[X]} (hP : P ≠ 0) :
    let bad := (UniqueFactorizationMonoid.normalizedFactors P).toFinset
    (∑ p ∈ bad, p.natDegree ≤ P.natDegree) ∧ bad.card ≤ P.natDegree := by
  intro bad
  have hwt : ∑ p ∈ bad, p.natDegree ≤ P.natDegree := by
    calc
      ∑ p ∈ bad, p.natDegree
          ≤ ∑ p ∈ bad, (UniqueFactorizationMonoid.normalizedFactors P).count p * p.natDegree := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hm : p ∈ UniqueFactorizationMonoid.normalizedFactors P :=
              Multiset.mem_toFinset.mp hp
            exact Nat.le_mul_of_pos_left p.natDegree (Multiset.count_pos.mpr hm)
      _ = P.natDegree := sum_count_mul_natDegree_eq hP
  have hcard : bad.card ≤ ∑ p ∈ bad, p.natDegree := by
    calc
      bad.card = ∑ _p ∈ bad, 1 := by simp
      _ ≤ ∑ p ∈ bad, p.natDegree := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor p
            (Multiset.mem_toFinset.mp hp)).natDegree_pos
  exact ⟨hwt, hcard.trans hwt⟩

/-- **Ultrametric determinant degree bound** for any `q × q` matrix over `k[X]` with entries of
degree `≤ D`: `M.det.natDegree ≤ q * D` (reusing `Rules.det_natDegree_le_mul_height`). -/
theorem poly_matrix_det_natDegree_le {k : Type*} [CommRing k] {q : ℕ}
    (M : Matrix (Fin q) (Fin q) k[X]) (D : ℕ)
    (hD : ∀ i j, (M i j).natDegree ≤ D) :
    M.det.natDegree ≤ q * D :=
  det_natDegree_le_mul_height M D hD

/-- Helper: if `d : Fin q → k[X]` has nonzero factors with `(∏ j, d j) ∣ Q` (`Q ≠ 0`), then
every `p ∉ (normalizedFactors Q).toFinset` has zero multiplicity in every `d j` and zero
`diagLoss`. -/
theorem diagLoss_eq_zero_of_not_mem_normalizedFactors_dvd
    {k : Type*} [Field k] [DecidableEq k] {q : ℕ} (hq : 0 < q)
    {Q : k[X]} (hQ : Q ≠ 0)
    (d : Fin q → k[X]) (hd : ∀ j, d j ≠ 0) (hdvd : (∏ j : Fin q, d j) ∣ Q)
    {p : k[X]} (hnot : p ∉ (UniqueFactorizationMonoid.normalizedFactors Q).toFinset)
    {w : ℝ} (hw : 0 < w) (lam : ℝ) :
    (∀ j : Fin q, (UniqueFactorizationMonoid.normalizedFactors (d j)).count p = 0) ∧
    diagLoss w
      (fun j : Fin q =>
        (((UniqueFactorizationMonoid.normalizedFactors (d j)).count p * p.natDegree : ℕ) : ℝ))
      lam = 0 := by
  have hP_ne : (∏ j : Fin q, d j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hd j
  have hle :
      UniqueFactorizationMonoid.normalizedFactors (∏ j : Fin q, d j) ≤
        UniqueFactorizationMonoid.normalizedFactors Q :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hP_ne hQ).mp hdvd
  have hsum0 :
      ∑ j : Fin q, (UniqueFactorizationMonoid.normalizedFactors (d j)).count p = 0 := by
    rw [← normalizedFactors_count_prod d hd p]
    exact Nat.eq_zero_of_le_zero
      ((Multiset.count_le_of_le p hle).trans_eq (normalizedFactors_count_zero_of_not_mem hnot))
  have hz : ∀ j : Fin q, (UniqueFactorizationMonoid.normalizedFactors (d j)).count p = 0 := by
    intro j
    exact Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq hsum0)
  refine ⟨hz, ?_⟩
  have hfun :
      (fun j : Fin q =>
        (((UniqueFactorizationMonoid.normalizedFactors (d j)).count p * p.natDegree : ℕ) : ℝ)) =
      fun _ => (0 : ℝ) := by
    funext j
    simp [hz j]
  rw [hfun]
  unfold diagLoss
  simp [softR_const hq hw 0]

/-- **Global `k(t)` multiplicity sum bound for any rank-`q` polynomial matrix `M`** and any
factorization `d : Fin q → k[X]` with `∀ j, d j ≠ 0` and `(∏ j, d j) ∣ M.det`. -/
theorem global_kT_matrix_mult_sum_le {k : Type*} [Field k] [DecidableEq k] {q : ℕ}
    (M : Matrix (Fin q) (Fin q) k[X]) (D : ℕ)
    (hD : ∀ i j, (M i j).natDegree ≤ D) (hdet : M.det ≠ 0)
    (d : Fin q → k[X]) (hd : ∀ j, d j ≠ 0) (hdvd : (∏ j : Fin q, d j) ∣ M.det) :
    let bad := (UniqueFactorizationMonoid.normalizedFactors M.det).toFinset
    (∑ p ∈ bad, ∑ j : Fin q,
        (UniqueFactorizationMonoid.normalizedFactors (d j)).count p * p.natDegree ≤ q * D) ∧
    (∑ p ∈ bad, ∑ j : Fin q,
        (((UniqueFactorizationMonoid.normalizedFactors (d j)).count p * p.natDegree : ℕ) : ℝ) ≤
      (q : ℝ) * (D : ℝ)) := by
  intro bad
  have hP_ne : (∏ j : Fin q, d j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hd j
  have hle :
      UniqueFactorizationMonoid.normalizedFactors (∏ j : Fin q, d j) ≤
        UniqueFactorizationMonoid.normalizedFactors M.det :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hP_ne hdet).mp hdvd
  have hnat :
      ∑ p ∈ bad, ∑ j : Fin q,
        (UniqueFactorizationMonoid.normalizedFactors (d j)).count p * p.natDegree ≤ q * D := by
    calc
      ∑ p ∈ bad, ∑ j : Fin q,
          (UniqueFactorizationMonoid.normalizedFactors (d j)).count p * p.natDegree
          = ∑ p ∈ bad,
              (UniqueFactorizationMonoid.normalizedFactors (∏ j : Fin q, d j)).count p *
                p.natDegree := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.sum_mul, ← normalizedFactors_count_prod d hd p]
      _ ≤ ∑ p ∈ bad,
            (UniqueFactorizationMonoid.normalizedFactors M.det).count p * p.natDegree := by
            refine Finset.sum_le_sum fun p _ => ?_
            exact Nat.mul_le_mul_right p.natDegree (Multiset.count_le_of_le p hle)
      _ = M.det.natDegree := sum_count_mul_natDegree_eq hdet
      _ ≤ q * D := poly_matrix_det_natDegree_le M D hD
  refine ⟨hnat, ?_⟩
  exact_mod_cast hnat

/-- **Global `k(t)` simultaneous `diagLoss` comparison for any rank-`q` polynomial matrix `M`**:
the `1/q` factor in `diagLoss_le_mean_mul_lam` cancels `q * D` to give exactly `lam * D` for
every positive width `w > 0` and every `lam ≥ 0`. -/
theorem global_kT_matrix_diagLoss_le {k : Type*} [Field k] [DecidableEq k] {q : ℕ} (hq : 0 < q)
    (M : Matrix (Fin q) (Fin q) k[X]) (D : ℕ)
    (hD : ∀ i j, (M i j).natDegree ≤ D) (hdet : M.det ≠ 0)
    (d : Fin q → k[X]) (hd : ∀ j, d j ≠ 0) (hdvd : (∏ j : Fin q, d j) ∣ M.det)
    {w lam : ℝ} (hw : 0 < w) (hlam : 0 ≤ lam) :
    let bad := (UniqueFactorizationMonoid.normalizedFactors M.det).toFinset
    ∑ p ∈ bad,
      diagLoss w
        (fun j : Fin q =>
          (((UniqueFactorizationMonoid.normalizedFactors (d j)).count p * p.natDegree : ℕ) : ℝ))
        lam ≤
      lam * (D : ℝ) := by
  intro bad
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsum := (global_kT_matrix_mult_sum_le M D hD hdet d hd hdvd).2
  calc
    ∑ p ∈ bad,
        diagLoss w
          (fun j : Fin q =>
            (((UniqueFactorizationMonoid.normalizedFactors (d j)).count p * p.natDegree : ℕ) : ℝ))
          lam
        ≤ ∑ p ∈ bad,
            lam *
              ((∑ j : Fin q,
                (((UniqueFactorizationMonoid.normalizedFactors (d j)).count p *
                  p.natDegree : ℕ) : ℝ)) / (q : ℝ)) :=
          Finset.sum_le_sum fun p _ => diagLoss_le_mean_mul_lam hq hw _ lam
    _ = (lam / (q : ℝ)) *
          ∑ p ∈ bad, ∑ j : Fin q,
            (((UniqueFactorizationMonoid.normalizedFactors (d j)).count p * p.natDegree : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ (lam / (q : ℝ)) * ((q : ℝ) * (D : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg hlam hq_pos.le)
    _ = lam * (D : ℝ) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hq_pos.ne']

/-- **Intrinsic global `k(t)` SNF simultaneous comparison theorem** for any `q × n` matrix `Φ`
over `k[X]` (`0 < q`) with a nonzero `q × q` minor `Φ.submatrix id g` and entry degree bound `D`:
reuses `Rules.exists_snf_factors_of_nonzero_minor` over the PID `k[X]` to produce `d : Fin q → k[X]`
internally, with full all-closed-points coverage over `ℙ¹_k`. -/
theorem global_kT_matrix_snf_comparison {k : Type*} [Field k] [DecidableEq k]
    {q n : ℕ} (hq : 0 < q)
    (Φ : Matrix (Fin q) (Fin n) k[X]) (g : Fin q → Fin n) (D : ℕ)
    (hD : ∀ i j, (Φ i j).natDegree ≤ D)
    (hdet : (Φ.submatrix id g).det ≠ 0) :
    let bad := (UniqueFactorizationMonoid.normalizedFactors (Φ.submatrix id g).det).toFinset
    ∃ d : Fin q → k[X],
      (∀ j, d j ≠ 0) ∧
      maxMinorIdeal Φ = Ideal.span ({∏ j : Fin q, d j} : Set k[X]) ∧
      (∑ p ∈ bad, ∑ j : Fin q,
          (((UniqueFactorizationMonoid.normalizedFactors (d j)).count p * p.natDegree : ℕ) : ℝ) ≤
        (q : ℝ) * (D : ℝ)) ∧
      (∀ p : k[X], p ∉ bad → ∀ j : Fin q,
          (UniqueFactorizationMonoid.normalizedFactors (d j)).count p = 0) ∧
      (∀ (S : Finset k[X]) {w lam : ℝ}, 0 < w → 0 ≤ lam →
        (∑ p ∈ S,
            diagLoss w
              (fun j : Fin q =>
                (((UniqueFactorizationMonoid.normalizedFactors (d j)).count p *
                  p.natDegree : ℕ) : ℝ))
              lam =
          ∑ p ∈ S ∩ bad,
            diagLoss w
              (fun j : Fin q =>
                (((UniqueFactorizationMonoid.normalizedFactors (d j)).count p *
                  p.natDegree : ℕ) : ℝ))
              lam) ∧
        (∑ p ∈ S,
            diagLoss w
              (fun j : Fin q =>
                (((UniqueFactorizationMonoid.normalizedFactors (d j)).count p *
                  p.natDegree : ℕ) : ℝ))
              lam ≤
          lam * (D : ℝ))) ∧
      bad.card ≤ q * D := by
  intro bad
  obtain ⟨d, hd, hmax, hdvd_all⟩ := exists_snf_factors_of_nonzero_minor Φ g hdet
  have hM_deg : ∀ i j, ((Φ.submatrix id g) i j).natDegree ≤ D := fun i j => hD i (g j)
  have hmult := (global_kT_matrix_mult_sum_le (Φ.submatrix id g) D hM_deg hdet d hd (hdvd_all g)).2
  have hbad_card : bad.card ≤ q * D :=
    (global_kT_scalar_bad_card_le hdet).2.trans
      (poly_matrix_det_natDegree_le (Φ.submatrix id g) D hM_deg)
  refine ⟨d, hd, hmax, hmult, ?_, ?_, hbad_card⟩
  · intro p hp
    exact (diagLoss_eq_zero_of_not_mem_normalizedFactors_dvd hq hdet d hd (hdvd_all g) hp
      zero_lt_one 0).1
  · intro S w lam hw hlam
    have heq :
        ∑ p ∈ S,
            diagLoss w
              (fun j : Fin q =>
                (((UniqueFactorizationMonoid.normalizedFactors (d j)).count p *
                  p.natDegree : ℕ) : ℝ))
              lam =
          ∑ p ∈ S ∩ bad,
            diagLoss w
              (fun j : Fin q =>
                (((UniqueFactorizationMonoid.normalizedFactors (d j)).count p *
                  p.natDegree : ℕ) : ℝ))
              lam := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun p hp hnot => ?_
      have hnp : p ∉ bad := fun hb => hnot (Finset.mem_inter.mpr ⟨hp, hb⟩)
      exact (diagLoss_eq_zero_of_not_mem_normalizedFactors_dvd hq hdet d hd (hdvd_all g) hnp
        hw lam).2
    refine ⟨heq, ?_⟩
    rw [heq]
    calc
      ∑ p ∈ S ∩ bad,
          diagLoss w
            (fun j : Fin q =>
              (((UniqueFactorizationMonoid.normalizedFactors (d j)).count p *
                p.natDegree : ℕ) : ℝ))
            lam
          ≤ ∑ p ∈ bad,
              diagLoss w
                (fun j : Fin q =>
                  (((UniqueFactorizationMonoid.normalizedFactors (d j)).count p *
                    p.natDegree : ℕ) : ℝ))
                lam :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun p _ _ =>
              diagLoss_nonneg hq hw (fun _ => Nat.cast_nonneg _) hlam
      _ ≤ lam * (D : ℝ) :=
            global_kT_matrix_diagLoss_le hq (Φ.submatrix id g) D hM_deg hdet d hd (hdvd_all g)
              hw hlam

/-- Family of all nonsingular `q × q` polynomial matrices over `k[X]` with entries of degree `≤ D`. -/
abbrev PolyMatrixFam (k : Type*) [Field k] (q D : ℕ) :=
  { M : Matrix (Fin q) (Fin q) k[X] // M.det ≠ 0 ∧ ∀ i j, (M i j).natDegree ≤ D }

/-- **Uniform `PriceInput` witness over `PolyMatrixFam k q D`** for any positive width `w > 0`,
with constant height `D` across the entire family. -/
theorem exists_polyMatrix_priceInput {k : Type*} [Field k] [DecidableEq k]
    {q : ℕ} (hq : 0 < q) (D : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ (P : PriceInput (PolyMatrixFam k q D) k[X] q),
      P.width = w ∧
      (∀ x : PolyMatrixFam k q D,
        P.places x = (UniqueFactorizationMonoid.normalizedFactors x.1.det).toFinset) ∧
      (∀ x : PolyMatrixFam k q D, P.height x = (D : ℝ)) ∧
      UniformFamilyHeightBound P (D : ℝ) := by
  have hspec : ∀ x : PolyMatrixFam k q D,
      ∃ d : Fin q → k[X], (∀ j, d j ≠ 0) ∧ (∏ j : Fin q, d j) ∣ x.1.det := by
    intro x
    obtain ⟨d, hd, _hmax, hdvd⟩ := exists_snf_factors_of_nonzero_minor x.1 id
      (by rw [Matrix.submatrix_id_id]; exact x.2.1)
    exact ⟨d, hd, by simpa [Matrix.submatrix_id_id] using hdvd id⟩
  choose d hd hdvd using hspec
  let P : PriceInput (PolyMatrixFam k q D) k[X] q := {
    places := fun x => (UniqueFactorizationMonoid.normalizedFactors x.1.det).toFinset
    exp := fun x p j =>
      (((UniqueFactorizationMonoid.normalizedFactors (d x j)).count p * p.natDegree : ℕ) : ℝ)
    exp_nonneg := fun _ _ _ _ => Nat.cast_nonneg _
    height := fun _ => (D : ℝ)
    height_nonneg := fun _ => Nat.cast_nonneg _
    width := w
    width_pos := hw
    comparison := fun x lam hlam =>
      global_kT_matrix_diagLoss_le hq x.1 D x.2.2 x.2.1 (d x) (hd x) (hdvd x) hw hlam.le
  }
  exact ⟨P, rfl, fun _ => rfl, fun _ => rfl, Nat.cast_nonneg D, fun _ => le_rfl⟩

/-! ## §3. Global Weierstrass Elliptic Surfaces over `ℙ¹_k` (`d = 2`, degree `n`) -/

/-- The family of all global Weierstrass elliptic surfaces `y² = x³ + f(t) x + g(t)` over `ℙ¹_k`
of height `n` (`deg f ≤ 4 n`, `deg g ≤ 6 n`, `Δ(f, g) = 4 f³ + 27 g² ≠ 0`). -/
abbrev EllipticSurfaceFam (k : Type*) [CommRing k] (n : ℕ) :=
  { fg : k[X] × k[X] //
    weierstrassDiscriminant fg.1 fg.2 ≠ 0 ∧
    fg.1.natDegree ≤ 4 * n ∧ fg.2.natDegree ≤ 6 * n }

/-- Order of vanishing at `∞ ∈ ℙ¹_k` of the discriminant section `Δ ∈ H⁰(ℙ¹, 𝒪(12 n))`:
`ord_∞(Δ) := 12 n - deg(Δ)`. -/
def ordInfElliptic {k : Type*} [CommRing k] (n : ℕ) (Δ : k[X]) : ℤ :=
  (12 * n : ℤ) - (Δ.natDegree : ℤ)

/-- Global discriminant degree bound `deg(4 f³ + 27 g²) ≤ 12 n` for `deg f ≤ 4 n`, `deg g ≤ 6 n`. -/
theorem global_weierstrass_disc_natDegree_le {k : Type*} [CommRing k] (n : ℕ)
    (f g : k[X]) (hf : f.natDegree ≤ 4 * n) (hg : g.natDegree ≤ 6 * n) :
    (weierstrassDiscriminant f g).natDegree ≤ 12 * n :=
  BirkarProblem6Synthesis.weierstrassDiscriminant_natDegree_le f g n hf hg

/-- **Global `ℙ¹_k` discriminant degree identity** for any Weierstrass elliptic surface of height `n`
over any field `k` with `[DecidableEq k]`:
1. `Δ.natDegree ≤ 12 * n`,
2. `0 ≤ ordInfElliptic n Δ`,
3. `∑_{finite p} count p * deg p + ordInfElliptic n Δ = 12 * n` (recovering `12` for rational
   elliptic surfaces at `n = 1` and `24` for K3 surfaces at `n = 2`),
4. exact match with `(emultiplicity p Δ).toNat`. -/
theorem global_weierstrass_kT_degree_identity {k : Type*} [Field k] [DecidableEq k] (n : ℕ)
    (f g : k[X]) (hf : f.natDegree ≤ 4 * n) (hg : g.natDegree ≤ 6 * n)
    (hΔ : weierstrassDiscriminant f g ≠ 0) :
    let Δ := weierstrassDiscriminant f g
    let bad := (UniqueFactorizationMonoid.normalizedFactors Δ).toFinset
    Δ.natDegree ≤ 12 * n ∧
    0 ≤ ordInfElliptic n Δ ∧
    (∑ p ∈ bad,
      ((UniqueFactorizationMonoid.normalizedFactors Δ).count p : ℤ) * (p.natDegree : ℤ) +
        ordInfElliptic n Δ = (12 * n : ℤ)) ∧
    (∑ p ∈ bad,
      ((emultiplicity p Δ).toNat : ℤ) * (p.natDegree : ℤ) +
        ordInfElliptic n Δ = (12 * n : ℤ)) := by
  intro Δ bad
  have hdeg : Δ.natDegree ≤ 12 * n := global_weierstrass_disc_natDegree_le n f g hf hg
  have hord_nn : 0 ≤ ordInfElliptic n Δ := by
    unfold ordInfElliptic
    have hdegZ : (Δ.natDegree : ℤ) ≤ (12 * n : ℤ) := by exact_mod_cast hdeg
    linarith
  have hpf := global_kT_product_formula_poly hΔ
  have hpfe := global_kT_product_formula_poly_emultiplicity hΔ
  have hinf : ordInfElliptic n Δ = (12 * n : ℤ) + ordInfPoly Δ := by
    unfold ordInfElliptic ordInfPoly
    ring
  refine ⟨hdeg, hord_nn, ?_, ?_⟩
  · rw [hinf]; linarith
  · rw [hinf]; linarith

/-- **Global finite singular-fiber count and weighted degree bound**:
every Weierstrass elliptic surface of height `n` over `ℙ¹_k` has at most `12 * n` distinct
finite singular closed points (and weighted degree sum `≤ 12 * n`). -/
theorem global_weierstrass_kT_bad_fiber_card_le {k : Type*} [Field k] [DecidableEq k] (n : ℕ)
    (f g : k[X]) (hf : f.natDegree ≤ 4 * n) (hg : g.natDegree ≤ 6 * n)
    (hΔ : weierstrassDiscriminant f g ≠ 0) :
    let bad := (UniqueFactorizationMonoid.normalizedFactors (weierstrassDiscriminant f g)).toFinset
    (∑ p ∈ bad, p.natDegree ≤ 12 * n) ∧ bad.card ≤ 12 * n := by
  intro bad
  have hdeg := global_weierstrass_disc_natDegree_le n f g hf hg
  have hb := global_kT_scalar_bad_card_le hΔ
  exact ⟨hb.1.trans hdeg, hb.2.trans hdeg⟩

/-- Specializations: at most `12` distinct finite singular fibers for rational elliptic surfaces
(`n = 1`) and at most `24` for elliptic K3 surfaces (`n = 2`). -/
theorem global_weierstrass_kT_rational_and_k3_bad_fiber_card_le
    {k : Type*} [Field k] [DecidableEq k] :
    (∀ x : EllipticSurfaceFam k 1,
      (UniqueFactorizationMonoid.normalizedFactors
        (weierstrassDiscriminant x.1.1 x.1.2)).toFinset.card ≤ 12) ∧
    (∀ x : EllipticSurfaceFam k 2,
      (UniqueFactorizationMonoid.normalizedFactors
        (weierstrassDiscriminant x.1.1 x.1.2)).toFinset.card ≤ 24) := by
  constructor
  · intro x
    simpa using (global_weierstrass_kT_bad_fiber_card_le 1 x.1.1 x.1.2 x.2.2.1 x.2.2.2 x.2.1).2
  · intro x
    simpa using (global_weierstrass_kT_bad_fiber_card_le 2 x.1.1 x.1.2 x.2.2.1 x.2.2.2 x.2.1).2

/-- **Concrete K3 sharpness witness (`n = 2`, `14 + 10 = 24`)**:
`f = -3 X⁴, g = X⁵ (X² + 2)` defines a member of `EllipticSurfaceFam ℚ 2` achieving exact
`ℙ¹_ℚ` degree identity `∑_{finite} count p * deg p = 14`, `ordInfElliptic 2 Δ = 10`, total `24`
(reusing `BirkarProblem6Synthesis.explicit_k3_2IIstar_4I1_euler_exact`). -/
theorem explicit_k3_global_kT_product_formula :
    let f : ℚ[X] := -3 * Polynomial.X ^ 4
    let g : ℚ[X] := Polynomial.X ^ 5 * (Polynomial.X ^ 2 + 2)
    let Δ := weierstrassDiscriminant f g
    ∃ x : EllipticSurfaceFam ℚ 2,
      x.1 = (f, g) ∧
      ordInfElliptic 2 Δ = 10 ∧
      ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors Δ).toFinset,
        ((UniqueFactorizationMonoid.normalizedFactors Δ).count p : ℤ) * (p.natDegree : ℤ) = 14 ∧
      ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors Δ).toFinset,
        ((UniqueFactorizationMonoid.normalizedFactors Δ).count p : ℤ) * (p.natDegree : ℤ) +
          ordInfElliptic 2 Δ = 24 := by
  intro f g Δ
  obtain ⟨hf, hg, _, _, hΔ_ne, hΔ_deg, _, _⟩ :=
    BirkarProblem6Synthesis.explicit_k3_2IIstar_4I1_euler_exact
  have hord : ordInfElliptic 2 Δ = 10 := by
    unfold ordInfElliptic
    rw [hΔ_deg]
    norm_num
  have hid := (global_weierstrass_kT_degree_identity 2 f g hf hg hΔ_ne).2.2.1
  have hid' :
      ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors Δ).toFinset,
        ((UniqueFactorizationMonoid.normalizedFactors Δ).count p : ℤ) * (p.natDegree : ℤ) +
          ordInfElliptic 2 Δ = 24 :=
    hid.trans (by norm_num)
  refine ⟨⟨(f, g), hΔ_ne, hf, hg⟩, rfl, hord, ?_, hid'⟩
  · linarith

/-- **Explicit sharp `q = 1` `PriceInput`** over the entire `ℙ¹_k` elliptic-surface family
`EllipticSurfaceFam k n` (`width = 1`, `height = 12 * n`). -/
def weierstrassSurfacePriceInput {k : Type*} [Field k] [DecidableEq k] (n : ℕ) :
    PriceInput (EllipticSurfaceFam k n) k[X] 1 where
  places := fun x =>
    (UniqueFactorizationMonoid.normalizedFactors (weierstrassDiscriminant x.1.1 x.1.2)).toFinset
  exp := fun x p _ =>
    (((UniqueFactorizationMonoid.normalizedFactors
      (weierstrassDiscriminant x.1.1 x.1.2)).count p * p.natDegree : ℕ) : ℝ)
  exp_nonneg := fun _ _ _ _ => Nat.cast_nonneg _
  height := fun _ => 12 * (n : ℝ)
  height_nonneg := fun _ => by positivity
  width := 1
  width_pos := zero_lt_one
  comparison := fun x lam hlam => by
    rw [global_kT_scalar_diagLoss_eq x.2.1 zero_lt_one lam]
    have hdeg : (weierstrassDiscriminant x.1.1 x.1.2).natDegree ≤ 12 * n :=
      global_weierstrass_disc_natDegree_le n x.1.1 x.1.2 x.2.2.1 x.2.2.2
    have hdegR : ((weierstrassDiscriminant x.1.1 x.1.2).natDegree : ℝ) ≤ 12 * (n : ℝ) := by
      exact_mod_cast hdeg
    exact mul_le_mul_of_nonneg_left hdegR hlam.le

/-- `weierstrassSurfacePriceInput n` satisfies `UniformFamilyHeightBound P (12 * n)`. -/
theorem weierstrassSurfacePriceInput_uniform {k : Type*} [Field k] [DecidableEq k] (n : ℕ) :
    UniformFamilyHeightBound (weierstrassSurfacePriceInput (k := k) n) (12 * (n : ℝ)) :=
  ⟨by positivity, fun _ => le_rfl⟩

/-- **Explicit `q = 5` Sylvester `PriceInput`** over `EllipticSurfaceFam k n`:
uses `sylvesterCubic f g` (`det = Δ ≠ 0`, entry degree `≤ 6 * n`) and
`Rules.exists_snf_factors_of_nonzero_minor` over `k[X]`, giving `UniformFamilyHeightBound P (6 * n)`
and total multiplicity bound `5 * (6 * n) = 30 * n` (exact `2/5` presentation slack vs `12 * n`). -/
theorem exists_weierstrass_sylvester_surface_priceInput
    {k : Type*} [Field k] [DecidableEq k] (n : ℕ) :
    ∃ (P : PriceInput (EllipticSurfaceFam k n) k[X] 5),
      P.width = 1 ∧
      (∀ x : EllipticSurfaceFam k n,
        P.places x = (UniqueFactorizationMonoid.normalizedFactors
          (weierstrassDiscriminant x.1.1 x.1.2)).toFinset) ∧
      (∀ x : EllipticSurfaceFam k n, P.height x = 6 * (n : ℝ)) ∧
      UniformFamilyHeightBound P (6 * (n : ℝ)) ∧
      (∀ x : EllipticSurfaceFam k n,
        ∑ p ∈ P.places x, ∑ j : Fin 5, P.exp x p j ≤ 30 * (n : ℝ)) := by
  have hspec : ∀ x : EllipticSurfaceFam k n,
      ∃ d : Fin 5 → k[X], (∀ j, d j ≠ 0) ∧
        (∏ j : Fin 5, d j) ∣ (sylvesterCubic x.1.1 x.1.2).det := by
    intro x
    have hdet : ((sylvesterCubic x.1.1 x.1.2).submatrix id id).det ≠ 0 := by
      rw [Matrix.submatrix_id_id, det_sylvesterCubic]
      exact x.2.1
    obtain ⟨d, hd, _hmax, hdvd⟩ := exists_snf_factors_of_nonzero_minor
      (sylvesterCubic x.1.1 x.1.2) id hdet
    exact ⟨d, hd, by simpa [Matrix.submatrix_id_id] using hdvd id⟩
  choose d hd hdvd using hspec
  have hentry : ∀ x : EllipticSurfaceFam k n, ∀ i j : Fin 5,
      (sylvesterCubic x.1.1 x.1.2 i j).natDegree ≤ 6 * n := fun x i j =>
    BirkarProblem6Synthesis.sylvesterCubic_entry_natDegree_le x.1.1 x.1.2 n x.2.2.1 x.2.2.2 i j
  let P : PriceInput (EllipticSurfaceFam k n) k[X] 5 := {
    places := fun x =>
      (UniqueFactorizationMonoid.normalizedFactors (weierstrassDiscriminant x.1.1 x.1.2)).toFinset
    exp := fun x p j =>
      (((UniqueFactorizationMonoid.normalizedFactors (d x j)).count p * p.natDegree : ℕ) : ℝ)
    exp_nonneg := fun _ _ _ _ => Nat.cast_nonneg _
    height := fun _ => 6 * (n : ℝ)
    height_nonneg := fun _ => by positivity
    width := 1
    width_pos := zero_lt_one
    comparison := fun x lam hlam => by
      have hdet : (sylvesterCubic x.1.1 x.1.2).det ≠ 0 := by
        rw [det_sylvesterCubic]
        exact x.2.1
      have hcmp := global_kT_matrix_diagLoss_le (by decide : 0 < 5)
        (sylvesterCubic x.1.1 x.1.2) (6 * n) (hentry x) hdet (d x) (hd x) (hdvd x)
        zero_lt_one hlam.le
      rw [det_sylvesterCubic] at hcmp
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hcmp
  }
  refine ⟨P, rfl, fun _ => rfl, fun _ => rfl, ⟨by positivity, fun _ => le_rfl⟩, ?_⟩
  intro x
  have hdet : (sylvesterCubic x.1.1 x.1.2).det ≠ 0 := by
    rw [det_sylvesterCubic]
    exact x.2.1
  have hmult := (global_kT_matrix_mult_sum_le
    (sylvesterCubic x.1.1 x.1.2) (6 * n) (hentry x) hdet (d x) (hd x) (hdvd x)).2
  rw [det_sylvesterCubic] at hmult
  have hcast : ((5 : ℕ) : ℝ) * ((6 * n : ℕ) : ℝ) = 30 * (n : ℝ) := by
    push_cast
    ring
  rw [hcast] at hmult
  exact hmult

/-- Exact `2/5` presentation slack between the sharp `q = 1` discriminant height (`12 * n`)
and the `q = 5` Sylvester matrix height (`5 * 6 * n = 30 * n`) over `ℙ¹_k`. -/
theorem weierstrass_kT_presentation_slack (n : ℕ) (hn : 0 < n) :
    12 * n < 30 * n ∧ (12 * (n : ℝ)) / (30 * (n : ℝ)) = 2 / 5 := by
  refine ⟨by omega, ?_⟩
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  calc
    (12 * (n : ℝ)) / (30 * (n : ℝ)) = (12 : ℝ) / 30 := mul_div_mul_right (12 : ℝ) (30 : ℝ) hnR
    _ = 2 / 5 := by norm_num

/-- **Unconditional uniform global codimension-1 threshold over `EllipticSurfaceFam k n`**:
plugs `weierstrassSurfacePriceInput` directly into `uniform_family_codim1_klt_threshold` to obtain
a single threshold `t₀ = (1 - β) / (b * β + 12 * n) > 0` valid simultaneously for **every**
Weierstrass elliptic surface `x ∈ EllipticSurfaceFam k n`, **every** finite singular closed point
`p ∈ P.places x`, **and the fiber at `∞ ∈ ℙ¹_k`**.

**Epistemic scope**: codimension-1 multiplicities ONLY (does not imply full `klt`/`slc` or
codimension-2 `(4, 6)` control). -/
theorem weierstrass_surface_uniform_codim1_threshold
    {k : Type*} [Field k] [DecidableEq k] (n : ℕ)
    {b β : ℝ} (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hdenom : 0 < b * β + 12 * (n : ℝ))
    (multB : EllipticSurfaceFam k n → k[X] → ℝ)
    (multBInf : EllipticSurfaceFam k n → ℝ)
    (hB_le : ∀ x p, p ∈ (weierstrassSurfacePriceInput (k := k) n).places x → multB x p ≤ β)
    (hBInf_le : ∀ x, multBInf x ≤ β) :
    let P := weierstrassSurfacePriceInput (k := k) n
    ∃ t₀ : ℝ,
      t₀ = (1 - β) / (b * β + 12 * (n : ℝ)) ∧
      0 < t₀ ∧
      (∀ x : EllipticSurfaceFam k n, ∀ p ∈ P.places x, ∀ t : ℝ, 0 ≤ t → t < t₀ →
        multB x p + t *
          ((((UniqueFactorizationMonoid.normalizedFactors
            (weierstrassDiscriminant x.1.1 x.1.2)).count p * p.natDegree : ℕ) : ℝ) +
            b * multB x p) < 1) ∧
      (∀ x : EllipticSurfaceFam k n, ∀ t : ℝ, 0 ≤ t → t < t₀ →
        multBInf x + t *
          ((ordInfElliptic n (weierstrassDiscriminant x.1.1 x.1.2) : ℝ) +
            b * multBInf x) < 1) ∧
      (∀ x : EllipticSurfaceFam k n, (P.places x).card ≤ 12 * n) := by
  intro P
  have hdenom' : 0 < b * β + ((1 : ℕ) : ℝ) * (12 * (n : ℝ)) := by simpa using hdenom
  obtain ⟨t₀, ht₀_eq, ht₀_pos, hfin, _hcard⟩ :=
    uniform_family_codim1_klt_threshold (by decide : 0 < 1) P
      (weierstrassSurfacePriceInput_uniform (k := k) n) hb hβ0 hβ1 hdenom' multB hB_le
  have ht₀_eq' : t₀ = (1 - β) / (b * β + 12 * (n : ℝ)) := by simpa using ht₀_eq
  refine ⟨t₀, ht₀_eq', ht₀_pos, ?_, ?_, ?_⟩
  · intro x p hp t ht0 ht_lt
    simpa [P, weierstrassSurfacePriceInput, Fin.sum_univ_one] using hfin x p hp t ht0 ht_lt
  · intro x t ht0 ht_lt
    have hord_le : (ordInfElliptic n (weierstrassDiscriminant x.1.1 x.1.2) : ℝ) ≤ 12 * (n : ℝ) := by
      unfold ordInfElliptic
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (weierstrassDiscriminant x.1.1 x.1.2).natDegree]
    have hB_x : multBInf x ≤ β := hBInf_le x
    have hstep :
        multBInf x + t *
          ((ordInfElliptic n (weierstrassDiscriminant x.1.1 x.1.2) : ℝ) + b * multBInf x) ≤
        β + t * (b * β + 12 * (n : ℝ)) := by
      have htb : 0 ≤ t * b := mul_nonneg ht0 hb
      nlinarith
    have hmul : t * (b * β + 12 * (n : ℝ)) < 1 - β := by
      rw [ht₀_eq'] at ht_lt
      exact (lt_div_iff₀ hdenom).mp ht_lt
    linarith
  · intro x
    exact (global_weierstrass_kT_bad_fiber_card_le n x.1.1 x.1.2 x.2.2.1 x.2.2.2 x.2.1).2

/-- Zero-boundary (`B = 0`) specialization: uniform codimension-1 threshold `t₀ = 1 / (12 * n)`
(`1/12` for rational elliptic surfaces, `1/24` for K3 surfaces) across all closed points of `ℙ¹_k`,
including `∞`. -/
theorem weierstrass_surface_uniform_codim1_threshold_zero_boundary
    {k : Type*} [Field k] [DecidableEq k] {n : ℕ} (hn : 0 < n) :
    let P := weierstrassSurfacePriceInput (k := k) n
    ∀ x : EllipticSurfaceFam k n, ∀ t : ℝ, 0 ≤ t → t < 1 / (12 * (n : ℝ)) →
      (∀ p ∈ P.places x,
        t * (((UniqueFactorizationMonoid.normalizedFactors
          (weierstrassDiscriminant x.1.1 x.1.2)).count p * p.natDegree : ℕ) : ℝ) < 1) ∧
      t * (ordInfElliptic n (weierstrassDiscriminant x.1.1 x.1.2) : ℝ) < 1 := by
  intro P
  have hdenom : 0 < (0 : ℝ) * 0 + 12 * (n : ℝ) := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    linarith
  obtain ⟨t₀, ht₀_eq, _ht₀_pos, hfin, hinf, _hcard⟩ :=
    weierstrass_surface_uniform_codim1_threshold (k := k) n
      (b := 0) (β := 0) le_rfl le_rfl zero_lt_one hdenom
      (fun _ _ => 0) (fun _ => 0) (fun _ _ _ => le_rfl) (fun _ => le_rfl)
  have ht₀_val : t₀ = 1 / (12 * (n : ℝ)) := by simpa using ht₀_eq
  intro x t ht0 ht_lt
  have ht_lt' : t < t₀ := by rwa [ht₀_val]
  exact ⟨fun p hp => by simpa using hfin x p hp t ht0 ht_lt',
    by simpa using hinf x t ht0 ht_lt'⟩

end BirkarProblem6.TensorGeometry

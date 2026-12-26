import Mathlib
import BirkarProblem6.StringTheory.Weierstrass7Brane
import BirkarProblem6.StringTheory.WeierstrassScalarDiscFamily

/-!
# Unconditional Characteristic-0 Converse of the Scalar-Discriminant Classification

Proves the unconditional converse of `WeierstrassScalarDiscFamily.lean` over polynomial
and projective bases (`𝔸^m`, `ℙ^m`, including `ℙ¹` and `ℙ²`) over any algebraically closed
field `k` of characteristic `0`, with **no** black-box Lang–Néron input:

1. **Coefficient-wise derivation on `MvPolynomial σ F`** (`mvDeriv`, `mvDerivHom`):
   given `D : Derivation k F F`, applies `D` to every coefficient, satisfies the Leibniz rule,
   preserves `totalDegree` bounds, vanishes on `MvPolynomial.map (algebraMap k F)`, and descends
   polynomials in its kernel back to `MvPolynomial σ k` when `ker D = k`.
2. **Rigidity of irreducible factors & divisor homogeneity** (`const_of_dvd_const_poly`,
   `const_of_dvd_const_poly_general`, `isHomogeneous_of_dvd`):
   in characteristic `0` with `ker D = k`, every normalized divisor of
   `MvPolynomial.map (algebraMap k F) Δ₀` (`Δ₀ ≠ 0`) is killed by `mvDeriv D` and descends to
   `MvPolynomial σ k`; every nonzero divisor of a homogeneous polynomial is homogeneous.
3. **Core derivation converse** (`scalarDisc_derivation_converse`,
   `scalarDisc_derivation_converse_homogeneous`):
   if `4 f³ + 27 g² = Δ₀` over `F[X]` with `Δ₀ ≠ 0` defined over `k` and `(f, g)` non-constant
   under `mvDeriv D`, then `Δ₀ = C lam * h ^ 6` for some `lam ∈ kˣ` and `h ∈ MvPolynomial σ k`
   (homogeneous of degree `d` when `Δ₀` is homogeneous of degree `6 * d`).
4. **Bounded-degree and homogeneous fiber finiteness** (`scalarDisc_bounded_fiber_finite`,
   `scalarDisc_homogeneous_fiber_finite`, `scalarDisc_homogeneous_fiber_finite_of_not_sixth_power`):
   using Krull dimension 0 ⇒ Artinian ⇒ finite spectrum, Noether normalization, lying-over,
   and primitive-element extension of `d/dt` to the function field of a positive-dimensional
   irreducible component of the coordinate ring.
5. **Exact sharp `↔` boundary over `ℂ`** (`scalarDisc_i0star_infinite_mvpoly_complex`,
   `scalarDisc_homogeneous_boundary_iff_complex`, `scalarDisc_bounded_boundary_iff_complex`,
   plus `ℙ¹` and `ℙ²` specializations).

## Scope note

This establishes the full finite-vs-infinite boundary for fixed nonzero `Δ₀` on affine space
`𝔸^m` and projective space `ℙ^m` (every `m`, over any algebraically closed char-0 field `k`
for finiteness and over `ℂ` for the exact `↔` with pairwise `𝔾_m`-non-isomorphic `I₀*` families).
-/

namespace BirkarProblem6.StringTheory

/-! ## 1. Coefficient-Wise Derivation on `MvPolynomial σ F` -/

section MvDeriv

variable {k F σ : Type*} [Field k] [Field F] [Algebra k F]

/-- Coefficient-wise extension of a `k`-derivation `D : Derivation k F F` to
`MvPolynomial σ F`. -/
noncomputable def mvDeriv (D : Derivation k F F) (p : MvPolynomial σ F) : MvPolynomial σ F :=
  ∑ m ∈ p.support, MvPolynomial.monomial m (D (p.coeff m))

@[simp]
theorem coeff_mvDeriv (D : Derivation k F F) (p : MvPolynomial σ F) (m : σ →₀ ℕ) :
    (mvDeriv D p).coeff m = D (p.coeff m) := by
  classical
  unfold mvDeriv
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · simp [MvPolynomial.coeff_monomial]
    · intro b _ hbm
      simp [MvPolynomial.coeff_monomial, hbm]
    · intro h
      exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]
    · intro b hb
      simp [MvPolynomial.coeff_monomial, show b ≠ m from fun h => hm (h ▸ hb)]

private lemma coeff_add_mv {R : Type*} [CommRing R] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m :=
  map_add (MvPolynomial.coeffAddMonoidHom m) p q

private lemma coeff_sub_mv {R : Type*} [CommRing R] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p - q).coeff m = p.coeff m - q.coeff m :=
  map_sub (MvPolynomial.coeffAddMonoidHom m) p q

private lemma coeff_neg_mv {R : Type*} [CommRing R] (p : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (-p).coeff m = -(p.coeff m) :=
  map_neg (MvPolynomial.coeffAddMonoidHom m) p

private lemma coeff_zero_mv {R : Type*} [CommRing R] (m : σ →₀ ℕ) :
    (0 : MvPolynomial σ R).coeff m = 0 :=
  map_zero (MvPolynomial.coeffAddMonoidHom m)

@[simp]
theorem mvDeriv_zero (D : Derivation k F F) : mvDeriv D (0 : MvPolynomial σ F) = 0 := by
  ext m
  rw [coeff_mvDeriv, coeff_zero_mv, map_zero]

@[simp]
theorem mvDeriv_add (D : Derivation k F F) (p q : MvPolynomial σ F) :
    mvDeriv D (p + q) = mvDeriv D p + mvDeriv D q := by
  ext m
  rw [coeff_mvDeriv, coeff_add_mv, coeff_add_mv, coeff_mvDeriv, coeff_mvDeriv, map_add]

@[simp]
theorem mvDeriv_sub (D : Derivation k F F) (p q : MvPolynomial σ F) :
    mvDeriv D (p - q) = mvDeriv D p - mvDeriv D q := by
  ext m
  rw [coeff_mvDeriv, coeff_sub_mv, coeff_sub_mv, coeff_mvDeriv, coeff_mvDeriv, map_sub]

@[simp]
theorem mvDeriv_neg (D : Derivation k F F) (p : MvPolynomial σ F) :
    mvDeriv D (-p) = -mvDeriv D p := by
  ext m
  rw [coeff_mvDeriv, coeff_neg_mv, coeff_neg_mv, coeff_mvDeriv, map_neg]

@[simp]
theorem mvDeriv_monomial (D : Derivation k F F) (u : σ →₀ ℕ) (a : F) :
    mvDeriv D (MvPolynomial.monomial u a) = MvPolynomial.monomial u (D a) := by
  classical
  ext m
  rw [coeff_mvDeriv, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero D

@[simp]
theorem mvDeriv_C (D : Derivation k F F) (a : F) :
    mvDeriv D (MvPolynomial.C a : MvPolynomial σ F) = MvPolynomial.C (D a) := by
  rw [← MvPolynomial.monomial_zero', mvDeriv_monomial]

@[simp]
theorem mvDeriv_X (D : Derivation k F F) (i : σ) :
    mvDeriv D (MvPolynomial.X i : MvPolynomial σ F) = 0 := by
  rw [MvPolynomial.X, mvDeriv_monomial, D.map_one_eq_zero, MvPolynomial.monomial_zero]

@[simp]
theorem mvDeriv_one (D : Derivation k F F) : mvDeriv D (1 : MvPolynomial σ F) = 0 := by
  rw [← MvPolynomial.C_1, mvDeriv_C, D.map_one_eq_zero, map_zero]

theorem mvDeriv_mul (D : Derivation k F F) (p q : MvPolynomial σ F) :
    mvDeriv D (p * q) = p * mvDeriv D q + q * mvDeriv D p := by
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_mul, mvDeriv_add, ih₁, ih₂, mvDeriv_add]
    ring
  | monomial u a =>
    induction q using MvPolynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [mul_add, mvDeriv_add, ih₁, ih₂, mvDeriv_add]
      ring
    | monomial v b =>
      rw [MvPolynomial.monomial_mul_monomial, mvDeriv_monomial, mvDeriv_monomial, mvDeriv_monomial,
        D.leibniz a b, smul_eq_mul, smul_eq_mul, map_add,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
        add_comm v u]

theorem mvDeriv_pow (D : Derivation k F F) (p : MvPolynomial σ F) (n : ℕ) :
    mvDeriv D (p ^ n) = (n : MvPolynomial σ F) * p ^ (n - 1) * mvDeriv D p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | m
    · simp
    · rw [pow_succ, mvDeriv_mul, ih]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hpow : p ^ m * p = p ^ (m + 1) := (pow_succ p m).symm
      calc
        p ^ (m + 1) * mvDeriv D p + p * (((m : MvPolynomial σ F) + 1) * p ^ m * mvDeriv D p)
            = p ^ (m + 1) * mvDeriv D p + ((m : MvPolynomial σ F) + 1) * (p ^ m * p) * mvDeriv D p := by
                ring
        _ = p ^ (m + 1) * mvDeriv D p + ((m : MvPolynomial σ F) + 1) * p ^ (m + 1) * mvDeriv D p := by
                rw [hpow]
        _ = ((m : MvPolynomial σ F) + 1 + 1) * p ^ (m + 1) * mvDeriv D p := by ring

theorem mvDeriv_C_mul (D : Derivation k F F) (a : F) (p : MvPolynomial σ F) :
    mvDeriv D (MvPolynomial.C a * p) = MvPolynomial.C a * mvDeriv D p + MvPolynomial.C (D a) * p := by
  rw [mvDeriv_mul, mvDeriv_C, mul_comm p]

@[simp]
theorem mvDeriv_natCast (D : Derivation k F F) (n : ℕ) :
    mvDeriv D (n : MvPolynomial σ F) = 0 := by
  rw [← map_natCast MvPolynomial.C n, mvDeriv_C, D.map_natCast, map_zero]

@[simp]
theorem mvDeriv_map_algebraMap (D : Derivation k F F) (p : MvPolynomial σ k) :
    mvDeriv D (MvPolynomial.map (algebraMap k F) p) = 0 := by
  ext m
  rw [coeff_mvDeriv, MvPolynomial.coeff_map, D.map_algebraMap, coeff_zero_mv]

theorem mvDeriv_eq_zero_iff (D : Derivation k F F) (p : MvPolynomial σ F) :
    mvDeriv D p = 0 ↔ ∀ m, D (p.coeff m) = 0 := by
  constructor
  · intro h m
    have hm := congrArg (fun q : MvPolynomial σ F => q.coeff m) h
    rw [coeff_mvDeriv, coeff_zero_mv] at hm
    exact hm
  · intro h
    ext m
    rw [coeff_mvDeriv, coeff_zero_mv]
    exact h m

theorem totalDegree_mvDeriv_le (D : Derivation k F F) (p : MvPolynomial σ F) :
    (mvDeriv D p).totalDegree ≤ p.totalDegree := by
  refine Finset.sup_mono fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_mvDeriv] at hm
  rw [MvPolynomial.mem_support_iff]
  intro hp0
  exact hm (by rw [hp0, map_zero])

theorem exists_map_of_mvDeriv_eq_zero (D : Derivation k F F)
    (hker : ∀ x : F, D x = 0 → ∃ c : k, algebraMap k F c = x)
    {p : MvPolynomial σ F} (hp : mvDeriv D p = 0) :
    ∃ q : MvPolynomial σ k, MvPolynomial.map (algebraMap k F) q = p := by
  have hall : ∀ m : σ →₀ ℕ, ∃ c : k, algebraMap k F c = p.coeff m :=
    fun m => hker (p.coeff m) ((mvDeriv_eq_zero_iff D p).mp hp m)
  choose c hc using hall
  refine ⟨∑ m ∈ p.support, MvPolynomial.monomial m (c m), ?_⟩
  classical
  ext m
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · simp [MvPolynomial.coeff_monomial, hc m]
    · intro b _ hbm
      simp [MvPolynomial.coeff_monomial, hbm]
    · intro h
      exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · rw [map_zero, MvPolynomial.notMem_support_iff.mp hm]
    · intro b hb
      simp [MvPolynomial.coeff_monomial, show b ≠ m from fun h => hm (h ▸ hb)]

/-- `mvDeriv D` packaged as a `k`-derivation on `MvPolynomial σ F`. -/
noncomputable def mvDerivHom (D : Derivation k F F) :
    Derivation k (MvPolynomial σ F) (MvPolynomial σ F) where
  toLinearMap :=
    { toFun := mvDeriv D
      map_add' := mvDeriv_add D
      map_smul' := fun c p => by
        ext m
        simp [coeff_mvDeriv, D.map_smul] }
  map_one_eq_zero' := mvDeriv_one D
  leibniz' p q := by
    change mvDeriv D (p * q) = p * mvDeriv D q + q * mvDeriv D p
    exact mvDeriv_mul D p q

end MvDeriv

/-! ## 2. Homogeneity of Divisors & Rigidity of Factors -/

section Rigidity

private lemma homogeneousComponent_eq_zero_of_forall_mem_support {R σ : Type*} [CommRing R]
    {a : MvPolynomial σ R} {k : ℕ} (h : ∀ d ∈ a.support, d.degree ≠ k) :
    MvPolynomial.homogeneousComponent k a = 0 := by
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent, coeff_zero_mv]
  split_ifs with hd
  · by_contra hne
    exact h d (MvPolynomial.mem_support_iff.mpr hne) hd
  · rfl

private lemma homogeneousComponent_ne_zero_of_mem_support {R σ : Type*} [CommRing R]
    {a : MvPolynomial σ R} {d : σ →₀ ℕ} (hd : d ∈ a.support) :
    MvPolynomial.homogeneousComponent d.degree a ≠ 0 := by
  intro hz
  have h := congrArg (fun p : MvPolynomial σ R => p.coeff d) hz
  rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left rfl, coeff_zero_mv] at h
  exact (MvPolynomial.mem_support_iff.mp hd) h

private lemma degree_le_totalDegree_of_mem_support {R σ : Type*} [CommRing R]
    {a : MvPolynomial σ R} {d : σ →₀ ℕ} (hd : d ∈ a.support) :
    d.degree ≤ a.totalDegree := by
  rw [Finsupp.degree_apply]
  exact MvPolynomial.le_totalDegree hd

/-- Every nonzero factor of a homogeneous multivariate polynomial over a domain is homogeneous. -/
theorem isHomogeneous_of_dvd {R σ : Type*} [CommRing R] [IsDomain R]
    {a b : MvPolynomial σ R} {n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hprod : (a * b).IsHomogeneous n) :
    ∃ m : ℕ, a.IsHomogeneous m := by
  classical
  have hSa_ne : (a.support.image Finsupp.degree).Nonempty := by
    obtain ⟨d, hd⟩ := MvPolynomial.exists_coeff_ne_zero ha
    exact ⟨d.degree, Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr hd)⟩
  have hSb_ne : (b.support.image Finsupp.degree).Nonempty := by
    obtain ⟨d, hd⟩ := MvPolynomial.exists_coeff_ne_zero hb
    exact ⟨d.degree, Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr hd)⟩
  set Sa := a.support.image Finsupp.degree
  set Sb := b.support.image Finsupp.degree
  set M := Sa.max' hSa_ne
  set m := Sa.min' hSa_ne
  set M' := Sb.max' hSb_ne
  set m' := Sb.min' hSb_ne
  have hmM : m ≤ M := Finset.min'_le _ _ (Finset.max'_mem _ hSa_ne)
  have hmM' : m' ≤ M' := Finset.min'_le _ _ (Finset.max'_mem _ hSb_ne)
  have hM_mem : M ∈ Sa := Finset.max'_mem _ hSa_ne
  have hm_mem : m ∈ Sa := Finset.min'_mem _ hSa_ne
  have hM'_mem : M' ∈ Sb := Finset.max'_mem _ hSb_ne
  have hm'_mem : m' ∈ Sb := Finset.min'_mem _ hSb_ne
  have hMa_ne : MvPolynomial.homogeneousComponent M a ≠ 0 := by
    obtain ⟨d, hd, hdeg⟩ := Finset.mem_image.mp hM_mem
    rw [← hdeg]
    exact homogeneousComponent_ne_zero_of_mem_support hd
  have hma_ne : MvPolynomial.homogeneousComponent m a ≠ 0 := by
    obtain ⟨d, hd, hdeg⟩ := Finset.mem_image.mp hm_mem
    rw [← hdeg]
    exact homogeneousComponent_ne_zero_of_mem_support hd
  have hMb_ne : MvPolynomial.homogeneousComponent M' b ≠ 0 := by
    obtain ⟨d, hd, hdeg⟩ := Finset.mem_image.mp hM'_mem
    rw [← hdeg]
    exact homogeneousComponent_ne_zero_of_mem_support hd
  have hmb_ne : MvPolynomial.homogeneousComponent m' b ≠ 0 := by
    obtain ⟨d, hd, hdeg⟩ := Finset.mem_image.mp hm'_mem
    rw [← hdeg]
    exact homogeneousComponent_ne_zero_of_mem_support hd
  have hM_le : M ≤ a.totalDegree := by
    obtain ⟨d, hd, hdeg⟩ := Finset.mem_image.mp hM_mem
    rw [← hdeg]
    exact degree_le_totalDegree_of_mem_support hd
  have hM'_le : M' ≤ b.totalDegree := by
    obtain ⟨d, hd, hdeg⟩ := Finset.mem_image.mp hM'_mem
    rw [← hdeg]
    exact degree_le_totalDegree_of_mem_support hd
  have hcomp_mul : ∀ k : ℕ,
      MvPolynomial.homogeneousComponent k (a * b) =
        ∑ i ∈ Finset.range (a.totalDegree + 1),
          ∑ j ∈ Finset.range (b.totalDegree + 1),
            if k = i + j then
              MvPolynomial.homogeneousComponent i a * MvPolynomial.homogeneousComponent j b
            else 0 := by
    intro k
    conv_lhs =>
      rw [← MvPolynomial.sum_homogeneousComponent (φ := a),
        ← MvPolynomial.sum_homogeneousComponent (φ := b), Finset.sum_mul_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.homogeneousComponent_isHomogeneous i a).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous j b))
  have htop_eq : MvPolynomial.homogeneousComponent (M + M') (a * b) =
      MvPolynomial.homogeneousComponent M a * MvPolynomial.homogeneousComponent M' b := by
    rw [hcomp_mul (M + M'), Finset.sum_eq_single M]
    · rw [Finset.sum_eq_single M']
      · rw [ite_eq_left rfl]
      · intro j _ hjM'
        split_ifs with hij
        · have hjgt : M' < j := by omega
          rw [homogeneousComponent_eq_zero_of_forall_mem_support (a := b) (k := j) (fun d hd hdeg =>
            not_le_of_gt hjgt (hdeg ▸ Finset.le_max' Sb d.degree (Finset.mem_image_of_mem _ hd))),
            mul_zero]
        · rfl
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hM'_le)) h
    · intro i _ hiM
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hij
      · by_cases higt : M < i
        · rw [homogeneousComponent_eq_zero_of_forall_mem_support (a := a) (k := i) (fun d hd hdeg =>
            not_le_of_gt higt (hdeg ▸ Finset.le_max' Sa d.degree (Finset.mem_image_of_mem _ hd))),
            zero_mul]
        · have hjgt : M' < j := by omega
          rw [homogeneousComponent_eq_zero_of_forall_mem_support (a := b) (k := j) (fun d hd hdeg =>
            not_le_of_gt hjgt (hdeg ▸ Finset.le_max' Sb d.degree (Finset.mem_image_of_mem _ hd))),
            mul_zero]
      · rfl
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hM_le)) h
  have hbot_eq : MvPolynomial.homogeneousComponent (m + m') (a * b) =
      MvPolynomial.homogeneousComponent m a * MvPolynomial.homogeneousComponent m' b := by
    rw [hcomp_mul (m + m'), Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single m']
      · rw [ite_eq_left rfl]
      · intro j _ hjm'
        split_ifs with hij
        · have hjlt : j < m' := by omega
          rw [homogeneousComponent_eq_zero_of_forall_mem_support (a := b) (k := j) (fun d hd hdeg =>
            not_le_of_gt hjlt (hdeg ▸ Finset.min'_le Sb d.degree (Finset.mem_image_of_mem _ hd))),
            mul_zero]
        · rfl
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hmM'.trans hM'_le))) h
    · intro i _ him
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hij
      · by_cases hilt : i < m
        · rw [homogeneousComponent_eq_zero_of_forall_mem_support (a := a) (k := i) (fun d hd hdeg =>
            not_le_of_gt hilt (hdeg ▸ Finset.min'_le Sa d.degree (Finset.mem_image_of_mem _ hd))),
            zero_mul]
        · have hjlt : j < m' := by omega
          rw [homogeneousComponent_eq_zero_of_forall_mem_support (a := b) (k := j) (fun d hd hdeg =>
            not_le_of_gt hjlt (hdeg ▸ Finset.min'_le Sb d.degree (Finset.mem_image_of_mem _ hd))),
            mul_zero]
      · rfl
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hmM.trans hM_le))) h
  have htop_n : M + M' = n := by
    by_contra hne
    have h0 := MvPolynomial.homogeneousComponent_of_mem (m := M + M') hprod
    rw [ite_eq_right hne, htop_eq] at h0
    exact mul_ne_zero hMa_ne hMb_ne h0
  have hbot_n : m + m' = n := by
    by_contra hne
    have h0 := MvPolynomial.homogeneousComponent_of_mem (m := m + m') hprod
    rw [ite_eq_right hne, hbot_eq] at h0
    exact mul_ne_zero hma_ne hmb_ne h0
  have hm_eq_M : m = M := by omega
  refine ⟨M, fun d hd => ?_⟩
  have hmem : d.degree ∈ Sa := Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr hd)
  have hle : d.degree ≤ M := Finset.le_max' Sa d.degree hmem
  have hge : m ≤ d.degree := Finset.min'_le Sa d.degree hmem
  have heq : d.degree = M := by omega
  rw [Finsupp.degree_eq_weight_one] at heq
  exact heq

/-- If `Δ₀ = C lam * h ^ 6` (`lam ≠ 0`) is homogeneous of degree `6 * d`, then `h` is
homogeneous of degree `d`. -/
theorem isHomogeneous_of_eq_C_mul_pow_six {R σ : Type*} [CommRing R] [IsDomain R]
    {Δ₀ h : MvPolynomial σ R} {lam : R} {d : ℕ}
    (hlam : lam ≠ 0) (hΔ : Δ₀.IsHomogeneous (6 * d)) (heq : Δ₀ = MvPolynomial.C lam * h ^ 6) :
    h.IsHomogeneous d := by
  by_cases hh : h = 0
  · rw [hh]
    exact MvPolynomial.isHomogeneous_zero σ R d
  · have hmul : (h * (MvPolynomial.C lam * h ^ 5)).IsHomogeneous (6 * d) := by
      have : h * (MvPolynomial.C lam * h ^ 5) = Δ₀ := by rw [heq]; ring
      rwa [this]
    have hrest : MvPolynomial.C lam * h ^ 5 ≠ 0 := by
      refine mul_ne_zero ?_ (pow_ne_zero 5 hh)
      intro hC
      exact hlam (by simpa [MvPolynomial.coeff_C] using congrArg (fun p : MvPolynomial σ R => p.coeff 0) hC)
    obtain ⟨m, hm⟩ := isHomogeneous_of_dvd hh hrest hmul
    have hΔ' : Δ₀.IsHomogeneous (m * 6) := by
      rw [heq]
      exact (hm.pow 6).C_mul lam
    have hΔ_ne : Δ₀ ≠ 0 := by
      rw [heq]
      refine mul_ne_zero ?_ (pow_ne_zero 6 hh)
      intro hC
      exact hlam (by simpa [MvPolynomial.coeff_C] using congrArg (fun p : MvPolynomial σ R => p.coeff 0) hC)
    have hdeg : m * 6 = 6 * d := hΔ'.inj_right hΔ hΔ_ne
    have hmd : m = d := by omega
    rwa [hmd] at hm

private lemma isUnit_C_of_ne_zero {F σ : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    IsUnit (MvPolynomial.C a : MvPolynomial σ F) :=
  (IsUnit.mk0 a ha).map MvPolynomial.C

private lemma C_ne_zero_of_ne_zero {F σ : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    (MvPolynomial.C a : MvPolynomial σ F) ≠ 0 :=
  (isUnit_C_of_ne_zero ha).ne_zero

private lemma C_inj_mv {R σ : Type*} [CommRing R] {a b : R}
    (h : (MvPolynomial.C a : MvPolynomial σ R) = MvPolynomial.C b) : a = b := by
  have := congrArg (fun p : MvPolynomial σ R => p.coeff 0) h
  simpa [MvPolynomial.coeff_C] using this

private lemma totalDegree_pow_of_isDomain {R σ : Type*} [CommRing R] [IsDomain R]
    {p : MvPolynomial σ R} (hp : p ≠ 0) (n : ℕ) :
    (p ^ n).totalDegree = n * p.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero n hp) hp, ih]
    ring

private lemma exists_prime_pow_mul_not_dvd {F σ : Type*} [Field F]
    {p y : MvPolynomial σ F} (hp : Prime p) (hy : y ≠ 0) :
    ∃ (e : ℕ) (r : MvPolynomial σ F), y = p ^ e * r ∧ ¬ p ∣ r := by
  suffices h : ∀ n : ℕ, ∀ y : MvPolynomial σ F, y.totalDegree = n → y ≠ 0 →
      ∃ (e : ℕ) (r : MvPolynomial σ F), y = p ^ e * r ∧ ¬ p ∣ r from h y.totalDegree y rfl hy
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y hyn hy0
    by_cases hpy : p ∣ y
    · obtain ⟨y', hy'⟩ := hpy
      have hy'0 : y' ≠ 0 := right_ne_zero_of_mul (hy' ▸ hy0)
      have hp_deg_pos : 0 < p.totalDegree := by
        by_contra hle
        have h0 : p.totalDegree = 0 := by omega
        have hpC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
        have hc0 : p.coeff 0 ≠ 0 := fun hc => hp.ne_zero (by rw [hpC, hc, map_zero])
        exact hp.not_isUnit (by rw [hpC]; exact isUnit_C_of_ne_zero hc0)
      have hdeg_eq : y.totalDegree = p.totalDegree + y'.totalDegree := by
        rw [hy', MvPolynomial.totalDegree_mul_of_isDomain hp.ne_zero hy'0]
      obtain ⟨e, r, hr_eq, hpr⟩ := ih y'.totalDegree (by omega) y' rfl hy'0
      refine ⟨e + 1, r, ?_, hpr⟩
      rw [hy', hr_eq, pow_succ']
      ring
    · exact ⟨0, y, (one_mul y).symm, hpy⟩

/-- **Rigidity of irreducible factors** in characteristic `0`: if `ker D = k` and an irreducible,
normalized polynomial `p : MvPolynomial σ F` divides `MvPolynomial.map (algebraMap k F) Δ₀`
(`Δ₀ ≠ 0`), then `mvDeriv D p = 0` and `p` descends to `MvPolynomial σ k`. -/
theorem const_of_dvd_const_poly
    {k F σ : Type*} [Field k] [CharZero k] [Field F] [Algebra k F]
    (D : Derivation k F F)
    (hker : ∀ x : F, D x = 0 → ∃ c : k, algebraMap k F c = x)
    {Δ₀ : MvPolynomial σ k} (hΔ₀ : Δ₀ ≠ 0)
    {p : MvPolynomial σ F} (hp : Irreducible p)
    (hnorm : ∃ m₀ : σ →₀ ℕ, p.coeff m₀ = 1)
    (hdvd : p ∣ MvPolynomial.map (algebraMap k F) Δ₀) :
    mvDeriv D p = 0 ∧ ∃ p_k : MvPolynomial σ k, MvPolynomial.map (algebraMap k F) p_k = p := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  have hΔF_ne : MvPolynomial.map (algebraMap k F) Δ₀ ≠ 0 := by
    intro h0
    exact hΔ₀ (MvPolynomial.map_injective (algebraMap k F) (algebraMap k F).injective
      (by rwa [map_zero]))
  obtain ⟨e, r, heq, hpr⟩ := exists_prime_pow_mul_not_dvd hp_prime hΔF_ne
  have he_pos : 0 < e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero, one_mul] at heq
    exact hpr (heq ▸ hdvd)
  have hderiv : (e : MvPolynomial σ F) * p ^ (e - 1) * mvDeriv D p * r + p ^ e * mvDeriv D r = 0 := by
    have h0 : mvDeriv D (MvPolynomial.map (algebraMap k F) Δ₀) = 0 := mvDeriv_map_algebraMap D Δ₀
    rw [heq, mvDeriv_mul, mvDeriv_pow] at h0
    calc
      (e : MvPolynomial σ F) * p ^ (e - 1) * mvDeriv D p * r + p ^ e * mvDeriv D r
          = p ^ e * mvDeriv D r + r * ((e : MvPolynomial σ F) * p ^ (e - 1) * mvDeriv D p) := by ring
      _ = 0 := h0
  have hpow : p ^ e = p ^ (e - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel he_pos]
  have hcancel : (e : MvPolynomial σ F) * mvDeriv D p * r + p * mvDeriv D r = 0 := by
    have hfac : p ^ (e - 1) * ((e : MvPolynomial σ F) * mvDeriv D p * r + p * mvDeriv D r) = 0 := by
      calc
        p ^ (e - 1) * ((e : MvPolynomial σ F) * mvDeriv D p * r + p * mvDeriv D r)
            = (e : MvPolynomial σ F) * p ^ (e - 1) * mvDeriv D p * r +
                (p ^ (e - 1) * p) * mvDeriv D r := by ring
        _ = (e : MvPolynomial σ F) * p ^ (e - 1) * mvDeriv D p * r + p ^ e * mvDeriv D r := by
                rw [hpow]
        _ = 0 := hderiv
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero (e - 1) hp_prime.ne_zero)
  have hp_dvd_prod : p ∣ ((e : MvPolynomial σ F) * mvDeriv D p) * r :=
    ⟨-mvDeriv D r, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hcancel⟩
  have hp_dvd_left : p ∣ (e : MvPolynomial σ F) * mvDeriv D p :=
    (hp_prime.dvd_or_dvd hp_dvd_prod).resolve_right hpr
  have hp_dvd_deriv : p ∣ mvDeriv D p := by
    rcases hp_prime.dvd_or_dvd hp_dvd_left with hpe | hpD
    · exfalso
      have he_ne : (e : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt he_pos)
      have he_unit : IsUnit (e : MvPolynomial σ F) := by
        rw [← map_natCast MvPolynomial.C e]
        exact isUnit_C_of_ne_zero he_ne
      exact hp_prime.not_isUnit (isUnit_of_dvd_unit hpe he_unit)
    · exact hpD
  obtain ⟨c, hc⟩ := hp_dvd_deriv
  have hDp_zero : mvDeriv D p = 0 := by
    by_cases hc0 : c = 0
    · rw [hc, hc0, mul_zero]
    · exfalso
      have hdeg_le : p.totalDegree + c.totalDegree ≤ p.totalDegree := by
        calc
          p.totalDegree + c.totalDegree = (p * c).totalDegree :=
            (MvPolynomial.totalDegree_mul_of_isDomain hp_prime.ne_zero hc0).symm
          _ = (mvDeriv D p).totalDegree := by rw [hc]
          _ ≤ p.totalDegree := totalDegree_mvDeriv_le D p
      have hc_deg : c.totalDegree = 0 := by omega
      have hc_eq : c = MvPolynomial.C (c.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hc_deg
      obtain ⟨m₀, hm₀⟩ := hnorm
      have hm_eq := congrArg (fun q : MvPolynomial σ F => q.coeff m₀) hc
      rw [coeff_mvDeriv, hm₀, D.map_one_eq_zero, mul_comm p c, hc_eq,
        MvPolynomial.coeff_C_mul, hm₀, mul_one] at hm_eq
      exact hc0 (by rw [hc_eq, ← hm_eq, map_zero])
  exact ⟨hDp_zero, exists_map_of_mvDeriv_eq_zero D hker hDp_zero⟩

private lemma exists_C_mul_map_of_dvd_const_poly
    {k F σ : Type*} [Field k] [CharZero k] [Field F] [Algebra k F]
    (D : Derivation k F F)
    (hker : ∀ x : F, D x = 0 → ∃ c : k, algebraMap k F c = x)
    {Δ₀ : MvPolynomial σ k} (hΔ₀ : Δ₀ ≠ 0)
    {d : MvPolynomial σ F} (hdvd : d ∣ MvPolynomial.map (algebraMap k F) Δ₀) :
    ∃ (u : F) (d_k : MvPolynomial σ k), u ≠ 0 ∧
      d = MvPolynomial.C u * MvPolynomial.map (algebraMap k F) d_k := by
  have hΔF_ne : MvPolynomial.map (algebraMap k F) Δ₀ ≠ 0 := by
    intro h0
    exact hΔ₀ (MvPolynomial.map_injective (algebraMap k F) (algebraMap k F).injective
      (by rwa [map_zero]))
  induction d using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    obtain ⟨r, hr⟩ := hdvd
    rw [zero_mul] at hr
    exact absurd hr hΔF_ne
  | h₂ x hx =>
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    have hdeg : x.totalDegree + y.totalDegree = 0 := by
      have hx0 : x ≠ 0 := hx.ne_zero
      have hy0 : y ≠ 0 := right_ne_zero_of_mul (by rw [hy]; exact one_ne_zero)
      rw [← MvPolynomial.totalDegree_mul_of_isDomain hx0 hy0, hy, MvPolynomial.totalDegree_one]
    have hxC : x = MvPolynomial.C (x.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)
    have hxc : x.coeff 0 ≠ 0 := fun h => hx.ne_zero (by rw [hxC, h, map_zero])
    exact ⟨x.coeff 0, 1, hxc, by rw [map_one, mul_one]; exact hxC⟩
  | h₃ q p hq hp ih =>
    have hq_dvd : q ∣ MvPolynomial.map (algebraMap k F) Δ₀ :=
      (dvd_mul_left q p).trans hdvd
    have hp_dvd : p ∣ MvPolynomial.map (algebraMap k F) Δ₀ :=
      (dvd_mul_right p q).trans hdvd
    obtain ⟨u_q, q_k, hu_q, hq_eq⟩ := ih hq_dvd
    obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hp.ne_zero
    set cm : F := p.coeff m with hcm_def
    let p' : MvPolynomial σ F := MvPolynomial.C cm⁻¹ * p
    have hinv_unit : IsUnit (MvPolynomial.C cm⁻¹ : MvPolynomial σ F) :=
      isUnit_C_of_ne_zero (inv_ne_zero hm)
    have hcm_unit : IsUnit (MvPolynomial.C cm : MvPolynomial σ F) :=
      isUnit_C_of_ne_zero hm
    have hp_eq_p' : p = MvPolynomial.C cm * p' := by
      dsimp only [p']
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hm, map_one, one_mul]
    have hp'_coeff : p'.coeff m = 1 := by
      dsimp only [p']
      rw [MvPolynomial.coeff_C_mul, ← hcm_def, inv_mul_cancel₀ hm]
    have hp'_irred : Irreducible p' := by
      refine ⟨fun hu => hp.not_isUnit (by rw [hp_eq_p']; exact hcm_unit.mul hu), fun x y hxy => ?_⟩
      have hmul : p = (MvPolynomial.C cm * x) * y := by
        rw [hp_eq_p', hxy]; ring
      rcases hp.irreducible.isUnit_or_isUnit hmul with hcx | hy
      · left
        have hx : x = MvPolynomial.C cm⁻¹ * (MvPolynomial.C cm * x) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hm, map_one, one_mul]
        rw [hx]
        exact hinv_unit.mul hcx
      · right
        exact hy
    have hp'_dvd : p' ∣ MvPolynomial.map (algebraMap k F) Δ₀ :=
      (show p' ∣ p from ⟨MvPolynomial.C cm, by rw [mul_comm, ← hp_eq_p']⟩).trans hp_dvd
    obtain ⟨_, ⟨p_k, hp_k⟩⟩ := const_of_dvd_const_poly D hker hΔ₀ hp'_irred ⟨m, hp'_coeff⟩ hp'_dvd
    refine ⟨cm * u_q, p_k * q_k, mul_ne_zero hm hu_q, ?_⟩
    rw [hp_eq_p', hq_eq, ← hp_k, map_mul, map_mul]
    ring

/-- **Rigidity of arbitrary normalized divisors** of `MvPolynomial.map (algebraMap k F) Δ₀`. -/
theorem const_of_dvd_const_poly_general
    {k F σ : Type*} [Field k] [CharZero k] [Field F] [Algebra k F]
    (D : Derivation k F F)
    (hker : ∀ x : F, D x = 0 → ∃ c : k, algebraMap k F c = x)
    {Δ₀ : MvPolynomial σ k} (hΔ₀ : Δ₀ ≠ 0)
    {d : MvPolynomial σ F}
    (hnorm : ∃ m₀ : σ →₀ ℕ, d.coeff m₀ = 1)
    (hdvd : d ∣ MvPolynomial.map (algebraMap k F) Δ₀) :
    mvDeriv D d = 0 ∧ ∃ d_k : MvPolynomial σ k, MvPolynomial.map (algebraMap k F) d_k = d := by
  obtain ⟨u, d_k, _, hd_eq⟩ := exists_C_mul_map_of_dvd_const_poly D hker hΔ₀ hdvd
  obtain ⟨m₀, hm₀⟩ := hnorm
  have hcoeff := congrArg (fun q : MvPolynomial σ F => q.coeff m₀) hd_eq
  rw [hm₀, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at hcoeff
  have hdk_ne : d_k.coeff m₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hdkF_ne : algebraMap k F (d_k.coeff m₀) ≠ 0 :=
    (map_ne_zero_iff (algebraMap k F) (algebraMap k F).injective).mpr hdk_ne
  have hu_eq : u = algebraMap k F (d_k.coeff m₀)⁻¹ := by
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_left hcoeff.symm
  have hd_map : MvPolynomial.map (algebraMap k F) (MvPolynomial.C (d_k.coeff m₀)⁻¹ * d_k) = d := by
    rw [map_mul, MvPolynomial.map_C, ← hu_eq, ← hd_eq]
  refine ⟨?_, ⟨MvPolynomial.C (d_k.coeff m₀)⁻¹ * d_k, hd_map⟩⟩
  rw [← hd_map, mvDeriv_map_algebraMap]

end Rigidity

/-! ## 3. Core Derivation Converse -/

section DerivationConverse

private lemma isRelPrime_of_prime_not_dvd {R : Type*} [CommRing R] [IsDomain R]
    {p a : R} (hp : Prime p) (hpa : ¬ p ∣ a) : IsRelPrime p a := by
  intro c hcp hca
  obtain ⟨d, hd⟩ := hcp
  rcases hp.irreducible.isUnit_or_isUnit hd with hc | ⟨u, hu⟩
  · exact hc
  · exfalso
    have hpc : p ∣ c := ⟨(u⁻¹ : Rˣ), by rw [hd, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
    exact hpa (hpc.trans hca)

private lemma isRelPrime_pow_left {R : Type*} [CommRing R] [DecompositionMonoid R] {a b : R}
    (h : IsRelPrime a b) (n : ℕ) : IsRelPrime (a ^ n) b := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact isRelPrime_one_left
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul_left h

private lemma isRelPrime_pow_right {R : Type*} [CommRing R] [DecompositionMonoid R] {a b : R}
    (h : IsRelPrime a b) (n : ℕ) : IsRelPrime a (b ^ n) :=
  (isRelPrime_pow_left h.symm n).symm

private lemma exists_coprime_factor {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {f g : R} (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ d a b : R, d ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ f = d * a ∧ g = d * b ∧ IsRelPrime a b := by
  induction f using UniqueFactorizationMonoid.induction_on_prime generalizing g with
  | h₁ => exact absurd rfl hf
  | h₂ u hu =>
    exact ⟨1, u, g, one_ne_zero, hf, hg, (one_mul _).symm, (one_mul _).symm, hu.isRelPrime_left⟩
  | h₃ f' p hf' hp ih =>
    by_cases hpg : p ∣ g
    · obtain ⟨g', rfl⟩ := hpg
      have hg' : g' ≠ 0 := right_ne_zero_of_mul hg
      obtain ⟨d, a, b, hd, ha, hb, hfa, hgb, hrel⟩ := ih hf' hg'
      refine ⟨p * d, a, b, mul_ne_zero hp.ne_zero hd, ha, hb, ?_, ?_, hrel⟩
      · rw [hfa]; ring
      · rw [hgb]; ring
    · obtain ⟨d, a, b, hd, ha, hb, hfa, hgb, hrel⟩ := ih hf' hg
      have hpb : ¬ p ∣ b := fun h => hpg (h.trans ⟨d, by rw [hgb, mul_comm]⟩)
      have hrel_p : IsRelPrime p b := isRelPrime_of_prime_not_dvd hp hpb
      refine ⟨d, p * a, b, hd, mul_ne_zero hp.ne_zero ha, hb, ?_, hgb, hrel_p.mul_left hrel⟩
      rw [hfa]; ring

private lemma exists_b_split {k F σ : Type*} [Field k] [CharZero k] [Field F] [Algebra k F]
    (D : Derivation k F F)
    (hker : ∀ x : F, D x = 0 → ∃ c : k, algebraMap k F c = x)
    {Δ₀ : MvPolynomial σ k} (hΔ₀ : Δ₀ ≠ 0)
    {d₀ : MvPolynomial σ F} (hd₀_dvd : d₀ ∣ MvPolynomial.map (algebraMap k F) Δ₀)
    {b : MvPolynomial σ F} (hb : b ≠ 0) :
    ∃ b₁ b₂ : MvPolynomial σ F, b₁ ≠ 0 ∧ b₂ ≠ 0 ∧ b = b₁ * b₂ ∧
      mvDeriv D b₁ = 0 ∧
      (∃ b₁_k : MvPolynomial σ k, MvPolynomial.map (algebraMap k F) b₁_k = b₁) ∧
      IsRelPrime b₂ d₀ := by
  induction b using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hb
  | h₂ u hu =>
    exact ⟨1, u, one_ne_zero, hb, (one_mul _).symm, mvDeriv_one D, ⟨1, map_one _⟩, hu.isRelPrime_left⟩
  | h₃ b' p hb' hp ih =>
    obtain ⟨b₁, b₂, hb₁, hb₂, heq, hDb₁, ⟨b₁_k, hb₁_k⟩, hrel⟩ := ih hb'
    by_cases hpd : p ∣ d₀
    · obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hp.ne_zero
      set cm : F := p.coeff m with hcm_def
      let p' : MvPolynomial σ F := MvPolynomial.C cm⁻¹ * p
      have hinv_unit : IsUnit (MvPolynomial.C cm⁻¹ : MvPolynomial σ F) :=
        isUnit_C_of_ne_zero (inv_ne_zero hm)
      have hcm_unit : IsUnit (MvPolynomial.C cm : MvPolynomial σ F) :=
        isUnit_C_of_ne_zero hm
      have hp_eq_p' : p = MvPolynomial.C cm * p' := by
        dsimp only [p']
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hm, map_one, one_mul]
      have hp'_coeff : p'.coeff m = 1 := by
        dsimp only [p']
        rw [MvPolynomial.coeff_C_mul, ← hcm_def, inv_mul_cancel₀ hm]
      have hp'_irred : Irreducible p' := by
        refine ⟨fun hu => hp.not_isUnit (by rw [hp_eq_p']; exact hcm_unit.mul hu), fun x y hxy => ?_⟩
        have hmul : p = (MvPolynomial.C cm * x) * y := by
          rw [hp_eq_p', hxy]; ring
        rcases hp.irreducible.isUnit_or_isUnit hmul with hcx | hy
        · left
          have hx : x = MvPolynomial.C cm⁻¹ * (MvPolynomial.C cm * x) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hm, map_one, one_mul]
          rw [hx]
          exact hinv_unit.mul hcx
        · right
          exact hy
      have hp'_dvd : p' ∣ MvPolynomial.map (algebraMap k F) Δ₀ :=
        ((show p' ∣ p from ⟨MvPolynomial.C cm, by rw [mul_comm, ← hp_eq_p']⟩).trans hpd).trans
          hd₀_dvd
      obtain ⟨hDp', ⟨p_k, hp_k⟩⟩ :=
        const_of_dvd_const_poly D hker hΔ₀ hp'_irred ⟨m, hp'_coeff⟩ hp'_dvd
      refine ⟨p' * b₁, MvPolynomial.C cm * b₂,
        mul_ne_zero hp'_irred.ne_zero hb₁,
        mul_ne_zero (C_ne_zero_of_ne_zero hm) hb₂,
        ?_, ?_, ⟨p_k * b₁_k, by rw [map_mul, hp_k, hb₁_k]⟩,
        hcm_unit.isRelPrime_left.mul_left hrel⟩
      · rw [heq, hp_eq_p']; ring
      · rw [mvDeriv_mul, hDp', hDb₁, mul_zero, mul_zero, add_zero]
    · have hrel_p : IsRelPrime p d₀ := isRelPrime_of_prime_not_dvd hp hpd
      refine ⟨b₁, p * b₂, hb₁, mul_ne_zero hp.ne_zero hb₂, by rw [heq]; ring,
        hDb₁, ⟨b₁_k, hb₁_k⟩, hrel_p.mul_left hrel⟩

private lemma scalarDisc_const_factors {k F σ : Type*} [Field k] [CharZero k] [Field F] [Algebra k F]
    (D : Derivation k F F)
    (Δ₀ : MvPolynomial σ k) (hΔ₀ : Δ₀ ≠ 0)
    (d₀ b₁ : MvPolynomial σ F) (b₁_k : MvPolynomial σ k)
    (α β : F)
    (hd₀_ne : d₀ ≠ 0) (hb₁_ne : b₁ ≠ 0) (hα_ne : α ≠ 0) (hDα_ne : D α ≠ 0)
    (hDd₀ : mvDeriv D d₀ = 0) (hDb₁ : mvDeriv D b₁ = 0)
    (hb₁_k : MvPolynomial.map (algebraMap k F) b₁_k = b₁)
    (hdiscC : MvPolynomial.C (4 * α ^ 3) * d₀ ^ 3 + MvPolynomial.C (27 * β ^ 2) * d₀ ^ 2 * b₁ ^ 2 =
      MvPolynomial.map (algebraMap k F) Δ₀) :
    ∃ (lam : k) (h : MvPolynomial σ k), lam ≠ 0 ∧ Δ₀ = MvPolynomial.C lam * h ^ 6 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hdiffC :
      MvPolynomial.C (D (4 * α ^ 3)) * d₀ ^ 3 + MvPolynomial.C (D (27 * β ^ 2)) * d₀ ^ 2 * b₁ ^ 2 = 0 := by
    have h0 := mvDeriv_map_algebraMap D Δ₀
    rw [← hdiscC, mvDeriv_add, mvDeriv_mul, mvDeriv_mul, mvDeriv_mul,
      mvDeriv_pow, mvDeriv_pow, mvDeriv_pow, mvDeriv_C, mvDeriv_C, hDd₀, hDb₁] at h0
    simp only [mul_zero, zero_add] at h0
    calc
      MvPolynomial.C (D (4 * α ^ 3)) * d₀ ^ 3 + MvPolynomial.C (D (27 * β ^ 2)) * d₀ ^ 2 * b₁ ^ 2
          = d₀ ^ 3 * MvPolynomial.C (D (4 * α ^ 3)) +
              b₁ ^ 2 * (d₀ ^ 2 * MvPolynomial.C (D (27 * β ^ 2))) := by ring
      _ = 0 := h0
  have hcancelC :
      MvPolynomial.C (D (4 * α ^ 3)) * d₀ + MvPolynomial.C (D (27 * β ^ 2)) * b₁ ^ 2 = 0 := by
    have hfac : d₀ ^ 2 *
        (MvPolynomial.C (D (4 * α ^ 3)) * d₀ + MvPolynomial.C (D (27 * β ^ 2)) * b₁ ^ 2) = 0 := by
      calc
        d₀ ^ 2 * (MvPolynomial.C (D (4 * α ^ 3)) * d₀ + MvPolynomial.C (D (27 * β ^ 2)) * b₁ ^ 2)
            = MvPolynomial.C (D (4 * α ^ 3)) * d₀ ^ 3 +
                MvPolynomial.C (D (27 * β ^ 2)) * d₀ ^ 2 * b₁ ^ 2 := by ring
        _ = 0 := hdiffC
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hd₀_ne)
  have hD4_eq : D (4 * α ^ 3) = 12 * α ^ 2 * D α := by
    have hrew : (4 : F) * α ^ 3 = α * (α * (α * (4 : F))) := by ring
    have hD4c : D (4 : F) = 0 := by
      rw [show (4 : F) = ((4 : ℕ) : F) by norm_num, D.map_natCast]
    rw [hrew, D.leibniz, D.leibniz, D.leibniz, hD4c]
    simp only [smul_eq_mul]
    ring
  have hD4_ne : D (4 * α ^ 3) ≠ 0 := by
    rw [hD4_eq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hα_ne)) hDα_ne
  let μ : F := -D (27 * β ^ 2) / D (4 * α ^ 3)
  have hd₀_mu : d₀ = MvPolynomial.C μ * b₁ ^ 2 := by
    have h1 : MvPolynomial.C (D (4 * α ^ 3)) * d₀ = MvPolynomial.C (-D (27 * β ^ 2)) * b₁ ^ 2 := by
      rw [map_neg]
      calc
        MvPolynomial.C (D (4 * α ^ 3)) * d₀ = -(MvPolynomial.C (D (27 * β ^ 2)) * b₁ ^ 2) :=
          eq_neg_of_add_eq_zero_left hcancelC
        _ = -MvPolynomial.C (D (27 * β ^ 2)) * b₁ ^ 2 := by ring
    calc
      d₀ = MvPolynomial.C (D (4 * α ^ 3))⁻¹ * (MvPolynomial.C (D (4 * α ^ 3)) * d₀) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hD4_ne, map_one, one_mul]
      _ = MvPolynomial.C (D (4 * α ^ 3))⁻¹ * (MvPolynomial.C (-D (27 * β ^ 2)) * b₁ ^ 2) := by
            rw [h1]
      _ = MvPolynomial.C μ * b₁ ^ 2 := by
            rw [← mul_assoc, ← map_mul]
            congr 2
            dsimp only [μ]
            rw [div_eq_inv_mul]
  have hb₁k_ne : b₁_k ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hb₁_k
    exact hb₁_ne hb₁_k.symm
  let lamF : F := 4 * α ^ 3 * μ ^ 3 + 27 * β ^ 2 * μ ^ 2
  have hΔ_lamF : MvPolynomial.C lamF * b₁ ^ 6 = MvPolynomial.map (algebraMap k F) Δ₀ := by
    rw [← hdiscC, hd₀_mu]
    simp only [lamF, map_add, map_mul, map_pow]
    ring
  obtain ⟨m₂, hm₂⟩ := MvPolynomial.exists_coeff_ne_zero (pow_ne_zero 6 hb₁k_ne)
  let lam : k := Δ₀.coeff m₂ / (b₁_k ^ 6).coeff m₂
  have hlam_eq : algebraMap k F lam = lamF := by
    have hcm := congrArg (fun q : MvPolynomial σ F => q.coeff m₂) hΔ_lamF
    rw [← hb₁_k, ← map_pow, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
      MvPolynomial.coeff_map] at hcm
    have hm₂F : algebraMap k F ((b₁_k ^ 6).coeff m₂) ≠ 0 :=
      (map_ne_zero_iff (algebraMap k F) (algebraMap k F).injective).mpr hm₂
    dsimp only [lam]
    rw [map_div₀, div_eq_iff hm₂F]
    exact hcm.symm
  have hΔ_eq : Δ₀ = MvPolynomial.C lam * b₁_k ^ 6 := by
    apply MvPolynomial.map_injective (algebraMap k F) (algebraMap k F).injective
    rw [map_mul, MvPolynomial.map_C, map_pow, hlam_eq, hb₁_k, hΔ_lamF]
  have hlam_ne : lam ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hΔ_eq
    exact hΔ₀ hΔ_eq
  exact ⟨lam, b₁_k, hlam_ne, hΔ_eq⟩

/-- **Core derivation converse**: over a characteristic-`0` field extension `F / k` equipped
with a `k`-derivation `D` having `ker D = k`, any non-constant Weierstrass pair `(f, g)` over
`MvPolynomial σ F` whose discriminant equals a nonzero `k`-polynomial `Δ₀` forces
`Δ₀ = C lam * h ^ 6` for some nonzero `lam : k` and `h : MvPolynomial σ k`. -/
theorem scalarDisc_derivation_converse
    {k F σ : Type*} [Field k] [CharZero k] [Field F] [Algebra k F]
    (D : Derivation k F F)
    (hker : ∀ x : F, D x = 0 → ∃ c : k, algebraMap k F c = x)
    (Δ₀ : MvPolynomial σ k) (hΔ₀ : Δ₀ ≠ 0)
    (f g : MvPolynomial σ F)
    (heq : weierstrassDiscriminant f g = MvPolynomial.map (algebraMap k F) Δ₀)
    (hnonconst : mvDeriv D f ≠ 0 ∨ mvDeriv D g ≠ 0) :
    ∃ (lam : k) (h : MvPolynomial σ k), lam ≠ 0 ∧ Δ₀ = MvPolynomial.C lam * h ^ 6 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hΔF_ne : MvPolynomial.map (algebraMap k F) Δ₀ ≠ 0 := by
    intro h0
    exact hΔ₀ (MvPolynomial.map_injective (algebraMap k F) (algebraMap k F).injective
      (by rwa [map_zero]))
  have hdisc : 4 * f ^ 3 + 27 * g ^ 2 = MvPolynomial.map (algebraMap k F) Δ₀ := heq
  have hdiff_raw : 12 * f ^ 2 * mvDeriv D f + 54 * g * mvDeriv D g = 0 := by
    have h0 := mvDeriv_map_algebraMap D Δ₀
    have h4 : mvDeriv D (4 : MvPolynomial σ F) = 0 := by
      rw [show (4 : MvPolynomial σ F) = ((4 : ℕ) : MvPolynomial σ F) by norm_num, mvDeriv_natCast]
    have h27 : mvDeriv D (27 : MvPolynomial σ F) = 0 := by
      rw [show (27 : MvPolynomial σ F) = ((27 : ℕ) : MvPolynomial σ F) by norm_num, mvDeriv_natCast]
    rw [← hdisc, mvDeriv_add, mvDeriv_mul, mvDeriv_mul, h4, h27,
      mvDeriv_pow, mvDeriv_pow] at h0
    simp only [mul_zero, add_zero, Nat.reduceSub, pow_one, Nat.cast_ofNat] at h0
    calc
      12 * f ^ 2 * mvDeriv D f + 54 * g * mvDeriv D g
          = 4 * (3 * f ^ 2 * mvDeriv D f) + 27 * (2 * g * mvDeriv D g) := by ring
      _ = 0 := h0
  have hdiff : 2 * f ^ 2 * mvDeriv D f = -(9 * g * mvDeriv D g) := by
    have h6 : (MvPolynomial.C (6 : F) : MvPolynomial σ F) *
        (2 * f ^ 2 * mvDeriv D f + 9 * g * mvDeriv D g) = 0 := by
      rw [map_ofNat]
      calc
        (6 : MvPolynomial σ F) * (2 * f ^ 2 * mvDeriv D f + 9 * g * mvDeriv D g)
            = 12 * f ^ 2 * mvDeriv D f + 54 * g * mvDeriv D g := by ring
        _ = 0 := hdiff_raw
    have hsum0 := (mul_eq_zero.mp h6).resolve_left (C_ne_zero_of_ne_zero (by norm_num))
    exact eq_neg_of_add_eq_zero_left hsum0
  have hf_ne : f ≠ 0 := by
    intro hf0
    rw [hf0, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_add] at hdisc
    have hg_ne : g ≠ 0 := by
      intro hg0
      rw [hg0, zero_pow (by decide : 2 ≠ 0), mul_zero] at hdisc
      exact hΔF_ne hdisc.symm
    have hDg0 : mvDeriv D g = 0 := by
      rw [hf0, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] at hdiff
      have h9 : (MvPolynomial.C (-9 : F) : MvPolynomial σ F) * g * mvDeriv D g = 0 := by
        rw [map_neg, map_ofNat]
        calc
          (-9 : MvPolynomial σ F) * g * mvDeriv D g = -(9 * g * mvDeriv D g) := by ring
          _ = 0 := hdiff.symm
      exact (mul_eq_zero.mp h9).resolve_left
        (mul_ne_zero (C_ne_zero_of_ne_zero (by norm_num)) hg_ne)
    rcases hnonconst with hfD | hgD
    · exact hfD (by rw [hf0, mvDeriv_zero])
    · exact hgD hDg0
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hdisc
    have hDf0 : mvDeriv D f = 0 := by
      rw [hg0, mul_zero, zero_mul, neg_zero] at hdiff
      have h2 : (MvPolynomial.C (2 : F) : MvPolynomial σ F) * f ^ 2 * mvDeriv D f = 0 := by
        rw [map_ofNat]
        exact hdiff
      exact (mul_eq_zero.mp h2).resolve_left
        (mul_ne_zero (C_ne_zero_of_ne_zero (by norm_num)) (pow_ne_zero 2 hf_ne))
    rcases hnonconst with hfD | hgD
    · exact hfD hDf0
    · exact hgD (by rw [hg0, mvDeriv_zero])
  obtain ⟨draw, araw, braw, hdraw, haraw, hbraw, hfa_raw, hgb_raw, hrel_raw⟩ :=
    exists_coprime_factor hf_ne hg_ne
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.exists_coeff_ne_zero hdraw
  let d₀ : MvPolynomial σ F := MvPolynomial.C (draw.coeff m₀)⁻¹ * draw
  let a : MvPolynomial σ F := MvPolynomial.C (draw.coeff m₀) * araw
  let b : MvPolynomial σ F := MvPolynomial.C (draw.coeff m₀) * braw
  have hd₀_ne : d₀ ≠ 0 := mul_ne_zero (C_ne_zero_of_ne_zero (inv_ne_zero hm₀)) hdraw
  have ha_ne : a ≠ 0 := mul_ne_zero (C_ne_zero_of_ne_zero hm₀) haraw
  have hb_ne : b ≠ 0 := mul_ne_zero (C_ne_zero_of_ne_zero hm₀) hbraw
  have hf_eq : f = d₀ * a := by
    dsimp only [d₀, a]
    rw [hfa_raw]
    calc
      draw * araw = (MvPolynomial.C (draw.coeff m₀)⁻¹ * MvPolynomial.C (draw.coeff m₀)) * (draw * araw) := by
        rw [← map_mul, inv_mul_cancel₀ hm₀, map_one, one_mul]
      _ = MvPolynomial.C (draw.coeff m₀)⁻¹ * draw * (MvPolynomial.C (draw.coeff m₀) * araw) := by ring
  have hg_eq : g = d₀ * b := by
    dsimp only [d₀, b]
    rw [hgb_raw]
    calc
      draw * braw = (MvPolynomial.C (draw.coeff m₀)⁻¹ * MvPolynomial.C (draw.coeff m₀)) * (draw * braw) := by
        rw [← map_mul, inv_mul_cancel₀ hm₀, map_one, one_mul]
      _ = MvPolynomial.C (draw.coeff m₀)⁻¹ * draw * (MvPolynomial.C (draw.coeff m₀) * braw) := by ring
  have hrel_ab : IsRelPrime a b :=
    (isUnit_C_of_ne_zero hm₀).isRelPrime_left.mul_left
      ((isUnit_C_of_ne_zero hm₀).isRelPrime_right.mul_right hrel_raw)
  have hd₀_norm : d₀.coeff m₀ = 1 := by
    dsimp only [d₀]
    rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hm₀]
  have hd₀_dvd : d₀ ∣ MvPolynomial.map (algebraMap k F) Δ₀ := by
    refine ⟨4 * d₀ ^ 2 * a ^ 3 + 27 * d₀ * b ^ 2, ?_⟩
    rw [← hdisc, hf_eq, hg_eq]
    ring
  obtain ⟨hDd₀, _⟩ :=
    const_of_dvd_const_poly_general D hker hΔ₀ ⟨m₀, hd₀_norm⟩ hd₀_dvd
  obtain ⟨b₁, b₂, hb₁_ne, hb₂_ne, hb_eq, hDb₁, ⟨b₁_k, hb₁_k⟩, hrel_b₂d₀⟩ :=
    exists_b_split D hker hΔ₀ hd₀_dvd hb_ne
  have hrel_b₂a : IsRelPrime b₂ a :=
    hrel_ab.symm.of_dvd_left ⟨b₁, by rw [hb_eq, mul_comm]⟩
  have hrel_ab₁ : IsRelPrime a b₁ :=
    hrel_ab.of_dvd_right ⟨b₂, hb_eq⟩
  have hDf_eq : mvDeriv D f = d₀ * mvDeriv D a := by
    rw [hf_eq, mvDeriv_mul, hDd₀, mul_zero, add_zero]
  have hDg_eq : mvDeriv D g = d₀ * b₁ * mvDeriv D b₂ := by
    rw [hg_eq, hb_eq, mvDeriv_mul, mvDeriv_mul, hDd₀, hDb₁]
    ring
  have hdiff_red : 2 * d₀ * a ^ 2 * mvDeriv D a = -(9 * b₁ ^ 2 * b₂ * mvDeriv D b₂) := by
    have hd2 : d₀ ^ 2 * (2 * d₀ * a ^ 2 * mvDeriv D a + 9 * b₁ ^ 2 * b₂ * mvDeriv D b₂) = 0 := by
      have h0 : 2 * f ^ 2 * mvDeriv D f + 9 * g * mvDeriv D g = 0 := by
        rw [hdiff]; ring
      rw [hDf_eq, hDg_eq, hf_eq, hg_eq, hb_eq] at h0
      calc
        d₀ ^ 2 * (2 * d₀ * a ^ 2 * mvDeriv D a + 9 * b₁ ^ 2 * b₂ * mvDeriv D b₂)
            = 2 * (d₀ * a) ^ 2 * (d₀ * mvDeriv D a) + 9 * (d₀ * (b₁ * b₂)) * (d₀ * b₁ * mvDeriv D b₂) := by
                ring
        _ = 0 := h0
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hd2).resolve_left (pow_ne_zero 2 hd₀_ne))
  have hb₂_dvd_Da : b₂ ∣ mvDeriv D a := by
    have hprod : b₂ ∣ (2 * d₀ * a ^ 2) * mvDeriv D a :=
      ⟨-(9 * b₁ ^ 2 * mvDeriv D b₂), by rw [hdiff_red]; ring⟩
    have hcop : IsRelPrime b₂ (2 * d₀ * a ^ 2) := by
      have h2 : IsRelPrime b₂ (2 : MvPolynomial σ F) := by
        rw [← map_ofNat MvPolynomial.C 2]
        exact (isUnit_C_of_ne_zero (by norm_num)).isRelPrime_right
      exact (h2.mul_right hrel_b₂d₀).mul_right (isRelPrime_pow_right hrel_b₂a 2)
    exact hcop.dvd_of_dvd_mul_left hprod
  have ha2_dvd_Db₂ : a ^ 2 ∣ mvDeriv D b₂ := by
    have hprod : a ^ 2 ∣ (-(9 * b₁ ^ 2 * b₂)) * mvDeriv D b₂ :=
      ⟨2 * d₀ * mvDeriv D a, by
        calc
          -(9 * b₁ ^ 2 * b₂) * mvDeriv D b₂ = -(9 * b₁ ^ 2 * b₂ * mvDeriv D b₂) := by ring
          _ = 2 * d₀ * a ^ 2 * mvDeriv D a := hdiff_red.symm
          _ = a ^ 2 * (2 * d₀ * mvDeriv D a) := by ring⟩
    have hcop : IsRelPrime (a ^ 2) (-(9 * b₁ ^ 2 * b₂)) := by
      have h9 : IsRelPrime a (-(9 : MvPolynomial σ F)) := by
        have : -(9 : MvPolynomial σ F) = MvPolynomial.C (-9 : F) := by rw [map_neg, map_ofNat]
        rw [this]
        exact (isUnit_C_of_ne_zero (by norm_num)).isRelPrime_right
      have hinner : IsRelPrime a (-(9 * b₁ ^ 2 * b₂)) := by
        have : -(9 * b₁ ^ 2 * b₂) = -(9 : MvPolynomial σ F) * b₁ ^ 2 * b₂ := by ring
        rw [this]
        exact (h9.mul_right (isRelPrime_pow_right hrel_ab₁ 2)).mul_right hrel_b₂a.symm
      exact isRelPrime_pow_left hinner 2
    exact hcop.dvd_of_dvd_mul_left hprod
  have hDb₂_ne : mvDeriv D b₂ ≠ 0 := by
    intro h0
    rw [h0, mul_zero, neg_zero] at hdiff_red
    have h2 : (MvPolynomial.C (2 : F) : MvPolynomial σ F) * d₀ * a ^ 2 * mvDeriv D a = 0 := by
      rw [map_ofNat]; exact hdiff_red
    have hDa0 : mvDeriv D a = 0 :=
      (mul_eq_zero.mp h2).resolve_left
        (mul_ne_zero (mul_ne_zero (C_ne_zero_of_ne_zero (by norm_num)) hd₀_ne) (pow_ne_zero 2 ha_ne))
    rcases hnonconst with hfD | hgD
    · exact hfD (by rw [hDf_eq, hDa0, mul_zero])
    · exact hgD (by rw [hDg_eq, h0, mul_zero])
  have hDa_ne : mvDeriv D a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdiff_red
    have h9 : (MvPolynomial.C (-9 : F) : MvPolynomial σ F) * b₁ ^ 2 * b₂ * mvDeriv D b₂ = 0 := by
      rw [map_neg, map_ofNat]
      calc
        (-9 : MvPolynomial σ F) * b₁ ^ 2 * b₂ * mvDeriv D b₂
            = -(9 * b₁ ^ 2 * b₂ * mvDeriv D b₂) := by ring
        _ = 0 := hdiff_red.symm
    have hDb₂0 : mvDeriv D b₂ = 0 :=
      (mul_eq_zero.mp h9).resolve_left
        (mul_ne_zero (mul_ne_zero (C_ne_zero_of_ne_zero (by norm_num)) (pow_ne_zero 2 hb₁_ne)) hb₂_ne)
    exact hDb₂_ne hDb₂0
  have hdeg_b₂_le : b₂.totalDegree ≤ a.totalDegree :=
    (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hb₂_dvd_Da hDa_ne).trans
      (totalDegree_mvDeriv_le D a)
  have hdeg_a2_le : 2 * a.totalDegree ≤ b₂.totalDegree := by
    rw [← totalDegree_pow_of_isDomain ha_ne 2]
    exact (MvPolynomial.totalDegree_le_of_dvd_of_isDomain ha2_dvd_Db₂ hDb₂_ne).trans
      (totalDegree_mvDeriv_le D b₂)
  have ha_deg0 : a.totalDegree = 0 := by omega
  have hb₂_deg0 : b₂.totalDegree = 0 := by omega
  let α : F := a.coeff 0
  let β : F := b₂.coeff 0
  have ha_eqC : a = MvPolynomial.C α := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha_deg0
  have hb₂_eqC : b₂ = MvPolynomial.C β := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb₂_deg0
  have hα_ne : α ≠ 0 := fun h => ha_ne (by rw [ha_eqC, h, map_zero])
  have hDα_ne : D α ≠ 0 := fun h => hDa_ne (by rw [ha_eqC, mvDeriv_C, h, map_zero])
  have hdiscC :
      MvPolynomial.C (4 * α ^ 3) * d₀ ^ 3 + MvPolynomial.C (27 * β ^ 2) * d₀ ^ 2 * b₁ ^ 2 =
        MvPolynomial.map (algebraMap k F) Δ₀ := by
    rw [← hdisc, hf_eq, hg_eq, hb_eq, ha_eqC, hb₂_eqC]
    simp only [map_mul, map_pow, map_ofNat]
    ring
  exact scalarDisc_const_factors D Δ₀ hΔ₀ d₀ b₁ b₁_k α β hd₀_ne hb₁_ne hα_ne hDα_ne
    hDd₀ hDb₁ hb₁_k hdiscC

/-- Homogeneous companion to `scalarDisc_derivation_converse`: if `Δ₀` is homogeneous of degree
`6 * d`, then the extracted sixth-root witness `h` is homogeneous of degree `d`. -/
theorem scalarDisc_derivation_converse_homogeneous
    {k F σ : Type*} [Field k] [CharZero k] [Field F] [Algebra k F]
    (D : Derivation k F F)
    (hker : ∀ x : F, D x = 0 → ∃ c : k, algebraMap k F c = x)
    (Δ₀ : MvPolynomial σ k) (hΔ₀ : Δ₀ ≠ 0) (d : ℕ) (hΔhom : Δ₀.IsHomogeneous (6 * d))
    (f g : MvPolynomial σ F)
    (heq : weierstrassDiscriminant f g = MvPolynomial.map (algebraMap k F) Δ₀)
    (hnonconst : mvDeriv D f ≠ 0 ∨ mvDeriv D g ≠ 0) :
    ∃ (lam : k) (h : MvPolynomial σ k),
      lam ≠ 0 ∧ h.IsHomogeneous d ∧ Δ₀ = MvPolynomial.C lam * h ^ 6 := by
  obtain ⟨lam, h, hlam, hΔ⟩ := scalarDisc_derivation_converse D hker Δ₀ hΔ₀ f g heq hnonconst
  exact ⟨lam, h, hlam, isHomogeneous_of_eq_C_mul_pow_six hlam hΔhom hΔ, hΔ⟩

end DerivationConverse

/-! ## 4. Extending `d/dt` to `FractionRing k[X]` and Finite Extensions -/

section DerivationExtension

private lemma eq_C_of_derivative_eq_zero {k : Type*} [Field k] [CharZero k]
    {p : Polynomial k} (hp : Polynomial.derivative p = 0) :
    p = Polynomial.C (p.coeff 0) := by
  apply Polynomial.ext
  intro n
  cases n with
  | zero => simp
  | succ m =>
    have h := congrArg (fun q : Polynomial k => q.coeff m) hp
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h
    have hm : ((m : k) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero m)]
    exact (mul_eq_zero.mp h).resolve_right hm

private noncomputable def ratFuncDerivAux {k : Type*} [Field k] (p q : Polynomial k) :
    FractionRing (Polynomial k) :=
  (algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.derivative p) *
      algebraMap (Polynomial k) (FractionRing (Polynomial k)) q -
    algebraMap (Polynomial k) (FractionRing (Polynomial k)) p *
      algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.derivative q)) /
    (algebraMap (Polynomial k) (FractionRing (Polynomial k)) q) ^ 2

private lemma ratFuncDerivAux_eq {k : Type*} [Field k]
    {p₁ q₁ p₂ q₂ : Polynomial k} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (heq : algebraMap (Polynomial k) (FractionRing (Polynomial k)) p₁ /
        algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₁ =
      algebraMap (Polynomial k) (FractionRing (Polynomial k)) p₂ /
        algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₂) :
    ratFuncDerivAux p₁ q₁ = ratFuncDerivAux p₂ q₂ := by
  have hq₁E : algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) _)).mpr hq₁
  have hq₂E : algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) _)).mpr hq₂
  have h1E : algebraMap (Polynomial k) (FractionRing (Polynomial k)) p₁ *
      algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₂ =
    algebraMap (Polynomial k) (FractionRing (Polynomial k)) p₂ *
      algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₁ :=
    (div_eq_div_iff hq₁E hq₂E).mp heq
  have h1 : p₁ * q₂ = p₂ * q₁ := by
    apply IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k))
    rw [map_mul, map_mul]
    exact h1E
  have h2 := congrArg Polynomial.derivative h1
  rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at h2
  have h2E := congrArg (algebraMap (Polynomial k) (FractionRing (Polynomial k))) h2
  simp only [map_add, map_mul] at h2E
  unfold ratFuncDerivAux
  rw [div_eq_div_iff (pow_ne_zero 2 hq₁E) (pow_ne_zero 2 hq₂E)]
  linear_combination
    (algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₁ *
      algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₂) * h2E -
    (algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.derivative q₂) *
        algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₁ +
      algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.derivative q₁) *
        algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₂) * h1E

private noncomputable def ratFuncDerivFun {k : Type*} [Field k]
    (x : FractionRing (Polynomial k)) : FractionRing (Polynomial k) :=
  let h := IsFractionRing.div_surjective (Polynomial k) x
  ratFuncDerivAux h.choose h.choose_spec.choose

private lemma ratFuncDerivFun_div {k : Type*} [Field k]
    (p q : Polynomial k) (hq : q ≠ 0) :
    ratFuncDerivFun (algebraMap (Polynomial k) (FractionRing (Polynomial k)) p /
        algebraMap (Polynomial k) (FractionRing (Polynomial k)) q) =
      ratFuncDerivAux p q := by
  unfold ratFuncDerivFun
  set h := IsFractionRing.div_surjective (Polynomial k)
    (algebraMap (Polynomial k) (FractionRing (Polynomial k)) p /
      algebraMap (Polynomial k) (FractionRing (Polynomial k)) q)
  have hq' : h.choose_spec.choose ≠ 0 := nonZeroDivisors.ne_zero h.choose_spec.choose_spec.1
  exact ratFuncDerivAux_eq hq' hq h.choose_spec.choose_spec.2

private lemma ratFuncDerivFun_add {k : Type*} [Field k]
    (x y : FractionRing (Polynomial k)) :
    ratFuncDerivFun (x + y) = ratFuncDerivFun x + ratFuncDerivFun y := by
  obtain ⟨p₁, q₁, hq₁m, rfl⟩ := IsFractionRing.div_surjective (Polynomial k) x
  obtain ⟨p₂, q₂, hq₂m, rfl⟩ := IsFractionRing.div_surjective (Polynomial k) y
  have hq₁ : q₁ ≠ 0 := nonZeroDivisors.ne_zero hq₁m
  have hq₂ : q₂ ≠ 0 := nonZeroDivisors.ne_zero hq₂m
  have hq₁E : algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) _)).mpr hq₁
  have hq₂E : algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) _)).mpr hq₂
  have hsum : algebraMap (Polynomial k) (FractionRing (Polynomial k)) p₁ /
        algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₁ +
      algebraMap (Polynomial k) (FractionRing (Polynomial k)) p₂ /
        algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₂ =
      algebraMap (Polynomial k) (FractionRing (Polynomial k)) (p₁ * q₂ + p₂ * q₁) /
        algebraMap (Polynomial k) (FractionRing (Polynomial k)) (q₁ * q₂) := by
    rw [map_add, map_mul, map_mul, map_mul]
    generalize algebraMap (Polynomial k) (FractionRing (Polynomial k)) p₁ = a₁
    generalize algebraMap (Polynomial k) (FractionRing (Polynomial k)) p₂ = a₂
    generalize algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₁ = b₁ at hq₁E ⊢
    generalize algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₂ = b₂ at hq₂E ⊢
    field_simp [hq₁E, hq₂E]
  rw [hsum, ratFuncDerivFun_div _ _ (mul_ne_zero hq₁ hq₂),
    ratFuncDerivFun_div _ _ hq₁, ratFuncDerivFun_div _ _ hq₂]
  unfold ratFuncDerivAux
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  generalize algebraMap (Polynomial k) (FractionRing (Polynomial k)) p₁ = a₁
  generalize algebraMap (Polynomial k) (FractionRing (Polynomial k)) p₂ = a₂
  generalize algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₁ = b₁ at hq₁E ⊢
  generalize algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₂ = b₂ at hq₂E ⊢
  generalize algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.derivative p₁) = a₁'
  generalize algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.derivative p₂) = a₂'
  generalize algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.derivative q₁) = b₁'
  generalize algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.derivative q₂) = b₂'
  field_simp [hq₁E, hq₂E]
  ring

private lemma ratFuncDerivFun_smul {k : Type*} [Field k]
    (c : k) (x : FractionRing (Polynomial k)) :
    ratFuncDerivFun (c • x) = c • ratFuncDerivFun x := by
  obtain ⟨p, q, hqm, rfl⟩ := IsFractionRing.div_surjective (Polynomial k) x
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero hqm
  have hqE : algebraMap (Polynomial k) (FractionRing (Polynomial k)) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) _)).mpr hq
  have hC : algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.C c) =
      algebraMap k (FractionRing (Polynomial k)) c := by
    rw [← Polynomial.algebraMap_eq]
    rfl
  have hsmul : c • (algebraMap (Polynomial k) (FractionRing (Polynomial k)) p /
        algebraMap (Polynomial k) (FractionRing (Polynomial k)) q) =
      algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.C c * p) /
        algebraMap (Polynomial k) (FractionRing (Polynomial k)) q := by
    rw [Algebra.smul_def, map_mul, hC, mul_div_assoc']
  rw [hsmul, ratFuncDerivFun_div _ _ hq, ratFuncDerivFun_div _ _ hq]
  unfold ratFuncDerivAux
  rw [Polynomial.derivative_C_mul, map_mul, map_mul, hC, Algebra.smul_def]
  field_simp [hqE]

private lemma ratFuncDerivFun_one {k : Type*} [Field k] :
    ratFuncDerivFun (1 : FractionRing (Polynomial k)) = 0 := by
  have h1 : (1 : FractionRing (Polynomial k)) =
      algebraMap (Polynomial k) (FractionRing (Polynomial k)) 1 /
        algebraMap (Polynomial k) (FractionRing (Polynomial k)) 1 := by
    simp
  rw [h1, ratFuncDerivFun_div 1 1 one_ne_zero]
  unfold ratFuncDerivAux
  simp [Polynomial.derivative_one]

private lemma ratFuncDerivFun_leibniz {k : Type*} [Field k]
    (x y : FractionRing (Polynomial k)) :
    ratFuncDerivFun (x * y) = x • ratFuncDerivFun y + y • ratFuncDerivFun x := by
  obtain ⟨p₁, q₁, hq₁m, rfl⟩ := IsFractionRing.div_surjective (Polynomial k) x
  obtain ⟨p₂, q₂, hq₂m, rfl⟩ := IsFractionRing.div_surjective (Polynomial k) y
  have hq₁ : q₁ ≠ 0 := nonZeroDivisors.ne_zero hq₁m
  have hq₂ : q₂ ≠ 0 := nonZeroDivisors.ne_zero hq₂m
  have hq₁E : algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) _)).mpr hq₁
  have hq₂E : algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) _)).mpr hq₂
  have hprod : (algebraMap (Polynomial k) (FractionRing (Polynomial k)) p₁ /
          algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₁) *
        (algebraMap (Polynomial k) (FractionRing (Polynomial k)) p₂ /
          algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₂) =
      algebraMap (Polynomial k) (FractionRing (Polynomial k)) (p₁ * p₂) /
        algebraMap (Polynomial k) (FractionRing (Polynomial k)) (q₁ * q₂) := by
    rw [map_mul, map_mul, div_mul_div_comm]
  rw [hprod, ratFuncDerivFun_div _ _ (mul_ne_zero hq₁ hq₂),
    ratFuncDerivFun_div _ _ hq₁, ratFuncDerivFun_div _ _ hq₂]
  unfold ratFuncDerivAux
  simp only [smul_eq_mul, Polynomial.derivative_mul, map_add, map_mul]
  generalize algebraMap (Polynomial k) (FractionRing (Polynomial k)) p₁ = a₁
  generalize algebraMap (Polynomial k) (FractionRing (Polynomial k)) p₂ = a₂
  generalize algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₁ = b₁ at hq₁E ⊢
  generalize algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₂ = b₂ at hq₂E ⊢
  generalize algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.derivative p₁) = a₁'
  generalize algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.derivative p₂) = a₂'
  generalize algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.derivative q₁) = b₁'
  generalize algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.derivative q₂) = b₂'
  field_simp [hq₁E, hq₂E]
  ring

private noncomputable def ratFuncDeriv (k : Type*) [Field k] :
    Derivation k (FractionRing (Polynomial k)) (FractionRing (Polynomial k)) where
  toLinearMap :=
    { toFun := ratFuncDerivFun
      map_add' := ratFuncDerivFun_add
      map_smul' := ratFuncDerivFun_smul }
  map_one_eq_zero' := ratFuncDerivFun_one
  leibniz' := ratFuncDerivFun_leibniz

private lemma ratFuncDeriv_algebraMap {k : Type*} [Field k] (p : Polynomial k) :
    ratFuncDeriv k (algebraMap (Polynomial k) (FractionRing (Polynomial k)) p) =
      algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.derivative p) := by
  have h : algebraMap (Polynomial k) (FractionRing (Polynomial k)) p =
      algebraMap (Polynomial k) (FractionRing (Polynomial k)) p /
        algebraMap (Polynomial k) (FractionRing (Polynomial k)) 1 := by
    simp
  change ratFuncDerivFun _ = _
  rw [h, ratFuncDerivFun_div p 1 one_ne_zero]
  unfold ratFuncDerivAux
  simp [Polynomial.derivative_one]

private lemma ratFuncDeriv_ker {k : Type*} [Field k] [CharZero k]
    (x : FractionRing (Polynomial k)) (hx : ratFuncDeriv k x = 0) :
    ∃ c : k, algebraMap k (FractionRing (Polynomial k)) c = x := by
  obtain ⟨p, q, hqm, rfl⟩ := IsFractionRing.div_surjective (Polynomial k) x
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero hqm
  by_cases hp : p = 0
  · refine ⟨0, ?_⟩
    rw [hp, map_zero, map_zero, zero_div]
  · obtain ⟨d, p₁, q₁, hd, _, hq₁, rfl, rfl, hrel⟩ := exists_coprime_factor hp hq
    have hdE : algebraMap (Polynomial k) (FractionRing (Polynomial k)) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) _)).mpr hd
    have hq₁E : algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₁ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) _)).mpr hq₁
    have hsimp : algebraMap (Polynomial k) (FractionRing (Polynomial k)) (d * p₁) /
          algebraMap (Polynomial k) (FractionRing (Polynomial k)) (d * q₁) =
        algebraMap (Polynomial k) (FractionRing (Polynomial k)) p₁ /
          algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₁ := by
      rw [map_mul, map_mul]
      field_simp [hdE, hq₁E]
    rw [hsimp] at hx ⊢
    change ratFuncDerivFun _ = 0 at hx
    rw [ratFuncDerivFun_div p₁ q₁ hq₁] at hx
    unfold ratFuncDerivAux at hx
    have hnum0 : algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.derivative p₁) *
          algebraMap (Polynomial k) (FractionRing (Polynomial k)) q₁ -
        algebraMap (Polynomial k) (FractionRing (Polynomial k)) p₁ *
          algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.derivative q₁) = 0 :=
      (div_eq_zero_iff.mp hx).resolve_right (pow_ne_zero 2 hq₁E)
    have hpol : Polynomial.derivative p₁ * q₁ = p₁ * Polynomial.derivative q₁ := by
      apply IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k))
      rw [map_mul, map_mul]
      exact sub_eq_zero.mp hnum0
    have hq₁_dvd : q₁ ∣ Polynomial.derivative q₁ :=
      hrel.symm.dvd_of_dvd_mul_left ⟨Polynomial.derivative p₁, by rw [← hpol, mul_comm]⟩
    have hq₁'_zero : Polynomial.derivative q₁ = 0 := by
      by_contra hne
      obtain ⟨r, hr⟩ := hq₁_dvd
      have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hne)
      have hdeg_le : q₁.natDegree ≤ (Polynomial.derivative q₁).natDegree := by
        rw [hr, Polynomial.natDegree_mul hq₁ hr0]
        omega
      have hq₁_deg_ne : q₁.natDegree ≠ 0 := by
        intro h0
        have := Polynomial.eq_C_of_natDegree_eq_zero h0
        rw [this, Polynomial.derivative_C] at hne
        exact hne rfl
      exact not_lt_of_ge hdeg_le (Polynomial.natDegree_derivative_lt hq₁_deg_ne)
    rw [hq₁'_zero, mul_zero] at hpol
    have hp₁'_zero : Polynomial.derivative p₁ = 0 :=
      (mul_eq_zero.mp hpol).resolve_right hq₁
    have hq₁C := eq_C_of_derivative_eq_zero hq₁'_zero
    have hp₁C := eq_C_of_derivative_eq_zero hp₁'_zero
    refine ⟨p₁.coeff 0 / q₁.coeff 0, ?_⟩
    have hC : ∀ c : k, algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.C c) =
        algebraMap k (FractionRing (Polynomial k)) c := fun c => by
      rw [← Polynomial.algebraMap_eq]
      rfl
    rw [map_div₀, ← hC (p₁.coeff 0), ← hC (q₁.coeff 0), ← hp₁C, ← hq₁C]

private noncomputable def polyMapDeriv {k E : Type*} [Field k] [Field E] [Algebra k E]
    (D : Derivation k E E) (p : Polynomial E) : Polynomial E :=
  ∑ n ∈ p.support, Polynomial.monomial n (D (p.coeff n))

private lemma coeff_polyMapDeriv {k E : Type*} [Field k] [Field E] [Algebra k E]
    (D : Derivation k E E) (p : Polynomial E) (n : ℕ) :
    (polyMapDeriv D p).coeff n = D (p.coeff n) := by
  classical
  unfold polyMapDeriv
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn
      simp [Polynomial.coeff_monomial, hbn]
    · intro h
      exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
    · intro b hb
      simp [Polynomial.coeff_monomial, show b ≠ n from fun h => hn (h ▸ hb)]

private lemma polyMapDeriv_add {k E : Type*} [Field k] [Field E] [Algebra k E]
    (D : Derivation k E E) (p q : Polynomial E) :
    polyMapDeriv D (p + q) = polyMapDeriv D p + polyMapDeriv D q := by
  apply Polynomial.ext; intro n
  simp [coeff_polyMapDeriv, map_add]

private lemma polyMapDeriv_sub {k E : Type*} [Field k] [Field E] [Algebra k E]
    (D : Derivation k E E) (p q : Polynomial E) :
    polyMapDeriv D (p - q) = polyMapDeriv D p - polyMapDeriv D q := by
  apply Polynomial.ext; intro n
  simp [coeff_polyMapDeriv, map_sub]

private lemma polyMapDeriv_smul {k E : Type*} [Field k] [Field E] [Algebra k E]
    (D : Derivation k E E) (c : k) (p : Polynomial E) :
    polyMapDeriv D (c • p) = c • polyMapDeriv D p := by
  apply Polynomial.ext; intro n
  simp [coeff_polyMapDeriv, Polynomial.coeff_smul, D.map_smul]

private lemma polyMapDeriv_monomial {k E : Type*} [Field k] [Field E] [Algebra k E]
    (D : Derivation k E E) (n : ℕ) (a : E) :
    polyMapDeriv D (Polynomial.monomial n a) = Polynomial.monomial n (D a) := by
  apply Polynomial.ext; intro m
  rw [coeff_polyMapDeriv, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero D

private lemma polyMapDeriv_C {k E : Type*} [Field k] [Field E] [Algebra k E]
    (D : Derivation k E E) (a : E) :
    polyMapDeriv D (Polynomial.C a) = Polynomial.C (D a) := by
  rw [← Polynomial.monomial_zero_left, polyMapDeriv_monomial, Polynomial.monomial_zero_left]

private lemma polyMapDeriv_one {k E : Type*} [Field k] [Field E] [Algebra k E]
    (D : Derivation k E E) :
    polyMapDeriv D (1 : Polynomial E) = 0 := by
  rw [← Polynomial.C_1, polyMapDeriv_C, D.map_one_eq_zero, map_zero]

private lemma polyMapDeriv_mul {k E : Type*} [Field k] [Field E] [Algebra k E]
    (D : Derivation k E E) (p q : Polynomial E) :
    polyMapDeriv D (p * q) = p * polyMapDeriv D q + q * polyMapDeriv D p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_mul, polyMapDeriv_add, ih₁, ih₂, polyMapDeriv_add]; ring
  | monomial n a =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [mul_add, polyMapDeriv_add, ih₁, ih₂, polyMapDeriv_add]; ring
    | monomial m b =>
      rw [Polynomial.monomial_mul_monomial, polyMapDeriv_monomial, polyMapDeriv_monomial,
        polyMapDeriv_monomial, D.leibniz a b, smul_eq_mul, smul_eq_mul, map_add,
        Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial, add_comm m n]

private lemma natDegree_polyMapDeriv_lt {k E : Type*} [Field k] [Field E] [Algebra k E]
    (D : Derivation k E E) {p : Polynomial E} (hp : p.Monic) (hdeg : p.natDegree ≠ 0) :
    (polyMapDeriv D p).natDegree < p.natDegree := by
  by_cases h0 : polyMapDeriv D p = 0
  · rw [h0, Polynomial.natDegree_zero]
    exact Nat.pos_of_ne_zero hdeg
  · by_contra hle
    have hge : p.natDegree ≤ (polyMapDeriv D p).natDegree := Nat.le_of_not_lt hle
    have hlc_ne : (polyMapDeriv D p).coeff (polyMapDeriv D p).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr h0
    rw [coeff_polyMapDeriv] at hlc_ne
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq, show p.coeff p.natDegree = p.leadingCoeff from rfl, hp.leadingCoeff,
        D.map_one_eq_zero] at hlc_ne
      exact hlc_ne rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero] at hlc_ne
      exact hlc_ne rfl

/-- Given a finite extension `F / E` over a char-`0` field `k`, any `k`-derivation `D_E` on `E`
with `ker D_E = k` extends to a `k`-derivation `D` on `F` with `ker D = k` (assuming `k` is
algebraically closed). -/
private lemma exists_derivation_extension_of_finite
    {k E F : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field E] [Field F] [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    [FiniteDimensional E F]
    (D_E : Derivation k E E)
    (hker_E : ∀ x : E, D_E x = 0 → ∃ c : k, algebraMap k E c = x) :
    ∃ D : Derivation k F F,
      (∀ e : E, D (algebraMap E F e) = algebraMap E F (D_E e)) ∧
      (∀ x : F, D x = 0 → ∃ c : k, algebraMap k F c = x) := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : Algebra.IsIntegral E F := inferInstance
  have : Algebra.IsSeparable E F := inferInstance
  let pb : PowerBasis E F := Field.powerBasisOfFiniteOfSeparable E F
  let α : F := pb.gen
  let P : Polynomial E := minpoly E α
  have hα_int : IsIntegral E α := Algebra.IsIntegral.isIntegral α
  have hP_sep : P.Separable := Algebra.IsSeparable.isSeparable E α
  have hP_aeval : Polynomial.aeval α P = 0 := minpoly.aeval E α
  have hP'_ne : Polynomial.aeval α (Polynomial.derivative P) ≠ 0 :=
    hP_sep.aeval_derivative_ne_zero hP_aeval
  let v : F := -(Polynomial.aeval α (polyMapDeriv D_E P)) /
    Polynomial.aeval α (Polynomial.derivative P)
  let φ : Polynomial E → F := fun p =>
    Polynomial.aeval α (polyMapDeriv D_E p) + Polynomial.aeval α (Polynomial.derivative p) * v
  have hφ_add : ∀ p q, φ (p + q) = φ p + φ q := fun p q => by
    dsimp only [φ]
    rw [polyMapDeriv_add, Polynomial.derivative_add, map_add, map_add]
    ring
  have hφ_sub : ∀ p q, φ (p - q) = φ p - φ q := fun p q => by
    dsimp only [φ]
    rw [polyMapDeriv_sub, Polynomial.derivative_sub, map_sub, map_sub]
    ring
  have haeval_smul : ∀ (c : k) (p : Polynomial E),
      Polynomial.aeval α (c • p) = c • Polynomial.aeval α p := fun c p => by
    rw [← algebraMap_smul E c p, map_smul, algebraMap_smul]
  have hφ_smul : ∀ (c : k) (p : Polynomial E), φ (c • p) = c • φ p := fun c p => by
    dsimp only [φ]
    rw [polyMapDeriv_smul, Polynomial.derivative_smul, haeval_smul, haeval_smul, smul_add,
      smul_mul_assoc]
  have hφ_mul : ∀ p q, φ (p * q) = Polynomial.aeval α p * φ q + Polynomial.aeval α q * φ p :=
    fun p q => by
      dsimp only [φ]
      rw [polyMapDeriv_mul, Polynomial.derivative_mul, map_add, map_add, map_mul, map_mul,
        map_mul, map_mul]
      ring
  have hφ_C : ∀ e : E, φ (Polynomial.C e) = algebraMap E F (D_E e) := fun e => by
    dsimp only [φ]
    rw [polyMapDeriv_C, Polynomial.derivative_C, Polynomial.aeval_C, map_zero, zero_mul, add_zero]
  have hφ_P : φ P = 0 := by
    dsimp only [φ, v]
    field_simp [hP'_ne]
    ring
  have hsurj : Function.Surjective (Polynomial.aeval α : Polynomial E →ₐ[E] F) := by
    intro x
    have hmem : x ∈ Algebra.adjoin E ({α} : Set F) := by
      rw [pb.adjoin_gen_eq_top]
      exact Algebra.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    exact hmem
  let Dfun : F → F := fun x => φ (hsurj x).choose
  have hDfun_eq : ∀ p : Polynomial E, Dfun (Polynomial.aeval α p) = φ p := by
    intro p
    dsimp only [Dfun]
    set q := (hsurj (Polynomial.aeval α p)).choose
    have hqp : Polynomial.aeval α (q - p) = 0 := by
      rw [map_sub, (hsurj (Polynomial.aeval α p)).choose_spec, sub_self]
    obtain ⟨r, hr⟩ := minpoly.dvd E α hqp
    have h0 : φ (q - p) = 0 := by
      rw [hr, hφ_mul, hP_aeval, hφ_P, zero_mul, mul_zero, add_zero]
    rw [hφ_sub] at h0
    exact sub_eq_zero.mp h0
  let D : Derivation k F F :=
    { toLinearMap :=
        { toFun := Dfun
          map_add' := fun x y => by
            obtain ⟨p, rfl⟩ := hsurj x
            obtain ⟨q, rfl⟩ := hsurj y
            rw [← map_add, hDfun_eq, hDfun_eq, hDfun_eq, hφ_add]
          map_smul' := fun c x => by
            obtain ⟨p, rfl⟩ := hsurj x
            rw [← haeval_smul c p, hDfun_eq, hDfun_eq, hφ_smul]; rfl }
      map_one_eq_zero' := by
        change Dfun 1 = 0
        rw [← map_one (algebraMap E F), ← Polynomial.aeval_C (R := E) (x := α) (1 : E),
          hDfun_eq, hφ_C, D_E.map_one_eq_zero, map_zero]
      leibniz' := fun x y => by
        obtain ⟨p, rfl⟩ := hsurj x
        obtain ⟨q, rfl⟩ := hsurj y
        change Dfun (Polynomial.aeval α p * Polynomial.aeval α q) =
          Polynomial.aeval α p • Dfun (Polynomial.aeval α q) +
            Polynomial.aeval α q • Dfun (Polynomial.aeval α p)
        rw [← map_mul, hDfun_eq, hDfun_eq, hDfun_eq, hφ_mul, smul_eq_mul, smul_eq_mul] }
  have hD_alg : ∀ e : E, D (algebraMap E F e) = algebraMap E F (D_E e) := by
    intro e
    change Dfun (algebraMap E F e) = _
    rw [← Polynomial.aeval_C (R := E) (x := α) e, hDfun_eq, hφ_C]
  have hD_chain : ∀ (x : F) (p : Polynomial E),
      D (Polynomial.aeval x p) =
        Polynomial.aeval x (polyMapDeriv D_E p) +
          Polynomial.aeval x (Polynomial.derivative p) * D x := by
    intro x p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, D.map_add, ih₁, ih₂, polyMapDeriv_add, Polynomial.derivative_add,
        map_add, map_add]
      ring
    | monomial n e =>
      rw [Polynomial.aeval_monomial, D.leibniz, hD_alg, D.leibniz_pow,
        polyMapDeriv_monomial, Polynomial.derivative_monomial,
        Polynomial.aeval_monomial, Polynomial.aeval_monomial]
      simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
      ring
  refine ⟨D, hD_alg, ?_⟩
  intro x hDx
  let Q : Polynomial E := minpoly E x
  have hx_int : IsIntegral E x := Algebra.IsIntegral.isIntegral x
  have hQ_monic : Q.Monic := minpoly.monic hx_int
  have hQ_aeval : Polynomial.aeval x Q = 0 := minpoly.aeval E x
  have hQ_deg_ne : Q.natDegree ≠ 0 := by
    intro h0
    have hQC : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hQ1 : Q = 1 := by
      have hlc : Q.coeff 0 = 1 := by
        have := hQ_monic.leadingCoeff
        rwa [hQC, Polynomial.leadingCoeff_C] at this
      rw [hQC, hlc, map_one]
    rw [hQ1, map_one] at hQ_aeval
    exact one_ne_zero hQ_aeval
  have hR_aeval : Polynomial.aeval x (polyMapDeriv D_E Q) = 0 := by
    have h := hD_chain x Q
    rw [hQ_aeval, D.map_zero, hDx, mul_zero, add_zero] at h
    exact h.symm
  have hR_zero : polyMapDeriv D_E Q = 0 := by
    by_contra hne
    set R := polyMapDeriv D_E Q
    have hR_deg_lt : R.natDegree < Q.natDegree := natDegree_polyMapDeriv_lt D_E hQ_monic hQ_deg_ne
    have hR_lc_ne : R.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    let R' : Polynomial E := Polynomial.C R.leadingCoeff⁻¹ * R
    have hR'_monic : R'.Monic := by
      show R'.leadingCoeff = 1
      dsimp only [R']
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hR_lc_ne]
    have hR'_aeval : Polynomial.aeval x R' = 0 := by
      dsimp only [R']
      rw [map_mul, hR_aeval, mul_zero]
    have hR'_deg : R'.natDegree = R.natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero hR_lc_ne)
    exact not_lt_of_ge (minpoly.min E x hR'_monic hR'_aeval)
      (Polynomial.degree_lt_degree (hR'_deg.symm ▸ hR_deg_lt))
  have hcoeff_k : ∀ n : ℕ, ∃ c : k, algebraMap k E c = Q.coeff n := fun n =>
    hker_E (Q.coeff n) (by
      have := congrArg (fun p : Polynomial E => p.coeff n) hR_zero
      rwa [coeff_polyMapDeriv, Polynomial.coeff_zero] at this)
  choose c hc using hcoeff_k
  let Q₀ : Polynomial k := ∑ n ∈ Q.support, Polynomial.monomial n (c n)
  have hQ₀_map : Q₀.map (algebraMap k E) = Q := by
    classical
    apply Polynomial.ext; intro n
    rw [Polynomial.coeff_map]
    dsimp only [Q₀]
    rw [Polynomial.finsetSum_coeff]
    by_cases hn : n ∈ Q.support
    · rw [Finset.sum_eq_single n]
      · simp [hc n]
      · intro b _ hbn
        simp [Polynomial.coeff_monomial, hbn]
      · intro h
        exact absurd hn h
    · rw [Finset.sum_eq_zero]
      · rw [map_zero, Polynomial.notMem_support_iff.mp hn]
      · intro b hb
        simp [Polynomial.coeff_monomial, show b ≠ n from fun h => hn (h ▸ hb)]
  have hQ₀_monic : Q₀.Monic := by
    show Q₀.leadingCoeff = 1
    apply (algebraMap k E).injective
    rw [map_one, ← Polynomial.leadingCoeff_map_of_injective (algebraMap k E).injective,
      hQ₀_map, hQ_monic.leadingCoeff]
  have hQ₀_aeval : Polynomial.aeval x Q₀ = 0 := by
    have hcomp : Polynomial.aeval x (Q₀.map (algebraMap k E)) = Polynomial.aeval x Q₀ := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
      congr 1
      exact (IsScalarTower.algebraMap_eq k E F).symm
    rw [← hcomp, hQ₀_map, hQ_aeval]
  have hx_int_k : IsIntegral k x := ⟨Q₀, hQ₀_monic, hQ₀_aeval⟩
  have hdeg1 : (minpoly k x).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx_int_k)
  have hlc1 : (minpoly k x).leadingCoeff = 1 := minpoly.monic hx_int_k
  have haev : Polynomial.aeval x (minpoly k x) = 0 := minpoly.aeval k x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one hdeg1, hlc1, Polynomial.C_1, one_mul,
    map_add, Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at haev
  exact ⟨-(minpoly k x).coeff 0, by rw [map_neg]; exact haev.symm⟩

end DerivationExtension

/-! ## 5. Bounded-Degree & Homogeneous Fiber Finiteness and Sharp `ℂ` Boundary -/

section FiberFiniteness

private def boundedExpEmbed (σ : Type*) [Fintype σ] (d : ℕ) :
    {e : σ → ℕ // ∑ i : σ, e i ≤ d} ↪ (σ → Fin (d + 1)) where
  toFun e i := ⟨e.1 i, Nat.lt_succ_of_le <|
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans e.2⟩
  inj' _ _ h := Subtype.ext <| funext fun i => congrArg Fin.val (congrFun h i)

private lemma finsupp_sum_eq_sum_univ {σ : Type*} [Fintype σ] (m : σ →₀ ℕ) :
    (m.sum fun _ v => v) = ∑ i : σ, m i := by
  rw [Finsupp.sum_fintype m (fun _ v => v) (fun _ => rfl)]

private lemma isField_mvPolynomial_fin_zero (k : Type*) [Field k] :
    IsField (MvPolynomial (Fin 0) k) := by
  let e : MvPolynomial (Fin 0) k ≃+* k := MvPolynomial.isEmptyRingEquiv k (Fin 0)
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx => ?_⟩
  have he : e x ≠ 0 := fun h => hx (e.injective (by rwa [map_zero]))
  refine ⟨e.symm (e x)⁻¹, e.injective ?_⟩
  rw [map_mul, map_one, e.apply_symm_apply, mul_inv_cancel₀ he]

private lemma not_isField_quotient_of_not_isMaximal {R : Type*} [CommRing R]
    {P : Ideal R} (hP : ¬ P.IsMaximal) (hPprime : P.IsPrime) :
    ¬ IsField (R ⧸ P) := by
  intro hf
  apply hP
  refine ⟨hPprime.ne_top, fun J hPJ => ?_⟩
  have hex : ∃ x ∈ J, x ∉ P := SetLike.exists_of_lt hPJ
  obtain ⟨x, hxJ, hxP⟩ := hex
  have hx0 : Ideal.Quotient.mk P x ≠ 0 := fun h => hxP (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨ybar, hybar⟩ := hf.mul_inv_cancel hx0
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective ybar
  have hsub : 1 - x * y ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hybar, sub_self]
  have h1 : (1 : R) ∈ J := by
    have : 1 = (1 - x * y) + x * y := by ring
    rw [this]
    exact J.add_mem (hPJ.le hsub) (J.mul_mem_right y hxJ)
  exact (Ideal.eq_top_iff_one J).mpr h1

private lemma exists_derivation_of_not_krullDimLE_zero.{u, v}
    {k : Type u} {A : Type v} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (hdim : ¬ Ring.KrullDimLE 0 A) :
    ∃ (F : Type v) (_ : Field F) (_ : Algebra k F)
      (π : A →ₐ[k] F) (D : Derivation k F F),
      (∀ x : F, D x = 0 → ∃ c : k, algebraMap k F c = x) ∧
      (∃ a : A, D (π a) ≠ 0) := by
  classical
  rw [Ring.krullDimLE_zero_iff] at hdim
  push Not at hdim
  obtain ⟨P, hPprime, hPnotmax⟩ := hdim
  let B := A ⧸ P
  let qB : A →ₐ[k] B := Ideal.Quotient.mkₐ k P
  have : IsDomain B := Ideal.Quotient.isDomain P
  have : Algebra.FiniteType k B := Algebra.FiniteType.of_surjective qB (Ideal.Quotient.mkₐ_surjective k P)
  have hB_not_field : ¬ IsField B := not_isField_quotient_of_not_isMaximal hPnotmax hPprime
  obtain ⟨s, g, hg_inj, hg_fin⟩ := exists_finite_inj_algHom_of_fg k B
  have hs_pos : 0 < s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    subst hs0
    let : Algebra (MvPolynomial (Fin 0) k) B := g.toRingHom.toAlgebra
    have : Module.Finite (MvPolynomial (Fin 0) k) B := hg_fin
    have : Algebra.IsIntegral (MvPolynomial (Fin 0) k) B := inferInstance
    exact hB_not_field
      (isField_of_isIntegral_of_isField' (isField_mvPolynomial_fin_zero k))
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs_pos)
  let ψ : Fin (r + 1) → Polynomial k := fun i => if i = 0 then Polynomial.X else 0
  let evP : MvPolynomial (Fin (r + 1)) k →ₐ[k] Polynomial k := MvPolynomial.aeval ψ
  have hevP_surj : Function.Surjective evP := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      exact ⟨MvPolynomial.C a, by simp [evP, Polynomial.algebraMap_eq]⟩
    | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨u₁, hu₁⟩ := ih₁
      obtain ⟨u₂, hu₂⟩ := ih₂
      exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂]⟩
    | monomial n a ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨u * MvPolynomial.X 0, ?_⟩
      rw [map_mul, hu]
      simp [evP, ψ, pow_succ, mul_assoc]
  let J₀ : Ideal (MvPolynomial (Fin (r + 1)) k) := RingHom.ker evP.toRingHom
  have : J₀.IsPrime := RingHom.ker_isPrime evP.toRingHom
  have hQ'_ex : ∃ Q' : Ideal B, Q'.IsPrime ∧ Q'.comap g.toRingHom = J₀ := by
    let : Algebra (MvPolynomial (Fin (r + 1)) k) B := g.toRingHom.toAlgebra
    have : Module.Finite (MvPolynomial (Fin (r + 1)) k) B := hg_fin
    have : Algebra.IsIntegral (MvPolynomial (Fin (r + 1)) k) B := inferInstance
    have hker_le : RingHom.ker (algebraMap (MvPolynomial (Fin (r + 1)) k) B) ≤ J₀ := by
      change RingHom.ker g.toRingHom ≤ J₀
      rw [(RingHom.injective_iff_ker_eq_bot g.toRingHom).mp hg_inj]
      exact bot_le
    obtain ⟨Q', hQ'_prime, hQ'_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (R := MvPolynomial (Fin (r + 1)) k) (S := B)
        J₀ hker_le
    exact ⟨Q', hQ'_prime, hQ'_over⟩
  obtain ⟨Q', hQ'_prime, hQ'_over⟩ := hQ'_ex
  let C := B ⧸ Q'
  let qC : B →ₐ[k] C := Ideal.Quotient.mkₐ k Q'
  have : IsDomain C := Ideal.Quotient.isDomain Q'
  have hJ₀_kill : ∀ p ∈ J₀, (qC.comp g) p = 0 := by
    intro p hp
    have hmem : g p ∈ Q' := by
      rw [← hQ'_over] at hp
      exact hp
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  let ιC : Polynomial k →ₐ[k] C :=
    (Ideal.Quotient.liftₐ J₀ (qC.comp g) hJ₀_kill).comp
      (Ideal.quotientKerAlgEquivOfSurjective hevP_surj).symm.toAlgHom
  have hιC_comp : ∀ p : MvPolynomial (Fin (r + 1)) k, ιC (evP p) = qC (g p) := by
    intro p
    have hsymm : (Ideal.quotientKerAlgEquivOfSurjective hevP_surj).symm (evP p) =
        Ideal.Quotient.mk J₀ p := by
      apply (Ideal.quotientKerAlgEquivOfSurjective hevP_surj).injective
      rw [AlgEquiv.apply_symm_apply]
      exact (Ideal.quotientKerAlgEquivOfSurjective_mk hevP_surj p).symm
    change Ideal.Quotient.liftₐ J₀ (qC.comp g) hJ₀_kill
      ((Ideal.quotientKerAlgEquivOfSurjective hevP_surj).symm (evP p)) = qC (g p)
    rw [hsymm]
    exact Ideal.Quotient.lift_mk J₀ (qC.comp g).toRingHom hJ₀_kill
  have hιC_X : ιC Polynomial.X = qC (g (MvPolynomial.X 0)) := by
    have := hιC_comp (MvPolynomial.X 0)
    simpa [evP, ψ] using this
  have hιC_inj : Function.Injective ιC := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    obtain ⟨p, rfl⟩ := hevP_surj f
    rw [hιC_comp] at hf
    have hgp : g p ∈ Q' := Ideal.Quotient.eq_zero_iff_mem.mp hf
    have hmem : p ∈ Q'.comap g.toRingHom := Ideal.mem_comap.mpr hgp
    rw [hQ'_over] at hmem
    exact hmem
  let : Algebra (Polynomial k) C := ιC.toRingHom.toAlgebra
  have : IsScalarTower k (Polynomial k) C :=
    IsScalarTower.of_algebraMap_eq fun c => (ιC.commutes c).symm
  have : FaithfulSMul (Polynomial k) C :=
    (faithfulSMul_iff_algebraMap_injective (Polynomial k) C).mpr hιC_inj
  have : Module.IsTorsionFree (Polynomial k) C :=
    (Module.isTorsionFree_iff_faithfulSMul (R := Polynomial k) (A := C)).mpr inferInstance
  have : Module.Finite (Polynomial k) C := by
    let : Algebra (MvPolynomial (Fin (r + 1)) k) B := g.toRingHom.toAlgebra
    have : Module.Finite (MvPolynomial (Fin (r + 1)) k) B := hg_fin
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := MvPolynomial (Fin (r + 1)) k) (M := B)
    refine Module.Finite.of_fg_top ⟨S.image qC, ?_⟩
    rw [eq_top_iff]
    intro c _
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k Q' c
    have hb_mem : b ∈ Submodule.span (MvPolynomial (Fin (r + 1)) k) (S : Set B) := by
      rw [hS]
      trivial
    refine Submodule.span_induction (p := fun x _ =>
        qC x ∈ Submodule.span (Polynomial k) (↑(S.image qC) : Set C))
      ?_ ?_ ?_ ?_ hb_mem
    · intro x hx
      refine Submodule.subset_span ?_
      rw [Finset.coe_image]
      exact ⟨x, hx, rfl⟩
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro p x _ hx
      have hsmul : qC (g p * x) = (evP p) • qC x := by
        rw [map_mul, ← hιC_comp p]
        rfl
      change qC (g p * x) ∈ _
      rw [hsmul]
      exact Submodule.smul_mem _ _ hx
  let E := FractionRing (Polynomial k)
  let F := FractionRing C
  have : IsScalarTower k C F :=
    OreLocalization.instIsScalarTower (R := k) (R' := C) (M := C) (X := C)
  have : IsScalarTower (Polynomial k) C F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra E F := FractionRing.liftAlgebra (Polynomial k) F
  have : IsScalarTower (Polynomial k) E F := FractionRing.isScalarTower_liftAlgebra (Polynomial k) F
  have : IsScalarTower k (Polynomial k) F :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (congrArg (algebraMap C F) (ιC.commutes a)).symm
  have : IsScalarTower k E F := inferInstance
  have : FiniteDimensional E F := inferInstance
  obtain ⟨D, hD_alg, hD_ker⟩ :=
    exists_derivation_extension_of_finite (k := k) (E := E) (F := F)
      (ratFuncDeriv k) ratFuncDeriv_ker
  let π : A →ₐ[k] F := (IsScalarTower.toAlgHom k C F).comp (qC.comp qB)
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mkₐ_surjective k P (g (MvPolynomial.X 0))
  refine ⟨F, inferInstance, inferInstance, π, D, hD_ker, a₀, ?_⟩
  have hπa₀ : π a₀ = algebraMap E F (algebraMap (Polynomial k) E Polynomial.X) := by
    change algebraMap C F (qC (qB a₀)) = _
    rw [ha₀, ← hιC_X]
    change algebraMap C F (algebraMap (Polynomial k) C Polynomial.X) = _
    rw [← IsScalarTower.algebraMap_apply (Polynomial k) C F,
      IsScalarTower.algebraMap_apply (Polynomial k) E F]
  rw [hπa₀, hD_alg, ratFuncDeriv_algebraMap, Polynomial.derivative_X, map_one, map_one]
  exact one_ne_zero

private lemma map_weierstrassDiscriminant_mv {R S σ : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g : MvPolynomial σ R) :
    MvPolynomial.map φ (weierstrassDiscriminant f g) =
      weierstrassDiscriminant (MvPolynomial.map φ f) (MvPolynomial.map φ g) :=
  map_weierstrassDiscriminant (MvPolynomial.map φ) f g

/-- **Unconditional char-`0` bounded-degree fiber finiteness** (covering affine bases `𝔸^m`
over any algebraically closed field `k` of characteristic `0`): if `Δ₀ ≠ 0` is not of the form
`C lam * h ^ 6`, then the set of pairs `(f, g)` of bounded total degree with
`weierstrassDiscriminant f g = Δ₀` is finite (even before quotienting by `𝔾_m`). -/
theorem scalarDisc_bounded_fiber_finite
    {k σ : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Fintype σ]
    (df dg : ℕ) (Δ₀ : MvPolynomial σ k) (hΔ₀ : Δ₀ ≠ 0)
    (hnot : ∀ (lam : k) (h : MvPolynomial σ k), Δ₀ ≠ MvPolynomial.C lam * h ^ 6) :
    Set.Finite {p : MvPolynomial σ k × MvPolynomial σ k |
      p.1.totalDegree ≤ df ∧ p.2.totalDegree ≤ dg ∧
      weierstrassDiscriminant p.1 p.2 = Δ₀} := by
  classical
  let ιf := {e : σ → ℕ // ∑ i : σ, e i ≤ df}
  let ιg := {e : σ → ℕ // ∑ i : σ, e i ≤ dg}
  have : Finite ιf := Finite.of_injective _ (boundedExpEmbed σ df).injective
  have : Finite ιg := Finite.of_injective _ (boundedExpEmbed σ dg).injective
  let : Fintype ιf := Fintype.ofFinite ιf
  let : Fintype ιg := Fintype.ofFinite ιg
  let ι := ιf ⊕ ιg
  let R := MvPolynomial ι k
  let toMon : (σ → ℕ) → (σ →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  have htoMon_sum : ∀ e : σ → ℕ, ((toMon e).sum fun _ v => v) = ∑ i : σ, e i := by
    intro e
    rw [finsupp_sum_eq_sum_univ]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply e) i
  let f_univ : MvPolynomial σ R :=
    ∑ a : ιf, MvPolynomial.monomial (toMon a.1) (MvPolynomial.X (Sum.inl a))
  let g_univ : MvPolynomial σ R :=
    ∑ b : ιg, MvPolynomial.monomial (toMon b.1) (MvPolynomial.X (Sum.inr b))
  let Δ_univ : MvPolynomial σ R :=
    weierstrassDiscriminant f_univ g_univ - MvPolynomial.map (algebraMap k R) Δ₀
  let I : Ideal R := Ideal.span (Set.range fun m : σ →₀ ℕ => Δ_univ.coeff m)
  let A := R ⧸ I
  let qA : R →ₐ[k] A := Ideal.Quotient.mkₐ k I
  have : Algebra.FiniteType k A :=
    Algebra.FiniteType.of_surjective qA (Ideal.Quotient.mkₐ_surjective k I)
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hdim0 : Ring.KrullDimLE 0 A := by
    by_contra hnot0
    obtain ⟨F, hFfield, hFalg, π, D, hker, a₀, hDa₀⟩ :=
      exists_derivation_of_not_krullDimLE_zero (k := k) (A := A) hnot0
    let φ : R →ₐ[k] F := π.comp qA
    let fF : MvPolynomial σ F := MvPolynomial.map φ.toRingHom f_univ
    let gF : MvPolynomial σ F := MvPolynomial.map φ.toRingHom g_univ
    have hdiscF : weierstrassDiscriminant fF gF = MvPolynomial.map (algebraMap k F) Δ₀ := by
      have hΔ0_kill : MvPolynomial.map qA.toRingHom Δ_univ = 0 := by
        ext m
        rw [MvPolynomial.coeff_map, coeff_zero_mv]
        change Ideal.Quotient.mk I (Δ_univ.coeff m) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨m, rfl⟩)
      have hsub : weierstrassDiscriminant fF gF - MvPolynomial.map (algebraMap k F) Δ₀ = 0 := by
        have hmap_comp : MvPolynomial.map (algebraMap k F) Δ₀ =
            MvPolynomial.map φ.toRingHom (MvPolynomial.map (algebraMap k R) Δ₀) := by
          rw [MvPolynomial.map_map]
          exact congrArg (fun f : k →+* F => MvPolynomial.map f Δ₀) φ.comp_algebraMap.symm
        rw [hmap_comp, ← map_weierstrassDiscriminant_mv φ.toRingHom f_univ g_univ, ← map_sub]
        change MvPolynomial.map (π.toRingHom.comp qA.toRingHom) Δ_univ = 0
        rw [← MvPolynomial.map_map, hΔ0_kill, map_zero]
      exact sub_eq_zero.mp hsub
    have hnonconst : mvDeriv D fF ≠ 0 ∨ mvDeriv D gF ≠ 0 := by
      by_contra hboth
      push Not at hboth
      obtain ⟨hDf, hDg⟩ := hboth
      obtain ⟨p, hp⟩ := Ideal.Quotient.mkₐ_surjective k I a₀
      have hkill_gen : ∀ i : ι, D (φ (MvPolynomial.X i)) = 0 := by
        intro i
        cases i with
        | inl a =>
          have hc := (mvDeriv_eq_zero_iff D fF).mp hDf (toMon a.1)
          have hcoeff : fF.coeff (toMon a.1) = φ (MvPolynomial.X (Sum.inl a)) := by
            dsimp only [fF, f_univ]
            rw [map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single a]
            · simp [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial]
            · intro b _ hba
              have hne : toMon b.1 ≠ toMon a.1 :=
                fun h => hba (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h))
              simp [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, hne]
            · intro h
              exact absurd (Finset.mem_univ a) h
          rwa [hcoeff] at hc
        | inr b =>
          have hc := (mvDeriv_eq_zero_iff D gF).mp hDg (toMon b.1)
          have hcoeff : gF.coeff (toMon b.1) = φ (MvPolynomial.X (Sum.inr b)) := by
            dsimp only [gF, g_univ]
            rw [map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single b]
            · simp [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial]
            · intro c _ hcb
              have hne : toMon c.1 ≠ toMon b.1 :=
                fun h => hcb (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h))
              simp [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, hne]
            · intro h
              exact absurd (Finset.mem_univ b) h
          rwa [hcoeff] at hc
      have hkill_all : ∀ q : R, D (φ q) = 0 := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c =>
          rw [← MvPolynomial.algebraMap_eq, φ.commutes c]
          exact D.map_algebraMap c
        | add q₁ q₂ ih₁ ih₂ =>
          rw [map_add, D.map_add, ih₁, ih₂, add_zero]
        | mul_X q i ih =>
          rw [map_mul, D.leibniz, ih, hkill_gen i, smul_zero, smul_zero, add_zero]
      have h0 : D (π a₀) = 0 := by
        rw [← hp]
        exact hkill_all p
      exact hDa₀ h0
    obtain ⟨lam, h, _, hΔ_eq⟩ :=
      scalarDisc_derivation_converse D hker Δ₀ hΔ₀ fF gF hdiscF hnonconst
    exact hnot lam h hΔ_eq
  have : IsArtinianRing A := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have : Finite (PrimeSpectrum A) := inferInstance
  let toSpec : (A →ₐ[k] k) → PrimeSpectrum A :=
    fun φ => ⟨RingHom.ker φ.toRingHom, RingHom.ker_isPrime φ.toRingHom⟩
  have htoSpec_inj : Function.Injective toSpec := by
    intro φ₁ φ₂ h
    have hker_eq : RingHom.ker φ₁.toRingHom = RingHom.ker φ₂.toRingHom :=
      congrArg PrimeSpectrum.asIdeal h
    ext a
    have hmem : a - algebraMap k A (φ₁ a) ∈ RingHom.ker φ₁.toRingHom := by
      show φ₁ (a - algebraMap k A (φ₁ a)) = 0
      rw [map_sub, φ₁.commutes]
      exact sub_self (φ₁ a)
    rw [hker_eq] at hmem
    have h0 : φ₂ (a - algebraMap k A (φ₁ a)) = 0 := hmem
    rw [map_sub, φ₂.commutes] at h0
    exact (sub_eq_zero.mp h0).symm
  have : Finite (A →ₐ[k] k) := Finite.of_injective toSpec htoSpec_inj
  let S := {p : MvPolynomial σ k × MvPolynomial σ k |
    p.1.totalDegree ≤ df ∧ p.2.totalDegree ≤ dg ∧
    weierstrassDiscriminant p.1 p.2 = Δ₀}
  have hmk_ev : ∀ p ∈ S, ∃ φ : A →ₐ[k] k,
      MvPolynomial.map (φ.comp qA).toRingHom f_univ = p.1 ∧
      MvPolynomial.map (φ.comp qA).toRingHom g_univ = p.2 := by
    rintro ⟨f, g⟩ ⟨hdf, hdg, hdisc⟩
    dsimp only at hdf hdg hdisc
    let ev : R →ₐ[k] k :=
      MvPolynomial.aeval (Sum.elim (fun a : ιf => f.coeff (toMon a.1))
        (fun b : ιg => g.coeff (toMon b.1)))
    have hf_ev : MvPolynomial.map ev.toRingHom f_univ = f := by
      ext m
      dsimp only [f_univ]
      rw [map_sum, MvPolynomial.coeff_sum]
      by_cases hm : ∑ i : σ, m i ≤ df
      · let a : ιf := ⟨fun i => m i, hm⟩
        have hma : toMon a.1 = m := Finsupp.equivFunOnFinite.symm_apply_apply m
        rw [Finset.sum_eq_single a]
        · simp only [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, hma, ite_true]
          exact (MvPolynomial.aeval_X
            (Sum.elim (fun a : ιf => f.coeff (toMon a.1)) (fun b : ιg => g.coeff (toMon b.1)))
            (Sum.inl a)).trans (congrArg f.coeff hma)
        · intro b _ hba
          have hne : toMon b.1 ≠ m := fun h =>
            hba (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective (h.trans hma.symm)))
          simp [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, hne]
        · intro h
          exact absurd (Finset.mem_univ a) h
      · rw [Finset.sum_eq_zero]
        · have hlt : f.totalDegree < ∑ i ∈ m.support, m i := by
            have hsum_eq : ∑ i ∈ m.support, m i = ∑ i : σ, m i :=
              Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
                Finsupp.notMem_support_iff.mp hi
            omega
          exact (MvPolynomial.coeff_eq_zero_of_totalDegree_lt hlt).symm
        · intro b _
          have hne : toMon b.1 ≠ m := fun h => by
            have := htoMon_sum b.1
            rw [h, finsupp_sum_eq_sum_univ] at this
            exact hm (this ▸ b.2)
          simp [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, hne]
    have hg_ev : MvPolynomial.map ev.toRingHom g_univ = g := by
      ext m
      dsimp only [g_univ]
      rw [map_sum, MvPolynomial.coeff_sum]
      by_cases hm : ∑ i : σ, m i ≤ dg
      · let b : ιg := ⟨fun i => m i, hm⟩
        have hmb : toMon b.1 = m := Finsupp.equivFunOnFinite.symm_apply_apply m
        rw [Finset.sum_eq_single b]
        · simp only [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, hmb, ite_true]
          exact (MvPolynomial.aeval_X
            (Sum.elim (fun a : ιf => f.coeff (toMon a.1)) (fun b : ιg => g.coeff (toMon b.1)))
            (Sum.inr b)).trans (congrArg g.coeff hmb)
        · intro c _ hcb
          have hne : toMon c.1 ≠ m := fun h =>
            hcb (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective (h.trans hmb.symm)))
          simp [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, hne]
        · intro h
          exact absurd (Finset.mem_univ b) h
      · rw [Finset.sum_eq_zero]
        · have hlt : g.totalDegree < ∑ i ∈ m.support, m i := by
            have hsum_eq : ∑ i ∈ m.support, m i = ∑ i : σ, m i :=
              Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
                Finsupp.notMem_support_iff.mp hi
            omega
          exact (MvPolynomial.coeff_eq_zero_of_totalDegree_lt hlt).symm
        · intro c _
          have hne : toMon c.1 ≠ m := fun h => by
            have := htoMon_sum c.1
            rw [h, finsupp_sum_eq_sum_univ] at this
            exact hm (this ▸ c.2)
          simp [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, hne]
    have hΔ_ev : MvPolynomial.map ev.toRingHom Δ_univ = 0 := by
      dsimp only [Δ_univ]
      rw [map_sub, map_weierstrassDiscriminant_mv ev.toRingHom f_univ g_univ, hf_ev, hg_ev, hdisc,
        MvPolynomial.map_map, show ev.toRingHom.comp (algebraMap k R) = RingHom.id k from ev.comp_algebraMap,
        MvPolynomial.map_id, sub_self]
    have hI_kill : ∀ r ∈ I, ev r = 0 := by
      intro r hr
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
      · rintro _ ⟨m, rfl⟩
        have := congrArg (fun q : MvPolynomial σ k => q.coeff m) hΔ_ev
        rwa [MvPolynomial.coeff_map, coeff_zero_mv] at this
      · exact map_zero ev
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro x y _ hy; rw [smul_eq_mul, map_mul, hy, mul_zero]
    let φ : A →ₐ[k] k := Ideal.Quotient.liftₐ I ev hI_kill
    have hcomp : φ.comp qA = ev := Ideal.Quotient.liftₐ_comp I ev hI_kill
    exact ⟨φ, by rw [hcomp, hf_ev], by rw [hcomp, hg_ev]⟩
  let toPt : S → (A →ₐ[k] k) := fun p => (hmk_ev p.1 p.2).choose
  have htoPt_inj : Function.Injective toPt := by
    intro p₁ p₂ h
    obtain ⟨hf₁, hg₁⟩ := (hmk_ev p₁.1 p₁.2).choose_spec
    obtain ⟨hf₂, hg₂⟩ := (hmk_ev p₂.1 p₂.2).choose_spec
    have heq : (hmk_ev p₁.1 p₁.2).choose = (hmk_ev p₂.1 p₂.2).choose := h
    rw [heq] at hf₁ hg₁
    exact Subtype.ext (Prod.ext (hf₁.symm.trans hf₂) (hg₁.symm.trans hg₂))
  exact Set.finite_coe_iff.mp (Finite.of_injective toPt htoPt_inj)

/-- **Homogeneous fixed-discriminant fiber finiteness** (covering projective bases `ℙ^m` over
any algebraically closed field `k` of characteristic `0`). -/
theorem scalarDisc_homogeneous_fiber_finite
    {k σ : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Fintype σ]
    (n : ℕ) (Δ₀ : MvPolynomial σ k) (hΔ₀ : Δ₀ ≠ 0)
    (hnot : ∀ (lam : k) (h : MvPolynomial σ k), Δ₀ ≠ MvPolynomial.C lam * h ^ 6) :
    Set.Finite {p : MvPolynomial σ k × MvPolynomial σ k |
      p.1.IsHomogeneous (4 * n) ∧ p.2.IsHomogeneous (6 * n) ∧
      weierstrassDiscriminant p.1 p.2 = Δ₀} :=
  (scalarDisc_bounded_fiber_finite (4 * n) (6 * n) Δ₀ hΔ₀ hnot).subset fun _ hp =>
    ⟨hp.1.totalDegree_le, hp.2.1.totalDegree_le, hp.2.2⟩

/-- Refined homogeneous finiteness assuming `Δ₀` is homogeneous of degree `12 * n` and not of
the form `C lam * h ^ 6` for homogeneous `h` of degree `2 * n`. -/
theorem scalarDisc_homogeneous_fiber_finite_of_not_sixth_power
    {k σ : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Fintype σ]
    (n : ℕ) (Δ₀ : MvPolynomial σ k) (hΔ₀ : Δ₀ ≠ 0) (hΔhom : Δ₀.IsHomogeneous (12 * n))
    (hnot : ∀ (lam : k) (h : MvPolynomial σ k),
      h.IsHomogeneous (2 * n) → Δ₀ ≠ MvPolynomial.C lam * h ^ 6) :
    Set.Finite {p : MvPolynomial σ k × MvPolynomial σ k |
      p.1.IsHomogeneous (4 * n) ∧ p.2.IsHomogeneous (6 * n) ∧
      weierstrassDiscriminant p.1 p.2 = Δ₀} := by
  refine scalarDisc_homogeneous_fiber_finite n Δ₀ hΔ₀ fun lam h heq => ?_
  have hlam : lam ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at heq
    exact hΔ₀ heq
  have hΔ' : Δ₀.IsHomogeneous (6 * (2 * n)) := by
    rwa [show 6 * (2 * n) = 12 * n by ring]
  exact hnot lam h (isHomogeneous_of_eq_C_mul_pow_six hlam hΔ' heq) heq

/-- **Multivariate `I₀*` infinite family over `ℂ`**: whenever `Δ₀ = C lam * h ^ 6` with
`lam ≠ 0` and `h ≠ 0`, there exist infinitely many pairs `(f_m, g_m)` over `MvPolynomial σ ℂ`
sharing discriminant `Δ₀` and pairwise non-isomorphic modulo weighted `ℂˣ`-scaling `(α⁴ f, α⁶ g)`. -/
theorem scalarDisc_i0star_infinite_mvpoly_complex
    {σ : Type*} (Δ₀ h : MvPolynomial σ ℂ) (lam : ℂ)
    (hlam : lam ≠ 0) (hh : h ≠ 0) (hΔ : Δ₀ = MvPolynomial.C lam * h ^ 6) :
    ∃ (h' : MvPolynomial σ ℂ) (u v : ℕ → ℂ),
      h' ≠ 0 ∧
      (∀ d : ℕ, h.IsHomogeneous d → h'.IsHomogeneous d) ∧
      h'.totalDegree = h.totalDegree ∧
      (∀ m, weierstrassDiscriminant (MvPolynomial.C (u m) * h' ^ 2)
        (MvPolynomial.C (v m) * h' ^ 3) = Δ₀) ∧
      (∀ m₁ m₂, m₁ ≠ m₂ → ∀ α : ℂ,
        ¬ (MvPolynomial.C (u m₁) * h' ^ 2 =
            MvPolynomial.C (α ^ 4) * (MvPolynomial.C (u m₂) * h' ^ 2) ∧
          MvPolynomial.C (v m₁) * h' ^ 3 =
            MvPolynomial.C (α ^ 6) * (MvPolynomial.C (v m₂) * h' ^ 3))) := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq lam (by decide : 0 < 6)
  have hc_ne : c ≠ 0 := fun h0 => hlam (by rw [← hc, h0, zero_pow (by decide : 6 ≠ 0)])
  let h' : MvPolynomial σ ℂ := MvPolynomial.C c * h
  have hh'_ne : h' ≠ 0 := mul_ne_zero (C_ne_zero_of_ne_zero hc_ne) hh
  have hh'_pow6 : h' ^ 6 = Δ₀ := by
    rw [hΔ]
    dsimp only [h']
    rw [mul_pow, ← map_pow, hc]
  obtain ⟨u, v, huv, _, _, hnoniso⟩ := scalarDisc_i0star_infinite_family_complex 1 one_ne_zero
  refine ⟨h', u, v, hh'_ne, fun _ hd => hd.C_mul c, ?_, ?_, ?_⟩
  · dsimp only [h']
    rw [MvPolynomial.totalDegree_mul_of_isDomain (C_ne_zero_of_ne_zero hc_ne) hh,
      MvPolynomial.totalDegree_C, zero_add]
  · intro m
    rw [← hh'_pow6]
    exact scalarDisc_i0star_family_disc h' (MvPolynomial.C (u m)) (MvPolynomial.C (v m))
      (by
        have hm := congrArg (MvPolynomial.C (σ := σ)) (huv m)
        simpa only [map_add, map_mul, map_pow, map_ofNat, map_one] using hm)
  · intro m₁ m₂ hne α ⟨hf, hg⟩
    have hu : u m₁ = α ^ 4 * u m₂ := by
      have hc2 := mul_right_cancel₀ (pow_ne_zero 2 hh'_ne)
        (hf.trans (mul_assoc _ _ _).symm)
      rw [← map_mul] at hc2
      exact C_inj_mv hc2
    have hv : v m₁ = α ^ 6 * v m₂ := by
      have hc3 := mul_right_cancel₀ (pow_ne_zero 3 hh'_ne)
        (hg.trans (mul_assoc _ _ _).symm)
      rw [← map_mul] at hc3
      exact C_inj_mv hc3
    exact hnoniso m₁ m₂ hne α ⟨by simpa using hu, by simpa using hv⟩

/-- **Exact sharp `↔` boundary over `ℂ` for homogeneous Weierstrass models on `ℙ^m`**:
the fiber over a nonzero homogeneous `Δ₀` of degree `12 * n` is finite if and only if
`Δ₀` is not of the form `C lam * h ^ 6` for a homogeneous polynomial `h` of degree `2 * n`. -/
theorem scalarDisc_homogeneous_boundary_iff_complex
    {σ : Type*} [Fintype σ] (n : ℕ) (Δ₀ : MvPolynomial σ ℂ)
    (hΔ₀ : Δ₀ ≠ 0) (hΔhom : Δ₀.IsHomogeneous (12 * n)) :
    Set.Finite {p : MvPolynomial σ ℂ × MvPolynomial σ ℂ |
      p.1.IsHomogeneous (4 * n) ∧ p.2.IsHomogeneous (6 * n) ∧
      weierstrassDiscriminant p.1 p.2 = Δ₀} ↔
    ∀ (lam : ℂ) (h : MvPolynomial σ ℂ),
      h.IsHomogeneous (2 * n) → Δ₀ ≠ MvPolynomial.C lam * h ^ 6 := by
  constructor
  · intro hfin lam h hh_hom hΔ_eq
    have hlam : lam ≠ 0 := fun h0 => hΔ₀ (by rw [hΔ_eq, h0, map_zero, zero_mul])
    have hh_ne : h ≠ 0 := fun h0 => hΔ₀ (by rw [hΔ_eq, h0, zero_pow (by decide : 6 ≠ 0), mul_zero])
    obtain ⟨h', u, v, _, hh'_hom_fn, _, hdisc_m, hnoniso⟩ :=
      scalarDisc_i0star_infinite_mvpoly_complex Δ₀ h lam hlam hh_ne hΔ_eq
    have hh'_hom : h'.IsHomogeneous (2 * n) := hh'_hom_fn (2 * n) hh_hom
    let S := {p : MvPolynomial σ ℂ × MvPolynomial σ ℂ |
      p.1.IsHomogeneous (4 * n) ∧ p.2.IsHomogeneous (6 * n) ∧
      weierstrassDiscriminant p.1 p.2 = Δ₀}
    let emb : ℕ → S := fun m =>
      ⟨(MvPolynomial.C (u m) * h' ^ 2, MvPolynomial.C (v m) * h' ^ 3),
        ⟨by
          have := (hh'_hom.pow 2).C_mul (u m)
          rwa [show 2 * n * 2 = 4 * n by ring] at this,
         by
          have := (hh'_hom.pow 3).C_mul (v m)
          rwa [show 2 * n * 3 = 6 * n by ring] at this,
         hdisc_m m⟩⟩
    have hemb_inj : Function.Injective emb := by
      intro m₁ m₂ h
      by_contra hne
      have hp := congrArg Subtype.val h
      have hf : MvPolynomial.C (u m₁) * h' ^ 2 = MvPolynomial.C (u m₂) * h' ^ 2 :=
        congrArg Prod.fst hp
      have hg : MvPolynomial.C (v m₁) * h' ^ 3 = MvPolynomial.C (v m₂) * h' ^ 3 :=
        congrArg Prod.snd hp
      exact hnoniso m₁ m₂ hne 1 ⟨by simpa using hf, by simpa using hg⟩
    have : Finite S := hfin.to_subtype
    have : Finite ℕ := Finite.of_injective emb hemb_inj
    exact not_finite ℕ
  · exact scalarDisc_homogeneous_fiber_finite_of_not_sixth_power n Δ₀ hΔ₀ hΔhom

/-- **Exact sharp `↔` boundary over `ℂ` for bounded-degree Weierstrass models on `𝔸^m`**:
when `Δ₀.totalDegree ≤ 3 * df` and `Δ₀.totalDegree ≤ 2 * dg`, the fiber is finite if and only
if `Δ₀` is not of the form `C lam * h ^ 6`. -/
theorem scalarDisc_bounded_boundary_iff_complex
    {σ : Type*} [Fintype σ] (df dg : ℕ) (Δ₀ : MvPolynomial σ ℂ) (hΔ₀ : Δ₀ ≠ 0)
    (hdf : Δ₀.totalDegree ≤ 3 * df) (hdg : Δ₀.totalDegree ≤ 2 * dg) :
    Set.Finite {p : MvPolynomial σ ℂ × MvPolynomial σ ℂ |
      p.1.totalDegree ≤ df ∧ p.2.totalDegree ≤ dg ∧
      weierstrassDiscriminant p.1 p.2 = Δ₀} ↔
    ∀ (lam : ℂ) (h : MvPolynomial σ ℂ), Δ₀ ≠ MvPolynomial.C lam * h ^ 6 := by
  constructor
  · intro hfin lam h hΔ_eq
    have hlam : lam ≠ 0 := fun h0 => hΔ₀ (by rw [hΔ_eq, h0, map_zero, zero_mul])
    have hh_ne : h ≠ 0 := fun h0 => hΔ₀ (by rw [hΔ_eq, h0, zero_pow (by decide : 6 ≠ 0), mul_zero])
    have hdeg_Δ : Δ₀.totalDegree = 6 * h.totalDegree := by
      rw [hΔ_eq, MvPolynomial.totalDegree_mul_of_isDomain (C_ne_zero_of_ne_zero hlam)
        (pow_ne_zero 6 hh_ne), MvPolynomial.totalDegree_C, zero_add,
        totalDegree_pow_of_isDomain hh_ne 6]
    obtain ⟨h', u, v, hh'_ne, _, hdeg_h', hdisc_m, hnoniso⟩ :=
      scalarDisc_i0star_infinite_mvpoly_complex Δ₀ h lam hlam hh_ne hΔ_eq
    let S := {p : MvPolynomial σ ℂ × MvPolynomial σ ℂ |
      p.1.totalDegree ≤ df ∧ p.2.totalDegree ≤ dg ∧
      weierstrassDiscriminant p.1 p.2 = Δ₀}
    let emb : ℕ → S := fun m =>
      ⟨(MvPolynomial.C (u m) * h' ^ 2, MvPolynomial.C (v m) * h' ^ 3),
        ⟨by
          calc
            (MvPolynomial.C (u m) * h' ^ 2).totalDegree
                ≤ (MvPolynomial.C (u m)).totalDegree + (h' ^ 2).totalDegree :=
                  MvPolynomial.totalDegree_mul _ _
            _ = 2 * h.totalDegree := by
                  rw [MvPolynomial.totalDegree_C, zero_add, totalDegree_pow_of_isDomain hh'_ne 2,
                    hdeg_h']
            _ ≤ df := by omega,
         by
          calc
            (MvPolynomial.C (v m) * h' ^ 3).totalDegree
                ≤ (MvPolynomial.C (v m)).totalDegree + (h' ^ 3).totalDegree :=
                  MvPolynomial.totalDegree_mul _ _
            _ = 3 * h.totalDegree := by
                  rw [MvPolynomial.totalDegree_C, zero_add, totalDegree_pow_of_isDomain hh'_ne 3,
                    hdeg_h']
            _ ≤ dg := by omega,
         hdisc_m m⟩⟩
    have hemb_inj : Function.Injective emb := by
      intro m₁ m₂ h
      by_contra hne
      have hp := congrArg Subtype.val h
      have hf : MvPolynomial.C (u m₁) * h' ^ 2 = MvPolynomial.C (u m₂) * h' ^ 2 :=
        congrArg Prod.fst hp
      have hg : MvPolynomial.C (v m₁) * h' ^ 3 = MvPolynomial.C (v m₂) * h' ^ 3 :=
        congrArg Prod.snd hp
      exact hnoniso m₁ m₂ hne 1 ⟨by simpa using hf, by simpa using hg⟩
    have : Finite S := hfin.to_subtype
    have : Finite ℕ := Finite.of_injective emb hemb_inj
    exact not_finite ℕ
  · exact scalarDisc_bounded_fiber_finite df dg Δ₀ hΔ₀

/-- Exact scalar-discriminant boundary on `ℙ¹` (for elliptic K3, `n = 2`, `Δ₀ ∈ H⁰(ℙ¹, O(24))`). -/
theorem scalarDisc_P1_boundary_iff_complex (n : ℕ) (Δ₀ : MvPolynomial (Fin 2) ℂ)
    (hΔ₀ : Δ₀ ≠ 0) (hΔhom : Δ₀.IsHomogeneous (12 * n)) :
    Set.Finite {p : MvPolynomial (Fin 2) ℂ × MvPolynomial (Fin 2) ℂ |
      p.1.IsHomogeneous (4 * n) ∧ p.2.IsHomogeneous (6 * n) ∧
      weierstrassDiscriminant p.1 p.2 = Δ₀} ↔
    ∀ (lam : ℂ) (h : MvPolynomial (Fin 2) ℂ),
      h.IsHomogeneous (2 * n) → Δ₀ ≠ MvPolynomial.C lam * h ^ 6 :=
  scalarDisc_homogeneous_boundary_iff_complex n Δ₀ hΔ₀ hΔhom

/-- Exact scalar-discriminant boundary on `ℙ²` (for elliptic CY3, `n = 3`, `Δ₀ ∈ H⁰(ℙ², O(36))`). -/
theorem scalarDisc_P2_boundary_iff_complex (n : ℕ) (Δ₀ : MvPolynomial (Fin 3) ℂ)
    (hΔ₀ : Δ₀ ≠ 0) (hΔhom : Δ₀.IsHomogeneous (12 * n)) :
    Set.Finite {p : MvPolynomial (Fin 3) ℂ × MvPolynomial (Fin 3) ℂ |
      p.1.IsHomogeneous (4 * n) ∧ p.2.IsHomogeneous (6 * n) ∧
      weierstrassDiscriminant p.1 p.2 = Δ₀} ↔
    ∀ (lam : ℂ) (h : MvPolynomial (Fin 3) ℂ),
      h.IsHomogeneous (2 * n) → Δ₀ ≠ MvPolynomial.C lam * h ^ 6 :=
  scalarDisc_homogeneous_boundary_iff_complex n Δ₀ hΔ₀ hΔhom

end FiberFiniteness

end BirkarProblem6.StringTheory

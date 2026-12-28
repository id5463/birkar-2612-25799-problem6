import BirkarProblem6.StringTheory.WeierstrassLineBundles
import BirkarProblem6.StringTheory.WeierstrassSigmaH0Sheaf
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic

/-!
# Affine Weierstrass free basis, pole-order bound, and chart transition algebra

Pure commutative-algebra backbone for `WeierstrassPushforwardIso.lean` (T2-a):

* **Pole-order indexing** (`poleOrder`, `pushTwist`, `pushTwist_zero`):
  `Option ↥(Finset.Icc 2 d)` indexes `{0} ∪ [2, d]`, matching `weierstrassPushSheaf k d` at `n = 0`.
* **Monic-quadratic normal form** (`affWeierstrassPoly`, `affWeierstrassRing`,
  `affWeierstrass_eq_zero_iff`, `affWeierstrass_decompose`):
  Over any commutative ring `A`, `A[x, y]/(y² - x³ - f_A x - g_A)` is free of rank 2 over `A[x]`
  with basis `{1, y}` via `AdjoinRoot.powerBasis'`.
* **Localization equivalence** (`affChartAwayIso`):
  On chart `(i, 2)` of `weierstrassCY3`, localizing at any base polynomial `a ∈ k[s, t]` yields
  `affWeierstrassRing (Localization.Away a) f_A g_A`.
* **Exact pole-order bound** (`secLocalAway_pole_bound`, `secLocalAway_expand`):
  Using `secLocal_u_mem_nonZeroDivisors` and `secLocalSigmaHom` from `WeierstrassSchemeDemarkingModel`,
  both `u` and `v` are non-zero-divisors in `T_A`, and `u^d (P(x) + Q(x) y) ∈ T_A` forces
  `2 p ≤ d` for every nonzero coefficient of `P` and `2 q + 3 ≤ d` for every nonzero coefficient
  of `Q`. Hence `z` expands uniquely as an `A`-linear combination of the monomials
  `{x^p : 2p ≤ d} ∪ {x^q y : 2q + 3 ≤ d}` indexed by `Option ↥(Finset.Icc 2 d)`.
* **Exact transition identities** on `weierstrassGlueSpec`:
  `affCoordX_transition`, `affCoordY_transition`,
  `secToAff_coordX`, `secToAff_coordY`, `secToAff_baseIncl`, `secMonomial_eq_u_pow_mul_monomial`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MvPolynomial
open BirkarProblem6.StringTheory.WeierstrassScheme
open BirkarProblem6.StringTheory.WeierstrassLineBundles
open scoped BigOperators

namespace BirkarProblem6.StringTheory.WeierstrassPushforward

/-! ## 1. Pole-order indexing and monomials -/

/-- The pole order `j ∈ {0} ∪ [2, d]` indexed by `Option ↥(Finset.Icc 2 d)`. -/
def poleOrder {d : ℕ} : Option ↥(Finset.Icc 2 d) → ℕ
  | none => 0
  | some j => j.val

theorem poleOrder_zero_or_mem {d : ℕ} (o : Option ↥(Finset.Icc 2 d)) :
    poleOrder o = 0 ∨ (2 ≤ poleOrder o ∧ poleOrder o ≤ d) := by
  cases o with
  | none => exact Or.inl rfl
  | some j => exact Or.inr (Finset.mem_Icc.mp j.property)

theorem poleOrder_le {d : ℕ} (o : Option ↥(Finset.Icc 2 d)) : poleOrder o ≤ d := by
  rcases poleOrder_zero_or_mem o with h | ⟨_, h⟩
  · omega
  · exact h

theorem poleOrder_injective {d : ℕ} : Function.Injective (@poleOrder d) := by
  intro o₁ o₂ h
  cases o₁ <;> cases o₂
  · rfl
  · rename_i j; have hj := (Finset.mem_Icc.mp j.property).1; dsimp [poleOrder] at h; omega
  · rename_i j; have hj := (Finset.mem_Icc.mp j.property).1; dsimp [poleOrder] at h; omega
  · rename_i j₁ j₂; exact congrArg some (Subtype.ext h)

/-- Twist degree `n - 3j` of the `j`-th summand of `π_* 𝒪_X(dσ + nH)`. -/
def pushTwist (d : ℕ) (n : ℤ) (o : Option ↥(Finset.Icc 2 d)) : ℤ :=
  n - 3 * (poleOrder o : ℤ)

theorem pushTwist_zero (d : ℕ) (o : Option ↥(Finset.Icc 2 d)) :
    pushTwist d 0 o = match o with | none => 0 | some j => weierstrassPushTwist j.val := by
  cases o with
  | none => simp [pushTwist, poleOrder]
  | some j => simp [pushTwist, poleOrder, weierstrassPushTwist]

/-- Weierstrass affine monomial of pole order `j`: `x^p` for `j = 2p`, `x^q y` for `j = 2q + 3`. -/
def weierstrassMonomial {R : Type} [CommRing R] (x y : R) (j : ℕ) : R :=
  if j % 2 = 0 then x ^ (j / 2) else x ^ ((j - 3) / 2) * y

@[simp]
theorem weierstrassMonomial_zero {R : Type} [CommRing R] (x y : R) :
    weierstrassMonomial x y 0 = 1 := by simp [weierstrassMonomial]

theorem weierstrassMonomial_even {R : Type} [CommRing R] (x y : R) (p : ℕ) :
    weierstrassMonomial x y (2 * p) = x ^ p := by
  simp [weierstrassMonomial]

theorem weierstrassMonomial_odd {R : Type} [CommRing R] (x y : R) (q : ℕ) :
    weierstrassMonomial x y (2 * q + 3) = x ^ q * y := by
  have hmod : (2 * q + 3) % 2 = 1 := by omega
  simp [weierstrassMonomial, hmod]

theorem weierstrassMonomial_map {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (x y : R) (j : ℕ) :
    φ (weierstrassMonomial x y j) = weierstrassMonomial (φ x) (φ y) j := by
  unfold weierstrassMonomial; split_ifs <;> simp [map_mul, map_pow]

/-- Scaling law for `weierstrassMonomial` when `x` scales by `b^6` and `y` scales by `b^9`. -/
theorem weierstrassMonomial_scale {R : Type} [CommRing R] (b x y : R) {j : ℕ}
    (hj : j = 0 ∨ 2 ≤ j) :
    weierstrassMonomial (b ^ 6 * x) (b ^ 9 * y) j =
      b ^ (3 * j) * weierstrassMonomial x y j := by
  unfold weierstrassMonomial
  by_cases he : j % 2 = 0
  · simp only [he, ↓reduceIte, mul_pow, ← pow_mul]
    congr 2; omega
  · simp only [he, ↓reduceIte, mul_pow, ← pow_mul]
    have h3 : 3 ≤ j := by omega
    have hexp : 6 * ((j - 3) / 2) + 9 = 3 * j := by omega
    calc (b ^ (6 * ((j - 3) / 2)) * x ^ ((j - 3) / 2)) * (b ^ 9 * y)
        = b ^ (6 * ((j - 3) / 2) + 9) * (x ^ ((j - 3) / 2) * y) := by rw [pow_add]; ring
      _ = b ^ (3 * j) * (x ^ ((j - 3) / 2) * y) := by rw [hexp]

/-- Section-chart representative of pole order `j`: `u^{d-j} h^{j/2}` for even `j`,
and `u^{d-j} h^{(j-3)/2 + 1}` for odd `j ≥ 3`. -/
def secMonomial {R : Type} [CommRing R] (d : ℕ) (u h : R) (j : ℕ) : R :=
  u ^ (d - j) * h ^ (if j % 2 = 0 then j / 2 else (j - 3) / 2 + 1)

theorem secMonomial_map {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (d : ℕ) (u h : R) (j : ℕ) :
    φ (secMonomial d u h j) = secMonomial d (φ u) (φ h) j := by
  unfold secMonomial; split_ifs <;> simp [map_mul, map_pow]

/-- Scaling law for `secMonomial` when `u_j = e^3 * u_i` and `h_j = h_i`. -/
theorem secMonomial_scale {R : Type} [CommRing R] (d : ℕ) (e u h : R) (j : ℕ) :
    secMonomial d (e ^ 3 * u) h j = e ^ (3 * (d - j)) * secMonomial d u h j := by
  unfold secMonomial; split_ifs <;> simp only [mul_pow, ← pow_mul] <;> ring

/-- Key overlap identity: when `v` is a unit with `v * h = u^3`, `secMonomial d u h j` equals
`u^d * weierstrassMonomial (u * v⁻¹) v⁻¹ j` for every `j ∈ {0} ∪ [2, d]`. -/
theorem secMonomial_eq_u_pow_mul_monomial {R : Type} [CommRing R] (d : ℕ)
    (u h : R) (v : Rˣ) (hrel : (v : R) * h = u ^ 3) {j : ℕ}
    (hj : j = 0 ∨ (2 ≤ j ∧ j ≤ d)) :
    secMonomial d u h j = u ^ d * weierstrassMonomial (u * (v⁻¹ : Rˣ)) (v⁻¹ : Rˣ) j := by
  have hh : h = u ^ 3 * (v⁻¹ : Rˣ) := by
    calc h = 1 * h := (one_mul h).symm
      _ = ((v⁻¹ : Rˣ) * (v : R)) * h := by rw [Units.inv_mul]
      _ = (v⁻¹ : Rˣ) * ((v : R) * h) := by ring
      _ = (v⁻¹ : Rˣ) * u ^ 3 := by rw [hrel]
      _ = u ^ 3 * (v⁻¹ : Rˣ) := by ring
  unfold secMonomial weierstrassMonomial
  by_cases he : j % 2 = 0
  · simp only [he, ↓reduceIte]
    have hj_le : j ≤ d := by rcases hj with rfl | ⟨_, hd⟩ <;> omega
    have hexp : (d - j) + 3 * (j / 2) = d + j / 2 := by omega
    rw [hh, mul_pow, mul_pow, ← pow_mul]
    calc u ^ (d - j) * (u ^ (3 * (j / 2)) * ((v⁻¹ : Rˣ) : R) ^ (j / 2))
        = u ^ ((d - j) + 3 * (j / 2)) * ((v⁻¹ : Rˣ) : R) ^ (j / 2) := by rw [pow_add]; ring
      _ = u ^ (d + j / 2) * ((v⁻¹ : Rˣ) : R) ^ (j / 2) := by rw [hexp]
      _ = u ^ d * (u ^ (j / 2) * ((v⁻¹ : Rˣ) : R) ^ (j / 2)) := by rw [pow_add]; ring
  · simp only [he, ↓reduceIte]
    have h3 : 3 ≤ j ∧ j ≤ d := by rcases hj with rfl | ⟨h2, hd⟩ <;> omega
    have hexp : (d - j) + 3 * ((j - 3) / 2 + 1) = d + (j - 3) / 2 := by omega
    rw [hh, mul_pow, mul_pow, ← pow_mul]
    calc u ^ (d - j) * (u ^ (3 * ((j - 3) / 2 + 1)) * ((v⁻¹ : Rˣ) : R) ^ ((j - 3) / 2 + 1))
        = u ^ ((d - j) + 3 * ((j - 3) / 2 + 1)) * ((v⁻¹ : Rˣ) : R) ^ ((j - 3) / 2 + 1) := by
            rw [pow_add]; ring
      _ = u ^ (d + (j - 3) / 2) * ((v⁻¹ : Rˣ) : R) ^ ((j - 3) / 2 + 1) := by rw [hexp]
      _ = u ^ d * (u ^ ((j - 3) / 2) * ((v⁻¹ : Rˣ) : R) ^ ((j - 3) / 2) * (v⁻¹ : Rˣ)) := by
            rw [pow_add, pow_succ]; ring

/-! ## 2. Monic-quadratic Weierstrass ring `A[x, y]/(y² - x³ - f_A x - g_A)` -/

/-- The monic quadratic polynomial `Y² - (X³ + f_A X + g_A)` in `A[X][Y]`. -/
def affWeierstrassPoly (A : Type) [CommRing A] (fA gA : A) : Polynomial (Polynomial A) :=
  Polynomial.X ^ 2 -
    Polynomial.C (Polynomial.X ^ 3 + Polynomial.C fA * Polynomial.X + Polynomial.C gA)

theorem affWeierstrassPoly_monic (A : Type) [CommRing A] (fA gA : A) :
    (affWeierstrassPoly A fA gA).Monic :=
  Polynomial.monic_X_pow_sub_C _ (by decide)

theorem affWeierstrassPoly_natDegree (A : Type) [CommRing A] (fA gA : A) [Nontrivial A] :
    (affWeierstrassPoly A fA gA).natDegree = 2 := by
  dsimp only [affWeierstrassPoly]
  rw [Polynomial.natDegree_X_pow_sub_C]

/-- The affine Weierstrass ring `A[x, y]/(y² - x³ - f_A x - g_A)` as `AdjoinRoot`. -/
abbrev affWeierstrassRing (A : Type) [CommRing A] (fA gA : A) : Type :=
  AdjoinRoot (affWeierstrassPoly A fA gA)

/-- Base ring map `A →+* affWeierstrassRing A fA gA`. -/
def affWeierstrassBaseHom (A : Type) [CommRing A] (fA gA : A) :
    A →+* affWeierstrassRing A fA gA :=
  (AdjoinRoot.of (affWeierstrassPoly A fA gA)).comp Polynomial.C

/-- The `x`-coordinate in `affWeierstrassRing A fA gA`. -/
def affWeierstrassX (A : Type) [CommRing A] (fA gA : A) : affWeierstrassRing A fA gA :=
  AdjoinRoot.of (affWeierstrassPoly A fA gA) Polynomial.X

/-- The `y`-coordinate in `affWeierstrassRing A fA gA`. -/
def affWeierstrassY (A : Type) [CommRing A] (fA gA : A) : affWeierstrassRing A fA gA :=
  AdjoinRoot.root (affWeierstrassPoly A fA gA)

theorem affWeierstrass_rel (A : Type) [CommRing A] (fA gA : A) :
    affWeierstrassY A fA gA ^ 2 -
      affWeierstrassX A fA gA ^ 3 -
      affWeierstrassBaseHom A fA gA fA * affWeierstrassX A fA gA -
      affWeierstrassBaseHom A fA gA gA = 0 := by
  have h := AdjoinRoot.mk_self (f := affWeierstrassPoly A fA gA)
  dsimp only [affWeierstrassPoly] at h
  simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  change affWeierstrassY A fA gA ^ 2 -
    (affWeierstrassX A fA gA ^ 3 +
      affWeierstrassBaseHom A fA gA fA * affWeierstrassX A fA gA +
      affWeierstrassBaseHom A fA gA gA) = 0 at h
  linear_combination h

theorem eval₂_affWeierstrassBaseHom (A : Type) [CommRing A] (fA gA : A) (P : Polynomial A) :
    Polynomial.eval₂ (affWeierstrassBaseHom A fA gA) (affWeierstrassX A fA gA) P =
      AdjoinRoot.of (affWeierstrassPoly A fA gA) P := by
  have h : Polynomial.eval₂RingHom (affWeierstrassBaseHom A fA gA) (affWeierstrassX A fA gA) =
      AdjoinRoot.of (affWeierstrassPoly A fA gA) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [affWeierstrassBaseHom]
    · simp [affWeierstrassX]
  exact congrArg (fun φ => φ P) h

/-- Free `A[x]`-module linear independence of `{1, y}` in `affWeierstrassRing A fA gA`. -/
theorem affWeierstrass_eq_zero_iff (A : Type) [CommRing A] (fA gA : A) (P Q : Polynomial A) :
    Polynomial.eval₂ (affWeierstrassBaseHom A fA gA) (affWeierstrassX A fA gA) P +
      Polynomial.eval₂ (affWeierstrassBaseHom A fA gA) (affWeierstrassX A fA gA) Q *
        affWeierstrassY A fA gA = 0 ↔ P = 0 ∧ Q = 0 := by
  constructor
  · intro h
    by_cases hnt : Nontrivial A
    · letI := hnt
      rw [eval₂_affWeierstrassBaseHom, eval₂_affWeierstrassBaseHom] at h
      let pb := AdjoinRoot.powerBasis' (affWeierstrassPoly_monic A fA gA)
      have hdim : pb.dim = 2 := affWeierstrassPoly_natDegree A fA gA
      let v : Fin pb.dim → Polynomial A := fun r => if r.val = 0 then P else Q
      have hsum : ∑ r : Fin pb.dim, v r • pb.basis r = 0 := by
        have h' : ∑ r : Fin 2, (if r.val = 0 then P else Q) • pb.basis (r.cast hdim.symm) = 0 := by
          rw [Fin.sum_univ_two]
          simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
            PowerBasis.basis_eq_pow, Fin.val_cast, pow_zero, pow_one, Algebra.smul_def, mul_one]
          rw [show algebraMap (Polynomial A) (AdjoinRoot (affWeierstrassPoly A fA gA)) =
              AdjoinRoot.of (affWeierstrassPoly A fA gA) from rfl]
          simpa only [pb, AdjoinRoot.powerBasis'_gen, affWeierstrassY] using h
        rw [← h']
        exact Fintype.sum_equiv (finCongr hdim) _ _ (fun r => by simp [v])
      have hlin := (Fintype.linearIndependent_iff.mp pb.basis.linearIndependent) v hsum
      exact ⟨by simpa [v] using hlin ⟨0, by omega⟩, by simpa [v] using hlin ⟨1, by omega⟩⟩
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact ⟨Subsingleton.elim P 0, Subsingleton.elim Q 0⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- Every element of `affWeierstrassRing A fA gA` decomposes uniquely as `P(x) + Q(x) * y`. -/
theorem affWeierstrass_decompose (A : Type) [CommRing A] (fA gA : A)
    (z : affWeierstrassRing A fA gA) :
    ∃! PQ : Polynomial A × Polynomial A,
      z = Polynomial.eval₂ (affWeierstrassBaseHom A fA gA) (affWeierstrassX A fA gA) PQ.1 +
        Polynomial.eval₂ (affWeierstrassBaseHom A fA gA) (affWeierstrassX A fA gA) PQ.2 *
          affWeierstrassY A fA gA := by
  by_cases hnt : Nontrivial A
  · letI := hnt
    let pb := AdjoinRoot.powerBasis' (affWeierstrassPoly_monic A fA gA)
    have hdim : pb.dim = 2 := affWeierstrassPoly_natDegree A fA gA
    let r0 : Fin pb.dim := Fin.cast hdim.symm 0
    let r1 : Fin pb.dim := Fin.cast hdim.symm 1
    let P : Polynomial A := pb.basis.repr z r0
    let Q : Polynomial A := pb.basis.repr z r1
    have hrepr : z = Polynomial.eval₂ (affWeierstrassBaseHom A fA gA) (affWeierstrassX A fA gA) P +
        Polynomial.eval₂ (affWeierstrassBaseHom A fA gA) (affWeierstrassX A fA gA) Q *
          affWeierstrassY A fA gA := by
      have hz := (pb.basis.sum_repr z).symm
      have heq : ∑ r : Fin pb.dim, pb.basis.repr z r • pb.basis r =
          ∑ r : Fin 2, pb.basis.repr z (r.cast hdim.symm) • pb.basis (r.cast hdim.symm) :=
        Fintype.sum_equiv (finCongr hdim.symm).symm _ _ (fun r => by simp)
      rw [heq, Fin.sum_univ_two] at hz
      simp only [PowerBasis.basis_eq_pow, Fin.val_cast, Fin.val_zero, Fin.val_one,
        pow_zero, pow_one, Algebra.smul_def, mul_one] at hz
      rw [show algebraMap (Polynomial A) (AdjoinRoot (affWeierstrassPoly A fA gA)) =
          AdjoinRoot.of (affWeierstrassPoly A fA gA) from rfl] at hz
      rw [eval₂_affWeierstrassBaseHom, eval₂_affWeierstrassBaseHom]
      simpa only [pb, AdjoinRoot.powerBasis'_gen, affWeierstrassY, P, Q, r0, r1] using hz
    refine ⟨(P, Q), hrepr, ?_⟩
    rintro ⟨P', Q'⟩ hz'
    have hdiff : Polynomial.eval₂ (affWeierstrassBaseHom A fA gA) (affWeierstrassX A fA gA) (P' - P) +
        Polynomial.eval₂ (affWeierstrassBaseHom A fA gA) (affWeierstrassX A fA gA) (Q' - Q) *
          affWeierstrassY A fA gA = 0 := by
      simp only [Polynomial.eval₂_sub]
      linear_combination hrepr - hz'
    obtain ⟨hP, hQ⟩ := (affWeierstrass_eq_zero_iff A fA gA (P' - P) (Q' - Q)).mp hdiff
    exact Prod.ext (sub_eq_zero.mp hP) (sub_eq_zero.mp hQ)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    haveI : Subsingleton (affWeierstrassRing A fA gA) := by
      apply subsingleton_of_zero_eq_one
      rw [← map_zero (affWeierstrassBaseHom A fA gA), ← map_one (affWeierstrassBaseHom A fA gA),
        Subsingleton.elim (0 : A) 1]
    exact ⟨(0, 0), Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

/-! ## 3. Chart `(i, 2)` ring and base-change isomorphism -/

/-- The affine Weierstrass chart ring `k[s, t, x, y]/(y² - x³ - f_i x - g_i)` on chart `(i, 2)`. -/
abbrev affChartRing (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3) : Type :=
  MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g (i, 2)

def affCoordX (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3) :
    affChartRing k f g i :=
  Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (X 2)

def affCoordY (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3) :
    affChartRing k f g i :=
  Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (X 3)

theorem fiberElem_0_2' (k : Type) [CommRing k] : fiberElem k 0 2 = X 3 := by
  rw [fiberElem, show (2 : Fin 3) = (p2OtherIdx 0 1).1 from rfl, fiberDehom_X_other]; rfl

theorem fiberElem_1_2' (k : Type) [CommRing k] : fiberElem k 1 2 = X 3 := by
  rw [fiberElem, show (2 : Fin 3) = (p2OtherIdx 1 1).1 from rfl, fiberDehom_X_other]; rfl

theorem fiberElem_2_0' (k : Type) [CommRing k] : fiberElem k 2 0 = X 2 := by
  rw [fiberElem, show (0 : Fin 3) = (p2OtherIdx 2 0).1 from rfl, fiberDehom_X_other]; rfl

theorem fiberElem_2_1' (k : Type) [CommRing k] : fiberElem k 2 1 = X 3 := by
  rw [fiberElem, show (1 : Fin 3) = (p2OtherIdx 2 1).1 from rfl, fiberDehom_X_other]; rfl

theorem affChartRing_rel (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3) :
    affCoordY k f g i ^ 2 - affCoordX k f g i ^ 3 -
      Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k (dehomP2 k i f)) *
        affCoordX k f g i -
      Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k (dehomP2 k i g)) = 0 := by
  have hrel : Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
      (weierstrassChartPoly k f g (i, 2)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  dsimp only [weierstrassChartPoly] at hrel
  rw [fiberElem_2_0', fiberElem_2_1', fiberElem_self] at hrel
  simp only [map_sub, map_mul, map_pow, one_pow, mul_one] at hrel
  exact hrel

private lemma loc_awayLift_eq {R S : Type} [CommRing R] [CommRing S]
    (x : R) (g : R →+* S) (hg : IsUnit (g x)) (a : R) :
    Localization.awayLift g x hg (algebraMap R (Localization.Away x) a) = g a :=
  IsLocalization.Away.lift_eq x hg a

private def affChartAwayPolyToW (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k)
    (i : Fin 3) (a : MvPolynomial (Fin 2) k) :
    let A := Localization.Away a
    let fA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i f)
    let gA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i g)
    MvPolynomial (Fin 4) k →+* affWeierstrassRing A fA gA :=
  let A := Localization.Away a
  let fA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i f)
  let gA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i g)
  let baseToW : MvPolynomial (Fin 2) k →+* affWeierstrassRing A fA gA :=
    (affWeierstrassBaseHom A fA gA).comp (algebraMap (MvPolynomial (Fin 2) k) A)
  MvPolynomial.eval₂Hom (baseToW.comp C) fun
    | 0 => baseToW (X 0)
    | 1 => baseToW (X 1)
    | 2 => affWeierstrassX A fA gA
    | 3 => affWeierstrassY A fA gA

private theorem affChartAwayPolyToW_base (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k)
    (i : Fin 3) (a p : MvPolynomial (Fin 2) k) :
    let A := Localization.Away a
    let fA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i f)
    let gA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i g)
    affChartAwayPolyToW k f g i a (baseIncl k p) =
      affWeierstrassBaseHom A fA gA (algebraMap (MvPolynomial (Fin 2) k) A p) := by
  intro A fA gA
  have hcomp : (affChartAwayPolyToW k f g i a).comp (baseIncl k) =
      (affWeierstrassBaseHom A fA gA).comp (algebraMap (MvPolynomial (Fin 2) k) A) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [affChartAwayPolyToW, baseIncl]; rfl
    · intro r; fin_cases r <;> simp [affChartAwayPolyToW, baseIncl] <;> rfl
  exact congrArg (fun φ => φ p) hcomp

private def affChartAwayChartToW (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k)
    (i : Fin 3) (a : MvPolynomial (Fin 2) k) :
    let A := Localization.Away a
    let fA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i f)
    let gA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i g)
    affChartRing k f g i →+* affWeierstrassRing A fA gA :=
  let A := Localization.Away a
  let fA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i f)
  let gA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i g)
  have hker : ∀ p ∈ weierstrassIdeal k f g (i, 2), affChartAwayPolyToW k f g i a p = 0 := by
    have hle : weierstrassIdeal k f g (i, 2) ≤ RingHom.ker (affChartAwayPolyToW k f g i a) := by
      rw [weierstrassIdeal, Ideal.span_le]
      intro p hp
      rw [Set.mem_singleton_iff] at hp; subst hp
      change affChartAwayPolyToW k f g i a (weierstrassChartPoly k f g (i, 2)) = 0
      dsimp only [weierstrassChartPoly]
      rw [fiberElem_2_0', fiberElem_2_1', fiberElem_self]
      simp only [map_sub, map_mul, map_pow, one_pow, mul_one]
      rw [affChartAwayPolyToW_base, affChartAwayPolyToW_base]
      simp only [affChartAwayPolyToW, eval₂Hom_X']
      exact affWeierstrass_rel A fA gA
    intro p hp; exact RingHom.mem_ker.mp (hle hp)
  Ideal.Quotient.lift (weierstrassIdeal k f g (i, 2)) (affChartAwayPolyToW k f g i a) hker

/-- Forward ring map for `affChartAwayIso`. -/
def affChartAwayFwd (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) :
    let A := Localization.Away a
    let fA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i f)
    let gA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i g)
    let aW : affChartRing k f g i :=
      Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k a)
    Localization.Away aW →+* affWeierstrassRing A fA gA :=
  let A := Localization.Away a
  let fA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i f)
  let gA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i g)
  let aW : affChartRing k f g i :=
    Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k a)
  have ha_unit : IsUnit (affChartAwayChartToW k f g i a aW) := by
    change IsUnit (affChartAwayPolyToW k f g i a (baseIncl k a))
    rw [affChartAwayPolyToW_base]
    exact (IsLocalization.Away.algebraMap_isUnit (S := A) a).map (affWeierstrassBaseHom A fA gA)
  Localization.awayLift (affChartAwayChartToW k f g i a) aW ha_unit

private theorem affChartAwayFwd_base (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k)
    (i : Fin 3) (a p : MvPolynomial (Fin 2) k) :
    let aW : affChartRing k f g i :=
      Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k a)
    let fA := algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) (dehomP2 k i f)
    let gA := algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) (dehomP2 k i g)
    affChartAwayFwd k f g i a
        (algebraMap (affChartRing k f g i) (Localization.Away aW)
          (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k p))) =
      affWeierstrassBaseHom (Localization.Away a) fA gA
        (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) p) := by
  intro aW fA gA
  dsimp only [affChartAwayFwd]
  rw [loc_awayLift_eq]
  dsimp only [affChartAwayChartToW]
  rw [Ideal.Quotient.lift_mk]
  exact affChartAwayPolyToW_base k f g i a p

private theorem affChartAwayFwd_coordX (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k)
    (i : Fin 3) (a : MvPolynomial (Fin 2) k) :
    let aW : affChartRing k f g i :=
      Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k a)
    let fA := algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) (dehomP2 k i f)
    let gA := algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) (dehomP2 k i g)
    affChartAwayFwd k f g i a
        (algebraMap (affChartRing k f g i) (Localization.Away aW) (affCoordX k f g i)) =
      affWeierstrassX (Localization.Away a) fA gA := by
  intro aW fA gA
  dsimp only [affChartAwayFwd, affCoordX]
  rw [loc_awayLift_eq]
  dsimp only [affChartAwayChartToW]
  rw [Ideal.Quotient.lift_mk]
  dsimp only [affChartAwayPolyToW]
  rw [eval₂Hom_X']

private theorem affChartAwayFwd_coordY (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k)
    (i : Fin 3) (a : MvPolynomial (Fin 2) k) :
    let aW : affChartRing k f g i :=
      Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k a)
    let fA := algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) (dehomP2 k i f)
    let gA := algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) (dehomP2 k i g)
    affChartAwayFwd k f g i a
        (algebraMap (affChartRing k f g i) (Localization.Away aW) (affCoordY k f g i)) =
      affWeierstrassY (Localization.Away a) fA gA := by
  intro aW fA gA
  dsimp only [affChartAwayFwd, affCoordY]
  rw [loc_awayLift_eq]
  dsimp only [affChartAwayChartToW]
  rw [Ideal.Quotient.lift_mk]
  dsimp only [affChartAwayPolyToW]
  rw [eval₂Hom_X']

/-- Ring equivalence identifying the localized chart `(i, 2)` ring over `D(a) ⊆ U_i` with
`affWeierstrassRing (Localization.Away a) f_A g_A`. -/
def affChartAwayIso (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) :
    let A := Localization.Away a
    let fA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i f)
    let gA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i g)
    let aW : affChartRing k f g i :=
      Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k a)
    Localization.Away aW ≃+* affWeierstrassRing A fA gA := by
  intro A fA gA aW
  let W := affWeierstrassRing A fA gA
  let fwd : Localization.Away aW →+* W := affChartAwayFwd k f g i a
  let baseToL : MvPolynomial (Fin 2) k →+* Localization.Away aW :=
    (algebraMap (affChartRing k f g i) (Localization.Away aW)).comp
      ((Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))).comp (baseIncl k))
  let AToL : A →+* Localization.Away aW :=
    Localization.awayLift baseToL a
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away aW) aW)
  let AxToL : Polynomial A →+* Localization.Away aW :=
    Polynomial.eval₂RingHom AToL
      (algebraMap (affChartRing k f g i) (Localization.Away aW) (affCoordX k f g i))
  let yL : Localization.Away aW :=
    algebraMap (affChartRing k f g i) (Localization.Away aW) (affCoordY k f g i)
  have hbwd_rel : Polynomial.eval₂ AxToL yL (affWeierstrassPoly A fA gA) = 0 := by
    dsimp only [affWeierstrassPoly]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    simp only [map_add, map_mul, map_pow]
    have hAxC : ∀ r : A, AxToL (Polynomial.C r) = AToL r := fun r => Polynomial.eval₂_C _ _
    have hAxX : AxToL Polynomial.X =
        algebraMap (affChartRing k f g i) (Localization.Away aW) (affCoordX k f g i) :=
      Polynomial.eval₂_X _ _
    rw [hAxC, hAxC, hAxX]
    have hfL : AToL fA = algebraMap (affChartRing k f g i) (Localization.Away aW)
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k (dehomP2 k i f))) :=
      loc_awayLift_eq a _ _ (dehomP2 k i f)
    have hgL : AToL gA = algebraMap (affChartRing k f g i) (Localization.Away aW)
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k (dehomP2 k i g))) :=
      loc_awayLift_eq a _ _ (dehomP2 k i g)
    rw [hfL, hgL]
    have h0 := congrArg (algebraMap (affChartRing k f g i) (Localization.Away aW))
      (affChartRing_rel k f g i)
    simp only [map_sub, map_mul, map_pow, map_zero] at h0
    linear_combination h0
  let bwd : W →+* Localization.Away aW := AdjoinRoot.lift AxToL yL hbwd_rel
  have hbwd_base : bwd.comp (affWeierstrassBaseHom A fA gA) = AToL := by
    apply RingHom.ext; intro r
    change AdjoinRoot.lift AxToL yL hbwd_rel (AdjoinRoot.of _ (Polynomial.C r)) = AToL r
    rw [AdjoinRoot.lift_of]
    exact Polynomial.eval₂_C _ _
  have hbwd_X : bwd (affWeierstrassX A fA gA) =
      algebraMap (affChartRing k f g i) (Localization.Away aW) (affCoordX k f g i) := by
    change AdjoinRoot.lift AxToL yL hbwd_rel (AdjoinRoot.of _ Polynomial.X) = _
    rw [AdjoinRoot.lift_of]
    exact Polynomial.eval₂_X _ _
  have hbwd_Y : bwd (affWeierstrassY A fA gA) = yL := AdjoinRoot.lift_root _
  have hbwd_base_apply : ∀ r : A, bwd (affWeierstrassBaseHom A fA gA r) = AToL r :=
    fun r => congrArg (fun φ => φ r) hbwd_base
  have hbf : bwd.comp fwd = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers aW)
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change bwd (fwd (algebraMap _ _ (Ideal.Quotient.mk _ (C c)))) = _
      have hc : (C c : MvPolynomial (Fin 4) k) = baseIncl k (C c) := (baseIncl_C k c).symm
      rw [hc, affChartAwayFwd_base, hbwd_base_apply, loc_awayLift_eq]
      rfl
    · intro r; fin_cases r
      · change bwd (fwd (algebraMap _ _ (Ideal.Quotient.mk _ (X 0)))) = _
        have h0 : (X 0 : MvPolynomial (Fin 4) k) = baseIncl k (X 0) := (baseIncl_X k 0).symm
        rw [h0, affChartAwayFwd_base, hbwd_base_apply, loc_awayLift_eq]
        simp [baseToL, baseIncl]
      · change bwd (fwd (algebraMap _ _ (Ideal.Quotient.mk _ (X 1)))) = _
        have h1 : (X 1 : MvPolynomial (Fin 4) k) = baseIncl k (X 1) := (baseIncl_X k 1).symm
        rw [h1, affChartAwayFwd_base, hbwd_base_apply, loc_awayLift_eq]
        simp [baseToL, baseIncl]
      · change bwd (fwd (algebraMap _ _ (affCoordX k f g i))) = _
        rw [affChartAwayFwd_coordX, hbwd_X]
        rfl
      · change bwd (fwd (algebraMap _ _ (affCoordY k f g i))) = _
        rw [affChartAwayFwd_coordY, hbwd_Y]
        rfl
  have hfb_base : (fwd.comp (bwd.comp (affWeierstrassBaseHom A fA gA))) =
      affWeierstrassBaseHom A fA gA := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    apply RingHom.ext; intro p
    change fwd (bwd (affWeierstrassBaseHom A fA gA (algebraMap _ _ p))) = _
    rw [hbwd_base_apply, loc_awayLift_eq]
    exact affChartAwayFwd_base k f g i a p
  have hfb : fwd.comp bwd = RingHom.id _ := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro r
        exact congrArg (fun φ => φ r) hfb_base
      · change fwd (bwd (affWeierstrassX A fA gA)) = affWeierstrassX A fA gA
        rw [hbwd_X]
        exact affChartAwayFwd_coordX k f g i a
    · change fwd (bwd (affWeierstrassY A fA gA)) = affWeierstrassY A fA gA
      rw [hbwd_Y]
      exact affChartAwayFwd_coordY k f g i a
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => congrArg (fun φ => φ x) hbf
      right_inv := fun x => congrArg (fun φ => φ x) hfb
      map_mul' := fwd.map_mul
      map_add' := fwd.map_add }

/-! ## 4. Non-zero-divisors and exact pole-order bound in `T_A` -/

/-- The base element `a ∈ k[s, t]` mapped into `secLocalRing k f g i`. -/
def secLocalBase (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) : secLocalRing k f g i :=
  algebraMap (secChartRing k f g i) (secLocalRing k f g i)
    (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k a))

/-- `T_A = T_i[1/a]`, the sections of `D(h_i) ∩ π⁻¹(D(a))`. -/
abbrev secLocalAwayRing (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) : Type :=
  Localization.Away (secLocalBase k f g i a)

def secLocalAwayU (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) : secLocalAwayRing k f g i a :=
  algebraMap (secLocalRing k f g i) (secLocalAwayRing k f g i a)
    (algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secU k f g i))

def secLocalAwayV (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) : secLocalAwayRing k f g i a :=
  algebraMap (secLocalRing k f g i) (secLocalAwayRing k f g i a)
    (algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secV k f g i))

def secLocalAwayH (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) : secLocalAwayRing k f g i a :=
  algebraMap (secLocalRing k f g i) (secLocalAwayRing k f g i a)
    (algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secH k f g i))

theorem secLocalAway_v_mul_h (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) :
    secLocalAwayV k f g i a * secLocalAwayH k f g i a = secLocalAwayU k f g i a ^ 3 := by
  simp only [secLocalAwayV, secLocalAwayH, secLocalAwayU, ← map_mul, ← map_pow, secV_mul_secH]

theorem secLocalAway_u_nzd (k : Type) [Field k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) :
    secLocalAwayU k f g i a ∈ nonZeroDivisors (secLocalAwayRing k f g i a) := by
  rw [mem_nonZeroDivisors_iff_left]
  intro s hs
  obtain ⟨n, t, ht⟩ := IsLocalization.Away.surj (x := secLocalBase k f g i a) s
  have hu_t : algebraMap (secLocalRing k f g i) (secLocalAwayRing k f g i a)
      (algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secU k f g i) * t) = 0 := by
    rw [map_mul, ← ht]
    calc secLocalAwayU k f g i a *
            (s * algebraMap (secLocalRing k f g i) _ (secLocalBase k f g i a) ^ n)
        = (secLocalAwayU k f g i a * s) *
            algebraMap (secLocalRing k f g i) _ (secLocalBase k f g i a) ^ n := by ring
      _ = 0 := by rw [hs, zero_mul]
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (secLocalBase k f g i a))] at hu_t
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := hu_t
  have hzero : secLocalBase k f g i a ^ m * t = 0 := by
    have hmul : algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secU k f g i) *
        (secLocalBase k f g i a ^ m * t) = 0 := by
      calc _ = secLocalBase k f g i a ^ m *
            (algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secU k f g i) * t) := by
            ring
        _ = 0 := hm
    exact (mem_nonZeroDivisors_iff_left.mp (secLocal_u_mem_nonZeroDivisors k f g i)) _ hmul
  have hs_zero : s * algebraMap (secLocalRing k f g i) (secLocalAwayRing k f g i a)
      (secLocalBase k f g i a) ^ (n + m) = 0 := by
    rw [pow_add, ← mul_assoc, ht, ← map_pow, mul_comm _ (algebraMap _ _ _), ← map_mul, hzero,
      map_zero]
  obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit
    (S := secLocalAwayRing k f g i a) (secLocalBase k f g i a)).pow (n + m)
  calc s = s * 1 := (mul_one s).symm
    _ = s * ((u : secLocalAwayRing k f g i a) * (u⁻¹ : (secLocalAwayRing k f g i a)ˣ)) := by
        rw [Units.mul_inv]
    _ = (s * algebraMap (secLocalRing k f g i) _ (secLocalBase k f g i a) ^ (n + m)) *
          (u⁻¹ : (secLocalAwayRing k f g i a)ˣ) := by rw [← hu]; ring
    _ = 0 := by rw [hs_zero, zero_mul]

theorem secLocalAway_v_nzd (k : Type) [Field k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) :
    secLocalAwayV k f g i a ∈ nonZeroDivisors (secLocalAwayRing k f g i a) := by
  rw [mem_nonZeroDivisors_iff_left]
  intro s hs
  have hu3 : secLocalAwayU k f g i a ^ 3 * s = 0 := by
    calc secLocalAwayU k f g i a ^ 3 * s
        = (secLocalAwayV k f g i a * secLocalAwayH k f g i a) * s := by
            rw [secLocalAway_v_mul_h]
      _ = secLocalAwayH k f g i a * (secLocalAwayV k f g i a * s) := by ring
      _ = 0 := by rw [hs, mul_zero]
  have hu_nzd := mem_nonZeroDivisors_iff_left.mp (secLocalAway_u_nzd k f g i a)
  exact hu_nzd _ (hu_nzd _ (hu_nzd _ (by simpa [pow_succ, mul_assoc] using hu3)))

theorem secLocalAway_to_away_v_injective (k : Type) [Field k] (f g : MvPolynomial (Fin 3) k)
    (i : Fin 3) (a : MvPolynomial (Fin 2) k) :
    Function.Injective
      (algebraMap _ _ : secLocalAwayRing k f g i a →+*
        Localization.Away (secLocalAwayV k f g i a)) :=
  @IsLocalization.injective (secLocalAwayRing k f g i a) _
    (Submonoid.powers (secLocalAwayV k f g i a))
    (Localization.Away (secLocalAwayV k f g i a)) _ _ _
    (Submonoid.powers_le.mpr (secLocalAway_v_nzd k f g i a))

private def secLocalAwayBaseG (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) :
    MvPolynomial (Fin 2) k →+* secLocalAwayRing k f g i a :=
  (algebraMap (secLocalRing k f g i) (secLocalAwayRing k f g i a)).comp
    ((algebraMap (secChartRing k f g i) (secLocalRing k f g i)).comp
      ((Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))).comp (baseIncl k)))

private theorem secLocalAwayBaseG_isUnit (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k)
    (i : Fin 3) (a : MvPolynomial (Fin 2) k) :
    IsUnit (secLocalAwayBaseG k f g i a a) :=
  IsLocalization.Away.algebraMap_isUnit
    (S := secLocalAwayRing k f g i a) (secLocalBase k f g i a)

/-- The base ring map `Localization.Away a →+* secLocalAwayRing k f g i a`. -/
def secLocalAwayBaseHom (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) :
    Localization.Away a →+* secLocalAwayRing k f g i a :=
  Localization.awayLift (secLocalAwayBaseG k f g i a) a (secLocalAwayBaseG_isUnit k f g i a)

private theorem secLocalSigmaHom_base (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k)
    (i : Fin 3) (p : MvPolynomial (Fin 2) k) :
    secLocalSigmaHom k f g i
      (algebraMap (secChartRing k f g i) (secLocalRing k f g i)
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k p))) = p := by
  simp [secLocalSigmaHom, IsLocalization.Away.lift_eq, sigmaChartHom_mk, evalZeroFiber_baseIncl]

private def secLocalAwaySigmaG (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) :
    secLocalRing k f g i →+* Localization.Away a :=
  (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a)).comp (secLocalSigmaHom k f g i)

private theorem secLocalAwaySigmaG_isUnit (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k)
    (i : Fin 3) (a : MvPolynomial (Fin 2) k) :
    IsUnit (secLocalAwaySigmaG k f g i a (secLocalBase k f g i a)) := by
  change IsUnit (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a)
    (secLocalSigmaHom k f g i (secLocalBase k f g i a)))
  rw [secLocalBase, secLocalSigmaHom_base]
  exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a

/-- The localized zero-section retraction `σ_A : T_A →+* Localization.Away a`. -/
def secLocalAwaySigmaHom (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) :
    secLocalAwayRing k f g i a →+* Localization.Away a :=
  Localization.awayLift (secLocalAwaySigmaG k f g i a) (secLocalBase k f g i a)
    (secLocalAwaySigmaG_isUnit k f g i a)

@[simp]
theorem secLocalAwaySigmaHom_u (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) :
    secLocalAwaySigmaHom k f g i a (secLocalAwayU k f g i a) = 0 := by
  dsimp only [secLocalAwaySigmaHom, secLocalAwayU]
  rw [loc_awayLift_eq]
  simp [secLocalAwaySigmaG, secLocalSigmaHom, secU, IsLocalization.Away.lift_eq, sigmaChartHom_mk]

@[simp]
theorem secLocalAwaySigmaHom_h (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) :
    secLocalAwaySigmaHom k f g i a (secLocalAwayH k f g i a) = 1 := by
  dsimp only [secLocalAwaySigmaHom, secLocalAwayH]
  rw [loc_awayLift_eq]
  simp [secLocalAwaySigmaG, secLocalSigmaHom, IsLocalization.Away.lift_eq, sigmaChartHom_secH]

@[simp]
theorem secLocalAwaySigmaHom_base (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k)
    (i : Fin 3) (a : MvPolynomial (Fin 2) k) (r : Localization.Away a) :
    secLocalAwaySigmaHom k f g i a (secLocalAwayBaseHom k f g i a r) = r := by
  have hcomp : (secLocalAwaySigmaHom k f g i a).comp (secLocalAwayBaseHom k f g i a) =
      RingHom.id (Localization.Away a) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    apply RingHom.ext; intro p
    change secLocalAwaySigmaHom k f g i a
      (Localization.awayLift (secLocalAwayBaseG k f g i a) a (secLocalAwayBaseG_isUnit k f g i a)
        (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) p)) =
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) p
    rw [loc_awayLift_eq]
    change Localization.awayLift (secLocalAwaySigmaG k f g i a) (secLocalBase k f g i a)
        (secLocalAwaySigmaG_isUnit k f g i a)
        (algebraMap (secLocalRing k f g i) (secLocalAwayRing k f g i a)
          (algebraMap (secChartRing k f g i) (secLocalRing k f g i)
            (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k p)))) = _
    rw [loc_awayLift_eq]
    dsimp only [secLocalAwaySigmaG, RingHom.comp_apply]
    rw [secLocalSigmaHom_base]
  exact congrArg (fun φ => φ r) hcomp

private lemma abstract_weierstrass_rel {A Tv : Type} [CommRing A] [CommRing Tv]
    (base : A →+* Tv) (u v h vInv : Tv) (fA gA : A)
    (hvv : v * vInv = 1) (hvh : v * h = u ^ 3)
    (hh_eq : h = 1 - base fA * u * v - base gA * v ^ 2) :
    Polynomial.eval₂ (Polynomial.eval₂RingHom base (u * vInv)) vInv
      (affWeierstrassPoly A fA gA) = 0 := by
  have hAxC : ∀ r : A,
      (Polynomial.eval₂RingHom base (u * vInv)) (Polynomial.C r) = base r :=
    fun r => Polynomial.eval₂_C _ _
  have hAxX :
      (Polynomial.eval₂RingHom base (u * vInv)) Polynomial.X = u * vInv :=
    Polynomial.eval₂_X _ _
  dsimp only [affWeierstrassPoly]
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
  simp only [map_add, map_mul, map_pow]
  rw [hAxC, hAxC, hAxX]
  rw [hh_eq] at hvh
  calc vInv ^ 2 - ((u * vInv) ^ 3 + base fA * (u * vInv) + base gA)
      = (v * vInv) * vInv ^ 2 -
          (u ^ 3 + base fA * u * v ^ 2 + base gA * v ^ 3) * vInv ^ 3 := by
          have h1 : v ^ 2 * vInv ^ 3 = (v * vInv) ^ 2 * vInv := by ring
          have h2 : v ^ 3 * vInv ^ 3 = (v * vInv) ^ 3 := by ring
          calc vInv ^ 2 - ((u * vInv) ^ 3 + base fA * (u * vInv) + base gA)
              = 1 * vInv ^ 2 - (u ^ 3 * vInv ^ 3 + base fA * u * (1 * vInv) + base gA * 1) := by
                  ring
            _ = (v * vInv) * vInv ^ 2 -
                  (u ^ 3 * vInv ^ 3 + base fA * u * ((v * vInv) ^ 2 * vInv) +
                    base gA * (v * vInv) ^ 3) := by rw [hvv, one_pow, one_pow]
            _ = (v * vInv) * vInv ^ 2 -
                  (u ^ 3 + base fA * u * v ^ 2 + base gA * v ^ 3) * vInv ^ 3 := by
                rw [← h1, ← h2]; ring
    _ = (v * (1 - base fA * u * v - base gA * v ^ 2) - u ^ 3) * vInv ^ 3 := by ring
    _ = 0 := by rw [hvh, sub_self, zero_mul]

private def abstractAffToWeierstrass {A T Tv : Type} [CommRing A] [CommRing T] [CommRing Tv]
    (alg : T →+* Tv) (baseT : A →+* T)
    (uT vT hT : T) (vInv : Tv) (fA gA : A)
    (hvv : alg vT * vInv = 1)
    (hvh_T : vT * hT = uT ^ 3)
    (hh_T : hT = 1 - baseT fA * uT * vT - baseT gA * vT ^ 2) :
    affWeierstrassRing A fA gA →+* Tv :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (alg.comp baseT) (alg uT * vInv)) vInv
    (abstract_weierstrass_rel (alg.comp baseT) (alg uT) (alg vT) (alg hT) vInv fA gA hvv
      (by rw [← map_mul, hvh_T, map_pow])
      (by
        have h := congrArg alg hh_T
        simpa only [RingHom.comp_apply, map_sub, map_one, map_mul, map_pow] using h))

private lemma abstractAffToWeierstrass_base {A T Tv : Type} [CommRing A] [CommRing T] [CommRing Tv]
    (alg : T →+* Tv) (baseT : A →+* T)
    (uT vT hT : T) (vInv : Tv) (fA gA : A)
    (hvv : alg vT * vInv = 1)
    (hvh_T : vT * hT = uT ^ 3)
    (hh_T : hT = 1 - baseT fA * uT * vT - baseT gA * vT ^ 2) (r : A) :
    abstractAffToWeierstrass alg baseT uT vT hT vInv fA gA hvv hvh_T hh_T
        (affWeierstrassBaseHom A fA gA r) = alg (baseT r) := by
  dsimp only [abstractAffToWeierstrass, affWeierstrassBaseHom, RingHom.comp_apply]
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_C _ _

private lemma abstractAffToWeierstrass_X {A T Tv : Type} [CommRing A] [CommRing T] [CommRing Tv]
    (alg : T →+* Tv) (baseT : A →+* T)
    (uT vT hT : T) (vInv : Tv) (fA gA : A)
    (hvv : alg vT * vInv = 1)
    (hvh_T : vT * hT = uT ^ 3)
    (hh_T : hT = 1 - baseT fA * uT * vT - baseT gA * vT ^ 2) :
    abstractAffToWeierstrass alg baseT uT vT hT vInv fA gA hvv hvh_T hh_T
        (affWeierstrassX A fA gA) = alg uT * vInv := by
  dsimp only [abstractAffToWeierstrass, affWeierstrassX]
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_X _ _

private lemma abstractAffToWeierstrass_Y {A T Tv : Type} [CommRing A] [CommRing T] [CommRing Tv]
    (alg : T →+* Tv) (baseT : A →+* T)
    (uT vT hT : T) (vInv : Tv) (fA gA : A)
    (hvv : alg vT * vInv = 1)
    (hvh_T : vT * hT = uT ^ 3)
    (hh_T : hT = 1 - baseT fA * uT * vT - baseT gA * vT ^ 2) :
    abstractAffToWeierstrass alg baseT uT vT hT vInv fA gA hvv hvh_T hh_T
        (affWeierstrassY A fA gA) = vInv := by
  dsimp only [abstractAffToWeierstrass, affWeierstrassY]
  exact AdjoinRoot.lift_root _

/-- Evaluation homomorphism `affWeierstrassRing A f_A g_A →+* T_A[1/v]` (`x ↦ u/v`, `y ↦ 1/v`). -/
def affToSecLocalAwayV (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) :
    let A := Localization.Away a
    let fA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i f)
    let gA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i g)
    affWeierstrassRing A fA gA →+* Localization.Away (secLocalAwayV k f g i a) := by
  intro A fA gA
  let TAv := Localization.Away (secLocalAwayV k f g i a)
  let alg : secLocalAwayRing k f g i a →+* TAv := algebraMap _ TAv
  have hh_T : secLocalAwayH k f g i a =
      1 - secLocalAwayBaseHom k f g i a fA * secLocalAwayU k f g i a * secLocalAwayV k f g i a -
        secLocalAwayBaseHom k f g i a gA * secLocalAwayV k f g i a ^ 2 := by
    have hf1 : secLocalAwayBaseHom k f g i a fA =
        algebraMap (secLocalRing k f g i) (secLocalAwayRing k f g i a)
          (algebraMap (secChartRing k f g i) (secLocalRing k f g i)
            (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
              (baseIncl k (dehomP2 k i f)))) := by
      dsimp only [secLocalAwayBaseHom]; rw [loc_awayLift_eq]; rfl
    have hg1 : secLocalAwayBaseHom k f g i a gA =
        algebraMap (secLocalRing k f g i) (secLocalAwayRing k f g i a)
          (algebraMap (secChartRing k f g i) (secLocalRing k f g i)
            (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
              (baseIncl k (dehomP2 k i g)))) := by
      dsimp only [secLocalAwayBaseHom]; rw [loc_awayLift_eq]; rfl
    rw [hf1, hg1]
    dsimp only [secLocalAwayH, secH, secLocalAwayU, secLocalAwayV]
    simp only [map_sub, map_one, map_mul, map_pow]
  exact abstractAffToWeierstrass alg (secLocalAwayBaseHom k f g i a)
    (secLocalAwayU k f g i a) (secLocalAwayV k f g i a) (secLocalAwayH k f g i a)
    (IsLocalization.Away.invSelf (S := TAv) (secLocalAwayV k f g i a))
    fA gA
    (IsLocalization.Away.mul_invSelf (S := TAv) (secLocalAwayV k f g i a))
    (secLocalAway_v_mul_h k f g i a)
    hh_T

private theorem abstract_pole_bound {A T Tv : Type} [CommRing A] [Nontrivial A]
    [CommRing T] [CommRing Tv]
    (alg : T →+* Tv) (sig : T →+* A) (baseT : A →+* T)
    (uT vT hT : T) (vInv : Tv)
    (hinj : Function.Injective alg)
    (hvh_T : vT * hT = uT ^ 3)
    (hvv : alg vT * vInv = 1)
    (hsig_u : sig uT = 0)
    (hsig_h : sig hT = 1)
    (hsig_base : ∀ r : A, sig (baseT r) = r)
    (d : ℕ) (P Q : Polynomial A) (G : T)
    (hmem : alg uT ^ d * (Polynomial.eval₂ (alg.comp baseT) (alg uT * vInv) P +
        Polynomial.eval₂ (alg.comp baseT) (alg uT * vInv) Q * vInv) = alg G) :
    (∀ p, d < 2 * p → P.coeff p = 0) ∧ (∀ q, d < 2 * q + 3 → Q.coeff q = 0) := by
  classical
  let u : Tv := alg uT
  let AToTAv : A →+* Tv := alg.comp baseT
  let degP : ℕ := if P = 0 then 0 else 2 * P.natDegree
  let degQ : ℕ := if Q = 0 then 0 else 2 * Q.natDegree + 3
  let M : ℕ := max degP degQ
  suffices hMd : M ≤ d by
    refine ⟨fun p hp => ?_, fun q hq => ?_⟩
    · by_cases hP : P = 0
      · simp [hP]
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hle : 2 * P.natDegree ≤ d := by
          have : degP ≤ M := le_max_left _ _
          simp only [degP, hP, ↓reduceIte] at this; omega
        omega
    · by_cases hQ : Q = 0
      · simp [hQ]
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hle : 2 * Q.natDegree + 3 ≤ d := by
          have : degQ ≤ M := le_max_right _ _
          simp only [degQ, hQ, ↓reduceIte] at this; omega
        omega
  by_contra hlt
  push Not at hlt
  let L : T :=
    (∑ p ∈ Finset.range (P.natDegree + 1), baseT (P.coeff p) * uT ^ (M - 2 * p) * hT ^ p) +
    (∑ q ∈ Finset.range (Q.natDegree + 1), baseT (Q.coeff q) * uT ^ (M - (2 * q + 3)) * hT ^ (q + 1))
  have hh_eq : alg hT = u ^ 3 * vInv := by
    have hvh : alg vT * alg hT = u ^ 3 := by
      rw [← map_mul, hvh_T, map_pow]
    calc alg hT = (alg vT * vInv) * alg hT := by rw [hvv, one_mul]
      _ = (alg vT * alg hT) * vInv := by ring
      _ = u ^ 3 * vInv := by rw [hvh]
  have hL_map : alg L = alg (uT ^ (M - d) * G) := by
    rw [map_mul, map_pow, ← hmem]
    have hmul_eq : u ^ (M - d) * (u ^ d * (Polynomial.eval₂ AToTAv (u * vInv) P +
          Polynomial.eval₂ AToTAv (u * vInv) Q * vInv)) =
        u ^ M * Polynomial.eval₂ AToTAv (u * vInv) P +
          u ^ M * (Polynomial.eval₂ AToTAv (u * vInv) Q * vInv) := by
      have hpow : u ^ (M - d) * u ^ d = u ^ M := by rw [← pow_add]; congr 1; omega
      calc _ = (u ^ (M - d) * u ^ d) * (Polynomial.eval₂ AToTAv (u * vInv) P +
              Polynomial.eval₂ AToTAv (u * vInv) Q * vInv) := by ring
        _ = u ^ M * (Polynomial.eval₂ AToTAv (u * vInv) P +
              Polynomial.eval₂ AToTAv (u * vInv) Q * vInv) := by rw [hpow]
        _ = _ := by ring
    rw [hmul_eq, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range,
      Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    simp only [L, map_add, map_sum, map_mul, map_pow]
    congr 1
    · apply Finset.sum_congr rfl; intro p hp
      by_cases hc : P.coeff p = 0
      · simp [hc]
      · have hPne : P ≠ 0 := fun h0 => hc (by simp [h0])
        have hple : 2 * p ≤ M := by
          have h1 : p ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          have h2 : degP ≤ M := le_max_left _ _
          simp only [degP, hPne, ↓reduceIte] at h2; omega
        have hexp : (M - 2 * p) + 3 * p = M + p := by omega
        rw [hh_eq, mul_pow, ← pow_mul, mul_pow]
        calc alg (baseT (P.coeff p)) * u ^ (M - 2 * p) * (u ^ (3 * p) * vInv ^ p)
            = alg (baseT (P.coeff p)) * (u ^ ((M - 2 * p) + 3 * p) * vInv ^ p) := by
                rw [pow_add]; ring
          _ = alg (baseT (P.coeff p)) * (u ^ (M + p) * vInv ^ p) := by rw [hexp]
          _ = u ^ M * (AToTAv (P.coeff p) * (u ^ p * vInv ^ p)) := by
                rw [pow_add]; dsimp only [AToTAv, RingHom.comp_apply]; ring
    · apply Finset.sum_congr rfl; intro q hq
      by_cases hc : Q.coeff q = 0
      · simp [hc]
      · have hQne : Q ≠ 0 := fun h0 => hc (by simp [h0])
        have hqle : 2 * q + 3 ≤ M := by
          have h1 : q ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
          have h2 : degQ ≤ M := le_max_right _ _
          simp only [degQ, hQne, ↓reduceIte] at h2; omega
        have hexp : (M - (2 * q + 3)) + 3 * (q + 1) = M + q := by omega
        rw [hh_eq, mul_pow, ← pow_mul, mul_pow, pow_succ vInv q]
        calc alg (baseT (Q.coeff q)) * u ^ (M - (2 * q + 3)) *
                (u ^ (3 * (q + 1)) * (vInv ^ q * vInv))
            = alg (baseT (Q.coeff q)) * (u ^ ((M - (2 * q + 3)) + 3 * (q + 1)) *
                (vInv ^ q * vInv)) := by rw [pow_add]; ring
          _ = alg (baseT (Q.coeff q)) * (u ^ (M + q) * (vInv ^ q * vInv)) := by rw [hexp]
          _ = u ^ M * (AToTAv (Q.coeff q) * (u ^ q * vInv ^ q) * vInv) := by
                rw [pow_add]; dsimp only [AToTAv, RingHom.comp_apply]; ring
  have hL_eq : L = uT ^ (M - d) * G := hinj hL_map
  have hsig := congrArg sig hL_eq
  have hsub_ne : M - d ≠ 0 := by omega
  simp only [L, map_add, map_sum, map_mul, map_pow, hsig_u, hsig_h, hsig_base,
    one_pow, mul_one, zero_pow hsub_ne, zero_mul] at hsig
  by_cases hpar : M % 2 = 0
  · have hQsum : ∑ q ∈ Finset.range (Q.natDegree + 1),
        Q.coeff q * (0 : A) ^ (M - (2 * q + 3)) = 0 := by
      apply Finset.sum_eq_zero; intro q hq
      by_cases hc : Q.coeff q = 0
      · simp [hc]
      · have hQne : Q ≠ 0 := fun h0 => hc (by simp [h0])
        have hqle : 2 * q + 3 ≤ M := by
          have h1 : q ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
          have h2 : degQ ≤ M := le_max_right _ _
          simp only [degQ, hQne, ↓reduceIte] at h2; omega
        have hne : M - (2 * q + 3) ≠ 0 := by omega
        simp [zero_pow hne]
    rw [hQsum, add_zero] at hsig
    have hPne : P ≠ 0 := by
      intro h0
      have hM : M = degQ := by simp [M, degP, h0]
      by_cases hQ0 : Q = 0
      · simp [hM, degQ, hQ0] at hlt
      · simp only [hM, degQ, hQ0, ↓reduceIte] at hpar; omega
    have hM_eq : M = 2 * P.natDegree := by
      have h1 : degP = 2 * P.natDegree := by simp [degP, hPne]
      have h2 : degQ ≠ M := by
        by_cases hQ0 : Q = 0
        · simp only [degQ, hQ0, ↓reduceIte]; omega
        · simp only [degQ, hQ0, ↓reduceIte]; omega
      rcases max_choice degP degQ with hm | hm
      · exact hm.trans h1
      · exact (h2 hm.symm).elim
    have hPsum : ∑ p ∈ Finset.range (P.natDegree + 1),
        P.coeff p * (0 : A) ^ (M - 2 * p) = P.leadingCoeff := by
      rw [Finset.sum_eq_single P.natDegree]
      · rw [hM_eq, Nat.sub_self, pow_zero, mul_one, Polynomial.leadingCoeff]
      · intro p hp hne
        have hltp : p < P.natDegree :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) hne
        have hsub : M - 2 * p ≠ 0 := by omega
        simp [zero_pow hsub]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
    rw [hPsum] at hsig
    exact hPne (Polynomial.leadingCoeff_eq_zero.mp hsig)
  · have hPsum : ∑ p ∈ Finset.range (P.natDegree + 1),
        P.coeff p * (0 : A) ^ (M - 2 * p) = 0 := by
      apply Finset.sum_eq_zero; intro p hp
      by_cases hc : P.coeff p = 0
      · simp [hc]
      · have hPne : P ≠ 0 := fun h0 => hc (by simp [h0])
        have hple : 2 * p ≤ M := by
          have h1 : p ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          have h2 : degP ≤ M := le_max_left _ _
          simp only [degP, hPne, ↓reduceIte] at h2; omega
        have hne : M - 2 * p ≠ 0 := by omega
        simp [zero_pow hne]
    rw [hPsum, zero_add] at hsig
    have hQne : Q ≠ 0 := by
      intro h0
      have hM : M = degP := by simp [M, degQ, h0]
      by_cases hP0 : P = 0
      · simp [hM, degP, hP0] at hlt
      · simp only [hM, degP, hP0, ↓reduceIte] at hpar; omega
    have hM_eq : M = 2 * Q.natDegree + 3 := by
      have h1 : degQ = 2 * Q.natDegree + 3 := by simp [degQ, hQne]
      have h2 : degP ≠ M := by
        by_cases hP0 : P = 0
        · simp only [degP, hP0, ↓reduceIte]; omega
        · simp only [degP, hP0, ↓reduceIte]; omega
      rcases max_choice degP degQ with hm | hm
      · exact (h2 hm.symm).elim
      · exact hm.trans h1
    have hQsum : ∑ q ∈ Finset.range (Q.natDegree + 1),
        Q.coeff q * (0 : A) ^ (M - (2 * q + 3)) = Q.leadingCoeff := by
      rw [Finset.sum_eq_single Q.natDegree]
      · rw [hM_eq, Nat.sub_self, pow_zero, mul_one, Polynomial.leadingCoeff]
      · intro q hq hne
        have hltq : q < Q.natDegree :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)) hne
        have hsub : M - (2 * q + 3) ≠ 0 := by omega
        simp [zero_pow hsub]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
    rw [hQsum] at hsig
    exact hQne (Polynomial.leadingCoeff_eq_zero.mp hsig)

/-- **Exact pole-order bound in `T_A[1/v]`** (elementary, works in every characteristic and
over singular fibers): if `u^d * (P(u/v) + Q(u/v) * 1/v) ∈ T_A`, then `2 p ≤ d` whenever
`P.coeff p ≠ 0`, and `2 q + 3 ≤ d` whenever `Q.coeff q ≠ 0`. -/
theorem secLocalAway_pole_bound (k : Type) [Field k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) (d : ℕ)
    (P Q : Polynomial (Localization.Away a)) (G : secLocalAwayRing k f g i a)
    (hmem :
      let TAv := Localization.Away (secLocalAwayV k f g i a)
      let alg : secLocalAwayRing k f g i a →+* TAv := algebraMap _ TAv
      let u : TAv := alg (secLocalAwayU k f g i a)
      let vInv : TAv := IsLocalization.Away.invSelf (S := TAv) (secLocalAwayV k f g i a)
      let AToTAv := alg.comp (secLocalAwayBaseHom k f g i a)
      u ^ d * (Polynomial.eval₂ AToTAv (u * vInv) P +
        Polynomial.eval₂ AToTAv (u * vInv) Q * vInv) = alg G) :
    (∀ p, d < 2 * p → P.coeff p = 0) ∧ (∀ q, d < 2 * q + 3 → Q.coeff q = 0) := by
  by_cases hnt : Nontrivial (Localization.Away a)
  · letI := hnt
    let TAv := Localization.Away (secLocalAwayV k f g i a)
    let alg : secLocalAwayRing k f g i a →+* TAv := algebraMap _ TAv
    exact abstract_pole_bound alg
      (secLocalAwaySigmaHom k f g i a)
      (secLocalAwayBaseHom k f g i a)
      (secLocalAwayU k f g i a)
      (secLocalAwayV k f g i a)
      (secLocalAwayH k f g i a)
      (IsLocalization.Away.invSelf (S := TAv) (secLocalAwayV k f g i a))
      (secLocalAway_to_away_v_injective k f g i a)
      (secLocalAway_v_mul_h k f g i a)
      (IsLocalization.Away.mul_invSelf (S := TAv) (secLocalAwayV k f g i a))
      (secLocalAwaySigmaHom_u k f g i a)
      (secLocalAwaySigmaHom_h k f g i a)
      (secLocalAwaySigmaHom_base k f g i a)
      d P Q G hmem
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- Unique expansion of any `z : affWeierstrassRing A f_A g_A` satisfying
`u^d * θ_A z ∈ T_A` in the monomial basis indexed by `Option ↥(Finset.Icc 2 d)`. -/
theorem secLocalAway_expand (k : Type) [Field k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) (d : ℕ)
    (z : affWeierstrassRing (Localization.Away a)
      (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) (dehomP2 k i f))
      (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) (dehomP2 k i g)))
    (hmem :
      let TAv := Localization.Away (secLocalAwayV k f g i a)
      let alg : secLocalAwayRing k f g i a →+* TAv := algebraMap _ TAv
      ∃ G : secLocalAwayRing k f g i a,
        alg (secLocalAwayU k f g i a) ^ d * affToSecLocalAwayV k f g i a z = alg G) :
    let A := Localization.Away a
    let fA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i f)
    let gA := algebraMap (MvPolynomial (Fin 2) k) A (dehomP2 k i g)
    ∃! coeffs : Option ↥(Finset.Icc 2 d) → A,
      z = ∑ o : Option ↥(Finset.Icc 2 d),
        affWeierstrassBaseHom A fA gA (coeffs o) *
          weierstrassMonomial (affWeierstrassX A fA gA) (affWeierstrassY A fA gA) (poleOrder o) := by
  intro A fA gA
  let base := affWeierstrassBaseHom A fA gA
  let xW := affWeierstrassX A fA gA
  let yW := affWeierstrassY A fA gA
  have hsum_PQ : ∀ (c : Option ↥(Finset.Icc 2 d) → A),
      ∃ (P Q : Polynomial A),
        (∑ o : Option ↥(Finset.Icc 2 d), base (c o) * weierstrassMonomial xW yW (poleOrder o)) =
          Polynomial.eval₂ base xW P + Polynomial.eval₂ base xW Q * yW ∧
        P.coeff 0 = c none ∧
        (∀ j : ↥(Finset.Icc 2 d),
          if j.val % 2 = 0 then P.coeff (j.val / 2) = c (some j)
          else Q.coeff ((j.val - 3) / 2) = c (some j)) ∧
        (∀ p, d < 2 * p → P.coeff p = 0) ∧
        (∀ q, d < 2 * q + 3 → Q.coeff q = 0) := by
    intro c
    let P : Polynomial A :=
      Polynomial.C (c none) +
        ∑ j : ↥(Finset.Icc 2 d), if j.val % 2 = 0 then Polynomial.monomial (j.val / 2) (c (some j)) else 0
    let Q : Polynomial A :=
      ∑ j : ↥(Finset.Icc 2 d), if j.val % 2 = 0 then 0 else Polynomial.monomial ((j.val - 3) / 2) (c (some j))
    refine ⟨P, Q, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.sum_option]
      simp only [P, Q, poleOrder, weierstrassMonomial_zero, mul_one,
        Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_finsetSum,
        Finset.sum_mul, ← Finset.sum_add_distrib, add_assoc]
      congr 1
      apply Finset.sum_congr rfl; intro j _
      unfold weierstrassMonomial
      split_ifs <;> simp [Polynomial.eval₂_monomial, mul_assoc]
    · simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff]
      have h0 : ∑ j : ↥(Finset.Icc 2 d),
          (if j.val % 2 = 0 then Polynomial.monomial (j.val / 2) (c (some j)) else 0).coeff 0 = 0 := by
        apply Finset.sum_eq_zero; intro j _
        split_ifs with he
        · have hj := (Finset.mem_Icc.mp j.property).1
          rw [Polynomial.coeff_monomial, ite_eq_right (by omega)]
        · simp
      rw [h0, add_zero]
    · intro j
      have hj := Finset.mem_Icc.mp j.property
      split_ifs with he
      · simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right (by omega : j.val / 2 ≠ 0),
          zero_add, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single j]
        · simp [he, Polynomial.coeff_monomial]
        · intro j' _ hne
          have hj' := Finset.mem_Icc.mp j'.property
          split_ifs with he'
          · rw [Polynomial.coeff_monomial, ite_eq_right]
            intro hdiv
            exact hne (Subtype.ext (by omega))
          · simp
        · intro hnot; exact (hnot (Finset.mem_univ j)).elim
      · simp only [Q, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single j]
        · simp [he, Polynomial.coeff_monomial]
        · intro j' _ hne
          have hj' := Finset.mem_Icc.mp j'.property
          split_ifs with he'
          · simp
          · rw [Polynomial.coeff_monomial, ite_eq_right]
            intro hdiv
            exact hne (Subtype.ext (by omega))
        · intro hnot; exact (hnot (Finset.mem_univ j)).elim
    · intro p hp
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right (by omega : p ≠ 0),
        zero_add, Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero; intro j _
      have hj := Finset.mem_Icc.mp j.property
      split_ifs with he
      · rw [Polynomial.coeff_monomial, ite_eq_right (by omega)]
      · simp
    · intro q hq
      simp only [Q, Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero; intro j _
      have hj := Finset.mem_Icc.mp j.property
      split_ifs with he
      · simp
      · rw [Polynomial.coeff_monomial, ite_eq_right (by omega)]
  obtain ⟨⟨P, Q⟩, hPQ, _⟩ := affWeierstrass_decompose A fA gA z
  obtain ⟨G, hG⟩ := hmem
  let TAv := Localization.Away (secLocalAwayV k f g i a)
  let alg : secLocalAwayRing k f g i a →+* TAv := algebraMap _ TAv
  let vInv : TAv := IsLocalization.Away.invSelf (S := TAv) (secLocalAwayV k f g i a)
  have hθ : affToSecLocalAwayV k f g i a z =
      Polynomial.eval₂ (alg.comp (secLocalAwayBaseHom k f g i a))
          (alg (secLocalAwayU k f g i a) * vInv) P +
        Polynomial.eval₂ (alg.comp (secLocalAwayBaseHom k f g i a))
          (alg (secLocalAwayU k f g i a) * vInv) Q * vInv := by
    rw [hPQ, map_add, map_mul, Polynomial.hom_eval₂, Polynomial.hom_eval₂]
    have hbaseθ : (affToSecLocalAwayV k f g i a).comp base =
        alg.comp (secLocalAwayBaseHom k f g i a) := by
      apply RingHom.ext; intro r
      dsimp only [RingHom.comp_apply, affToSecLocalAwayV, base]
      exact abstractAffToWeierstrass_base _ _ _ _ _ _ _ _ _ _ _ r
    have hxθ : affToSecLocalAwayV k f g i a xW = alg (secLocalAwayU k f g i a) * vInv := by
      dsimp only [affToSecLocalAwayV, xW, alg, vInv]
      exact abstractAffToWeierstrass_X _ _ _ _ _ _ _ _ _ _ _
    have hyθ : affToSecLocalAwayV k f g i a yW = vInv := by
      dsimp only [affToSecLocalAwayV, yW, vInv]
      exact abstractAffToWeierstrass_Y _ _ _ _ _ _ _ _ _ _ _
    rw [hbaseθ, hxθ, hyθ]
  rw [hθ] at hG
  obtain ⟨hPbd, hQbd⟩ := secLocalAway_pole_bound k f g i a d P Q G hG
  let c : Option ↥(Finset.Icc 2 d) → A
    | none => P.coeff 0
    | some j => if j.val % 2 = 0 then P.coeff (j.val / 2) else Q.coeff ((j.val - 3) / 2)
  have huniq : ∀ c₁ c₂ : Option ↥(Finset.Icc 2 d) → A,
      (∑ o, base (c₁ o) * weierstrassMonomial xW yW (poleOrder o)) =
        (∑ o, base (c₂ o) * weierstrassMonomial xW yW (poleOrder o)) → c₁ = c₂ := by
    intro c₁ c₂ heq
    obtain ⟨P₁, Q₁, h1, h10, h1j, _, _⟩ := hsum_PQ c₁
    obtain ⟨P₂, Q₂, h2, h20, h2j, _, _⟩ := hsum_PQ c₂
    have hdiff : Polynomial.eval₂ base xW (P₁ - P₂) + Polynomial.eval₂ base xW (Q₁ - Q₂) * yW = 0 := by
      simp only [Polynomial.eval₂_sub]
      linear_combination h1.symm.trans (heq.trans h2)
    obtain ⟨hPeq, hQeq⟩ := (affWeierstrass_eq_zero_iff A fA gA _ _).mp hdiff
    have hPe : P₁ = P₂ := sub_eq_zero.mp hPeq
    have hQe : Q₁ = Q₂ := sub_eq_zero.mp hQeq
    funext o
    cases o with
    | none => exact h10.symm.trans ((congrArg (fun R : Polynomial A => R.coeff 0) hPe).trans h20)
    | some j =>
      have hj1 := h1j j; have hj2 := h2j j
      by_cases he : j.val % 2 = 0
      · simp only [he, ↓reduceIte] at hj1 hj2
        exact hj1.symm.trans ((congrArg (fun R : Polynomial A => R.coeff (j.val / 2)) hPe).trans hj2)
      · simp only [he, ↓reduceIte] at hj1 hj2
        exact hj1.symm.trans ((congrArg (fun R : Polynomial A => R.coeff ((j.val - 3) / 2)) hQe).trans hj2)
  obtain ⟨Pc, Qc, hPc, hPc0, hPcj, hPcbd, hQcbd⟩ := hsum_PQ c
  have hPeq : Pc = P := by
    apply Polynomial.ext; intro p
    by_cases hp : p = 0
    · subst hp; exact hPc0
    · by_cases hle : 2 * p ≤ d
      · have hj : 2 * p ∈ Finset.Icc 2 d := Finset.mem_Icc.mpr ⟨by omega, hle⟩
        have h := hPcj ⟨2 * p, hj⟩
        simpa [c] using h
      · rw [hPcbd p (by omega), hPbd p (by omega)]
  have hQeq : Qc = Q := by
    apply Polynomial.ext; intro q
    by_cases hle : 2 * q + 3 ≤ d
    · have hj : 2 * q + 3 ∈ Finset.Icc 2 d := Finset.mem_Icc.mpr ⟨by omega, hle⟩
      have h := hPcj ⟨2 * q + 3, hj⟩
      have hmod : (2 * q + 3) % 2 = 1 := by omega
      have hdiv : (2 * q + 3 - 3) / 2 = q := by omega
      simpa [c, hmod, hdiv] using h
    · rw [hQcbd q (by omega), hQbd q (by omega)]
  have hzc : z = ∑ o, base (c o) * weierstrassMonomial xW yW (poleOrder o) := by
    rw [hPQ, hPc, hPeq, hQeq]
  exact ⟨c, hzc, fun c' hc' => huniq c' c (hc'.symm.trans hzc)⟩

/-! ## 5. Exact affine transition identities on `weierstrassGlueSpec k 3 hf hg` -/

theorem affCoordX_transition (k : Type) [CommRing k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (i j : Fin 3) :
    let φ : Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (j, 2))
          (bundleElem k (j, 2) (i, 2))) →+*
        Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
          (bundleElem k (i, 2) (j, 2))) :=
      (weierstrassGlueSpec k 3 hf hg).φ (i, 2) (j, 2)
    let algI := algebraMap (affChartRing k f g i)
      (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
        (bundleElem k (i, 2) (j, 2))))
    let algJ := algebraMap (affChartRing k f g j)
      (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (j, 2))
        (bundleElem k (j, 2) (i, 2))))
    φ (algJ (affCoordX k f g j)) =
      (IsLocalization.Away.invSelf (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
          (bundleElem k (i, 2) (j, 2)))) ^ 6 * algI (affCoordX k f g i) := by
  intro φ algI algJ
  let qij := quotientAwayHom (weierstrassIdeal k f g (i, 2)) (bundleElem k (i, 2) (j, 2))
  have hφ : φ (algJ (affCoordX k f g j)) =
      qij (bundleTrans k 3 (i, 2) (j, 2) (algebraMap (MvPolynomial (Fin 4) k) _ (X 2))) :=
    (bundleGlueSpec k 3).quotient_φ_algebraMap (weierstrassIdeal k f g)
      (weierstrassIdeal_compat k 3 hf hg) (i, 2) (j, 2) (X 2)
  rw [hφ, bundleTrans_algebraMap, ← fiberElem_2_0' k,
    bundleChartToOverlap_fiberElem k 3 (i, 2) (j, 2) 0, fiberElem_2_0' k]
  have hfv : fV k (i, 2) (j, 2) = 1 := by
    have h := fV_mul_fE k (i, 2) (j, 2)
    simpa [fE, fiberElem_self] using h
  simp only [weightExp, pow_zero, one_mul, hfv, mul_one, map_mul, map_pow]
  have hbU : qij (bU k (i, 2) (j, 2)) =
      IsLocalization.Away.invSelf (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
        (bundleElem k (i, 2) (j, 2))) := by
    simp only [bU, fiberElem_self, map_one, one_mul, qij]
    have hmul : qij (IsLocalization.Away.invSelf (bundleElem k (i, 2) (j, 2))) *
        algI (Ideal.Quotient.mk _ (bundleElem k (i, 2) (j, 2))) = 1 := by
      rw [← quotientAwayHom_algebraMap, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
    have hmul' := IsLocalization.Away.mul_invSelf
      (S := Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
        (bundleElem k (i, 2) (j, 2))))
      (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (bundleElem k (i, 2) (j, 2)))
    calc qij (IsLocalization.Away.invSelf (bundleElem k (i, 2) (j, 2)))
        = qij (IsLocalization.Away.invSelf (bundleElem k (i, 2) (j, 2))) * 1 := (mul_one _).symm
      _ = qij (IsLocalization.Away.invSelf (bundleElem k (i, 2) (j, 2))) *
            (algI (Ideal.Quotient.mk _ (bundleElem k (i, 2) (j, 2))) *
              IsLocalization.Away.invSelf (Ideal.Quotient.mk _ (bundleElem k (i, 2) (j, 2)))) := by
            rw [hmul']
      _ = (qij (IsLocalization.Away.invSelf (bundleElem k (i, 2) (j, 2))) *
            algI (Ideal.Quotient.mk _ (bundleElem k (i, 2) (j, 2)))) *
            IsLocalization.Away.invSelf (Ideal.Quotient.mk _ (bundleElem k (i, 2) (j, 2))) := by ring
      _ = _ := by rw [hmul, one_mul]
  rw [hbU, quotientAwayHom_algebraMap]
  rfl

theorem affCoordY_transition (k : Type) [CommRing k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (i j : Fin 3) :
    let φ : Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (j, 2))
          (bundleElem k (j, 2) (i, 2))) →+*
        Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
          (bundleElem k (i, 2) (j, 2))) :=
      (weierstrassGlueSpec k 3 hf hg).φ (i, 2) (j, 2)
    let algI := algebraMap (affChartRing k f g i)
      (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
        (bundleElem k (i, 2) (j, 2))))
    let algJ := algebraMap (affChartRing k f g j)
      (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (j, 2))
        (bundleElem k (j, 2) (i, 2))))
    φ (algJ (affCoordY k f g j)) =
      (IsLocalization.Away.invSelf (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
          (bundleElem k (i, 2) (j, 2)))) ^ 9 * algI (affCoordY k f g i) := by
  intro φ algI algJ
  let qij := quotientAwayHom (weierstrassIdeal k f g (i, 2)) (bundleElem k (i, 2) (j, 2))
  have hφ : φ (algJ (affCoordY k f g j)) =
      qij (bundleTrans k 3 (i, 2) (j, 2) (algebraMap (MvPolynomial (Fin 4) k) _ (X 3))) :=
    (bundleGlueSpec k 3).quotient_φ_algebraMap (weierstrassIdeal k f g)
      (weierstrassIdeal_compat k 3 hf hg) (i, 2) (j, 2) (X 3)
  rw [hφ, bundleTrans_algebraMap, ← fiberElem_2_1' k,
    bundleChartToOverlap_fiberElem k 3 (i, 2) (j, 2) 1, fiberElem_2_1' k]
  have hfv : fV k (i, 2) (j, 2) = 1 := by
    have h := fV_mul_fE k (i, 2) (j, 2)
    simpa [fE, fiberElem_self] using h
  simp only [weightExp, pow_zero, one_mul, hfv, mul_one, map_mul, map_pow]
  have hbU : qij (bU k (i, 2) (j, 2)) =
      IsLocalization.Away.invSelf (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
        (bundleElem k (i, 2) (j, 2))) := by
    simp only [bU, fiberElem_self, map_one, one_mul, qij]
    have hmul : qij (IsLocalization.Away.invSelf (bundleElem k (i, 2) (j, 2))) *
        algI (Ideal.Quotient.mk _ (bundleElem k (i, 2) (j, 2))) = 1 := by
      rw [← quotientAwayHom_algebraMap, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
    have hmul' := IsLocalization.Away.mul_invSelf
      (S := Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
        (bundleElem k (i, 2) (j, 2))))
      (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (bundleElem k (i, 2) (j, 2)))
    calc qij (IsLocalization.Away.invSelf (bundleElem k (i, 2) (j, 2)))
        = qij (IsLocalization.Away.invSelf (bundleElem k (i, 2) (j, 2))) *
            (algI (Ideal.Quotient.mk _ (bundleElem k (i, 2) (j, 2))) *
              IsLocalization.Away.invSelf (Ideal.Quotient.mk _ (bundleElem k (i, 2) (j, 2)))) := by
            rw [hmul', mul_one]
      _ = (qij (IsLocalization.Away.invSelf (bundleElem k (i, 2) (j, 2))) *
            algI (Ideal.Quotient.mk _ (bundleElem k (i, 2) (j, 2)))) *
            IsLocalization.Away.invSelf (Ideal.Quotient.mk _ (bundleElem k (i, 2) (j, 2))) := by ring
      _ = _ := by rw [hmul, one_mul]
  rw [hbU, quotientAwayHom_algebraMap]
  rfl

theorem secToAff_coordX (k : Type) [CommRing k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (i : Fin 3) :
    let φ : Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
          (bundleElem k (i, 2) (i, 1))) →+*
        Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
          (bundleElem k (i, 1) (i, 2))) :=
      (weierstrassGlueSpec k 3 hf hg).φ (i, 1) (i, 2)
    let alg1 := algebraMap (secChartRing k f g i)
      (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
        (bundleElem k (i, 1) (i, 2))))
    let alg2 := algebraMap (affChartRing k f g i)
      (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
        (bundleElem k (i, 2) (i, 1))))
    φ (alg2 (affCoordX k f g i)) =
      alg1 (secU k f g i) *
        IsLocalization.Away.invSelf (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
          (bundleElem k (i, 1) (i, 2))) := by
  intro φ alg1 alg2
  let q := quotientAwayHom (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (i, 2))
  have hφ : φ (alg2 (affCoordX k f g i)) =
      q (bundleTrans k 3 (i, 1) (i, 2) (algebraMap (MvPolynomial (Fin 4) k) _ (X 2))) :=
    (bundleGlueSpec k 3).quotient_φ_algebraMap (weierstrassIdeal k f g)
      (weierstrassIdeal_compat k 3 hf hg) (i, 1) (i, 2) (X 2)
  rw [hφ, bundleTrans_algebraMap, ← fiberElem_2_0' k,
    bundleChartToOverlap_fiberElem k 3 (i, 1) (i, 2) 0]
  have hbe : bE k (i, 1) (i, 2) = 1 := by simp [bE, baseElem_self]
  have hfv : q (fV k (i, 1) (i, 2)) =
      IsLocalization.Away.invSelf (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
        (bundleElem k (i, 1) (i, 2))) := by
    have hmul : q (fV k (i, 1) (i, 2)) *
        alg1 (Ideal.Quotient.mk _ (bundleElem k (i, 1) (i, 2))) = 1 := by
      simp only [fV, baseElem_self, map_one, one_mul, q]
      rw [← quotientAwayHom_algebraMap, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
    have hmul' := IsLocalization.Away.mul_invSelf
      (S := Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
        (bundleElem k (i, 1) (i, 2))))
      (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (i, 2)))
    calc q (fV k (i, 1) (i, 2))
        = q (fV k (i, 1) (i, 2)) * (alg1 _ * IsLocalization.Away.invSelf _) := by rw [hmul', mul_one]
      _ = (q (fV k (i, 1) (i, 2)) * alg1 _) * IsLocalization.Away.invSelf _ := by ring
      _ = _ := by rw [hmul, one_mul]
  have hbu_one : q (bU k (i, 1) (i, 2)) = 1 := by
    have h := congrArg q (bU_mul_bE k (i, 1) (i, 2))
    simpa [hbe] using h
  have hfe0 : fiberElem k 1 0 = X 2 := by
    rw [fiberElem, show (0 : Fin 3) = (p2OtherIdx 1 0).1 from rfl, fiberDehom_X_other]; rfl
  simp only [weightExp, pow_zero, one_mul, map_mul, map_pow, hbu_one, one_pow, hfv, hfe0]
  rw [mul_comm]
  exact congrArg (· * _) (quotientAwayHom_algebraMap (weierstrassIdeal k f g (i, 1))
    (bundleElem k (i, 1) (i, 2)) (X 2))

theorem secToAff_coordY (k : Type) [CommRing k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (i : Fin 3) :
    let φ : Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
          (bundleElem k (i, 2) (i, 1))) →+*
        Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
          (bundleElem k (i, 1) (i, 2))) :=
      (weierstrassGlueSpec k 3 hf hg).φ (i, 1) (i, 2)
    let alg2 := algebraMap (affChartRing k f g i)
      (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
        (bundleElem k (i, 2) (i, 1))))
    φ (alg2 (affCoordY k f g i)) =
      IsLocalization.Away.invSelf (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
        (bundleElem k (i, 1) (i, 2))) := by
  intro φ alg2
  let q := quotientAwayHom (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (i, 2))
  let alg1 := algebraMap (secChartRing k f g i)
    (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
      (bundleElem k (i, 1) (i, 2))))
  have hφ : φ (alg2 (affCoordY k f g i)) =
      q (bundleTrans k 3 (i, 1) (i, 2) (algebraMap (MvPolynomial (Fin 4) k) _ (X 3))) :=
    (bundleGlueSpec k 3).quotient_φ_algebraMap (weierstrassIdeal k f g)
      (weierstrassIdeal_compat k 3 hf hg) (i, 1) (i, 2) (X 3)
  rw [hφ, bundleTrans_algebraMap, ← fiberElem_2_1' k,
    bundleChartToOverlap_fiberElem k 3 (i, 1) (i, 2) 1]
  have hbe : bE k (i, 1) (i, 2) = 1 := by simp [bE, baseElem_self]
  have hbu_one : q (bU k (i, 1) (i, 2)) = 1 := by
    have h := congrArg q (bU_mul_bE k (i, 1) (i, 2))
    simpa [hbe] using h
  have hfv : q (fV k (i, 1) (i, 2)) =
      IsLocalization.Away.invSelf (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
        (bundleElem k (i, 1) (i, 2))) := by
    have hmul : q (fV k (i, 1) (i, 2)) *
        alg1 (Ideal.Quotient.mk _ (bundleElem k (i, 1) (i, 2))) = 1 := by
      simp only [fV, baseElem_self, map_one, one_mul, q]
      rw [← quotientAwayHom_algebraMap, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
    have hmul' := IsLocalization.Away.mul_invSelf
      (S := Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
        (bundleElem k (i, 1) (i, 2))))
      (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (i, 2)))
    calc q (fV k (i, 1) (i, 2))
        = q (fV k (i, 1) (i, 2)) * (alg1 _ * IsLocalization.Away.invSelf _) := by rw [hmul', mul_one]
      _ = (q (fV k (i, 1) (i, 2)) * alg1 _) * IsLocalization.Away.invSelf _ := by ring
      _ = _ := by rw [hmul, one_mul]
  simp only [weightExp, fiberElem_self, pow_zero, one_mul, mul_one, map_mul, map_pow,
    hbu_one, one_pow, hfv, map_one]

theorem secToAff_baseIncl (k : Type) [CommRing k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (i : Fin 3) (p : MvPolynomial (Fin 2) k) :
    let φ : Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
          (bundleElem k (i, 2) (i, 1))) →+*
        Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
          (bundleElem k (i, 1) (i, 2))) :=
      (weierstrassGlueSpec k 3 hf hg).φ (i, 1) (i, 2)
    let alg1 := algebraMap (secChartRing k f g i)
      (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
        (bundleElem k (i, 1) (i, 2))))
    let alg2 := algebraMap (affChartRing k f g i)
      (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2))
        (bundleElem k (i, 2) (i, 1))))
    φ (alg2 (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k p))) =
      alg1 (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k p)) := by
  intro φ alg1 alg2
  let q := quotientAwayHom (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (i, 2))
  have hφ : φ (alg2 (Ideal.Quotient.mk _ (baseIncl k p))) =
      q (bundleTrans k 3 (i, 1) (i, 2) (algebraMap (MvPolynomial (Fin 4) k) _ (baseIncl k p))) :=
    (bundleGlueSpec k 3).quotient_φ_algebraMap (weierstrassIdeal k f g)
      (weierstrassIdeal_compat k 3 hf hg) (i, 1) (i, 2) (baseIncl k p)
  rw [hφ, bundleTrans_algebraMap]
  have hbase : bundleChartToOverlap k 3 (i, 1) (i, 2) (baseIncl k p) =
      algebraMap (MvPolynomial (Fin 4) k) _ (baseIncl k p) := by
    have hbu : bU k (i, 1) (i, 2) = 1 := by
      have h := bU_mul_bE k (i, 1) (i, 2)
      simpa [bE, baseElem_self] using h
    have hcomp : (bundleChartToOverlap k 3 (i, 1) (i, 2)).comp (baseIncl k) =
        (algebraMap (MvPolynomial (Fin 4) k) _).comp (baseIncl k) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro r
        simp only [RingHom.comp_apply]
        rw [show (X r : MvPolynomial (Fin 2) k) = dehomP2 k (i, 2).1 (X (p2OtherIdx i r).1) from
            (dehomP2_X_other k i r).symm,
          bundleChartToOverlap_baseIncl_dehomP2_X, hbu, one_mul]
        rfl
    exact congrArg (fun m => m p) hcomp
  rw [hbase, quotientAwayHom_algebraMap]

/-! ## 6. Evaluation, injectivity, and iterated-localization helpers -/

/-- The `A`-linear combination of Weierstrass monomials indexed by `Option ↥(Finset.Icc 2 d)`
vanishes iff every coefficient vanishes. -/
theorem weierstrassMonomial_sum_eq_zero_iff (A : Type) [CommRing A] (fA gA : A) (d : ℕ)
    (c : Option ↥(Finset.Icc 2 d) → A) :
    (∑ o : Option ↥(Finset.Icc 2 d),
        affWeierstrassBaseHom A fA gA (c o) *
          weierstrassMonomial (affWeierstrassX A fA gA) (affWeierstrassY A fA gA) (poleOrder o)) =
      0 ↔ ∀ o, c o = 0 := by
  constructor
  · intro h
    let P : Polynomial A :=
      Polynomial.C (c none) +
        ∑ j : ↥(Finset.Icc 2 d),
          if j.val % 2 = 0 then Polynomial.monomial (j.val / 2) (c (some j)) else 0
    let Q : Polynomial A :=
      ∑ j : ↥(Finset.Icc 2 d),
        if j.val % 2 = 0 then 0 else Polynomial.monomial ((j.val - 3) / 2) (c (some j))
    have hsum : Polynomial.eval₂ (affWeierstrassBaseHom A fA gA) (affWeierstrassX A fA gA) P +
        Polynomial.eval₂ (affWeierstrassBaseHom A fA gA) (affWeierstrassX A fA gA) Q *
          affWeierstrassY A fA gA = 0 := by
      have heq : (∑ o : Option ↥(Finset.Icc 2 d),
          affWeierstrassBaseHom A fA gA (c o) *
            weierstrassMonomial (affWeierstrassX A fA gA) (affWeierstrassY A fA gA) (poleOrder o)) =
        Polynomial.eval₂ (affWeierstrassBaseHom A fA gA) (affWeierstrassX A fA gA) P +
          Polynomial.eval₂ (affWeierstrassBaseHom A fA gA) (affWeierstrassX A fA gA) Q *
            affWeierstrassY A fA gA := by
        rw [Fintype.sum_option]
        simp only [P, Q, poleOrder, weierstrassMonomial_zero, mul_one,
          Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_finsetSum,
          Finset.sum_mul, ← Finset.sum_add_distrib, add_assoc]
        congr 1
        apply Finset.sum_congr rfl; intro j _
        unfold weierstrassMonomial
        split_ifs <;> simp [Polynomial.eval₂_monomial, mul_assoc]
      exact heq.symm.trans h
    obtain ⟨hP, hQ⟩ := (affWeierstrass_eq_zero_iff A fA gA P Q).mp hsum
    intro o
    cases o with
    | none =>
      have hc0 := congrArg (fun R : Polynomial A => R.coeff 0) hP
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff,
        Polynomial.coeff_zero] at hc0
      have hz : ∑ j : ↥(Finset.Icc 2 d),
          (if j.val % 2 = 0 then Polynomial.monomial (j.val / 2) (c (some j)) else 0).coeff 0 = 0 := by
        apply Finset.sum_eq_zero; intro j _
        split_ifs with he
        · have hj := (Finset.mem_Icc.mp j.property).1
          rw [Polynomial.coeff_monomial, ite_eq_right (by omega)]
        · simp
      rwa [hz, add_zero] at hc0
    | some j =>
      have hj := Finset.mem_Icc.mp j.property
      by_cases he : j.val % 2 = 0
      · have hc := congrArg (fun R : Polynomial A => R.coeff (j.val / 2)) hP
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_C,
          ite_eq_right (by omega : j.val / 2 ≠ 0), zero_add,
          Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
        rw [Finset.sum_eq_single j] at hc
        · simpa [he, Polynomial.coeff_monomial] using hc
        · intro j' _ hne
          have hj' := Finset.mem_Icc.mp j'.property
          split_ifs with he'
          · rw [Polynomial.coeff_monomial, ite_eq_right (fun hdiv => hne (Subtype.ext (by omega)))]
          · simp
        · intro hnot; exact (hnot (Finset.mem_univ j)).elim
      · have hc := congrArg (fun R : Polynomial A => R.coeff ((j.val - 3) / 2)) hQ
        simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
        rw [Finset.sum_eq_single j] at hc
        · simpa [he, Polynomial.coeff_monomial] using hc
        · intro j' _ hne
          have hj' := Finset.mem_Icc.mp j'.property
          split_ifs with he'
          · simp
          · rw [Polynomial.coeff_monomial, ite_eq_right (fun hdiv => hne (Subtype.ext (by omega)))]
        · intro hnot; exact (hnot (Finset.mem_univ j)).elim
  · intro hc; simp [hc]

theorem affChartAwayIso_base (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a p : MvPolynomial (Fin 2) k) :
    let aW : affChartRing k f g i :=
      Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k a)
    let fA := algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) (dehomP2 k i f)
    let gA := algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) (dehomP2 k i g)
    affChartAwayIso k f g i a
        (algebraMap (affChartRing k f g i) (Localization.Away aW)
          (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k p))) =
      affWeierstrassBaseHom (Localization.Away a) fA gA
        (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) p) :=
  affChartAwayFwd_base k f g i a p

theorem affChartAwayIso_coordX (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) :
    let aW : affChartRing k f g i :=
      Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k a)
    let fA := algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) (dehomP2 k i f)
    let gA := algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) (dehomP2 k i g)
    affChartAwayIso k f g i a
        (algebraMap (affChartRing k f g i) (Localization.Away aW) (affCoordX k f g i)) =
      affWeierstrassX (Localization.Away a) fA gA :=
  affChartAwayFwd_coordX k f g i a

theorem affChartAwayIso_coordY (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) :
    let aW : affChartRing k f g i :=
      Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (baseIncl k a)
    let fA := algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) (dehomP2 k i f)
    let gA := algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) (dehomP2 k i g)
    affChartAwayIso k f g i a
        (algebraMap (affChartRing k f g i) (Localization.Away aW) (affCoordY k f g i)) =
      affWeierstrassY (Localization.Away a) fA gA :=
  affChartAwayFwd_coordY k f g i a

theorem affToSecLocalAwayV_base (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) (r : Localization.Away a) :
    let fA := algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) (dehomP2 k i f)
    let gA := algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) (dehomP2 k i g)
    affToSecLocalAwayV k f g i a
        (affWeierstrassBaseHom (Localization.Away a) fA gA r) =
      (algebraMap _ _ : secLocalAwayRing k f g i a →+*
          Localization.Away (secLocalAwayV k f g i a))
        (secLocalAwayBaseHom k f g i a r) := by
  intro fA gA
  dsimp only [affToSecLocalAwayV]
  exact abstractAffToWeierstrass_base _ _ _ _ _ _ _ _ _ _ _ r

theorem affToSecLocalAwayV_X (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) :
    let fA := algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) (dehomP2 k i f)
    let gA := algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) (dehomP2 k i g)
    affToSecLocalAwayV k f g i a
        (affWeierstrassX (Localization.Away a) fA gA) =
      (algebraMap _ _ : secLocalAwayRing k f g i a →+*
          Localization.Away (secLocalAwayV k f g i a))
          (secLocalAwayU k f g i a) *
        IsLocalization.Away.invSelf (S := Localization.Away (secLocalAwayV k f g i a))
          (secLocalAwayV k f g i a) := by
  intro fA gA
  dsimp only [affToSecLocalAwayV]
  exact abstractAffToWeierstrass_X _ _ _ _ _ _ _ _ _ _ _

theorem affToSecLocalAwayV_Y (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) :
    let fA := algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) (dehomP2 k i f)
    let gA := algebraMap (MvPolynomial (Fin 2) k) (Localization.Away a) (dehomP2 k i g)
    affToSecLocalAwayV k f g i a
        (affWeierstrassY (Localization.Away a) fA gA) =
      IsLocalization.Away.invSelf (S := Localization.Away (secLocalAwayV k f g i a))
        (secLocalAwayV k f g i a) := by
  intro fA gA
  dsimp only [affToSecLocalAwayV]
  exact abstractAffToWeierstrass_Y _ _ _ _ _ _ _ _ _ _ _

private def awayMulFwd (R : Type) [CommRing R] (x y : R) :
    Localization.Away (x * y) →+*
      Localization.Away (algebraMap R (Localization.Away y) x) :=
  let S := Localization.Away (algebraMap R (Localization.Away y) x)
  let algR_S : R →+* S := (algebraMap (Localization.Away y) S).comp (algebraMap R _)
  let hx : IsUnit (algR_S x) :=
    IsLocalization.Away.algebraMap_isUnit (S := S) (algebraMap R (Localization.Away y) x)
  let hy : IsUnit (algR_S y) :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away y) y).map
      (algebraMap (Localization.Away y) S)
  Localization.awayLift algR_S (x * y) (by rw [map_mul]; exact hx.mul hy)

/-- Iterated localization equivalence `R[1/(x * y)] ≃+* (R[1/y])[1/x]`. -/
def awayMulEquiv (R : Type) [CommRing R] (x y : R) :
    Localization.Away (x * y) ≃+*
      Localization.Away (algebraMap R (Localization.Away y) x) := by
  let S := Localization.Away (algebraMap R (Localization.Away y) x)
  let fwd : Localization.Away (x * y) →+* S := awayMulFwd R x y
  let hyl : IsUnit (algebraMap R (Localization.Away (x * y)) y) :=
    IsLocalization.Away.isUnit_of_dvd (x * y) (dvd_mul_left y x)
  let hxl : IsUnit (algebraMap R (Localization.Away (x * y)) x) :=
    IsLocalization.Away.isUnit_of_dvd (x * y) (dvd_mul_right x y)
  let bwd1 : Localization.Away y →+* Localization.Away (x * y) :=
    Localization.awayLift (algebraMap R (Localization.Away (x * y))) y hyl
  let bwd : S →+* Localization.Away (x * y) :=
    Localization.awayLift bwd1 (algebraMap R (Localization.Away y) x) (by
      rw [show bwd1 (algebraMap R (Localization.Away y) x) =
          algebraMap R (Localization.Away (x * y)) x from loc_awayLift_eq y _ hyl x]
      exact hxl)
  have hbf : bwd.comp fwd = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (x * y))
    apply RingHom.ext; intro r
    change bwd (awayMulFwd R x y (algebraMap R _ r)) = algebraMap R _ r
    dsimp only [awayMulFwd]
    rw [loc_awayLift_eq]
    change bwd (algebraMap (Localization.Away y) S (algebraMap R _ r)) = algebraMap R _ r
    dsimp only [bwd, bwd1]
    rw [loc_awayLift_eq, loc_awayLift_eq]
  have hfb : fwd.comp bwd = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R (Localization.Away y) x))
    apply IsLocalization.ringHom_ext (Submonoid.powers y)
    apply RingHom.ext; intro r
    change fwd (bwd (algebraMap (Localization.Away y) S (algebraMap R _ r))) =
      algebraMap (Localization.Away y) S (algebraMap R _ r)
    dsimp only [bwd, bwd1]
    rw [loc_awayLift_eq, loc_awayLift_eq]
    dsimp only [fwd, awayMulFwd]
    rw [loc_awayLift_eq]
    rfl
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun z => congrArg (fun φ => φ z) hbf
      right_inv := fun z => congrArg (fun φ => φ z) hfb
      map_mul' := fwd.map_mul
      map_add' := fwd.map_add }

@[simp]
theorem awayMulEquiv_algebraMap (R : Type) [CommRing R] (x y r : R) :
    awayMulEquiv R x y (algebraMap R (Localization.Away (x * y)) r) =
      algebraMap (Localization.Away y)
        (Localization.Away (algebraMap R (Localization.Away y) x))
        (algebraMap R (Localization.Away y) r) := by
  change awayMulFwd R x y (algebraMap R (Localization.Away (x * y)) r) = _
  dsimp only [awayMulFwd]
  rw [loc_awayLift_eq]
  rfl

@[simp]
theorem awayMulEquiv_symm_algebraMap (R : Type) [CommRing R] (x y r : R) :
    (awayMulEquiv R x y).symm
        (algebraMap (Localization.Away y)
          (Localization.Away (algebraMap R (Localization.Away y) x))
          (algebraMap R (Localization.Away y) r)) =
      algebraMap R (Localization.Away (x * y)) r := by
  apply (awayMulEquiv R x y).injective
  simp

/-- Canonical equivalence `secChartRing[1/(a * h_i)] ≃+* secLocalAwayRing k f g i a`. -/
def secLocalAwayRingIso (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) :
    Localization.Away
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k a) * secH k f g i) ≃+*
      secLocalAwayRing k f g i a :=
  awayMulEquiv (secChartRing k f g i)
    (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k a)) (secH k f g i)

/-- Canonical equivalence `secChartRing[1/(a * h_i * v_i)] ≃+* T_A[1/v]`. -/
def secLocalAwayVRingIso (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (a : MvPolynomial (Fin 2) k) :
    Localization.Away
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k a) *
          secH k f g i * secV k f g i) ≃+*
      Localization.Away (secLocalAwayV k f g i a) := by
  let ah : secChartRing k f g i :=
    Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k a) * secH k f g i
  let e1 := awayMulEquiv (secChartRing k f g i) (secV k f g i) ah
  let eSwap : Localization.Away (ah * secV k f g i) ≃+*
      Localization.Away (secV k f g i * ah) :=
    IsLocalization.ringEquivOfRingEquiv
      (M := Submonoid.powers (ah * secV k f g i))
      (T := Submonoid.powers (secV k f g i * ah))
      (Localization.Away (ah * secV k f g i))
      (Localization.Away (secV k f g i * ah))
      (RingEquiv.refl (secChartRing k f g i))
      (by
        rw [Submonoid.map_powers]
        exact congrArg Submonoid.powers (mul_comm ah (secV k f g i)))
  let e1' : Localization.Away (ah * secV k f g i) ≃+*
      Localization.Away (algebraMap (secChartRing k f g i) (Localization.Away ah) (secV k f g i)) :=
    eSwap.trans e1
  let e0 := secLocalAwayRingIso k f g i a
  let e2 : Localization.Away (algebraMap (secChartRing k f g i) (Localization.Away ah) (secV k f g i)) ≃+*
      Localization.Away (secLocalAwayV k f g i a) :=
    IsLocalization.ringEquivOfRingEquiv
      (M := Submonoid.powers (algebraMap (secChartRing k f g i) (Localization.Away ah) (secV k f g i)))
      (T := Submonoid.powers (secLocalAwayV k f g i a))
      (Localization.Away (algebraMap (secChartRing k f g i) (Localization.Away ah) (secV k f g i)))
      (Localization.Away (secLocalAwayV k f g i a))
      e0 (by
        rw [Submonoid.map_powers]
        exact congrArg Submonoid.powers (awayMulEquiv_algebraMap (secChartRing k f g i)
          (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k a))
          (secH k f g i) (secV k f g i)))
  exact e1'.trans e2

theorem secLocalAwayVRingIso_algebraMap (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k)
    (i : Fin 3) (a : MvPolynomial (Fin 2) k) (r : secChartRing k f g i) :
    secLocalAwayVRingIso k f g i a
        (algebraMap (secChartRing k f g i)
          (Localization.Away
            (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k a) *
              secH k f g i * secV k f g i)) r) =
      (algebraMap _ _ : secLocalAwayRing k f g i a →+*
          Localization.Away (secLocalAwayV k f g i a))
        (secLocalAwayRingIso k f g i a
          (algebraMap (secChartRing k f g i)
            (Localization.Away
              (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k a) * secH k f g i))
            r)) := by
  dsimp only [secLocalAwayVRingIso, RingEquiv.trans_apply]
  rw [IsLocalization.ringEquivOfRingEquiv_eq, RingEquiv.refl_apply, awayMulEquiv_algebraMap,
    IsLocalization.ringEquivOfRingEquiv_eq]

end BirkarProblem6.StringTheory.WeierstrassPushforward

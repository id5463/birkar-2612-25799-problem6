import Mathlib.Algebra.Squarefree.Basic
import BirkarProblem6.Rules.CokernelAndMinors
import BirkarProblem6.Rules.FunctionFieldHeight
import BirkarProblem6.StringTheory.Weierstrass7Brane

/-!
# Coefficient divisors `σ + α div(f) + β div(g)` as cokernel divisors

For rational coefficients `α = p/m`, `β = q/m`, the Cartier sum `m α div(f) + m β div(g)`
is the principal divisor of `f^p g^q`, and the full integralized combination is
`m σ + div(f^p g^q)`. This module proves the algebraic/cokernel core: cokernel
`Fitt_0` realization, arbitrary ring-map base change, Weierstrass rescaling invariance
of its principal ideal, nonvanishing and degree bounds, the rational slope identity
`m (4α + 6β) = 4p + 6q`, and a support witness separating it from `Δ`.

Scope: these are exact commutative-algebra and polynomial-height theorems. They do
not yet claim the full scheme-level `S_{Ξ'}` membership of a Birkar divisor rule;
the required slc/lct and semi-ampleness domain is recorded in the companion note.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

open scoped Matrix Polynomial
open Polynomial BirkarProblem6.Rules

universe u v

/-- Principal generator for `p div(f) + q div(g)`. With `m` a common denominator,
`α = p/m`, `β = q/m`, this represents the Cartier part of `m(α div(f) + β div(g))`. -/
def coefficientGenerator {R : Type u} [CommRing R] (p q : ℕ) (f g : R) : R :=
  f ^ p * g ^ q

/-- A `2 × 2` diagonal cokernel presentation whose `Fitt_0` is `⟨f^p g^q⟩`. -/
def coefficientCokernelMatrix {R : Type u} [CommRing R] (p q : ℕ) (f g : R) :
    Matrix (Fin 2) (Fin 2) R :=
  ![![f ^ p, 0], ![0, g ^ q]]

/-- The slope parameter `a = 4α + 6β` of `σ + α div(f) + β div(g)` on a Weierstrass
model, since `div(f) ~ 4L` and `div(g) ~ 6L`. -/
def coefficientSlope (α β : ℚ) : ℚ := 4 * α + 6 * β

/-- Volume coefficient of `σ + a π^*L` at dimension `d`, generalizing the
`12c`-parametrized `weierstrassVolCoeff`. -/
def coefficientVolCoeff (d : ℕ) (a : ℚ) : ℚ := a ^ d - (a - 1) ^ d

/-- Base change of the coefficient generator by any ring homomorphism. -/
theorem map_coefficientGenerator {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (p q : ℕ) (f g : R) :
    φ (coefficientGenerator p q f g) =
      coefficientGenerator p q (φ f) (φ g) := by
  simp [coefficientGenerator]

/-- The diagonal cokernel matrix has determinant `f^p g^q`. -/
theorem coefficientCokernelMatrix_det {R : Type u} [CommRing R]
    (p q : ℕ) (f g : R) :
    (coefficientCokernelMatrix p q f g).det = coefficientGenerator p q f g := by
  rw [Matrix.det_fin_two]
  simp [coefficientCokernelMatrix, coefficientGenerator]

/-- Cokernel realization: `Fitt_0(coker Φ) = ⟨f^p g^q⟩`. -/
theorem maxMinorIdeal_coefficientCokernelMatrix {R : Type u} [CommRing R]
    (p q : ℕ) (f g : R) :
    maxMinorIdeal (coefficientCokernelMatrix p q f g) =
      Ideal.span ({coefficientGenerator p q f g} : Set R) := by
  rw [maxMinorIdeal_square, coefficientCokernelMatrix_det]

/-- The cokernel `Fitt_0` commutes strictly with arbitrary ring-map base change. -/
theorem maxMinorIdeal_coefficientCokernelMatrix_map {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (φ : R →+* S) (p q : ℕ) (f g : R) :
    maxMinorIdeal ((coefficientCokernelMatrix p q f g).map φ) =
      Ideal.span ({coefficientGenerator p q (φ f) (φ g)} : Set S) := by
  rw [← maxMinorIdeal_map, maxMinorIdeal_coefficientCokernelMatrix, Ideal.map_span]
  simp [map_coefficientGenerator]

/-- Weierstrass rescaling multiplies the generator by `u^(4p+6q)`. -/
theorem coefficientGenerator_rescale {R : Type u} [CommRing R]
    (u f g : R) (p q : ℕ) :
    coefficientGenerator p q (u ^ 4 * f) (u ^ 6 * g) =
      u ^ (4 * p + 6 * q) * coefficientGenerator p q f g := by
  simp only [coefficientGenerator, mul_pow, pow_mul, pow_add]
  ring

/-- For a unit rescaling parameter `u`, the principal Cartier divisor is unchanged. -/
theorem span_coefficientGenerator_rescale {R : Type u} [CommRing R]
    {u : R} (hu : IsUnit u) (p q : ℕ) (f g : R) :
    Ideal.span ({coefficientGenerator p q (u ^ 4 * f) (u ^ 6 * g)} : Set R) =
      Ideal.span ({coefficientGenerator p q f g} : Set R) := by
  rw [coefficientGenerator_rescale]
  exact Ideal.span_singleton_mul_left_unit (hu.pow (4 * p + 6 * q)) _

/-- Nonvanishing for nonzero section data over a domain. -/
theorem coefficientGenerator_ne_zero {R : Type u} [CommRing R] [NoZeroDivisors R]
    (p q : ℕ) {f g : R} (hf : f ≠ 0) (hg : g ≠ 0) :
    coefficientGenerator p q f g ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ hg)

/-- Rational slope clears the common denominator to the integer weight `4p + 6q`. -/
theorem mul_coefficientSlope_ratio {m p q : ℕ} (hm : 0 < m) :
    (m : ℚ) * coefficientSlope ((p : ℚ) / m) ((q : ℚ) / m) =
      ((4 * p + 6 * q : ℕ) : ℚ) := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold coefficientSlope
  push_cast
  field_simp [hm']

/-- Degree bound of the principal coefficient generator in terms of the input height `H`.
After dividing by `m`, the effective slope is `4α + 6β`. -/
theorem coefficientGenerator_natDegree_le {k : Type u} [CommRing k]
    (f g : k[X]) (p q H : ℕ) (hf : f.natDegree ≤ 4 * H) (hg : g.natDegree ≤ 6 * H) :
    (coefficientGenerator p q f g).natDegree ≤ (4 * p + 6 * q) * H := by
  unfold coefficientGenerator
  calc
    (f ^ p * g ^ q).natDegree ≤ (f ^ p).natDegree + (g ^ q).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ p * f.natDegree + q * g.natDegree :=
      Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le
    _ ≤ p * (4 * H) + q * (6 * H) :=
      Nat.add_le_add (Nat.mul_le_mul_left p hf) (Nat.mul_le_mul_left q hg)
    _ = (4 * p + 6 * q) * H := by ring

/-- Direct closed-point multiplicity consequence of the generator degree bound. -/
theorem coefficientGenerator_closed_points_le {k : Type u} [Field k] [DecidableEq k[X]]
    (f g : k[X]) (p q H : ℕ) (hf : f.natDegree ≤ 4 * H) (hg : g.natDegree ≤ 6 * H)
    (hgen : coefficientGenerator p q f g ≠ 0)
    (S : Finset k[X]) (hirr : ∀ s ∈ S, Irreducible s)
    (hpair : Set.Pairwise (S : Set k[X]) fun a b => ¬ Associated a b) :
    ∑ s ∈ S, (emultiplicity s (coefficientGenerator p q f g)).toNat * s.natDegree ≤
      (4 * p + 6 * q) * H :=
  (sum_irreducible_ord_deg_le _ hgen S hirr hpair).trans
    (coefficientGenerator_natDegree_le f g p q H hf hg)

/-- Positivity of the generalized self-intersection coefficient for `a > 1`, `d ≥ 1`. -/
theorem coefficientVolCoeff_pos {d : ℕ} {a : ℚ} (hd : 1 ≤ d) (ha : 1 < a) :
    0 < coefficientVolCoeff d a := by
  unfold coefficientVolCoeff
  have h0 : 0 < a - 1 := by linarith
  have hlt : a - 1 < a := by linarith
  have hp : (a - 1) ^ d < a ^ d := pow_lt_pow_left₀ hlt h0.le (by omega)
  linarith

/-- The distinguished K3 candidate `(α, β) = (1/4, 1/6)`: slope `a = 2` and the same
class/volume scale as the earlier `c = 1/6` discriminant combination, while its
support is controlled by `V(f)` and `V(g)` rather than `V(Δ)`. -/
theorem coefficient_k3_candidate_table :
    coefficientSlope (1 / 4) (1 / 6) = 2 ∧
      coefficientVolCoeff 2 (coefficientSlope (1 / 4) (1 / 6)) = 3 ∧
      2 * coefficientVolCoeff 2 (coefficientSlope (1 / 4) (1 / 6)) = 6 ∧
      weierstrassVolCoeff 2 (1 / 6) = 3 := by
  norm_num [coefficientSlope, coefficientVolCoeff, weierstrassVolCoeff]

/-- Concrete support separation over `ℚ[X]`: for `f = X`, `g = X + 1` (both nonzero),
the generator vanishes at `X = 0` while `Δ(f,g)` evaluates to `27` there; hence
their principal ideals — and thus their principal divisors — differ. -/
theorem coefficientGenerator_span_ne_discriminant_example :
    Ideal.span ({coefficientGenerator 1 1 (Polynomial.X : ℚ[X]) (Polynomial.X + 1)} :
        Set ℚ[X]) ≠
      Ideal.span ({weierstrassDiscriminant (Polynomial.X : ℚ[X]) (Polynomial.X + 1)} :
        Set ℚ[X]) := by
  intro hEq
  have hmem : weierstrassDiscriminant (Polynomial.X : ℚ[X]) (Polynomial.X + 1) ∈
      Ideal.span ({coefficientGenerator 1 1 (Polynomial.X : ℚ[X]) (Polynomial.X + 1)} :
        Set ℚ[X]) := by
    rw [hEq]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨q, hq⟩
  have hev := congrArg (fun p : ℚ[X] => p.eval 0) hq
  norm_num [coefficientGenerator, weierstrassDiscriminant] at hev

/-- Domain condition for reduced, non-overlapping coefficient supports: `f` and `g`
are squarefree and have no common factor, hence no common zero in a field extension. -/
def coefficientSncInput {k : Type u} [Field k] (f g : k[X]) : Prop :=
  Squarefree f ∧ Squarefree g ∧ IsCoprime f g

private theorem eval_right_ne_zero_of_isCoprime {k : Type u} [Field k]
    {f g : k[X]} (hcop : IsCoprime f g) {r : k} (hf : f.eval r = 0) :
    g.eval r ≠ 0 := by
  rcases hcop with ⟨a, b, hab⟩
  intro hg
  have hev := congrArg (fun p : k[X] => p.eval r) hab
  simp [hf, hg] at hev

private theorem eval_left_ne_zero_of_isCoprime {k : Type u} [Field k]
    {f g : k[X]} (hcop : IsCoprime f g) {r : k} (hg : g.eval r = 0) :
    f.eval r ≠ 0 := by
  exact eval_right_ne_zero_of_isCoprime hcop.symm hg

/-- At a zero of `f` that is not a zero of `g`, `Δ = 4f³ + 27g²` is nonzero in
characteristic not dividing `27`. -/
theorem weierstrassDiscriminant_eval_ne_zero_of_f_root {k : Type u} [Field k]
    (h27 : (27 : k) ≠ 0) {f g : k[X]} (hcop : IsCoprime f g) {r : k}
    (hf : f.eval r = 0) : (weierstrassDiscriminant f g).eval r ≠ 0 := by
  intro hz
  apply eval_right_ne_zero_of_isCoprime hcop hf
  have hev : (4 : k) * f.eval r ^ 3 + (27 : k) * g.eval r ^ 2 = 0 := by
    simpa [weierstrassDiscriminant] using hz
  rw [hf] at hev
  simp only [zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, zero_add] at hev
  have hg2 : g.eval r ^ 2 = 0 := (mul_eq_zero.mp hev).resolve_left h27
  by_contra hgne
  exact (pow_ne_zero 2 hgne) hg2

/-- At a zero of `g` that is not a zero of `f`, `Δ` is nonzero in characteristic
not dividing `4`. -/
theorem weierstrassDiscriminant_eval_ne_zero_of_g_root {k : Type u} [Field k]
    (h4 : (4 : k) ≠ 0) {f g : k[X]} (hcop : IsCoprime f g) {r : k}
    (hg : g.eval r = 0) : (weierstrassDiscriminant f g).eval r ≠ 0 := by
  intro hz
  apply eval_left_ne_zero_of_isCoprime hcop hg
  have hev : (4 : k) * f.eval r ^ 3 + (27 : k) * g.eval r ^ 2 = 0 := by
    simpa [weierstrassDiscriminant] using hz
  rw [hg] at hev
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add, add_zero] at hev
  have hf3 : f.eval r ^ 3 = 0 := (mul_eq_zero.mp hev).resolve_left h4
  by_contra hfne
  exact (pow_ne_zero 3 hfne) hf3

/-- Under the squarefree / coprime domain condition and `2,3 ≠ 0`, every root of
the positive-exponent generator `f^p g^q` has nonzero discriminant. Hence the
coefficient boundary components only meet smooth elliptic fibers, and the two
families of components have disjoint supports. -/
theorem coefficientSncInput_disc_ne_zero_at_generator_root {k : Type u} [Field k]
    (h4 : (4 : k) ≠ 0) (h27 : (27 : k) ≠ 0) {f g : k[X]}
    (hdom : coefficientSncInput f g) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {r : k} (hroot : (coefficientGenerator p q f g).eval r = 0) :
    (weierstrassDiscriminant f g).eval r ≠ 0 := by
  have hprod : f.eval r ^ p * g.eval r ^ q = 0 := by
    simpa [coefficientGenerator] using hroot
  by_cases hf : f.eval r = 0
  · exact weierstrassDiscriminant_eval_ne_zero_of_f_root h27 hdom.2.2 hf
  · have hg : g.eval r = 0 := by
      by_contra hgne
      exact (mul_ne_zero (pow_ne_zero p hf) (pow_ne_zero q hgne)) hprod
    exact weierstrassDiscriminant_eval_ne_zero_of_g_root h4 hdom.2.2 hg

/-- Target coefficient scale `c' = 1/m` for the integralized divisor `N_R`. -/
def coefficientTargetC (m : ℕ) : ℚ := 1 / (m : ℚ)

/-- When `K_X + B ≡ 0`, the contraction is constant and zero-dimensional general
fibers have `vol(D|_F) = 1` by the paper's convention, so `Γ' = {1}`. -/
def coefficientTargetGamma : Finset ℚ := {1}

/-- Target polynomial `σ'(t) = v · t^d` for `K_X + B ≡ 0` and `v = (D_R)^d`. -/
noncomputable def coefficientTargetSigma (d : ℕ) (v : ℚ) : ℚ[X] :=
  Polynomial.C v * Polynomial.X ^ d

theorem coefficientTargetC_pos {m : ℕ} (hm : 0 < m) : 0 < coefficientTargetC m := by
  unfold coefficientTargetC
  positivity

theorem coefficientTargetSigma_eval (d : ℕ) (v t : ℚ) :
    (coefficientTargetSigma d v).eval t = v * t ^ d := by
  simp [coefficientTargetSigma]

theorem coefficientTargetSigma_pos {d : ℕ} {v t : ℚ} (hv : 0 < v) (ht : 0 < t) :
    0 < (coefficientTargetSigma d v).eval t := by
  rw [coefficientTargetSigma_eval]
  exact mul_pos hv (pow_pos ht d)

theorem coefficientTarget_k3_polynom :
    coefficientTargetC 12 = 1 / 12 ∧
      coefficientTargetGamma = {1} ∧
      coefficientTargetSigma 2 6 = Polynomial.C (6 : ℚ) * Polynomial.X ^ 2 := by
  refine ⟨?_, rfl, rfl⟩
  norm_num [coefficientTargetC]

/-- Coefficient membership for `D_R` itself: on `σ` its coefficient is `1`, on
`V(f)` it is `α = p/m`, and on `V(g)` it is `β = q/m`; all lie in `Φ_{1/m}`. -/
theorem coefficient_boundary_coefficients_mem_phiSet {m p q : ℕ} (hm : 0 < m) :
    (1 : ℚ) ∈ BirkarProblem6.Core.PhiSet (1 / (m : ℚ)) ∧
      ((p : ℚ) / m) ∈ BirkarProblem6.Core.PhiSet (1 / (m : ℚ)) ∧
      ((q : ℚ) / m) ∈ BirkarProblem6.Core.PhiSet (1 / (m : ℚ)) := by
  refine ⟨BirkarProblem6.Core.nat_mem_phiSet_inv m 1 hm, ?_, ?_⟩
  · refine ⟨p, ?_⟩
    ring
  · refine ⟨q, ?_⟩
    ring

/-- Explicit arithmetic interval for `t·D_R` on the SNC domain. If the weighted sum
of boundary coefficients after scaling is `< 1`, then every individual coefficient
among `t`, `tα`, `tβ` is nonnegative and `< 1`, exactly the hypotheses needed by the
SNC klt theorem on smooth geometric fibers. -/
theorem coefficient_small_t_boundary_lt_one {α β t : ℚ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (ht0 : 0 ≤ t)
    (ht : t * (1 + α + β) < 1) :
    (0 ≤ t ∧ t < 1) ∧
      (0 ≤ t * α ∧ t * α < 1) ∧
      (0 ≤ t * β ∧ t * β < 1) := by
  have hαt : 0 ≤ t * α := mul_nonneg ht0 hα
  have hβt : 0 ≤ t * β := mul_nonneg ht0 hβ
  have hsum : t * (1 + α + β) = t + t * α + t * β := by ring
  rw [hsum] at ht
  constructor
  · exact ⟨ht0, by nlinarith⟩
  · constructor
    · exact ⟨hαt, by nlinarith⟩
    · exact ⟨hβt, by nlinarith⟩

/-- Concrete small-`t` witness for `α = 1/4`, `β = 1/6`: `t = 1/2` gives coefficients
`1/2` (on `σ`), `1/8` (on `V(f)`), and `1/12` (on `V(g)`), all in `[0,1)`. -/
theorem coefficient_k3_small_t_witness :
    (1 / 2 : ℚ) * (1 + (1 / 4 : ℚ) + (1 / 6 : ℚ)) < 1 ∧
      (0 ≤ (1 / 2 : ℚ) ∧ (1 / 2 : ℚ) < 1) ∧
      (0 ≤ (1 / 8 : ℚ) ∧ (1 / 8 : ℚ) < 1) ∧
      (0 ≤ (1 / 12 : ℚ) ∧ (1 / 12 : ℚ) < 1) := by
  norm_num

end BirkarProblem6.StringTheory

end

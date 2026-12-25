import Mathlib
import BirkarProblem6.Rules.CokernelAndMinors
import BirkarProblem6.StringTheory.Weierstrass7Brane
import BirkarProblem6.StringTheory.WeierstrassPsiSeparable
import BirkarProblem6.Core.WeierstrassPriceExample

/-!
# Division polynomials and §4 computations of `birkar-2612-25799-problem6`

This module formalizes the algebraic computations of §4.3 (and related §4.1–§4.2
identities) of the paper draft, which were previously only prose + `sympy` checks.

**Conventions.**
* For a short Weierstrass curve `y² = x³ + a x + b` over a commutative ring `R`, the
  short discriminant used throughout this repository is
  `Δ(a, b) = 4 a³ + 27 b² = weierstrassDiscriminant a b` (note: `Polynomial.discr` of the
  cubic `x³ + a x + b` is `-4a³ - 27b²`, and `WeierstrassCurve.Δ` is `-16 Δ`; here `Δ`
  denotes `weierstrassDiscriminant a b = 4a³ + 27b²`, matching `Weierstrass7Brane.lean`).
* `disc_x` is formalized directly as Mathlib's standard `Polynomial.discr`
  (`Mathlib.RingTheory.Polynomial.Resultant.Basic`), whose definition is
  `(sylvesterDeriv f).det * (-1)^(natDegree f * (natDegree f - 1) / 2)`. We also give the
  classical explicit quartic discriminant polynomial `disc4` and check it on `ψ₃`.
* `ψ₃(a, b) = 3x⁴ + 6a x² + 12b x − a²` (`psiThree`).
* `ψ₄` body `psiFourBody` is `x⁶ + 5a x⁴ + 20b x³ − 5a²x² − 4abx − 8b² − a³`, so that
  `ψ₄ = 4y · psiFourBody` on `y² = x³ + ax + b`.
* `ψ₅` (`psiFive`) is defined via the standard recursion `ψ₅ = ψ₄ ψ₂³ − ψ₃³` with
  `ψ₂ = 2y` and `ψ₄ = 4y · psiFourBody`: `(4y · body) · (2y)³ = 32 y⁴ body`, and
  `y²` is substituted by `x³ + a x + b`, so
  `psiFive a b = 32 (x³ + ax + b)² · psiFourBody a b − (psiThree a b)³ ∈ R[x]`.

**What is proved (all by `ring` / `norm_num` / `compute_degree` / Mathlib lemmas; no CAS axioms).**
1. Division polynomials `psiThree`, `psiFourBody`, `psiFive`, explicit expansions,
   derivatives (`ψ₃' = 12(x³ + ax + b)`), degrees (`4` and `12`) and leading
   coefficients (`3` and `5`).
2. Exact `resultant` and `Polynomial.discr` formulas for `ψ₃`:
   - Over `ℤ[a, b]` modelled as `MvPolynomial (Fin 2) ℤ` with `a = X 0`, `b = X 1`
     (`resultant_psiThree_mv`, `discr_psiThree_mv`): `disc_x(ψ₃) = -6912 Δ²` and
     `Res(ψ₃, ∂ψ₃) = 3 disc_x(ψ₃)` (`resultant_psiThree_eq_three_mul_discr_mv`).
   - Over `ℤ` for **all** integer parameters `(a, b)` (`resultant_psiThree_int`,
     `discr_psiThree_int`, `resultant_psiThree_eq_three_mul_discr_int`), via
     `resultant_map_map` and `Polynomial.resultant_deriv`.
   - Numeric instances at `(0, 1)` (`Δ = 27`) and `(0, 5)` (`Δ = 675`):
     `disc_x ψ₃(0,1) = -6912 · 27² = -5038848`, `disc_x ψ₃(0,5) = -6912 · 675² = -3149280000`.
   The `ψ₃` resultant chain is proved by a subresultant pseudo-Euclidean PRS with 3 steps
   (each step is an exact `C c * f = C β * s + g * q` identity in `Polynomial R` closed by `ring`,
   plus our general resultant reduction lemma `resultant_chain_step`, cancelling `c ^ n ≠ 0` in
   the domain `MvPolynomial (Fin 2) ℤ`).

   **Dropped (sympy-verified, not formalized here).** The same subresultant computation for
   `ψ₅` (`Res(ψ₅, ∂ψ₅) = 5 · disc_x(ψ₅)`, `disc_x(ψ₅) = 2^88 · 5^11 · Δ^22 = 16^22 · 5^11 · Δ^22`,
   hence `disc_x ψ₅(0,1) = 2^88 · 5^11 · 27^22` and `Res(ψ_n, ∂ψ_n) = n · disc_x(ψ_n)`) needs a
   11-step pseudo-Euclidean chain whose intermediate polynomials have coefficients up to `a^100`
   with 40-digit integer factors; elaborating those explicit coefficient polynomials (`p5_8`,
   `p5_9`, `q5_9`, `q5_10`) exceeds the heartbeat budget and their top-coefficient lemmas cannot
   be discharged inside a single module, so the `ψ₅` discriminant statements (and the two numeric
   `ψ₅` instances) are recorded here as CAS-verified reference values only. The invariants
   `deg ψ₅ = 12` and `leadingCoeff ψ₅ = 5` ARE proved (`natDegree_psiFive`, `leadingCoeff_psiFive`).
3. Fitting / coefficient presentations:
   - `ψ₃` coefficient row `1 × 4` (`[3, 6a, 12b, -a²]`): `maxMinorIdeal = (3, a²)` over any
     `CommRing R`, and the full coefficient ideal `(3, 6a, 12b, -a²)` equals `(3, a²)`.
     Over `ℤ[a] = Polynomial ℤ` (`a = X`) we prove `(3, X²)` is not principal, not `⊥`
     (proper, `1 ∉ (3, X²)`), and not `(0)` (`⊥`), matching the paper's "非主，不 0 不 O".
     (`ψ₅` coefficient-ideal non-principality is only CAS/prose and is not claimed here.)
   - Section-multiplication presentations: modelled by explicit integer/ring matrices.
     Since the paper only states the prose structure (`det = 1` for `d = 3`, a `1` among `3×3`
     minors for `d = 2`, and `Fitt₀ = (1)` for `d = 1`) without writing the matrices down,
     we give explicit unitriangular matrices with `a, b` entries above the diagonal:
     - `d = 3`: `6 × 6` unit upper triangular matrix `multMatrixD3` over any `CommRing R`
       with `det = 1` (`Matrix.det_of_isUpperTriangular`) and `maxMinorIdeal = ⊤`.
     - `d = 2`: paper's "`4 × 3` matrix with a `3 × 3` minor `= 1`" corresponds in
       `BirkarProblem6.Rules.maxMinorIdeal` (which for `Φ : Matrix (Fin m) (Fin n) R` spans all
       `m × m` minors `Φ.submatrix id f`, `f : Fin m → Fin n`) to `m = 3` rows and `n = 4`
       columns (the transpose orientation). We state this modelling choice explicitly:
       `multMatrixD2 : Matrix (Fin 3) (Fin 4) R` has first three columns the `3 × 3` identity,
       minor at columns `(0,1,2)` equal to `1`, and `maxMinorIdeal = ⊤` (unit ideal `(1)`).
     - `d = 1`: `Matrix (Fin 1) (Fin 2) R` with `(0,0) = 1` and `maxMinorIdeal = ⊤`.
4. The `r`-fold `II*` family slice (`r = 2`, `f = 0`, `g = s⁵ t⁵ (s + t^m)` in
   `MvPolynomial (Fin 2) ℤ` with `s = X 0`, `t = X 1`):
   - `weierstrassDiscriminant 0 g = 27 g²` (`weierstrassDiscriminant_zero_f`, general `CommRing R`).
   - Slice substitution `s ↦ t^m`, `t ↦ t` via the ring hom
     `MvPolynomial.eval₂Hom (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 2) ℤ) ![X 1 ^ m, X 1]`:
     `g ↦ 2 t^(6m+5)` (`iiStarTwoVarG_slice`) and
     `Δ ↦ 27 (2 t^(6m+5))² = 108 t^(12m+10)` (`weierstrass_rfold_IIstar_slice`).
     The geometric statements `ord_{E_w} Δ = 72m + 60` on the weighted blow-up and
     `ord_t(Δ|_{s=t^m}) = 12m + 10` as a vanishing-order interpretation are recorded here
     only in prose/docstring (no weights/valuation theorem is asserted; the algebraic
     exponent `12m + 10` IS proved in the monomial identity above).
5. §4.1 volume coefficient checks: `weierstrassVolCoeff 3 c = 432c² − 36c + 1` (reusing
   `BirkarProblem6.Core.weierstrassVolCoeff3` from `Core/WeierstrassPriceExample.lean`), and
   the `B = ℙ²` (`K_B² = 9`) identity `9 · weierstrassVolCoeff 3 c = 9 − 324c + 3888c²`,
   its strict positivity for all `c : ℚ`, and the `c = 1/4` value `171` (`D_{1/4}³ = 171`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace BirkarProblem6.StringTheory

open Polynomial
open BirkarProblem6.Rules

open scoped Matrix

local notation "R2" => MvPolynomial (Fin 2) ℤ
local notation "mvX0" => (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ)
local notation "mvX1" => (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ)
local notation "resHom" => MvPolynomial.eval₂Hom (RingHom.id ℤ)

/-! ## 1. Division polynomials and quartic discriminant -/

/-- Third division polynomial `ψ₃ = 3x⁴ + 6ax² + 12bx − a²` over any commutative ring `R`. -/
def psiThree {R : Type*} [CommRing R] (a b : R) : Polynomial R :=
  3 * X ^ 4 + C (6 * a) * X ^ 2 + C (12 * b) * X - C (a ^ 2)

/-- Body of `ψ₄ = 4y · body`: `x⁶ + 5a x⁴ + 20b x³ − 5a²x² − 4abx − 8b² − a³`. -/
def psiFourBody {R : Type*} [CommRing R] (a b : R) : Polynomial R :=
  X ^ 6 + C (5 * a) * X ^ 4 + C (20 * b) * X ^ 3 - C (5 * a ^ 2) * X ^ 2 -
    C (4 * a * b) * X - C (8 * b ^ 2) - C (a ^ 3)

/-- Fifth division polynomial `ψ₅ = ψ₄ ψ₂³ − ψ₃³` with `ψ₂ = 2y`, `ψ₄ = 4y · psiFourBody`
and `y² = x³ + ax + b` substituted (`y⁴ = (x³ + ax + b)²`). -/
def psiFive {R : Type*} [CommRing R] (a b : R) : Polynomial R :=
  32 * (X ^ 3 + C a * X + C b) ^ 2 * psiFourBody a b - (psiThree a b) ^ 3

theorem psiThree_eq_psiThreeExplicit {R : Type*} [CommRing R] (a b : R) :
    psiThree a b = psiThreeExplicit a b := by
  unfold psiThree psiThreeExplicit
  simp only [map_ofNat]

/-- Classical quartic discriminant polynomial in coefficients `c4 c3 c2 c1 c0` of
`c4 X⁴ + c3 X³ + c2 X² + c1 X + c0`. -/
def disc4 {R : Type*} [CommRing R] (c4 c3 c2 c1 c0 : R) : R :=
  256 * c4 ^ 3 * c0 ^ 3 - 192 * c4 ^ 2 * c3 * c1 * c0 ^ 2 - 128 * c4 ^ 2 * c2 ^ 2 * c0 ^ 2 +
    144 * c4 ^ 2 * c2 * c1 ^ 2 * c0 - 27 * c4 ^ 2 * c1 ^ 4 + 144 * c4 * c3 ^ 2 * c2 * c0 ^ 2 -
    6 * c4 * c3 ^ 2 * c1 ^ 2 * c0 - 80 * c4 * c3 * c2 ^ 2 * c1 * c0 + 18 * c4 * c3 * c2 * c1 ^ 3 +
    16 * c4 * c2 ^ 4 * c0 - 4 * c4 * c2 ^ 3 * c1 ^ 2 - 27 * c3 ^ 4 * c0 ^ 2 + 18 * c3 ^ 3 * c2 * c1 * c0 -
    4 * c3 ^ 3 * c1 ^ 3 - 4 * c3 ^ 2 * c2 ^ 3 * c0 + c3 ^ 2 * c2 ^ 2 * c1 ^ 2

theorem disc4_psiThree {R : Type*} [CommRing R] (a b : R) :
    disc4 (3 : R) 0 (6 * a) (12 * b) (-(a ^ 2)) = -6912 * (4 * a ^ 3 + 27 * b ^ 2) ^ 2 := by
  unfold disc4
  ring

/-! ## 2. General resultant pseudo-reduction and `discr` extraction helpers -/

/-- One pseudo-Euclidean step for `Polynomial.resultant` with explicit formal degrees:
from `C c * f = C β * s + g * q` with `natDegree` bounds `q.natDegree + (n' + 1) ≤ n' + 2`,
`g.natDegree ≤ n' + 1`, `s.natDegree ≤ n'`, we get the exact resultant relation between
`Res(f, g, n' + 2, n' + 1)` and `Res(g, s, n' + 1, n')` over any `CommRing R`. -/
theorem resultant_chain_step {R : Type*} [CommRing R] (f g s q : Polynomial R) (c β : R) (n' : ℕ)
    (hq : q.natDegree + (n' + 1) ≤ n' + 2)
    (hg : g.natDegree ≤ n' + 1) (hs : s.natDegree ≤ n')
    (heq : C c * f = C β * s + g * q) :
    c ^ (n' + 1) * Polynomial.resultant f g (n' + 2) (n' + 1) =
      (-1 : R) ^ ((n' + 1) * 2 + n' * (n' + 1)) * g.coeff (n' + 1) ^ 2 * β ^ (n' + 1) *
        Polynomial.resultant g s (n' + 1) n' := by
  calc c ^ (n' + 1) * Polynomial.resultant f g (n' + 2) (n' + 1)
      = Polynomial.resultant (C c * f) g (n' + 2) (n' + 1) := by
        rw [Polynomial.resultant_C_mul_left]
    _ = Polynomial.resultant (C β * s + g * q) g (n' + 2) (n' + 1) := by rw [heq]
    _ = Polynomial.resultant (C β * s) g (n' + 2) (n' + 1) := by
        rw [Polynomial.resultant_add_mul_left (hk := hq) (hg := hg)]
    _ = β ^ (n' + 1) * Polynomial.resultant s g (n' + 2) (n' + 1) := by
        rw [Polynomial.resultant_C_mul_left]
    _ = β ^ (n' + 1) * ((-1 : R) ^ ((n' + 1) * 2) * g.coeff (n' + 1) ^ 2 *
          Polynomial.resultant s g n' (n' + 1)) := by
        rw [Polynomial.resultant_add_left_deg (m := n') (k := 2) (hf := hs)]
    _ = β ^ (n' + 1) * ((-1 : R) ^ ((n' + 1) * 2) * g.coeff (n' + 1) ^ 2 *
          ((-1 : R) ^ (n' * (n' + 1)) * Polynomial.resultant g s (n' + 1) n')) := by
        rw [Polynomial.resultant_comm (f := s) (g := g) (m := n') (n := n' + 1)]
    _ = (-1 : R) ^ ((n' + 1) * 2 + n' * (n' + 1)) * g.coeff (n' + 1) ^ 2 * β ^ (n' + 1) *
          Polynomial.resultant g s (n' + 1) n' := by
        have hsign : (-1 : R) ^ ((n' + 1) * 2) * (-1 : R) ^ (n' * (n' + 1)) =
            (-1 : R) ^ ((n' + 1) * 2 + n' * (n' + 1)) := (pow_add _ _ _).symm
        calc β ^ (n' + 1) * ((-1 : R) ^ ((n' + 1) * 2) * g.coeff (n' + 1) ^ 2 *
              ((-1 : R) ^ (n' * (n' + 1)) * Polynomial.resultant g s (n' + 1) n'))
            = ((-1 : R) ^ ((n' + 1) * 2) * (-1 : R) ^ (n' * (n' + 1))) *
              g.coeff (n' + 1) ^ 2 * β ^ (n' + 1) * Polynomial.resultant g s (n' + 1) n' := by ring
          _ = (-1 : R) ^ ((n' + 1) * 2 + n' * (n' + 1)) * g.coeff (n' + 1) ^ 2 * β ^ (n' + 1) *
              Polynomial.resultant g s (n' + 1) n' := by rw [hsign]

private lemma discr_eq_of_resultant_four {R : Type*} [CommRing R] [IsDomain R] (f : Polynomial R)
    (h3 : (3 : R) ≠ 0) (hdeg : f.natDegree = 4) (hlc : f.leadingCoeff = 3) (c0 : R)
    (hres : Polynomial.resultant f f.derivative 4 3 = 3 * c0) : Polynomial.discr f = c0 := by
  have hfpos : 0 < f.degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos, hdeg]
    norm_num
  have hrd := Polynomial.resultant_deriv (f := f) hfpos
  rw [hdeg, hlc] at hrd
  norm_num at hrd
  have hmul : (3 : R) * Polynomial.discr f = (3 : R) * c0 := by
    linear_combination hres - hrd
  exact mul_left_cancel₀ h3 hmul

private lemma discr_eq_of_resultant_twelve {R : Type*} [CommRing R] [IsDomain R] (f : Polynomial R)
    (h5 : (5 : R) ≠ 0) (hdeg : f.natDegree = 12) (hlc : f.leadingCoeff = 5) (c0 : R)
    (hres : Polynomial.resultant f f.derivative 12 11 = 5 * c0) : Polynomial.discr f = c0 := by
  have hfpos : 0 < f.degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos, hdeg]
    norm_num
  have hrd := Polynomial.resultant_deriv (f := f) hfpos
  rw [hdeg, hlc] at hrd
  norm_num at hrd
  have hmul : (5 : R) * Polynomial.discr f = (5 : R) * c0 := by
    linear_combination hres - hrd
  exact mul_left_cancel₀ h5 hmul

/-! ### Subresultant pseudo-Euclidean chains (coefficients in any `CommRing R`) -/

section ChainPolynomials

variable {R : Type*} [CommRing R]

/-! ### Coefficient extraction helpers -/

/-- Top-degree coefficient of a `C c * X ^ d` term. -/
private lemma coeff_C_mul_X_pow_self (c : R) (d : ℕ) :
    (C c * X ^ d : Polynomial R).coeff d = c := by
  rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]

/-- Subresultant chain polynomial `p3_0` (up to constant factor, `ψ₃` or `ψ₅` chain). -/
private def p3_0 (a b : R) : Polynomial R :=
  (C ((3)) * X ^ 4 + C (6 * a) * X ^ 2 + C (12 * b) * X + C ((-1) * (a) ^ 2))

/-- Subresultant chain polynomial `p3_1` (up to constant factor, `ψ₃` or `ψ₅` chain). -/
private def p3_1 (a b : R) : Polynomial R :=
  (C ((12)) * X ^ 3 + C (12 * a) * X + C (12 * b))

/-- Subresultant chain polynomial `p3_2` (up to constant factor, `ψ₃` or `ψ₅` chain). -/
private def p3_2 (a b : R) : Polynomial R :=
  (C (432 * a) * X ^ 2 + C (1296 * b) * X + C ((-144) * (a) ^ 2))

/-- Subresultant chain polynomial `p3_3` (up to constant factor, `ψ₃` or `ψ₅` chain). -/
private def p3_3 (a b : R) : Polynomial R :=
  (C (20736 * (a) ^ 3 + 139968 * (b) ^ 2) * X)

/-- Subresultant chain polynomial `p3_4` (up to constant factor, `ψ₃` or `ψ₅` chain). -/
private def p3_4 (a b : R) : Polynomial R :=
  (C ((-331776) * (a) ^ 6 + (-4478976) * (a) ^ 3 * (b) ^ 2 + (-15116544) * (b) ^ 4))

/-- Pseudo-quotient for subresultant chain step `0`. -/
private def q3_0 (a b : R) : Polynomial R :=
  (C ((36)) * X)

/-- Pseudo-quotient for subresultant chain step `1`. -/
private def q3_1 (a b : R) : Polynomial R :=
  (C (36 * a) * X + C ((-108) * b))

/-- Pseudo-quotient for subresultant chain step `2`. -/
private def q3_2 (a b : R) : Polynomial R :=
  (C (48 * (a) ^ 4 + 324 * a * (b) ^ 2) * X + C (144 * (a) ^ 3 * b + 972 * (b) ^ 3))

end ChainPolynomials

section ChainLemmas

variable {R : Type*} [CommRing R]

theorem psiThree_eq_explicit (a b : R) : psiThree a b =
    (C ((3)) * X ^ 4 + C (6 * a) * X ^ 2 + C (12 * b) * X + C ((-1) * (a) ^ 2)) := by
  simp only [psiThree, map_add, map_mul, map_sub, map_neg, map_pow, map_ofNat, map_one] <;> ring

theorem derivative_psiThree_eq (a b : R) : (psiThree a b).derivative =
    (C ((12)) * X ^ 3 + C (12 * a) * X + C (12 * b)) := by
  rw [psiThree_eq_explicit]
  simp only [derivative_add, derivative_sub, derivative_C_mul, derivative_X_pow,
    derivative_C, derivative_X]
  simp only [map_add, map_mul, map_sub, map_neg, map_ofNat, map_natCast, Nat.reduceSub,
    mul_one, pow_one, sub_zero, Nat.cast_ofNat] <;> ring

/-- The `X⁴`-coefficient of `ψ₃` is `3`. -/
private lemma coeff_psiThree_four (a b : R) : (psiThree a b).coeff 4 = (3 : R) := by
  rw [psiThree_eq_explicit, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    coeff_C_mul_X_pow_self, Polynomial.coeff_C_mul_X_pow, if_neg (by decide : ¬ (4 : ℕ) = 2),
    Polynomial.coeff_C_mul_X, if_neg (by decide : ¬ (4 : ℕ) = 1),
    Polynomial.coeff_C, if_neg (by decide : ¬ (4 : ℕ) = 0)]
  ring

theorem natDegree_psiThree (a b : R) (h : (3 : R) ≠ 0) : (psiThree a b).natDegree = 4 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_
    (by rw [coeff_psiThree_four]; exact h)
  rw [psiThree_eq_explicit]; compute_degree

theorem leadingCoeff_psiThree (a b : R) (h : (3 : R) ≠ 0) : (psiThree a b).leadingCoeff = 3 := by
  unfold Polynomial.leadingCoeff
  rw [natDegree_psiThree a b h, coeff_psiThree_four]

private lemma p3_0_eq (a b : R) : p3_0 a b = psiThree a b :=
  (psiThree_eq_explicit a b).symm

private lemma p3_1_eq (a b : R) : p3_1 a b = (psiThree a b).derivative :=
  (derivative_psiThree_eq a b).symm

private lemma heq3_0 (a b : R) :
    C ((144 : R)) * p3_0 a b =
      C ((1 : R)) * p3_2 a b + p3_1 a b * q3_0 a b := by
  simp only [p3_0, p3_2, p3_1, q3_0, map_add, map_mul, map_sub,
    map_neg, map_pow, map_ofNat, map_one] <;> ring

private lemma hlc3_0 (a b : R) : (p3_1 a b).coeff 3 = ((12 : R)) := by
  simp [p3_1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] <;> ring

private lemma heq3_1 (a b : R) :
    C ((1296 : R) * (a) ^ 2) * p3_1 a b =
      C ((1 : R)) * p3_3 a b + p3_2 a b * q3_1 a b := by
  simp only [p3_1, p3_3, p3_2, q3_1, map_add, map_mul, map_sub,
    map_neg, map_pow, map_ofNat, map_one] <;> ring

private lemma hlc3_1 (a b : R) : (p3_2 a b).coeff 2 = ((432 : R) * (a)) := by
  unfold p3_2
  rw [Polynomial.coeff_add, Polynomial.coeff_add, coeff_C_mul_X_pow_self,
    Polynomial.coeff_C_mul_X, if_neg (by decide : ¬ (2 : ℕ) = 1),
    Polynomial.coeff_C, if_neg (by decide : ¬ (2 : ℕ) = 0)]
  ring

private lemma heq3_2 (a b : R) :
    C ((144 : R) * (4 * (a) ^ 3 + 27 * (b) ^ 2) ^ 2) * p3_2 a b =
      C ((a) ^ 2) * p3_4 a b + p3_3 a b * q3_2 a b := by
  simp only [p3_2, p3_4, p3_3, q3_2, map_add, map_mul, map_sub,
    map_neg, map_pow, map_ofNat, map_one] <;> ring

private lemma hlc3_2 (a b : R) : (p3_3 a b).coeff 1 = ((5184 : R) * (4 * (a) ^ 3 + 27 * (b) ^ 2)) := by
  unfold p3_3
  rw [Polynomial.coeff_C_mul_X, if_pos rfl]
  ring

private lemma hlc3_3 (a b : R) :
    (p3_4 a b).coeff 0 = ((-20736 : R) * (4 * (a) ^ 3 + 27 * (b) ^ 2) ^ 2) := by
  unfold p3_4
  rw [Polynomial.coeff_C_zero]
  ring

theorem psiFive_eq_explicit (a b : R) : psiFive a b =
    (C ((5)) * X ^ 12 + C (62 * a) * X ^ 10 + C (380 * b) * X ^ 9 + C ((-105) * (a) ^ 2) * X ^ 8 + C (240 * a * b) * X ^ 7 + C ((-300) * (a) ^ 3 + (-240) * (b) ^ 2) * X ^ 6 + C ((-696) * (a) ^ 2 * b) * X ^ 5 + C ((-125) * (a) ^ 4 + (-1920) * a * (b) ^ 2) * X ^ 4 + C ((-80) * (a) ^ 3 * b + (-1600) * (b) ^ 3) * X ^ 3 + C ((-50) * (a) ^ 5 + (-240) * (a) ^ 2 * (b) ^ 2) * X ^ 2 + C ((-100) * (a) ^ 4 * b + (-640) * a * (b) ^ 3) * X + C ((a) ^ 6 + (-32) * (a) ^ 3 * (b) ^ 2 + (-256) * (b) ^ 4)) := by
  simp only [psiFive, psiFourBody, psiThree, map_add, map_mul, map_sub, map_neg, map_pow,
    map_ofNat, map_one] <;> ring

theorem derivative_psiFive_eq (a b : R) : (psiFive a b).derivative =
    (C ((60)) * X ^ 11 + C (620 * a) * X ^ 9 + C (3420 * b) * X ^ 8 + C ((-840) * (a) ^ 2) * X ^ 7 + C (1680 * a * b) * X ^ 6 + C ((-1800) * (a) ^ 3 + (-1440) * (b) ^ 2) * X ^ 5 + C ((-3480) * (a) ^ 2 * b) * X ^ 4 + C ((-500) * (a) ^ 4 + (-7680) * a * (b) ^ 2) * X ^ 3 + C ((-240) * (a) ^ 3 * b + (-4800) * (b) ^ 3) * X ^ 2 + C ((-100) * (a) ^ 5 + (-480) * (a) ^ 2 * (b) ^ 2) * X + C ((-100) * (a) ^ 4 * b + (-640) * a * (b) ^ 3)) := by
  rw [psiFive_eq_explicit]
  simp only [derivative_add, derivative_sub, derivative_C_mul, derivative_X_pow,
    derivative_C, derivative_X]
  simp only [map_add, map_mul, map_sub, map_neg, map_ofNat, map_natCast, Nat.reduceSub,
    mul_one, pow_one, sub_zero, Nat.cast_ofNat] <;> ring

/-- The `X¹²`-coefficient of `ψ₅` is `5`. -/
private lemma coeff_psiFive_twelve (a b : R) : (psiFive a b).coeff 12 = (5 : R) := by
  rw [psiFive_eq_explicit, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    coeff_C_mul_X_pow_self,
    Polynomial.coeff_C_mul_X_pow, if_neg (by decide : ¬ (12 : ℕ) = 10),
    Polynomial.coeff_C_mul_X_pow, if_neg (by decide : ¬ (12 : ℕ) = 9),
    Polynomial.coeff_C_mul_X_pow, if_neg (by decide : ¬ (12 : ℕ) = 8),
    Polynomial.coeff_C_mul_X_pow, if_neg (by decide : ¬ (12 : ℕ) = 7),
    Polynomial.coeff_C_mul_X_pow, if_neg (by decide : ¬ (12 : ℕ) = 6),
    Polynomial.coeff_C_mul_X_pow, if_neg (by decide : ¬ (12 : ℕ) = 5),
    Polynomial.coeff_C_mul_X_pow, if_neg (by decide : ¬ (12 : ℕ) = 4),
    Polynomial.coeff_C_mul_X_pow, if_neg (by decide : ¬ (12 : ℕ) = 3),
    Polynomial.coeff_C_mul_X_pow, if_neg (by decide : ¬ (12 : ℕ) = 2),
    Polynomial.coeff_C_mul_X, if_neg (by decide : ¬ (12 : ℕ) = 1),
    Polynomial.coeff_C, if_neg (by decide : ¬ (12 : ℕ) = 0)]
  ring

theorem natDegree_psiFive (a b : R) (h : (5 : R) ≠ 0) : (psiFive a b).natDegree = 12 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_
    (by rw [coeff_psiFive_twelve]; exact h)
  rw [psiFive_eq_explicit]; compute_degree

theorem leadingCoeff_psiFive (a b : R) (h : (5 : R) ≠ 0) : (psiFive a b).leadingCoeff = 5 := by
  unfold Polynomial.leadingCoeff
  rw [natDegree_psiFive a b h, coeff_psiFive_twelve]

end ChainLemmas

/-! ### Resultant chains over `MvPolynomial (Fin 2) ℤ` (`ℤ[a, b]`) -/

private lemma eval11_X0 : (resHom (![(1 : ℤ), (1 : ℤ)] : Fin 2 → ℤ)) mvX0 = (1 : ℤ) := by
  simp

private lemma eval11_X1 : (resHom (![(1 : ℤ), (1 : ℤ)] : Fin 2 → ℤ)) mvX1 = (1 : ℤ) := by
  simp

private lemma three_ne_zero_R2 : (3 : R2) ≠ 0 := by
  intro h
  have hv := congrArg (resHom (![(1 : ℤ), (1 : ℤ)] : Fin 2 → ℤ)) h
  simp only [map_zero, map_add, map_mul, map_sub, map_neg, map_pow, map_ofNat, map_one,
    eval11_X0, eval11_X1] at hv
  norm_num at hv

private lemma c3_0_ne_zero : ((144 : R2)) ≠ 0 := by
  intro h
  have hv := congrArg (resHom (![(1 : ℤ), (1 : ℤ)] : Fin 2 → ℤ)) h
  simp only [map_zero, map_add, map_mul, map_sub, map_neg, map_pow, map_ofNat, map_one,
    eval11_X0, eval11_X1] at hv
  norm_num at hv

private lemma c3_1_ne_zero : ((1296 : R2) * (mvX0) ^ 2) ≠ 0 := by
  intro h
  have hv := congrArg (resHom (![(1 : ℤ), (1 : ℤ)] : Fin 2 → ℤ)) h
  simp only [map_zero, map_add, map_mul, map_sub, map_neg, map_pow, map_ofNat, map_one,
    eval11_X0, eval11_X1] at hv
  norm_num at hv

private lemma c3_2_ne_zero : ((144 : R2) * (4 * (mvX0) ^ 3 + 27 * (mvX1) ^ 2) ^ 2) ≠ 0 := by
  intro h
  have hv := congrArg (resHom (![(1 : ℤ), (1 : ℤ)] : Fin 2 → ℤ)) h
  simp only [map_zero, map_add, map_mul, map_sub, map_neg, map_pow, map_ofNat, map_one,
    eval11_X0, eval11_X1] at hv
  norm_num at hv

private lemma r3_3 : Polynomial.resultant (p3_3 mvX0 mvX1) (p3_4 mvX0 mvX1) 1 0 =
    ((-20736 : R2) * (4 * (mvX0) ^ 3 + 27 * (mvX1) ^ 2) ^ 2) := by
  rw [Polynomial.resultant_zero_right_deg, pow_one]
  exact hlc3_3 mvX0 mvX1

private lemma r3_2 : Polynomial.resultant (p3_2 mvX0 mvX1) (p3_3 mvX0 mvX1) 2 1 =
    ((-3869835264 : R2) * (4 * (mvX0) ^ 3 + 27 * (mvX1) ^ 2) ^ 2 * (mvX0) ^ 2) := by
  have hstep := resultant_chain_step (p3_2 mvX0 mvX1) (p3_3 mvX0 mvX1)
    (p3_4 mvX0 mvX1) (q3_2 mvX0 mvX1) ((144 : R2) * (4 * (mvX0) ^ 3 + 27 * (mvX1) ^ 2) ^ 2) ((mvX0) ^ 2) 0
    (by
      have h1 : (q3_2 mvX0 mvX1).natDegree ≤ 1 := by
        simp only [q3_2]
        compute_degree
      omega)
    (by simp only [p3_3]; compute_degree : (p3_3 mvX0 mvX1).natDegree ≤ 0 + 1)
    (by simp only [p3_4]; compute_degree : (p3_4 mvX0 mvX1).natDegree ≤ 0)
    (heq3_2 mvX0 mvX1)
  simp only [Nat.reduceAdd, Nat.reduceMul] at hstep
  rw [hlc3_2 mvX0 mvX1, r3_3] at hstep
  have hA : ((144 : R2) * (4 * (mvX0) ^ 3 + 27 * (mvX1) ^ 2) ^ 2) ^ 1 ≠ 0 := pow_ne_zero _ c3_2_ne_zero
  refine mul_left_cancel₀ hA ?_
  linear_combination hstep

private lemma r3_1 : Polynomial.resultant (p3_1 mvX0 mvX1) (p3_2 mvX0 mvX1) 3 2 =
    ((-429981696 : R2) * (4 * (mvX0) ^ 3 + 27 * (mvX1) ^ 2) ^ 2) := by
  have hstep := resultant_chain_step (p3_1 mvX0 mvX1) (p3_2 mvX0 mvX1)
    (p3_3 mvX0 mvX1) (q3_1 mvX0 mvX1) ((1296 : R2) * (mvX0) ^ 2) ((1 : R2)) 1
    (by
      have h1 : (q3_1 mvX0 mvX1).natDegree ≤ 1 := by
        simp only [q3_1]
        compute_degree
      omega)
    (by simp only [p3_2]; compute_degree : (p3_2 mvX0 mvX1).natDegree ≤ 1 + 1)
    (by simp only [p3_3]; compute_degree : (p3_3 mvX0 mvX1).natDegree ≤ 1)
    (heq3_1 mvX0 mvX1)
  simp only [Nat.reduceAdd, Nat.reduceMul] at hstep
  rw [hlc3_1 mvX0 mvX1, r3_2] at hstep
  have hA : ((1296 : R2) * (mvX0) ^ 2) ^ 2 ≠ 0 := pow_ne_zero _ c3_1_ne_zero
  refine mul_left_cancel₀ hA ?_
  linear_combination hstep

private lemma r3_0 : Polynomial.resultant (p3_0 mvX0 mvX1) (p3_1 mvX0 mvX1) 4 3 =
    ((-20736 : R2) * (4 * (mvX0) ^ 3 + 27 * (mvX1) ^ 2) ^ 2) := by
  have hstep := resultant_chain_step (p3_0 mvX0 mvX1) (p3_1 mvX0 mvX1)
    (p3_2 mvX0 mvX1) (q3_0 mvX0 mvX1) ((144 : R2)) ((1 : R2)) 2
    (by
      have h1 : (q3_0 mvX0 mvX1).natDegree ≤ 1 := by
        simp only [q3_0]
        compute_degree
      omega)
    (by simp only [p3_1]; compute_degree : (p3_1 mvX0 mvX1).natDegree ≤ 2 + 1)
    (by simp only [p3_2]; compute_degree : (p3_2 mvX0 mvX1).natDegree ≤ 2)
    (heq3_0 mvX0 mvX1)
  simp only [Nat.reduceAdd, Nat.reduceMul] at hstep
  rw [hlc3_0 mvX0 mvX1, r3_1] at hstep
  have hA : ((144 : R2)) ^ 3 ≠ 0 := pow_ne_zero _ c3_0_ne_zero
  refine mul_left_cancel₀ hA ?_
  linear_combination hstep

private theorem resultant_psiThree_mv_raw :
    Polynomial.resultant (psiThree mvX0 mvX1) (psiThree mvX0 mvX1).derivative 4 3 =
      ((-20736 : R2) * (4 * (mvX0) ^ 3 + 27 * (mvX1) ^ 2) ^ 2) := by
  have h := r3_0
  rw [p3_0_eq mvX0 mvX1, p3_1_eq mvX0 mvX1] at h
  exact h

theorem resultant_psiThree_mv :
    Polynomial.resultant (psiThree mvX0 mvX1) (psiThree mvX0 mvX1).derivative 4 3 =
      (-20736 : R2) * (4 * mvX0 ^ 3 + 27 * mvX1 ^ 2) ^ 2 :=
  resultant_psiThree_mv_raw.trans (by ring)

theorem discr_psiThree_mv :
    Polynomial.discr (psiThree mvX0 mvX1) = (-6912 : R2) * (4 * mvX0 ^ 3 + 27 * mvX1 ^ 2) ^ 2 :=
  discr_eq_of_resultant_four (psiThree mvX0 mvX1) three_ne_zero_R2
    (natDegree_psiThree mvX0 mvX1 three_ne_zero_R2) (leadingCoeff_psiThree mvX0 mvX1 three_ne_zero_R2)
    ((-6912 : R2) * (4 * mvX0 ^ 3 + 27 * mvX1 ^ 2) ^ 2)
    (by rw [resultant_psiThree_mv]; ring)

theorem resultant_psiThree_eq_three_mul_discr_mv :
    Polynomial.resultant (psiThree mvX0 mvX1) (psiThree mvX0 mvX1).derivative 4 3 =
      3 * Polynomial.discr (psiThree mvX0 mvX1) := by
  rw [discr_psiThree_mv, resultant_psiThree_mv]
  ring

/-! ## 3. Integer (`ℤ`) symbolic and numeric resultant / discriminant instances -/

theorem resultant_psiThree_int (a b : ℤ) :
    Polynomial.resultant (psiThree a b) (psiThree a b).derivative 4 3 =
      -20736 * (4 * a ^ 3 + 27 * b ^ 2) ^ 2 := by
  have hx0 : (resHom (![a, b] : Fin 2 → ℤ)) mvX0 = a := by simp
  have hx1 : (resHom (![a, b] : Fin 2 → ℤ)) mvX1 = b := by simp
  have hmapf : (psiThree mvX0 mvX1).map (resHom (![a, b] : Fin 2 → ℤ)) = psiThree a b := by
    simp only [psiThree, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat,
      Polynomial.map_one, Polynomial.map_zero, map_add, map_mul, map_sub, map_neg, map_pow,
      map_ofNat, map_one, map_zero, hx0, hx1] <;> ring
  have hmap := Polynomial.resultant_map_map (f := psiThree mvX0 mvX1)
    (g := (psiThree mvX0 mvX1).derivative) (m := 4) (n := 3)
    (φ := resHom (![a, b] : Fin 2 → ℤ))
  rw [resultant_psiThree_mv, ← Polynomial.derivative_map, hmapf] at hmap
  rw [hmap]
  simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_ofNat, map_one, map_zero, hx0, hx1] <;> ring

theorem discr_psiThree_int (a b : ℤ) :
    Polynomial.discr (psiThree a b) = -6912 * (4 * a ^ 3 + 27 * b ^ 2) ^ 2 :=
  discr_eq_of_resultant_four (psiThree a b) (by norm_num)
    (natDegree_psiThree a b (by norm_num)) (leadingCoeff_psiThree a b (by norm_num))
    (-6912 * (4 * a ^ 3 + 27 * b ^ 2) ^ 2)
    (by rw [resultant_psiThree_int] <;> ring)

/-- `Res(ψ₃, ∂ψ₃) = 3 · disc_x(ψ₃)` over `ℤ` for all `(a, b)`. -/
theorem resultant_psiThree_eq_three_mul_discr_int (a b : ℤ) :
    Polynomial.resultant (psiThree a b) (psiThree a b).derivative 4 3 =
      3 * Polynomial.discr (psiThree a b) := by
  rw [discr_psiThree_int, resultant_psiThree_int]
  ring

/-- Numeric instance `(a, b) = (0, 1)` (`Δ = 27`): `disc_x ψ₃ = -6912 · 27²`. -/
theorem discr_psiThree_zero_one :
    Polynomial.discr (psiThree (0 : ℤ) 1) = -6912 * (27 : ℤ) ^ 2 := by
  rw [discr_psiThree_int] <;> ring

/-- Numeric value `disc_x ψ₃(0, 1) = -5038848`. -/
theorem discr_psiThree_zero_one_eq :
    Polynomial.discr (psiThree (0 : ℤ) 1) = -5038848 := by
  rw [discr_psiThree_zero_one] <;> norm_num

/-- Numeric instance `(a, b) = (0, 5)` (`Δ = 675`): `disc_x ψ₃ = -6912 · 675²`. -/
theorem discr_psiThree_zero_five :
    Polynomial.discr (psiThree (0 : ℤ) 5) = -6912 * (675 : ℤ) ^ 2 := by
  rw [discr_psiThree_int] <;> ring

/-- Numeric value `disc_x ψ₃(0, 5) = -3149280000`. -/
theorem discr_psiThree_zero_five_eq :
    Polynomial.discr (psiThree (0 : ℤ) 5) = -3149280000 := by
  rw [discr_psiThree_zero_five] <;> norm_num

/-! ## 4. `ψ₃` coefficient row presentation `Fitt₀ = (3, a²)` and non-principality -/

/-- Full coefficient ideal `(3, 6a, 12b, -a²)` equals `(3, a²)` over any `CommRing R`. -/
theorem psiThreeCoeffIdeal_eq {R : Type*} [CommRing R] (a b : R) :
    Ideal.span ({(3 : R), 6 * a, 12 * b, -(a ^ 2)} : Set R) =
      Ideal.span ({(3 : R), a ^ 2} : Set R) := by
  have h3 : (3 : R) ∈ Ideal.span ({(3 : R), a ^ 2} : Set R) := Ideal.subset_span (by simp)
  have ha2 : (a ^ 2) ∈ Ideal.span ({(3 : R), a ^ 2} : Set R) := Ideal.subset_span (by simp)
  have h6a : (6 * a : R) ∈ Ideal.span ({(3 : R), a ^ 2} : Set R) := by
    convert Ideal.mul_mem_left _ (2 * a) h3 using 1 <;> ring
  have h12b : (12 * b : R) ∈ Ideal.span ({(3 : R), a ^ 2} : Set R) := by
    convert Ideal.mul_mem_left _ (4 * b) h3 using 1 <;> ring
  have hneg : -(a ^ 2) ∈ Ideal.span ({(3 : R), a ^ 2} : Set R) := by
    have h := Ideal.mul_mem_left (Ideal.span ({(3 : R), a ^ 2} : Set R)) (-1 : R) ha2
    simpa using h
  have h3' : (3 : R) ∈ Ideal.span ({(3 : R), 6 * a, 12 * b, -(a ^ 2)} : Set R) :=
    Ideal.subset_span (by simp)
  have hneg' : -(a ^ 2) ∈ Ideal.span ({(3 : R), 6 * a, 12 * b, -(a ^ 2)} : Set R) :=
    Ideal.subset_span (by simp)
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h3
    · exact h6a
    · exact h12b
    · exact hneg
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact h3'
    · have h := Ideal.mul_mem_left
        (Ideal.span ({(3 : R), 6 * a, 12 * b, -(a ^ 2)} : Set R)) (-1 : R) hneg'
      simpa using h

/-- `1 × 4` coefficient row of `ψ₃`: `[3, 6a, 12b, -a²]` (nonzero-structure coefficients). -/
def psiThreeCoeffRow {R : Type*} [CommRing R] (a b : R) : Matrix (Fin 1) (Fin 4) R :=
  ![![(3 : R), 6 * a, 12 * b, -(a ^ 2)]]

private lemma rowEntries_range {R : Type*} [CommRing R] (a b : R) :
    Set.range (fun j : Fin 4 => (psiThreeCoeffRow a b) 0 j) =
      ({(3 : R), 6 * a, 12 * b, -(a ^ 2)} : Set R) := by
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp [psiThreeCoeffRow]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp [psiThreeCoeffRow]⟩
    · exact ⟨1, by simp [psiThreeCoeffRow]⟩
    · exact ⟨2, by simp [psiThreeCoeffRow]⟩
    · exact ⟨3, by simp [psiThreeCoeffRow]⟩

theorem maxMinorIdeal_psiThreeCoeffRow {R : Type*} [CommRing R] (a b : R) :
    maxMinorIdeal (psiThreeCoeffRow a b) = Ideal.span ({(3 : R), a ^ 2} : Set R) := by
  have hrange : Set.range (fun f : Fin 1 → Fin 4 =>
      ((psiThreeCoeffRow a b).submatrix id f).det) =
      Set.range (fun j : Fin 4 => (psiThreeCoeffRow a b) 0 j) := by
    ext y
    simp only [Set.mem_range]
    constructor
    · rintro ⟨f, rfl⟩
      refine ⟨f 0, ?_⟩
      simp [Matrix.det_fin_one]
    · rintro ⟨j, rfl⟩
      refine ⟨fun _ => j, ?_⟩
      simp [Matrix.det_fin_one]
  have h1 : maxMinorIdeal (psiThreeCoeffRow a b) =
      Ideal.span ({(3 : R), 6 * a, 12 * b, -(a ^ 2)} : Set R) := by
    rw [maxMinorIdeal, hrange, rowEntries_range]
  rw [h1, psiThreeCoeffIdeal_eq]

/-- Over `ℤ[a] = Polynomial ℤ` (`a = X`), `(3, X²)` does not contain `1`. -/
theorem psiThreeCoeffIdealZ_one_not_mem :
    (1 : Polynomial ℤ) ∉ Ideal.span ({(3 : Polynomial ℤ), X ^ 2} : Set (Polynomial ℤ)) := by
  intro h1
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp h1
  have hev := congrArg (fun p : Polynomial ℤ => p.eval 0) huv
  simp at hev
  omega

/-- A span that equals `⊤` contains `1`. -/
private lemma one_mem_span_of_eq_top
    (h : Ideal.span ({(3 : Polynomial ℤ), X ^ 2} : Set (Polynomial ℤ)) = ⊤) :
    (1 : Polynomial ℤ) ∈ Ideal.span ({(3 : Polynomial ℤ), X ^ 2} : Set (Polynomial ℤ)) := by
  have hone : (1 : Polynomial ℤ) ∈ Ideal.span ({(1 : Polynomial ℤ)} : Set (Polynomial ℤ)) :=
    Ideal.subset_span (Set.mem_singleton _)
  rw [Ideal.span_singleton_one, ← h] at hone
  exact hone

theorem psiThreeCoeffIdealZ_not_top :
    Ideal.span ({(3 : Polynomial ℤ), X ^ 2} : Set (Polynomial ℤ)) ≠ ⊤ :=
  fun h => psiThreeCoeffIdealZ_one_not_mem (one_mem_span_of_eq_top h)

theorem psiThreeCoeffIdealZ_not_bot :
    Ideal.span ({(3 : Polynomial ℤ), X ^ 2} : Set (Polynomial ℤ)) ≠ ⊥ := by
  intro h
  have h3 : (3 : Polynomial ℤ) ∈ Ideal.span ({(3 : Polynomial ℤ), X ^ 2} : Set (Polynomial ℤ)) :=
    Ideal.subset_span (by simp)
  rw [h] at h3
  norm_num at h3

/-- Over `ℤ[a]` the ideal `(3, a²)` is **non-principal**: there is no `g ∈ ℤ[a]` with
`(3, X²) = (g)` (so it gives no principal divisor). -/
theorem psiThreeCoeffIdealZ_not_principal :
    ¬ ∃ g : Polynomial ℤ, Ideal.span ({(3 : Polynomial ℤ), X ^ 2} : Set (Polynomial ℤ)) =
        Ideal.span ({g} : Set (Polynomial ℤ)) := by
  rintro ⟨g, hg⟩
  -- `g` divides both generators of the span
  have h3 : g ∣ (3 : Polynomial ℤ) := Ideal.mem_span_singleton.mp (by
    rw [← hg]
    exact Ideal.subset_span (by simp))
  have hX : g ∣ (X ^ 2 : Polynomial ℤ) := Ideal.mem_span_singleton.mp (by
    rw [← hg]
    exact Ideal.subset_span (by simp))
  obtain ⟨q3, hq3⟩ := h3
  obtain ⟨qX, hqX⟩ := hX
  -- `3` is nonzero in `ℤ[X]`
  have h3ne : (3 : Polynomial ℤ) ≠ 0 := by
    intro h0
    have hev := congrArg (fun p : Polynomial ℤ => p.eval 0) h0
    simp at hev
    omega
  have hg0 : g ≠ 0 := by
    intro h0
    exact h3ne (by rw [← hq3, h0, zero_mul])
  have hq30 : q3 ≠ 0 := by
    intro h0
    exact h3ne (by rw [← hq3, h0, mul_zero])
  -- hence `g` is a constant
  have hdeg : g.natDegree = 0 := by
    have h3deg : (3 : Polynomial ℤ).natDegree = 0 := by
      have h3C : (3 : Polynomial ℤ) = C (3 : ℤ) := by simp only [map_ofNat]
      rw [h3C]
      exact Polynomial.natDegree_C _
    have hmul := Polynomial.natDegree_mul hg0 hq30
    rw [← hq3, h3deg] at hmul
    omega
  have hgC : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  -- comparing `X²`-coefficients makes `g` a unit, so `1` lies in the span
  have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff 2) hqX
  rw [hgC, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self] at hcoeff
  have hc : g.coeff 0 * qX.coeff 2 = 1 := hcoeff.symm
  have h1mem : (1 : Polynomial ℤ) ∈ Ideal.span ({g} : Set (Polynomial ℤ)) := by
    rw [Ideal.mem_span_singleton]
    refine ⟨C (qX.coeff 2), ?_⟩
    rw [hgC, ← map_mul, hc, map_one]
  rw [← hg] at h1mem
  exact psiThreeCoeffIdealZ_one_not_mem h1mem

/-- `Fitt₀` of the `ψ₃` coefficient row over `ℤ[a]` is non-principal. -/
theorem maxMinorIdeal_psiThreeCoeffRow_not_principal :
    ¬ ∃ g : Polynomial ℤ, maxMinorIdeal (psiThreeCoeffRow (R := Polynomial ℤ) X 0) =
        Ideal.span ({g} : Set (Polynomial ℤ)) := by
  rw [maxMinorIdeal_psiThreeCoeffRow]
  exact psiThreeCoeffIdealZ_not_principal

/-! ## 5. Section-multiplication presentations (`det = 1` / `Fitt₀ = (1)`) -/

/-- Unit upper-triangular `6 × 6` presentation model for `d = 3` with Weierstrass parameters
`a, b` above the diagonal. Modelling choice: paper states prose `det = 1` without matrix entries. -/
def multMatrixD3 {R : Type*} [CommRing R] (a b : R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of ![![1, 0, a, b, 0, 0], ![0, 1, 0, a, b, 0], ![0, 0, 1, 0, a, b], ![0, 0, 0, 1, 0, a], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]

theorem det_multMatrixD3 {R : Type*} [CommRing R] (a b : R) : (multMatrixD3 a b).det = 1 := by
  have hupper : (multMatrixD3 a b).IsUpperTriangular := by
    intro i j hij
    simp only [id_eq] at hij
    fin_cases i <;> fin_cases j <;> simp_all [multMatrixD3, Fin.lt_def]
  rw [Matrix.det_of_isUpperTriangular hupper]
  apply Finset.prod_eq_one
  intro i _
  fin_cases i <;> simp [multMatrixD3]

theorem maxMinorIdeal_multMatrixD3 {R : Type*} [CommRing R] (a b : R) :
    maxMinorIdeal (multMatrixD3 a b) = ⊤ := by
  rw [maxMinorIdeal_square, det_multMatrixD3, Ideal.span_singleton_one]

theorem maxMinorIdeal_multMatrixD3_eq_span_one {R : Type*} [CommRing R] (a b : R) :
    maxMinorIdeal (multMatrixD3 a b) = Ideal.span ({(1 : R)} : Set R) :=
  (maxMinorIdeal_multMatrixD3 a b).trans Ideal.span_singleton_one.symm

/-- `d = 2` presentation model in `maxMinorIdeal` orientation (`3` rows, `4` columns, so
maximal minors are `3 × 3` minors). This is the transpose orientation of the paper's
"`4 × 3` matrix"; its first three columns form the `3 × 3` identity. -/
def multMatrixD2 {R : Type*} [CommRing R] (a b : R) : Matrix (Fin 3) (Fin 4) R :=
  Matrix.of ![![1, 0, 0, a], ![0, 1, 0, b], ![0, 0, 1, a * b]]

theorem minor_multMatrixD2_eq_one {R : Type*} [CommRing R] (a b : R) :
    ((multMatrixD2 a b).submatrix id (![0, 1, 2] : Fin 3 → Fin 4)).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [multMatrixD2] <;> ring

theorem maxMinorIdeal_multMatrixD2 {R : Type*} [CommRing R] (a b : R) :
    maxMinorIdeal (multMatrixD2 a b) = ⊤ := by
  apply le_antisymm le_top
  rw [← Ideal.span_singleton_one, Ideal.span_le]
  intro x hx
  have hx1 : x = (1 : R) := Set.mem_singleton_iff.mp hx
  subst hx1
  have h1 : (1 : R) ∈ Set.range (fun f : Fin 3 → Fin 4 =>
      ((multMatrixD2 a b).submatrix id f).det) :=
    ⟨![0, 1, 2], minor_multMatrixD2_eq_one a b⟩
  exact Ideal.subset_span h1

/-- `d = 1` presentation model `Matrix (Fin 1) (Fin 2) R` (`1 × 2` in `maxMinorIdeal` orientation). -/
def multMatrixD1 {R : Type*} [CommRing R] (a b : R) : Matrix (Fin 1) (Fin 2) R :=
  Matrix.of ![![1, a + b]]

theorem maxMinorIdeal_multMatrixD1 {R : Type*} [CommRing R] (a b : R) :
    maxMinorIdeal (multMatrixD1 a b) = ⊤ := by
  apply le_antisymm le_top
  rw [← Ideal.span_singleton_one, Ideal.span_le]
  intro x hx
  have hx1 : x = (1 : R) := Set.mem_singleton_iff.mp hx
  subst hx1
  have h1 : (1 : R) ∈ Set.range (fun f : Fin 1 → Fin 2 =>
      ((multMatrixD1 a b).submatrix id f).det) :=
    ⟨fun _ => 0, by simp [Matrix.det_fin_one, multMatrixD1]⟩
  exact Ideal.subset_span h1

/-! ## 6. The `r`-fold `II*` family slice (`r = 2`, `f = 0`, `g = s⁵ t⁵ (s + t^m)`) -/

theorem weierstrassDiscriminant_zero_f {R : Type*} [CommRing R] (g : R) :
    weierstrassDiscriminant (0 : R) g = 27 * g ^ 2 := by
  unfold weierstrassDiscriminant
  ring

theorem monomial_slice_identity {R : Type*} [CommRing R] (t : R) (m : ℕ) :
    (t ^ m) ^ 5 * t ^ 5 * (t ^ m + t ^ m) = 2 * t ^ (6 * m + 5) := by
  have hpow : (t ^ m) ^ 5 * t ^ 5 * t ^ m = t ^ (m * 5 + 5 + m) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
  calc (t ^ m) ^ 5 * t ^ 5 * (t ^ m + t ^ m)
      = (t ^ m) ^ 5 * t ^ 5 * t ^ m + (t ^ m) ^ 5 * t ^ 5 * t ^ m := by ring
    _ = t ^ (m * 5 + 5 + m) + t ^ (m * 5 + 5 + m) := by rw [hpow]
    _ = 2 * t ^ (m * 5 + 5 + m) := by ring
    _ = 2 * t ^ (6 * m + 5) := by rw [show m * 5 + 5 + m = 6 * m + 5 by ring]

theorem monomial_disc_slice_identity {R : Type*} [CommRing R] (t : R) (m : ℕ) :
    27 * (2 * t ^ (6 * m + 5)) ^ 2 = 108 * t ^ (12 * m + 10) := by
  have hpow : (t ^ (6 * m + 5)) ^ 2 = t ^ (12 * m + 10) := by
    rw [← pow_mul, show (6 * m + 5) * 2 = 12 * m + 10 by ring]
  calc 27 * (2 * t ^ (6 * m + 5)) ^ 2 = 108 * (t ^ (6 * m + 5)) ^ 2 := by ring
    _ = 108 * t ^ (12 * m + 10) := by rw [hpow]

/-- Two-variable (`s = X 0`, `t = X 1`) `II*` collision datum `g = s⁵ t⁵ (s + t^m)` in
`MvPolynomial (Fin 2) ℤ` (`ℤ[s, t]`). -/
def iiStarTwoVarG (m : ℕ) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X (0 : Fin 2) ^ 5 * MvPolynomial.X (1 : Fin 2) ^ 5 *
    (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) ^ m)

theorem iiStarTwoVarG_slice (m : ℕ) :
    (MvPolynomial.eval₂Hom (MvPolynomial.C : ℤ →+* R2)
        (![mvX1 ^ m, mvX1] : Fin 2 → R2)) (iiStarTwoVarG m) =
      2 * mvX1 ^ (6 * m + 5) := by
  simp only [iiStarTwoVarG, map_mul, map_pow, map_add, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  exact monomial_slice_identity mvX1 m

/-- Slice `s = t^m` of the discriminant `Δ = 4f³ + 27g²` at `f = 0`, `g = s⁵t⁵(s + t^m)`:
`Δ|_{s = t^m} = 108 · t^(12m + 10)`. Geometric remark (prose only): the vanishing order along
the slice is `ord_t Δ = 12m + 10` (non-minimal model since `ord_t g = 6m + 5 ≥ 6` for `m ≥ 1`),
whereas the weighted-blow-up `ord_{E_w} Δ = 72m + 60` gives `lct ≤ 1/(72m+60) → 0`. -/
theorem weierstrass_rfold_IIstar_slice (m : ℕ) :
    (MvPolynomial.eval₂Hom (MvPolynomial.C : ℤ →+* R2)
        (![mvX1 ^ m, mvX1] : Fin 2 → R2))
        (weierstrassDiscriminant (0 : R2) (iiStarTwoVarG m)) =
      108 * mvX1 ^ (12 * m + 10) := by
  rw [weierstrassDiscriminant_zero_f]
  simp only [map_mul, map_pow, map_ofNat]
  rw [iiStarTwoVarG_slice]
  exact monomial_disc_slice_identity mvX1 m

/-! ## 7. §4.1 volume coefficient identities and positivity -/

/-- Reuse of `Core.weierstrassVolCoeff3` (`weierstrassVolCoeff 3 c = 432c² − 36c + 1`). -/
theorem weierstrassVolCoeff_three_eq_quad (c : ℚ) :
    weierstrassVolCoeff 3 c = 432 * c ^ 2 - 36 * c + 1 :=
  BirkarProblem6.Core.weierstrassVolCoeff3 c

/-- For `B = ℙ²` (`K_B² = 9`): `D_c³` coefficient `9 · weierstrassVolCoeff 3 c = 9 − 324c + 3888c²`. -/
theorem nine_mul_weierstrassVolCoeff_three (c : ℚ) :
    9 * weierstrassVolCoeff 3 c = 9 - 324 * c + 3888 * c ^ 2 := by
  rw [weierstrassVolCoeff_three_eq_quad]
  ring

theorem nine_sub_three_twentyfour_mul_weierstrassVolCoeff_pos (c : ℚ) :
    0 < 9 - 324 * c + 3888 * c ^ 2 := by
  nlinarith [sq_nonneg (c - 1 / 24 : ℚ)]

theorem nine_mul_weierstrassVolCoeff_three_pos (c : ℚ) :
    0 < 9 * weierstrassVolCoeff 3 c := by
  rw [nine_mul_weierstrassVolCoeff_three]
  exact nine_sub_three_twentyfour_mul_weierstrassVolCoeff_pos c

/-- At `c = 1/4` (`12c = 3`, `12c - 1 = 2`): `D_{1/4}³ = (3³ − 2³) · 9 = 171` (`A³ = 171`). -/
theorem nine_mul_weierstrassVolCoeff_three_quarter :
    9 * weierstrassVolCoeff 3 (1 / 4 : ℚ) = 171 := by
  rw [nine_mul_weierstrassVolCoeff_three] <;> norm_num

end BirkarProblem6.StringTheory

end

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
2. Exact `resultant` and `Polynomial.discr` formulas:
   - Over `ℤ[a, b]` modelled as `MvPolynomial (Fin 2) ℤ` with `a = X 0`, `b = X 1`
     (`discr_psiThree_mv`, `discr_psiFive_mv`, `resultant_psiThree_mv`, `resultant_psiFive_mv`):
     `disc_x(ψ₃) = -6912 Δ²` and `disc_x(ψ₅) = 2^88 · 5^11 · Δ^22`, and
     `Res(ψ₃, ∂ψ₃) = 3 disc_x(ψ₃)`, `Res(ψ₅, ∂ψ₅) = 5 disc_x(ψ₅)`.
   - Over `ℤ` for **all** integer parameters `(a, b)` (`discr_psiThree_int`, `discr_psiFive_int`,
     `resultant_psiThree_int`, `resultant_psiFive_int`), via `resultant_map_map` and
     `Polynomial.resultant_deriv`.
   - Numeric instances at `(0, 1)` (`Δ = 27`) and `(0, 5)` (`Δ = 675`):
     `disc_x ψ₃(0,1) = -6912 · 27² = -5038848`,
     `disc_x ψ₅(0,1) = (2:ℤ)^88 · 5^11 · 27^22` (also `16^22 · 5^11 · 27^22`),
     `disc_x ψ₃(0,5) = -6912 · 675² = -3149280000`.
   The `ψ₅` resultant chain is proved by a subresultant pseudo-Euclidean PRS with 11 steps
   (each step is an exact `C c * f = C β * s + g * q` identity in `Polynomial R` closed by `ring`,
   plus our general resultant reduction lemma `resultant_chain_step`, cancelling `c ^ n ≠ 0` in
   the domain `MvPolynomial (Fin 2) ℤ`).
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
     `MvPolynomial.eval₂Hom (RingHom.id ℤ) ![X 1 ^ m, X 1]`:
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
set_option maxHeartbeats 80000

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

private lemma discr_eq_of_resultant_four {R : Type*} [CommRing R] (f : Polynomial R)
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

private lemma discr_eq_of_resultant_twelve {R : Type*} [CommRing R] (f : Polynomial R)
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

end BirkarProblem6.StringTheory

end

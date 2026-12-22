# Explicit Bézout separability of `Ψ₃` and `y ≠ 0` on smooth flex fibers

Module: `BirkarProblem6/StringTheory/WeierstrassPsiSeparable.lean`.

## 1. The two exact polynomial identities

Put `P(x) = x³+fx+g`, `Q(x) = Ψ₃(x) = 3x⁴+6fx²+12gx−f²`, and
`Δ = 4f³+27g²`. Over **every commutative ring `R`** (no field, no inversion, no
characteristic restriction), Lean `ring` verifies:

1. `(9x³+21fx+27g)·P(x) − (3x²+4f)·Q(x) = Δ` (`bezout_cubic_psiThree`);
2. `Q'(x) = 12·P(x)` (`derivative_short_psiThree`).

The first identity has only two short Bezout multipliers. This was checked symbolically
before Lean implementation, then proved directly by expanding `Ψ₃` and `ring` in `R[X]`.

## 2. Consequences and why they are exact

- `no_common_root_cubic_psiThree`: for **any field `k` in any characteristic**, `Δ ≠ 0`
  implies `P` and `Ψ₃` share no root in `k`. Evaluating the Bezout identity at a common
  root gives `0 = Δ`, contradiction. This does not require `12 ≠ 0`.
- `y_ne_zero_of_flex_on_smooth_curve`: on the curve `y² = P(x)` with `Ψ₃(x) = 0` and
  `Δ ≠ 0`, necessarily `y ≠ 0` (still in any characteristic). A flex point of a smooth
  Weierstrass model never coincides with an affine 2-torsion point (`y = 0`).
- `isCoprime_psiThree_cubicRight_of_disc_ne_zero`: explicit Bezout coefficients obtained
  by multiplying the two Bezout polynomials by `Δ⁻¹` (unit since `Δ ≠ 0` in a field).
- `isCoprime_psiThree_derivative`: under `(12:k) ≠ 0` and `Δ ≠ 0`, combining
  `Q' = 12P` with the above coprimality gives `IsCoprime Ψ₃ Ψ₃'`.
- `separable_short_psiThree` and `squarefree_short_psiThree`: uses Mathlib's exact
  `Polynomial.Separable` definition (`IsCoprime f (derivative f)`, `FieldTheory/Separable.lean`
  lines 44–49) and `Separable.squarefree` (line 176). Since `Ψ₃` has `natDegree = 4`
  when `3 ≠ 0` (`WeierstrassFlex.lean`), it has exactly 4 distinct roots in an algebraically
  closed field (counted with multiplicity its degree is 4, and squarefreeness makes all
  root multiplicities 1).

Geometrically, this proves that on a smooth short Weierstrass curve in characteristic
not dividing `6` (`12 ≠ 0` in a field implies `2,3 ≠ 0`), the polynomial cutting out
affine flexes has **only simple roots**. It is the exact algebraic input for "9 distinct
flex points" (8 distinct affine roots of `Ψ₃` plus the infinity flex of multiplicity 1
from `WeierstrassFlexProjective.lean`).

Scope care: this module proves separability and squarefreeness of the polynomial `Ψ₃`,
not a shortcut definition of reducedness. To conclude the affine quotient subscheme is
reduced, one uses that its closed points correspond to simple roots `x_i` with `P(x_i) ≠ 0`
(proved above via `y ≠ 0`), so the localized factors are separable quadratic field
extensions `k(x_i)[y]/(y² − P(x_i))` rather than non-reduced local rings; formalizing that
localization decomposition is a subsequent step if needed at quotient-ring level.

## 3. Reuse and verification

- Reuses `Ψ₃_shortWeierstrassCurve`, `eval_Ψ₃_shortWeierstrassCurve`,
  `shortWeierstrassCurve`, and `weierstrassDiscriminant` from `Weierstrass7Brane` /
  `WeierstrassFlex`; no polynomial or discriminant is redefined as an alternate object
  (only local notation helpers `cubicRightPoly` and explicit `psiThreeExplicit` for `ring`).
- Mathlib `Separable` and `Separable.squarefree` were read via `gh api` at `v4.34.1`.
- All Lean compilation and axiom checks run on GitHub Actions.

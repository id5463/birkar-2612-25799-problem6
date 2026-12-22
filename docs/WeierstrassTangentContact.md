# Tangent contact order on a plane cubic: 3 at flex, 2 at non-flex points

Module: `BirkarProblem6/StringTheory/WeierstrassTangentContact.lean`.

## 1. Exact ring-level geometry

For a short Weierstrass curve `y² = x³+fx+g` and a point `(x, y)` with tangent slope
parameter `m` satisfying `2ym = 3x²+f`, the tangent line is `y = mX + (y − mx)`. Its
intersection with the curve is governed by the residual polynomial
`D(X) = L(X)² − P(X)` with `P(X) = X³+fX+g` and third-root parameter `r = m² − 2x`.

Over **every commutative ring `R`**, `tangent_line_sq_sub_cubic_decomp` proves without any
hypothesis:

`D(X) − (−(X−x)²(X−r)) = K₁·X + (Ceq − x·K₁)`,

where `K₁ = 2ym − (3x²+f)` and `Ceq = y² − (x³+fx+g)`. Hence on the curve with the tangent
slope condition (`K₁ = 0`, `Ceq = 0`), the exact factorization holds:

- `tangent_line_sq_sub_cubic_factor`: `D(X) = −(X−x)²(X−r)` (tangency forces `(x)` as a
  double root of `D`; `r` is the x-coordinate of the third intersection point `−2P`, or
  `x(2P)` in additive convention).

## 2. `r = x` is exactly the flex condition

`tangentThirdX_eq_x_iff_psi` (in a field with `y ≠ 0` and `12 ≠ 0`, on the curve):
**`r = x ↔ Ψ₃.eval x = 0`**.

The key linear combination is `4y²(r−x) + Ψ₃(x) = (−12x)·Ceq + (3x²+f+2ym)·K₁ = 0`
(`four_y_sq_tangentThirdX_sub_x_add_psi`, valid over any commutative ring under the two
hypotheses). Intuitively, `r − x = m² − 3x = ( (3x²+f)² − 12xy² ) / (4y²)`, whose numerator
on the curve is `−Ψ₃(x)`. Thus tangency has third root equal to `x` (a **triple** root)
iff `Ψ₃(x) = 0`.

## 3. Contact order 3 vs exact contact order 2

- `flex_tangent_residual_eq_cube`: at a flex point (`Ψ₃.eval x = 0`) with `y ≠ 0`, `12 ≠ 0`,
  `D(X) = −(X−x)³`. Tangent contact multiplicity is `3` (the `|O(3O)|` vanishing order `n = 3`,
  so `mult_x R₂ = n − 2 = 1` in the `lem-wronskian` / plane-cubic calculation).
- `nonflex_tangent_contact_order_two`: at a non-flex point (`Ψ₃.eval x ≠ 0`) with `y ≠ 0`,
  `12 ≠ 0`, it proves **both**
  - `(X−x)² ∣ D(X)` (`X−x` squared divides the intersection residual), and
  - `¬ (X−x)³ ∣ D(X)` (`(X−x)` cubed does not divide it).

  Together these say the exact order of vanishing at `x` is `2` (`n = 2`, `mult_x R₂ = 0`).
  Proof of non-divisibility of the cube: rewrite `D = (X−x)² · (−(X−r))` and cancel the
  nonzero square `(X−x)²` with `mul_dvd_mul_iff_left`, reducing `(X−x)³ ∣ D` to
  `(X−x) ∣ (X−r)`; by `Polynomial.dvd_iff_isRoot` that forces `x = r`, contradicting
  `r ≠ x` from the flex criterion.

## 4. Concrete non-vacuous pair on `y² = x³ + 1` (`Δ = 27 ≠ 0`)

`tangent_contact_concrete_flex_and_nonflex` verifies over `ℚ`:

- Flex point `(0, 1)`: slope condition `2·1·m = 3·0²+0` holds with `m = 0` (horizontal
  tangent `y = 1`). The residual is `−(X−0)³ = −X³`. (Substituting `y = 1` into `y² = x³+1`
  literally gives `1 = x³+1`, i.e. `x³ = 0`, triple root `0`.)
- Non-flex point `(2, 3)` (`Ψ₃(2) = 72 ≠ 0`): slope condition holds with `m = 2` (`2·3·2 = 12 = 3·4`).
  Tangent line `y = 2X − 1`, third root parameter `r = m² − 2x = 4 − 4 = 0 ≠ 2`; contact
  order at `x = 2` is exactly `2` (substituting `y = 2x−1` gives `(2x−1)² = x³+1`, i.e.
  `−x(x−2)² = 0`, roots `x = 0` simple and `x = 2` double).

These two points were already distinguished algebraically by `Ψ₃` values in
`WeierstrassJetWronskian.lean`; here they are connected directly to **geometric tangent
line intersection multiplicity**, the classical definition of plane-cubic flexes.

## 5. Lookup and license

All proofs are original `ring`, `linear_combination` and standard polynomial API proofs
in this repository (MITNC-1.0), reusing `cubicRightPoly`, `shortWeierstrassCurve` and
`eval_Ψ₃_shortWeierstrassCurve` from earlier modules. Verified by GitHub Actions CI only.

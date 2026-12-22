# Second-jet Wronskian of `{1, x, y}` and its identity with `Ψ₃`

Module: `BirkarProblem6/StringTheory/WeierstrassJetWronskian.lean`.

## 1. Differential derivation and the determinant

For a short Weierstrass affine curve `E : y² = x³ + fx + g`, take the non-vanishing
regular differential `ω = dx/y` as the local differential coordinate. The derivation
`D(u) = du / ω` on functions satisfies

    D(1) = 0,    D(x) = y,    D(y) = (3x² + f)/2,    D²(y) = 3xy.

Hence the rows of values `(D⁰u, D¹u, D²u)` for `u ∈ {1, x, y}` give the matrix

    [ 1  0           0         ]
    [ x  y           (3x²+f)/2 ]
    [ y  (3x²+f)/2   3xy       ].

Its determinant is `3xy² − (3x²+f)²/4`, which modulo `y² = x³+fx+g` is exactly
`Ψ₃(x)/4` (since `3xy² = 3x⁴ + 3fx² + 3gx` after multiplying by 4, etc.).

To avoid denominators and any characteristic assumptions in the matrix identity, we
multiply all three rows by `2`, defining `scaledSecondJetMatrix` with integer entries:

    [ 2    0            0          ]
    [ 2x   2y           3x²+f      ]
    [ 2y   3x²+f        6xy        ].

Determinant scaling by `2³ = 8` gives `8 · (Ψ₃/4) = 2Ψ₃` on the curve.

## 2. Exact Lean theorems

All proofs are ordinary `CommRing` identities (`ring`), with no field division and no
characteristic restriction:

- `det_scaledSecondJetMatrix`:
  `det M₂ = 24xy² − 18x⁴ − 12fx² − 2f²`.
- `map_scaledSecondJetMatrix`: commutation with arbitrary ring homomorphisms.
- `det_scaledSecondJetMatrix_eq_psi_add_curve`:
  `det M₂ = 2 · Ψ₃(x) + 24x · (y² − (x³+fx+g))`.
- `det_scaledSecondJetMatrix_on_curve`: under `hcurve : y² = x³+fx+g`,
  `det M₂ = 2 Ψ₃(x)`.
- `span_det_scaledSecondJet_eq_span_psi_on_curve`: if `IsUnit (2:R)` (true on every field
  with `2 ≠ 0`, e.g. all `char ≠ 2` fields), then
  `Ideal.span {det M₂} = Ideal.span {Ψ₃(x)}`.
  Consequently the two closed subschemes have the same ideal sheaf on the affine
  curve. Combined with `WeierstrassFlex.lean`'s relative effective Cartier theorem for
  `weierstrassFlexSection` (`3 ≠ 0` over a field) and
  `WeierstrassFlexProjective.lean`'s rank-8 `z`-chart computation, the scaled 2-jet
  determinant cuts out exactly the affine part of our projective Hessian–flex divisor
  in the Weierstrass special case `L = O_E(3O)` (over fields with `2,3 ≠ 0`; when `2`
  is not a unit, only the ring-level factor-of-`2` identity is asserted).

## 3. Concrete non-degeneracy and distinction

Over `ℚ`, take `f = 0`, `g = 1` (`Δ = 4·0³ + 27·1² = 27 ≠ 0`, smooth elliptic curve):

- `(x,y) = (0,1)` lies on the curve and `Ψ₃(0) = 0`, so `det M₂ = 0`: it lies in the
  jet/flex zero divisor.
- `(x,y) = (2,3)` also lies on the curve (`9 = 8+1`). The tangent there is
  `y − 3 = 2(x−2)`, i.e. `y = 2x−1`; substituting into `y²=x³+1` gives
  `-x(x−2)² = 0`, contact order `2` at `x=2` rather than flex order `3`. Its
  `Ψ₃(2) = 48 + 24 = 72` and `det M₂ = 144`. Thus the determinant is not identically
  zero on the curve and its zero ideal on the chart is distinct from the non-flex
  point's principal ideal.

## 4. How this feeds the origin-free `R_2(L)` rule

For a general degree-3 polarization `L` on a smooth elliptic curve, `L` need not be
`O(3O)` for a chosen model origin. The general rule assigns Birkar's second relative
jet divisor `R_2(X, L)` computed from `L` directly. By `prop-relative-jet-divisors`,
its line bundle class is `3A + 3K` (with determinant normalization). In any short
Weierstrass coordinate model where `L` is the hyperplane bundle `O(3O)` (or another
degree-3 line bundle after choosing a plane cubic basis), the local Wronskian determinant
above computes the same section up to a nonzero scalar unit. The origin-free locus is
`{p : O(3p) ≅ L}`, which is a coset of `E[3]`; its group-theoretic reconstructibility
and cardinality backbone are proved separately in `PolarizedFlexLevel.lean`.

## 5. Lookup and verification

- Reused `WeierstrassFlex.lean`'s `shortWeierstrassCurve` and
  `eval_Ψ₃_shortWeierstrassCurve` and Mathlib's `W.Ψ₃` via that theorem; no division
  polynomial is redefined.
- Checked `CokernelAndMinors.lean` for `RingHom.map_det` and unit-scaling ideal equality
  patterns already verified in this repository.
- Lean compilation and `#print axioms` run only in GitHub Actions.

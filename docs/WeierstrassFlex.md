# Weierstrass Hessian flexes and the affine 3-division divisor

## Scope

`BirkarProblem6/StringTheory/WeierstrassFlex.lean` adds a new algebraic/geometric module; it
does not replace the discriminant, Sylvester, projective-Weierstrass, or general Cartier-rule
modules. All definitions and theorems are proved without `sorry`, `admit`, or custom axioms.

For a commutative ring `R`, put

\[
F=y^2z-x^3-fxz^2-gz^3,
\qquad
H_m=\begin{pmatrix}
-6x&0&-2fz\\
0&2z&2y\\
-2fz&2y&-2fx-6gz
\end{pmatrix}.
\]

The module proves the exact identities

\[
\det H_m=H:=8(3xy^2+3fx^2z+9gxz^2-f^2z^3),
\]
\[
\operatorname{flexForm}=3x^4+6fx^2z^2+12gxz^3-f^2z^4,
\qquad
zH=8\operatorname{flexForm}+24xF.
\]

For `W = WeierstrassCurve.mk 0 0 0 f g`, Mathlib gives
`b₂ = 0`, `b₄ = 2f`, `b₆ = 4g`, and `b₈ = -f²`, so the module proves

\[
W.\Psi_3=3X^4+6fX^2+12gX-f^2.
\]

On the affine curve (`z = 1`, `F = 0`) it follows that `H = 8 W.Ψ₃.eval x`.
Under `(x,y,f,g) ↦ (u²x,u³y,u⁴f,u⁶g)`, both `H` and `flexForm` scale by
`u⁸`; their principal ideals are invariant when `u` is a unit. This is deliberately distinct
from the repository short discriminant `4f³ + 27g²`, which scales by `u¹²`. The equation,
Hessian matrix/determinant, and flex form all commute strictly with every ring homomorphism.
The concrete integer example `f = 0`, `g = 1` gives `Ψ₃ = 3X(X³ + 4)` and short discriminant
`27` (Mathlib's `WeierstrassCurve.Δ` is `-16` times the repository's short discriminant).

## Actual Cartier object

For any field `k` and any `W : WeierstrassCurve k` with `(3 : k) ≠ 0`, define

```lean
weierstrassFlexSection W :=
  WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C W.Ψ₃)
```

in `W.toAffine.CoordinateRing`. The proof uses `W.Ψ₃_ne_zero` and the monic degree-two
`AdjoinRoot` presentation to prove this class nonzero, hence regular because the affine
coordinate ring over a field is a domain. The principal quotient is flat over `k` because
every module over a field is free and therefore flat. The existing repository theorem
`isRelativeEffectiveCartier_principalQuotient` then yields
`weierstrassFlex_isRelativeEffectiveCartier`.

Consequently `weierstrassFlexDivisorObj f g h3` is a genuine
`Rules.CartierZeroDivisorObj (Spec k)` whose ambient scheme is definitionally

```lean
Spec (CommRingCat.of (shortWeierstrassCurve f g).toAffine.CoordinateRing)
```

as exposed by `weierstrassFlexDivisorObj_X`. This is the zero divisor on the affine Weierstrass
curve itself, **not** the `x`-coordinate divisor on `𝔸¹`. The scope is the affine `z = 1`
chart; no projective closure or universal `Q[f,g]` pseudofunctorial family is claimed.

## Lookup evidence

Following `docs/LookupBeforeWrite.md`, the repository and Aglib tree were checked before writing;
no existing Hessian/flex module was found. GitHub legacy code-search requests for `Hessian` and
`flexForm` returned HTTP 404 in this environment, so they were not used as evidence of absence.

The exact pinned sources were fetched with `gh api` from
`leanprover-community/mathlib4` at tag `v4.34.1` (the manifest commit is `d13f23b7`):

- `Mathlib/AlgebraicGeometry/EllipticCurve/DivisionPolynomial/Basic.lean`:
  `WeierstrassCurve.Ψ₃` (lines 141–143), `map_Ψ₃` (lines 505–507), and
  `Affine.CoordinateRing.mk_ψ₂_sq` / coordinate-ring APIs.
- `Mathlib/AlgebraicGeometry/EllipticCurve/DivisionPolynomial/Degree.lean`:
  `natDegree_Ψ₃` (lines 107–109) and `Ψ₃_ne_zero` (lines 118–119).
- `Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Point.lean`:
  `Affine.CoordinateRing` (lines 88–112), its basis (lines 114–175), `map_mk`
  (lines 188–191), the domain instance (lines 206–209), and the
  `AdjoinRoot.mk_ne_zero_of_natDegree_lt` pattern (lines 218–228).
- `Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Basic.lean`: `monic_polynomial` and
  `natDegree_polynomial` (lines 115–121).
- `Mathlib/LinearAlgebra/Basis/VectorSpace.lean`: `Module.Free.of_divisionRing`.

The implementation reuses these declarations rather than redefining any division polynomial.

## Verification

Verification is exclusively through the repository's GitHub Actions workflow
[`Lean Action CI`](https://github.com/id5463/birkar-2612-25799-problem6/actions/workflows/lean_action_ci.yml),
including the full build and `gate.sh` axiom/forbidden-token audit. No local Lean/Lake build,
test, or CI command is used for this branch. The work is tracked in
[PR #1](https://github.com/id5463/birkar-2612-25799-problem6/pull/1). Cloud verification of the
Lean implementation at commit `a049e0f` succeeded in
[Lean Action CI run 50893267602](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/50893267602):
both the full build and `gate.sh` passed (2m52s).

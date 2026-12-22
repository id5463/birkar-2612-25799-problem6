# 2-jet Wronskian determinant and Cartier flex section: equal principal ideals on the curve

Module: `BirkarProblem6/StringTheory/WeierstrassJetCartierBridge.lean`.

## 1. Main statement

Let `k` be a field with `2 ≠ 0` and `W = shortWeierstrassCurve f g` (`y² = x³ + fx + g`),
with affine coordinate ring `A = W.toAffine.CoordinateRing` and quotient map
`mk : k[X][Y] →+* A`. Let `xA = mk(C X)` and `yA = mk(Y)` be the coordinate-ring classes of
the curve coordinates. Then in `A`:

`Ideal.span {(scaledSecondJetMatrix (algebraMap k A f) (algebraMap k A g) xA yA).det}`
`= Ideal.span {weierstrassFlexSection W}`.

Moreover, for `2,3 ≠ 0`, combining this with `WeierstrassFlex.lean`'s existing
`weierstrassFlex_isRelativeEffectiveCartier` proves simultaneously:

1. principal ideal equality of the scaled 2-jet determinant and `weierstrassFlexSection` in `A`;
2. `IsRelativeEffectiveCartier` over `Spec k` of the closed principal quotient cut out by
   `Ideal.span {weierstrassFlexSection W}`.

Since effective Cartier divisors of principal ideals are determined by their defining
ideals (locally principal generators of the same ideal differ by a unit), this is the exact
principal-ideal basis for equality of the closed subscheme cut out by the jet determinant
with the previously verified affine Hessian–flex Cartier divisor.

## 2. Proof ingredients

- `curveX`, `curveY`: images of `xB = C X` and outer `yB = X` under `curveMk`.
- `curveMk_scalar`: `mk(C(C a)) = algebraMap k A a`, via `IsScalarTower` and
  `CoordinateRing.smul` (`x • y = mk(C x) * y` from Mathlib's `Affine/Point.lean`).
- `curveX_sq_relation`: in `A`, `yA² = xA³ + fA·xA + gA`, proved from
  `AdjoinRoot.mk_eq_mk` with factor `1` and the definition of `Affine.polynomial` at
  `a₁=a₂=a₃=0`, `a₄=f`, `a₆=g`.
- `eval_psi_at_curveX_eq_flexSection`:
  - two ring homs `k[X] →+* A`, namely `eval₂RingHom (algebraMap k A) xA` and
    `(curveMk).comp Polynomial.C`, agree on `C` (by `curveMk_scalar`) and on `X` (by
    definition of `xA`), hence are equal by `Polynomial.ringHom_ext`;
  - evaluating that equality at `W.Ψ₃` and rewriting with
    `map_Ψ₃_shortWeierstrassCurve` and `Polynomial.eval₂_eq_eval_map` gives
    `(W_A.Ψ₃).eval xA = mk(C W.Ψ₃) = weierstrassFlexSection W`.
- Apply `span_det_scaledSecondJet_eq_span_psi_on_curve` (from `WeierstrassJetWronskian.lean`)
  inside `A` with `IsUnit (2:A)` transported from `(2:k)≠0` along `algebraMap k A`.

## 3. Geometric interpretation and boundary

For `2,3 ≠ 0` on a field, the affine `z=1` piece of the Hessian–flex divisor — computed
geometrically from the plane cubic Hessian in `WeierstrassFlexProjective.lean` — is also
cut out by the **2-jet Wronskian determinant** of `{1,x,y}` with respect to `dx/y`. This is
the explicit affine computation of the statement that for `L = O_E(3O)` the 2nd jet
divisor `R_2(L)` is the Hessian–flex divisor.

For arbitrary polarization `L` of degree `3` (not necessarily `O_E(3O)` for a fixed origin),
the global origin-free rule uses `R_2` defined from `L` directly; `docs/OriginFreeR2RuleSpec.md`
records that general proof route.

All Lean proofs and axiom checks run on GitHub Actions; no local Lean commands are used.

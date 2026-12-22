# Reduced projective Hessian–flex section ring on smooth Weierstrass curves (P1.1)

Module: `BirkarProblem6/StringTheory/WeierstrassFlexProjectiveReduced.lean`.

## 1. Main results

For an algebraically closed field `k` with `(12 : k) ≠ 0` and smooth short curve
`W : y² = x³+fx+g` (`Δ = 4f³+27g² ≠ 0`), let `D` be the projective Hessian–flex zero scheme
`zeroScheme (flexSheafMap f g)` already constructed in `WeierstrassFlexProjective.lean`.

- `projectiveFlex_globalSections_isReduced`: **`IsReduced (Γ(D, ⊤))`** — the global-section
  ring of the projective flex divisor is reduced.
- `projectiveFlex_smooth_reduced_rank_nine_and_support`: simultaneously:
  - `IsReduced Γ(D, ⊤)`;
  - `Module.finrank k Γ(D, ⊤) = 9` (from the already-verified
    `projectiveFlex_globalSections_finrank_eq_nine`);
  - the affine flex point set maps injectively to **8 distinct maximal ideals** of the
    affine curve coordinate ring, all containing `weierstrassFlexSection`, and this set of
    maximal ideals has `Set.ncard = 8` (PR #13).
- `projectiveFlex_reduced_algebraicClosure_example`: concrete non-vacuous model
  `y² = x³ + 1` over `AlgebraicClosure ℚ` (`Δ = 27 ≠ 0`), giving `IsReduced Γ(D, ⊤)` and
  `finrank = 9`.

## 2. Proof

1. From PR #14 (`isReduced_affineFlexQuotient_smooth`), `Q_Z = A / (weierstrassFlexSection)`
   is reduced. The second factor `k` is a field (hence reduced).
2. `affineFlexQZ_prod_k_isReduced` proves `IsReduced (Q_Z × k)` directly by `Prod.ext` on
   components after applying `congrArg Prod.fst` / `Prod.snd` to `x^n = 0` (no need for a
   product `IsReduced` instance lookup).
3. `projectiveFlex_globalSections_isReduced` uses the already-proved `k`-algebra
   isomorphism `projectiveFlex_globalSections_algEquiv` (under the `flexGlobalAlgebra f g`
   algebra structure) identifying `Γ(D, ⊤)` with `Q_Z × k`: if `y^n = 0` in `Γ(D, ⊤)`, then
   `(e y)^n = e(y^n) = 0` by `map_pow`, so `e y = 0` by `IsReduced.eq_zero`, and `e.injective`
   with `map_zero` gives `y = 0`.

## 3. Geometric interpretation and honest scope

On a smooth short Weierstrass curve over an algebraically closed field with `12 ≠ 0`:

- the affine flex closed subscheme (z-chart) has reduced 8-dimensional quotient ring
  (`Q_Z` reduced, `finrank = 8`) and 8 distinct maximal-ideal closed points in its support;
- the infinity point `O` contributes the reduced field `k` factor in `Q_Z × k` and has local
  colength 1 (`infinityFlexLocal_finrank_eq_one`);
- the global section ring of the projective flex divisor is `Q_Z × k`, which is reduced and
  of dimension 9.

Scope precision: `IsReduced Γ(D, ⊤)` plus the reducedness of the local z-chart quotient and
the infinity local field contribution gives the algebraic evidence that all 9 closed
points carry multiplicity 1. A full `IsReduced` instance on the `Scheme` zero-scheme object
would additionally assemble the local reduced rings of stalks via open-cover reducedness;
that assembly is not claimed as a named `Scheme` typeclass instance here. Together with the
local coordinate computations and point counts proved in the companion modules, the `9`-point
multiplicity-free structure on smooth Weierstrass models is explicit and non-vacuous.

All Lean proofs and `#print axioms` run in GitHub Actions CI.

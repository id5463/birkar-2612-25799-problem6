# Eight distinct affine flex points on smooth short Weierstrass curves

Module: `BirkarProblem6/StringTheory/WeierstrassFlexPointSet.lean`.

## 1. Main result

For a field `k` with `(12 : k) ≠ 0` (so characteristic is neither `2` nor `3`) and smoothness
discriminant `Δ(f,g) = 4f³+27g² ≠ 0`, define the affine flex point set on the curve
`y² = x³+fx+g`:

`affineFlexPoints f g = {p : k × k | p.2² = p.1³ + f*p.1 + g ∧ Ψ₃.eval p.1 = 0}`.

Over an algebraically closed `k`:

- `ncard_affineFlexPoints`: **`Set.ncard (affineFlexPoints f g) = 8`**;
- `y_ne_zero_mem_affineFlexPoints`: every such point has `p.2 ≠ 0`;
- `negY_mem_affineFlexPoints` and `negY_fixed_point_free`: `(x,y) ↦ (x,−y)` maps the set
  to itself and has **no fixed points** (pairing the 8 points into 4 inverse pairs).

Concrete non-vacuous model (`affineFlex_algebraicClosure_example`):
on `y² = x³ + 1` over `AlgebraicClosure ℚ` (`Δ = 27 ≠ 0`, `12 ≠ 0`), the affine flex set
has cardinality `8` and explicitly contains `(0,1)`.

## 2. Proof structure

- Polynomial root count: `separable_short_psiThree` gives `Separable Ψ₃` (and `Squarefree`),
  so `Separable.nodup_roots` gives `Ψ₃.roots.Nodup`. Since `natDegree Ψ₃ = 4`
  (`natDegree_Ψ₃_shortWeierstrassCurve`) and `IsAlgClosed.splits` gives
  `Q.natDegree = Q.roots.card` (`Splits.natDegree_eq_card_roots`), the root multiset has
  cardinality 4 and no duplicates; `Multiset.toFinset_card_of_nodup` gives root finset
  cardinality `4`.
- Two y-solutions per root x: at a root `x` of `Ψ₃`, `x³+fx+g ≠ 0` by
  `no_common_root_cubic_psiThree` (a consequence of the explicit Bézout identity). Choosing
  `ys x` via `IsAlgClosed.exists_pow_nat_eq` with `n=2` gives `ys x ^ 2 = P(x)`. Since
  `P(x) ≠ 0`, `ys x ≠ 0`; since `2 ≠ 0`, `ys x ≠ -ys x`. Both `ys x` and `-ys x` satisfy
  the curve and `Ψ₃` equations. Conversely any `y` with `y² = P(x)` has
  `(y - ys x)(y + ys x) = 0`, hence `y = ys x` or `y = -ys x`.
- Pairwise disjoint fibers and sum: `pairF x = {(x, ys x), (x, -ys x)}` has `card = 2`
  (`simp` with `ys x ≠ -ys x`). Distinct `x` give disjoint finsets (`Finset.disjoint_left`
  via `Prod.fst` equality). `Finset.card_biUnion` with `Set.PairwiseDisjoint` yields
  `D.card = ∑_{x∈S} 2 = 4*2 = 8`, and `Set.ncard_coe_finset` translates to `Set.ncard`.

## 3. Relation to projective rank 9 and to the origin-free `R_2(L)` rule

In `WeierstrassFlexProjective.lean` we already proved for the projective Hessian divisor on
a short Weierstrass curve over `k` with `3 ≠ 0`:
- rank 8 on the affine `z=1` chart, exact local multiplicity 1 at infinity `O=[0:1:0]`, and
  global section module rank `8 + 1 = 9`.

This module proves that for a smooth model (`Δ≠0`) over an algebraically closed field with
`12≠0`, the 8 affine roots of `Ψ₃` correspond to **8 distinct points on the affine curve**
(two points `(x,±y)` for each of the 4 distinct x-roots). Adding the infinity flex `O`
gives **9 distinct geometric points** on the smooth curve (`L = O_E(3O)` special case of
`D_L = {p : O_E(3p) ≅ L}`).

Honest scope:
- Proved here: cardinality and non-emptiness of the **explicit set of affine points**,
  polynomial separability/squarefreeness, and pair structure.
- Already proved elsewhere in repo: projective Cartier divisor rank 9 and local colength 1
  at infinity, and the 2-jet Wronskian principal ideal identity.
- Not re-proved here as a quotient-ring `IsReduced` theorem: reducedness of the full scheme
  zero ideal follows from the simple divisorial multiplicities (vanishing sequence argument
  in the paper's `lem-wronskian` / smooth elliptic 3-torsion étaleness), while these explicit
  8+1 distinct closed points give the same geometric point count on an algebraically closed
  field because an effective degree-9 Cartier divisor with 9 distinct supporting closed points
  and total multiplicity 9 must have multiplicity 1 at each of them.

All Lean checks run on GitHub Actions only.

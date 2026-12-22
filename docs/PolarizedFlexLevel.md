# Origin-free 3-division / 2-jet flex rule for `deg A = 3`

Module: `BirkarProblem6/StringTheory/PolarizedFlexLevel.lean`.
Namespace: `BirkarProblem6.StringTheory`.

## 1. The geometric construction (and why origin-free matters)

Let `(E, A)` be a smooth projective polarized curve of genus `1` with `deg A = 3`, and let
`L` be a line bundle representing `A`. The complete linear system `|L|` embeds `E` as a
smooth plane cubic (up to `PGL(3)`). Its Hessian–flex divisor is the origin-free locus

    D_L = { p ∈ E : O_E(3p) ≅ L }.

- If `L = O_E(3O)` for a chosen origin `O` (a short Weierstrass model), this is `E[3]`.
  That special locus depends on `O` and is independent of changing the polarization class.
  Our earlier `projectiveFlexDivisorObj` on a fixed short Weierstrass curve proves the
  Cartier / rank-9 geometry for that special case.
- For a general `L` of degree `3`, `D_L` is a **coset (translate) of `E[3]`**, uniquely
  determined by `L`. No external Weierstrass origin is needed.
- It is also the second jet / Wronskian divisor `R_2(E, L)` of Birkar's paper:
  `r_{1,2} = C(3,1) = 3` and `c_{1,2} = C(3,2) = 3`, and its line bundle class is
  `3A + 3K_E = 3A` in `MCl(E)` (`K_E ~ 0`). In the short Weierstrass embedding with
  regular differential `dx/y`, the 2-jet Wronskian of `{1, x, y}` equals `Ψ₃(x)` up to a
  nonzero rational constant (`Ψ₃/4` with standard jet basis normalization); on the
  infinity chart it has local colength `1`. Thus on `L = O(3O)` it is exactly our
  previously verified projective Hessian Cartier divisor.

This rule maps `[(E, 0), A] ↦ [(E, 0), R_2(L)]` on the source subfunctor below, and is a
geometric candidate answering Problem (6) via differential/jet maps, distinct from the
discriminant `Δ` and from a fixed-coordinate branch divisor.

## 2. Exact source and target data (from original LaTeX)

Source `Ξ = (1, Φ_0, {3}, 3t)` (`B = 0`, so `c = 0` and `Φ_0 = {0}`):

- `p : X → S` is a smooth, projective, relative dimension-1 family of geometrically
  integral genus-one curves over characteristic `0` bases (reduced locally Noetherian
  schemes; geometric fibers taken over algebraic closure);
- `B = 0`;
- `A ∈ Pic(X/S)` (embedded into `MCl(X/S)` as in paper line 639), with degree `3` on each
  geometric fiber (`vol(A) = deg A = 3`, `vol(K_E + tA) = 3t`).

Non-empty and base-change closed: a smooth projective family of curves stays smooth
projective under base change, `Pic(X/S)` classes pull back naturally, and a specific
witness over `Spec ℂ` is `L = O_E(3O)`. On every fiber, `K_E ~ 0` is semi-ample defining
a constant contraction `f` to a point `Z`, and `A` is globally ample of degree `3 > 0`.

Target data: **`Ξ' = (1, Φ_1, {1, 9}, 9t)`**, `c' = 1`, `N_R = R_2(L)` (integral Cartier).

- `c' = 1 > 0`, source `c/c' = 0/1 = 0 ∈ ℤ_{≥0}`.
- Since `N_R` is an integral relative Cartier divisor (hence a relative Mumford divisor),
  its coefficients on smooth geometric fibers are integers (in fact `0` or `1`), all in
  `Φ_1`; `B = 0` also has coefficient `0 ∈ Φ_1`.
- `deg D_R = 9 > 0` on a projective curve, so `D_R` is globally ample (over the constant
  contraction `Z`). In `MCl`, `D_R ≡ 3A + 3K_E = 3A` (`a = 3 > 0`, `b = 0`).
- On smooth characteristic-0 fibers, flex points are simple: vanishing sequences of
  tangents to a smooth cubic are `(0,1,n)` with `n ∈ {2,3}` by Bézout, and Wronskian
  multiplicity is `n - 2 ∈ {0,1}`. There are `9` points counted with multiplicity
  (`ℓ² = 9`), so all 9 points occur with multiplicity `1`.
- Consequently `(E, tD_R)` is klt for `0 ≤ t < 1` and lc at `t = 1`. Over a smooth curve,
  prime divisors of high birational normal models give exactly the point multiplicities;
  no Hironaka or Kodaira-singularity classification is needed.
- Volume: `vol(K_E + tD_R) = deg(tD_R) = 9t`, so `σ'(t) = 9t`. `Γ' = {1,9}` is finite with
  positive entries and safely covers both the zero-dimensional general-fiber convention
  (`vol = 1`) and the literal `K+B≡0` global volume (`D_R^1 = 9`).

## 3. What `PolarizedFlexLevel.lean` proves now (zero `sorry`, zero custom axioms)

1. `levelFlexFiber q b = {p : q • p = b}` and `levelFlexTorsion q`:
   - non-emptiness under surjectivity of multiplication by `q`;
   - `levelFlex_parameter_injective` and `levelFlex_set_eq_iff`: actual point-set equality
     `D_b = D_{b'}` implies `b = b'`. It requires **no** torsion-freeness on the parameter
     group. (For `Pic^3` parameterized via an Abel isomorphism by group elements, this is
     the geometric point-set reconstructibility; lifting to `A = A' ∈ Pic(X/S)` uses the
     seesaw theorem for smooth projective curves.)
   - distinct parameter fibers are disjoint (`levelFlex_disjoint_of_ne`).
2. `levelFlexFiberEquivTorsion` and `levelFlex_natCard_eq_torsion`: any non-empty fiber
   is equivalent to the `q`-torsion subgroup by translation, so its cardinality equals
   the subgroup cardinality (`9` for smooth geometric level `3`, `3 ≠ 0`).
   `levelFlex_concrete_card_nine` gives a concrete checked cardinality-9 algebraic model.
3. `levelFlex_smooth_klt_coeff_interval` proves `t·m_i < 1` for `m_i ≤ 1`, `0 ≤ t < 1`,
   and `levelFlex_t_one_coeff_eq_one` proves sharpness at `t = 1`.
4. Target data lemmas: `levelFlexTargetC`, `levelFlexTargetGamma`, `levelFlexTargetSigma`,
   positivity, `c/c' ∈ ℤ`, `Φ_1` coefficient membership, `9 ∈ Γ'`, degree bound, and
   `levelFlex_targetVolumePoly_consistency` (`targetVolumePoly 1 3 0 (3*X) = 9X`).

## 4. Remaining bridge to full `S_{Ξ'}` in Lean

This module proves the exact group/level-set and target-number core. Full scheme-level
`S_{Ξ'}` proof still requires:

1. The paper's `prop-relative-jet-divisors` and genus-one Wronskian corollary
   (`cor-relative-wronskians`, original LaTeX lines 3335–3399 and 6858–6896) formalized
   at scheme level: gives finite flat relative Cartier `R_2`, degree `9`, strict base
   change, and isomorphism invariance. The `p_* L` rank-3 / base-change hypothesis and
   `P²` local-freeness come from Riemann–Roch + cohomology base change on smooth curves.
2. Cancellation under `L ↦ L ⊗ p^*N` in the determinant normalization
   (`O_X(R_2) ≅ L^⊗3 ⊗ ω^⊗3 ⊗ (det p_*L)^{-1}`), making `R_2` depend only on `A ∈ Pic(X/S)`.
3. Seesaw lifting from fiberwise `L_s ≅ L'_s` to `A = A' ∈ Pic(X/S)` (then `MCl`), and
   geometric family local stability (Kollár Definition–Theorem 4.7) on `[0,1]`.
4. Plugging the resulting predicate into `smmObj` with `Div` indexed by the family `x`
   (fixing the current `Div S` ambient-space freedom), and `S' = S_{Ξ'}`.

Coarse moduli spaces are **not** required for proving `assign_smm` and the natural
transformation `F ⟶ S_{Ξ'}`. They enter only for the later `ρ_R : M_F → M_{Ξ'}` /
quasi-finiteness statements.

## 5. Lookup record

- Read original LaTeX source in `.source` (lines 735–829, 934–975, 1012–1058, 2968–3030,
  3335–3399, 6858–6896; Problem (6) lines 514–542).
- Reused `Core.NumericalData` (`PhiSet`, `targetVolumePoly`) without redefinition.
- Checked external library inventory (subagent audit 2026-12-22): current local
  `Vendor/LogPairs` has zero `HasModelCalculus` instances and no non-normal `slc`;
  `MMP` `MMP.Mori.isKltPair_of_isSNC` is on Lean `v4.36` (port source only); our smooth
  curve route avoids needing non-normal slc or general SNC models altogether.

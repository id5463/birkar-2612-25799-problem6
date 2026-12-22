# Seesaw-to-quotient level bridge for relative polarization classes

Module: `BirkarProblem6/StringTheory/RelativePicLevelBridge.lean`.

## 1. Mathematical role in the `R_2(L)` reconstructibility proof

On a geometric fiber `(E,A)` with `deg A = 3`, equality of reduced flex divisors implies
`D_L = D_{L'}` as point sets (`D_L = {p : O(3p) ≅ L}`), and choosing a common point `p`
gives `L ≅ O(3p) ≅ L'`. Over a base scheme `S`, seesaw lifts fiberwise isomorphisms to

`L' ≅ L ⊗ p^* N` for some `N ∈ Pic(S)`,

so line bundle classes become equal **in the relative Picard group `Pic(X/S)`** (classes
modulo pullbacks from the base), not necessarily equal in the absolute `Pic(X)`.

Rather than hard-coding one implementation of `Pic` quotients, this module models:

- `P` = an `AddCommGroup` of absolute classes;
- `M` = an `AddCommGroup` of relative classes (`Pic(X/S)`);
- `π : P →+ M` = surjective additive homomorphism from absolute to relative classes
  (a kernel element `d` with `π d = 0` corresponds to a class coming from a base pullback,
  i.e. `d ∈ ker π`).

Given surjectivity of multiplication by `q` on `P` (geometric input: multiplication-by-`q`
is surjective on the group of line-bundle classes of degree `0` over an algebraically closed
field of characteristic not dividing `q`), the module proves:

1. `levelFlex_mulSurj_of_surjective_hom`: multiplication by `q` is surjective on `M` too.
2. `levelFlex_relative_parameter_injective`: the map `b ↦ {x : M | q•x=b}` is injective on
   relative parameters in `M`, reusing `PolarizedFlexLevel.lean`'s generic theorem.
3. `levelFlex_seesaw_kernel_difference`: if
   `levelFlexFiber q (π p) = levelFlexFiber q (π p')`, there exists **`d : P` such that
   `π d = 0` and `p' = p + d`** — explicitly exhibiting the base-pulled-back difference
   class. Composed with seesaw, this is the algebraic core of `A = A' ∈ Pic(X/S)`.

## 2. Non-vacuous concrete model

`levelFlex_seesaw_concrete_rationals` instantiates `P = M = ℚ`, `q = 3`, `π = id`, and proves:

- `x ↦ 3•x` is surjective on `ℚ` (explicit preimage `y/3`);
- the fiber over `5/3` is non-empty and explicitly contains `5/9`;
- the kernel-difference conclusion holds.

This infinite group has multiplication by `3` surjective (unlike any finite abelian group
with nontrivial 3-torsion, where surjectivity of a self-map on a finite set would force
injectivity). That is why it models the infinite elliptic group rather than `E[3]` itself.

## 3. Remaining geometric bindings (explicit external theorem inputs)

To apply this module to actual schemes:

- Instantiate `P` and `M` with Mathlib/Aglib line-bundle class groups (or `MCl`) and `π`
  with the natural map modulo pulled-back classes; prove `Function.Surjective π` from the
  definition of relative class groups as quotients.
- Provide multiplication-by-3 surjectivity on fiber `Pic^0` classes over algebraically
  closed fields with `char ≠ 3` (equivalently `E[3]` is finite étale of size `9` or `[3]`
  is an isogeny of degree `9`; standard elliptic curve theory — an external theorem input
  in the strict-axiom local repository, and an external literature theorem with citation
  in the PaperLib ledger repository).
- Invoke seesaw to produce `π(p') = π(p)` from equality of point sets on all geometric
  fibers (`PolarizedFlexLevel.lean` supplies injectivity of actual reduced point sets).
- No `Pic(X)` torsion-freeness is assumed or needed (indeed `Pic^0(E)` has 3-torsion).

All Lean verification of this module runs in GitHub Actions.

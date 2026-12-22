# Coefficient divisor `D_{α,β} = σ + α div(f) + β div(g)`

Module: `BirkarProblem6/StringTheory/WeierstrassCoefficientDivisor.lean`.
Namespace: `BirkarProblem6.StringTheory`.

## 1. Why this is a new candidate, not another `Δ`

On a marked short Weierstrass model over `B`, `L = -K_B`, one has
`f ∈ H⁰(L⁴)` and `g ∈ H⁰(L⁶)`. For rational coefficients write
`α = p/m`, `β = q/m` with `m > 0`. Then

- `α div(f) + β div(g)` has class `a L` with `a = 4α + 6β`;
- its `m`-multiple is the principal divisor `div(f^p g^q)`;
- the full rational divisor is `D_{α,β} = σ + (1/m) div(f^p g^q)`, whose integral
  Cartier representative after multiplication by `m` is `m σ + div(f^p g^q)`.

`V(f)` and `V(g)` record coefficient zeros, not multiplicities of roots of the cubic
or of `Δ`. Under a unit rescaling `(f,g) ↦ (u⁴f,u⁶g)`, the principal ideal of
`f^p g^q` is unchanged. This is an ideal-level statement; at the level of abstract
line bundle sections, `div(f)` and `div(g)` themselves are unchanged because `u` is a
unit.

## 2. Exact Lean content

The module reuses `maxMinorIdeal`, `maxMinorIdeal_map`, `maxMinorIdeal_square`,
`sum_irreducible_ord_deg_le`, `weierstrassDiscriminant`, and `weierstrassVolCoeff`.
It does not redefine any of them.

- `coefficientGenerator p q f g = f^p * g^q` and
  `coefficientCokernelMatrix` — the diagonal `2 × 2` matrix with diagonal entries
  `f^p` and `g^q`.
- `maxMinorIdeal_coefficientCokernelMatrix` and its `_map` version prove
  `Fitt_0(coker Φ) = ⟨f^p g^q⟩` and strict commutation with every ring homomorphism.
- `coefficientGenerator_rescale` and `span_coefficientGenerator_rescale` prove
  `u^(4p+6q)` scaling and invariance of the principal ideal for `IsUnit u`.
- `coefficientGenerator_ne_zero` and `coefficientGenerator_natDegree_le`: when
  `deg f ≤ 4H`, `deg g ≤ 6H`, the generator degree is at most `(4p+6q)H`.
  `coefficientGenerator_closed_points_le` turns this into the weighted sum of
  multiplicities over any finite pairwise non-associated irreducible closed-point set.
- `mul_coefficientSlope_ratio` proves `(m : ℚ) · (4(p/m)+6(q/m)) = 4p+6q`, matching
  the generator scaling exponent and the effective slope `a = 4α+6β`.
- `coefficientVolCoeff d a = a^d − (a−1)^d` and `coefficientVolCoeff_pos`: the
  general class-scale self-intersection coefficient is positive for `d ≥ 1`, `a > 1`.
- `coefficient_k3_candidate_table`: for `α = 1/4`, `β = 1/6`, the slope is `2`, the
  `d=2` coefficient is `3`, and multiplication by `(-K_{ℙ¹}) = 2` gives `6`, equal
  to the existing `c = 1/6` K3 volume scale.

### Non-renaming witness

For `f = X`, `g = X + 1` over `ℚ[X]`, both sections are nonzero, but the generator
`X(X+1)` vanishes at `X = 0` while `Δ(X,X+1)` evaluates to `27`. The theorem
`coefficientGenerator_span_ne_discriminant_example` proves their principal ideals
are unequal by evaluating any hypothetical generator factorization at zero.
This is a principal ideal / support difference, not merely a different parameter name.

## 3. Lookup record

Checked before writing:

- Local repository grep for `coefficientGenerator`, `coefficientSlope`,
  `coefficientVolCoeff`, and `divisorialPart`: no existing candidate module or names.
- Existing algebraic and height APIs reused directly from `CokernelAndMinors.lean`,
  `FunctionFieldHeight.lean`, and `Weierstrass7Brane.lean`.
- GitHub `gh api` tree query against `kangxyz/aglib` at the Lake-pinned commit
  `4f65be4eafa8964bd1f7a83682e99aa8165bd418` located the later scheme interfaces to use:
  `Aglib/AlgebraicGeometry/Curves/Divisors/{Basic,Pullback,RegularSections}.lean`,
  `EffectiveCartierDivisor/Relative/{BaseChange,ZeroScheme}.lean`, and
  `Curves/Picard/DivisorClass.lean`.
- No new generic Fitting ideal, Cartier predicate, or volume polynomial operation is defined.

## 4. Exact boundary before calling this a Birkar divisor rule

This module proves the algebraic/cokernel core. A complete rule still needs:

1. a universal marked family where `f,g` are sections of line bundles and the source
   subfunctor (nonzero on geometric fibers for positive α or β, plus the chosen
   singularity hypothesis) is non-empty and closed under base change;
2. relative effective Cartier / Mumford divisor structure for `σ`, the pulled-back
   coefficient divisors, and their rational combinations;
3. genuine `S_{Ξ'}` membership: relative `slc` target pairs, semi-ampleness of `K+B`,
   relative ampleness over the associated map, small-`t` `slc` via actual discrepancy
   computations rather than only codimension-one multiplicity;
4. true general-fiber volume values in `Γ'` and the volume polynomial `σ'`, not just
   membership in the mechanically generated finite set;
5. only then, if reconstructibility is desired, injectivity on polarization classes
   in `MCl` and a real (non-yoneda-trivial) coarse moduli target.

The coefficient `m` should be the common denominator of `α,β`; `c' = 1/m` then
captures the boundary coefficients via `Φ_{1/m}`.

## 4b. SNC domain and `K+B ≡ 0` target simplification from the original LaTeX

Direct inspection of `arXiv:2612.25799v1` source
(`canonical-marking-modular-compactification-12.tex`, lines 735–780, 934–976,
1012–1068) gives two exact simplifications:

* For a stable minimal model `(X,B),D`, the target conditions are: projective
  connected `slc` pair, effective `D`, `K_X+B` semi-ample defining `f`, `D` ample
  over `Z`, and `(X,B+tD)` `slc` for small `t`. `Ξ'`-data additionally requires
  `c' > 0`, `c/c' ∈ ℤ_{≥0}`, coefficient conditions, `vol(D|_F) ∈ Γ'` for
  general fibers of `f`, and `vol(K_X+B+tD) = σ'(t)` near zero.
* When `K_X+B ≡ 0`, the contraction `f` is constant, `D_R` is globally ample,
  general fibers are zero-dimensional with convention `vol(D_R|_F)=1`, and
  `σ'(t) = (D_R)^d t^d`. Therefore `Γ' = {1}` and `c' = 1/m` for the integralized
  representative `mD_R = mσ + div(f^p g^q)`.

The domain predicate `coefficientSncInput f g` is `Squarefree f ∧ Squarefree g ∧
IsCoprime f g`. The new root theorem
`coefficientSncInput_disc_ne_zero_at_generator_root` proves that for positive
`p,q` and `(2,3) ≠ 0`, **every zero of `f^p g^q` has `Δ(f,g) ≠ 0`**. The proof is
direct Bézout evaluation: a root of `f` cannot be a root of `g` by `IsCoprime`, and
`Δ = 4f³+27g²` is then nonzero (and symmetrically at a root of `g`). Geometrically:

* the base zero divisors of `f` and `g` have disjoint reduced supports;
* over every point of those supports, the elliptic fiber is smooth (`Δ ≠ 0`), so
  the pulled-back fiber components and `σ` avoid singular-fiber loci and form an
  SNC boundary;
* the remaining singularity ingredient is the standard `slc/klt` theorem for SNC
  boundaries with all coefficients `< 1`, giving a positive small-`t` interval;
* with `v = (D_{α,β})^d = a^d - (a-1)^d` times the base volume factor, the target
  numbers are `c' = 1/m`, `Γ' = {1}`, and `σ'(t) = v t^d`.

For `(α,β) = (1/4,1/6)`, `m = 12` and on K3 over `ℙ¹` the class scale is `a = 2` and
`v = (D)^2 = 6`, so the target polynomial is `σ'(t) = 6t²` (`coefficientTarget_k3_polynom`
verifies the exact `c'`, `Γ'`, and polynomial shape).

Additional target-coefficient checks:

* `coefficient_boundary_coefficients_mem_phiSet`: the coefficients `1`, `p/m`, `q/m`
  of `D_R` on `σ`, `V(f)`, `V(g)` all belong to `Φ_{1/m}`.
* `coefficient_small_t_boundary_lt_one`: for `α,β ≥ 0`, `t ≥ 0`, whenever
  `t(1+α+β) < 1`, all three boundary coefficient groups `t`, `tα`, `tβ` are
  nonnegative and strictly `< 1`.
* `coefficient_k3_small_t_witness`: at `(α,β)=(1/4,1/6)`, `t=1/2` gives exact
  boundary coefficients `(1/2, 1/8, 1/12)` (and `t(1+α+β)=17/24 < 1`).

At the scheme level, the corresponding external bridge now has an exact upstream
signature (`AxiomMath/MMP`, commit `53e5ba1a99cff54a19cae10b910942ef991710e2`,
`MMP/AlgebraicGeometry/Singularities/SncDiscrepancy.lean`):

`MMP.Mori.isKltPair_of_isSNC` — for an algebraically closed field of characteristic
zero, on a smooth variety with a `Q`-divisor `B` whose support is SNC and with
`B.coeff E < 1` for every prime divisor `E`, proves `IsKltPair`. Together with the
portable `isKlt.isLogCanonical` / `IsKlt` direction and the paper's own `slc` target
definition, this is the external SNC-klt bridge for our domain. It is not a Lake
dependency of the `v4.34.1` repository; the next integration step is to port or call
the matching theorem in the toolchain used by the full-paper Core.

## 5. Verification policy

All Lean compilation, `#print axioms` gates, and forbidden-token gates run in GitHub
Actions. This document records the algebraic module's scope without treating it as
the full `S_{Ξ'}` theorem.

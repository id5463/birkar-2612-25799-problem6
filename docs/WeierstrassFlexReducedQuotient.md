# Reducedness of the affine flex quotient ring on smooth Weierstrass models

Module: `BirkarProblem6/StringTheory/WeierstrassFlexReducedQuotient.lean`.

## 1. Main theorems

Let `k` be an algebraically closed field with `(12 : k) ≠ 0` (characteristic `≠ 2, 3`) and
smooth short Weierstrass curve `W : y² = x³+fx+g` (`Δ = 4f³+27g² ≠ 0`). Let
`A = W.toAffine.CoordinateRing` and `s = weierstrassFlexSection W`.

`isReduced_affineFlexQuotient_smooth` proves:

    IsReduced (A ⧸ Ideal.span {s}).

Concrete non-vacuous instance: `isReduced_affineFlexQuotient_algebraicClosure_example`
proves this on `y² = x³+1` over `AlgebraicClosure ℚ`.

Combined with `affineFlexQuotient_finrank_eq_eight` (already on `main`, giving
`Module.finrank k (A ⧸ Ideal.span {s}) = 8`) and `ncard_maximal_ideals_support_eq_eight`
(8 distinct maximal ideals containing `s`), this gives the complete affine picture:

**On a smooth short Weierstrass model over an algebraically closed field with `12 ≠ 0`,
the affine flex Cartier divisor is an effective Cartier divisor whose coordinate-ring
quotient is a reduced 8-dimensional `k`-algebra with exactly these 8 points.**

Adding the infinity point `O` (local colength `1` and rank contribution `1` already proved
in `WeierstrassFlexProjective.lean`), the projective Hessian–flex divisor is the **sum of
9 distinct reduced points** (`8 + 1 = 9`).

## 2. Two layers of proof

### Layer A: pure commutative algebra (`isReduced_of_distinct_maximal_finrank`)

General reusable statement: for a field `k`, commutative `k`-algebra `Q` and finite
index type `ι`, suppose a family `M : ι → Ideal Q` of ideals is

- pairwise maximal (`∀ i, (M i).IsMaximal`),
- injective (`Function.Injective M`), and
- satisfies `Module.finrank k Q = Fintype.card ι`.

Then `IsReduced Q`.

Proof:
- The quotient maps `Q → Q⧸M i` form a linear map `Φ : Q →ₗ[k] ((i:ι) → Q⧸M i)`. Because
  `M` are distinct maximal ideals they are pairwise comaximal
  (`Ideal.IsMaximal.coprime_of_ne` + `Ideal.isCoprime_iff_sup_eq`), so by the Chinese
  remainder theorem (`Ideal.pi_quotient_surjective`) **`Φ` is surjective**.
- Each quotient `Q⧸M i` is a field (`Ideal.Quotient.field` from the local `IsMaximal`
  instance), hence a nontrivial vector space over `k` with `Module.finrank_pos`
  (`finrank ≥ 1`). By `Module.finrank_pi_fintype`, `finrank W = Σ_i finrank(Q⧸M i) ≥ card ι`.
- Surjectivity gives `(Q⧸ker Φ) ≃ₗ[k] W` (`LinearMap.quotKerEquivOfSurjective`), and
  `Submodule.finrank_quotient_add_finrank` gives
  `finrank W + finrank(ker Φ) = finrank Q = card ι`. Together with `card ι ≤ finrank W`,
  `omega` gives `finrank(ker Φ) = 0`, so `ker Φ = ⊥` (`Submodule.finrank_eq_zero`).
- If `x` is nilpotent (`x^n = 0`), its image in each field `Q⧸M i` satisfies
  `mk(x)^n = 0`, so `pow_eq_zero` makes the image zero, i.e. `x ∈ M i` for all `i`.
  Therefore `(Φ x) i = 0` for every `i`, so `x ∈ ker Φ = ⊥` and `x = 0`. That is exactly
  the `eq_zero` field of `IsReduced`.

### Layer B: specialization to `Q = A / (s)`

- `ι := affineFlexPoints f g` has `Fintype.card ι = 8` from `ncard_affineFlexPoints`
  (`Set.finite_of_ncard_ne_zero` supplies `Fintype` instance and `Nat.card` bridge).
- For each point `i`, `weierstrassFlexSection` lies in `pointIdeal(i)` (PR #13), hence in
  `ker(evalAtPoint_i)`; thus `J = span{s} ≤ ker(evalAtPoint_i)` and `Ideal.Quotient.lift`
  produces a well-defined ring hom `ψ_i : Q →+* k`. Surjectivity of `evalAtPoint` makes
  `ψ_i` surjective (`Ideal.Quotient.lift_mk`), so `M i := ker(ψ_i)` is maximal in `Q`
  (`RingHom.ker_isMaximal_of_surjective`).
- `M` is injective: taking `comap` of `M i` under the quotient projection recovers
  `pointIdeal(i)` (via `pointIdeal_eq_ker_evalAtPoint`), and the 8 point ideals are
  pairwise distinct by `pointIdeal_injOn_affineFlexPoints`.
- `finrank k Q = 8` (`affineFlexQuotient_finrank_eq_eight`) equals `Fintype.card ι`.

No local Lean execution was used; all compilation and `#print axioms` checks run in
GitHub Actions. Proof terms use only standard Mathlib `ring`/`linear_combination`/
quotient/field/CRT/finrank APIs with standard axioms.

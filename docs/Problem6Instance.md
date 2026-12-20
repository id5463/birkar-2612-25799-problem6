# Problem (6) Instance: Concrete `FunctorialDivisorRule`s from Weierstrass Data

This note records the first **concrete instances** of Birkar's
`FunctorialDivisorRule` (arXiv:2612.25799v1, §3.1) in this repository, built to
answer the shape of **Problem (6)** (`canonical-marking-modular-compactification-12.tex`,
lines 514–542):

> *Further divisor rules.* Find new geometric constructions that canonically
> assign effective divisors to polarised varieties. … A particularly general
> source of candidates is the evaluation morphism
> `H⁰(X, ℱ) ⊗_k O_X → ℱ` and its jet variants `→ P_X^m(ℱ)` … When such a morphism
> is generically surjective, **the divisorial part of the zero scheme of its
> maximal minors gives a canonical effective divisor.**

The Lean module is
[`BirkarProblem6/Problem6Instance.lean`](../BirkarProblem6/Problem6Instance.lean).

---

## 0. Setup (base category, functors, divisor object)

- `BaseCat := (CommRingCat.{0})ᵒᵖ` — affine schemes.
- `weierstrassDataFunctor : BaseCatᵒᵖ ⥤ Type`, `X ↦ X₀ × X₀`: a family over the
  base ring `R` is a pair `(f, g)` (Weierstrass data). Base change along
  `g : T ⟶ S` (a ring map `S →+* T`) is `(f, g) ↦ (φ f, φ g)` by `ringMapOf g`.
- `discriminantTarget : BaseCatᵒᵖ ⥤ Type`, `X ↦ X₀` — the discriminant class.
- `affDiv S := ringAt S` — a principal divisor by its defining element;
  `affIdealDiv S := Ideal (ringAt S)` — an ideal of the base ring, the
  "maximal-minor divisor" reading of Problem (6).

## 1. Rule A — discriminant rule (`weierstrassDiscriminantRule`)

`FunctorialDivisorRule (Base := BaseCat) weierstrassDataFunctor discriminantTarget affDiv`:

| field | value |
|---|---|
| `assign (f, g)` | `Δ(f, g) = 4 f³ + 27 g²` |
| `divPullback g D` | `g.unop.hom D` (apply the ring map) |
| `smmObj x D` | `D = Δ(f, g) ∧ D ∈ maxMinorIdeal (sylvesterCubic f g)` |
| `toSMM` | `D` itself (as an element of the base ring) |
| `assign_smm` | from `rfl` and `weierstrassDiscriminant_mem_maxMinorIdeal` |
| `assign_baseChange` | `map_weierstrassDiscriminant` (arbitrary base change) |

The `smmObj` is deliberately **not** the tautology `D = Δ` alone: the second
conjunct is the "maximal-minor zero scheme" sentence of Problem (6):
`maxMinorIdeal (sylvesterCubic f g) = ⟨Δ(f, g)⟩`
(`maxMinorIdeal_sylvesterCubic`) — the `0`-th Fitting ideal of the cokernel of
the `5 × 5` Sylvester matrix of `x³ + f x + g` and `3 x² + f`
(`det_sylvesterCubic : det(Syl) = Δ`).

Instantiating `FunctorialDivisorRule.toNatTrans` gives
`weierstrassDiscriminantNatTrans : weierstrassDataFunctor ⟶ discriminantTarget`.

## 2. Rule B — maximal-minor rule (`weierstrassFittRule`)

`FunctorialDivisorRule (Base := BaseCat) weierstrassDataFunctor discriminantTarget affIdealDiv`:

| field | value |
|---|---|
| `assign (f, g)` | `maxMinorIdeal (sylvesterCubic f g) = ⟨Δ(f, g)⟩` |
| `divPullback g D` | `Ideal.map g.unop.hom D` |
| `smmObj x D` | `D = maxMinorIdeal (sylvesterCubic f g)` |
| `assign_baseChange` | `maxMinorIdeal_sylvesterCubic` + `Ideal.map_span` + `map_weierstrassDiscriminant` |

This is the literal `Fitt_0` reading of "the divisorial part of the zero scheme
of its maximal minors": the assigned object is the ideal sheaf of the zero
scheme of the maximal minors, which here equals the principal ideal `⟨Δ(f, g)⟩`.

## 3. Honest scope (what these instances are and are not)

- They are **affine** (`CommRingCat.{0})ᵒᵖ`): no schemes, no `Proj`, no `MCl`,
  no relative Mumford divisors — the same abstraction level as
  `BirkarProblem6/Core/DivisorRule.lean`.
- `smmObj` is a **predicate with content** (discriminant + membership in the
  maximal-minor ideal), not a scheme-theoretic "target membership in `S_Ξ'`".
  A full target-membership predicate would need scheme-level klt/lc notions.
- Scheme-level klt/lc **now live in this repo**, ported to Lean v4.34.1:
  see `BirkarProblem6/Vendor/LogPairs.lean` (`logDiscrepancy`, `IsKlt`,
  `IsLogCanonical`, `IsQFactorial`) and `docs/LogPairsPort.md`.
  Upstream: `facebookresearch/atlas-lean` `LogPairs.lean` on Lean v4.36.0;
  `AxiomMath/MMP` (MMP in dimension ≤ 4) and `AffineLogThresholds.lean`
  (`localThreshold` by integrability of `|f|^{−2c}`) also on v4.36.0.
  The port keeps the *shape* of `logDiscrepancy M p = 1 + canonicalDivisor M p
  − pulledCombinationCoefficient M adjoint p` and `IsKlt P := HasModelCalculus P
  ∧ ∀ M p, 0 < logDiscrepancy M p` on the v4.34.1 API.
- Compared with the paper: these are affine instances of the shape of Problem (6)
  (divisor from maximal minors of a degeneracy morphism); the novelty argument
  (vs §5–6 jets of the paper) is the Sylvester cokernel: its `Fitt_0` **is**
  `⟨Δ⟩`, the 7-brane divisor.

## 4. References inside this repo

- `maxMinorIdeal`, `maxMinorIdeal_map`, `maxMinorIdeal_square`,
  `maxMinorIdeal_eq_of_compat` — `BirkarProblem6/Rules/CokernelAndMinors.lean`.
- `weierstrassDiscriminant`, `sylvesterCubic`, `det_sylvesterCubic`,
  `maxMinorIdeal_sylvesterCubic`, `map_weierstrassDiscriminant` —
  `BirkarProblem6/StringTheory/Weierstrass7Brane.lean`.
- `FunctorialDivisorRule`, `FunctorialDivisorRule.toNatTrans` —
  `BirkarProblem6/Core/DivisorRule.lean`.


## 5. How the ported klt layer connects to `smmObj` (roadmap)

`BirkarProblem6/Vendor/LogPairs.lean` now provides the scheme-level predicates
`logDiscrepancy`, `IsKlt`, `IsLogCanonical` on Lean v4.34.1, and
`Vendor/LogPairsWitness.lean` has a concrete witness (`trivialLogPairC : LogPair ℂ 0`).
The remaining connection to the `smmObj` fields of the two `FunctorialDivisorRule`
instances above is:

1. for a Weierstrass datum `(f, g)` build the `LogPair` of the total space,
   boundary `0` (or the zero-section `σ`), adjoint the discriminant;
2. show the `logDiscrepancy` at every prime divisor of every birational model is `> 0`
   (a `HasModelCalculus` instance + the discrepancy computations in
   `StringTheory/BlowupLogDiscrepancy.lean`);
3. then `smmObj x D` could be strengthened from
   `D = Δ ∧ D ∈ maxMinorIdeal (sylvesterCubic f g)` to a genuine
   `IsKlt`-membership condition.

None of 1–3 is done; this section only records the interface.

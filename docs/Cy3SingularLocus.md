# Singular Locus of the Explicit Elliptic CY3 over ℙ² (`explicit_cy3_over_P2`)

This note closes item 3 of *Exact Scope & Next Open Deep Targets* in
[`docs/WeierstrassHigherDim.md`](WeierstrassHigherDim.md) §5:

> "Prove `X` in `explicit_cy3_over_P2` is globally smooth (or classify all isolated
> singularities of `Δ = 0` for `f = Σ bᵢ¹²`, `g = Σ bᵢ¹⁸`)."

Answer obtained here: **the affine Weierstrass threefold `X` has exactly one singular
point, the origin `(x, y, b₀, b₁, b₂) = (0, 0, 0, 0, 0)`.** Equivalently, the affine
part of `X` is smooth away from `0`, and the only singularity is the one already
visible at `b = 0` (where `f = g = Δ = 0`).

> **Status of this note.** Proved in Lean, kernel-checked by the repository's Lean
> Action CI. Module:
> [`BirkarProblem6/StringTheory/Cy3SingularLocus.lean`](../BirkarProblem6/StringTheory/Cy3SingularLocus.lean).
> The declarations are `pderiv_weierstrassDiscriminant_cy3`,
> `eval_cy3_critical_eq_zero`, and `explicit_cy3_singular_iff`. §5 records the
> numeric checks that were run before the formalization.

All symbols below are written in plain Unicode (no LaTeX delimiters) so the file reads
correctly in any renderer.

---

## 1. Setup

Over the base ring `R = ℂ[b₀, b₁, b₂]` put

    f := Σᵢ bᵢ¹²,        g := Σᵢ bᵢ¹⁸          (i = 0, 1, 2)
    Δ := weierstrassDiscriminant f g = 4 f³ + 27 g²

and the total-space Weierstrass polynomial (variables `0 = x`, `1 = y`, `2, 3, 4 = b₀, b₁, b₂`)

    P := weierstrassTotalEq f g = y² − x³ − f(b)·x − g(b)  ∈  ℂ[x, y, b₀, b₁, b₂].

The affine model of `X` is `X : P = 0`. A point `(x₀, y₀, b₀, b₁, b₂)` on `X` is a
singular point (in the Jacobi sense) when all five partial derivatives `∂P` vanish
there.

The two ingredients already in the repository:

- `pderiv_weierstrassDiscriminant` — for any `n` and any `i : Fin n`,
      ∂ᵢ Δ = 12 f² ∂ᵢ f + 54 g ∂ᵢ g
- `weierstrass_nodal_singular_iff_disc_singular` — for `f(b) ≠ 0`:
      (∀ j, ∂ⱼ P = 0) ⟺ y₀ = 0 ∧ 3x₀² + f(b) = 0 ∧ Δ(b) = 0 ∧ ∀ i, ∂ᵢ Δ(b) = 0
- `weierstrass_additive_singular_iff_dg_zero` — for `f(b) = 0`:
      (∀ j, ∂ⱼ P = 0) ⟺ x₀ = 0 ∧ y₀ = 0 ∧ g(b) = 0 ∧ ∀ i, ∂ᵢ g(b) = 0

---

## 2. The derivative of `Δ` in closed form

`f` is homogeneous of degree 12 and `g` of degree 18, with the explicit derivatives

    ∂ᵢ f = 12 bᵢ¹¹,        ∂ᵢ g = 18 bᵢ¹⁷.

Substituting into `pderiv_weierstrassDiscriminant` gives, for every `i : Fin 3`,

    ∂ᵢ Δ = 144 f² bᵢ¹¹ + 972 g bᵢ¹⁷
         = 36 · bᵢ¹¹ · (4 f² + 27 g · bᵢ⁶).                                  (1)

In particular `bᵢ = 0` makes the `i`-th component vanish identically, so only the
coordinates with `bᵢ ≠ 0` contribute to the condition `∀ i, ∂ᵢ Δ = 0`.

---

## 3. Core proposition: the critical points of `Δ` lie where `f = g = 0`

**Proposition.** If `b = (b₀, b₁, b₂) ≠ 0` and `∂ᵢ Δ(b) = 0` for all `i : Fin 3`, then
`f(b) = 0` and `g(b) = 0`.

**Proof.** Let `S := { i : bᵢ ≠ 0 }`. Since `b ≠ 0`, `S` is nonempty; write
`k := |S| ∈ {1, 2, 3}`. For each `i ∈ S`, (1) together with `bᵢ¹¹ ≠ 0` yields

    4 f² + 27 g bᵢ⁶ = 0.                                                  (2)

There are two cases.

- **Case `g = 0`.** Substituting into (2) gives `4 f² = 0`, hence `f = 0`. Done.

- **Case `g ≠ 0`.** For any `i, j ∈ S`, (2) gives `27 g bᵢ⁶ = −4 f² = 27 g bⱼ⁶`.
  Cancelling `27 g ≠ 0` gives `bᵢ⁶ = bⱼ⁶`. Hence `C := bᵢ⁶` is independent of `i ∈ S`,
  and `C ≠ 0`. For `i ∈ S` we have `bᵢ¹² = C²` and `bᵢ¹⁸ = C³`; for `i ∉ S` those terms
  are `0`. Therefore

      f(b) = k C²,        g(b) = k C³.

  Substituting back into (2):

      0 = 4 (k C²)² + 27 (k C³) · C = k C⁴ (4k + 27).

  But `k C⁴ ≠ 0`, while `4k + 27` equals `31`, `35`, `39` for `k = 1, 2, 3` — all
  nonzero. Contradiction; this case cannot occur.

So `g = 0` forces `f = 0`, proving the proposition. ∎

---

## 4. Closing the item: the singular locus of `X`

Let `(x₀, y₀, b)` be a singular point of `X`, i.e. `P = 0` and `∂ⱼ P = 0` for all `j`.

- If `f(b) = 0`, the additive criterion yields `x₀ = y₀ = 0` and `∀ i, ∂ᵢ g(b) = 0`.
  Since `∂ᵢ g = 18 bᵢ¹⁷`, every `bᵢ = 0`, hence `b = 0`. The point is the origin.

- If `f(b) ≠ 0`, then `b ≠ 0` (as `b = 0` would give `f(b) = 0`). The nodal criterion
  gives `∀ i, ∂ᵢ Δ(b) = 0`, so the proposition above gives `f(b) = 0`, contradicting
  `f(b) ≠ 0`. This case is impossible.

**Conclusion.** The affine singular locus of `X` is the single point
`(0, 0, 0, 0, 0)`; `X` is smooth away from the origin.

### Lean declarations (in `BirkarProblem6/StringTheory/Cy3SingularLocus.lean`)

1. `pderiv_cy3F` / `pderiv_cy3G` — `∂ᵢ f = 12 bᵢ¹¹`, `∂ᵢ g = 18 bᵢ¹⁷`.
2. `pderiv_weierstrassDiscriminant_cy3` — the closed-form identity (1).
3. `eval_cy3_critical_eq_zero` — the §3 proposition (uses
   `S := Finset.univ.filter (fun i => b i ≠ 0)`, `Fin.sum_univ_three`, and the case
   analysis on `k = S.card ∈ {1,2,3}`).
4. `explicit_cy3_singular_iff` — `(∀ j, ∂ⱼ P = 0) ⟺ x₀ = y₀ = 0 ∧ b = 0`, obtained by
   combining the two existing singularity criteria with declaration 3.

---

## 5. Numerical checks actually run

A complex floating-point check (Python, double precision) confirms the two algebraic
steps:

- **Identity (1)** was verified against finite differences of `Δ` at random
  `b ∈ ℂ³`: agreement to `1e-2` relative, for all three directions.
- **The proposition** was exercised two ways:
  - a `b ≠ 0` with `f(b) = g(b) = 0` was constructed explicitly (via
    `b = (1, z, z̄)` with `u = z⁶`, `v = z̄⁶` solving `u + v + 1 = 0`, `u² + v² + 1 = 0`,
    i.e. `s = u + v` a root of `s³ + 3s − 2 = 0`, `s ≈ 0.5960716380`). At that point
    `max|∂ᵢ Δ| ≈ 2.6e-12`, `f`, `g` both `~1e-15`, consistent with (1).
  - a random search over 1000 points of `ℂ³` found no other critical point of `Δ`,
    consistent with the conclusion that the critical locus is the codimension-2 set
    `{f = g = 0} \ {0}`.

These checks are sanity checks, not proofs; the kernel-checked statements are the
three declarations of §4.

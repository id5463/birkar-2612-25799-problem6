# Weierstrass Flex Values: Exact `8H` Usage B Bounds

**Module:** `BirkarProblem6/UsageB/WeierstrassFlexUsageB.lean`
**Namespace:** `BirkarProblem6.UsageB.WeierstrassFlexUsageB`
**Toolchain:** Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`

## 1. Definition and reuse audit

For `f g : k[X]`, put

```text
W = WeierstrassCurve.mk 0 0 0 f g.
```

The module directly uses Mathlib's `WeierstrassCurve.Ψ₃`; it does **not**
redefine the cubic division polynomial. At the pinned Mathlib commit,
`Mathlib/AlgebraicGeometry/EllipticCurve/DivisionPolynomial/Basic.lean` defines

```text
W.Ψ₃ = 3T⁴ + C(W.b₂)T³ + 3C(W.b₄)T² + 3C(W.b₆)T + C(W.b₈),
```

and supplies `map_Ψ₃`. `DivisionPolynomial/Degree.lean` independently records
`natDegree_Ψ₃_le` and the leading-coefficient computation. The module reuses
`BirkarProblem6.StringTheory.Ψ₃_shortWeierstrassCurve` (from `WeierstrassFlex.lean`),
which specializes the existing definition using `b₂ = 0`, `b₄ = 2f`, `b₆ = 4g`, and `b₈ = -f²`:

```text
W.Ψ₃ = 3T⁴ + 6fT² + 12gT - f².
```

For a fixed `a : k`, the new definition is exactly

```lean
noncomputable def flexValue (f g : k[X]) (a : k) : k[X] :=
  (WeierstrassCurve.mk 0 0 0 f g).Ψ₃.eval (Polynomial.C a)
```

Here `T` is the flex-polynomial variable and `X` remains the variable of the
base polynomials `f g : k[X]`. Evaluating at `C a` therefore returns an element
of `k[X]`, not a scalar and not a polynomial in `T`.

Lookup evidence: the pinned Mathlib Basic/Degree sources were read through
`gh api`; Aglib at the Lake-pinned commit was checked for an existing
`flexValue` declaration and cubic-division specialization. No competing local
`flexValue`, `map_Ψ₃`, or Hessian declaration existed at the baseline.

## 2. Evaluated formula and base change

`flexValue_eq` proves

```text
flexValue f g a = 3(Ca)⁴ + 6f(Ca)² + 12g(Ca) - f².
```

`map_flexValue` proves compatibility with every ring homomorphism `φ : k →+* l`:

```text
(flexValue f g a).map φ = flexValue (f.map φ) (g.map φ) (φ a).
```

Thus extension of scalars commutes with rational-flex specialization.

## 3. Exact `8H` height and closed-point consequences

Assume

```text
f.natDegree ≤ 4H,   g.natDegree ≤ 6H.
```

`flexValue_natDegree_le` proves

```text
(flexValue f g a).natDegree ≤ 8H.
```

The four contributions have respective degree bounds `0`, `4H`, `6H`, and `8H`.
The proof uses only the usual ultrametric `natDegree` inequalities for sums,
products, powers, constants, and evaluation; no domain or characteristic
assumption is needed for this degree bound.

Now let `k` be a field and assume `F := flexValue f g a ≠ 0`. For any finite
`S : Finset k[X]` consisting of irreducible polynomials that are pairwise
non-associated, `flexValue_sharp_closed_point_comparison` proves all three of
the following exact conclusions.

1. **Weighted multiplicity sum**

   ```text
   ∑ p ∈ S, (emultiplicity p F).toNat * p.natDegree ≤ 8H.
   ```

   This is `Rules.sum_irreducible_ord_deg_le` followed by the degree bound.

2. **Rank-one simultaneous comparison**

   For every real `λ > 0`,

   ```text
   ∑ p ∈ S,
       diagLoss 1 (fun _ : Fin 1 =>
         ((emultiplicity p F).toNat * p.natDegree : ℝ)) λ
     ≤ λ * (8H : ℝ).
   ```

   This is the same direct `q = 1` path used by
   `weierstrass_sharp_closed_point_comparison`; it does not insert a generic
   matrix-height loss.

3. **Codimension-one strict-multiplicity threshold**

   If `0 ≤ b`, `0 ≤ β < 1`, `multB p ≤ β` on `S`, the denominator is positive,
   and

   ```text
   0 ≤ t < (1 - β) / (bβ + 8H),
   ```

   then for every `p ∈ S`,

   ```text
   multB p + t * (((emultiplicity p F).toNat * p.natDegree : ℝ) + b * multB p) < 1.
   ```

This final statement is exactly the necessary-condition conclusion supplied by
`AdelicBoundsAndThresholds.birkar_klt_threshold_bound`. It is **not** a theorem
about full klt, higher-codimensional log discrepancies, or a complete moduli
problem.

## 4. Sharpness and comparison with the discriminant

Over `ℚ`, take `H = 1`, `f = X⁴`, `g = X⁶`, and `a = 1`.
`flexValue_sharp_example` gives

```text
flexValue f g a = 3 + 6X⁴ + 12X⁶ - X⁸,
```

and `flexValue_sharp_example_natDegree` proves that its degree is `8 = 8H`.
The leading term `-X⁸` survives all cancellation, so the general bound is
sharp.

`flex_height_lt_discriminant_height` proves `8H < 12H` for every `1 ≤ H`.
The right-hand side is the sharp discriminant height from
`BirkarProblem6Synthesis.weierstrassDiscriminant_natDegree_le`; consequently,
the flex-value bound is strictly smaller on every positive height level.

The hypothesis on `F` is genuinely separate from discriminant nonvanishing.
`flexValue_zero_discriminant_27_example` proves for `f = 0`, `g = 1`, `a = 0`
over `ℚ` that

```text
flexValue f g a = 0,   weierstrassDiscriminant f g = 27.
```

Hence neither the multiplicity theorem nor the nonzero-discriminant theorem
should be silently applied to this degenerate flex example.

## 5. Exported declarations

| Declaration | Exact role |
| --- | --- |
| `flexValue` | Evaluates `(shortWeierstrassCurve f g).Ψ₃` at `C a`, returning a base polynomial. |
| `flexValue_eq` | Explicit evaluated formula in `k[X]` (reusing `StringTheory.Ψ₃_shortWeierstrassCurve`). |
| `map_flexValue` | Ring-map base change. |
| `flexValue_natDegree_le` | General `natDegree ≤ 8H` bound. |
| `flexValue_sharp_closed_point_comparison` | Closed-point sum, rank-one `diagLoss`, and codimension-1 `< 1` threshold. |
| `flexValue_sharp_example` | Computes the degree-8 witness over `ℚ`. |
| `flexValue_sharp_example_natDegree` | Proves exact degree `8 = 8 * 1`. |
| `flex_height_lt_discriminant_height` | Proves `8H < 12H` for `1 ≤ H`. |
| `flexValue_zero_discriminant_27_example` | Separates zero flex value from nonzero discriminant. |

The module is imported by `BirkarProblem6.lean`; all eight theorems are included
in `Audit.lean` for the standard-axiom gate. No local Lean/lake command is part
of this implementation workflow; compilation and `gate.sh` are checked by the
GitHub Actions run.

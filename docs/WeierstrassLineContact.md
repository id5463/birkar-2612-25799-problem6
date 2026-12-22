# Explicit vanishing orders `0, 1, n` of lines through a smooth cubic point

Module: `BirkarProblem6/StringTheory/WeierstrassLineContact.lean`.

## 1. What this proves

For a line `Y = mX + b`, its intersection residual with `Y² = X³+fX+g` is
`D(X) = (mX+b)² − (X³+fX+g)`. Let `u = X − C x`. On a curve point `(x,y)` with `y ≠ 0`
and `(12:k) ≠ 0` (`line_orders_zero_one_tangent`), we construct **three explicit lines**
and prove divisibility statements on their residual polynomials:

| Line | Explicit parameters | Residual divisibility property proved |
|---|---|---|
| Horizontal x-axis `Y = 0` | `m = 0, b = 0` | `¬ u ∣ D₀` (exact residual factor order `0`; `D₀(x) = −y² ≠ 0`) |
| Simple transversal line | `m = (3x²+f+1)/(2y)`, `b = y − mx` | passes through point (`mx+b = y`), `u ∣ D₁ ∧ ¬ u² ∣ D₁` (exact order `1`; `K₁ = 1`) |
| Tangent line | `m = (3x²+f)/(2y)`, `b = y − mx` | `u² ∣ D_t` and **`u³ ∣ D_t ↔ Ψ₃(x) = 0`** |

Consequences:

- `flex_line_orders_zero_one_three`: on a smooth curve (`Δ ≠ 0`, `12 ≠ 0`), at a **flex point**
  (`Ψ₃(x) = 0`, with `y ≠ 0` automatic from `y_ne_zero_of_flex_on_smooth_curve`), there exist
  three residuals `D₀, D₁, D_t` satisfying
  - `¬ u ∣ D₀` (`a₀ = 0`),
  - `u ∣ D₁ ∧ ¬ u² ∣ D₁` (`a₁ = 1`),
  - `u² ∣ D_t ∧ u³ ∣ D_t` (`a₂ = 3`),
  - `0 < 1 ∧ 1 < 3` (strictly increasing orders) and `(0−0)+(1−1)+(3−2) = 1`
    — the `lem-wronskian` vanishing-sequence weight `Σ(aᵢ−i)` equals `1` (multiplicity 1 on `R₂`).
- `nonflex_line_orders_zero_one_two`: at a non-flex point (`Ψ₃(x) ≠ 0`) with `y ≠ 0`, the same
  three lines give `a₀ = 0 < a₁ = 1 < a₂ = 2` and weight `Σ(aᵢ−i) = 0`.

## 2. Proof ingredients (no derivative API needed)

1. **Monic Horner division (`line_horner_factor`)**: over any `CommRing R`, with explicit
   quotient `Q = −X² + (m²−x)X + (2mb − f + x(m²−x))`, pure `ring` verifies
   `D(X) = (X−x)·Q(X) + ((mx+b)² − (x³+fx+g))`. Remainder constant vanishes under curve + through-point.
2. **Quotient evaluation (`hornerQuadPoly_eval_x_through`)**: evaluating `Q` at `x` and
   using `mx+b = y` gives `Q(x) = 2ym − (3x²+f)` by `ring`.
3. **`u² ∣ D ↔ K₁ = 0` (`line_section_sq_dvd_iff_slope`)**:
   - forward: `u² ∣ uQ` cancels `u` (nonzero in field) via `mul_dvd_mul_iff_left`, giving
     `u ∣ Q`; `Polynomial.dvd_iff_isRoot` and `Q(x) = K₁` give `K₁ = 0`;
   - backward: `K₁ = 0` gives `u ∣ Q` via `dvd_iff_isRoot`, and substituting `Q = u·s` into
     `D = u·Q` yields `D = u²·s` by `ring`.
4. **Explicit simple slope `m₀ = (3x²+f+1)/(2y)`**: `2y ≠ 0` ensures `2y·m₀ = 3x²+f+1`
   (`field_simp`), so `K₁ = 1` by `linear_combination`. Because `K₁ = 1 ≠ 0`, no infinitude
   assumption on the field is needed — the witness works over finite fields too.
5. **Tangent cube-divisibility dichotomy**: the tangent `m_t = (3x²+f)/(2y)` satisfies
   `K₁ = 0` and coincides with `tangentLinePoly m_t x y` from `WeierstrassTangentContact.lean`.
   - If `Ψ₃(x) = 0`, PR #23's `flex_tangent_residual_eq_cube` gives `D_t = −u³` (`u³ ∣ D_t`).
   - If `u³ ∣ D_t` and `Ψ₃(x) ≠ 0` were both true, PR #23's `nonflex_tangent_contact_order_two`
     says `¬ u³ ∣ D_t`, contradiction (`by_contra`).

## 3. Relation to `lem-wronskian` and `R₂` target interval

In paper `lem-wronskian` (lines 6738–6752), vanishing sequence `a₀ < a₁ < a₂` gives
`mult_x R_m = Σ (aᵢ − i)`. On a smooth plane cubic with `|L|` of degree `3`, a section is a
line restriction; our three explicit residuals realize the divisibility signatures of
`0`, `1` (non-tangent) and `2` or `3` (tangent, flex iff cube divides) and yield the exact
weight `0` (non-flex) or `1` (flex). This matches `PolarizedFlexLevel.lean`'s sharp
multiplicity interval `0 ≤ t < 1` on smooth curves.

Scope note: `u`-divisibility orders above are stated precisely on the explicit residual
polynomials `D` (the algebraic divisor-of-line-intersection in `x`); converting these to
scheme-theoretic stalk order at the point on `X` uses the standard local coordinate property
at points with `y ≠ 0` (`dx` nonvanishing since `2y ≠ 0`). We state only what is proved here.

All Lean proofs run on GitHub Actions CI (`gate.sh` allows only standard axioms).

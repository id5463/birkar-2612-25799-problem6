# Deep Focus: Higher-Dimensional F-Theory Weierstrass Elliptic Calabi–Yau `d`-Folds (`d = n + 1`)

This note focuses **solely** on one higher-dimensional direction connecting string theory and Birkar Problem (6) (`arXiv:2612.25799v1`): the **F-theory 7-brane + zero-section functorial divisor rule** `D_c(X, σ) = σ + c π^* div(Δ)` on minimal Weierstrass elliptic Calabi–Yau `d`-folds `X → B` over smooth Fano bases `B` of **arbitrary dimension `n = d - 1`** (covering K3 `d = 2`, CY3 `d = 3`, CY4 `d = 4`, and all `d ≥ 2`).

Lean module: [`BirkarProblem6/StringTheory/WeierstrassHigherDim.lean`](../BirkarProblem6/StringTheory/WeierstrassHigherDim.lean) (extending [`Weierstrass7Brane.lean`](../BirkarProblem6/StringTheory/Weierstrass7Brane.lean) and [`BlowupLogDiscrepancy.lean`](../BirkarProblem6/StringTheory/BlowupLogDiscrepancy.lean)).

---

## 1. Real `AlgebraicGeometry.Scheme` Base-Change Pullback Squares (Any `R →+* S`)

Over any commutative ring `R` (in particular `R = ℂ[b₀, …, b_{n-1}]` for arbitrary base dimension `n`, giving total dimension `d = n + 1`) and any `f, g ∈ R`:
- `weierstrassScheme f g := Spec(R[x, y] / ⟨y² - x³ - f x - g⟩)` with `weierstrassProj f g : X_{R,f,g} ⟶ Spec R`.
- **`weierstrassScheme_isPullback`**: via `AlgebraicGeometry.isPullback_SpecMap_of_isPushout` and the universal pushout `weierstrassRing_isPushout`, **every** ring homomorphism `φ : R →+* S` induces a genuine `CategoryTheory.IsPullback` square in `AlgebraicGeometry.Scheme`:
  $$X_{S,\varphi(f),\varphi(g)} \;\cong\; X_{R,f,g} \times_{\operatorname{Spec} R} \operatorname{Spec} S.$$
- **`weierstrassDiscLocus_isPullback`** and **`weierstrassTotal7Brane_isPullback`**: both the base 7-brane discriminant closed subscheme `Z(Δ) = Spec(R / ⟨Δ⟩) ↪ Spec R` and the pulled-back total-space 7-brane divisor `π^* Z(Δ) ↪ X_{R,f,g}` form genuine `IsPullback` squares under every base change `φ : R →+* S`.

---

## 2. Arbitrary-Dimension Jacobian Singular Locus Theorem (`d = n + 1`)

In `R[x, y, b₀, …, b_{n-1}]` (`weierstrassTotalEq f g = y² - x³ - f(b) x - g(b)`, any `n : ℕ`):
- **`weierstrass_jacobian_disc_identity`**: at every point `(x₀, y₀, b₀)` satisfying `y₀ = 0`, `x₀³ + f(b₀) x₀ + g(b₀) = 0`, and `3 x₀² + f(b₀) = 0`, we have `f(b₀) = -3 x₀²`, `g(b₀) = 2 x₀³`, `Δ(b₀) = 0`, and
  $$\frac{\partial \Delta}{\partial b_i}(b_0) \;=\; 108 x_0^3 \left(x_0 \frac{\partial f}{\partial b_i}(b_0) + \frac{\partial g}{\partial b_i}(b_0)\right) \;=\; -108 x_0^3 \frac{\partial P}{\partial b_i}(x_0, y_0, b_0).$$
- Over any field `k` with `char k ≠ 2, 3`, at any point `pt = (x₀, y₀, b₀)` on `X`:
  1. **Nodal (`I_m`) 7-brane locus (`f(b₀) ≠ 0`, `weierstrass_nodal_singular_iff_disc_singular`)**: `X` is Jacobian-singular at `pt` **iff** `y₀ = 0`, `3 x₀² + f(b₀) = 0`, `Δ(b₀) = 0`, and the 7-brane hypersurface `Δ = 0` is singular at `b₀`.
  2. **Additive / cuspidal / star locus (`f(b₀) = 0`, `weierstrass_additive_singular_iff_dg_zero`)**: `X` is Jacobian-singular at `pt` **iff** `x₀ = 0`, `y₀ = 0`, `g(b₀) = 0`, and `dg(b₀) = 0`.

---

## 3. Codimension-`r` `(4k, 6k)` Weighted Blow-Up Discrepancy (Any `r ≤ n`)

Using Mathlib's `MvPolynomial.IsWeightedHomogeneous` with `codimWeight n r k = (2k, 3k, 1^r, 0^{n-r})`:
- **`isWeightedHomogeneous_weierstrassTotalEq`**: if `f` has weight `4k` and `g` has weight `6k`, then `P = y² - x³ - f x - g` is weighted-homogeneous of degree `6k`.
- **`weighted_reid_discrepancy_codim_r`**: the Reid hypersurface log discrepancy is exactly
  $$a(E_w, X) = \left(\sum_i w_i\right) - 6k = r - k.$$
  - `r = 1, k = 1`: `(4, 6)` divisor ⇒ `a = 0` (non-canonical / non-klt, forced Weierstrass reduction).
  - `r = 2, k = 1`: `(4, 6)` point in CY3 / curve in CY4 ⇒ `a = 1` (crepant base blow-up / 6D SCFT matter).
  - `r = 2, k = 2`: `(8, 12)` point in CY3 / curve in CY4 ⇒ `a = 0` (non-canonical / non-klt).
  - `r = 3, k = 1`: `(4, 6)` point in CY4 ⇒ `a = 2` (terminal).
  - `r = 3, k = 3`: `(12, 18)` point in CY4 ⇒ `a = 0` (non-canonical / non-klt).

---

## 4. Explicit `d = 3` Calabi–Yau Threefold Results (Beyond `d = 2` K3)

1. **`cy3_cuspidal_IIstar_non_klt`**: `y² - x³ - (s² - t³)⁵ = 0` has exact weighted degree `30` under `![10, 15, 3, 2]`, giving `a(E_w, X) = 10 + 15 + 3 + 2 - 30 = 0` (strictly non-klt at the cusp despite no `(4, 6)` divisor).
2. **`cy3_IIstar_IIstar_I2_beats_K3_bound`**: `y² - x³ - s⁵ t⁵ (s + t) = 0` has exact weighted degree `66` under `![22, 33, 6, 6]`, giving `a(E_w, X) = 1` (canonical), while `Δ = 27 s¹⁰ t¹⁰ (s + t)²` has weighted degree `132`, so `a(E_w, X, t · π^* Δ) = 1 - 132 t` and hence `lct(X, π^* Δ) ≤ 1/132 < 1/60` — **refuting naive extension of K3's sharp `1/60` bound to `d = 3`**.
3. **`explicit_cy3_over_P2`**: on `B = ℙ²_ℂ` (`L = O(3)`), take `f = b₀¹² + b₁¹² + b₂¹²` (`IsHomogeneous 12`) and `g = b₀¹⁸ + b₁¹⁸ + b₂¹⁸` (`IsHomogeneous 18`). Then `Δ` is homogeneous of degree `36` with `Δ(1, 0, 0) = 31 ≠ 0`, both `df` and `dg` are nonvanishing on all of `ℂ³ \ {0}` (so no `(4, 6)` curve or point exists, and by `weierstrass_additive_singular_iff_dg_zero` `X` is **smooth over the entire additive locus `f = g = 0`**), and `D_{1/6}³ = 63` (from `weierstrass_cy_volumes`).

---

## 5. Exact Scope & Next Open Deep Targets

- **Proved in Lean (zero deviation, zero proxy predicates)**: all items in §§1–4 above, plus the arbitrary-dimension intersection formula `D_c^d / (-K_B)^{d-1} = (12c)^d - (12c - 1)^d` (`c > 1/12`) and Sylvester resultant `det(Syl) = Δ` in `Weierstrass7Brane.lean`.
- **Open / next deep step in this exact direction**:
  1. **Progress (§5-1, `Cy3LctSharp.lean` §5–§6):** the arithmetic engine behind the `1/132` bound is parameterised. With `L := min(min(2b)(3a)) n` and `aE := a+b+c+d−L`:
     - `min_weight_excess_le`: `6·L ≤ n + 6a + 6b` (i.e. `6(L−a−b) ≤ n`);
     - `weight_bound_of_le`: `n ≤ 6c+5d`, `n ≤ 5c+6d`, `aE ≥ 1` ⟹ `n ≤ 66·aE` (three-line family, sharp `1/132`);
     - **`weight_bound_sum`**: `P ≤ 11`, `2n ≤ P(c+d)`, `aE ≥ 1` ⟹ `(12−P)·n ≤ 6P·aE` (any `P`; `weight_bound_11` is the `P=11` case `n ≤ 66 aE`);
     - **`weight_bound_pair`**: `n ≤ αc`, `n ≤ βd`, `aE ≥ 1` ⟹ `n·(6(α+β)−αβ) ≤ 6αβ·aE` (`α,β` arbitrary; `(α,β)=(13,11)` gives `weight_bound_13_11` ⟹ `n ≤ 858·aE`, i.e. ratio `≥ 1/1716`; `(6,5)` gives `weight_bound_pair_6_5` ⟹ `n·36 ≤ 180 aE`);
     - **`cy3_s13_t11_beats_132`**: the two-monomial model `y² − x³ − (s¹³+t¹¹)` at `w = ![286,429,66,78]` has `a(E_w)=1`, `ord_E(Δ)=1716` ⟹ `lct ≤ 1/1716 < 1/132`.
     **Caveat:** `g = s¹³+t¹¹` has `ord_0(g) = 11 ≥ 6`, so it is **not** a *minimal* Weierstrass model at the origin (`isMinimalWeierstrassAt` fails); `1/1716` is therefore a bound for the arithmetic conversion, not for the class of minimal models — the sharp lower bound over *minimal* models remains open.
  2. Globalize `weierstrassScheme` from affine charts `Spec R` to the full projective hypersurface inside `ℙ_B(O_B ⊕ L^{-2} ⊕ L^{-3})` via Mathlib's `Proj` / relative gluing. **Partly answered:** `BirkarProblem6/StringTheory/WeierstrassProjective.lean` builds the projective model from the short curve `shortCurve f g` via Aglib's `WeierstrassCurve.Projective.scheme (shortCurve f g) = Proj (grading _)` (proper over `Spec R`), and proves the affine Weierstrass ring is its `z`-chart: `weierstrassRing f g ≃+* affineRing (shortCurve f g)` (`weierstrassRingAffineRingEquiv`), `weierstrassChart f g : weierstrassScheme f g ⟶ shortCurveScheme f g` is an open immersion (`weierstrassChart_open`) with range `Proj.basicOpen (grading _) (coordinate _ 2)` (`weierstrassChart_range`) and compatible structure map (`weierstrassChart_structure`). Remaining: relative gluing over a general projective base `B` with line bundles `L^{-2} ⊕ L^{-3}`.
  3. Prove `X` in `explicit_cy3_over_P2` is globally smooth (or classify all isolated singularities of `Δ = 0` for `f = ∑ b_i^{12}, g = ∑ b_i^{18}`). **Affine part answered:** the singular locus of `X` is exactly the origin `(0,0,0,0,0)` — see [`docs/Cy3SingularLocus.md`](Cy3SingularLocus.md) for the full argument (§2 closed-form `∂ᵢΔ`, §3 core proposition `b ≠ 0 ∧ ∀i ∂ᵢΔ = 0 ⇒ f = g = 0`, §4 conclusion). Proved in Lean: `explicit_cy3_singular_iff` in `BirkarProblem6/StringTheory/Cy3SingularLocus.lean`.

---

> **Status note (singular locus of the explicit CY3).** The affine singular locus of `explicit_cy3_over_P2` has been classified in [`docs/Cy3SingularLocus.md`](Cy3SingularLocus.md): it is the single point `(0,0,0,0,0)`. The proof uses only the two singularity criteria already in `WeierstrassHigherDim.lean` plus the closed-form derivative `∂ᵢΔ = 36 bᵢ¹¹ (4f² + 27g bᵢ⁶)`. The Lean declarations are `pderiv_weierstrassDiscriminant_cy3`, `eval_cy3_critical_eq_zero`, and `explicit_cy3_singular_iff` in `BirkarProblem6/StringTheory/Cy3SingularLocus.lean`.

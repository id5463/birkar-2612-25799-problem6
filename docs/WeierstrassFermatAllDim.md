# All-Dimension Fermat Weierstrass CY `d`-Folds & Tangent `II* + II*` CY3 Family

Formalization module: [`BirkarProblem6/StringTheory/WeierstrassFermatAllDim.lean`](../BirkarProblem6/StringTheory/WeierstrassFermatAllDim.lean) (1320 lines, imports `Mathlib`, `BirkarProblem6.StringTheory.Weierstrass7Brane`, and `BirkarProblem6.StringTheory.WeierstrassHigherDim`; does not import `WeierstrassProjective` or `Aglib`).

Verification: `lake env lean BirkarProblem6/StringTheory/WeierstrassFermatAllDim.lean 2>&1` exits with code `0` and no output (zero errors, zero warnings, zero `sorry`, zero `admit`, zero custom `axiom`).

---

## 1. Lookup Check (`docs/LookupBeforeWrite.md`)

Before writing `WeierstrassFermatAllDim.lean`, the existing codebase and caches were checked:

- Inspected `docs/LookupBeforeWrite.md`, `BirkarProblem6/StringTheory/Weierstrass7Brane.lean`, `BirkarProblem6/StringTheory/WeierstrassHigherDim.lean`, `BirkarProblem6/StringTheory/Cy3SingularLocus.lean`, `docs/Cy3SingularLocus.md`, and `docs/WeierstrassHigherDim.md`.
- Listed exported declarations in `BirkarProblem6/StringTheory/{Cy3LctSharp,WeierstrassProjective,BlowupLogDiscrepancy}.lean` to avoid name clashes in namespace `BirkarProblem6.StringTheory`.
- Searched `BirkarProblem6/` and `docs/` for `fermatF`, `fermatG`, `tangentIIstarG`, and `explicit_cy3_P2_tangent`: zero existing matches.
- Checked `/tmp/*tree*` and `/tmp/*aglib*`: no local path-list caches were present in this environment.
- Reused directly from existing repository modules:
  - `weierstrassDiscriminant`, `weierstrass_section_smooth`, `weierstrassVolCoeff`, `weierstrassVolCoeff_pos`, `weierstrass_self_intersection_formula`, and `weierstrass_cy_volumes` from `Weierstrass7Brane.lean`.
  - `baseLift`, `weierstrassTotalEq`, `eval_baseLift`, `pderiv_one_baseLift`, `pderiv_weierstrassDiscriminant`, `weierstrass_nodal_singular_iff_disc_singular`, and `weierstrass_additive_singular_iff_dg_zero` from `WeierstrassHigherDim.lean`.
- Reused directly from Mathlib (v4.34.1): `MvPolynomial.IsHomogeneous`, `MvPolynomial.IsWeightedHomogeneous`, `MvPolynomial.pderiv`, `MvPolynomial.eval`, `MvPolynomial.aeval`, `MvPolynomial.finSuccEquiv`, `AddMonoidAlgebra.coeff_add`, `Finsupp.weight`, and `UniqueFactorizationMonoid`.
- Note on existing related definitions: `Cy3SingularLocus.lean` handles the `n = 2` special case (`cy3F`, `cy3G`, `eval_cy3_critical_eq_zero`, `explicit_cy3_singular_iff`), and `BlowupLogDiscrepancy.lean` defines 2-variable blow-up charts (`blowupChartX`, `blowupChartY`). Because `WeierstrassFermatAllDim.lean` only imports `Mathlib`, `Weierstrass7Brane`, and `WeierstrassHigherDim`, it generalizes `Cy3SingularLocus` to all `n : ℕ` and defines `baseBlowupChart1`, `baseBlowupChart2`, `totalBlowupChart1`, `totalBlowupChart2` cleanly inside the file.

---

## 2. Helper: `HasMinWeight`

`HasMinWeight w p d` states `∀ m ∈ p.support, d ≤ Finsupp.weight w m` (exact algebraic lower bound on the `w`-weighted vanishing order of a polynomial `p`). Proved closure lemmas:

- `HasMinWeight.of_isWeightedHomogeneous`
- `HasMinWeight.mono`
- `HasMinWeight.add`
- `HasMinWeight.sub`
- `HasMinWeight.mul`
- `HasMinWeight.pow`
- `HasMinWeight.C_mul`
- `HasMinWeight.coeff_eq_zero_of_lt`

---

## 3. All-Dimension Fermat Elliptic CY `(n + 1)`-Fold over `ℙ^n_ℂ` (all `n : ℕ`)

Definitions:
- `fermatF n := ∑ i : Fin (n + 1), X i ^ (4 * (n + 1))`
- `fermatG n := ∑ i : Fin (n + 1), X i ^ (6 * (n + 1))`
- `weierstrassHomPoly f g x y z := z * y ^ 2 - x ^ 3 - f * x * z ^ 2 - g * z ^ 3`
- `weierstrassTotalInfEq f g := X 1 - X 0 ^ 3 - baseLift f * X 0 * X 1 ^ 2 - baseLift g * X 1 ^ 3`

Proved theorems:
- `isHomogeneous_fermatF`, `isHomogeneous_fermatG`, `isHomogeneous_fermatDiscriminant`: exact homogeneity degrees `4 * (n + 1)`, `6 * (n + 1)`, and `12 * (n + 1)`.
- `eval_fermatF`, `eval_fermatG`: explicit evaluation sums.
- `fermatDiscriminant_eval_e0`: `eval (Pi.single 0 1) Δ_n = 31` (non-degenerate for every `n : ℕ`).
- `pderiv_fermatF`, `pderiv_fermatG`, `pderiv_fermatDiscriminant`: exact closed-form partial derivatives, in particular
  `∂_i Δ_n = 12(n+1) · X_i^{4(n+1)-1} · (4 f_n² + 27 g_n X_i^{2(n+1)})`.
- `fermat_base_sections_smooth`: for all `b ≠ 0`, both `df_n(b)` and `dg_n(b)` are nonzero.
- `fermat_critical_eq_zero`: for all `n : ℕ` and `b ≠ 0`, `(∀ i, eval b (pderiv i Δ_n) = 0) → eval b (fermatF n) = 0 ∧ eval b (fermatG n) = 0` (using `S = {i | b i ≠ 0}`, `m = S.card ≥ 1`, `u = (b i₀)^{2(n+1)}`, and `m u⁴ (4m + 27) = 0`).
- `fermat_affine_singular_iff`: on `weierstrassTotalEq (fermatF n) (fermatG n) = 0`, all `n + 3` Jacobian partials vanish iff `x₀ = 0 ∧ y₀ = 0 ∧ b = 0`.
- `weierstrassHomPoly_one_eq_eval_totalEq`: compatibility with `weierstrassTotalEq` on the `z = 1` chart.
- `weierstrassHomPoly_infinity_unique`: over any reduced commutative ring, `z = 0 ∧ W_hom = 0 ∧ (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → x = 0 ∧ y ≠ 0` (so `[0 : 1 : 0]` is the unique point at infinity in every fiber).
- `weierstrass_infinity_smooth`: at `(x, z, b) = (0, 0, b)` for every `b`, `weierstrassTotalInfEq` vanishes and `∂/∂z = 1` (and fiberwise via `weierstrass_section_smooth`).
- `fermat_polarization_volume_pos`: for all `n : ℕ` and `c > 1/12`, `((12*c)^(n+1) - (12*c - 1)^(n+1)) * (n+1)^n > 0`.
- `fermat_polarization_volume_specializations`: exact formulas for `n = 1` (`K3`: `48c - 2`, `6` at `c = 1/6`), `n = 2` (`CY3`: `9(432c² - 36c + 1)`, `63` at `c = 1/6`), `n = 3` (`CY4`: `64(6912c³ - 864c² + 48c - 1)`, `960` at `c = 1/6`), plus the general binomial identity for all `n : ℕ`.
- `fermat_weierstrass_cy_over_Pn_smooth`: headline theorem bundling homogeneity, non-degeneracy, smooth base sections, affine singular locus iff `(0, 0, 0)`, unique smooth point at infinity over every `b ∈ ℂ^{n+1}`, and positive polarization volume for all `n : ℕ` and `c > 1/12`.

---

## 4. Infinite `m`-Parameter Tangent `II* + II*` CY3 Family (`g_m = s⁵ t⁵ (s + t^m)`, `f = 0`)

Definitions:
- `tangentIIstarG m := X 0 ^ 5 * X 1 ^ 5 * (X 0 + X 1 ^ m)`
- `tangentIIstarWeight m := ![2 * (6 * m + 5), 3 * (6 * m + 5), 6 * m, 6]`
- `baseBlowupChart1`, `baseBlowupChart2`, `totalBlowupChart1`, `totalBlowupChart2`
- `monomialIIstarG k := X 0 ^ 5 * X 1 ^ k`
- `cy3P2TangentM7G := X 0 ^ 5 * X 1 ^ 5 * (X 0 * X 2 ^ 6 + X 1 ^ 7) * (X 0 + X 1 + X 2)`

Proved theorems:
- `tangentIIstar_weighted_and_discrepancy`: for every `m : ℕ` (in particular all `m ≥ 1`), `weierstrassTotalEq 0 (tangentIIstarG m)` is weighted-homogeneous of degree `6*(6*m + 5)` and `Δ_m` of degree `72*m + 60` under `tangentIIstarWeight m`, with Reid discrepancy `a = 1`, log discrepancy `1 - (72*m + 60)*t`, and positivity iff `t < 1 / (72*m + 60)`.
- `tangentIIstar_no_uniform_lct_bound`: for every `ε > 0`, there exists `m ≥ 1` with `1 / (72*m + 60) < ε` (no uniform positive bound across `m ≥ 1`).
- `tangentIIstar_crepant_blowup`: for every `m ≥ 1`, explicit two-chart crepant base blow-up and lifted total-space rescaling:
  - Chart 1 `(s, t) ↦ (s₁ t₁, t₁)` pulls back `g_m` to `t₁⁶ * g_{m-1}(s₁, t₁)` and `P_m` to `t₁⁶ * P_{m-1}` (Jacobian `t₁`).
  - Chart 2 `(s, t) ↦ (s₁, t₁ s₁)` pulls back `g_m` to `s₁⁶ * (s₁⁵ t₁⁵ (1 + s₁^{m-1} t₁^m))` with `eval ![0, 0] (1 + s₁^{m-1} t₁^m) = 1` (normal-crossing `II* + II*` at `(0, 0)`, Jacobian `s₁`).
- `monomial_collision_crepant_step`: for any `a, b` with `6 ≤ a + b`, Chart 1 sends `s^a t^b ↦ t₁⁶ (s₁^a t₁^{a+b-6})` and Chart 2 sends `s^a t^b ↦ s₁⁶ (s₁^{a+b-6} t₁^b)`.
- `tangentIIstar_m0_crepant_descent`: for all `k ≥ 1`, Chart 1 sends `s⁵ t^k ↦ t₁⁶ (s₁⁵ t₁^{k-1})`, with explicit chain `k = 5 → 4 → 3 → 2 → 1 → 0` terminating at `s₁⁵`, plus both blow-up charts of `tangentIIstarG 0 = s⁵ t⁵ (s + 1)`.
- `cy3P2TangentM7G_no_sixth_power_dvd`: proves via `finSuccEquiv` and UFD primality of `s`, `t`, `s u⁶ + t⁷`, `s + t + u` (and pairwise non-divisibility via test evaluations) that no non-unit polynomial `p ∈ ℂ[s, t, u]` satisfies `p⁶ ∣ cy3P2TangentM7G`.
- `explicit_cy3_P2_tangent_m7`: global `ℙ²_ℂ` witness `f = 0`, `g = s⁵ t⁵ (s u⁶ + t⁷) (s + t + u)`:
  - `g` homogeneous of degree `18`, `Δ` homogeneous of degree `36`, `eval ![1, 1, 1] Δ = 972`.
  - Zero `(4, 6)`-curve (`∀ i, ¬ (X i ^ 6 ∣ g)` and `∀ p, ¬ IsUnit p → ¬ (p ^ 6 ∣ g)`).
  - Exact minimal total degrees `11`, `11`, `5` (all `< 12`) at `[0:0:1]`, `[1:0:0]`, `[0:1:0]`.
  - At `[0:0:1]` (`u = 1`), exact minimal weighted order `282` for `g(s, t, 1)` under `![42, 6]` (attained at `s⁶ t⁵`), `564` for `Δ(s, t, 1)` (attained at `s¹² t¹⁰`), `HasMinWeight ![94, 141, 42, 6] P001 282`, Reid discrepancy `a = 1`, log discrepancy `1 - 564 * t`, and positivity iff `t < 1 / 564`.

---

## 5. Exact Scope & Boundaries

- Every statement above is purely algebraic / polynomial / intersection-formula exact, with zero proxy predicates.
- `fermat_weierstrass_cy_over_Pn_smooth` proves Jacobian smoothness on the affine chart `z = 1` away from `(0, 0, 0)` and at the unique point at infinity `[0 : 1 : 0]` on the `y = 1` chart for every `b ∈ ℂ^{n+1}`, plus exact homogeneity and polarization volume positivity; global scheme-theoretic gluing over `ℙ^n_ℂ` is outside this module.
- For the tangent `II* + II*` family and `explicit_cy3_P2_tangent_m7`, the discrepancy formulas compute the exact toric/weighted-blow-up Reid discrepancy `a(E_w, X) = ∑ w_i - ord_w(P)` and `a(E_w, X, t · π^* Δ) = a(E_w, X) - t · ord_w(Δ)` from the verified minimal weighted orders, giving the exact upper-bound inequalities `t < 1 / (72*m + 60)` and `t < 1 / 564`. Formally linking these algebraic weight computations to a scheme-theoretic valuation / `lct` definition in a birational-geometry library remains open.

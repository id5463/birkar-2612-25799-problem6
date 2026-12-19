# String-Theory Functorial Divisor Rules for Birkar Problem (6)

> **Zero-Deviation Policy**: Every theorem in this document and in [`BirkarProblem6/StringTheory/`](../BirkarProblem6/StringTheory/) states **strictly what it proves**. Every external result is labeled `[PROVED IN LEAN — LOCAL]`, `[PAPER PROOF — SELF-CONTAINED]`, `[EXTERNAL — LEAN DOC VERIFIED]`, `[EXTERNAL — PDF PREPRINT]`, or `[OPEN / CONDITIONAL]`. No proxy predicate (`isSLC`, `isKLT`, `isCanonical`, `isNCD`) is used in `BirkarProblem6/StringTheory/`.

---

## 1. Exact Target Specification (Birkar `arXiv:2612.25799v1`)

Problem (6) (*Further divisor rules*, `canonical-marking-modular-compactification-12.tex`, lines 514–543) asks for new geometric constructions assigning canonical effective divisors to polarised varieties `(X, A)` — including evaluation and Gaussian maps, interpolation on Hilbert schemes of points, higher diagonals, kernels on products and Fourier–Mukai transforms, differential forms, variations of Hodge structure, and deformation-theoretic constructions.

To define a **functorial divisor rule** `R : F → S_{Ξ'}` on a subfunctor `F ⊆ F_slc(d, Φ_c, Γ, σ)` with target data `Ξ' = (d, Φ_{c'}, Γ', σ')` (Birkar §3.1, lines 1033–1058), an assignment `(X/S, B, A) ↦ D_R = c' N_R ≥ 0` must satisfy:
1. **Target membership**: `N_R` is a relative Mumford divisor and `(X/S, B), D_R ∈ S_{Ξ'}(S)` — on every geometric fibre, `(X, B)` is a projective connected slc pair, `K_X + B` is semi-ample defining `f : X → Z`, `D_R` is ample over `Z`, `(X, B + t D_R)` is slc for `0 < t ≪ 1`, `vol(D_R|_F) ∈ Γ'`, and `vol(K_X + B + t D_R) = σ'(t)`.
2. **Isomorphism invariance**: every isomorphism of families carries `D_R` to `D_R`.
3. **Arbitrary base change**: for every `T → S` (with `S, T` reduced and locally Noetherian), `D_R(X_T/T, B_T, A_T) = D_R(X/S, B, A)_T` (divisorial pullback).

By Birkar's Proposition `prop-reconstruction-criterion` (lines 1401–1413), `R` is **reconstructible** (inducing a morphism `ρ_R : M_F → M_{Ξ'}` injective on geometric points and hence quasi-finite, Theorem 1.1(2)) iff on every fixed family `(X, B) → S`, equality `D_R(X/S, B, A) = D_R(X/S, B, A')` forces `A = A' ∈ MCl(X/S)`.

---

## 2. Rule S1: F-Theory Weierstrass 7-Brane & Zero-Section Rule `R_F`

### 2.1 Setup (Minimal Weierstrass Elliptic Calabi–Yau `d`-Folds)

Work over `ℂ` (or any algebraically closed field of characteristic `≠ 2, 3`). Let `B` be a smooth projective **Fano** variety of dimension `d - 1 ≥ 1`, so `L := ω_B⁻¹ = O_B(-K_B)` is ample. Let
`E := O_B ⊕ L^{-2} ⊕ L^{-3}` and `P := ℙ_B(E) = Proj_B Sym^• E` (Grothendieck convention).
Then:
- `z ∈ H⁰(O_P(1))`, `x ∈ H⁰(O_P(1) ⊗ π^* L²)`, `y ∈ H⁰(O_P(1) ⊗ π^* L³)`.
- A **minimal Weierstrass elliptic Calabi–Yau `d`-fold** over `B` is a hypersurface `X ⊂ P` defined by
  $$y^2 z = x^3 + f x z^2 + g z^3, \qquad f \in H^0(B, L^{\otimes 4}), \quad g \in H^0(B, L^{\otimes 6}),$$
  with canonical singularities, nonzero discriminant `Δ := 4 f³ + 27 g² ∈ H⁰(B, L^{\otimes 12})`, and `(ord_P(f), ord_P(g)) ≱ (4, 6)` for every prime divisor `P ⊂ B`.
- By the relative Euler sequence and adjunction:
  $$\omega_P \cong \mathcal O_P(-3) \otimes \pi^*(L^{-5} \otimes \omega_B), \qquad \omega_X \cong \pi^*(L \otimes \omega_B)|_X \cong \mathcal O_X.$$
- The zero section `σ : B ↪ X`, `[x : y : z] = [0 : 1 : 0]`, lies in the smooth locus of every fiber (chart `y = 1`: `W(x, z) = z - f x z² - g z³ - x³` has `W(0,0) = 0`, `∂W/∂z(0,0) = 1`, `[PROVED IN LEAN — LOCAL]`: `weierstrass_section_smooth`), satisfies `O_X(3σ) ≅ O_P(1)|_X`, and `O_X(σ)|_σ ≅ L⁻¹ = ω_B`.
- Every fiber of `π : X → B` over a field `k` is **geometrically integral** (`[PROVED IN LEAN — LOCAL]`: `weierstrass_fiber_irreducible`, valid in every characteristic!).

### 2.2 Theorem S1.1 (General Dimension `d ≥ 2`: F-Theory 7-Brane Divisor Rule)

Fix a rational number `c > 1/12` (write `c = p/q` in lowest terms, `p, q ∈ ℤ_{>0}`), and define
$$D_c(X, \sigma) := \sigma + c\,\pi^*\operatorname{div}(\Delta) = \frac{1}{q}\bigl(q\sigma + p\,\pi^*\operatorname{div}(\Delta)\bigr).$$
Then:
1. **Cokernel / resultant realization** `[PROVED IN LEAN — LOCAL]`: `Δ = det(Syl(x³ + fx + g, 3x² + f))` (`det_sylvesterCubic`), so `π^* div(Δ)` is literally a Birkar §4 cokernel divisor (the zero locus of the `5 × 5` Sylvester morphism — physically, the F-theory **7-brane** locus).
2. **Gauge invariance & arbitrary base change** `[PAPER PROOF + ALGEBRAIC CORE IN LEAN]`: Under `(x, y, z) ↦ (u² x, u³ y, z)` (`u ∈ O^*`), `(f, g) ↦ (u⁴ f, u⁶ g)` and `Δ ↦ u^{12} Δ` (`weierstrassDiscriminant_rescale`, `span_weierstrassDiscriminant_rescale`, `map_weierstrassDiscriminant`). In any flat family `p : (X, σ) → S` of minimal Weierstrass models over a `ℙ`-bundle/base family `B_S → S`, both `σ` and `π^* div(Δ)` are **relative effective Cartier divisors** (hence relative Mumford divisors) by the fibral criterion (EGA IV 11.3.7), since `σ` lands in the smooth locus and `Δ_{\bar s} ≢ 0` on every integral geometric fibre. Hence `D_c` commutes with **arbitrary base change** `T → S` (ordinary pullback = divisorial pullback).
3. **Sharp ampleness threshold** `[PAPER PROOF — SELF-CONTAINED]`:
   $$3 D_c \sim_{\mathbb Q} \mathcal O_{\mathbb P(\mathcal E)}(1)|_X + 36c\,\pi^* L \cong \mathcal O_{\mathbb P(\mathcal E \otimes L^{36c})}(1)|_X, \qquad \mathcal E \otimes L^{36c} = L^{36c} \oplus L^{36c-2} \oplus L^{36c-3}.$$
   Since `L = -K_B` is ample, `D_c` is **ample on `X` if and only if `c > 1/12`** (at `c = 1/12`, `D_{1/12}|_σ = 0`, contracting the zero section `σ`).
4. **Exact volume polynomial** `[PROVED IN LEAN — LOCAL: weierstrass_self_intersection_formula, weierstrassVolCoeff_pos]`:
   Since `σ^{d-k} (π^* L)^k = (-1)^{d-1-k} L^{d-1}` (`0 ≤ k ≤ d-1`) and `(π^* L)^d = 0`,
   $$\operatorname{vol}(K_X + t D_c) = \bigl((12c)^d - (12c - 1)^d\bigr)\,(-K_B)^{d-1}\,t^d \in \mathbb Q[t].$$
   Specializations (`weierstrass_cy_volumes`):
   - `d = 2, B = ℙ¹` (elliptic K3, `(-K_B) = 2`): `D_c² = 48c - 2` (for `c = 1/6`: `D_{1/6}² = 6`).
   - `d = 3, B = ℙ²` (elliptic CY3, `(-K_B)² = 9`): `D_c³ = 9(432c² - 36c + 1)` (for `c = 1/6`: `D_{1/6}³ = 63`).
   - `d = 4, B = ℙ³` (elliptic CY4, `(-K_B)³ = 64`): `D_c⁴ = 64(6912c³ - 864c² + 48c - 1)`.
5. **Fiberwise klt condition**: On each canonical fibre `X_{\bar s}`, `D_{c,\bar s}` is effective `ℚ`-Cartier, so `(X_{\bar s}, t D_{c,\bar s})` is **klt** (hence slc) for `0 < t ≪ 1`.
   - **Open / not claimed here for `d ≥ 3`**: An *explicit* closed-form uniform lower bound `t_0(d, B, c) > 0` in dimension `d ≥ 3` (codimension-2 `(4, 6, 12)` collisions can lower the lct below `1/(60c)`).

### 2.3 Theorem S1.2 (Sharp Complete Theorem for `d = 2`: Minimal Weierstrass Elliptic K3 Surfaces)

Let `F_{W,K3}` be the moduli functor over reduced locally Noetherian `ℂ`-schemes of **marked minimal Weierstrass elliptic K3 surfaces** `p : (X, σ) → S` (each geometric fibre is a normal minimal Weierstrass surface over `ℙ¹` with at worst Du Val singularities, `ω_X ≅ O_X`, `L = O_{ℙ¹}(2)`, `Δ ∈ |O_{ℙ¹}(24)| \ {0}`). Fix `c ∈ ℚ_{>1/12}` (`c = p/q` in lowest terms). Then:

1. **Exact sharp uniform klt threshold** `[PAPER PROOF + BLOW-UP/WEIGHTED-BLOW-UP CORE IN LEAN: BlowupLogDiscrepancy.lean]`:
   Because Du Val singularities are crepant (`K_{\widetilde X} = μ^* K_X = 0` on the minimal resolution `μ : \widetilde X → X`), `(X, t D_c)` is klt iff `(\widetilde X, t μ^* D_c)` is klt. The zero section `σ` meets every fiber `F_v` transversely in the smooth locus of `X`, and every singular fiber belongs to Kodaira's classification with `∑ ord_v(Δ) = 24`:

   | Kodaira | `ord(f)` | `ord(g)` | `ord(Δ)` | Surface sing. | `lct(X, F_v)` | `lct(X, π^* Δ)` | Verification |
   | --- | --- | --- | --- | --- | --- | --- | --- |
   | `I_n` (`n ≥ 1`) | `0` | `0` | `n ≤ 24` | smooth / `A_{n-1}` | `1` | `1/n ≥ 1/24` | `node_blowup_pullback`, `node_log_discrepancy_and_klt_iff` |
   | `II` | `≥ 1` | `1` | `2` | smooth (cusp) | `5/6` | `5/12` | `cusp_three_blowup_pullbacks`, `cusp_log_discrepancies_and_klt_iff` |
   | `III` | `1` | `≥ 2` | `3` | `A₁` (tacnode) | `3/4` | `1/4` | `tacnode_two_blowup_pullbacks`, `tacnode_log_discrepancies_and_klt_iff` |
   | `IV` | `≥ 2` | `2` | `4` | `A₂` (triple pt) | `2/3` | `1/6` | `triple_point_blowup_pullback`, `triple_point_log_discrepancy_and_klt_iff` |
   | `I_0^*` | `≥ 2` | `≥ 3` | `6` | `D₄` | `1/2` | `1/12` | `du_val_star_weighted_discrepancies` (weights `2,3,2`, mark `2`) |
   | `I_n^*` (`n ≥ 1`) | `2` | `3` | `n + 6 ≤ 24` | `D_{n+4}` | `1/2` | `1/(2n+12) ≥ 1/48` | snc `D̂_{n+4}` max mark `2` |
   | `IV^*` | `≥ 3` | `4` | `8` | `E₆` | `1/3` | `1/24` | `du_val_star_weighted_discrepancies` (weights `4,6,3`, mark `3`) |
   | `III^*` | `3` | `≥ 5` | `9` | `E₇` | `1/4` | `1/36` | `du_val_star_weighted_discrepancies` (weights `6,9,4`, mark `4`) |
   | `II^*` | `≥ 4` | `5` | `10` | `E₈` | `1/6` | `1/60` | `du_val_star_weighted_discrepancies` (weights `10,15,6`, mark `6`) |

   Therefore, across **all** minimal Weierstrass elliptic K3 surfaces over `ℂ`:
   - `lct(X, π^* Δ) ≥ 1/60`, **sharp** at any `II^*` (`E_8`) fiber (`kodaira_delta_lct_ge_one_sixtieth`, `kodaira_delta_lct_eq_one_sixtieth_II_star`).
   - `(X, t D_c)` is **klt** for all `0 ≤ t < min(1, 1/(60c))` (`ftheory_k3_uniform_klt_bound`).
   - For the integral-polarization choice **`c = 1/6`** (`D_{1/6} = σ + (1/6) π^* Δ ~ σ + 4F`, `Ξ' = (2, Φ_{1/6}, {6}, 6t²)`): `(X, t D_{1/6})` is uniformly **klt** for `0 ≤ t < 1/10`, and **lc but not klt** at `t = 1/10` whenever `X` contains a `II^*` fiber (`ftheory_k3_c16_sharp_lc_at_one_tenth`).

   *(Note: This bound is non-vacuous and attained by the explicit minimal Weierstrass elliptic K3 surface `y² = x³ - 3 t⁴ x + t⁵ (t² + 2)` over `ℙ¹_ℂ`, whose discriminant is `Δ(t) = 27 t¹⁰ (t⁴ + 4)` — fibers `2 II^* + 4 I₁` at `t = 0, ∞, ±1 ± i`, formalized in `explicit_k3_2IIstar_4I1`. Over `ℂ`, Shioda–Tate actually forces `n ≤ 14` for `I_n^*`, giving `1/(2n+12) ≥ 1/40 > 1/60`, though `∑ ord(Δ) = 24` alone already gives `1/48 > 1/60`.)*

2. **Reconstructibility & Compactification** `[PAPER PROOF + COMBINATORIAL CORE IN LEAN: weierstrass_k3_reconstruct_sigma]`:
   Every Weierstrass fiber `F_v` is geometrically integral (`weierstrass_fiber_irreducible`) with `F_v² = 0`, whereas `σ² = -2 < 0`. Thus `σ` is the **unique** irreducible component of `supp(D_c)` with negative self-intersection. Any isomorphism `(X₁, D_{c,1}) ≅ (X₂, D_{c,2})` preserves `σ` and the fiber class `[F]` (hence the elliptic fibration `π : X → ℙ¹` and the polarization `A_c = σ + 24c F`). Therefore `R_F` is reconstructible (on marked Weierstrass K3 surfaces), inducing a quasi-finite morphism `ρ_F : M_{W,K3} → M_{Ξ'}` into Birkar's projective coarse moduli space `M_{Ξ'}` (and a normal projective compactification via Birkar Theorem 1.1(4) whenever `M_{W,K3}` is normal and separated).

   *(Precision note: `F_{W,K3}` carries the marking `σ` explicitly. An **unmarked** K3 surface `(X, A)` with `A = σ + 4F` could in principle admit two distinct elliptic fibrations with the same numerical class `A`, so we do NOT claim `R_F` descends to unmarked `(X, A)` without adding a uniqueness hypothesis on the elliptic fibration.)*

---

## 3. Rule S2: B-Brane / Fourier–Mukai Product-Kernel Framework

1. **Exact identification of jets with Fourier–Mukai transforms**:
   On `X × X` with projections `p₁, p₂ : X × X → X` and diagonal `Δ ⊂ X × X`,
   $$P_X^m(\mathcal F) \cong \Phi_{\mathcal O_{(m+1)\Delta}}(\mathcal F) = p_{2*}\bigl(\mathcal O_{(m+1)\Delta} \otimes p_1^*\mathcal F\bigr).$$
   In Lean (`BirkarProblem6/StringTheory/BridgelandAndFourierMukai.lean`), **`fourierMukai_jet_equiv`** proves over **every** commutative ring `R` and every `m : ℕ` the exact `R[x]`-algebra isomorphism:
   $$R[x][y] / \langle y - x \rangle^{m+1} \;\xrightarrow{\;\sim\;}\; R[x][\varepsilon] / \langle \varepsilon^{m+1} \rangle.$$
2. **General B-brane / product-kernel theorem statement** `[CONDITIONAL ON KERNEL VERIFICATION — OPEN]`:
   Given a subfunctor `F ⊆ F_klt(d, Φ_c, Γ, σ)` and a canonical coherent (or derived) kernel `K` on `U × U` (for a relatively big open subset `U ⊆ X`) together with a canonically associated sheaf `G` on `U` such that `E_U := H⁰(X/S, G) ⊗ O_U` and `F_U := Φ_K(G)|_U = p_{2*}(K ⊗ p_1^* G)|_U` are locally free of the same positive rank, with `Φ_U : E_U → F_U` generically an isomorphism on every geometric fibre, `[det F_U] - [det E_U] = a A|_U + b K_{U/S}` (`a > 0, b ≥ 0`), and compatible with isomorphisms and arbitrary base change up to line-bundle twist and unit scaling, Birkar's Theorem 4.9 (`thm-cokernel-functorial-div-rules`) produces a functorial divisor rule `R_Φ : F → S_{Ξ'}`.
   *(Concrete non-jet candidates: Seidel–Thomas spherical twists `K_E = Cone(p_1^* E^∨ ⊗ p_2^* E → O_Δ)` on CY varieties, and Poincaré-bundle transforms `Φ_{(id × φ_A)^* P}` on abelian varieties. We do **not** claim generic invertibility or base change for an arbitrary non-jet `K` without verifying those hypotheses case by case.)*

---

## 4. Rule S3: Bridgeland Stability Walls & Verified 2026 External Tools

### 4.1 Anthony Mäkelä (`arXiv:2608.26080v1`, Aug 26, 2026) `[EXTERNAL — PDF PREPRINT]`
On a connected smooth complex projective surface `X`, for `B, ω ∈ NS(X)_ℝ` (`ω` ample), a line bundle `L` with `s = ω·(c₁(L) - B) > 0` fails to be `σ_{B,ω}`-stable (resp. semistable) **iff** there exists a nonzero effective Cartier divisor `C` with `C² < 0`, `s - ω·C > 0`, and `arg Z_{B,ω}(L(-C)) ≥ arg Z_{B,ω}(L)` (resp. strict).

**Lean-verified algebraic core** (`BridgelandAndFourierMukai.lean`):
- `divisorialCentralCharge_structureSheaf`, `im_mul_conj_eq_p_mul_Lambda`, `makela_lemma31_sign` (Lemma 3.1),
- `makelaLambda_ideal_divisor` (eq. (3.4)),
- `makelaLambda_add_reducible` (Remark 1.2: `Λ(O(-C₁ - C₂)) = Λ(O(-C₁)) + Λ(O(-C₂)) + C₁·C₂`),
- `makela_example32` (Example 3.2 on `Bl_{p₀} ℙ²`),
- `dHYM_large_scaling_identity` (eq. (1.4) + Corollary 1.5 scaling law).

**Zero-deviation caveat (why Mäkelä is NOT yet a Birkar divisor rule on its own)**:
1. `C² < 0` is **not ample**, so `C` cannot play the role of `D` directly without adding a sufficiently ample combination `mA + C` (or restricting to a contraction).
2. Theorem 1.1 is a **detection** theorem, not uniqueness: Example 3.2 shows the destabilizing subobject need not be locally free (`I_{x₀}(-E)`), and Remark 1.2 shows `C` need not be integral. Turning a Bridgeland wall into a functorial Birkar rule requires verifying rank-1 uniqueness of the HN destabilizer (or taking a canonical maximal destabilizing sum), base-change stability in families, and positivity after combining with `A`.

### 4.2 Relevant 2026 Literature in `openai/math` (Exact Status)

| Entry | Result | Status in `openai/math` (verified Dec 18, 2026) | Relevance to Problem (6) |
| --- | --- | --- | --- |
| `033` | Iitaka subadditivity, variation, b-semiampleness | PDF + `lean/docs/033.md` (**negative-fiber branch only** in Lean) | Moduli b-divisor semiampleness |
| `034` | Log abundance (cond.), effective Iitaka, slc log CY uniform index | PDF preprint (no Lean doc) | Uniform index bounds for slc CY limits |
| `037` | ODP volume gap: `vol̂(x, X) ≤ 2(n-1)^n` for klt germs (`n ≥ 2`) | PDF preprint (no Lean doc) | Local higher-codim klt singularity control |
| `038` | Fujita's freeness conjecture (`K_X + mL` globally generated, `m ≥ n+1`) | PDF preprint (no Lean doc) | Unconditional surjectivity of adjoint eval maps |
| `039` | Nagata's conjecture & maximal Seshadri constants `√(L²/r)` on surfaces | PDF + **`lean/docs/039.md`** (`Scheme`-level `MaximalSeshadriConstants.lean`!) | Higher-jet separation & `Hilb^r(X)` interpolation |
| `041` | Hyperkähler SYZ & `ℙ^n` bases | PDF preprint (no Lean doc) | Lagrangian / SYZ discriminant divisors |
| `055` | CY3 large-volume Bridgeland stability & Toda quintic Gepner (`2/5`) | PDF preprint (no Lean doc) | Extending Mäkelä-style walls to CY3 |
| `194` | Lech's multiplicity conjecture `e(R) ≤ e(S)` | PDF + `lean/docs/194.md` | Flat base-change multiplicity monotonicity |

*(Reminder: `openai/math` itself retracted its Oct 4, 2026 K3-product Hodge preprint on Oct 6, 2026. Every PDF-only entry above is cited as a preprint, never as Lean-verified.)*

---

## 5. Avoiding the Base-vs-Fiber Trap (BCOV / Borcherds Divisors)

In string theory, the **BCOV torsion / Quillen determinant line bundle** `λ_BCOV` (including the Oct 2026 quantization announcement [arXiv:2610.21927v1](https://arxiv.org/html/2610.21927v1)) and **Borcherds / Heegner divisors** on K3 moduli naturally live on the **moduli space `S`**, NOT on the individual polarised variety `X`. By contrast, Rule S1 (`σ + c π^* Δ`) and Rule S2 (`Φ_K` degeneracy loci) live **on `X` itself**, matching Birkar Problem (6) verbatim.

---

## 6. Repository-Wide Proposition Accuracy & Scope Audit

| Module(s) | What is **Actually Proved** in Lean | Scope / Deviation Caveat |
| --- | --- | --- |
| `StringTheory/Weierstrass7Brane.lean` | `det(Syl) = 4f³+27g²`, gauge invariance, ring-hom base change, fiber irreducibility (all chars), section smoothness, exact `D_c^d/(-K_B)^{d-1}` formula & `c > 1/12` positivity, K3 `-2`-curve uniqueness | **Zero deviation**; algebraic/intersection core of Theorems S1.1–S1.2 (scheme-level gluing & EGA IV 11.3.7 are paper-proved in §2) |
| `StringTheory/BlowupLogDiscrepancy.lean` | Actual `ℚ[x,y]` blow-up pullbacks (`II, III, IV, I₁`), weighted blow-up discrepancies (`I₀^*, IV^*, III^*, II^*`), full Kodaira table `min lct = 1/60`, sharp `c = 1/6, t = 1/10` | **Zero deviation**; assumes Kodaira/Du Val crepant minimal resolution classification (classical theorem, stated explicitly in §2.3) |
| `StringTheory/BridgelandAndFourierMukai.lean` | Mäkelä eq. (2.3), Lemma 3.1 sign, eq. (3.4), Remark 1.2, Example 3.2, dHYM eq. (1.4) scaling, and `R[x][y]/I_Δ^{m+1} ≃ R[x][ε]/⟨ε^{m+1}⟩` | **Zero deviation**; algebraic/analytic identities of `arXiv:2608.26080` and affine `𝔸¹` Fourier–Mukai jet kernel |
| `Core/*`, `Rules/*`, `TensorGeometry/*` | Combinatorial exponents, abstract natural-transformation & `Limits.prod` scaffolding, `Fitt_0` / SNF over PIDs, codim-2 counterexample `[X₀, X₁]`, function-field `k[t]` & `ℤ` matrix height bounds via Hadamard/AM–GM & tensor `diagLoss` | **Pure algebra/combinatorics/analysis**; `isLC`/`isSLC` in `DivisorRule.lean` are abstract convex predicates on a `ℚ`-vector space, NOT scheme-theoretic klt/slc |
| `UsageB/*` | Codimension-1 multiplicity bounds `multB + t(∑ a_j + b multB) < 1`, Smith-to-`diagLoss` bridge, hypothesis-interface bridges (`ColdPriceSamplePF`, `VojtaInequalitySample`, `BMYCurveSample`, `ManyTermAbcSample`) | **Important caveat**: theorems named `birkar_klt_threshold_bound`, `jet_rule_uniform_klt_threshold`, `vojta_birkar_klt_threshold_of_excess` prove **only the codimension-1 coefficient `< 1` necessary condition**, NOT full blow-up klt/lc/slc. External bridges mirror theorem shapes as structures and are **not** Lake dependencies of `openai/math` or `alpoge-anon-claude`. |

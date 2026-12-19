# Birkar `arXiv:2612.25799` Problem (6) × Arithmetic Tensor Geometry (Usage B)

A **Lean 4 + Mathlib** formalization refactoring `Problem6DivisorRules.lean` against Caucher Birkar's
*Functorial divisor rules and moduli of polarised varieties* (`arXiv:2612.25799v1`, Dec 16, 2026),
connected via **Usage B** to OpenAI's arithmetic tensor geometry:

- **OpenAI (`openai/math`, commit `d8a83e95f2784780115951f4e26343f0de305676`)**,
  `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.exists_pf` (`Price/Global.lean`)
- **OpenAI (Dec 14, 2026)**, *Simultaneous adelic comparison and arithmetic tensor geometry*
  (Theorem 1.3 `thm:A3`, Definitions `def:restriction` / `def:A-price`, eq. `eq:A-scale`)
- **OpenAI (Dec 11, 2026)**, *Adelic comparison for tensors and Hodge filtrations*
  (Theorem A.1 `thm:Aprices`, §H1 `sec:H1`)

**Status:** Zero `sorry`, zero `admit`, zero custom `axiom`s — every headline theorem is audited in [`Audit.lean`](Audit.lean) and verified by [`gate.sh`](gate.sh) in GitHub Actions CI to depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Why the Original Draft Was Refactored

The original `Problem6DivisorRules.lean` had two structural issues:
1. All 6 `sorry` theorems concluded an unconstrained free `Prop` field (`RuleCertificate.givesSMM`), making them logically unprovable (counterexample: `givesSMM _ := False`, all other fields `True`).
2. `ClassGroup` lacked group axioms and used `Nat` scalar multiplication, omitting boundary terms (`+ b B`), rational target data (`c' = 1/v₀`, `Γ'`, `σ'(t)`), twist/unit cancellation (`⊗ L`, `u ∈ O_W^*`), and the snake lemma in Birkar §6.10.

---

## Architecture

| Module | Contents & Key Theorems |
| --- | --- |
| [`BirkarProblem6/Core/NumericalData.lean`](BirkarProblem6/Core/NumericalData.lean) | Birkar §§2.3, 3.2, 3.3, 4.4: `PhiSet`, `c' = 1/v₀` & `1/lcm(v₁, v₂)` bounds, homogenized volume polynomial `targetVolumePoly` (`σ'(t) = (1 + bt)^d σ(at / (1 + bt))`), composition law `targetVolumePoly_comp`, `targetGamma`, `ℚ`-module boundary class identity `boundary_adjusted_class`, torsion reconstructibility `eq_of_nsmul_eq_of_torsion_free`. |
| [`BirkarProblem6/Core/DivisorRule.lean`](BirkarProblem6/Core/DivisorRule.lean) | Birkar §§3.1, 3.3 & Problem (5): Mathlib `CategoryTheory` formalization of `FunctorialDivisorRule`, natural transformation `toNatTrans`, coarse moduli morphism `moduli_morphism_exists_unique`, fibrewise equality `sections_eq_of_eq_on_dense` (`lem-mumford-divisors-fibrewise`), `reconstruction_criterion`, `slc_threshold_scale_equiv`, convex harmonic sum threshold `lc_sum_rule_interval`. |
| [`BirkarProblem6/Rules/CokernelAndMinors.lean`](BirkarProblem6/Rules/CokernelAndMinors.lean) | Birkar §4.4 & Problem (6): determinant cancellation `det_associated_of_compat`, `span_det_eq_of_compat`, DVR multiplicity invariance `emultiplicity_det_eq_of_compat`, twist cancellation; `0`-th Fitting ideal `maxMinorIdeal` (`Fitt_0(coker Φ)`): square reduction `maxMinorIdeal_square`, arbitrary base change `maxMinorIdeal_map`, Cauchy–Binet `GL(m) × GL(n)` + unit invariance `maxMinorIdeal_eq_of_compat`, and **explicit counterexample** (`exampleNonSquare = [X₀, X₁]`) showing the divisorial part fails base change under `X₁ ↦ 0`. |
| [`BirkarProblem6/Rules/SmithNormalForm.lean`](BirkarProblem6/Rules/SmithNormalForm.lean) | **Intrinsic PID diagonalization**: via Mathlib's `Submodule.exists_smith_normal_form_of_rank_eq`, derives nonzero diagonal factors `a : Fin q → R` directly from ANY full-row-rank `q × n` matrix `T` over any PID `R` (`ℤ`, `k[X]`) and proves `maxMinorIdeal T = ⟨∏ a_i⟩` and `(∏ a_i) ∣ det(T.submatrix id f)` for every `f`. |
| [`BirkarProblem6/Rules/PrincipalPartsAndForms.lean`](BirkarProblem6/Rules/PrincipalPartsAndForms.lean) | Birkar §§5.1–5.2, 6.10 (Parts 1 & 4): exact `r_{d,m}`, `c_{d,m}` recurrences and hockey-stick sums, `sym_det_exp_identity`, inductive determinant formulas `det_principalParts_rank1` & `det_principalParts_rank_s` (taking the short-exact-sequence recurrence `hstep` as hypothesis), `jetTargetData` (Theorem 1.3), `jet_reconstruct_polarisation`, `twisted_form_jet_det`, and the **exact §6.10 snake lemma** (`evalBundle_ker_equiv`, `evalBundle_coker_equiv`, `evalBundle_coker_length_eq`). |
| [`BirkarProblem6/TensorGeometry/PlacedTensorPrice.lean`](BirkarProblem6/TensorGeometry/PlacedTensorPrice.lean) | OpenAI Dec 14 `def:A-price` / `OAI` `Price/Defs.lean`: `softR` width-shift bounds, `softBot` on `WithBot ℝ` (including `w = 0` `sup` and `softBot_coe_pos`), `PlacedPrice` local unit & `GL` invariance, `FlexPriceFull` (`ultra`, `val_eq_bot`, `val_smul`, `mono_restriction`), and **complete calculus of `diagLoss w a λ`**: zero, nonnegativity, Jensen upper bound, minimum lower bound, rank-drop upper bound, **`HasDerivAt` at `λ = 0` recovering average multiplicity `(∑ a_j)/m` with width `w` cancelling**, second derivative `-Var(a)/w` at `λ = 0`, rank-drop limit as `λ → +∞`, and tensor-product additivity `diagLoss_tensor_add`. |
| [`BirkarProblem6/TensorGeometry/MatrixAndHeightProof.lean`](BirkarProblem6/TensorGeometry/MatrixAndHeightProof.lean) | **Unconditional OpenAI Dec 14 §1 proof for integer matrices (order 2)**: Hadamard's inequality (`matrix_abs_det_le_prod_row_norm`), AM–GM Frobenius sharpening `log |M.det|/q ≤ log ‖T‖_F - (1/2) log q` (`submatrix_det_sq_le_frobenius`, `log_submatrix_det_div_le`), exact prime-factorization log sum (`sum_factorization_mul_log_eq_log`), `int_matrix_simultaneous_comparison`, **intrinsic SNF version** `int_matrix_snf_simultaneous_comparison` (no externally supplied `d`/`hdvd`!), and codimension-1 multiplicity `< 1` threshold `int_matrix_birkar_klt_threshold`. |
| [`BirkarProblem6/TensorGeometry/PlacedTensor3D.lean`](BirkarProblem6/TensorGeometry/PlacedTensor3D.lean) | OpenAI Nov 24 / Dec 14 three-site planar width `W(A, B, C) = semiperimeter`: singleton/pair collapse (`semiperimeter_pair_left`), scaling/translation invariance, edge-flattening bounds (`dist_le_semiperimeter_ab`), unit equilateral triangle `W = 3/2`, and exact width-comparison theorem `unit_triangle_vs_flattening` (`diagLoss 1 ≤ diagLoss (3/2) ≤ diagLoss 1 + (1/2) log m` with identical `λ = 0` derivative). |
| [`BirkarProblem6/Rules/FunctionFieldHeight.lean`](BirkarProblem6/Rules/FunctionFieldHeight.lean) | **Unconditional function-field simultaneous comparison over ANY field `k` (including `ℂ`, `ℚ`, `𝔽_p`)**: ultrametric determinant degree bound `det_natDegree_le_mul_height`, **all closed points** (pairwise non-associated irreducibles weighted by `deg(f)`): `sum_irreducible_ord_deg_le`, `emultiplicity_prod_toNat_eq_sum`, `functionField_closed_point_comparison`, **intrinsic SNF version** `functionField_snf_closed_point_comparison` (no supplied `d`/`hdvd`, weighted count `∑ deg(f) ≤ q H`), plus linear-factor corollaries `functionField_simultaneous_comparison` and `birkar_curve_family_degen_and_klt`. |
| [`BirkarProblem6/UsageB/AdelicBoundsAndThresholds.lean`](BirkarProblem6/UsageB/AdelicBoundsAndThresholds.lean) | **Usage B core**: global multiplicity sum bound `total_mult_le_of_simultaneous_comparison` (via `λ → 0⁺`), single-place bound `single_place_mult_le`, finite degeneration count `degen_place_count_le`, Markov bad-place bound `bad_place_count_bound`, codimension-1 multiplicity `≤ 1` / `< 1` threshold `(1 - β) / (b β + q h)` (necessary condition for lc/klt: `birkar_lc_threshold_bound`, `birkar_klt_threshold_bound`), `m`-jet instantiation `jet_rule_uniform_klt_threshold`, abstract finite-sample `ColdPriceSamplePF` (`coldPrice_pf_gap_bounds`), Dec 11 `W(S) + λ/2` inflation `arch_width_shift_penalty`, Hodge displacement non-vanishing `hodge_displacement_nonvanishing`, and Dec 11 → Dec 14 sign reconciliation `dec11_implies_dec14_gap_sum`. |
| [`BirkarProblem6/UsageB/ExamplesAndSmithBridge.lean`](BirkarProblem6/UsageB/ExamplesAndSmithBridge.lean) | Exact Smith-form bridge `maxMinorIdeal (smithRectMatrix π a) = ⟨π ^ ∑ a_j⟩` and `q * diagLoss'(0) = ∑ a_j` (`smith_compat_fitt0_eq_and_deriv`), ratio identity `(d+1) c_{d,m} = m r_{d,m}`, Fano index criterion (`fano_jet_coeff_pos_iff`, `projective_space_R1_vanishes`), curve Wronskian degree (`curve_wronskian_degree`), Calabi–Yau volume scaling (`calabiYau_jet_volume_poly`), and K3 `1`-jet Usage B bound (`k3_R1_uniform_klt_threshold`). |
| [`BirkarProblem6/UsageB/UnifiedPipeline.lean`](BirkarProblem6/UsageB/UnifiedPipeline.lean) | Composition law on `NumericalData` (`numericalData_transform_comp`), sharp finite-`λ` multiplicity-depth spike bound (`diagLoss_ge_single_spike`, `spike_exp_lower_bound`), inequality-based `ColdPriceSamplePF` → codimension-1 multiplicity `< 1` chain (`coldPrice_pf_to_birkar_klt_threshold`, taking `1 ≤ weight`, `log q ≤ coldVal`, `localVal ≤ softR 1 (-λ a)`, `pf.archVal ≤ archVal`), and complete `2 × 3` Smith-form verification (`example_2x3_smith_complete`). |
| [`BirkarProblem6/UsageB/CurveFamilyAndTensorExamples.lean`](BirkarProblem6/UsageB/CurveFamilyAndTensorExamples.lean) | Sharp `2 × 3` 1-parameter Birkar curve family `birkarCurveMatrix` (`Fitt_0 = ⟨(t - a)(t - b)⟩`, exact specialization locus `{a, b}`, exact `2 = q * H` degenerate-fibre count), functorial base change `t ↦ p(u)` scaling `H ↦ H * deg(p)` (`functionField_baseChange_comparison`), concrete `ℤ` Dec 14 §1 matrix `[[6, 0, 2], [0, 10, 0]]` (`example_int_matrix_dec14_bound`, `example_int_matrix_klt_at_2`), tensor-product comparison & multiplicity bound (`diagLoss_tensor_simultaneous_comparison`), and 3-site triangle width → flattening & bad-place bounds (`triangle_width_bad_place_and_mult_bounds`). |
| [`BirkarProblem6/UsageB/AlpogeVerifiedBridges.lean`](BirkarProblem6/UsageB/AlpogeVerifiedBridges.lean) | Verified-shape hypothesis bridges to [`AndrewVSutherland/alpoge-anon-claude`](https://github.com/AndrewVSutherland/alpoge-anon-claude) (commit `91ea0fd9`, Lean `v4.34.1`): `TensorRestriction` / `IntegralTensorRestriction` with **derived** `flexPrice_tensorRestriction_mono` (from `FlexPriceFull.mono_restriction`), `VojtaInequalitySample` with **derived** `vojta_single_component_mult_bound`, `BMYCurveSample` (all 4 `BoundsWith` inequalities + `detDeg2` bounds + sharp `bmyRho_le_min` / `bmyRho_large_sandwich`), and `ManyTermAbcSample` (`manyTermAbc_to_birkar_klt_threshold`). |
| [`BirkarProblem6/Rules/RuleComparisonAndHigherDiag.lean`](BirkarProblem6/Rules/RuleComparisonAndHigherDiag.lean) | Parts 3, 5, 6: `fatPointConditions_strictMono`, `hilb_interpolation_fitt0_baseChange`, `VHSCertificate` (deriving `cert.isNonDeg` in `vhs_usageB_combined`), fixed `proportional_rules_equiv`, algebraic common-refinement properties `sum_rule_common_refinement`, and **true `Limits.prod` universal morphism** `common_refinement_product_morphism` (`∃! ρ₁₂ : M_F ⟶ M₁ ⨯ M₂`). |
| [`BirkarProblem6/StringTheory/Weierstrass7Brane.lean`](BirkarProblem6/StringTheory/Weierstrass7Brane.lean) | **Zero-deviation F-theory 7-brane + section rule `D_c = σ + c π^* Δ`**: `det_sylvesterCubic` (`det(Syl) = 4f³ + 27g²`), gauge invariance & arbitrary ring-hom base change, `weierstrass_fiber_irreducible` (all chars), `weierstrass_section_smooth`, exact volume formula `D_c^d / (-K_B)^{d-1} = (12c)^d - (12c - 1)^d` (`c > 1/12` positivity, K3/CY3/CY4 specializations), and K3 `-2`-curve reconstructibility (`weierstrass_k3_reconstruct_sigma`). |
| [`BirkarProblem6/StringTheory/WeierstrassHigherDim.lean`](BirkarProblem6/StringTheory/WeierstrassHigherDim.lean) | **Deep higher-dimensional (`d = n + 1`) F-theory Weierstrass CY `d`-folds**: genuine `AlgebraicGeometry.Scheme` `IsPullback` base-change squares for `X_{R,f,g}`, `Z(Δ)`, and `π^* Z(Δ)` under any `φ : R →+* S`; arbitrary-dimension Jacobian singular locus theorem (`weierstrass_jacobian_disc_identity`, nodal `I_m` & additive iff); codimension-`r` `(4k, 6k)` Reid weighted blow-up discrepancy `a = r - k`; `d = 3` CY3 collisions (`cy3_cuspidal_IIstar_non_klt`, `cy3_IIstar_IIstar_I2_beats_K3_bound` refuting K3's `1/60` bound with `lct ≤ 1/132`); and explicit smooth-additive CY3 over `ℙ²_ℂ` (`explicit_cy3_over_P2`, `D_{1/6}³ = 63`). |
| [`BirkarProblem6/StringTheory/BlowupLogDiscrepancy.lean`](BirkarProblem6/StringTheory/BlowupLogDiscrepancy.lean) | **Zero-deviation explicit 2D blow-ups & Kodaira lcts**: actual `ℚ[x, y]` blow-up chart pullbacks for `II` cusp (`lct = 5/6`), `III` tacnode (`3/4`), `IV` triple point (`2/3`), `I₁` node (`1`); weighted blow-up discrepancies for `I₀^*` (`D₄`), `IV^*` (`E₆`), `III^*` (`E₇`), `II^*` (`E₈`); sharp global F-theory K3 uniform klt bound `t < min(1, 1/(60c))` (`ftheory_k3_uniform_klt_bound`) and lc-not-klt witness at `c = 1/6, t = 1/10` (`ftheory_k3_c16_sharp_lc_at_one_tenth`). |
| [`BirkarProblem6/StringTheory/BridgelandAndFourierMukai.lean`](BirkarProblem6/StringTheory/BridgelandAndFourierMukai.lean) | **Zero-deviation B-brane / Fourier–Mukai core**: exact algebraic core of Mäkelä (`arXiv:2608.26080v1`: eq. (2.3), Lemma 3.1 sign, eq. (3.4), Remark 1.2 reducible obstruction, Example 3.2 on `Bl_{p₀} ℙ²`, dHYM eq. (1.4) scaling law) and exact `R[x]`-algebra isomorphism `R[x][y]/I_Δ^{m+1} ≃ R[x][ε]/⟨ε^{m+1}⟩` (`fourierMukai_jet_equiv`). |
| [`BirkarProblem6/ExternalCitations.lean`](BirkarProblem6/ExternalCitations.lean) | Explicit provenance registry for Birkar `arXiv:2612.25799v1`, `openai/math` (`d8a83e95`), and `AndrewVSutherland/alpoge-anon-claude` (`91ea0fd9`). No `axiom` declarations. |

See [`docs/WeierstrassHigherDim.md`](docs/WeierstrassHigherDim.md) for the focused higher-dimensional (`d = n + 1`) F-theory Weierstrass CY `d`-fold deep dive, [`docs/Cy3SingularLocus.md`](docs/Cy3SingularLocus.md) for the classification of the affine singular locus of the explicit elliptic CY3 over `ℙ²` (the origin, and nothing else), and [`docs/StringTheoryDivisorRules.md`](docs/StringTheoryDivisorRules.md) for the broader string-theory report, verified Dec 2026 external references, and proposition-accuracy audit.

---

## Core Mathematical Takeaway (Usage B)

For a matrix/morphism `Φ` of rank `q` over a DVR `O_{X,E}` with Smith invariant-factor exponents `a_{E,1}, ..., a_{E,q} ≥ 0`:
- At scale `λ > 0`, the arithmetic tensor-geometry local loss is
  $$\Delta_{E,\lambda}(\Phi) = \log\frac{q}{\sum_{j=1}^q e^{-\lambda a_{E,j}}}.$$
- As `λ → +∞` (when not wholly divisible by `π_E`), it sees only the **rank drop** `log(q / k)`.
- As `λ → 0⁺`, its first derivative recovers the exact **average divisor multiplicity**
  $$\Delta'_{E,0^+}(\Phi) = \frac{1}{q}\sum_{j=1}^q a_{E,j} = \frac{1}{q}\operatorname{ord}_E(\mathrm{Fitt}_0(\operatorname{coker}\Phi)),$$
  with the planar convex-hull width `W(S)` cancelling identically (and first appearing in `Δ''_{E,0^+} = -Var(a)/W(S)`).
- Combining with a simultaneous comparison bound `∑_E Δ_{E,λ}(Φ) ≤ λ h` yields `∑_E mult_E(D_Φ) ≤ q h`, hence the **codimension-1 multiplicity `< 1` bound** `t < (1 - β) / (b β + q h)` for `B + t D_{Φ,B}` (a necessary condition for klt; full higher-codimension log discrepancies are not formalized here).
- **Unconditional intrinsic realizations proved directly in this repo** (zero external hypotheses beyond standard Lean axioms, deriving Smith factors `d` directly from the matrix via Mathlib's `Submodule.exists_smith_normal_form_of_rank_eq`):
  - **Over `ℤ` (`MatrixAndHeightProof.lean`, order 2)**: `∑_{p ∈ S} Δ_{p,λ}(T) ≤ λ (log ‖T‖_F - (1/2) log q) ≤ λ log ‖T‖_F` with `maxMinorIdeal T = ⟨∏ d_j⟩`.
  - **Over `k[t]` for any field `k` (`FunctionFieldHeight.lean`, all closed points)**: `∑_{f ∈ S} Δ_{f,λ}(Φ) ≤ λ H` (zero Hadamard loss), weighted degenerate closed-point count `∑ deg(f) ≤ q H` (achieved sharply on rational points by `birkarCurveMatrix a b`!).

---

## Scope & Honesty Note

1. **What is proved vs abstracted:** This repo does **not** solve Birkar Problem (6) as a scheme-theoretic moduli theorem. Schemes, relative Cartier/Mumford divisors, `MCl(X/S)`, full klt/lc/slc log discrepancies, principal-parts sheaves `P_X^m(L)`, and coarse moduli spaces (`[Birkar-Moduli, Thm 1.14]`) are represented via algebraic/categorical abstractions and explicit hypotheses rather than hidden `axiom`s.
2. **External repositories (not Lake dependencies):** Neither `openai/math` (`d8a83e95`) nor the 14.57M-line `AndrewVSutherland/alpoge-anon-claude` (`91ea0fd9`) is imported as a Lake dependency or verified with `lake comparator` against this repo; their relevant inequality shapes (`ColdPrice.ProductFormulaAt`, `VojtaConjecture`, `BogomolovMiyaokaYau`, `ManyTermAbc`, `TensorRestriction`) are mirrored as explicit structure hypotheses. See [`BirkarProblem6/ExternalCitations.lean`](BirkarProblem6/ExternalCitations.lean) for exact commit SHAs and file paths.
3. **Preprint status:** OpenAI's Dec 11 / Dec 14, 2026 manuscripts are modeled from their LaTeX sources (`openai/math` commit `d8a83e95`); `ColdPrice.exists_pf` exists in `openai/math/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Global.lean`, whereas the Dec 14 probabilistic simultaneous law `thm:A3` had no standalone Lean file in `openai/math/lean` at that commit.

---

## Building & Auditing

Pinned to `leanprover/lean4:v4.34.1` and Mathlib `v4.34.1` (`d13f23b723b8a846827a245b89c10fc7d3f11612`), matching `openai/math`.

```bash
lake exe cache get
lake build
bash gate.sh
```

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
| [`BirkarProblem6/Rules/PrincipalPartsAndForms.lean`](BirkarProblem6/Rules/PrincipalPartsAndForms.lean) | Birkar §§5.1–5.2, 6.10 (Parts 1 & 4): exact `r_{d,m}`, `c_{d,m}` recurrences and hockey-stick sums, `sym_det_exp_identity`, inductive determinant formulas `det_principalParts_rank1` & `det_principalParts_rank_s`, `jetTargetData` (Theorem 1.3), `jet_reconstruct_polarisation`, `twisted_form_jet_det` (connecting Part 4 to Part 1), and the **exact §6.10 snake lemma** (`evalBundle_ker_equiv`, `evalBundle_coker_equiv`, `evalBundle_coker_length_eq`). |
| [`BirkarProblem6/TensorGeometry/PlacedTensorPrice.lean`](BirkarProblem6/TensorGeometry/PlacedTensorPrice.lean) | OpenAI Dec 14 `def:A-price` / `OAI` `Price/Defs.lean`: `softR` width-shift bounds (`softR_le_of_width_le`, `softR_width_le_add_log`), `PlacedPrice` local unit & `GL` invariance (`val_birkar_compat`), and **complete calculus of `diagLoss w a λ`**: zero, nonnegativity, Jensen upper bound, minimum lower bound, rank-drop upper bound, **`HasDerivAt` at `λ = 0` recovering average multiplicity `(∑ a_j)/m` with width `w` cancelling**, second derivative `-Var(a)/w` at `λ = 0`, rank-drop limit as `λ → +∞`, and tensor-product additivity `diagLoss_tensor_add`. |
| [`BirkarProblem6/TensorGeometry/MatrixAndHeightProof.lean`](BirkarProblem6/TensorGeometry/MatrixAndHeightProof.lean) | **Unconditional OpenAI Dec 14 §1 proof over `ℤ`**: Hadamard's inequality (`matrix_abs_det_le_prod_row_norm`, via Mathlib `Orientation.abs_volumeForm_apply_le`), AM–GM Frobenius sharpening `log |M.det|/q ≤ log ‖T‖_F - (1/2) log q` (`log_submatrix_det_div_le`), exact prime-factorization log sum (`sum_factorization_mul_log_eq_log`), `int_matrix_simultaneous_comparison`, and unconditional Birkar codimension-1 klt threshold `int_matrix_birkar_klt_threshold`. |
| [`BirkarProblem6/TensorGeometry/PlacedTensor3D.lean`](BirkarProblem6/TensorGeometry/PlacedTensor3D.lean) | OpenAI Nov 24 / Dec 14 three-site planar width `W(A, B, C) = semiperimeter`: singleton/pair collapse (`semiperimeter_pair_left`), scaling/translation invariance, edge-flattening bounds (`dist_le_semiperimeter_ab`), unit equilateral triangle `W = 3/2`, and exact width-comparison theorem `unit_triangle_vs_flattening` (`diagLoss 1 ≤ diagLoss (3/2) ≤ diagLoss 1 + (1/2) log m` with identical `λ = 0` derivative). |
| [`BirkarProblem6/Rules/FunctionFieldHeight.lean`](BirkarProblem6/Rules/FunctionFieldHeight.lean) | **Unconditional function-field simultaneous comparison over ANY field `k` (including `ℂ`)**: sharp ultrametric determinant degree bound `det_natDegree_le_mul_height`, distinct closed-point multiplicity sum `sum_rootMultiplicity_le_natDegree`, `rootMultiplicity_prod`, `functionField_simultaneous_comparison`, and Birkar 1-parameter family theorem `birkar_curve_family_degen_and_klt` (`≤ q * H` degenerate fibres and uniform klt threshold `(1 - β)/(b β + q H)`). |
| [`BirkarProblem6/UsageB/AdelicBoundsAndThresholds.lean`](BirkarProblem6/UsageB/AdelicBoundsAndThresholds.lean) | **Usage B core**: global multiplicity sum bound `total_mult_le_of_simultaneous_comparison` (via `λ → 0⁺`), single-place bound `single_place_mult_le`, finite degeneration count `degen_place_count_le`, Markov bad-place bound `bad_place_count_bound`, Birkar §4.4 uniform codimension-1 lc/klt threshold `(1 - β) / (b β + q h)` (`birkar_lc_threshold_bound`, `birkar_klt_threshold_bound`), `m`-jet instantiation `jet_rule_uniform_klt_threshold`, direct bridge to `OAI`'s `ColdPrice.ProductFormulaAt` (`coldPrice_pf_gap_bounds`), Dec 11 `W(S) + λ/2` inflation `arch_width_shift_penalty`, Hodge displacement non-vanishing `hodge_displacement_nonvanishing`, and Dec 11 → Dec 14 sign reconciliation `dec11_implies_dec14_gap_sum`. |
| [`BirkarProblem6/UsageB/ExamplesAndSmithBridge.lean`](BirkarProblem6/UsageB/ExamplesAndSmithBridge.lean) | Exact Smith-form bridge `maxMinorIdeal (smithRectMatrix π a) = ⟨π ^ ∑ a_j⟩` and `q * diagLoss'(0) = ∑ a_j` (`smith_compat_fitt0_eq_and_deriv`), ratio identity `(d+1) c_{d,m} = m r_{d,m}`, Fano index criterion (`fano_jet_coeff_pos_iff`, `projective_space_R1_vanishes`), curve Wronskian degree (`curve_wronskian_degree`), Calabi–Yau volume scaling (`calabiYau_jet_volume_poly`), and K3 `1`-jet Usage B threshold (`k3_R1_uniform_klt_threshold`). |
| [`BirkarProblem6/UsageB/UnifiedPipeline.lean`](BirkarProblem6/UsageB/UnifiedPipeline.lean) | Composition law on `NumericalData` (`numericalData_transform_comp`), sharp finite-`λ` multiplicity-depth spike bound (`diagLoss_ge_single_spike`, `spike_exp_lower_bound`), end-to-end `ColdPriceSamplePF` → Birkar §4.4 klt threshold chain (`coldPrice_pf_to_birkar_klt_threshold`), and complete `2 × 3` Smith-form verification (`example_2x3_smith_complete`). |
| [`BirkarProblem6/UsageB/CurveFamilyAndTensorExamples.lean`](BirkarProblem6/UsageB/CurveFamilyAndTensorExamples.lean) | Sharp `2 × 3` 1-parameter Birkar curve family `birkarCurveMatrix` (`Fitt_0 = ⟨(t - a)(t - b)⟩`, exact specialization locus `{a, b}`, exact `2 = q * H` degenerate-fibre count), functorial base change `t ↦ p(u)` scaling `H ↦ H * deg(p)` (`functionField_baseChange_comparison`), concrete `ℤ` Dec 14 §1 matrix `[[6, 0, 2], [0, 10, 0]]` (`example_int_matrix_dec14_sharp`, `example_int_matrix_klt_at_2`), tensor-product comparison & klt threshold (`diagLoss_tensor_simultaneous_comparison`), and 3-site triangle width → flattening & bad-place bounds (`triangle_width_bad_place_and_mult_bounds`). |
| [`BirkarProblem6/UsageB/AlpogeVerifiedBridges.lean`](BirkarProblem6/UsageB/AlpogeVerifiedBridges.lean) | Bridges to the readable, 8-checker-verified Dec 14/16 edition [`AndrewVSutherland/alpoge-anon-claude`](https://github.com/AndrewVSutherland/alpoge-anon-claude) (commit `91ea0fd9`, Lean `v4.34.1`): `TensorRestriction` (`tensorRestriction_refl`, `tensorRestriction_trans`, `comparison_of_tensorRestriction` matching `TensorValuationMetrics/Matrix.lean`), `VojtaConjecture` excess-multiplicity klt threshold (`vojta_birkar_klt_threshold_of_excess`), `BogomolovMiyaokaYau` sharp `ρ(g, s) ≤ min(2g - 2, 3s)` & curve Wronskian transfer (`bmyRho_le_min`, `bmy_kappa_and_wronskian_bounds`), and `ManyTermAbc` (`manyTermAbc_to_birkar_klt_threshold`). |
| [`BirkarProblem6/Rules/RuleComparisonAndHigherDiag.lean`](BirkarProblem6/Rules/RuleComparisonAndHigherDiag.lean) | Parts 3, 5, 6: `fatPointConditions_strictMono`, `hilb_interpolation_fitt0_baseChange`, `vhs_usageB_combined`, fixed `proportional_rules_equiv`, Problem (5) common refinement `sum_rule_common_refinement`, and `common_refinement_product_morphism`. |
| [`BirkarProblem6/ExternalCitations.lean`](BirkarProblem6/ExternalCitations.lean) | Explicit provenance registry for Birkar `arXiv:2612.25799v1`, `openai/math` (`d8a83e95`), and `AndrewVSutherland/alpoge-anon-claude` (`91ea0fd9`). No `axiom` declarations. |

---

## Core Mathematical Takeaway (Usage B)

For a matrix/morphism `Φ` of rank `q` over a DVR `O_{X,E}` with Smith invariant-factor exponents `a_{E,1}, ..., a_{E,q} ≥ 0`:
- At scale `λ > 0`, the arithmetic tensor-geometry local loss is
  $$\Delta_{E,\lambda}(\Phi) = \log\frac{q}{\sum_{j=1}^q e^{-\lambda a_{E,j}}}.$$
- As `λ → +∞` (when not wholly divisible by `π_E`), it sees only the **rank drop** `log(q / k)`.
- As `λ → 0⁺`, its first derivative recovers the exact **average divisor multiplicity**
  $$\Delta'_{E,0^+}(\Phi) = \frac{1}{q}\sum_{j=1}^q a_{E,j} = \frac{1}{q}\operatorname{ord}_E(\mathrm{Fitt}_0(\operatorname{coker}\Phi)),$$
  with the planar convex-hull width `W(S)` cancelling identically (and first appearing in `Δ''_{E,0^+} = -Var(a)/W(S)`).
- Combining with a simultaneous comparison bound `∑_E Δ_{E,λ}(Φ) ≤ λ h` yields `∑_E mult_E(D_Φ) ≤ q h`, hence a uniform codimension-1 klt threshold `t < (1 - β) / (b β + q h)` for `B + t D_{Φ,B}` (and `t < 1 / (r_{d,m} h)` for the `m`-jet rule with `B = 0`).
- **Unconditional realizations proved directly in this repo** (zero external hypotheses beyond standard Lean axioms):
  - **Over `ℤ` (`MatrixAndHeightProof.lean`)**: `∑_{p ∈ S} Δ_{p,λ}(T) ≤ λ (log ‖T‖_F - (1/2) log q) ≤ λ log ‖T‖_F`, sharpening OpenAI Dec 14 §1 via Hadamard + Frobenius AM–GM.
  - **Over `k[t]` for any field `k` (`FunctionFieldHeight.lean`)**: `∑_{s ∈ S} Δ_{s,λ}(Φ) ≤ λ H` (zero Hadamard loss), giving at most `q H` degenerate fibres (achieved sharply by `birkarCurveMatrix a b`!) and klt threshold `t < (1 - β) / (b β + q H)`.

---

## Scope & Honesty Note

1. **Direct theorems vs hypothesis structures:** Heavy algebraic-geometry theorems (e.g. Birkar's projective coarse moduli space `[Birkar-Moduli, Thm 1.14]`, existence of `ColdPrice.exists_pf`, and the general probabilistic `thm:A3` for higher-order tensors) are represented as **explicit structure hypotheses** rather than hidden `axiom`s. The matrix cases over `ℤ` (Dec 14 §1) and `k[t]` are proved unconditionally. See [`BirkarProblem6/ExternalCitations.lean`](BirkarProblem6/ExternalCitations.lean) for exact commit SHAs and file paths.
2. **Preprint status:** OpenAI's Dec 11 / Dec 14, 2026 manuscripts are modeled faithfully from their LaTeX sources (`openai/math` commit `d8a83e95`); `ColdPrice.exists_pf` exists in `openai/math/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Global.lean`, whereas the Dec 14 probabilistic simultaneous law `thm:A3` had no standalone Lean file in `openai/math/lean` at that commit.

---

## Building & Auditing

Pinned to `leanprover/lean4:v4.34.1` and Mathlib `v4.34.1` (`d13f23b723b8a846827a245b89c10fc7d3f11612`), matching `openai/math`.

```bash
lake exe cache get
lake build
bash gate.sh
```

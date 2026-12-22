# Unified Framework 2026: Height–Multiplicity Thresholds for Canonical Divisor Rules

**Status (2026 edition — tracked on `main` as `docs/UnifiedFramework2026.md`):** research and
paper-contract draft. It adds no Lean statement and changes none; every repository-state claim
in it is a pointer to [`docs/NEXT.md`](NEXT.md) and the linked PR pages, and where this file and
`docs/NEXT.md` disagree, `docs/NEXT.md` plus the PR pages win. The direction → carrier map that
turns this outline into concrete repository locations is [`docs/ResearchMap2026.md`](ResearchMap2026.md).
Item §5.1 below (pushing the local `WeierstrassLineContact.lean` PR) was still pending when this
file was first committed; 截至 `2026-12-22T15:25Z` the branch `agent/line-contact-vanishing` and
PR #25 now exist, but PR #25's head run `51093077834` concluded `failure`, so nothing from that
line is merged — 以 PR 页为准.
**Purpose:** contract the four existing research threads of `birkar-2612-25799-problem6`
into one framework that links them theorem-by-theorem, then turn that framework into a
paper aimed at a Q4 (四区) journal.

---

## 1. The four existing threads (source: `docs/ExternalLean4LookupReport2026.md` lines 20–32)

1. **Birkar Problem (6)** — functorial divisor rules and moduli of polarised varieties:
   `Core/NumericalData`, `Core/DivisorRule`, `Rules/CokernelAndMinors` (`Fitt_0`),
   `Rules/SmithNormalForm`, `Rules/PrincipalPartsAndForms` (jets, §6.10 snake lemma),
   `Rules/CartierZeroRule`, `Rules/RuleComparisonAndHigherDiag`, `Problem6Instance`;
   plus the `d = 1` origin-fixed / origin-free flex modules added in PRs #6–#16, #23.
2. **Usage B (arithmetic tensor geometry)** — `TensorGeometry/PlacedTensorPrice`,
   `MatrixAndHeightProof`, `PlacedTensor3D`, `Rules/FunctionFieldHeight`,
   `UsageB/AdelicBoundsAndThresholds`, `ExamplesAndSmithBridge`, `UnifiedPipeline`,
   `CurveFamilyAndTensorExamples`.
3. **Alpöge bridge layer** — `UsageB/AlpogeVerifiedBridges` (`TensorRestriction`,
   `VojtaInequalitySample`, `BMYCurveSample`, `ManyTermAbcSample`), currently explicit
   hypothesis shapes derived from `AndrewVSutherland/alpoge-anon-claude`.
4. **String theory / F-theory / CY3 / log pairs and blow-ups** —
   `StringTheory/Weierstrass7Brane`, `WeierstrassHigherDim`, `WeierstrassFlex*`,
   `Cy3LctSharp`, `Cy3SingularLocus`, `Cy3WeightedBlowupLct`, `BlowupLogDiscrepancy`,
   `BridgelandAndFourierMukai`, `Vendor/LogPairs`, `Vendor/AffineLogThresholds`.

Recent additions that belong inside the same framework: ported `openai/math`
`LocalMultiplier` (PR #17), `Seesaw` 20-module closure (PR #20),
`IdealCoefficientBaseChange` 11-module closure (PR #22), and the origin-free `R₂(L)` flex
realization.

---

## 2. Contraction: a three-layer dictionary

The four threads collapse into three layers plus one model/sharpness layer.

### Layer A — Algebraic/geometric rule layer (thread 1)

A *divisor datum* is a finite presentation `Φ : O_X^m → O_X^n` of a coherent sheaf `ℱ`
canonically associated to `(X, A)` (or to `(X/S, B, A)`). It assigns the canonical ideal
`Fitt_0(coker Φ) = maxMinorIdeal Φ` and, where this ideal is principal/invertible, an
effective divisor `D_Φ`.

Proved dictionary entries already on `main`:
- `maxMinorIdeal_map` (strict base change of the `Fitt_0` ideal under every ring map),
  `maxMinorIdeal_square` (square-presentation reduction), `maxMinorIdeal_eq_of_compat`
  (`GL`- and unit-invariance);
- `exampleNonSquare = [X₀, X₁]`: divisorial part fails base change under `X₁ ↦ 0`
  — the exact genericity/flatness/singularity condition needed in Problem (6);
- intrinsic Smith factors over any PID (`Submodule.exists_smith_normal_form_of_rank_eq`),
  `maxMinorIdeal = ⟨∏ a_i⟩`, and `(∏ a_i) ∣ det(T.submatrix id f)`;
- jet presentation: `P_X^m(ℒ)` evaluation, `r_{d,m} = binom(d+m, d)`,
  `c_{d,m} = binom(d+m, d+1)`, `r + c = r_{d+1,m}`, `jetTargetData`,
  `jet_reconstruct_polarisation` (`R_m(D) = r_{d,m} D`), §6.10 snake lemma
  (`evalBundle_ker_equiv`, `evalBundle_coker_equiv`,
  `evalBundle_coker_length_eq`);
- functorial packaging: `FunctorialDivisorRule` (`assign`, `smmObj`,
  `assign_baseChange`, `toNatTrans : F ⟶ S_{Ξ'}`), numerical target data
  `NumericalData`, `targetVolumePoly`, `lc_sum_rule_interval`,
  `reconstruction_criterion`, `slc_threshold_scale_equiv`.

### Layer B — Local/global arithmetic invariant layer (thread 2)

For a local `q × n` presentation over a DVR stalk `O_{X,E}` with Smith exponents
`a_{E,1}, …, a_{E,q}` define the spectral loss

    Δ_{E,λ}(Φ) = log( q / Σ_{j=1}^q exp(-λ a_{E,j}) ).

Proved dictionary entries (already in this repo):
- first derivative at the origin:
  `Δ'_{E,0+}(Φ) = (1/q) Σ_j a_{E,j} = (1/q) ord_E(Fitt_0(coker Φ))`;
  the planar width `w` cancels;
- second derivative: `Δ''_{E,0+} = -Var(a)/w`;
- rank-drop limit `λ → ∞`: `log(q/k)`;
- tensor additivity: `diagLoss_tensor_add`;
- global simultaneous comparison over `ℤ` (order 2):
  `∑_p Δ_{p,λ}(T) ≤ λ(log ‖T‖_F - ½ log q)` (`MatrixAndHeightProof`);
- global comparison over `k[t]` at all closed points (any field `k`):
  `∑_f Δ_{f,λ}(Φ) ≤ λ H`, weighted degenerate count `∑ deg(f) ≤ qH`
  (`FunctionFieldHeight`);
- threshold consequences: `∑ mult_E(D_Φ) ≤ qh`, hence codim-1 klt for
  `B + tD_Φ`, `0 ≤ t < (1-β)/(bβ + qh)` (`birkar_klt_threshold_bound`), jet version
  `t < 1/(r_{d,m} h)` (`jet_rule_uniform_klt_threshold`), harmonic interval
  `lc_sum_rule_interval` for sums of rules.

### Layer C — Arithmetic premise layer (thread 3)

The Alpöge bridge layer supplies *exactly* comparison hypotheses of the shape used in
Layer B:
- `TensorRestriction` / `IntegralTensorRestriction` → `flexPrice_tensorRestriction_mono`;
- `VojtaInequalitySample` → `vojta_single_component_mult_bound`;
- `BMYCurveSample` → `bmyRho_le_min`, `bmyRho_large_sandwich`;
- `ManyTermAbcSample` → `manyTermAbc_to_birkar_klt_threshold`.

Thus thread 3 is not a separate topic: it is the **premise layer** that feeds Layer B.

### Layer D — Model and sharpness layer (thread 4)

Weierstrass/F-theory/Yang–Mills models supply concrete `Φ` and sharp constants:
- discriminant `5 × 5` Sylvester `Φ` with `det = Δ = 4f³+27g²`,
  `Fitt_0(coker Φ) = ⟨Δ⟩`, degree bound `deg Δ ≤ 12 H`;
- 7-brane rule `D_c = σ + c π^*Δ` with exact volume polynomial
  `D_c^d / (-K_B)^{d-1} = (12c)^d - (12c-1)^d`;
  K3 uniform klt bound `t < min(1, 1/(60c))`, sharp at `c = 1/6, t = 1/10`;
  CY3 collisions `1/132`, `1/(72m+60) → 0` refuting uniform `1/60`;
  CY4 witness `1/708 < 1/564`;
- origin-free degree-3 flex rule `R₂(ℒ)` on elliptic curves:
  2-jet Wronskian determinant `2Ψ₃`, explicit Bézout
  `(9x³+21fx+27g)P - (3x²+4f)Ψ₃ = Δ`, `Ψ₃' = 12P`,
  `IsReduced` on smooth curves, `Γ(D,⊤) ≅ Q_Z × k` rank `9`,
  8 affine flex points / maximal ideals, line residual orders `{0,1,3}` at flex and
  `{0,1,2}` at non-flex points, tangent contact order 3 vs 2;
- coefficient candidate `D_{α,β} = σ + α div(f) + β div(g)` with degree bound
  `(4p+6q)H` and slope identity `m(4α+6β) = 4p+6q`.

Sharpness and unbounded collision families show in one line why Problem (6) needs a
**height/degree bound on the source subfunctor**: the uniform klt threshold is a function
of `h`, and unbounded local multiplicity makes `h → ∞` and the threshold vanish.

---

## 3. The unified principle (the paper's core statement)

**Height–Multiplicity–Threshold Correspondence (HMTC).** Let `(X/S, B, A)` be a family of
polarised pairs with a finite presentation `Φ` of a coherent sheaf canonically attached to
`(X, A)`, such that `D_Φ := div(Fitt_0(coker Φ))` is defined by a principal/Cartier ideal
on the generic locus. Assume:

1. **(base change)** `Fitt_0(coker Φ)` commutes with base change (as an ideal always;
   as a Cartier divisor under the square/regularity condition; the non-square obstruction
   `exampleNonSquare` shows the necessity);
2. **(simultaneous comparison)** there is a height `h` with
   `∑_E Δ_{E,λ}(Φ) ≤ λ h` for all `λ > 0` — unconditional for the proved integer and
   function-field models, or supplied by a Layer-C arithmetic hypothesis;
3. **(torsion-free / reconstructibility)** the target class group/torsion condition of
   `Rules.reconstruction_criterion` holds.

Then:

- **(A) canonical divisor rule)** `D_Φ` gives a functorial assignment with numerical target
  data `(c', Γ', σ')` and hence a natural transformation `F ⟶ S_{Ξ'}`;
- **(B) local multiplicity bound)** `∑_E mult_E(D_Φ) ≤ q h`;
- **(C) singularity threshold)** `B + t D_Φ` is klt for
  `0 ≤ t < (1-β)/(bβ + qh)`; for the jet rule `R_m`, `t < 1/(r_{d,m} h)`;
  for sums of rules the harmonic interval `lc_sum_rule_interval` applies;
- **(D) sharpness and necessity)** the Weierstrass/CY models attain the bound; unbounded
  collision families show no uniform threshold exists without bounding `h` (the
  singularity-condition domain restriction of Problem (6)).

Status honesty: components (A)–(D) are **proved in the Lean model for the explicit
integer/function-field cases and under the stated Layer-C hypotheses**; the general
scheme-level geometric form remains conditional (no hidden axioms). This is the boundary
between what the paper proves and what it states as framework/conjecture.

---

## 4. Paper plan (Q4 target)

**Working title:** *Height–Multiplicity Thresholds for Canonical Divisor Rules: A Unified
Framework via Fitting Ideals, Jet Determinants and Arithmetic Tensor Geometry*.

Sections:
1. Introduction: Birkar Problem (6), the four threads, the dictionary and main theorem.
2. Polarised varieties, functorial divisor rules, numerical data `(c', Γ', σ')`,
   coarse moduli natural transformations.
3. From presentations to canonical divisors: `Fitt_0`, maximal minors, base change,
   intrinsic Smith normal form, jet divisors `R_m` and `r_{d,m}/c_{d,m}` recurrences,
   §6.10 snake lemma.
4. Arithmetic tensor-geometry loss: `Δ_{E,λ}`, derivative formulas, tensor additivity,
   global comparison over `ℤ` and `k[t]`, threshold bounds.
5. The HMTC theorem (proved cases + conditional geometric form + Alpöge premise layer).
6. Sharp Weierstrass models: discriminant, 7-brane `D_c`, K3/CY3/CY4 lct thresholds,
   `R₂(ℒ)` flex rule (9-point coset, reduced quotient, line orders `{0,1,n}`),
   coefficient `D_{α,β}`, unbounded collisions and necessity of bounding heights.
7. Lean 4 formalization: architecture, zero custom axioms, CI gate, PaperLib ledger,
   audited declaration inventory, reproducibility.
8. Conclusion, limitations, and open Problem (6) directions.

**Important limitation to state up front:** the `d = 1` flex rule `R₂(ℒ)` is a
specialization of Birkar's own jet rule `R_m`, not a construction beyond the paper's jet
construction. The novelty of the paper must be located in the **Fitting/height/threshold
dictionary, the base-change failure classification, intrinsic SNF comparison theorems, and
the explicit sharpness/obstruction examples**, not in claiming `R₂(ℒ)` as a brand-new
divisor rule. A genuinely new Problem (6) construction (beyond the jet rule) remains a
separate research target and should be stated honestly.

**Target journals (verify latest CAS/JCR quartile at submission):** formalization/computer
mathematics venues (e.g. *Formalized Mathematics*, *Journal of Formalized Reasoning*) or a
Q4 general mathematical/applied mathematics journal. No journal ranking claim is made
before checking the current year's partition.

---

## 5. Repo tidy + small leftovers execution order

1. **Remote sync / cleanup:** update `docs/NEXT.md` with PR #17/#18/#19/#20/#22/#23 and the
   new unified-framework doc; push the local `WeierstrassLineContact.lean` PR (script
   `push_line_contact.py` already patched for the docstring word check).
2. **Small finishes:** merge paper-repo Weierstrass bridge PR #12; optionally finish
   `WeightIdeals` P2 port; keep P1.2 PR #18 as the single medium open item owned by its
   subagent (CI failing; do not falsely mark done).
3. **Unify:** add this document to `main` as `docs/UnifiedFramework2026.md`; link from
   `README.md`, `NEXT.md`, roadmap.
4. **Paper:** build a `paper/` LaTeX draft with abstract/sections from this outline,
   citing exact module/theorem names and CI runs; keep an appendix with the Lean audit.

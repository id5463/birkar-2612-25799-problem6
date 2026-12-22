# `birkar-2612-25799-problem6` 外部 Lean 4 形式化证明检索报告

- 来源：用户分享的 Gemini Canvas 文档（`https://share.gemini.google/Y6vzuY0dFNgw` → `https://gemini.google.com/share/6c1381db79b36094a04cfcd6646a0727`），于 2026-12-21 保存入库。
- 基准日期（原文标注）：2026-12-22
- 目标仓库：`id5463/birkar-2612-25799-problem6`（提交 `1321751`，Lean `v4.34.1` / Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`）

> **诚实性核验注记（2026-12-21 `gh api` 实测）**：
> 以下路径均为**外部检索线索**（这些仓库目前均**不是**本仓库 Lake 依赖）。我们在入库前用 `gh api` 实测确认了以下 P0/P1 核心路径存在：
> - `openai/math`：`lean/OAI/AlgebraicGeometry/{Blowup (11), CartierSections (22), LogKodaira (17), Resolution (10), Seshadri/Blowup (34), HilbertScheme/Presentations/Affine (37), Divisors/LineBundles/Affine (39)}`, `Stability/NumericalWalls.lean` (24928B), `Price/Geometry/Width.lean` (3977B) — **存在**；`lean/docs/034.md` — **404**（符合原文“暂无独立 Lean 文件”）；`preprints/` 中 `Uniform-indices-for-semi-log-canonical-log-Calabi-Yau-pairs-October-5-2026`、`Arithmetic-Stein-degree-bounds-for-log-Calabi-Yau-pairs-September-25-2026`、`Relative-denominators-and-effective-systems-for-log-Calabi-Yau-fibrations-September-27-2026`、`Fujitas-freeness-conjecture-September-23-2026`、`A-Gepner-stability-condition-on-every-smooth-quintic-threefold-September-24-2026` — **存在**。
> - `AndrewVSutherland/alpoge-anon-claude`：`further/statements/ResolutionOfSingularities.lean` (8893B)、`projects/01-torsion-lang-silverman-shafarevich/src/R/BlowupsOfSchemes/EmbeddedResolution/HironakaTheorem.lean` (6023B，文件本身无 `sorry`/`admit`/`axiom`)、`.../BlowupSequences/AffineBlowupCartier.lean` (5923B)、`further/statements/SIntegralPointsCount.lean` (1193B) — **存在**。
> - `leanprover-community/riemann-hypothesis`：`src/New/Reduction/Lattices/TwistedLattice.lean` (30031B) — **存在**。
> - **尚未核实**：`HironakaTheorem.lean` 的**传递依赖闭包与完整 `#print axioms`**、`lake comparator` 等价性，以及下方未逐一 `gh api` 抽查的其余子路径与论文细节（引用前须按 [`docs/LookupBeforeWrite.md`](LookupBeforeWrite.md) 先 sparse-checkout 核验）。

---

## 一、仓库研究需求画像

根据 `README.md`、`Audit.lean`、`BirkarProblem6.lean` 与 `ExternalCitations.lean`，工作把四条主线接在一起，并存在若干仍停留在假设/抽象层、可被外部 scheme 级 Lean 证明直接补强的环节：

1. Birkar `arXiv:2612.25799` Problem (6)（函子除子规则与极化簇模空间）：
   - `Core/NumericalData.lean`、`Core/DivisorRule.lean`
   - `Rules/CokernelAndMinors.lean`（`Fitt_0(coker Φ)`）、`Rules/SmithNormalForm.lean`、`Rules/PrincipalPartsAndForms.lean`（jet 丛与 §6.10 蛇引理）、`Rules/CartierZeroRule.lean`、`Rules/RuleComparisonAndHigherDiag.lean`（Hilbert 插值、VHS 证书、公共细化）
   - `Problem6Instance.lean`
2. Usage B：算术张量几何与高度/重数界：
   - `TensorGeometry/PlacedTensorPrice.lean`、`MatrixAndHeightProof.lean`、`PlacedTensor3D.lean`
   - `Rules/FunctionFieldHeight.lean`
   - `UsageB/AdelicBoundsAndThresholds.lean`、`ExamplesAndSmithBridge.lean`、`UnifiedPipeline.lean`、`CurveFamilyAndTensorExamples.lean`
3. Alpöge 桥接层（当前仅镜像为显式结构假设，未接入真实证明）：
   - `UsageB/AlpogeVerifiedBridges.lean`（`TensorRestriction`、`VojtaInequalitySample`、`BMYCurveSample`、`ManyTermAbcSample`）
4. 弦论 / F-theory / CY3 / 对数偶与爆破：
   - `StringTheory/Weierstrass7Brane.lean`、`WeierstrassHigherDim.lean`、`WeierstrassProjective.lean`、`Cy3LctSharp.lean`、`Cy3SingularLocus.lean`、`BlowupLogDiscrepancy.lean`、`BridgelandAndFourierMukai.lean`
   - `Vendor/LogPairs.lean`、`Vendor/AffineLogThresholds.lean`、`Vendor/LogPairsWitness.lean`

## 二、三大仓库组总览对照

| 仓库 | 与本仓库 Toolchain 兼容度 | 相关度 | 一句话结论 |
| --- | --- | --- | --- |
| `openai/math` | 完全一致（`v4.34.1` / `d13f23b7`） | 极高 | 除已引用的 `ColdPrice` 外，`lean/OAI/AlgebraicGeometry/` 含 scheme 级爆破、Cartier 截面、除子、Hilbert 概形、相交理论、奇点消解、Seshadri 常数、行列式簇；`preprints/` 含 slc CY、Birkar Stein-degree、CY3 Bridgeland 与四维 MMP 预印本。 |
| `AndrewVSutherland/alpoge-anon-claude` | 完全一致（`v4.34.1` / `d13f23b7`） | 极高 | 最大新发现：含特征零强奇点消解（Hironaka 定理）与 scheme 级爆破序列/SNC 边界证明；另有极小缩放 Weierstrass 曲线与张量赋值度量 `Q/` 模块。 |
| `leanprover-community/riemann-hypothesis` | 较新社区整理版 | 中高 | 基础设施含扭曲格/Gram 行列式乘积公式（Bost 斜率）、初等因子与根引理、Weierstrass 形式群律及 Hodge 上同调/Gysin/Grothendieck 符号。 |
| `manolesc/ExoticFourSphere` | 独立项目 | 无直接交集 | 四维光滑庞加莱猜想反例（单极子方程与微分拓扑）。 |
| `anthropics/formal-math` | 部分一致（`lattices/`、`isp-hilbert-spaces/` 为 `v4.34.1`） | 无直接交集 | 6 个项目均为解析数论、计算复杂度、格密码量子算法和泛函分析。 |

## 三、OpenAI (`openai/math`) 候选文件清单

### 1. 算术张量几何与 Price
- `lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Global.lean` — `ColdPrice.exists_pf`（已引用）
- `Price/Defs.lean`、`Price/Soft.lean`、`Price/TensorHeight.lean`、`Price/ProductFormula.lean`
- `Price/Geometry/Width.lean`（已 `gh api` 核实存在）
- `Price/Joint/Exterior.lean`、`Price/Joint/Convex.lean`
- `Price/BlockRestrictions.lean`、`Price/Restrict.lean`
- `Price/Height/Arithmetic.lean`、`Price/Height/ArchOnly.lean`

### 2. Scheme 级爆破、奇点消解与 Seshadri 常数
- `lean/OAI/AlgebraicGeometry/Blowup/`（已 `gh api` 核实目录，11 文件）：`ReesAlgebra.lean`、`ReesAtlas.lean`、`ReesModel.lean`、`Charts.lean`、`Gluing.lean`、`Existence.lean`、`LocalRings.lean`、`UniversalProperty.lean`、`AffineLift.lean`、`Lifting.lean`
- `lean/OAI/AlgebraicGeometry/Resolution/`（已核实，10 文件）：`Arcs/JetCancellation.lean`、`Arcs/CartierFrame.lean`、`Arcs/Plucker.lean`、`Atlas/BlowupStalk.lean`、`Atlas/CenterDescent.lean`、`Atlas/FunctionField.lean`
- `lean/OAI/AlgebraicGeometry/Seshadri/Blowup/`（已核实，34 文件）：`BoundaryNef.lean`、`EventualExceptionalAmple.lean`、`ExceptionalIdeal.lean`、`BlowupIntersection.lean`、`BlowupIntersectionGrowth.lean`、`BlowupProper.lean`、`Analytic/CoordinateJets.lean`、`Analytic/EtaleJetCharts.lean`

### 3. Cartier 截面、除子、Hilbert 概形与行列式簇
- `lean/OAI/AlgebraicGeometry/CartierSections/`（已核实，22 文件）：`RegularJets.lean`、`IsolatedJets.lean`、`InfinitesimalCharts.lean`、`WeightIdeals.lean`、`Weights.lean`、`InitialExponents.lean`、`LocalMultiplier.lean`、`FormalValuation.lean`、`ExpansionValuation.lean`、`ValuationBounds.lean`
- `lean/OAI/AlgebraicGeometry/Divisors/LineBundles/Affine/`（已核实，39 文件）：`CartierIntersection.lean`、`Divisor.lean`、`LocalDivisor.lean`、`NormDivisor.lean`、`Specialization.lean`、`SpecializationGrading.lean`、`SpecialFiberPrincipalKernel.lean`、`OpenBaseChangeChow.lean`、`ProjectiveCompactificationChowEquiv.lean`
- `lean/OAI/AlgebraicGeometry/HilbertScheme/Presentations/Affine/`（已核实，37 文件）：`MatrixClassifyingEquations.lean`、`ChartMatrixRecovery.lean`、`IdealCoefficientBaseChange.lean`、`NormalizedMatrixPoints.lean`、`ClosedFiberFlatness.lean`、`DegreeFlatness.lean`、`GrassmannianRepresentation.lean`
- `lean/OAI/AlgebraicGeometry/IntersectionTheory/ProjectionFormula/Affine/`：`DivisorDimension.lean`、`DivisorNorm.lean`、`FiberDegree.lean`、`PrincipalBaseChange.lean`、`PrincipalComponentSum.lean`、`PrincipalOrder.lean`
- `lean/OAI/Algebra/Determinantal/`：`AdjugateNormalForm.lean`、`DeterminantFields.lean`、`FiberDimension.lean`、`KernelCharts.lean`、`BranchConductor.lean`、`ConductorBounds.lean`、`Normalization.lean`
- `lean/OAI/Algebra/Divisor/Normalization.lean`、`RationalRecovery.lean`

### 4. Log Kodaira、Hodge 猜想与稳定性
- `lean/OAI/AlgebraicGeometry/LogKodaira/`（已核实，17 文件）：`Adjunction.lean`、`BaseChange.lean`、`Blowup.lean`、`BoundaryPullback.lean`、`RelativeCanonical.lean`、`LocalCanonical.lean`、`FiberNegative.lean`
- `lean/OAI/AlgebraicGeometry/Stability/NumericalWalls.lean`（已核实，24928B）
- `lean/ComparatorChallenges/HodgeConjectureCMAbelianVarieties/`：`Hodge/Filtration.lean`、`Cycle/FundamentalClass.lean`、`Cohomology/WithSupport.lean`

### 5. `openai/math/preprints/` 相关预印本（暂无独立 Lean 文件）
- `Uniform-indices-for-semi-log-canonical-log-Calabi-Yau-pairs-October-5-2026`（已核实）
- `Arithmetic-Stein-degree-bounds-for-log-Calabi-Yau-pairs-September-25-2026`（已核实）
- `Relative-denominators-and-effective-systems-for-log-Calabi-Yau-fibrations-September-27-2026`（已核实）
- `Fujitas-freeness-conjecture-September-23-2026`（已核实）
- `A-Gepner-stability-condition-on-every-smooth-quintic-threefold-September-24-2026`（已核实）
- 报告另提及 `#037`（ODP 体积隙）、`#056`（四维 glc MMP 终止）（待后续在 `preprints/` 中逐一核对目录名）

## 四、Alpöge 相关仓库候选文件清单

### 1. `AndrewVSutherland/alpoge-anon-claude`（`v4.34.1` / `d13f23b7`）
- **特征零强奇点消解（Hironaka）与爆破序列**：
  - `further/statements/ResolutionOfSingularities.lean`（已核实，8893B）
  - `projects/01-torsion-lang-silverman-shafarevich/src/R/BlowupsOfSchemes/EmbeddedResolution/HironakaTheorem.lean`（已核实，6023B，文件本身无 `sorry`/`admit`/`axiom`，传递公理待审计）
  - 同目录：`FunctorialPrincipalization.lean`、`SingularPreimageBoundary.lean`、`StrictNormalCrossingsOpenImmersion.lean`、`StrictTransformSmoothness.lean`
  - `.../BlowupSequences/AffineBlowupCartier.lean`（已核实，5923B）、`AffineBlowupProper.lean`、`BlowupFlatBaseChange.lean`、`AmbientBlowupFlatBaseChange.lean`
- **Weierstrass 极小缩放与除子**：
  - `further/statements/SIntegralPointsCount.lean`（已核实，1193B）
  - `further/statements/IntegralPointsCount.lean`、`EllipticPrimitiveDivisors.lean`
- **张量赋值度量**：
  - `projects/06-vojta/src/Q/WittVectorsAndTensors/TensorValuationMetrics/`（`Val.lean`、`ValuationLeOne.lean`、`ValuationSubringCondition.lean`、`SumLeIsNonarchimedean.lean`、`Cone.lean`、`SubmoduleCompletion.lean`、`Module.lean`）
- **阿贝尔簇周期数据**：
  - `further/statements/AbelianVarietyPeriodData.lean`、`AbelianVarietyEndomorphismRings.lean`

### 2. `leanprover-community/riemann-hypothesis`
- `src/New/Reduction/Lattices/TwistedLattice.lean`（已核实，30031B）、`Heights.lean`、`Colength.lean`
- `src/New/UpperBound/ElementaryDivisors/{ElementaryDivisorTheorem,RootLemma,DefectCount}.lean`
- `src/Lib/CM/Integrality/{LogTheta,IntegralSections,Doubling}.lean`
- `src/Lib/Cohomology/Hodge/{FixedPointFormula,GrothendieckSymbol}.lean`

### 3. 无直接交集仓库
- `manolesc/ExoticFourSphere`（四维光滑庞加莱猜想 / Seiberg–Witten）
- `anthropics/formal-math`（`zeta23/`, `3sum-apsp/`, `eth/`, `vp-vnp/`, `lattices/`, `isp-hilbert-spaces/`）

## 五、后续对接优先级

- **P0**：审计 `alpoge-anon-claude` 的 `ResolutionOfSingularities.lean` + `HironakaTheorem.lean` 传递依赖与 `#print axioms`；sparse-checkout 精读 `openai/math` 的 `Blowup/`、`CartierSections/`、`HilbertScheme/Presentations/Affine/`、`Divisors/LineBundles/Affine/`、`Price/Geometry/Width.lean`、`Price/Joint/Exterior.lean`。
- **P1**：`openai/math` 的 `LogKodaira/`、`Seshadri/Blowup/`、`Algebra/Determinantal/`、`Stability/NumericalWalls.lean`；`alpoge-anon-claude` 的 `AffineBlowupCartier.lean`、`BlowupFlatBaseChange.lean`、`SIntegralPointsCount.lean`。
- **P2**：`riemann-hypothesis` 的 `TwistedLattice.lean`、`Heights.lean`、`ElementaryDivisorTheorem.lean`；`openai/math/preprints/` 中 `#034` / `#037` / `#055` / `#056`。

---

## 六、2026-12-22 增补实测：`TauCetiProject/TauCeti`、`AxiomMath/MMP`、`Aglib` 与 `openai/math`（`git ls-tree` / `git show`）

在准备继续写“泛族 `Spec (ℤ[1/3][f, g])` 射影 Hessian–flex / 3-division 除子”前，按 [`docs/LookupBeforeWrite.md`](LookupBeforeWrite.md) 全量索引了以下仓库，**确认多项拟形式化内容已存在，须避免重复造轮子**：

### 1. `TauCetiProject/TauCeti`（commit `98f1a4b6`，Apache-2.0，79,716 文件，工具链 **`v4.38.0-rc2`**，非本仓库 `v4.34.1` Lake 依赖）
- `TauCeti/AlgebraicGeometry/EllipticCurve/Scheme/Geom/Torsion.lean`：`EllipticCurveGeom.torsion E n`（`[n]⁻¹[0]`，闭浸入、proper、局部有限呈现、任意基变换 `isPullback_torsionMap`）。
- `TauCeti/AlgebraicGeometry/EllipticCurve/Scheme/Geom/MulBy/Rank.lean` + `Torsion/Tower.lean`：任意基概形上椭圆曲线 `E[n]` 有限局部自由、秩 `n²`（故 `E[3]` 秩为 `9`）。
- `TauCeti/AlgebraicGeometry/EllipticCurve/Scheme/Geom/Torsion/Etale/Basic.lean`：`n` 在剩余域可逆时 `E[n]` étale（Katz–Mazur 2.3.1）。
- `TauCeti/AlgebraicGeometry/EllipticCurve/Scheme/MulBy/ThreeTorsion.lean`：任意交换环 `R`（可非约化）上对 `[W.IsElliptic]` 证明 `[x : y : 1]` 满足 `3P = 0 ↔ Ψ₃(x) = 0`。
- `TauCeti/AlgebraicGeometry/EllipticCurve/Scheme/Geom/LevelThreeNormalForm.lean`：`Spec ℤ[1/3, ζ₃][μ, 1/(μ³-1)]` 上的泛 level-3 范式 `Y² + 3μXY + (μ³-1)Y = X³` 精细模空间。
- `TauCeti/AlgebraicGeometry/EllipticCurve/Scheme/Divisor/Basic.lean`：`[0]` 与 `n[0]` 为相对有效 Cartier 除子且与任意基变换相容，`3[0] = (Z = 0)`。
- `TauCeti/AlgebraicGeometry/EllipticCurve/DivisionPolynomial/Universal.lean`：泛 Weierstrass 曲线及 `ψ₂, Ψ₃, ψₙ, φₙ, ωₙ` 基变换。
- `TauCeti/AlgebraicGeometry/EffectiveCartierDivisor/Functor/Basic.lean` + `Degree/Universal.lean`：`Div_{X/S}` 函子及被表示度 `d` 函子的泛有限平坦 Cartier 除子。
- `TauCeti/AlgebraicGeometry/EffectiveCartierDivisor/DivisorialPart.lean`：局部唯一分解 Noetherian 概形上理想层的除子部分 `I = D · J`、`codim V(J) ≥ 2`（Stacks 0BIB）。
- `TauCeti/AlgebraicGeometry/Modules/FittingIdeal/Pullback.lean`：有限型拟凝聚模 Fitting 理想层的拉回兼容性。
- `TauCeti/AlgebraicGeometry/PicardFunctor/Abel/GenusOne.lean`：亏格 ≤ 1 光滑适当几何连通曲线上度 1 线丛的 Abel–Jacobi 映射。

### 2. `kangxyz/aglib`（commit `4f65be4e`，**已是本仓库 `v4.34.1` Lake 依赖**）
- `Aglib/AlgebraicGeometry/EllipticCurve/Weierstrass/BaseChange.lean`：`coefficientBaseChange_isPullback`（任意环同态的射影 Weierstrass 曲线基变换）。
- `Aglib/AlgebraicGeometry/EllipticCurve/Weierstrass/InfinityChart.lean` + `Projective.lean`：`structureMap_flat`、`structureMap_proper`（任意交换环，含奇异纤维）。
- `Aglib/AlgebraicGeometry/EllipticCurve/Weierstrass/Geometry.lean`：`structureMap_geometricallyIntegral`（域上任意方程，含奇异）。
- `Aglib/AlgebraicGeometry/EffectiveCartierDivisor/Relative/BaseChange.lean`：`isRelativeEffectiveCartier_iff_of_isPullback`（任意基变换判据）。
- `Aglib/AlgebraicGeometry/EffectiveCartierDivisor/Relative/ZeroScheme.lean`：`isRelativeEffectiveCartier_zeroInclusion_of_geometricallyIntegral`（Kleiman Thm 3.13）。
- `Aglib/AlgebraicGeometry/Curves/Picard/*`（`DivisorClass`、`DivisorSheaf`、`EffectiveClass`、`KummerExactness`、`NormDegree`）及 `Aglib/Algebra/Homology/DerivedCategory/RightDerivedFunctorPlus/BaseChange/*`。

### 3. `openai/math`（commit `25d68c07`，`v4.34.1` 同工具链，非 Lake 依赖）
- **`Scheme.{u}` 宇宙多态（优先移植）**：
  - `lean/OAI/AlgebraicGeometry/HilbertScheme/Presentations/Affine/IdealCoefficientBaseChange.lean`（平坦源上仿射基变换下的系数理想）；
  - `lean/OAI/AlgebraicGeometry/Quotients/FiniteDescent/Seesaw.lean`（`trivial` 下降步骤）；
  - `lean/OAI/AlgebraicGeometry/CartierSections/{LocalMultiplier,WeightIdeals}.lean`。
- **`Scheme.{0}`（移植时需升宇宙或封装）**：
  - `lean/OAI/AlgebraicGeometry/Divisors/LineBundles/Relative/CartierBaseChange.lean`（`relativeCartier_regularPrincipalImageIdeals_baseChange`）、`CartierDegreeBaseChange.lean`。
- 其余相关模块：`lean/OAI/AlgebraicGeometry/LogKodaira/{Adjunction,BaseChange,Blowup,BoundaryPullback,RelativeCanonical,...}.lean`、`lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Level/GroupDivisionOverBase.lean`。
- `#066`（`CartierChartCompactnessSupport.lean`）仅证单卡紧致性；`#039`（`MaximalSeshadriConstants.lean`）中 `r₀(S, L)` 依赖 `(S, L)` 且非显式。

### 4. `AxiomMath/MMP`（commit `53e5ba1a`，`v4.36.0`，非 Lake 依赖）
- 完整极小模型纲领相关模块（`MMP/AlgebraicGeometry/MMP/*`、`Chow/*`、`Bertini/*`、`Analytic/CartierDivisorDictionary.lean`）。
- 与曲线/slc/相对 Cartier 直接相关：`MMP/AlgebraicGeometry/MMP/Abundance/Curve/SlcPrescribedSections.lean`、`Singularities/Slc/NormalizationConductorFormula.lean`、`Positivity/Kleiman/RelativeCartier.lean`、`Intersection/Surface/RiemannRochHodgeIndex.lean`。

### 5. 经全量检索后**确认仍未被上述仓库覆盖**的真正空白
1. **奇异纤维（`Δ = 0`，不要求 `[W.IsElliptic]`）上的射影 Hessian–flex 除子**：`TauCeti` 的 `ThreeTorsion` / `E[3]` 均要求光滑椭圆曲线，且无 Hessian 三次式 `3XY² + 3fX²Z + 9gXZ² - f²Z³`。本仓库 `WeierstrassFlexProjective.lean` 已完成域 `k`（`3 ≠ 0`，含 `Δ = 0`、`char k = 2`）；升级至 `Spec (ℤ[1/3][f, g])` 泛族应直接复用 Aglib 的 `BaseChange` + `ZeroScheme` + `structureMap_flat` 装配。
2. **Birkar `arXiv:2612.25799` Problem (6) 函子除子规则 × 算术张量几何（Usage B）**：上述外部仓库中零命中。

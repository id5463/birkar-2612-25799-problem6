# Birkar `arXiv:2612.25799` Problem (6) 总纲：弦论 × 算术张量几何

> **⚠️ 事实源提醒（请先读这里）**
> 本 `README.md` 下方正文以及 `docs/` 中的手写 Markdown 文档包含**已过期的快照数字**（如基线 PR #76、文件数、声明数与部分进度描述）。
> 请以以下**代码事实源**为准：
> - **文件结构、模块统计、`Props/` 覆盖、`Vendor/OAI` 实际可达性、禁用词扫描**：[`docs/FILE_MAP.md`](docs/FILE_MAP.md)（运行 `python3 scripts/repo_audit.py --write` 自动生成、`--check` 校验）
> - **实际已形式化的命题与边界**：`BirkarProblem6/**/*.lean` 源码与 [`Audit.lean`](Audit.lean)
> - **构建与公理审计结果**：GitHub Actions `Lean Action CI` 最新运行输出

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

> **下方为历史总纲文本（保留作参考，未随每次 PR 自动更新）。**
> **论文稿（37 页 XeLaTeX，同步自 `birkar-problem6-paper` 本地提交 `d1df5dd`）**：[`paper30/main.pdf`](paper30/main.pdf) · [`paper30/main.tex`](paper30/main.tex) · [`paper30/refs.tex`](paper30/refs.tex) · 编译说明见 [`paper30/README.md`](paper30/README.md)。
> 早期 `AGENTS.md` 与旧 `docs/*.md` 历史文本永久保留在 git 提交 `841f34bc8325bbb6c15335eea826182e66f8b03a` / `9ed1ff743b0310a3ab70dae5d643d2fe77b3567b`；阶段性复核记录见 [`docs/FTheoryEllipticRuleAndLctAudit.md`](docs/FTheoryEllipticRuleAndLctAudit.md)。
> 原创代码采用 **Apache-2.0 (`Apache-2.0`)**（见 [`LICENSE`](LICENSE) 与 [`NOTICE`](NOTICE)）；引入与移植的第三方代码保留各自 **Apache-2.0** 版权与许可（见 [`LICENSES/Apache-2.0.txt`](LICENSES/Apache-2.0.txt)）。

- **当前 `main` 基线**：[`1e6c2f07`](https://github.com/id5463/birkar-2612-25799-problem6/commit/1e6c2f0743fe8e3512b9ff221b421c24378977bf)（PR #27–#76 已合并；早期 `d = 1` PR #18 已关闭）
- **工具链**：`leanprover/lean4:v4.34.1` / Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` / 唯一 Lake 依赖 `kangxyz/aglib`（`4f65be4eafa8964bd1f7a83682e99aa8165bd418`，CI 接入官方预编译原生缓存，全量构建约 `2.5–6 min`）
- **验证状态**：PR #76 CI run [`51925345631`](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/51925345631) 通过（`10479` jobs，`5m 46s`）：
  - `OK: Scanned 395 Lean files; zero sorry/admit/axiom/implemented_by/extern in code.`
  - `OK: Audited 1708 declarations (51 axiom-free, 1657 using only subsets of ['Classical.choice', 'Quot.sound', 'propext']).`
- **代码规模**（2027-01 vendor trim 之后）：**453** 个 `.lean` 文件（根目录 `BirkarProblem6.lean` + `Audit.lean` + `BirkarProblem6/` 下 451 个模块），共 **186,074** 行；其中 **`Vendor/OAI/NumberTheory/`** 为 `openai/math` `ERH/Price` 及其 `Angular/`、`Pressure/PL/`、`Transcendence/` 依赖，共 **259** 个纯 Mathlib 文件（78,176 行，Apache-2.0；本 trim 删掉 6 个无人 import、无人引用的文件，见 [`NOTICE`](NOTICE) 与 §4）。

---

## 1. 靶子：Problem (6) 原文硬定义与零降级红线

目标来源：Caucher Birkar, *Functorial divisor rules and moduli of polarised varieties*, `arXiv:2612.25799v1`（2026-12-16，v1 预印本，80 页）。

**§1 Problem (6)（Further divisor rules）**：寻找**新的几何构造**，典范地给极化簇 $(X, A)$（或对 $(X, B), A$）指派有效除子，超越原文已做的 jet evaluation / principal parts / Wronskian 构造。

**§3.1 函子除子规则契约**：在约化局部 Noether 底概形 $S, T$（特征 $0$）上，规则 $D_{\mathfrak{R}}(X/S, B, A) = c' N_{\mathfrak{R}} \ge 0$ 须满足：(1) **目标归属**（相对 Mumford 除子、局稳、几何纤维 `slc`、体积落入有限集与目标多项式）；(2) **同构不变**；(3) **任意基变换严格兼容**（divisorial pullback）。

**核心主线（$\Delta = 4f^3 + 27g^2$ 三对象“前等后松”链条）**：① 几何判别除子 $\pi^*\Delta$ **≡** ② Sylvester 呈现余核 $\operatorname{Fitt}_0(\operatorname{coker}\Phi)=(\Delta)$（严格相等，精确给出 $A(w)/w(\Delta)$，参数乘 $c$ 时除以 $c$ 且受零截面 $t<1$ 限制）；② **⇒** ③ 算术张量高度比较（抽象 $q=1$ `PriceInput` 上锐紧，在 $q=5$ Sylvester 矩阵上严格单向：精确 `2/5` 松弛、整盒渐近 `5/3` 松弛，且受余维 1 盲区 No-Go 约束）。

**零降级红线**：不把 $d = 1$ 曲线特例包装成新规则；不把余维 1 必要条件冒充完整 `klt`/`lc`/`slc`；不把模空间底 $S$ 上的除子冒充纤维 $X$ 上的除子；不在未明示子函子限制的前提下把带标记对象 $(\pi, \sigma)$ 冒充无标记 $(X, A)$；严格区分受限量词 A3 与字面量词 A3。

**核心认知立场**：`arXiv:2612.25799v1` 本身是 v1 预印本，本仓库对所有外部工作执行统一技术标准——只看**命题陈述是否精确匹配真实数学对象**与**Lean 依赖是否仅用标准公理**。

---

## 2. 两大主攻引擎的最新已审计成果（PR #54–#76）

### 引擎 A：弦论（$d \ge 2$ Weierstrass 椭圆 Calabi–Yau，$D_c = \sigma + c\,\pi^*\Delta$，$c > 1/12$）
- **规则、公理与相对除子**：[`Rules/`](BirkarProblem6/Rules) + [`StringTheory/Weierstrass7Brane.lean`](BirkarProblem6/StringTheory/Weierstrass7Brane.lean) + [`StringTheory/WeierstrassRelativeStructure.lean`](BirkarProblem6/StringTheory/WeierstrassRelativeStructure.lean)（PR #69）：规则链与四条无输入规则、两个 Aglib 输入消去、无平坦性假设的相对除子和定理、幂组件及 `3σ ~ π*L` / 相对伴随等结构恒等式。
- **族层 `minOpens46`、字面量词 A3 与逐纤维 `slc`（PR #76）**：[`Rules/WeierstrassFamilySlcAndLiteralA3.lean`](BirkarProblem6/Rules/WeierstrassFamilySlcAndLiteralA3.lean)（2,789 行，73 条审计声明）：通过 Aglib 射影空间真性消去 `IsClosedMap`（`projSpaceOver_isProper`、`isOpen_minimalProj_over_base`），用无特征限制的多元 Hasse 导数构造 `minOpens46`（`minOpens46_preimage_eq`、`minOpens46_s4_t6_eq_top`），证出 $I_0 \cup I_1$ 开轨迹 `D(f) ∪ D(g) ⊆ Spec ℤ[1/6][f, g]` 与 `minOpens46` 相等（`weierstrassSmoothOrNodalOpens16_eq_minOpens46`），并在该开子基上无条件证出字面量词 A3（`literal_a3_on_smooth_min_locus`、`weierstrassSmoothOrNodalRuleNoInput_toNatTrans`）与逐纤维 `slc`（`isFiberSLC_smoothOrNodal`、`smooth_locus_ampleness_and_stability`、`nodal_I1_ampleness_and_stability`）。
- **移植底座**：[`Ports/Adjunction.lean`](BirkarProblem6/Ports/Adjunction.lean)、[`Ports/Intersection.lean`](BirkarProblem6/Ports/Intersection.lean)、[`Ports/Kodaira.lean`](BirkarProblem6/Ports/Kodaira.lean)（PR #62，真 Zariski 层上同调上的 $\mathbb{P}^n$ Kodaira 消失与 Serre 对偶；来源 `AxiomMath/MMP`，Apache-2.0）。
- **去标记（唯一性）与真概形层三重模型（PR #76）**：
  - [`StringTheory/WeierstrassDemarkingCore.lean`](BirkarProblem6/StringTheory/WeierstrassDemarkingCore.lean)、[`WeierstrassDemarkingGen.lean`](BirkarProblem6/StringTheory/WeierstrassDemarkingGen.lean)（PR #55）、[`WeierstrassDemarkingDischarge2.lean`](BirkarProblem6/StringTheory/WeierstrassDemarkingDischarge2.lean)（PR #67）：25 条条件化简至极小核心 22 条（3 条已证可推，22 条极小性证书），其中 13 条在结构化族上证出，剩余 9 条纯数值条件在具体 $\mathbb{P}^2$/吹起模型上无假设证出（真概形层残余接口上这 9 条由 T1-a 降为 7 条，见下一条）。
  - [`StringTheory/WeierstrassSchemeDemarkingModel.lean`](BirkarProblem6/StringTheory/WeierstrassSchemeDemarkingModel.lean)（5,339 行，49 条审计声明）：在真概形层建成底同构于 $\mathbb{P}^2_k$ 的射影丛 $P = \mathbb{P}_{\mathbb{P}^2_k}(\mathcal{O} \oplus \mathcal{O}(2m) \oplus \mathcal{O}(3m))$ 与闭子概形 $X_{f,g} \subset P$（`p2BaseIsoProjectiveSpace`、`bundleProj`、`bundleO1GlobalEquiv` 推前 $\mathcal{O}\oplus\mathcal{O}(-2m)\oplus\mathcal{O}(-3m)$、`cechTwistGlobalEquivH0`、`weierstrassIncl_isClosedImmersion`），证出真截面 `weierstrassSigmaP2_comp_piP2`、纤维方程与无穷性（`weierstrass_fiber_infinite_and_ne_sigma`）、局部主除子 `div(v) = 3σ`（`secLocalDivV_ker_eq_sigma_ker_pow`），并给出残余接口 `WeierstrassCY3DemarkingResidual.toDemarkingCore` / `weierstrass_cy3_demarking_of_residual`。
  - [`StringTheory/WeierstrassCY3DemarkingResidual2.lean`](BirkarProblem6/StringTheory/WeierstrassCY3DemarkingResidual2.lean)（残余 20 → 9 条 `Prop` 字段、`ℤ³` 格配对模型、对角自纤维全证 `weierstrassDemarkingCoreFull`）+ [`StringTheory/WeierstrassCY3DemarkingResidual3.lean`](BirkarProblem6/StringTheory/WeierstrassCY3DemarkingResidual3.lean)（T1-a，24 条审计声明，标准公理）：把真概形层残余的 9 条开放 `Prop` 字段再降为 **7** 条。`hdeg` **不能**按 PR #87 的 hdeg-不可达定理变成定理：`residual2_hdeg_independent` 是真概形上的反例证书 —— 对角数据 `π' = π`、`σ' = σ`、`sigCls' = sigCls`、`kB' = kB`、`fibreClass = F`、`degC = 0` 配退化曲线谓词 `IsCurveB = Set.Nonempty` 时，`Residual2` 其余 8 条 `Prop` 字段全部成立而 `hdeg` 为假（在 `b' = residual3BasePt k` 处纤维像 `{b'}` 非空、`3 ≤ degC = 0` 不成立）。真正被消去的是两条**数据**字段，各换来一条 `Prop` 字段：自由数据 `degC` 由定义式 `weierstrassResidual3DegC R b' = I kB (fibreClass b')` 取代，故 `hproj` 是 `rfl`（`weierstrassResidual3_hproj`）；曲线谓词固定为 `IsCurveB := Set.Nontrivial`，故 `himage_point` 由 `hsec'` 单独证出（`weierstrassResidual3_himage_point`：`π'` 满射令纤维像非空，`¬ Set.Nontrivial` 令其为子单元素集即单元集）。新结构 `WeierstrassCY3DemarkingResidual3`（5 条数据 + **7 条开放 `Prop` 字段** `hA'`、`hsigF`、`hkBF'`、`hnef`、`hdeg`、`hsec'`、`hsecond`）给出 `toDemarkingCore`（`DemarkingCore` 的 22 条 `Prop` 字段全部填满）、`toResidual2`、降标记定理 `weierstrass_cy3_demarking_of_residual3`、`hdeg` 的等价形式 `residual3_hdeg_iff_nonCurveB`（等价于 `π` 在 `π'`-纤维上常值）、对角自模型 `weierstrassCY3DemarkingResidual3Self` / `weierstrassDemarkingCoreFull3` / `weierstrass_cy3_demarking_self3`（零开放字段），以及四条数值字段的独立性证书 `residual3_hA'_independent`、`residual3_hsigF_independent`、`residual3_hkBF'_independent`、`residual3_hnef_independent`。诚实缺口：`Residual3` 内部（`IsCurveB = Set.Nontrivial`）的 `hdeg` 独立性需要 `B = ℙ²_k` 上两个不同点，未形式化；`hsec'`/`hsecond` 的独立性亦开放。
- **阈值、余维 2 碰撞与标量判别式双向边界（PR #59–#76）**：
  - [`StringTheory/WeierstrassNumericalAlignment.lean`](BirkarProblem6/StringTheory/WeierstrassNumericalAlignment.lean)（PR #59）：10 个 Kodaira 纤维类精确 `ord Δ` / 纤维 lct / `δ-lct`（最小奇异值 $II^*$ 的 `1/60`）与 10 个光滑 del Pezzo 族 `c = 1/4` 体积。
  - [`StringTheory/Cy3CodimTwoCollision.lean`](BirkarProblem6/StringTheory/Cy3CodimTwoCollision.lean)（PR #64）：余维 2 `(4, 6)` 极小性失败、加权吹起对数差异 `1 - (72m + 60) u`、有界次数 `1/636` 与无 $m$-一致下界。
  - [`StringTheory/WeierstrassQuasiFinite.lean`](BirkarProblem6/StringTheory/WeierstrassQuasiFinite.lean)（PR #63）、[`WeierstrassReconstructibility.lean`](BirkarProblem6/StringTheory/WeierstrassReconstructibility.lean)（PR #60）：`91, 190, 703, 281` 维数计数、`b` 由相交数恢复、$f = 0$ 二对一及解耦极化反例。
  - [`StringTheory/WeierstrassScalarDiscFamily.lean`](BirkarProblem6/StringTheory/WeierstrassScalarDiscFamily.lean)（PR #71）+ [`StringTheory/ScalarDiscConverse.lean`](BirkarProblem6/StringTheory/ScalarDiscConverse.lean)（PR #76，2,269 行，14 条审计声明）：特征 $0$ 下无需 Lang–Néron 黑箱公理的导数逆方向（`scalarDisc_derivation_converse`）以及 $\mathbb{A}^m, \mathbb{P}^m, \mathbb{P}^1, \mathbb{P}^2$ 上精确 `↔` 边界（`scalarDisc_homogeneous_boundary_iff_complex`、`scalarDisc_bounded_boundary_iff_complex`、`scalarDisc_P1_boundary_iff_complex`、`scalarDisc_P2_boundary_iff_complex`）。

### 引擎 B：算术张量几何（ATG — 引入并审计 `openai/math` `ERH/Price/` + PR #75 锐紧性与盲区 No-Go）
- **纯 Mathlib 闭包（PR #70–#73，Apache-2.0）**：[`BirkarProblem6/Vendor/OAI/NumberTheory/`](BirkarProblem6/Vendor/OAI/NumberTheory) 从 `openai/math` 提交 `25d68c071b4859f800ddbe07a3d51f37830104d2`（同为 `Lean v4.34.1` 与同提交 Mathlib）逐字引入（仅重写 `import` 路径，保留 Apache-2.0 版权头）`ERH/Price/` 上游 60 个模块中的 **57** 个（连同依赖共 **259** 个文件，78,176 行；完整引入时为 60/60 与 265 文件 / 79,387 行，2027-01 trim 删掉 6 个无人 import、无人引用的文件），并在 [`Audit.lean`](Audit.lean) 直接审计上游 `Price.localProductFormula`、`ColdPrice.exists_pf`、`ColdPrice.ProductFormulaAt.exists_reduction`、`Price.Model.cold_limit`、`Price.exists_residue`、`Price.Height.heightObstruction`、`Cell.width_eq_angular` 与 `ColdPrice.cost_map_add_le`（全部保留）。
- **Weierstrass、约化、`72m+60` 与精确 `Price.arch`（PR #70–#73）**：[`ColdPriceWeierstrassBridge.lean`](BirkarProblem6/TensorGeometry/ColdPriceWeierstrassBridge.lean)、[`ColdPriceResidueBridge.lean`](BirkarProblem6/TensorGeometry/ColdPriceResidueBridge.lean)、[`Codim2WeightedPrice.lean`](BirkarProblem6/TensorGeometry/Codim2WeightedPrice.lean)、[`ColdPriceArchBridge.lean`](BirkarProblem6/TensorGeometry/ColdPriceArchBridge.lean)。
- **PR #75 深化三件套（2,772 行，81 条审计声明）**：
  - [`TensorGeometry/ATGFiveGaps.lean`](BirkarProblem6/TensorGeometry/ATGFiveGaps.lean)（994 行，33 条）：紧 `C = 1/4` 三阶 `cayleyHyperdet`（`four_mul_abs_cayleyHyperdet_le_frobSq3_sq`、`cayleyHyperdet_sharpness_diagTensor3_one`）、余维 1 盲区 No-Go（`tangentIIstar_codim1_blind_spot_no_go`、`tangentIIstar_codim1_safe_fails_codim2`、`not_uniform_codim1_priceInput_implies_codim2_lct`）、`WeakSimAdelicInput`（`weakSimAdelic_implies_uniform_codim1_threshold`、`exists_bounded_weierstrass_weakSimAdelicInput`）、Kronecker/`tmul`/`tpow` 乘性（`kronecker_sylvesterCubic_det`、`coldPrice_sylvesterCubic_kronecker_productFormula`、`coldPrice_sylvesterCubic_tmul_and_tpow`、`diagLoss_sylvester_pair_tensor_add`）。
  - [`TensorGeometry/HMTCSharpness.lean`](BirkarProblem6/TensorGeometry/HMTCSharpness.lean)（769 行，11 条）：`hmtc_threshold_sharp_iff`、`hmtc_threshold_isLUB_and_sSup`、`hmtc_lc_threshold_isGreatest`、`bad_place_bound_sharp`、`weierstrass_iiStar_sylvester_nonsharp`（`5/2` 松弛）、`weierstrass_bounded_family_diag_vs_sylvester_slack` 与 `weierstrass_sylvester_vs_disc_asymptotic_ratio`（渐近 `5/3`）。
  - [`TensorGeometry/FunctionFieldKTPrice.lean`](BirkarProblem6/TensorGeometry/FunctionFieldKTPrice.lean)（1,009 行，37 条）：任意域 `k` 上 `k[t]`/`k(t)` 全局乘积公式（`global_kT_product_formula_poly`/`_rat`/`_ratFunc`）、秩 `q` SNF 比较（`global_kT_matrix_snf_comparison`）、`deg Δ ≤ 12n`、K3 显式例 `14 + 10 = 24`（`explicit_k3_global_kT_product_formula`）、精确 `2/5` 松弛（`weierstrass_kT_presentation_slack`）与一致余维 1 阈值 `t₀ = (1-β)/(bβ+12n)`（`weierstrass_surface_uniform_codim1_threshold`）。
- **早期 HMTC 与模型模块**：[`PlacedTensorPrice.lean`](BirkarProblem6/TensorGeometry/PlacedTensorPrice.lean)、[`MatrixAndHeightProof.lean`](BirkarProblem6/TensorGeometry/MatrixAndHeightProof.lean)、[`PlacedTensor3D.lean`](BirkarProblem6/TensorGeometry/PlacedTensor3D.lean)、[`GeneralHMTCBridge.lean`](BirkarProblem6/TensorGeometry/GeneralHMTCBridge.lean)（PR #58）。

---

## 3. 诚实边界（未形式化 / 仅条件化）

1. **去标记剩余相交配对与 `hsecond`**：PR #76 已建成真概形层 `X_{f,g} ⊂ ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(2m) ⊕ 𝒪(3m))`、`𝒪_P(1)` 推前、`σ ≫ π = id`、纤维方程与 `div(v) = 3σ`；仍封装在 `WeierstrassCY3DemarkingResidual` 中的是真概形 `NS(X_{f,g})` 相交配对与 `hsecond`。
2. **高维族层局稳性**：PR #76 已在 `minOpens46` 与 `I₀ ∪ I₁` 开子基上无条件证出字面量词 A3 与逐纤维 `slc`；但 Kollár 2023 高维族局部稳定判据（`Def–Thm 4.7`）与一般族 `klt` 开性尚未接入（`AxiomMath/MMP` 亦未包含）。
3. **外部算术张量几何两条主定理**：已引入并审计 `ERH/Price/`（上游 60 个模块中的 57 个，trim 后 259 个 vendor 文件）与 PR #75 全部模块；但 `ATG` Corollary 5.9（不变 Hilbert 空间模谱泛函）与 `SimAdelic` Theorem 1.3（与张量无关的单一 Borel 概率律）仍未形式化（含原作者仓库）。
4. **一般复函数域 `Lang–Néron`**：PR #76 `ScalarDiscConverse` 已在特征 `0` 的 `𝔸^m`, `ℙ^m`, `ℙ¹`, `ℙ²` 上无黑箱证出 `Δ₀ ≠ λ h⁶ ↔` 有限纤维；其余 10 类光滑 del Pezzo 曲面与一般复函数域 `ℂ(B)` 的完整 `Lang–Néron` 定理（注意 `openai/math` 的 `FunctionFieldBSD` 仅针对有限域曲线，依赖 `Finite k` 与 `Northcott`，不适用于 `ℂ(B)`）仍未形式化。
5. **冻结支线**：`d = 1` flex / `R₂(L)` 相关模块（实为 Birkar §6.31–6.33 特例）保持冻结归档，不再作为新规则。

---

## 4. 模块统计（2027-01 vendor trim 之后：`453` 文件 / `186,074` 行 `.lean`）

| 目录 / 模块组 | 文件数 | 行数 | 定位 / 许可 |
| --- | ---: | ---: | --- |
| `Vendor/OAI/NumberTheory/` | 259 | 78,176 | `openai/math` `ERH/Price`（60 中 57 个）+ `Angular/`、`Pressure/PL/`、`Transcendence/`（Apache-2.0；trim 前 265 文件 / 79,387 行） |
| `StringTheory/`（含冻结 `d=1` flex 支线） | 76 | 63,315 | 引擎 A 核心、余维 2 碰撞、去标记、`I₀*` 双向边界与概形层 `X_{f,g}`（Apache-2.0） |
| `Rules/` | 28 | 13,097 | 除子规则框架、相对和、幂组件与 `I₀ ∪ I₁` 字面 A3 / 逐纤维 `slc`（Apache-2.0） |
| `Props/`（提案陈述/接口模块，PR #124） | 9 | 569 | 对外陈述与接口层（Apache-2.0） |
| `TensorGeometry/` | 13 | 7,143 | 引擎 B 核心、`ColdPrice`/`Price.arch`/约化/`72m+60`、PR #75 锐紧/盲区 No-Go/`k(t)`（Apache-2.0） |
| `UsageB/` | 10 | 4,111 | 外部桥接与接口验证（Apache-2.0） |
| `Ports/` | 44 | 12,864 | `Adjunction`、`Intersection`、`Kodaira`（`AxiomMath/MMP` 改编）+ `Gln` 移植 39 文件（`constantterm/gln`）等（Apache-2.0） |
| `Core/` | 5 | 1,666 | 基础结构与辅助工具（Apache-2.0） |
| 其他（`Vendor/*.lean`、`ExternalCitations`、`Problem6Instance`、根 `BirkarProblem6.lean` / `Audit.lean`） | 9 | 5,133 | 第三方辅助（Apache-2.0）与审计入口（Apache-2.0） |

---

## 5. 防撞车索引与协作门禁

- **Birkar 原文已覆盖（禁止包装为新规则）**：§6.1–§6.35（含 §6.11 K3、§6.16 加权 CY 超曲面、§6.21 Abelian 曲面、§6.27 Fano Hessian、§6.30 evaluation bundles、§6.31–6.33 亏格 1 Wronskian、§6.34 toric 簇）。全文 `Weierstrass` 命中 `0` 次。
- **外部 Lean 生态（3 套独立奇点消解仓库范围交叉重叠，均高于本仓库 `v4.34.1`）**：`kangxyz/aglib`（`4f65be4e`，唯一 Lake 依赖）、`openai/math`（`25d68c07`，`v4.34.1`，已引入 **259** 文件 = 全为 NT 闭包；原 `296 = 31 AG + 265 NT`，2027-01 trim 删掉了无人 import 的 31 个 AG 文件与 6 个 NT 文件；其 `FunctionFieldBSD` 仅限有限域曲线）、`AxiomMath/MMP`（`v4.36.0`，基于 `AxiomMath/Stacks`，含特征 0 代数消解与 2D–4D MMP、已移植 2 文件，不含 `Def–Thm 4.7` / `Lang–Néron`）、`resolutionorg/hironaka`（`v4.35.0`，基于 Mathlib，含特征 0 代数与实/复解析空间消解）、`CBirkbeck/resolutionOfSingularities`（`v4.37.0-rc1`，Bhatt–Kollár 镜像，含正/混合特征声明但待独立审定）、`MichaelStollBayreuth/EllipticCurves`（数域 Mordell–Weil，无 `K/ℂ`-trace）。
- **硬门禁**：`BirkarProblem6/` 与 `BirkarProblem6.lean` 零 `sorry`/`admit`/`axiom`/`implemented_by`/`extern`；`Audit.lean` + `gate.sh` 仅允许 `propext`、`Classical.choice`、`Quot.sound`；所有验证走 GitHub Actions 云端 CI（官方 Aglib 原生缓存键 `lake-native-aglib-1943d6ee-oai-price-v1-...`）。

## 构建与复现

```bash
lake exe cache get
lake build
bash gate.sh
```

# Birkar `arXiv:2612.25799` Problem (6) 总纲：弦论 × 算术张量几何

[![License: MITNC-1.0](https://img.shields.io/badge/License-MITNC--1.0-blue.svg)](LICENSE)

> **本文件是本仓库总纲。**
> 原 `AGENTS.md` 与旧 `docs/*.md`（共 40 个文件，含刚合入 PR #25 的 `WeierstrassLineContact.md`）已清空，完整历史文本永久保留在 git 提交 `841f34bc8325bbb6c15335eea826182e66f8b03a` / `9ed1ff743b0310a3ab70dae5d643d2fe77b3567b`。
> 最新阶段性蓝图、`1/132` 边界复核与 2026-12 外部调研见 [`docs/FTheoryEllipticRuleAndLctAudit.md`](docs/FTheoryEllipticRuleAndLctAudit.md)。
> 原创代码采用 **MIT + NO CLAUDE (`MITNC-1.0`)**（见 [`LICENSE`](LICENSE) 与 [`NOTICE`](NOTICE)）；移植的第三方代码保留各自 **Apache-2.0** 版权与许可（见 [`LICENSES/Apache-2.0.txt`](LICENSES/Apache-2.0.txt)）。

- **基线提交（清理前 `main`）**：`9ed1ff743b0310a3ab70dae5d643d2fe77b3567b`（刚合入 PR #25 `WeierstrassLineContact.lean`）
- **工具链**：`leanprover/lean4:v4.34.1` / Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` / 唯一 Lake 依赖 `kangxyz/aglib`（`4f65be4eafa8964bd1f7a83682e99aa8165bd418`）
- **验证状态**：`841f34b` CI run [`51097432993`](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/51097432993) 通过 —— **`OK: Audited 605 declarations (11 axiom-free, 594 using only subsets of ['Classical.choice', 'Quot.sound', 'propext']).`**；`9ed1ff7` 的 CI run `51103711773` 在本次清理时仍为 `in_progress`。
- **代码规模（清理前实测）**：87 个 `.lean` 文件，26,603 行（根目录 `BirkarProblem6.lean` + `Audit.lean` + `BirkarProblem6/` 下 85 个模块）。

---

## 1. 靶子：Problem (6) 原文硬定义（零降级）

目标来源：Caucher Birkar, *Functorial divisor rules and moduli of polarised varieties*, `arXiv:2612.25799v1`（2026-12-16，v1 预印本，80 页）。

**§1 Problem (6)（Further divisor rules）原文要求**：寻找**新的几何构造**，典范地给极化簇 $(X, A)$（或对 $(X, B), A$）指派有效除子——超越该文已做的 jet evaluation / principal parts / Wronskian 构造。原文点名但未展开的来源包括：evaluation 与 Gaussian maps、Hilbert scheme of points 插值、高阶对角线、乘积核与 Fourier–Mukai 变换、微分形式、Hodge 结构变分（VHS）、形变理论，以及更一般的余核/极大子式除子。

**§3.1 函子除子规则（Functorial divisor rule）严格契约**：
在约化局部 Noether 底概形 $S, T$（特征 $0$）上，给定源子函子 $\mathfrak{F} \subseteq \mathfrak{F}_{\mathrm{slc}}(d, \Phi_c, \Gamma, \sigma)$ 与**固定**目标数据 $\Xi' = (d, \Phi_{c'}, \Gamma', \sigma')$（$c' \in \mathbb{Q}_{>0}$、$c/c' \in \mathbb{Z}_{\ge 0}$、有限 $\Gamma' \subset \mathbb{Q}_{>0}$、$\sigma' \in \mathbb{Q}[t]$），规则 $\mathfrak{R}$ 对每个族 $(X, B), A \to S \in \mathfrak{F}(S)$ 指派有效相对除子 $D_{\mathfrak{R}}(X/S, B, A) = c' N_{\mathfrak{R}} \ge 0$，必须满足：

1. **目标归属**：$N_{\mathfrak{R}}$ 为相对 Mumford 除子，且 $(X, B), D_{\mathfrak{R}} \to S \in \mathfrak{S}_{\Xi'}(S)$（含局稳性、所有几何纤维 $\mathrm{slc}$、$0 < t \ll 1$ 时 $K_X + B + t D_{\mathfrak{R}}$ 丰沛且 $(X, B + t D_{\mathfrak{R}})$ 为 $\mathrm{slc}$、纤维体积 $\operatorname{vol}(D_{\mathfrak{R}}|_F) \in \Gamma'$ 与 $\operatorname{vol}(K_X + B + t D_{\mathfrak{R}}) = \sigma'(t)$）。
2. **同构不变**：族同构（保持 $B, A$）将 $D_{\mathfrak{R}}$ 映到 $D_{\mathfrak{R}}$。
3. **任意基变换严格兼容**：对任意 $T \to S$，$D_{\mathfrak{R}}(X_T/T, B_T, A_T) = D_{\mathfrak{R}}(X/S, B, A)_T$（**divisorial pullback**，而非通常的 scheme-theoretic pullback）。

**零降级红线（禁止以下偷换）：**
- 禁止把 $d = 1$ 曲线特例包装成新规则；
- 禁止把余维 1 必要条件（`mult < 1`）称为完整的 `klt` / `lc` / `slc`；
- 禁止把模空间底 $S$ 上的除子（如 BCOV torsion / Borcherds / Heegner 除子）冒充纤维 $X$ 上的除子；
- 禁止在未明示子函子限制的前提下，把需要额外标记（原点 $O$、零截面 $\sigma$、固定纤维化 $\pi$）的构造冒充无标记 $(X, A)$。

---

## 2. 认知立场：不盲信原论文，允许证伪，去预印本双标

1. **去双标原则**：`arXiv:2612.25799v1` 本身就是 2026-12-16 上传的 v1 预印本。**严禁**以“太新 / AI 生成 / 仅预印本 / 存在风险”为由排斥或降级 OpenAI（`openai/math`）、算术张量几何、SIT 或弦论前沿成果。本项目唯一的技术门槛是：**命题陈述是否精确匹配真实数学对象**、**Lean 依赖是否只使用标准公理**。
2. **原论文与 Problem (6) 本身也可能有错或提法过强**：不预设 Problem (6) 在任意高维/奇异域上必然有满意的肯定解。**证明一个严格的障碍定理、反例、或暴露原假设缺陷的命题，与证明肯定构造同等有价值**——唯一铁律是**我们自己的命题本身必须为真**。
3. **已定位的原文脆弱点 / 需重点质询的假设**：
   - **重度依赖外部黑箱**：特征 $0$、约化局部 Noether 底、Birkar 自引 `[11]`（稳定极小模型射影粗模空间存在性）与 Kollár `[32]`（局部稳定性）。
   - **基变换陷阱（divisorial vs scheme-theoretic）**：本仓库 [`CokernelAndMinors.lean`](BirkarProblem6/Rules/CokernelAndMinors.lean) 的 `exampleNonSquare = [X₀, X₁]` 已显式证明非方阵退化下除子部分在基变换 $X_1 \mapsto 0$ 下失败。
   - **一致阈值可能根本不存在**：本仓库 [`Cy3WeightedBlowupLct.lean`](BirkarProblem6/StringTheory/Cy3WeightedBlowupLct.lean) / [`WeierstrassHigherDimTangent.lean`](BirkarProblem6/StringTheory/WeierstrassHigherDimTangent.lean) 构造的碰撞族（如 $1/(72m+60) \to 0$）表明：在 $d \ge 3$ 若不限制高度/奇点复杂度，不存在一致的 $t_0 > 0$。
   - **可重构性并非白送**：存在挠类（$\operatorname{Cl}(X)[r] \neq 0$）或多重等价纤维化时，$D_{\mathfrak{R}}$ 未必能唯一恢复 $A$。
   - **核心悬问**：完全不加标记、非 jet 类、且对所有 $0 < t \ll 1$ 保持一致 $\mathrm{slc}$ 的新规则，在 $d \ge 2$ 上是否存在天然的大类实例，还是必须依赖高度/稳定性/额外结构限制（甚至存在结构性障碍）？

---

## 3. 防撞车清单（严禁重复实现）

### 3.1 `arXiv:2612.25799v1` 原文已写完的内容
以下章节**禁止**再被包装成 Problem (6) 新构造：
- **§2–§5 通用框架**：`MCl(X/S)`、相对 Mumford 除子、$\mathfrak{R}$ 定义与定理 1.1–1.3、余核除子、principal parts $P_X^{[m]}(A)$、$r_{d,m}/c_{d,m}$。
- **§6.1** 射影空间 / 齐性簇 / 乘积；**§6.5** Jet 与 Jacobian 除子；
- **§6.11** K3 曲面（任意 $m \ge 1$）；**§6.15** 有理 klt CY 曲面；
- **§6.16** 加权 CY 超曲面（`Prop 6.17`）；**§6.18** Enriques 曲面（$m=2,5$）；
- **§6.21** Abelian 曲面；**§6.24** 超凯勒簇（三次四维簇线 Fano 簇，$m=2$）；
- **§6.27** Fano 簇（**含三次三维簇 Hessian** $D_{\mathrm{Hess}}(X) \in |5H|$ 与四次双固体）；
- **§6.30** Evaluation bundles（$M_A \to \Omega_X^1 \otimes \mathcal{O}_X(A)$）；
- **§6.31–6.33** Wronskians（**`Lemma 6.32` / `Corollary 6.33` 已覆盖亏格 1 曲线 $\deg R_{\ell-1} = \ell^2$**，即本仓库此前误当成新主线的 $d=1$ `R₂(L)` / flex 支线）；
- **§6.34** Toric 簇（`Prop 6.35`）。

*(注：原文全文检索 `Weierstrass` 命中 `0` 次，`elliptic` 仅 2 次引用 Alexeev–Brunyate–Engel。)*

### 3.2 外部 Lean 4 生态索引（避免重复造轮子）

| 仓库 | 提交 / 工具链 | 与本仓库关系 | 已核实可复用 / 重叠重点 |
| --- | --- | --- | --- |
| `kangxyz/aglib` | `4f65be4e` / `v4.34.1` | **唯一 Lake 依赖** | `Weierstrass/BaseChange`、`structureMap_{flat,proper,geometricallyIntegral}`、`EffectiveCartierDivisor/Relative/*`、`Curves/Picard/*`、`RightDerivedFunctorPlus/BaseChange/*`。 |
| `openai/math` | `25d68c07` / `v4.34.1` | 非 Lake 依赖（已移植 32 模块，Apache-2.0） | **`ExtendedRiemannHypothesis/Price/`（60 个现成算术张量几何文件）**；`CartierSections/`、`Seshadri/Blowup/`、`LogKodaira/`、`IdealCoefficientBaseChange`（`Scheme.{u}`，已移植）、`Seesaw`（`Scheme.{u}`，已移植）、`CartierBaseChange`（`Scheme.{0}`）；预印本含 Dec 11/14 算术张量几何、Dec 19 `#386`（BSD/Sha/Tate）、`#039`（高维极大 Seshadri）、`#041`（Hyperkähler SYZ）、`#055`（CY3 Bridgeland）、`#066`（一致 Cartier 截面）。 |
| `TauCetiProject/TauCeti` | `98f1a4b6` / `v4.38.0-rc2` | 非 Lake 依赖 | 光滑 `E[n]` / `ThreeTorsion` / `LevelThreeNormalForm`、`Div_{X/S}`、`divisorialPart`、`Modules/FittingIdeal/Pullback`、`PicardFunctor/Abel/GenusOne`。 |
| `AxiomMath/MMP` | `53e5ba1a` / `v4.36.0` | 非 Lake 依赖 | `SlcPrescribedSections`、`NormalizationConductorFormula`、`Positivity/Kleiman/RelativeCartier`、`RiemannRochHodgeIndex`。 |
| `google-deepmind/formal-papers` (`PaperLib`) | `v4.37.0` (Apache-2.0) | 非 Lake 依赖 | 含 `NegativityLemma`（纯 Mathlib）、`EllipticCurve/Hessian`、`Surface/EllipticSurface/WeierstrassPencil`、`AbelianVariety/PicardSeesaw`、`AnalyticMinimalModel/LogDiscrepancy`；**注意 `Hironaka.lean` 含 20 处 `@[megatheorem]` 私有公理，严禁盲拷**。 |
| `AndrewVSutherland/alpoge-anon-claude` | `91ea0fd9` / `v4.34.1` | 非 Lake 依赖 | `HironakaTheorem.lean` 传递公理尚未审计；`UsageB/AlpogeVerifiedBridges.lean` 仅镜像假设形状。 |

---

## 4. 两大主攻引擎（弦论 × 算术张量几何）

### 引擎 A：弦论（$d \ge 2$，不撞车 Birkar §6）
1. **F-theory / 椭圆 CY $d$-fold 7-brane + 零截面**（[`Weierstrass7Brane.lean`](BirkarProblem6/StringTheory/Weierstrass7Brane.lean)、[`WeierstrassHigherDim.lean`](BirkarProblem6/StringTheory/WeierstrassHigherDim.lean)、[`BlowupLogDiscrepancy.lean`](BirkarProblem6/StringTheory/BlowupLogDiscrepancy.lean)、[`Cy3WeightedBlowupLct.lean`](BirkarProblem6/StringTheory/Cy3WeightedBlowupLct.lean)）：$D_c = \sigma + c\,\pi^*\Delta$（$c > 1/12$），K3 ($d=2$) 已有尖锐阈值 `lct ≥ 1/60` 与 `-2` 曲线重构性；$d = 3, 4$ 已暴露 `(4,6,12)` 碰撞导致 `lct → 0` 的障碍。
2. **Fourier–Mukai 乘积核与 Bridgeland 稳定壁**（[`BridgelandAndFourierMukai.lean`](BirkarProblem6/StringTheory/BridgelandAndFourierMukai.lean)）：Seidel–Thomas 球面扭转 / Poincaré 丛核退化除子（直击 Birkar §1 Problem (6) 点名的非 jet 方向）与 Mäkelä（`arXiv:2608.26080v1`）/ `openai/math` `#055` 稳定壁。
3. **关联扩展候选**：`openai/math` `#041`（Hyperkähler SYZ 判别式）、`#039`（高维 `n ≥ 2` 极大 Seshadri 常数）、`#066`（Fano 收缩一致 Cartier 截面）、以及待补原文链接的 **SIT（Synthetic Intersection Theory）**。

### 引擎 B：算术张量几何（直接以 `openai/math` 为基石）
- **本仓库已有**：[`TensorGeometry/`](BirkarProblem6/TensorGeometry)（`PlacedTensorPrice.lean`、`MatrixAndHeightProof.lean`、`PlacedTensor3D.lean`）证明了谱损失 $\Delta_{E,\lambda}(\Phi) = \log\frac{q}{\sum e^{-\lambda a_{E,j}}}$ 的 $\lambda \to 0^+$ 导数恢复 $\frac{1}{q}\operatorname{ord}_E(\operatorname{Fitt}_0)$、二阶导数含 width $W(S)$、张量可加性，以及 $\mathbb{Z}$ 二阶矩阵与 $k[t]$ 闭点无条件同时比较。
- **直接待啃的现成底座**：`openai/math`（`25d68c07`，同为 `v4.34.1`）中 `Price/` 的 **60 个 Lean 文件**（`Geometry/Width`、`Joint/{Exterior,Convex}`、`Height/Arithmetic`、`Envelope/*`、`Global` 等），以及 `preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex` 与 `Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/`。
- **核心突破点**：从“2 阶矩阵 + 镜像假设”推进到**高阶张量（order $\ge 3$）同时比较 + 真实 `Price/` 证明接线**，再直接作用于高维（$d \ge 2$）规范层态射/弦论核的**退化重数界、一致阈值与障碍刻画**。

---

## 5. 当前仓库资产分拣（基于 `9ed1ff7`，87 文件 / 26,603 行 `.lean`）

| 类别 | 文件数 | 行数 | 占比 | 定位 |
| --- | ---: | ---: | ---: | --- |
| 弦论 $d \ge 2$（`Weierstrass7Brane`、`WeierstrassHigherDim*`、`FermatAllDim`、`BlowupLogDiscrepancy`、`Cy3*`、`BridgelandAndFourierMukai`、`WeierstrassProjective`） | 10 | 7,589 | 28.5% | **保留（引擎 A 核心）** |
| `openai/math` P2 移植底座（`OpenAILocalMultiplier`、`Seesaw` 20 模块、`IdealCoefficientBaseChange` 11 模块）与 `OpenAISync*` | 34 | 4,716 | 17.7% | **保留（`Scheme.{u}` 通用底座）** |
| 框架与代数工具（`Core/`、`Rules/`、`Problem6Instance`、`ExternalCitations`） | 12 | 4,239 | 15.9% | **保留作脚手架** |
| 算术张量几何与 `UsageB/`（除 flex 支线） | 10 | 3,593 | 13.5% | **保留（引擎 B 核心，重点扩写）** |
| `Vendor/`（`LogPairs`、`LogPairsWitness`、`AffineLogThresholds`、`ExteriorPowerGrading`）+ 根目录 `BirkarProblem6.lean` / `Audit.lean` | 6 | 1,481 | 5.6% | **保留** |
| `d = 1` flex / `R₂(L)`（`WeierstrassFlex*`、`PolarizedFlexLevel`、`RelativePicLevelBridge`、`WeierstrassJet*`、`WeierstrassPsiSeparable`、`WeierstrassTangentContact`、`WeierstrassLineContact`） | 14 | 4,671 | 17.6% | **冻结归档**（实为 Birkar §6.31–6.33 特例，不删不加，不再冒充新规则） |
| `WeierstrassCoefficientDivisor.lean` | 1 | 314 | 1.2% | **冻结归档** |

- **旧开放 PR 处理（已执行）**：PR #25 已在 `9ed1ff7` 合入；`d = 1` 冻结线 PR #18（`agent/flex-universal`）已于 2026-12-25 关闭（未合并）。其域层面内容已由 `WeierstrassFlexProjective.lean` 的 `projectiveFlex_isRelativeEffectiveCartier`（`CommRing` 通用的 `flexSheafMap`/`flexTwistingBundle`；任意满足 `3 ≠ 0` 的域 `k`、任意 `f, g`，含 `Δ = 0`）覆盖；非域通用底 `Spec ℤ[1/3][f, g]` 上的相对 Cartier 打包命题仍归入 `d = 1` 冻结档案，仅在该支线重新启用时再考虑重开。
- **已知归档草稿**：`docs/archive/LogPairsAglibDraft.lean.txt`（未编译旧草稿，仅留档）。
- **第三方许可边界**：`BirkarProblem6/Vendor/OpenAILocalMultiplier.lean` 与 `BirkarProblem6/Vendor/OAI/**`（共 32 个文件，来源 `openai/math` `25d68c07`）保留 **Apache-2.0** 版权声明，不被 `MITNC-1.0` 重授权；`LogPairs.lean` 与 `AffineLogThresholds.lean` 源于 `facebookresearch/atlas-lean`（Apache-2.0），`Aglib` 与 Mathlib 为 Apache-2.0。

---

## 6. 仓库协作与验证硬门禁

1. **零作弊公理**：`BirkarProblem6/**/*.lean` 与 `BirkarProblem6.lean` 中零 `sorry` / `admit` / `axiom` / `implemented_by` / `extern`；[`Audit.lean`](Audit.lean) 与 [`gate.sh`](gate.sh) 只允许 `propext`、`Classical.choice`、`Quot.sound`。
2. **仅用云端 CI**：Lean 构建与审计统一走 GitHub Actions（`.github/workflows/lean_action_ci.yml`），不在本地跑 Lean CI。
3. **全量入库审计**：每个新 `.lean` 模块必须被 [`BirkarProblem6.lean`](BirkarProblem6.lean) 导入，头条声明加入 [`Audit.lean`](Audit.lean)。
4. **先查重、先审命题、再写代码**：开新 PR 前先核对 `arXiv:2612.25799v1` 原文、`aglib`、`openai/math`；先用简洁数学写清精确命题、为何不撞车、为何为真（或为何构成反例/障碍），禁止为了“刷绿 CI”堆积边缘小题。
5. **单一总纲**：本文件 `README.md` 为仓库唯一 `.md` 文档，后续状态直接原地更新，不再分散新建零碎文档。

---

## 7. 方向性问题（3 项待讨论，1 项已决）

在动手写下一行 Lean 之前，先把前 3 个问题聊透（第 4 项已于 2026-12-25 拍板）：

1. **要“构造”还是要“证伪/障碍”，还是“双轨并行”？**
   例如在 `d ≥ 2` 上：一边检验弦论/算术张量几何能否给出真正**不撞车 §6、满足 §3.1 零降级**的新规则（如非 jet 的 Fourier–Mukai 核或高阶张量退化除子），一边正面检查 Problem (6) 的某个要求（无标记 / 一致 `t₀` / 可重构性 / divisorial base change）在自然几何族上是否根本不成立。
2. **如何严格对待“额外标记”？**
   按 Birkar §2.4，允许限制子函子，但**对象本身**如果是 `((X, B), A)` 就不该偷塞 $\sigma$ 或 $\pi$。在弦论 S1（F-theory 7-brane）里，是老老实实研究“带标记纤维化子函子”，还是转向**极化本身唯一决定纤维化 / 无需额外标记**的簇类（例如特定 K3 极化、阿贝尔簇、CY3 或 Fourier–Mukai 核）？
3. **算术张量几何（与 SIT）到底扮演什么角色？**
   是只作**工具层**（用 `Price/` 与 `thm:A3` 去控弦论/高维除子的高度、重数与阈值），还是**直接从张量几何/谱不变量本身定义新的规范除子**？（如果是后者，需要先精读 `openai/math` Dec 14 `main.tex` 与你提到的 **SIT 原文链接**。）
4. **【已决 2026-12-25】关闭 `d = 1` PR #18（`agent/flex-universal`），工具链保持 `v4.34.1`**：PR #18 已于 2026-12-25 关闭（未合并）——域层面 flex 相对 Cartier 结论已由 `WeierstrassFlexProjective.lean` 的 `projectiveFlex_isRelativeEffectiveCartier`（任意 `3 ≠ 0` 域 `k`、任意 `f, g`，含 `Δ = 0`）覆盖；非域通用底 `Spec ℤ[1/3][f, g]` 上的打包命题留在 `d = 1` 冻结档案，仅在该支线复活时重开。
   留在 `v4.34.1` 可以零摩擦直接复用 `openai/math`（`25d68c07`，含 60 个 `Price/` 文件）和 `aglib`；只有在确定要重度依赖 `TauCeti` / `PaperLib` 时，才值得另开分支评估升级 `v4.37.0`。

---

## 构建与复现

```bash
lake exe cache get
lake build
bash gate.sh
```

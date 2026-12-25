# Birkar `arXiv:2612.25799` Problem (6) 总纲：弦论 × 算术张量几何

[![License: MITNC-1.0](https://img.shields.io/badge/License-MITNC--1.0-blue.svg)](LICENSE)

> **本文件是本仓库总纲。**
> 早期 `AGENTS.md` 与旧 `docs/*.md` 历史文本永久保留在 git 提交 `841f34bc8325bbb6c15335eea826182e66f8b03a` / `9ed1ff743b0310a3ab70dae5d643d2fe77b3567b`；阶段性复核记录见 [`docs/FTheoryEllipticRuleAndLctAudit.md`](docs/FTheoryEllipticRuleAndLctAudit.md)。
> 原创代码采用 **MIT + NO CLAUDE (`MITNC-1.0`)**（见 [`LICENSE`](LICENSE) 与 [`NOTICE`](NOTICE)）；引入与移植的第三方代码保留各自 **Apache-2.0** 版权与许可（见 [`LICENSES/Apache-2.0.txt`](LICENSES/Apache-2.0.txt)）。

- **当前 `main` 基线**：[`5d73b20e`](https://github.com/id5463/birkar-2612-25799-problem6/commit/5d73b20e39c50f726d32fbd4fb29a5da8b36f5f7)（PR #27–#73 已合并；早期 `d = 1` PR #18 已关闭）
- **工具链**：`leanprover/lean4:v4.34.1` / Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` / 唯一 Lake 依赖 `kangxyz/aglib`（`4f65be4eafa8964bd1f7a83682e99aa8165bd418`，CI 接入官方预编译原生缓存，全量构建约 `2.5–5 min`）
- **验证状态**：PR #73 CI run [`51799418582`](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/51799418582) 通过（`10473` jobs，`4m 30s`）：
  - `OK: Scanned 389 Lean files; zero sorry/admit/axiom/implemented_by/extern in code.`
  - `OK: Audited 1491 declarations (51 axiom-free, 1440 using only subsets of ['Classical.choice', 'Quot.sound', 'propext']).`
- **代码规模**：**390** 个 `.lean` 文件（根目录 `BirkarProblem6.lean` + `Audit.lean` + `BirkarProblem6/` 下 388 个模块），共 **127,315** 行；其中 **`Vendor/OAI/NumberTheory/`** 为完整引入的 `openai/math` `ERH/Price` 全目录（**60/60** 模块）及 `Angular/`、`Pressure/PL/`、`Transcendence/` 依赖共 **265** 个纯 Mathlib 文件（79,387 行，Apache-2.0）。

---

## 1. 靶子：Problem (6) 原文硬定义与零降级红线

目标来源：Caucher Birkar, *Functorial divisor rules and moduli of polarised varieties*, `arXiv:2612.25799v1`（2026-12-16，v1 预印本，80 页）。

**§1 Problem (6)（Further divisor rules）**：寻找**新的几何构造**，典范地给极化簇 $(X, A)$（或对 $(X, B), A$）指派有效除子，超越原文已做的 jet evaluation / principal parts / Wronskian 构造。

**§3.1 函子除子规则契约**：在约化局部 Noether 底概形 $S, T$（特征 $0$）上，规则 $D_{\mathfrak{R}}(X/S, B, A) = c' N_{\mathfrak{R}} \ge 0$ 须满足：(1) **目标归属**（相对 Mumford 除子、局稳、几何纤维 `slc`、体积落入有限集与目标多项式）；(2) **同构不变**；(3) **任意基变换严格兼容**（divisorial pullback）。

**零降级红线**：不把 $d = 1$ 曲线特例包装成新规则；不把余维 1 必要条件冒充完整 `klt`/`lc`/`slc`；不把模空间底 $S$ 上的除子冒充纤维 $X$ 上的除子；不在未明示子函子限制的前提下把带标记对象 $(\pi, \sigma)$ 冒充无标记 $(X, A)$；严格区分受限量词 A3 与字面量词 A3。

**核心认知立场**：`arXiv:2612.25799v1` 本身是 v1 预印本，本仓库对所有外部工作执行统一技术标准——只看**命题陈述是否精确匹配真实数学对象**与**Lean 依赖是否仅用标准公理**。

---

## 2. 两大主攻引擎的最新已审计成果（PR #54–#71）

### 引擎 A：弦论（$d \ge 2$ Weierstrass 椭圆 Calabi–Yau，$D_c = \sigma + c\,\pi^*\Delta$，$c > 1/12$）
- **规则、公理与相对除子**：[`Rules/`](BirkarProblem6/Rules) + [`StringTheory/Weierstrass7Brane.lean`](BirkarProblem6/StringTheory/Weierstrass7Brane.lean) + [`StringTheory/WeierstrassRelativeStructure.lean`](BirkarProblem6/StringTheory/WeierstrassRelativeStructure.lean)（PR #69）：规则链与四条无输入规则、两个 Aglib 输入消去、无平坦性假设的相对除子和定理、幂组件及 `3σ ~ π*L` / 相对伴随等结构恒等式。
- **移植底座**：[`Ports/Adjunction.lean`](BirkarProblem6/Ports/Adjunction.lean)、[`Ports/Intersection.lean`](BirkarProblem6/Ports/Intersection.lean)、[`Ports/Kodaira.lean`](BirkarProblem6/Ports/Kodaira.lean)（PR #62，真 Zariski 层上同调上的 $\mathbb{P}^n$ Kodaira 消失与 Serre 对偶；来源 `AxiomMath/MMP`，Apache-2.0）。
- **去标记（唯一性）**：[`StringTheory/WeierstrassDemarkingCore.lean`](BirkarProblem6/StringTheory/WeierstrassDemarkingCore.lean)、[`WeierstrassDemarkingGen.lean`](BirkarProblem6/StringTheory/WeierstrassDemarkingGen.lean)（PR #55）、[`WeierstrassDemarkingDischarge2.lean`](BirkarProblem6/StringTheory/WeierstrassDemarkingDischarge2.lean)（PR #67）：25 条条件化简至极小核心 22 条（3 条已证可推，22 条极小性证书），其中 13 条在结构化族上证出，剩余 9 条纯数值条件在具体 $\mathbb{P}^2$/吹起模型上无假设证出。
- **阈值、余维 2 碰撞与反例**：
  - [`StringTheory/WeierstrassNumericalAlignment.lean`](BirkarProblem6/StringTheory/WeierstrassNumericalAlignment.lean)（PR #59）：10 个 Kodaira 纤维类精确 `ord Δ` / 纤维 lct / `δ-lct`（最小奇异值 $II^*$ 的 `1/60`）与 10 个光滑 del Pezzo 族 `c = 1/4` 体积。
  - [`StringTheory/Cy3CodimTwoCollision.lean`](BirkarProblem6/StringTheory/Cy3CodimTwoCollision.lean)（PR #64）：余维 2 `(4, 6)` 极小性失败、加权吹起对数差异 `1 - (72m + 60) u`、有界次数 `1/636` 与无 $m$-一致下界。
  - [`StringTheory/WeierstrassQuasiFinite.lean`](BirkarProblem6/StringTheory/WeierstrassQuasiFinite.lean)（PR #63）、[`WeierstrassReconstructibility.lean`](BirkarProblem6/StringTheory/WeierstrassReconstructibility.lean)（PR #60）：`91, 190, 703, 281` 维数计数、`b` 由相交数恢复、$f = 0$ 二对一及解耦极化反例。
  - [`StringTheory/WeierstrassScalarDiscFamily.lean`](BirkarProblem6/StringTheory/WeierstrassScalarDiscFamily.lean)（PR #71）：标量判别式 $\Delta_0 = h^6$ 的 $I_0^*$ 无限反例族（`scalarDisc_i0star_family_disc`、`scalarDisc_i0star_j_invariant`、`scalarDisc_i0star_scaling_preserves_u_cube`、`scalarDisc_i0star_infinite_family_complex`、`scalarDisc_i0star_rat_j0` 证 `Δ = 3 h⁶`）与 Kummer 六次单位根稳定子引理（`kummer_sixth_root_trivial`、`kummer_sixth_root_trivial_inv`）。

### 引擎 B：算术张量几何（ATG — 已完整引入 `openai/math` 60/60 `ERH/Price/`）
- **完整纯 Mathlib 闭包（PR #70–#73，Apache-2.0）**：[`BirkarProblem6/Vendor/OAI/NumberTheory/`](BirkarProblem6/Vendor/OAI/NumberTheory) 从 `openai/math` 提交 `25d68c071b4859f800ddbe07a3d51f37830104d2`（同为 `Lean v4.34.1` 与同提交 Mathlib）逐字引入（仅重写 `import` 路径，保留 Apache-2.0 版权头）**全部 60/60 个 `ERH/Price/` 模块**（连同 `Angular/`、`Pressure/PL/`、`Transcendence/` 依赖共 **265** 个文件，79,387 行），并在 [`Audit.lean`](Audit.lean) 直接审计上游 `Price.localProductFormula`、`ColdPrice.exists_pf`、`ColdPrice.ProductFormulaAt.exists_reduction`、`Price.Model.cold_limit`、`Price.exists_residue`、`Price.Height.heightObstruction`、`Cell.width_eq_angular` 与 `ColdPrice.cost_map_add_le`。
- **Weierstrass 与三阶张量桥接**：[`TensorGeometry/ColdPriceWeierstrassBridge.lean`](BirkarProblem6/TensorGeometry/ColdPriceWeierstrassBridge.lean)（PR #70）证出 `oai_soft_coe_eq_softR`、`oai_soft_neg_eq_diagLoss`，并将无条件 `ColdPrice.exists_pf ℚ` 实例化到任意非零整矩阵、全体 $(f,g)\in\mathbb{Z}^2$ 的 Sylvester 矩阵、单位等边三角形上的 $2\times2\times2$ 三阶张量与 `cayleyHyperdet = 5` 的 `nondiagTensor3`。
- **正特征约化桥接**：[`TensorGeometry/ColdPriceResidueBridge.lean`](BirkarProblem6/TensorGeometry/ColdPriceResidueBridge.lean)（PR #71）证出 `coldPrice_exists_reduction_general`、`coldPrice_reduction_mod_p`、`coldPrice_sylvester_reduction_mod_p` 与 `coldPrice_nondiagTensor3_reduction_mod_five`（$5 \equiv 0 \pmod 5$）。
- **余维 2 `72m+60` 与呈现高度对接**：[`TensorGeometry/Codim2WeightedPrice.lean`](BirkarProblem6/TensorGeometry/Codim2WeightedPrice.lean)（PR #71）构造显式 $5\times5$ Sylvester 矩阵 `rFoldIIstarSylvester`（`det = Δ_{r,m}`，`maxMinorIdeal = ⟨Δ_{r,m}⟩`），证出加权次数 `36m+30` / `72m+60`（与 $r\ge2$ 无关，元素次数 $\le 36m+30$）、`diagLoss` 导数与 `codimTwoPairLogDisc m u = 1 - (72m+60)u` 斜率精确一致、Sylvester 比较界 `180m+150` 与 `72m+60` 之比为精确 `5/2`（安全界 `1/(180m+150) < 1/(72m+60)`）。
- **精确阿基米德高度与统一引擎桥接**：[`TensorGeometry/ColdPriceArchBridge.lean`](BirkarProblem6/TensorGeometry/ColdPriceArchBridge.lean)（PR #73）证出 `price_arch_int_eq_half_log`、`sylvesterCubic_frobenius_sq`（`29 + 5f² + 2g²`）、`price_arch_y2_eq_x3_plus_5`（`(1/2) log 79`）、`price_arch_nondiagTensor3`（`(1/2) log 5`）、`coldPrice_y2_x3_plus_5_at_three_five`（坏素数 `s = {3, 5}`）、`coldPrice_rFoldIIstar_arch_productFormula`、任意数域 `K` 与 `I₀*` 族查询（`coldPrice_numberField_sylvester_query`、`coldPrice_numberField_i0star_family_query`），并直接接通 `weierstrass_coldPrice_ultrafilter_limit`、`weierstrass_sylvester_exists_residue`、`price_height_obstruction_reexport`、`price_cell_width_bounds` 与 `coldPrice_view_subadditive_and_fold`。
- **早期 HMTC 与模型模块**：[`PlacedTensorPrice.lean`](BirkarProblem6/TensorGeometry/PlacedTensorPrice.lean)、[`MatrixAndHeightProof.lean`](BirkarProblem6/TensorGeometry/MatrixAndHeightProof.lean)、[`PlacedTensor3D.lean`](BirkarProblem6/TensorGeometry/PlacedTensor3D.lean)、[`GeneralHMTCBridge.lean`](BirkarProblem6/TensorGeometry/GeneralHMTCBridge.lean)（PR #58）。

---

## 3. 诚实边界（未形式化 / 仅条件化）

1. **去标记概形层模型**：`demarkingCore2Full` 中的 $X$ 仍为抽象 $\mathbb{P}^2\times\mathbb{A}^1$ 点集而非真实 Weierstrass 三重概形；将相对 Weierstrass 三重模型与层上同调接通仍为开放项。
2. **族层 `slc` 局稳性与字面量词 A3**：目前仅完成逐纤维与逐中心阈值；Kollár 族层局部稳定判据与全基变换字面量词 A3 尚未接入。
3. **外部算术张量几何两条主定理**：已完整引入并审计 60/60 `ERH/Price/`（含 `ColdPrice.exists_pf`、`Price.Residue`、`Price.Limit`、`Price.Tangent`、`Price.Geometry.Width`、`Price.View`）；但 `ATG` Corollary 5.9（不变 Hilbert 空间上的模谱泛函）与 `SimAdelic` Theorem 1.3（与张量无关的单一 Borel 概率律）仍未形式化（含原作者仓库）。
4. **Lang–Néron 逆方向**：[`WeierstrassScalarDiscFamily.lean`](BirkarProblem6/StringTheory/WeierstrassScalarDiscFamily.lean) 只证出 $\Delta_0 = h^6$ 的 $I_0^*$ 无限族反例与 Kummer 稳定子引理；$\Delta_0 \neq \lambda h^6 \Rightarrow$ 有限纤维的 Lang–Néron 论证未形式化。
5. **冻结支线**：`d = 1` flex / `R₂(L)` 相关模块（实为 Birkar §6.31–6.33 特例）保持冻结归档，不再作为新规则。

---

## 4. 模块统计（基于 `5d73b20e`，390 文件 / 127,315 行 `.lean`）

| 目录 / 模块组 | 文件数 | 行数 | 定位 / 许可 |
| --- | ---: | ---: | --- |
| `Vendor/OAI/NumberTheory/` | 265 | 79,387 | `openai/math` **60/60** `ERH/Price` + `Angular/`、`Pressure/PL/`、`Transcendence/`（Apache-2.0） |
| `StringTheory/`（含冻结 `d=1` flex 支线） | 37 | 22,897 | 引擎 A 核心、余维 2 碰撞、去标记与 `I₀*` 反例族（MITNC-1.0） |
| `Rules/` | 22 | 6,959 | 除子规则框架、相对和与幂组件（MITNC-1.0） |
| `UsageB/` | 10 | 4,111 | 外部桥接与接口验证（MITNC-1.0） |
| `TensorGeometry/` | 8 | 3,460 | 引擎 B 核心、`ColdPrice`/`Price.arch`/约化/`72m+60` 桥接（MITNC-1.0） |
| `Vendor/OAI/AlgebraicGeometry/` | 31 | 3,131 | `openai/math` P2 `Seesaw` / `IdealCoefficientBaseChange`（Apache-2.0） |
| `Ports/` | 3 | 2,672 | `Adjunction`、`Intersection`、`Kodaira`（`AxiomMath/MMP` 改编，Apache-2.0） |
| `Core/` | 5 | 1,666 | 基础结构与辅助工具（MITNC-1.0） |
| 其他（`Vendor/*.lean`、`ExternalCitations`、`Problem6Instance`、根 `BirkarProblem6.lean` / `Audit.lean`） | 9 | 3,032 | 第三方辅助（Apache-2.0）与审计入口（MITNC-1.0） |

---

## 5. 防撞车索引与协作门禁

- **Birkar 原文已覆盖（禁止包装为新规则）**：§6.1–§6.35（含 §6.11 K3、§6.16 加权 CY 超曲面、§6.21 Abelian 曲面、§6.27 Fano Hessian、§6.30 evaluation bundles、§6.31–6.33 亏格 1 Wronskian、§6.34 toric 簇）。全文 `Weierstrass` 命中 `0` 次。
- **外部 Lean 生态**：`kangxyz/aglib`（`4f65be4e`，唯一 Lake 依赖）、`openai/math`（`25d68c07`，`v4.34.1`，已引入 **296** 文件 = 31 AG + 265 NT）、`AxiomMath/MMP`（`53e5ba1a`，`v4.36.0`，已移植 2 文件）、`TauCetiProject/TauCeti`（`v4.38.0-rc2`）、`google-deepmind/formal-papers`（`v4.37.0`，注意 `Hironaka.lean` 含 `@[megatheorem]`，勿盲拷）。
- **硬门禁**：`BirkarProblem6/` 与 `BirkarProblem6.lean` 零 `sorry`/`admit`/`axiom`/`implemented_by`/`extern`；`Audit.lean` + `gate.sh` 仅允许 `propext`、`Classical.choice`、`Quot.sound`；所有验证走 GitHub Actions 云端 CI（官方 Aglib 原生缓存键 `lake-native-aglib-1943d6ee-oai-price-v1-...`）。

## 构建与复现

```bash
lake exe cache get
lake build
bash gate.sh
```

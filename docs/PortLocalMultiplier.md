# OpenAI `LocalMultiplier.lean` 移植说明（Master Plan P2）

## 1. 模块定位与用途

- 本地模块路径：`BirkarProblem6/Vendor/OpenAILocalMultiplier.lean`
- Lean 模块名：`BirkarProblem6.Vendor.OpenAILocalMultiplier`（已在 `BirkarProblem6.lean` 中导入）
- 在 Master Plan 中的位置：**P2 基础模块移植**，并为后续 **P3 Track B** 的局部初值（local initial values）构造、指数允许区域拓扑/凸性分析与舍入判据（rounding criterion）提供基础设施工具。
- 数学内容概览：
  1. **局部主理想与局部环理想引理**：
     - `exists_unit_quotient_of_span_eq`：在局部整环 `A` 中，若有限个元素生成的理想之和 `Ideal.span (Set.range f)` 等于非零主理想 `Ideal.span {g}`，则存在某个下标 `i` 与单位 `b` 使得 `f i = g * b`；
     - `exists_eq_top_of_iSup_eq_top`：在局部环中，若一族理想（不要求指标集有限）的上确界 `⨆ i, I i` 等于顶理想 `⊤`，则必有某个 `i` 使 `I i = ⊤`。
  2. **舍入判据与指数允许区域（admitting region）几何**：
     - `rounding_criterion`：整数天花板舍入不等式 `-n ≤ ⌈K - t⌉` 与严格不等式 `t < K + n + 1` 等价（保留舍入边界墙）；
     - `admittingExponents` / `exponentSimplex`：定义混合舍入除子对应的非负权重指数区域与标准单纯形；
     - `mem_admittingExponents_iff` / `admittingExponents_convex`：用严格线性不等式刻画区域成员资格，并证明该区域（含单纯形各面）为凸集；
     - `admittingExponents_nonempty_iff`：当分解和除子在某个被加项上逐系数取到最小值 `d` 时，给出允许区域非空的确切判据；
     - `admittingExponents_relativelyOpen` / `admittingExponents_contractible`：证明允许区域在闭单纯形中相对开（对有限个 snc 分支）且非空时可缩。

## 2. 来源与精确版本

| 项目 | 值 |
| --- | --- |
| Upstream repository | `https://github.com/openai/math` |
| Exact commit | `25d68c071b4859f800ddbe07a3d51f37830104d2` |
| Upstream file path | `lean/OAI/AlgebraicGeometry/CartierSections/LocalMultiplier.lean` |
| Upstream file SHA-256（LF 原始字节，7485 字节） | `6326d296ed9a91235633dbb32c699d656172c3910244b90c3a1c4850da6d92d3` |
| Upstream license 文件 SHA-256（11357 字节） | `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4` |
| Local port file | `BirkarProblem6/Vendor/OpenAILocalMultiplier.lean` |
| 上游工具链 | `leanprover/lean4:v4.34.1`（与本仓 `lean-toolchain` 一致） |
| 上游 import 依赖 | 仅 `import Mathlib`（零 OAI 内部依赖） |

## 3. 许可证与署名边界

- **本移植文件适用 Apache License 2.0**，版权归属上游：`Copyright (c) 2026 OpenAI. All rights reserved. Released under Apache 2.0 license. Authors: OpenAI`。文件第 1–5 行原样保留上游版权头。
- 完整 Apache-2.0 许可证文本已放置于 `LICENSES/Apache-2.0.txt`，与上游 `openai/math` 仓库根目录 `LICENSE` 在该 commit 的字节内容完全一致（11357 字节）。
- 根目录 `NOTICE` 在保留原有全部内容的基础上**追加**了本条 OpenAI `LocalMultiplier.lean` 移植声明（含源路径、commit 哈希、本地路径、OpenAI 版权与 Apache-2.0 说明）。
- **MITNC-1.0 边界**：`MITNC-1.0` 仅适用于本仓原创贡献（original contributions）。`BirkarProblem6/Vendor/OpenAILocalMultiplier.lean` 以及其他标明遵循上游 Apache-2.0 的 vendored/含上游代码文件，均保留其各自上游 Apache-2.0 许可，**不**被重新许可为 MITNC-1.0。`README.md` 的 `## License` 段落亦已同步补充此说明。

## 4. 代码忠实性与命名空间核对

- 第 1–6 行（5 行版权头 + `import Mathlib`）与上游逐字节一致；
- 紧随 `import Mathlib` 之后插入一段 `/-! ... -/` 溯源模块 docstring（Lean 4 规定模块 docstring 位于 `import` 之后，避免 header 解析错误）；
- 自 `namespace OAI` 起至末尾 `end OAI` 的全部代码（包括上游自带的 `/-! # Local principality ... -/` 注释、`noncomputable section`、`open scoped BigOperators NNReal ENNReal` 及所有声明）与上游 LF 文本**逐字一致**，未改动任何定理陈述、证明脚本、声明名或命名空间。
- 命名空间嵌套为 `namespace OAI` → `namespace CartierSections.LocalMultiplier`，因此所有公开声明的全名前缀为 `OAI.CartierSections.LocalMultiplier.`。
- 已用 Python 检查远端 `main` 上全部 `.lean` 文件：无任何已有声明与上述名称冲突，亦无其它 `namespace OAI` 定义，因此未做任何重命名。

## 5. 移植定义与公开定理完整清单

前缀 `P = OAI.CartierSections.LocalMultiplier`。

定义（2 个）：
1. `P.admittingExponents`（`def`）：给定总权重 `c`、分支矩阵 `D`、相对典范指数 `K` 与单项式指数 `n` 时的指数允许集合；
2. `P.exponentSimplex`（`def`）：`c` 加权闭单纯形 `{p | (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = c}`。

公开定理（8 个，全部非 private，已全部列入 `Audit.lean` 的 `#print axioms`）：
1. `OAI.CartierSections.LocalMultiplier.exists_unit_quotient_of_span_eq`
2. `OAI.CartierSections.LocalMultiplier.rounding_criterion`
3. `OAI.CartierSections.LocalMultiplier.mem_admittingExponents_iff`
4. `OAI.CartierSections.LocalMultiplier.admittingExponents_convex`
5. `OAI.CartierSections.LocalMultiplier.admittingExponents_nonempty_iff`
6. `OAI.CartierSections.LocalMultiplier.admittingExponents_relativelyOpen`
7. `OAI.CartierSections.LocalMultiplier.admittingExponents_contractible`
8. `OAI.CartierSections.LocalMultiplier.exists_eq_top_of_iSup_eq_top`

## 6. 验证方式与云端 CI 位置

本移植遵循仓库纪律：本地不进行任何 Lean 编译，所有编译与公理审计均在 GitHub Actions 云端完成。

- 工作流文件：`.github/workflows/lean_action_ci.yml`
- 工作流名称 / Job 名称：`Lean Action CI` / `build`（`ubuntu-latest`）
- 步骤：
  1. `leanprover/lean-action@v1`：执行 Lake 构建（本模块经 `BirkarProblem6.lean` 被根库引用并参与构建）；
  2. `Run gate verification`：执行 `bash gate.sh`：
     - 剥离注释与字符串后扫描 `BirkarProblem6/**/*.lean` 及 `BirkarProblem6.lean` 中的 5 类禁用 token；
     - 运行 `lake env lean Audit.lean` 并解析全部 `#print axioms` 输出，要求仅含 `propext`、`Classical.choice`、`Quot.sound` 且不出现非标准证明占位公理。
- 在线查看入口：
  - 工作流运行总览：`https://github.com/id5463/birkar-2612-25799-problem6/actions/workflows/lean_action_ci.yml`
  - 本移植 PR 的 Checks 标签页与 `Lean Action CI` → `build` → `Run gate verification` 日志即上述公理审计与门禁检查的直接证据。

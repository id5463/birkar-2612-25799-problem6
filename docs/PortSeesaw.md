# OpenAI `Seesaw` 传递闭包移植说明（Master Plan P2，Apache-2.0）

## 1. 定位与用途

- **Master Plan 定位**：P2 薄基础设施复用层第 1 项 `Quotients/FiniteDescent/Seesaw.lean` 的完整传递闭包移植（共 **20** 个 `OAI.*` 模块：主模块 1 个 + `FiniteDescent` 内 5 个支撑模块 + `AbelianModuli.HilbertConstruction` 内 14 个线丛/张量幂/非消失轨迹支撑模块）。
- **主模块核心声明**：`Seesaw.lean` 不含 `theorem`，其公开核心构造是一个 `def`（seesaw 下降函数/构造）：
  - 全名：`OAI.AlgebraicGeometry.Quotients.FiniteDescent.Seesaw.Construction.SeesawDescent.trivial`
  - 作用（seesaw 函数用途）：给定态射 `f : X ⟶ S` 与模层 `M : X.Modules`，若 (i) 对底空间每个开集 `U`，`f ∣_ U` 的 `unitToPushforwardObjUnit` 均为同构（局部 `f_* O_X = O_S` 型条件 `hO`），(ii) `M` 在底空间一组开覆盖的原像 `f ⁻¹ᵁ U` 上局部平凡（同构于结构模层，`hn`），且 (iii) 存在截面 `s : S ⟶ X`（`s ≫ f = 𝟙`）使得 `s` 的拉回 `s^* M` 平凡（`e`），则 `M` 本身在整体上平凡：`M ≅ structureModule X`。
  - 证明链：先由 `OpenCounit.Construction.OpenCounitDescent.counit`（在 `hO`、`hn` 下证明拉回–推出伴随的余单位 `counit` 为同构，即 `M ≅ f^* f_* M`）把 `M` 化为底空间模层 `N = f_* M` 的拉回，再利用截面拉回平凡化 `e` 与 `s ≫ f = 𝟙` 得到 `N ≅ structureModule S`，最后拉回并复合 `structureModulePullbackIso` 得到整体平凡化。
- **直接服务 P4**：P4（`docs/OriginFreeR2RuleSpec.md`、`docs/HigherDimRuleRoadmap2026.md`）需要用 seesaw 定理完成 `R_2(L)` 代表元无关性 `L ↦ L ⊗ p^* N` 以及 `Pic(X/S) ↪ MCl(X/S)` 论证：对于光滑射影几何整曲线族，由 `p_* O_X ≅ O_S`（及开集基变换）提供 `hO`，结合线丛局部平凡（`Line.Bundle` 的 `locallyTrivial` 结构字段）与截面/纤维上同构给出的平凡化，用 `SeesawDescent.trivial` 将“线丛之差在基空间拉回意义下平凡”落成严格的同构证明，避免将经典 seesaw 仅作外部引用。

## 2. 精确来源与工具链

| 项目 | 值 |
| --- | --- |
| Upstream repository | `https://github.com/openai/math` |
| Exact commit | `25d68c071b4859f800ddbe07a3d51f37830104d2` |
| 上游工具链 | `leanprover/lean4:v4.34.1`（与本仓 `lean-toolchain` 完全一致） |
| Mathlib pin | `d13f23b723b8a846827a245b89c10fc7d3f11612`（与本仓 `lake-manifest.json` 完全一致） |
| 上游许可 | Apache License 2.0（`Copyright (c) 2026 OpenAI. All rights reserved.`） |
| 本地许可文本 | `LICENSES/Apache-2.0.txt`（已在 `main` 上，本移植直接引用，未重复创建或改动） |

## 3. 20 个模块映射与公开定理统计

说明：本地缓存文件名中的 `_` 分隔符对应上游模块名的 `.`（例如 `OAI_..._Line_Bundles.lean` 对应模块 `OAI...Line.Bundles`，上游原文件路径为 `lean/OAI/.../Line/Bundles.lean`，已与上游该 commit 的 Contents API 原始字节逐文件核对一致，LF 归一化后 20/20 完全相同）。

| # | 上游模块 `M` | 上游原路径 | 本地 Lake 模块 | 本地仓库路径 | 上游 SHA-256 (LF) | 非 private theorem 数 |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.LineBundles` | `lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Ample/LineBundles.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.LineBundles` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Ample/LineBundles.lean` | `8902cce0c89cc147…` | 2 |
| 2 | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles` | `lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Line/Bundles.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Line/Bundles.lean` | `fe12c1d4e90a5e7e…` | 3 |
| 3 | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.Powers` | `lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/LineBundle/Powers.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.Powers` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/LineBundle/Powers.lean` | `6542e2078c649992…` | 4 |
| 4 | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.ModuleIsomorphisms` | `lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Local/ModuleIsomorphisms.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.ModuleIsomorphisms` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Local/ModuleIsomorphisms.lean` | `1c66d60dc7a6fe06…` | 2 |
| 5 | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.MultilinearRestriction` | `lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/MultilinearRestriction.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.MultilinearRestriction` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/MultilinearRestriction.lean` | `c543efa2d141fc37…` | 7 |
| 6 | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.Nonvanishing` | `lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Power/Nonvanishing.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.Nonvanishing` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Power/Nonvanishing.lean` | `8baea834291c6fef…` | 4 |
| 7 | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.Nonvanishing` | `lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Section/Nonvanishing.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.Nonvanishing` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Section/Nonvanishing.lean` | `17209f2e86db4107…` | 7 |
| 8 | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.Isomorphisms` | `lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Tensor/Isomorphisms.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.Isomorphisms` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Tensor/Isomorphisms.lean` | `ddd468dd10a3fbfc…` | 6 |
| 9 | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.Powers` | `lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Tensor/Powers.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.Powers` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Tensor/Powers.lean` | `2e692df6fd2bffbf…` | 7 |
| 10 | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.TensorRestriction` | `lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Tensor/TensorRestriction.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.TensorRestriction` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Tensor/TensorRestriction.lean` | `9bd4212de8a52c67…` | 3 |
| 11 | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.Maps` | `lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/TensorPower/Maps.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.Maps` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/TensorPower/Maps.lean` | `75307bb407d39bb2…` | 7 |
| 12 | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.PowerSheaf` | `lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/TensorPower/PowerSheaf.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.PowerSheaf` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/TensorPower/PowerSheaf.lean` | `c8a12d6cf16c7890…` | 2 |
| 13 | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.Presheaf` | `lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/TensorPower/Presheaf.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.Presheaf` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/TensorPower/Presheaf.lean` | `225fe62be1721368…` | 2 |
| 14 | `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.RestrictionMaps` | `lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/TensorPower/RestrictionMaps.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.RestrictionMaps` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/TensorPower/RestrictionMaps.lean` | `5ba1b23ca82bca45…` | 6 |
| 15 | `OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenCounit` | `lean/OAI/AlgebraicGeometry/Quotients/FiniteDescent/OpenCounit.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenCounit` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/Quotients/FiniteDescent/OpenCounit.lean` | `6e1b13e0027ae602…` | 5 |
| 16 | `OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenModule` | `lean/OAI/AlgebraicGeometry/Quotients/FiniteDescent/OpenModule.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenModule` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/Quotients/FiniteDescent/OpenModule.lean` | `4a21249b3324e963…` | 1 |
| 17 | `OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenPullbackIs` | `lean/OAI/AlgebraicGeometry/Quotients/FiniteDescent/OpenPullbackIs.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenPullbackIs` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/Quotients/FiniteDescent/OpenPullbackIs.lean` | `7448a783964cf556…` | 7 |
| 18 | `OAI.AlgebraicGeometry.Quotients.FiniteDescent.PullbackSectionRestrict` | `lean/OAI/AlgebraicGeometry/Quotients/FiniteDescent/PullbackSectionRestrict.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.Quotients.FiniteDescent.PullbackSectionRestrict` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/Quotients/FiniteDescent/PullbackSectionRestrict.lean` | `8eb0b3c32ba61650…` | 2 |
| 19 | `OAI.AlgebraicGeometry.Quotients.FiniteDescent.Seesaw` | `lean/OAI/AlgebraicGeometry/Quotients/FiniteDescent/Seesaw.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.Quotients.FiniteDescent.Seesaw` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/Quotients/FiniteDescent/Seesaw.lean` | `7858bdfc753fe082…` | 0 |
| 20 | `OAI.AlgebraicGeometry.Quotients.FiniteDescent.StructurePullback` | `lean/OAI/AlgebraicGeometry/Quotients/FiniteDescent/StructurePullback.lean` | `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.Quotients.FiniteDescent.StructurePullback` | `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/Quotients/FiniteDescent/StructurePullback.lean` | `48a05fd1d5d196e4…` | 1 |

- 闭包内非 `private` 的 `theorem` 总数：**78**；`private theorem` 共 **5** 个（`OpenPullbackIs` 中 3 个、`Section.Nonvanishing` 中 2 个），因私有名称带 `_private` 内部前缀，不放入 `#print axioms`。
- 与并行移植的 `IdealCoeffBC` 包（11 个模块：`HilbertConstruction.Affine/Closed/ClosedFamily/Projective` 及 `HilbertScheme.Presentations.*`）经模块全名与目标文件路径核对**零重叠**，不修改其任何模块文件。

## 4. 代码转换与忠实性核验

1. 20 个上游原文件均无自带版权头，故统一在文件第一行（`import` 之前）插入普通块注释 `/- ... -/` 溯源块，写明上游仓库、精确 commit、上游模块与原路径、上游 SHA-256、OpenAI 版权与 Apache-2.0 许可（指向 `NOTICE` 和 `LICENSES/Apache-2.0.txt`）以及修改范围声明。
2. 仅用正则 `^(import\s+|public import\s+)(OAI\.[^\s]+)`（`re.M`）把 `OAI.*` 内部导入改写为 `BirkarProblem6.Vendor.OAI.*`；`Mathlib.*` 导入保持不变。所有 20 个移植文件的全部内部导入在 20 模块闭包内闭合（本地模块集合 = 被改写导入集合的闭包），且每个移植文件都直接列入根模块 `BirkarProblem6.lean` 的 `import`。
3. 除上述 `import` 行与文件顶部溯源注释外，其余每一行（`namespace`、`noncomputable section`、`open`、`variable`、`set_option`、全部 `def`/`abbrev`/`structure`/`theorem`/`instance` 及证明脚本）与上游 LF 文本**逐行字节一致**；命名空间仍为 `OAI.*`，声明全名前缀不变。
4. 全部 20 个移植文件（含注释与代码）经正则 `\b(sorry|admit|axiom|implemented_by|extern)\b` 检查均为零命中；本地未运行任何 `lake`/`lean`，编译与 `gate.sh` 验证完全交由 GitHub Actions `Lean Action CI` 执行。
5. `lakefile.toml` 对本库设置 `autoImplicit = false`、`relaxedAutoImplicit = false`：已静态核查全部声明的变量均来自显式 `variable` 声明或局部显式 binder，不依赖隐式自动绑定。

## 5. `Audit.lean` 审计声明全名清单

共加入 **37** 条 `#print axioms`：包含主模块公开核心声明 `SeesawDescent.trivial`（`def`，`Seesaw.lean` 唯一的顶层公开计算/构造声明）、它直接调用的核心结论 `OpenCounitDescent.counit` 及其完整余单位论证链，以及闭包内其它核心公开 `theorem`（非 `private` 的 `theorem` 共 **36** 个，另加 1 个主模块公开 `def`，总计 37 条）。全部名称由 Python 解析 `namespace`/`section`/`end` 栈（正确处理嵌套命名空间、`noncomputable section` 无名 `end` 与相对点分声明名）生成，并与文件内全部交叉引用解析交叉核对。

来自 `OAI.AlgebraicGeometry.Quotients.FiniteDescent.Seesaw`：

- `OAI.AlgebraicGeometry.Quotients.FiniteDescent.Seesaw.Construction.SeesawDescent.trivial`（公开核心 `def`（主模块 seesaw 构造））

来自 `OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenCounit`：

- `OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenCounit.Construction.OpenCounitDescent.structure_counit`（非 private `theorem`）
- `OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenCounit.Construction.OpenCounitDescent.trivial_counit`（非 private `theorem`）
- `OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenCounit.Construction.OpenCounitDescent.counit_square`（非 private `theorem`）
- `OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenCounit.Construction.OpenCounitDescent.restricted_counit`（非 private `theorem`）
- `OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenCounit.Construction.OpenCounitDescent.counit`（非 private `theorem`）

来自 `OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenModule`：

- `OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenModule.Construction.OpenModuleBaseChange.moduleOpenBaseChangeIso_hom_app`（非 private `theorem`）

来自 `OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenPullbackIs`：

- `OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenPullbackIs.Construction.OpenPullbackSquare.openBaseChangeMap_app`（非 private `theorem`）
- `OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenPullbackIs.Construction.OpenPullbackSquare.restrict_map_app`（非 private `theorem`）
- `OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenPullbackIs.Construction.OpenPullbackSquare.restrictedUnit_isIso`（非 private `theorem`）
- `OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenPullbackIs.Construction.OpenPullbackSquare.openBaseChangeMap_isIso`（非 private `theorem`）
- `OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenPullbackIs.Construction.OpenPullbackSquare.rightMate`（非 private `theorem`）
- `OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenPullbackIs.Construction.OpenPullbackSquare.map_app`（非 private `theorem`）
- `OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenPullbackIs.Construction.OpenPullbackSquare.unit_square`（非 private `theorem`）

来自 `OAI.AlgebraicGeometry.Quotients.FiniteDescent.PullbackSectionRestrict`：

- `OAI.AlgebraicGeometry.Quotients.FiniteDescent.PullbackSectionRestrict.Construction.PullbackSectionCoefficients.restrict`（非 private `theorem`）
- `OAI.AlgebraicGeometry.Quotients.FiniteDescent.PullbackSectionRestrict.Construction.PullbackSectionCoefficients.naturality`（非 private `theorem`）

来自 `OAI.AlgebraicGeometry.Quotients.FiniteDescent.StructurePullback`：

- `OAI.AlgebraicGeometry.Quotients.FiniteDescent.StructurePullback.Construction.StructurePullbackValues.apply`（非 private `theorem`）

来自 `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.LineBundles`：

- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.LineBundles.sectionNonvanishing_of_isIso`（非 private `theorem`）
- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles.LineBundle.trivial_isAmple`（非 private `theorem`）

来自 `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles`：

- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles.LineBundle.pullbackClass_trivial`（非 private `theorem`）
- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles.LineBundle.pullbackClass_id`（非 private `theorem`）
- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles.LineBundle.pullbackClass_comp`（非 private `theorem`）

来自 `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.Powers`：

- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.Powers.structureModule_isTensorPower`（非 private `theorem`）
- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles.LineBundle.tensorPower_isTensorPower`（非 private `theorem`）

来自 `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.ModuleIsomorphisms`：

- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.ModuleIsomorphisms.moduleMap_isIso_of_locally`（非 private `theorem`）
- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.ModuleIsomorphisms.moduleMap_isIso_iff_locally`（非 private `theorem`）

来自 `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.Nonvanishing`：

- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.Nonvanishing.isIso_restrict_map_iff`（非 private `theorem`）
- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.Nonvanishing.sectionNonvanishing_le_tensorPowerSection`（非 private `theorem`）

来自 `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.Nonvanishing`：

- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.Nonvanishing.sectionNonvanishing_pullback`（非 private `theorem`）

来自 `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.Powers`：

- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.Powers.isTensorPower_one`（非 private `theorem`）
- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.Powers.IsTensorPower.unique`（非 private `theorem`）

来自 `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.TensorRestriction`：

- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.Powers.IsTensorPower.restrict`（非 private `theorem`）
- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.Powers.IsTensorPower.pullback_of_isOpenImmersion`（非 private `theorem`）

来自 `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.PowerSheaf`：

- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.PowerSheaf.tensorPowerModule_isTensorPower`（非 private `theorem`）
- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.PowerSheaf.tensorPowerHomEquiv_postcomp`（非 private `theorem`）

来自 `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.Maps`：

- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.Maps.tensorPowerMap_id`（非 private `theorem`）

来自 `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.RestrictionMaps`：

- `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.RestrictionMaps.tensorPowerRestrictIso_naturality`（非 private `theorem`）

## 6. 许可证与署名边界

- 本移植的 20 个 `.lean` 文件适用 **Apache License 2.0**，版权归上游 OpenAI（`Copyright (c) 2026 OpenAI. All rights reserved.`）。
- 本仓原创贡献适用 `MITNC-1.0`（`MIT + NO CLAUDE License`）；Apache-2.0 移植文件**不**被重新许可为 `MITNC-1.0`。
- `LICENSES/Apache-2.0.txt` 已在 `main` 上（由先前移植建立，与上游 `LICENSE` 对应），本次**未**重复创建或修改。
- `NOTICE` 保留原有全部内容（包括已合入的 `LocalMultiplier` 通知），在末尾**追加**独立通知块 `Additional third-party notice: OpenAI math Seesaw bundle port (Apache License 2.0)`，逐一列出 20 个上游原路径与本地对应路径、精确 commit、OpenAI 版权与 Apache-2.0 许可边界。

## 7. 对 P2 / P4 seesaw 重构的支撑说明

- **P2（薄复用层）**：本包以 `Scheme.{u}` 通用宇宙多态形式提供线丛、张量幂泛性质、非消失开集及有限下降/余单位论证工具，零额外前提修改、零自定义公理，直接扩充根模块导入面供后续模块调用。
- **P4（`R_2(L)` §3.1 闭合与 seesaw 线丛下降）**：
  1. `OpenModuleBaseChange` / `OpenPullbackSquare` 给出开子概形上推出与限制/拉回的自然同构与可逆基变换映射（`openBaseChangeMap_isIso`、`map_app`），是把底空间开集上的局部结论粘贴到全局的核心接口；
  2. `OpenCounitDescent.counit` 把“局部 `f_* O_X = O_S` + `M` 在底开集原像上局部平凡”转化为伴随余单位 `f^* f_* M ≅ M` 的整体同构；
  3. `SeesawDescent.trivial` 在此基础上利用带截面的平凡化条件（`s ≫ f = 𝟙`、`s^* M ≅ O_S`）构造 `M ≅ O_X`，正是线丛 seesaw 论证（纤维/截面上同构 ⇒ 相差底空间拉回 `p^* N`）的关键代数几何步骤，可与本仓已有的 `RelativePicLevelBridge.lean`（seesaw-to-quotient 桥）及 Aglib `Curves/Picard/*` 对接。

> **⚠️ 历史文档提醒**：本文为手工维护的历史快照，其中文件数、声明数、PR 号与状态汇总可能已过期或与最新 `main` 不符。**仓库实时事实源仅为 [`docs/FILE_MAP.md`](FILE_MAP.md)（由 `python3 scripts/repo_audit.py --write` 生成）、`BirkarProblem6/**/*.lean` 源码、`Audit.lean` 及 GitHub Actions CI。**

# HANDOFF.md — 交接包（Birkar Problem (6) · Weierstrass 椭圆 CY3 上的 functorial divisor rule）

> **Handoff package** — 交接给"下一轮（云端 / 新 agent / 未来的我）"的**唯一入口**。
>
> **读法（5 行，别跳过）**
> 1. 先读本文 §1 快照与 §3 状态一览，**别把 `[CONDITIONAL]` / `[FALSE]` / `[OPEN]` / `[INPUT]` 说成"已证"**——这是本仓最严重的事实错误（口径见 `docs/PROPOSITIONS.md` §0）。
> 2. `[PROVED]` 一律指**仓内 Lean 定理**，经 `gate.sh` 审计（axiom-free 或只用 `propext`/`Classical.choice`/`Quot.sound`）。不是"我们相信"。
> 3. **本地不跑 Lean**（见 §5.6）；CI 是我们的编译器。改 Lean 一律走 PR。
> 4. 写文档 / 提 PR 的前置：`docs/README.md`（索引）→ `docs/PROPOSITIONS.md` §6（状态）→ `docs/FutureWork.md`（任务账本）。
> 5. 快照时间 **2027-01-01**（UTC+8 23:2x）。数字以本文 §1 为准；再往后请自己复核 `gh api`。

---

## 0 目标与定位（positioning）—— B6 是纲领，不是判据

**Birkar Problem (6)**（`arXiv:2612.25799`，*Functorial divisor rules*）要求的是：

> **Find new geometric constructions**（找到**新的几何构造**），其产物是**除子规则**（divisor rule），并且
> **必须超出**（beyond）**jet evaluation / principal parts / Wronskian** 这三类已知机制。

**这是本项目的定位，也是最容易说错的一句：**

- 我们**不是在**"回答一个可以用是/否判定的问题"，而是**在造一套体系**——把"什么样的规则才算一个 functorial divisor rule"这件事**形式化**，然后用它去**造构造 / 证不可能**。
- 我们造的体系（本仓的骨架，四条腿）：
  1. **三条公理 A1–A3**（functoriality / geometricity / 与判别式的契约）——`[PROVED]` 的部分 + 明确的"哪一句是假的口径"（P01–P05）。
  2. **判别式的三个侧面**（几何侧面 / 代数侧面 / 算术侧面）——P06–P11。**三侧面是 B6 的"新"的落点**：它不是 jet/Wronskian 的路子。
  3. **阈值（thresholds）与精确数**——十类 Kodaira 阈值表、`1/60`、`1/3444`、`1/636`、`1/32` 等（P12–P21）。
  4. **机检（machine check）**——`gate.sh` + `Audit.lean`（零 `sorry`、公理审计、计数一致），让"已证"有客观含义。
- **因此本仓现在的真实状态是**：**体系已成形并可机检；B6 本身（一个新构造，或一个不可能性定理）仍未交付**。
  下一步要走哪条路，见 `docs/LEVEL3-AGENDA.md`（月度路线图）。

**术语中英对照（Key terms）**

| 中文 | English | 本仓落点 |
|---|---|---|
| 除子规则 | functorial divisor rule | `BirkarProblem6/Rules/*.lean` |
| 三条公理 A1–A3 | axioms A1–A3 | P01–P05；`Props/AxiomsA3.lean` |
| 判别式三侧面 | three sides of the discriminant | P06–P11；`paper30b/sec0.tex` |
| 阈值 / 精确数 | thresholds / exact constants | P12–P21；`docs/FTheoryEllipticRuleAndLctAudit.md` |
| 去标记 | de-marking | P31–P39；`StringTheory/WeierstrassCY3DemarkingResidual*.lean` |
| 端口（移植） | port (ported from `constantterm/gln`) | `BirkarProblem6/Ports/**` |
| 门禁 | gate | `gate.sh`；CI job `gate (full build + axiom audit)` |
| 公理审计 | axiom audit | `Audit.lean` |

---

## 1 快照（snapshot, 2027-01-01）

**Lean 仓 `id5463/birkar-2612-25799-problem6`**（public）

| 项 | 值 |
|---|---|
| `main` | `604cc403a1ac5dbdc5bdf70499d3aa7a1db9f8ea`（2027-01-01T15:20:04Z） |
| `main` 的提交 | `Merge pull request #129 from id5463/agent/trim-vendor` |
| CI run | `53157835092`，`conclusion=success` |
| **gate 行（当前 main）** | `OK: Scanned 456 Lean files; zero sorry/admit/axiom/implemented_by/extern in code.` |
| | `OK: Audited 3438 declarations (120 axiom-free, 3318 using only subsets of ['Classical.choice', 'Quot.sound', 'propext']).` |
| 上一个 main（trim 前） | `a629e9e72cbc98f58f6025522ab7d63071ced499`，run `53156626113`：**489** files / **3439** declarations（119 / 3320） |
| PR 范围 | **#27 – #129 全部 merged**（#27 = `feat(Core): section-discriminant rule kσ + p π^*Δ as a FunctorialDivisorRule`，本体系的起点）；仓内 closed PR 总数 129 |
| 开着的 PR | **0** —— #129 的 trim 经 owner 确认保留（「可以删，但是必须确保其他的形式化证明能够跑通；可以更改他们的形式化证明；不能更改原有意思」），**#130 `revert-trim` 已关闭、未合并**；#131 已合并（= 本文档）。门禁稳定在 **452 / 3376** |
| tag | 无 |
| `.lean` 文件 | **457** tracked = 456（gate 扫描：`BirkarProblem6/**/*.lean` + 根 `BirkarProblem6.lean`）+ `Audit.lean`（**gate 不扫它**） |
| `Audit.lean` | **3438** 条 `#print axioms` 指令（== gate 解析出的 declaration 行数，见 §4.3）|

**#129 `agent/trim-vendor` 落地了什么**（43 files，+95 / −4593）：删 37 个未被引用的 `Vendor/OAI/...` 文件；同步改了
`BirkarProblem6.lean`、`Audit.lean`（−78 行）、`BirkarProblem6/Props/External.lean`（−38 行）。
⇒ 489→452 files / 3439→3376 declarations（#135 后 = **454 / 3423**；#137 后 = **455 / 3429**；#139 后 = **456 / 3438**）。**`Props/External.lean` 必须随 trim 同步**（见 §4.5）。

> ✅ **已决（2027-01-01）**：**#130 `revert-trim` 已关闭、未合并**。Owner 的决定是「可以删，但是必须确保其他的
> 形式化证明能够跑通；可以更改他们的形式化证明；只要他们调用的模块可能是没有用的，但是不能更改原有意思」；而 #129 的
> trim 没有改任何声明 / 定理 / 定义 / 公开名 / 证明体（只删 37 个无人引用的文件 + 两个无体聚合模块里的 `import` 行 +
> 63 条 AG 审计指令），所以**不需要** revert：`main` 保持在 trim 后的状态（其后的 PR 只改 `.md`），门禁
> **456 / 3438（120 axiom-free / 3318 standard）**，`Vendor/` = 264，`Props/External.lean` 已随 trim 同步。

**论文仓 `id5463/birkar-problem6-paper`**（public）

| 项 | 值 |
|---|---|
| `main` | `a1eb15da810247e82d5273d407517c7f5406f7c6`（2027-01-01T13:56:42Z） |
| 提交 | `tier4-proofs: PROPOSITIONS.md — Pic/Leray corrections from 10-pic-retraction-nl.md (56 P rows; mirror of docs/PROPOSITIONS.md main)` |
| 开着的 PR | 0（快照时刻）|
| tag | 无 |

**工具链（`lean-toolchain` / `lake-manifest.json`）**：`leanprover/lean4:v4.34.1`；`mathlib` rev `d13f23b723b8…`；
`Aglib`（`kangxyz/aglib`）rev `4f65be4eafa8…`；另有 `batteries/aesop/Qq/proofwidgets/importGraph/plausible/LeanSearchClient/Cli`。

---

## 2 资产地图（asset map）

### 2.1 Lean 仓结构（按 group 的 `.lean` 计数，快照时）

| Group | # files | 内容 / 角色 |
|---|---|---|
| `BirkarProblem6/Vendor` | 264 | vendored 外部代码（`Vendor/OAI/NumberTheory/` 259 + 5 个根下移植；`Vendor/OAI/AlgebraicGeometry/` 的 31 个 AG 文件与 6 个 ERH 文件已在 #129 trim 中删除） |
| `BirkarProblem6/StringTheory` | 76 | Weierstrass CY3 主战场：判别式契约、去标记 `Residual3`→`Residual6`、`1/3444` 证书、Hodge/config、模空间 |
| `BirkarProblem6/Ports` | 44 | 移植自 `constantterm/gln`：`Ports/Gln/{Resolution,Kodaira,FibreSections,…}` + `Ports/{Kodaira,Adjunction,Intersection,GlnGlobalSections,GlnLocallyClosedLocus}.lean` |
| `BirkarProblem6/Rules` | 28 | **规则层**：三条公理 A1–A3 的 `FunctorialDivisorRule` 实例与机制 |
| `BirkarProblem6/TensorGeometry` | 13 | 张量/算术侧的几何支架 |
| `BirkarProblem6/UsageB` | 10 | B-用法实例 |
| `BirkarProblem6/Props` | **9** | **CI 矩阵的 import-only 根**（见 2.2） |
| `BirkarProblem6/Core` | 5 | 基础定义（`FunctorialDivisorRule` 等） |
| `BirkarProblem6/`（顶层） | 2 | `ExternalCitations.lean`、`Problem6Instance.lean` |
| 根 | 2 | `Audit.lean`、`BirkarProblem6.lean`（总 import 根） |

### 2.1b 关键模块指名（"新规则"的表面在这里）

- **公理骨架**：`Core/DivisorRule.lean`（`FunctorialDivisorRule`，264 行）、`Core/FunctorialDivisorRulePoly.lean`（513 行；
  把严格等号换成 `DivIso` + 拟函子相干性 `divPullbackId`/`divPullbackComp`/`divPullbackMapIso`）；
  `Core/{NumericalData,WeierstrassSectionDiscriminantRule,WeierstrassPriceExample}.lean`。
- **`Rules/`（27 个文件）——造新构造就改这里**：`WeierstrassSectionDiscriminantRuleFull.lean` /
  `…Scheme.lean` / `WeierstrassCommonAmbientRule.lean` / `WeierstrassUnconditional.lean`（主规则与无条件版）；
  `WeierstrassA3Loci.lean`（`A3Mem`/`A3OpenLocus`/`LiteralA3`）、`WeierstrassA3Maximality.lean`（A3 极大性 `multBaseOpens_maximal`）、
  `WeierstrassOpenSubfunctorA3.lean`、`WeierstrassFamilySlcAndLiteralA3.lean`（`minOpens46` 在这里）、
  `WeierstrassKodairaStrata.lean`、**`WeierstrassMultStratification.lean`**、`WeierstrassNodalSLC.lean`（判别式分层 ↔ Kodaira 型，
  **候选方向 1 的支点**）；`PrincipalPartsAndForms.lean`（**principal parts 一侧——B6 的"不得超出"对象之一直接在这里**）、
  `CokernelAndMinors.lean` / `SmithNormalForm.lean`（Sylvester/SNF/Fitt₀）、`FunctionFieldHeight.lean`（算术侧面）、
  `RuleComparisonAndHigherDiag.lean`（**规则对比 / 高维对角——判"新"的现成工具**）、
  `CartierDivisorRuleInstance.lean` / `CartierDivisorSum.lean` / `CartierZeroRule.lean` / `CartierZeroDivisorSum.lean`
  （注意：这是 **Cartier 除子**的规则，**不是** char-p Cartier 算子）、
  `WeierstrassInfinitySection*.lean`（6 个，无穷远截面除子的链）。
- **`StringTheory/`（76）——几何主战场**：`WeierstrassDemarkingCore.lean`、`WeierstrassDemarkingHdeg.lean`、
  `WeierstrassCY3DemarkingResidual{2,3,4,5}.lean`（**`Residual6` 是 `Residual5.lean` 里的结构，不是独立模块**）、
  `WeierstrassResidual3Minimality.lean`、`WeierstrassResidualGeometricBridge.lean`、
  `WeierstrassModuliAndHigherDim.lean`（`M_{1,1}`、稳定子）、**`BridgelandAndFourierMukai.lean`**（**候选方向 2 的支点**）、
  `WallCY3Intersection.lean`（Wall 契约）、`WeierstrassJetCartierBridge.lean`、`WeierstrassNumericalAlignment.lean`、
  `Cy3LctExhaustive3444.lean` / `Cy3WeightedBlowupLct.lean`（`1/3444` 证书）、
  `WeierstrassSigmaH0Sheaf.lean`（`weierstrassPushSheafH0_eq_one` 等）、`WeierstrassSchemeDemarkingModel.lean`。
- **`Ports/`（44）**：`Ports/Kodaira.lean` + `Ports/Gln/Kodaira/*`（12 文件，`Kodaira`（`components`/`depth`）、`toKodairaFiber`、
  `Tate`、`tate_exists`、`ordDelta_toKodairaFiber_*`、`not_depth_of_isMinimal` —— **候选方向 7 的支点**）、
  `Ports/Gln/Resolution/**`（blow-up）、`Ports/Gln/FibreSections/**`、`Ports/GlnGlobalSections.lean`、`Ports/GlnLocallyClosedLocus.lean`、
  `Ports/{Adjunction,Intersection}.lean`。
- **`TensorGeometry/`（13）**：HMTC 实例与价格/高度（`HMTCNumberFieldInstances`、`HMTCSharpness`、`ATGFiveGaps`、`ColdPrice*Bridge`）。
- **`UsageB/`（10）**：`BirkarProblem6Synthesis.lean`、`UnifiedPipeline.lean`、`EllipticPnBirkarCore.lean`、`OpenAISync*.lean`（用法示例与外部同步）。
- **`Vendor/`（264）**：vendored 外部件（`Vendor/OAI/...`、`Vendor/LogPairs`）。**删之前先 grep 引用**（§4.5）。

### 2.2 `Props/` 九分组（CI 矩阵；`lake build --rehash BirkarProblem6.Props.<Group>`）
| 组 | 文件大小 | 本轮构建秒 | 覆盖 |
|---|---|---|---|
| `AxiomsA3` | 2.8 KB | 6.6 s | P01–P05（三条公理 + 开轨迹） |
| `KodairaStrata` | 1.1 KB | 4.9 s | 十类 Kodaira 分层 / 阈值 |
| `Thresholds` | 1.1 KB | 4.4 s | 阈值与精确数（含 `1/60`、`1/3444`） |
| `DeMarking` | 1.7 KB | 7.1 s | `Residual3`→`Residual6` 去标记 |
| `DelPezzo` | 1.4 KB | 4.3 s | del Pezzo 10 基 / `NS(Bl_r ℙ²)` 格侧 |
| `CY3Geometry` | 2.6 KB | 5.5 s | CY3 几何（含 `WeierstrassPushforwardZero`、`WeierstrassFamilyBaseFlat`） |
| `Price` | 2.0 KB | 4.0 s | 算术侧面（价格/高度） |
| `Ports` | 3.4 KB | 4.9 s | 移植层 |
| `External` | 23.5 KB | 3.8 s | 外部件（G/A 引用、外部输入；**trim 时必须同步**） |

组内构建 **3.8–7.1 s**（矩阵 9 个 runner 并行；`timeout-minutes: 45`，`fail-fast: false`）。
`gate` job 另跑全量 `lake build --rehash` + `bash gate.sh`。

### 2.3 `docs/` 列表（不参与 gate；增删不改门禁数字）

| 文件 | 大小 | 内容 |
|---|---|---|
| `docs/README.md` | 2.4 KB | 索引（含证据等级 `[R]/[D]/[H]/[G]` 与 `C3→C0` 强度刻度指针） |
| `docs/PROPOSITIONS.md` | 81 KB | **命题账本**：56 条 P（P01–P56），中文陈述 + English statement + Lean 锚点 + 状态 + 证据 + 依赖；§6 是状态汇总 |
| `docs/FutureWork.md` | 182 KB | **任务账本**：优先级 backlog Tier 1→Tier 4、逐项状态、PR 号、模块名、门禁快照历史 |
| `docs/NOVELTY.md` | 44 KB | **为什么是新的**：N1–N14 + 逐条"缺席证据"（跑过哪些检索）+ 明确承认的先验 |
| `docs/EVIDENCE.md` | 34 KB | **为什么是正确的**：门禁协议、逐条 Lean 声明与审计行、交叉核对、**未验证/不算验证清单** |
| `docs/FTheoryEllipticRuleAndLctAudit.md` | 47 KB | 十类 Kodaira 阈值、`1/(72m+60)`、`1/3444`、§12 枚举、`g_3444` 系数来源 |
| `docs/NaturalLanguageProofs_CB_Leray_MathQ1Q3.md` | 37 KB | 自然语言证明：$C(B)$ 的 Néron–Lang 边界、`R¹π_*` / Leray 两列、Math Q1–Q3 |
| `docs/g3444_certified.json` | 2.2 KB | $g_{3444}\in\mathbb Z[s,t,u]_{18}$ 系数表（116 键 `"P,Q"`） |
| `docs/tier4-proofs/` | 00–12 + README | Tier-4 档案镜像（**见 2.4：13 不在其中**） |
| `docs/archive/LogPairsAglibDraft.lean.txt` | 81 KB | 归档 WIP 草稿（`.txt`，不参与 gate） |

### 2.4 Tier-4 档案 `docs/tier4-proofs/`（00–13；十三篇）

| 文件 | 主题 | 状态（一句话） |
|---|---|---|
| `00-conditional-proofs.md` | 条件证明汇编（~295 KB）：7 项各写成"假设⟹结论"；附录 A 把 49 条假设去重成 14 条 | 汇编 |
| `01-pic-surjectivity.md` | `Pic(X_{f,g}) →⁺ ℤ²` 的满射 / 收缩 | **满射句 = 假（有反例）**；**收缩 = 正确形态** |
| `02-r1-pushforward-leray.md` | `R¹π_*𝒪_X`、Leray 谱序列、`h^{0,q}(X)` | **可证-条件（C2）**，缺 Aglib 的 `rightDerived`/两列 Leray |
| `03-klt-slc-openness.md` | 族层 `IsSlc`/`IsKlt` 开性 | **可证-条件（C1/C2）**，缺 scheme 级可求值谓词 + `Flat` 粘合 |
| `04-uniform-delta3.md` | 一致 `δ₃`（T3-c） | **朴素表述 = 假（两机制）**；有界类版本 open |
| `05-torelli-moduli.md` | Torelli / 模空间 | **数学 open（C0）**；对象都不在库里 |
| `06-hodge-diamond.md` | Hodge 菱形 `(2, 272)`、`e=−540` | 边 C2、中间两行 C1 |
| `07-ns-blowup-delpezzo.md` | `NS(Bl_r ℙ²)=I_{1,r}` 几何实例化 | **格侧无条件 `[R]`**；几何侧 C2 |
| `08-newton-edge-general.md` | 一般 Newton 边分类 v2（修正版） | 把 `(4,6)`-极小方向读对：地板是 **`1/60`**，不是 `1/3444` |
| `09-delta3-standard-source.md` | `δ₃>0` 的"标准来源"引用链 + 引用卫生 | 谁真给了什么、谁没给 |
| `10-pic-retraction-nl.md` | `Pic` 收缩 + `R¹π_*𝒪_X=𝒪_B(−3)` 两列 Leray（自足定稿） | 含 Aglib 已有机器清单、char 2 每根纤维奇异（新算）|
| `11-external-inputs-G-A.md` | 外部输入 G / A 的逐字原文定位 | `openai/math` `a2bbc6fd79`：`main.tex:1297`（G）、`:215`（A） |
| `12-delpezzo-hodge-table.md` | del Pezzo 10 基 Hodge 表 | `h^{1,1}=r+2`、`h^{2,1}=272−29r`、`e=−60d`；`h¹(T_B)=max(0,2d−10)` 修正在 `r=5..8` 补 `10−2d` |
| **`13-delta3-final-value.md`** | **`δ₃(ℙ²)=1/60` 定稿**（见 2.5） | **本 PR 才入库**（此前只在本地 `I:\birkar-paper-draft\t4-proofs\`） |

> ⚠️ **快照时 `docs/tier4-proofs/` 与论文仓 `tier4-proofs/` 都只到 `12`**；`13` 由本 PR 补入 Lean 仓并镜像到论文仓。
> 档案索引 `docs/tier4-proofs/README.md` 的 §1/§2 两张表仍停在 `08`–`12` 第二批，**`13` 以本文 §2.4 为准**（README 未改，避免与并发 agent 冲突）。

### 2.5 关键结果状态（`δ₃(ℙ²) = 1/60`，dossier `13`）

- **类**：$\mathcal C=\{\deg f\le 12,\ \deg g\le 18,\ \Delta=4f^3+27g^2\not\equiv 0,\ \neg(\operatorname{ord}_0f\ge 4\land \operatorname{ord}_0g\ge 6)\}$（最后一项 = 原点 `(4,6)`-**极小**的正确读法）。
- **值**：$\boxed{\delta_3(\mathbb P^2)=1/60}$ **在 $\mathcal C$ 上**。
- **下界 $1/60$**：两条初等乘法界 + 仓内 $\nu\ge\min(3x,2n)$；无抵消支 $\sigma\ge\frac1{60}+\frac1{2n}$（$g$-侧）/ $\frac1{36}+\frac1{3x}$（$f$-侧），**严格 $>1/60$**；抵消支被次数界截断（$I^*_{m-2}$，$m\le12$，表值 $\ge1/32$）。
- **上界（取到族）**：$f\equiv 0$，$g$ = 18 条一般位置直线、**恰 5 条过 0**（局部 $g=t^5$，纤维型 $II^*$）；权 $w_j=(10j,15j,1,6j)$ 给
  $A=j+1$、$w_j(\Delta)=60j$、$\nu=60j$、$\sigma(w_j)=\dfrac{j+1}{60j}=\dfrac1{60}+\dfrac1{60j}\downarrow\dfrac1{60}$。
- **纤维层精确取到**：$II^*$ 的 $\delta\text{-}lct=(1/6)/10=1/60$，是十类里**唯一**取 $1/60$ 者。
- **旧数字的和解**：`1/3444` = **Newton 边穷尽地板，但它落在非极小一侧**；类内序为 `1/12 > … > 1/36 > 1/32 > 1/60`；
  旧的 `1/72 > 1/636 > 1/3444` 排序**作废**；**有界但非极小 ⇒ $\delta_3=0$**。
- **别混淆三个角色**（dossier §1.1）：$(V1)$ 绝对下确界（**假**）、$(V2)$ 有界类、$(V3)$ 纤维层。

### 2.6 `paper30b` 节 ↔ 文件映射（96 页；`sec0`=§1 … `sec7`=§9）

| 论文节 | 文件 | 内容 / 对应 P |
|---|---|---|
| §1 引论：判别式的三个侧面 | `sec0.tex` | P06–P10（三侧面）；P01 |
| §2 设定：$X_{f,g}$ 与判别式 | `sec1.tex` | P22、P28 |
| §3 规则与三条公理 | `sec1.tex:63` | **P01–P05**（A1–A3 + 开轨迹） |
| §4 几何侧面：真概形模型、结构恒等式与体积 | `sec2.tex` | P28、P23；P01（A1/A2 几何内容） |
| §5 几何侧面的取值：阈值、碰撞与反例 | `sec3.tex` | **P12–P21、P51**；§5 末 = P27、P40–P44 |
| §6 代数侧面：判别式、射流与余核 | `sec4.tex` | **P07、P08**（Sylvester/SNF/Fitt₀）；N8 |
| §7 算术侧面：价格、高度与算术张量界 | `sec5.tex` | **P09、P10、P21**；外部主定理 = **P11** |
| §8 去标记：真概形层上的唯一性 | `sec6.tex` | **P31–P39** |
| §9 边界、逆向与冻结支线 | `sec7.tex` | P25–P30、P39、P44、P52–P54 + P11 目录 |
| 附录 A | `appendixA.tex` | 附录 |
| 参考文献 | `refs.tex` | 内联 `thebibliography` |

**论文仓路径**（`id5463/birkar-problem6-paper`）：`README.md`、`paper30b/`（14 文件，与本地 `I:\birkar-paper-draft\paper30b\`
**逐字节相同**：blob sha 已比对）、`paper30/`（30 页姊妹篇）、`manuscript/`（166 页完整稿）、`draft/paper-draft.md`、
`docs/{README.md,TheoremsInventory.tex,UnifiedDivisorRules.tex}`、`tier4-proofs/`（镜像）。

**Round 5**：快照时**没有**在飞的 paper PR（0 开 PR）；`main.pdf` 仍是 **96 页**。

---

## 3 已证 / 条件 / 假 / 开 一览（务必按此引用）

权威来源：`docs/PROPOSITIONS.md` §6。

| 状态 | 条数 | P 号 |
|---|---|---|
| **`[PROVED]`** | **41** | P01、P02、P04、P05、P06–P10、P12–P18、P20、P21、P22、P23、P24、P27、P28、P29、P31、P33–P36、P38–P43、P45–P50 |
| **`[CONDITIONAL]`** | **5** | P25（**库有机器、本仓未接**）、P26、P32、P37、P44 |
| **`[FALSE]`** | **4** | P03（等号句）、P30（`Pic` 满射）、P51（无次数界的一致 `δ₃`）、P55（`Pic` 满射汇总行） |
| **`[OPEN]`** | **4** | P19（作为定理）、P52（有界类 `δ₃>0`）、P53（三重 Torelli/粗模空间）、P54（族层 `IsSlc`/`IsKlt` 开性） |
| **`[INPUT]`** | **2** | P11（G = ATG Cor 5.9、A = SimAdelic Thm 1.3）、P56（G/A 汇总行） |
| 合计 | **56** | P01–P56 |

- **17 行同时带 2–3 个状态标签**（同一条的不同读法/层）：P01、P02、P03、P14、P16、P24、P25、P30、P31–P36、P44、P54、P55 —— 按行内文字读，别只读第一个。
- **H 组六行（P51–P56）是"不能当已证说"的完整清单**。
- **新颖性**：`docs/NOVELTY.md` **N1–N14**（主结果表 + Lean 锚点 + 缺席证据 + 可证伪检查 + 明确承认的先验）。

**Tier-4 七项封存项状态**（`docs/tier4-proofs/README.md` §2）：

| 项 | 状态 | Lean 已做到哪 |
|---|---|---|
| `01` Pic 满射性 / 收缩 | 满射句**假**（显式反例）；收缩 `(S-split)` 正确 | `weierstrassPicHom`；收缩 `r(P)=(P\cdot F,\ P\cdot\ell+3P\cdot F)`，`r∘weierstrassPicHom=id` **尚未 Lean 化** |
| `02` `R¹π_*`/Leray | **条件 C2**，待接 Aglib | 本仓 `q\ge1` 的层机器 **0 条**；数值强制路线可到 C3 |
| `03` 族层 `IsSlc`/`IsKlt` 开性 | **C1**（纤维 C2） | 纤维层证书齐（十类表、`kodaira_delta_lct_ge_one_sixtieth`、21 条 `disjoint_*`）；缺 scheme 级可求值谓词 |
| `04` 一致 `δ₃` | 朴素表述**假**（M1/M2 两机制）；有界类是 `13` 的 `1/60` | `codimTwo_no_uniform_lct_lower_bound`、`fNeZero_cancellation_ratio_unbounded` |
| `05` Torelli / 模空间 | **数学 open（C0）** | 但 `M_{1,1}(k)\cong\mathbb A^1_j(k)$、`Z²` 数值 Torelli 是 `[R]` |
| `06` Hodge 菱形 | 边 C2、中间两行 C1 | `(h^{1,1},h^{2,1},e)=(2,272,-540)`（ℙ²）|
| `07` `NS(Bl_r ℙ²)=I_{1,r}` | 格侧 `[R]` 无条件；几何侧 C2 | PR #114，81 条声明（`gram_delPezzoLattice`、`dpK_self`、`card_minusOneFinset`、`card_rootFinset` …）|

**13 之后的边际事实（新）**：char 2 下**每根纤维几何奇异**；$p=3$ 判据；`Pic` 反例族正确读法 = 常族沿 K3 双覆盖的**二次挠**，$\mathrm{MW}=E_0[2]$（有限全挠），该例**只**证 $\operatorname{Pic}(X)\ne\mathbb Z^2$，**秩仍 2**（"秩 $\ge3$" 要另用非挠机制并需 `[H]`）。

**Lean 最近落地的两件**：`WeierstrassPushforwardZero`（$\pi_*\mathcal O_X\cong\mathcal O_B$，d=0 推前特化，PR #120）
与 `WeierstrassFamilyBaseFlat`（LFP 环核心 `(O3)`，PR #127），均已进 `Props/CY3Geometry`（PR #125 同步）。

---

## 4 工具与约定（别重新踩）

1. **门禁 `gate.sh` 三步**（CI job `gate (full build + axiom audit)`）：① 剥注释/字符串后扫 `sorry|admit|axiom|implemented_by|extern`；
   ② `lake env lean Audit.lean` 跑 3438 条 `#print axioms`；③ 解析输出、只允许 `propext`/`Classical.choice`/`Quot.sound`，
   并**交叉核对** directive 数 == 解析行数。**改了 `Audit.lean` 的指令数就必须同步改扫描结论**——否则 gate 会以"declares N directives but only M parsed"失败。
2. **`gate.sh` 的扫描范围**：`BirkarProblem6/**/*.lean` + 根 `BirkarProblem6.lean`（**不含 `Audit.lean`、不含 `docs/`**）。
   所以 453 tracked `.lean` = 452 scanned + `Audit.lean`。`docs/` 的增删**不改变**门禁数字。
3. **`native_decide` 不在禁止 token 表里**——正则只有那五个 token。这是门禁的**已知弱点**（`EVIDENCE.md:30` 记着）。
   本快照**想补一条实测但做不到**：`gh api -X GET search/code -f q='native_decide repo:id5463/…'` 返回
   `total_count=0, incomplete_results=true`；**对已知存在的词（`weierstrassPicHom`、`Kodaira`）也返回 0** ⇒
   **GitHub code search 在本快照不可用**，仓内 `native_decide` 计数**仍未建立**（别把 0 当结论）。
   语义提醒：`native_decide` 引入 `Lean.ofReduceBool` 公理，`gate.sh` 的 allowed-set
   （`propext`/`Classical.choice`/`Quot.sound`）会把**已审计**声明里的它报成非标准公理；纯 `decide` 是内核检查的、不加公理。
   **云端第一件小事**：`git clone` 后 `grep -rn "native_decide" BirkarProblem6/` 把这句话闭掉。
   **规则**：headline 结果一律不用 `native_decide`。
4. **Git 推拉只用 `gh api` Git Data API**——本机 `git` 的 HTTPS **不通**（`git clone/push` 会挂）。流程：
   `blobs` (base64, **LF**，不带 CR) → `trees`（`base_tree`）→ `commits`（单 parent；冲突时用 **union-merge 以 main 为第二 parent**）→ `refs` → `gh pr create`。
   本地 `I:\birkar-2612-25799-problem6` 这个 clone 是**旧的**（停在 PR #30），**不要**当权威；权威永远是 `gh api`。
5. **`Props/External.lean` 必须随 trim/引用变更同步**（#129 已改 −38 行）。删 `Vendor` 文件前先 grep 引用；同样，`BirkarProblem6.lean` 与 `Audit.lean` 要跟着删。
6. **本地 Lean 现状**：旧式 import 会把 `lake`/`lean` 挂死 ⇒ **本地不是编译器，CI 才是**。一轮 PR→gate 约 **6 分钟**（本轮 #129：15:20:07 起，15:23:57 gate 步结束）。
   本地唯一可靠的验证方式是**读 CI 日志**。
7. **CI 轮询纪律**（本机用 `pwsh`）：每次调用 ≤ `2 × (gh run list … --limit 1)` + `Start-Sleep 25`；一次会话 ≤ 20 次；
   若 build 步 `startedAt` 已超 **40 min** ⇒ `gh run cancel` + `gh run rerun`；PR 显示 `CONFLICTING` ⇒ 用 union-merge 以 `main` 当第二 parent 再推。**不要 sleep ≥ 200 s**。
8. **行尾 LF**（所有 `.md`/`.tex`/`.lean`）；`gh api` 传内容用 base64，**别**让 PowerShell 的 CRLF 混进去。
9. **CI 产物**：`gh run download <run-id> -n lean-oleans-<sha> -D <dir>`（~**330 MB**，`retention-days: 7`）。
   快照时 `lean-oleans-604cc403a1ac5dbdc5bdf70499d3aa7a1db9f8ea` = 330,210,441 B，**2027-01-08T15:23:16Z 过期**。
10. **不动的东西**（红线）：Lean 源、`Audit.lean`、`BirkarProblem6.lean`、`gate.sh`、`lakefile.toml`、`NOTICE`、`LICENSES/`；
    论文仓的 `paper30b/`（Round-5 agent 在改）。

---

## 5 如何继续（清单式；每步都给可复制的命令）

### 5.1 第一步：读三个文件（30 分钟，别跳）

1. `docs/PROPOSITIONS.md` **§6 状态汇总**（41/5/4/4/2 + H 组）—— 决定你能说什么。
2. `docs/tier4-proofs/13-delta3-final-value.md` —— 当前唯一的**精确数**主结果（`δ₃=1/60`）。
3. `docs/LEVEL3-AGENDA.md` —— 本月要走哪条路（候选方向 + 每步验收）。

### 5.2 拿代码（本机只能 `gh api`；云端可以 `git clone`）

```powershell
# 本机（git HTTPS 不通）：列树 / 取单文件
gh api "repos/id5463/birkar-2612-25799-problem6/git/trees/main?recursive=1" --jq '.tree[]|.path' | Select-Object -First 40
gh api repos/id5463/birkar-2612-25799-problem6/contents/gate.sh --jq .content | ForEach-Object { [Text.Encoding]::UTF8.GetString([Convert]::FromBase64String($_)) }
```
```bash
# 云端（两个仓都是 public）
git clone https://github.com/id5463/birkar-2612-25799-problem6.git
git clone https://github.com/id5463/birkar-problem6-paper.git
```

### 5.3 验一轮（读 gate，别读本地 build）

```powershell
gh run list --repo id5463/birkar-2612-25799-problem6 --branch main --limit 1 --json databaseId,status,conclusion,headSha
gh run view 53157835092 --repo id5463/birkar-2612-25799-problem6 --log > run.log
Select-String -Path run.log -Pattern 'OK: Scanned|OK: Audited'
```
期望（快照时）：`Scanned 456` / `Audited 3438 declarations (120 axiom-free, 3318 …)`。

### 5.4 提一个 docs PR（本机标准流程）

```powershell
# 1) main 的 tree sha
$base = gh api repos/id5463/birkar-2612-25799-problem6/git/refs/heads/main --jq .object.sha
# 2) blob（LF，base64）
$b64 = [Convert]::ToBase64String([IO.File]::ReadAllBytes("docs/HANDOFF.md"))
$blob = gh api -X POST repos/id5463/birkar-2612-25799-problem6/git/blobs -f content=$b64 -f encoding=base64 --jq .sha
# 3) tree（base_tree = main 的 tree）
gh api -X POST repos/id5463/birkar-2612-25799-problem6/git/trees -f base_tree=<tree-sha> -f "tree[0][path]=docs/HANDOFF.md" -f "tree[0][mode]=100644" -f "tree[0][type]=blob" -f "tree[0][sha]=$blob"
# 4) commit（单 parent）→ ref → PR
gh api -X POST repos/id5463/birkar-2612-25799-problem6/git/commits -f message=... -f tree=<tree> -f "parents[]=$base"
gh api -X POST repos/id5463/birkar-2612-25799-problem6/git/refs -f ref=refs/heads/docs/<name> -f sha=<commit>
gh pr create --repo id5463/birkar-2612-25799-problem6 --head docs/<name> --base main --title "docs: …" --body "…"
```

### 5.5 提一个 Lean PR

同 5.4，只是 blob 是 `.lean`；**三处必须一起改**：新模块 + `BirkarProblem6.lean` 的 import（若进总根）+ `Audit.lean` 的 `#print axioms` 行
（每次新增 headline 声明都在 `Props/<Group>.lean` 里挂一条 import，让矩阵覆盖到）。然后按 §4.7 轮询，绿了再 merge。

### 5.6 本地不要做的事

不要 `lake build` / `lake env lean`（挂死）；不要 `git pull/push`（HTTPS 不通）；不要用旧本地 clone 的 `docs/`（只有 1 个文件）。
**要用 oleans 就 `gh run download`**（§4.9），或者去云端（§6）。

---

## 6 云端迁移清单（cloud migration）

### 6.1 需要的版本（严格一致，否则 oleans 不通用）

| 组件 | 版本 / rev |
|---|---|
| Lean | `leanprover/lean4:v4.34.1`（见 `lean-toolchain`）|
| Mathlib | `d13f23b723b8…` |
| Aglib | `kangxyz/aglib` `4f65be4eafa8…` |
| 其它 | `batteries`、`aesop`、`Qq`、`proofwidgets`、`importGraph`、`plausible`、`LeanSearchClient`、`Cli`（见 `lake-manifest.json`）|

### 6.2 拿仓库

两个仓都 **public**：`git clone` 即可（或 `curl -L https://github.com/id5463/<repo>/archive/refs/heads/main.tar.gz | tar xz`）。
若 CI 的 git 流量受限，用 `gh api` 的 Git Data API（§5.4）。

### 6.3 还原 `.lake` 的**两种**办法（按成本选）

**办法 A — 自己算（慢，但要长期迭代时值得）**
```bash
lake exe cache get                      # Mathlib oleans（workflow 里 use-mathlib-cache: "true"）
# Aglib Linux seed（URL 就在 .github/workflows/lean_action_ci.yml；SEED_REV 是"CI-only"的 1943d6ee…）
SEED_REV=1943d6eee4976a2d3a01b55e76d6d5890130ee63
curl -fsSL "https://github.com/kangxyz/aglib/releases/download/lean-native-${SEED_REV}/lake-native-cache-Linux-X64-d5edba4e4b8faad9-41959953274-1.tar" \
  | tar -xf - -C "$RUNNER_TEMP/aglib-stage"
lake cache unstage "$RUNNER_TEMP/aglib-stage" Aglib   # 让 Lake 先 materialize Aglib 元数据，再 unstage
mkdir -p "$LAKE_CACHE_DIR" && export LAKE_CACHE_DIR            # workflow 用 ${RUNNER_TEMP}/lake-native-cache
lake build --rehash
```
Aglib seed URL：`https://github.com/kangxyz/aglib/releases/download/lean-native-1943d6eee4976a2d3a01b55e76d6d5890130ee63/lake-native-cache-Linux-X64-d5edba4e4b8faad9-41959953274-1.tar`

**办法 B — 偷我们自己的产物（快）**
```bash
gh run download <run-id> -n lean-oleans-604cc403a1ac5dbdc5bdf70499d3aa7a1db9f8ea -D olenas
```
产物内容（`.github/workflows/lean_action_ci.yml`）：`.lake/build/lib/lean`、`.lake/build/ir/**/*.c`、
`.lake/packages/Aglib/.lake/build/lib/lean`、`.lake/packages/Aglib/.lake/build/ir/**/*.c`。
⚠️ **只保留 7 天**（快照那个到 **2027-01-08T15:23:16Z**）⇒ **要么先下载，要么走办法 A**。

### 6.4 机器与时间

- CI（`ubuntu-latest`，4 核 / 16 GB）能跑完 `lake build --rehash` + gate ⇒ **云端 16 GB 可行**（有 cache 时一轮 ~6 min；冷启动要拉 Mathlib/Aglib cache）。
- **本地全量 build 建议 RAM ≥ 32 GB**：oleans 产物 ~330 MB、Aglib 侧另有 native 产物；低于 32 GB 容易 OOM。
- 自定义 runner：workflow 用 `${{ vars.LEAN_CI_RUNNER || 'ubuntu-latest' }}` ⇒ 在仓里设 `LEAN_CI_RUNNER` 变量即可换 runner（含自托管）。

### 6.5 云端 CI 注意

- 顶层 job 是 `props (9 组)` + `gate (full build + axiom audit)`；`props` 是"快反馈"（3.8–7.1 s/组），`gate` 才是"能不能合"。
- `actions/cache` 的 key 用 `hashFiles('lean-toolchain','lake-manifest.json','BirkarProblem6.lean')`；**改了 `lake-manifest.json` 就一定冷启动一次**。
- 自托管 runner 上如需 `native` cache，记得 `LAKE_CACHE_DIR`（workflow 设成 `${RUNNER_TEMP}/lake-native-cache`）。

---

## 7 待办与已知缺口（按优先级）

| # | 项 | 现状 | 第一步 |
|---|---|---|---|
| **1** | **`δ₃` 的 L1–L5 Lean 锁值**（把 dossier 13 的 `1/60` 变成 Lean 定理）| 只有自然语言（`[D]`）+ 部分 `[R]` 支点（十类表、`kodaira_delta_lct_ge_one_sixtieth`、$\nu\ge\min(3x,2n)$）| 按 `13` §6 的 Lean 计划（约 1–1.5 周、300–700 行）：L1 三条初等引理 → L2 无抵消支 → L3 抵消支次数界 → L4 取到族 → L5 合并 |
| **2** | **`Flat` / LFP 方案层** | `WeierstrassFamilyBaseFlat`（环级 LFP 核心，PR #127）已落地；粘合/开性还没有 | 把 LFP 环核心接到族层 `Flat` 粘合，喂给 `03` |
| **3** | **`R¹π_*` 接 Aglib** | 本仓 `q\ge1` 层机器 **0 条**；Aglib 已有 `rightDerived`/`SN`/`serreLeray`/`Grauert` 等（清单在 dossier `10`）| 先读 dossier `10` 的 Aglib 机器清单 → 立接口（`Props/External.lean` 是它可以挂的地方）|
| **4** | **`Pic` 收缩 Lean 化** | 收缩 `r(P)=(P\cdot F,P\cdot\ell+3P\cdot F)` 只有 `[D]`；满射已否证 | 盯 `hsurj`（P35 里的 `[OPEN]` 那半）与 `P30` 的条件组装；别再把"满射"写回去 |
| **5** | **Hodge 表 Lean 化**（ℙ² + del Pezzo 10 基）| 只有自然语言表（dossier `06`/`12`）；数值自洽但非定理 | 先做"契约"：表 + 恒等式字段 + 数值 inhabitant（`12` §6 有配方）|
| **6** | **G / A 外部输入** | `[INPUT]`（P11、P56）；原文定位已做（`openai/math` `main.tex:1297`、`:215`）| 要么在论文里以 `[INPUT]` 明确引用，要么在仓里换一条不依赖 G/A 的路线（`09` 的引用链给出可行替代）|
| **7** | **klt/slc 族层开性** | 「开性」依赖 Kollár *FoVG* Def–Thm 4.7 + 有界性 + `lct` 下半连续 + MMP；**缺 scheme 级可求值谓词** | 先造谓词（可求值），再谈开性；`03` 说这是 C1/C2 的分界 |
| **8** | **Torelli / 粗模空间** | **数学 open**（连 `H^3`/Hodge 滤过/Gauss–Manin 对象都没有）| **不要立项**（`05`）；只在论文里写"未做"|
| **9** | **dossier 索引补齐** | `docs/tier4-proofs/README.md` §1/§2 只到 `08`–`12`，**缺 `13`** | 下次 docs 轮补一行（本次刻意不动，避开并发 agent）|
| **10** | **`EVIDENCE.md` 的 `native_decide` 未全量扫描** | 本快照复核：GitHub **code search 不可用**（对已知词也返 0 + `incomplete_results`），计数仍未建立（§4.3）| 云端 `git clone` 后 `grep -rn native_decide BirkarProblem6/`，把 `EVIDENCE.md:30` 那句改成实测值 |

**更完整的 backlog** 在 `docs/FutureWork.md`（Tier 1 → Tier 4，逐项带 PR 号与模块名）；**新颖性**在 `docs/NOVELTY.md`（N1–N14）；
**审计正文** 在 `docs/EVIDENCE.md` 与 `docs/FTheoryEllipticRuleAndLctAudit.md`。

---

## 8 下一步去哪

- **本月路线图**：`docs/LEVEL3-AGENDA.md` —— 目标写成"**等级三 = 回答 Birkar Problem (6)**"，含 6–10 条候选进攻方向、
  4 周里程碑、成功判据、风险登记。**那是候选路线，不是已证结论。**
- **交接物理包**：`I:\birkar-handoff\`（`README.md` + `MANIFEST.md` + `state.json` + `birkar-handoff-20270101.zip`）。
- **本地笔记**：`I:\birkar-paper-draft\*-notes.md`（~70 篇，全部进包）。

*本文件只写文档：**不改**任何 Lean 源、`Audit.lean`、`BirkarProblem6.lean`、`gate.sh`、`lakefile.toml`、`NOTICE`。行尾 LF。*

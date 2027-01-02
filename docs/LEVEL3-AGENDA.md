> **⚠️ 历史文档提醒**：本文为手工维护的历史快照，其中文件数、声明数、PR 号与状态汇总可能已过期或与最新 `main` 不符。**仓库实时事实源仅为 [`docs/FILE_MAP.md`](FILE_MAP.md)（由 `python3 scripts/repo_audit.py --write` 生成）、`BirkarProblem6/**/*.lean` 源码、`Audit.lean` 及 GitHub Actions CI。**

# LEVEL3-AGENDA.md — 等级三月度路线图（目标：**回答 Birkar Problem (6)**）

> **本文是候选路线，不是已证结论。** 每一条候选都标了"新 / 已知"、"可机检难度"、"是否已有 Lean 支点"；
> 它们的共同前提是"**可能**满足 A1–A3"，**没有一条**在本快照里已经成立。计划可以改，判据（§6）不可改。
>
> 依据快照：`docs/HANDOFF.md` §1（Lean `main` = `604cc403…`，gate `452 / 3376`；论文 `main` = `a1eb15da…`；2027-01-01）。
> ✅ 快照时在飞的 **#130 `revert-trim`** 已关闭、未合并（owner 决定保留 #129 的 trim）⇒ 门禁维持 `452 / 3376`，不回 `489 / 3439`。
> 一句话现状：**体系（公理 + 三侧面 + 阈值 + 机检）已成形；B6 本身仍未交付。本月的任务就是把它交付或把它部分否定。**

---

## 1 目标：等级三 = 回答 Birkar Problem (6)

### 1.1 B6 原文要求（复述，逐句可核核）

Birkar, *Functorial divisor rules*（`arXiv:2612.25799`），**Problem (6)**，要求：

> **Find new geometric constructions**（找到**新的几何构造**），其产物是一个**除子规则**（functorial divisor rule），
> 并且**必须超出**（beyond）以下三类已知机制：
> 1. **jet evaluation**（射流取值 / 高阶系数取值）；
> 2. **principal parts**（主部 / `H^0` 的主部层结构）；
> 3. **Wronskian**（Wronskian 判别式机制）。

**两个硬要求，缺一不能算答：**
1. **必须是"构造"**：给得出对象与规则值，不是"存在性论证"；规则必须定义在**一族**数据上（基变换下有问题可问）。
2. **必须"超出"**：新构造**不能**是上述三类的函子化包装。**若能把你的 assign 因子化通过 jet evaluation / principal parts / Wronskian，
   那么它就不是新的**——这是最容易被驳回的点，也是本仓 `Rules/PrincipalPartsAndForms.lean` 直接挡在路上的东西。

### 1.2 三条公理 A1–A3 的形式要求（本仓已形式化，`Core/`）

`Core/DivisorRule.lean` → `Core/FunctorialDivisorRulePoly.lean`（把严格等号换成 `DivIso` + 拟函子相干性
`divPullbackId`/`divPullbackComp`/`divPullbackMapIso`，并在 `Core` 里保持与 `FunctorialDivisorRule` 的精确嵌入）。

结构 `FunctorialDivisorRulePoly {Base} (F S' : Baseᵒᵖ ⥤ Type w) (Div : Base → Type d)` 的字段即公理：

| 公理 | 字段 | 含义 |
|---|---|---|
| **A1（目标成员性）** | `assign_smm` | `(X, B), D_R → S` 落在 `S_{Ξ'}(S)` 里（赋值的除子 + 数据落在目标类） |
| **A2（同构不变性）** | （`toNatTrans` + 同构数据层）| 两组 Weierstrass 数据给同构三重时，规则值一致；**带标记**版已证（P01），**无标记**版依赖去标记（P37）|
| **A3（基变换相容）** | `assign_baseChange`（+ `divPullback`、`toSMM_map`）| `assign T (F.map g x) = divPullback g (assign S x)`；**受限量词**已证（源类上基变换闭的开子函子），**字面量词** `LiteralA3` 只在特定开轨迹上已证（P02）|
| 推论 | Proposition 3.2 → `toNatTrans : F ⟶ S'` | 任何满足 A1–A3 的规则自动给出一个**自然变换**（这是"规则 → 模空间态射"的桥，`Core.CoarseModuliSpace` 参与）|

**A3 的两个量词是本月的关键技术缺口**（见 §4 方向 7）：`LiteralA3` 目前只在 `minOpens46`、`D(f)`、`D(g)`、判别式轨迹、
smooth-or-nodal 轨迹上成立；"对**整个**源类字面成立"未证。

---

## 2 "答 B6" 的**三种合法收尾**（都在同一类上做；选其一即算交付）

| 收尾 | 形态 | 验收 |
|---|---|---|
| **A. 正面构造** | 给出一个 `FunctorialDivisorRule`（或 `…Poly`/`…Pseudo`）**实例**，A1–A3 在 Lean 里成立，且**有一页超出性论证**（不能被因子化过 jet / principal parts / Wronskian） | gate 绿（新声明进 `Audit.lean` + 进 `Props/<Group>`）+ `docs/NOVELTY.md` 新增 N 行 + 论文新节 |
| **B. 不可能性定理** | 在同一类上证明：任何满足 A1–A3 的规则**必**与已知三类重合（或：这样的规则不存在）；**含"部分否证"** | 一条 `theorem ... : ¬ ∃ R, ...` 型陈述被审计；负结果可发表在 `NOVELTY.md` 的"不是新的"一节 + 论文 §9 |
| **C. 部分否证 + 条件构造** | 先给出**明确反例**（指出哪条旧断言假），再给一条假设点名、结论清晰的条件构造 | 反例有见证（Lean 或显式族）+ 条件构造写明 `(H1)…(Hk)`；状态标签 `[FALSE]` / `[CONDITIONAL]` 各新增一行 |

> **B、C 是合法的"答"**，不是退路。本仓已经用这种方式处理过三条（P03 的等号句、P30 的 `Pic` 满射、P51 的无界 `δ₃`）——
> 它们都是有价值的结论。**唯一的红线：不许把 `[CONDITIONAL]`/`[OPEN]` 写成"已证"。**

---

## 3 已有弹药（直接用，不要重造）

| 弹药 | 位置 | 为什么有用 |
|---|---|---|
| **三条公理 A1–A3**（已形式化 + 两个量词的区别）| `Core/DivisorRule.lean`、`Core/FunctorialDivisorRulePoly.lean`、P01–P05 | 新构造**只需**填这三个字段；量词区分让你可以诚实地交"C"型收尾 |
| **判别式三侧面**（几何 / 代数 / 算术）| P06–P11；`paper30b/sec0,sec2,sec4,sec5.tex` | **这正是"超出 jet/Wronskian"的现成论证骨架**：三侧面里没有一个是以 jet 为中心的 |
| **阈值表 + 精确数**：`1/60`（$δ₃$）、`1/3444`（Newton 边地板，非极小侧）、`1/636`、`1/32`、`1/12…` 序 | `docs/FTheoryEllipticRuleAndLctAudit.md`；dossier `13`；`Props/Thresholds` | 任何候选规则都要在某处落数；这些数给了**可证伪的锚**（规则给出的值必须与它们和解）|
| **十类 Kodaira 表**（`fiberLct` = $1$ on $I_n$，其余七类 $5/6,3/4,2/3,1/2,1/3,1/4,1/6$）| `Ports/Kodaira.lean`、`Ports/Gln/Kodaira/*`、`Props/KodairaStrata`、`Rules/WeierstrassKodairaStrata.lean` | 分段规则的**分类骨架已经有了**；`depth` 与 `ordΔ` 字典是 A3 的钥匙 |
| **10 基 del Pezzo Hodge 表**：`h^{1,1}=r+2`、`h^{2,1}=272−29r`、`e=−60d`、`h¹(T_B)=max(0,2d−10)`（$r=5..8$ 修正 `10−2d`）| dossier `12`；`Props/DelPezzo`；PR #114 的 81 条格算术 | **跨 10 个底的统一性**是"新规则"的强力判据与可证伪探针（§4 方向 8）|
| **去标记链 `Residual3→4→5→6`**（`Residual6` 在 `Residual5.lean` 里）| `StringTheory/WeierstrassCY3DemarkingResidual{2,3,4,5}.lean`；P31–P39 | 把 A2（同构不变性）从"带标记"推到"无标记"的**唯一**现成桥；只剩 `hsurj` 开 |
| **Wall 谓词对齐**（Wall Calabi–Yau intersection contract，数值 inhabitant 已给）| `StringTheory/WallCY3Intersection.lean`；PR #108 | 目标侧 `S'` 的谓词**已有一个可用的契约**，省掉"造目标类"的成本 |
| **`Pic` 收缩** `r(P)=(P·F,\,P·\ell+3P·F)`、`r∘ι=id`（**满射句是假**）| P30/P37/P55；dossier `10` | 规则值的**落点**（`Pic → ℤ²`）有现成收缩；`residual5_hA'_of_pic_retraction` 的前提逐字就是要这个收缩 |
| **同调/导入机器**：`AxiomMath/MMP` 移植、`IsProper` 封闭性、`Flat` 的 Zariski 局部性、`Sheaf.H` | `Ports/**`；dossier `02`/`10` | A3 是"基变换相容"，这些局部性/封闭性引理每天都在用 |

**弹药里没有的东西（别去找）**：`IsZariskiDecomposition` 契约**查无此物**（`00` §C.1.3、`05` 已记）；
"PR #61/#62 的 ℤ² 格 Zariski 分解"**不存在**（#62 是 `Ports/{Adjunction,Intersection,Kodaira}.lean` 的 MMP 移植，是**真 Zariski 层上同调**上的消失/对偶）；
`IsSlc`/`IsKlt` 的 scheme 级可求值谓词**没有**（族层 `0` 条）；`h^{p,q}` **0 条**；`R¹π_*` 的 `q≥1` 层机器 **0 条**。

---

## 4 候选进攻方向（8 条主候选 + 3 条不建议）

每条给：**想法 / 为什么可能满足 A1–A3 / 需要什么 / 第一步 / 可证伪检查**；
标 **新·已知**、**可机检难度**（低/中/高）、**Lean 支点**（有/弱/无）。

### 方向 1 — 判别式分层 + Kodaira 型 → 分段 functorial 规则

- **想法**：按纤维 Kodaira 型（十类 + `depth`）**分段**定义 `assign`，把 $A(w)/w(\Delta)=\delta_3$ 的**紧性**从"下确界"做成"构造"。
  即：规则 = "给定 $(f,g)$，读出原点/纤维处的 `depth` 对，派一个由该段表值决定的有效除子"。
- **为什么可能满足 A1–A3**：① A1：分段条件是**开/局部闭**的（`multStratum` 局部闭 + `isLocallyClosed_multStratum`、
  `multStratum_disjoint`、`depthBaseOpens` 的开性）⇒ 目标成员性由开条件给；② A3：`A3OpenLocus.baseChange_closed` +
  `multBaseOpens_maximal` 是现成机器；③ A2：Kodaira 型 + `depth` 在同构下不变。
- **需要什么**：scheme 级可求值的 Kodaira 型谓词（现在只有 `Kodaira` 词汇 + `Tate` 存在性 + 十类表）；
  以及 `depth` ↔ `ordΔ` 的**完全字典**（和方向 7 是同一件事）。
- **第一步**：在 `Rules/` 立一个结构（分段 `assign` + `assign_baseChange` field），`Div` 值先用纯数值件
  （`Core/NumericalData.lean`），先把 A3 跑通；同时在 `Props/KodairaStrata.lean` 挂 import 保证矩阵覆盖。
- **可证伪检查**：拿 `minOpens46` 的边界（`(F,G)=(s^4,t^6)`）与抵消支 $I^*_{m-2}$（$m\le12$）当探针：
  若规则在某段 assign 出**非有效**或不在 `S_{Ξ'}` 的东西，A1 破；若换底后 `divPullback` 与 `assign` 不一致，A3 破。
- **新 · 已知**：分层与阈值表是**已知**机件；**把分层读成规则（而不是读成下界）**是**新**。**可机检难度：中**。**Lean 支点：强**。

### 方向 2 — Bridgeland 稳定性条件 / Fourier–Mukai

- **想法**：把规则从"纤维化上的除子"搬到**导出/扭曲**侧：`assign` = 某稳定性条件下的 destabilizing 除子 / FM 变换后的
  反常除子。**这是与 jet/Wronskian 不同机制的最自然候选。**
- **为什么可能满足 A1–A3**：稳定性条件与 FM 核都是**相对**对象（对极化/twist 有函子性），
  `FunctorialDivisorRulePoly.toNatTrans : F ⟶ S'` 可直接给出模空间态射。
- **需要什么**：**先评估** `StringTheory/BridgelandAndFourierMukai.lean` 到底声明了什么（可能只是词汇）；
  若只有词汇，本方向的真实成本是"从零造 stability manifold / FM 核"，**远超一个月**。
- **第一步**：读该模块 → 写**一页评估报告**（已有声明 / 缺项 / 一个月能不能到可陈述 `assign`）；**只评估，不立项**。
- **可证伪检查**：若定义不出"有效相对除子"型的 `Div S` 值或缺 `divPullback`，则 A3 **连陈述都写不了** ⇒ 该方向在本月不可行。
- **新 · 已知**：**新**（机制不同）。**可机检难度：高**。**Lean 支点：弱**（待评估）。

### 方向 3 — 代数侧面（Sylvester / SNF / Fitt₀）而不是 jet：把"系数不变量"做成规则

- **想法**：B6 禁止的是 **jet evaluation / principal parts / Wronskian**；但**代数侧面**的
  Sylvester 矩阵 / Smith 标准形 / `Fitt₀` 余核是**另一类**机制（P07/P08，N8）。
  把"$f,g$ 的 Sylvester 分解给出的余核"做成 `assign`，是一条**有望论证"超出"**的窄路。
- **为什么可能满足 A1–A3**：系数不变量 ⇒ A2（同构不变）自然；多项式环上的基变换 ⇒ A3 有代数的 `divPullback`。
- **需要什么**：**先写"超出性论证"一页**——因为 `Rules/PrincipalPartsAndForms.lean` 就在旁边：
  若你的 `assign` 能被 `H^0` 主部层因子化，**它就已经在禁区里了**。
- **第一步**：写出因子化测试（"能不能把 assign 分解过 principal-parts 层？"）。**通不过就停手**，不写 Lean。
- **可证伪检查**：**能**写出 jet evaluation / principal parts 到本规则的因子化 ⇒ **不是新的**（这是本方向的致命检查，放在最前面）。
- **新 · 已知**：**已知机制，需论证超出**。**可机检难度：中**。**Lean 支点：有**（`SmithNormalForm`、`CokernelAndMinors`、`FunctionFieldHeight`）。

### 方向 4 — char $p$ / 非交换 / $\mathcal D$-模（**Cartier 算子**，不是 Cartier 除子）

- **想法**：在 char $p$ 用 Cartier 算子（或 $\mathcal D$-模 twist）给出新的除子可得性判据。
- **为什么可能满足 A1–A3**：Cartier 算子与有限 étale 局部化相容；char $p$ 下"判别式退化"给新现象。
- **需要什么**：**仓里 `Cartier*` 全是 Cartier 除子**（`CartierDivisorRuleInstance`、`CartierDivisorSum`、`CartierZeroRule`、
  `CartierZeroDivisorSum`、`WeierstrassInfinitySectionCartier`、`WeierstrassJetCartierBridge`、`BlowupCartier`）——
  **Cartier 算子一个都没有**，要新建。
- **第一步**：读 `Rules/CartierZeroRule.lean` 的 docstring（它记了 §3.1 形式化的 strict-equality 障碍）确认范围；
  然后判断"char $p$ 版本的规则在 char $0$ 的前提下还有什么用"（论文现在默认 char $0$，需要一起想）。
- **可证伪检查**：新事实是 **char 2 下每根纤维几何奇异**（dossier `10`）⇒ 任何依赖"光滑纤维"的规则在 char 2 **立刻破**；
  用它当反例探针。另有 $p=3$ 判据可用。
- **新 · 已知**：**新**。**可机检难度：高**。**Lean 支点：无（要新建）**。

### 方向 5 — Hodge-theoretic invariant / 数值契约当规则目标

- **想法**：把规则的**目标侧** `S'` 换成 Hodge 契约（表 + 恒等式字段 + 数值 inhabitant）：
  `assign` 给一个有效除子，`toSMM` 给它的 Hodge 数/交数。**这是最省"造目标类"成本的一条。**
- **为什么可能满足 A1–A3**：`isWallCalabiYauIntersection_weierstrass`（PR #108）已经是现成的
  `S'` 侧 inhabitant；`Core/NumericalData.lean` 提供数值件；`toNatTrans` 直接落。
- **需要什么**：按 dossier `12` §6 的配方立**契约**模块（表 + 恒等式字段 + 逐基数值 inhabitant）。
  **不立 `h^{p,q}` 本身**（`06` 已判定：边 C2、中间两行 C1，三者均非本仓定理）。
- **第一步**：在 `Props/DelPezzo.lean`（或 `CY3Geometry`）挂契约模块；用 `e=-60d` 与 `e=2(h^{1,1}-h^{2,1})` 两条独立路做双算校验。
- **可证伪检查**：两条路对不上（尤其 $r=5..8$ 漏掉 `10-2d` 修正）⇒ 契约破。**这一条本仓已经踩过，别再踩。**
- **新 · 已知**：数值**已知**；**把 Hodge 契约当规则目标**是**新读法**。**可机检难度：低–中**。**Lean 支点：有**。

### 方向 6 — ℤ²/ℤ³ 格上的 Zariski 分解 → 格层规则（**先改任务书的措辞**）

- **想法**：在 Snapper–Kleiman ℤ² 格上做 nef/ample 锥分解，把"数值类唯一"升成一条**格层规则**。
- **为什么可能满足 A1–A3**：格层规则的 A3 是纯代数基变换相容；A2 由 Snapper 数值唯一性直接给
  （`weierstrassPicHom_numerical_unique`、`residual4_normal_form`）。
- **需要什么**：**注意**：`IsZariskiDecomposition` 契约**不存在**、`PR #61/#62 的 Z² 格 Zariski 分解`**不存在**
  （`00` §C.1.3、`05`）。**真实支点**是 PR #94 的 `weierstrassCurvePairing` / `weierstrass_nef_iff` /
  `weierstrass_ample_cone_iff` / `weierstrass_hslice_hodge_index` 与单模性 `weierstrassCurvePairing_det`（PR #108 侧）。
- **第一步**：**先把任务书/Roadmap 里"Zariski 分解契约"的说法改正**（否则下一个 agent 会再找一次），
  然后在 `Core/NumericalData.lean` 上立一个 `Zariski` 型结构（nef + ample 锥 + 负部唯一）。
- **可证伪检查**：找一个格向量使分解不唯一，或使负部不为 nef ⇒ 唯一性/拟 nef 断言破。
- **新 · 已知**：格层算术**已知**（Snapper–Kleiman）；**当规则用**是**新**。**可机检难度：低–中**。**Lean 支点：有**。

### 方向 7 — `depth` ↔ `ordΔ` 完全字典 ⇒ 把 **Literal A3** 关上（直接攻 A3）

- **想法**：`Ports/Gln/Kodaira/*` 给了 `Kodaira`（`components`/`depth`）、`toKodairaFiber`、`Tate`、`ordDelta_toKodairaFiber_*`、
  `not_depth_of_isMinimal`。把它们与 `depthBaseOpens`、七条 `disjoint_*`、十类表对齐，凑成**完全字典**，
  用字典把 `LiteralA3` 从"特定开轨迹"推到"整个源类"。
- **为什么可能满足 A1–A3**：**这就是 A3 本身**。现在 `LiteralA3` 只在 `minOpens46`/`D(f)`/`D(g)`/判别式/smooth-or-nodal 上成立（P02）——
  把量词关上就是**直接提高整条 A3 的档位**，与 §2 的 B/C 型收尾直接对接。
- **需要什么**：列出字典缺口表（十类 × `depth` 七条互斥层 × `ordΔ` 取值），逐格填；决策：是把字面 A3 证出来，
  还是证明"字面 A3 在这些点失败"（**C 型收尾的现成候选**）。
- **第一步**：写缺口表（一页）；挑一格在 `Props/AxiomsA3.lean` 挂 import 做试点。
- **可证伪检查**：找一个 `(f,g)` 使字典两边不一致（探针：`not_depth_of_isMinimal` + `minOpens46` 的 `(s^4,t^6)` 边界 +
  非极小侧 $1/3444$ 的 $(4,6)$-非极小例）。**找到就是 C 型收尾。**
- **新 · 已知**：**新**（A3 从"受限"到"字面"是真进展）。**可机检难度：中**。**Lean 支点：强**。

### 方向 8 — 用 del Pezzo 10 基的**统一常数**当"新规则"的判据

- **想法**：一条候选规则必须在**十个底上同时**给出一致常数（$e=-60d$ 的线性律、`h^{2,1}=272-29r`、$r=5..8$ 的 `10-2d` 修正、
  $h¹(T_B)=\max(0,2d-10)$）。把"跨基一致性"提升为**判据**而不是"核对项"。
- **为什么可能满足 A1–A3**：换底就是基变换 ⇒ **统一性本身就是 A3 的强检**；$r=5..8$ 的 `10-2d` 是**现成的可证伪位**。
- **需要什么**：把"10 基一致性"写成一个**可机检 check list**（契约模块逐基 inhabitant）；
  与 PR #114 的 81 条格算术复用。
- **第一步**：把 dossier `12` 的主表（10 行 × 6 列）变成契约的逐基 inhabitant；任何候选规则接进来就必须过这张表。
- **可证伪检查**：若候选在 $r=5$（$d=4$）掉链（漏 `10-2d`）⇒ 判据当场否。
- **新 · 已知**：表**已知**；**当判据用**是新的使用方法。**可机检难度：低**。**Lean 支点：有**（PR #114）。

### 不建议的方向（本月不要立项）

| 方向 | 为什么不 |
|---|---|
| 三重 Torelli / 粗模空间 | **数学 open**（C0）；`H^3`/Hodge 滤过/Gauss–Manin/周期域**对象都不在库里**（P53、`05`）。只写"未做" |
| 族层 `IsSlc`/`IsKlt` 开性本体 | 依赖 Kollár *FoVG* Def–Thm 4.7 + 有界性 + `lct` 下半连续 + **MMP**，且**缺 scheme 级可求值谓词**（P54、`03`）。只做"谓词 + `Flat` 粘合 + `I_0∪I_1` 实例" |
| `Pic` 秩 $\ge3$ / $\mathrm{MW}$ 无限 | 需要**非挠**机制 + Shioda–Tate 3 维版或显式特化证书，属 `[H]`（P30）。而且**别把 `(S-surj)` 写回去** |
| `R¹π_*` 的 `q≥1` 层本体 | 缺 Aglib 的 `rightDerived`/两列 Leray（本仓 `0` 条）。**要么接 Aglib，要么不做**（P25）|

---

## 5 本月计划（4 周；里程碑可验收）

**每周固定动作**：周一 10 分钟复核 `gh run list --branch main --limit 1` 的 gate 数字（记进 `HANDOFF.md` §1 与 `state.json`）；
周五把本周状态改到 `docs/PROPOSITIONS.md`（只增不改语义：新命题用新 P 号）。

### 第 1 周 —— 收口 + 选路（不写新数学）

| 天 | 内容 | 可验收产物 |
|---|---|---|
| 1–2 | 云端装好环境（`HANDOFF.md` §6）；跑通一轮 gate（本地或 CI）；`grep -rn native_decide BirkarProblem6/` 把 `EVIDENCE.md:30` 那句所缺的实测值补上 | 一份"环境 OK + gate 数字复核"记录 |
| 3 | 读三文件（`PROPOSITIONS.md` §6、dossier `13`、本文 §2/§4）；给 §4 的 8 条按 **新意 × 可机检难度 × Lean 支点** 打分 | 一页评分表；**锁定 2 条主攻 + 1 条保底** |
| 4–5 | `docs/tier4-proofs/README.md` 补 `13` 行；`PROPOSITIONS.md` 补新 P（若需要）；把"Zariski 分解契约"的错写改正（§4 方向 6） | docs PR（gate 不受影响，因 `docs/` 不参与扫描） |
| 6–7 | **δ₃ 的 Lean 锁值开工**：按 dossier `13` §6 做 **L1**（三条初等引理） | `StringTheory/` 新模块 + `Props/Thresholds.lean` 挂 import + CI 绿 |

**第 1 周 Lean 目标**：环境 + gate 复核 + L1（三条初等引理）；**论文产出**：v2 的**大纲**（哪条路线进 §10，哪条进 §9 的否证段）。

### 第 2 周 —— 主攻 A 的骨架

- **Lean**：方向 1（或方向 7）的**结构 + 一个实例**：分段 `assign` + `assign_baseChange` field；先用 `NumericalData` 当 `Div` 值。
  同时推 `δ₃` 的 **L2**（无抵消支）与 **L3**（抵消支次数界 $I^*_{m-2}$、$m\le12$）。
- **验收**：新声明过 gate（含 `Audit.lean` 一行 + `Props/` 挂 import）；一条 `assign_baseChange` 的实例定理。
- **论文产出**：`paper30b/sec7.tex` §9 的对应段改写稿（**先给文本，不碰 `paper30b/`**——Round-5 agent 在改）。

### 第 3 周 —— "超出性论证" + 可证伪探针

- **Lean**：`δ₃` 的 **L4**（取到族 $f\equiv0$、18 条一般位置直线、恰 5 条过 0、$II^*$、$w_j=(10j,15j,1,6j)$）与 **L5**（合并出 `δ₃=1/60`）。
- **论证**：写**一页超出性论证**（新构造不能被因子化过 jet evaluation / principal parts / Wronskian）——
  这是 B6 的**唯一**不可让渡的验收项。
- **探针**：跑 §4 各方向的可证伪检查（反例检索）；**若主攻被探针否掉，立即在周内切换保底路线**。
- **论文产出**：dossier `14`（新方向评估 / 超出性论证）落 `docs/tier4-proofs/` + 镜像论文仓。

### 第 4 周 —— 收口（按 §6 的三选一交付）

- **交付形态**：A / B / C 三选一（§2）。把结果写成：
  - Lean：新定理（或反例见证）过 gate；
  - 文档：`PROPOSITIONS.md` 新 P 行（状态 + 证据 + 依赖）、`NOVELTY.md` 新 N 行（或"不是新的"一节）、`EVIDENCE.md` 补审计行；
  - 论文：v2 的 §10（构造）或 §9 的否证段；**96 页 → ~100–110 页**目标。
- **交付后**：重写一次 `HANDOFF.md` §1 快照（新 sha / 新 gate 数字 / 新 PR 范围），做一次云端交接包。

**四周边界（诚实）**：一个月**很可能**只能做到"L1–L5 的 `δ₃` 锁值 + 一条 A 型骨架 + 一页超出性论证"。
若如此，交付形态是 **C（部分否证 + 条件构造）**或 **A 的窄版**——这**是**合法收尾（§2），**不是**失败。

---

## 6 成功的判据（什么算"答了 B6"）

**必须同时满足 ① 且满足 ②③④ 之一：**

① **可机检**：新内容以 Lean 声明落地并过 `gate.sh`（`#print axioms` 行加进 `Audit.lean`，并在 `Props/<Group>.lean` 挂 import）；
   或（对 B/C 型）反例以显式族/显式数值给出，能被 `gate` 审计的定理点名。
② **A 型**：给出一个满足 **A1–A3** 的构造，**并证明它不受制于已知万有性质**——
   即：不存在从 jet evaluation / principal parts / Wronskian 到本 `assign` 的因子化（或者存在，但我们的规则**严格更细**，且给出反例点）。
③ **B 型**：给出一个**不可满足性定理**：在同一类上，任何满足 A1–A3 的规则必与已知三类重合（或不存在）。
④ **C 型**：给出**部分否证 + 条件构造**：一条旧断言被明确反例否掉（写清反驳哪一句），
   同时给出一条假设点名（`(H1)…(Hk)`）、结论清晰的条件构造。

**不算答**（无论多漂亮）：
- 只有自然语言推导、没有 Lean 也没有显式反例；
- 把 `[CONDITIONAL]` / `[OPEN]` / `[INPUT]` 说成已证（**最严重的事实错误**）；
- 新构造能被因子化过 jet / principal parts / Wronskian 而未加论证；
- 在非极小类或无边界的类上"取到"一个值却声称它是类内下确界（$1/3444$ 的教训：它在**非极小侧**）。

---

## 7 风险登记

| 风险 | 概率 | 影响 | 缓解 |
|---|---|---|---|
| **三重 Torelli / 模空间** 是数学 open（C0） | 高 | 若路线依赖 Torelli 则必死 | **不立项**（§4 不建议）；只在论文写"未做" |
| **MMP / FoVG 4.7 缺**（Tier 3 全线受阻） | 高 | 族层开性、klt/slc 本体做不了 | 只做谓词层 + `Flat` 粘合；把"开性"留在 `[OPEN]` |
| **外部输入 G / A** 是 `[INPUT]` | 中 | 论文的"标准来源"链依赖它们 | `09` 的替代引用链；或明确以 `[INPUT]` 引用 |
| **时间**：一个月做不完 L1–L5 + 新构造 | 高 | 交付延后 | 先锁 **C 型**（部分否证 + 条件构造）当保底；A 型作为上行 |
| **本地 Lean 不可用**（旧式 import 挂死） | 确定 | 编译只能靠 CI | CI 就是编译器；一轮 ~6 min；**oleans artifact 只留 7 天** ⇒ 先 `gh run download` 或云端 §6 办法 A |
| **GitHub code search 不可用**（对已知词也返 0） | 确定 | "仓库里有没有 X"这一类判断不可靠 | 用**模块树**（`git/trees/main?recursive=1`）与本地 `grep`；别把 `total_count=0` 当结论 |
| **`hsurj` 仍 open**（P35）、**`LiteralA3` 未证**（P02） | 确定 | 两条收尾都可能卡在量词上 | 这正是方向 7 的价值：把字面 A3 关上；`hsurj` 明写 `[OPEN]` |
| **论文仓库并发**（Round-5 agent 在改 `paper30b/`） | 中 | 冲突/覆盖 | 本月**只**给文本与镜像到 `tier4-proofs/`；不写 `paper30b/` |

---

## 8 与论文的关系（v2 的方向）

- **现状**：`paper30b/` = **96 页**（`sec0`–`sec7` = §1–§9 + 附录 A）；论文仓 `main` = `a1eb15da…`；
  **`paper30b/` 正被 Round-5 agent 编辑，本路线图不碰它**。
- **v2 的骨架（目标 96 → ~100–110 页）**：
  - **§10（新）——"等级三的正面结果"**：若走 A 型，写新构造 + 超出性论证（引用 dossier `14`）；若走 B/C 型，
    写成"**部分否证 + 条件构造**"一节（沿用 §9 已有的诚实口径）。
  - **§9（改）**：把"冻结支线"的措辞按新结果更新；**`(S-surj)` 的满射句必须保持"假"**（P30/P55），
    收缩 `(S-split)` 才是我方消费的；`hsurj` 保持 `[OPEN]`。
  - **§5（可能改）**：若 `δ₃=1/60` 落成 Lean 定理，把 `13` §5.1 的 13 行 LaTeX 段落接在
    `\item\textbf{（一致 $\delta_3$）}` 那条账本行之后（`13` §5.2 给了确切行号，按当时快照核对）。
  - **不变**：三侧面（§1/§4/§6/§7）、三条公理（§3）、去标记（§8）都不动骨架。
- **口径铁律**（每轮 v2 都要查）：`[PROVED]` 只指仓内 Lean 定理；17 行双标签按行内文字读；H 组 P51–P56 是"不能当已证说"的完整清单。
- **同步链**：`docs/PROPOSITIONS.md`（P 账本）→ `docs/NOVELTY.md`（N 行）→ `docs/EVIDENCE.md`（审计行）→
  `docs/tier4-proofs/00`–`14`（dossier）→ 论文仓 `tier4-proofs/`（镜像）→ `paper30b/sec*.tex`（正文）。
  **`docs/` 的增删不改变门禁数字**（gate 只扫 `BirkarProblem6/**/*.lean` + 根 `BirkarProblem6.lean`）。

---

## 9 一页速查（打印贴在墙上）

1. **B6 = 新几何构造 + 超出 jet / principal parts / Wronskian。**
2. **A1 目标成员性 · A2 同构不变性 · A3 基变换相容**（`Core/FunctorialDivisorRulePoly.lean`）。
3. **三种合法收尾**：正面构造 / 不可能性定理 / 部分否证 + 条件构造。
4. **弹药**：三侧面、十类 Kodaira 表、`δ₃=1/60`、del Pezzo 10 基表、`Residual3→6`、Wall 契约、`Pic` 收缩。
5. **禁区**：把 `[CONDITIONAL]`/`[OPEN]`/`[INPUT]` 说成已证；把 `(S-surj)` 写回去；依赖 Torelli / MMP / G-A 而不标注。
6. **门禁**：`452 / 3376`（#130 已关闭未合并 ⇒ trim 保留，不回 `489 / 3439`）；`docs/` 不参与；`Audit.lean` 指令数必须与解析行数一致。
7. **本地不跑 Lean**；CI 是编译器，一轮 ~6 min；oleans artifact 只留 7 天。
8. **这是候选路线，不是已证结论。** 每月重写一次。

---

*本文件只写文档：**不改**任何 Lean 源、`Audit.lean`、`BirkarProblem6.lean`、`gate.sh`、`lakefile.toml`、`NOTICE`、`paper30b/`。行尾 LF。*

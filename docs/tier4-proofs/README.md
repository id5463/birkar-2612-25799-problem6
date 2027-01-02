> **⚠️ 快照提示**：本文件正文含历史计数（见上方 `469 / 3283`），**仓库实时文件结构与门禁数字一律以 [`../FILE_MAP.md`](../FILE_MAP.md)（`python3 scripts/repo_audit.py --write` 生成）、`Audit.lean` 及 GitHub Actions CI 为准**。

# Tier-4 自然语言证明档案（Tier-4 natural-language proof dossier）

> **本目录不是 Lean，不参与 gate。** 这里全部是 `.md` 自然语言与数学分析文本（中文叙述 + English math）。
> `gate.sh` 只扫描 `BirkarProblem6/**/*.lean` 与根 `BirkarProblem6.lean`，**不读 `.md`**，
> 所以本目录的增删**不改变任何 gate 数字**（历史写作快照：`469` Lean files / `3283` audited declarations）。本目录也不含一行 Lean 代码，因此不引入 `sorry` / `admit` / `axiom`。
>
> **本目录不提出新数学，也不修改任何账本结论。** 它是 `docs/FutureWork.md` **Tier 4** 一节里 7 个「已封存」条目的
> 一次独立、可逐行核对的自然语言分析：精确陈述、条件定理、逐步证明草稿、数值核对、障碍与诚实边界。

## 1 目录内容

| 文件 | 内容 |
|---|---|
| `00-conditional-proofs.md` | **条件证明汇编**（约 295 KB / 2990 行）。把 7 项各写成一个**条件定理**（假设清单 `(H1)…(Hk)` ⟹ 结论），给出**逐步自然语言证明**并逐步骤标注依据类型；每节末用**三行**判「哪一句是假的 / 哪一句确实 open / 不要夸大」。附录 A 去重跨项共用假设（7×7=49 条 → **14 条**独立假设 A1–A14）；附录 B 三段可直接插入 `paper30b/sec7.tex` 的 LaTeX；附录 C 逐条列出此前的口径错误与更正。 |
| `01-pic-surjectivity.md` | `Pic(X_{f,g}) →⁺ ℤ²` 的满射性 / 收缩（`weierstrassPicHom` 的 retraction） |
| `02-r1-pushforward-leray.md` | `R¹π_*𝒪_X`、Leray 谱序列、`h^{0,q}(X)`（`π : X_{f,g} → ℙ²_k`） |
| `03-klt-slc-openness.md` | 族层 `IsSlc` / `IsKlt` 及其开性（Kollár *FoVG* Def–Thm 4.7 领地） |
| `04-uniform-delta3.md` | 一致 `δ₃`（uniform `δ₃`，T3-c） |
| `05-torelli-moduli.md` | Torelli / 模空间：纤维化结构刚性与复结构 Torelli 必须分开 |
| `06-hodge-diamond.md` | `X_{f,g}` 的 Hodge 菱形（Wall 契约的 `(2, 272)` 与 `e = −540`） |
| `07-ns-blowup-delpezzo.md` | `NS(Bl_r ℙ²) = I_{1,r}` 的几何实例化与 del Pezzo 推论 |
| `08-newton-edge-general.md` | **(H1) 一般 Newton 边分类 v2（修正版）**：把原点 $(4,6)$-极小性读对（$\neg(\operatorname{ord}_0f\ge4\land\operatorname{ord}_0g\ge6)$）之后，极小有界类的地板是 **1/60**（**不是** 1/3444）；1/3444 是 Newton 边穷举对**非极小 / 一般边对**的精确算术地板 —— v1 把方向记反了，v2 逐条更正 |
| `09-delta3-standard-source.md` | `δ₃(ℙ²) > 0` 的「**标准来源**」引用链（编号步骤 `B/L/P/A/X`）+ **引用卫生**：Kollár *FoVG* Def–Thm 4.7 只管**开性**；构造性 + 下半连续属 **FEM–HXZ**；**ACC 属 HMX，且 ACC 单独不蕴含 `δ₃>0`** |
| `10-pic-retraction-nl.md` | 两个**自足定稿**的自然语言证明：`Pic` 收缩 `r∘weierstrassPicHom = id`；`R¹π_*𝒪_X = 𝒪_B(−3)` 与两列 Leray。含 **Aglib 已有机器清单**、**char 2 下每根纤维几何奇异**（新算）、以及把 `01` §4.1 的「`MW ⊇ E₀(ℂ)` 无限」更正（该族是常族的二次挠 ⟹ `MW = E₀[2]` 有限全挠，正确结论是 `Pic(X) ≠ ℤ²` 多出挠类、**秩仍 2**） |
| `11-external-inputs-G-A.md` | 外部输入 **G = ATG Corollary 5.9**（`main.tex:1297`，`\label{modular:cor:hilbert}`）与 **A = SimAdelic Theorem 1.3**（`main.tex:215`，`\label{thm:A3}`）的**逐字原文**定位（`openai/math`，commit `a2bbc6fd79`）+ 本仓编码对照（`PriceInput` / `UniformFamilyHeightBound` / `WeakSimAdelicInput`） |
| `12-delpezzo-hodge-table.md` | **del Pezzo Weierstrass Hodge 表**：十个光滑 del Pezzo 底上的闭式 $h^{1,1}=r+2$、$h^{2,1}=272-29r$、$e=-60d$，逐基手算；**三重交叉核对**（$\dim\operatorname{Aut}(B)$ 有三条独立路线；$e=-60d$ 由判别式分层与模空间计数两条独立路逐底吻合），`06` 的 ℙ² 行 $(272,2,-540)$ 在第 1 行被逐字重现 |
| `13-delta3-final-value.md` | **`δ₃(ℙ²) = 1/60` 定稿（自然语言档案）**：L1–L5 已在 `BirkarProblem6/StringTheory/Cy3Delta3Value.lean` 中形式化（L6 抵消支一致界未形式化；以源码 docstring 为准） |

`01`–`07` 是 7 项的单篇报告，各自含：① 精确陈述（中英双语）、② 仓库里已有 / 所缺（逐条点名声明名与 PR 号）、
③ 证明骨架（编号步骤，逐步标注依据与缺口）、④ 障碍与反例检索、⑤ 可入 `paper30b/sec7.tex` 的段落（3–10 行）、
⑥ 到 Lean 的形式化成本估算。`00` 把 7 篇综合成条件证明形态，并按**依赖顺序**（§1 `R¹`/Leray → §2 Hodge → §3 格算术 →
§4 Pic 组装 → §5 阈值 → §6 开性 → §7 Torelli）重排。

`08`–`12` 是**第二批**（在 `00`–`07` 归档之后补入），体例承接 `01`–`07`，但各有侧重：`08` 是 `04` 里 (H1) 的
**修正版**（v1 把 $(4,6)$-极小的方向记反，导致 $1/3444$ 与 $1/60$ 的归属颠倒 —— 详见 §6 第 1 条）；
`09` 只做**引用卫生与链条编号**（哪一步谁真的给出、哪一步没给）；
`10` 把 `01`/`02` 两篇收成**定稿**的自然语言证明，并更正 `01` 的一条反例读法；
`11` 是外部输入 G / A 的**原文台账**；`12` 把 `06` 的 ℙ² 单点扩成**十个 del Pezzo 底的整张表**。
标签沿用同一套 `[R]/[D]/[H]/[G]`；`10` 另用 `[A]`（Aglib 已证）与 `[S]`（经典标准定理，仓库与 Aglib 均无）。

## 2 七项状态总表

| 文件 | 封存项 | 状态 | 一句话现状 |
|---|---|---|---|
| `01` | `Pic(X_{f,g}) →⁺ ℤ²` 满射性 / 收缩 | **已知为假-反例**（满射句） | 账本里的「满射（`Pic(X) = ℤ²` for very general `f, g`）」**去掉量词就是假命题**：显式反例 $k=\mathbb C$、$f=0$、$g=cq^3$（满足 `(4,6)`-极小与 $\Delta\not\equiv0$，仍落在论文自己的源类 $\mathfrak F_{\mathrm{ell}}$ 内）使 $\operatorname{rank}\operatorname{Pic}(X)\ge3$。正确形态是**收缩** `(S-split)`：$r\circ\texttt{weierstrassPicHom}=\mathrm{id}$，$r(P)=(P\cdot F,\;P\cdot\ell+3P\cdot F)$ —— 这是 7 项里**离无条件最近**的一格（C3，约 1200–2500 行）。 |
| `02` | `R¹π_*𝒪_X` / Leray 谱序列 / `h^{0,q}(X)` | **可证-条件**（C2），待接上游库 | 两列 Leray 路线在 7 条假设下**逻辑完整**；真正的缺口是 **Aglib 侧的 `rightDerived` 与两列 Leray 机器**（`q≥1` 的层机器本仓 0 条声明）。$R^1$ 的**取值**另有一条纯 `[R]` 数值强制路线（可到 C3）。 |
| `03` | 族层 `IsSlc` / `IsKlt` 开性 | **可证-条件**（C1；纤维层 C2） | 纤维层几何证书齐（十类表、`kodaira_delta_lct_ge_one_sixtieth`、七个短式分层的 21 条 `disjoint_*`），只差 **scheme 级可求值谓词**与 `Flat` 粘合；**开性本体**依赖 Kollár *FoVG* Def–Thm 4.7 + 有界性 + `lct` 下半连续 + MMP。 |
| `04` | 一致 `δ₃`（T3-c） | **已知为假-反例**（朴素表述） | 「对全体 `(f,g)`、全体赋值有一致正 `δ₃>0`」是**假**的：两条独立机制把 `lct` 打到 0（M1 `codimTwo_no_uniform_lct_lower_bound`；M2 `fNeZero_cancellation_ratio_unbounded`）；「只加 `(4,6)`-极小性、不加次数界，`δ₃>0` 就成立」也是**假**的（反例族 $(-3s^2+s^m,\,2s^3)$）。**有界类**下的 $\delta_3(\mathbb P^2)>0$ 本身**仍 open**（C1 条件形态）。$1/3444$ 不是 $\delta_3$。 |
| `05` | Torelli / 模空间 | **数学 open**（C0） | 三重 Torelli 与粗模空间 $M_{\mathfrak F}, M_{\Xi'}$ 的**对象在仓库与依赖库中都不存在**（连陈述都要先造对象）：$H^3$、Hodge 滤过、Gauss–Manin、周期域、局域→全局 Torelli 桥全缺。**但**去标记（条件形）、$M_{1,1}(k)\cong\mathbb A^1_j(k)$、$\mathbb Z^2$ 数值 Torelli 是无条件 `[R]`。 |
| `06` | Hodge 菱形（`(2,272)`、`e=−540`） | **可证-条件**（边 C2、中间两行 C1） | 菱形的**三条边** $(1,0,0,1)$ 由 `02` 的 Leray 严格算出；中间两行 $h^{1,1}=2$、$h^{2,1}=272$ 在 8 条假设下条件推导，且与 #94/#97/#98/#108 已证数值互相自洽 —— 三者**均非本仓定理**。可行 Lean 产物只是**契约**（表 + 恒等式字段 + 数值 inhabitant）。 |
| `07` | `NS(Bl_r ℙ²) = I_{1,r}` 几何实例化 | **可证-条件**（C2） | **格侧**无条件 `[R]`（PR #114，81 条声明：`gram_delPezzoLattice`、`dpK_self`、`card_minusOneFinset`、`card_rootFinset` 等，已到饱和）；**几何侧**需 6 条假设（`Bl_r` 的 scheme、`Pic` 分裂、曲面相交配对、曲面 RR ／丰盈判据、曲线 ↔ 类字典），估计 1–2 人年。建议**不**立项。 |

按状态归并：

- **可证-条件（3 条）**：`03` 族层开性、`06` Hodge 菱形、`07` NS 几何实例化。
- **已知为假-反例（2 条）**：`01` 的满射句、`04` 的朴素一致 `δ₃` —— 两者都给出**可用的弱化 / 条件形态**（`01` 的收缩、`04` 的有界类版本），账本句需要补量词或改写。
- **数学 open（1 条）**：`05` 三重 Torelli / 粗模空间。
- **待接上游库（1 条）**：`02` `R¹π_*` / Leray —— 条件形态 C2 已写全，缺的是 Aglib 的 `rightDerived` 与两列 Leray。

## 3 证据等级标注

汇编与各单篇报告统一使用同一套标签，**没有任何一步**标成「已证」而实际只有 prose 支撑：

| 标签 | 含义 |
|---|---|
| `[R]` | **仓库已证**：由某条具体 Lean 声明直接读出（必给 `文件 : 声明名`，行号已核） |
| `[D]` | **本稿推导**：由上一步和 / 或 `[R]` 推出；可逐行复核（含手算） |
| `[H]` | **假设**：假设清单里的 `(Hk)`，或一条**未形式化的经典定理**（Grauert / EGA III / Hartshorne III / 相对对偶 / Leray 谱序列 / Lefschetz (1,1) / Castelnuovo / Shioda–Tate / Kollár 式开性 / HMX） |
| `[G]` | **缺口**：需要一个仓库里**没有**的对象或定理（并注明是工程缺口 / 库缺口 / 开放数学） |

原则：一步若同时用到 `[R]` 与经典定理，取**较弱者**作标签（依赖 `[H]` 则整步标 `[H]`，并在文字里注明同时用了哪条 `[R]`）；
仓库 docstring 的断言一律降级为 `[H]` 或 `[G]`。

结论强度刻度（用于总表）：**C3** 假设几乎全在「Mathlib + Aglib + 本仓」已证范围内 ⟹ 离无条件定理最近；
**C2** 假设是可明说的数学命题、证明在假设下完整；**C1** 依赖未形式化的经典定理；
**C0** 只能把命题写下来（结论里的对象本身不存在，连陈述都要先造对象）。

## 4 落点与相关文件

- **账本**：`docs/FutureWork.md` 的 **Tier 4** 一节（封存项原句在 `FutureWork.md:85,95,166,174` 一带；本目录的 Tier-4 段落末尾也有一句指针）。
- **论文侧**：`paper30b/sec7.tex`（编译 §9），其「仍未做」清单正是这 7 项的落点；
  `paper30b/sec6.tex:123`、`sec3.tex:171`、`sec1.tex:75,96` 同记。
  `paper30b/` 位于论文仓库 `id5463/birkar-problem6-paper`（本仓库只有 `paper30/`，即单文件版 `main.tex`）。
  汇编附录 B 给出三段可直接插入 `sec7.tex` 的 LaTeX（条件定理 / 去重后的 14 条共用假设 / 一句状态声明）。
- **本目录的副本**：同一批 13 个文件（`00`–`12` + 本索引 `README.md`）也镜像在 `id5463/birkar-problem6-paper` 的 `tier4-proofs/` 下。

## 5 诚实边界（请连同结论一起引用）

1. **未联网核对。** 所有经典定理的小节号 / 定理号一律标注「未联网核对」；引用一律用「作者 + 书名 + 粗粒度节号」的安全写法（例：EGA III §7.5–7.9 / Hartshorne III.12）。
2. **不是 Lean，未跑 `lake`。** 本目录不含 Lean 代码，未运行 `lake` / `lean`，未修改任何 Lean 源文件。所有「仓库已有」都指**声明存在**，不等于七个封存项的结论已被 Lean 证明。
3. **行号以特定提交为准。** 行号核对以题面给定的 `main` 快照为准；若上游新增 PR，行号可能漂移，**声明名**才是稳定锚点。
4. **两个「零」是同一件事。** 「0 条几何 / 0 条族层 / 0 条 Hodge / 0 条三重 Torelli」说明仓库已证层停在「系数层 / 纤维层 / 数值格层 / 抽象契约层」，而这 7 项的结论全部要求「族层 / 上同调层 / 几何实例化层」。
5. **两条已被反例否证**的账本句（`01` 的满射、`04` 的朴素一致 `δ₃`）**不要**照抄进论文或账本；请用本目录给出的带量词 / 条件化形态。

## 6 第二批（`08`–`12`）的补记

1. **`08` 是 v1 的修正版，请以 v2 为准。** v1 把原点 $(4,6)$-极小性的方向记反了（写成
   $\operatorname{ord}_0f\ge4\land\operatorname{ord}_0g\ge6$，那恰是 `nonMinimalProjSet46` / `depthProjLocus 4 6` 的**零轨迹**），
   于是把 $1/3444$ 当成了极小类的地板。v2 的正确读数：极小有界类（$\deg f\le12,\deg g\le18$）的地板是
   $\mathbf{1/60}$（无抵消）与 $1/32$（抵消截断 [R]）之小者 $=1/60$；**$1/3444$ 是 Newton 边穷举对非极小 / 一般边对
   的精确算术地板**（等号仅在 $f=0,(7,41)$，权 $(574,861,246,42)$），它作为适配边对的算术仍然正确 [R]，但**不是**极小类的下界。
   $\delta_3(\mathbb P^2)$ 的候选值应据此重排。
2. **`09` 的结论是「哪一步归谁」，不是「我们证明了 $\delta_3>0$」。** Kollár *FoVG* Def–Thm 4.7 只负责**开性**；
   构造性 + 下半连续属 **FEM–HXZ**；**ACC 属 HMX，且 ACC 单独推不出 $\delta_3>0$**
   （$x^d+y^d$ 的反例在固定维数、固定系数集 $\{1\}$ 下被 ACC 完全允许）；在有界类上 ACC 甚至不是工具而是**推论**。
   域限制（$\deg f=12$、$\deg g=18$）是**必要**的：两条坍缩机制 (M1)(M2) 都住在类外。
3. **`10` 更正了 `01` 的一条反例读法，并新增两条。** `01` §4.1 的「$\operatorname{rank}\operatorname{Pic}(X)\ge3$、
   $MW\supseteq E_0(\mathbb C)$ 无限」是错的：该族是常族的**二次挠**（覆盖 $C=\{u^2=q\}$ 是双覆盖 $\mathbb P^2$ 沿光滑六次的 K3，
   $\operatorname{Alb}(C)=0$ ⟹ 截面必为常截面 ⟹ $MW=E_0[2]=(\mathbb Z/2)^2$ **有限、全挠**）。
   满射句**仍为假**，但正确结论是 $\operatorname{Pic}(X)\ne\mathbb Z^2$（多出挠类）、**秩仍 2**；要 $\operatorname{rank}\ge3$ 须另用非挠截面机制。
   另新增：**char 2 下该模型每根纤维几何奇异**（$p=2$ 时 $\partial W/\partial y\equiv0$，奇点恰是 $x^2=f(b),y^2=g(b)$，
   在 $\bar k$ 上恒有解；$\sigma(b)$ 仍光滑，故收缩不受影响）；以及 `02` §4.2′ 的 Hilbert 多项式常数项更正（应为
   $r\,\chi(\mathcal O(b))+cb+\chi(E)-r$）与三处行号小更正。
4. **`11` 只钉外部原文，不主张 G / A 已被形式化。** `openai/math` 的 `main` 为 commit `a2bbc6fd79…`；
   G = `preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex:1297`（`\label{modular:cor:hilbert}`，Corollary 5.9）；
   A = `preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex:215`
   （`\label{thm:A3}`，Theorem 1.3）。本仓用 `PriceInput` / `UniformFamilyHeightBound` / `WeakSimAdelicInput` 把它们编码成**假设结构**；
   没有任何一条本仓 Lean 定理把 G / A 当已证前提去推无条件结论。
5. **`12` 的表是 `06` 的推广，且「固定底计数」有一处需修正。** 闭式
   $h^{1,1}=1+\rho(B)=11-d=r+2$、$h^{2,1}=29d+11=272-29r$、$e=2(h^{1,1}-h^{2,1})=-60d$ 对全部 10 个底成立；
   但朴素的固定底计数 $h^{2,1}_{\rm fix}=31d+1-\dim\operatorname{Aut}(B)$ **只在底刚性时（$r\le4$）正确** ——
   $r=5,6,7,8$ 时它比真值少 $h^1(T_B)=10-2d$，而这个差额正是 $d$ 次 del Pezzo 模空间的维数（底本身在形变）。
   表格因此并列 $h^{2,1}_{\rm fix}$ 与差额，不隐藏。交叉核对：$\dim\operatorname{Aut}(B)=\max(0,2d-10)$ 有三条独立路线，
   $e=-60d$ 由判别式分层与模空间计数两条独立路逐底吻合，且与 `#108` 的 Wall 契约（$2\mid C_{xxy}-C_{xyy}$、$12\mid 2C_{xxx}+c_2x$）相容。
6. **头部第 5–6 行的 gate 数字是 `00`–`07` 首次镜像时的快照**（469 Lean files / 3283 audited declarations，
   114 axiom-free / 3169 standard）。此后 `main` 又在其上落了几批 PR —— 其中 PR #121 追加了 9 个 `BirkarProblem6/Props/*`
   **构建根**（`.github/workflows/lean_action_ci.yml` 同时改成并行矩阵），所以那三个数字**只会更旧**；
   要看当前值请读本仓库最近一次 CI 的 gate 行。本批入档**不改变**任何 gate 数字：
   `gate.sh` 只扫 `BirkarProblem6/**/*.lean` 与根 `BirkarProblem6.lean`，而本目录没有一个字节的 Lean。
7. **本批同样未联网核对。** 经典定理的小节号 / 定理号仍标「未联网核对」；行号以 `11` 记录的
   `I:\birkar-local` HEAD `f5f6f0269785…` 与 `openai/math` commit `a2bbc6fd79…` 为准，**声明名**才是稳定锚点。
   本批的 `08`、`12` 还各有一处**对前一批（`04`、`06`）的更正**，请连同被更正处一起读。

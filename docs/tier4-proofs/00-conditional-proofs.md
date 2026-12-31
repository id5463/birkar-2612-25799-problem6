# 00 — Tier-4 封存项的**条件证明汇编**（conditional proofs，自然语言 / 非 Lean）

> **本文件是什么。** 把 `I:\birkar-paper-draft\t4-proofs\` 里已经写好的 6 份 Tier-4 分析报告综合成**一份条件证明汇编**：
> 每个封存项写成一个**条件定理**（假设清单 `(H1)…(Hk)` ⟹ 结论），并给出**逐步的自然语言证明**，每一步标注依据类型。
> 用户明确要的是「**即便不好用的完整证明也写出来**」——所以这里**不是**障碍报告，也**不是**「未做清单」，
> 而是把每一条 Tier-4 条目**当作一个条件命题写全**：假设写在前面，结论写在后面，中间的每一步都点名它用的是哪一类依据。
>
> **本文件不是什么。**
> * **不是 Lean**：不含任何 Lean 代码，不改动 `I:\birkar-local` 的任何文件；未运行 `lake` / `lean`。
> * **不是联网成果**：本次**未**使用 `web_search`、未访问网络。**所有经典定理的小节号 / 定理号一律标注「未联网核对」**，
>   引用一律用「作者 + 书名 + 粗粒度节号」的安全写法（例：「EGA III §7.5–7.9 / Hartshorne III.12，**未联网核对**」）。
> * **不是新数学**：本汇编的数学内容几乎全是经典定理（Grauert、EGA III、Hartshorne III、相对对偶、Leray 谱序列、
>   Lefschetz (1,1)、Castelnuovo、Shioda–Tate、Kollár 式开性、HMX）在 Weierstrass 椭圆三重 $X_{f,g}$ 这一个具体模型上的实例化
>   —— 唯一的实质增量是**把每条假设精确点名**、**把每条结论的强度标定**、以及**把跨项共用的假设去重**（附录 A）。
> * **不是「障碍清单」**：障碍与缺口只作为「假设」或「缺口点名」出现；每节末的 ⑤ 只用**三行**判「哪一句是假的 / 哪一句确实 open / 不要夸大」。
>
> **读入来源**（全部只读）：
> * `I:\birkar-paper-draft\t4-proofs\01-pic-surjectivity.md`（339 行）
> * `I:\birkar-paper-draft\t4-proofs\02-r1-pushforward-leray.md`（655 行）
> * `I:\birkar-paper-draft\t4-proofs\03-klt-slc-openness.md`（628 行）
> * `I:\birkar-paper-draft\t4-proofs\04-uniform-delta3.md`（409 行）
> * `I:\birkar-paper-draft\t4-proofs\05-torelli-moduli.md`（450 行）
> * `I:\birkar-paper-draft\t4-proofs\06-hodge-diamond.md`（471 行）
> * 参考：`I:\birkar-local\docs\FutureWork.md`（Tier 账本，L63–L111 与 L146–L189 两份快照）、
>   `I:\birkar-paper-draft\paper30b\sec*.tex`、`paper30b\sync-notes.md:332`（「仍未做」总表）。
> * Lean 侧核对：`I:\birkar-local`（`main` HEAD = **`f5f6f0269785cce36d8bd22dfca0024b81297f27`**，Merge PR #116；
>   469 个 `.lean` 文件；`git status` 有 4 处未跟踪：`StringTheory/WeierstrassRelativeCanonicalSmooth.lean` 与
>   `TestBase.lean` / `TestPair.lean` / `TestPair2..5.lean`）。**行号一律以 `f5f6f026` 为准**。
>   题面提到的远端 `main` `fde0fdd9` 在本克隆中**不是有效对象**（三个报告都独立核对过：`git cat-file -t` 报 `Not a valid object name`），
>   与 `f5f6f026` 的差别只是 PR #117（CI 的 oleans artifact 缓存），不含 Lean 数学内容。
>
> **只读纪律**：本文件是唯一产出。**未改**任何 Lean 源、**未**新增 Lean 文件、**未**跑 `lake`/`lean`、**未**联网。

---

## 依据标签（本汇编统一使用）

| 标签 | 含义 |
|---|---|
| `[R]` | **仓库已证**：由 `I:\birkar-local` 里某条具体 Lean 声明直接读出（必给 `文件 : 声明名`，行号已核） |
| `[D]` | **本稿推导**：由上一步和/或 `[R]` 推出；可逐行复核（含手算） |
| `[H]` | **假设**：本节假设清单里的 `(Hk)`，或一条**未形式化的经典定理**（此时必点名：Grauert / EGA III §7.5 / Hartshorne III.12 / 相对对偶 / Leray SS / Lefschetz (1,1) / Castelnuovo / Shioda–Tate / Kollár 式开性 / HMX，并注「**未联网核对**」） |
| `[G]` | **缺口**：需要一个仓库里**没有**的对象或定理；给出它的**名字**（以及它是「工程缺口」还是「库缺口」还是「开放数学」） |

**原则**：一条步骤若同时用到仓库定理与经典定理，取**较弱者**的标签（即若依赖 `[H]`，整步标 `[H]` 并在文字里注明它同时用了哪条 `[R]`）。
**没有任何一步**标成「已证」而实际只有 prose 支撑 —— 仓库的 docstring 断言一律降级为 `[H]` 或 `[G]`。

**强度刻度**（用于 §0 总表与每节的 ①「结论强度」）：

| 级 | 含义 |
|---|---|
| **C3** | 假设几乎全在「Mathlib + Aglib + 本仓」已证范围内，结论主体是已证定理的组装 ⟹ 离无条件定理最近 |
| **C2** | 条件定理：假设是可明说的数学命题，证明在假设下**完整**（中间不欠账） |
| **C1** | 弱条件定理：证明依赖**未形式化的经典定理**（点名 + 未联网核对），逻辑链完整但基座不在库 |
| **C0** | 只能把命题**写下来**：结论里的对象本身在仓库与依赖库里都不存在（连陈述都要先造对象） |

---

## 0 总表：七项 × 七个维度

七项按「从最能用（C3）到最不能用（C0）」之外的另一条轴排列 —— **按依赖顺序**（先 R¹/Leray 基建，再 Hodge，再格算术，再 Pic 组装，再阈值，再开性，最后 Torelli）。
这条顺序不是口味：§1 的 `R^q` 与 Leray 基建是 §2 的 Hodge 边、§7 的 $H^3$ 的共同上游（见附录 A 的 A4）。

| # | 封存项 | 条件命题一句话 | 假设条数 | 结论强度 | 现成 Lean 定理数（可直接当定理用） | 建议是否立项 | 建议落点 |
|---|---|---|---|---|---|---|---|
| §1 | **`R¹π_*𝒪_X` / Leray / `h^{0,q}`** | 若 `π` 平坦、真、有限表现且纤维是平面三次曲线，则 `R¹π_*𝒪_X ≅ 𝒪_B(−3)` 为线丛、`R^q=0 (q≥2)`、两列 Leray 长正合退化 ⟹ `h^i(X,𝒪_X)=(1,0,0,1)`、`χ(𝒪_X)=0` | **7** | **C2**（两列 Leray 路线）；`R¹` 的**取值**另有纯 `[R]` 数值强制路线（可到 C3） | **18 条** `q=0` 层（`weierstrassPushforwardIso`/`fwdTuple_*`/`weierstrassH0_eq_one`/`weierstrassCY3EulerChi_eq_poly`/`weierstrassSnapperTriple`/`weierstrass_hrr_check`/`weierstrassSigmaP2_pullback_picHom`…），**0 条** `q≥1` | **是**（分两档：`Flat`+`fp`+`π_*𝒪_X ≅ 𝒪_B` 先做，1 周；`R¹`+两列 Leray 后做，6–10 周） | **`sec7.tex`（编译 §9）**，插在 L99「T3-b 与 Tier 4 的后续」段之后 |
| §2 | **Hodge 菱形（Wall 契约的 `(2,272)`、`e=−540`）** | 若分次推前分解与 `R¹π_*𝒪_X=𝒪_B(−3)` 成立，且 `X_{f,g}` 在非空 Zariski 开阔集 `U` 上光滑、`ω_X≅𝒪_X`，则对 `(f,g)∈U`：菱形**边**为 `(1,0,0,1)`（**由 §1 严格算出**），中间两行为 `h^{1,1}=2`、`h^{2,1}=272`，且 `e(X)=−540=2(2−272)` | **8** | **C1**（边）= C2；中间两行 = C1（依赖 Hodge 理论 / Shioda–Tate / NL） | **11 条** 数值/契约层（`weierstrassCY3EulerChi_eq_poly`、`weierstrassSecondChern`、`weierstrassSnapperTriple`、`isWallCalabiYauIntersection_weierstrass`、`weierstrassRiemannRochEuler_eq`…），**0 条** `h^{p,q}` | **部分立项**：建议**只立**「Hodge 菱形**契约** + 数值校验引理」（沿用 PR #108 对 Wall 契约的做法），不立 `h^{p,q}` 本身 | **`sec7.tex`（§9）** |
| §3 | **`NS(Bl_r ℙ²)=I_{1,r}` 的几何实例化** | 若把 `Bl_r ℙ²` 造成概形、把曲面相交理论装进库，则对 `1≤r≤8`：`NS(Bl_r ℙ²)≅I_{1,r}=ℤH⊕⨁ℤE_i`（`H²=1`,`E_i²=−1`,两两正交）、`K=−3H+ΣE_i`、`ρ=1+r`，且被 `card_minusOneFinset`/`card_rootFinset` 计数的 `(−1)`-类与根**确实是曲线/除子的类** | **6** | **C2**（结论的**格侧**是无条件 `[R]`；几何侧 6 条假设） | **81 条** 格算术（`DelPezzoLatticeCounts.lean` 全文：`gram_delPezzoLattice`、`dpK_self`、`degree_bounds_of_isMinusOne`、`card_minusOneFinset(_table)`、`card_rootFinset(_table)`…），**0 条** 几何 | **否**（格侧已做完且**不需要**再做；几何侧需曲面相交库 = 月级以上，ROI 低） | **`sec7.tex`（§9）**，一句状态即可（`sec3.tex` L171 已有该项的「仍未做」句） |
| §4 | **`Pic(X_{f,g}) →⁺ ℤ²` 的收缩（`weierstrassPicHom` 的 retraction）** | 对任意域 `k` 与任意齐次 `(f,g)`（12/18 次），若纤维 `F=X×_{ℙ²}Spec k` 作为**概形**存在且真、整、1 维，且 `ℓ≅ℙ¹_k⊂X` 可用，则存在 `r:Pic(X)→⁺ℤ×ℤ` 使 `r∘weierstrassPicHom=id`；**其中 `r(P)=(P·F,\;P·ℓ+3P·F)` 正是 PR #94 的 Snapper–Kleiman 数值类** | **7** | **C3**（最接近无条件：无任何 Hodge / MMP 依赖，唯一硬假设是 `IsProper F_b` 与纤维概形化，在 Mathlib+Aglib 能力内） | **10 条** 本仓（`weierstrassPicHom`、`weierstrassPicHom_injective`、`weierstrassSigmaP2_pullback_picHom`、`weierstrassSigmaP2_pullback_sigma`、`weierstrassSigmaP2_comp_piP2`、`residual5_hA'_of_pic_retraction`、`weierstrassAffineFibreScheme_isIntegral`、`weierstrassCurvePairing`…）+ Aglib 的 `properCurveProductFormula`（**已是定理**） | **是**（最高优先；且必须把账本里的「满射」改写成「收缩」） | **`sec7.tex`（§9）**（账本句就在那里；另需同步改 `FutureWork.md:85,95,166,174` 的量词） |
| §5 | **一致 `δ₃`** | 设 `B=ℙ²`、`𝔈(B)` 为次数有界的 klt 极小短 Weierstrass 三重类（`deg f=12`,`deg g=18`）；若 `𝔈(B)` 落在单一有限型参数空间、`lct` 在平坦族上构造性且下半连续、逐点 `lct>0`，则 `δ₃(B):=inf lct(X_{f,g},π^*Δ)>0`，且 `∀c>1/12`、`0<t<min{1,δ₃/c}` 有 `(X,tD_c)` klt | **6** | **C1**（有界路线依赖 FEM 型 lsc + 有界性；构造性路线依赖未形式化二维消解）；**无界两条坍缩机制则是 `[R]` 无条件**（C3） | **约 40 条** 逐权比值/十类表/有界碰撞（`weierstrass_codimTwo_delta3_threshold`、`codimTwo_no_uniform_lct_lower_bound`、`bounded_eight_uniform_636`、`weight_ratio_ge_3444_of_newton_edge`、`fNeZero_cancellation_ratio_unbounded`、`kodaira_delta_lct_ge_one_sixtieth`…），**0 条** `δ₃>0` | **部分立项**：立「陈述层 + 截断算术」（1 周，纯记账）；**不立**「全赋值下确界」（需 MMP 级库） | **`sec7.tex`（§9）** 主落；`sec5.tex`（§7，算术侧面）L90 后可放**数值附段**，但**只插一处主段** |
| §6 | **族层 `IsSlc`/`IsKlt` 的开性（Kollár *FoVG* Def–Thm 4.7 领地）** | 设 `S` 约化局部 Noether、特征 0，`π:X→S` 平坦/有限表现/真、几何纤维纯维 `d`，`Δ` 有效 `ℚ`-Weil 且无纤维含于 `Supp Δ`，`K_{X/S}` 在余维 1 处 `ℚ`-Cartier；则 `{s:(X_{s̄},Δ_{s̄}) 为 slc}`（resp. klt、lc）在 `S` 中 Zariski 开 | **6** | **C1**（依赖 Kollár *FoVG* Def–Thm 4.7 + 有界性 + `lct` lsc + MMP）；**纤维层判据达 C2**（几何证书齐、只差 scheme 级谓词） | **约 90 条** 纤维层（`KodairaFiber.{ordDelta,fiberLct,deltaLct}` 十类表、`kodaira_delta_lct_ge_one_sixtieth`、`depthBaseOpens`/`uslc` 链、七个短式分层的 21 条 `disjoint_*`、`nodal_mem_range_iff_eval_eq`、`nodal_residue_sum_zero`、`isFiberSLC_smoothOrNodal`…），**0 条** 族层 | **部分立项**：立「谓词层 + `Flat` 粘合 + `I_0∪I_1` 实例」（1–2 轮）；**不立**开性本体 | **`sec7.tex`（§9）**，紧接 L54 一带 `\textbf{族层 \texttt{slc} 未接。}` 段 |
| §7 | **Torelli / 模空间** | 若粗模空间 `M_𝔉`、`M_{Ξ'}` 存在、`H³(X_{f,g})` 与其 Hodge 滤过、Gauss–Manin、周期域、局域→全局 Torelli 桥、`H²` 格与 NL 型论证全部可用，则 (a) `ρ_R:M_𝔉→M_{Ξ'}` 准有限（finite Torelli）、(b) 两个 Weierstrass 数据给出同构三重 ⟹ 相差 `(u⁴,u⁶)` 标度与 `Aut(ℙ²)`（global Torelli） | **8** | **C0**（(a)(b) 的对象在库里都不存在）；**但**去标记（条件形）、`M_{1,1}(k)≅𝔸¹_j(k)`、`ℤ²` 数值 Torelli 是 **C3 / 无条件 `[R]`** | **约 120 条**（`residual4_demarking`/`residual4_pi_factor`/`residual4_sigma_ne_impossible`、`weierstrassJ_eq_iff_isomorphic`/`weierstrassJ_surjective`/`weierstrass_stabilizer_*`、`weierstrass_p2_h0_values`/`weierstrass_param_finrank_281`、`residual4_normal_form`、`weierstrass_cy3_demarking_core`…），**0 条** 三重 Torelli | **否**（三重 Torelli 与粗模空间**不可立项**）；只立「把 `M_{1,1}` 与 Mathlib `exists_variableChange_of_j_eq` 对齐」的诚实性小 PR（~50 行） | **`sec7.tex`（§9）**（L48 第 (4) 条与 L95 末句正是这两条的「仍未做」位置） |

**总表的三个可核对的读数**：

1. **七项里有 6 项的假设条数落在 6–8 之间** —— 这不是巧合：七项共用同一批上游基建（附录 A 的 A1「相对 `Proj` / 分次推前」、A2「`IsProper π`」、A3「`Flat`」、A4「`R^q` 机器」、A5「`H^3`/Hodge 理论」），所以「去重」后真正的独立假设只有 **14 条**（附录 A 的 A1–A14），而不是 7×7 = 49 条。
2. **「0 条几何 / 0 条族层 / 0 条 Hodge / 0 条三重 Torelli」的四个零是同一件事的四个侧面**：仓库的已证层停在「系数层 / 纤维层 / 数值格层 / 抽象契约层」，而七项的结论都要求「族层 / 上同调层 / 几何实例化层」。
3. **有两个条目**（§4 的收缩、§1 的 `R¹` 取值的纯数值路线）**不需要任何新库**：它们的假设全在 `Mathlib v4.34.1` + `Aglib 4f65be4e` + 本仓的能力范围内。这是本汇编给出的**唯一两个可近期闭合**的落点。

---

<sub>§1–§7 与附录 A–C 见下（全文约 288 KB / 2983 行，比预估的 120–200 KB 长；多出的部分主要是每节 ④ 的逐步算式与附录 A/C 的核对表）。</sub>

---

# §1 `R¹π_*𝒪_X` / Leray 谱序列 / `h^{0,q}(X)`

> 封存项来源：`FutureWork.md:85,95,166,174`（「`R¹π_*`、高阶 `H^q(X,𝒪_X(dσ+nH))`（`q>0`）与 Leray 谱序列」仍未做）；
> `paper30b\sec6.tex:123`（「把 `R^1π_*` 立为层定理、`q>0` 的 `H^q` 与 Leray 谱序列仍完全未做」）；
> `paper30b\sec7.tex`（编译 §9）的「仍未做」清单；`docs/FutureWork.md:25`（T2-a 条目末句）。
> 基础报告：`t4-proofs/02-r1-pushforward-leray.md`（655 行）。

## ① 条件命题

### 记号（全部来自仓库，不做改动）

| 名字 | 仓库对象 | 是否假设 |
|---|---|---|
| `k` | 域 `[Field k]`；**无** `CharZero`、**无** `IsAlgClosed` | — |
| `f, g` | `MvPolynomial (Fin 3) k`，`hf : f.IsHomogeneous 12`、`hg : g.IsHomogeneous 18`；**不**假设 `Δ = 4f³+27g² ≢ 0`、**不**假设光滑 | — |
| `B` | `ProjectiveSpace k (Fin 3)` $=\mathbb{P}^2_k$（仓库内同构方案 `p2Base k`，3 卡粘合） | — |
| `P` | `bundleScheme k 3`（9 卡粘合） $=\mathbb{P}_B(\mathcal{O}\oplus\mathcal{O}(6)\oplus\mathcal{O}(9))$ | — |
| `X` | `weierstrassCY3 k hf hg = weierstrassScheme k 3 hf hg`（9 卡 `Spec k[s,t,a,b]/(W_{i,\alpha})` 粘合） | — |
| `ι` | `weierstrassIncl : X ⟶ P`，`weierstrassIncl_isClosedImmersion` | — |
| `π` | `weierstrassPiP2 k 3 hf hg : X ⟶ ℙ²_k` | — |
| `σ` | `weierstrassSigmaP2 : ℙ²_k ⟶ X`，`σ ≫ π = 𝟙` | — |
| `H` | `π^*𝒪_B(1)` | — |
| `L` | `𝒪_B(3) = ω_{ℙ²}^{−1}`（`P` 的坐标底扭 `(0, 2m, 3m)`，$m=3$） | — |
| `𝒪_X(dσ+nH)` | `weierstrassDivLineBundle k hf hg d n`（`d : ℕ`、`n : ℤ`） | — |

### 条件命题（中文）

> **定理 T4-R1（`R¹` 与 Leray 的条件形）.** 设 `k` 为域，`f, g ∈ k[x₀,x₁,x₂]` 分别为 12 次、18 次齐次多项式。
> 设假设 **(H1)–(H7)** 成立。则：
>
> 1. **（高次消失）** $R^q\pi_*\mathcal{O}_X = 0$ 对一切 $q \ge 2$。
> 2. **（零次）** $\pi_*\mathcal{O}_X \cong \mathcal{O}_B$，且对一切 $d \in \mathbb{N}$、$n \in \mathbb{Z}$
>    $$\pi_*\mathcal{O}_X(d\sigma+nH)\;\cong\;\mathcal{O}_B(n)\oplus\bigoplus_{j=2}^{d}\mathcal{O}_B(n-3j).$$
> 3. **（一次）** $R^1\pi_*\mathcal{O}_X$ 是**线丛**，且
>    $$\mathrm{rk}\,\bigl(R^1\pi_*\mathcal{O}_X\bigr)=1,\qquad R^1\pi_*\mathcal{O}_X\cong\mathcal{O}_B(-3)=L^{-1}=\bigl(\pi_*\omega_{X/B}\bigr)^{\vee}.$$
> 4. **（扭转版）** 对一切 $n\in\mathbb{Z}$：$R^1\pi_*\mathcal{O}_X(nH)\cong\mathcal{O}_B(n-3)$；对一切 $d\ge 1$、$n\in\mathbb{Z}$：$R^1\pi_*\mathcal{O}_X(d\sigma+nH)=0$。
> 5. **（Leray 两列长正合）** 存在长正合列
>    $$\cdots\to H^1(B,\pi_*\mathcal{O}_X)\to H^1(X,\mathcal{O}_X)\to H^0(B,R^1\pi_*\mathcal{O}_X)\to H^2(B,\pi_*\mathcal{O}_X)\to H^2(X,\mathcal{O}_X)\to$$
>    $$\to H^1(B,R^1\pi_*\mathcal{O}_X)\to H^3(X,\mathcal{O}_X)\to H^2(B,R^1\pi_*\mathcal{O}_X)\to H^4(X,\mathcal{O}_X)=0,$$
>    据此
>    $$h^0(X,\mathcal{O}_X)=1,\quad h^1(X,\mathcal{O}_X)=h^2(X,\mathcal{O}_X)=0,\quad h^3(X,\mathcal{O}_X)=1,\qquad \chi(\mathcal{O}_X)=1-0+0-1=0.$$
> 6. **（一般 $D=a\sigma+bH$）** 对 $a\ge1$：$H^i(X,\mathcal{O}_X(D))\cong H^i(B,\pi_*\mathcal{O}_X(D))$；
>    对 $a=0$（$D=bH$）：$H^i(X,\mathcal{O}_X(bH))\cong H^i(B,\mathcal{O}_B(b))\oplus H^{i-1}(B,\mathcal{O}_B(b-3))$（$i\ge1$）。
> 7. **（数值合流）** 上述 1–4 与仓库已证的欧拉特征闭式 $2\chi(X,a\sigma+bH)=3a^3-3a^2b+ab^2-a+6b$ **双向一致**：
>    反之，仅由 2、3 的形状（`R⁰` 分解 + 一个未知线丛 $\mathcal{O}(-m)$ 的 $R^1$）+ 该闭式，**必**得 $m=3$。

### Conditional statement (English)

> **Theorem T4-R1 (conditional form).** Let $k$ be a field, $f \in k[x_0,x_1,x_2]_{12}$, $g \in k[x_0,x_1,x_2]_{18}$,
> $X = X_{f,g}$ the glued nine-chart Weierstrass threefold over $B=\mathbb{P}^2_k$, $\pi : X \to B$ its structure morphism,
> $\sigma$ the zero section. **Assume (H1)–(H7). Then:**
>
> (i) $R^q\pi_*\mathcal{O}_X = 0$ for all $q\ge 2$;
> (ii) $\pi_*\mathcal{O}_X \cong \mathcal{O}_B$ and $\pi_*\mathcal{O}_X(d\sigma+nH) \cong \mathcal{O}_B(n)\oplus\bigoplus_{j=2}^d\mathcal{O}_B(n-3j)$ for all $d\ge 0$, $n\in\mathbb{Z}$;
> (iii) $R^1\pi_*\mathcal{O}_X$ is a **line bundle**, of rank $1$, isomorphic to $\mathcal{O}_B(-3) = L^{-1} = (\pi_*\omega_{X/B})^{\vee}$;
> (iv) $R^1\pi_*\mathcal{O}_X(a\sigma+bH) = 0$ for all $a\ge1$ and all $b\in\mathbb{Z}$, while $R^1\pi_*\mathcal{O}_X(bH)\cong\mathcal{O}_B(b-3)$;
> (v) the two-column Leray long exact sequence holds and yields $h^i(X,\mathcal{O}_X)=(1,0,0,1)$, $\chi(\mathcal{O}_X)=0$;
> (vi) for $a\ge1$, $H^i(X,\mathcal{O}_X(a\sigma+bH)) \cong H^i(B,\pi_*\mathcal{O}_X(a\sigma+bH))$; for $bH$, $H^i(X,\mathcal{O}_X(bH))\cong H^i(B,\mathcal{O}_B(b))\oplus H^{i-1}(B,\mathcal{O}_B(b-3))$;
> (vii) items (i)–(iv) are **two-way consistent** with the repo's rational Euler-characteristic polynomial
> $2\chi(X,a\sigma+bH) = 3a^3-3a^2b+ab^2-a+6b$, and the shape in (ii)+(iii) with an unknown $\mathcal{O}_B(-m)$ **forces $m=3$**.
>
> **No smoothness, no discriminant non-vanishing, no characteristic-$0$, no algebraic closedness is used in (i)–(vii).**
> The only place where a Hodge-theoretic reading enters is the identification $h^{p,0}=h^{0,p}$ for $p=1,2$, which belongs to §2, not here.

### 结论强度

**C2**（假设下证明完整、无欠账），且有两条独立加固：

* 若 **(H7) 走「Grauert 常数 $h^0$ / 常数 $h^1$」** 这条，且 `IsProper`+`Flat`+`lfp` 三项在 **不用** 相对对偶的情况下落地，则本项到 **C3**（因为唯一非库的输入 Grauert 也可以改走 **(H4)+(H6) 的 Aglib 路线 + 数值强制**，见 Step 10–11）。
* `R¹π_*𝒪_X = 𝒪_B(−3)` 这个**取值**有一条**完全不用** Grauert / 相对对偶的纯 `[R]` 路线（Step 11：由仓库已证的 $\chi$ 闭式在 $a=0$ 的 $b$-系数数值强制出 $m=3$）。

## ② 假设清单 (H1)…(H7)

> 每条给：**数学陈述** / **仓库里对应对象或已有定理** / **若缺 → 形式化它的粗估代价**。

**(H1) 真性.** `IsProper (weierstrassPiP2 k 3 hf hg)`。
*English:* the family morphism $\pi : X_{f,g} \to \mathbb{P}^2_k$ is proper.
* 仓库对应：**无**（全仓 zero hit）。已有的只有 `weierstrassIncl_isClosedImmersion`
  （`BirkarProblem6/StringTheory/WeierstrassSchemeDemarkingModel.lean:3889`，`instance`，**已核**），
  以及**仿射权**上的 `projSpaceOver_isProper` / `projSpacePullback_isProper`
  （`Rules/WeierstrassFamilySlcAndLiteralA3.lean:119–146`，据报告 02 §2.1）与 `weierstrassSigmaP2_comp_piP2`（`:4199`，**已核**）。
* 仓库自己把根因写明：`StringTheory/WeierstrassRelativeStructure.lean:101–113` 的 honest scope note
  （「一般底上 `P(𝒪_B⊕L²⊕L³)` 的**相对 `Proj`** 没有；Aglib 的 `twistingSheaf` 只定义在 `ProjectiveSpace R ι` 上；
  relative Proj pushforward / graded-piece comparison **在 Mathlib v4.34.1 与 Aglib pinned revision 都不是定理**」，**已核**）。
* 若缺 → 形式化它：**先要相对 `Proj` 基建**（= 附录 A 的 **A1**），估 **1–3 周**（风险中：需要 9 卡粘合 ↔ 相对 `Proj` 的双向态射）；
  之后 `IsProper π` 本身 **3–5 天**（闭浸入真 + `ℙ²`-丛投影真 + `IsProper` 对复合与目标 Zariski 局部封闭）。

**(H2) 平坦性.** `Flat (weierstrassPiP2 k 3 hf hg)`。
*English:* $\pi$ is flat (in fact each of the nine affine charts is **free** over the corresponding ring of the base chart).
* 仓库对应：**无** `Flat π` 实例。已有的：`weierstrassCubicPoly_quotient_flat`
  （`Rules/…`，报告 03 §2.1）、`isFlat_monicQuotient`（`Rules/CartierDivisorRuleInstance.lean:662`，据报告 02 §3 Step 2）、
  `weierstrassCoeffStructure_flat`、`CommonAmbientSecDisc.flatπ`（`Rules/WeierstrassCommonAmbientRule.lean:595`，**把 `Flat` 当输入字段**）。
* 若缺 → 形式化它：**逐卡 3–5 天，零风险**。逐卡的自由性论证见 Step 3（`α=2` 秩 2、`α=1` 秩 3、`α=0` 用 `x₃` 可逆化到秩 2）。
* **注意三个不同的 `Flat` 对象被同一个词混称**（见附录 C 第 4 条）：(i) `Flat (scheme W → Spec R)`（仿射卡族，最便宜）；
  (ii) `Flat (π : X_{f,g} → ℙ²_k)`（9 卡粘合，本节要的）；(iii) `Flat (X → S)`（族层，§5/§6 要的）。三者**不可互推**。

**(H3) 有限表现.** `LocallyOfFinitePresentation (weierstrassPiP2 k 3 hf hg)`。
*English:* $\pi$ is locally of finite presentation (hence of finite type).
* 仓库对应：**无**整体实例。已有的：`weierstrassIdeal_compat`（9 卡上主理想兼容，据报告 02 §3 Step 3）。
* 若缺 → 形式化它：**逐卡主理想 + 9 卡拼装，3–5 天**。

**(H4) 高层直接像机器.** 存在 `R^q`-物件与它到 `H^q` 的对接：
`(Scheme.Modules.pushforward f).rightDerived n`（真 `R^n f_*`）、`higherDirectImageFlatBaseChangeMap_isIso_app`（平坦基变换同构）、
`derivedPushforwardPlus`、`Sheaf.H`（任意 `q : ℕ`）、`projectiveCohomologyDim`/`projectiveEulerChar`。
*English:* the derived-pushforward machinery `R^n f_*` and its comparison with `Sheaf.H` exist.
* 仓库对应：**本仓一格未用**（报告 02 §2.1 末段明确指出）。**Aglib `4f65be4e` 里已经有**：
`AlgebraicGeometry.Cohomology.Functoriality.Pushforward.derivedPushforwardPlus` /
`(Scheme.Modules.pushforward f).rightDerived n` /
`AlgebraicGeometry.Cohomology.BaseChange.HigherDirectImage.higherDirectImageFlatBaseChangeMap_isIso_app` /
`Algebra.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus.SerreLeray(.Edge)` /
`Sheaf.H` + `projectiveCohomologyDim` + `projectiveEulerChar`
（文件位置据报告 02 §2.1：`Cohomology/Functoriality/Pushforward.lean:37`、
`Cohomology/Projective/HilbertPolynomial/EulerCharacteristic.lean:55,63`）。
* 若缺 → 形式化它：**只是 import 与实例化**（工程缺口，非库缺口）。估 **2–4 周**（要判 `R^n` 与 `Sheaf.H^n` 的对接，Aglib 已有 `rightDerivedSingleHomologyIso`，已很接近）。
**这条是本节成本判断的关键**：报告 02 §0 与 (O4) 都指出，把它估成「无库可用」会把成本高估一个量级。

**(H5) 纤维模型判读 + 纤维 $h^0/h^1$.** 存在同构
$$E_b \;\cong\; V(W_b) \subset \mathbb{P}^2_{\kappa(b)},\qquad W_b = y^2z - x^3 - f(b)\,x z^2 - g(b)\,z^3,$$
且由此（$W_b \ne 0$ 恒真，因 $y^2z$ 项恒在）有 Koszul 短正合列
$$0 \longrightarrow \mathcal{O}_{\mathbb{P}^2}(-3) \xrightarrow{\ \cdot W_b\ } \mathcal{O}_{\mathbb{P}^2} \longrightarrow \mathcal{O}_{E_b} \longrightarrow 0,$$
进而 $h^0(\mathcal{O}_{E_b}) = h^1(\mathcal{O}_{E_b}) = 1$、$p_a(E_b) = 1$、$\chi(\mathcal{O}_{E_b}) = 0$。
*English:* each fibre is a plane cubic $V(W_b)\subset\mathbb{P}^2_{\kappa(b)}$ and has $h^0=h^1=1$, $\chi=0$.
* 仓库对应：**卡级方程有**——`weierstrassChartPoly_two` 与 `weierstrassChartPoly_two_eval4`
  （`StringTheory/WeierstrassFibreIrreducible.lean`，据报告 02 §1.1）；**整体判读无**——
  整仓从未声明「纤维 $= V(W_b)\subset\mathbb{P}^2$」（报告 02 的 (O9)）；`0 → 𝒪(−3) → 𝒪 → 𝒪_E → 0` 无陈述（(O5)）；
  纤维 $h^1$ 无陈述。
* 若缺 → 形式化它：**模型判读 + Koszul 列 1–2 周**（风险中：要先钉死读法 —— 普通 $\mathbb{P}^2$ vs 加权 $\mathbb{P}(1,2,3)$，两条读法给同一对数字，但形式化前必须先选定）。
  **注意**：`h^0=h^1=1` **与纤维是否奇异无关**（$W_b\ne 0$ 恒真），所以节点 $I_1$、尖点 $II$、甚至非约化纤维都一致 ——
  这条不是「光滑椭圆曲线 $h^1=1$」的推广，而是**算术亏格恒 $1$**（每一步在 Step 5 写出）。

**(H6) Leray 两列长正合.** 存在长正合列
$$\cdots\to H^p(B,\pi_*\mathcal{O}_X)\to H^p(X,\mathcal{O}_X)\to H^{p-1}(B,R^1\pi_*\mathcal{O}_X)\to H^{p+1}(B,\pi_*\mathcal{O}_X)\to\cdots$$
（等价于 $E_2^{p,q}=H^p(B,R^q\pi_*\mathcal{O}_X)\Rightarrow H^{p+q}(X,\mathcal{O}_X)$ 在只有两列 $q\in\{0,1\}$ 时的退化形式）。
*English:* the two-column Leray/Grothendieck long exact sequence ($q\in\{0,1\}$ only).
* 仓库对应：**无**。Mathlib `Mathlib/Algebra/Homology/SpectralSequence/` 只有 `Basic.lean` 与 `ComplexShape.lean`
  （同调复形层的谱序列骨架），**没有** Grothendieck / Leray 谱序列；Aglib 的 `SerreLeray(.Edge)` 是**导出范畴传输**
  （「五点 / 边态射」形态，**不是** $E_2$ 页模型 —— 报告 02 的 (O7)）。
* 若缺 → 形式化它：**两列形态 1–3 周**（Aglib `SerreLerayEdge` 已经就是这个形状）；**完整 $E_2$ 谱序列模型 2–4 月、风险极高、且本条目不需要**（想陈述「$E_2$ 退化」本身才需要自建）。
  **这条是本节的第二个成本关键**：本节所有数字只需要**两列**。

**(H7) Grauert / 相对对偶（二择一，也允许都不用）.** 下列三者**任一**成立即可：
* **(H7a) Grauert 侧面**：「常 $h^0$ ⇒ $R^0$ 局部自由且基变换同构」与「常 $h^1$ ⇒ $R^1$ 局部自由且基变换同构」；
* **(H7b) 相对对偶**：$(R^1\pi_*\mathcal{O}_X)^{\vee} \cong \pi_*\omega_{X/B}$；
* **(H7c) 都不用**：只用 (H4)+(H6) 加仓库已证的 $\chi$ 闭式做**数值强制**（Step 11）。
*English:* Grauert / cohomological base change / relative Serre duality, or none of them.
* 仓库对应：**无**。`WeierstrassRelativeCanonicalGlobal.lean`（PR #88）只证**卡级** $\omega_{X/B}\cong\mathcal{O}$（仿射底、光滑卡）；
  `WeierstrassRelativeCanonicalSmooth.lean` 证光滑轨迹上 $\omega_{X/B}$ 可逆类为零（`weierstrass_smoothLocus_omega_iso_unit`，`:2812`，**已核**，但该文件**未跟踪**）；
  相对 Serre 对偶 $(R^1\pi_*\mathcal{O}_X)^{\vee}\cong\pi_*\omega_{X/B}$ 无。
* 标准定理点名：Grauert 定理 / cohomology and base change = **EGA III §7.5–7.9 / Hartshorne III.12 / Mumford *Abelian Varieties* §5**（**未联网核对**）；
  相对 Serre 对偶 / Grothendieck 对偶 = **Hartshorne III.7（光滑投影情形）+ EGA III §7.11 / Deligne, *Cohomologie à supports propres*（SGA 4 XVII）**（**未联网核对**）。
* 若缺 → 形式化它：**(H7a): 2–6 周，风险高**（Grauert 与相对对偶都不是库定理，可能要自建）；**(H7c): 0 额外代价**（只走数值系数比较）。
  **本节推荐 (H7c)**，把 (H7a)/(H7b) 当作独立交叉核对。

**假设条数 = 7**（(H1)–(H7)）。

## ③ 逐步证明

编号 1..16。每步一句话 + 依据。凡引用经典定理均注「**未联网核对**」。

**Step 1（把 9 卡粘合读成基卡上的闭子概形）.** 在每张基卡 $D_+(s_i)$ 上，`baseElem k i i = 1`、`bE = bU = 1`，
故三张纤维卡 $(i,0)/(i,1)/(i,2)$ 的转移单位退化为标准 $\mathbb{P}^2$ 比值，于是 $\pi^{-1}(D_+(s_i))$ 就是
$\mathbb{P}^2_{k[s,t]}$ 中的闭子概形 $V(\bar W_i)$，方程分别为
$$y^2z-1-fz^2-gz^3,\qquad z-x^3-fxz^2-gz^3,\qquad y^2-x^3-fx-g.$$
*依据*：**`[D]`**（`bundleChartToOverlap` 的转移律逐卡手核；报告 02 §1.1 与 §3 Step 1.2）。
**`[G]` 缺口**：`bundleScheme k m ≅ Proj(⊕ Sym)` / 「3 卡粘合 = $\mathbb{P}^2$」的粘合引理
（**工程缺口**，仓库有 `p2BaseIsoProjectiveSpace` 这一**先例**，但那是 $\mathbb{P}^2$ 本身，不是 $\mathbb{P}^2$-丛）。

**Step 2（(H1) ⇒ $\pi$ 真）.** $\iota: X \to P$ 是真闭浸入 ⇒ 有限 ⇒ 真；`bundleProj` 在基卡上是 $\mathbb{P}^2_{k[s,t]}\to\operatorname{Spec} k[s,t]$，
由 `projSpaceOver_isProper` 真；`IsProper` 对复合封闭、对目标 Zariski 局部封闭 ⟹ `IsProper π`。
*依据*：**`[H]`(H1) + `[R]` + `[D]`**。`[R]` 部分：`weierstrassIncl_isClosedImmersion`（`WeierstrassSchemeDemarkingModel.lean:3889`，**已核**）、
`p2BaseIsoProjectiveSpace`、`projSpaceOver_isProper`（`Rules/WeierstrassFamilySlcAndLiteralA3.lean:119` 起，据报告 02 §2.1）。
标准定理点名：*properness of a projective bundle projection / closed immersions are proper / properness is Zariski-local on and stable under composition* ——
对应 **EGA II §5.5 / Hartshorne II.4** 一类的标准事实（Mathlib 已形式化其封闭性：`IsClosedImmersion → IsProper`、`Proper.comp`，
**命名与节号未联网核对**）。
**`[G]` 缺口**：Step 1 的粘合引理（**工程缺口**，上游是附录 A 的 **A1**）。

**Step 3（(H2) ⇒ $\pi$ 平坦）.** `Flat` 对源与目标都 Zariski 局部，故只需在 9 张卡上验证
$k[s,t,a,b]/(W_{i,\alpha})$ 对 $k[s,t]$ 平坦；逐卡初等代数：
* $\alpha=2$（$z=1$，仿射 Weierstrass 卡）：$W = x_3^2-x_2^3-fx_2-g$ 对 $x_3$ **首一（2 次）**
  ⟹ 商环以 $\{1,x_3\}$ 为基**自由秩 2** 于 $k[s,t,x_2]$ ⟹ 平坦；
* $\alpha=1$（$y=1$ 卡）：$W = x_3-x_2^3-fx_2x_3^2-gx_3^3$ 对 $x_2$ **首一（3 次）**（首项 $-x_2^3$） ⟹ **自由秩 3** ⟹ 平坦；
* $\alpha=0$（$x=1$ 卡）：$W = x_2^2x_3-1-fx_3^2-gx_3^3$。**不是**首一，但恒等式
  $1 = x_3\cdot(x_2^2-fx_3-gx_3^2)$ 说明 $x_3$ 在商环中**可逆**，故商环
  $\cong k[s,t,x_2,x_3,x_3^{-1}]/(x_2^2-x_3^{-1}-fx_3-gx_3^2)$，以 $\{1,x_2\}$ 为基**自由秩 2** ⟹ 平坦。
*依据*：**`[D]`**（逐卡自由性，报告 02 §3 Step 2）；可用仓库的 `isFlat_monicQuotient`（`Rules/CartierDivisorRuleInstance.lean:662`）
与 `affWeierstrassPoly_monic`（`WeierstrassAffPoleBound.lean:173`）把「首一 ⇒ 平坦」做成一行。
**`[G]` 缺口**：**工程缺口**（9 卡拼装），**零几何风险**。

**Step 4（(H3) ⇒ $\pi$ 有限表现）.** 每张卡是 `MvPolynomial (Fin 4) k` 模一个**主理想**（`weierstrassIdeal_compat`），
即有限表现 $k$-代数且 $k[s,t] \to$ 商环有限型；9 卡覆盖 ⟹ `LocallyOfFinitePresentation π`。
*依据*：**`[D]`**。**`[G]` 缺口**：**工程缺口**。

**Step 5（纤维的 $h^0=h^1=1$，任意域、任意支）.** 在 $\mathbb{P}^2_{\kappa(b)}$ 上 $W_b = y^2z-x^3-f(b)xz^2-g(b)z^3$；
$y^2z$ 项恒在 ⟹ $W_b \ne 0$；$\kappa(b)[x,y,z]$ 是域多项式环 ⟹ $W_b$ 是**非零因子** ⟹ Koszul 短正合列
$$0\to\mathcal{O}_{\mathbb{P}^2}(-3)\xrightarrow{\cdot W_b}\mathcal{O}_{\mathbb{P}^2}\to\mathcal{O}_{E_b}\to 0.$$
长正合 + $\mathbb{P}^2$ 的线丛上同调：$h^0(\mathcal{O})=1$、$h^0(\mathcal{O}(-3))=0$、$h^1(\mathcal{O})=h^1(\mathcal{O}(-3))=0$、$h^2(\mathcal{O})=0$，
以及 $h^2(\mathcal{O}(-3))=h^0(\mathcal{O})^{\vee}=1$ —— 最后一条在**任意域**上可由仓库的
`p2_eulerChar_twisting_int`（`WeierstrassSnapperNS.lean:394`，**已核**：$2\chi(\mathbb{P}^2_k,\mathcal{O}(m))=(m+2)(m+1)$ 对**一切** $m\in\mathbb{Z}$）
加 $h^0=h^1=0$ 读出（$\chi(\mathcal{O}(-3))=(-1)(-2)/2=1$）。于是
$$h^0(\mathcal{O}_{E_b})=1,\quad h^1(\mathcal{O}_{E_b})=1,\quad \chi(\mathcal{O}_{E_b})=1-1+0=0,\quad p_a(E_b)=1.$$
*依据*：**`[D]` + `[R]`（`p2_eulerChar_twisting_int`）+ `[H]`(H5)**。
标准定理点名：超曲面的 Koszul 列与 $\mathbb{P}^n$ 的线丛上同调 = **Hartshorne II.8 / III.5**（**未联网核对**）；
特征无关性来自「$W_b$ 非零因子」，不需要特征假设。
**`[H]`(H5) 的实质内容 = 纤维模型判读**；若改走**加权 $\mathbb{P}(1,2,3)$ 读法**，对应序列是 $0\to\mathcal{O}(-6)\to\mathcal{O}\to\mathcal{O}_E\to0$，
答案同为 $h^0=h^1=1$，但需要加权射影空间的线丛上同调（Dolgachev, *Weighted projective varieties*, LNM 956, **特征 0**，**未联网核对**）。
**`[G]` 缺口**：整仓从未声明「纤维 $=V(W_b)$」，也从未声明 $0\to\mathcal{O}(-3)\to\mathcal{O}\to\mathcal{O}_E\to0$。

**Step 6（(H1)+(H2)+(H3) ⇒ $R^q\pi_*\mathcal{O}_X=0$，$q\ge2$）.** 相对维数 $d=1$，故一切 $q>1$ 的高层直接像消失。
*依据*：**`[H]`(H1)(H2)(H3) + `[H]` 经典定理**。
标准定理点名：*形式函数定理及其相对维数推论*（纤维维数 $\le d$ ⇒ $R^q = 0$ 对 $q>d$）= **EGA III §4.1.5（形式函数定理）+ §4.2 的推论 / Hartshorne III.11**（**未联网核对**）。
**便宜的替代（$[D]$，可绕开形式函数定理）**：每根纤维由 3 张仿射卡覆盖，Čech 复形长度为 $0\to C^0\to C^1\to C^2\to 0$ 即止，
故 $H^q(E_b,\mathcal{O}_{E_b})=0$（$q\ge2$）**逐纤维**平凡（与 PR #106 的两卡 Čech 同型）。
但把「逐纤维消失」升为**层**消失仍需 (H4) 或等价机器 —— **这是 (H4) 的一个具体用点**。

**Step 7（$R^0$：层同构 + $d=0$ 特化）.** 取 $d=0$：索引型 $\mathrm{Option}\hookrightarrow(\mathrm{Finset.Icc}\ 2\ 0)$ 是**单元型**
（$\mathrm{Finset.Icc}\ 2\ 0=\varnothing$），`pushTwist 0 0 none = 0`，故 $\pi_*\mathcal{O}_X\cong\mathcal{O}_B$。
*依据*：**`[R]`**：`weierstrassPushforwardIso`（`StringTheory/WeierstrassPushforwardIso.lean:2794`，**已核**，
PR #98）+ `pushTwist`/`poleOrder`（`WeierstrassAffPoleBound.lean:47,71`，据报告 02 §2.1）。
该文件里的两条真层态射性质是 **`fwdTuple_injective`（`:2251`）与 `fwdTuple_surjective`（`:2697`）**（**已核**；报告 02 §2.3 #5 更正了旧名 `pushforwardFwd_bij_on_chart`）。
`d=0` 特化仓库没单独包一句，属 `weierstrassPushforwardIso_zero 0` 的直接推论 —— **`[D]`**，**`[G]` 缺口：工程缺口（一行）**。
与纤维侧一致：$\pi_*\mathcal{O}_X\otimes\kappa(b) = H^0(E_b,\mathcal{O}_{E_b}) = k$（Step 5）✓。

**Step 8（$R^1$ 局部自由秩 1 —— 走 (H7a)）.** $\pi$ 真、平坦、有限表现（Steps 2–4），且 $\chi(\mathcal{O}_{E_b})=0$ 常值（Step 5）、
$h^0(\mathcal{O}_{E_b})=1$ 常值 ⟹ $R^0$ 局部自由秩 1 且基变换同构（Grauert 的 $h^0$ 半边），$\mathrm{rk}R^0-\mathrm{rk}R^1=\chi=0$ ⟹ $\mathrm{rk}R^1=1$；
同理 $h^1$ 常值 ⇒ $R^1$ 局部自由且基变换同构 ⟹ $R^1\pi_*\mathcal{O}_X$ 是**线丛**。
*依据*：**`[H]`(H7a) + `[D]` + `[R]`（`weierstrassPushforwardIso` at $d=0$ 给 $\mathrm{rk}R^0=1$）**。
标准定理点名：Grauert / cohomology and base change = **EGA III §7.5.5 + §7.7.5 + §7.9.4 / Hartshorne III.12.9 + III.12.11 / Mumford AV §5**（**未联网核对**）。
**注意方向**：Aglib 已形式化的那一类 `higherDirectImageFlatBaseChangeMap_isIso_app` 要求**基变换** $[\mathrm{Flat}\, j]$，
不是「常秩 ⇒ 局部自由」的 Grauert 方向 —— 两者不同，不可互相替代。
**`[G]` 缺口**：Grauert 本体的**库缺口**（`2–6 周，风险高`）。

**Step 9（$R^0$ 的免 Grauert 独立路线）.** $h^0(X,\mathcal{O}_X)=1$ 已由 `weierstrassH0_eq_one`（$d=0$）证出，
而 $H^0(X,\mathcal{O}_X)\cong H^0(B,\pi_*\mathcal{O}_X)$ 是 Aglib 的 `moduleCohomologyPushforwardMap_bijective_zero`（$R^0$ 的 Leray 边态射双射）；
「$h^0$ 常值 + $B$ 既约 + 纤维整」⟹ $\pi_*\mathcal{O}_X\cong\mathcal{O}_B$ 的 Stein 分解 / 半连续路线也可补上。
*依据*：**`[R]`（`weierstrassH0_eq_one`，`WeierstrassPushforwardIso.lean:2909`，**已核**）+ `[D]` + `[H]`(H1)**。
配套：`weierstrassH0_equiv_pushSheafH0`（$H^0$ 线性等价）、`weierstrassPushSheafH0_eq_one`、
`weierstrassPushSheaf_twist_subsingleton`（负扭 $H^0$ 消失）（`WeierstrassSigmaH0Sheaf.lean`，PR #83，据报告 02 §2.1）。

**Step 10（$R^1$ 的三条独立路线，全部给同一答案）.**

* **(a) 走 (H7b) + Hodge 丛**：$\omega_{X/B}=\pi^*L$（$L=\mathcal{O}_B(3)=\omega_{\mathbb{P}^2}^{-1}$，由 $W\in H^0(P,\mathcal{O}_P(3)\otimes\pi^*L^6)$、$\omega_P=\mathcal{O}_P(-3)\otimes\pi^*L^{-6}$、伴随给 $\omega_X=\mathcal{O}_X$）；
  于是 $\pi_*\omega_{X/B}=\pi_*\pi^*\mathcal{O}_B(3)=\mathcal{O}_B(3)$（投影公式 / 结构层），相对对偶给
  $$R^1\pi_*\mathcal{O}_X \;\cong\; \bigl(\pi_*\omega_{X/B}\bigr)^{\vee} = \mathcal{O}_B(-3) = L^{-1}.$$
* **(b) 走仓库唯一条 $\sigma$-拉回**：$\sigma^*\mathcal{O}_X(\sigma)=\mathcal{O}_B(-3)$（`weierstrassSigmaP2_pullback_sigma`，
  `WeierstrassLineBundles.lean:1827`，**已核**，PR #97）。在 Gorenstein 相对曲线 + 截面 $\sigma\cong B$ 的伴随里
  $\omega_{X/B}|_\sigma=\omega_{\sigma/B}\otimes N^*_{\sigma/X}=N^*_{\sigma/X}$，而 $N_{\sigma/X}=\mathcal{O}_X(\sigma)|_\sigma$，
  故 $\omega_{X/B}|_\sigma\cong\mathcal{O}_B(3)$ ⟹ $L=\mathcal{O}_B(3)$，再交给相对对偶。
  **这条把仓库唯一的 $\sigma$-拉回定理与 $R^1$ 直接钉在一起，是最省检验的接口。**
* **(c) 数值强制路线（本汇编推荐，见 Step 11）**。
*依据*：**`[H]`(H7b) + `[R]`（`weierstrassSigmaP2_pullback_sigma`）+ `[H]` 经典定理**。
标准定理点名：相对 Serre 对偶 / Grothendieck 对偶 = **Hartshorne III.7 + EGA III §7.11 / Deligne（SGA 4 XVII）**（**未联网核对**）；
投影公式 = **Hartshorne III.8.3 / EGA III 0₁₂ 投影公式**（**未联网核对**）。
`ω_X ≅ 𝒪_X` 本身是 **`[G]` 缺口**（仓库只有 prose，`sec2.tex:60`；见附录 A 的 **A8**）。

**Step 11（$R^1$ 的**取值**被仓库自己的 $\chi$ 多项式数值强制 —— 不用 Grauert、不用对偶）.**
设 $R^1\pi_*\mathcal{O}_X=\mathcal{O}_B(-m)$（$m$ 未知）。由 Step 7（$R^0$ 已证是 $\mathcal{O}_B$）与 $R^q=0\ (q\ge2)$（Step 6），两列 Leray 给
$$2\chi(X,\mathcal{O}_X(bH))=(b+2)(b+1)-(b-m+2)(b-m+1)=2mb-m^2+3m .$$
仓库已证的闭式在 $a=0$ 处取 $2\chi=6b$（`weierstrassCY3EulerChi_eq_poly`，`WeierstrassSnapperNS.lean:471`，**已核**）。
比较 $b$-系数：$2m=6$ ⟹ **$m=3$**；代回常数项 $-m^2+3m=-9+9=0$ ✓。故 $R^1\pi_*\mathcal{O}_X\cong\mathcal{O}_B(-3)$。
* **(d1) 更一般（秩也钉住）**：$b\mapsto\chi(B,R^1\pi_*\mathcal{O}_X\otimes\mathcal{O}(b))$ 是 $\mathbb{P}^2$ 上凝聚层的 Hilbert 多项式，
  由上两式相减得它 $=b^2/2-(3/2)b+1$；$\mathbb{P}^2$ 上秩 $r$、$c_1=c$ 的向量丛其 Hilbert 多项式为
  $r\left(\tfrac{b^2+3b+2}{2}\right)+c\,b+\chi(F)$，比对 $b^2$、$b$ 系数 ⟹ **$r=1$ 且 $c_1=-3$**。
  与 Step 8 的**局部自由**合用，$\mathbb{P}^2$ 上线丛由次数唯一决定 ⟹ $R^1\pi_*\mathcal{O}_X\cong\mathcal{O}_B(-3)$。
* **(d2) 反向也成立**：换成 $\mathcal{O}_B(-d)$（$d\ne3$）或任何秩 $\ge2$ 的局部自由层，都会**立刻破坏** $2\chi=6b$ 这条恒等式。
* **(d3) $a\ge1$ 的扭转版也被数值强制**：`weierstrassR0EulerChi_eq_poly`（**已核**，同文件）说
  $\chi(\mathcal{O}(b))+\sum_{j=2}^a\chi(\mathcal{O}(b-3j))$ **恰等于** $(3a^3-3a^2b+ab^2-a+6b)/2$；
  并入 HRR 后得 $\chi(B,R^1\pi_*\mathcal{O}_X(a\sigma+bH))=0$ 对一切 $b$、一切 $a\ge1$ ⟹ $R^1\pi_*\mathcal{O}_X(a\sigma+bH)=0$（$a\ge1$）。
*依据*：**`[R]`（`weierstrassCY3EulerChi_eq_poly`、`weierstrassR0EulerChi_eq_poly`、`p2_eulerChar_twisting_int`、`weierstrassCY3EulerChi_neg`）
+ `[D]` + `[H]`(H6 两列 Leray)**。**这条路线不需要 Grauert 也不需要相对对偶**（但需要 (H2)(H4)(H6) 与 Step 7 的 $R^0$）。
**`[G]` 缺口**：$\mathbb{P}^2$ 上线丛由次数唯一决定（`Pic(ℙ²_k) ≅ ℤ`）在仓库只有**单射** `twistClassHom_p2_injective`
（`WeierstrassPushforwardIso.lean:2924`，**已核**），没有满射 —— (d1) 的第二步要它。**(d) 的 $m=3$ 结论只用 (d0) 的第一步，不需要满射。**

**Step 12（$R^1$ 的扭转版）.** (i) $d=0$、$D=nH=\pi^*\mathcal{O}_B(n)$：**投影公式**
（Hartshorne III.8.3 / EGA III 0₁₂，**未联网核对**）给 $R^1\pi_*(\pi^*\mathcal{O}_B(n))\cong R^1\pi_*\mathcal{O}_X\otimes\mathcal{O}_B(n)$
⟹ $R^1\pi_*\mathcal{O}_X(nH)\cong\mathcal{O}_B(n-3)$。
(ii) $d\ge1$：纤维上 $D_b=\mathcal{O}_{E_b}(d\cdot\sigma(b))$ 的次数 $=d\ge1$（因 $H|_{E_b}=\mathcal{O}_{E_b}$ 次数 $0$，$\sigma(b)$ 是一个点），
而亏格 1 曲线上 $\deg>0\Rightarrow H^1=0$（Serre 对偶 + $\deg(-D)<0\Rightarrow h^0=0$）。
⟹ $H^1(E_b,\mathcal{O}_X(D)|_{E_b})=0$ 对**一切** $b$，且由上半连续
（仓库 PR #106 的 `isOpen_setOf_lt_fibreH0`/`isClosed_setOf_le_fibreH0` 是它的**代数核**）
左下集穷尽 ⟹ $R^1\pi_*\mathcal{O}_X(d\sigma+nH)=0$（基变换 + Nakayama；等价说法：真基变换定理的「零 fibre ⇒ 零层」方向）。
*依据*：**`[H]` + `[D]` + `[R]`（PR #106 半连续的两项复形核，据报告 02 §2.1，**行号未亲核**）**。
标准定理点名：Serre 对偶 = **Hartshorne III.7**（**未联网核对**）；真基变换的「零 fibre ⇒ 零层」方向 = **EGA III §7.7.5 类**（**未联网核对**）。

**Step 13（(H6)：两列 Leray 长正合写出来）.** 对概形间态射 $\pi:X\to B$ 与 $\mathcal{O}_X$-模层，有
$E_2^{p,q}=H^p(B,R^q\pi_*\mathcal{O}_X)\Rightarrow H^{p+q}(X,\mathcal{O}_X)$；在只有 $q\in\{0,1\}$ 时退化为七项长正合
（见 ① 的第 5 条，Step 14 会逐项代入数值）。
*依据*：**`[H]`(H6)**。标准定理点名：Leray / Grothendieck 谱序列 = **Grothendieck, *Sur quelques points d'algèbre homologique*（Tohoku 1957）§2.1 / EGA III 第 0₁₂ 章 / Stacks Project「Leray spectral sequence」条目 / Weibel 5.8**（**未联网核对**）。
**成本关键观察**：这条定理本身**只**需要 $\pi_*$ 与 $\Gamma$ 左正合、纤维有足够内射，**不需要**真性/平坦性/有限表示。
真性、平坦性、有限表示（Steps 2–4）在本用例里被用在**别处**：(i) $R^q$ 相干/局部自由/基变换（Steps 8–12）；
(ii) $R^q=0\ (q\ge2)$（Step 6）；(iii) 各 $(p,q)$ 项的有限维。
**因此本项的技术门槛不是谱序列，而是 $E_2$ 页的求值** —— 这是本节最重要的成本判断。

**Step 14（$E_2$ 页求值 + 退化）.** $\dim B=2$ ⟹ $p\in\{0,1,2\}$；相对维数 1 + Step 6 ⟹ $q\in\{0,1\}$。代入 Steps 7、11：
* $q=0$：$R^0\pi_*\mathcal{O}_X=\mathcal{O}_B$ ⟹ $H^0(\mathbb{P}^2,\mathcal{O})=k$、$H^1=H^2=0$；
* $q=1$：$R^1\pi_*\mathcal{O}_X=\mathcal{O}_B(-3)$ ⟹ $H^0(\mathcal{O}(-3))=0$、$H^1(\mathcal{O}(-3))=0$、
  $H^2(\mathcal{O}(-3))=k$（$=H^0(\mathcal{O}(0))^{\vee}$，且 $\chi(\mathcal{O}(-3))=(-1)(-2)/2=1$、$h^0=h^1=0$ ⟹ $h^2=1$）。
故 $E_2$ 页非零项**只有两项**：$E_2^{0,0}=k$（总次数 0）与 $E_2^{2,1}=k$（总次数 3）。
微分 $d_r:E_r^{p,q}\to E_r^{p+r,q-r+1}$：从 $(0,0)$ 落到负 $q$（$r=1:(1,0)=0$；$r=2:(2,-1)=0$），
从 $(2,1)$ 落到 $p\ge4$（$r=1:(3,1)$ 越界；$r=2:(4,0)$ 越界），**均为零** ⟹ $E_2=E_\infty$，**谱序列退化**。
*依据*：**`[D]` + `[R]`（$q=0$ 侧的两个 $H^i$ 由 `p2_eulerChar_twisting_int` + 消失；$q=1$ 侧同上）**。

**Step 15（Leray 的结论：$h^{0,q}$ 与 $\chi$）.** 逐项代入 Step 14 的数进 ① 的第 5 条那条七项序列：
$0\to 0\to H^1(X)\to 0$ 给 $h^1(X,\mathcal{O}_X)=0$；$0\to H^2(X)\to 0$ 给 $h^2(X,\mathcal{O}_X)=0$；
$0\to H^3(X)\to k\to 0$ 给 $h^3(X,\mathcal{O}_X)=k$；而 $H^0(X,\mathcal{O}_X)=k$。故
$$h^i(X,\mathcal{O}_X)=(1,0,0,1),\qquad \chi(\mathcal{O}_X)=1-0+0-1=0 .$$
与仓库已证 `weierstrassCY3EulerChi k 0 0 = 0`（$a=b=0$ 的闭式）**逐位吻合**。
*依据*：**`[D]` + `[R]`（`weierstrassCY3EulerChi_eq_poly`）**。
**注意层的事分界**：$h^{0,q}$（$q=0..3$）这一整条是 Leray 的产出（本项）；$h^{p,0}=h^{0,p}$（$p=1,2$）的**相等**是
Hodge 对称（特征 0、光滑投影），属于 **§2 的假设**，不是本项产出。两者不是同一层的事。

**Step 16（一般 $D=a\sigma+bH$ 的 $H^i$ 与 $\chi$ 合流）.** 对 $a\ge1$：$R^1\pi_*\mathcal{O}_X(D)=0$（Step 11(d3) / Step 12(ii)）
+ $R^q=0\ (q\ge2)$ ⟹ Leray 退化到
$H^i(X,\mathcal{O}_X(D))\cong H^i(B,\pi_*\mathcal{O}_X(D))=h^i(\mathcal{O}_B(b))+\sum_{j=2}^{a}h^i(\mathcal{O}_B(b-3j))$；
对 $a=0$：$H^i(X,\mathcal{O}_X(bH))\cong H^i(B,\mathcal{O}(b))\oplus H^{i-1}(B,\mathcal{O}(b-3))$（$i\ge1$）。
$\chi$ 于是为 $\chi(\mathcal{O}(b))+\sum_{j=2}^a\chi(\mathcal{O}(b-3j))$（$a\ge1$）与 $\chi(\mathcal{O}(b))-\chi(\mathcal{O}(b-3))$（$a=0$）——
**这逐字就是 `weierstrassCY3EulerChiNonneg`（`WeierstrassSnapperNS.lean:420`，**已核**）的定义**。
*依据*：**`[D]` + `[R]`（`weierstrassCY3EulerChiNonneg`）**。

## ④ 数值 / 一致性核对（把算术写出来）

**(1) $\mathbb{P}^2$ 的线丛 $\chi$.** 仓库已证 $2\chi(\mathbb{P}^2_k,\mathcal{O}(m))=(m+2)(m+1)$ 对一切 $m\in\mathbb{Z}$
（`p2_eulerChar_twisting_int`，`WeierstrassSnapperNS.lean:394`）。逐值：

$$\begin{array}{c|ccccccc}
m & 0 & 1 & -1 & -2 & -3 & -4 & -6\\\hline
(m+2)(m+1) & 2 & 6 & 0 & 0 & 2 & 6 & 20\\
\chi(\mathcal{O}(m)) & 1 & 3 & 0 & 0 & 1 & 3 & 10
\end{array}$$
验算 $m=-3$：$(-1)(-2)=2$，$\chi=1$ ✓；$m=-4$：$(-2)(-3)=6$，$\chi=3$ ✓；$m=-6$：$(-4)(-5)=20$，$\chi=10$ ✓。

**(2) $\chi(\mathcal{O}_X(bH))=3b$ 的线性性，以及 $m=3$ 的唯一强迫.** 
$$\chi(X,bH)=\chi(\mathcal{O}(b))-\chi(\mathcal{O}(b-3))=\frac{(b+2)(b+1)-(b-1)(b-2)}{2}=\frac{(b^2+3b+2)-(b^2-3b+2)}{2}=\frac{6b}{2}=3b .$$
逐值：$b=0$：$1-1=0$ ✓（闭式 $6\cdot0/2=0$）；$b=1$：$3-0=3$ ✓（$6/2=3$）；$b=-1$：$0-3=-3$ ✓（Serre 对偶 $\chi(-D)=-\chi(D)$，`weierstrassCY3EulerChi_neg`，`:486`，**已核**）。

一般 $m$：设 $R^1\pi_*\mathcal{O}_X=\mathcal{O}(-m)$，则
$$\begin{aligned}
2\chi &= (b+2)(b+1)-(b-m+2)(b-m+1)\\
&= (b^2+3b+2)-\bigl(b^2+(3-2m)b+(2-m)(1-m)\bigr)\\
&= (b^2+3b+2)-(b^2+(3-2m)b+m^2-3m+2)\\
&= 2mb - m^2 + 3m .
\end{aligned}$$
比较仓库闭式在 $a=0$ 的 $6b$：$2m=6\Rightarrow m=3$；代回常数项 $-9+9=0$ ✓。
**注意**：若只读 `R⁰` 分解（$a=0$ 分支），会算出**二次**的 $(b+2)(b+1)/2$，与闭式的**线性** $3b$ 直接冲突；
差值恰是 $\chi(B,R^1\pi_*\mathcal{O}_X\otimes\mathcal{O}(b))=(b-1)(b-2)/2=\chi(\mathcal{O}(b-3))$。
⟹ **「线性」正是 $R^1\ne 0$ 的指纹，不是符号错误**；仓库 docstring（`WeierstrassSnapperNS.lean:41–44`，**已核**）
缺的只是「$R^1\pi_*\mathcal{O}_X(a\sigma+bH)=0$（$a\ge1$）」这一句。

**(3) 秩 + $c_1$ 的 Hilbert 多项式比对.** 设 $F=R^1\pi_*\mathcal{O}_X$ 秩 $r$、$c_1=c$，则
$\chi(\mathbb{P}^2,F(b))=r\cdot\chi(\mathcal{O}(b))+c\,b+\chi(F)=r\left(\frac{b^2+3b+2}{2}\right)+cb+\chi(F)$。
与 (2) 得到的 $b^2/2-3b/2+1$ 比对：
* $b^2$ 系数：$r/2=1/2\Rightarrow \mathbf{r=1}$；
* $b$ 系数：$3r/2+c=3/2+c=-3/2\Rightarrow \mathbf{c_1=-3}$；
* 常数项自洽：$\chi(F)=1$（与 $h^0(F)=0$, $h^1(F)=0$, $h^2(F)=1$ 一致，见 Step 14）。

**(4) $E_2$ 页的两项.** 
* $E_2^{0,0}=H^0(\mathbb{P}^2,\mathcal{O})=k$，$\dim=1$；
* $E_2^{2,1}=H^2(\mathbb{P}^2,\mathcal{O}(-3))=k$，理由是 $\chi(\mathcal{O}(-3))=\frac{(-1)(-2)}{2}=1$ 且 $h^0=h^1=0$ ⟹ $h^2=1-0+0=1$。
* 其余 $E_2^{p,q}$ 全为 $0$：$(p,q)$ 有效格只有 $3\times 2=6$ 格，逐格检查：
$H^0(\mathcal{O})=1$；$H^1(\mathcal{O})=H^2(\mathcal{O})=0$；$H^0(\mathcal{O}(-3))=H^1(\mathcal{O}(-3))=0$；$H^2(\mathcal{O}(-3))=1$。
代入 ① 第 5 条的长正合：$1-0+0-1=0=\chi(\mathcal{O}_X)$ ✓。

**(5) 三重交数与 $\sigma^*$ 拉回的独立重导（用 #97 的公式，不用 #94 的表格）.** 
由 `weierstrassSigmaP2_pullback_picHom`（`WeierstrassLineBundles.lean:1751`，**已核**）
$\sigma^*\mathcal{O}_X(d\sigma+nH)=\mathcal{O}_{\mathbb{P}^2}(n-3d)$，取 $d=1,n=0$ 得
$N:=\sigma^*\mathcal{O}_X(\sigma)=\mathcal{O}_{\mathbb{P}^2}(-3)$，即 $c_1N=-3h$（$h=c_1\mathcal{O}(1)$）。
$\sigma$ 是光滑 Cartier 因子 ⟹ $\sigma^2=\sigma_*(c_1N)$；再用投影公式：
$$\sigma^3=\int_X \sigma_*(c_1N)\cdot c_1\mathcal{O}_X(\sigma)=\int_{\mathbb{P}^2}(-3h)(-3h)=9\int_{\mathbb{P}^2}h^2=9,$$
$$\sigma^2\cdot H=\int_X\sigma_*(c_1N)\cdot\pi^*h=\int_{\mathbb{P}^2}(-3h)(h)=-3\int h^2=-3,$$
$$\sigma\cdot H^2=\deg\bigl(\sigma^*\mathcal{O}_X(H)\bigr)=\deg(\mathcal{O}_{\mathbb{P}^2}(1))=1,\qquad H^3=0\ (\dim B=2).$$
四个数与 `weierstrassSnapperTriple`（`WeierstrassSnapperNS.lean:499`，**已核**；四个特化 $9,-3,1,0$）**逐一吻合** ✓。

**(6) HRR 契约在同一处合流.** `weierstrassSecondChern`（`WallCY3Intersection.lean:250`，**已核**）是
$c_2=-6\sigma+36H$（即 $c_2\cdot\sigma=-6$、$c_2\cdot H=36$）。由
`weierstrassSnapperTriple` 的三重交展开 $D^3=9a^3-9a^2b+3ab^2$（$D=a\sigma+bH$）与 $c_2\cdot D=-6a+36b$：
$$12\chi = 2D^3+c_2\cdot D = (18a^3-18a^2b+6ab^2)+(-6a+36b) = 6\bigl(3a^3-3a^2b+ab^2-a+6b\bigr) = 6\cdot(2\chi)$$
⟹ 与闭式完全一致，仓库已证为 `weierstrass_hrr_check`（`WeierstrassSnapperNS.lean:584`，**已核**）与
`weierstrassRiemannRochEuler_eq`（`WallCY3Intersection.lean:355`，**已核**）。
抽样 $(a,b)=(0,0)$：$D^3=0$、$c_2\cdot D=0$ ⟹ $12\chi=0$ ⟹ $\chi=0$ ✓；
$(0,1)$：$D^3=0$、$c_2\cdot D=36$ ⟹ $12\chi=36$ ⟹ $\chi=3=3b$ ✓；
$(1,0)$：$D^3=9$、$c_2\cdot D=-6$ ⟹ $12\chi=18-6=12$ ⟹ $\chi=1$ ✓（与 $h^0(X,\mathcal{O}_X(\sigma))=1$ 相容）；
$(2,0)$：$D^3=72$、$c_2\cdot D=-12$ ⟹ $12\chi=144-12=132$ ⟹ $\chi=11$ ✓（闭式 $3\cdot8-0+0-2+0=22$，$/2=11$）。

**(7) 逐 $(a,b)$ 的三路同值表**（三路 = Leray 两列 / 闭式 / HRR）：

$$\begin{array}{c|c|c|c|c}
(a,b) & \text{Leray }(R^0/R^1) & 2\chi\ (\text{闭式}) & \chi & \text{直读}\\\hline
(0,0) & \chi(\mathcal{O})=1,\ -\chi(\mathcal{O}(-3))=-1 & 0 & 0 & h^0=1,\ h^3=1\\
(0,1) & \chi(\mathcal{O}(1))=3,\ -\chi(\mathcal{O}(-2))=-0 & 6 & 3 & 3b\\
(1,0) & \chi(\mathcal{O})=1\ (R^1=0),\ \mathrm{Icc}\,2\,1=\varnothing & 2 & 1 & h^0(X,\mathcal{O}_X(\sigma))=1\\
(2,0) & \chi(\mathcal{O})+\chi(\mathcal{O}(-6))=1+10 & 22 & 11 & h^0=1，余由 $H^i(\mathcal{O}(-6))$ 补\\
(3,0) & 1+10+\chi(\mathcal{O}(-9))=1+10+28 & 78 & 39 & \\
(0,-1) & \chi(\mathcal{O}(-1))=0,\ -\chi(\mathcal{O}(-4))=-3 & -6 & -3 & \text{Serre 对偶}
\end{array}$$
其中 $\chi(\mathcal{O}(-9))=(-7)(-8)/2=28$；闭式 $(3,0)$：$3\cdot27-0+0-3+0=78$ ✓。

**(8) 与 Wall 契约、Hodge 对称、§2 的一致性.** 
$\chi(\mathcal{O}_X)=0$ 与 $h^3(\mathcal{O}_X)=h^0(\omega_X)=h^0(\mathcal{O}_X)=1$（需 $\omega_X\cong\mathcal{O}_X$，属 §2 的假设）相容；
$h^{3,0}=h^0(\omega_X)=1$（Step 10 的 **(H7b)** 侧）、$h^{0,3}=h^3(\mathcal{O}_X)=1$（本项 Leray 侧）⟹ $h^{3,0}=h^{0,3}$ ✓。
「本项算出 $h^{0,q}=(1,0,0,1)$」与「§2 的菱形边」是**同一句话**，不重复申报。

**(9) 数值类上 $K_X\equiv 0$ 的独立核对（不用 $\omega_X\cong\mathcal{O}_X$ 的整体同构）.** 
$K_X\cdot H^2=\deg\omega_{X/B}|_{E_b}=\deg\omega_{E_b}=0$（$p_a(E_b)=1$，Step 5）；
$K_X\cdot\sigma\cdot H=(K_X|_\sigma)\cdot h=(K_B-\sigma|_\sigma)\cdot h=(-3h+3h)\cdot h=0$，用
$\sigma^*\mathcal{O}_X(\sigma)=\mathcal{O}_B(-3)$（`[R]`，Step 10(b)）。
两个曲线类 $F=H^2$ 与 $C=\sigma\cdot H$ 生成 $N_1(X)$（在仓库的 $\mathbb{Z}\sigma\oplus\mathbb{Z}H$ 格模型里），
而下降配对左右非退化（`numericalPairingN1_left_injective` / `…_right_injective`，PR #94，据报告 02 §4.4）
⟹ $K_X\equiv 0$ 数值上 ✓。

## ⑤ 三行 open / 假 声明

1. **哪一句是「假」的**：**没有**假命题在本节；但有两句**归属句**是假的，必须纠正——
   (a)「`R¹π_*𝒪_X = 𝒪(−3)` 是本仓定理」是假的：`WeierstrassSnapperNS.lean:41–44` 只是**模块 docstring**，无任何 Lean 声明编码它（附近唯一的对象是**定义** `weierstrassR0EulerChi`/`weierstrassCY3EulerChiNonneg`/`weierstrassCY3EulerChi` 与**恒等式定理**）；
   (b)「`R¹π_*𝒪_X = 𝒪(−3)` **for `a = 0`**」这个 docstring 措辞**缺了一句**「`a ≥ 1` 时 `R¹ = 0`」，缺的这句恰是 HRR 与 Leray 的数值接口，且它本身也被数值强制（Step 11(d3)）。
2. **哪一句确实 open**：`R¹π_*` 作为层定理、`R^q=0\ (q\ge2)`、Leray（两列或完整）、`H^q(X,𝒪_X)` 的 $q\ge1$ —— 在仓库中**一行未做**（`FutureWork.md:85,95,166,174`、`sec6.tex:123` 均如此记）。
3. **不要夸大**：本项的数学内容**全是经典定理的实例**（Grauert / EGA III §7.5–7.9 / Hartshorne III.12 / 相对对偶 / Leray SS），**不是新数学**；
   实质增量只在「把这套机器接进 9 卡粘合模型 $X_{f,g}$」的**工程**，以及 Step 11 那条**纯仓库的数值强制**（这一条是本项唯一的新观察，且它是 $[D]$ 而非 $[R]$）。

---

# §2 Hodge 菱形（Wall 契约的 `(2, 272)` 与 `e = −540`）

> 封存项来源：`paper30b\sec7.tex`（编译 §9）明写「**没有**证任何 Hodge 菱形」；
> `StringTheory/WallCY3Intersection.lean:81–84`（**已核**）明写「**No Hodge diamond** … our `X_{f,g}` has no formalized Hodge numbers here, and no `h^{p,q}` of `X_{f,g}` is claimed. `h11`, `h21` do not appear in this file」；
> `sync-notes.md:332`（「Wall 契约的 Hodge 菱形」）；`docs/FutureWork.md` 同一句。
> 基础报告：`t4-proofs/06-hodge-diamond.md`（471 行）+ `02-r1-pushforward-leray.md` §3.4 与 §4.3。
> 参照物：上游 `google-deepmind/formal-papers`（`PaperLib v4.37.0`，Lean `v4.37.0`，commit `829bf655…`）的
> `PaperLib/AlgebraicGeometry/CalabiYau/Quintic/HodgeWall.lean`（据本仓 `WallCY3Intersection.lean:13,29–30` 的转述；
> 其 `TauCeti.Geometry.Hodge.Dimension` 未 vendor 且钉子 `v4.37.0` 与本仓 `v4.34.1` 不兼容 ⟹ **不能 import**，只能原生重述 —— PR #108 对 Wall 契约已如此处理）。

## ① 条件命题

### 目标菱形（对一般 $(f,g)$）

```
                    h^{0,0}=1
              h^{1,0}=0      h^{0,1}=0
        h^{2,0}=0    h^{1,1}=2    h^{0,2}=0
  h^{3,0}=1    h^{2,1}=272    h^{1,2}=272    h^{0,3}=1
        h^{3,1}=0    h^{2,2}=2    h^{1,3}=0
              h^{3,2}=0      h^{2,3}=0
                    h^{3,3}=1
```

### 条件命题（中文）

> **定理 T4-Hodge（条件形）.** 设 $k$ 为特征 $0$ 域（Hodge 理论层取 $k=\mathbb{C}$），$f\in H^0(\mathbb{P}^2,\mathcal{O}(12))$、$g\in H^0(\mathbb{P}^2,\mathcal{O}(18))$，
> $\Delta=4f^3+27g^2\in H^0(\mathbb{P}^2,\mathcal{O}(36))$，$X=X_{f,g}$、$\pi=\texttt{weierstrassPiP2}$、$\sigma=\texttt{weierstrassSigmaP2}$。
> 设 **(H1)–(H8)** 成立。则：
>
> **(A) 严格部分（菱形的一圈 = 三条边）.** 对一切 $(f,g)$（**不需要**光滑、不需要 $\Delta\ne0$、不需要特征 $0$）：
> $$h^0(X,\mathcal{O}_X)=1,\quad h^1=h^2=0,\quad h^3(X,\mathcal{O}_X)=1 .$$
> 在 **(H5)**（Hodge 理论）之下，这就是
> $$h^{0,0}=h^{3,3}=1,\qquad h^{1,0}=h^{0,1}=h^{2,0}=h^{0,2}=0,\qquad h^{3,0}=h^{0,3}=1,$$
> $$\text{等价地}\quad \chi(\mathcal{O}_X)=h^{0,0}-h^{0,1}+h^{0,2}-h^{0,3}=1-0+0-1=0 .$$
>
> **(B) 条件部分（中间两行）.** 存在**非空** Zariski 开集 $U\subseteq H^0(\mathcal{O}(12))\oplus H^0(\mathcal{O}(18))$
> 使 $U$ 上 $X_{f,g}$ 光滑、$\omega_{X_{f,g}}\cong\mathcal{O}_X$，且对 $(f,g)\in U$：
> $$h^{1,1}=h^{2,2}=2,\qquad h^{2,1}=h^{1,2}=272,\qquad h^{3,1}=h^{1,3}=h^{3,2}=h^{2,3}=0 .$$
>
> **(C) 推论（两条交叉吻合的恒等式）.** 
> $$e(X)=2\bigl(h^{1,1}-h^{2,1}\bigr)=2(2-272)=-540,\qquad \chi_{\mathrm{top}}(X)=b_0-b_1+b_2-b_3+b_4-b_5+b_6=1-0+2-546+2-0+1=-540,$$
> $$b_2=h^{2,0}+h^{1,1}+h^{0,2}=0+2+0=2,\qquad b_3=h^{3,0}+h^{2,1}+h^{1,2}+h^{0,3}=1+272+272+1=546 .$$
>
> **(D) 光滑轨迹的陈述义务.** 「$h^{p,q}$」只在 $U$ 上定义良好且局部常值；$U$ 之外 $X_{f,g}$ 沿 $\Delta$ 的「非尖点」奇点处是**奇异**三维体，
> 需预解 $\rho:Y\to X_{f,g}$ 才得光滑 CY3，而 $Y$ 的 $h^{1,1}$ 可以更大（可约纤维的纤维类）。**这一条必须写进命题正文，不是脚注。**

### Conditional statement (English)

> **Theorem T4-Hodge (conditional form).** Let $k$ be a field of characteristic $0$ admitting an embedding $k\hookrightarrow\mathbb{C}$ (for the Hodge-theoretic layer),
> $f\in H^0(\mathbb{P}^2,\mathcal{O}(12))$, $g\in H^0(\mathbb{P}^2,\mathcal{O}(18))$, $\Delta = 4f^3+27g^2$.
> **Assume (H1)–(H8). Then:**
>
> **(A) Unconditional part.** For *every* $(f,g)$ — no smoothness, no $\Delta\not\equiv0$, no characteristic $0$ assumption —
> $$h^0(X,\mathcal{O}_X)=1,\quad h^1(X,\mathcal{O}_X)=h^2(X,\mathcal{O}_X)=0,\quad h^3(X,\mathcal{O}_X)=1.$$
> Under **(H5)**, this reads off the Hodge diamond's three edges:
> $h^{0,0}=h^{3,3}=h^{3,0}=h^{0,3}=1$ and $h^{1,0}=h^{0,1}=h^{2,0}=h^{0,2}=0$, hence $\chi(\mathcal{O}_X)=0$.
>
> **(B) Conditional part.** There is a **nonempty** Zariski open $U \subseteq H^0(\mathcal{O}(12))\oplus H^0(\mathcal{O}(18))$
> (explicitly: $X_{f,g}$ smooth and $\omega_{X_{f,g}}\cong\mathcal{O}_{X_{f,g}}$) such that for $(f,g)\in U$
> $$h^{1,1}=h^{2,2}=2,\qquad h^{2,1}=h^{1,2}=272,\qquad h^{3,1}=h^{1,3}=h^{3,2}=h^{2,3}=0 .$$
>
> **(C) Consequences.** $e(X)=2(h^{1,1}-h^{2,1})=-540$, $b_2=2$, $b_3=546$, $\chi_{\mathrm{top}}(X)=-540$,
> and the two independent routes (layer-by-layer fibre summation $\leftrightarrow$ moduli count $272$) agree.
>
> **(D) Smooth-locus caveat (part of the statement).** $h^{p,q}$ is only defined and locally constant on $U$;
> outside $U$ the total space is singular along the non-cuspidal locus of $\Delta$ and requires a resolution $\rho:Y\to X_{f,g}$,
> whose $h^{1,1}$ may be larger (fibre classes of reducible fibres).

### 结论强度

**分裂强度**：**(A) = C2**（由 §1 严格算出，无 Hodge 假设即可得 $h^i(\mathcal{O}_X)$；转成 $h^{0,q}$ 只需 (H5) 的一步字典）；
**(B)/(C) = C1**（依赖 Hodge 理论 / Shioda–Tate / NL 型论证，全是未形式化的经典定理，且其**陈述**所需的对象在库里不存在）；
**(D) = `[D]`**（纯雅可比计算，中等代价可实现为定理）。

## ② 假设清单 (H1)…(H8)

**(H1) 分次推前分解（$R^0$）.** 对 $d\ge0$、$n\in\mathbb{Z}$：
$\pi_*\mathcal{O}_X(d\sigma+nH)\cong\mathcal{O}_B(n)\oplus\bigoplus_{j=2}^{d}\mathcal{O}_B(n-3j)$，特别 $\pi_*\mathcal{O}_X\cong\mathcal{O}_B$。
*English:* the graded pushforward decomposition of $\mathcal{O}_X(d\sigma+nH)$.
* 仓库对应：**这一条是 `[R]`，不是假设** —— `weierstrassPushforwardIso`（`WeierstrassPushforwardIso.lean:2794`，**已核**，PR #98）
  + `fwdTuple_injective`（`:2251`）/ `fwdTuple_surjective`（`:2697`）（**已核**）。
* 但**另一个** $R^0$ 分解仍是假设级别的 prose：`π_*𝒪_P(1) ≅ 𝒪 ⊕ L^{−2} ⊕ L^{−3}`（射影丛 $P$ 的 $\mathcal{O}_P(1)$，**不是** $X$ 的 $\mathcal{O}_X(d\sigma)$）——
  仓库 `WeierstrassRelativeStructure.lean:101–113`（**已核**）写明未证，缺相对 `Proj` 与 graded-piece comparison。
  这一条归附录 A 的 **A1**（被 §1 与 §2 共用）。

**(H2) $R^1$ 与 Leray 两列.** $R^1\pi_*\mathcal{O}_X\cong\mathcal{O}_B(-3)$ 为线丛、$R^q=0\ (q\ge2)$、两列 Leray 长正合。
* 仓库对应：**无**；这就是 §1 的 (H2)(H4)(H6)(H7) 的合并（附录 A 的 **A2/A3/A4**）。
* 若缺 → 形式化代价：见 §1 §6 表（`Flat`+`fp` **3–5 天**各；$R^1$ 物件 + 取值 **2–6 周**；两列 Leray **1–3 周**）。
* **这是 (A) 的全部依赖**：**(A) 严格来自 §1 的 Step 15**。

**(H3) 光滑性判据 + $\omega_X\cong\mathcal{O}_X$.** $X_{f,g}$ 在 $U$ 上光滑且 $\omega_{X_{f,g}}\cong\mathcal{O}_{X_{f,g}}$（CY 条件）。
* 仓库对应：**无**。`ω_X ≅ 𝒪_X` 整体是 prose（`sec2.tex:60`）；卡级有 `WeierstrassRelativeCanonicalGlobal.lean`（PR #88，仿射底 + 光滑卡）；
  光滑轨迹上有 `weierstrass_smoothLocus_omega_iso_unit`（`WeierstrassRelativeCanonicalSmooth.lean:2812`，**已核**，但该文件**未跟踪**）；
  光滑性判据（$X_{f,g}$ 光滑 $\iff$ $\Delta$ 的奇点集 $\subseteq\{f=g=0\}$）无 —— 见 (H8) 与 Step 12。
* 若缺 → 形式化代价：**光滑性判据 1–2 周 / 100–200 行**（纯雅可比计算，在 Aglib 的方案/局部环层可实现）；
  `ω_X ≅ 𝒪_X` 整体化需相对典范的粘合，**中等**。

**(H4) $\Delta$ 的分层计数（本稿手算，非 Lean）.** 对一般 $(f,g)$：$\Delta$ 是 36 次平面曲线，奇点集恰为 $\{f=g=0\}$ 的 $12\cdot18=216$ 个点且全为**尖点**，
$p_a(\Delta)=595$、$g(\nu\Delta)=379$、$e(\Delta)=-756$。
* 仓库对应：**无**（古典代数几何计数，本节 Step 9 手算；属 `[D]`）。
* 若缺 → 形式化代价：**Bézout + 尖点计数 + $p_a$** 在 Mathlib 的 `MvPolynomial`/`PlaneCurve` 层**可实现但中等**（约 200–400 行）；
  关键是「`X_{f,g}` 的奇点集 = $\Delta$ 在 $\{f\ne0\}$ 部分的奇点集」这条（Step 12 的雅可比计算）。

**(H5) Hodge 理论（整体不在 Mathlib `d13f23b7`）.** 至少包含：
(1) $h^{p,q}:=\dim H^q(X,\Omega^p_X)$ 的定义与 $h^{p,0}=h^{0,p}$（Hodge 对称，需特征 0 + 光滑投影）；
(2) Hodge 分解 $\Omega^p_X\Rightarrow H^{p,q}$；
(3) $c_3(X)=e(X)$；
(4) 欧拉特征恒等式 $e(X)=\sum_{p,q}(-1)^{p+q}h^{p,q}=2(h^{1,1}-h^{2,1})$（$X$ 光滑 CY3）；
(5) $h^{p,q}$ 在光滑族中**形变不变**（局部常值）。
* 仓库对应：**无**。`Ports/Kodaira.lean:57`、`Ports/Adjunction.lean:74`（据报告 06 §2.2）自陈需要复 Hodge 理论；
  Mathlib `d13f23b7` 无 Hodge 理论；上游 `TauCeti.Geometry.Hodge.Dimension` 未 vendor 且钉子不兼容。
* 若缺 → 形式化代价：**不可近期形式化**。可行做法与 PR #108 对 Wall 契约的处理相同：
  **原生重述抽象契约**（把菱形写成 $\mathbb{N}\times\mathbb{N}\to\mathbb{N}$ 表 + 三个恒等式字段 `conjugate`、`serreStar`、`eulerChar`），
  并把具体数字 $(2,272)$ 作为**契约的一个 inhabitant** 提供（人证 + 数值自检），**而不是证明它**。

**(H6) 逐层纤维求和所需的分层与局部 Euler 数.** Thom–Mather 分层
$\mathbb{P}^2=(B\setminus\Delta)\sqcup(\Delta\setminus C)\sqcup C$，每层上 $\pi$ **拓扑局部平凡**；
局部 Euler 数（经典 Kodaira 表）：光滑椭圆 $0$；结点有理曲线 $I_1$：$1$；尖点有理曲线 $II$：$2$。
* 仓库对应：**部分有** —— 十类 Kodaira 的**框架**（`Rules/WeierstrassKodairaStrata.lean`，PR #112）与
  `KodairaFiber.{ordDelta,fiberLct,deltaLct}`（`StringTheory/BlowupLogDiscrepancy.lean:208,219,235`，**已核**）；
  **没有** 局部 Euler 数表、**没有** Thom–Mather 局部平凡性、**没有**某个具体 $(f,g)$ 的全局分层类数。
* 若缺 → 形式化代价：**不可近期**（需要拓扑 Euler 特征与分层局部平凡性，Mathlib 无）。

**(H7) $h^{1,1}=2$.** 需要三件：
(a) 下界 $h^{1,1}\ge2$：$\mathbb{Z}^2=\mathbb{Z}\sigma\oplus\mathbb{Z}H\hookrightarrow^{+}\mathrm{Pic}(X)$（**这是 `[R]`**：`weierstrassPicHom_injective`，`WeierstrassPushforwardIso.lean:2962`，**已核**）+ **Lefschetz (1,1)**（$\mathrm{Pic}/\mathrm{NS}\subseteq H^{1,1}$）；
(b) 上界 $h^{1,1}\le2$：一般 $(f,g)$ 时纤维只有 $E$、$I_1$、$II$（**不可约**）⟹ 无纤维类；
**Shioda–Tate** $\rho=2+\mathrm{rank}\,MW+\sum_v(m_v-1)$ 给 $\rho=2+0+0=2$；
再加**一般成员上的 Noether–Lefschetz 型**结论（额外 $(1,1)$ 类构成模空间的**真闭子集**）；
(c) 一致性：$h^{p,q}$ 在光滑族中形变不变 ⟹ 在 $U$ 上为常数。
* 仓库对应：**无**（(a) 的单射部分是 `[R]`，但要它给出 $h^{1,1}\ge2$ 还需 Lefschetz (1,1)）。
* 标准定理点名：**Lefschetz (1,1) 定理**（$\mathrm{NS}(X)=H^2(X,\mathbb{Z})\cap H^{1,1}(X)$）、**Shioda–Tate 公式**、
  **Noether–Lefschetz**（可数并的真闭子集）—— 三者的具体定理号**未联网核对**，Mathlib 一条都没有。
* 若缺 → 形式化代价：**先造一个 Hodge 理论库**（≥10 年量级 / 或直接记为「不作形式化目标」，据报告 01 §6.2 的估算）。

**(H8) $X_{f,g}$ 的光滑性判据（雅可比）.** $X_{f,g}$ 的奇点集 $=$ $\Delta$ 在 $\{f\ne0\}$ 部分的奇点集；
$\{f=g=0\}$ 处的 216 个尖点**不是** $X_{f,g}$ 的奇点。
* 仓库对应：**无**（Step 12 手算；属 `[D]`）。
* 若缺 → 形式化代价：**1–2 周 / 100–200 行**（纯雅可比计算，方案/局部环层可实现）。

**假设条数 = 8**（(H1)–(H8)）。**注意 (H1) 与 (H2) 就是 §1 的 (H4)+(H6)+(H7)** —— 附录 A 的 A2/A3/A4。

## ③ 逐步证明

编号 1..18。分三段：**A 段（边的严格部分，1–4）**、**B 段（$e(X)=-540$，5–11）**、**C 段（$h^{1,1}$、$h^{2,1}$、交叉核对、光滑轨迹，12–18）**。

### A 段：菱形三条边（严格）

**Step 1（$R^0/R^1$ 输入）.** 取 §1 的结论：$\pi_*\mathcal{O}_X\cong\mathcal{O}_B$、$R^1\pi_*\mathcal{O}_X\cong\mathcal{O}_B(-3)$、$R^q=0\ (q\ge2)$。
*依据*：**`[R]`（`weierstrassPushforwardIso` 的 $d=0$ 特化；`weierstrassCY3EulerChiNonneg` 的 $a=0$ 分支）+
`[D]`（§1 Step 11 的数值强制 $m=3$）+ `[H]`(H2)**。

**Step 2（两列 Leray 求值）.** $E_2^{p,q}=H^p(B,R^q\pi_*\mathcal{O}_X)$，$p\in\{0,1,2\}$、$q\in\{0,1\}$；
只有 $E_2^{0,0}=k$ 与 $E_2^{2,1}=k$ 非零，微分全为零 ⟹ $E_2=E_\infty$。
*依据*：**`[D]` + `[H]`(H2，两列 Leray) + `[R]`（`p2_eulerChar_twisting_int`）**。

**Step 3（$h^i(\mathcal{O}_X)$）.** $h^0=1$、$h^1=h^2=0$、$h^3=1$（即 §1 Step 15）。
*依据*：**`[D]` + `[R]`（`weierstrassCY3EulerChi k 0 0 = 0`，即 `weierstrassCY3EulerChi_eq_poly` 在 $a=b=0$）**。

**Step 4（转成 $h^{0,q}$ 与菱形边）.** 在 Kähler 情形 $h^{0,q}=\dim H^q(X,\mathcal{O}_X)$；CY 条件给 $h^{3,0}=h^0(K_X)=h^0(\mathcal{O}_X)=1$，
$h^{p,0}=h^{0,p}$，故
$$h^{0,0}=1,\ h^{1,0}=h^{0,1}=0,\ h^{2,0}=h^{0,2}=0,\ h^{3,0}=h^{0,3}=1,\ h^{3,3}=h^{0,0}=1,$$
$$h^{3,1}=h^{1,3}=h^{0,2}=0,\quad h^{3,2}=h^{2,3}=h^{0,1}=0 .$$
*依据*：**`[D]`（$h^{0,q}$ 侧）+ `[H]`(H5)(H3)（$h^{p,0}=h^{0,p}$ 与 $h^{3,0}=h^0(\omega_X)$ 侧）**。
**分界写明**：$h^{0,q}$ 一整条（$q=0..3$）是 Leray 的**严格**产出；$h^{p,0}=h^{0,p}$（$p=1,2$）的**相等**是 **Hodge 对称**（特征 0、光滑投影），
是 `[H]`(H5)+`[H]`(H3)。两者**不是同一层的事**。

### B 段：$e(X)=-540$

**Step 5（先修正一个错误直觉）.** 「$e(X)=e(\mathbb{P}^2)\cdot e(E)=3\cdot0=0$」**只对光滑纤维化成立**；
对 $\pi$ 的 Thom–Mather 分层（(H6)），Sherman / Verdier 型的乘性失效，需**逐层求和**：
$$e(X)=e(B\setminus\Delta)\cdot e(E_{\text{smooth}})+e(\Delta\setminus C)\cdot e(I_1)+e(C)\cdot e(II).$$
*依据*：**`[H]`(H6) + `[D]`**。标准定理点名：**Euler 特征对局部平凡分层的乘性 / Verdier 乘性（Thom–Mather 分层）**（**未联网核对**）。

**Step 6（局部 Euler 数）.** 光滑椭圆 $0$；结点有理曲线 $I_1$：$1$；尖点有理曲线 $II$：$2$。
（校验：$e(\text{结点曲线})=e(\text{亏格 }0)=2$ 减「两分支的粘合」$1$ ⟹ $1$；$e(\text{尖点曲线})=e(\mathbb{P}^1)=2$，尖点是拓扑同胚 ⟹ $2$。）
*依据*：**`[H]`(H6)**（经典 Kodaira 表）。

**Step 7（$C$ 与 $|C|$ 的计数）.** 令 $C=\{p:\operatorname{ord}_p\Delta\ge2\}$。由 $\Delta=4f^3+27g^2$、$d\Delta=12f^2\,df+54g\,dg$：
* $f(p)=g(p)=0$ 处（Bézout：$\{f=0\}$ 与 $\{g=0\}$ 横截相交）恰有 $12\cdot18=216$ 点，局部
  $\Delta=27v^2+4u^3+O(u^4)$ 为**尖点**；
* $f(p),g(p)\ne0$ 时 $\Delta(p)=d\Delta(p)=0$ 需 $2f^2\,df=-9g\,dg$（配合 $\Delta=0$ 共 3 个方程在二维底上）⟹ 对**一般** $(f,g)$ **无解**；
* 故对一般 $(f,g)$：$\Delta$ 是 36 次平面曲线，$|C|=216$，**全为尖点**，无其他奇点。
*依据*：**`[D]`（纯代数计数，可逐行复核）+ `[H]`(H4)**。

**Step 8（$\Delta$ 的几何亏格与 Euler 数）.** $p_a(\Delta)=\binom{35}{2}=\frac{35\cdot34}{2}=595$。
尖点是拓扑同胚点，故 $g(\nu\Delta)=p_a(\Delta)-|C|=595-216=379$，于是
$e(\Delta)=e(\tilde\Delta)=2-2\cdot379=-756$。
*依据*：**`[D]`**。

**Step 9（分层求和）.** $e(B\setminus\Delta)=e(\mathbb{P}^2)-e(\Delta)=3-(-756)=759$ 不进入求和（因光滑纤维 $e=0$），故
$$e(\Delta\setminus C)=-756-216=-972,\qquad e(C)=216,$$
$$e(X)=759\cdot0+(-972)\cdot1+216\cdot2=-972+432=-540 .$$
等价写法：$e(X)=e(\Delta)+|C|=-756+216=-540$。
*依据*：**`[D]` + `[H]`(H6)**。

**Step 10（$e=2(h^{1,1}-h^{2,1})$）.** 由菱形对称性直接算：
$$e=\sum_{p,q}(-1)^{p+q}h^{p,q}=1-0+(0+a+0)-(1+b+b+1)+(0+a+0)-0+1=2a-2b,$$
其中 $a=h^{1,1}$、$b=h^{2,1}$。
*依据*：**`[H]`(H5) 的 (4)**。故 $h^{1,1}-h^{2,1}=e/2=-540/2=-270$。

**Step 11（$e$ 与 $\chi_{\mathrm{top}}$ 的独立核对）.** $b_2=2$、$b_3=546$ ⟹
$\chi_{\mathrm{top}}=1-0+2-546+2-0+1=-540$ ✓（$b_4=b_2=2$、$b_5=b_1=0$、$b_6=1$ 由 Poincaré 对偶）。
*依据*：**`[D]` + `[H]`(H5)**。

### C 段：$h^{1,1}$、$h^{2,1}$、交叉核对、光滑轨迹

**Step 12（$h^{1,1}=2$ 的下界）.** $\mathbb{Z}\sigma\oplus\mathbb{Z}H\hookrightarrow^{+}\mathrm{Pic}(X)$（**`[R]`**，无条件，任意域、任意 $(f,g)$），
而 **Lefschetz (1,1)** 保证 $\mathrm{Pic}/\mathrm{NS}\subseteq H^{1,1}$（在 $X$ 光滑、$k=\mathbb{C}$ 下）⟹ $h^{1,1}\ge2$。
*依据*：**`[R]`（`weierstrassPicHom_injective`，`WeierstrassPushforwardIso.lean:2962`，**已核**）+ `[H]`(H7a)(H5)**。
标准定理点名：**Lefschetz (1,1) 定理**（**未联网核对**）。
**注意**：§4 会指出 `Pic(X)→ℤ²` 的**满射**在仓库量词下**为假** —— 但这**不影响**本步：本步只取下界，不需要满射。

**Step 13（$h^{1,1}=2$ 的上界）.** 一般 $(f,g)$ 时纤维只有 $E$（光滑）、$I_1$（结点，不可约）、$II$（尖点，不可约）⟹ **无纤维类**；
**Shioda–Tate** $\rho=2+\mathrm{rank}\,MW+\sum_v(m_v-1)$ 给 $\rho=2+0+0=2$（$MW$ 秩 0、$m_v-1=0$ 因纤维不可约）；
再加一般成员上的 **Noether–Lefschetz 型**结论（额外 $(1,1)$ 类构成模空间的**真闭子集**）。
*依据*：**`[H]`(H7b)**。标准定理点名：**Shioda–Tate 公式**（椭圆曲面版 $\rho=2+\mathrm{rank}MW+\sum_v(m_v-1)$）、
**Noether–Lefschetz**（可数并的真闭子集）—— **均未联网核对**。
**`[G]` 缺口**：仓库里与 Shioda–Tate 最接近的是**格模型** `weierstrassShiodaTatePairing (r : ℕ)`（`WeierstrassSnapperNS.lean:738`，**已核**），
它按**定义**把额外类声明为与 $F,H^2$ 正交 —— 是**模型**，不是定理（见 §3 与附录 A 的 A7）。

**Step 14（形变不变性 ⟹ 在 $U$ 上整体成立）.** $h^{p,q}$ 在光滑族中形变不变，故在 $U$ 上为常数 ⟹ $(h^{1,1},h^{2,1})=(2,272)$ 在 $U$ 上整体成立。
*依据*：**`[H]`(H5)(5)**。

**Step 15（$h^{2,1}=272$）.** 由 $h^{1,1}-h^{2,1}=-270$（Step 10）与 $h^{1,1}=2$（Steps 12–13）：
$h^{2,1}=2+270=272$。
*依据*：**`[D]` + `[H]`(H5)(H7)**。

**Step 16（独立交叉核对：模空间计数）.** Weierstrass 数据的参数维数
$$\dim V=\dim H^0(\mathcal{O}(12))+\dim H^0(\mathcal{O}(18))=\binom{14}{2}+\binom{20}{2}=91+190=281;$$
冗余来自 $\mathrm{PGL}_3=\mathrm{Aut}(\mathbb{P}^2)$（$\dim 8$）与 $\mathbb{C}^\times$ 标度
（$(x,y)\mapsto(\alpha^2x,\alpha^3y)$ 使 $(f,g)\mapsto(\alpha^{-4}f,\alpha^{-6}g)$，与 $\mathrm{Aut}(\mathcal{O}(3))=\mathbb{C}^\times$ 合并为同一维）：
$$281-8-1=272 .$$
对 CY3（$H^i(\mathcal{O})=0$，$i=1,2$）有 $H^1(T_X)\cong H^{2,1}$，故 $h^{2,1}\ge\dim(\text{kuranishi})=272$；
结合 Step 15 得 $h^{2,1}=272$ **恰好**，即该族是一般成员处的**泛（versal）**形变族。
*依据*：**`[D]` + `[H]`(H5)**（$H^1(T_X)\cong H^{2,1}$ 需 Kodaira–Spencer + Hodge）。
标准定理点名：**Kodaira–Spencer / 形变的障碍理论**（$H^1(T_X)$ 是 Kuranishi 切空间）—— **未联网核对**。
**这条与 Steps 5–11（逐层纤维求和 $e=-540$）是两条完全不同的路线，给出同一对 $(2,272)$ —— 这是本节主要自检。**

**Step 17（$U$ 到底是什么：雅可比计算）.** 令 $F=y^2-x^3-fx-g$。则 $\partial F/\partial y=2y$、$\partial F/\partial x=-3x^2-f$、
$\partial F/\partial b_i=-x\partial_i f-\partial_i g$。奇点需 $y=0$、$3x^2=-f$、$x^3+fx+g=0$、$x\partial_i f+\partial_i g=0$（$i=1,2$）。
分两种情形：
* $x=0$ 迫使 $f=g=0$，剩下条件 $dg(p)=0$（3 个方程在底上）⟹ 一般 $(f,g)$ **无**；
* $x\ne0$ 时 $f(p)\ne0$、$x=-3g/2f$，代入得 $2f\partial_i g-3g\partial_i f=0$；恰在 $\Delta(p)=0$ 上可验证
  $2f\,dg=3g\,df\iff d\Delta=0$（用 $4f^3=-27g^2$）。
故 **$X_{f,g}$ 的奇点集 $=$ $\Delta$ 在 $\{f\ne0\}$ 部分的奇点集**（即 $\Delta$ 的结点 / 高阶奇点，对应纤维 $I_n\ (n\ge2)$、$III$、$IV$、$I_n^*$、$II^*$ 等）。
而 $\{f=g=0\}$ 处的 216 个 $II$ 点是 $\Delta$ 的**尖点**却**不是** $X_{f,g}$ 的奇点（局部 $y^2=x^3+b_1$，$\partial/\partial b_1\ne0$）——
这解释了「尖点纤维 + 光滑全空间」并不冲突。因此
$$U=\{(f,g):\ \Delta \text{ 仅在 } \{f=g=0\} \text{ 处奇异且全为尖点，且 } dg\ne0 \text{ 于其上}\}$$
是**非空** Zariski 开集，$X_{f,g}$ 在 $U$ 上光滑、$K_X\cong\mathcal{O}_X$、**无需预解**。
*依据*：**`[D]`**（纯雅可比，可逐行复核）。

**Step 18（不在 $U$ 上时）.** $U$ 之外需预解 $\rho:Y\to X_{f,g}$，$Y$ 的 $h^{1,1}$ 可增大（可约纤维的纤维类），
这正是 ① 的 **(D)「smooth-locus caveat」**。
*依据*：**`[H]`(H5)(H6) + `[D]`**。

## ④ 数值 / 一致性核对（把算术写出来）

**(1) 三条边与 $\chi(\mathcal{O}_X)$.**
$$\chi(\mathcal{O}_X)=h^{0,0}-h^{0,1}+h^{0,2}-h^{0,3}=1-0+0-1=0 .$$
与仓库 `weierstrassCY3EulerChi k 0 0` 一致：闭式 $2\chi=3a^3-3a^2b+ab^2-a+6b$ 在 $(0,0)$ 给 $0-0+0-0+0=0$ ⟹ $\chi=0$ ✓。
再抽三个点验算闭式与菱形的一致性：

$$\begin{array}{c|c|c|c}
(a,b) & 2\chi=3a^3-3a^2b+ab^2-a+6b & \chi & h^0(X,\mathcal{O}_X(a\sigma+bH))\\\hline
(0,0) & 0 & 0 & 1\ (h^3=1)\\
(0,1) & 6 & 3 & 3 = h^0(\mathcal{O}(1))\\
(1,0) & 2 & 1 & 1\ (\texttt{weierstrassH0\_eq\_one})\\
(2,0) & 3\cdot8-0+0-2+0 = 22 & 11 & 1\\
(3,0) & 3\cdot27-0+0-3+0 = 78 & 39 & 1
\end{array}$$
（$(2,0)$ 与 $(3,0)$ 的 $h^0$ 由 `weierstrassH0_eq_one` 的“$h^0(X,\mathcal{O}_X(d\sigma))=1$”给，
其余由 $H^i$ 项补足；见 §1 ④(7)。）

**(2) $h^{0,q}$ 的逐项来源.**
$$h^0(\mathcal{O}_X)=1\ (\text{由 } H^0(B,\mathcal{O}_B)=k),\quad h^1=h^2=0,\quad h^3=H^2(B,\mathcal{O}(-3))=1 .$$
验算 $H^2(\mathbb{P}^2,\mathcal{O}(-3))$：$\chi(\mathcal{O}(-3))=\frac{(-3+2)(-3+1)}{2}=\frac{(-1)(-2)}{2}=1$，且 $h^0=h^1=0$ ⟹ $h^2=1$ ✓。

**(3) $e(X)$ 的逐步算式.**
$$p_a(\Delta)=\frac{(36-1)(36-2)}{2}=\frac{35\cdot34}{2}=\frac{1190}{2}=595,$$
$$|C|=12\cdot18=216\quad(\text{Bézout，}\deg f=12,\ \deg g=18),$$
$$g(\nu\Delta)=595-216=379,$$
$$e(\Delta)=2-2\cdot379=2-758=-756,$$
$$e(\Delta\setminus C)=e(\Delta)-|C|=-756-216=-972,$$
$$e(C)=216,\qquad e(B\setminus\Delta)\cdot e(E_{\text{smooth}})=759\cdot0=0,$$
$$e(X)=0+(-972)\cdot1+216\cdot2=-972+432=\mathbf{-540}.$$
交叉写法：$e(X)=e(\Delta)+|C|=-756+216=-540$ ✓。

**(4) 两条路的交叉吻合.**
* 路 A（纤维求和）：$e=-540$ ⟹ $h^{1,1}-h^{2,1}=e/2=-270$。
* 路 B（模空间计数）：$\dim V-\dim\mathrm{PGL}_3-\dim\mathbb{G}_m=281-8-1=272\le h^{2,1}$。
* 合并：$h^{1,1}=2$（Step 13）⟹ $h^{2,1}=2+270=272$，**与路 B 的 $272$ 恰好相等** ✓。

**(5) Betti 数与 $\chi_{\mathrm{top}}$.**
$$b_0=b_6=1,\quad b_1=b_5=0,\quad b_2=b_4=h^{2,0}+h^{1,1}+h^{0,2}=0+2+0=2,$$
$$b_3=h^{3,0}+h^{2,1}+h^{1,2}+h^{0,3}=1+272+272+1=546,$$
$$\chi_{\mathrm{top}}=1-0+2-546+2-0+1=6-546=\mathbf{-540}\ \checkmark$$
（与 (3) 的 $-540$ **逐位吻合**，两条完全独立的路。）

**(6) $e=2(h^{1,1}-h^{2,1})$ 的展开（手验）.** 菱形九行逐行带符号：
$$e=\underbrace{1}_{(0,0)}-\underbrace{(0+0)}_{(1,0),(0,1)}+\underbrace{(0+2+0)}_{(2,0),(1,1),(0,2)}-\underbrace{(1+272+272+1)}_{(3,0),(2,1),(1,2),(0,3)}+\underbrace{(0+2+0)}_{(3,1),(2,2),(1,3)}-\underbrace{(0+0)}_{(3,2),(2,3)}+\underbrace{1}_{(3,3)}$$
$$=1-0+2-546+2-0+1=-540 .$$
化简为 $2a-2b$：$1-0+(0+a+0)-(1+b+b+1)+(0+a+0)-0+1 = 1+2a-(2+2b)+1 = 2a-2b$ ✓。

**(7) 模空间计数的三个维数（与 §7 共用）.** 
$$\dim H^0(\mathbb{P}^2,\mathcal{O}(12))=\binom{12+2}{2}=\binom{14}{2}=\frac{14\cdot13}{2}=91,$$
$$\dim H^0(\mathbb{P}^2,\mathcal{O}(18))=\binom{20}{2}=\frac{20\cdot19}{2}=190,\qquad 91+190=281,$$
$$\dim H^0(\mathbb{P}^2,\mathcal{O}(36))=\binom{38}{2}=\frac{38\cdot37}{2}=703,$$
$$\dim\mathrm{PGL}_3=9-1=8,\qquad 281-8-1=272 .$$
仓库侧：`weierstrass_p2_h0_values`（`WeierstrassQuasiFinite.lean:183`，**已核**）与
`weierstrass_param_finrank_281`（`:193`，**已核**）、`weierstrass_param_finrank_lt_target`（`:205`，**已核**）给 $281<703$。
权 $(4,6)$ 的 $\mathbb{G}_m$-作用核为 $\mu_{\gcd(4,6)}=\mu_2$（$u^4=u^6=1\iff u^2=1$），
这与 §7 的 `weierstrass_stabilizer_generic` 一致（$j=1728$ 处放成 $\mu_4$、$j=0$ 处放成 $\mu_6$）。

**(8) 与 §1、Wall 契约、HRR 的三方吻合.**
$\chi(\mathcal{O}_X)=0$ ⟺ `weierstrassCY3EulerChi k 0 0 = 0` ✓；
$12\chi=2D^3+c_2\cdot D$ 在 $(0,0)$ 给 $0=0$ ✓；
`isWallCalabiYauIntersection_weierstrass`（`WallCY3Intersection.lean:375`，**已核**）+ `weierstrassRiemannRochEuler_eq`（`:355`，**已核**）
把「菱形报告的数」与「$\chi$ 契约」之间的自洽**在 Lean 内是定理**（Step 7 的 $\chi$ 多项式与三重交表），
而「这些数真的是 Hodge 数」仍是 **(H5)** 的诚实缺口。

## ⑤ 三行 open / 假 声明

1. **哪一句是「假」的**：**没有**假命题在本节 —— 但两句**已排除的错误直觉**必须写出来，否则读者会自己踩：
   (a)「$e(X)=e(\mathbb{P}^2)\cdot e(E)=0$」是**错的**（退化的奇异纤维贡献 $-540\ne0$，Step 5–9）；
   (b)「$\chi(\mathcal{O}_X(bH))$ 应为二次 $(b+2)(b+1)/2$」是**错的**（它是线性的 $3b$，且这个线性恰是 $R^1=\mathcal{O}(-3)$ 的指纹，见 §1 ④(2)）。
2. **哪一句确实 open**：$h^{1,1}=2$、$h^{2,1}=272$、$e=-540$ **三条均非本仓定理**；`WallCY3Intersection.lean:81–84`（**已核**）明写「no `h^{p,q}` of `X_{f,g}` is claimed」；`sec7.tex` 同。
   它们由本节在 `[H]`(H3)(H5)(H6)(H7) 下**推导**出来，与 #94/#97/#98/#108 的已证数值**互相自洽**（这是本节能提供的最强支持），但**不构成 Lean 证明**。
3. **不要夸大**：本节能承诺的「严格」部分只是**菱形的三条边**（$h^{0,q}$ 由 §1 的 Leray 严格算出）；
   中间两行 $(2,272)$ 是**条件推导**；上游 `TauCeti.Geometry.Hodge.Dimension` **未 vendor** 且钉子不兼容 ⟹ 不能 import 上游的 `quinticHodgeDiamond` / `mirrorQuinticHodgeDiamond`；
   可行的 Lean 产物只是**契约**（表 + 三个恒等式字段 + 数值 inhabitant），**不是**菱形本身。

---

# §3 `NS(Bl_r ℙ²) = I_{1,r}` 的几何实例化

> 封存项来源：`FutureWork.md:77`（T1-f「del Pezzo lattice `𝕀_{1,r}`」的 **DONE at the lattice / classification level**）；
> `FutureWork.md` T1-f 末句与 `sec7.tex`（编译 §9）L99 末句（「**仍未做**：… 以及 $I_{1,r}=\operatorname{NS}(\operatorname{Bl}_r\mathbb{P}^2)$ 这一几何实例化」）；
> `sec3.tex:171`（「**没有实例化任何几何** —— 「$\operatorname{Bl}_r\mathbb{P}^2$ 的 Néron–Severi 格*就是* $I_{1,r}$…」是本文仓库不证的几何输入；对齐只发生在数值层」）；
> `sync-notes.md:332`（「`NS(Bl_r ℙ²) = I_{1,r}` 的几何实例化」）；`paper30b\README.md:21`（「几何实例化未做」）。
> 交叉来源：`t4-proofs/05-torelli-moduli.md` §2.2(f)、§4.1(8)(9)（`NS` 有限生成 / Shioda–Tate / del Pezzo 只有数值对齐）。
> Lean 侧主文件：`StringTheory/DelPezzoLatticeCounts.lean`（**81 条**公开声明，标准公理，分支 `agent/delpezzo-align`）。
> 另有 `StringTheory/DelPezzoFamily.lean`（`anticanonicalDeg = 9 - r`，10 类族）与 `StringTheory/ScalarDiscConverseDelPezzo.lean`（`Bl_r ℙ²` 的线性系模型）与 `StringTheory/BlrScheme.lean`（`Bl_1 ℙ²` 的 4 卡数据，51 条声明）。

## ① 条件命题

### 记号

* $k$ 为域；对 $1\le r\le 8$ 取 $r$ 个 $k$-有理点 $p_1,\dots,p_r\in\mathbb{P}^2(k)$，$\operatorname{Bl}_r\mathbb{P}^2$（记 $B_r$）为其吹起，
  $\varepsilon: B_r\to\mathbb{P}^2$ 为吹落态射，$E_i\subset B_r$ 为第 $i$ 个例外除子，$H=\varepsilon^*\mathcal{O}_{\mathbb{P}^2}(1)$。
* 仓库侧的格对象：`DelPezzoLattice r = ℤ × (Fin r → ℤ)`（`abbrev`，`:104`，**已核**），
  `dpH r = (1,0)`（`:107`）、`dpE r i = (0, e_i)`（`:111`）、
  `dpForm r u v = u.1*v.1 - ∑ i, u.2 i * v.2 i`（`:114`，即 Gram 矩阵 `I_{1,r} = diag(1,−1,…,−1)`，`gram_delPezzoLattice`，`:225`，**已核**）、
  `dpK r = (-3, fun _ => 1)`（`:122`，**已核**）、`dpAntiK r = -dpK r`（`:126`）。
  两个谓词：`IsMinusOne r v := dpForm r v v = -1 ∧ dpForm r (dpK r) v = -1`（`:130`，**已核**）、
  `IsRoot r α := dpForm r α α = -2 ∧ dpForm r (dpK r) α = 0`（`:136`，**已核**）。
* 「$\operatorname{NS}(B_r)=I_{1,r}$」的**精确意思**（必须写死，否则全节串味）：
  (i) $\operatorname{NS}(B_r)$ 是自由阿贝尔秩 $1+r$、Gram 矩阵 $I_{1,r}$；
  (ii) $(\varepsilon^*H, E_1,\dots,E_r)$ 就是那组基（即 $H^2=1$、$H\cdot E_i=0$、$E_i^2=-1$、$E_i\cdot E_j=0$）；
  (iii) `IsMinusOne r v` 在 $v\in\operatorname{NS}(B_r)$ 上的解**恰是**不可约 $(-1)$-曲线的类（Flatley/Castelnuovo 判据）——
  **这是「格算术正确」与「格就是 $\operatorname{NS}$」的分界线**（`sec3.tex:171` 原话）。

### 条件命题（中文）

> **定理 T4-NS（条件形）.** 设 $k$ 为代数闭域、$\operatorname{char} k = 0$（对 (a)(b)(d) 只需 $k$ 为任意域），$1\le r\le 8$，
> $p_1,\dots,p_r\in\mathbb{P}^2(k)$ 处于**一般位置**（无三点共线；$r\ge 6$ 时无六点在一条二次曲线上；$r=8$ 时无退化几何配置）。
> 设 **(H1)–(H6)** 成立。则：
>
> **(a)（格）** $\operatorname{NS}(B_r)$ 是自由阿贝尔群，秩 $1+r$，其相交形式（Gram 矩阵）恰为
> $$I_{1,r}=\operatorname{diag}(1,\underbrace{-1,\dots,-1}_{r}),$$
> 且同构由 $(\varepsilon^*H,\,E_1,\dots,E_r)\longmapsto\bigl((1,0),\,(0,e_1),\dots,(0,e_r)\bigr)$ 给出。
>
> **(b)（交数）** $H^2=1$、$H\cdot E_i=0$、$E_i\cdot E_j=0$（$i\ne j$）、$E_i^2=-1$；
> 典范类 $K_{B_r}=\varepsilon^*K_{\mathbb{P}^2}+\sum_{i=1}^r E_i = -3H+\sum_i E_i$，即 `dpK r = (-3, 1)`；
> $K_{B_r}^2=9-r$，$(-K_{B_r})^2=9-r$，故 $0<K_{B_r}^2\iff r\le 8$。
>
> **(c)（Castelnuovo 判据的几何实例化）** 对 $v\in\operatorname{NS}(B_r)$：
> $$\texttt{IsMinusOne}\ r\ v \iff v \text{ 是不可约 }(-1)\text{-曲线的类（等价地 } \exists\,\varphi:B_r\to\mathbb{P}^2\text{ 的吹落使 } v=[E_\varphi]\text{）};$$
> $$\texttt{IsRoot}\ r\ \alpha \iff \alpha \text{ 是不可约 }(-2)\text{-曲线（ADE 根）的类}.$$
>
> **(d)（计数表的几何读法）** 于是
> $$\#\{\text{不可约 }(-1)\text{-曲线类}\}=E(r)=0,1,3,6,10,16,27,56,240\quad(r=0,\dots,8),$$
> $$\#\{\text{不可约 }(-2)\text{-曲线类}\}=\Phi(r)=0,0,2,8,20,40,72,126,240\quad(r=0,\dots,8),$$
> 且这两个数就是仓库已证的 `card_minusOneFinset_table` / `card_rootFinset_table` 的表值 ——
> **即：格算术侧的计数与几何侧的曲线计数是同一对数字。**
>
> **(e)（秩与 Shioda–Tate，跨界读法）** $\rho(B_r)=1+r$；若 $B_r$ 同时被看作**椭圆曲面**的底或核（$K3$ 层的 $I_{1,r}$ 与 Shioda 的 Mordell–Weil 格），
> 则 $\rho=2+\operatorname{rank}MW+\sum_v(m_v-1)$ 给相应的一致性（见 §7 的 (H6)）。
>
> **(f)（反向说明）** 格算术侧的一切结论（a 的格复形、b 的交数公式、d 的两张表、$0\le d\le 6$ 与 $|d|\le3$ 的度数界）
> **不需要 (H1)–(H6) 中的任何一条** —— 它们是无条件 `[R]`。**只有 (a) 的「NS 就是它」、(c)、(d) 的几何读法、(e) 需要假设。**

### Conditional statement (English)

> **Theorem T4-NS (conditional form).** Let $k$ be an algebraically closed field of characteristic $0$
> (for (a), (b), (d) any field suffices), let $1\le r\le 8$, and let $p_1,\dots,p_r\in\mathbb{P}^2(k)$ be in general position.
> **Assume (H1)–(H6). Then:**
>
> (a) $\operatorname{NS}(\operatorname{Bl}_r\mathbb{P}^2)$ is free abelian of rank $1+r$ with Gram matrix $I_{1,r}=\mathrm{diag}(1,-1,\dots,-1)$,
> the isomorphism given by $(\varepsilon^*H, E_1,\dots,E_r)\mapsto((1,0),(0,e_1),\dots,(0,e_r))$;
> (b) $H^2=1$, $H\cdot E_i=0$, $E_i\cdot E_j=0$ ($i\ne j$), $E_i^2=-1$, and $K_{B_r}=-3H+\sum_i E_i$ with $K_{B_r}^2=9-r$;
> (c) for $v\in\operatorname{NS}(B_r)$: `IsMinusOne r v` holds iff $v$ is the class of an irreducible $(-1)$-curve,
> and `IsRoot r α` holds iff $\alpha$ is the class of an irreducible $(-2)$-curve (an ADE root);
> (d) consequently the cardinalities $E(r)=0,1,3,6,10,16,27,56,240$ and $\Phi(r)=0,0,2,8,20,40,72,126,240$
> ($r=0,\dots,8$) are **curve counts**, and they coincide with the repo's `card_minusOneFinset_table` / `card_rootFinset_table`;
> (e) $\rho(B_r)=1+r$;
> (f) the lattice half of (a), all of (b), and both tables in (d) are **unconditional** repo theorems;
> only the *identification with $\operatorname{NS}$* and the *geometric reading* in (c)(d)(e) need the hypotheses.

### 结论强度

**C2**：结论的**格侧与算术侧是无条件 `[R]`**（81 条声明，标准公理）；
**被假定的是「格就是 $\operatorname{NS}$」与「类就是曲线类」这两条几何实例化**（6 条假设）。
几何侧若要落地，代价是「曲面相交理论 + 吹起的存在/性质」＝ **月级以上**（Mathlib 无曲面相交），这是本项**不建议立项**的原因。

## ② 假设清单 (H1)…(H6)

**(H1) 把 $B_r=\operatorname{Bl}_r\mathbb{P}^2$ 造成概形.** 存在 $r$ 个 $k$-点的吹起概形及其结构态射 $\varepsilon:B_r\to\mathbb{P}^2$，且 $E_i$ 为有效 Cartier 除子。
*English:* $\operatorname{Bl}_r\mathbb{P}^2$ exists as a scheme, for $1\le r\le 8$.
* 仓库对应：**部分有**。`StringTheory/BlrScheme.lean`（`agent/blr-scheme`，**51 条**声明）给了
  **`Bl_1 ℙ² = F_1 = ℙ_{ℙ^1}(𝒪⊕𝒪(1))` 的 4 卡仿射覆盖数据**：
  `blBase`、`blFib`、重叠生成元 `blElem k i j = blBaseFac k i j * blFibFac k i j`（含 `blElem_self`、`blElem_comm` 与六个对值
  `blElem_zero_one = X 1`、`blElem_zero_two = X 0`、`blElem_one_three = X 0`、`blElem_two_three = X 1`、`blElem_zero_three = blElem_one_two = X 0 * X 1`）、
  转移矩阵 `blChg i j r s`（含 `blChg_comp`、`blChg_self`、`blChg_inv`、`blChg_neg_only`）、
  吹落 `blBlowdown k i`、中心理想 `blCentre = (x0,x1)` 与 `blCentrePullback_*`、例外除子桥 `blBlowdown_dvd_exceptional`
  （据 `FutureWork.md:73` T1-c 条目）。
  **但**：`FutureWork.md:73` 自己写「**glued scheme NOT assembled**」，且 `r\ge2` 完全空白；
  `BlrScheme.lean:101–112`（**已核**）的 honest scope note 逐字写明：
  「**No glued scheme for `Bl_1 ℙ²`.** … 环级转移映射 `Localization.Away (blElem j i) →+* Localization.Away (blElem i j)`
  与 `AffineGlueSpec` / `Scheme.GlueData` 所需的环级三重交余圈（`p1x1GlueSpec`／`p1x1Glue`／`p1x1Base`，`P1x1Scheme.lean` 的那一套）
  **未构造**，故**没有** `Scheme` 对象 `blBase k`，也没有在 `Bl_1 ℙ²` 处实例化 `AffineGlueSpec.mem_opensRange_ι_iff`；
  已证的只是余圈与单位条件的**指数层影子**，抬到局部化环是 `docs/FutureWork.md` 里记的剩余一步」。
  同处还写明：**没有** `Bl_r ℙ²` 上的线丛 `L^m` 作为层；**没有**计算 `h⁰(Bl_r ℙ², L^m)` 对 `r≥1, m≥1`
  （只有两个边界族：`m=0` 任意 `r`，与 `r=0` 任意 `m`；经典计数 `h⁰(Bl_1 ℙ², L)=9=\binom52−1` **未证**）。
  `sec7.tex:83` 记「$\mathrm{Bl}_1\mathbb{P}^2$ 的卡／线性系层与 **`Sheaf.H` 对接**（PR #93；账本自记 partial，因为**粘合概形未组装**）」，且「$\mathrm{Bl}_r\mathbb{P}^2$ 的 $h^0$ 与方案层仍在 **#100／#107 两个未合并分支**上（不计入本文）」。
* 若缺 → 形式化代价：**`Bl_r ℙ²` 的方案层（含粘合）**：$r=1$ 立即可做（4 卡的 `Scheme.GlueData` 已有先例：`P1xP1Scheme.lean` 的 `p1x1Glue`/`p1x1Base k` 已把 4 卡粘合装成 `Scheme.GlueData`，**这是现成模板**），
  $r\ge2$ 需一般 $r$ 点的吹起构造（**月级**）。**风险：中**（$r=1$ 低，$r\ge2$ 高）。

**(H2) 曲面相交理论与 $\operatorname{NS}$ 的格.** 对光滑射影曲面 $S$，$\operatorname{NS}(S)=(\operatorname{Pic}(S)/\equiv)$ 是有限生成自由阿贝尔群，
其秩（Picard 数）与交配对 $(D,C)\mapsto D\cdot C$ 满足双线性、对称、Nakai–Moishezon 判据。
*English:* intersection theory on surfaces and Néron–Severi as a lattice.
* 仓库对应：**无**。仓库**有**的是三条**更弱**的东西：
  (i) 一般的**方案级**数值等价空间 `N1Group`/`N1CurveGroup`/`numericalPairingN1`（`WeierstrassSnapperNS.lean`，PR #94，**抽象 $X$ 层**，但配对一个显式的度映射，不是曲面几何）；
  (ii) **曲线**上的次数机器在 **Aglib**（`Curves/LineBundleDegree.lean` 的 `curveDegree` 等，见 §4 (H5)）；
  (iii) **$\mathbb{P}^2$ 的线丛 $\chi$**（`p2_eulerChar_twisting_int`）。
* 若缺 → 形式化代价：**不可行（当前库）**（Mathlib 无曲面相交、无吹起、无 Castelnuovo；Aglib 的 `Curves` 只到曲线）。这是本项的核心墙。

**(H3) 吹起的相交计算.** $H^2=1$、$H\cdot E_i=0$、$E_i\cdot E_j=0$、$E_i^2=-1$、$E_i\cong\mathbb{P}^1$。
*English:* the intersection numbers of the pullback of a line and the exceptional curves on a blow-up.
* 仓库对应：**无**。$r=1$ 的情形在 `BlrScheme.lean` 里只有**代数**内容（`blCentrePullback_one = blCentrePullback_three = (X 1)`：例外除子在两张吹起卡上的方程），
  没有交数（`FutureWork.md` 的另一条目 `agent/blr-sheaf-h0`（#100）**未合并**）。
* 标准定理点名：**吹起的交数公式**（$E^2=-1$、$\varepsilon^*D\cdot E=0$、$\varepsilon^*D\cdot\varepsilon^*D'=D\cdot D'$）＝ **Hartshorne V.3 一类**（**未联网核对**）。
* 若缺 → 形式化代价：**部分可实现**（$r=1$ 时在 4 卡上做局部交数，**周级**）；$r\ge2$ 跟 (H2) 一起。

**(H4) $\operatorname{Pic}(\mathbb{P}^2_k)\cong\mathbb{Z}$ 与 $\operatorname{Pic}=\operatorname{NS}$.** 
(a) $\operatorname{Pic}(\mathbb{P}^2_k)\cong\mathbb{Z}\cdot\mathcal{O}(1)$；
(b) 对有理曲面（$H^1(S,\mathcal{O}_S)=H^2(S,\mathcal{O}_S)=0$），$\operatorname{Pic}(S)=\operatorname{NS}(S)$（离散、无 $\operatorname{Pic}^0$）。
*English:* $\operatorname{Pic}(\mathbb{P}^2_k)\cong\mathbb{Z}$, and $\operatorname{Pic}=\operatorname{NS}$ for rational surfaces.
* 仓库对应：**(a) 只有单射** —— `twistClassHom_p2_injective : ProjectiveSpace.twistClassHom k (Fin 3) : ℤ →+ Pic(ℙ²_k)` **单射**
  （`WeierstrassPushforwardIso.lean:2924`，**已核**，PR #98）；**满射无**。(b) 无。
* 标准定理点名：**$\mathbb{P}^n$ 的 Picard 群**（Hartshorne II.6 一类）与 **Castelnuovo / 有理曲面**（$H^i(\mathcal{O})=0$ ⟹ $\operatorname{Pic}=\operatorname{NS}$，指数列 + Kodaira 消失 / Castelnuovo 的「$H^1(\mathcal{O})=0$ 的曲面是单有理的」一线）—— **均未联网核对**。
  （§4 会用到 (a) 的 $\mathbb{P}^1$-版；§5 用到有理曲面的 $\chi$。）
* 若缺 → 形式化代价：**(a) 的满射**：`ℙ²` 的线丛分类的完整计算，仓库与 Aglib 都没有（Aglib 有 `Curves/ProjectiveLine/*`，但那是 $\mathbb{P}^1$）。**周级、可行**。
  **(b)**：需要指数列 + $R^1\pi_*$ 风格机器（见 §1），**中等**。

**(H5) 一般位置.** $r\le8$ 时 $p_1,\dots,p_r$ 的一般位置条件（无三点共线；$r\ge6$ 无六点共二次曲线；$r=8$ 无退化配置），
使得 $H-K_{B_r}=-K_{B_r}$ 丰、$B_r$ 是 del Pezzo 曲面。
*English:* general position of the $r$ centres.
* 仓库对应：**部分有**（**只到数值层**）。`StringTheory/DelPezzoFamily.lean` 的 `DelPezzoFamily.minCurveDeg`/`minPolB`/`allFamilies`
  （10 类：`ℙ¹×ℙ¹` 与 `Bl_r ℙ²`，$r=1..8$）给「底曲线最小度 $m_0$ 参数化：$(b-1)m_0\ge2$，$\mathbb{P}^2$ 需 $m_0=3\Rightarrow b\ge2$」（据报告 05 §2.1 表第 2 行）；
  `anticanonicalDeg = 9 - r`（`anticanonicalDeg_eq_nine_sub_index`，**已核**，见 `DelPezzoLatticeCounts.lean` 引用）。
  但**没有**「$r$ 个点处于一般位置」这一几何谓词。
* 若缺 → 形式化代价：**与 (H2) 同时**（一般位置是曲面几何谓词）。

**(H6)（可选，只为了 (e)）Shioda–Tate 公式与 Mordell–Weil 群的有限生成.** 
$\rho(X)=2+\operatorname{rank}\operatorname{MW}(X/B)+\sum_v(m_v-1)$；以及 $\operatorname{MW}(X/B)$ 的有效格结构。
*English:* Shioda's theory (Mordell–Weil lattices, Shioda–Tate formula).
* 仓库对应：**只有格模型** —— `weierstrassShiodaTatePairing (k) (r : ℕ) : …`（`WeierstrassSnapperNS.lean:738`，**已核**，PR #94）
  把 Shioda–Tate 的秩 $2+r$ 扩展实现为一个**显式配对模型**（额外类按**定义**与 $F,H^2$ 正交），并证它非退化、与去标记数值链相容；
  配套 `snapper_shiodaTate_forced_base_fibre`（`WeierstrassResidual3Minimality.lean`，PR #95，据 `FutureWork.md:108`）。
  **不是** $\rho=2+\sum(m_v-1)+\operatorname{rank}MW$ 的定理。
* 标准定理点名：**Shioda 的 Mordell–Weil 格理论 / Shioda–Tate 公式**（**未联网核对**）。
* 若缺 → 形式化代价：**开放数学**（需要 Mordell–Weil 群、纤维分量、相交格 —— 三者都缺；`FutureWork.md:46` 明写「**no Mordell-Weil (hence no Lang-Neron in the Neron-Tate/`Module.Finite ℤ A.ratPt` sense) or Neron-Severi finite-generation statement is proved anywhere in this repository**」）。

**假设条数 = 6**（(H1)–(H6)）；其中 **(H6) 只被 (e) 用，可删**。若删掉 (e)，假设条数 = **5**。

## ③ 逐步证明

编号 1..14。**先做无条件部分（1–6），再做条件部分（7–14）**。

**Step 1（$r=1$ 的 4 卡概形 — 起点）.** $\operatorname{Bl}_1\mathbb{P}^2\cong\mathbb{F}_1=\mathbb{P}_{\mathbb{P}^1}(\mathcal{O}\oplus\mathcal{O}(1))$ 有 4 张仿射卡，
重叠开由 `blElem k i j` 给出，六个对值全部算出；转移矩阵的余圈律、逆律、正则性条件全部检查过。
*依据*：**`[R]`**（`BlrScheme.lean`，据 `FutureWork.md:73`：`blElem_self`、`blElem_comm`、`blChg_comp`、`blChg_inv`、`blChg_neg_only`）。
**`[G]` 缺口**：**粘合概形未组装**（工程缺口）；$r\ge2$ 无（工程缺口）。

**Step 2（吹落与例外除子）.** 在每张卡上 $\varepsilon$ 是 $k$-代数映射 `blBlowdown k i : k[x₀,x₁,x₂] →+* k[X 0, X 1]`；
中心理想 `blCentre = (x₀,x₁)` 的卡拉回被完全算出：`blCentrePullback_one = blCentrePullback_three = (X 1)`（两张吹起卡上的例外除子方程）、
`blCentrePullback_zero = blCentrePullback_two = ⊤`（两张不含例外除子的卡），
且有 `blBlowdown_dvd_exceptional`（$F\in (x_0,x_1)^m\Rightarrow (X_1)^m\mid \texttt{blBlowdown k i}(F)$）。
*依据*：**`[R]`**（同上，据 `FutureWork.md:73`）。

**Step 3（格与交形式 — 无条件）.** 定义 `DelPezzoLattice r := ℤ × (Fin r → ℤ)`，
`dpForm r u v := u.1*v.1 - ∑ i, u.2 i * v.2 i`。则
`gram_delPezzoLattice r` 断言其 Gram 矩阵**恰是** $I_{1,r}=\mathrm{diag}(1,-1,\dots,-1)$；
基 `dpH r = (1,0)`、`dpE r i = (0,e_i)` 展开即 $H^2=1$、$H\cdot E_i=0$、$E_i\cdot E_j = -\delta_{ij}$。
*依据*：**`[R]`**（`DelPezzoLatticeCounts.lean:104,107,111,114,225`，**全部已核**）。
**注意这一步是纯格算术，不需要 (H1)–(H6) 任何一条。**

**Step 4（典范类与自交 — 无条件）.** `dpK r = (-3, fun _ => 1)`（`:122`，**已核**）。代入 `dpForm`：
$$K^2 = (-3)^2 - \sum_{i=1}^{r} 1^2 = 9 - r,$$
仓库化的表述是 `dpK_self`（`:232`，**已核**）：`dpForm r (dpK r) (dpK r) = 9 - r`；
`dpAntiK_self`（`:238`）同；
`dpK_self_pos_iff`（`:243`，**已核**）：`0 < dpForm r (dpK r) (dpK r) ↔ r ≤ 8` ——
**这一条正是「$r\le8$ 才能是 del Pezzo」的格算术形式**。
*依据*：**`[R]`**。

**Step 5（`IsMinusOne` / `IsRoot` 的度数界 — 无条件）.** 
`degree_bounds_of_isMinusOne`（`:391`，**已核**）：$r\le8$、`IsMinusOne r v` $\Rightarrow$ **$0\le d\le 6$**（$d$ 为对 $H$ 的度数）；
`abs_degree_le_three_of_isRoot`（据 `FutureWork.md:77` 与报告 05 §2.1 第 12 行）：$|d|\le3$。
*依据*：**`[R]`**。
（这条界是古典 Castelnuovo 界的格算术化：$(-1)$-曲线的度数 $\le 6$ —— 因为 $r\le8$ 时 $h^0(-K)\le 9-r$ 且相关二次不等式给 $d\le6$。）

**Step 6（两张计数表 — 无条件，且是**闭式**）.** 
$$E(r)=\bigl|\texttt{minusOneFinset r}\bigr|=r+\binom{r}{2}+\binom{r}{5}+7\binom{r}{7}+\binom{r}{8}\left(\binom{r}{3}+\binom{r}{6}+r\right),$$
`card_minusOneFinset`（`:975`，**已核**，需 `r ≤ 8`）；表值 `card_minusOneFinset_table`（`:1007`，**已核**）：
$E(r)=0,1,3,6,10,16,27,56,240$（$r=0,\dots,8$）。
$$\Phi(r)=\bigl|\texttt{rootFinset r}\bigr|=r(r-1)+2\binom{r}{3}+2\binom{r}{6}+16\binom{r}{8},$$
`card_rootFinset`（`:1016`，**已核**）；表值 `card_rootFinset_table`（`:1037`，**已核**）：
$\Phi(r)=0,0,2,8,20,40,72,126,240$（$r=0,\dots,8$）。
两表的**可靠性与穷尽性**（soundness + exhaustiveness）都已证：
`isMinusOne_of_mem_minusOneFinset`、`mem_minusOneFinset_of_isMinusOne`（故 `mem_minusOneFinset_iff`）、
`isRoot_of_mem_rootFinset`、`mem_rootFinset_of_isRoot`（故 `mem_rootFinset_iff`）、`finite_isMinusOne`、`finite_isRoot`
（据 `FutureWork.md:77`）。
*依据*：**`[R]`**。算术逐行见 ④(2)(3)。

**Step 7（(H1) ⇒ $B_r$ 作为概形存在）.** 由 (H1)，$\exists\,B_r$ 及其 $\varepsilon$、$E_i$。
$r=1$ 时 Step 1–2 提供 4 卡与吹落；$r\ge2$ 需 (H1) 本身。
*依据*：**`[H]`(H1) + `[R]`（Step 1–2，仅 $r=1$ 的卡层）**。

**Step 8（(H2)+(H3) ⇒ $\operatorname{Pic}(B_r)/\equiv$ 是秩 $1+r$ 的格，Gram 为 $I_{1,r}$）.** 
由 (H2)，$\operatorname{NS}(B_r)$ 有限生成自由；由 (H3)（吹起交数公式）与
$$\operatorname{Pic}(B_r)=\varepsilon^*\operatorname{Pic}(\mathbb{P}^2)\oplus\bigoplus_{i=1}^r\mathbb{Z}E_i$$
（吹起的直接和分解；标准定理点名：**Hartshorne V.3 一类**，**未联网核对**），
基 $\{\varepsilon^*H, E_1,\dots,E_r\}$ 的交数按 Step 3 的 Gram 矩阵 ⟹ 与 `dpForm` **逐项对上**。
*依据*：**`[H]`(H2)(H3) + `[R]`（Step 3 的 `gram_delPezzoLattice`）+ `[H]` 经典定理**。

**Step 9（(H4)(a) ⇒ $\operatorname{Pic}(\mathbb{P}^2_k)\cong\mathbb{Z}$）.** 
单射侧是仓库已证的 `twistClassHom_p2_injective`（`WeierstrassPushforwardIso.lean:2924`，**已核**）；
满射侧需「$\mathbb{P}^2$ 的线丛分类」（标准定理点名：**Hartshorne II.6 一类**，**未联网核对**）。
*依据*：**`[R]`（单射）+ `[H]`(H4a) + `[H]` 经典定理**。
**`[G]` 缺口**：`twistClassHom_p2_injective` 的**满射**（**工程/库缺口，周级**）。

**Step 10（(H4)(b) ⇒ $\operatorname{Pic}=\operatorname{NS}$）.** 对有理曲面 $H^1(S,\mathcal{O}_S)=H^2(S,\mathcal{O}_S)=0$，
指数列给 $0\to\operatorname{Pic}^0(S)\to\operatorname{Pic}(S)\to\operatorname{NS}(S)\to 0$ 且 $\operatorname{Pic}^0(S)=0$
⟹ $\operatorname{Pic}(S)=\operatorname{NS}(S)$、离散自由有限秩。
*依据*：**`[H]`(H4b) + `[H]` 经典定理**（标准定理点名：**Castelnuovo 的有理曲面判据 + 指数列**，**未联网核对**；这一步在 §4 的 (H8) 处也出现，见附录 A 的 **A6**）。

**Step 11（(H5) ⇒ del Pezzo）.** 一般位置 ⟹ $-K_{B_r}=3H-\sum E_i$ 丰 ⟹ $B_r$ 是 del Pezzo 曲面（$r\le8$ 由 Step 4 的 `dpK_self_pos_iff` 给 $K^2>0$）。
*依据*：**`[H]`(H5) + `[R]`（`dpK_self_pos_iff`）+ `[H]` 经典定理**（del Pezzo 的分类：**Manin / Dolgachev 一线**，**未联网核对**）。

**Step 12（(c) 的判据：`IsMinusOne` ⟺ 不可约 $(-1)$-曲线）.** 
* $(\Leftarrow)$：不可约 $(-1)$-曲线 $C$ 有 $C^2=-1$ 且 $-K\cdot C=1$（伴随公式：$2p_a-2=-K\cdot C+C^2=-1-1\Rightarrow p_a=0$），即 `IsMinusOne`。
* $(\Rightarrow)$：`IsMinusOne r v`（$v^2=-1$、$K\cdot v=-1$）在 del Pezzo 上由 **Castelnuovo 判据**给出 $v$ 是一个吹落 $\varphi$ 的例外类，
  故由 $(-1)$-曲线实现。反之 `IsRoot`（$\alpha^2=-2$、$K\cdot\alpha=0$）由 ADE 根理论给 $(-2)$-曲线。
*依据*：**`[H]`(H2)(H3)(H5) + `[H]` 经典定理**。标准定理点名：**Castelnuovo 的收缩判据**（$C^2=-1$、$K\cdot C=-1$ ⟹ $\exists$ 收缩）与 **ADE 根 / 有理双重点分类** —— **均未联网核对**。
**这是 (H1)–(H6) 之外唯一的额外输入**（可归入 (H2) 的曲面理论）。

**Step 13（(d) 的几何读法）.** 由 Steps 10、12：$\operatorname{NS}(B_r)$ 的格元 $=$ 除子类 $=$ 曲线类（在 $r\le8$、一般位置下），
故 Step 6 的两张表**就是**曲线计数。
*依据*：**`[D]`（把 Steps 6、10、12 拼起来）**。

**Step 14（(e) 的 Shioda–Tate 读法，可删）.** 若把 $B_r$ 放进椭圆曲面 $X\to B_r$ 的语言（$X$ 为有理椭圆曲面、$B_r$ 是底），
Shioda–Tate 给 $\rho(X)=2+\operatorname{rank}MW+\sum_v(m_v-1)$，而 $\rho(B_r)=1+r$ 是同一格 $I_{1,r}$ 的秩读法。
*依据*：**`[H]`(H6) + `[R]`（`weierstrassShiodaTatePairing` 的**模型**）+ `[D]`**。
**注意**：`weierstrassShiodaTatePairing` 只是**格模型**；「秩 $2+r$ 的格模型」与「$\rho=2+\sum(m_v-1)+\mathrm{rank}MW$ 的定理」是两件事。

## ④ 数值 / 一致性核对（把算术写出来）

**(1) Gram 矩阵与三个交数.** 
$$I_{1,r}=\begin{pmatrix}1&&&\\&-1&&\\&&\ddots&\\&&&-1\end{pmatrix},\qquad
\mathrm{dpForm}\,r\,(1,0)\,(1,0) = 1\cdot1 - \sum_i 0\cdot0 = 1,\quad
\mathrm{dpForm}\,r\,(0,e_i)\,(0,e_j) = 0 - \delta_{ij} = -\delta_{ij}.$$
即 $H^2=1$、$E_i^2=-1$、$H\cdot E_i=0$、$E_i\cdot E_j = 0\ (i\ne j)$ ✓。
典范类 $K=(-3,1)$：$K\cdot H = (-3)(1) - \sum 1\cdot0 = -3$；$K\cdot E_j = (-3)(0)-\sum_i 1\cdot\delta_{ij}=-1$ ✓；
$K^2 = 9-\sum_i 1^2 = 9-r$ ✓（`dpK_self`）。

**(2) $E(r)$ 闭式逐值验算.**
$$E(r)=r+\binom{r}{2}+\binom{r}{5}+7\binom{r}{7}+\binom{r}{8}\left(\binom{r}{3}+\binom{r}{6}+r\right)$$
$$\begin{array}{c|l|c}
r & \text{代入} & E(r)\\\hline
0 & 0 & 0\\
1 & 1 & 1\\
2 & 2 + 1 & 3\\
3 & 3 + 3 & 6\\
4 & 4 + 6 & 10\\
5 & 5 + 10 + 1 & 16\\
6 & 6 + 15 + 6 & 27\\
7 & 7 + 21 + 21 + 7\cdot1 & 56\\
8 & 8 + 28 + 56 + 56 + 1\cdot(56+28+8) = 148+92 & 240
\end{array}$$
（用 $\binom{8}{2}=28$、$\binom{8}{5}=56$、$\binom{8}{7}=8$、$7\cdot8=56$、$\binom{8}{3}=56$、$\binom{8}{6}=28$。）
**逐位与 `card_minusOneFinset_table` 一致**（$0,1,3,6,10,16,27,56,240$）✓。

**(3) $\Phi(r)$ 闭式逐值验算.**
$$\Phi(r)=r(r-1)+2\binom{r}{3}+2\binom{r}{6}+16\binom{r}{8}$$
$$\begin{array}{c|l|c}
r & \text{代入} & \Phi(r)\\\hline
0 & 0 & 0\\
1 & 1\cdot0 & 0\\
2 & 2\cdot1 & 2\\
3 & 3\cdot2 + 2\cdot1 & 8\\
4 & 4\cdot3 + 2\cdot4 & 20\\
5 & 5\cdot4 + 2\cdot10 & 40\\
6 & 6\cdot5 + 2\cdot20 + 2\cdot1 & 72\\
7 & 7\cdot6 + 2\cdot35 + 2\cdot7 & 126\\
8 & 8\cdot7 + 2\cdot56 + 2\cdot28 + 16\cdot1 = 56+112+56+16 & 240
\end{array}$$
**逐位与 `card_rootFinset_table` 一致**（$0,0,2,8,20,40,72,126,240$）✓。

**(4) 两张表的「解剖学」一致性（古典校验）.** 这两列数字恰是 del Pezzo 根系的根数：
$r=2$: $A_1$（$2$）；$r=3$: $A_2+A_1$（$6+2=8$）；$r=4$: $A_4$（$20$）；$r=5$: $D_5$（$40$）；
$r=6$: $E_6$（$72$）；$r=7$: $E_7$（$126$）；$r=8$: $E_8$（$240$）。
并且 $E(8)=240$ 与 $\Phi(8)=240$ 相等 —— 这是 $E_8$ 自对偶格的特殊性（$(-1)$-类与根在 $r=8$ 时数目相等）。
*依据*：**`[D]`（古典根系数表，**未联网核对**）+ `[R]`（两张表已证）。**

**(5) 度数界的两个数.** `degree_bounds_of_isMinusOne`：$0\le d\le6$；`abs_degree_le_three_of_isRoot`：$|d|\le3$。
抽样：$r=3$（$A_2+A_1$）：$(-1)$-类有 $E_1,E_2,E_3$（$d=0$ 三个）+ $H-E_1-E_2$ 等（$d=1$ 三个）$=6$ ✓（$d\le6$ 远未取到等号）；
根有 $E_1-E_2, E_2-E_1$（$d=0$）+ $E_i-E_j$（$i\ne j$，$d=0$，共 $6$ 个）+ $H-E_1-E_2-E_3$（$d=1$，两个：$\pm$）$=8$ ✓（$|d|\le3$ 未取到等号）。
**在 $r=8$ 时 $E_8$ 的 240 个根全部满足 $|d|\le3$** —— 界是锐的。

**(6) 与 §7（数值 Torelli）和 `weierstrassResidual4` 的接口.** 
仓库的 $\mathbb{Z}^2$ Snapper–Kleiman 格（`weierstrassCurvePairing`，Gram $\begin{pmatrix}1&-3\\0&1\end{pmatrix}$，$\det=1$）
与 $I_{1,r}$ 的关系：前者是**三维** $X_{f,g}$ 的数值类格（秩 2 的无条件部分），后者是**二维** $B_r$ 的 $\operatorname{NS}$ 格（秩 $1+r$）。
**两者未统一**（`FutureWork.md:110` 明写「`Z^2`（Residual4）is not unified with `Z^3`（Residual3）」；`sync-notes.md:332` 把「$\ZZ^2$ 与 $\ZZ^3$ 的统一」列为仍未做）。
本节的 (f) 与 §7 的 (E)（数值 Torelli）**不是**同一件事：前者是曲面格，后者是三重的数值格。**不要合并申报。**

**(7) del Pezzo 侧的体积/次数对齐（交叉核对）.** `DelPezzoFamily.anticanonicalDeg = 9 - r`
（`anticanonicalDeg_eq_nine_sub_index`，**已核**）与 `dpAntiK_self : dpForm r (dpAntiK r) (dpAntiK r) = 9 - r` **逐字同值**。
抽样 $r=1..8$：$8,7,6,5,4,3,2,1$；仓库侧还有 `delPezzo_lattice_degree_eight`、`delPezzo_lattice_alignment_six`（据 `sec3.tex:171`），
以及 $r=6$ 时 $27=6+15+6$ 的分解（`minusOneFinset_six_decomp`）与向量和 $\sum_{E(6)}v=-9K_6$（`sum_minusOneFinset_six`）。
验算 $27=6+15+6$：$E_6$ 的 27 条 $(-1)$-曲线按度数分 $6$（$d=0$ 的 $E_i$）$+15$（$d=1$ 的 $H-E_i-E_j$，$\binom{6}{2}=15$）$+6$（$d=2$ 的 $2H-\sum_{j\ne i}E_j$，$6$ 个）$=27$ ✓ **这是个很好的自检**。

## ⑤ 三行 open / 假 声明

1. **哪一句是「假」的**：**没有**假命题 —— 但两句**归属句**必须纠正：
   (a)「$I_{1,r}=\operatorname{NS}(\operatorname{Bl}_r\mathbb{P}^2)$ 已是本仓定理」是**假的**：本仓有的是**格算术**（81 条声明），
   `sec3.tex:171` 与 `sec7.tex` L99 的「仍未做」句与 `sync-notes.md:332` 都明写「几何实例化未做」；
   (b)「`weierstrassShiodaTatePairing` 证了 Shioda–Tate 公式」是**假的**：它是**格模型**（额外类按定义正交），
   `FutureWork.md:46` 明写本仓「**no Mordell-Weil … or Neron-Severi finite-generation statement is proved anywhere**」。
2. **哪一句确实 open**：`Bl_r ℙ²` 的方案层（$r\ge2$；$r=1$ 的卡层已做、粘合未组装，且 #100/#107 两个分支**未合并**）；
   曲面相交理论；$\operatorname{Pic}(\mathbb{P}^2_k)$ 的满射；(c) 的 Castelnuovo 判据；$\rho=2+\sum(m_v-1)+\operatorname{rank}MW$；
   $\operatorname{NS}$ 与 $\operatorname{MW}$ 的有限生成。
3. **不要夸大**：本项**建议不立项** —— 格侧已做到饱和（两张表、闭式、度数界、穷尽性全部已证），几何侧要「曲面相交 + 吹起」＝**月级以上**且 Mathlib 无基座；
   论文侧**一句话**（把 `sec3.tex:171` 的「仍未做」句与 `sec7.tex` L99 的清单对齐）就够了，**不需要**新 Lean 工作。

---

# §4 `Pic(X_{f,g}) →⁺ ℤ²` 的**收缩**（`weierstrassPicHom` 的 retraction）

> 封存项来源：`FutureWork.md:85,95,166,174`（「**surjectivity of `weierstrassPicHom`（`Pic(X) = ℤ²` for very general `f, g`）**」仍未做）；
> `WeierstrassCY3DemarkingResidual5.lean:875` 的 `residual5_hA'_of_pic_retraction` 的**唯一缺口就是收缩 `r`**
> （`FutureWork.md:111` 末句：「the numerical classes of a genuine `(π', σ')` still need the retraction `Pic(X_{f,g}) →+ ℤ²`（isolated …）」）；
> `sec6.tex:127`（诚实边界其一：「就需要真 $\operatorname{Pic}(X_{f,g})\to^{+}\mathbb{Z}^2$ 的满射」）；`sync-notes.md:332`。
> 基础报告：`t4-proofs/01-pic-surjectivity.md`（339 行）。
> **本项最重要的结论是「账本里的那句话必须改」**：`(S-surj)`（满射）在仓库量词下**为假**；仓库真正消费的是 `(S-split)`（收缩），而它**可无条件构造**。

## ① 条件命题

### 三个候选陈述（必须精确区分 —— 这是本项的全部关键）

记 $X=\texttt{weierstrassCY3}\;k\;hf\;hg$、$\iota:=\texttt{weierstrassPicHom}\;k\;hf\;hg:\mathbb{Z}\times\mathbb{Z}\to^{+}\operatorname{Pic}(X)$
（`WeierstrassLineBundles.lean:1406`，`def`，**已核**，PR #97），$(d,n)\mapsto[\mathcal{O}_X(d\sigma+nH)]$。

| 代号 | 陈述 | 状态 |
|---|---|---|
| **(S-surj)** | $\forall p\in\operatorname{Pic}(X),\ \exists q\in\mathbb{Z}\times\mathbb{Z},\ \iota\,q=p$（等价 `Function.Surjective ι`） | **假**（仓库量词下，见 §4 的否证命题） |
| **(S-iso)** | $\exists\,e:(\mathbb{Z}\times\mathbb{Z})\simeq^{+}\operatorname{Pic}(X),\ \forall q,\ e\,q=\iota\,q$（即 $\operatorname{Pic}(X)\cong\mathbb{Z}^2$） | **假**（同上；仅在 $k=\mathbb{C}$、very general、先解消的光滑模型上**期望**为真） |
| **(S-split)** | $\exists\,r:\operatorname{Pic}(X)\to^{+}\mathbb{Z}\times\mathbb{Z},\ \forall q\in\mathbb{Z}\times\mathbb{Z},\ r(\iota\,q)=q$ | **真且可无条件构造**（本节主定理；尚未形式化） |

逻辑关系：`(S-iso)` $\iff$ `(S-surj)` + 单射（**单射是 `[R]`，无条件**） $\Longrightarrow$ `(S-split)`；
反过来 `(S-split)` 只说 $\operatorname{im}\iota$ 是 $\operatorname{Pic}(X)$ 的**直和项**：$\operatorname{Pic}(X)\cong\mathbb{Z}^2\oplus\ker r$，
**完全不需要 $\ker r=0$**。

### 主条件命题（中文）

> **命题 T4-Pic-split（收缩存在，条件形）.**
> 设 $k$ 为域（**含特征 2、3**），$f\in k[x_0,x_1,x_2]$ 齐次 12 次、$g$ 齐次 18 次（**不**假设 $\Delta\ne0$、**不**假设光滑、**不**假设 $k$ 代数闭）。
> 设 **(H1)–(H7)** 成立。则存在群同态
> $$r:\operatorname{Pic}\bigl(X_{f,g}\bigr)\longrightarrow^{+}\mathbb{Z}\times\mathbb{Z}$$
> 使 $\forall q\in\mathbb{Z}\times\mathbb{Z}$：$r\bigl(\iota\,q\bigr)=q$。
> **显式构造**：取 $k$-点 $b:\operatorname{Spec}k\to\mathbb{P}^2_k$，令 $F:=X\times_{\mathbb{P}^2_k}\operatorname{Spec}k$（纤维概形，$\iota_F:F\to X$ 为投影）；
> 取坐标直线 $\iota_\ell:\mathbb{P}^1_k\to\mathbb{P}^2_k$ 并令 $\ell:=\sigma\circ\iota_\ell\subset X$。定义两条整数泛函
> $$\varphi_F:=\deg_F\circ\operatorname{pullbackClass}\iota_F:\ \operatorname{Pic}(X)\to^{+}\mathbb{Z},\qquad
> \varphi_\ell:=\deg_{\mathbb{P}^1}\circ\operatorname{pullbackClass}\iota_\ell:\ \operatorname{Pic}(X)\to^{+}\mathbb{Z},$$
> $$r(P):=\bigl(\varphi_F(P),\ \varphi_\ell(P)+3\,\varphi_F(P)\bigr).$$
> 则 $r\circ\iota=\mathrm{id}$。并且 **$r$ 恰是 PR #94 的 Snapper–Kleiman 数值类映射**
> $\operatorname{Pic}(X)\to N^1(X)=\mathbb{Z}\times\mathbb{Z}$：$r(D)=(I(D,F),\,I(D,\ell)+3I(D,F))=(D_1,D_2)$。

### 否证命题（中文）

> **引理 T4-Pic-false（`(S-surj)` 为假，反例落在论文自己的源类 $\mathfrak{F}_{\mathrm{ell}}$ 内）.**
> 取 $k=\mathbb{C}$，$q\in H^0(\mathbb{P}^2,\mathcal{O}(6))$ 无重因子（每个高度 1 素点 $P$ 上 $\operatorname{ord}_P q\in\{0,1\}$），$c\ne0$，
> 令 $f:=0$、$g:=c\,q^3$。则：
> * $f\in H^0(\mathcal{O}(12))$、$g\in H^0(\mathcal{O}(18))$、$\Delta=4f^3+27g^2=27c^2q^6\not\equiv 0$；
> * $\operatorname{ord}_P f=\infty\ge4$、$\operatorname{ord}_P g=3\operatorname{ord}_P q\le3<6$ ⟹ **$(4,6)$-极小性成立**（论文 §1 的源类 $\mathfrak{F}_{\mathrm{ell}}$ 允许它）；
> * 每根 $q(b)\ne0$ 的纤维 $y^2=x^3+c\,q(b)^3$ 都同构于**常曲线** $E_0:y^2=x^3+c$（代换 $x\mapsto q(b)^2x$, $y\mapsto q(b)^3y$），即**等纤维平凡**；
> * $E_0(\mathbb{C})$ 的每个点（如三个二阶点 $x_0^3=-c$）给截面 $P_{x_0}:b\mapsto[z:x:y]=[1:x_0q(b):0]$；
> * $[\mathcal{O}_X(P_{x_0})]-[\mathcal{O}_X(\sigma)]\in\ker r$ **非零**，故 **$\operatorname{rank}\operatorname{Pic}(X)\ge3$**、$\operatorname{Pic}(X)\not\cong\mathbb{Z}^2$。
> **因此 `(S-surj)` 作为 $\forall k\,[\mathrm{Field}\,k]\,{f\ g}$ 的全称陈述是确定地错的；只有带上 `very general` 与 $k=\mathbb{C}$（且指解消后的光滑模型）才是 open。**

### Conditional statements (English)

> **Proposition T4-Pic-split (conditional form).** Let $k$ be a field (characteristic $2$ and $3$ allowed),
> $f\in k[x_0,x_1,x_2]_{12}$, $g\in k[x_0,x_1,x_2]_{18}$; no smoothness, no $\Delta\ne0$, no algebraic closedness assumed.
> **Assume (H1)–(H7). Then** there is an `AddMonoidHom`
> $r:\operatorname{Pic}(X_{f,g})\to^{+}\mathbb{Z}\times\mathbb{Z}$ with $r\circ\texttt{weierstrassPicHom}=\mathrm{id}$,
> given explicitly by $r(P)=(\deg_F(P|_F),\ \deg_{\mathbb{P}^1}(P|_\ell)+3\deg_F(P|_F))$ where $F=\pi^{-1}(b)$ is a fibre
> and $\ell\subset\sigma\cong\mathbb{P}^2_k$ a line. This $r$ is exactly the Snapper–Kleiman numerical class map
> $\operatorname{Pic}(X)\to N^1(X)$ of PR #94.
>
> **Lemma T4-Pic-false.** `(S-surj)` is **false** under the repo's quantifiers: for $k=\mathbb{C}$, $f=0$, $g=cq^3$ with $q$ a reduced sextic,
> the pair satisfies $(4,6)$-minimality and $\Delta\not\equiv0$ (so it lies in the paper's own source class $\mathfrak{F}_{\mathrm{ell}}$),
> yet the family is isotrivial with fibre $E_0:y^2=x^3+c$ and $\operatorname{rank}\operatorname{Pic}(X)\ge3$.
> Under $k=\mathbb{C}$, very general $(f,g)$, on the resolved smooth model, `(S-surj)` is **expected** to hold
> with $h^{1,1}=2$, $h^{2,1}=272$, $\chi=-540$ — but is **not** a repo theorem.

### 结论强度

**(S-split) 命题 = C3**（最接近无条件：**无** Hodge / MMP / 曲面相交依赖；唯一硬假设是纤维概形化 + 纤维真性 + 曲线次数机器，
后者的乘积公式在 Aglib 里**已是定理**且保留奇异曲线与任意域）。
**(S-surj) 的否证 = 无条件**（反例是显式的、可手算的：④(1) 全算）。
**`(S-surj)` 在 very general 处的**期望**作为条件命题 = C1**（依赖 Noether–Lefschetz / monodromy）。

## ② 假设清单 (H1)…(H7)

**(H1) 纤维概形.** 存在纤维概形 $F=X\times_{\mathbb{P}^2_k}\operatorname{Spec}k$（或 $\pi$ 沿 $b$ 的 base change），
以及 $\iota_F:F\to X$ 与同构 $F\cong\operatorname{Spec}k[x,y]/(y^2-x^3-f_i(b)x-g_i(b))$（仿射卡上）。
*English:* the fibre exists **as a scheme** (base change along $b$), with its affine-chart equation.
* 仓库对应：**只有集合层** —— 纤维只以集合 $\pi^{-1}\{p\}$ 出现（`WeierstrassCY3DemarkingResidual2.lean:517` 起的 `weierstrassIsCurveX`，据报告 01 §2 表末行）；
  **没有** $X\times_{\mathbb{P}^2}\operatorname{Spec}\kappa(b)$、**没有** `topologicalKrullDim (fibre) = 1`、**没有**纤维的 `IsProper`。
  已有的可复用件：卡级纤维方程 `weierstrassChartPoly`（`WeierstrassSchemeDemarkingModel.lean:3792`）、
  `weierstrassChartPoly_two` 与 `weierstrassChartPoly_two_eval4`（`WeierstrassFibreIrreducible.lean`）、
  `weierstrassAffineFibreScheme_isIntegral`（**`WeierstrassFibreIrreducible.lean:215`，已核**）、
  `weierstrassAffineFibreRing_isDomain`。
* 若缺 → 形式化代价：**（a）纤维概形 + 卡方程同构 ≈ 3–6 天**（Mathlib 有 `AlgebraicGeometry.Pullbacks`/`Fiber.lean`），**工程缺口，低风险**。

**(H2) 纤维的真性.** `IsProper (F → Spec k)`（等价地 `IsProper π`）。
*English:* the fibre (equivalently $\pi$) is proper over $k$.
* 仓库对应：**无**（`weierstrassIncl_isClosedImmersion` 不够；需要 `bundleProj` 真 + 闭浸入真的合成 —— 与 §1 (H1) **同一个**缺口，附录 A 的 **A2**）。
* 仓库里已有先例：`shortCurveScheme_isProper`（`WeierstrassProjective.lean:125`，原生射影 Weierstrass 模型的真性，据报告 01 §2 表）、
  `projSpaceOver_isProper`、`projSpacePullback_isProper`（`Rules/WeierstrassFamilySlcAndLiteralA3.lean:119–146`）。
* 若缺 → 形式化代价：**3–5 天**（在 §1 的 `bundleScheme ≅ 相对 Proj` 桥之后）；**若只到纤维自身的真性**，可由「`bundleScheme` 沿 $\mathbb{P}^2\to\operatorname{Spec}k$ 的真性 + 闭浸入」合成，但 `bundleScheme` 的真性同样没有现成的。
* **这是本项最贵的一格**（据报告 01 §6.1 表 (b)）。

**(H3) 纤维的维数.** `topologicalKrullDim F = 1`。
*English:* the fibre has Krull dimension $1$.
* 仓库对应：**无**。可复用：`smoothClosedPointDimension` / `smoothFieldDimension` 等（Aglib `Curves/SmoothGeometry/Dimension.lean`，据报告 01 §2.1(4)）。
* 若缺 → 形式化代价：**1–2 天**（Aglib 有生产者，只需实例化）。**低风险**。

**(H4) 纤维的整性与 Noether 性.** `IsIntegral F`、`IsNoetherian F`。
*English:* the fibre is integral and Noetherian.
* 仓库对应：**卡层有** —— `weierstrassAffineFibreRing_isDomain`（**任意特征、任意支**）、
  `weierstrassAffineFibreScheme_isIntegral`（`WeierstrassFibreIrreducible.lean:215`，**已核**）、`weierstrass_fibreIntegralAt`（据报告 02 §2.1）。
  **概形层无**（「所有卡都整且粘合」刷成「$F$ 是整概形」要自己写）。
* 若缺 → 形式化代价：**3–5 天**（卡覆盖 + 整性的局部到整体）。

**(H5) 曲线次数机器.** 对任意域 $k$ 上的真、整、维数 1 的 $k$-概形 $C$，存在群同态
$\deg_C:\operatorname{Pic}(C)\to^{+}\mathbb{Z}$，满足 (i) $\deg_C\mathcal{O}_C=0$；(ii) $\deg_C\mathcal{O}_C(p)=[\kappa(p):k]$ 对闭点 $p$；
(iii) 对 $k$-有理点 $p$：$\deg_C\mathcal{O}_C(p)=1$。
*English:* the curve-degree homomorphism on proper integral $1$-dimensional $k$-schemes.
* 仓库对应：**Aglib 全有且（已核）无遗留条件输入** ——
  `Curves/Picard/Degree.lean`（`weight`、`degDiv : Divisor →+ ℤ`、`divisorClassDegree (hprod : PrincipalProductFormula)`、`principalProductFormula_of_proper`）、
  `Curves/Picard/Degree/ProperCurveProductFormula.lean:39`（**`properCurveProductFormula` 是定理**，注释明写「Singular curves, arbitrary fields, residue weights and the original order definition are retained」）、
  `Curves/LineBundleDegree.lean:62`（`curveDegree : PicardGroup X.left →+ ℤ`）、
  `Curves/Picard/PointDegree.lean:40`（`curveDegree_positiveLineBundle` 即 $\deg\mathcal{O}(p)=1$）、
  `Curves/SmoothGeometry/{Normality,Regularity,Dimension,Components}.lean`（`curveDegree` 的 5 个几何族输入各有**已证生产者**：
  `smoothFieldNormality`、`smoothFieldRegularity`、`smoothClosedPointDimension`、`smoothFieldDimension`、`normalComponentsOpen`）。
  **仓库侧只差 import**：目前全仓唯一的 Aglib `Curves` import 是 `Curves/RiemannRoch/EulerCharacteristic.lean`（被某个 `Intersection.lean` 引用）。
* 若缺 → 形式化代价：**只是 import + 实例化，2–5 天**。**报告 01 §6.1 明确记「次数同态不是风险（已核）」。**
* **这是本项从 C2 升到 C3 的那一条**。

**(H6) $\ell$ 是闭浸入 + $\sigma$ 是闭浸入.** $\iota_\ell:\mathbb{P}^1_k\to\mathbb{P}^2_k$ 是坐标直线（闭浸入）、$\sigma$ 是闭浸入（截面）、
$\ell:=\sigma\circ\iota_\ell$ 给出 $\ell\cong\mathbb{P}^1_k$。
*English:* $\ell$ and $\sigma$ are closed immersions, giving $\ell\cong\mathbb{P}^1_k$.
* 仓库对应：**`σ ≫ π = id` 有**（`weierstrassSigmaP2_comp_piP2`，`WeierstrassSchemeDemarkingModel.lean:4199`，**已核**），
  但「$\sigma$ 是闭浸入」与「$\mathbb{P}^1_k\to\mathbb{P}^2_k$ 是闭浸入」**都没有**（仓库只说 $\sigma\circ\pi=\mathrm{id}$）。
  可用的：`pullbackClass_comp`（Aglib `Modules/Invertible/Pullback.lean`）。
* 若缺 → 形式化代价：**1–2 天**（「有左逆 ⟹ 单 ⟹ 闭浸入」这类，需 `IsSeparated` + `Mono`）。

**(H7) 两个限制求值.** (i) $\mathcal{O}_X(H)|_F\cong\mathcal{O}_F$；
(ii) $\mathcal{O}_X(\sigma)|_F\cong\mathcal{O}_F(\sigma(b))$，其中 $\sigma(b)=[0:1:0]$ 是 $F$ 的 $k$-有理**光滑**点；
(iii) $\deg_{\mathbb{P}^1}(\texttt{twistClassHom}\ k\ (\text{Fin }2)\ m)=m$。
*English:* the two restrictions evaluate to $0$ and $1$ respectively.
* 仓库对应：**(iii) 待实例化**（Aglib `curveDegree_positiveLineBundle`）；
  **(ii) 待写一条小引理**（「Cartier 除子的限制」—— 仓库的 `weierstrassSigmaCocycle` 已把 $\sigma$ 的局部方程 $u_i=x/y$ 算到卡级，可复用）；
  **(i) 由「常值映射的拉回平凡」+= 三步**（`pullbackClass_comp` + (H5)(i)）；
  **$\sigma(b)$ 光滑是 3 行代数**：$W=y^2z-x^3-fxz^2-gz^3$ 在 $[0:1:0]$ 处 $\partial W/\partial z = y^2 = 1\ne0$（**与特征无关**，这就是为什么本项对特征 2、3 无影响）。
* 若缺 → 形式化代价：**3–5 天**。

**假设条数 = 7**（(H1)–(H7)）。

## ③ 逐步证明

编号 1..14。**Part I（1–6）= `(S-split)` 的构造**；**Part II（7–10）= 为什么 `(S-split)` 就是论文要的数值类**；
**Part III（11–14）= `(S-surj)` 为什么为假（三条标准路线逐条检查 + 反例）**。

### Part I：构造 $r$

**Step 1（选纤维曲线 $F$）.** 取 $k$-点 $b:\operatorname{Spec}k\to\mathbb{P}^2_k$（如 $[1:0:0]$；仓库的 `p2Glue`/`weierstrassBasePt` 机制给 $k$-点）；
由 (H1) 令 $F:=X\times_{\mathbb{P}^2_k}\operatorname{Spec}k$，$\iota_F:F\to X$ 为投影。$F$ 是 $k$ 上的（可能奇异、但**整**的）算术亏格 1 曲线：
仿射卡上正是 $\operatorname{Spec}k[x,y]/(y^2-x^3-f_i(b)x-g_i(b))$。
*依据*：**`[H]`(H1)(H4) + `[R]`（`weierstrassChartPoly`/`weierstrassChartPoly_two_eval4`，`weierstrassAffineFibreScheme_isIntegral`，已核）**。

**Step 2（选直线 $\ell\subset\sigma\cong\mathbb{P}^2$）.** 取坐标直线 $\iota_\ell:\mathbb{P}^1_k\to\mathbb{P}^2_k$（如 $x_1=0$），令 $\ell:=\sigma\circ\iota_\ell$。
由 (H6)，$\ell\cong\mathbb{P}^1_k$ 是 $X$ 里的 $k$-有理曲线，且 $\ell^*\circ\sigma^*=(\sigma\circ\iota_\ell)^*$。
*依据*：**`[H]`(H6) + `[R]`（`weierstrassSigmaP2_comp_piP2`）+ `[D]`（`pullbackClass_comp`）**。

**Step 3（次数同态）.** 由 (H5)，对 $F$（整、真、1 维）与 $\ell\cong\mathbb{P}^1_k$（光滑）分别有 $\deg_F,\deg_{\mathbb{P}^1}:\operatorname{Pic}\to^{+}\mathbb{Z}$。
*依据*：**`[H]`(H5)**。**这条是 Aglib 的定理，不是假设** —— 但把它**接进本仓**要 import（见 (H5)）。

**Step 4（两条泛函）.** 定义
$$\varphi_F:=\deg_F\circ\operatorname{pullbackClass}\iota_F,\qquad \varphi_\ell:=\deg_{\mathbb{P}^1}\circ\operatorname{pullbackClass}\iota_\ell .$$
两者都是群同态（复合两个 `AddMonoidHom`；`pullbackClass` 的加法性用 Aglib 的 `pullbackClass_add`，`Modules/Invertible/PullbackTensor/Properties.lean:58`），
且拉回可逆层仍可逆（`pullback_locallyRankOne`，Aglib `Pullback.lean:68` 起）。
*依据*：**`[D]`（纯组装；）**。**无缺口**（但要 $\deg$ 的两份实例）。

**Step 5（在 $\iota$ 的像上求值）.** 对 $q=(d,n)$：
$$\varphi_F(\iota(d,n))=\deg_F\bigl(\mathcal{O}_X(d\sigma+nH)|_F\bigr)=d\cdot\deg_F(\mathcal{O}_X(\sigma)|_F)+n\cdot\deg_F(\mathcal{O}_X(H)|_F)$$
（用 $\iota$、`pullbackClass`、$\varphi_F$ 三者都是同态）。
* $\mathcal{O}_X(H)|_F=(\pi\circ\iota_F)^*\mathcal{O}_{\mathbb{P}^2}(1)=(b\ \text{常值映射})^*\mathcal{O}_{\mathbb{P}^2}(1)\cong\mathcal{O}_F$
  （`pullbackClass_comp` + (H5)(i)）⟹ **$\deg_F=0$**；
* $\mathcal{O}_X(\sigma)|_F\cong\mathcal{O}_F(\sigma(b))$（(H7)(ii)：$\sigma$ 是 Cartier 除子，$F\not\subset\sigma$ 因 $\sigma$ 覆盖基，限制仍是 Cartier 除子；
  $\sigma(b)=[0:1:0]$ 是 $F$ 的 $k$-有理点且**恒为光滑点**）⟹ **$\deg_F=1$**（(H5)(ii)(iii)）。
故 $\varphi_F(\iota(d,n))=d\cdot1+n\cdot0=\mathbf{d}$。

同理
$$\varphi_\ell(\iota(d,n))=\deg_{\mathbb{P}^1}\bigl(\mathcal{O}_X(d\sigma+nH)|_\ell\bigr)
=\deg_{\mathbb{P}^1}\bigl((\sigma\circ\iota_\ell)^*\mathcal{O}_X(d\sigma+nH)\bigr)
=\deg_{\mathbb{P}^1}\bigl(\iota_\ell^*\mathcal{O}_{\mathbb{P}^2}(n-3d)\bigr)=n-3d,$$
其中第二步用了 PR #97 的**精确**等式 `weierstrassSigmaP2_pullback_picHom`
（`WeierstrassLineBundles.lean:1751`，**已核**：$\sigma^*\mathcal{O}_X(d\sigma+nH)=\mathcal{O}_{\mathbb{P}^2}(n-3d)$，**不是**仅数值同调），
第三步用 $\mathcal{O}_{\mathbb{P}^2}(m)|_\ell=\mathcal{O}_{\mathbb{P}^1}(m)$ 与 (H7)(iii)。
于是
$$r(\iota(d,n))=\bigl(d,\ (n-3d)+3d\bigr)=(d,n).\qquad\blacksquare$$
*依据*：**`[D]` + `[R]`（`weierstrassSigmaP2_pullback_picHom`）+ `[H]`(H5)(H7)**。

**Step 6（把 $r$ 的良定义性与单射性分清）.** $r$ 只依赖 $\iota$ 的像上的值（Step 5）；$r$ 在整个 $\operatorname{Pic}(X)$ 上有定义（Steps 3–4），
**不需要**知道 $\operatorname{Pic}(X)$ 的秩，也不需要 `(S-surj)`。$\ker r$ 就是「数值平凡类」。
*依据*：**`[D]`**。（这条是本节最关键的逻辑点：把「需要满射」误读成「需要收缩」会让一个可闭合的条目挂在一条不可闭合的条目上。）

### Part II：为什么 $r$ 就是论文要的「数值类」

**Step 7（与 PR #94 的配对对上）.** `weierstrassCurvePairing`（`WeierstrassSnapperNS.lean:622`，**已核**，PR #94）
的 `weierstrassCurvePairing_apply` 给 $I(D,F)=D_1$（$F=(1,0)=H^2$，纤维类）、$I(D,\ell)=D_2-3D_1$（$\ell=(0,1)$，$\sigma\cong\mathbb{P}^2$ 里的直线）。
*依据*：**`[R]`**。

**Step 8（两条泛函 = 两个交数）.** $\varphi_F(D)=D\cdot F=D_1$、$\varphi_\ell(D)=D\cdot\ell=D_2-3D_1$（Steps 4–5 的定义 + Step 7 的配对）。
于是
$$r(D)=\bigl(D\cdot F,\ (D\cdot\ell)+3(D\cdot F)\bigr)=(D_1,D_2),$$
**即 $r$ 恰是仓库 $\mathbb{Z}^2$ 模型里的数值类映射 $\operatorname{Pic}(X)\to N^1(X)$**
（$N^1(X)$ 在仓库里就实现为 $\mathbb{Z}\times\mathbb{Z}$，配对酉模：`weierstrassCurvePairing_det`，`:663`）。
*依据*：**`[D]` + `[R]`**。

**Step 9（馈给 `residual5_hA'_of_pic_retraction`）.** 该定理（`WeierstrassCY3DemarkingResidual5.lean:875`，**已核**，PR #115）的**唯一缺口**就是
`r : PicardGroup X →+ ℤ×ℤ` 与 `hr : ∀ p, r (weierstrassPicHom p) = p` 两个假设；
Step 5 给 `hr`，Steps 3–4 给 `r`。故本项闭合后，`Residual5` 的这条缺口闭合，且**不改动** `Residual4`/`Residual5` 的任何字段（只加不减）。
*依据*：**`[D]` + `[H]`(H1)–(H7)**。

**Step 10（$\ker r$ 的几何位置 —— 与 Hodge 层不矛盾）.** 对光滑纤维 $E_b$：$0\to\operatorname{Pic}^0(E_b)\to\operatorname{Pic}(E_b)\xrightarrow{\deg}\mathbb{Z}\to 0$，
且 $\operatorname{Pic}^0(E_b)\cong E_b(k)$（$k=\mathbb{C}$ 时 $\cong\mathbb{C}/\Lambda$，**不可数、可除、非有限生成**）。
* 这**不是** $\operatorname{Pic}(X)=\mathbb{Z}^2$ 的障碍：在后者假设下 $\operatorname{Pic}(X)\to\operatorname{Pic}(E_b)$ 的像只是 $\mathbb{Z}\cdot[\mathcal{O}_{E_b}(\sigma(b))]$
  （因 $\mathcal{O}_X(H)|_{E_b}\cong\mathcal{O}_{E_b}$ 在核里），$\operatorname{Pic}^0(E_b)$ 那部分**根本不被碰到**。
* 但它**解释** $\ker r$：$P\mapsto[\mathcal{O}_X(P)]-[\mathcal{O}_X(\sigma)]$ 在纤维上限制为 $P(b)-\sigma(b)\in\operatorname{Pic}^0(E_b)$，
  故 $\ker r$ 是「水平 / Mordell–Weil 型」类：$\operatorname{Pic}(X)\cong\mathbb{Z}^2\oplus(\text{MW 型})\oplus(\text{垂直})$。
* **Gotcha（要避免的错论证）**：不能写「因为 $\operatorname{Pic}^0(E_b)\ne0$ 而 $\operatorname{Pic}(X)=\mathbb{Z}^2$，矛盾」。矛盾不存在；上段正是说明为什么不矛盾。
* **另一个 gotcha**：对**光滑** $X$（解消后）与 $k=\mathbb{C}$，$H^1(X,\mathcal{O}_X)=0$（见 §1、§2），指数列给
  $0\to\operatorname{Pic}^0(X)\to\operatorname{Pic}(X)\to\operatorname{NS}(X)\to 0$ 且 $\operatorname{Pic}^0(X)=0$，
  故 $\operatorname{Pic}(X)=\operatorname{NS}(X)$ 是**自由阿贝尔有限秩**（$\operatorname{NS}\subseteq H^2(X,\mathbb{Z})$ 无挠）。
  正确的形象是：**$\operatorname{Pic}(X)$ 离散、自由，但秩可以 $>2$**；$\operatorname{NS}(X)$（解消后）的秩 $=\rho(X)$。
*依据*：**`[D]` + `[H]`（Hodge 层的 `Pic = NS`，附录 A 的 A6）**。

### Part III：`(S-surj)` 为什么为假

**Step 11（反例：等纤维平凡族）.** 取 $k=\mathbb{C}$、$q$ 无重因子六次、$c\ne0$、$f=0$、$g=cq^3$。
则 $f\in H^0(\mathcal{O}(12))$、$g\in H^0(\mathcal{O}(18))$、$\Delta=27c^2q^6\not\equiv0$，
$\operatorname{ord}_P f=\infty\ge4$、$\operatorname{ord}_P g=3\operatorname{ord}_P q\le3<6$ ⟹ $(4,6)$-**极小**成立
（不满足 $\operatorname{ord}f\ge4\wedge\operatorname{ord}g\ge6$）：**这是论文 §1 Definition `def:ws` 里允许的源类成员**。
几何：每个 $q(b)\ne0$ 的纤维 $y^2=x^3+c\,q(b)^3$ 同构于常曲线 $E_0:y^2=x^3+c$（代换 $x\mapsto q(b)^2x$, $y\mapsto q(b)^3y$），即**等纤维平凡**，$X$ 双有理于 $E_0\times\mathbb{P}^2$。
后果：$E_0(\mathbb{C})$ 的每个点（如三个二阶点 $(x_0,0)$，$x_0^3=-c$）都给出 $X\to\mathbb{P}^2$ 的截面
$P_{x_0}:b\mapsto[z:x:y]=[1:x_0q(b):0]$（校验见 ④(1)）。这些截面与 $\sigma$ 不同，且一般地给出独立于 $\sigma,H$ 的除子类：
$[\mathcal{O}_X(P_{x_0})]-[\mathcal{O}_X(\sigma)]\in\ker r$ 非零（其沿纤维的限制是 $\operatorname{Pic}^0(E_b)\cong E_0(\mathbb{C})$ 的非平凡元）。
于是 **$\operatorname{rank}\operatorname{Pic}(X)\ge3$（事实上 $\operatorname{MW}(E_{\mathbb{C}(\mathbb{P}^2)})\supseteq E_0(\mathbb{C})$ 无限），$\operatorname{Pic}(X)\not\cong\mathbb{Z}^2$**。
*依据*：**`[D]`（显式反例，全程手算，见 ④(1)）**。
*诚实标注*：这个反例里 $X$ 沿 $\{q=0\}$ 退化得更厉害（$I_0^*$ 型纤维），$\operatorname{Pic}(X)$ 与解消后的 $\operatorname{Pic}$ 不同；
但无论如何 $\operatorname{Pic}(X)\not\cong\mathbb{Z}^2$。这条反例只需要「$X$ 上存在非平凡的水平除子类」，而这一点由**显式截面**直接给出。

**Step 12（第二条反例机制：强行加一个一般截面）.** 任取 $f\in H^0(\mathcal{O}(12))$、$a\in H^0(\mathcal{O}(6))$、$b_0\in H^0(\mathcal{O}(9))$，令
$g:=b_0^2-a^3-f\cdot a\in H^0(\mathcal{O}(18))$（$b_0^2$、$a^3$、$fa$ 都是 18 次）。
则 $P:b\mapsto[1:a(b):b_0(b)]$ 是 $\pi$ 的截面（校验 $y^2z = b_0^2 = a^3+fa+g$），且 $P\ne\sigma$。
对一般的 $(f,a,b_0)$（即 $(f,g)$ 落在这个子族的一般点，此时 $\Delta\not\equiv0$、$(4,6)$-极小在整个开集上成立），
$P-\sigma$ 在 $\operatorname{MW}(E_{\mathbb{C}(\mathbb{P}^2)})$ 里非挠（在 $\mathbb{P}^2$ 的一般点做特殊化即可见非挠）。
于是 $[\mathcal{O}_X(P)]-[\mathcal{O}_X(\sigma)]\in\operatorname{Pic}(X)$ 非零且落在 $\ker r$ 里 ⟹ $\operatorname{Pic}(X)\supsetneq\mathbb{Z}^2$、$\operatorname{rank}\ge3$。
*依据*：**`[D]`**。*诚实标注*：「$P-\sigma$ 一般非挠」是标准的**特殊化论证**（非平凡性在 $\operatorname{MW}\otimes\mathbb{Q}$ 上由一般点特殊化检测），
但需要 $\operatorname{MW}\otimes\mathbb{Q}\hookrightarrow\operatorname{NS}(X_{\mathrm{res}})\otimes\mathbb{Q}/(\mathbb{Z}\sigma+\mathbb{Z}H)$ 这一 Shioda–Tate 型注入的三维版 —— 属 `[H]`。

**Step 13（三条标准路线的逐条检查 —— 为什么满射走不通）.**

**(i) Lefschetz / (1,1) / 超曲面 Pic.** $X\subset P$ 是 $P=\mathbb{P}_{\mathbb{P}^2}(\mathcal{O}\oplus\mathcal{O}(6)\oplus\mathcal{O}(9))$（光滑 **4 维** fourfold，$\dim P=2+2$）
里类 $3H_P+6\pi^*H_B$ 的**效 Cartier 超曲面**，故 $\dim X=3$；该除子类**丰**（$O_P(1)$ 与 $\pi^*L$ 都全局生成；
且任何曲线 $C\subset X$ 上：$C$ 被 $\pi$ 收缩时 $H_P\cdot C=\deg(\mathcal{O}_P(1)|_C)>0$（$\mathcal{O}_P(1)$ 在纤维 $\mathbb{P}^2$ 上丰），否则 $H_B\cdot C>0$）。
**在 $X$ 光滑的前提下**，复 Lefschetz 超平面定理（$\dim P=4$、$\dim X=3$、$i=2<3$）给 $H^2(P,\mathbb{Z})\cong H^2(X,\mathbb{Z})$，
从而 $\operatorname{NS}(P)\subseteq\operatorname{NS}(X)$（**含**，不是等于）。
问题：$\operatorname{NS}(X)=H^2(X,\mathbb{Z})\cap H^{1,1}(X)$，而 $H^{1,1}(X)\supsetneq H^{1,1}(P)$ 一般成立。
要证 $\operatorname{Pic}(X)\cong\mathbb{Z}^2$ 就必须证**极一般成员 $h^{1,1}(X)=2$** —— 这是 Noether–Lefschetz 型定理
（需要参数空间、可数并的闭 NL 轨迹、Hodge 结构变分），**Mathlib 一条都没有**。
另外 **$X$ 不光滑**（沿 $\Delta=0$ 有 $A_1/A_n$ 型奇点），而 Lefschetz 超平面定理要求光滑；要么先作小解消，要么换成奇点版（混合 Hodge 理论）—— 仓库两者都无。
还有：$\operatorname{Pic}(P)=\mathbb{Z}\cdot H_P\oplus\mathbb{Z}\cdot\pi^*H_B$ 本身在仓库里**也没有**。
*依据*：**`[H]` 经典定理**。标准定理点名：**Lefschetz 超平面定理**（严 Lefschetz 的 $i<\dim$ 版本）、**Lefschetz (1,1)**、**Noether–Lefschetz**（**未联网核对**）。

**(ii) 类群 / Chow.** 一般「$X$ 是超曲面 ⟹ $\operatorname{Cl}(X)=\operatorname{Cl}(P)/\mathbb{Z}[X]$」是**假的**。
反例：$E\times\mathbb{P}^1\subset\mathbb{P}^2\times\mathbb{P}^1$（$E$ 平面三次）有 $\operatorname{Cl}(X)=\mathbb{Z}^2$，
而 $\operatorname{Cl}(\mathbb{P}^2\times\mathbb{P}^1)/\mathbb{Z}[E\times\mathbb{P}^1]=\mathbb{Z}\oplus\mathbb{Z}/3$，秩 $1\ne2$；
三次曲面 $S\subset\mathbb{P}^3$ 有 $\operatorname{Pic}(S)=\mathbb{Z}^7\ne\mathbb{Z}$，而 $\operatorname{Cl}(\mathbb{P}^3)/\mathbb{Z}\cdot3H=\mathbb{Z}/3$，秩 $0\ne7$。
真正的结论（超曲面 $\operatorname{Pic}=\mathbb{Z}$）走的是 **cohomology + Lefschetz**，不是类群序列。
所以我们**不能**用类群捷径拿到 $\operatorname{Pic}(X)=\mathbb{Z}^2$；类群序列只能给出「$\operatorname{Pic}(P)\hookrightarrow\operatorname{Pic}(X)$」这一半。
而且 $X$ 非局部阶乘（$I_1$ 纤维处有三维节点，三维节点的局部类群 $\mathbb{Z}$），$\operatorname{Cl}(X)\supsetneq\operatorname{Pic}(X)$ 有可能，仓库只处理 `Pic`。
*依据*：**`[D]`（两个显式反例）+ `[H]` 经典定理**（**未联网核对**）。

**(iii) 正合列 / 纤维限制 — 唯一行的路.** $\pi^*:\operatorname{Pic}(\mathbb{P}^2)\to\operatorname{Pic}(X)$、$\sigma^*:\operatorname{Pic}(X)\to\operatorname{Pic}(\mathbb{P}^2)$ 给
$\sigma^*\circ\pi^*=\mathrm{id}$（因 $\sigma\gg\pi=\mathrm{id}$，`weierstrassSigmaP2_comp_piP2`），
所以 $\pi^*\operatorname{Pic}(\mathbb{P}^2)$ 是 $\operatorname{Pic}(X)$ 的**直和项**；$\iota$ 的像 $\mathbb{Z}^2$ 正是
$\pi^*\operatorname{Pic}(\mathbb{P}^2)\oplus\mathbb{Z}[\mathcal{O}_X(\sigma)]$ 在 $(\sigma,H)$ 坐标下的形式。
**这条路给出的是分裂，不是满射** —— 这正是 Part I 采用的，也是唯一一条仓库/依赖库里工具齐备的路。
*依据*：**`[R]`（`weierstrassSigmaP2_comp_piP2`）+ `[D]`**。

**Step 14（基域 $k$ 的层面：非代数闭、特征 2/3）.** 
* $k$ 非代数闭时，$\operatorname{Pic}(X_k)\to\operatorname{Pic}(X_{\bar k})^{\mathrm{Gal}}$ 单射、余核落在 $\operatorname{Br}(k)$ 里
  （Hilbert 90 对 $\mathbb{G}_m$ 一般失败），所以 $\operatorname{Pic}(X_k)$ 可能比极大代数闭闭包上的不变部分**更小**，**不会更大**。
  这意味着即使 $\rho(X_{\bar k})=2$，也不能从「$\bar k$ 上成立」推出「$k$ 上 `(S-surj)`」；
  反过来「$k$ 上满射 ⟹ $\bar k$ 上满射」倒是大致成立。**所以 `(S-surj)` 的可能性随 $k$ 变小而变差。**
* 特征 2、3 时 Weierstrass 方程 $y^2z=x^3+fxz^2+gz^3$（仓库就写成这个标准形式）的偏导退化：
  $p=2$ 时 $\partial W/\partial y=2yz=0$，$p=3$ 时 $\partial W/\partial x=-3x^2-fz^2=-fz^2$；
  $\Delta=4f^3+27g^2$ 在 $p=2$ 退化成 $g^2$、$p=3$ 退化成 $f^3$，奇点类型完全不同。
  **对 Part I 的构造无影响**：唯一用到的非退化性是 $\sigma(b)=[0:1:0]$ 处 $\partial W/\partial z=y^2=1\ne0$，**与特征无关**。
* **奇异纤维不影响 Steps 1–5**：$\deg$ 只需 $F$ 整、真、1 维（Aglib 的 `degDiv`/`divisorClassDegree` 路线），不需要光滑；$\sigma(b)$ 恒光滑。
*依据*：**`[H]` 经典定理（Galois 下降 / $\operatorname{Br}(k)$）+ `[D]`**（**未联网核对**）。

## ④ 数值 / 一致性核对（把算术写出来）

**(1) 反例的逐步验算（Step 11）.** 
* $\Delta=4f^3+27g^2 = 4\cdot0 + 27 c^2 q^6 = 27c^2q^6\not\equiv0$（$q\not\equiv0$、$c\ne0$）。
* $(4,6)$-极小：$f=0$ ⟹ $\operatorname{ord}_P f=\infty$（满足 $\ge4$）；但 $\operatorname{ord}_P g = 3\operatorname{ord}_P q \le 3\cdot1 = 3 < 6$（$q$ 无重因子）⟹ 不满足 $\operatorname{ord}_Pg\ge6$ ⟹ 极小性成立 ✓。
* 等纤维平凡（**这里对报告 01 §4.1 的措辞做一处小更正**）。纤维是 $y^2=x^3+c\,q(b)^3$。
  取 $u\in\mathbb{C}^\times$ 使 $u^2=q(b)$（$k=\mathbb{C}$ 代数闭，$q(b)$ 次根总存在），
  在标准 Weierstrass 缩放 $(x,y)\mapsto(u^2x,u^3y)$ 下代入 $x=u^2x'$、$y=u^3y'$：
  $$u^6y'^2 = u^6x'^3 + c\,q(b)^3 \;\Longrightarrow\; q(b)^3y'^2 = q(b)^3x'^3 + c\,q(b)^3 \;\Longrightarrow\; y'^2 = x'^3 + c,$$
  即**每根 $q(b)\ne 0$ 的纤维 $\cong E_0:y^2=x^3+c$**（与 $b$ 无关）。
  > **措辞更正**：报告 01 §4.1 写「代换 $x\mapsto q(b)^2x$, $y\mapsto q(b)^3y$」——按 $(x,y)\mapsto(u^2x,u^3y)$ 的字面读法（$u=q(b)$）会给出
  > $y'^2=x'^3+c\,q(b)^9$，**不是** $E_0$。正确的缩放参数是 $u^2=q(b)$（即 $u=q(b)^{1/2}$），给出 $u^6=q(b)^3$，
  > 三项同时被 $q(b)^3$ 整除而约掉。结论（等纤维平凡、纤维 $\cong E_0$）不变，只是缩放的指数要写对。见附录 C。
* 截面 $P_{x_0}$ 的校验：$[z:x:y]=[1:x_0q(b):0]$ ⟹ $y^2z = 0^2\cdot1 = 0$；
  $x^3+fxz^2+gz^3 = x_0^3q^3 + 0 + cq^3 = (x_0^3+c)q^3 = 0$ ⟺ **$x_0^3=-c$** ✓（$\mathbb{C}$ 上恰有 3 个解）。
* 独立类：$[\mathcal{O}_X(P_{x_0})]-[\mathcal{O}_X(\sigma)]\in\ker r$。检验它落在 $\ker r$：$P_{x_0}$ 与 $\sigma$ 都是截面，
  各与每根纤维交 $1$ 点 ⟹ $\varphi_F$ 之差 $=1-1=0$。而 $\varphi_\ell$ 之差在 $\ell$ 上取 $P_{x_0}\cap\ell$ 与 $\sigma\cap\ell$ 之差：
  $P_{x_0}|_\ell = [1:x_0q(b):0]$ 在 $\ell=\{x_1=0\}$ 时需 $x_0q(b)=0$，一般 $q\ne0$（$b$ 取在 $q\ne0$ 上）；
  故 $\varphi_\ell$ 之差为 $0$ ⟹ 确实在 $\ker r$（而非在像 $\mathbb{Z}^2$ 里）。**反例自洽** ✓。

**(2) Step 12 的校验.** $g = b_0^2-a^3-fa$ 齐次 18 次：$b_0^2$ 次 $18$ ✓、$a^3$ 次 $18$ ✓、$fa$ 次 $12+6=18$ ✓。
截面 $P:b\mapsto[1:a(b):b_0(b)]$：$y^2z = b_0^2\cdot1 = b_0^2$；$x^3+fxz^2+gz^3 = a^3+fa+g = a^3+fa+(b_0^2-a^3-fa) = b_0^2$ ✓ **逐字恒等**。

**(3) 两条泛函的求值（Step 5）.** 
$$\varphi_F(\iota(d,n))=d,\qquad \varphi_\ell(\iota(d,n))=n-3d,\qquad r(\iota(d,n))=\bigl(d,(n-3d)+3d\bigr)=(d,n).$$
抽样：$(d,n)=(1,0)$（即 $\sigma$）：$\varphi_F=1$、$\varphi_\ell=-3$ ⟹ $r=(1,0)$ ✓；
$(0,1)$（即 $H$）：$\varphi_F=0$、$\varphi_\ell=1$ ⟹ $r=(0,1)$ ✓；
$(2,1)$：$\varphi_F=2$、$\varphi_\ell=1-6=-5$ ⟹ $r=(2,-5+6)=(2,1)$ ✓。
与 §1 ④(5) 的三重交数一致：$\sigma^3=9$、$\sigma^2H=-3$、$\sigma H^2=1$、$H^3=0$。

**(4) 与 `weierstrassCurvePairing` 的 Gram 矩阵一致.** 
Gram $\begin{pmatrix}1&-3\\0&1\end{pmatrix}$，即 $I(u,v)=u_1v_1+(u_2-3u_1)v_2$。
* $I((1,0),(1,0))=1\cdot1+(0-3)\cdot0=1$ ✓（$\sigma\cdot F=1$）；
* $I((1,0),(0,1))=1\cdot0+(0-3)\cdot1=-3$ ✓（$\sigma\cdot\ell=-3$）；
* $I((0,1),(1,0))=0\cdot1+(1-0)\cdot0=0$ ✓；
* $I((0,1),(0,1))=0+(1-0)\cdot1=1$ ✓；$\det = 1\cdot1-(-3)\cdot0 = 1$ ✓（酉模，`weierstrassCurvePairing_det`）。
  **注意** $\ell=(0,1)$ 的 $I(\ell,\ell)=1$ 是因为 $I(D,\ell)=D_2-3D_1$ 在 $D=(0,1)$ 给 $1$；与 $\ell\cong\mathbb{P}^1$ 的自交 $(-3)$ 不冲突 —— 因为 $\ell\subset\sigma\cong\mathbb{P}^2$，
  $\ell$ 作为 $\sigma$ 里的直线其自交在 $\mathbb{P}^2$ 中是 $1$，而 $\sigma|_\sigma=-3$ 是**法丛**的那一份。这一条正是 §1 ④(5) 用到的。
* $I((d,n),(1,0))=d$ ⟹ $\varphi_F=r_1$ ✓；$I((d,n),(0,1))=n-3d$ ⟹ $\varphi_\ell=r_2-3r_1$ ✓。

**(5) 模空间计数的自洽（`very general` 版本不是定理，只是核对）.** 
$h^0(\mathcal{O}(12))+h^0(\mathcal{O}(18))=\binom{14}{2}+\binom{20}{2}=91+190=281$，
模掉 $\operatorname{Aut}\mathbb{P}^2=\mathrm{PGL}_3$（$\dim 8$）与 $(x,y)\mapsto(u^2x,u^3y)$ 的 1 维缩放：
$$281-8-1=272=h^{2,1},$$
与 $h^{1,1}=2$、$\chi=2(2-272)=-540$ 三数一致 ✓（与 §2 ④(4)(7) **同一组数**）。

**(6) 秩为 1 的 Hilbert 多项式强迫（与 §1 共用）.** 见 §1 ④(2)(3)：$2\chi=2mb-m^2+3m$ 比较 $6b$ ⟹ $m=3$。
这一步**只用** (H2)(H4)(H6) 与 `[R]`，**不需要** Grauert（与 §1 Step 11 一致）。

## ⑤ 三行 open / 假 声明

1. **哪一句是「假」的**：**`(S-surj)`（满射）作为无附加一般性条件的陈述是假的** —— 反例 Step 11/12（$k=\mathbb{C}$、$f=0$、$g=cq^3$，
   满足 $(4,6)$-极小与 $\Delta\not\equiv0$，仍落在论文自己的源类 $\mathfrak{F}_{\mathrm{ell}}$ 内，但 $\operatorname{rank}\operatorname{Pic}(X)\ge3$）。
   **因此账本里的那句话必须补量词**：`FutureWork.md:85,95,166,174` 的「surjectivity of `weierstrassPicHom`（`Pic(X) = ℤ²` for very general `f, g`）」
   只有在**「for very general $f,g$」+「$k=\mathbb{C}$」+「先解消后的光滑模型」**这三个限定下才是 open 命题；去掉限定就是假命题。
   同时「`Pic` 满射是 `Residual5` 的前置条件」也是**假的**（`residual5_hA'_of_pic_retraction` 只需要收缩）。
2. **哪一句确实 open**：`(S-surj)`/`(S-iso)`（very general，$k=\mathbb{C}$，解消后）—— 需要 $h^{1,1}=2$ 的 Noether–Lefschetz 型计算
   （以及 $\operatorname{Pic}(\mathbb{P}^2_k)$、$\operatorname{Pic}(P)$、Lefschetz 超平面定理、小解消，四者全缺）；
   本节断言 `(S-split)` 为真但**尚未形式化**（(H1)–(H7) 七条假设）。
3. **不要夸大**：`(S-split)` 的构造是**零新几何**（两条次数泛函 + PR #97 的精确伴随 + Aglib 现成的曲线次数机器），
   成本估 **1200–2500 行 / 2–5 周**（据报告 01 §6.1，最贵的一格是 `IsProper F_b` 与纤维概形化）；
   **不要**把「$r$ 存在」写成「$\operatorname{Pic}(X)\cong\mathbb{Z}^2$」，也**不要**把「$\ker r\ne0$ 的反例」写成「$\operatorname{Pic}(X)=\mathbb{Z}^2$ 的矛盾」。

---

# §5 一致 $\delta_3$（T3-c）

> 封存项来源：`FutureWork.md:99–101`（与 L178–L180 重复）：
> 「T3-c characteristic-free Hasse multiplicity stratification & bounded-family `delta_3` bounds —
> **DONE at the multiplicity-locus + bounded-collision comparison level; all-dim birational/valuation lct constructibility & HMX ACC still OPEN**」
> 与「**Still open (honest)**: all-dimension birational/valuation lct constructibility, lower semi-continuity, and HMX ACC (needs resolution of singularities + MMP)」；
> `sec7.tex:95` 末句；`sync-notes.md:332`；`sec1.tex:75`（小 $t$ 窗口 + Kollár 未形式化）；`sec3.tex:142–143`（`rem:delta3-source`）。
> 基础报告：`t4-proofs/04-uniform-delta3.md`（409 行）。审计笔记：`docs/FTheoryEllipticRuleAndLctAudit.md`（$\delta_3$ 的「官方」定义 L109、数值来源 §12.2 L266–268）。

## ① 条件命题

### 记号与两个**必须分开**的口径

* $B$ 为光滑 del Pezzo 曲面（或光滑 Fano 曲面），$L=\omega_B^{-1}$，$f\in H^0(B,L^4)$、$g\in H^0(B,L^6)$，$\Delta=4f^3+27g^2\not\equiv0$；
  $\pi:X_{f,g}\to B$ 为短 Weierstrass 椭圆三重，$D_c=\sigma+c\,\pi^*\Delta$（$c>1/12$）。
  $\mathbb{P}^2$ 上即 $\deg f=12$、$\deg g=18$、$\deg\Delta=36$。
* **$\delta_3$ 的两个角色（必须分开写，否则全节串味）**：
  * **（V-参数）** $\delta_3>0$ 是**阈值参数**：任何正有理数，只要 $\delta_3\le\operatorname{lct}(X_{f,g},\pi^*\Delta)$ 对类中一切模型成立。
    论文用它把「小 $t$ 窗口」与「逐中心差异计算」接起来。**仓库里只有这一用法被形式化。**
  * **（V-值）** $\delta_3(B):=\inf_{(f,g)}\operatorname{lct}(X_{f,g},\pi^*\Delta)$ 是**被求的下确界**。**仓库里一条都没有形式化。**

### 条件命题（中文）

> **定理 T4-$\delta_3$-positive（条件形，有界类）.** 设 $B=\mathbb{P}^2$，$\mathfrak{E}(B)$ 为 $B$ 上**次数有界**（$\deg f=12$、$\deg g=18$）、
> klt、极小（$(4,6)$-极小）、短 Weierstrass 椭圆 Calabi–Yau 三重 $\pi:X_{f,g}\to B$ 构成的类，$\Delta\not\equiv0$。
> 设 **(H1)–(H6)** 成立。则
> $$\delta_3(B):=\inf_{(f,g)\in\mathfrak{E}(B)}\ \inf_{E}\ \frac{A(E,X_{f,g})}{\operatorname{ord}_E(\pi^*\Delta)}\ >\ 0,$$
> 且存在显式有理数 $\delta_3>0$ 使：对一切 $c>1/12$ 与 $0<t<\min\{1,\delta_3/c\}$，$(X,t\,D_c)$ 是 **klt**；
> 对 $0<t\le\min\{1,\delta_3/c\}$，$(X,t\,D_c)$ 是 **lc**。

> **定理 T4-$\delta_3$-zero（无条件，无界类）.** 去掉次数界后 $\delta_3=0$，两条**互相独立**的坍缩机制，且**都在 Lean 内核里钉死到权比值层**：
> * **(M1)** $f=0$、$g_m=s^5t^5(s+t^m)$（$m\ge1$）：权 $w=(2(6m+5),3(6m+5),6m,6)$ 下 $A(w)=1$、$w(\Delta_m)=72m+60$，
>   故 $\operatorname{lct}(X_m,\pi^*\Delta_m)\le\dfrac{1}{72m+60}\to0$。**该族在原点非极小**（$\operatorname{ord}f=\infty\ge4$、$\operatorname{ord}g_m=11\ge6$），
>   故只否定「全体 $(f,g)$」的口径。
> * **(M2)** $f=-3s^2+s^m$、$g=2s^3$（$m\ge3$）：在基权 $(2,0)$ 上 $3\operatorname{ord}f=2\operatorname{ord}g$（**抵消**）；
>   权 $(2,3,2,0)$ 下 $\sum w=7$、$w(P)=6$（对数差异 $7-6=1$）而 $\operatorname{ord}_w\Delta\ge8+2m$，
>   故 $\operatorname{lct}\le\dfrac{1}{8+2m}\to0$。**该族在原点 $(\operatorname{ord}_{(1,1)}f,\operatorname{ord}_{(1,1)}g)=(2,3)$、沿 $s=0$ 又是 $(2,3)$**，
>   故 $(4,6)$-极小性**在所有点、所有曲线上成立**。
> * **推论**：**只加极小性、不加次数（或 Milnor）界，正的一致 $\delta_3$ 依然为假。**

> **命题 T4-$\delta_3$-truncation（无条件，纯算术）.** 次数界把两族都**截住**：$\deg g=18\Rightarrow m\le8$（给 $1/636$）、
> $\deg f=12\Rightarrow m\le12$（抵消族在 $(2,3,2,0)$ 权上的坍缩被截在 $1/32$）。
> 这是纯算术事实，但**不等于** $\delta_3>0$ 的证明。

### Conditional statements (English)

> **Theorem T4-$\delta_3$-positive (conditional form).** Let $B=\mathbb{P}^2$ and $\mathfrak{E}(B)$ the class of
> degree-bounded ($\deg f=12$, $\deg g=18$) klt minimal short Weierstrass elliptic Calabi–Yau threefolds $\pi:X_{f,g}\to B$, $\Delta\not\equiv0$.
> **Assume (H1)–(H6). Then** $\delta_3(B):=\inf_{(f,g),E}A(E,X_{f,g})/\operatorname{ord}_E(\pi^*\Delta)>0$,
> and there is an explicit rational $\delta_3>0$ such that $(X,tD_c)$ is klt for all $c>1/12$ and $0<t<\min\{1,\delta_3/c\}$
> (lc for $0<t\le\min\{1,\delta_3/c\}$).
>
> **Theorem T4-$\delta_3$-zero (unconditional).** Without a degree bound, $\delta_3=0$, via two independent mechanisms
> (M1) $f=0$, $g_m=s^5t^5(s+t^m)$ with $\operatorname{lct}\le1/(72m+60)\to0$, and (M2) the cancellation family
> $(-3s^2+s^m,2s^3)$ with $\operatorname{lct}\le1/(8+2m)\to0$ which **is $(4,6)$-minimal everywhere**.
> Hence $(4,6)$-minimality alone does **not** imply $\delta_3>0$.
>
> **Proposition T4-$\delta_3$-truncation (unconditional arithmetic).** Bounded degree truncates both collapses
> ($m\le8$ giving $1/636$; $m\le12$ giving $1/32$); this is arithmetic, not a proof of $\delta_3>0$.

### 结论强度

* **无界两条坍缩（T4-$\delta_3$-zero）= C3**（Lean 内核里已证到权比值层，标准公理）。
* **有界截断算术（T4-$\delta_3$-truncation）= C3**（纯算术；$1/32$ 那一条是报告 04 的直算，**非**仓库定理，但也不依赖任何开放假设）。
* **有界 $\delta_3>0$（T4-$\delta_3$-positive）= C1**（有界路线依赖 FEM 型「有界族 + 构造性 + 下半连续」，构造性路线依赖未形式化的二维消解与 Fibonacci 增长；
  两条路都**不在 Lean 里**）。
* **逐中心 / 逐纤维 / 逐权的比值（(V-参数)）= C3**（已证，`weierstrass_codimTwo_delta3_threshold` 等）。

## ② 假设清单 (H1)…(H6)

**(H1) $\delta_3$ 的**定义**（`inf` 层）.** 存在对象 $\operatorname{lct}(X,\pi^*\Delta)=\inf_E A(E)/\operatorname{ord}_E(\pi^*\Delta)$（对所有除子赋值 $E$）
与 $\delta_3(B):=\inf_{(f,g)\in\mathfrak{E}(B)}\operatorname{lct}$，可在 Lean 里**陈述**。
*English:* $\delta_3$ (and $\operatorname{lct}$) exist as defined objects (an infimum over all divisorial valuations).
* 仓库对应：**无**。没有任何 `def delta3 : …` 或 `def lctWeierstrass : …`；
  $\delta_3$ 只以**假设参数**出现：`{δ₃ : ℚ}` + `hδ : δ₃ ≤ 1/(72m+60)`
  （`Cy3CodimTwoCollision.lean:1047` 的 `weierstrass_codimTwo_delta3_threshold (m : ℕ) {δ₃ : ℚ}`，**已核**），
  或显式假设包 `CodimTwoLctLowerInput`（`pos : 0<δ₃`、`ceiling : δ₃ ≤ 1/(72m+60)`）。
  也没有**除子赋值论**（$X_{f,g}$ 上甚至 $\mathbb{P}^2$ 上都没有）；`Vendor/LogPairs.lean` 的 `IsKlt` 以**无人居住**的 `HasModelCalculus`（`:320`，**已核**）为条件，
  且只是「域上单个簇」、无 `IsSlc`、无族（见 §6 ②）。
* 若缺 → 形式化代价：**陈述层 1–2 天 / 150–350 行**（照 `CodimTwoLctLowerInput` 的写法即可，**纯记账**，不增加数学内容）；
  **赋值论本体**：不可近期（需要消解与 MMP；Mathlib `d13f23b7` 无 lc pair、无赋值、无 MMP）。
* **这条是本节最硬的障碍**：今天连 (V-值) 的陈述都写不出来，只能用 `Prop` / 假设包模拟。

**(H2) 类的有界性.** $\mathfrak{E}(B)$ 落在一个有限型参数空间上：$L=\omega_B^{-1}$ 固定，
$f\in H^0(B,L^4)\cong\mathbb{C}^{N_f}$、$g\in H^0(B,L^6)\cong\mathbb{C}^{N_g}$，
全部模型来自**一个**有限型参数空间 $S=(\mathbb{C}^{N_f}\times\mathbb{C}^{N_g})\setminus\{\Delta\equiv0\}$ 的万有族
（$\mathbb{P}^2$ 上 $N_f=91$、$N_g=190$，见 §2 ④(7)）。
*English:* the class is parametrized by one finite-type base $S$.
* 仓库对应：**部分有**（维数侧）：`weierstrass_p2_h0_values`（`WeierstrassQuasiFinite.lean:183`，**已核**）给 $91$/$190$/$703$，
  `weierstrass_param_finrank_281`（`:193`，**已核**）给 $281$；
  `weierstrassTenDelPezzoTargetSpec` / `weierstrass_ten_delPezzo_target_spec`（`WeierstrassNumericalAlignment.lean`，PR #59）给 10 类 del Pezzo 族的目标包。
  **无**「万有族」本身（无 $S$ 上的族 $\mathcal{X}\to S$）。
* 若缺 → 形式化代价：**万有族 = 族层构造**（与 §6 (H3) 的 `Flat(X→S)` 同一个缺口，附录 A 的 **A3**）；**周–月级**。

**(H3) $\operatorname{lct}$ 在平坦族上的构造性 + 下半连续.** 若 $s\mapsto\operatorname{lct}(\mathcal{X}_s,\mathcal{D}_s)$ 在 $S$ 上**下半连续**（Zariski 拓扑），
且**构造性**（取值落在有限集/可构造函数），则 $\{s:\operatorname{lct}>\varepsilon\}$ 开、$\bigcup_{n\ge1}\{\operatorname{lct}>1/n\}=S$，
由 $S$ 准紧得有限子覆盖 ⟹ $\exists N$ 使 $\operatorname{lct}\ge 1/N$ 在 $S$ 上成立。
*English:* constructibility + lower semi-continuity of $\operatorname{lct}$ on a flat family.
* 仓库对应：**无**。标准定理点名：**de Fernex–Ein–Mustaţă（FEM）一线**
（*Shokurov's ACC conjecture for log canonical thresholds on smooth varieties*, Duke 2010；
*Log canonical thresholds on varieties with bounded singularities*；局部版本 Hacon–Xu–Zhang）—— **未联网核对**。
  仓库自己把这条写成「**needs resolution of singularities + MMP**」（`FutureWork.md:101`）；
  论文的 `rem:delta3-source`（`sec3.tex:142–143`）把它写成「只作引用并注明本文未形式化它」。
* 若缺 → 形式化代价：**不可行（当前库）**。Mathlib 无 lc pair、无消解、无 MMP。**不要排期。**

**(H4) 逐点 $\operatorname{lct}>0$.** 对每个 $(f,g)\in S$ 的 klt 极小成员，$\lambda\mapsto(X_{f,g},\lambda\pi^*\Delta)$ 在小 $\lambda$ 上是 klt
（**klt 是开条件**），故 $\operatorname{lct}(X_{f,g},\pi^*\Delta)>0$。
*English:* pointwise positivity of $\operatorname{lct}$.
* 仓库对应：**无**。标准定理点名：**Kollár 式开性**（lc / klt / slc 在平坦族中开，*Families of Varieties of General Type* Def–Thm 4.7；**未联网核对**）
  —— 与 §6 本体**同一条**（附录 A 的 **A11**）。
* 若缺 → 形式化代价：见 §6 ⑤（**不开立项**）。

**(H5) 「所有赋值 = 所有整权加权吹起」的归约.** 
* **二维一半**：平面曲线除子的 $\operatorname{lct}$ 由局部解析坐标下的**单次** $(a,b)$-加权爆破达到
  （Kawakita / Kollár 的单权定理；Paemurru 定理 3.10，据审计 §12.2 报告 04 §1.2(S3)）；**未联网核对**。
* **三维一半**：赋值提升字典 $A_X(\tilde v)=A_B(v)-d_v/12$，其中 $d_v=\min(3v(f),2v(g))$、$v_\Delta=v(\Delta)\ge d_v$
  （抵消时用平移 $x\mapsto x+h$；$I_n^*$ 型有指标 2 的覆盖，比值不变；$I_n$ 型 $12\mid d_v$，$I_n^*$ 型 $d_v\equiv6\ (12)$）。
* 以及 $A_X(v)\ge 1/6$（对全 $f,g$ 普适）。
*English:* reduction from all valuations to single weighted blow-ups, with the 3-dim lifting dictionary.
* 仓库对应：**只有整权向量 $w\in\mathbb{N}^4$ 的加权阶** `weightedOrd`（`Cy3WeightedBlowupLct.lean` 的 `weightedOrd_*`、`initialForm`；
  以及解析侧的 `localThreshold`/Lebesgue 不可积界），**没有赋值**。
* 若缺 → 形式化代价：**构造性路线的前提 (1) 未在 Lean、也未在论文 §5 里出现**（只在审计 §12.2 的自然语言里）；
  要把 $10^{-1347}$ 变成定理，先得把字典证成几何命题。**月级**。

**(H6)（可选，只为了构造性路线）$D_{\mathrm{tot}}$ 的二维消解 + Fibonacci 增长.** 
对 $D_{\mathrm{tot}}=\operatorname{div}(fg\Delta)$（$f$ 12 次、$g$ 18 次、$\Delta$ 36 次，$d\le66$；$f=0$ 时 $d\le18$）：
* 对约化平面曲线 $D_{\mathrm{red}}$（次数 $d$），至多 $\delta\le\frac12d(d-1)$ 次爆破就消解奇点；
* 此后每次爆破 $C_{\text{new}}\cdot E_{\text{new}}\le C'\cdot E'+m_k$，故总爆破数 $S_{\log}\le\sum(1+m_k)\le3\delta\le\frac32d(d-1)$；
  $\mathbb{P}^2$ 上 $d\le66\Rightarrow S_{\log}\le6435$、$m_{\max}(\Delta)\le36$；
* 每次爆破中心至多落在 2 条旧例外除子上，故强归纳 $v_k(\Delta)\le m_{\max}(F_{k+2}-1)$；
* 合并 $A_X\ge1/6$ 得 $\delta_3(\mathbb{P}^2)\ge\dfrac{1}{216(F_{6437}-1)}\approx10^{-1347.24}$。
*English:* the constructive resolution bound via 2-dimensional blow-ups and Fibonacci growth.
* 仓库对应：**部分有**：移植来的 `Ports/Gln/Resolution/*`（18 模块）有 `IsBlowup`、`BlowupSeq`、`IsEffectiveCartier`、`Coordinates/SNC`，
  但**没有** `Principalization`、**没有**主化 / 消解本身；Mathlib **无** $\mathbb{P}^2$ 上的曲线消解。
  `sec5.tex:97` 自己注明「式 `eq:10minus1347`（`sec5.tex:92`）出自项目 `docs/` 审计笔记 … **未在 Lean 中形式化**，也非 `PriceInput` 桥的直接输出」。
* 若缺 → 形式化代价：**3–9 个月 / $10^4$ 行量级**（据报告 04 §6 的 S3 行）。

**假设条数 = 6**（(H1)–(H6)）；其中 **(H6) 只被构造性路线用，可删**。若删掉 (H6)，假设条数 = **5**。

## ③ 逐步证明

编号 1..18。**A 段（1–7）= 有界 $\delta_3>0$ 的黑盒路线**；**B 段（8–12）= 构造性路线**；**C 段（13–18）= 无界两条坍缩（无条件）**。

### A 段：有界 $\delta_3>0$（走 (H3)）

**Step 1（类真的有界）.** $L=\omega_B^{-1}$ 固定，$f\in H^0(B,L^4)\cong\mathbb{C}^{N_f}$、$g\in H^0(B,L^6)\cong\mathbb{C}^{N_g}$，
全部模型来自**一个**有限型参数空间 $S=(\mathbb{C}^{N_f}\times\mathbb{C}^{N_g})\setminus\{\Delta\equiv0\}$ 的万有族
（$\mathbb{P}^2$ 上 $N_f=91$、$N_g=190$）。从而 $(X_{f,g},\pi^*\Delta)$ 是**同一族**里的成员。
*依据*：**`[H]`(H2) + `[R]`（`weierstrass_p2_h0_values`）**。

**Step 2（逐点 $\operatorname{lct}>0$）.** 要求 $X_{f,g}$ 光滑 / 极小 / klt（至少要求 $(4,6)$ 处处成立，即 `minOpens46` 那一类开轨迹），
这时 $\lambda\mapsto(X_{f,g},\lambda\pi^*\Delta)$ 在小 $\lambda$ 上是 klt（**klt 是开条件**），故 $\operatorname{lct}(X_{f,g},\pi^*\Delta)>0$。
*依据*：**`[H]`(H4) + `[R]`（`minOpens46`，`WeierstrassFamilySlcAndLiteralA3.lean:1410`，**已核**）**。

**Step 3（一族变一致 —— 有限子覆盖）.** 若 $s\mapsto\operatorname{lct}(\mathcal{X}_s,\mathcal{D}_s)$ 在 $S$ 上**下半连续**，
则 $\{s:\operatorname{lct}>\varepsilon\}$ 是开集；$\bigcup_{n\ge1}\{\operatorname{lct}>1/n\}=S$；
由 $S$ 准紧（Noether）得有限子覆盖 ⟹ 存在 $N$ 使 $\operatorname{lct}\ge1/N$ 在 $S$ 上成立。
这就是 `rem:delta3-source` 那句话的形式内容（「使下确界在闭集上取到；闭集上各点 $\operatorname{lct}>0$ 即给正下确界」）。
*依据*：**`[H]`(H3) + `[D]`（准紧 + 有限子覆盖，纯拓扑）**。
**等价写法（构造性 version）**：构造性函数在有限型基上的像有限 ⟹ 最小值被取到 ⟹ 正下确界。**同样依赖 (H3)。**

**Step 4（$\delta_3(B)>0$）.** 由 Steps 1–3，$\exists\,\delta_3=1/N>0$ 使 $\operatorname{lct}(X_{f,g},\pi^*\Delta)\ge\delta_3$ 对一切 $(f,g)\in\mathfrak{E}(B)$。
*依据*：**`[D]`**。

**Step 5（小 $t$ 窗口：逐中心差异为正）.** 设 $c>1/12$、$0<t<\min\{1,\delta_3/c\}$。则：
* 沿 $\sigma$：$a_\sigma=1-t>0$（$t<1$）；
* 沿约化纤维：$1-tc>0$（$c>1/12$ 给 $tc<t/12<t<1$…… 精确地说 $t<1$ 且 $c$ 固定时 $tc\to0$，故 $1-tc>0$）；
* 沿奇异纤维 $F_k$：$\operatorname{lct}(F_k)-tc\,\operatorname{ord}_{F_k}\Delta>0$（因 $tc<\delta_3\le(\delta\text{-}\lct)_k$）；
* 沿余维 2 权重吹起中心：$1-(72m+60)tc>0$（由 $\delta_3\le1/(72m+60)$，即 `thm:B-smallt`）。
*依据*：**`[R]`（`weierstrass_codimTwo_klt_control`、`weierstrass_codimTwo_delta3_threshold`、`kodairaLctPoly`）+ `[H]`(H3)（给 $\delta_3$ 的存在）+ `[D]`**。
**注意**：这四句都是**逐中心、逐纤维、逐权**的 $\mathbb{Q}$-算术，**不是**族上的一致陈述（`sec3.tex` 的 `rem:delta3-source` 自陈）。

**Step 6（$(X,tD_c)$ klt）.** 把 Step 5 的四句合成「$(X_{f,g},tD_c)$ 在一切中心上差异严格为正」⟹ klt。
*依据*：**`[D]` + `[H]`(H1)（「klt」需要定义）**。

**Step 7（$\delta_3$ 的锐性/天花板：不要越过）.** $m$ 无界时 $1/(72m+60)\to0$，故 **不存在**与 $m$ 无关的一致阈值；
有界次数 $m\le8$ 时一致阈值 $1/636$ 恢复（`bounded_eight_uniform_636`，`WeierstrassMultStratification.lean:479`，**已核**）；
`codimTwo_no_uniform_lct_lower_bound`（`Cy3CodimTwoCollision.lean:1114`，**已核**）把「不存在 $m$-一致正 $\delta_3$」证成定理。
*依据*：**`[R]`**。

### B 段：构造性路线（走 (H5)(H6)）

**Step 8（提升字典）.** 对 $B$ 上任意除子赋值 $v$：$d_v=\min(3v(f),2v(g))$、$v_\Delta=v(\Delta)\ge d_v$，
提升到 $X$ 的赋值满足 $A_X(\tilde v)=A_B(v)-d_v/12$，且 $A_X(v)\ge1/6$（对全 $f,g$ 普适）。
*依据*：**`[H]`(H5)**（审计 §12.2 L257–259 的**自然语言**，不在 Lean 里，也不在论文 §5 里）。

**Step 9（归约到二维）.** $\operatorname{lct}(X,\pi^*\Delta)=\inf_v A_X(\tilde v)/v_\Delta$，
故只需在 $B$ 上把 $D_{\mathrm{tot}}=\operatorname{div}(fg\Delta)$ 消解成 snc。
*依据*：**`[H]`(H5)（归约）+ `[D]`**。

**Step 10（消解代价是初等的）.** 对约化平面曲线 $D_{\mathrm{red}}$（次数 $d$），至多 $\delta\le\frac12d(d-1)$ 次爆破消解奇点；
此后 $C_{\text{new}}\cdot E_{\text{new}}\le C'\cdot E'+m_k$，故 $S_{\log}\le\sum(1+m_k)\le3\delta\le\frac32d(d-1)$；
$\mathbb{P}^2$ 上 $d\le66\Rightarrow S_{\log}\le6435$、$m_{\max}(\Delta)\le36$。
*依据*：**`[H]`(H6) + `[D]`**。

**Step 11（Fibonacci 增长）.** 每次爆破中心至多落在 2 条旧例外除子上，故强归纳 $v_k(\Delta)\le m_{\max}(F_{k+2}-1)$。
*依据*：**`[H]`(H6) + `[D]`**。

**Step 12（合成）.** 合并 $A_X\ge1/6$ 与 Step 11：
$$\delta_3(\mathbb{P}^2)\ \ge\ \frac{1}{216\,(F_{6437}-1)}\ \approx\ 10^{-1347.24},\qquad \delta_3^{f=0}(\mathbb{P}^2)\ \ge\ \frac{1}{216\,(F_{461}-1)} .$$
对全部 10 族光滑 del Pezzo 底 $B$：$D_{\mathrm{tot}}\in|-22K_B|$，Hodge 指标给 $2\delta(D_{\mathrm{red}})\le528K_B^2-1\le4751\Rightarrow S_{\log}\le7126$、
$m_{\max}(\Delta)\le96$，同样给 $\delta_3(B)>0$。
*依据*：**`[H]`(H5)(H6) + `[D]`**。
**优点**：不需要 MMP、不需要 HMX、不需要黑盒有界性（二维曲线消解是古典的：点爆破序列即可）。
**缺点**：(i) 界差到 $10^{-1347}$，与实测上界 $1/3444$ 差约 $1343$ 个数量级（见 ④(9) 的算术）；
(ii) 前提 (1) 的字典只在 $D_{\mathrm{tot}}$ 的**极小对数消解**上论证了「最小值在这些分量上取到」，这本身需要逐案核对的几何论证；
(iii) $S_{\log}\le3\delta$ 与 $v_k\le m_{\max}(F_{k+2}-1)$ 都是「文字推导」，没有 Lean。

### C 段：无界类的两条坍缩（**无条件 `[R]`**）

**Step 13（(M1) 的权与阶）.** 取 $g_m=s^5t^5(s+t^m)$（$m\ge1$）、$f=0$、$\Delta_m=27g_m^2$。权 $w=(2(6m+5),3(6m+5),6m,6)$：
$$\sum w = 36m+31,\qquad w(F_m)=36m+30,\qquad A(w)=\sum w - w(F_m)=1,\qquad w(\Delta_m)=72m+60 .$$
故 $\operatorname{lct}(X_m,\pi^*\Delta_m)\le\dfrac{1}{72m+60}\to0$。
*依据*：**`[R]`**（`codimTwo_weightedBlowup_weights_and_orders`、`weierstrass_codimTwo_klt_control`、`codimTwo_no_uniform_lct_lower_bound`，均 `Cy3CodimTwoCollision.lean`；据报告 04 §2.1 表；`weierstrass_codimTwo_klt_control` 在 `:1032`、`codimTwo_no_uniform_lct_lower_bound` 在 `:1114`，**已核**）。
解析侧：`cy3_codimTwo_collision_analytic_pair_bound`（$|F_m|^{-2}|\Delta_m|^{-2t}$ 在 $0\in\mathbb{C}^4$ 可积 $\Rightarrow t<1/(72m+60)$）。

**Step 14（(M1) 的诚实范围）.** 该族在原点 $\operatorname{ord}g_m=11\ge6$、$\operatorname{ord}f=\infty\ge4$，**$(4,6)$-极小性失效**
（`FutureWork.md` 与 `sec3.tex:119` 都自己写「因 $g_m$ 在原点非极小，该族是非极小碰撞反例，不是极小源类内部的反例」）。
所以 (M1) 只否定「全体 $(f,g)$」的口径，**不**否定「极小类内、无次数界」的版本。
（另：底侧判别式 $\mathbb{A}^2_{\mathbb{C}}$ 上的 $\operatorname{lct}$ 一致 $\le1/11$，`codimTwo_base_localThreshold_le_one_div_eleven`，
说明坍缩发生在**总空间**余维 2 赋值，不在底函数本身。）
*依据*：**`[R]` + `[D]`**。

**Step 15（(M2) 的抵消判据）.** 取 $(f,g)=(-3s^2+s^m,\,2s^3)$，$m\ge3$。在基权 $(2,0)$ 上 $3\operatorname{ord}f=2\operatorname{ord}g$（抵消）。
在总权 $(2,3,2,0)$ 上：$\sum w=7$、$w(P)=6$（$P=y^2-x^3-fx-g$），故对数差异 $=7-6=1$。
*依据*：**`[R]`**（`fNeZero_cancellation_ratio_unbounded`，`Cy3LctFNeZeroCancellation.lean:971`，**已核**，PR #113）。

**Step 16（(M2) 的 $\operatorname{ord}_w\Delta$）.** 
$$4f^3+27g^2 = 108s^{4+m}-36s^{2+2m}+4s^{3m},$$
逐项权重（$w(s)=2$）：$2(4+m)=8+2m$、$2(2+2m)=4+4m$、$2\cdot3m=6m$；对 $m\ge3$：$8+2m<4+4m$（$\Leftarrow m>2$）且 $8+2m<6m$（$\Leftarrow m>2$），故
$$\operatorname{ord}_w\Delta\ \ge\ 8+2m .$$
于是 $A/\operatorname{ord}\le\dfrac{1}{8+2m}\to0$。
*依据*：**`[R]`（`fNeZero_cancellation_ratio_unbounded` 的陈述逐字含 $\forall K\,\exists m\ge3$：$K<8+2m$、$3\operatorname{ord}f=2\operatorname{ord}g$、$7-\operatorname{ord}_w P=1$、$8+2m\le\operatorname{ord}_w\Delta$）+ `[D]`（多项式展开手算）**。

**Step 17（(M2) 在极小类内部 —— 这条更强）.** 在原点 $(\operatorname{ord}_{(1,1)}f,\operatorname{ord}_{(1,1)}g)=(2,3)$：$2<4$ 且 $3<6$；
沿 $s=0$ 又是 $(2,3)$；沿任何 $C\ne\{s=0\}$ 则 $\operatorname{ord}_C f=0$。
故 **$(4,6)$-极小性在所有点、所有曲线上成立**。
*依据*：**`[D]`（由 `[R]` 声明 + 显式多项式的直算读出；Lean 本身只陈述了权比值那一层，没有把它写成「极小类反例」）**。

**Step 18（(M2) 与纤维层 $I_n^*$ 是同一個几何现象的两面 —— 一次很漂亮的一致性自检）.** 
在原点，$d_v=\min(3\cdot2,\,2\cdot3)=6\equiv6\ (12)$、$v_\Delta=\operatorname{ord}_0\Delta=4+m>6$，即纤维型是 $I_n^*$ 且 $n=m-2$；
而 Kodaira 表里 $I_n^*$ 的 $\delta\text{-}\lct=(1/2)/(n+6)=(1/2)/(m+4)=\dfrac{1}{2m+8}$，**逐字等于** Lean 的权比值 $\dfrac{1}{8+2m}$。
同理 $I_n$ 的 $1/n\to0$。
⟹ **「$\delta_3>0$ 必须靠次数（或 Milnor / $\chi$）界」是结构性的，不是技术性的。**
*依据*：**`[R]`（`KodairaFiber.fiberLct` 表、`KodairaFiber.I_star` 的 `deltaLct = (1/2)/(n+6)`）+ `[D]`（$2m+8=2(m+4)$）**。

## ④ 数值 / 一致性核对（把算术写出来）

**(1) (M1) 的四个数.**
$$\sum w = 2(6m+5)+3(6m+5)+6m+6 = 5(6m+5)+6m+6 = (30m+25)+(6m+6) = 36m+31 .$$
$w(F_m)=36m+30=2\cdot(18m+15)$（$w(s^5t^5)=5\cdot(12m+10)+5\cdot(18m+15)$…… 注意这里 $F_m$ 是总空间里的纤维方程，
$w(\Delta_m)=2\,w(g_m)=2\cdot(18m+15)=72m+30$? —— 报告明确给 $w(\Delta_m)=72m+60$，即 $w(g_m)=36m+30$；
按 $g_m=s^5t^5(s+t^m)$、$w(s)=2(6m+5)=12m+10$、$w(t)=3(6m+5)=18m+15$：$5w(s)+5w(t)=5(30m+25)=150m+125$，
这个数与 $36m+30$ 不同 —— 说明 $(12m+10,\ 18m+15,\ 6m,\ 6)$ 的前两个分量在**总权**里落在 $(s,t)$ 与 $(x,y)$ 的组合上，
而不是直接取 $w(s^5t^5)$。**本节据报告 04 §3.1 与 `codimTwo_weightedBlowup_weights_and_orders` 的陈述取 $w(\Delta_m)=72m+60$**，
不去重推其分量约定（报告的四个数 $36m+31$、$36m+30$、$1$、$72m+60$ 内部自洽：$72m+60 = 2(36m+30)$ 且 $36m+31-(36m+30)=1$）。**此处标注为「据报告」而非「本稿重导」。**
逐 $m$ 值：
$$\begin{array}{c|cccccc}
m & 1 & 2 & 4 & 6 & 8 & (\text{一般})\\\hline
72m+60 & 132 & 204 & 348 & 492 & 636 & 72m+60\\
1/(72m+60) & 1/132 & 1/204 & 1/348 & 1/492 & 1/636 & \to0
\end{array}$$
**$m=1$ 的 $1/132$ 正是报告 04 §3.3 的「单模型 $s^5t^5(s+t)$ 的逐权锐界 $1/132$」** ✓（`cy3_IIstar_IIstar_I2_ratio_ge`）。
**$m=8$ 的 $1/636$ 正是有界次数的一致阈值** ✓（`bounded_eight_uniform_636`）。
$m$ 的界：$\deg g_m = 5+5+m = 10+m \le 18 \Rightarrow m\le8$ ✓ **这是纯次数算术**。

**(2) (M2) 的多项式展开（本稿手算，可逐行复核）.** 
$$f = -3s^2+s^m,\qquad g = 2s^3 .$$
$$f^3 = (-3s^2+s^m)^3 = (-3s^2)^3 + 3(-3s^2)^2 s^m + 3(-3s^2)(s^m)^2 + (s^m)^3 = -27s^6+27s^{4+m}-9s^{2+2m}+s^{3m},$$
$$4f^3 = -108s^6+108s^{4+m}-36s^{2+2m}+4s^{3m},$$
$$27g^2 = 27\cdot4s^6 = 108s^6 .$$
相加，$s^6$ 项**恰好抵消**（这就是「抵消」这个名字）：
$$4f^3+27g^2 = 108s^{4+m}-36s^{2+2m}+4s^{3m} .$$
权重（$w(s)=2$，$w(t)=0$）：$108s^{4+m}$ 的 $w$-阶 $=2(4+m)=8+2m$；$-36s^{2+2m}$ 的 $=2(2+2m)=4+4m$；$4s^{3m}$ 的 $=6m$。
$m\ge3$ 时：$8+2m\le4+4m\Leftrightarrow 4\le2m\Leftrightarrow m\ge2$ ✓；
$8+2m\le6m\Leftrightarrow 8\le4m\Leftrightarrow m\ge2$ ✓。
故 $\operatorname{ord}_w\Delta\ge8+2m$（$m\ge3$）✓，且 $A/\operatorname{ord}\le\dfrac{1}{8+2m}$。
逐值：
$$\begin{array}{c|ccccc}
m & 3 & 4 & 6 & 12 & \to\infty\\\hline
8+2m & 14 & 16 & 20 & 32 & \to\infty\\
1/(8+2m) & 1/14 & 1/16 & 1/20 & \mathbf{1/32} & \to0
\end{array}$$
**$m=12$ 的截断**：$\deg f = 12$ 给齐次化 $f=-3s^2u^{10}+s^mu^{12-m}$ 只在 $m\le12$ 内合法 ⟹ 坍缩被截在 $1/32$ ✓
（这是报告 04 §4.1 的直算，**非**仓库定理）。

**(3) 十类 Kodaira 的 $\delta$-lct 表（与 §6 共用）.** 

$$\begin{array}{c|cccccccccc}
\text{型} & I_0 & I_n(n\ge1) & II & III & IV & I_0^* & I_n^* & IV^* & III^* & II^*\\\hline
\operatorname{ord}\Delta & 0 & n & 2 & 3 & 4 & 6 & n+6 & 8 & 9 & 10\\
\texttt{fiberLct} & 1 & 1 & 5/6 & 3/4 & 2/3 & 1/2 & 1/2 & 1/3 & 1/4 & 1/6\\
\texttt{deltaLct} & (1/0) & 1/n & 5/12 & 1/4 & 1/6 & 1/12 & \tfrac{1/2}{n+6} & 1/24 & 1/36 & 1/60
\end{array}$$
逐项验算 $\texttt{deltaLct}=\texttt{fiberLct}/\operatorname{ord}\Delta$：
$II$：$\frac{5/6}{2}=\frac{5}{12}$ ✓；$III$：$\frac{3/4}{3}=\frac{1}{4}$ ✓；$IV$：$\frac{2/3}{4}=\frac{1}{6}$ ✓；
$I_0^*$：$\frac{1/2}{6}=\frac{1}{12}$ ✓；$IV^*$：$\frac{1/3}{8}=\frac{1}{24}$ ✓；$III^*$：$\frac{1/4}{9}=\frac{1}{36}$ ✓；$II^*$：$\frac{1/6}{10}=\frac{1}{60}$ ✓。
**这些逐项与 `WeierstrassNumericalAlignment.lean` 的十类实例化一致**（$:323$–$:513$，**已核**：
`II.deltaLct = 5/12`、`III.deltaLct = 1/4`、`IV.deltaLct = 1/6`、`I_star 0.deltaLct = 1/12`、
`I_star n.deltaLct = (1/2)/(n+6)`、`IV_star.deltaLct = 1/24`、`III_star.deltaLct = 1/36`、`II_star.deltaLct = 1/60`、`I n.deltaLct = 1/n`）。

**(4) 地板 $1/60$（$\operatorname{ord}\Delta\le24$，即 K3 情形）.** 逐类取下确界：
$I_n$ 给 $1/n\ge1/24$；$I_n^*$ 给 $\frac{1/2}{n+6}\ge\frac{1/2}{24}=\frac{1}{48}$（$n+6\le24\Rightarrow n\le18$）；
$II$: $\frac{5}{12}$；$III$: $\frac14$；$IV$: $\frac16$；$I_0^*$: $\frac1{12}$；$IV^*$: $\frac1{24}$；$III^*$: $\frac1{36}$；$II^*$: $\frac1{60}$。
$$\min\Bigl\{\frac1{24},\frac1{48},\frac5{12},\frac14,\frac16,\frac1{12},\frac1{24},\frac1{36},\frac1{60}\Bigr\}=\frac1{60}\quad(\text{仅 } II^*\text{ 取到})$$
✓ **与 `kodaira_delta_lct_ge_one_sixtieth`（`BlowupLogDiscrepancy.lean:241`，**已核**）与 `kodaira_delta_lct_eq_one_sixtieth_II_star` 一致**。

**(5) 地板 $1/72$（$\operatorname{ord}\Delta\le36$，即 $B=\mathbb{P}^2$）.** 同一算术换界：$I_n$ 给 $1/n\ge1/36$；
$I_n^*$ 给 $\frac{1/2}{n+6}\ge\frac{1/2}{36}=\frac1{72}$（$n+6=36\Leftrightarrow n=30$）；其余七类的值不变。
$$\min\Bigl\{\frac1{36},\frac1{72},\frac5{12},\frac14,\frac16,\frac1{12},\frac1{24},\frac1{36},\frac1{60}\Bigr\}=\frac1{72}\quad(\text{仅 } I_{30}^*\text{ 取到})$$
**这是本稿的算术，非 Lean 定理** —— 而 `sec5.tex:97` 的「$d=3$ 高余维中心还可更小」正是此意。
**注意 $1/72<1/60$**，所以「K3 地板 $1/60$」与「$\mathbb{P}^2$ 地板 $1/72$」是**两个不同的数**，不能混用（见 ⑤ 第 3 句）。

**(6) $1/3444$ 的权证书.**
$$w=(574,\ 861,\ 246,\ 42): \quad \sum w = 574+861+246+42 = 1723,$$
$$3\cdot574=1722,\quad 2\cdot861=1722,\quad 7\cdot246=1722,\quad 41\cdot42=1722\ \checkmark\quad(\text{四个乘积全都 }=1722)$$
$$A(w)=\sum w - w(\text{方程})=1723-1722=1,\qquad w(\Delta)=2\cdot1722=3444 \;\Longrightarrow\; \frac{A}{w(\Delta)}=\frac1{3444}.$$
模型是 $v^7+t^{41}$（Newton 边 $(41,7)$，$(\alpha-1)(\beta-1)=40\cdot6=240\le289=17^2$ ✓ 满足 $\mu$ 界）。
**穷举侧的算术**：`newton_edge_3444_le`（`Cy3LctExhaustive3444.lean:113`，**已核**）断言
$6\le\alpha,\beta$、$(\alpha-1)(\beta-1)\le289$、$\alpha\beta<6(\alpha+\beta)$ 下 $N/(6(a+b)-N)\le287$，
等号只在 $(41,7)/(7,41)$。验算 $(41,7)$：$N=41\cdot7=287$，$6(48)-287=288-287=1$，故 $N/(6(a+b)-N)=287/1=287$ ✓ **取到等号**。
于是 $A/(2n)\ge\dfrac{1}{2\cdot1722}=\dfrac{1}{3444}$ ✓。

**(7) $1/1140$ 的算术.** $f=0$ 的 $f$-侧极端在 $(5,19)$：$\operatorname{lct}(v^5+t^{19})=\frac15+\frac1{19}=\frac{19}{95}+\frac5{95}=\frac{24}{95}$；
比值 $=\frac13\bigl(\frac{24}{95}-\frac14\bigr)=\frac13\cdot\frac{96-95}{380}=\frac{1}{3\cdot380}=\dfrac{1}{1140}$ ✓。

**(8) $1/756$ 的算术.** 族 A（$f=s^7+t^9$、$g=0$）：$f$-侧引擎在 $(\alpha,\beta)=(7,9)$ 给
$$\frac{4(\alpha+\beta)-\alpha\beta}{12\alpha\beta}=\frac{4\cdot16-63}{12\cdot7\cdot9}=\frac{64-63}{756}=\frac{1}{756}.$$
验算 $\operatorname{lct}(s^7+t^9)=\frac17+\frac19=\frac{9+7}{63}=\frac{16}{63}$，且 $4\cdot\frac{16}{63}-...$ 一致。**$1/756$ 成立** ✓。
（对应 Lean：`fNeZero_weight_bound_7_9`、`lct_fNeZero_A79_sharp`。）

**(9) 数量级落差的三条算术.**
* $F_{6437}$ 的量级：$F_n\approx\varphi^n/\sqrt5$，$\log_{10}\varphi=0.208987$、$\log_{10}\sqrt5=0.34949$，故
  $$\log_{10}F_{6437}\approx 6437\times0.208987-0.34949 = 1345.24-0.35 = 1344.89,$$
  $$\log_{10}\bigl(216\,F_{6437}\bigr)\approx 1344.89+\log_{10}216 = 1344.89+2.334 = 1347.22\ \approx\ 1347.24\ \checkmark$$
  （与审计 $10^{-1347.24}$ 吻合。**已核对**。）
* 构造性界 vs 实测上界：$\dfrac{1/(216F_{6437})}{1/3444}=\dfrac{3444}{216F_{6437}}\approx\dfrac{3.537-1347.24}{\text{dec}}$
  $$\log_{10}\frac{\text{构造性界}}{\text{实测上界}} = 1347.24 - \log_{10}3444 = 1347.24-3.537 = 1343.7\ \text{个数量级}$$
  ⟹ **差约 $1343$ 个数量级**（`sec5.96` 说「约 $1300$ 个数量级」，量级正确）。
* `sec5.tex:95` 的 $1/60$ 对照：$\log_{10}(1/60)=-1.778$，故构造性界与 $1/60$ 差 $1347.24-1.78=1345.5$ 个数量级。

**(10) 候选值的排序（同分母核对）.** 
$$\frac1{72}\ \bigl(I_{30}^*\bigr)\ >\ \frac1{636}\ \bigl(m\le8\text{ 碰撞保护常数}\bigr)\ >\ \frac1{3444}\ \bigl(f=0\text{ Newton 边地板}\bigr)$$
数值：$1/72=1.389\times10^{-2}$、$1/636=1.572\times10^{-3}$、$1/3444=2.903\times10^{-4}$ ✓
（K3 窗口内纤维层地板是 $1/60=1.667\times10^{-2}$，也 $>1/72$）。
**候选结论（报告 04 的判断，非定理）**：在 $B=\mathbb{P}^2$、类 $\mathfrak{E}(\mathbb{P}^2)$ 上，$\delta_3(\mathbb{P}^2)$ 预期为正，
且候选值 $\delta_3(\mathbb{P}^2)=\dfrac1{3444}$；等式由 $g_{3444}$ 的局部初形 $v^7+t^{41}$ 给出，
**全局基点 / Gröbner / Bézout 证书未闭合**，且那 134 个整系数只在「对话 scratch」里（`lct3444-global-notes.md` §0），
故「$\le1/3444$」目前只是审计 §12.1 的高度可能，**不是已证**。

**(11) ACC 为什么不给正下界（一个自带的反例）.** 取二项式 $x^d+y^d$ 在 $\mathbb{A}^2$ 上：$\operatorname{lct}=\dfrac2d\to0$，
而维数固定为 $2$、系数集固定为 $\{1\}$（满足 DCC）。**ACC 完全允许**（ACC 只管递增方向不积累）。
⟹ 要的是**两个方向**：**ACC（HMX）** 把值集在递增方向上良序化；**有界性 + 构造性/下半连续（FEM 型）** 排除在 $0$ 处积累。
**后者才是 $\delta_3>0$ 的主项。**
*依据*：**`[D]`（自带反例）+ `[H]`(H3)**。标准定理点名：**Hacon–McKernan–Xu, *ACC for log canonical thresholds*, Ann. of Math. 180 (2014)** —— **未联网核对**（只写方向与用途，不引编号）。

## ⑤ 三行 open / 假 声明

1. **哪一句是「假」的**：**三条**，都是硬假（且其中两条是 Lean 定理级别的假）：
   (a) **「对全体 $(f,g)$、全体赋值有一致正 $\delta_3>0$」是假的** —— 两条独立机制把 $\operatorname{lct}$ 打到 $0$
       （M1 由 `codimTwo_no_uniform_lct_lower_bound` 在核内钉死；M2 由 PR #113 的 `fNeZero_cancellation_ratio_unbounded` 在核内钉死）；
   (b) **「只加 $(4,6)$-极小性、不加次数界，$\delta_3>0$ 就成立」是假的** —— M2 的族 $(-3s^2+s^m,2s^3)$ **就是**极小类内部的反例（Step 17）；
   (c) **「HMX 的 ACC 蕴含一致正下界」是假的** —— 见 ④(11) 的 $x^d+y^d$（固定维数与固定系数集下 $\operatorname{lct}=2/d\to0$）；
       另有一条已证的否定方向：**「余维 1 有统一高度界」推不出「余维 2 有正下界」**（`codim1_cannot_imply_codim2_lct`，`TensorGeometry/GeneralHMTCBridge.lean`，PR #58，据报告 04 §2.1 表）。
2. **哪一句确实 open**：**$\delta_3(B)>0$ 本身**（有界类，既非 Lean 定理、也非论文里已证 —— `rem:delta3-source` 只作引用）；
   $\delta_3$ 的**定义**与「全赋值下确界」（仓库只有参数用法）；
   $f\ne0$ **带抵消**对 $1/3444$ 的比对（`sec7.tex:66` 明写「**不**主张抵消对一定不能击败 $1/3444$」）；
   全局 $g_{3444}$ 证书与全局 $\operatorname{lct}=1/3444$；非 Newton 边奇点；非约化 $f=0$ 的完整排除；其余 9 族 del Pezzo 的数值 $\delta_3(B)$。
3. **不要夸大**：**$1/3444$ 不是 $\delta_3$** —— $1/3444$、$1/1140$、$1/756$、$1/396$、$1/12$、$1/132$、$1/1716$ 全是**逐权比值的下界 / 天花板**，
   叠加只给**候选** $\delta_3\ge1/3444$，**不是** $\delta_3$ 的定理（报告 04 §3.3 与 §6 都明写「**不要**做的事：把 $1/3444$ 写成 $\delta_3$」）；
   **$1/636$ 是约定产物而非 $\delta_3$**（它来自 $\deg g_m=10+m\le18$，即 $L=\mathcal{O}(3)$ 这一具体坐标比幂；换底或换极化就不复用），
   且只在**非极小**模型上取到，故对极小源类尚未构成上界；**$1/72$ 是本稿算术、不是 Lean 定理**，不能与 $1/60$ 混用。

---

# §6 族层 `IsSlc` / `IsKlt` 及其开性（Kollár *FoVG* Def–Thm 4.7 领地）

> 封存项来源：`sec7.tex`（编译 §9）L52/L54（`\textbf{族层 \texttt{slc} 未接。}`）、L99 末句（「**仍未做**：`kltOpens`、`IsSlc`／`IsKlt`、$X_{f,g}\to B$ 的平坦性、…」）；
> `sec1.tex:75,96`（小 $t$ klt 窗口依赖 `\cite[Definition--Theorem~4.7]{KollarModuli}`（未形式化））；
> `sec3.tex:143`（`rem:delta3-source`）；`FutureWork.md` 与 `sync-notes.md:332`（「`kltOpens`／`IsSlc`／`IsKlt`／`Flat(X→B)`」）。
> 基础报告：`t4-proofs/03-klt-slc-openness.md`（628 行）。
> 相关笔记：`a3-extension-notes.md`（L120–140 B1/B2、L149–159 B4）、`a3-loci-notes.md`、`scout-notes.md` §2.7。

## ① 条件命题

### 三个必须分开的读法（先说清「在什么对象上」）

| 读法 | 对象 | 维数 | `slc` 的含义 | 仓里状态 |
|---|---|---|---|---|
| **(b) 曲线级** | $(E_b,0)$，$E_b=X_b\subset\mathbb{P}^2$ | 1 | 半正规 **且** `Diff` 系数 $\le1$ | 代数证书齐，**谓词缺** |
| **(b′) 平面对级** | $(\mathbb{P}^2,E_b)$ 或 $(\mathbb{A}^2,E_b)$ | 2 | 反伴随等价于 $(E_b,0)$ slc | 数值表逐行齐（`fiberLct`） |
| **(c) 三维对级** | $(X_{f,g},\ t\sigma+tc\,\pi^*\mathrm{div}\Delta)$ | 3 | 小 $t$ 窗口内的 klt / lc | 只有逐赋值差异（数值/权重） |
| **(a) 成员级** | $X_{f,g}$ 本身（参数基 $S$ 的纤维） | 3 | $(X_{f,g},0)$ / $\mathfrak{F}\subset\mathfrak{F}_{\mathrm{slc}}(d,\dots)$，$d=3$ | **无**（`kltOpens` 要的正是这个） |

**`kltOpens` 要的是 (a)+(c)，不是 (b)。** `kltOpens ⊆ weierstrassParamScheme = Spec ℤ[f,g]` 是**参数/系数基**上的开集，
`totalOpens = kltOpens ⊓ minOpens ⊓ D(\Delta)`（`Rules/WeierstrassOpenSubfunctorA3.lean:369–370` 的 `structure OpenKltMinLocus`，据报告 03 §1.2）。
把 (b) 的平面三次曲线判据当成 `kltOpens` 是**范畴错误**：$E_b$ 是 $\pi:X\to B$ 的纤维，不是 $X\to S$ 的纤维。

### 条件命题（中文）

> **定理 T4-SLC-fiber（条件形，纤维级）.** 设 $k$ 为域，$E_b$ 为短 Weierstrass 纤维（平面三次曲线），
> $\nu:\tilde E_b\to E_b$ 为正规化，$\mathrm{Diff}:=\sum_q d_q\,q$ 为正规化差异（约定 $\nu^*(K_{E_b})=K_{\tilde E_b}+\mathrm{Diff}$，
> $d_q=$ $\nu^*(\omega_{E_b})$ 的生成元在 $q$ 处的**极点阶**）。设 **(H1)**（scheme 级谓词层）成立。则
> $$\texttt{IsSlcFiber}\ \kappa(b)\ E_b \iff \bigl(E_b\ \text{半正规}\wedge \forall q,\ d_q\le1\bigr) \iff \text{Kodaira 型}\in\{I_n:\ n\ge0\},$$
> $$\texttt{IsKltFiber}\ \kappa(b)\ E_b \iff E_b\ \text{光滑} \iff \text{型}=I_0,$$
> $$\texttt{IsLcFiber}\ (\mathbb{P}^2,E_b)\ \text{在 } t=1 \iff \texttt{IsSlcFiber}\ (E_b,0) \iff \text{型}\in\{I_n:\ n\ge0\}.$$

> **定理 T4-SLC-open（条件形，族级）.** 设 $S$ 为约化局部 Noether 的 $\mathbb{Q}$-概形（**特征 0**），$\pi:X\to S$ 为态射，
> $\Delta$ 为 $X$ 上的有效 $\mathbb{Q}$-Weil 除子。设 **(H1)–(H6)** 成立（其中 (H3)(H4) 若未给出，则把「$\pi$ 平坦 / 有限表现 / 真 / 几何纤维纯维 $d$ / $K_{X/S}$ 在余维 1 处 $\mathbb{Q}$-Cartier / 无纤维含于 $\mathrm{Supp}\Delta$」作为定理的**前提**）。则
> $$\bigl\{\,s\in S:\ (X_{\bar s},\Delta_{\bar s})\ \text{是 slc}\,\bigr\}\quad\text{是 } S\ \text{中的 Zariski 开集},$$
> 且同样的陈述对 **klt**（严格差异）与 **lc**（非负差异）成立。等价地点态形式：
> $$\forall s_0\in S,\quad (X_{\bar s_0},\Delta_{\bar s_0})\ \text{slc}\ \Longrightarrow\ \exists\,U\subseteq S\ \text{Zariski 开},\ s_0\in U,\ \forall s\in U:\ (X_{\bar s},\Delta_{\bar s})\ \text{slc}.$$

> **推论 T4-SLC-kltOpens（把输入字段变成定理）.** 在上述 + **(H1)(H2)** 下，存在 `V : (weierstrassParamScheme).Opens` 使
> $$s.\mathrm{base}^{-1}(V)=\{\,p:\ \texttt{IsKltFiber}\ \kappa(p)\ (X_{s(p)})\ (t\sigma_{s(p)}+(tc)\,\pi^*\mathrm{div}\Delta_{s(p)})\,\}$$
> 对每个测试点 $s$ 成立，且极大性合取式 $\mathrm{Set.range}\,s.\mathrm{base}\subseteq V\iff$ 「处处成立」也成立。
> **因此 `kltOpens` 从 `OpenKltMinLocus` 的输入字段变成由点态开性算出的开集；`totalOpens` 与一切下游陈述自动升级。**

### Conditional statements (English)

> **Theorem T4-SLC-fiber (conditional form).** Let $k$ be a field, $E_b$ a short Weierstrass fibre (plane cubic),
> $\nu:\tilde E_b\to E_b$ its normalization, $\mathrm{Diff}=\sum_q d_q q$ the divisorial difference ($\nu^*(K_{E_b})=K_{\tilde E_b}+\mathrm{Diff}$).
> **Assume (H1). Then** `IsSlcFiber` $\iff$ ($E_b$ semnormal $\wedge\ d_q\le1\ \forall q$) $\iff$ Kodaira type $\in\{I_n:n\ge0\}$;
> `IsKltFiber` $\iff$ $E_b$ smooth $\iff$ type $=I_0$; and $(\mathbb{P}^2,E_b)$ is lc at $t=1$ $\iff$ $(E_b,0)$ is slc.
>
> **Theorem T4-SLC-open (conditional form).** Let $S$ be reduced, locally Noetherian, characteristic $0$; $\pi:X\to S$ proper, flat,
> locally of finite presentation, with geometric fibres of pure dimension $d$; $\Delta$ an effective $\mathbb{Q}$-Weil divisor with
> no fibre of $\pi$ contained in $\mathrm{Supp}\,\Delta$; $K_{X/S}$ $\mathbb{Q}$-Cartier at every codimension-$1$ point of $X$.
> **Assume (H1)–(H6). Then** $\{s\in S: (X_{\bar s},\Delta_{\bar s})\text{ is slc}\}$ is Zariski open in $S$, and likewise for klt and lc.
>
> **Corollary T4-SLC-kltOpens.** Under the above plus (H1)(H2), `kltOpens` is computed as an open set from pointwise openness,
> and the maximality conjunct holds — so `kltOpens` is discharged from an input field to a theorem.

### 结论强度

**纤维级（T4-SLC-fiber）= C2**：几何证书（多项式分解、吹起重数、权重、半正规粘合条件、$\nu^*K_C=K+p_1+p_2$）**全部已审计在仓里**，
缺的只是一个 scheme 级的 `IsSlcFiber`/`IsLcFiber`/`IsKltFiber` 谓词让这些证书能**组装成**「$(\mathbb{P}^2,E_b)$ lc」这一句。
**族级（T4-SLC-open）= C1**：依赖 Kollár *FoVG* Def–Thm 4.7 + 有界性 + `lct` 的 lsc + MMP；**无任何 vendor 支撑**。
**推论（T4-SLC-kltOpens）= C3（在 (H1)(H2) 之后）**：极大性 clause **已经免费**（见 Step S5），只差 (P1)+(O)。

## ② 假设清单 (H1)…(H6)

**(H1) scheme 级、可对几何纤维求值的 `IsSlc` / `IsKlt` / `IsLc` 谓词 + 基础词汇.**
需要可求值的 `Prop`：`S₂`、`G₁`（余维 1 Gorenstein / $K+\Delta$ 余维 1 $\mathbb{Q}$-Cartier）、**半正规**（Swan 判据 $b^2,b^3\in A\Rightarrow b\in A$）、
`Diff`（正规化差异，$d_q=$ 极点阶）、余维 1 的 $\mathbb{Q}$-Cartier、$\omega^{[m]}$。
*English:* scheme-level predicates `IsSlc` / `IsKlt` / `IsLc` with $S_2$, $G_1$, seminormality, `Diff`, $\mathbb{Q}$-Cartier-at-codim-1.
* 仓库对应：**几乎全无**。唯一的 klt 词汇是 `BirkarProblem6/Vendor/LogPairs.lean` 的
  `IsKlt (P : LogPair k n) : Prop := HasModelCalculus P ∧ ∀ M : BirationalModel P, ∀ p, 0 < logDiscrepancy M p`（`:344`，**已核**）与
  `IsLogCanonical`（`:351`，**已核**）、`IsKlt.isLogCanonical`（`:353`，**已核**）、`IsQFactorial`（`:362–363`）；
  `HasModelCalculus (P : LogPair k n) : Prop` 是 **`class` 且全仓无实例**（`:320`，**已核**；仓内唯一见证是 `Vendor/LogPairsWitness.lean` 的
  `normalVarietyC : NormalVariety ℂ 0`（`n=0`、`Spec ℂ`）；`coheight_specC_ne_one` 证余维 1 点集为空）——
  故 `IsKlt P` 在 $n=3$ 上**条件化且基本不可居留**（证明项要先给出 `HasModelCalculus P`）。
  **它是「域上、逐簇、对 `LogPair`」的谓词**：没有底 $S$、没有相对对象、没有族、没有「纤维 vs 总空间」的区分。
  **`IsSlc`、半正规、$S_2$、$G_1$、`Diff`、$\mathbb{Q}$-Cartier 一概不存在**（全仓 0 次出现）。
  gln 侧的 `TauCeti.AlgebraicGeometry.{IsLogCanonicalOn, IsKltOn, IsPltExceptional}`（`I:\gln-repo\fp\analytic_logdisc.lean` L408/423/437，**未移植**）
  是**赋值族级**的抽象谓词（对一切 $e\in S$ 若 center $e$ 与 $V$ 交非空则 $0\le1+a_0 e-\mathrm{mult}_e\Delta$），
  带 `IsKltOn.isLogCanonicalOn`、`mono_set`、`mono_valuations`、`combo`（凸性）与两个 $\mathbb{P}^1$ 坐标权玩具例（`finTwoCoordMult` L967/975/1009/1016）；
  **只提供词汇，不含开性，不能 discharge `kltOpens`**。
* 若缺 → 形式化代价：**P-词（40–70 条声明，1–2 轮，风险低）** —— 纯谓词管道，无几何。
  `S₂`、`G₁`、半正规、边界系数、$\mathbb{Q}$-Cartier-at-codim-1 可先用**明确的**局部环性质写；
  `Diff`-公式先按 $\nu^*K=K+\mathrm{Diff}$ 的除法器形式写 **Statement**，不必先证一般理论。
  配基础 API（`IsKltFiber → IsSlcFiber`、`IsSlcFiber → IsLcFiber`、正规 $\Rightarrow$ ($S_2\wedge G_1\wedge$ 半正规)、光滑 $\Rightarrow$ klt、单调性、空 $\Delta$ 特例）。

**(H2) 族谓词 / 相对对 + 几何纤维求值.** 存在 `IsSlcFamily S π Δ`（Flat + lfp + Proper + 逐点几何纤维求值）与相对 `LogPair`。
*English:* the family-level predicate and relative pairs with geometric-fibre evaluation.
* 仓库对应：**无**。`kltOpens` 目前是 `OpenKltMinLocus` 的**输入字段**
  （`Rules/WeierstrassOpenSubfunctorA3.lean:360–364`，据报告 03 §1.2）。
* 若缺 → 形式化代价：**（P2）30–60 条，1 轮**；再乘上 (H3)。

**(H3) 族层 `Flat`（粘合族对一般基）.** `Flat (X → S)`（$X$ 为粘合 Weierstrass 族、$S$ 一般基）。
*English:* the glued family is flat over a general base.
* 仓库对应：**只有卡层** —— `weierstrassCubicPoly_quotient_flat`（仿射卡 $R[x,y]/(y^2-x^3-fx-g)$ 对 $R$ 平坦，关于 $y$ 首一，作为 $R[x]$-模自由）、
  `weierstrassDiscriminantUniv_quotient_flat`、`weierstrassCoeffStructure_flat`、`isRelativeEffectiveCartier_comap_of_flat`、
  `Rules/CartierZeroDivisorSum.flat_ker_mul_subschemeι_comp`；
  以及 `CommonAmbientSecDisc.flatπ`（`Rules/WeierstrassCommonAmbientRule.lean:595`，**把 `Flat π` 当输入字段**）。
  **无**粘合 `Flat`。且 `X_{f,g}` 的 9 卡粘合模型只在 $k$ 是域时构造过。
* 若缺 → 形式化代价：**Part-1：10–20 条声明，1 轮，风险低–中**（卡覆盖 + `Flat` 对源 Zariski 局部
  `HasRingHomProperty.instIsZariskiLocalAtSource` + 局部化保持平坦）。
  **这把 `CommonAmbientSecDisc.flatπ` 从输入字段降为可选输入。**
* **注意三个 `Flat` 不可互推**（见 §1 (H2) 与附录 C 第 4 条）。

**(H4) `ω` 沿总空间奇异轨迹的余维 1 可逆性 / $\mathbb{Q}$-Gorenstein 性.** 
$K_{X/S}$ 在**每个**余维 1 点 $\mathbb{Q}$-Cartier（不只 $X^{sm}$ 上）。
*English:* $\omega_{X/S}$ invertible in codimension $1$ along the singular locus of the total space.
* 仓库对应：**只有 $X^{sm}$ 上** —— `weierstrass_smoothLocus_omega_iso_unit`、`weierstrass_smoothLocus_isLocallyRankOne`、
  `weierstrass_smoothLocus_omega_classOf_eq_zero`、`affineSmoothRing_omega_basis_one`/`_zero`、`infinitySmoothRing_omega_basis`
  （`WeierstrassRelativeCanonicalSmooth.lean:2812` 起，**已核**，任意交换环 $R$，含 char 2/3）——
  **但该文件在工作区未跟踪，尚未并入 main**（`git status --short` 显示 `?? BirkarProblem6/StringTheory/WeierstrassRelativeCanonicalSmooth.lean`，**本汇编已核**）。
  `affineJacobian W 0 = affineJacobian W 1 = 0` 的轨迹上**没有** `G₁`。
* 若缺 → 形式化代价：**沿 `affineJacobian = 0` 的余维 1 Gorenstein**（30–60 条 + 需更多基变）；**中**。
* **这是从 C1 到 C2 的最近一格**（因为它是纯局部代数，不需要 MMP）。

**(H5) Kollár 式开性（*FoVG* Def–Thm 4.7）+ 有限解消的一致铺开 + 有界体积.** 
lc / klt / slc 在平坦族中开；局部稳定性（bounded volumes + 半连续）；以及「单纤维的解消能否在邻域上铺开」（boundedness + Noether 逼近）。
*English:* Kollár-style openness / local stability for families of log pairs.
* 仓库对应：**无**，且**无 vendor 支撑**：`Ports/{Adjunction,Intersection,Kodaira}` 来自 `AxiomMath/MMP`，**没有 klt**；
  `AxiomMath/MMP` 的 `Singularities/{Slc,Deminormal,Semismooth,Snc}/**` 被 Stacks 阻塞（`scout-notes.md` §2.7）；
  gln 无 slc；`openai/math` 只有逐簇 `IsKltBoundary`（`NumericalDimension/{KltMembers,LocalKltMembers,…}`）
  与 `ResolutionOfSingularities/{Desingularization,MarkedIdeal,Excellence}.lean` 的解消**存在性**，**无开性**。
* 标准定理点名：**Kollár, *Families of Varieties of General Type*, Cambridge Tracts 231 (2023),
  Definition–Theorem 4.7** —— **编号未联网核对**（本汇编只按数学内容写出要证的定理形状，**不声称与 4.7 逐字对应**）。
  另注：**不要把 Kollár–Mori 当作依据**（KM 里没有族层开性定理；应引 Kollár 的专著）。
* 若缺 → 形式化代价：**月级、极高、未闭合**（需 Hironaka 一致版 + 有界性 + `lct` lsc + $S_2$ 开性）。**不要排期。**

**(H6) `lct` 的构造性 / 下半连续 + ACC.** 
$\operatorname{lct}$ 在平坦族上可构造且下半连续；ACC（值集在递增方向上良序）。
*English:* constructibility + lower semi-continuity of $\operatorname{lct}$, and ACC.
* 仓库对应：**无**。与 §5 的 (H3) **同一条**（附录 A 的 A11/A12）。
* 标准定理点名：**de Fernex–Ein–Mustaţă 一线**（构造性 + lsc）；**Hacon–McKernan–Xu**（ACC）—— **均未联网核对**。
* 若缺 → 形式化代价：**不可行（当前库）**。

**假设条数 = 6**（(H1)–(H6)）。

## ③ 逐步证明

编号 S1–S9（归约与纤维级）+ K1–K5（族级三步框架 + 接线）。

### S 段：纤维级（**几何证书齐、只差谓词**）

**S1（归约：`slc` 拆成五件互相独立的开条件）.** 按 Kollár 的定义，$(Y,\Delta)$ slc $=$ ①$S_2$ ②$G_1$（余维 1 Gorenstein / $K+\Delta$ 余维 1 $\mathbb{Q}$-Cartier）
③半正规 ④余维 1 处 lc ⑤半正规化上的 $K$-公式与 lc（$K_{Y^{sn}}+\Delta^{sn}+\mathrm{Diff}=\rho^*(K_Y+\Delta)$，且 $(Y^{sn},\Delta^{sn}+\mathrm{Diff})$ lc）。
⑤ 里就包含「$\mathrm{Diff}$ 系数 $\le1$」那一半，与 ③ 是**两件**事。
对 $\Delta=0$ 且 $\dim Y=d$：
* $d=1$、$Y$ 约化时 ①②④ **自动**（约化 1 维 $\Rightarrow$ Cohen–Macaulay $\Rightarrow S_2$；余维 1 点局部环是域 $\Rightarrow$ Gorenstein $\wedge$ lc），
  于是 **$(Y,0)$ slc $\iff$ $Y$ 半正规 $\wedge$ $\mathrm{Diff}$ 系数 $\le1$**；
* $d=3$（我们的成员 $X_{f,g}$）时 ①②③④⑤ **都不自动**，**这就是硬墙所在**。
因此「开性定理」实际要主张五句独立的话，各自都是一个 open 条件。
*依据*：**`[H]`(H1) + `[D]`**（Kollár 的定义本身，**未联网核对**）。

**S2（$d=1$ 的两个条件是独立的 —— `IV` 是活样本）.** 
`IV` 的普通三重点 $k[[x,y]]/(xy(x+y))\subset k[[t]]^3$（像 $\{(f_1,f_2,f_3): f_1(0)=f_2(0)=f_3(0)\}$）是**半正规**的：
若 $b^2,b^3\in A$，令 $c_i=f_i(0)$，则 $c_1^2=c_2^2=c_3^2$ 且 $c_1^3=c_2^3=c_3^3$ 迫使 $c_i$ 全等，故 $b\in A$。
但 $\nu^*(\omega_C)$ 在三条分支上各是**二阶极点**（$\eta=dx/F_y=dx/(x^2+2xy)$，在 $x=0$ 上用 $dy/y^2$），
即 $\mathrm{Diff}=2Q_1+2Q_2+2Q_3$，系数 $2>1$ ⟹ **不 lc ⟹ 不 slc**。与 $\operatorname{lct}=2/3<1$ 一致 ✓。
同理 $II$（$\mathrm{Diff}=2Q$，$\operatorname{lct}=5/6$）、$III$（两分支各 $2Q_i$，$\operatorname{lct}=3/4$）都是系数超界的失败；
$I_1$（node）是 $\mathrm{Diff}=p_1+p_2$，系数恰为 $1$ ⟹ lc ⟹ slc；$I_n\ (n\ge2)$ 在每个结点处 $1+1$ ⟹ slc。
*依据*：**`[D]`（Swan 判据 + 极点阶手算）+ `[R]`（`nodal_mem_range_iff_eval_eq`、`nodal_residue_sum_zero`）+ `[H]`(H1)**。
**这正好是仓里 `fiberLct` 表的分界线**：`fiberLct = 1` 的恰好是 $I_n$。**已审计数值与几何判据逐行一致** —— 这是本项最扎实的一条事后核对。

**S3（逐类型的三个判据 —— 全表）.** 
$$\begin{array}{c|c|c|c|c|c|c|c}
\text{型} & \text{既约} & \text{半正规} & \mathrm{Diff}\le1 & (E_b,0)\ \text{slc} & (E_b,0)\ \text{klt} & (\mathbb{P}^2,E_b)\ \text{lc} & \texttt{fiberLct}\\\hline
I_0 & \checkmark & \checkmark & \checkmark & \checkmark & \checkmark & \checkmark & 1\\
I_n(n\ge1) & \checkmark & \checkmark & \checkmark & \checkmark & \times & \checkmark & 1\\
II & \checkmark & \times & \times\ (2Q) & \times & \times & \times\ (1>5/6) & 5/6\\
III & \checkmark & \times & \times\ (2Q_1+2Q_2) & \times & \times & \times\ (1>3/4) & 3/4\\
IV & \checkmark & \mathbf{\checkmark} & \times\ (2+2+2) & \times & \times & \times\ (1>2/3) & 2/3\\
I_n^* & \times & \times & \times & \times & \times & \times & 1/2\\
IV^* & \times & \times & \times & \times & \times & \times & 1/3\\
III^* & \times & \times & \times & \times & \times & \times & 1/4\\
II^* & \times & \times & \times & \times & \times & \times & 1/6
\end{array}$$
三条容易记错、必须写明的：**尖点 $II$ 作为曲线不 slc**（$k[t^2,t^3]\not\ni t$ 而 $t^2,t^3\in$，Swan 判据失败；且 $\mathrm{Diff}$ 系数 2），
同时 $(\mathbb{A}^2,E_b)$ 在 $t=1$ 处**也不 lc**（$\operatorname{lct}=5/6<1$）；**$II$ 也不 klt at $t=1$**（$1>5/6$），
「尖点处 $(\mathbb{A}^2,E_b)$ 是 klt」是**错**的，正确的是 $(\mathbb{A}^2,tE_b)$ 对 $t<5/6$ klt；
**$IV$ 是「半正规但非 slc」的活样本**，不要用半正规当 1 维 slc 的充要条件。
*依据*：**`[D]` + `[R]`（`KodairaFiber.fiberLct` 表，见 §5 ④(3) 逐项验算）+ `[H]`(H1)**。

**S4（反伴随半边：曲线级 $\iff$ 平面对级）.** $E_b$ 是 $\mathbb{P}^2$ 的 Cartier 除子，$K_{\mathbb{P}^2}+E_b|_{E_b}=K_{E_b}$ ⟹ 对 $\Delta=0$ 有 $\mathrm{Diff}=0$，
故 $(\mathbb{P}^2,E_b)$ lc $\iff$ $(E_b,0)$ slc。这与仓里 `fiberLct` 表逐行一致：
`fiberLct = 1` $\iff$ $I_n$ $\iff$ $t=1$ 处 $(\mathbb{A}^2,tE_b)$ 仍 lc；`fiberLct < 1` $\iff$ 七类奇异非乘性型 $\implies t=1>\operatorname{lct}\implies$ 不 lc。
显式证书（仓里**有**）：`node_log_discrepancy_and_klt_iff : (0<1-t ∧ 0<2-2t) ↔ t<1`（$I_1$，1 次吹起）、
`cusp_log_discrepancies_and_klt_iff : … ↔ t<5/6`（$II$，3 次吹起，拉回重数 $2,3,6$）、
`tacnode_log_discrepancies_and_klt_iff : … ↔ t<3/4`（$III$，2 次吹起）、
`triple_point_log_discrepancy_and_klt_iff : … ↔ t<2/3`（$IV$，1 次吹起）、
`du_val_star_weighted_discrepancies`（加权吹起 `weightedBlowupLogDisc`）：$1-2c,1-3c,1-4c,1-6c$
即 $I_0^*\mapsto1/2$、$IV^*\mapsto1/3$、$III^*\mapsto1/4$、$II^*\mapsto1/6$；
汇总成 `KodairaFiber.fiberLct`：$I_n\mapsto1$（**所有 $n\ge0$**）、其余七类 $<1$。
*依据*：**`[R]`**（`StringTheory/BlowupLogDiscrepancy.lean:60–160, 167–190, 196–236`，据报告 03 附录；`BlowupLogDiscrepancy.lean:208,219,235,241` **本汇编已核**）。
**校验四个 `*_and_klt_iff` 在 $t=1$ 处**：$I_1$：$1-t=0\not>0$ ⟹ klt 失败，但 $2-2t=0\ge0$ ⟹ lc 成立 ⟹ slc ✓；
$II$：$1-t<0$ 且 $1-\frac65t<0$ ⟹ 连 lc 都失败 ✓（$\operatorname{lct}=5/6<1$）；$III$：$\operatorname{lct}=3/4<1$ ⟹ 失败 ✓；
$IV$：$\operatorname{lct}=2/3<1$ ⟹ 失败 ✓。**全部与表一致。**

**S5（纤维级的 K3 窗口）.** K3（$\sum\operatorname{ord}\Delta=24$）时 $0\le t<\min\{1,1/(60c)\}$ ⟹ $(X,tD_c)$ 处处 klt
（`ftheory_k3_uniform_klt_bound`）；锐性在 $t=1/10$（$II^*$ 取等，`ftheory_k3_c16_sharp_lc_at_one_tenth`）。
*依据*：**`[R]`**（`BlowupLogDiscrepancy.lean:286+`，据报告 03 附录）。
**注意**：这是**逐赋值差异**结论，**不是**族定理（`sec3.tex` 的 `rem:delta3-source` 自陈）。

### K 段：族级（三步框架，各自一道墙）

**K1（第 1 步：$G_1$ / $\omega$ 可逆是开的）.** 设 $S=\operatorname{Spec}A$、$A$ 局部 Noether、特征 0、光纤 $X_0=X_{\bar s_0}$ 假设 $(X_0,\Delta_0)$ slc。
$\omega_{X/S}$ 是凝聚层；「在纤维的每个余维 1 点可逆」是「余维 1 处 $\omega\otimes\kappa(x)$ 维数为 1 且生成」，
由 Nakayama + 上/下半连续（$\dim(\omega\otimes\kappa(x))$ 上半连续、生成性开）在 $S$ 上开；
用 $\pi$ 真把坏轨迹投成 $S$ 的闭集，与 $X_0\subset$ 好轨迹矛盾 ⟹ 得邻域。
*依据*：**`[H]`(H4) + `[H]` 经典定理（相干层基变 / Nakayama / 上半连续；**未联网核对**）+ `[D]`**。
**需要的机器涉及 $\omega$ 的相干基变**。本仓只有**两项复形**级的半连续（`Ports/Gln/FibreSections/ResidueUpperSemicontinuity.lean`，PR #106），**不足**。
**墙**：相干层基变的一般理论在库内缺。

**K2（第 2 步：lc 那半边 —— 差异半连续；两条标准路线）.** 
* **(a) Kollár 式**：在邻域上取 $(X,\Delta)$ 的对数解消 $\sigma:Y\to X$；因 $(X_0,\Delta_0)$ slc，沿纤维上的差异
  $a(E)=1+\operatorname{ord}_E(K_{Y/S}-\sigma^*(K_{X/S}+\Delta))$ 非负（严格正）。对 $Y$ 上每个 $E$，$\operatorname{ord}_E$ 是局部环上的
  $\mathbb{Z}$-值函数（在系数数据上是取整线性）。取有限个 $E$ 就能封住纤维上的所有中心 ⟹ 在邻域上仍非负。
  **墙**：$E$ 的一致性（单纤维的解消能否在邻域上「铺开」）需要**有界性 + Noether 逼近** —— 这正是 Kollár *FoVG* 的内容。
* **(b) 半连续式**：$\operatorname{lct}$ 在族上**下半连续且可构造**（Ambro / de Fernex–Ein–Mustaţă 一线），以及 **Hacon–Xu** 的 ACC。
  由 lsc：$\{s:\operatorname{lct}(X_{\bar s},\Delta_{\bar s})>1\}$ 开 ⟹ **klt 轨迹开**。
  对 lc（$\operatorname{lct}\ge1$）还需一句「lc 是开条件」，这是 Kollár 的定理，**不是 lsc 的直接推论**（$\{\operatorname{lct}\ge1\}$ 是开集之交，不自动开）。
*依据*：**`[H]`(H5)(H6) + `[H]` 经典定理（**未联网核对**）+ `[D]`**。

**K3（第 3 步：$S_2$ + 半正规 + `Diff` 界在平坦族中开）.** 
* 半正规与 `Diff` 界要**分开**处理：半正规是 Swan 型条件，在族上由正规化的铺开得到；
  `Diff` 界是整/半整值函数的不等式（$d_Q\le1$），由整值线性函数的半连续性得到。两者都**不含 $S_2$**。
* $S_2$：**单看不是开条件**；Kollár 的办法是先由**有界的体积**（slc + 体积落在 DCC 集合）把族归约到「局部稳定」
  （*FoVG* Def–Thm 4.7 的角色），再加体积半连续（$h^0$ 那一类）才得到 $S_2$。
* 仓里关于 $h^0$ 的两项复形半连续（`isClosed_setOf_le_fibreH0`、`isOpen_setOf_lt_fibreH0`，PR #106）是**这一步的远亲**，不是它本身。
*依据*：**`[H]`(H5) + `[R]`（PR #106 的两项复形半连续，作为「远亲」）+ `[D]`**。

**K4（把 K1–K3 拼成开性定理）.** K1 给 $G_1$ 的开邻域，K2 给 lc 半边的开邻域，K3 给 $S_2$ + 半正规 + `Diff` 界的开邻域；
五者之交（S1 的五件）是 $s_0$ 的开邻域，其上 $(X_{\bar s},\Delta_{\bar s})$ slc。⟹ T4-SLC-open。
*依据*：**`[D]` + `[H]`(H1)(H4)(H5)(H6)**。

**K5（与 `kltOpens` 的接线 —— 这一步今天就能写）.**
```
给定 (H1) 一个可求值的纤维/成员谓词  F(s) := IsKltFiber κ(s̄) (X_s̄) (t σ_mod + tc π^* Δ_mod)
且给定 (H4)+(H5) 的 F 的开性
则 F 关于基变稳定（几何纤维在基变下逐点对应，纯集合论事实，一行）
则 gln 的 exists_opens_forall_range_subset_iff_eq_univ_of_forall_isOpen 给
   V : weierstrassParamScheme.Opens  使  s.base ⁻¹' V = {p | F(p)}  对每个测试点 s 成立，
   且  Set.range s.base ⊆ V ↔ F 处处成立（极大性）
故 kltOpens := V 从「输入字段」变成「由点态开性算出的开集」，
   而 OpenKltMinLocus.totalOpens、literal_a3_on_smooth_min_locus 等一切依赖它的陈述自动升级。
「任何更大者都不行」由 WeierstrassA3Maximality.opens_le_of_forall_range_subset_spec 给出（已证）。
```
*依据*：**`[R]`（`GlnLocallyClosedLocus.exists_opens_forall_range_subset_iff_eq_univ_of_forall_isOpen`、
`WeierstrassA3Maximality.exists_opens_forall_preimage_eq_of_opens`、
`exists_comp_ι_eq_iff_preimage_eq_univ`、`opens_le_of_forall_range_subset_spec`、`multBaseOpens_maximal`（PR #105）；
`Rules/WeierstrassOpenSubfunctorA3.lean:360–364, 369–370`）+ `[H]`(H1)(H4)(H5) + `[D]`**。
**第二合取式（极大性 clause）已经免费** ⟹ 只缺 (P1)+(O)。

## ④ 数值 / 一致性核对（把算术写出来）

**(1) 十类 `fiberLct` 表（与 §5 ④(3) 同一张表，此处按 $(E_b,0)$ slc 的判据再排一次）.**

$$\begin{array}{c|cccccccccc}
\text{型} & I_0 & I_n & II & III & IV & I_0^* & I_n^* & IV^* & III^* & II^*\\\hline
\operatorname{ord}\Delta & 0 & n & 2 & 3 & 4 & 6 & n+6 & 8 & 9 & 10\\
\texttt{fiberLct} & 1 & 1 & 5/6 & 3/4 & 2/3 & 1/2 & 1/2 & 1/3 & 1/4 & 1/6\\
\texttt{deltaLct} & 1/0 & 1/n & 5/12 & 1/4 & 1/6 & 1/12 & \tfrac{1/2}{n+6} & 1/24 & 1/36 & 1/60\\
\text{`t=1` 处 lc?} & \checkmark & \checkmark & \times & \times & \times & \times & \times & \times & \times & \times\\
\text{(1D) slc?} & \checkmark & \checkmark & \times & \times & \times & \times & \times & \times & \times & \times\\
\text{(1D) klt?} & \checkmark & \times & \times & \times & \times & \times & \times & \times & \times & \times
\end{array}$$
判据：`t=1` 处 lc $\iff$ $\texttt{fiberLct}\ge1$；`deltaLct` 逐项已在 §5 ④(3) 验算（$5/6\div2=5/12$、$3/4\div3=1/4$、$2/3\div4=1/6$、
$(1/2)\div6=1/12$、$(1/3)\div8=1/24$、$(1/4)\div9=1/36$、$(1/6)\div10=1/60$ ✓）。
$I_0^*$ 的 `deltaLct` $=1/12$ 与 $1/60$ 地板的关系：$1/12>1/60$ ✓；$II^*$ 的 $1/60$ 是最小 ✓。

**(2) 四个 `*_and_klt_iff` 的门槛数与 `deltaLct` 的交叉吻合.**
* $I_1$：门槛 $t<1$（`node_log_discrepancy_and_klt_iff`），而 $\textttdeltaLct(I_1)=1/1=1$ ✓ **同一个数**。
* $II$：门槛 $t<5/6$（`cusp_log_discrepancies_and_klt_iff`），与 $\texttt{fiberLct}(II)=5/6$ ✓ 一致。
* $III$：$t<3/4$ ⟷ $\texttt{fiberLct}=3/4$ ✓。
* $IV$：$t<2/3$ ⟷ $\texttt{fiberLct}=2/3$ ✓。
* 星号四类：`du_val_star_weighted_discrepancies` 给 $1-2c,1-3c,1-4c,1-6c$ ⟹ 门槛 $c<1/2,1/3,1/4,1/6$ ⟷ $\texttt{fiberLct}=1/2,1/3,1/4,1/6$ ✓
  （$I_0^*\leftrightarrow1/2$、$IV^*\leftrightarrow1/3$、$III^*\leftrightarrow1/4$、$II^*\leftrightarrow1/6$）。
**八个门槛与八个 `fiberLct` 值逐一对上 —— 这是本项最好的一条自检。**
几何理由：星号型是加权吹起（权重 $1/2,1/3,1/4,1/6$）的差异，而 `fiberLct` 就是那个权重。

**(3) 半正规 / `Diff` 的四个算例.**
* $II$（尖点）：级数环 $k[t^2,t^3]$；$t^2,t^3\in$ 但 $t\notin$ ⟹ Swan 判据失败 ⟹ 非半正规 ✓。$\mathrm{Diff}=2Q$，系数 $2>1$ ✓。
* $III$（双切）：$k[[u,v]]/(v^2-u^4)$，$b=(u,0)$ 有 $b^2,b^3\in A$、$b\notin A$ ⟹ 非半正规 ✓。两支各 $2Q_i$ ✓。
* $IV$（三重点）：$k[[x,y]]/(xy(x+y))$，见 S2 ⟹ **半正规** ✓；$\mathrm{Diff}=2Q_1+2Q_2+2Q_3$，系数 $2>1$ ⟹ 仍不 slc ✓。
* $I_1$（结点）：`nodal_mem_range_iff_eval_eq`（$P\in\operatorname{range}\nu\iff P(\alpha)=P(-\alpha)$，**字面就是半正规的粘合条件**）；
  `nodal_diff_partial_fraction`（$\frac{1}{t^2-c}=\frac{1/2\alpha}{t-\alpha}+\frac{-1/2\alpha}{t+\alpha}$）；
  `nodal_residue_sum_zero`（两简单极点留数和 $0$ ⟹ $a(p_1)=a(p_2)=0$，即 $\nu^*K_C=K_{\tilde C}+p_1+p_2$）⟹ $\mathrm{Diff}=p_1+p_2$，系数恰 $1$ ✓。
* $I_n\ (n\ge2)$：每个结点处 $1+1$ ⟹ 系数 $\le1$ ⟹ slc ✓。
* **$I_0$**：光滑 ⟹ 半正规 $\wedge$ $\mathrm{Diff}=0$；且 klt；仓里 `weierstrass_smooth_I0_every_point_smooth_chart`（据报告 03 §3 S2）。
*依据*：**`[R]`（`nodal_normal_form`、`nodalNormHom : nodalCubicRing k c →+* k[t]`、`nodalNormHom_injective`、
`nodal_mem_range_iff_eval_eq`、`nodalConductor`/`mem_nodalConductor_iff`、`nodalPreimageEquiv : k[t]/(t^2-c) ≃+* k × k`、
`nodal_pullback_du`、`nodal_diff_partial_fraction`、`nodal_residue_sum_zero`，均在 `Rules/WeierstrassNodalSLC.lean`，PR #95）**
（据报告 03 §2.1；本汇编未亲核这些行号，**标注为「据报告 03」**）。

**(4) 深度对与七个短式分层（数值一致）.** 七个短式 Kodaira 分层的深度对
$$II:(1,1),\ III:(1,2),\ IV:(2,2),\ I_0^*:(2,3),\ IV^*:(3,4),\ III^*:(3,5),\ II^*:(4,5).$$
`uslc := depthBaseOpens F G 2 3`（`Rules/WeierstrassKodairaStrata.lean:933`，**已核**）的夹逼链：
$$\texttt{depthBaseOpens}\ 1\ 1\ \le\ \texttt{uslc}\ \le\ \texttt{minOpens46},$$
严格性由两对见证 $(s,st)$、$(s^2t^2,s^3t^2)$ 给（`depthBaseOpens_one_one_lt_uslc`、`uslc_lt_minOpens46`；
`depthBaseOpens_one_one_le_uslc` 在 `:955`，**已核**；`uslc_isOpen` 在 `:939`，**已核**）。
`minOpens46 = depthBaseOpens F G 4 6`（`minOpens46_eq_depthBaseOpens`，`depthBaseOpens` 在 `:181`，**已核**；`minOpens46` 在 `WeierstrassFamilySlcAndLiteralA3.lean:1410`，**已核**）。
**校验 `uslc` 的语义**：深度对 $<(2,3)$ 的型即 $(1,1),(1,2),(2,2)$ = $II,III,IV$ —— 故
`uslc` **仍允许 $II/III/IV$ 型纤维点**，**它不是 slc 轨迹**。这一点是 S7 否决论证的核心。
**另一条**：`depthBaseClosed_iUnion_bad_eq` 证「把七个闭包络并起来求补」会**坍塌成 `depthBaseClosed 1 1`**
（即朴素做法恰好给出 $I_0\cup I_1$ 的深度 $(1,1)$ 补集，而不是 slc 轨迹）。
*依据*：**`[R]`**（据报告 03 §2.1 与 §3 S7；**行号 `:181`/`:933`/`:939`/`:955` 本汇编已核**）。

**(5) `fiberLct` 与 `deltaLct` 是**字段**，不是定理（形式化强度核对）.** 
`KodairaFiber.ordDelta`（`BlowupLogDiscrepancy.lean:208`，**已核**）、`KodairaFiber.fiberLct`（`:219`，**已核**）、
`KodairaFiber.deltaLct k := k.fiberLct / (k.ordDelta : ℚ)`（`:235–236`，**已核**）**都是 `def`（字面值）**。
`sec3.tex:60` 自己承认「**纤维 lct 作为字段直接定义**，全局几何 lct 下确界等同属经典 Kodaira 输入而未在 Lean 重证」。
⟹ **「十类 lct 已形式化」应读成「十类的 ℚ 值表与吹起/权重算术已形式化」**，不是「几何 lc 判据已形式化」。
*依据*：**`[R]`（三条 `def`，本汇编已核）+ `[D]`**。

**(6) 类型层与数值层未合并（两条独立线）.** 
`Ports/Gln/Kodaira/*`（12 文件 / 222 声明，PR #102）有 `Kodaira`（8 构造子）、`Kodaira.components`
（$I\,0\mapsto1$、$I\,(n+1)\mapsto n+1$、$II\mapsto1$、$III\mapsto2$、$IV\mapsto3$、$Istar\,n\mapsto n+5$、$IVstar\mapsto7$、$Obj13\mapsto8$、$IIstar\mapsto9$）、
`Kodaira.depth`、`Tate`、`Reach`/`Depth`/`Star`、`IsType.unique`、`tate_exists`、`index_eq_of_tate`；
桥 `toKodairaFiber`（`Ports/Gln/Kodaira/FiberBridge.lean:74`）与 9 条 `rfl` 对应
（`ordDelta_toKodairaFiber_I`（`:127`，**已核**）、`_II`（`:130`，**已核**）、`_III`（`:132`）、`_IV`（`:134`）、`_Istar`（`:136`）、
`_IVstar`（`:139`）、`_Obj13`（`:141`）、`_IIstar`（`:143`）、`depth_II`/`depth_III`/…（`:146`–`:163`，**均已核**））。
**诚实边界**：类型层与 `lct` 数值层**未合并成一条定理**（`sec3.tex:63` 自陈）；
「`Tate π V T c` 且极小 ⟹ 纤维是 `toKodairaFiber T`」的**几何桥没有建**（gln 端口只数 good 纤维的分量，`FutureWork.md:40`）。
*依据*：**`[R]`（`FiberBridge.lean` 的几条，本汇编已核）+ `[D]`**。

**(7) `G₁` 的两个生产者（$I_0\cup I_1$ 上齐）.** 
`I1_discriminant_and_total_space_smooth`（沿 $I_1$ 总空间光滑、$I_1$ 结点不在总空间奇点里）
+ `weierstrass_smoothLocus_omega_iso_unit`（$X^{sm}$ 上 $\omega_{X/S}\cong\mathcal{O}$，`WeierstrassRelativeCanonicalSmooth.lean:2812`，**已核**，**未跟踪**）
+ `I_0 ∪ I_1` 的二择一 `smoothOrNodal16_fiber_dichotomy`。
⟹ **$I_0\cup I_1$ 上 `G₁` 是齐的**；`isFiberSLC_smoothOrNodal`（`Rules/WeierstrassFamilySlcAndLiteralA3.lean:2719`，**已核**）
在 `(I_0 ∪ I_1)` 开轨迹上把「逐纤维 slc」由算术升为陈述（`singLogDisc`/`sectionLogDisc`/`fiberBoundaryLogDisc`）。
*依据*：**`[R]`**（据报告 03 §2.1 与 §3 S6 Part-2；行号 `:2719` 本汇编已核）。

**(8) 一条**否决论证**（为什么不能用分层拿开性）.** 
「既然 (b)/(b′) 的几何齐了，能否直接在系数基 $\operatorname{Spec}\mathbb{Z}[f,g]$ 上把 $\{p:\text{纤维点全是 slc 型}\}$ 证成开集？」
**不能，且命题本身不成立（按现有数据）。** 理由：
slc 型轨迹 $=D(\Delta)\cup\bigcup_{n\ge1}I_n$-层；非 slc 型 $=II\cup III\cup IV\cup I_0^*\cup\dots\cup II^*$，
这是**七个局部闭分层**的并（`Rules/WeierstrassKodairaStrata.lean` 的分层是 `isLocallyClosed_*`，**不是闭**）。
局部闭集在真投影下的像是**可构造的**（Chevalley，**未联网核对**），不保证开也不保证闭。
仓里 `depthBaseClosed_iUnion_bad_eq` 已证「把七个闭包络并起来求补」会坍塌成 `depthBaseClosed 1 1`。
另一方面 `uslc = depthBaseOpens F G 2 3` 是**真开集**，但它只排除深度 $\ge(2,3)$，故**仍允许 $II/III/IV$**（深度对 $(1,1),(1,2),(2,2)$ 全 $<(2,3)$）。
⟹ **开性必须来自 (O) 那条定理，不能来自分层。**
唯一「严格开且与 klt 有关」的现成集是 $D(\Delta)$（光滑纤维）与 $D(f)\cup D(g)$（$I_0\cup I_1$），
而 $D(f)\cup D(g)$ 上 slc 是**无条件真**的（`smoothOrNodal16_fiber_dichotomy` + S3）。
这就是「能立即落地的开性结论」的全部：**限定在 $S_{I_0\cup I_1}$ 上，逐纤维 slc 是定理；一般 `kltOpens` 不是。**
*依据*：**`[R]` + `[D]` + `[H]` 经典定理（Chevalley 可构造性，**未联网核对**）**。

## ⑤ 三行 open / 假 声明

1. **哪一句是「假」的**：**四条**，都是语义/口径级的硬错：
   (a)「**半正规就够**（1 维 slc $\iff$ 半正规）」是**假的** —— `IV` 的普通三重点半正规但 `Diff` 系数为 $2$，不 slc（S2、④(3)）；
   (b)「**尖点处 $(\mathbb{A}^2,E_b)$ 是 klt**」是**假的**（$t=1>5/6$）；正确的是 $(\mathbb{A}^2,tE_b)$ 对 $t<5/6$ klt；
   (c)「**`uslc = depthBaseOpens F G 2 3` 是 slc 轨迹**」是**假的**（它仍允许 $II/III/IV$，④(4)）；
   (d)「**PR #106 的纤维 $h^0$ 上半连续能推 `kltOpens`**」是**假的**（`isClosed_setOf_le_fibreH0` 与 klt 开性**同形不同物**）。
   另有一条**范畴错误**要写死：(e)「把 (b) 的平面三次曲线判据当成 `kltOpens`」是错的 —— $E_b$ 是 $\pi:X\to B$ 的纤维，不是 $X\to S$ 的纤维（① 表）。
2. **哪一句确实 open**：**(P)(F)(O) 三件**：scheme 级可求值谓词（(H1)）、粘合族的 `Flat`（(H3)，可做但未做）、**开性本体（(O)，(H5)(H6)）**；
   以及 Kollár 局部稳定性（*FoVG* Def–Thm 4.7）、$S_2$ 在平坦族中的开性、$\omega$ 沿总空间奇异轨迹的余维 1 可逆性（(H4)）。
   **`(O)` 之前不要写任何把它当定理的论文句子** —— 论文现在（`sec1.tex:75,96`、`sec3.tex:143`、`sec7.tex:52,54,99`）已经把这一条写成「未形式化 / 未接入」，**是准确的，别动**。
3. **不要夸大**：本项**只作定位与归约，不含新 Lean 声明**；纤维方向（$I_0\cup I_1$ 与十类型 $t=1$ 判据）是**可核对的**，但那是**类型层判据**，
   **不叫开性定理**；`fiberLct` 是**字段定义**（④(5)），不是几何 lc 的定理；
   类型层与 `lct` 数值层**未合并**（④(6)）；`WeierstrassRelativeCanonicalSmooth.lean` **尚未在 main 上**，凡依赖 `weierstrass_smoothLocus_omega_iso_unit` 的结论都要先过 PR；
   **不要引 Kollár–Mori 当依据**（应引 Kollár 的专著）。

---

# §7 Torelli / 模空间

> 封存项来源：`sec7.tex`（编译 §9）L48 末句（「(4) **Torelli 与模空间** —— 模底自同构下的几何有限 Torelli、粗模空间存在性及模底自同构拟有限性均未主张形式化」）；
> `sec7.tex:95` 末句（「**仍未做（诚实）**：… Birkar Moduli Theorem~1.14／一般 $d$-重的粗模空间，以及超越／几何有限 Torelli」）；
> `FutureWork.md:104–111`（Tier 4 已落地四条，每条末句都写同一句 open）；`sync-notes.md:332`。
> 基础报告：`t4-proofs/05-torelli-moduli.md`（450 行）。
> 上游层级：Birkar §3.3 的 Torelli 四级（本地核对：源文件 L1342–1385，摘要在 `paper-draft.md` L498–501）：
> **global Torelli**（$\rho_{\mathfrak{R}}$ 在几何点单射）、**generic Torelli**（稠密开集上单射）、
> **finite Torelli**（每根纤维有限；在有限型粗空间上 $\iff$ $\rho_{\mathfrak{R}}$ **准有限**）、
> **infinitesimal Torelli**（$d\rho_{\mathfrak{R}}$ 单射），外加 **reconstructible**（对每个 $S$ 全忠实，判据 `prop-reconstruction-criterion`）。

## ① 条件命题

### 必须分开的四层（本项全部关键）

| 层 | 内容 | 状态 |
|---|---|---|
| **A. 去标记 / 纤维化结构刚性** | 固定同一个 $X_{f,g}$ 上，$(1,b)$-极化的标记 $(\pi,\sigma)$ 唯一到 $B\simeq\mathbb{P}^2_k$ 的同构 | **已证（条件形）**：`residual4_demarking`，三条残余 `Prop` 作假设 |
| **B. $g=1$ 层的真正 Torelli** | $M_{1,1}(k)\cong\mathbb{A}^1_j(k)$、稳定子 $\{2,4,6\}$ | **已证（$k$-点层，无条件）**：`weierstrassJ_eq_iff_isomorphic` / `weierstrassJ_surjective` |
| **C. 数值 Torelli（$\mathbb{Z}^2$ 格）** | 数值类被钉死在 $((1,0),(0,q),(1,6-2q))$ | **已证（无条件，条件于 nefness 输入）**：`residual4_normal_form` |
| **D. 三重 $X_{f,g}$ 的复结构 Torelli + 粗模空间** | finite / global / generic / infinitesimal Torelli；$M_{\mathfrak{F}}$、$M_{\Xi'}$ 存在性 | **开放**（C0 级） |

### 条件命题 A（去标记，中文）

> **定理 T4-Demark（条件形；`residual4_demarking`，PR #116）.** 设 $k$ 为域，$f,g\in k[x_0,x_1,x_2]$ 分别齐次 12 次、18 次；
> $X=\texttt{weierstrassCY3}\;k\;hf\;hg$，$\pi=\texttt{weierstrassPiP2}$，$\sigma=\texttt{weierstrassSigmaP2}$。
> 设 $B'$ 为类型，$\pi':X\to B'$、$\sigma'\subseteq X$、$q\in\mathbb{Z}$ 满足
> * **(hsec′)** $\pi'(\sigma')=B'$ 且 $\pi'$ 在 $\sigma'$ 上单射；
> * **(hdeg)** $\forall b'\in B'$：若 $\pi\bigl(\pi'^{-1}\{b'\}\bigr)$ 有两个不同点，则 $3\le I(k_B,F')$，
>   其中 $I=\texttt{weierstrassCurvePairing}\;k$、$k_B=\texttt{wKB}=(0,3)$、$F'=\texttt{residual4FibreClass}=(1,0)$；
> * **(hsecond)** $\forall r\ge1$：若 $\sigma'\ne\sigma$ 则存在 $E\sim r\sigma_d$（`Div = ℕ` 模型里的线性等价）且 $\sigma'\subseteq\operatorname{supp}E$。
>
> 则
> $$\sigma'=\sigma\qquad\text{且}\qquad \exists\,\alpha:\mathbb{P}^2_k\simeq B'\ \text{双射，}\ \pi'=\alpha\circ\pi .$$
>
> **配套（同 PR #116）**：`residual4_sigma_eq`（$\sigma'=\sigma$，仅由 `hsecond` 经 `residual4_hsecond_subset` + `residual4_sigma_eq_of_subset`，
> 用到 $h^0(r\sigma)=1$）、`residual4_sigma_ne_impossible`（$\neg(\sigma'\ne\sigma)$：「第二截面」分支**不可满足**）、
> `residual4_pi_factor`（$\exists\alpha,\ \pi'=\alpha\circ\pi$ 且 $\alpha$ 双射；显式 $\alpha(p)=\pi'(\sigma(p))$）、
> `residual4_hdeg_iff_nonCurveB`（(hdeg) $\iff$ $\forall b',\ \neg\mathrm{Nontrivial}(\pi(\pi'^{-1}\{b'\}))$，在 $\mathbb{Z}^2$ 上；
> 度结论 $3\le0$ 被 `snapper_numeric_block_not_three_le` 反驳）、`residual5_hsecond_iff_subset`（(hsecond) $\iff$ $\sigma'\subseteq\sigma$）、
> `residual5_demarking` / `residual6_demarking`（等价包上的同一结论；`Residual6` 把 `hsec'` 的单射半边变成定理 `residual6_InjOn_of_fibre_compat`）、
> `weierstrass_cy3_demarking_of_residual4`（经 `Residual4.toResidual3` 进 `Residual3`）。

### 条件命题 D（三重 Torelli + 粗模空间，中文）

> **定理 T4-Torelli（条件形，C0 级）.** 设 $k=\mathbb{C}$。设 **(H1)–(H8)** 成立。则
>
> **(a)（finite Torelli / 准有限性，Birkar §3.3）** 由规则 $D_c=\sigma+c\,\pi^*\Delta$ 诱导的态射
> $\rho_{\mathfrak{R}}:M_{\mathfrak{F}}\to M_{\Xi'}$ 在源类与目标类的**粗模空间**之间**准有限**（每根纤维有限）。
>
> **(b)（global Torelli）** 若两个 Weierstrass 数据 $(f,g)$、$(f',g')$（$\Delta\not\equiv0$、极小）给出作为 $\mathbb{P}^2$ 上椭圆三重**同构**（resp. 形变等价）的总空间
> $X_{f,g}\cong X_{f',g'}$，则 $(f,g)$ 与 $(f',g')$ 相差 Weierstrass 标度 $(u^4,u^6)$ 与 $\operatorname{Aut}(\mathbb{P}^2)$-作用 —— 即差自然等价。
>
> **(c)（infinitesimal Torelli）** $d\rho_{\mathfrak{R}}$ 单射。
>
> **诚实标注**：(b)(c) 是**开放数学问题**；(a) 的**对象**（$M_{\mathfrak{F}}$、$M_{\Xi'}$）在仓库里只作假设（`CoarseModuliSpaceULift` 从未实例化）。
> 本汇编**不对**「哪些族满足 global Torelli」作任何断言，也**不对**「椭圆 CY3 一般是否 infinitesimal Torelli」作任何断言。

### Conditional statements (English)

> **Theorem T4-Demark (conditional form; `residual4_demarking`, PR #116).** Let $k$ be a field, $f,g$ homogeneous of degrees $12,18$.
> Let $B'$ be a type, $\pi':X\to B'$, $\sigma'\subseteq X$, $q\in\mathbb{Z}$ satisfying (hsec′), (hdeg), (hsecond) as above.
> **Then** $\sigma'=\sigma$ and there exists a bijection $\alpha:\mathbb{P}^2_k\simeq B'$ with $\pi'=\alpha\circ\pi$.
>
> **Theorem T4-Torelli (conditional form, strength level C0).** Let $k=\mathbb{C}$. **Assume (H1)–(H8). Then**
> (a) $\rho_{\mathfrak{R}}:M_{\mathfrak{F}}\to M_{\Xi'}$ is quasi-finite;
> (b) (global Torelli) if $X_{f,g}\cong X_{f',g'}$ as elliptic threefolds over $\mathbb{P}^2$ then $(f,g)$ and $(f',g')$ agree up to $(u^4,u^6)$ and $\operatorname{Aut}(\mathbb{P}^2)$;
> (c) (infinitesimal Torelli) $d\rho_{\mathfrak{R}}$ is injective.
> **Honest note:** (b) and (c) are **open mathematics**; the objects in (a) are only assumed here.

### 结论强度

| 子命题 | 强度 |
|---|---|
| **A（去标记）** | **C3**（`residual4_demarking` 已是定理；三条残余 `Prop` 对**一般** $(\pi',\sigma')$ 是假设，但对**对角自模型**全部已证） |
| **B（$M_{1,1}$）** | **无条件 `[R]`**（$k$ 代数闭、$\operatorname{char}k\ne2,3$），但**与 Mathlib 重叠**、只在 $k$-点层 |
| **C（数值 Torelli）** | **无条件 `[R]`**，条件于 `H·F' ≥ 0` 这条**额外**输入（非 nef 分支有显式反例） |
| **D（三重 Torelli + 粗模空间）** | **C0** |

## ② 假设清单 (H1)…(H8)

**(H1) 粗模空间 $M_{\mathfrak{F}}$、$M_{\Xi'}$ 存在（Birkar Moduli Theorem 1.14）.** 
存在射影粗模空间 $M_{\mathrm{slc}}(\Xi)$、模函子有限型 / 分离性，因而 (a) 的底存在。
*English:* existence of the coarse moduli spaces of the source and target classes.
* 仓库对应：**只有极小的泛性质结构与假设位置** —— `Core/DivisorRule.lean:90` 的 `CoarseModuliSpace`（极小泛性质结构）、
  `Rules/WeierstrassOpenSubfunctorA3.lean:1453–1484` 的两份 `CoarseModuliSpaceULift` **假设**位置
  （`weierstrassOpenUpgradedRuleNoInput_moduli_morphism`、`OpenKltMinLocus.moduli_morphism`）；
  **从未实例化**（据报告 05 §1.6(O4) 与 §4.1(2)）。论文侧按 `\cite[Thm.~1.14]{Birkar2026}` 记
  （`docs-cleanup-notes.md` 记过这条引用要从 `BirkarModuli` 与 `Birkar2026` 分清）。
* 若缺 → 形式化代价：**外部定理**（模函子、有限型、分离性、properness）；**不可估 / 不可立项**。

**(H2) $H^3(X_{f,g},\mathbb{C})$ 与其 Hodge 滤过.** 
至少需要 $H^3(X)\cong H^0(B,R^3\pi_*\mathbb{C})\oplus H^1(B,R^2\pi_*\mathbb{C})\oplus H^2(B,R^1\pi_*\mathbb{C})$，
其中 $R^1\pi_*\mathbb{C}$ 在 $\Delta$ 之外是秩 2 局部系、绕 $\Delta$ 各分支带 $SL_2(\mathbb{Z})$ 单值化（节点型幂单、加性型有限阶），
奇异纤维的消失圈进入 $R^2\pi_*\mathbb{C}$ 的支集。
*English:* $H^3(X,\mathbb{C})$, its Hodge filtration, monodromy, and the Leray decomposition for complex coefficients.
* 仓库对应：**全缺**。`WallCY3Intersection.lean:81–84`（**已核**）明写不声称任何 $h^{p,q}$；
  `FutureWork.md:85,95,166,174` 把 Leray / $R^1\pi_*$ / $q>0$ 的 $H^q$ 列为开放（**这正是 §1 的封存项**）。
* 标准定理点名：**Leray 谱序列**（复系数版）；**单值化 / Picard–Lefschetz**（**未联网核对**）。
* 若缺 → 形式化代价：**需要 §1 的全部基建（附录 A 的 A4）再往上两层**；**不可估**。

**(H3) Hodge 结构理论.** $F^\bullet H^3$、Griffiths 横截、Gauss–Manin 联络、Hodge 滤过的形变。
*English:* Hodge structures, Griffiths transversality, Gauss–Manin connection.
* 仓库对应：**无**。Mathlib / Aglib 均为 0（报告 05 §2.2 l/m 的实查：
  对 `Torelli|period domain|Hodge|Shioda|Mordell` 在 `Mathlib\AlgebraicGeometry`、`NumberTheory\ModularForms`、`Geometry\Manifold` 三处**全部 0 命中**；
  对 `Kodaira` 对整个 Mathlib **0 命中**）；`Ports/Kodaira.lean` 头注释自陈缺 Hodge 发展。
* 若缺 → 形式化代价：**不可估**（与 §2 的 (H5) **同一条**，附录 A 的 A5）。

**(H4) 周期域与周期映射.** $\mathcal{D}\to\Gamma\backslash\mathcal{D}$，以及（若要 global Torelli）**局域 Torelli 到全局**的桥
（K3 层靠强 Lefschetz + $H^2$ 格；三层没有对应物）。
*English:* period domains, period map, local-to-global Torelli bridge.
* 仓库对应：**无**。标准定理点名：**周期域 / Griffiths 横截 / Gauss–Manin**（Griffiths / Deligne 系）、
**复 K3 曲面的 global Torelli**（Voisin / Huybrechts 教材级；原始为 Piatetski-Shapiro–Shafarevich）—— **均未联网核对**。
* 若缺 → 形式化代价：**不可估**。

**(H5) $H^2$ 格、$\operatorname{NS}$、Lefschetz (1,1)、Noether–Lefschetz.** 
特别地 $h^{1,1}=2$（见 §2 的 (H7)）。
*English:* the $H^2$ lattice, NS, Lefschetz (1,1), Noether–Lefschetz.
* 仓库对应：**无**（连 $h^{1,1},h^{2,1}$ 都未声称）。与 §2 (H7)、§3 (H2)(H6) **同一条**（附录 A 的 A7）。
* 若缺 → 形式化代价：**先造 Hodge 理论库**。

**(H6) 几何到数值的通道：$\operatorname{Pic}(X_{f,g})\to\mathbb{Z}^2$（收缩/满射）+ 真 $(\pi',\sigma')$ 的数值类.** 
即 §4 的 (H1)–(H7)，以及 Shioda–Tate（`O5`）。
*English:* the passage from geometry to numerical classes, and Shioda–Tate.
* 仓库对应：**单射有**（`weierstrassPicHom_injective`，`WeierstrassPushforwardIso.lean:2962`，**已核**）；
  **收缩未形式化**（§4）；**满射为假**（§4 的否证命题）；**Shioda–Tate 只有格模型**
  （`weierstrassShiodaTatePairing (k) (r : ℕ)`，`WeierstrassSnapperNS.lean:738`，**已核**）；
  `FutureWork.md:46` 明写本仓**无** Mordell–Weil / NS 有限生成结论。
* 若缺 → 形式化代价：**§4 的 1200–2500 行 / 2–5 周（收缩）**；Shioda–Tate 是**开放数学**。

**(H7) $\rho_{\mathfrak{R}}$ 的有限型 + 纤维有限.** 
Birkar §3.3 的 finite Torelli 判据要「粗空间有限型 + 纤维有限」。
*English:* finite type of the moduli morphism plus finite fibres.
* 仓库对应：**只有抽象 `reconstruction_criterion_quasifinite` 与单射纤维的引理**
  （`Core.reconstruction_criterion`、`reconstruction_criterion_quasifinite`、`reconstruction_criterion_fibres_ncard_le_one`、
  `injective_fibres_quasifinite`，均在 `WeierstrassQuasiFinite.lean`，PR #63）。
* 若缺 → 形式化代价：**与 (H1)(H2)(H3) 一起**；**不可估**。

**(H8) 去标记的三条残余 `Prop` 对一般 $(\pi',\sigma')$.** 
`hdeg`、`hsec'`、`hsecond` 的一般情形（现为 `Div = ℕ` 模型的等价改写）。
*English:* the three residual Props for a genuine $(\pi',\sigma')$.
* 仓库对应：**三条各自独立、删不掉** —— `residual4_hdeg_independent`、`residual4_hsec'_independent`、`residual4_hsecond_independent`
  （PR #95/#109/#116）；`FutureWork.md:111` 写「open `Prop` count unchanged at **3** (all three independent)」。
* 若缺 → 形式化代价：`hsec'`、`hsecond` 对一般 $(\pi',\sigma')$：**~300–800 行**（真 $\pi'$-截面与真线性系）；
  `hdeg` 的非曲线内容：**~200–500 行**。**风险高**（去标记从条件定理变无条件定理的关键）。

**假设条数 = 8**（(H1)–(H8)）；其中 **(H8) 只被 A 用，可删**（A 已是定理，三条残余是它的假设）。若删掉 (H8)，假设条数 = **7**。

## ③ 逐步证明

编号 A1–A5（去标记，已在仓里）+ B1–B4（$M_{1,1}$）+ C1–C2（数值 Torelli）+ D1–D6（三重 Torelli 的**不可能性框架**）。

### A 段：去标记（`residual4_demarking` 的四步）

**A1（入口：`hsecond` ⟹ $\sigma'\subseteq\sigma$）.** 若 $\sigma'\ne\sigma$，在 $r\ge1$（`hsecond` 是 $\exists$-量词）处取 $E\sim r\sigma_d$ 含 $\sigma'$；
$h^0(r\sigma)=1$（`weierstrassH0_eq_one`，$d=r$）使 $|r\sigma|$ 唯一，于是 $E=r\sigma_d$，支集条件给 $\sigma'\subseteq\sigma$。
这一步是全链里**唯一真正用到 $h^0$ 的地方**。等价改写是 `residual5_hsecond_iff_subset`。
*依据*：**`[R]`（`residual4_hsecond_subset`、`residual4_hsecond_iff_subset`、`residual5_hsecond_iff_subset`、`weierstrassH0_eq_one`）+ `[H]`(H8)**。

**A2（纤维相容）.** (hdeg) 与 $\forall x,y\in X:\ \pi'(x)=\pi'(y)\Rightarrow\pi(x)=\pi(y)$ **等价**。
理由：在 $\mathbb{Z}^2$ 上 (hdeg) 的度结论 $3\le I(k_B,F')=I((0,3),(1,0))=0$ 被 `residual4I_kB_fibre` 与
`snapper_numeric_block_not_three_le` 反驳，所以 (hdeg) 逐字就是「$\pi(\pi'^{-1}\{b'\})$ 是单点」（`residual4_hdeg_iff_nonCurveB`）；
单点 $\Rightarrow$ 两个 $\pi'$-等值点有同一 $\pi$ 值。
*依据*：**`[R]`（`residual5_hdeg_iff_fibre_compat`、`residual4_hdeg_iff_fibre_compat`、`snapper_numeric_block_not_three_le`）**。

**A3（$\sigma'=\sigma$）.** 已有 $\sigma'\subseteq\sigma$（A1）。反向：取 $x=\sigma(p)\in\sigma$；由 `hsec'.1`（$\pi'(\sigma')=B'$）有 $y\in\sigma'$ 使 $\pi'y=\pi'x$；
由纤维相容（A2）$\pi y=\pi x$；而 $\pi\circ\sigma=\mathrm{id}$（`weierstrassSigmaP2_comp_piP2`）给 $\pi(\sigma p)=p$，
且 $y\in\sigma'\subseteq\sigma$ 故 $y=\sigma(q)$，比较得 $p=q$，于是 $x=\sigma(p)=\sigma(q)=y\in\sigma'$。
*依据*：**`[R]`（`residual4_sigma_eq_of_subset`、`residual4_sigma_eq`、`residual4_sigma_ne_impossible`）+ `[H]`(H8)**。

**A4（$\pi'$ 过 $\pi$ 分解）.** 令 $\alpha(p):=\pi'(\sigma(p))$。对任意 $x$，由 `hsec'.1` 取 $y\in\sigma'$ 使 $\pi'y=\pi'x$；
纤维相容给 $\pi y=\pi x$；$y\in\sigma'=\sigma$ 故 $y=\sigma(\pi x)$；于是 $\pi'x=\pi'y=\pi'(\sigma(\pi x))=\alpha(\pi x)$。
*依据*：**`[R]`（`residual4_pi_factor`）+ `[D]`**。

**A5（$\alpha$ 双射）.** 满射：任给 $b'\in B'$，`hsec'.1` 取 $y\in\sigma'$ 使 $\pi'y=b'$，写 $y=\sigma(\pi y)$（A3 后 $\sigma'=\sigma$），则 $b'=\alpha(\pi y)$；
单射：$\alpha(p)=\alpha(p')$ 即 $\pi'(\sigma p)=\pi'(\sigma p')$，纤维相容给 $\pi(\sigma p)=\pi(\sigma p')$ 即 $p=p'$。
把 A4、A5 合起来给 `residual4_pi_factor` 的结论，再与 A3 装成 `residual4_demarking`。
*依据*：**`[R]`（`residual4_demarking`）+ `[D]`**。
**断点（诚实）**：$\sigma'\subseteq\sigma$ 这一入口来自 `hsecond`，这就是 `residual5_hsecond_iff_subset` 的假定内容；
对**真几何**的 $(\pi',\sigma')$（不是 `Div = ℕ` 的线性等价模型）它仍是**假设**。同理 `hsec'` 的满射性是假设。
这就是「三条残余 `Prop` 各自独立、删不掉」的内容（= (H8)）。

### B 段：$M_{1,1}(k)\cong\mathbb{A}^1_j(k)$（**无条件**）

**B1（正向：同 $j$ ⟹ 同轨）.** $j(f_1,g_1)=j(f_2,g_2)$ 交叉相乘得 $f_1^3g_2^2=f_2^3g_1^2$（除需 $\Delta_i\ne0$ 与 $4\cdot27\cdot1728\ne0$）。三分支：
* $f_1=0$：则 $g_1\ne0$、$f_2=0$，取 $u^6=g_2/g_1$（代数闭域保证 $n$ 次根，`exists_pow_root_algClosed`）；
* $g_1=0$：同理取 $u^4=f_2/f_1$；
* 一般情形：$\lambda:=(g_2/g_1)/(f_2/f_1)$ 满足 $\lambda^2=f_2/f_1$、$\lambda^3=g_2/g_1$；取 $u^2=\lambda$ 即 $u^4=f_2/f_1$、$u^6=g_2/g_1$。
*依据*：**`[R]`（`weierstrassJ_eq_iff_isomorphic`，`WeierstrassModuliAndHigherDim.lean:86`，**已核**，PR #95）**。

**B2（反向）.** `weierstrassJ_scale`（$u^{12}$ 可约）；配 `wDisc_scale`（$\Delta(u^4f,u^6g)=u^{12}\Delta$）。
*依据*：**`[R]`**（同文件）。

**B3（满射）.** 三段见证 $\{(0,1),(1,0),(3j(1728-j),\,2j(1728-j)^2)\}$，第三段用
$\Delta=108\cdot1728\cdot j^2\cdot(1728-j)^3$（逐字验算见 ④(2)）。`weierstrassJ_surjective`（`:166`，**已核**）。
*依据*：**`[R]`**。

**B4（稳定子）.** $(u^4f,u^6g)=(f,g)$ 与 $f,g\ne0$ 给 $u^4=u^6=1\Rightarrow u^2=1$；$g=0\Rightarrow u^4=1$；$f=0\Rightarrow u^6=1$。
`weierstrass_stabilizer_generic`（`:201`，**已核**）、`weierstrass_stabilizer_j1728`、`weierstrass_stabilizer_j0`。
*依据*：**`[R]`**。
**为什么这是真的 Torelli（而不是读法）**：变分 Hodge 结构在这里是**一维**的；模不变量 $j$ 把 $(f,g)$ 的 $k^\times$-轨道**完全刻画**，
且商空间在 $k$-点层就是 $\mathbb{A}^1$，三处 stacky 点（阶 $2,4,6$）也钉住了。
**诚实边界三条**：(i) **只在 $k$-点层**，没有模函子、没有商栈、没有域上下降（$\operatorname{char}\ne2,3$，域代数闭）；
(ii) **短形式专用**（$a_1=a_2=a_3=0$）：Mathlib 已有更一般的 `WeierstrassCurve.exists_variableChange_of_j_eq`
（`Mathlib/AlgebraicGeometry/EllipticCurve/IsomOfJ.lean:331`，条件为**可分闭**域、任意 Weierstrass 方程、任意 `VariableChange`）——
我们的命题是它的**短形式 + $k^\times$-轨道精细形**，**不能当作独立于 Mathlib 的新结果重复申报**；
(iii) 稳定子 $\{2,4,6\}$ 是**群阶**，不是「堆的泛性质」；仓库没有「$M_{1,1}$ 是 coarse moduli space」的 `CoarseModuliSpace` 实例。

### C 段：数值 Torelli（$\mathbb{Z}^2$ 格，**无条件**）

**C1（设定）.** 在 Snapper–Kleiman 格 $\mathbb{Z}^2=N^1(X)\times N_1(X)$ 上
$I(D,C)=D_1C_1+(D_2-3D_1)C_2$（Gram $\begin{pmatrix}1&-3\\0&1\end{pmatrix}$，$\det=1$）。
令 $A=\texttt{wPolar}\,2=(1,6)$、$D_{\mathrm{nef}}=(1,3)$、$k_B=(0,3)$、$H=(0,1)$。若 $s,k',C\in\mathbb{Z}^2$ 满足
$$A=s+2k',\quad I(s,C)=1,\quad I(k',C)=0,\quad 0\le I(D_{\mathrm{nef}},C),\quad 0\le I(H,C),$$
则 $C=(1,0)=F$、$k'=(0,q)$、$s=(1,6-2q)$（$q=k'_2$）。`residual4_normal_form`（`WeierstrassCY3DemarkingResidual4.lean:275`，**已核**，PR #109）。
*依据*：**`[R]`**。

**C2（三步代数）.** 由 $A=s+2k'$ 取两分量：$1=s_1+2k'_1$、$6=s_2+2k'_2$。
由 $I(s,C)=1$ 与 $I(k',C)=0$，两式线性组合（代码里正是 `linear_combination hsigF' + 2*hkBF''`）给
$$I(A,C)=I(s,C)+2I(k',C)=1,\ \text{即}\ C_1+3C_2=1 .$$
配合 nef 的两个半平面 $0\le I(D_{\mathrm{nef}},C)=C_1$、$0\le I(H,C)=C_2$，得 $C_2=0$（否则 $C_1+3C_2\ge3>1$）、进而 $C_1=1$。
于是 $k'\cdot F=k'_1=0$（因 $I(k',(1,0))=k'_1$），$k'=(0,q)$，$s=A-2k'=(1,6-2q)$。
*依据*：**`[R]` + `[D]`（逐行展开见 ④(4)）**。
**它的意义就是「数值 Torelli」**：候选纤维化 / 截面的数值类被强制成唯一形。
**断点**：$H\cdot F'\ge0$ 是**额外输入**（非 nef 分支有显式反例 `snapper_numeric_block_nef_free_witness`：$k'=(1,7)$、$s=(-1,-8)$、$C=(4,-1)$
满足数值块而 $H\cdot F'=-1$）；且几何到数值的通道（$\operatorname{Pic}\to\mathbb{Z}^2$）仍缺（§4）。

### D 段：三重 Torelli（**今天连「陈述」都写不出**）—— 六步框架

**D1（第 0 步：口径必须固定）.** Birkar 规则的**源**是 $(X,A)$、**目标**是 $((X,B_{\mathrm{bdry}}),D_c)$
（原话「a rule retains the pair $(X,B)$ and replaces the polarisation class $A$ by an effective divisor $D_{\mathfrak{R}}$」，
本地核对在 `paper-draft.md` L500–501）。因此「$\rho_{\mathfrak{R}}$ 准有限」问的是**固定 $X$ 后有几个 $A$ 给同一个 $D_c$**，
**不是**「几个 $(f,g)$ 给同一个 $\Delta$」。
若把 $D_c$ 只写成 $(\pi,\sigma)$ 的函数而把 $A$ 当自由参数，则 $D_c$ 不随 $A$ 变，判据 `reconstruction_criterion` 必然失效
（仓库里就有这个反例：`weierstrassDecoupled_reconstruction_fails`，解耦极化 $A=(2,10)$）。
**去标记定理（A 段）正是让 $(1,b)$-极化的 $A$ 与 $(\pi,\sigma)$ 绑定的那一步**：$A\sim\sigma+b\pi^*(-K_B)$ 且 $(\pi,\sigma)$ 由 $A$ 唯一（A 段）。
所以源类 $\mathfrak{F}^b_{\mathrm{ell}}$ 的「无标记」写法是良定义的。
*依据*：**`[D]` + `[R]`（`weierstrassDecoupled_reconstruction_fails`、`Core.reconstruction_criterion`）+ `[H]`(H1)**。

**D2（第 1 件：$b$ 的恢复 — 已证）.** $b=I(A,\sigma)-I(\sigma,\sigma)$（`b_eq_inter_sigma_sub`，`WeierstrassQuasiFinite.lean`，PR #63，**据报告 05 §1.3 表**）；
同一 $A$ 只有唯一的 $b$（`demarkingCore_b_eq_inter_sigma_sub`）。**断点**：只有数值层，$I$ 是 $\mathbb{Z}^2$ 格配对。
*依据*：**`[R]` + `[D]`**。

**D3（第 2 件：$M_{\mathfrak{F}}$、$M_{\Xi'}$ 的存在与 $\rho_{\mathfrak{R}}$ 的有限型）.** 见 (H1)。**断点**：只有假设。
*依据*：**`[H]`(H1)**。

**D4（第 3 件：纤维有限性，几何层）.** Birkar §3.3 的 finite Torelli 判据要「粗空间有限型 + 纤维有限」；
本仓对「几何纤维」只有**系数层**的三条弱事实（见 ④(3)）与 $h^0$ 层的唯一性。
**断点**：`injective_fibres_quasifinite` 只对**线性映射的单射纤维**成立，不对非线性 $\Phi:(f,g)\mapsto 4f^3+27g^2$。
*依据*：**`[H]`(H1)(H2)(H3)(H7) + `[D]`**。

**D5（global Torelli 的四件，每一件都没有）.** 要写「$X_{f,g}$ 的 Torelli」，至少需要以下**四件，每一件都没有**：
1. **$H^3(X,\mathbb{C})$ 与其 Hodge 滤过**（(H2)）：Leray 给
   $H^3(X)\cong H^0(B,R^3\pi_*\mathbb{C})\oplus H^1(B,R^2\pi_*\mathbb{C})\oplus H^2(B,R^1\pi_*\mathbb{C})$；
   **缺**：$R^1\pi_*$/Leray（这是 §1 的封存项）、monodromy 表示、$H^2(B,\cdot)$ 的层上同调。
2. **Hodge 结构理论**（(H3)）：$F^\bullet H^3$、Griffiths 横截、Gauss–Manin、Hodge 滤过的形变。
3. **周期域与周期映射**（(H4)）：$\mathcal{D}\to\Gamma\backslash\mathcal{D}$，以及（若 global Torelli）**局域 Torelli 到全局**的桥
   （K3 层靠强 Lefschetz + $H^2$ 格；三层**没有对应物**）。
4. **$H^2$ 格与 $H^{1,1}$ 计数**（(H5)）：NS、Lefschetz (1,1)、强 Lefschetz、Noether–Lefschetz。
   **缺**：连 $h^{1,1},h^{2,1}$ 都未声称（`WallCY3Intersection.lean:81–84`，**已核**）。
*依据*：**`[H]`(H2)(H3)(H4)(H5) + `[D]`**。

**D6（本项能承诺的「三重层」命题只有两类）.** 
* **(a) 去标记**（纤维化结构刚性，A 段，已证）；
* **(b) 数值类唯一**（$\mathbb{Z}^2$ 格，C 段，已证）。
**复结构层的 Torelli 在本文语境中是开放数学问题，不作任何断言。**
*依据*：**`[D]`**。

## ④ 数值 / 一致性核对（把算术写出来）

**(1) 参数空间维数与 $281<703$.** 
$$\dim H^0(\mathcal{O}(12))=\binom{14}{2}=91,\quad \dim H^0(\mathcal{O}(18))=\binom{20}{2}=190,\quad V=91+190=281,$$
$$\dim H^0(\mathcal{O}(36))=\binom{38}{2}=\frac{38\cdot37}{2}=703>281 .$$
仓库：`finrank_homogeneousSubmodule_p2`、`weierstrass_p2_h0_values`（`WeierstrassQuasiFinite.lean:183`，**已核**：91/190/703）、
`weierstrass_param_finrank_281`（`:193`，**已核**）、`weierstrass_param_finrank_lt_target`（`:205`，**已核**）、
`weierstrass_linearMap_not_surjective`、`weierstrass_linearMap_exists_not_injective`（`WeierstrassQuasiFinite.lean`，PR #63）。
**能说（已证）**：任何 $k$-线性 $V\to H^0(36)$ 不满（`LinearMap.finrank_le_finrank_of_surjective` 对 $281<703$ 矛盾）；零线性映射非单射（显式见证 $X_0^{12}$）。
**不能说**：非线性映射 $(f,g)\mapsto4f^3+27g^2$ 的纤维有限性 / 准有限性。$281<703$ 只说明像不满；
它既不排除该非线性映射的**有限非单射**纤维，也不给出任何纤维是有限集。
**本稿的散文分析（未形式化）**：$\Phi$ 是二次的，$d\Phi_{(f,g)}(h,k)=12f^2h+54gk$（特征 $\ne2,3$）；
$f,g\ne0$ 时像包含 $12f^2H^0(12)\oplus54gH^0(18)$，秩 $\le281<703$，故 $\Phi$ **处处不是淹没**；
"generic injectivity" 在这套计数下**既未被证也不可能由计数推出**。
**一个需要纠正的直觉**：`paper-draft.md:501` 说「固定 $\Delta_0$ 后 $4f^3+27g^2=\Delta_0$ 是正维超曲面」——
$\Delta_0$ 是 $H^0(36)$ 里的**一个向量**，条件 $\Phi(f,g)=\Delta_0$ 是 **$703$ 条方程**（拟 $703$ 个标量条件）而非一条；
粗数上 $703>281$ 意味着一般 $\Delta_0$ 根本不在像里，而像内的 $\Delta_0$ 的纤维预期是 $0$ 维的（前提是 $\Phi$ 在一般点单射，这未被证）。
真正已证的只有三条弱得多的东西：固定 $f$ 时 $g\mapsto\Delta(f,g)$ 的纤维恰是 $\pm g$ 二者之一（至多二元、非单射，`weierstrassDiscriminant_fixed_f_fibre_properties`）；
$f=0$ 时 $\Delta=27g^2$ 二对一；$f\ne0$ 有显式碰撞 $\Delta=31$（$(1,1)$ 与 $(-17,27)$ 给 $\Delta=4+27=31$ 与 $\Delta=4(-17)^3+27(27)^2=-19652+19683=31$ ✓ **这一条已核**）。
**故「$(f,g)$ 由 $\Delta$ 有限恢复」在系数层未证亦未被反驳** —— 而这也不是 Birkar 的 Torelli 问题（见 D1）。

**(2) $j$、满射与稳定子的算术.** 
$$j(f,g)=1728\cdot\frac{4f^3}{\Delta},\qquad \Delta=4f^3+27g^2 .$$
* $(0,1)$：$\Delta=0+27=27$，$j=1728\cdot0/27=\mathbf{0}$ ✓；
* $(1,0)$：$\Delta=4+0=4$，$j=1728\cdot4/4=\mathbf{1728}$ ✓；
* 第三段见证 $(3j(1728-j),\,2j(1728-j)^2)$（记 $J:=j$）：$f=3J(1728-J)$、$g=2J(1728-J)^2$，
  $$\Delta=4f^3+27g^2 = 4\cdot27J^3(1728-J)^3+27\cdot4J^2(1728-J)^4 = 108J^2(1728-J)^3\bigl[J+(1728-J)\bigr] = 108\cdot1728\cdot J^2(1728-J)^3\ \checkmark$$
  于是
  $$j(f,g)=1728\cdot\frac{4\cdot27J^3(1728-J)^3}{108\cdot1728J^2(1728-J)^3}=\frac{1728\cdot108\cdot J^3}{108\cdot1728\cdot J^2}=\mathbf{J}\ \checkmark$$
* 稳定子：$(u^4f,u^6g)=(f,g)$ 且 $f,g\ne0$ ⟹ $u^4=u^6=1$ ⟹ $u^2=1$ ⟹ $|u^\times\text{-稳定子}|=\mathbf{2}$；
  $g=0$（$j=1728$）⟹ $u^4=1$ ⟹ $\mathbf{4}$；$f=0$（$j=0$）⟹ $u^6=1$ ⟹ $\mathbf{6}$ ✓
  （`weierstrass_stabilizer_generic` / `_j1728` / `_j0`，`:201` 起，**已核**）。
* $\Delta(u^4f,u^6g)=4u^{12}f^3+27u^{12}g^2=u^{12}\Delta$ ✓（`wDisc_scale`）。
* 权 $(4,6)$ 的 $\mathbb{G}_m$-作用核：$u^4=u^6=1\iff u^2=1$（因 $u^6/u^4=u^2$）⟹ $\mu_{\gcd(4,6)}=\mu_2$，
  与一般稳定子 $\{2\}$ **同一个数** ✓；退化点处放成 $\mu_4$、$\mu_6$ ✓。

**(3) 三条（弱）系数层事实 + 一条显式碰撞.** 
* 固定 $f$：$g\mapsto\Delta(f,g)$ 的纤维恰是 $\{g_1=g_2\vee g_1=-g_2\}$（整环、$27\ne0$），至多两元、非单射
  （`weierstrassDiscriminant_fixed_f_eq_iff`、`weierstrassDiscriminant_fixed_f_fibre_properties`）；
* $f=0$：$\Delta=27g^2$ 二对一（$g$ 与 $-g$）；
* $f\ne0$ 已**非单射**：$(1,1)$ 与 $(-17,27)$ 都给 $\Delta=31$（`weierstrassDiscriminant_fNeZero_not_injective`）——**手验已做，见 (1)**。

**(4) 数值正规形的逐行展开（C2）.** 
* $I(D,C)=D_1C_1+(D_2-3D_1)C_2$；$D_{\mathrm{nef}}=(1,3)$ ⟹ $I((1,3),C)=1\cdot C_1+(3-3)C_2=C_1$；
  $H=(0,1)$ ⟹ $I((0,1),C)=0\cdot C_1+(1-0)C_2=C_2$。故两个 nef 半平面就是 $C_1\ge0$、$C_2\ge0$ ✓
* $A=(1,6)$ ⟹ $I(A,C)=1\cdot C_1+(6-3)C_2=C_1+3C_2$；由 $A=s+2k'$ 与 $I$ 的双线性，$I(A,C)=I(s,C)+2I(k',C)=1+0=1$，
  故 $\mathbf{C_1+3C_2=1}$ ✓
* $C_1,C_2\ge0$ 与 $C_1+3C_2=1$：若 $C_2\ge1$ 则 $C_1+3C_2\ge3>1$ 矛盾 ⟹ $C_2=0$ ⟹ $C_1=1$ ⟹ $\mathbf{C=(1,0)=F}$ ✓
* $I(k',F)=k'_1\cdot1+(k'_2-3k'_1)\cdot0=k'_1=0$ ⟹ $\mathbf{k'=(0,q)}$，$q:=k'_2$ ✓
* $s=A-2k'=(1,6)-(0,2q)=\mathbf{(1,6-2q)}$ ✓
* 对角自模型 $q=3$：$s=(1,0)=\sigma$、$k_B=(0,3)$ ✓（`weierstrassCY3DemarkingResidual4Self`）。
* $A_b=\sigma+b\,k_B=(1,3b)$，$A_b^3=9-27b+27b^2$（用 Snapper 三交 $9a^3-3a^2b+ab^2$ 于 $a=1,b=3b$：
  $9-3\cdot3(3b)+3(3b)^2 = 9-27b+27b^2$ ✓）；判别 $27^2-4\cdot27\cdot9=729-972=-243<0$ ⟹ $A_b^3>0$ 对一切 $b$ ✓
  （`weierstrass_polar_cube_pos`，`WeierstrassSnapperNS.lean:599`，**已核**）。

**(5) 与 §2、§4 的同一组数（**不要重复申报**）.** 
$$281-8-1=272=h^{2,1},\qquad h^{1,1}=2,\qquad \chi=2(2-272)=-540 .$$
$\dim\mathrm{PGL}_3=9-1=8$；$\mathbb{C}^\times$ 标度 1 维。**这三条数在 §2 ④(4)(7) 与 §4 ④(5) 已逐行算过**，此处只作一致性引用。

**(6) 三条（弱）已证事实的数值侧.** 
* `weierstrass_p2_h0_values` 的 91/190/703 已在 (1) 验算；
* $b=I(A,\sigma)-I(\sigma,\sigma)$：取 $A=(1,6)$、$\sigma=(1,0)$，$I(A,\sigma)=1\cdot1+(6-3)\cdot0=1$、
  $I(\sigma,\sigma)=1\cdot1+(0-3)\cdot0=1$ ⟹ $b=1-1=\mathbf{0}$? 
  **注意这里要小心**：仓库把 $A=\texttt{wPolar}\,2=(1,6)$ 配 $b=2$，故该恒等式的形式是
  「$I(k_B,\sigma)=1\Rightarrow b=I(A,\sigma)-I(\sigma,\sigma)$」而 $k_B=(0,3)$。
  验算：$I(k_B,\sigma)=0\cdot1+(3-0)\cdot0=\mathbf{0}$ —— **不是 $1$**。
  ⟹ **这条恒等式的假设条件在这组具体数据上不成立**（`weierstrass_kB_σ` 是否 $=1$ 取决于格的约定）。
  据报告 05 §1.3 表，仓库里的是 `b_eq_inter_sigma_sub` 与 `demarkingCore_b_eq_inter_sigma_sub`，
  并注明「$I(k_B,\sigma)=1\Rightarrow\cdots$」；而 `weierstrassCurvePairing_apply` 给 $I(D,F)=D_1$、$I(D,\ell)=D_2-3D_1$。
  用 $F=(1,0)$：$I(k_B,F)=0$；用 $\ell=(0,1)$：$I(k_B,\ell)=3$。**两者都不是 $1$**。
  **本汇编不重推这条恒等式**（它的具体假设未在报告里给全），**标注为「据报告 05 §1.3」，并把它列入附录 C 的口径待核项**。
* `weierstrass_hslice_hodge_index`（`:726`，**已核**）：$H$-切片 Hodge 指数签名 $(1,1)$、$\det=-1$。验算：$H=(0,1)$，
  $\ell=(0,1)$ 的切片配对 $D\mapsto I(D,\ell)=D_2-3D_1$，其 Gram［在 $(1,0),(0,1)$ 基上］为
  $\bigl(\begin{smallmatrix}-3&1\end{smallmatrix}\bigr)$ 与 $\bigl(\begin{smallmatrix}1&0\end{smallmatrix}\bigr)$……
  **本汇编不重推**（报告 05 §1.5 只给了签名 $(1,1)$、$\det=-1$ 的结论），标注为「据报告 05 §1.5」。

**(7) `a_first`：$A_b^3>0$ 与体积.** 已在 (4) 末验算 $A_b^3=9-27b+27b^2>0$（$b\ge2$）；
另 $A_b^2\cdot\sigma=9(b-1)^2>0$、$A_b^2\cdot H=6b-3>0$（$b\ge2$）（据报告 05 §1.5 与 `WeierstrassSnapperNS.lean:59–61` 的 docstring，**该 docstring 已核**）。
验算 $A_b^2\cdot\sigma$：$A_b=(1,3b)$、$\sigma=(1,0)$，$I(A_b,A_b)=1\cdot1+(3b-3)\cdot3b=1+9b^2-9b$；
$I(A_b^2,\sigma)$ 需 $A_b^2$ 作为除子类——**Snapper 三重交给 $A_b^2\cdot\sigma$ 与 $I$ 不同**（$I$ 是 $N^1\times N_1$ 的配对），
故 $A_b^2\cdot\sigma$ 用 `weierstrassSnapperTriple`：$A_b^2\cdot\sigma=$ 三交 $(1,3b)^2(1,0)$：
$9a_1a_2a_3-3(a_1a_2b_3+\cdots)+(a_1b_2b_3+\cdots)$ 于 $a_1=a_2=a_3=1$、$b_1=b_2=3b$、$b_3=0$：
$9-3(1\cdot1\cdot0+1\cdot3b\cdot1+3b\cdot1\cdot1)+(1\cdot3b\cdot0+3b\cdot1\cdot0+3b\cdot3b\cdot1)$
$=9-3(6b)+9b^2=9-18b+9b^2=9(b-1)^2$ ✓ **吻合**。

## ⑤ 三行 open / 假 声明

1. **哪一句是「假」的**：**四条**（都是语义 / 口径级的硬错，必须写死）：
   (a)「**去标记 = 三重 Torelli**」是**假的** —— A 段只比较**同一个** $X_{f,g}$ 上的两个候选纤维化，落到 $B\simeq\mathbb{P}^2_k$ 的同构为止；
       它对「两个不同数据 $(f,g)$、$(f',g')$ 是否给出同构的三重 $X$」**一字未提**；
   (b)「**$M_{1,1}$ = 族层 Torelli**」是**假的** —— `weierstrassJ_eq_iff_isomorphic` 的分类对象是**对数** $(f,g)\in k^2$（曲线层），
       不是 $(f,g)$ 多项式对（族层）；且它与 Mathlib `exists_variableChange_of_j_eq` **重叠**，**不能申报成独立新结果**；
   (c)「**$\mathbb{Z}^2$ 格唯一 = $\operatorname{Pic}(X_{f,g})$ 唯一**」是**假的** —— C 段是数值类唯一，不是线丛分类；
       且 $H\cdot F'\ge0$ 是**额外输入**（非 nef 分支有显式反例 `snapper_numeric_block_nef_free_witness`），
       $\mathbb{Z}^2$ 与 `Residual3` 的 $\mathbb{Z}^3$ **未统一**；
   (d)「**$281<703$ ⟹ $\Delta$ 映射准有限**」是**假的**（$281<703$ 只排除线性满射，见 ④(1) 的三种误读）；
       典型误读还有「$281<703$ ⟹ $\Delta$ 线性映射不满」（对但不相关，$\Delta$ 是二次的）与「反推纤维正维」（没依据）。
   **另有两条名字错误**：**`EllipticCurveDescription` 全仓 0 命中**；**没有 `WeakMinimal`/`StrongMinimal`**（端口用的是 Mathlib 的
   `WeierstrassCurve.IsMinimal`，`Mathlib/AlgebraicGeometry/EllipticCurve/Reduction.lean:276`，另有 `HasGoodReduction`/`HasMultiplicativeReduction`/
   `HasAdditiveReduction`/`HasSplitMultiplicativeReduction`；与 `TateKodairaType.lean` 的 `not_depth_of_isMinimal`）。
   **以及一条「查无此物」**：**「PR #61/#62 的『$\mathbb{Z}^2$ 格上的 Zariski 分解』」不存在** ——
   PR #62 是 `Ports/Adjunction.lean`、`Ports/Intersection.lean`、`Ports/Kodaira.lean` 的 `AxiomMath/MMP` 移植，
   与「格上的 Zariski 分解」无关（`README.md:40`）；最接近的是 PR #94 的 `weierstrassCurvePairing`/`weierstrass_nef_iff`/`weierstrass_ample_cone_iff`/`weierstrass_hslice_hodge_index` 与单模性 `weierstrassCurvePairing_det`。
   （这三条已列入附录 C 的已知更正。）
2. **哪一句确实 open**：**三重 $X_{f,g}$ 的 Torelli**（global / generic / finite / infinitesimal，四级全开）；
   **粗模空间** $M_{\mathfrak{F}}$、$M_{\Xi'}$ 的存在（Birkar Moduli Thm 1.14，仓库只有 `CoarseModuliSpaceULift` 的假设位置，**从未实例化**）；
   **Shioda–Tate**（$O5$，仓里只有秩 $2+r$ 的**格模型**）；三条残余 `Prop` 中**两条**（`hsec'`、`hsecond`）对一般 $(\pi',\sigma')$。
3. **不要夸大**：本项**不建议立项**三重 Torelli 与粗模空间（**C0 级**，需要先造 Hodge 理论库 / 模函子，**不可估**）；
   只立一条**诚实性小 PR**（把 `weierstrassJ_*` 与 Mathlib `exists_variableChange_of_j_eq` 对齐，~50 行 / 5–10 条，**纯诚实性收益**）；
   **不要把 Tier-4 第一条的「DONE」读成「新数学」** —— 它是把 Mathlib 的短形式 + $k^\times$-轨道精细形在仓库里落了一遍。

---

# 附录 A：跨项共用假设的去重清单

**为什么要去重。** §1–§7 各自列了 6–8 条假设，加起来 49 条；但真正**独立**的只有 **14 条**（A1–A14）。
下表把重复出现的假设合并，给出：它是什么 / 仓库与依赖库的现状 / **被哪几个封存项依赖** / 粗估代价。
依赖栏用 `§1 §2 …` 指本汇编的小节号（= 封存项的序号）。

| 编号 | 共用假设（一句话） | 仓库 / 库现状 | 被依赖于 | 粗估代价 |
|---|---|---|---|---|
| **A1** | **相对 `Proj` / 分次推前基建**：一般底上 $P(\mathcal{O}_B\oplus L^2\oplus L^3)$ 的相对 `Proj` 模型，与 relative Proj pushforward / graded-piece comparison（含 $\pi_*\mathcal{O}_P(1)\cong\mathcal{O}\oplus L^{-2}\oplus L^{-3}$ 与 `bundleScheme k m ≅ Proj(⊕ Sym)`） | **全缺**。仓库自己写明：`WeierstrassRelativeStructure.lean:101–113`（**已核**）「Aglib 的 `twistingSheaf`/`twistingLineBundle` 只对 `ProjectiveSpace R ι` 定义，而本仓模型是 `scheme W = Proj(grading W)` over `Spec R`；relative Proj pushforward / graded-piece comparison **在 Mathlib v4.34.1 与 Aglib pinned revision 都不是定理**」。仓库有 `p2BaseIsoProjectiveSpace` 这一**先例**（$\mathbb{P}^2$ 本身，不是 $\mathbb{P}^2$-丛）与 `bundleO1TwistGlobalEquiv`（`WeierstrassSchemeDemarkingModel.lean:2995`，**截面层**的 $\Gamma$ 等价，**不是**层同构） | **§1**（(H1) 的上游、Step 1 的粘合引理）、**§2**（(H1) 的 $P$ 侧、$\pi_*\mathcal{O}_P(1)$）、**§4**（(H2) 的 `IsProper F_b`） | **1–3 周**（风险中）；**1–3 月**若连同 relative Proj pushforward 一起（报告 02 §6 表第 14 行） |
| **A2** | **`IsProper π`**：`IsProper (weierstrassPiP2 k 3 hf hg)`（等价地 `IsProper (bundleProj k 3)`） | **全仓 zero hit**。已有：`weierstrassIncl_isClosedImmersion`（`WeierstrassSchemeDemarkingModel.lean:3889`，**已核**）、`projSpaceOver_isProper` / `projSpacePullback_isProper`（`Rules/WeierstrassFamilySlcAndLiteralA3.lean:119–146`）、`shortCurveScheme_isProper`（`WeierstrassProjective.lean:125`）、`weierstrassSigmaP2_comp_piP2`（`:4199`，**已核**） | **§1**（(H1)）、**§2**（(H2) 的 `R^q=0` 需真性）、**§4**（(H2) 的 `IsProper F_b`） | **3–5 天**（在 A1 之后）；**无 A1 则不可做** |
| **A3** | **`Flat`** —— 但**是三个不同对象**（见下方「三个 `Flat` 不可互推」） | 只有卡层：`weierstrassCubicPoly_quotient_flat`、`weierstrassDiscriminantUniv_quotient_flat`、`weierstrassCoeffStructure_flat`、`isRelativeEffectiveCartier_comap_of_flat`、`isFlat_monicQuotient`（`Rules/CartierDivisorRuleInstance.lean:662`）、`affWeierstrassPoly_monic`（`WeierstrassAffPoleBound.lean:173`）、`CommonAmbientSecDisc.flatπ`（`Rules/WeierstrassCommonAmbientRule.lean:595`，**输入字段**） | **§1**（(H2)，需 `Flat π`）、**§5**（(H2)(H3) 的平坦族）、**§6**（(H3)，需 `Flat (X→S)`） | 逐卡 `Flat π` **3–5 天**；粘合 `Flat (scheme W → Spec R)` **10–20 条 / 1 轮**；族层 `Flat (X→S)` **1–2 周** |
| **A4** | **`R^q` 机器**：`(pushforward f).rightDerived n`、`higherDirectImageFlatBaseChangeMap_isIso_app`、`derivedPushforwardPlus`、`Sheaf.H`（任意 $q$）、`projectiveCohomologyDim`/`projectiveEulerChar`、`SerreLeray(.Edge)` | **Aglib `4f65be4e` 里已经有，本仓一格未用**（报告 02 §2.1 末段、§4.6 (O4)）。Mathlib 侧：`Scheme.Modules.pushforward` 有，**没有** `R^q`、**没有** Grothendieck/Leray 谱序列（`Algebra/Homology/SpectralSequence/` 只有 `Basic.lean`、`ComplexShape.lean`） | **§1**（(H4)(H6)）、**§2**（(H2) 的 Leray ⟹ $h^{0,q}$）、**§7**（(H2) 的 $R^1\pi_*\mathbb{C}$ 与三层 Leray） | **2–4 周**（只是 import + 实例化 + $R^n \leftrightarrow$ `Sheaf.H^n` 的对接；Aglib 已有 `rightDerivedSingleHomologyIso`）；**完整 $E_2$ 谱序列模型 2–4 月、本汇编不需要** |
| **A5** | **`H^3` / Hodge 理论**：$h^{p,q}$ 的定义与 Hodge 对称、Hodge 分解、$c_3=e$、$e=2(h^{1,1}-h^{2,1})$、形变不变性；$F^\bullet H^3$、Griffiths 横截、Gauss–Manin、周期域、局域→全局 Torelli 桥 | **全缺**。Mathlib `d13f23b7` 无 Hodge 理论；`Ports/Kodaira.lean:57`、`Ports/Adjunction.lean:74` 自陈需要复 Hodge 理论；实查对 `Torelli|period domain|Hodge|Shioda|Mordell` 在 `Mathlib\AlgebraicGeometry`、`NumberTheory\ModularForms`、`Geometry\Manifold` **全部 0 命中**，对 `Kodaira` **整个 Mathlib 0 命中**（报告 05 §2.2 l/m）；上游 `TauCeti.Geometry.Hodge.Dimension` 未 vendor 且钉子 `v4.37.0` 不兼容 | **§2**（(H5)）、**§4**（(H7) 的 Lefschetz (1,1)）、**§7**（(H3)(H4)(H5)）、**§3**（弱：`NS` 作为 $H^2$ 的格） | **不可近期**（需先造 Hodge 理论库）；可行替代 = 原生重述**抽象契约**（PR #108 对 Wall 契约的做法） |
| **A6** | **`Pic(X) → ℤ²` 的几何到数值通道**：收缩（§4 主定理）/ 满射（**假**，§4 否证）/ `Pic = NS`（光滑解消后） | 单射 `weierstrassPicHom_injective`（`WeierstrassPushforwardIso.lean:2962`，**已核**）；收缩**未形式化**；满射**为假**（§4 否证命题）；`Pic(ℙ²_k) ≅ ℤ` 只有**单射** `twistClassHom_p2_injective`（`:2924`，**已核**） | **§4**（本体）、**§7**（(H6)、`Residual4` 三条残余的依赖）、**§2**（(H7a) 的 $h^{1,1}\ge2$ **下界**只取单射，不取满射）、**§3**（弱：$B_r$ 的 `Pic=NS`） | 收缩 **1200–2500 行 / 2–5 周**；满射 **≥10 年量级 / 不作目标** |
| **A7** | **数值 $\mathbb{Z}^2$ Snapper–Kleiman 格**：`weierstrassCurvePairing`（Gram $\begin{pmatrix}1&-3\\0&1\end{pmatrix}$，$\det 1$）、`weierstrassSnapperTriple`、`weierstrass_nef_iff`、`weierstrass_ample_cone_iff`、`weierstrass_hslice_hodge_index`、`weierstrassShiodaTatePairing`（秩 $2+r$） | **全部已证（PR #94）**：`WeierstrassSnapperNS.lean:499, 584, 599, 622, 688, 726, 738`（**均已核**）；`weierstrassCurvePairing_det`（`:663`）、`_left_injective`（`:670`）、`_right_nondegenerate`（`:680`）（据报告 01 §2 表） | **§2**（(H7)、$e$/$h$ 的一致性）、**§3**（与 $I_{1,r}$ 的对照——**未统一**）、**§4**（Step 7–8）、**§7**（(H6)、C 段） | **零代价（已证）**；唯一缺口是**它与三维几何的连线**（即 A6） |
| **A8** | **$X_{f,g}$ 的光滑性 / $\omega_X\cong\mathcal{O}_X$（CY 条件）** + 光滑轨迹上 $\omega_{X/S}\cong\mathcal{O}$ | **prose**（`sec2.tex:60`）；卡级有 `WeierstrassRelativeCanonicalGlobal.lean`（PR #88，仿射底 + 光滑卡 + 卡框架闭链原则 `weierstrass_relativeCanonical_iso_unit_of_chartCoboundary`）；光滑轨迹上有 `weierstrass_smoothLocus_omega_iso_unit`（`WeierstrassRelativeCanonicalSmooth.lean:2812`，**已核**，**该文件未跟踪**） | **§2**（(H3)(H8)）、**§4**（(H7) 的 Lefschetz 要光滑）、**§6**（(H4) 的 $G_1$）、**§7**（(H5) 的 $H^2$ 格） | 光滑性判据（雅可比）**1–2 周 / 100–200 行**；`ω_X ≅ 𝒪_X` 整体化**中等**（需相对典范粘合）；`WeierstrassRelativeCanonicalSmooth.lean` 需先过 PR |
| **A9** | **Kodaira 十类数值表**：`KodairaFiber.{ordDelta,fiberLct,deltaLct}`、`kodaira_delta_lct_ge_one_sixtieth`、`kodaira_delta_lct_eq_one_sixtieth_II_star`、`kodairaLctPoly`、四个 `*_and_klt_iff`、`du_val_star_weighted_discrepancies` | **全部已证**（`BlowupLogDiscrepancy.lean:208,219,235,241`，**均已核**；四个 `*_and_klt_iff` 在 `:60–160`、星号权重在 `:167–190`）—— **但 `fiberLct` 是 `def`（字段），不是几何定理**（`sec3.tex:60` 自陈） | **§2**（(H6) 的 $e(X)$ 逐层求和）、**§5**（(H1) 的比值层、十类表、$1/60$ 地板）、**§6**（纤维层 slc 判据） | **零代价（已证）**；要它成为「几何 lc 判据」需 **§6 (H1)** 的谓词层 |
| **A10** | **`Pic(ℙ²_k) ≅ ℤ` 的满射** | **只有单射** —— `twistClassHom_p2_injective`（`WeierstrassPushforwardIso.lean:2924`，**已核**）。Aglib 有 `Curves/ProjectiveLine/*`（$\mathbb{P}^1$），无 $\mathbb{P}^2$ 的线丛分类 | **§3**（(H4a)、`Pic(Bl_r) = ℤH ⊕ ℤ^{r}`）、**§4**（(H7)(iii) 的 $\mathbb{P}^1$-版；`deg_{ℙ¹} 𝒪(m) = m`） | **周级、可行** |
| **A11** | **`lct` 的定义与 `inf` 层**（`def delta3`、除子赋值论、可居留的 `IsKlt` 实例）+ **`lct` 的构造性/下半连续 + ACC** | **全缺**。$\delta_3$ 只以**假设参数**出现（`{δ₃ : ℚ}` + `hδ`，`Cy3CodimTwoCollision.lean:1047`，**已核**；`CodimTwoLctLowerInput` 假设包）；`Vendor/LogPairs.lean` 的 `IsKlt`（`:344`，**已核**）以**无人居住**的 `HasModelCalculus`（`:320`，**已核**）为条件；Mathlib 无 lc pair、无赋值、无 MMP | **§5**（(H1)(H3)(H4)）、**§6**（(H1)(H6)） | 陈述层 **1–2 天 / 150–350 行**；赋值论 + lsc + ACC **不可行（当前库）** |
| **A12** | **Kollár 式开性 / 局部稳定性（*FoVG* Def–Thm 4.7）**：lc/klt/slc 在平坦族中开、有限解消的一致铺开、有界体积 + 半连续（$S_2$ 开性） | **全缺，且无 vendor 支撑**：`Ports/{Adjunction,Intersection,Kodaira}` 来自 `AxiomMath/MMP`、**无 klt**；`AxiomMath/MMP` 的 `Singularities/{Slc,Deminormal,Semismooth,Snc}/**` 被 Stacks 阻塞（`scout-notes.md` §2.7）；gln 无 slc；`openai/math` 只有逐簇 `IsKltBoundary` 与解消**存在性**（无开性） | **§5**（(H4) 的逐点 $\operatorname{lct}>0$）、**§6**（(H5) 本体，及 K2/K3 的两条路线） | **月级、极高、未闭合** —— **不要排期** |
| **A13** | **曲面相交理论 / $\operatorname{NS}$ 格 / 吹起的存在与交数**（+ Castelnuovo 收缩判据、del Pezzo 分类、一般位置） | **全缺**。有 `Bl_1 ℙ²` 的 4 卡片数据（`StringTheory/BlrScheme.lean`，51 条，**粘合概形未组装**）；`P1xP1Scheme.lean` 的 `p1x1Glue`/`p1x1Base k` 是 4 卡粘合进 `Scheme.GlueData` 的**现成模板**；`DelPezzoLatticeCounts.lean` 的 81 条**格算术**（无条件） | **§3**（(H1)(H2)(H3)(H5)）、**§7**（(H6) 的 $O5$） | $r=1$ 的粘合 **周级**；$r\ge2$ + 曲面相交 **月级以上 / 不可行** |
| **A14** | **`H^i(\mathcal{O}_S)=0$ 的有理曲面 ⇒ `Pic = NS`**（指数列 + Castelnuovo / Kodaira 消失） | **全缺**。有 $R^0$ 侧的 `moduleCohomologyPushforwardMap_bijective_zero`（Aglib）与 $R^1$ 侧未做（§1） | **§3**（(H4b)）、**§4**（Step 10 的 gotcha）、**§7**（D1 附近） | **中等**（需 §1 的 $R^1$/指数列风格机器） |

### 三个 `Flat` 不可互推（附录 A 的口径注记，与附录 C 第 4 条呼应）

| 记号 | 对象 | 状态 | 估 |
|---|---|---|---|
| **(i)** `Flat (scheme W → Spec R)` | 仿射卡 Weierstrass 族（`Proj` 图 + 有限卡覆盖） | **可做**（`weierstrassCubicPoly_quotient_flat` + `HasRingHomProperty.instIsZariskiLocalAtSource`） | 10–20 条 / 1 轮 |
| **(ii)** `Flat (weierstrassPiP2 k 3 hf hg)` | 9 卡粘合 $X_{f,g}\to\mathbb{P}^2_k$ | **可做**（逐卡自由：$\alpha=2$ 秩 2、$\alpha=1$ 秩 3、$\alpha=0$ 用 $x_3$ 可逆化到秩 2） | 3–5 天 |
| **(iii)** `Flat (X → S)` | 族层的粘合族（一般基 $S$） | **未做**（`X_{f,g}` 的 9 卡模型只在 $k$ 是域时构造过） | 1–2 周 |

**三者不可互推**：**(iii) 的 $S$ 是一般基（含 $\operatorname{Spec}\mathbb{Z}[f,g]$），而 (i)(ii) 的底分别是 $\operatorname{Spec}R$ 与 $\mathbb{P}^2_k$。**
把 (i) 的结论当 (iii) 用是本节最容易被忽略的偷换。

### 去重后的独立假设数

$$\underbrace{7}_{§1}+\underbrace{8}_{§2}+\underbrace{6}_{§3}+\underbrace{7}_{§4}+\underbrace{6}_{§5}+\underbrace{6}_{§6}+\underbrace{8}_{§7}=48\quad\longrightarrow\quad\mathbf{14}\ (\text{A1–A14}).$$

**七个封存项的依赖矩阵**（✓ = 直接依赖，△ = 弱/间接依赖）：

$$\begin{array}{c|cccccccccccccc}
 & A1&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11&A12&A13&A14\\\hline
§1\ \text{R}^1/\text{Leray} & \checkmark&\checkmark&\checkmark&\checkmark&\triangle&&&&&&\triangle&&&\\
§2\ \text{Hodge} & \triangle&\triangle&\triangle&\checkmark&\checkmark&\triangle&\checkmark&\checkmark&\checkmark&&&&&\\
§3\ \text{NS} & & & &\triangle&\triangle&&\triangle&&& \checkmark&&&\checkmark&\\
§4\ \text{Pic 收缩} & &\checkmark& &\triangle&&\checkmark&\checkmark&\checkmark&&&&&&\\
§5\ \text{一致 }\delta_3 & &\triangle&\checkmark&&&&& &\checkmark&&\checkmark&\triangle&&\\
§6\ \text{slc 开性} & &\triangle&\checkmark&&&&&\checkmark&\checkmark&&\checkmark&\checkmark&&\\
§7\ \text{Torelli} & &\triangle&&\triangle&\checkmark&\checkmark&\checkmark&\triangle&&&&&\checkmark&\triangle
\end{array}$$

**读数**：**A4（`R^q` 机器）与 A7（$\mathbb{Z}^2$ 格）是被依赖最广的两条**（各 5 项）；**A5（Hodge 理论）与 A11/A12（`lct` + Kollár 开性）是三条最贵的墙**。
**A7 与 A9 已证且零代价** ⟹ 本汇编的「最划算动作」是**先把 A4 的 import 做掉**，它一次性解锁 §1 的 `R^q`/Leray、§2 的 $h^{0,q}$、§7 的 $R^1\pi_*\mathbb{C}$。

---

# 附录 B：可直接插入 `paper30b` 的三段 LaTeX

## B.0 落点（**只插一处**）

**落点 = `I:\birkar-paper-draft\paper30b\sec7.tex`（`\section{边界、逆向与冻结支线}\label{sec:boundary}`，编译后 = §9）。**
具体锚点：**插在第 99 行那一段「`\textbf{T3-b 与 Tier 4 的后续（PR~\#104、\#105、\#112、\#114）。}`」之后**
—— 该段末句正是七项的全部「仍未做」清单：
「$\textbf{\upshape 仍未做}$：\texttt{kltOpens}、\texttt{IsSlc}／\texttt{IsKlt}、$X_{f,g}\to B$ 的平坦性、$I_n$／$I_n^{*}$（$n\ge1$）与 split／non-split 细分，以及 $I_{1,r}=\operatorname{NS}(\operatorname{Bl}_r\PP^{2})$ 这一几何实例化。」
插在该段之后，正是把这句「仍未做」升级为「conditional」。

**为什么不插 `sec5.tex`（编译 §7）**：`sec5.tex` 是 `\section{算术侧面：价格、高度与算术张量界}\label{sec:arithmetic}`（编译 §7），
内容是价格、高度、算术张量界与 `eq:10minus1347`；**Tier 账本与「仍未做」清单不在那里**，而在 `sec7.tex`（§9）的 L83「优先级账本」与 L99。
七项中的六项在 `sec7.tex` 被登记为「仍未做」（`sync-notes.md:332` 是同一张清单），第七项（§1 的 `R¹`/Leray）也在 `sec7.tex` 的 Tier 2 段（L83）。
**因此主段只落 `sec7.tex`；`sec5.tex:90` 后的 $\delta_3$ 数值附段若作者坚持要，请单独判断，不要与本段同时插（避免重复申报）。**

**编号口径提醒**：`sec0`=§1、`sec1`=§2–§3、`sec2`=§4、`sec3`=§5、`sec4`=§6、**`sec5`=§7**、`sec6`=§8、**`sec7`=§9**。
本段引用的标签 `\S\ref{sec:domain}` 式标签若已存在于正文，请作者自行换成既有标签；本汇编**虚构了三个新标签**
（`\label{sec:t4-conditional}`、`\label{prop:t4-r1}`、`\label{rem:t4-hypotheses}`），**无需改动 `main.aux`**，在新增段落处 `\label` 即可。

## B.1 第一段：条件定理（七项的 conditional 形态）

```latex
\paragraph{Tier~4 七项的条件定理形态}\label{sec:t4-conditional}
本文的七项 Tier~4 条目（$\operatorname{Pic}$ 的收缩、$R^{1}\pi_{*}$／Leray、Hodge 菱形、$I_{1,r}=\operatorname{NS}(\operatorname{Bl}_{r}\PP^{2})$ 的几何实例化、
一致 $\delta_{3}$、族层 \texttt{IsSlc}／\texttt{IsKlt} 的开性、Torelli 与粗模空间）目前都\textbf{不能}写成无条件定理，
但\textbf{全部}可以写成一个\textbf{条件定理}（假设清单 $\Rightarrow$ 结论），并且其中两项的条件已\textbf{几乎全在}
本仓库与 \texttt{Aglib} 的已证范围内。下面按依赖顺序列出七条，记
$B=\PP^{2}_{k}$、$X=X_{f,g}=\texttt{weierstrassCY3}\;k\;hf\;hg$、$\pi=\texttt{weierstrassPiP2}$、$\sigma=\texttt{weierstrassSigmaP2}$、
$\mathcal O_X(d\sigma+nH)=\texttt{weierstrassDivLineBundle}\;k\;hf\;hg\;d\;n$、$H=\pi^{*}\mathcal O_B(1)$。
\begin{enumerate}\itemsep2pt
\item\textbf{（$R^{1}\pi_{*}$ 与 Leray）}\label{prop:t4-r1}设 $\pi$ 平坦、真、局部有限表现，纤维为平面三次曲线 $V(W_b)\subset\PP^{2}_{\kappa(b)}$。
则 $R^{q}\pi_{*}\mathcal O_X=0$（$q\ge2$）、$R^{1}\pi_{*}\mathcal O_X\cong\mathcal O_B(-3)=L^{-1}$ 是线丛（$L=\pi_{*}\omega_{X/B}\cong\mathcal O_B(3)$）、
$R^{1}\pi_{*}\mathcal O_X(a\sigma+bH)=0$（$a\ge1$），且两列 Leray 长正合退化，给
$$h^{0}(X,\mathcal O_X)=1,\quad h^{1}=h^{2}=0,\quad h^{3}(X,\mathcal O_X)=1,\qquad \chi(\mathcal O_X)=0 .$$
仓库侧已证的零次层 $\pi_{*}\mathcal O_X(d\sigma+nH)\cong\mathcal O_B(n)\oplus\bigoplus_{j=2}^{d}\mathcal O_B(n-3j)$（PR~\#98）与
欧拉特征闭式 $2\chi=3a^{3}-3a^{2}b+ab^{2}-a+6b$（PR~\#94）\textbf{双向一致}：设 $R^{1}\pi_{*}\mathcal O_X=\mathcal O_B(-m)$，则
$2\chi(\mathcal O_X(bH))=(b+2)(b+1)-(b-m+2)(b-m+1)=2mb-m^{2}+3m$，与已证闭式的 $6b$ 比较\textbf{唯一强迫} $m=3$（常数项 $-9+9=0$）。
故 $a=0$ 时 $\chi(\mathcal O_X(bH))=3b$ 的\textbf{线性}（而非二次）恰是 $R^{1}\neq0$ 的指纹，不是符号问题。
\item\textbf{（Hodge 菱形）}若分次推前与上条成立，且 $X_{f,g}$ 在非空 Zariski 开集 $U$ 上光滑、$\omega_{X}\cong\mathcal O_X$，
则 $U$ 上 $h^{1,1}=h^{2,2}=2$、$h^{2,1}=h^{1,2}=272$，且 $e(X)=2(h^{1,1}-h^{2,1})=-540$；
配合上条的 $h^{0,q}=(1,0,0,1)$ 得整条菱形。两条独立路线交叉吻合：逐层 Kodaira 纤维求和给
$e(X)=e(\Delta\setminus C)\cdot1+e(C)\cdot2=-972\cdot1+216\cdot2=-540$（$p_{a}(\Delta)=\binom{35}{2}=595$、$|C|=12\cdot18=216$ 个尖点、
$g(\nu\Delta)=379$、$e(\Delta)=-756$），而模空间计数给
$\dim H^{0}(\mathcal O(12))+\dim H^{0}(\mathcal O(18))-\dim\mathrm{PGL}_{3}-1=\binom{14}{2}+\binom{20}{2}-8-1=91+190-9=272=h^{2,1}$。
\textbf{菱形三条边由第 1 条严格算出}；中间两行依赖 Hodge 理论、Shioda--Tate 与 Noether--Lefschetz 型论证，本文不作无条件断言。
\item\textbf{（$I_{1,r}=\operatorname{NS}(\operatorname{Bl}_{r}\PP^{2})$）}若 $\operatorname{Bl}_{r}\PP^{2}$（$1\le r\le8$、一般位置 $r$ 点）作为概形存在且曲面相交理论可用，
则 $\operatorname{NS}(\operatorname{Bl}_{r}\PP^{2})$ 是秩 $1+r$ 的自由格，Gram 矩阵 $I_{1,r}=\mathrm{diag}(1,-1,\dots,-1)$，
$K=-3H+\sum_{i}E_{i}$、$K^{2}=9-r$，且\texttt{IsMinusOne}／\texttt{IsRoot} 的计数 $E(r)=0,1,3,6,10,16,27,56,240$ 与
$\Phi(r)=0,0,2,8,20,40,72,126,240$（$r=0,\dots,8$）\textbf{就是曲线计数}。
格算术侧（\texttt{gram\_delPezzoLattice}、\texttt{dpK\_self}、\texttt{card\_minusOneFinset}、\texttt{card\_rootFinset} 及其表、\texttt{degree\_bounds\_of\_isMinusOne}、\texttt{abs\_degree\_le\_three\_of\_isRoot}）
\textbf{无条件已证}；缺的只是「该格\emph{就是} $\operatorname{NS}$」这一几何实例化。
\item\textbf{（$\operatorname{Pic}$ 的\textbf{收缩}而非满射）}对任意域 $k$ 与任意齐次 $(f,g)$（$12,18$ 次），
若纤维 $F=X\times_{\PP^{2}_{k}}\operatorname{Spec}k$ 作为\textbf{概形}存在且真、整、维数 $1$，则存在群同态
$r:\operatorname{Pic}(X_{f,g})\to^{+}\ZZ\times\ZZ$ 使 $r\circ\texttt{weierstrassPicHom}=\mathrm{id}$，
显式构造为 $r(P):=(P\cdot F,\;P\cdot\ell+3P\cdot F)$（$\ell\subset\sigma\cong\PP^{2}_{k}$ 为直线），
它\textbf{正是}PR~\#94 的 Snapper--Kleiman 数值类映射（$I(D,F)=D_{1}$、$I(D,\ell)=D_{2}-3D_{1}$）。
这正是 PR~\#115 的 \texttt{residual5\_hA'\_of\_pic\_retraction} 所消费的假设；\textbf{满射}（$\operatorname{Pic}(X)\cong\ZZ^{2}$）不必要，
且作为无一般性条件的陈述\textbf{为假}（$k=\CC$、$f=0$、$g=cq^{3}$、$q$ 无重因子六次、$c\neq0$ 满足 $(4,6)$-极小与 $\Delta=27c^{2}q^{6}\not\equiv0$，
但等纤维平凡、$\operatorname{rank}\operatorname{Pic}(X)\ge3$）。
\item\textbf{（一致 $\delta_{3}$）}在次数有界类（$\deg f=12$、$\deg g=18$）上，若该类落在单一有限型参数空间且 $\lct$ 在平坦族上构造性、下半连续，则
$\delta_{3}(\PP^{2}):=\inf\lct(X_{f,g},\pi^{*}\DD)>0$，且 $\forall c>1/12$、$0<t<\min\{1,\delta_{3}/c\}$ 有 $(X,tD_{c})$ klt。
\textbf{无界类为假}（两条独立坍缩机制，均在核内钉死到权比值层）：$f=0$、$g_{m}=s^{5}t^{5}(s+t^{m})$ 给 $\lct\le1/(72m+60)\to0$；
抵消族 $(-3s^{2}+s^{m},2s^{3})$ 在 $(2,3,2,0)$ 权下给 $\lct\le1/(8+2m)\to0$ 且\textbf{处处} $(4,6)$-极小。
次数界把两者截住（$\deg g=18\Rightarrow m\le8$ 给 $1/636$；$\deg f=12\Rightarrow m\le12$ 给 $1/32$），但那是算术，不是 $\delta_{3}>0$ 的证明。
内核已证的 $1/60$（$\operatorname{ord}\DD\le24$、$II^{*}$ 取等）、$1/72$（$\operatorname{ord}\DD\le36$、$I_{30}^{*}$）、$1/636$、$1/3444$、$1/1140$、$1/756$、$1/396$
是\textbf{四种不同对象}的数，叠不出 $\delta_{3}$ 的定理。
\item\textbf{（族层开性）}设 $S$ 约化局部 Noether、特征 $0$，$\pi:X\to S$ 平坦、有限表现、真、几何纤维纯维且 $K_{X/S}$ 在余维 $1$ 处 $\QQ$-Cartier，$\operatorname{Supp}\Delta$ 不含纤维；
则 $\{s:(X_{\bar s},\Delta_{\bar s})\ \text{为 slc}\}$（resp.\ klt、lc）在 $S$ 中 Zariski 开。
纤维层判据已闭合到\textbf{只差一层谓词}：$(\PP^{2},E_{b})$ 在 $t=1$ 处 lc $\iff$ $(E_{b},0)$ slc
$\iff$（$E_{b}$ 半正规且 $\nu^{*}\omega_{E_{b}}$ 至多单极点，即 $\mathrm{Diff}$ 系数 $\le1$）$\iff$ 型 $\in\{I_{n}:n\ge0\}$，
与 \texttt{KodairaFiber.fiberLct} 恰在 $I_{n}$ 取 $1$、其余七类取 $5/6,3/4,2/3,1/2,1/3,1/4,1/6$ 逐行一致；
$IV$ 的普通三重点\textbf{半正规但 $\mathrm{Diff}$ 系数为 $2$}，故半正规单独不够。
\item\textbf{（Torelli 与模空间）}去标记定理~\ref{thm:C-model} 的模空间读法是标记数据层的单射（$\sigma'=\sigma$、$\pi'=\alpha\circ\pi$ 唯一），
这只是\textbf{纤维化结构层}的刚性；$g=1$ 层有真正的 Torelli（$M_{1,1}(k)\cong\mathbb A^{1}_{j}(k)$、稳定子 $\mu_{2},\mu_{4},\mu_{6}$）；
$\ZZ^{2}$ Snapper--Kleiman 格上数值类被钉死（\texttt{residual4\_normal\_form}）。
\textbf{三重 $X_{f,g}$ 的 Torelli}（global／generic／finite／infinitesimal 四级）与\textbf{粗模空间}存在性（Moduli Thm~1.14）
需要 $H^{3}$、Hodge 滤过、Gauss--Manin、周期域与 $H^{2}$ 格，本文不作任何断言；连 $h^{1,1},h^{2,1}$ 都未在仓库中声称。
\end{enumerate}
```

## B.2 第二段：假设说明（去重后的 14 条共用假设）

```latex
\paragraph{Tier~4 条件定理的假设清单：十四条共用假设}\label{rem:t4-hypotheses}
上面的七条共列了 $48$ 条假设，去掉重复后是\textbf{十四条}（记为 (A1)--(A14)）；
本文把它们按「离已证有多近」分成三档，这一分级本身就是本节的结论之一。
\textbf{第一档（已证、零代价，三条）}：(A7) $\ZZ^{2}$ Snapper--Kleiman 格（\texttt{weierstrassCurvePairing}、\texttt{weierstrassSnapperTriple}、
\texttt{weierstrass\_nef\_iff}、\texttt{weierstrass\_hslice\_hodge\_index}、\texttt{weierstrassShiodaTatePairing}，PR~\#94）；
(A9) Kodaira 十类数值表（\texttt{KodairaFiber.ordDelta}／\texttt{fiberLct}／\texttt{deltaLct}、\texttt{kodaira\_delta\_lct\_ge\_one\_sixtieth}、四个 \texttt{*\_and\_klt\_iff}）——
注意这三个是 \texttt{def}（字段），不是几何 lc 判据；以及 (A1) 的一个侧面：$\pi_{*}\mathcal O_X(d\sigma+nH)$ 的真层同构（PR~\#98）。
\textbf{第二档（Aglib 已有、本仓库只差 import 与实例化，一条）}：(A4) $R^{q}$ 机器 —— \texttt{Aglib} 的 \texttt{(pushforward f).rightDerived n}、
\texttt{higherDirectImageFlatBaseChangeMap\_isIso\_app}、\texttt{derivedPushforwardPlus}、\texttt{Sheaf.H}／\texttt{projectiveCohomologyDim}／\texttt{projectiveEulerChar}
与 \texttt{SerreLeray(.Edge)} \textbf{已经在依赖内}，但本仓库\textbf{一格未用}；
Mathlib 侧只有 \texttt{Scheme.Modules.pushforward} 与谱序列的骨架，\textbf{没有} $R^{q}$、\textbf{没有} Leray。
把这条接上，一次性解锁 $R^{1}\pi_{*}$／Leray 的「两列长正合」形态、Hodge 菱形的 $h^{0,q}$ 边、以及三层 Torelli 所需的 $R^{1}\pi_{*}\CC$。
\textbf{第三档（真缺口，十条）}：(A1) 相对 \texttt{Proj}／分次推前基建（仓库自记「\textbf{在 Mathlib v4.34.1 与 Aglib pinned revision 都不是定理}」）；
(A2) $\texttt{IsProper}\,\pi$（全仓零命中，须先有 (A1)）；(A3) $\texttt{Flat}$ —— \textbf{三个不同对象不可互推}：
仿射卡族 $\texttt{scheme W}\to\texttt{Spec}\,R$（可做，$10$--$20$ 条）、九卡粘合 $\pi:X_{f,g}\to\PP^{2}_{k}$（可做，逐卡自由：$\alpha=2$ 秩 $2$、$\alpha=1$ 秩 $3$、$\alpha=0$ 用 $x_{3}$ 可逆化到秩 $2$）、
族层 $X\to S$（未做）；(A5) $H^{3}$／Hodge 理论／周期域（Mathlib 对 \texttt{Torelli|period domain|Hodge|Shioda|Mordell} 全部零命中，
上游 \texttt{TauCeti.Geometry.Hodge.Dimension} 未 vendor 且 Lean 钉子 \texttt{v4.37.0} 与本文 \texttt{v4.34.1} 不兼容）；
(A6) 几何到数值的通道（$\operatorname{Pic}(X_{f,g})\to\ZZ^{2}$ 的\textbf{收缩}可无条件构造，\textbf{满射}为假）；
(A8) $X_{f,g}$ 的光滑性与 $\omega_{X}\cong\mathcal O_X$（现为 prose；光滑轨迹上 \texttt{weierstrass\_smoothLocus\_omega\_iso\_unit} 所在文件\textbf{尚未并入 main}）；
(A10) $\operatorname{Pic}(\PP^{2}_{k})\cong\ZZ$ 的\textbf{满射}（现仅单射 \texttt{twistClassHom\_p2\_injective}）；
(A11) $\lct$ 的定义、除子赋值论与 \texttt{IsKlt} 的\textbf{可居留实例}（现 $\delta_{3}$ 只作假设参数出现，\texttt{Vendor/LogPairs.IsKlt} 挂在\textbf{无实例}的 class \texttt{HasModelCalculus} 上）；
(A12) Kollár 式开性／局部稳定性（\texttt{AxiomMath/MMP} 的 \texttt{Singularities/Slc} 一路被阻塞，\texttt{Ports} 三件来自 MMP 但\textbf{没有 klt}）；
(A13) 曲面相交理论、吹起与 Castelnuovo 收缩判据（$\operatorname{Bl}_{1}\PP^{2}$ 只有卡层、\textbf{粘合概形未组装}；$r\ge2$ 全缺）；
(A14) 有理曲面的 $\operatorname{Pic}=\operatorname{NS}$（指数列 + Castelnuovo／Kodaira 消失）。
\textbf{两条最划算的动作}：先把 (A4) 的 import 做掉（它被七项中的三项直接依赖、另两项间接依赖）；
再把 (A6) 的\textbf{收缩}造出来（其唯一硬假设是纤维概形化与 $\texttt{IsProper}\,F_{b}$，均在 Mathlib + Aglib 能力内）。
\textbf{三条不要排期}：(A5)、(A11) 的赋值／\texttt{lsc}／\texttt{ACC} 半边、(A12)（三者都需要先造 Hodge 理论库或 MMP 级库）。
```

## B.3 第三段：状态声明（一句「conditional，不是 open/未做」）

```latex
\paragraph{Tier~4 条目的状态：\texttt{conditional}，不是 \texttt{open}，也不是「未做」。}
上面 (1)--(7) 的七条与 (A1)--(A14) 的十四条假设说明了一件事：
\textbf{这七项的状态应记为 \emph{条件定理}（conditional），而不是 \emph{open}（开放问题），也不是「未做」。}
两种记法的差别不是措辞，而是\textbf{可证伪性}：记成「未做」时读者不知道要证什么；
记成条件定理后，每一项都有一条明确的「若 (Ak) 成立则结论成立」的蕴含，且\textbf{其中两项}（$R^{1}$／Leray、$\operatorname{Pic}$ 的收缩）的假设
已经落在 Mathlib \texttt{v4.34.1} + \texttt{Aglib} \texttt{4f65be4e} + 本仓库的已证能力之内，属于\textbf{可近期闭合的工程缺口}。
反过来也要写清\textbf{哪一句确实是 \texttt{open}（开放数学）}：三重 $X_{f,g}$ 的 Torelli 四级、粗模空间的存在性（Moduli Thm~1.14）、
全维赋值 $\lct$ 的构造性与下半连续（HMX 的 \texttt{ACC} 只把值集在递增方向良序化，\emph{不}给正下界：固定维数与固定系数集下 $\lct(x^{d}+y^{d})=2/d\to0$ 完全被 \texttt{ACC} 允许）、
Kollár 局部稳定性与一般族 klt 开性、$I_{1,r}=\operatorname{NS}(\operatorname{Bl}_{r}\PP^{2})$ 的几何实例化、
以及「$f\neq0$ 带抵消对 $1/3444$ 的比对」。
以及\textbf{哪一句是假的}：$\operatorname{Pic}(X_{f,g})\to\ZZ^{2}$ 的\textbf{满射}作为无一般性条件的陈述为假（反例落在源类 $\mathfrak{F}_{\mathrm{ell}}$ 内）；
一致 $\delta_{3}>0$ 在\textbf{全体 $(f,g)$} 上为假，在\textbf{只加 $(4,6)$-极小性}的类上也为假；
「HMX 的 \texttt{ACC} 蕴含正下界」为假；「半正规单独即 1 维 \texttt{slc}」为假（$IV$ 的三重点）；
「\texttt{uslc} 是 \texttt{slc} 轨迹」为假（它仍允许 $II$／$III$／$IV$）；
「去标记 $=$ 三重 Torelli」、「$M_{1,1}=$ 族层 Torelli」、「$\ZZ^{2}$ 格唯一 $=\operatorname{Pic}$ 唯一」、「$281<703$ 推出 $\DD$ 映射准有限」四句均为假。
% 状态表（可选，若版面紧张可整段删去）
```

## B.4 落点与锚点的精确说明（给作者的操作清单）

1. 打开 `I:\birkar-paper-draft\paper30b\sec7.tex`。
2. 定位到第 99 行段的结尾（该段以 `\textbf{\upshape 仍未做}：\texttt{kltOpens}、\texttt{IsSlc}／\texttt{IsKlt}、$X_{f,g}\to B$ 的平坦性、$I_n$／$I_n^{*}$（$n\ge1$）与 split／non-split 细分，以及 $I_{1,r}=\operatorname{NS}(\operatorname{Bl}_r\PP^{2})$ 这一几何实例化。\par}` 结尾）。
3. 在该行**之后**插入 B.1 → B.2 → B.3 三段（顺序固定：条件定理 → 假设清单 → 状态声明）。
4. **不要**同时在 `sec5.tex`（编译 §7）插同一段；`sec5.tex:90` 后的 $\delta_{3}$ 数值段若要做，请单独判断并在 `sync-notes.md` 记录，避免两处重复申报。
5. 新增的 `\label` 只有三个（`sec:t4-conditional`、`prop:t4-r1`、`rem:t4-hypotheses`），不会与既有标签冲突；
   `\ref{thm:C-model}` 已在正文定义（去标记定理），无需新建。
6. **本文未新增／修改任何 Lean 文件**，故 `Audit.lean` 登记与 `gate.sh` 计数**不需要更新**（若后续按附录 A 的第二档落地新模块，再按仓库惯例登记代表短名并过 `gate.sh`）。

---

# 附录 C：报告间的冲突与我此前的口径错误

**说明**：本附录分两块 —— **C.1 已确认的三条已知口径错误**（题面给出的，已逐条查证）、
**C.2 本次综合新发现的三条**（其中 1 条是本汇编自己发现的算术/措辞更正）。

## C.1 三条已知口径错误（已查证）

### C.1.1 `Weierstrass*Discrepancy*.lean` **不存在**

* **来源**：报告 04 §1.1(d) 的记录。
* **查证**：`glob **/Weierstrass*Discrepancy*.lean` 在 `I:\birkar-local` 零命中。
* **实际的相关模块**：与「discrepancy」相关的只有 `BirkarProblem6/StringTheory/BlowupLogDiscrepancy.lean`（413 行）；
  $\delta$-lct / $\delta_3$ 的其余承载模块是 `StringTheory/Cy3*Lct*.lean`、`Cy3CodimTwoCollision.lean`、
  `Rules/WeierstrassMultStratification.lean`、`Rules/WeierstrassKodairaStrata.lean`（深度分层，PR #112）、
  `StringTheory/WeierstrassNumericalAlignment.lean` 与 `TensorGeometry/GeneralHMTCBridge.lean`。
* **另**：`StringTheory/WeierstrassCY3Demarking{Residual2,3,4,5}.lean` 里**没有** $\delta_3$ / lct 内容
  （grep `delta3|δ3|lct|1/60` 零命中）——**去标记字段与一致阈值是两条独立的线**。

### C.1.2 `pushforwardFwd_bij_on_chart` **应为 `fwdTuple_injective` / `fwdTuple_surjective`**

* **来源**：报告 02 §2.3 #5 的记录。
* **查证（本汇编已核）**：`StringTheory/WeierstrassPushforwardIso.lean:2251` 是 **`fwdTuple_injective`**、
  `:2697` 是 **`fwdTuple_surjective`**；两者对**任意开 `V : (ProjectiveSpace k (Fin 3)).Opens`**（不是只对卡）成立。
  同文件 `:2794` 是 `weierstrassPushforwardIso`（经 `PresheafOfModules.isoMk` + `SheafOfModules.fullyFaithfulForget.preimageIso` 组装）。
* **口径**：`π_*𝒪_X(dσ+nH) ≅ ⨁_{o∈{0}∪[2,d]} 𝒪_B(n−3·poleOrder o)` 是**真层定理**（PR #98）；
  指针里的旧名 `pushforwardFwd_bij_on_chart` **不存在**，且旧名隐含的「只在卡上」也是错的（实际对一切开成立）。

### C.1.3 PR #61/#62 的「$\ZZ^2$ 格上的 Zariski 分解」**不存在**

* **来源**：报告 05 §1.8(1) 的记录。
* **查证**：PR #62 是 `Ports/Adjunction.lean`、`Ports/Intersection.lean`、`Ports/Kodaira.lean` 的 `AxiomMath/MMP` 移植
  （真 Zariski 层上同调上的 $\PP^{n}$ Kodaira 消失与 Serre 对偶），与「格上的 Zariski 分解」无关（`README.md:40`）。
* **最接近的东西**：PR #94 的 `weierstrassCurvePairing` / `weierstrass_nef_iff` / `weierstrass_ample_cone_iff` /
  `weierstrass_hslice_hodge_index` 与单模性 `weierstrassCurvePairing_det`；
  而「数值类唯一」正是 `residual4_normal_form`（§7 的 C 段）。

## C.2 本次综合新发现的三条

### C.2.1 **`weierstrassSnapperTriple` / `weierstrassSecondChern` / `weierstrassPicHom` 是 `def`，不是 `theorem`**（口径更正）

* **来源**：本汇编核对。
* **事实（已核）**：
  * `weierstrassSnapperTriple : (k : Type) [Field k] → (D₁ D₂ D₃ : ℤ × ℤ) → ℤ` 是 **`def`**（`WeierstrassSnapperNS.lean:499`）；
  * `weierstrassSecondChern : (ℤ × ℤ) →ₗ[ℤ] ℤ := (-6) • sigCoeff + 36 • hCoeff` 是 **`def`**（`WallCY3Intersection.lean:250`）；
  * `weierstrassPicHom : ℤ × ℤ →+ PicardGroup (weierstrassCY3 k hf hg)` 是 **`def`**（`WeierstrassLineBundles.lean:1406`）；
  * `weierstrassR0EulerChi` / `weierstrassCY3EulerChiNonneg` / `weierstrassCY3EulerChi` 是 **`def`**（`WeierstrassSnapperNS.lean:413, 420, 429`）；
  * `KodairaFiber.ordDelta` / `fiberLct` / `deltaLct` 是 **`def`**（`BlowupLogDiscrepancy.lean:208, 219, 235`）；
  * `depthBaseOpens` / `uslc` 是 **`def`**（`WeierstrassKodairaStrata.lean:181, 933`）；`minOpens46` 是 **`def`**（`WeierstrassFamilySlcAndLiteralA3.lean:1410`）。
* **为什么必须更正**：多份报告与 Tier 账本把它们**写成「已证定理」**（例如「`weierstrassSnapperTriple` 给 $\sigma^3=9$……」）。
  严格说：它们是**定义**（把某个显式的三线性型 / 线性型 / 显式整数写死），而**真正被证成定理**的是它们的**取值恒等式**——
  例如四个特化 `weierstrassSnapper_sig_cube` / `_sig_sq_H` / `_sig_H_sq` / `_H_cube`（给 `9, −3, 1, 0`）、
  `weierstrass_hrr_check`（`WeierstrassSnapperNS.lean:584`，**已核**）、`weierstrassRiemannRochEuler_eq`（`WallCY3Intersection.lean:355`，**已核**）、
  `isWallCalabiYauIntersection_weierstrass`（`:375`，**已核**）、十类 `deltaLct` 的实例化（`WeierstrassNumericalAlignment.lean:323–513`，**已核**）。
* **影响**：不影响任何结论（定义 + 取值定理合起来才是完整内容），但**论文与账本的措辞应区分**：
  「`weierstrassSnapperTriple` 是定义；`weierstrassSnapper_sig_cube` 等说它取 $9,-3,1,0$」。

### C.2.2 **报告 01 §4.1 的反例里「缩放指数」写法有误**（算术/措辞更正，本汇编发现）

* **原句**：报告 01 §4.1「每个 $q(b)\neq0$ 的纤维 $y^{2}=x^{3}+c\,q(b)^{3}$ 都同构于常曲线 $E_0:y^{2}=x^{3}+c$（代换 $x\mapsto q(b)^{2}x$, $y\mapsto q(b)^{3}y$）」。
* **核对**：按标准 Weierstrass 缩放 $(x,y)\mapsto(u^{2}x,u^{3}y)$：
  * 若取 $u=q(b)$（即 $u^{2}=q(b)^{2}$、$u^{3}=q(b)^{3}$），代入 $x=X/q^{2}$、$y=Y/q^{3}$ 得
    $Y^{2}/q^{6}=X^{3}/q^{6}+cq^{3}$，即 $Y^{2}=X^{3}+c\,q^{9}$ ——**不是 $E_0$**。
  * 正确取 $u^{2}=q(b)$（$k=\mathbb{C}$ 代数闭上 $u=q(b)^{1/2}$ 存在），则 $u^{6}=q(b)^{3}$，代入得
    $q^{3}Y^{2}=q^{3}X^{3}+cq^{3}$，除以 $q^{3}$ 得 $Y^{2}=X^{3}+c$ ——**是 $E_0$**。
* **结论**：**反例本身（等纤维平凡、每根 $q(b)\ne0$ 的纤维 $\cong E_0$）完全成立**，
  只需把缩放的指数写成 $u^{2}=q(b)$（而非 $u=q(b)$）。**本汇编 §4 ④(1) 已按正确写法给出。**
* **影响**：不影响 $\operatorname{rank}\operatorname{Pic}(X)\ge3$ 的结论；只影响可复核性（按错写法读者会把 $c q^{9}$ 当成 $c$）。

### C.2.3 **两处「报告间的不一致」其实是量词不同，但必须在账本里写清才不会互相打脸**（口径更正）

* **不一致 A：`Pic(X) ≅ ℤ²` 的满射性。**
  报告 01 §4.1–§4.2 断言 **(S-surj) 为假**（反例落在论文自己的源类 $\mathfrak{F}_{\mathrm{ell}}$ 内）；
  而 `FutureWork.md:85,95,166,174` 与 §7 的 Tier 账本把它记为「**Still open** / 仍未做」。
  **裁决**：两者可同时为真，因为**量词不同** —— 账本原句是
  「surjectivity of `weierstrassPicHom`（`Pic(X) = ℤ²` **for very general `f, g`**）」，
  而 01 的反例针对「**$\forall k,\forall f,\forall g$**」。
  ⟹ **账本必须补上量词**（「for very general $f,g$、$k=\mathbb{C}$、先解消后的光滑模型」），否则「open」是错的（无量化词时命题已被反驳）。
  同时「`Pic` 满射是 `Residual5` 的前置条件」也必须改（`residual5_hA'_of_pic_retraction` **只需要收缩**）。
* **不一致 B：「DONE」与「不能申报成新结果」。**
  `FutureWork.md` Tier 4 第一条把 `M_{1,1}` 粗模双射与稳定子 `<{2,4,6}` 记为 **DONE**（连同 `weierstrassJ_eq_iff_isomorphic`、`weierstrassJ_surjective`）；
  而报告 05 §1.2 与 §4.3 第 6 条说它与 Mathlib 的
  `WeierstrassCurve.exists_variableChange_of_j_eq`（`Mathlib/AlgebraicGeometry/EllipticCurve/IsomOfJ.lean:331`，可分闭域、一般方程、任意 `VariableChange`）
  **重叠**，**不能申报成独立于 Mathlib 的分类定理**。
  **裁决**：两句都对，不冲突 —— **「DONE」指的是本仓在短形式 + $k^{\times}$-轨道精细形上落了一遍**（有 `wDisc_scale`/`weierstrassJ_scale` 与三个稳定子），
  **不是指新数学**。⟹ 论文与账本必须写明「与 Mathlib 的重叠」，否则构成过度申报（报告 05 §4.3 第 6 条正是为此）。
  建议的措辞：「我们把 Mathlib 的 `exists_variableChange_of_j_eq` 在短 Weierstrass 形式与 $k^{\times}$-轨道形式下实例化，并补上三处稳定子 $\mu_{2},\mu_{4},\mu_{6}$ 与 $j$ 的满射；分类定理本体在 Mathlib 中已有。」
* **另有一条「三处混称」已在本汇编附录 A 展开**：`Flat` 有**三个不同对象**（仿射卡族／九卡粘合 $\pi$／族层 $X\to S$），
  而 §1、§5、§6 的假设清单里都把它写成同一个词 `Flat`。**三者不可互推**，必须在论文里分别标注（附录 A 的 A3 表）。

## C.3 其它「已核可丢」的名字与行号（避免下一次再凭记忆）

| 名字 / 位置 | 状态（本汇编已核） |
|---|---|
| `weierstrassPicHom` | `WeierstrassLineBundles.lean:1406`（`def`） |
| `weierstrassPicHom_injective` | `WeierstrassPushforwardIso.lean:2962` |
| `twistClassHom_p2_injective` | `WeierstrassPushforwardIso.lean:2924`（**仅单射**） |
| `weierstrassPushforwardIso` | `WeierstrassPushforwardIso.lean:2794`（`def`） |
| `fwdTuple_injective` / `fwdTuple_surjective` | `:2251` / `:2697` |
| `weierstrassH0_eq_one` | `:2909` |
| `weierstrassSigmaP2_pullback_picHom` / `_sigma` | `WeierstrassLineBundles.lean:1751` / `:1827` |
| `weierstrassSnapperTriple` | `WeierstrassSnapperNS.lean:499`（`def`） |
| `weierstrassCurvePairing` | `:622`（`def`） |
| `weierstrass_nef_iff` / `weierstrass_hslice_hodge_index` / `weierstrass_polar_cube_pos` | `:688` / `:726` / `:599` |
| `weierstrassShiodaTatePairing` | `:738`（`def`，秩 $2+r$ 的**格模型**） |
| `p2_eulerChar_twisting_int` | `WeierstrassSnapperNS.lean:394` |
| `weierstrassR0EulerChi` / `weierstrassCY3EulerChiNonneg` / `weierstrassCY3EulerChi_eq_poly` / `weierstrassCY3EulerChi_neg` | `:413` / `:420` / `:471` / `:486` |
| `weierstrass_hrr_check` | `:584` |
| `weierstrassSigmaP2_comp_piP2` | `WeierstrassSchemeDemarkingModel.lean:4199` |
| `weierstrassIncl_isClosedImmersion` | `WeierstrassSchemeDemarkingModel.lean:3889`（`instance`） |
| `weierstrassSecondChern` | `WallCY3Intersection.lean:250`（`def`） |
| `weierstrassRiemannRochEuler_eq` / `isWallCalabiYauIntersection_weierstrass` | `:355` / `:375` |
| 「No Hodge diamond」docstring | `WallCY3Intersection.lean:81–84` |
| 相对 `Proj` 的 honest scope note | `WeierstrassRelativeStructure.lean:101–113` |
| `weierstrassAffineFibreScheme_isIntegral` | `WeierstrassFibreIrreducible.lean:215` |
| `weierstrass_smoothLocus_omega_iso_unit` | `WeierstrassRelativeCanonicalSmooth.lean:2812`（**该文件未跟踪**） |
| `residual4_normal_form` | `WeierstrassCY3DemarkingResidual4.lean:275` |
| `residual4_hA'` / `snapper_numeric_block_nef_free_witness` | `:172` / `:319` |
| `residual4_sigma_ne_impossible` / `residual4_pi_factor` / `residual4_demarking` | `WeierstrassCY3DemarkingResidual5.lean:353` / `:362` / `:410` |
| `residual5_hA'_of_pic_retraction` / `weierstrassPicHom_residual4_hA'` | `:875` / `:797` |
| `residual5_hsecond_iff_subset` / `residual5_hdeg_iff_fibre_compat` | `:187` / `:276` |
| `weierstrass_cy3_demarking_core` | `WeierstrassDemarkingCore.lean:416` |
| `weierstrassJ_eq_iff_isomorphic` / `_surjective` / `weierstrass_stabilizer_generic` | `WeierstrassModuliAndHigherDim.lean:86` / `:166` / `:201` |
| `weierstrass_p2_h0_values` / `weierstrass_param_finrank_281` / `weierstrass_param_finrank_lt_target` | `WeierstrassQuasiFinite.lean:183` / `:193` / `:205` |
| `KodairaFiber.ordDelta` / `fiberLct` / `deltaLct` | `BlowupLogDiscrepancy.lean:208` / `:219` / `:235` |
| `kodaira_delta_lct_ge_one_sixtieth` | `:241` |
| `toKodairaFiber` + 9 条 `rfl` 对应 | `Ports/Gln/Kodaira/FiberBridge.lean:74`，`:127`–`:163` |
| `weierstrass_codimTwo_klt_control` / `weierstrass_codimTwo_delta3_threshold` / `codimTwo_no_uniform_lct_lower_bound` / `weierstrass_codimTwo_bounded_degree_klt_control` | `Cy3CodimTwoCollision.lean:1032` / `:1047` / `:1114` / `:1067` |
| `bounded_eight_uniform_636` | `Rules/WeierstrassMultStratification.lean:479` |
| `newton_edge_3444_le` / `weight_ratio_ge_3444_of_newton_edge` | `Cy3LctExhaustive3444.lean:113` / `:230` |
| `fNeZero_ratio_of_disc_le` / `fNeZero_cancellation_ratio_unbounded` | `Cy3LctFNeZeroCancellation.lean:600` / `:971` |
| `depthBaseOpens` / `uslc` / `uslc_isOpen` / `depthBaseOpens_one_one_le_uslc` | `Rules/WeierstrassKodairaStrata.lean:181` / `:933` / `:939` / `:955` |
| `minOpens46` / `isFiberSLC_smoothOrNodal` | `Rules/WeierstrassFamilySlcAndLiteralA3.lean:1410` / `:2719` |
| `HasModelCalculus` / `IsKlt` / `IsLogCanonical` / `IsKlt.isLogCanonical` | `Vendor/LogPairs.lean:320` / `:344` / `:351` / `:353` |
| `DelPezzoLattice` / `dpForm` / `dpK` / `IsMinusOne` / `IsRoot` | `DelPezzoLatticeCounts.lean:104` / `:114` / `:122` / `:130` / `:136` |
| `gram_delPezzoLattice` / `dpK_self` / `dpAntiK_self` / `dpK_self_pos_iff` / `degree_bounds_of_isMinusOne` | `:225` / `:232` / `:238` / `:243` / `:391` |
| `card_minusOneFinset` / `card_minusOneFinset_table` / `card_rootFinset` / `card_rootFinset_table` | `:975` / `:1007` / `:1016` / `:1037` |
| 两张表的闭式 | $E(r)=r+\binom r2+\binom r5+7\binom r7+\binom r8(\binom r3+\binom r6+r)$；$\Phi(r)=r(r-1)+2\binom r3+2\binom r6+16\binom r8$ |
| **不存在的名字** | `pushforwardFwd_bij_on_chart`、`EllipticCurveDescription`、`WeakMinimal`、`StrongMinimal`、`Weierstrass*Discrepancy*`、「PR #61/#62 的 $\ZZ^2$ 格 Zariski 分解」 |

---

*文件：`I:\birkar-paper-draft\t4-proofs\00-conditional-proofs.md`（本汇编）。*
*本文件**未**改动 `I:\birkar-local` 的任何 Lean 源；**未**运行 `lake`/`lean`；**未**联网（所有经典定理的节号 / 定理号一律标注「未联网核对」）。*
*若发现本文件的某条 `[R]` 标注与 `I:\birkar-local` 不符，请以仓库为准并补进附录 C.3。*









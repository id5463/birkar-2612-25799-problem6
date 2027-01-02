> **⚠️ 历史文档提醒**：本文为手工维护的历史快照，其中文件数、声明数、PR 号与状态汇总可能已过期或与最新 `main` 不符。**仓库实时事实源仅为 [`docs/FILE_MAP.md`](FILE_MAP.md)（由 `python3 scripts/repo_audit.py --write` 生成）、`BirkarProblem6/**/*.lean` 源码、`Audit.lean` 及 GitHub Actions CI。**

# NOVELTY.md — 为什么是新的（以及我们**实际查过**的「不存在」）

> **快照（最近修订，PR #124）。** `main` = `e12bd0e8e26e1c9871294f16a8e49f1f27a9d754`（PR #122 把 dossier `08`–`12` 入库、PR #123 加了 `docs/PROPOSITIONS.md`）。门禁（CI run `53140497238`）：
> `OK: Scanned 488 Lean files; zero sorry/admit/axiom/implemented_by/extern in code.`
> `OK: Audited 3418 declarations (119 axiom-free, 3299 using only subsets of ['Classical.choice', 'Quot.sound', 'propext']).`
> **写作时的历史快照**（本文档初版，PR #119）：`main` = `a0e437c43ed1e5047c95935456142c12e69e7b10`，CI run `53022355049` = **478** / **3412**（119 / 3293）。数字变化来自后续 PR 新增的 Lean 模块（`StringTheory/WeierstrassPushforwardZero.lean`、9 个 `BirkarProblem6/Props/*.lean`），**不是**本目录（`.md`）贡献的。
> 本文件是 `.md`：**不改任何门禁数字、不含一行 Lean**（`gate.sh` 只扫描 `BirkarProblem6/**/*.lean` 与根 `BirkarProblem6.lean`）。
>
> **这个文件是什么。** 对仓库的**主要结果**（§2 的 N1–N14）逐条给出五样东西：
> **(a)** 精确陈述与 Lean 锚点；**(b)** 新颖性论证（先验技术是什么、为什么不是它）；
> **(c)** **缺席证据**（真的跑过哪些检索、返回什么）；**(d)** **可证伪检查**（一个能算出来的具体动作）；**(e)** 诚实保留。
> 另加 §3「**不是新的**」：明确承认的先验、被移植/引用的外部代码、以及**不属于我们**的外部输入 G / A。
> 配套的正确性账本见 [`docs/EVIDENCE.md`](EVIDENCE.md)；七项封存项的条件证明汇编见 [`docs/tier4-proofs/00-conditional-proofs.md`](tier4-proofs/00-conditional-proofs.md)。
>
> **这个文件不是什么。** 不是「世界上不存在」的宣告；本轮**未**使用 `web_search`，唯一外部通道是 `gh api` 与 `gh search code`；
> 「检索 0 命中」一律写成「在 <repo> 上按 <查询> 检索 0 命中（命令见 EVIDENCE §5）」，**不**写成不存在；
> 也不把条件定理说成定理 —— 每条都带状态刻度（C3→C0，定义见 `tier4-proofs/README.md` §3）。

## 0 一句话

我们的「新」不在于发明了新的经典几何：**几何侧的数学内容几乎全是经典定理（Grauert / EGA III / Hartshorne III / 相对对偶 / Leray / Lefschetz (1,1) / Castelnuovo / Shioda–Tate / Kollár 式开性 / HMX）在 Weierstrass 椭圆三重 $X_{f,g}$ 这一个具体模型上的实例化**（这一句是 `tier4-proofs/00-conditional-proofs.md` §0 自己的原话）。
我们的增量在四处，且四处都可被独立复核：

1. **把 Birkar Problem (6) 的判别式规则钉在一个完全可算的模型族上的精确数值层**：十类 Kodaira 纤维的精确 $\delta\text{-}\mathrm{lct}$ 表 + $1/60$ 地板（N4）；余维 $2$ $(4,6)$ 碰撞天花板 $1/(72m+60)$ 与「$m$ 无界 ⇒ **不存在**一致 $\delta_3$」（N5）；$1/3444$ 极值与其唯一权（N6）。
2. **一个精确的反例层**：不是「我们还证不出」，而是**已被自己的 Lean 定理否证**的三条账本句（N10 N11 N12）加两条坍缩机制（N9）。
3. **一个在真概形层上的条件唯一性**（去标记），以及把持有 22 条核心命题的清单压到 3 条的七次残量收缩（N7）。
4. **一本逐行可审计的 Lean 账本**：478 文件 / 3412 条审计声明 / 零 `sorry`，外加一份不进门禁、但逐步骤标 `[R]/[D]/[H]/[G]` 的自然语言 dossier。

外部世界（截至 2026-12-31 我们实际查过的 5 个 Google 语料、`openai/math`、`AxiomMath/MMP`、`anthropics/formal-math`、`constantterm/gln`、`leanprover-community/riemann-hypothesis`）里，**按标识符与短语检索没有任何一条本仓对象的名字**（§3）。

## 1 读法

* 状态刻度（承 `tier4-proofs/README.md` §3）：**C3** 假设几乎都在「Mathlib + Aglib + 本仓」已证范围内；**C2** 假设是可明说的数学命题、证明在假设下完整；**C1** 依赖未形式化的经典定理；**C0** 连陈述的对象都要先造。
* 「已证」只指 `Audit.lean` 里有对应的 `#print axioms` 行且输出只含 `propext` / `Classical.choice` / `Quot.sound`。**条件定理的假设不是「已证」**。
* 凡引号里出现的 Lean 名，都是本轮从 `main` 的 `Audit.lean`（3412 条 `#print axioms`）与模块 docstring 里**逐字抓下来的**；文件路径取自 `git/trees/main?recursive=1`。

## 2 主结果表

### 2.1 (a) 精确陈述 + Lean 锚点 + PR + 状态

| # | 主张（论文标签 / 英文陈述） | Lean 锚点（`Audit.lean` 全名或短名） | 文件 · PR | 状态 |
|---|---|---|---|---|
| **N1** | A0–A3 公理在 $X_{f,g}$ 上实例化（`thm:axioms` / `thm:A1` / `thm:A2` / `thm:A3`，`paper30b/sec1.tex`）。*For $c=p/k>1/12$, $D_c=\sigma+c\,\pi^*\Delta$ is effective with class $[\sigma]+12c\,\pi^*(-K_B)$; invariantly assigned; base-change functorial in the **restricted** quantifier (literal only on the minimal locus `minOpens46`).* | `Core.FunctorialDivisorRule.toNatTrans`, `Rules.CartierDivisorRuleInstance.*`, `Rules.WeierstrassSectionDiscriminantRuleFull.*`, `Rules.WeierstrassUnconditional.*`, `Rules.A3Loci.a3MinOpens46` | `Rules/WeierstrassSectionDiscriminantRuleFull.lean` · #42；`Rules/CartierDivisorRuleInstance.lean` · #44；`Rules/WeierstrassA3Loci.lean` · #104 | A1 与整数版**无条件**；A2 的标度恒等式与主理想不变已形式化，但**无标记** A2 依赖去标记（条件）；A3 受限量词在源类 $\mathfrak F_{\rm ell}$ 上，字面量词只在 `minOpens46` 上 → **C3/C2** |
| **N2** | 三恒等式脊的 (1)=(2)：$\pi^*\Delta=\operatorname{Fitt}_0(\operatorname{coker}\Phi)$ 且 $w(\Delta)=w(\det\Phi)$（`thm:spine-one`）。*Geometric and algebraic sides give the same number: the weighted order of the discriminant equals the weighted order of the Sylvester determinant.* | `Rules.emultiplicity_det_eq_of_compat`, `Rules.det_associated_of_compat`, `StringTheory.WeierstrassBridge.weierstrass_snf_simultaneous_comparison`, `Core.WeierstrassPriceExample.*`（$y^2=x^3+5$: $\Delta=675$, SNF $=\mathrm{diag}(1,1,3,15,15)$） | `Rules/CokernelAndMinors.lean` · #43；`StringTheory/WeierstrassBridge.lean` · #43；`Core/WeierstrassPriceExample.lean` · #35 | **无条件**（`[R]`） |
| **N3** | (2)$\Rightarrow$(3)：算术侧只给**单向**界，且接口常数锐（`thm:spine-ineq` / `thm:B-hmtc` / `thm:hmtc-sharp`）。*With $t_0=\frac{1-\beta}{b\beta+qH_0}$, small-$t$ stability holds **iff** $t<t_0$ on the abstract `PriceInput` interface; infimum and supremum are exact.* | `TensorGeometry.HMTCSharpness.*`, `TensorGeometry.GeneralHMTCBridge.*` | `TensorGeometry/HMTCSharpness.lean` · #75；`TensorGeometry/GeneralHMTCBridge.lean` · #58 | 接口侧**无条件**；实例侧松弛极大（$\mathbb Z$-模型给 $10^{-1347}$ 量级，几何精确值 $1/60$）→ **诚实保留** |
| **N4** | 十类 Kodaira 纤维的精确阈值 + $1/60$ 地板（`thm:threshold-table`(i) / `thm:B-kodaira`）。*Nine singular classes have exact $\operatorname{ord}_F\Delta$, fibre lct and $\delta$-lct ($I_n\!:\!1/n$; $I_n^*\!:\!\frac{1/2}{n+6}$); every singular class with $\operatorname{ord}_F\Delta\le24$ has $\delta\text{-}\mathrm{lct}\ge1/60$, equality only at $II^*$.* | `StringTheory.kodaira_delta_lct_ge_one_sixtieth`, `StringTheory.kodaira_delta_lct_eq_one_sixtieth_II_star`, `StringTheory.localThreshold_ΔIIstarI2_le_67_div_132` | `StringTheory/BlowupLogDiscrepancy.lean`（唯一引入提交 `1d7d178`）；端口侧 `Ports/Gln/Kodaira/*`（`toKodairaFiber_*`, `ordDelta_toKodairaFiber_*`）· #102 | 在**极小 Weierstrass 模型**假设下；`tate_exists → 阈值表` 的桥**尚未**接通（FutureWork 明写）→ **C2** |
| **N5** | 余维 2 $(4,6)$ 碰撞天花板与「不存在一致阈值」（`thm:codim2` / `thm:B-bounded`）。*$\delta_3\le\frac{1}{72m+60}$ exactly; as $m\to\infty$ there is **no** $m$-independent threshold; bounded $m\le8$ recovers the sharp $1/636$.* | `StringTheory.weierstrass_codimTwo_delta3_threshold`, `StringTheory.codimTwo_no_uniform_lct_lower_bound`, `Rules.MultStratification.bounded_eight_uniform_636` | `StringTheory/Cy3CodimTwoCollision.lean` · #64；`Rules/WeierstrassMultStratification.lean` · #95 | 天花板与「无一致阈值」= 加权吹起层**无条件**；「有界类上 $\delta_3(\mathbb P^2)>0$」仍 **open**（C1） |
| **N6** | $1/3444$ 极值与唯一最坏权（`thm:B-kodaira` 后续；dossier `04`）。*The Newton-edge bound $\mu\le289$ is a theorem; equality is attained uniquely at $(p,q)=(7,41)$ with $w=(574,861,246,42)$, $3\cdot574=2\cdot861=7\cdot246=41\cdot42=1722$, $\Sigma w=1723$, $A(w)=1$, $w(\Delta)=3444$.* | `newton_edge_3444_le`, `newton_edge_3444_extremal`, `weight_ratio_ge_3444_of_newton_edge`, `cy3_v7_t41_sharp`, `cy3_v7_t41_weight_certificate`；方案层 `cy3_v7_t41_wIdeal_boundary`, `cy3_v7_t41_scheme_certificate`, `weightedBlowupProj_isBlowup`, `weightedBlowupProj_isProper`；Q2 `MathQ1Q2Q3.g3444_lct_formula`, `g3444_weighted_blowup_AX`, `g3444_weighted_blowup_vDelta`, `mathQ2_g3444_global_lct_eq` | `StringTheory/Cy3LctExhaustive3444.lean` · #92；`StringTheory/Cy3Lct3444Scheme.lean` · #110；`StringTheory/MathQ1Q2Q3Certificates.lean` · #107 | 权/理想/方案层**无条件**；$\mathbb P^2$ 上的全局 $\mathrm{lct}(X_{3444},\pi^*\Delta)=1/3444$ 只在**条件**形态（`mathQ2_g3444_global_lct_eq`）；一般 $f\ne0$ **未排除** |
| **N7** | 去标记唯一性（`thm:demark-abstract` / `thm:C-model`）。*Under the core list (21 data fields + 22 core `Prop`s) any second minimal elliptic fibration $\pi'$ with section $\sigma'$ on the same $(1,b)$-polarised $X_{f,g}$ satisfies $\sigma'=\sigma$ and $\pi'=\alpha\circ\pi$.* | 结构名 `WeierstrassCY3DemarkingResidual3` / `…Residual4` / `…Residual5` / `…Residual6`；可审计的定理：`WeierstrassScheme.residual4_hA'`, `residual4_hsigF`, `residual4_hkBF'`, `residual4_hnef`, `residual4_numeric_block`, `residual4_normal_form`, `weierstrassResidual4_hproj`；细版 `residual5_hsecond_iff_subset`, `residual5_hdeg_iff_fibre_compat`, `residual5_demarking`, `residual6_demarking`, `residual6_InjOn_of_fibre_compat` | `StringTheory/WeierstrassCY3DemarkingResidual4.lean` · #109；`…Residual5.lean` · #115；`…Residual6`/`WeierstrassResidualGeometricBridge.lean` · #116；`WeierstrassResidual3Minimality.lean` · #95 | **条件**：`Residual3` = 5 数据 + 7 Prop → `Residual4` = 3 + 3（三条各自独立：`residual4_hdeg_independent`, `residual4_hsec'_independent`, `residual4_hsecond_independent`）→ **C1/C2** |
| **N8** | Birkar 的 jet / cokernel 两类机制在源类上**恒给零规则**（`thm:jet-coker-zero`）。⚠ **原锚点 `birkar_jet_obstruction_all_dim : m < m+1` 是恒真式（`Nat.lt_succ_self`），已由 N15 的 `jet_obstruction_fibre` + `jetMatrix_fitt0_eq_bot` 取代**（#135）。*$A\cdot F=1$ forces $h^0(F,mA|_F)=m<m+1$, so the $m$-jet evaluation is not surjective along fibres and $\operatorname{Fitt}_0(\operatorname{coker}\Phi)=(0)$.* | `UsageB.birkar_jet_obstruction_all_dim`, `StringTheory.weierstrass_dc_ample_all_dim`, `StringTheory.non_one_b_jet_rank_comparison` | `UsageB/…` · #95；`StringTheory/WeierstrassModuliAndHigherDim.lean` · #95 | **无条件**（`[R]`）；这是「我们的规则**不是**其机制的特例」的形式化版本 |
| **N15** | **N8 的恒真修**：`birkar_jet_obstruction_all_dim : m < m + 1` 是恒真式（`Nat.lt_succ_self`），不是定理；真陈述是维数计数 + Fitt₀。*With `r_{1,m}=m+1` (jet bundle rank on a curve) and `h⁰=m` (elliptic fibre), no `k`-linear jet evaluation map is surjective (rank-nullity); correspondingly the `(m+1) × m` jet presentation matrix has `Fitt₀(coker Φ)=maxMinorIdeal Φ = ⊥` by pigeonhole on maximal minors.* | `StringTheory.JetRankDefect.r_one_left`, `r_one_left_gt`, `not_injective_fin_of_lt`, `det_submatrix_eq_zero_of_not_injective`, **`maxMinorIdeal_eq_bot_of_card_lt`**, **`jetMatrix_fitt0_eq_bot`**, `not_surjective_of_finrank_lt`, **`jet_obstruction_fibre`**, `non_one_b_jet_rank_comparison_ge`, `one_b_jet_rank_gap` | `StringTheory/JetRankDefect.lean` · #135 | 无条件（`[R]`，标准公理）；**取代** N8 的恒真锚点 | 诚实保留：`h⁰=m`（椭圆曲线 Riemann–Roch）与 `rk P^m = r_{1,m}` 是**假设**；本条的贡献是「维数 ⇒ 不满射 ⇒ Fitt₀=0」这一步 |
| **N9** | 两条**独立**坍缩机制：一致 $\delta_3>0$ 的朴素表述为**假**（dossier `04` — 已知为假-反例）。*$f=a,b$：M1 `codimTwo_no_uniform_lct_lower_bound`；M2：$(-3s^2+s^m,\,2s^3)$ at $w=(2,3,2,0)$ has $\Sigma w=7$, $w(P)=6$, log discrepancy $1$, $\operatorname{ord}_w(\Delta)=108s^{4+m}-36s^{2+2m}+4s^{3m}\Rightarrow \operatorname{ord}_w\Delta\ge8+2m$, so $\mathrm{lct}\le\frac{1}{8+2m}\to0$.* | `StringTheory.fNeZero_cancellation_ratio_unbounded`, `StringTheory.codimTwo_no_uniform_lct_lower_bound`, `fNeZero_ratio_of_disc_le`, `weightedOrd_disc_gt_min_of_initialForm_eq` | `StringTheory/Cy3LctFNeZeroCancellation.lean` · #113；`Cy3CodimTwoCollision.lean` · #64 | **无条件**（在加权吹起层）；「只加 $(4,6)$-极小性、不加次数界，$\delta_3>0$ 也成立」同样是**假**（反例族就是它） |
| **N10** | **自证伪（一）**：`minOpens46 F G = multBaseOpens F 4 ⊓ multBaseOpens G 6` 为**假**。*Only the inclusion holds; $(F,G)=(s^4,t^6)$ over any field separates them.* | `Rules.A3Loci.minOpens46_ne_inf_multBaseOpens`, `Rules.A3Loci.multBaseOpens_inf_le_minOpens46`, `multBaseOpens_le_minOpens46_left/_right` | `Rules/WeierstrassA3Loci.lean` · #104 | **无条件**；用途：更正本仓**自己**的旧说法（PR #104 之前写的是等号） |
| **N11** | **自证伪（二）**：$U_{\rm slc}:=\bigcap_T(\mathrm{bad}_T)^c$ 的「严格大于 $D(f)\cup D(g)$」为**假**；正确链是 $I_0\cup I_1<U_{\rm slc}<\texttt{minOpens46}$。*The closed depth envelopes nest downwards; `I_0 ∪ I_1` is the literal-A3 locus and `minOpens46` is strictly larger.* | `Rules.KodairaStrata.uslc`, `uslc_isOpen`, `uslc_le_minOpens46`, `uslc_lt_minOpens46`, `depthBaseOpens_one_one_lt_uslc`, `depthBaseClosed_four_six_eq_nonMinimalBaseSet46`, `minOpens46_eq_depthBaseOpens`；literal-A3 侧 `Rules.WeierstrassFamilySlcAndLiteralA3.*` | `Rules/WeierstrassKodairaStrata.lean` · #112；`Rules/WeierstrassFamilySlcAndLiteralA3.lean` · #76 | **无条件**（char-free，无 `Flat` 假设） |
| **N12** | `Pic` 面：$\mathbb Z^2\hookrightarrow^+\operatorname{Pic}(X)$ 已证；「满射 / $\operatorname{Pic}(X)\cong\mathbb Z^2$」**为假**；正确形态是**收缩** $r(P)=(P\cdot F,\ P\cdot\ell+3P\cdot F)$，$r\circ\iota=\mathrm{id}$。*Injectivity is a theorem; surjectivity fails for $k=\mathbb C$, $f=0$, $g=cq^3$ ($q$ reduced sextic): $r([\mathcal O_X(P_{x_0})])=(1,9)$, $[\mathcal O_X(P_{x_0})]-\iota(1,9)\in\ker r\setminus\{0\}$, $[\mathcal O_X(P_{x_0})]\notin\operatorname{im}\iota$ — so $\operatorname{Pic}(X)\ne\mathbb Z^2$ (extra **torsion** classes) while **the rank stays 2**.* | `WeierstrassPushforward.weierstrassPicHom_injective`, `WeierstrassLineBundles.weierstrassPicHom_base`；条件形态 `WeierstrassLerayPic.very_general_pic_iso_z2`（依赖结构 `VeryGeneralPicInput`） | `StringTheory/WeierstrassPushforwardIso.lean` · #98；`WeierstrassLineBundles.lean` · #97；`WeierstrassLerayPicSketch.lean` · #107 | **注入 = 无条件**；**满射 = 假**（反例；**秩仍 2**，多出的是**挠类**）；**收缩 `r` 是 `[D]`**（`docs/tier4-proofs/10-pic-retraction-nl.md` §1.3，**未**形式化；仓内消费的形状是 `residual5_hA'_of_pic_retraction`，**要的是收缩不是满射**）；`very_general_pic_iso_z2` 是**有假设结构**的条件组装，**不是**对账本句的证明 |
| **N13** | 三条数值脊：$\chi$ 闭式 + Snapper–Kleiman 三重相交 + HRR⇔Leray 两列。*$2\chi=3a^3-3a^2b+ab^2-a+6b$; $\sigma^3=9$, $\sigma^2H=-3$, $\sigma H^2=1$, $H^3=0$; the HRR value and the Leray two-column value agree for all $d,n:\mathbb Z$; $h^i=(1,0,0,1)$, $\chi=0$.* | `WeierstrassSnapperNS.weierstrassCY3EulerChi_eq_poly`, `weierstrassSnapperTriple_eq`, `weierstrass_hrr_check`, `weierstrass_hslice_hodge_index`（signature $(1,1)$）；`WeierstrassLerayPic.weierstrassR1NegEulerChi`, `weierstrassR1NegEulerChi_eq_R0`, `weierstrass_serre_duality_euler_match`, `weierstrass_structure_sheaf_cohomology`, `weierstrass_euler_check_d1_d2` | `StringTheory/WeierstrassSnapperNS.lean` · #94；`StringTheory/WeierstrassLerayPicSketch.lean` · #107 | 数值/算术层**无条件**；`weierstrass_structure_sheaf_cohomology` 的输入是 `LerayTwoRowData` 的 $h_{E_2}$ 值（假设）⇒ 边 $(1,0,0,1)$ 是**条件** |
| **N14** | 外部契约的**原生重述**：Wall CY3 相交契约 + del Pezzo 格 $I_{1,r}$。*Our `snapperTriple` data satisfies `IsWallCalabiYauIntersection` ($2\mid C_{xxy}-C_{xyy}$, $12\mid 2C_{xxx}+c_2x$) and their HRR equals our `weierstrassCY3EulerChi`; the del Pezzo lattice $NS(\mathrm{Bl}_r\mathbb P^2)=I_{1,r}$ is proved on $\mathbb Z^{1+r}$.* | `WallCY3Intersection.IsWallCalabiYauIntersection`, `isWallCalabiYauIntersection_weierstrass`, `weierstrassTripleForm_eq_snapperTriple`, `calabiYauRiemannRochEuler`, `weierstrass_twelve_dvd`；`DelPezzoLattice.dpForm`, `dpH`, `IsMinusOne`, `IsRoot`, `DelPezzoFamily.*` | `StringTheory/WallCY3Intersection.lean` · #108；`StringTheory/DelPezzoLatticeCounts.lean` · #114 | 契约本体**是外部的**（§3.5）；「我们的数据满足它」与格侧计数才是我们的 → 见 §5 第 5 条 |
| **N16** | **判别式规则不是 jet 型规则**（N8/N15 的对偶面，形式分离）。*The section–discriminant rule's Fitt₀ at `(f,g)=(1,0)` over ℤ is `⟨4⟩ ≠ ⊥`, while every `m`-jet presentation matrix has `Fitt₀ = maxMinorIdeal Φ = ⊥` (N15); so the two rules take different values at that test object and are not the same rule.* | `Core.DiscriminantVsJet.weierstrassDiscriminant_one_zero`, `discriminant_ideal_ne_bot`, **`jet_fitt0_ne_discriminantIdeal`**, `principalIdeal_ne_bot_of_ne_zero`, `jet_fitt0_ne_principalIdeal_of_ne_zero` | `Core/DiscriminantVsJet.lean` · #137 | 无条件（`[R]`，标准公理）；**分离的是值**，非范畴论意义的不因子化 | 诚实保留：affine ring model（`Div S = R`）；范畴论「不经 jet 因子化」需要形式化的分解范畴，本仓没有 |
| **N17** | **仿射规则分类定理**：在 affine 模型里，规则就是一个 `ℤ[X₀,X₁]` 多项式。*Every rule whose divisor object is the base ring is determined by one polynomial `P` (assign = `eval₂ P (f,g)`), the classifying polynomial is unique, and the discriminant rule is `P = 4X₀³+27X₁² ≠ 0` while the jet-type rule is `P = 0`.* | `Core.AffineRuleYoneda.poly_classification_unique`, `vars_eval₂_eq_self`, `discriminantRule_is_poly_eval`, `discPoly_ne_zero`, `zeroRule_is_poly_eval` | `Core/AffineRuleYoneda.lean` · #139 | 无条件（`[R]`）；affine 模型（`Div S = R`） |

### 2.2 (b)(c)(d)(e) 逐条

| # | (b) 先验技术是什么、为什么**不是**它 | (c) 缺席证据（详见 §3 的查询表） | (d) **可证伪**检查（具体动作） | (e) 诚实保留 |
|---|---|---|---|---|
| N1 | 先验：Birkar `\cite{Birkar2026}` 的观测定理与 Problem (6) 的**问法**（声明一个规则应满足哪几条公理）。我们不是发明公理；先验里没有**在具体 $X_{f,g}$ 上逐条证成 A1/A2/A3 并给出可算阈值**的实例。 | Google 5 语料：`Birkar` 0、`divisorRule` 0、`minimal model` 0 content；`functorial divisor` 0；`openai/math`: `Birkar` 只出现在两篇预印本的 `references.tex/.bib`（不涉及公理实例化）。 | 在 `Rules/WeierstrassSectionDiscriminantRuleFull.lean` 里把 `c>1/12` 改成 `c=1/12`，或删掉 `hΔ`：对应的 `#print axioms` 行会**编译失败**（命题为假）——说明公理不是空壳。 | A3 的字面量词**只在** `minOpens46` 上；平面三次曲线判据不等于 `kltOpens`（`tier4-proofs/03` §1.2 明确更正过这一读法）。 |
| N2 | 先验：Serre/Fitting 的「判别式 = Sylvester 行列式」是经典；但**把它与加权阶 $w$ 打通成 $w(\Delta)=w(\det\Phi)$ 并在 Lean 里核**，先验没有。 | `Fitting` 5 语料 0 命中；`intersectionNumber` 0。 | 取 `f=0,g=s^7t^{41}` 与权 `(574,861,246,42)`：`cy3_v7_t41_weight_certificate` 给出的 $w(\Delta)=3444$ 必须同时等于 $w(\det\Phi)$ —— 换任何一个 $w$（如 `(1,1,1,1)`）该等式应给出**不同**的两个数，可肉眼反驳。 | 「行列式阶 = 几何分母」在同一模型上成立；我们**没有**声称它对任意族成立。 |
| N3 | 先验：算术–几何比较在这条线上一向是启发式的（高度 vs 稳定性）。先验给出的是「大概」，我们给的是**iff + 下确界/上确界**（`t<t_0` ⟺ 一切接口输入满足严格不等式）。 | `1/(72m+60)`、`1/3444`、`HMTC`、`PriceInput` 在语料里均 0 命中。 | 在 `HMTCSharpness` 里把 $\beta$ 取到 $1^-$ 或把 $H_0$ 取 0：$t_0$ 应分别退化为 $0$ 与 $(1-\beta)/(b\beta)$ —— 读者可手算两个端点，与 `t0=(1-beta)/(b*beta+q*H0)` 对照。 | **实例侧极松**：$\mathbb Z$-模型给 $10^{-1347}$，而几何真值是 $1/60$；跨中心还有余维 1 盲区（`thm:blind-spot`）。 |
| N4 | 先验：Kodaira 纤维表与 F-theory 的 $\mathrm{ord}(\Delta)$ 表是标准（Katz–Mazur）。先验没有**把纤维 lct 除以 $\operatorname{ord}_F\Delta$ 得到 $\delta\text{-}\mathrm{lct}$ 的十行精确表，并给出 $1/60$ 的一致地板与唯一取等类 $II^*$**。 | `Kodaira type` 0、`KodairaFiber` 0（`openai/math` 只命中 `ComparatorChallenges/LogKodairaFiberNegative.json` 这个**挑战题文件名**与 `lean/docs/033.md` 的索引行）。 | 在 `kodaira_delta_lct_ge_one_sixtieth` 的 $n\le24$ 范围里把上界放宽到 $n\le25$：$I_{25}$ 的 $\delta\text{-}\mathrm{lct}=1/25<1/60$，地板应**立刻破掉** —— 这是表与地板关系的可算反驳点。 | 阈值表在极小模型假设下；gln 端口的 `tate_exists` 与阈值表之间的桥**未接通**。 |
| N5 | 先验：$(4,6)$ 非极小中心是教科书式的碰撞直觉。先验没有**把它变成一个上界 $\frac{1}{72m+60}$、并证明 $m$ 无界时该上界趋 0（即不存在一致阈值）、再给出有界类的锐常数 $1/636$**。 | `minOpens46`、`A3OpenLocus` 0；语料里没有任何「碰撞天花板」类陈述。 | 把 $m$ 从 8 改成 9：`bounded_eight_uniform_636` 的证明应失效（$72\cdot9+60=708\neq636$）；读者可手算 $1/636=1/(72\cdot8+60)$。 | 「不存在一致 $\delta_3$」是**关于我们表述的量词**的结果；把它改写成「存在某个很弱的正下界」并不被否证（`paper-draft` 已把它 park）。 |
| N6 | 先验：$1/3444$ 一类的精细常数在文献里通常来自有限枚举（prose）。我们先前的记录也是枚举（162,392 节点，`docs/FTheoryEllipticRuleAndLctAudit.md` §12.2）；**现在是定理**（牛顿边）。 | `Residual3` 在 Google 语料 4 命中，**全是数值方法巧合**（`Scheme3D.lean`, `PhysicalRealizability.lean`, `ScalingDefs.lean` 的 "residual"）；`3424`/`3444` 类无命中。 | 用 `(p,q)=(7,41)` 代入 $12pq/(6(p+q)-pq)$：$12\cdot287/(6\cdot48-287)=3444/1=3444$；换 $(p,q)=(7,40)$ 应得**不同**分母（读者可算，且不应等于 3444）。 | $\mathbb P^2$ 全局等式只在条件形态；**一般 $f\ne0$（含抵消）能否打破 $1/3444$ 未排除**；$1/3444$ **不是** $\delta_3$。 |
| N7 | 先验：Shioda–Tate / Oguiso 型的「第二纤维化 ⇒ 基曲线」论证是经典。先验没有**在真概形层 $X_{f,g}$ 上把 22 条核心命题清点、逐条给出反例/独立性证书、并把开放项从 7 压到 3**。 | `IsSlc` 0；`Torelli` 只命中 mapping class group。 | 看 `residual4_normal_form`：$H\cdot F'\ge0$ 会强制 $F'=(1,0)$、$k_B'=(0,q)$、$\sigma'=(1,6-2q)$ —— 读者可对一个具体 $q$ 手算，若想让反例出现就必须放弃 $H\cdot F'\ge0$（`snapper_numeric_block_nef_free_witness` 就是那个见证）。 | **条件定理**：它依赖 `Residual4` 的 3 条 Prop 实例；$\mathbb Z^2$ 与 $\mathbb Z^3$ 两个模型**未统一**；「真 $(\pi',\sigma')$ → 其数值类」仍是 T2-a/T3-a。 |
| N8 | 先验：Birkar 的 jet / cokernel 两类机制。我们**不是**重新解释它们，而是证明它们在源类上**恒退化**（$A\cdot F=1$）。 | `jet` / `cokernel` / `Wronskian` 类在语料 0 命中；`cupProduct` 只命中 Hochschild。 | 取任意 $(1,b)$-极化（$b\ge2$）成员：$h^0(F,mA|_F)=m$，故 $m$-射流评估沿纤维**不能**满射。读者只要接受 $A\cdot F=1$ 就能手算这一步。 | 这是「我们的规则不落在这两类机制里」的**否定性**结论，不是对新机制的存在性断言。 |
| N9 | 先验：众所周知「一致 $\delta_3$ 需要有限型 + lct 下半连续」。我们先前的账本写成朴素形式（已被否证）；**我们的新东西是两条互相独立的坍缩机制 + 一条精确归约**（$\nu\le\lambda\cdot3x\Rightarrow a/\operatorname{ord}\ge\frac{4(\alpha+\beta)-\alpha\beta}{12\alpha\beta\lambda}$）。 | `deltaLct` 0；`logCanonicalThreshold` 只命中一变量实解析的 `L¹`-sup（不是我们的）。 | 把 $m=3,4,5$ 代入 $8+2m$：得 $14,16,18$；每个都应能被 $\Delta=108s^{4+m}-36s^{2+2m}+4s^{3m}$ 的三项权 $\{8+2m,\,4+4m,\,6m\}$ 中的最小值**恰好**取到 —— 读者可逐项算。 | 归约把「一般 $f\ne0$ 带抵消」的界**化归**为「界住抵消松弛 $\operatorname{ord}_w\Delta-\min(3\operatorname{ord}f,2\operatorname{ord}g)$」；后者**未解**。 |
| N10 N11 | 先验：无（这是我们**自己**的旧表述）。价值在于：仓库里存在**能把你自己的猜想反驳掉**的定理，而不是只有肯定方向。 | 不适用（自证伪不需要外部缺席证据）。 | $(F,G)=(s^4,t^6)$：$P\in\texttt{multBaseOpens }F\,4$ 与 $Q\in\texttt{multBaseOpens }G\,6$ 可逐个检查，而 $(4,6)$-极小性在原点失效 —— 三者可手工核。 | 这两条**不要**照抄进论文；请用带量词/条件化的正确形态（`tier4-proofs/README.md` §5 第 5 条）。 |
| N12 | 先验：$NS(X_{f,g})$ 的秩在极一般成员处为 2 是 Noether–Lefschetz 圈的标准期望；先验**没有**本仓这样的「注入已证 + 满射给显式反例（**只给挠类，不给秩**）+ 正确形态写成收缩」三层结构。 | `intersectionNumber` 0；`openai/math` 的 `Birkar` 只在参考文献。 | 取 $f=0$、$g=cq^3$、$k=\mathbb C$：$x_0^3=-c$ 的解给 $P_{x_0}=[1:x_0q:0]$（验算 $0=(x_0^3+c)q^3$）；再代 $r$：$r([\mathcal O_X(P_{x_0})])=(1,9)$，而 $[\mathcal O_X(P_{x_0})]-\iota(1,9)\in\ker r$ **非零**（限制到光滑纤维用 Abel 定理）⇒ $[\mathcal O_X(P_{x_0})]\notin\operatorname{im}\iota$。 | 反例落在源类里，**账本句必须改**；**不要写成「秩 ≥ 3 / MW 无限 / 双有理 $E_0\times\mathbb P^2$」**：那族是常族的**二次挠**（覆盖 $C=\{u^2=q\}$ 是 K3、$\mathrm{Alb}(C)=0$ ⇒ $\mathrm{MW}=E_0[2]$ **有限全挠**），本例只证 $\operatorname{Pic}(X)\ne\mathbb Z^2$（**秩仍 2**）；要秩 $\ge3$ 须另用非挠截面机制（$g=b_0^2-a^3-fa$），那一步需 Shioda–Tate 三维版 `[H]`（`docs/tier4-proofs/10-pic-retraction-nl.md` §1.8）。收缩 $r$ 尚未形式化（同文件 §1.3：约 1200–2500 行） |
| N13 | 先验：HRR、Snapper–Kleiman 都是经典。我们的增量是**把三条数值脊放在同一个 Lean 账本里，让它们互相交叉**（HRR 闭式 ↔ Leray 两列 ↔ serre 对偶数值，对全体 $d,n$）。 | 语料 `RiemannRoch` 只命中曲线级 RR；`higherDirectImage` 0。 | 取 $(d,n)=(1,0)$ 与 $(2,0)$：`weierstrass_euler_check_d1_d2` 说 $\chi=1$ 与 $11$；读者可用闭式 $2\chi=3a^3-3a^2b+ab^2-a+6b$ 手算：$(a,b)=(1,0)\Rightarrow 2\chi=2$；$(2,0)\Rightarrow 2\chi=22$。 | 边 $(1,0,0,1)$ 依赖 `LerayTwoRowData` 的假设值；中间两行 $h^{1,1}=2$、$h^{2,1}=272$ 依赖 $[H]$（NL / 形变不变性），**不是本仓定理**。 |
| N14 | 先验：**就是**外部的 `IsWallCalabiYauIntersection` / `calabiYauRiemannRochEuler` 与 Google `DelPezzo/{Classification,DoubleSix}` 的计数。我们只做**重述**（工具链不同，v4.37.0/v4.36.0 不可 import，见 §3.5）。 | 不适用 —— 见 §3.5「重述 vs 新证」。 | `weierstrassTripleForm_eq_snapperTriple`：我们的 $(\sigma^3,\sigma^2H,\sigma H^2,H^3)=(9,-3,1,0)$ 逐项代入契约的对称性与 $2\mid\cdot$、$12\mid\cdot$ 判据，读者可逐项核。 | **不要把 N14 当新颖性主张**。它的作用是「坐实": 我们的数值确实落在外部契约里，且外部 HRR 就是我们的 `weierstrassCY3EulerChi`。 |

| N15 | 先验：Birkar §6.10—§6.11 的 jet 机制与 `docs/NOVELTY.md` N8 的**旧锚点**（`m < m+1`，恒真）。我们的增量：把这个恒真占位换成**真正的维数计数**——`r_{1,m}=m+1` 对 `h⁰=m`，任何 `k`-线性 jet 评估映射**不可能满射**（秩-零化度），以及 `(m+1)×m` 呈现矩阵的 `Fitt₀ = ⊥`（鸽笼原理）。 | 不适用（这是仓内订正，不是文献缺席检索）；按 §3 口径**未**跑外部检索。 | 读 `JetRankDefect.maxMinorIdeal_eq_bot_of_card_lt`（`n<m ⇒ maxMinorIdeal=⊥`，任意交换环）与 `jet_obstruction_fibre`（`finrank V = m`, `finrank W = r 1 m` ⇒ `¬ Surjective`）两行；再读旧锚点 `birkar_jet_obstruction_all_dim` 的陈述 `m < m+1 := Nat.lt_succ_self m`，可见其恒真。 | 诚实保留：`h⁰ = m`（椭圆曲线 Riemann–Roch）与 `rk P^m = r_{1,m}` 是**假设**；本条的贡献是「维数 ⇒ 不满射 ⇒ Fitt₀=0」这一步。 |

| N16 | 先验：Birkar §6.10—§6.11 的 jet 机制在 `(1,b)` 极化上给零规则（N8/N15）。我们的增量：把「我们的规则不是 jet 型」**做成一条可机检的分离**——判别式规则在 `(1,0)` 处的 Fitt₀ 是 `⟨4⟩ ≠ ⊥`，而任何 `m`-jet 呈现矩阵的 Fitt₀ 是 `⊥`。 | 不适用（仓内形式事实的推论）。 | 读 `jet_fitt0_ne_discriminantIdeal`：任取 `m` 与 `Φ : Fin (r 1 m) × Fin m`，`maxMinorIdeal Φ = ⊥`（`jetMatrix_fitt0_eq_bot`）而 `⟨Δ(1,0)⟩ = ⟨4⟩ ≠ ⊥`（`discriminant_ideal_ne_bot`）。 | 诚实保留：分离的是**值**，不是范畴论意义的不因子化；affine ring model。 |

| N17 | 先验：Yoneda（一个自然变换由代表元给出）是经典。我们的增量：把它在仿射 Weierstrass 数据函子上**实例化**，得到「规则 = 一个多项式」的分类 + 「判别式规则 ≠ jet 型规则」的**可机检**形式（与 P58 一致）。 | 不适用（形式事实）。 | `poly_classification_unique`：取 `R = ℤ[X₀,X₁]`、`(f,g)=(X₀,X₁)` 用 `vars_eval₂_eq_self` 归约到 `P=P'`；`discPoly_ne_zero` 用 `(1,0)` 处值为 4。 | 诚实保留：affine 模型；scheme 层 `CartierZeroDivisorObj` 规则未覆盖。 |

### 2.3 边界新事实（特征 2 / 3、次数同态、Hilbert 多项式）—— `10-pic-retraction-nl.md` 的更正

这些都是 `[D]`/`[A]`（Aglib 侧），**不是**本仓 Lean 定理；它们改变的是「哪些路线能走」的记账，不改变任何门禁数字。

* **char 2：每根纤维几何奇异。** $W=y^2z-x^3-fxz^2-gz^3$ 在 $p=2$ 时 $\partial W/\partial y=2yz\equiv0$，奇点条件 $x^2=f(b)$、$y^2=g(b)$ 在 $\bar k$ 上**恒有解** ⇒ 没有一根纤维几何光滑。但 $\sigma(b)=[0:1:0]$ 处 $\partial W/\partial z=1\ne0$ 仍非零 ⇒ **$\sigma(b)$ 恒光滑**，收缩 `r` 的计算不受影响。（另：$p=2$ 时 $\Delta=g^2$、$p=3$ 时 $\Delta=f^3$，故「$\Delta\not\equiv0$」在 $p=2$ **不**蕴含光滑；$p=3$ 时 $\Delta\ne0\iff f\ne0\iff$ 纤维光滑。）
* **次数同态只对正则曲线落在 `Pic` 上。** Aglib 的 `curveDegree` 要 `Properties X`（含 `Smooth`），`picardDegree` 与 `divisorPicardEquiv` 要闭点 DVR 茎；对节点 `I₁` / 尖点 `II` 纤维这些假设是**假**的。任意整曲线的次数只到**因子类群**（`degDiv` / `divisorClassDegree` + `properCurveProductFormula`），接到 `PicardGroup` 仍需 `divisorPicardEquiv` ⇒ 这是缺口 `G5′`（`deg_F` 之于奇异纤维；方案 A/A′ 挑光滑/泛纤维 3–5 天，方案 B 用 $\chi(F,L)-\chi(F,\mathcal O_F)$ 2–4 周）。
* **Hilbert 多项式常数项更正。** $\chi(\mathbb P^2,E(b))=r\,\chi(\mathcal O(b))+c\,b+\chi(E)-r$（dossier `02` 写成 `+\chi(E)`，**少一个 $-r$**）；$r=1$、$c_1=-3$、$\chi(E)=1$ 给同样的 $(b^2-3b+2)/2$，**结论不变**。
* **数值强制只能给指纹。** $\chi$ 在 $a=0$ 的强制给的是「秩 1、$c_1=-3$」的数值指纹与「若形状为 $\mathcal O_B(-m)$ 则 $m=3$ 唯一」；把 $R^1$ **认成** $\mathcal O_B(-3)$（线丛同构）在纯数值路线上还需 `twistClassHom_p2` **满射**（本仓只有单射 `twistClassHom_p2_injective`），走相对对偶 + Hodge 丛则不需要。

## 3 缺席证据：真的跑过什么

**口径。** 下面每一条都是**实际执行过**的检索，命令与时间写在 `paper-draft` 的 `scout-notes.md`（2026-12-30，7 个 pass）与 `docs/tier4-proofs/`。**它们不是「不存在」的证明**：我们按**标识符与短语**检索，不按数学等价性检索（§5）。

### 3.1 Google 语料（pass 3–7，`scout-notes.md`）

范围：`google-deepmind/formal-conjectures`（3,054 `.lean`）、`formal-papers`（`PaperLib/**`，~98 个 `AlgebraicGeometry` 目录 + `NumberTheory/**`）、`formal-papers-2026`、`formal-papers-2024`、`superhuman`。累积 **~45 条 content queries**（`gh search code`）+ 目录枚举。工具事实：**没有任何一个 Google 仓在 `v4.34.1`/`d13f23b7`**（`formal-papers` 根 `lean-toolchain v4.37.0`，`formal-papers-2026` 逐篇 `v4.36.0`，连 2024 也是 `v4.36.0`）⇒ 只能 cite，不能 import。

| 查询 | 结果 |
|---|---|
| `Birkar` / `divisorRule` / `minimal model` / `IsSlc` / `Fitting` / `intersectionNumber` / `higherDirectImage` / `EllipticFibration` | **0 命中**（5 语料） |
| `Residual3` | **4 命中，全是数值方法巧合**：`formal-papers-2026/arxiv/2606.29195`（`Scheme3D.lean`, `IsBgn1Predictor3D`, `spNormal3D`）、`2605.07152`（`PhysicalRealizability.lean`）、`2608.07197`（`ScalingDefs.lean` 的 "moment residual helpers"） |
| `minOpens46` / `A3OpenLocus` / `functorial divisor` / `Weierstrass elliptic Calabi` / `Kodaira type` / `KodairaFiber` / `ordDelta` / `deltaLct` / `BlrScheme` | **0 命中**（两个 2026 仓 + `formal-papers`） |
| `Leray` | 只有 PDE/Schauder（`SteadyNavierStokes/LerayProjector`, `FixedPoints/LeraySchauderIndex`, `Analysis/FixedPoint/MinkowskiLeraySchauder`）— **无层 Leray 谱序列** |
| `semicontinu` | 只有拓扑 + 粘性解 — **无代数上半/下半连续** |
| `cupProduct` | 只有 Hochschild + 代数拓扑 nilpotency — **无概形/圈 cup product** |
| `Torelli` | 只有 mapping class group（`Topology/SurfaceMappingClass/TorelliCongruence.lean`）— **非代数 Torelli** |
| `Kodaira` | `Geometry/Symplectic/Cohomology.lean`、`NumberTheory/ShimuraVariety/EllipticConductor.lean` — **没有 Kodaira 纤维表** |
| `RiemannRoch` | 只有曲线级 RR（`FieldTheory/FunctionField/*`） |
| `Arakelov` / `adelic` / `Height` | 真实命中（`ArakelovDivisor`, `degree : ArakelovDivisor K →+ ℝ`, `AdelicCurve`, `silverman_absMulHeight₁_ge`）—— 见 §3.5，属**不同的定理** |
| `Shioda` | 2 真命中（`HypersurfaceSplit.lean`, `EllipticSurface/WeierstrassPencil.lean`）；`WeierstrassPencil` 是 1-参数祖先，**不是**我们的 $\mathbb P^2$-基三重 |

结论（`scout-notes.md` pass 6 §6.7 原话）：**4 个 G 条件（G1/G3/G4/G5）一个也没被外部移除**；没有任何语料提及 `Residual3`、`minOpens46`、`A3OpenLocus`、$A(w)/w(\Delta)$、$1/(72m+60)$、$1/3444$ 或 functorial divisor rule。

### 3.2 `openai/math`：Dec-31 批次（scout pass，`main` = `a2bbc6fd79ca`）

* 提交信息 *"Add December 31 mathematics manuscripts and Lean formalizations"*（2026-12-31T22:34:17Z）。
* 本轮扫了该批次**新增 1,990 个 blob**：**只有 2 个命中**，且两者都是 Berkovich 语境的 `WeierstrassDomain`（与我们的对象无关）。
* 复现要用到的工具事实：`gh api repos/openai/math/git/trees/main?recursive=1` **是截断的**（`entries=54918`, `blobs=53300`, `truncated=true`，在 `lean/OAI/…` 中途截断），因此 `preprints/` 必须单独取子树（tree sha `1c52d9fd8876d2d960b99ab4b2f413af5bd4c69e`，16,720 条，未截断）。详见外部输入笔记 [`docs/tier4-proofs/11-external-inputs-G-A.md`](tier4-proofs/11-external-inputs-G-A.md) §"两条工具事实"。

### 3.3 `openai/math`：本轮复核（`gh search code --repo openai/math`，2027-01-01）

| 查询 | 结果 |
|---|---|
| `minOpens46` · `A3OpenLocus` · `deltaLct` · `BlrScheme` | **0 命中** |
| `Residual3` | 命中只在 `lean/OAI/Analysis/PlanarPacking/Certificate/Residual3.lean`（平面打包证书）与 `ResidualFinite.lean` / `Residual37.lean` —— **组合/数值证书巧合** |
| `KodairaFiber` | 只有 `lean/docs/033.md` 的索引行与 `lean/ComparatorChallenges/LogKodairaFiberNegative.json`（**挑战题文件名**，不是纤维表） |
| `ordDelta` | 只命中 `wordDelta`（`Analysis/Pureness/GroupAlgebra/*`） |
| `Birkar` | 只命中两篇预印本的 `references.tex` / `references.bib`（`Uniform-Pluricanonical-Iitaka-Fibrations-October-3-2026`、`Minimal-models-in-numerical-dimension-one-September-24-2026`）—— **参考文献表，不是 Lean 内容** |

### 3.4 其余被查过的仓（是什么 / 为什么没有我们的东西）

| 仓 | 是什么 | 为什么不含我们的条目 |
|---|---|---|
| `AxiomMath/MMP` | 基于 `AxiomMath/Stacks`，`v4.36.0`；含特征 0 代数消解、2D–4D MMP、`NegativityLemma`、`LogSurfaceGermTypes`（10 类阈值表的最近远亲）、`nefCone`/`moriCone` | 内容 0 命中 `Residual3` / `minOpens46`；其 10 类阈值表是**对数差异表**，不是我们的 $\delta\text{-}\mathrm{lct}$ 表；**不含** Kollár Def–Thm 4.7 / Lang–Néron |
| `google-deepmind/formal-conjectures` | 陈述仓（3,054 `.lean`，`v4.36.0` + TauCeti；`FormalConjecturesForMathlib/` 是证明过的，`FormalConjectures/` 允许 `sorry`） | 无 `IsSlc` / `Birkar` / 我们的任一标识符；`EllipticCurveRank.lean` 的 `RatEllipticCurve.reduced` 恰好**就是我们 $(4,6)$ 条件**的陈述（`¬(p⁴∣A ∧ p⁶∣B)`），`naiveHeight = max(4|A|³, 27|B|²)` 权重 12 —— 这是**一致性引用点**，不是重合的工作 |
| `anthropics/formal-math` | `lattices/` 及相关形式化 | 已读过，**与本题无关**（pass 1 §1.9 的单行结论） |
| `constantterm/gln` | 与我们**同工具链同 pin**（`9924a353`），我们**移植**了它（§3.5.4） | 我们移植的是它的工具层（blow-up、Tate/Kodaira、open-locus、fibre-$h^0$）；它没有 $X_{f,g}$、没有 $1/3444$、没有我们的阈值表 |
| `openai/math` | `v4.34.1` / `d13f23b7`（**与我们相同**）；我们 vendored `ColdPrice.exists_pf` 的 **242 模块**传递闭包 | 见 §3.2 §3.3；它的 headline 定理（ERH/RH/GRH、abc、Beal、weakBSD）走**另一条**价钱机器，不构成我们的任何条目 |
| `leanprover-community/riemann-hypothesis` | "Lean formalization of the Riemann Hypothesis（Alpöge, 2026-11-20），由 Lean 社区成员整理"（1,840★） | `minOpens46` / `Residual3` / `ordDelta` / `IsSlc` / `Birkar` **全 0 命中**；主题是 RH，与 Weierstrass CY3 无交集 |

### 3.5 「不是新的」—— 明确承认的先验

**1. Birkar 的纲领与 Problem (6)。** 我们**依赖**它的问法（`\cite{Birkar2026}`：*Functorial divisor rules and moduli of polarised varieties*, arXiv:2612.25799）与它的两类机制（jet / cokernel）。我们不发明规则本身；N8 证明这两类机制在源类上给**零规则**。

**2. 经典定理（全部 `[H]`，未形式化、未联网核对）。** Grauert / cohomology-and-base-change（EGA III §7.5–7.9、Hartshorne III.12）/ 相对 Serre 对偶 / Leray 谱序列 / Lefschetz (1,1) / Castelnuovo / Shioda–Tate / Kollár *Families of Varieties of General Type* Def–Thm 4.7 / HMX。名单与逐条点名见 `tier4-proofs/00-conditional-proofs.md` §0 与 §2 的 `[H]` 行。另有 Hartshorne V.3 一类的相交论工具，以及 del Pezzo 记号层面的 Manin / Dolgachev / Demazure 常规约定（**未联网核对**，dossier 正文未展开）。

**3. 外部代码（vendored / ported）——这些**不是**我们的。**

| 目录 | 来源 | 我们做了什么 |
|---|---|---|
| `BirkarProblem6/Ports/Gln/**` | `constantterm/gln` @ `9924a353`（Apache-2.0，**同 Lean/Mathlib pin**） | 只改命名空间与 import 路径（`AlgebraicGeometry.Resolution.*` → `BirkarProblem6.Ports.Gln.Resolution.*`；`Hironaka` 命名空间改名；一处 `comap_pow` 改名 `comap_pow_gln` 避让 Aglib）。声明本体不动。落地 PR：#101（affine-basis descent）、#102（Tate/Kodaira）、#103（方案层 blow-up，19 文件 / 287 声明）、#105（open-locus / locally-closed 表示）、#106（fibre-$h^0$ 半连续 + 两图 Čech） |
| `BirkarProblem6/Ports/Kodaira/**` | 代数 Kodaira 消失 / Serre 对偶（射影空间） | 端口，PR #62 |
| `BirkarProblem6/Ports/Adjunction` | `AxiomMath/MMP` → Aglib/Mathlib v4.34.1 | 端口，PR #53 |
| `BirkarProblem6/Vendor/OAI/**`, `Vendor/OpenAILocalMultiplier` | `openai/math`（`v4.34.1`，Apache-2.0） | 端口/vendor：`ColdPrice.exists_pf` 的 242 文件闭包（PR #70）、`Price.Residue` 等（PR #71）、ERH/Price 与 `Price.arch`（PR #73）、`CartierSections LocalMultiplier`（PR #17）。**2027-01 vendor trim（#129，owner 授权）**：删掉 37 个无人引用的文件——`IdealCoefficientBaseChange` bundle（11，PR #22）与 Seesaw bundle（20，PR #20）整包已删，另删 6 个 `Price.Geometry.*` / `Pressure/PL/*` 文件 ⇒ `Vendor/` 301→**264** 文件、`Vendor/OAI/` 296→**259**、ERH/Price 60/60→**57/60**，`Audit.lean` 3,439→**3,376** 条指令（其中 `OAI.*` 79→**16**；`Vendor/` 的 63 条 AG 审计指令随包删除） |
| `BirkarProblem6/Vendor/LogPairs` | `facebookresearch/atlas-lean`（v4.34.1 端口） | 端口（`IsKlt` 是 per-variety-over-a-field 且条件于 `HasModelCalculus`） |
| `BirkarProblem6/Vendor/ExteriorPowerGrading` | Aglib 依赖 | 端口 |

**4. 重述而非移植（re-stated, not ported）—— 说清楚哪一半是我们的。**

| 文件 | 外部对应物 | 重述的部分（**不主张新**） | 我们**新证**的部分 |
|---|---|---|---|
| `StringTheory/WallCY3Intersection.lean`（PR #108） | `google-deepmind/formal-papers` `PaperLib/AlgebraicGeometry/CalabiYau/Quintic/HodgeWall.lean` 的 `IsWallCalabiYauIntersection` + `calabiYauRiemannRochEuler` | 契约本体：对称性 + Wu–Wall 奇偶 $2\mid C_{xxy}-C_{xyy}$ + HRR 整性 $12\mid 2C_{xxx}+c_2x$；工具链 v4.37.0 不可 import，因此**原生重述** | `isWallCalabiYauIntersection_weierstrass`（我们的 `snapperTriple` 数据满足该契约，$c_2(\sigma)=-6$, $c_2(H)=36$）、`weierstrassTripleForm_eq_snapperTriple`、`weierstrass_twelve_dvd`；以及「他们的 HRR **就是**我们的 `weierstrassCY3EulerChi`」 |
| `StringTheory/DelPezzoLatticeCounts.lean`（PR #114） | `PaperLib/AlgebraicGeometry/Surface/DelPezzo/{Classification,DoubleSix}.lean` 的 `delPezzoMinusOneFinset` / `delPezzoRootFinset` 计数（`0,1,3,6,10,16,27,56,240`；`0,0,2,8,20,40,72,126,240`；`6+15+6=27`） | 格侧计数与 `IsMinusOne`/`IsRoot`/`dpForm` 的记号层 | 在 $\mathbb Z^{1+r}$ 上的 $I_{1,r}$ 分类与 `DelPezzoFamily`（`anticanonicalDeg`, `minCurveDeg`, `minPolB`, `allFamilies`）与 `BlrScheme` 的对齐 |

**5. 外部输入 G / A —— 严格**不是**我们的。**

| 标签 | 精确出处 | 它说什么 | 我们的处境 |
|---|---|---|---|
| **G** | OpenAI, *Arithmetic tensor geometry*（`preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex` L1297，`\label{modular:cor:hilbert}`，Corollary 5.9 "Invariant Hilbert-space functionals"） | 每个有理张量在每个实 Hilbert 空间上存在一个模谱泛函，在有限构形上相容，值只依赖腿的带标距离 | **未被任何一方形式化**。本仓用 `PriceInput` / `UniformFamilyHeightBound` 编码成**假设结构**。逐字原文与编号核对见外部输入笔记 [`docs/tier4-proofs/11-external-inputs-G-A.md`](tier4-proofs/11-external-inputs-G-A.md) §1 |
| **A** | OpenAI, *Simultaneous adelic comparison…*（`\cite{SimAdelic}`，Theorem 1.3，标签 `thm:A3`） | 每个素数一条与 $T,\lambda$ 无关的 Borel 概率律，支持内 $P_\lambda\le H$，全素数求和 $\le\lambda h_\infty(T)$ | 同上：`WeakSimAdelicInput` 是**假设结构**；OpenAI 的范围文档 `lean/docs/385.md` L14 自认**不覆盖**该族主结果。见 [`docs/tier4-proofs/11-external-inputs-G-A.md`](tier4-proofs/11-external-inputs-G-A.md) §2 |

**没有任何一条本仓 Lean 定理把 G 或 A 当已证前提去证无条件结论。** 下游 headline（ERH/RH/GRH、abc、Beal、weakBSD）是 OpenAI 用**另一条** price 机器证的（`ColdPrice.exists_pf` 那条 242 文件闭包，我们 vendor 了它），**不用** G/A。

## 4 怎么保守地读我们的新颖性声明（六条）

1. **分三层读**：**无条件定理**（`Audit.lean` 直接管）/ **条件定理**（假设显式，`WeierstrassCY3DemarkingResidual*`、`VeryGeneralPicInput`、`WeierstrassHigherPushforwardInput`、`LerayTwoRowData` 之类）/ **prose 记录**（`docs/tier4-proofs/` 与 `docs/FTheoryEllipticRuleAndLctAudit.md`，**不进** gate）。三层的名字不许混用。
2. **合法的句式只有两种**：①「在 <语料> 上按 <查询> 检索 0 命中（命令见 `EVIDENCE.md` §5）」；②「先验技术是 T，T 给出的是 Y，我们给的是 Z，证据是 <Lean 声明>」。**不要**写成「世界上不存在」。
3. **三处已被我们自己的定理否证的账本句不得照抄**（N10、N11、N12）。要么用带量词的正确形态，要么删。
4. **我们最容易犯的错**：把 `sorry`-free + 标准公理说成「数学正确」。它只保证**相对于显式假设与所依赖库**的形式化正确（`EVIDENCE.md` §5 有清单）。
5. **改名等价的先验我们查不出来**。若有人早已写出同一张阈值表，我们的主张应退到：「独立地、在 Lean 里机器核过、且在同一账本里带反例层与条件层」。
6. **精度与量的诚实标注**：$1/3444$ 是**加权吹起层**的极值，$1/60$ 是**纤维**地板，$1/636$ 是**有界类**常数，$1/(72m+60)$ 是**碰撞天花板**。这四个数**不可互相替代**，也不等于 $\delta_3(\mathbb P^2)$ —— 后者**仍 open**。

7. **「库里有」≠「本仓已接」。** 依赖 Aglib（pin `4f65be4e`）**已经**有 Grauert（`moduleCohomology_free_of_isLocallyConstant_of_proper`）、相干与基变换、`χ` 局部常值、$h^q$ 上半连续、秩一开、纤维消失 ⇒ 层消失、纤维维数、形式函数、两卡 Čech、`rightDerived`（748 文件）、`SerreLeray`、`derivedPushforwardPlus`、`moduleCohomologyBaseChangeMap`、`relativeFlat`；**本仓对这些名字 0 命中**（`Sheaf.H` 与端口层 `Ports/Intersection.lean` 的 `curveDegree` / `properCurveProductFormula` 除外）。所以正确说法是「**本仓没接**」，不是「库没有」—— dossier `02` 的旧缺口表在这一格**过期**（`EVIDENCE.md` §5.6 有逐条对照）。

## 5 指针

* 正确性账本：[`docs/EVIDENCE.md`](EVIDENCE.md)
* Tier-4 条件证明汇编（7 项封存项 + 附录 A 的 14 条去重假设）：[`docs/tier4-proofs/00-conditional-proofs.md`](tier4-proofs/00-conditional-proofs.md)（索引 [`tier4-proofs/README.md`](tier4-proofs/README.md)）
* 封锁项总表与逐项状态：[`docs/FutureWork.md`](FutureWork.md)
* 判别式几何的 lct 审计与 $1/3444$ 的枚举记录：[`docs/FTheoryEllipticRuleAndLctAudit.md`](FTheoryEllipticRuleAndLctAudit.md)
* 自然语言证明（Leray / Math Q1–Q3）：[`docs/NaturalLanguageProofs_CB_Leray_MathQ1Q3.md`](NaturalLanguageProofs_CB_Leray_MathQ1Q3.md)
* 外部输入 G / A 的逐字定位：[`docs/tier4-proofs/11-external-inputs-G-A.md`](tier4-proofs/11-external-inputs-G-A.md)
* 本文件引用的 dossier（**已入库**，PR #122）：`docs/tier4-proofs/` 的 `08-newton-edge-general.md`（牛顿边一般化）、`09-delta3-standard-source.md`（$\delta_3$ 标准来源；$1/60$ 是纤维地板、$1/72$ 是 $\mathbb P^2$ 地板，**不可混用**）、[`10-pic-retraction-nl.md`](tier4-proofs/10-pic-retraction-nl.md)（**收缩 `r` 与 $R^1\pi_*\mathcal O_X$ 的两个完整自然语言证明**；§1.7 char-2、§1.8 反例更正、§2.4 四条路线）、`12-delpezzo-hodge-table.md`（10 个 del Pezzo 底：$h^{1,1}=r+2$、$h^{2,1}=272-29r$、$e=-60d$）
* 检索底账（7 个 pass 的原始笔记）：`scout-notes.md`（工作副本 `I:\birkar-paper-draft\scout-notes.md`，3,164 行）
* 论文仓镜像：`id5463/birkar-problem6-paper` 的 `tier4-proofs/NOVELTY.md`、`tier4-proofs/EVIDENCE.md`

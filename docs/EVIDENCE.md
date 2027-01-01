# EVIDENCE.md — 为什么是正确的（正确性账本）

> **快照。** `main` = `a0e437c43ed1e5047c95935456142c12e69e7b10`（2026-12-31 19:06Z，Merge PR #107）。
> 门禁运行：<https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/53022355049>（`Lean Action CI`，`push` on `main`）。
> 本轮从该运行日志读出的两行（**逐字**）：
> `OK: Scanned 478 Lean files; zero sorry/admit/axiom/implemented_by/extern in code.`
> `OK: Audited 3412 declarations (119 axiom-free, 3293 using only subsets of ['Classical.choice', 'Quot.sound', 'propext']).`
>
> 本文件是 `.md`：**不含一行 Lean、不改任何门禁数字**（`gate.sh` 只扫描 `BirkarProblem6/**/*.lean` 与根 `BirkarProblem6.lean`）。
> 配套的新颖性论证见 [`docs/NOVELTY.md`](NOVELTY.md)。

## 0 一句话

**已核的部分**：478 个 Lean 文件、3,412 条被审计声明，零 `sorry`/`admit`/`axiom`/`implemented_by`/`extern`，全部只依赖 `propext` / `Classical.choice` / `Quot.sound`，由 CI 的 typechecker 对 `Audit.lean` 里每一条 `#print axioms` 逐条核过。
**未核的部分**：条件定理的假设清单、两条外部输入 G / A、以及不进 gate 的 prose 记录。
这份账本的全部意义是**把这两半分开写**（§3 逐条给锚点，§4 给独立交叉核对，§5 给「不算验证」的清单）。

## 1 门禁协议：`gate.sh` 到底检查什么

`gate.sh`（仓库根，3,889 B）按顺序做三件事，任一件失败即退出非零。

| # | 检查 | 做法（引自 `gate.sh`） | 当前值 | 能抓到什么 |
|---|---|---|---|---|
| 1 | 禁止 token | python 先**剥掉注释与字符串**（状态机处理 `--` / 嵌套 `/- -/` / 字符串转义），再对 `BirkarProblem6/**/*.lean` + `BirkarProblem6.lean` 扫 `\b(sorry\|admit\|axiom\|implemented_by\|extern)\b` | `OK: Scanned 478 Lean files` | 占位证明、自定义公理、`@[implemented_by]` 逃逸、`extern` |
| 2 | 公理审计 | `OUTPUT="$(lake env lean Audit.lean)"`，解析两类行：`'<name>' depends on axioms: [...]` 与 `'<name>' does not depend on any axioms`；允许集合 = `{propext, Classical.choice, Quot.sound}` | `OK: Audited 3412 declarations (119 axiom-free, 3293 …)` | 任何非标准公理（含 `sorryAx`）、任何未被 `#print axioms` 覆盖的声明 |
| 3 | **计数一致性** | `total`（解析到的审计行数）必须**等于** `Audit.lean`（剥注释后）里 `#print axioms` 指令的条数 | **3412 == 3412**（本轮独立数过 `main` 的 `Audit.lean`：`(?m)^#print axioms` 匹配 **3412** 次） | 「某一行解析失败因而悄悄藏住一条声明」；`sorryAx` 出现；`total == 0` |

**抓不到的东西（必须自己知道）**：

* **`native_decide` 不在禁止 token 表里** —— 正则只含那五个 token。这是门禁的一个**已知弱点**。本轮**未**做全量扫描去确认仓库里是否用到 `native_decide`（那需要把 478 个文件全取下来），因此**不主张**「没有 `native_decide`」，只记「门禁不查它」。
* **docstring 与声明不一致**（见 §5 的「已知更正」）：门禁只看声明与公理，不读注释。
* **语义正确性**：`sorry`-free 只说明「相对于所依赖库与公理，该命题被 kernel 接受」，不说明它就是我们想的那个数学命题（§5）。
* **未被 `#print axioms` 列出的对象**（`def`、`structure`、`instance`）：门禁只审定理级的被列清单；计数一致性保证清单本身不漏。

## 2 谁在当 typechecker

| 通道 | 状态 | 证据 |
|---|---|---|
| **GitHub Actions CI**（`Lean Action CI`） | **唯一** typechecker，直到 2026-12-31 夜间 | run `53022355049`（`main`，`5m21s`）；同分支的 PR run `53021676323` |
| **本地 Lean**（`I:\elan`） | 2026-12-31 起可用 | `leanprover/lean4:v4.34.1`、`lake --version 5.0.0-src+5045d00`；叶模块 `lake env lean -j 3 BirkarProblem6/Ports/Gln/Kodaira/Defs.lean` → **exit 0，575.2 s**（一个 `import Mathlib` 的最坏情形模块，仅 linter 警告），证明 Mathlib 的 8,530 个 olean 在 v4.34.1 下**可加载** |
| **CI olean 工件**（PR #117，`fde0fdd9`） | 可用 | 每次 `main` 成功运行上传 `lean-oleans-<sha>`（~316 MB，`if: always()`）；于是「不重编也能 typecheck」 |
| **本地全量 build** | **不行**（硬件限制） | 15.7 GB RAM；一个 `import Mathlib` 模块 ~3.2 GB resident / ~8 GB private commit；8 并行直接 OOM（表现为 `failed to read file '…SimplexAlgorithm.olean.private'`，那是**内存**失败而不是文件缺失：8,529 个 olean 全部在位） |

**诚实边界（本地）**：`BirkarProblem6/StringTheory/WeierstrassRelativeCanonicalSmooth.lean`（PR #100/#107 的 blocker）在 `-D diagnostics=true` 下**超 heartbeat**（`whnf` 展开爆炸：`inferInstance` 3.16 M 次、`Classical.choice` 2.55 M 次、`Pi.single`/`Function.update` 各 1.38 M 次）。
**这不是「缺 olean」**：build plan 记录「nothing of ours needs compiling」，缺的是 heartbeat 预算。因此本地通道**尚未**独立 typecheck 该模块。

## 3 逐条主结果：Lean 锚点与审计行

「审计行」= `Audit.lean` 里存在该声明的 `#print axioms` 行（门禁第 2 步会核它）。编号对应 [`NOVELTY.md`](NOVELTY.md) §2 的 N1–N14。

| # | 主张 | 被审计声明（`Audit.lean` 全名） | 文件（`git/trees/main?recursive=1`） | PR |
|---|---|---|---|---|
| N1 | 公理 A1/A2/A3 实例化 | `BirkarProblem6.Core.FunctorialDivisorRule.toNatTrans`；`BirkarProblem6.Rules.CartierDivisorRuleInstance.*`；`…Rules.WeierstrassSectionDiscriminantRuleFull.*`；`…Rules.WeierstrassUnconditional.*`；`…Rules.A3Loci.a3MinOpens46`、`a3MinOpens46_opens`、`a3MinOpens46_baseSet` | `Core/FunctorialDivisorRule.lean` · `Rules/CartierDivisorRuleInstance.lean` · `Rules/WeierstrassSectionDiscriminantRuleFull.lean` · `Rules/WeierstrassUnconditional.lean` · `Rules/WeierstrassA3Loci.lean` | #27 · #44 · #42 · #44 · #104 |
| N2 | 脊 (1)=(2)：$\pi^*\Delta=\operatorname{Fitt}_0(\operatorname{coker}\Phi)$ | `…Rules.emultiplicity_det_eq_of_compat`、`det_associated_of_compat`、`span_det_eq_of_compat`；`…StringTheory.WeierstrassBridge.weierstrass_snf_simultaneous_comparison`、`weierstrass_total_mult_le`；`…Core.WeierstrassPriceExample.*`（43 条） | `Rules/CokernelAndMinors.lean` · `StringTheory/WeierstrassBridge.lean` · `Core/WeierstrassPriceExample.lean` | #43 · #43 · #35 |
| N3 | 脊 (2)⇒(3)：单向界与接口锐常数 | `…TensorGeometry.HMTCSharpness.*`（11 条）；`…TensorGeometry.GeneralHMTCBridge.*`（44 条） | `TensorGeometry/HMTCSharpness.lean` · `TensorGeometry/GeneralHMTCBridge.lean` | #75 · #58 |
| N4 | 十类 Kodaira 精确阈值 + $1/60$ | `…StringTheory.kodaira_delta_lct_ge_one_sixtieth`、`kodaira_delta_lct_eq_one_sixtieth_II_star`、`localThreshold_ΔIIstarI2_le_67_div_132`、`localThreshold_le_sum_div_weightedOrd`；端口侧 `…Ports.Gln.Kodaira.toKodairaFiber_*`、`ordDelta_toKodairaFiber_*` | `StringTheory/BlowupLogDiscrepancy.lean`（唯一引入提交 `1d7d178`）· `Ports/Gln/Kodaira/*` | —（`1d7d178` 无 PR 关联记录）· #102 |
| N5 | 碰撞天花板 $1/(72m+60)$ / 无一致阈值 / $1/636$ | `…StringTheory.weierstrass_codimTwo_delta3_threshold`、`codimTwo_no_uniform_lct_lower_bound`、`cy3_codimTwo_collision_analytic_pair_bound`；`…Rules.MultStratification.bounded_eight_uniform_636`、`bounded_family_mult_vs_collision` | `StringTheory/Cy3CodimTwoCollision.lean` · `Rules/WeierstrassMultStratification.lean` | #64 · #95 |
| N6 | $1/3444$ 极值与唯一权 | `…newton_edge_3444_le`、`newton_edge_3444_extremal`、`weight_ratio_ge_3444_of_newton_edge`、`newton_edge_f_1140_le`、`cy3_v7_t41_sharp`、`cy3_v7_t41_weight_certificate`、`cy3_v7_t41_weightedOrd_ratio_ge`、`cy3_v7_t41_wIdeal_boundary`、`cy3_v7_t41_scheme_certificate`；`…MathQ1Q2Q3.g3444_lct_formula`、`g3444_weighted_blowup_AX`、`g3444_weighted_blowup_vDelta`、`g3444_resultant_orders`、`mathQ1_universal_lct_ge_1_3444`、`mathQ2_g3444_global_lct_eq` | `StringTheory/Cy3LctExhaustive3444.lean` · `Cy3Lct3444Scheme.lean` · `MathQ1Q2Q3Certificates.lean` | #92 · #110 · #107 |
| N7 | 去标记唯一性（条件） | `…WeierstrassScheme.residual4_hA'`、`residual4_hsigF`、`residual4_hkBF'`、`residual4_hnef`、`residual4_numeric_block`、`residual4_normal_form`、`weierstrassResidual4_hproj`、`residual4_hdeg_independent`、`residual4_hsec'_independent`、`residual4_hsecond_independent`；`residual5_hsecond_iff_subset`、`residual5_hdeg_iff_fibre_compat`、`residual5_demarking`、`residual6_demarking`、`residual6_InjOn_of_fibre_compat`；支撑 `…WeierstrassResidual3Minimality.*` | `StringTheory/WeierstrassCY3DemarkingResidual4.lean` · `…Residual5.lean` · `…/WeierstrassResidualGeometricBridge.lean` · `StringTheory/WeierstrassResidual3Minimality.lean` | #109 · #115 · #116 · #95 |
| N8 | jet/cokernel 零规则 | `…UsageB.birkar_jet_obstruction_all_dim`；`…StringTheory.weierstrass_dc_ample_all_dim`、`non_one_b_jet_rank_comparison` | `UsageB/…` · `StringTheory/WeierstrassModuliAndHigherDim.lean` | #95 |
| N9 | 两条坍缩机制 | `…StringTheory.fNeZero_cancellation_ratio_unbounded`、`fNeZero_ratio_of_disc_le`、`weightedOrd_disc_gt_min_of_initialForm_eq`、`codimTwo_no_uniform_lct_lower_bound` | `StringTheory/Cy3LctFNeZeroCancellation.lean` · `Cy3CodimTwoCollision.lean` | #113 · #64 |
| N10 | 自证伪（一） | `…Rules.A3Loci.minOpens46_ne_inf_multBaseOpens`、`multBaseOpens_inf_le_minOpens46`、`multBaseOpens_le_minOpens46_left`、`_right` | `Rules/WeierstrassA3Loci.lean` | #104 |
| N11 | 自证伪（二） | `…Rules.KodairaStrata.uslc`、`uslc_isOpen`、`uslc_le_minOpens46`、`uslc_lt_minOpens46`、`depthBaseOpens_one_one_lt_uslc`、`depthBaseClosed_four_six_eq_nonMinimalBaseSet46`、`minOpens46_eq_depthBaseOpens`、`uslc_baseChange_closed`、`uslc_preimage_eq` | `Rules/WeierstrassKodairaStrata.lean` · `Rules/WeierstrassFamilySlcAndLiteralA3.lean` | #112 · #76 |
| N12 | `Pic` 注入已证 / 满射为假 | `…WeierstrassPushforward.weierstrassPicHom_injective`、`weierstrassH0_eq_one`、`fwdTuple_injective`、`fwdTuple_surjective`；`…WeierstrassLineBundles.weierstrassPicHom_base`、`weierstrassSigmaP2_pullback_picHom`；条件 `…WeierstrassLerayPic.very_general_pic_iso_z2` | `StringTheory/WeierstrassPushforwardIso.lean` · `WeierstrassLineBundles.lean` · `WeierstrassLerayPicSketch.lean` | #98 · #97 · #107 |
| N13 | 三条数值脊 | `…WeierstrassSnapperNS.weierstrassCY3EulerChi_eq_poly`、`weierstrassCY3EulerChiNonneg_eq_poly`、`weierstrassCY3EulerChi_neg`、`weierstrassSnapperTriple_eq`、`weierstrass_hrr_check`、`weierstrass_hslice_hodge_index`；`…WeierstrassLerayPic.weierstrassR1NegEulerChi`、`weierstrassR1NegEulerChi_eq_R0`、`weierstrass_serre_duality_euler_match`、`weierstrass_structure_sheaf_cohomology`、`weierstrass_euler_check_d1_d2`、`weierstrass_positive_d_cohomology` | `StringTheory/WeierstrassSnapperNS.lean` · `StringTheory/WeierstrassLerayPicSketch.lean` | #94 · #107 |
| N14 | 重述契约（不是我们的） | `…WallCY3Intersection.IsWallCalabiYauIntersection`、`isWallCalabiYauIntersection_weierstrass`、`weierstrassTripleForm_eq_snapperTriple`、`calabiYauRiemannRochEuler`、`weierstrass_twelve_dvd`；`…DelPezzoLattice.dpForm`、`dpH`、`IsMinusOne`、`IsRoot`；`…DelPezzoFamily.allFamilies` | `StringTheory/WallCY3Intersection.lean` · `StringTheory/DelPezzoLatticeCounts.lean` | #108 · #114 |

**审计行的自检命令（30 秒）**：`gh api repos/id5463/birkar-2612-25799-problem6/contents/Audit.lean --jq '.content'` → base64 解码 → `Select-String 'weierstrassPicHom_injective'`，应命中一行 `#print axioms BirkarProblem6.StringTheory.WeierstrassPushforward.weierstrassPicHom_injective`。

## 4 独立交叉核对（不是循环论证）

「独立」= 两条**互不引用**的路线给出同一个数/同一个结构；它们是**自检**，不是证明（每条都标注它的性质）。

| # | 交叉核对 | 两条路线 | 数值/结构 | 性质 |
|---|---|---|---|---|
| 1 | HRR ⇔ Leray 两列 | ①`weierstrassCY3EulerChi_eq_poly`（$2\chi=3a^3-3a^2b+ab^2-a+6b$）②`weierstrass_serre_duality_euler_match` / `weierstrassR1NegEulerChi_eq_R0`（对偶侧的 $\chi$） | 对**全体** $d,n:\mathbb Z$ 与任意域 $k$ 逐点相等；$h^i=(1,0,0,1)$、$\chi=0$（`weierstrass_structure_sheaf_cohomology`）；$\chi(1,0)=1$、$\chi(2,0)=11$（`weierstrass_euler_check_d1_d2`） | 两条已证闭式相等 → **代数自检**（不是几何证明） |
| 2 | $a=0$ 强制 $R^1\pi_*\mathcal O_X=\mathcal O_B(-3)$ | $\chi$ 闭式在 $a=0$ 的 $b$-系数是 $2mb-m^2+3m$ 型，数值匹配**唯一**给出 $m=3$ | $m=3$ 唯一 | `[D]`（dossier `02` Step 11）：**不用 Grauert、不用对偶**，但**不是** `[R]` |
| 3 | versal 计数 | 参数空间 $\dim = h^0(\mathcal O(12))+h^0(\mathcal O(18))=C(14,2)+C(20,2)=91+190=281$；模掉 $\mathrm{Aut}\,\mathbb P^2=\mathrm{PGL}_3$（$\dim 8$）与 $(x,y)\mapsto(u^2x,u^3y)$ 的 1 维 | $281-8-1=272=h^{2,1}$ ✓；与 $h^{1,1}=2$、$\chi=2(2-272)=-540$ 三数自洽 | **fit check**（等式成立 ≠ 证明；$\rho=2$ 需 NL/monodromy，属 `[H]`） |
| 4 | $e=-540$ 两条路 | ①逐层 Kodaira 纤维求和 ②模空间计数 272 + $e=2(h^{1,1}-h^{2,1})$ | $-540$ 两边吻合；del Pezzo 推广在 10 个底上逐行重现第 1 行：$e=-60d$、$h^{2,1}=272-29r$、$h^{1,1}=r+2$（$-540,-480,-480,-420,-360,-300,-240,-180,-120,-60$） | 两个独立机制的数值吻合；**并暴露一处朴素计数错误**（固定底公式只在刚性底正确，dossier `12`） |
| 5 | $I^*_{m-2}$ 纤维匹配 | ①Kodaira 表：$I^*_n$ 的 $\delta\text{-}\mathrm{lct}=\dfrac{1/2}{n+6}$ ②抵消族 $(-3s^2+s^m,2s^3)$ 在 $w=(2,3,2,0)$：$\Sigma w=7$、$w(P)=6$、$E=1$、$\operatorname{ord}_w\Delta\ge8+2m$ ⇒ $\mathrm{lct}\le\frac{1}{8+2m}$ | 取 $n=m-2$：$\dfrac{1/2}{(m-2)+6}=\dfrac{1}{2m+8}=\dfrac{1}{8+2m}$ —— **逐字相同** | 两个独立来源给出同一函数；**不是**「两机制等价」的证明 |
| 6 | $1/3444$ 极值唯一 | ①`newton_edge_3444_extremal` ②`cy3_v7_t41_sharp` + `cy3_v7_t41_weight_certificate` | 唯一极值 $(p,q)=(7,41)$，权 $w=(574,861,246,42)$：$3\cdot574=2\cdot861=7\cdot246=41\cdot42=1722$，$\Sigma w=1723$，$A(w)=1$，$w(\Delta)=3444$ | 两条独立陈述在同一见证上取等 |
| 7 | $162{,}392$ 节点枚举 → 定理 | 旧记录：脚本穷举得 $\max N/(6(a+b)-N)=287$（$a=41,b=7,N=287$；$6(41+7)-287=1$），见 `docs/FTheoryEllipticRuleAndLctAudit.md` §12.2 ｜ 新：`newton_edge_3444_le` + `newton_edge_3444_extremal` 覆盖 $\mu\le289$ 的边与一切典范权 | 287 与 $1/3444$ 复现；覆盖层从「有限枚举」升级为「定理」 | **边界**：覆盖的是 $\mu\le289$ 边 + 典范权这一层；**不是**一般 $f\ne0$ |
| 8 | `Residual4` 7→3 的最小性证书 | ①4 条数值字段变定理（`residual4_hA'`、`residual4_hsigF`、`residual4_hkBF'`、`residual4_hnef`）+ `residual4_normal_form` ②3 条各自独立（`residual4_hdeg_independent`、`residual4_hsec'_independent`、`residual4_hsecond_independent`） | 开放 `Prop` 数：`Residual2` 9 → `Residual3` 7 → `Residual4` 3；`Residual5/6` 把 $h_{\rm second}$ 化为 $\sigma'\subseteq\sigma$、$h_{\deg}$ 化为纤维相容 | 独立性与可达性是**成对**的证书（都有 Lean 见证） |
| 9 | 两条**自证伪** | ①`minOpens46_ne_inf_multBaseOpens`（见证 $(F,G)=(s^4,t^6)$，任意域）②`uslc_lt_minOpens46` + `depthBaseOpens_one_one_lt_uslc` + `minOpens46_eq_depthBaseOpens` | 旧账本句「等号成立」「$U_{\rm slc}$ 严格大于 $D(f)\cup D(g)$」**为假**；正确链 $I_0\cup I_1<U_{\rm slc}<\texttt{minOpens46}$ | 仓库里存在**能反驳自己旧说法**的定理 —— 这是本账本最强的自检信号 |
| 10 | `Pic` 满射被否证 | 反例（`[D]`，dossier `01` §"Part III" 与 `00` Step 11）：$k=\mathbb C$、$q$ 无重因子六次、$c\ne0$、$f=0$、$g=cq^3$ → $\Delta=27c^2q^6\not\equiv0$ 且处处 $(4,6)$-极小 | 每根光滑纤维 $\cong E_0:y^2=x^3+c$；$x_0^3=-c$ 有 3 个解 ⇒ 额外截面 $P_{x_0}=[1:x_0q:0]$（验算：$y^2z=0$，$x^3+fxz^2+gz^3=(x_0^3+c)q^3=0$）⇒ $\operatorname{rank}\operatorname{Pic}\ge3$ | **反例**：否证句子；**不是**对正确形态（收缩）的证明 |

## 5 未验证 / 不算验证

### 5.1 外部输入（**不是我们的，也未被任何人形式化**）

| 标签 | 出处 | 本仓如何编码 | 状态 |
|---|---|---|---|
| **G** | ATG Corollary 5.9（`modular:cor:hilbert`，`preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex` L1297） | `PriceInput` / `UniformFamilyHeightBound` 等**假设结构** | 未形式化；逐字原文见外部输入笔记 `11-external-inputs-G-A.md` §1（工作副本 `I:\birkar-paper-draft\t4-proofs\`；**尚未**镜像进本仓 `docs/tier4-proofs/`） |
| **A** | SimAdelic Theorem 1.3（标签 `thm:A3`） | `WeakSimAdelicInput` **假设结构** | 未形式化；OpenAI 自己的范围文档 `lean/docs/385.md` L14 自认**不覆盖**该族主结果 |
| 经典输入 `[H]` | Grauert / EGA III §7.5–7.9 / Hartshorne III.12 / 相对 Serre 对偶 / Leray 谱序列 / Lefschetz (1,1) / Castelnuovo / Shioda–Tate / Kollár *FoVG* Def–Thm 4.7 / HMX | 一律记为假设或未形式化经典定理 | **未联网核对**（dossier 的 `[H]` 行统一声明） |

### 5.2 条件假设（**是假设，不是定理**）

* `docs/tier4-proofs/00-conditional-proofs.md` **附录 A**：把 7×7 = 49 条跨项假设去重为 **14 条独立假设 A1–A14**。C1/C2 的条件定理就架在这 14 条上。
* `thm:demark-abstract`：**21 个数据字段 + 22 条核心 `Prop`**（其中 3 条已被证为其余条件的推论）。
* `thm:C-model`：`WeierstrassCY3DemarkingResidual3` = 5 数据 + 7 `Prop`。
* `WeierstrassCY3DemarkingResidual4`：3 数据 + 3 `Prop`；`Residual5/6` 等价于 `Residual4`（`rfl` 往返）。
* `very_general_pic_iso_z2 (inp : VeryGeneralPicInput) : Subsingleton inp.MW_Sl ∧ Subsingleton inp.MW_X ∧ Nonempty (inp.PicX ≃+ ℤ × ℤ)` —— **有假设结构的条件组装**，不是「极一般成员处 $\operatorname{Pic}=\mathbb Z^2$」的证明。
* `weierstrass_structure_sheaf_cohomology (L : LerayTwoRowData) (h00 : L.h_E2 0 0 = 1) (h20 : L.h_E2 2 0 = 0) (h01 : L.h_E2 0 1 = 0) (h21 : L.h_E2 2 1 = 1) : …` —— 菱形边 $(1,0,0,1)$ 依赖这 4 个**假设**的 $E_2$ 值。
* `WeierstrassHigherPushforwardInput`（`chiRq`、`chiRq_ge2`、`chiRq_zero`、`chiRq_one` 字段）是 Theorem 2.1 的假设包。

### 5.3 只在 prose / 脚本里（**不进 gate**）

| 项 | 位置 | 为什么不算验证 |
|---|---|---|
| $162{,}392$ 节点有限枚举与约化 $f=0$ 的 $1/3444$ 下界 | `docs/FTheoryEllipticRuleAndLctAudit.md` §12.2 | 脚本记录，非 Lean；现已被牛顿边定理**取代其上界层**，但一般 $f\ne0$ 未覆盖 |
| $g_{3444}$ 的系数表 | `docs/g3444_certified.json`（**在 `main` 上**，2,237 B，116 条键 `"P,Q"`，含 `"7,0": 32`、`"18,0": 32`） | 数据在仓库里；但 `ℙ²` 上的全局等式只在 `mathQ2_g3444_global_lct_eq` 的**条件**形态里（把 `ℤ[v,t]` 首形、$u=0$/$t=0$ 的平方自由性、$R_1',R_2'$ 的 mod-$p$ resultant 非零当假设）；多项式算术本身在 Python 里做 |
| T3-c 有界类的 $\delta_3(\mathbb P^2)>0$ | dossier `04`、`09` | **仍 open**；`1/3444` **不是** $\delta_3$ |
| 族层 `IsSlc`/`IsKlt` 开性 | dossier `03` | 依赖 Kollár Def–Thm 4.7 + 有界性 + lct 下半连续 + MMP；`OpenKltMinLocus.kltOpens` 是**输入字段** |
| 三重 Torelli / 粗模空间 | dossier `05` | **数学 open**：$H^3$、Hodge 滤过、Gauss–Manin、周期域在仓库与依赖库中都不存在 |

### 5.4 已知更正（**请不要照抄旧说法**）

| 旧说法（曾出现在本仓文档/笔记里） | 现在的事实（可核） |
|---|---|
| `minOpens46 F G = multBaseOpens F 4 ⊓ multBaseOpens G 6` | **假**。`minOpens46_ne_inf_multBaseOpens`；只有 $\le$（`multBaseOpens_inf_le_minOpens46`）与严格性 |
| $U_{\rm slc}:=\bigcap_T(\mathrm{bad}_T)^c$ 严格大于 $D(f)\cup D(g)$ | **假**（`depthBaseClosed` 反向嵌套）。正确链：$I_0\cup I_1<U_{\rm slc}<\texttt{minOpens46}$ |
| 「极一般 $(f,g)$ 处 $\operatorname{Pic}(X)=\mathbb Z^2$」（账本句，去掉量词） | **假**：$k=\mathbb C$、$f=0$、$g=cq^3$ 是反例。正确形态是**收缩**（dossier `01`）；`very_general_pic_iso_z2` 只是**条件**组装 |
| 「对全体 $(f,g)$、全体赋值一致 $\delta_3>0$」 | **假**：两条独立坍缩机制（`codimTwo_no_uniform_lct_lower_bound`；`fNeZero_cancellation_ratio_unbounded`）。即使只加 $(4,6)$-极小性、不加次数界，也**假**（反例族 $(-3s^2+s^m,2s^3)$） |
| `R¹π_*𝒪_X(aσ+bH)=0 (a≥1)` 的 docstring 少写了条件（本仓更早的评审记录指出） | 记录在案；本轮**未**逐字复核该 docstring。使用该结论时以声明签名里的假设为准，不以 docstring 为准 |
| 存在 `Weierstrass*Discrepancy*` 模块名 | **不存在**：路径里唯一的 Discrepancy 文件是 `BirkarProblem6/StringTheory/BlowupLogDiscrepancy.lean`（`git/trees/main?recursive=1` 全量核对） |
| `pushforwardFwd_bij_on_chart` | **不存在**：现名是 `…WeierstrassPushforward.fwdTuple_injective` / `fwdTuple_surjective`（`Audit.lean` 0 命中旧名） |
| PR #61 / #62 含 $\mathbb Z^2$-格的 Zariski 分解 | **不存在**：#61 是 `ci: use official Aglib native artifact release cache`，#62 是 `Port algebraic Kodaira vanishing and Serre duality on projective space`。`IsZariskiDecomposition` 在外部 `PaperLib`（`Surface/ZariskiDecomposition.lean`），**未**移植进本仓 |

### 5.5 门禁查不到的（再列一次）

`native_decide`（不在禁止 token 表内，本轮未全量扫描）；docstring 与声明不一致；语义正确性；跨 PR 的模块级 typecheck（本地只验了一个叶模块 + 一个 blocker 未过）。

## 6 裁判 N 分钟核对配方

**0–2 分钟：看两个数。**

```powershell
gh run list --repo id5463/birkar-2612-25799-problem6 --branch main --limit 3
gh run view 53022355049 --repo id5463/birkar-2612-25799-problem6 --log | Select-String 'OK: Scanned|OK: Audited'
```

期望读到 **478 / 3412（119 / 3293）** 两行（上面逐字引过）。

**2–5 分钟：数指令数，验证「计数一致性」不是空话。**

```powershell
$b64 = gh api repos/id5463/birkar-2612-25799-problem6/contents/Audit.lean --jq '.content' | Out-String
$t = [System.Text.Encoding]::UTF8.GetString([System.Convert]::FromBase64String(($b64 -replace '\s','')))
([regex]::Matches($t,'(?m)^#print axioms')).Count      # 期望 3412
```

**5–8 分钟：抽查一条声明真的被审计。**

```powershell
$t -split "`n" | Select-String 'weierstrassPicHom_injective'
gh api repos/id5463/birkar-2612-25799-problem6/contents/BirkarProblem6/StringTheory/WeierstrassPushforwardIso.lean --jq '.content'
```

**8–12 分钟：核一条数值（$1/3444$ 的见证）。**

```powershell
# 3*574 = 2*861 = 7*246 = 41*42 = 1722 ; 574+861+246+42 = 1723 ; A = 1723 - 1722 = 1 ; w(Delta) = 3444
574*3; 861*2; 246*7; 42*41; 574+861+246+42
# 12*p*q/(6*(p+q)-p*q) at (7,41):
12*7*41/(6*(7+41)-7*41)
```

**12–15 分钟：核一条反例（`Pic` 满射为假）。**
取 $k=\mathbb C$、$q$ 无重因子六次、$c\ne0$、$f=0$、$g=cq^3$：验 $\Delta=4f^3+27g^2=27c^2q^6\not\equiv0$；验 $x_0^3=-c$ 的 3 个解在 $P_{x_0}=[1:x_0q:0]$ 上使 $y^2z=x^3+fxz^2+gz^3$ 成立（$0=(x_0^3+c)q^3$）。

**15–20 分钟（可选）：本地跑一条。** 需要 `I:\elan`（`leanprover/lean4:v4.34.1`）+ `lake exe cache get`：

```powershell
cd <clone>; lake env lean -j 3 BirkarProblem6\Ports\Gln\Kodaira\Defs.lean   # 期望 exit 0（~10 分钟，一个 import Mathlib 模块）
```

**20+ 分钟：看 dossier。** `docs/tier4-proofs/README.md`（索引）→ `00-conditional-proofs.md`（§1 `R¹`/Leray → §2 Hodge → §3 格算术 → §4 Pic 组装 → §5 阈值 → §6 开性 → §7 Torelli；附录 A 的 14 条去重假设；附录 C 逐条口径更正）。
**数字住在哪**：$1/60$ 与十类表 → `docs/FTheoryEllipticRuleAndLctAudit.md` + `paper30b/sec3.tex` 的 `tab:kodaira`；$1/(72m+60)$、$1/636$ → `sec3.tex` 与 `StringTheory/Cy3CodimTwoCollision.lean`；$1/3444$ → `docs/FTheoryEllipticRuleAndLctAudit.md` §12.2 + `StringTheory/Cy3LctExhaustive3444.lean`；$h^{1,1}=2$、$h^{2,1}=272$、$e=-540$ → `docs/tier4-proofs/06-hodge-diamond.md`。

## 7 指针

* 新颖性论证：[`docs/NOVELTY.md`](NOVELTY.md)
* Tier-4 dossier（7 项封存项 + 附录）：[`docs/tier4-proofs/README.md`](tier4-proofs/README.md)、[`docs/tier4-proofs/00-conditional-proofs.md`](tier4-proofs/00-conditional-proofs.md)
* 封锁项与逐项状态（PR 号、模块名、门禁快照历史）：[`docs/FutureWork.md`](FutureWork.md)
* 判别式几何的 lct 审计（含 §12 的枚举记录与 $1/3444$）:[`docs/FTheoryEllipticRuleAndLctAudit.md`](FTheoryEllipticRuleAndLctAudit.md)
* 自然语言证明（Leray 两列 / Math Q1–Q3）：[`docs/NaturalLanguageProofs_CB_Leray_MathQ1Q3.md`](NaturalLanguageProofs_CB_Leray_MathQ1Q3.md)
* 门禁文档：[`README.md`](../README.md)（`gate.sh` / `Audit.lean` / 云端 CI 的一致性引用）
* 论文仓镜像：`id5463/birkar-problem6-paper` 的 `tier4-proofs/EVIDENCE.md`、`tier4-proofs/NOVELTY.md`

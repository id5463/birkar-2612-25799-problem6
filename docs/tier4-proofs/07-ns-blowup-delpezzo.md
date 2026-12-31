# Item 7 — $\operatorname{NS}(\operatorname{Bl}_r\mathbb P^2)=I_{1,r}$：几何实例化与 del Pezzo 推论

> **级别：Tier 4。** 本轮交付**自然语言证明 + 缺口清单 + 代价估计**，不改动任何 Lean 文件。
> （口径说明：这条在账本里有两处落点——`docs/FutureWork.md` 的 T1-f 条目末尾「Still open (honest)」第 (i) 款，以及论文 §7 行 99 的 Tier-4「仍未做」清单末项。本文按任务口径记为 **Item 7 / Tier 4**。）
> 一句话：格算术（`I_{1,r}` 的 Gram 矩阵、$(-1)/\!(-2)$ 类计数、$27=6+15+6$、$\sum_{E(6)}v=-9K_6$）已在 Lean 里证毕（PR \#114），但「$\operatorname{NS}(\operatorname{Bl}_r\mathbb P^2)$ **就是** $I_{1,r}$」这一步是**几何输入**，仓库不证；本文用标准定理（Hartshorne V.3 / Beauville / Fulton §3.3、Lefschetz (1,1)、Castelnuovo、Riemann–Roch + 丰盈性、Manin / Dolgachev）把它写成一条可核对的自然语言证明，并说明它到 Lean 还差什么。

## 0. 元信息与取证方式

| 项 | 值 |
| --- | --- |
| 目标仓库 | `id5463/birkar-2612-25799-problem6` |
| 本机克隆 | `I:\birkar-local`，HEAD = `f5f6f0269785cce36d8bd22dfca0024b81297f27`（PR \#116 合并），**浅克隆**（存在 `.git/shallow`）。任务书所指的 `fde0fdd9f6b7` 在本机**不存在**（`git log fde0fdd9f6b7` 报 unknown revision），本文引用的所有文件均按 HEAD 读取。 |
| 论文 | `I:\birkar-paper-draft\paper30b\`（`main.tex` 输入 `sec0..sec7`、`appendixA`）：$\S 3$ `sec3.tex`「del Pezzo 底的一般性与体积」（行 146–173），$\S 7$ `sec7.tex`「边界、逆向与冻结支线」（行 83、行 99） |
| 账本 | `I:\birkar-local\docs\FutureWork.md`：T1-f 条目（行 77，含「Still open (honest)」）与 Tier 4 段（行 104 起；第二个快照行 183 起） |
| 钉版 | Lean `v4.34.1`、Mathlib `d13f23b7`（`I:\ref-mathlib`）、Aglib `4f65be4e`（`I:\birkar-local\.lake\packages\Aglib`） |
| 取证手段 | 只用 `read` / `grep` / `pwsh` 读仓库与 Mathlib、Aglib 源码；另在 `I:\opencode-tmp\dp-enum\` 写了纯 Python 小脚本做**数值自检**（有效 6 个：`orbits.py`、`kperp4.py`、`edges.py`、`r9.py`、`orth.py`、`weyl.py`；另有 4 个被弃用的草稿 `enum.py`、`kperp{,2,3}.py`）。脚本用途与输出见附录 A。**没有** `lake`/`lean`，**没有**联网，**没有**改 Lean。 |

符号约定（全文）：$k$ 特征 $0$ 代数闭域，$\mathbb P^2:=\mathbb P^2_k$；$\operatorname{Bl}_r\mathbb P^2$ 指 $r$ 次点吹起的复合（中心可无穷近）；$H=\pi^*\mathcal O_{\mathbb P^2}(1)$，$E_i$ 为第 $i$ 次吹起例外类的**拉回**；$I_{1,r}$ 指 $\mathbb Z^{1+r}$ 配 Gram $\operatorname{diag}(1,-1,\dots,-1)$；$\operatorname{NS}(S):=\operatorname{Pic}(S)/\!\equiv_{\mathrm{num}}$。

---

## ① 精确命题

### 1.1 先把「$\operatorname{NS}=I_{1,r}$」这句话钉死

它有三层等价的读法，本文**同时**要求三层，缺一层都不算：

1. **自由生成**：$(H,E_1,\dots,E_r)$ 是 $\operatorname{Pic}(S)$ 的 $\mathbb Z$-基，秩 $1+r$；
2. **配对**：在这组基下相交配对 $D\cdot D'$ 的 Gram 矩阵就是 $I_{1,r}$，即 $H^2=1$、$H\cdot E_i=0$、$E_i\cdot E_j=-\delta_{ij}$；
3. **无挠、数值等价平凡**：$\operatorname{Pic}(S)=\operatorname{NS}(S)=\operatorname{Cl}(S)$（无挠、无招牌外的数值平凡类），于是 $(\operatorname{NS}(S),\cdot)\cong I_{1,r}$ 是**格同构**；且与仓库里的 `DelPezzoLattice` 对得上：$\mathbb Z^{1+r}\to\operatorname{NS}(S)$，$(d,a)\mapsto dH+\sum_ia_iE_i$ 把 `dpForm` 变成相交配对、把 `dpK` $=(-3,1)$ 变成 $K_S$。

对应到仓库的名字：读法 2 = `gram_delPezzoLattice`；读法 3 的「典范类」= `dpK`；度数 = `dpK_self`/`dpAntiK_self`/`delPezzo_lattice_anticanonicalDegree`。**仓库证的是读法 1–2 的「格侧陈述」，读法 3 里的几何对象 $S$ 在 Lean 里完全不存在。**

### 1.2 定理 A（格识别，**无需一般位置**）

> **Theorem A (lattice identification).** *Let $r\ge 0$, let $k$ be an algebraically closed field, and let $\pi\colon S\to\mathbb P^2_k$ be a composition of $r$ blowups of smooth surfaces at $k$-rational closed points (the centres may be infinitely near). Let $H:=\pi^*\mathcal O_{\mathbb P^2}(1)$ and let $E_1,\dots,E_r$ be the pullbacks to $S$ of the exceptional divisor classes of the successive blowups. Then*
> 1. *$\operatorname{Pic}(S)=\mathbb Z\,H\oplus\bigoplus_{i=1}^r\mathbb Z\,E_i$, free of rank $1+r$;*
> 2. *$H^2=1$, $H\cdot E_i=0$, $E_i\cdot E_j=-\delta_{ij}$; hence the intersection pairing on $\operatorname{NS}(S)$ has Gram matrix $I_{1,r}$;*
> 3. *$\operatorname{Pic}(S)$ is torsion-free, $\operatorname{Pic}(S)=\operatorname{NS}(S)=\operatorname{Cl}(S)$, so $(\operatorname{NS}(S),\cdot)\cong I_{1,r}$ as lattices;*
> 4. *$K_S=-3H+\sum_{i=1}^rE_i$ and $K_S^2=9-r$.*

**假设清单只需两条**：$k$ 代数闭（等价地：所有中心 $k$-有理），以及每次吹起的中心是光滑点。**不需要** $r\le 8$，**不需要**一般位置，**不需要**特征 $0$（第 ④ 节说明）。$r=0$ 时就是 $\operatorname{Pic}(\mathbb P^2)=\mathbb ZH$，$H^2=1$，$K=-3H$。

### 1.3 定理 B（del Pezzo 推论，**需要 $r\le8$ 与一般位置**）

一般位置（Demazure 判据，见 Manin *Cubic Forms* Ch. IV；Dolgachev *Classical Algebraic Geometry* §8.2）：$r$ 个 $k$-点**互异**，且**没有三点共线、没有六点在一条圆锥曲线上、没有八点落在一条带结点的三次曲线上**（等价说法：不存在由不可约曲线代表、且满足 $(-K_S)\cdot C\le0$ 的类 $C$）。

> **Theorem B (del Pezzo consequences).** *Assume $r\le 8$ and that the $r$ centres are distinct points of $\mathbb P^2(k)$ in general position. Then*
> 1. *$-K_S$ is ample; $S$ is a smooth del Pezzo surface of degree $K_S^2=9-r$.*
> 2. *For every $v\in\operatorname{NS}(S)$ with $v^2=-1$ and $K_S\cdot v=-1$ there is a **unique** irreducible curve $C_v\subset S$ with $[C_v]=v$; moreover $C_v\cong\mathbb P^1$ and $C_v^2=-1$ (a $(-1)$-curve). Conversely every $(-1)$-curve has such a class. Hence the set of $(-1)$-classes is in bijection with the set of $(-1)$-curves, of cardinality $E(r)=0,1,3,6,10,16,27,56,240$ for $r=0,\dots,8$.*
> 3. *No class $\alpha\in\operatorname{NS}(S)$ with $\alpha^2=-2$, $K_S\cdot\alpha=0$ is the class of an effective divisor. These classes form the root system $\Phi(r)$, of type $A_1$, $A_2\oplus A_1$, $A_4$, $D_5$, $E_6$, $E_7$, $E_8$ for $r=2,\dots,8$, with $|\Phi(r)|=0,0,2,8,20,40,72,126,240$. Their reflections $s_\alpha(v)=v+(v\cdot\alpha)\alpha$ generate the Weyl group $W_r$, which is the full group of isometries of $(\operatorname{NS}(S),\cdot)$ fixing $K_S$; the nef cone of $S$ is a fundamental domain for $W_r$; $W_r$ acts transitively on the $(-1)$-classes for $r\ge3$ (for $r=2$ the orbits have sizes $2$ and $1$).*
> 4. *For $r=6$: $E(6)$ splits as $6+15+6$ (the $6$ exceptional curves, the $15$ strict transforms of lines through pairs of centres, the $6$ strict transforms of conics through five of them), $\sum_{v\in E(6)}v=-9K_6$, distinct classes have intersection $0$ or $1$, and their incidence graph is the Schläfli graph ($27$ vertices, $10$-regular, $135$ edges).*

> **Theorem B′ (P¹×P¹ is not a blowup).** *$\operatorname{Pic}(\mathbb P^1\times\mathbb P^1)=\mathbb Z^2$ carries the even hyperbolic plane $\begin{pmatrix}0&1\\1&0\end{pmatrix}$, not $I_{1,1}=\operatorname{diag}(1,-1)$; indeed $(a,b)^2=2ab$ is never $-1$, so $\mathbb P^1\times\mathbb P^1$ has no $(-1)$-class. Its anticanonical degree is nevertheless $8$.*

### 1.4 定理 A′（仓库**实际**证了什么，PR \#114）

> **Theorem A′ (numerical restatement; `StringTheory/DelPezzoLatticeCounts.lean`).** *For $r:\mathbb N$, let $\operatorname{DelPezzoLattice} r=\mathbb Z\times(\mathrm{Fin}\,r\to\mathbb Z)$ with $B_r(u,v)=u_1v_1-\sum_i u_{2,i}v_{2,i}$, basis $H_r=(1,0)$, $E_{r,i}=(0,e_i)$, $K_r=(-3,1)$. Then: $B_r(H_r,H_r)=1$, $B_r(H_r,E_{r,i})=0$, $B_r(E_{r,i},E_{r,j})=-\delta_{ij}$ (`gram_delPezzoLattice`); $K_r^2=9-r$ (`dpK_self`); $0<K_r^2\iff r\le8$ (`dpK_self_pos_iff`); for $r\le8$ the sets $\mathrm{IsMinusOne}$ ($v^2=-1\wedge K\cdot v=-1$) and $\mathrm{IsRoot}$ ($\alpha^2=-2\wedge K\cdot\alpha=0$) are exactly the finite sets $\texttt{minusOneFinset }r$ / $\texttt{rootFinset }r$ (`mem_minusOneFinset_iff`, `mem_rootFinset_iff`), with $E(r)=r+\binom r2+\binom r5+7\binom r7+\binom r8(\binom r3+\binom r6+r)$ (`card_minusOneFinset`) and $\Phi(r)=r(r-1)+2\binom r3+2\binom r6+16\binom r8$ (`card_rootFinset`); the tables `card_minusOneFinset_table` $=(0,1,3,6,10,16,27,56,240)$ and `card_rootFinset_table` $=(0,0,2,8,20,40,72,126,240)$; at $r=6$ the decomposition `minusOneFinset_six_decomp` ($6+15+6$) and `sum_minusOneFinset_six` ($\sum_{v\in E(6)}v=-9\,K_6$); and the degree alignment with `DelPezzoFamily`: `delPezzoDegreeIndex`, `anticanonicalDeg_eq_nine_sub_index`, `delPezzo_lattice_anticanonicalDegree`, `delPezzo_lattice_degree_eight`, `delPezzo_lattice_alignment_six`.*

**Theorem A′ 里没有 scheme，没有除子，没有曲线，也没有 $\operatorname{NS}$。** 它只说「存在一个秩 $1+r$ 的抽象格，其 Gram 矩阵与 $I_{1,r}$ 相同，且在其上数出这些类」。定理 A 补的正是「这个格**就是** $\operatorname{NS}(\operatorname{Bl}_r\mathbb P^2)$」；定理 B 补的正是「数出来的类**是**曲线的类」（而 $(-2)$ 类的计数**不是**曲线计数）。

---

## ② 仓库已有 / 仓库所缺（按名字与 PR）

### 2.1 已有的（与本条目直接相关）

| 模块 | PR | 内容 | 与本条目的关系 |
| --- | --- | --- | --- |
| `StringTheory/DelPezzoLatticeCounts.lean`（1695 行，81 条审计声明；自 `google-deepmind/formal-papers` 的 `PaperLib/.../DelPezzo/{Basic,Classification}.lean` **原生重述、非移植**，Apache-2.0，见 `NOTICE`） | \#114 | Theorem A′ 的全部 | 格侧已毕；附带的 `dpForm_self_le_neg_two_of_dpK_orthogonal`（**`hr : r ≤ 8`**）、`degree_bounds_of_isMinusOne`（$0\le d\le6$）、`abs_degree_le_three_of_isRoot`（$|d|\le3$）是 $r\le8$ 门槛的技术来源 |
| `StringTheory/ScalarDiscConverseDelPezzo.lean` | 账本「延期项 A」，分支 `agent/scalardisc-delpezzo` | `BlSection` / `blSectionSubmodule` / `blPullbackLinearMap`（`H⁰(Bl_r ℙ²,L^l)` 的**线性系模型**，$L=-K_B$，$L^2=9-r$） | 用 $L^2=9-r$，但只是**多项式模型**，没有 scheme、没有 $L$ 是线丛的陈述 |
| `StringTheory/BlrScheme.lean`（569 行） | \#93 | $\operatorname{Bl}_1\mathbb P^2=\mathbb F_1$ 的**四卡指数层影子**：`blExpT` / `blExpZ` / `blChg`（`blChg_self`、`blChg_comp`、`blChg_inv`、`blChg_neg_only`）、`blCentre` / `blCentrePullback`、`blBlowdown_dvd_exceptional` | 模块自述「**No glued scheme**、**No line bundles $L^m$ as sheaves on $\operatorname{Bl}_r\mathbb P^2$**、$h^0$ 只证两个边界族」——即「$r=1$ 的 scheme 层」也还没组装 |
| `StringTheory/P1xP1Scheme.lean` | \#86 | $\mathbb P^1\times\mathbb P^1$ **作为 scheme**（四卡、`p1x1GlueSpec_hcocycle`、`p1x1Base`）与 $\mathcal O(a,b)$ 的过渡单位 | 说明「glue 一个曲面」在这套库里可行（模板），但 $\mathbb P^1\times\mathbb P^1$ 不是吹起（定理 B′） |
| `Ports/Gln/Resolution/*`（19 文件 / 287 条审计声明，`constantterm/gln` @ `9924a353` 逐字移植） + `Ports/Gln/Resolution/BlowupBridge.lean` | 任务账本记 \#103，账本正文记分支 `agent/gln-blowup`（见第 ⑦ 节的核实限制） | `IsEffectiveCartier`、`IsBlowup π I`（万有性质）、`BlowupSeq X`（`length` / `tower : ℕᵒᵖ ⥤ Scheme` / `isoZero` / `center` / `isBlowup`，及 `obj` / `down` / `blowupMap` / `structMap` / `top` / `topMap` / `CentersOver`）、`blowup I` 与 `blowup.isBlowup_proj`、`IsBlowup.exists_iso`、`isProper_of_isBlowup`、`Transforms` 的 `exceptionalIdeal` / `strictTransformOpens` / `strictTransformImmersion` / `IsControlledTransform` / `markedImageIdeal`（账本与论文的叙述文里把后者简写作 `strictTransform`，实际名字带 `Opens` 后缀）、`BlowupBridge.exists_blowup_isProper`（「每个中心理想层都有 proper 吹起」） | **吹起作为 scheme 的接口在**；但账本自述「**no non-trivial `BlowupSeq` tower is constructed here**」——塔由 gln 的主理想化层建，未移植 |
| `Ports/Intersection.lean`（173 条声明；`formal-papers` 的 `NeronSeveri.lean` + `openai/math` 的 `IntersectionTheory/{Defs,Basic}` 改编） | 移植底座（$\le$ \#76） | 抽象 Picard 群上的次数/相交**公式**（`picInter`、`inter_comm`、`inter_one`、`degree_one`、`picEulerDegree`）、`IsHyperbolicSectionFibrePair`、左根 `leftRadical`／数值商 `LeftNumericalQuotient`、`projBundleNeronSeveriDirectSumEquiv` | **没有**曲面上的除子相交配对（既没有 Chow/上同调侧，也没有 Snapper–Kleiman 侧的曲面版）；只有抽象配对与投影丛的直和分解 |
| `StringTheory/WeierstrassSnapperNS.lean` | \#94 | 对任意 scheme $X$ 的 `OneCycle` / `oneCyclePairing` / `divisorNumEquiv` / `N1Group` / `N1CurveGroup` / `numericalPairingN1`（左右皆非退化）/ `IsNumNef` / `numPullbackHom` / `numPushforwardHom`；`snapperTriple`；`weierstrassCurvePairing : (ℤ×ℤ) →+ (ℤ×ℤ) →+ ℤ`，Gram $\begin{pmatrix}1&-3\\0&1\end{pmatrix}$ | 「NS + 配对」的**形状**在本库已有，但实例只有 $X_{f,g}$ 的 $\mathbb Z^2$ 数值格；**没有** $\operatorname{Bl}_r\mathbb P^2$ 的实例，也没有把这套抽象层接到一个真曲面的 $\operatorname{Pic}$ 上 |
| `StringTheory/WeierstrassDemarkingGen.lean` 的 `DelPezzoFamily` | \#76 一系 | `anticanonicalDeg` $=(9,8,8,7,6,5,4,3,2,1)$、`minCurveDeg`（$m_0$）$=(3,2,1,\dots,1)$ | 这两个是**数据定义**：$m_0$ 表不是几何定理，其几何内容**正是**定理 B(i) |

Aglib（`4f65be4e`，依赖，非本仓库）里可用的相邻砖头：

* scheme 级 Picard 群：`abbrev PicardGroup X := LineBundleClass X`（`Aglib/AlgebraicGeometry/Modules/Invertible/Dual.lean`），配套 `Picard/` 逾 60 个文件（表示性、下降、切空间、`classOf` 等）；
* 曲面侧：`Surfaces/Contraction/PointBlowup.lean`、`Surfaces/RationalSingularities/*`、`Surfaces/Resolution/*`（正规点的吹起、收缩、du Val 型解析）；
* **分量自交数**：`Curves/Models/Components/NormalDegree.lean` 的 `actualSelfIntersection`（$=\deg \mathcal O_X(D)|_D$，由法丛次数定义，不需要人为给整数）与 `selfIntersection_eq_negative_intersectionDegree`；`Components/Polygons.lean` 的 `componentSelfIntersection`，并已证出 $(-2)$ 的情形（`componentSelfIntersection_eq_neg_two_of_complement_cartier`）。
* **没有**：光滑射影曲面的**一般**相交配对 $\operatorname{Pic}(S)\times\operatorname{Pic}(S)\to\mathbb Z$、曲面 Riemann–Roch、Hodge 指标定理、丰盈性判据、$\operatorname{NS}$ 与数值等价理论、Castelnuovo 收缩判据。

Mathlib（`d13f23b7`）里：

* `Mathlib/RingTheory/PicardGroup.lean`（交换**环**的可逆模 Picard 群）、`Mathlib/RingTheory/ClassGroup.lean`（Dedekind 域类群）、`Mathlib/AlgebraicGeometry/AlgebraicCycle/Basic.lean`（3 KB，只有 `Codim`/`AlgebraicCycle` 雏形）；
* **没有**：scheme 级 $\operatorname{Pic}$（那在 Aglib）、scheme 上的 Weil/Cartier 除子、相交理论、Lefschetz (1,1)、$\operatorname{NS}$、Castelnuovo、曲面 Riemann–Roch。

### 2.2 所缺（本条目要补的四块）

1. **$\operatorname{Bl}_r\mathbb P^2$ 作为 scheme**：$r$ 步 `BlowupSeq`，中心是 $\mathbb P^2_k$ 的 $k$-有理闭点的理想层；还要证明结果为光滑射影曲面（光滑性在光滑点吹起后保持）。
2. **$\operatorname{Pic}$ 计算**：一步吹起的直和分裂 $\operatorname{Pic}(\tilde X)=\pi^*\operatorname{Pic}(X)\oplus\mathbb Z[E]$，特别是「沿余维 $\ge2$ 子集延拓线丛」这一步。
3. **相交配对**：$\operatorname{Pic}(S)\times\operatorname{Pic}(S)\to\mathbb Z$（Snapper–Kleiman 的 Euler 特征定义或 Chow 侧），以及 $E^2=-1$ 的计算（法丛次数）。
4. **曲线 ↔ 类的字典**：Riemann–Roch + Serre 对偶 + 丰盈 $\Rightarrow$ 正性（定理 B 的第 2、3 条），以及 $-K$ 丰盈的判据（一般位置）。

---

## ③ 自然语言证明

下面每一步都标明它引用的**标准定理**（只给章节级引用，不编造命题编号）与我自己补的**论证**。凡仓库已证的，直接引用声明名。

### 3.1 一步吹起：$\operatorname{Pic}$ 的分裂与四条相交公式

**标准结论**（Hartshorne *Algebraic Geometry* V.3 「吹起一点」的四条公式；Beauville *Complex Algebraic Surfaces* Ch. II；Fulton *Intersection Theory* §3.3 的吹起公式；Vakil 相关章节）。设 $X$ 是光滑射影曲面，$P\in X(k)$，$\pi\colon\tilde X\to X$ 为吹起，$E$ 为例外除子。则

$$E\cong\mathbb P^1,\qquad E^2=-1,\qquad \pi^*D\cdot\pi^*D'=D\cdot D',\qquad \pi^*D\cdot E=0,\qquad K_{\tilde X}=\pi^*K_X+E,$$

以及（最要紧的）

$$\operatorname{Pic}(\tilde X)=\pi^*\operatorname{Pic}(X)\oplus\mathbb Z\,[E].$$

**证明要点（逐步补齐，便于核对哪一步是真正的输入）**：

* $E^2=-1$：吹起时 $\mathcal O_{\tilde X}(-E)|_E\cong\mathcal O_{\mathbb P^1}(1)$（例外除子的法丛是 $\mathcal O_{E}(-1)$），故 $E^2=\deg\mathcal O_E(-E)=-1$。这一条与下面的 $K$ 公式互为自洽检查：由 $K_{\tilde X}=\pi^*K_X+aE$ 及 $(K_{\tilde X}+E)\cdot E=-2$ 得 $aE^2+E^2=-2$，代 $a=1$ 正好回到 $E^2=-1$。**真正的基础输入是法丛 $\mathcal O_E(-1)$（连同 $E\cong\mathbb P^1$）**，其余都是它的推论。
* $K_{\tilde X}=\pi^*K_X+aE$：$\tilde X\to X$ 在 $X\setminus\{P\}$ 上是同构，故 $K_{\tilde X}-\pi^*K_X$ 由支撑在 $E$ 上的除子代表，而 $E$ 是不可约除子，故差是 $aE$；把两边与 $E$ 相交得 $aE^2=K_{\tilde X}\cdot E=-1$，故 $a=1$。
* $\pi^*D\cdot E=0$ 与 $\pi^*D\cdot\pi^*D'=D\cdot D'$：投影公式。几何上 $\pi_*E=0$（$E$ 的像是一个点，维数不足）而 $\pi_*\pi^*D=D$；这是「例外除子与一切拉回类正交」的来源。它同时给出下面第 4 步的直和性：若 $\pi^*D=mE$，与 $E$ 相交得 $0=mE^2=-m$，故 $m=0$ 且 $D=0$。
* **直和分裂**（本步真正的技术内容）：
 1. 限制映射 $\rho\colon\operatorname{Pic}(\tilde X)\to\operatorname{Pic}(\tilde X\setminus E)=\operatorname{Pic}(X\setminus\{P\})$ 有截面 $\pi^*$（因为 $\pi$ 在 $X\setminus\{P\}$ 上是同构），故 $\operatorname{Pic}(\tilde X)=\pi^*\operatorname{Pic}(X\setminus\{P\})\oplus\ker\rho$，只要能把 $\operatorname{Pic}(X\setminus\{P\})$ 换成 $\operatorname{Pic}(X)$。
 2. $\operatorname{Pic}(X)\cong\operatorname{Pic}(X\setminus\{P\})$：$X$ 光滑 $\Rightarrow$ 局部环正则 $\Rightarrow$ 每个 Weil 除子都是 Cartier（Hartshorne II.6 一系），并且删去余维 $\ge2$ 的闭子集不改变除子类群（Hartshorne II.6）。这一步是**余维 $\ge2$ 的线丛延拓**，是第 ⑥ 节里最贵的一块之一。
 3. $\ker\rho=\mathbb Z[E]$：若 $L\in\ker\rho$，则 $c_1(L)$ 由支撑在 $E$ 上的除子代表；$E$ 不可约，故该除子是 $E$ 的整数倍，于是 $L\cong\mathcal O_{\tilde X}(mE)$；再与 $E$ 相交即得 $m=-L\cdot E$ 唯一确定。
 4. 直和性：$\mathbb Z[E]\cap\pi^*\operatorname{Pic}(X)=0$（用 $(\pi^*D)\cdot E=0$ 与 $E\cdot E=-1$ 即可分开）。

### 3.2 归纳到 $r$ 步、含无穷近中心

对 $r$ 归纳。设 $S_i=\operatorname{Bl}_i\mathbb P^2$，$\pi_{i+1}\colon S_{i+1}\to S_i$ 是第 $i+1$ 次吹起。则

$$\operatorname{Pic}(S_{i+1})=\pi_{i+1}^*\operatorname{Pic}(S_i)\oplus\mathbb Z\,[E^{(i+1)}],$$

每次秩 $+1$，且**拉回保持自交** $(\pi^*D)^2=D^2$、**拉回彼此正交**（投影公式）。于是最终曲面 $S=S_r$ 上，取 $E_i:=$ 第 $i$ 步例外类沿后续吹起的**拉回**，得 $E_i^2=-1$ 与 $E_i\cdot E_j=0$（$i\ne j$）。这一步处理了**无穷近中心**：当第 $j$ 次吹起的中心落在此前某个 $E_i$ 上时，几何上的曲线 $E_i$ 已经变了，但**类** $E_i$（拉回类）的自交数仍然被拉回不变性保护；这正是「格识别与中心位置无关」的原因。相应地

$$K_{S_{i+1}}=\pi_{i+1}^*K_{S_i}+E^{(i+1)}\ \Longrightarrow\ K_S=-3H+\sum_{i=1}^rE_i,\qquad K_S^2=9-r$$

（每吹一次 $K^2$ 降 $1$，从 $K_{\mathbb P^2}^2=9$ 出发）。定理 A 的 1、2、4 条至此证毕。注意这一段**没有用**任何关于中心位置或 $r$ 大小的假设。

### 3.3 $\operatorname{Pic}=\operatorname{NS}=\operatorname{Cl}$：两条路线

**路线 A（$k=\mathbb C$，拓扑侧）**。吹起公式在拓扑上的对应物给

$$H^2(\tilde X,\mathbb Z)=\pi^*H^2(X,\mathbb Z)\oplus\mathbb Z[E],\qquad b_2(\operatorname{Bl}_r\mathbb P^2)=1+r,$$

而 $\operatorname{Bl}_r\mathbb P^2$ 是有理曲面，故 $b_0=b_4=1$、$b_1=b_3=0$、$h^{2,0}=h^{0,2}=0$、$h^{1,1}=1+r$。**Lefschetz (1,1) 定理**（指数序列 $0\to\mathbb Z\to\mathcal O_X\to\mathcal O_X^*\to0$ 给出 $\operatorname{Pic}(X)\cong H^2(X,\mathbb Z)\cap H^{1,1}(X)$；Griffiths–Harris *Principles of Algebraic Geometry* 第一章；Voisin *Hodge Theory and Complex Algebraic Geometry* Vol. I）此时退化为 $\operatorname{NS}(S)=H^2(S,\mathbb Z)$（因为 $H^2$ 全是 $(1,1)$），而 $H^2$ 上的杯积配对就是除子的相交配对，Gram 矩阵由 $H,E_i$ 的杯积给出，正是 $I_{1,r}$。这一路线的价值：它**独立地**给出「$(\operatorname{NS},\cdot)\cong I_{1,r}$ 是幺模格」，不依赖除子类的具体计算。

**路线 B（任意代数闭 $k$，代数的）**。由 3.1–3.2 已有 $\operatorname{Pic}(S)=\mathbb Z^{1+r}$，**无挠**。于是 $\operatorname{NS}(S)=\operatorname{Pic}(S)/\!\equiv_{\mathrm{num}}$ 只需证明「数值等价平凡」：对曲面，相交配对在 $\operatorname{NS}(S)\otimes\mathbb Q$ 上非退化（**Hodge 指标定理**：signature $(1,\rho-1)$；Hartshorne V.1 一系；又 $q=h^1(\mathcal O_S)=0$ 使 $\operatorname{Pic}^0=0$，故 $\operatorname{NS}$ 无连续部分）。既然 $I_{1,r}$ 是幺模的（$\det=\pm1$），配对在 $\operatorname{Pic}(S)$ 上已经非退化，于是

$$D\equiv_{\mathrm{num}}0\iff D\cdot C=0\ \ (\text{一切曲线 }C)\iff D\cdot D'=0\ \ (\text{一切类 }D')\iff D=0 .$$

故 $\operatorname{NS}(S)=\operatorname{Pic}(S)$（作为格）。又 $S$ 光滑 $\Rightarrow$ 正则局部环 $\Rightarrow$ 每个 Weil 除子都是 Cartier，故 $\operatorname{Cl}(S)=\operatorname{Pic}(S)$。定理 A 的第 3 条证毕。

> **说明**：「$\operatorname{NS}=\operatorname{Pic}/\approx=\operatorname{Cl}$」这三个等号在这里的**理由各不相同**：$\operatorname{Cl}=\operatorname{Pic}$ 用光滑性；$\operatorname{Pic}=\operatorname{NS}$ 用幺模性 + 无挠；而「$\operatorname{NS}$ 是格且等于 $I_{1,r}$」还要用上面的分裂与相交公式。仓库的 `gram_delPezzoLattice` 只覆盖其中最外层（格形状），这也是第 ② 节把「$\operatorname{NS}$ 的几何实例化」记为缺口的原因。

### 3.4 $-K$ 丰盈（del Pezzo 判据）

**标准结论**（Demazure, *Surfaces de Del Pezzo*；Manin, *Cubic Forms*, Ch. IV；Dolgachev, *Classical Algebraic Geometry*, §8.2；Hartshorne V.4 的 $\mathbb P^2$ 抛物吹起情形）。设 $r\le8$ 且中心是 $\mathbb P^2$ 上的一般位置 $k$-点（判据见 1.3）。则 $-K_S$ 丰盈；反之若存在由不可约曲线代表且满足 $(-K_S)\cdot C\le0$ 的类，则 $-K_S$ 不丰盈。

两个必须分开的事实：

* **必要条件** $0<K_S^2=9-r\iff r\le8$：这只是数（仓库 `dpK_self_pos_iff`）。
* **丰盈性是几何条件**：$K^2>0$ 不推丰盈。反例方向很具体：若不设一般位置（例如三点共线），则过这三点的直线之严格变换 $L'=H-E_1-E_2-E_3$ 满足 $(-K_S)\cdot L'=3-3=0$（且 $L'^2=-2$，它其实是一条 $(-2)$-曲线，见 3.6），$-K_S$ 在 $L'$ 上取零，不丰盈；$r=9$ 时 $K^2=0$，$-K$ 只是 nef（有理椭圆曲面），丰盈性整个失效。

### 3.5 $(-1)$-类 $\leftrightarrow$ $(-1)$-曲线：Castelnuovo 与 Riemann–Roch

先看**曲线 $\Rightarrow$ 类**（Castelnuovo 一侧）。若 $C\subset S$ 是不可约曲线且 $C^2=-1$，则伴随公式给 $(K_S+C)\cdot C=K_S\cdot C-1=2p_a(C)-2$，即 $K_S\cdot C=2p_a(C)-1$；故 $K_S\cdot C=-1$ 当且仅当 $p_a(C)=0$，而光滑曲面上的整不可约曲线满足 $p_a\ge0$，等号迫使 $C$ 光滑且 $C\cong\mathbb P^1$。**Castelnuovo 收缩判据**（$C\cong\mathbb P^1$、$C^2=-1$ 的曲线可收缩到一个光滑点；Hartshorne V.5、Beauville Ch. II）说的正是这类曲线的几何意义：它们是**可以吹下去而不产生奇点**的曲线；又由 Zariski 分解定理（光滑曲面间任何双有理态射都是点吹起的复合，Hartshorne V.5 一系），$(-1)$-曲线恰好是「光滑收缩方向」。注意：Castelnuovo 定理是关于**曲线**的，不是关于**类**的。

再看**类 $\Rightarrow$ 曲线**（这才是定理 B(2) 的内容，也是仓库 `IsMinusOne` 的几何解读）。设 $S$ 光滑射影曲面，$-K_S$ 丰盈，$v\in\operatorname{NS}(S)$ 满足 $v^2=-1$、$v\cdot K_S=-1$。要证 $|v|$ 恰含一条不可约光滑有理曲线。论证（每一步都点名所用工具）：

1. **Riemann–Roch（曲面版）**：$\chi(\mathcal O_S(v))=1+\tfrac12(v^2-v\cdot K_S)=1+\tfrac12(-1+1)=1$（其中 $\chi(\mathcal O_S)=1$ 因为 $S$ 有理，$q=p_g=0$）。
2. **Serre 对偶**：$h^2(\mathcal O_S(v))=h^0(\mathcal O_S(K_S-v))$。而 $(K_S-v)\cdot(-K_S)=-K_S^2+v\cdot K_S=-(9-r)-1<0$。由于 $-K_S$ 丰盈，任何非零有效除子 $D$ 都满足 $(-K_S)\cdot D>0$；故 $K_S-v$ 不有效，$h^2=0$。
3. 于是 $h^0(\mathcal O_S(v))=1+h^1\ge1$：$v$ **有效**。
4. **丰盈 $\Rightarrow$ 正性**：取有效除子 $D=\sum_ia_iC_i$ 代表 $v$（$a_i\ge1$，$C_i$ 不可约）。则 $1=(-K_S)\cdot D=\sum a_i\,(-K_S)\cdot C_i$，而每项 $\ge1$，故 $D=C$ 是**单条**不可约曲线且系数 $1$、$(-K_S)\cdot C=1$。
5. **伴随公式**：$K_S\cdot C=-1$ 且 $C^2=v^2=-1$，故 $2p_a(C)-2=(K_S+C)\cdot C=-2$，$p_a(C)=0$，于是 $C$ 光滑有理。
6. 唯一性：$|v|$ 中任何有效除子都被第 4 步强制成 $C$ 本身，故 $|v|=\{C\}$。

**这一步是定理 A′ $\to$ 定理 B(2) 的全部距离**：它要用曲面 Riemann–Roch、Serre 对偶、丰盈性的正性三条——分别正是第 ② 节 2.2 里第 4 块的三个成分。也正因为它用到 $-K_S$ 丰盈，所以「$r\le8$ + 一般位置」这两条假设在定理 B 里不可省。

### 3.6 $(-2)$-类（`IsRoot`）：它们在 del Pezzo 上**不**是曲线

这是容易被误读的一处，单独说清。

**结论 1（无效性）**：若 $-K_S$ 丰盈，任何非零有效除子 $D$ 满足 $(-K_S)\cdot D>0$；而 $\alpha\cdot(-K_S)=0$。所以 $\Phi(r)$ 中的类在 $S$ 上**不是**任何有效除子的类。**因此 `card_rootFinset_table` 的 $0,0,2,8,20,40,72,126,240$ 不是曲线数。**

**结论 2（它们是什么）**：

* **根与反射**：$\alpha^2=-2$、$K\cdot\alpha=0$ 是「$K^\perp$ 中的 $(-2)$-向量」；对应的反射 $s_\alpha(v)=v+(v\cdot\alpha)\alpha$ 是等距（因为 $s_\alpha(v)\cdot s_\alpha(w)=v\cdot w+(v\cdot\alpha)(w\cdot\alpha)(2+\alpha^2)$，$\alpha^2=-2$ 时正是等距），并把 $K$ 固定（$K\cdot\alpha=0$）。它们群生成 $W_r$。
* **$K^\perp$ 就是根格（$3\le r\le 8$）**：$\operatorname{NS}$ 幺模、$K$ 本原 $\Rightarrow\det(K^\perp)=K^2=9-r$；我核对了根张成的秩（附录 A）：$r\ge3$ 时根张成整支 $K^\perp$，成分（秩、根数）分别为 $(1,2)+(2,6)$、$(4,20)$、$(5,40)$、$(6,72)$、$(7,126)$、$(8,240)$，由**不可约 + 秩 + 根数**唯一确定为 $A_2\oplus A_1$、$A_4$、$D_5$、$E_6$、$E_7$、$E_8$（$r=2$ 时只有 $A_1$ 那一支，根张成秩 $1<\operatorname{rank}K^\perp=2$，与 $\det K^\perp=7\ne2=\det A_1$ 一致）。
* **与 $(-1)$-类和 nef 锥的关系**（Manin / Dolgachev）：$W_r$ 由这些根反射生成，而它正是 $\operatorname{NS}(S)$ 上固定 $K$ 的全部等距：我数了反射群的阶（附录 A），$r=1..6$ 依次为 $1,2,12,120,1920,51840$，与 $W(A_1)$、$W(A_2\oplus A_1)$、$W(A_4)=S_5$、$W(D_5)$、$W(E_6)$ 的阶一致；并暴力枚举过 $r\le4$ 的「保持 $K$ 的等距」总数，同样为 $1,2,12,120$，即 $\operatorname{Isom}(\operatorname{NS}(S),K_S)=W_r$（$r\le4$ 已核、$r\le6$ 由阶一致支持）。$(-1)$-类集在 $W_r$ 下传递（$r\ge3$；$r=2$ 时轨道大小为 $2$ 与 $1$：$\{E_1,E_2\}$ 与 $\{H-E_1-E_2\}$，因为三元组的相交模式 $\{0,1\}$ 与 $\{1,1\}$ 不能互换）；nef 锥是 $W_r$ 的一个基本域。$W(E_6)$ 作用在 $27$ 条直线上、$W(E_8)$ 作用在 $240$ 条 $(-1)$-曲线上（$|W(E_8)|/|W(E_7)|=240$），是同一件事的两种说法。
* **什么时候它们才成为曲线**：离开一般位置之后。最简单的例子是 $r=3$ 且三点共线：过三点的直线严格变换 $H-E_1-E_2-E_3$ 就是真正的 $(-2)$-曲线（$(-K)\cdot L'=0$），正是 $\Phi(3)$ 的 $A_1$ 根。另一个是 $r=8$ 且八点在一条带结点的三次曲线上（结点在 $p_1$）：该三次曲线的严格变换类 $3H-2E_1-\sum_{i=2}^8E_i$ 满足平方 $-2$ 且与 $K$ 正交，落在 $d=3$ 那 $8$ 个 $E_8$ 根里。一般地，把中心特殊化到非一般位置时，变成 $(-2)$-曲线的那些类给出该 del Pezzo 的 du Val 型（$A_1,A_2\oplus A_1,A_4,D_5,E_6,E_7,E_8$ 即根型）；反之，一般位置时它们只以「$W_r$ 的根」的身份出现。**这就回答了任务书里的疑问：是的，del Pezzo 上的 $(-2)$ 类一般不是有效类。**

### 3.7 数字：闭式、分片与自检

由 `mem_minusOneFinset_iff` / `mem_rootFinset_iff`（$r\le8$）与七个度数分片（仓库定义逐条对应）：

* $E(r)$：$d=0$ 有 $r$ 个（$E_i$）；$d=1$ 有 $\binom r2$ 个（$H-E_i-E_j$）；$d=2$ 有 $\binom r5$ 个（$2H-\sum_5E$）；$d=3$ 有 $7\binom r7$ 个（$3H-2E_j-\sum_{i\ne j}E_i$）；$d\ge4$ 只在 $r=8$ 出现：$d=4$ 有 $\binom r3$ 个（$4H-2\sum_3E-\sum_5E$）、$d=5$ 有 $\binom r6$ 个（$5H-2\sum_6E-\sum_2E$）、$d=6$ 有 $r$ 个（$6H-3E_j-2\sum_{i\ne j}E_i$）。合起来正是 `card_minusOneFinset` 的闭式，表为 $0,1,3,6,10,16,27,56,240$。
* $\Phi(r)$：$d=0$ 有 $r(r-1)$ 个（$e_i-e_j$）；$d=\pm1,\pm2,\pm3$ 各 $2\binom r3$、$2\binom r6$、$16\binom r8$。合计 `card_rootFinset`，表为 $0,0,2,8,20,40,72,126,240$。

**两条闭式与两张表逐项核对过（$r=0,\dots,8$）**：`card_minusOneFinset` 的 $r+\binom r2+\binom r5+7\binom r7+\binom r8(\binom r3+\binom r6+r)$ 给出 $0,1,3,6,10,16,27,56,240$（例如 $r=8$：$8+28+56+56+(56+28+8)=240$，且分片 $8/28/56/56/56/28/8$ 关于 $d=3$ 对称）；`card_rootFinset` 的 $r(r-1)+2\binom r3+2\binom r6+16\binom r8$ 给出 $0,0,2,8,20,40,72,126,240$（$r=8$：$56+112+56+16=240$）。公式与独立枚举（附录 A 的 `orbits.py`／`edges.py`）一致，**仓库的公式没有写错**。

另外三条我**数值核对过**（脚本见附录 A；都是可 `decide` 的有限事实，但仓库未陈述）：

1. $\sum_{v\in E(r)}v=-c_rK_r$，其中 $c_r=E(r)/(9-r)$，成立范围 $3\le r\le8$：$c=(1,2,4,9,28,240)$，$r=6$ 即仓库的 `sum_minusOneFinset_six`。一致性检查：$\sum_v(-K)\cdot v=E(r)=cK^2$。$r=2$ 时该恒等式失效（此时和为 $H$，$3/7$ 不是整数）。
2. $r=6$：$E(6)$ 的两两交数只取 $0,1$（$216$ 个 $0$、$135$ 个 $1$），关联图 $10$-正则、$135$ 边 = Schläfli 图——即上游的 $B_6(u,v)\in\{0,1\}$ 与 $10$-正则性，仓库明确记为未重述。
3. $r=7$：两两交数 $\{0,1,2\}$（$756/756/28$），$27$-正则、$756$ 边；$r=8$：两两交数 $\{0,1,2,3\}$（$6720/15120/6720/120$），$126$-正则、$15120$ 边。**$r=8$ 已经没有 $0/1$ 值结构，Schläfli 现象是 $r=6$ 专有的**。

---

## ④ 障碍与必须假设的东西

### 4.1 关于域 $k$

| 假设 | 用在哪 | 去掉会怎样 |
| --- | --- | --- |
| **代数闭（等价：中心 $k$-有理）** | 定理 A 的 $E_i^2=-1$ | 吹起一个度数 $d=[k(P):k]$ 的闭点，例外除子满足 $E_i^2=-d$（投影公式），于是格变成 $\operatorname{diag}(1,-d_1,\dots,-d_r)$，**不是** $I_{1,r}$。典型例子：$r=2$ 且两点在二次扩张上共轭，则 $\operatorname{NS}(X_{\bar k})$ 秩 $3$，但 $\operatorname{NS}(X)\otimes\mathbb Q$ 只含 Galois 不变部分（秩 $2$：$H$ 与 $E_1+E_2$，后者平方 $-2$），Gram 为 $\operatorname{diag}(1,-2)$。此外一般域上 $\operatorname{Pic}(X)\to\operatorname{Pic}(X_{\bar k})^{G_k}$ 未必满（Brauer 型下降障碍），所以「$\operatorname{NS}$ 是 Galois 不变部分」也要额外声明。本文与论文的用法（`BlSection` 的 `pts : Fin r → Fin 3 → k`）都是 $k$-有理中心，这条与仓库一致。 |
| **特征 $0$** | 定理 B（Riemann–Roch／Serre 对偶／丰盈性判据的干净版本），以及论文全局 | 定理 A 与 $r$ 无关的部分在任意特征下都对（吹起公式与拉回不变性无特征假设）；定理 B 的低次特征（$2,3$）要额外小心 $(-2)$-曲线与 $(-1)$-类枚举的相互影响。论文钉在特征 $0$，本文不主张更广。 |

### 4.2 关于中心位置（只影响定理 B，不影响定理 A）

* **互异**：$r$ 个中心是 $\mathbb P^2$ 上的互异点（定理 A 允许无穷近，但无穷近配置下 $-K$ 通常不丰盈）。
* **一般位置**：没有三点共线、没有六点共圆锥、没有八点在带结点的三次曲线上（1.3 的三条）。三条中每一条都对应一类使 $-K$ 不丰盈的曲线：过 $3$ 点的直线严格变换 $L'=H-E_1-E_2-E_3$ 满足 $L'^2=-2$ 与 $(-K_S)\cdot L'=3-3=0$（它正是 $r=3$ 时 $\Phi(3)=A_2\oplus A_1$ 的那个 $A_1$ 根，即 3.6 里唯一能在 $r=3$ 成真的根）、过 $6$ 点的圆锥曲线严格变换 $Q'$ 满足 $(-K_S)\cdot Q'=2\cdot3-6=0$、过 $8$ 点带一个结点的三次曲线严格变换 $C'=3H-2E_1-\sum_{i=2}^8E_i$ 满足 $(-K_S)\cdot C'=9-(2+7)=0$ 且 $C'^2=-2$（落在 $r=8$ 的 $d=3$ 那 $8$ 个 $E_8$ 根里）。
* **后果**：论文 $\S 3$ 用的 $m_0$（`DelPezzoFamily.minCurveDeg`）表 $=(3,2,1,\dots,1)$ 里「$\operatorname{Bl}_r\mathbb P^2$ 上 $(-K_B)\cdot C\ge1$」**只在一般位置 + $r\le8$ 时成立**；其中「$=1$ 被达到」只要有 $E_1$ 这条曲线就够（这一步很便宜），但**下界**要 $-K$ 丰盈。所以 $m_0$ 表是数据定义，几何内容就是定理 B(1)。

### 4.3 关于 $r\le8$，以及 $r\ge9$ 会发生什么

* **$r\le8$**：定理 A′ 的两张表、度数界（`0 ≤ d ≤ 6`、`|d| ≤ 3`）都以 `hr : r ≤ 8` 为前提；技术来源是 $K^\perp$ **负定**（`dpForm_self_le_neg_two_of_dpK_orthogonal`：$r\le8$ 时 $K^\perp$ 中任何非零 $x$ 满足 $x^2\le-2$，由 Cauchy–Schwarz 型配方法与 $K^2=9-r>0$ 得到）。
* **$r=9$**：$K^2=0$，$K$ 落在 $K^\perp$ 里且各向同性，$K^\perp$ **退化**，负定性论证整体失效：
 * 度数界失效：我核对了 $r=9$ 时对每个 $d=3,4,\dots,13$ 都存在 $(-1)$-类（附录 A）；显式见证
   $$v=7H-3(E_1+E_2+E_3+E_4)-2(E_5+E_6+E_7)-E_8-E_9,\qquad v^2=-1,\ v\cdot K=-1,\ d=7>6 .$$
   所以 `degree_bounds_of_isMinusOne` 的 `hr` 不可去掉。
 * $E(9)$ 无限（上游 `eichlerMinusOneNine` 的 Eichler 平移族；仓库明确记为未重述），$\Phi(9)$ 也无限：$E_1-E_2+mK$ 对一切 $m\in\mathbb Z$ 都是 $(-2)$ 根（$(E_1-E_2+mK)^2=-2+0+m^2\cdot0=-2$，$K\cdot(E_1-E_2+mK)=0$）。
 * 几何：$\operatorname{Bl}_9$ 于一般位置（无三点共线、无六点共圆锥）的点是**有理椭圆曲面**，$-K$ 是纤维类（nef、非丰盈），不存在 del Pezzo 理论；但**定理 A 的格识别照样成立**（$\operatorname{NS}\cong I_{1,9}$）。
* **$r\ge10$**：$K^2=9-r<0$；定理 A 仍成立（$\operatorname{NS}\cong I_{1,r}$），但丰盈性、$K^\perp$ 负定、有限分类全部不成立。
* **$r=0,1$**：$r=0$ 是 $\mathbb P^2$（$E(r)=\Phi(r)=0$）；$r=1$ 是 $\mathbb F_1=\operatorname{Bl}_1\mathbb P^2$，唯一 $(-1)$-类是 $E_1$，$\Phi(1)=0$，无需一般位置条件。

### 4.4 不能混的四件事（前三条为主线）

1. **$\operatorname{NS}$ 的格形状 $\ne$ $\operatorname{NS}$ 是这个格**：`gram_delPezzoLattice` 给出前者，定理 A 给出后者（差四条几何输入）。
2. **格的 $(-1)$-类计数 $\ne$ 曲线数**：读法要经过定理 B(2)（$|v|$ 唯一有效曲线那条论证）。
3. **格的 $(-2)$-类计数 $\ne$ 曲线数**（而且一般位置下根本不是曲线）：见 3.6。
4. 附带的第四条：**$\mathbb P^1\times\mathbb P^1$ 不是吹起**；`delPezzo_lattice_degree_eight` 只是度数巧合（$8$），$\operatorname{Pic}$ 的配对不同（定理 B′）。

---

## ⑤ 供 $\S 7$ 使用的段落（可直接插入 `paper30b/sec7.tex`）

位置：紧跟 `sec7.tex` 行 99 的段落（`\textbf{T3-b 与 Tier 4 的后续（PR \#104、\#105、\#112、\#114）。}…\par}`）。该段末尾已写「以及 $I_{1,r}=\operatorname{NS}(\operatorname{Bl}_r\PP^{2})$ 这一几何实例化」，下面这段就是它的展开。**本文档不改动论文文件**，此处只交文本。

```latex
{\sloppy
\textbf{Tier 4 第 7 项：$I_{1,r}=\operatorname{NS}(\operatorname{Bl}_r\PP^{2})$ 的几何实例化（本轮\textbf{未}形式化，只交自然语言证明、缺口与代价）。}PR~\#114 的 \texttt{DelPezzoLatticeCounts}（$81$ 条声明，$1695$ 行）证的是\textbf{格侧陈述}：在抽象格 $\ZZ\times(\mathrm{Fin}\,r\to\ZZ)$ 上，Gram 矩阵是 $I_{1,r}$（\texttt{gram\_delPezzoLattice}）、$K_r^2=9-r$（\texttt{dpK\_self}）、$r\le8$ 时 $(-1)$-类与 $(-2)$-根恰为两张有限表（\texttt{mem\_minusOneFinset\_iff}、\texttt{card\_minusOneFinset\_table} $=0,1,3,6,10,16,27,56,240$、\texttt{card\_rootFinset\_table} $=0,0,2,8,20,40,72,126,240$），并与 \texttt{DelPezzoFamily.\allowbreak{}anticanonicalDeg}$=9-r$ 对齐。该模块自述的诚实边界——「没有实例化任何几何」——在本轮用自然语言补上其\textbf{证明纲}，但没有变成 Lean 定理：\S\ref{sec:threshold} 里被计入的那些类\textbf{仍然只是格里的类}。纲要所需的标准定理是：一步吹起的四条公式与 $\operatorname{Pic}\tilde X=\pi^*\operatorname{Pic}X\oplus\ZZ[E]$（Hartshorne \emph{Algebraic Geometry} V.3；Beauville \emph{Complex Algebraic Surfaces} Ch.~II；Fulton \emph{Intersection Theory} §3.3），归纳到 $r$ 步（无穷近中心只改曲线的几何、不改拉回类的自交），$\operatorname{Pic}=\operatorname{NS}=\operatorname{Cl}$（光滑 $\Rightarrow$ $\mathrm{Cl}=\mathrm{Pic}$；$q=0$ 与 $I_{1,r}$ 幺模 $\Rightarrow$ 数值等价平凡；在 $k=\CC$ 上另一条路线是 Lefschetz $(1,1)$），然后才是 del Pezzo 侧的丰盈性（Demazure／Manin \emph{Cubic Forms} Ch.~IV／Dolgachev §8.2，需 $r\le8$ 且中心一般位置）。\textbf{三条诚实边界不可抹平：}(i) 一般位置下 $\Phi(r)$ 中的 $(-2)$ 类\textbf{从不}是有效除子的类（$-K$ 丰盈 $\Rightarrow$ 任一非零有效除子 $(-K)$-度 $>0$），故 \texttt{card\_rootFinset\_table} 不是曲线计数，它是 $K^\perp$ 的根系数（$A_1$、$A_2\oplus A_1$、$A_4$、$D_5$、$E_6$、$E_7$、$E_8$，即相应 du Val 型），只有离开一般位置时其中一部分才成为 $(-2)$-曲线；$(-1)$ 类到曲线的字典是 Riemann--Roch $+\ \chi(\oo_S)=1$ $+\ h^2=0$（Serre 对偶与 $(-K)$ 丰盈）$+\ (-K)$ 正性 $+$ 伴随公式，而不是 Castelnuovo 定理本身（Castelnuovo 说的是$(-1)$-曲线的可收缩性）。(ii) $\PP^{1}\times\PP^{1}$ \textbf{不是}吹起：其 $\operatorname{Pic}$ 带偶双曲平面 $\bigl(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\bigr)$，$(a,b)^2=2ab$ 永不等于 $-1$，故 $(-1)$-类为空；\texttt{delPezzo\_lattice\_degree\_eight} 只是度数为 $8$ 的巧合。(iii) 门槛 $r\le8$ 与一般位置不可压：$r=9$ 时 $K^2=0$、$K^\perp$ 退化，$(-1)$-类在每个 $d\ge3$ 都存在（本文件核到 $d\le13$，显式见证 $7H-3(E_1+\dots+E_4)-2(E_5+E_6+E_7)-E_8-E_9$ 满足 $d=7$、$v^2=-1$、$v\cdot K=-1$），$E(9)$ 与 $\Phi(9)$ 都无限（后者由 $E_1-E_2+mK$ 立见），\texttt{degree\_bounds\_of\_isMinusOne} 的 \texttt{hr : r\le8} 不可去；而不设一般位置时（三点共线）$(-K)$ 不丰盈，\S\ref{sec:threshold} 的 $m_0$ 表（\texttt{minCurveDeg}）就此失去几何支撑——该表是数据定义，其几何内容正是 del Pezzo 判据。\textbf{到 Lean 的差口（按代价排序）：}吹起塔（\texttt{BlowupSeq} 接口已在，但仓库自述\textbf{无非平凡塔}、也无 $k$-点理想层实例）；$\operatorname{Pic}$ 分裂里最贵的「沿余维 $\ge2$ 子集延拓线丛」；曲面上的一般相交配对（Aglib 只有纤维分量的自交数 \texttt{actualSelfIntersection}，无曲面 Riemann--Roch、无 Nakai--Moisezon 丰盈判据）；以及曲线 $\leftrightarrow$ 类的字典。平台侧另有一处硬约束：\texttt{AxiomMath/MMP} 与 Stacks 移植钉在 Lean \texttt{v4.36.0}，本文是 \texttt{v4.34.1}，不能导入。因此本轮的处理是\textbf{保持它为命名的几何假设 + 文献引用}，与本文余下各处对几何输入的处置一致。\par}
```

---

## ⑥ 到 Lean 的代价：分档、可做的部分定理、以及为什么不全做

### 6.1 现在就能补的（便宜、有限、可 `decide`）

这一档不需要任何新几何，只补格侧事实，估计**一两天**、$\sim 200$–$400$ 行、无新公理：

* `B_6(u,v) ∈ {0,1}`（$r=6$ 两两交数）与关联图 $10$-正则、$135$ 边（$=$ Schläfli 图）：上游有此陈述，仓库记「未重述」；比对：`minusOneFinset 6` 是 `Finset (ℤ × (Fin 6 → ℤ))`，两两配对与度数分布可 `decide`。$r=7,8$ 的同型统计（$\{0,1,2\}$/$27$-正则；$\{0,1,2,3\}$/$126$-正则）也一样便宜，且**数值上说明 Schläfli 现象是 $r=6$ 专有**。
* 向量和恒等式 $\sum_{v\in E(r)}v=-\frac{E(r)}{9-r}K_r$（$3\le r\le8$），把 `sum_minusOneFinset_six` 推广成一般式。
* 门槛锐性见证：$r=9$ 时取 $a=(-3,-3,-3,-3,-2,-2,-2,-1,-1)$，则 $v=(7,a)$ 满足 `IsMinusOne 9 v`（$v^2=-1$、$K\cdot v=-1$，度数 $d=7>6$）；以及 $E_1-E_2+mK$ 对一切 $m$ 满足 `IsRoot 9`。这直接把「`hr : r ≤ 8` 不可去」写成定理。
* $K^\perp$ 的判别式 $\det K^\perp=\pm(9-r)$ 与根张成秩（$r\ge3$ 时满秩 $=r$）的格侧陈述；$r=2$ 时 $W_2$ 的轨道分裂 $\{E_1,E_2\}\sqcup\{H-E_1-E_2\}$。
* $W_r$ 在 $E(r)$ 上的传递性（$r\ge3$）——有限生成群作用的闭包计算，可用 `Finset` 迭代写成可判定命题。

### 6.2 有条件的中等档（把「字典」写成条件命题）

若要一个**真正的**几何命题但不想建整套相交理论，可以按论文现有的「残余字段」风格写成条件定理：

> *若 $S$ 是光滑射影曲面、$-K_S$ 丰盈、$\operatorname{NS}(S)\cong I_{1,r}$（把 $K_S$ 送到 `dpK`），并且曲面 Riemann–Roch 与 Serre 对偶对 $\mathcal O_S(v)$ 可用，则 $|v|$ 对每个 $v\in\mathrm{IsMinusOne}$ 含唯一不可约光滑有理曲线。*

代价与障碍：(a) 结论要提到「曲线」，所以必须有除子/曲线的对象层（Aglib 有 `IdealSheaf`、`Surfaces/Contraction/PointBlowup`，但**没有**「除子类 $\mapsto$ 有效除子线性系」这一层，也没有 $\mathcal O_S(D)$ 对一般除子的实现）；(b) 曲面 Riemann–Roch 与 $\chi(\mathcal O_S)$ 不在 Mathlib/Aglib 里（仓库仅在 $X_{f,g}$ 这个三重上通过推前分支算过 Snapper–Kleiman Euler 特征，见 `WeierstrassSnapperNS`）；(c) 「丰盈 $\Rightarrow$ 对不可约曲线正性」需要 ample 的形式化（Aglib 有 `Cohomology/...` 层的丰富材料，但 Nakai–Moisezon 类判据没有）。估计 **数周到数月**，且结论是条件式的——**换不来定理 A 的任何一条**。因此我的建议是：**不做**，除非定理 A 的 $\operatorname{Pic}$ 层先落地。

### 6.3 重档：真做几何需要什么、值多少

按依赖顺序（每一步都可独立成为一个 PR）：

1. **$\operatorname{Bl}_r\mathbb P^2$ 作为 scheme**（塔）：用 `Ports/Gln/Resolution` 的 `blowup I` / `IsBlowup` / `BlowupSeq`。缺：(i) $\mathbb P^2_k$ 上一个 $k$-有理闭点的 `IdealSheafData`（Aglib 有 `ProjectiveSpace` 与 `IdealSheaf` 的表示，但没有「点」这个现成对象）；(ii) 光滑点处吹起后仍光滑（`Blowup/BlowupLocal.lean` 只给了**局部性**：`IsBlowup.restrict`、`IsBlowup.of_isOpenImmersion_family`；光滑性保持要自己拼）；(iii) 塔的装配（`BlowupSeq` 要求 `tower : ℕᵒᵖ ⥤ Scheme` 与 `center`／`isBlowup` 字段齐全；账本明说仓库**没有**任何非平凡塔）。估计 **$3$–$6$ 个月**（一次性的基础设施，之后 $\operatorname{Bl}_r$ 系列都可复用）。
2. **$\operatorname{Pic}(\tilde X)=\pi^*\operatorname{Pic}(X)\oplus\mathbb Z[E]$**：Aglib 有 scheme 级 `PicardGroup X := LineBundleClass X`；缺的核心是「沿余维 $\ge2$ 子集延拓线丛」（3.1 第 2 步），即曲面上的 Hartogs 型陈述；另需 $E\cong\mathbb P^1$、$\mathcal O_{\tilde X}(-E)|_E\cong\mathcal O(1)$、「支撑在不可约除子上的类是该除子的幂」（$\mathrm{Cl}$ 侧）。估计 **$3$–$6$ 个月**。
3. **相交数**：两条路线：
 * **Snapper–Kleiman 版**：定义 $D\cdot D'=\chi(\mathcal O_S)-\chi(\mathcal O_S(-D))-\chi(\mathcal O_S(-D'))+\chi(\mathcal O_S(-D-D'))$（与仓库算 $X_{f,g}$ 三重交用的「三阶差分」是同一手法），再用推前到 $\mathbb P^2$ 算 $\chi$。**卡点**：曲面 Riemann–Roch 会循环论证，除非把 $\chi$ 靠 $R\pi_*$ 直接算出来（$R^q\pi_*\mathcal O(nE)$ 的结构），而这条线上没有现成的 $\chi$ 理论；$\mathbb P^2$ 上的 $\chi(\mathcal O(m))=\binom{m+2}{2}$ 仓库已有（`p2_eulerChar_twisting_nat`、`p2_eulerChar_twisting_int`，PR \#94）。
 * **法丛版**：$E^2=\deg \mathcal O_{\tilde X}(-E)|_E$——正是 Aglib `Curves/Models/Components/NormalDegree.lean` 的 `actualSelfIntersection`／`selfIntersection_eq_negative_intersectionDegree` 的形状（那里已经能从 Cartier 理想算出 $(-2)$ 分量）。拉回侧的公式（$\pi^*D\cdot\pi^*D'=D\cdot D'$、$\pi^*D\cdot E=0$）是投影公式的推论（仓库的 `numericalPairingN1_proj` 已给抽象版）。**这条最现实**：先只在 $r=1$（$\mathbb F_1$）上把 $E^2=-1$ 与 $H\cdot E=0$ 做出来，作为「相交数路线可行」的试点。
 估计：试点 **$1$–$2$ 个月**；一般曲面相交配对（若自建，含 Chow/数值等价）**$6$ 个月$+$**；若等上游把 Stacks/MMP 的 Chow 组降到 v4.34.1 兼容，则取决于上游。
4. **围绕定理 B 的丰盈性与分类**：$-K$ 丰盈（Nakai 判据或 Demazure 的有限判据）、$(-1)$-类枚举对到曲线、Hodge 指标定理。估计 **$6$ 个月$+$**，并且是本条目的**最后**一块，价值也最低（论文实际消费的只是 $m_0$ 下界与 $(-1)$-曲线存在性）。

**总估计**：把定理 A 做到「scheme 级、非条件」约 **$1$–$2$ 人年**；加上定理 B 再加约 **$1$ 人年**。**没有捷径**：定理 A 的每一条都依赖 6.3 的第 1、2 步，而这两步都不是「格算术」能替代的。**建议**：在论文里继续把它作为命名的几何假设（$\S\ref{sec:threshold}$、$\S\ref{sec:boundary}$ 现有写法已经如此），本轮只补 6.1 那一档便宜事实；若将来排期，按 6.3 的 $1\to2\to3\text{(法丛版)}\to4$ 顺序做。

### 6.4 平台约束（复核自仓库文档）

`docs/FutureWork.md` 明记：完整的三维 Chow／NS 相交基础设施在 `AxiomMath/MMP` 那边，钉 Lean `v4.36.0`，而本仓库钉 `v4.34.1`（+ Mathlib `d13f23b7` + Aglib `4f65be4e`）——**版本不匹配，不能导入**。这条对 6.3 第 3、4 步是硬约束。

---

## ⑦ 本文件的核实限制（诚实清单）

1. **PR 编号**：本机是**浅克隆**（只有 HEAD `f5f6f02` 一个提交），因此 `Ports/Gln/Resolution` 的 PR 编号（任务账本记 \#103；账本正文只记分支 `agent/gln-blowup`、19 文件 / 287 条声明）**无法在本机复核**；其余编号（\#86、\#93、\#94、\#114）在 `sec7.tex`、`BlrScheme.lean` 的模块头与 `FutureWork.md` 里能直接读到。任务书给的 `fde0fdd9f6b7` 在本机不存在（浅克隆无该对象）。
2. **标准定理的编号**：Hartshorne／Beauville／Fulton／Manin／Dolgachev／Griffiths–Harris／Voisin 的结论我按**章节**引用，未给命题号（避免编造编号）；每一处的**内容**都写清了，可按章节核对。
3. **数值自检是我自己跑的**（§3.7、附录 A），不是仓库定理；`E(r)/Φ(r)` 的计数本身与 `card_*_table` 一致，但**分片/两两交数/轨道/$\det K^\perp$/$r=9$ 见证**这些是本文档新增的核对，若要进 Lean 需按 6.1 重做。
4. **没有做的检查**：没有用 `lake`/`lean` 编译任何东西（仓库状态按其自述与文件内容为准）；没有查上游 `formal-papers` 的 `DelPezzo/*` 是否另有几何层（仓库 `NOTICE` 只说那两层是格侧理论）；没有核实 `AxiomMath/MMP` 是否已在更高 Lean 版本上带了曲面相交理论（只引用了账本的记录）。
5. **论文未改**：§⑤ 的 LaTeX 段落是**交付文本**，我没有写进 `paper30b/sec7.tex`。

---

## 附录 A：读过的仓库条目与跑过的自检

**读过的（`read`／`grep`）**：

* `BirkarProblem6/StringTheory/DelPezzoLatticeCounts.lean`：行 1–150（头注与 §1 定义）、218–292（`gram_delPezzoLattice`、`dpK_self`、`dpK_self_pos_iff`、`isMinusOne_dpE`、Cauchy–Schwarz 系）、470–589（`supportSlice`/`pointedSlice`/`rootDiffSlice`/`gate8` 与基数引理）、818–877（`minusOneSliceZero/One/Two`、`minusOneFinset`／`rootFinset` 七分片、分数表）、975–1044（`card_minusOneFinset` 闭式与两表）、1536–1695（`mem_*_iff`、`finite_*`、`minusOneFinset_six_decomp`、`sum_minusOneFinset_six`、`delPezzoDegreeIndex`／对齐五定理）。
* `BirkarProblem6/StringTheory/BlrScheme.lean`：头注（含「No glued scheme」「No line bundles」两条诚实边界，行 101–128）与声明表。
* `BirkarProblem6/StringTheory/P1xP1Scheme.lean`：头注与声明表（`p1x1GlueSpec_hcocycle`、`p1x1Base`、`p1x1OabUnit`）。
* `BirkarProblem6/StringTheory/ScalarDiscConverseDelPezzo.lean`：头注（$\mathbb P^1\times\mathbb P^1$ 与 $\operatorname{Bl}_r$ 两个模型、`L = −K_B`、$L^2=9-r$）与声明表（`BlSection`、`blSectionSubmodule`、`blPullbackLinearMap`、`blPullbackLinearMap_injective`）。
* `BirkarProblem6/Ports/Gln/Resolution/Statement.lean`（`IsEffectiveCartier`、`IsBlowup`、`BlowupSeq` 及其访问器、`CentersOver`）与 `BlowupBridge.lean`（`exists_blowup_isProper`）。
* `BirkarProblem6/Ports/Intersection.lean`：头注（移植来源、诚实状态）与声明计数（173）。
* `BirkarProblem6/StringTheory/WeierstrassSnapperNS.lean`：头注（`OneCycle`／`N1Group`／`numericalPairingN1`）、`weierstrassCurvePairing`／`weierstrassCurvePairing_apply`（$=[[1,-3],[0,1]]$）。
* `BirkarProblem6/StringTheory/WeierstrassDemarkingGen.lean`：`DelPezzoFamily`、`anticanonicalDeg`、`minCurveDeg`（$m_0$ 表是**定义**）。
* `docs/FutureWork.md`：T1-f 条目（行 77）、Tier 4 段（行 104 起）、`gln` 吹起移植条目、T3-a 条目。
* `paper30b/main.tex`、`sec3.tex`（行 146–173：del Pezzo 体积与格计数段落）、`sec7.tex`（行 75–99：优先级账本与 Tier 4 后续，含「以及 $I_{1,r}=\operatorname{NS}(\operatorname{Bl}_r\PP^2)$ 这一几何实例化」）。
* Mathlib（`I:\ref-mathlib`）：`Mathlib/RingTheory/PicardGroup.lean`（环级 Picard 群）、`AlgebraicGeometry/AlgebraicCycle/Basic.lean`（3 KB）、目录级扫描确认无 `WeilDivisor`／相交理论／`NeronSeveri`。
* Aglib（`I:\birkar-local\.lake\packages\Aglib`）：`Modules/Invertible/Dual.lean` 的 `abbrev PicardGroup X := LineBundleClass X`；`Curves/Models/Components/NormalDegree.lean` 的 `actualSelfIntersection` 与 `selfIntersection_eq_negative_intersectionDegree`；`Surfaces/Contraction/PointBlowup.lean`、`Surfaces/*` 目录扫描；`grep` 确认无 `NeronSeveri`。

**跑过的自检**（脚本在 `I:\opencode-tmp\dp-enum\`，纯 Python，无联网）：

| 脚本 | 检查 | 结果 |
| --- | --- | --- |
| `orbits.py` | 对 $r=0..8$ 枚举 $E(r)$／$\Phi(r)$（$|d|\le8$、$|a_i|\le3$），并对 $E(r)$ 做 $\Phi(r)$ 反射的群闭包 | $\lvert E\rvert=0,1,3,6,10,16,27,56,240$；$\lvert\Phi\rvert=0,0,2,8,20,40,72,126,240$；反射不跑出 $E(r)$；$E(r)$ 上的轨道大小：$r\le1$ 平凡，$r=2$ 为 $2+1$，$r=3..8$ 为单轨道（传递） |
| `kperp4.py` | $K^\perp$ 的基与 Gram 行列式；根集的连通成分、每支的秩与根数（模素数求秩） | $\det K^\perp=\pm(9-r)$；成分 $r=2$: $(1,2)$；$r=3$: $(1,2)+(2,6)$；$r=4$: $(4,20)$；$r=5$: $(5,40)$；$r=6$: $(6,72)$；$r=7$: $(7,126)$；$r=8$: $(8,240)$；根张成秩 $=0,1,3,4,5,6,7,8$ |
| `edges.py` | 七分片计数、两两交数分布、关联图正则性、$\sum_{E(r)}v$ | $r=6$：$27=6+15+6$，对 $\{0,1\}$（$216/135$），$10$-正则，$\sum=-9K_6$；$r=7$：$56$，$\{0,1,2\}$（$756/756/28$），$27$-正则；$r=8$：$240$，$\{0,1,2,3\}$（$6720/15120/6720/120$），$126$-正则；$\sum_{E(r)}v=-c_rK_r$，$c_r=E(r)/(9-r)$ 对 $3\le r\le8$ |
| `weyl.py`、`orth.py` | 根反射群的阶；保持 $K$ 的等距总数 | $\lvert W\rvert=1,2,12,120,1920,51840$（$r=1..6$），即 $1,\lvert W(A_1)\rvert,\lvert W(A_2\oplus A_1)\rvert,\lvert S_5\rvert,\lvert W(D_5)\rvert,\lvert W(E_6)\rvert$；$\lvert\operatorname{Isom}(\operatorname{NS},K)\rvert=1,2,12,120$（$r=1..4$，与 $\lvert W\rvert$ 全等） |
| `r9.py` | $r=9$ 时 $(-1)$-类按度数的存在性（DP 剪枝；只会**少**报不会多报） | $d=3,\dots,13$ 全部可行 $\Rightarrow$ 度数界 $0\le d\le6$ 在 $r=9$ 失效 |

---

## 附录 B：一页速查

* 要做的事：证明 $(\operatorname{NS}(\operatorname{Bl}_r\mathbb P^2),\cdot)\cong I_{1,r}$（定理 A），再把 $(-1)/\!(-2)$ 类接到曲线上（定理 B）。
* 定理 A 只需：$k$ 代数闭（中心 $k$-有理）。四条标准公式（吹起）+ 直和分裂；**不需要** $r\le8$、**不需要**一般位置。
* 定理 B 还需：$r\le8$、中心互异且一般位置（无 3 共线、无 6 共圆锥、无 8 点带结点三次）、特征 $0$ 的干净 RR/对偶；$(-1)$ 类 $\leftrightarrow$ 曲线靠 RR + $h^2=0$ + $(-K)$ 正性 + 伴随；$(-2)$ 类**不**有效，是根/Weyl 群。
* 仓库已有：格侧全部（PR \#114，81 声明）；线性系模型（`ScalarDiscConverseDelPezzo`）；$\operatorname{Bl}_1=\mathbb F_1$ 的指数层影子（\#93）；$\mathbb P^1\times\mathbb P^1$ 的 scheme（\#86）；吹起接口 `IsBlowup`/`BlowupSeq`/`exists_blowup_isProper`（\#103 口径）；抽象数值等价层与 $X_{f,g}$ 的 $\mathbb Z^2$ 配对（\#94）；Aglib 的 scheme 级 Picard 群与分量自交数。
* 仓库所缺：$\operatorname{Bl}_r$ 的 scheme；$\operatorname{Pic}$ 分裂（余维 2 延拓）；曲面相交配对；曲面 RR／丰盈判据；曲线 $\leftrightarrow$ 类字典。**估计 $1$–$2$ 人年**（+$1$ 人年做定理 B）；$r\le8$ 门槛的技术来源是 `dpForm_self_le_neg_two_of_dpK_orthogonal`（$K^\perp$ 负定），$r=9$ 时它退化（见证已在 6.1 列出）。

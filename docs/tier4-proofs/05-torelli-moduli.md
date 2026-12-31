# Tier-4 第 5 项：Torelli / 模空间 —— Weierstrass 椭圆三重 $X_{f,g}$ 的「纤维化结构刚性」与「复结构 Torelli」必须分开

> 交付：`I:\birkar-paper-draft\t4-proofs\05-torelli-moduli.md`
> 任务：Tier-4 项 5 —— **Torelli / moduli**（模空间与 Torelli 型刚性）。
> 对象：`id5463/birkar-2612-25799-problem6`；Weierstrass 椭圆三重 $X_{f,g}\to B=\PP^2_k$，方程 $y^2=x^3+fx+g$，$f$ 次数 $12$、$g$ 次数 $18$，判别式 $\DD=4f^3+27g^2$，规则 $D_c=\sigma+c\,\pi^*\DD$（$c>1/12$）。
> 规则遵守：**无 `web_search`**；只读本地（`I:\birkar-local`、`I:\ref-mathlib`、`I:\birkar-paper-draft`）；**未改任何 Lean 文件**；未跑 `lake`／`lean`；未做 GitHub 查询（本题全部证据在本地可查）。
> **快照说明（诚实）**：任务书写本地 clone 在 `fde0fdd9f6b7`；实际 `git rev-parse HEAD` 是 **`f5f6f0269785cce36d8bd22dfca0024b81297f27`**（`Merge pull request #116 from id5463/agent/residual-geometric-bridge`），且 `git cat-file -t fde0fdd9f6b7` 报 `Not a valid object name`、`git rev-list --all --count = 1`（浅克隆单提交），故 `git log` 中**没有** `fde0fdd9f6b7`。本文件的 Lean 引用一律取自 HEAD `f5f6f02`。相对 `fde0fdd9f6b7` 只多一个 PR（#116，`WeierstrassCY3DemarkingResidual5.lean`，即本题 §1.1 用到的 `residual4_demarking`／`residual4_pi_factor`），因此本题的核心命题在 HEAD 上反而更完整；但「引的是哪一版」必须写清。
> 论文侧：`I:\birkar-paper-draft\paper30b\`（`sec0`–`sec7` + `appendixA`）。**编号提示**：`main.toc` 显示编译后的节号为 `sec0`=§1、`sec1`=§2–§3、`sec2`=§4、`sec3`=§5、`sec4`=§6、`sec5`=§7、`sec6`=§8、`sec7`=§9，因此「题面说的 §7」与「账本放 Torelli 条目的位置」不是同一处：本项在正文里被登记为「仍未做」的两处都在 **`sec7.tex`（编译 §9）** 的 L48 与 L95。§⑤ 因此以 `sec7.tex` 段落为主，另附 `sec5.tex`（编译 §7）的备选落点。

---

## 0. 结论一句话

**仓库能证的是「椭圆纤维化结构（标记）层的 Torelli-型刚性」——去标记定理：给定同一条 $(1,b)$-极化 $(X,A)$，标记 $(\pi,\sigma)$ 唯一到 $B\simeq\PP^2_k$ 的同构（$\sigma'=\sigma$、$\pi'=\alpha\circ\pi$）——以及 $g=1$ 层的真正 Torelli（$M_{1,1}(k)\cong\AA^1_j(k)$、稳定子 $\{2,4,6\}$）与 $\ZZ^2$ 格上的数值类唯一；三重 \(X_{f,g}\) 本身的 Torelli（复结构由 $H^3$ 的 Hodge 结构决定）与 \(X_{f,g}\) 的粗模空间存在性（Birkar Moduli Thm.~1.14）都是开放问题，仓库 + Mathlib `v4.34.1` + Aglib 既无 $H^3$／Hodge 理论／周期域，也无 $R^1\pi_*$／Leray 谱序列，连「三重 Torelli」这个命题都还陈述不出来。**

**关键障碍**：**$H^3$ 与 Hodge 理论全缺（连 $h^{1,1},h^{2,1}$ 都未声称）+ 粗模空间只作假设（`CoarseModuliSpaceULift` 从未实例化）+ 去标记三条残余 `Prop` 中两条（`hsec'`、`hsecond`）对一般 $(π',σ')$ 仍开放。**

---

## ① 精确陈述

本节把「已证」「读法」「开放」三层分开写。英文陈述与 Lean 名字一一对应；**任何「读法」都不是 Lean 命题**，会明确标注。

### 1.1 已证（A）：去标记 = 纤维化结构层的 Torelli-型刚性

#### A1（三条残余命题下的去标记；`residual4_demarking`，PR #116）

> **Theorem A₁ (de-marking from the three residual Props).**
> Let $k$ be a field, $f,g\in k[x_0,x_1,x_2]$ homogeneous of degrees $12$, $18$. Let
> $X=\texttt{weierstrassCY3}\;k\;hf\;hg$ be the glued nine-chart Weierstrass threefold,
> $\pi=\texttt{weierstrassPiP2}\;k\;3\;hf\;hg:X\to\PP^2_k$ its structure morphism,
> $\sigma=\texttt{weierstrassSigmaP2}\;k\;3\;hf\;hg$ its zero section. Let $B'$ be a type and
> $\pi':X\to B'$, $\sigma'\subseteq X$, $q\in\ZZ$ such that
> * **(hsec′)** $\pi'(\sigma')=B'$ and $\pi'$ is injective on $\sigma'$;
> * **(hdeg)** for all $b'\in B'$: if $\pi\bigl(\pi'^{-1}\{b'\}\bigr)$ has two distinct points then
>   $3\le I(k_B,F')$, where $I=\texttt{weierstrassCurvePairing}\;k$, $k_B=\texttt{wKB}=(0,3)$,
>   $F'=\texttt{residual4FibreClass}=(1,0)$;
> * **(hsecond)** for all $r\ge 1$: if $\sigma'\ne\sigma$ then there is $E$ with
>   $E\sim r\sigma_d$ (linear equivalence in the `Div = ℕ` model) and $\sigma'\subseteq\operatorname{supp}E$.
>
> Then $\sigma'=\sigma$ and there exists a bijection $\alpha:\PP^2_k\simeq B'$ with
> $\pi'=\alpha\circ\pi$.

英文结论即论文定理 `thm:C-model`／`thm:demark` 的 Residual4 形：

```
R.σ' = Set.range (weierstrassSigmaP2 k 3 hf hg).base ∧
  ∃ α : ↥(ProjectiveSpace k (Fin 3)) ≃ B',
    R.π' = (α : ↥(ProjectiveSpace k (Fin 3)) → B') ∘ (weierstrassPiP2 k 3 hf hg).base
```

配套（同文件、同 PR）：

| 声明 | 内容 | 备注 |
|---|---|---|
| `residual4_sigma_eq` | `R.σ' = range σ`，仅由 `hsecond` 经 `residual4_hsecond_subset` + `residual4_sigma_eq_of_subset` | 用到 $h^0(r\sigma)=1$（`weierstrassH0_eq_one`） |
| `residual4_sigma_ne_impossible` | $\neg(\sigma'\ne\sigma)$ | 「第二截面」分支**不可满足** |
| `residual4_pi_factor` | $\exists\alpha,\ \pi'=\alpha\circ\pi$ 且 $\alpha$ 双射；显式 $\alpha(p)=\pi'(\sigma(p))$ | 用到 fibre-compatibility + `σ'⊆σ` |
| `residual4_hdeg_iff_nonCurveB` | (hdeg) $\iff$ $\forall b',\ \neg\mathrm{Nontrivial}\bigl(\pi(\pi'^{-1}\{b'\})\bigr)$ | 在 $\ZZ^2$ 上（hdeg）的度结论 $3\le 0$ 被 `snapper_numeric_block_not_three_le` 反驳，故它**逐字**就是「像不是曲线」 |
| `residual5_hsecond_iff_subset` | (hsecond) $\iff$ $\sigma'\subseteq\sigma$ | 等价改写，`Residual5`/`Residual6` 用 |
| `residual5_demarking` / `residual6_demarking` | 等价包上的同一结论 | `Residual6`: `hsec'` 的单射半边变成定理（`residual6_InjOn_of_fibre_compat`） |
| `weierstrass_cy3_demarking_of_residual4` | 经 `Residual4.toResidual3` 进 `Residual3` 的去标记 | 与上同结论 |
| `WeierstrassCY3DemarkingResidual4.toDemarkingCore` / `weierstrassDemarkingCoreFull4` | 第一份完整的 $\ZZ^2$ 格 `DemarkingCore`：22 条 `Prop` 中 13 条是模型定理，`hproj`=`weierstrassCurvePairing_kB_F`，`himage_point` 是定理；只剩 `hsec'`、`hsecond` 与 `hdeg` 的非曲线内容作假设 | 见 §2 |

#### A2（抽象核心形；`weierstrass_cy3_demarking_core`）

> **Theorem A₂ (abstract core).** For any type data
> $(X,B,B',N,\text{Div})$ instantiating `DemarkingCore X B B' N Div`,
> $$\sigma'=\sigma\ \wedge\ \exists\,\alpha:B\simeq B',\ \pi'=\alpha\circ\pi .$$

`DemarkingCore` 给 22 条 `Prop`（含 `h0ω_vanish`、`hsec`、`hlinSys_unique`、`hsupp_smul`、`hsecond` …），**`hπ_surj`、`hrigid`、`hF'_curve` 都已由 `WeierstrassDemarkingCore.lean` 内部导出**（`demarkingCore_bijective_of_comp`、`demarkingGen_surj`），即 Fano 刚性不再作为输入。论文据此写「$22$ 条压到 $7$ 条」、再在 $\ZZ^2$ 格上「$7\to3$」（PR #109）。

#### A3（**读法**，非 Lean 命题）——为什么这是「Torelli-型」而不是 Torelli

把 A1/A2 翻译成函子语言：设 $\mathfrak F^b_{\mathrm{ell}}$ 是 $(1,b)$-极化源类（$b\ge2$，$A\sim\sigma+b\,\pi^*(-K_B)$）。

1. **A1 说的是「标记是极化的函数」**：在同一个 $X$ 上，只要 $(X,A)$ 落在该类里，满足 $(1,b)$ 的 $(\pi,\sigma)$ 就唯一（$\sigma'=\sigma$、$\pi'$ 仅差基的置换 $\alpha$）。因此在**标记数据层**，遗忘映射
   $$(X,\pi,\sigma,A)\longmapsto(X,A)$$
   的纤维基数 $\le 1$。这正是 F-theory 文献里的 de-marking（去标记）性质，也是「源类 $\mathfrak F^b_{\mathrm{ell}}$ 不必把 $(\pi,\sigma)$ 写进数据」的原因。
2. 仓库里与这条读法**最近的已证命题**是数值版：`demarkingCore_b_eq_inter_sigma_sub`（$b=I(A,\sigma)-I(\sigma,\sigma)$ 当 $I(k_B,\sigma)=1$）与 `secPolBound_fibres_quasifinite`（$b\mapsto\sigma+b\smul k_B$ 在 $2\le b$ 上纤维至多一元）。
3. **但这不是复结构层的 Torelli**：A1 只比较**同一个** $X_{f,g}$ 上的两个候选纤维化；它对「两个不同数据 $(f,g)$、$(f',g')$ 是否给出同构（或形变等价）的三重 $X$」**一字未提**。所以正确说法是：
   * **已证**＝「标记（纤维化＋截面）相对极化的刚性」，在 Birkar §3.3 的层级里对应的是「$A\mapsto(\pi,\sigma)$ 的 injectivity／reconstructibility 的**源类一侧**」；
   * **未证**＝「$X\mapsto$ 复结构」的 Torelli、finite Torelli（$\rho_{\mathfrak R}$ 准有限）、粗模空间存在性。

### 1.2 已证（B）：$g=1$ 层的真正 Torelli —— $M_{1,1}(k)\cong\AA^1_j(k)$

> **Theorem B (coarse moduli of smooth short Weierstrass data over $k$-points).**
> Let $k$ be algebraically closed with $(2:k)\ne0$, $(3:k)\ne0$, and let $f_i,g_i\in k$ with
> $\Delta(f_i,g_i)=4f_i^3+27g_i^2\ne0$. Put $j(f,g)=1728\cdot 4f^3/\Delta(f,g)$. Then
> $$j(f_1,g_1)=j(f_2,g_2)\iff \exists u\in k^\times:\ (f_2,g_2)=(u^4f_1,\,u^6g_1).$$
> Moreover $j$ is surjective onto $\AA^1(k)$ (witnesses: $(0,1)\mapsto0$, $(1,0)\mapsto1728$,
> $(3j(1728-j),\,2j(1728-j)^2)\mapsto j$ otherwise), and the stabiliser of $(f,g)$ under
> $(f,g)\mapsto(u^4f,u^6g)$ is $\{u:u^2=1\}$ generically, $\{u:u^4=1\}$ at $j=1728$,
> $\{u:u^6=1\}$ at $j=0$.

Lean：`weierstrassJ_eq_iff_isomorphic`、`weierstrassJ_surjective`、`weierstrass_stabilizer_generic`、`weierstrass_stabilizer_j1728`、`weierstrass_stabilizer_j0`、`wDisc_scale`（$\Delta(u^4f,u^6g)=u^{12}\Delta$）、`weierstrassJ_scale`（`WeierstrassModuliAndHigherDim.lean`，PR #95）。

**为什么这是真的 Torelli（而不是读法）**：变分 Hodge 结构在这里是一维的；模不变量 $j$ 把 $(f,g)$ 的 $k^\times$-轨道**完全刻画**，且商空间在 $k$-点层就是 $\AA^1$，三处 stacky 点（阶 $2,4,6$）也钉住了。诚实边界有三条：
1. **只在 $k$-点层**，没有模函子、没有商栈、没有域上下降（$\operatorname{char}\ne2,3$，域代数闭）；
2. **短形式专用**（$a_1=a_2=a_3=0$）：Mathlib 已有更一般的 `WeierstrassCurve.exists_variableChange_of_j_eq`（`Mathlib/AlgebraicGeometry/EllipticCurve/IsomOfJ.lean` L331，条件为**可分闭**域、任意 Weierstrass 方程、任意 `VariableChange`）。我们的命题是它的短形式 + $k^\times$-轨道精细形，**不能当作独立于 Mathlib 的新结果重复申报**；
3. 稳定子 $\{2,4,6\}$ 是群阶，不是「堆的泛性质」；仓库没有「$M_{1,1}$ 是 coarse moduli space」的 `CoarseModuliSpace` 实例。

### 1.3 已证（C）：参数空间维数与系数层的取整

> **Theorem C (dimension bookkeeping).** For any field $k$ and any $n$,
> $\dim_k\{F\in k[x_0,x_1,x_2]:F \text{ homogeneous of degree } n\}=\binom{n+2}{2}$; hence
> $\dim H^0(\PP^2,\OO(12))=91$, $\dim H^0(\PP^2,\OO(18))=190$,
> $\dim H^0(\PP^2,\OO(36))=703$, $\dim V=91+190=281$; no $k$-linear map $V\to H^0(36)$ is
> surjective, yet there **does** exist a non-injective $k$-linear map $V\to H^0(36)$.

Lean：`finrank_homogeneousSubmodule_p2`、`weierstrass_p2_h0_values`、`weierstrass_param_finrank_281`、`weierstrass_param_finrank_lt_target`、`weierstrass_linearMap_not_surjective`、`weierstrass_linearMap_exists_not_injective`（`WeierstrassQuasiFinite.lean`，PR #63）。

配套的**语义诚实句**（同一文件头注释，逐字核对过）：$H^0$ 是 `MvPolynomial.homogeneousSubmodule` 的 `Module.finrank`，**不是**重证过的层上同调 $H^0$；$281<703$ 既不推单射、也不推准有限性；单射映射的纤维才给子单点／有限（`injective_fibres_quasifinite`）。

同层其余已证事实：

| 陈述 | Lean |
|---|---|
| $\Delta$ 的（加权）齐次性：$f,g$ 齐次 $12,18$ ⟹ $\Delta$ 齐次 $36$；权 $3w_f=2w_g$ ⟹ 权 $3w_f$（特别 $(4,6)\Rightarrow 12$） | `weierstrassDiscriminant_isHomogeneous_36`、`weierstrassDiscriminant_isHomogeneous_of_eq`、`weierstrassDiscriminant_isWeightedHomogeneous_of_eq` |
| 固定 $f$ 时 $g\mapsto\Delta(f,g)$ 的纤维恰是 $\{g_1=g_2\vee g_1=-g_2\}$（整环、$27\ne0$），故至多两元、且（$2\ne0$, $g\ne0$ 时）**非单射** | `weierstrassDiscriminant_fixed_f_eq_iff`、`weierstrassDiscriminant_fixed_f_fibre_properties` |
| $f\ne0$ 的**成对**映射 $(f,g)\mapsto\Delta$ 已经**非单射**：$(1,1)$ 与 $(-17,27)$ 都给出 $\Delta=31$ | `weierstrassDiscriminant_fNeZero_not_injective` |
| 重构判据（Birkar Prop.~3.8）与准有限性的等价改写 | `Core.reconstruction_criterion`、`reconstruction_criterion_quasifinite`、`reconstruction_criterion_fibres_ncard_le_one` |
| 交数恢复 $(1,b)$ 系数：$I(k_B,\sigma)=1\Rightarrow b=I(A,\sigma)-I(\sigma,\sigma)$ | `b_eq_inter_sigma_sub`、`demarkingCore_b_eq_inter_sigma_sub`、`secPolBound_fibres_quasifinite` |

### 1.4 已证（D）：十个 Kodaira 类型的系数分层（**是系数对的分层，不是模空间的分层**）

> **Theorem D (depth loci and Kodaira strata).** For any `CommRing R`, any $m\ge1$, and forms
> $F,G$, the loci $Z(a,b)=\{b\in\PP^m_R:\operatorname{ord}_b(F)\ge a\wedge\operatorname{ord}_b(G)\ge b\}$
> are Zariski closed in $\PP^m_R$ and their images in $\Spec R$ are closed; the complementary
> open sets `depthBaseOpens F G a b` satisfy the exact base-change law
> $\varphi^{-1}\bigl(\texttt{depthBaseOpens } F\,G\,a\,b\bigr)=\texttt{depthBaseOpens}\,
> (F.\mathrm{map}\,\varphi)\,(G.\mathrm{map}\,\varphi)\,a\,b$. For the short normal form
> $y^2=x^3+Fx+G$ the seven strata with depth pairs
> $(1,1),(1,2),(2,2),(2,3),(3,4),(3,5),(4,5)$ (types II, III, IV, $I_0^*$, $IV^*$, $III^*$, $II^*$)
> are locally closed, pairwise disjoint, and exhaust $Z(1,1)$ together with $Z(2,3)$.

Lean（`Rules/WeierstrassKodairaStrata.lean`，PR #112；`Ports/Gln/Kodaira/*`，PR #102）：`depthProjLocus`／`isClosed_depthProjLocus`／`depthBaseClosed`／`isClosed_depthBaseClosed`／`depthBaseOpens`／`depthBaseOpens_preimage_eq`／`depthBaseOpens_baseChange_closed`／`minOpens46_eq_depthBaseOpens`；`kodairaII`…`kodairaIIstar`（各 `isLocallyClosed_*`，21 条 `disjoint_kodaira*`）、`kodaira_exhaustion`、`kodaira_shallow_union_eq_diff`、`kodaira_residual_subset`；`uslc := depthBaseOpens F G 2 3` 与链 `depthBaseOpens_one_one_le_uslc : depthBaseOpens 1 1 ≤ uslc ≤ minOpens46`（严格性由两对见证 `(s,st)`、`(s²t²,s³t²)` 给）。

**与 Torelli／模空间的关系（诚实）**：这些层是**系数对 $(F,G)$** 在 $\PP^m_R$ 上的层；把 $(f,g)$ 集合就得到 Weierstrass 数据参数空间 $V$ 的层化（判别式除子 $D(\Delta)\subset V$ 按纤维型分层）。**不是**「三重 $X_{f,g}$ 的同构类的分层」——商还没做（见 §1.5(O4)）。另外两处已知缺口：`I_n`／`I_n^*`（$n\ge1$）与 split／non-split 细分不在七个短形式层里（`kodaira_residual_subset` 把残余精确归结为 `multProjLocus (shortDelta F G) 7 ∪ depthProjLocus F G 4 6`）；「`Tate π V T c` 且极小 ⟹ 纤维是 `toKodairaFiber T`」的**几何桥**没有建（gln 端口只数 good 纤维的分量）。

### 1.5 已证（E）：$\ZZ^2$ 格上的**数值 Torelli**

> **Theorem E (numerical normal form).** On the Snapper–Kleiman lattice
> $\ZZ^2=N^1(X)\times N_1(X)$ with $I(D,C)=D_1C_1+(D_2-3D_1)C_2$ (Gram matrix
> $\begin{pmatrix}1&-3\\0&1\end{pmatrix}$, $\det=1$), let $A=\texttt{wPolar}\,2=(1,6)$,
> $D_{nef}=(1,3)$, $k_B=(0,3)$, $H=(0,1)$. If $s,k',C\in\ZZ^2$ satisfy
> $$A=s+2k',\quad I(s,C)=1,\quad I(k',C)=0,\quad 0\le I(D_{nef},C),\quad 0\le I(H,C),$$
> then $C=(1,0)=F$, $k'=(0,q)$ and $s=(1,6-2q)$ for $q=k'_2$.

Lean：`residual4_normal_form`（`WeierstrassCY3DemarkingResidual4.lean`）；配套 `snapper_numeric_block_not_three_le`、`snapper_numeric_block_nef_free_witness`、`weierstrass_nef_iff`（$\{a\ge0,\ b\ge3a\}$）、`weierstrass_ample_cone_iff`、`weierstrassCurvePairing_det`、`weierstrassCurvePairing_left_injective`／`_right_nondegenerate`、`weierstrass_hslice_hodge_index`（Hodge 指数签名 $(1,1)$，$\det=-1$）、`weierstrass_polar_cube_pos`（$A_b^3=9-27b+27b^2>0$，$b\ge2$）、`weierstrassShiodaTatePairing`（秩 $2+r$ 扩展）——全在 `WeierstrassSnapperNS.lean`（PR #94），三重交由 `weierstrassSnapperTriple` 给 $\sigma^3=9$、$\sigma^2H=-3$、$\sigma H^2=1$、$H^3=0$。

**这就是任务书问的「数值 Torelli」：`residual4_normal_form` 确实做了**——数值类被钉死在 $(F',k_{B'},\sigma')=((1,0),(0,q),(1,6-2q))$，唯一自由量只有一个整数 $q$，而对角自模型取 $q=3$（`weierstrassCY3DemarkingResidual4Self`）。诚实边界两条：**$H\cdot F'\ge0$ 是额外输入**（非 nef 分支有显式反例 `snapper_numeric_block_nef_free_witness`：$k'=(1,7)$、$s=(-1,-8)$、$C=(4,-1)$ 满足数值块而 $H\cdot F'=-1$）；**「真 $(π',σ')$ 的数值类」到 $\ZZ^2$ 的连线仍是 T2-a/T3-a 缺口**（`residual5_hA'_of_pic_retraction` 把它隔离成一条假设）。

### 1.6 真正开放的五件事（英文精确陈述 + Birkar §3.3 层级）

Birkar 原文 §3.3（本地核对：源文件 L1342–1385，见 `paper-draft.md` L500）的四级层级是：global Torelli（$\rho_{\mathfrak R}$ 在几何点单射）、generic Torelli（稠密开集上单射）、finite Torelli（每根纤维有限；在有限型粗空间上 $\iff$ $\rho_{\mathfrak R}$ **准有限**）、infinitesimal Torelli（$d\rho_{\mathfrak R}$ 单射），外加 reconstructible（对每个 $S$ 全忠实，判据 `prop-reconstruction-criterion`）。

> **(O1) Finite Torelli / quasi-finiteness of the moduli morphism.**
> Let $\rho_{\mathfrak R}:M_{\mathfrak F}\to M_{\Xi'}$ be the morphism induced by the rule
> $D_c=\sigma+c\,\pi^*\DD$ between coarse moduli spaces of the source class and of the target
> class. **Claim:** $\rho_{\mathfrak R}$ is quasi-finite (every fibre finite).
> Status: **OPEN.** Not even the two coarse spaces are available for the class
> ($M_{\mathfrak F}$, $M_{\Xi'}$ enter only as hypotheses `CoarseModuliSpaceULift`).

> **(O2) Global / generic Torelli for the threefold $X_{f,g}$.**
> If two Weierstrass data $(f,g)$, $(f',g')$ (over $\mathbb C$, with $\Delta\not\equiv0$, minimal)
> give isomorphic (resp. deformation-equivalent) total spaces $X_{f,g}\cong X_{f',g'}$ as
> elliptic threefolds over $\PP^2$, then $(f,g)$ and $(f',g')$ agree up to the Weierstrass scaling
> $(u^4,u^6)$ and the $\mathrm{Aut}(\PP^2)$-action — i.e. up to the natural equivalence.
> Status: **OPEN.** Requires $H^3(X_{f,g})$, its Hodge filtration, the period map and a local
> Torelli theorem; none exists here (§2.2). We make **no** claim about which families satisfy
> global Torelli (see §4.2).

> **(O3) Infinitesimal Torelli.** $d\rho_{\mathfrak R}$ injective.
> Status: **OPEN**, and strictly downstream of (O2): without $H^3$ and the Gauss–Manin connection
> the statement cannot even be written. We **make no assertion** about whether infinitesimal
> Torelli holds for elliptic CY3's in general.

> **(O4) Existence of the coarse moduli space(s) of the class (Birkar Moduli Thm.~1.14).**
> Existence of a projective coarse moduli space $M_{\mathrm{slc}}(\Xi)$ for the class, finite
> type / separatedness of the moduli functor, and hence the base for (O1).
> Status: **OPEN and *used as an axiom-shaped hypothesis* here.** In the repo,
> `CoarseModuliSpace` (`Core/DivisorRule.lean` L90) is a *minimal universal property* structure
> and `CoarseModuliSpaceULift` is only ever an **input** (e.g.
> `weierstrassOpenUpgradedRuleNoInput_moduli_morphism`, `OpenKltMinLocus.moduli_morphism`); no
> instance is constructed for the Weierstrass class.

> **(O5) Shioda's theory: Mordell–Weil lattices and the Shioda–Tate formula for the actual
> Picard group.** $\rho(X)=2+\sum_v (m_v-1)+\operatorname{rank}MW(X/B)$ and the Mordell–Weil
> lattice $MW(X/B)$ as an effective lattice, with $\operatorname{Pic}(X_{f,g})\to\ZZ^2$ surjective
> in the generic $MW=0$ regime (or the rank $2+r$ Shioda–Tate extension in special regimes).
> Status: **OPEN.** The repo has a *model* (`weierstrassShiodaTatePairing` of rank $2+r$ with the
> extra classes *declared* orthogonal to $F$ and $H^2$), not the theorem.

> **(O6) Hodge numbers of $X_{f,g}$.** $h^{1,1}$, $h^{2,1}$, the Hodge diamond.
> Status: **NOT CLAIMED ANYWHERE.** `WallCY3Intersection.lean` states the CY intersection
> contract and the Riemann–Roch identity on the numerical lattice, and *explicitly* disclaims the
> Hodge diamond; $R^1\pi_*$, $H^q$ ($q>0$) and the Leray spectral sequence are open per
> `docs/FutureWork.md`.

### 1.7 「$\PP^2$ 上 Weierstrass 模型模空间」的**精确形状**：我们什么时候能写、什么时候不能

题面问的「moduli of Weierstrass models over $\PP^2$」的标准写法是
$$
\mathcal W\;=\;\bigl(V\setminus\{\Delta=0\}\bigr)\big/\!\bigl(\mathbb G_m\times\mathrm{Aut}(\PP^2)\bigr),
\qquad V=H^0(\PP^2,\OO(12))\oplus H^0(\PP^2,\OO(18)),
$$
其中 $\mathbb G_m$ 按权 $(4,6)$ 作用：$(f,g)\mapsto(u^4f,u^6g)$，$u\in k^\times$ 是 Weierstrass 标度 $(x,y)\mapsto(u^2x,u^3y)$ 的残数；$\mathrm{Aut}(\PP^2)=\mathrm{PGL}_3$ 按底坐标变换作用；$\Delta$ 在 $(4,6)$-权下权重 $12$（$3\cdot4=2\cdot6=12$），故 $\{\Delta=0\}$ 是良定义的闭子集；商原则上落在加权射影空间
$\PP\bigl(4^{91},6^{190}\bigr)$ 的开部（$f$ 的每个系数权 $4$、$g$ 的每个系数权 $6$，共 $91+190=281$ 个坐标），再模 $\mathrm{PGL}_3$ 掉 $8$ 维。**顺带一条一致性核对**：权 $(4,6)$ 的 $\mathbb G_m$-作用核为 $\mu_{\gcd(4,6)}=\mu_2$（$u^4=u^6=1\iff u^2=1$），这正好是 `weierstrass_stabilizer_generic` 说的一般纤维稳定子；$j=1728$（$g=0$）与 $j=0$（$f=0$）处核分别放大成 $\mu_4$ 与 $\mu_6$——所以 $\PP(4^{91},6^{190})$ 的一般点有 $\mu_2$-惯性、退化点有 $\mu_4$/$\mu_6$-惯性，与曲线层的 $\{2,4,6\}$ 一致。

**这是「预期形状」，不是已证定理。** 仓库在这条线上的**已证部分**只有三条：
1. 每个 $H^0$ 块的 `Module.finrank`（§1.3 的 91／190／703／281）；
2. $\mathbb G_m$-变换律 $\Delta(u^4f,u^6g)=u^{12}\Delta(f,g)$（`wDisc_scale`）、$j$ 不变（`weierstrassJ_scale`）、$\Delta$ 的加权齐次性（`weierstrassDiscriminant_isWeightedHomogeneous_of_eq`）；
3. 系数对上的深度分层（§1.4）。
**没有**：作用本身作为群作用是 Lean 术语（`MulAction`/`AddAction`）下的对象、加权射影空间、$\mathrm{PGL}_3$-商、以及最关键的
$$\text{「两个 Weierstrass 模型同构}\iff(f,g)\text{ 与 }(f',g')\text{ 在同一 }\mathbb G_m\times\mathrm{Aut}(\PP^2)\text{ 轨道内」}$$
这条**本身就是一个 Torelli 型陈述**（$g=1$ 层它就是 `weierstrassJ_eq_iff_isomorphic` 的 $\mathbb P^1$-版；三维层它未知且未陈述）。因此 $\mathcal W$ 的写法是**预期**，本文不当已证结论用（§4.1 第 6 条另记 $\PP\bigl(4^{91},6^{190}\bigr)$ 里权的事：$V\setminus\{0\}$ 的 $\mathbb G_m$-商要求所有坐标同号权，这里权为正故商是良定的；但「$\Delta\ne0$ 的开部」与「$\mathrm{PGL}_3$ 稳定性」的 GIT 条件是两回事，不能混）。

### 1.8 对任务书前提的两处更正（诚实：实查结果）

1. **「PR #61/#62 的『$\ZZ^2$ 格上的 Zariski 分解』」查无此物。** PR #62 是 `Ports/Adjunction.lean`、`Ports/Intersection.lean`、`Ports/Kodaira.lean` 的 `AxiomMath/MMP` 移植（真 Zariski 层上同调上的 $\mathbb P^n$ Kodaira 消失与 Serre 对偶），与「格上的 Zariski 分解」无关（`README.md` L40）。仓库里与「数值 Zariski 分解」最接近的是 PR #94 的 `weierstrassCurvePairing`／`weierstrass_nef_iff`／`weierstrass_ample_cone_iff`／`weierstrass_hslice_hodge_index` 与单模性 `weierstrassCurvePairing_det`，而「数值类唯一」正是 `residual4_normal_form`（§1.5，**任务书猜对了**）。
2. **任务书列的 Kodaira 端口名字有两条不准**：`toKodairaFiber : Kodaira → KodairaFiber` 存在（`Ports/Gln/Kodaira/FiberBridge.lean` L74，含 `ordDelta_toKodairaFiber_*`、`depth_*` 的 `rfl` 对应）；但（i）**`EllipticCurveDescription` 全仓 0 命中**；（ii）**没有 `WeakMinimal`／`StrongMinimal`** 这种名字——端口用的是 Mathlib 的 `WeierstrassCurve.IsMinimal`（`Mathlib/AlgebraicGeometry/EllipticCurve/Reduction.lean` L276，另有 `HasGoodReduction`／`HasMultiplicativeReduction`／`HasAdditiveReduction`／`HasSplitMultiplicativeReduction`）与 `TateKodairaType.lean` 的 `not_depth_of_isMinimal : [W.IsMinimal R] → ¬ Depth π (W.integralModel R) 12`（极小性 ⟺ 深度 12 不发生，正是 $(4,6)$ 非极小判据的对偶形）。`Codim1` 在仓库只以 `TensorGeometry/ATGFiveGaps.lean` 的 `tangentIIstarCodim1*`（价格输入）出现，与 Kodaira 端口无关。

---

## ② 仓库里有什么 / 缺什么（逐条，带名字）

### 2.1 有（已审计、zero sorry、standard axioms only）

| # | 对象 | 文件（HEAD `f5f6f02`） | 代表声明 | 它到底证了什么 |
|---|---|---|---|---|
| 1 | 去标记（抽象核心） | `StringTheory/WeierstrassDemarkingCore.lean` | `weierstrass_cy3_demarking_core`、`demarkingCore_bijective_of_comp`、`DemarkingCore`（22 条 `Prop`） | $\sigma'=\sigma$、$\pi'=\alpha\circ\pi$（$\alpha$ 双射）；`hπ_surj`、`hrigid`、`hF'_curve` 内部导出 |
| 2 | 去标记（泛化／del Pezzo 参数化） | `WeierstrassDemarkingGen.lean` | `weierstrass_gen_demarking`、`DemarkingGen`、`DelPezzoFamily.minCurveDeg`／`minPolB`／`allFamilies`（10 类） | 底曲线最小度 $m_0$ 参数化：$(b-1)m_0\ge2$，$\PP^2$ 需 $m_0=3\Rightarrow b\ge2$ |
| 3 | 去标记（$\ZZ^2$ 格，三条残余） | `WeierstrassCY3DemarkingResidual4.lean`、`…Residual5.lean` | §1.1 表内全部 | 四条数值 `Prop` 变定理；`residual4_normal_form`；三条残余 `hdeg`／`hsec'`／`hsecond` 各自独立（`residual4_*_independent`） |
| 4 | $g=1$ 的粗模 | `WeierstrassModuliAndHigherDim.lean` | `weierstrassJ_eq_iff_isomorphic`、`weierstrassJ_surjective`、`weierstrass_stabilizer_*` | §1.2；另有 `weierstrass_dc_ample_all_dim`、`birkar_jet_obstruction_all_dim`、`non_one_b_jet_rank_comparison` |
| 5 | §3.3 准有限性的代数／维数核心 | `WeierstrassQuasiFinite.lean` | §1.3 表与 §1.5 前两行 | 维数 91／190／703／281、`b_eq_inter_sigma_sub`、`reconstruction_criterion_quasifinite`、单射纤维 |
| 6 | 重构与 $f=0$ 二对一 | `WeierstrassReconstructibility.lean` | `weierstrassBound_reconstruction_iff`、`weierstrassBound_reconstructs`、$f=0$ 纤维 `ncard=2`、`weierstrassDecoupled_reconstruction_fails` | 数值模型上的判据实例；解耦极化反例；$\mathbb Z/3$、$\mathbb Z/8$ 反例示 `IsDomain`／$27\ne0$ 必要 |
| 7 | $\ZZ^2$ 数值格与三重交 | `WeierstrassSnapperNS.lean` | `weierstrassSnapperTriple`、`weierstrassCurvePairing`、`weierstrass_nef_iff`、`weierstrass_hslice_hodge_index`、`weierstrassShiodaTatePairing`、`numericalPairingN1`／`_proj` | $\sigma^3=9,\sigma^2H=-3,\sigma H^2=1,H^3=0$；单模；nef／ample 锥；秩 $2+r$ 的**格模型** |
| 8 | $\ZZ^2$ 强制唯一 | `WeierstrassResidual3Minimality.lean` | `snapper_forced_fibre_eq`、`snapper_forced_kB_and_sig_eq`、`snapper_shiodaTate_forced_base_fibre`、`snapper_non_one_b_polar_ne_one` | 数值块 + nef ⇒ 数值类被强制 |
| 9 | Kodaira 系数分层 | `Rules/WeierstrassKodairaStrata.lean` | §1.4 全部 | 深度轨迹闭、`depthBaseOpens` 开且基变不变、七个短形式层局部闭／不交／穷竭、`uslc` 链 |
| 10 | Kodaira 词汇与 Tate 算法 | `Ports/Gln/Kodaira/*`（12 文件）、`Ports/Kodaira.lean` | `Kodaira`（`components`／`depth`）、`toKodairaFiber`、`Tate`、`tate_exists`、`ordDelta_toKodairaFiber_*`、`not_depth_of_isMinimal` | 词汇 + Tate 算法存在性／指标；`ℙ^n` 的 Kodaira 消失与 Serre 对偶（真 Zariski 层上同调） |
| 11 | Pic 与 $h^0$ | `WeierstrassLineBundles.lean`、`WeierstrassPushforwardIso.lean` | `weierstrassPicHom : ℤ² →+ Pic(X)`、`weierstrassPicHom_injective`、`weierstrassPushforwardIso`、`weierstrassH0_eq_one` | $\ZZ^2\hookrightarrow^{+}\mathrm{Pic}(X_{f,g})$；$\pi_*\OO_X(d\sigma+nH)$ 的真层同构；$h^0(X,\OO_X(d\sigma))=1$ |
| 12 | del Pezzo 格计数 | `DelPezzoLatticeCounts.lean` | `minusOneFinset`／`rootFinset`、`card_minusOneFinset_table`（$E(r)=0,1,3,6,10,16,27,56,240$）、`anticanonicalDeg_eq_nine_sub_index` | 与 `DelPezzoFamily.anticanonicalDeg = 9 - r` 对齐的**数值数据** |
| 13 | 标量判别式逆向 | `ScalarDiscConverse*.lean` | `ScalarDiscBoundaryAt`、`cBBaseDerivationInput_of_cBFunctionField`、`scalarDiscBoundaryAt_of_cBFunctionField` | 固定标量 $\Delta_0$ 下 $(f,g)$ 纤维的有限／无限精确边界（十类 del Pezzo 全覆盖）；**不是**粗模上的几何 Torelli |

### 2.2 缺（缺到连「定理」都写不出来）

| # | 缺什么 | 现状（可核对处） |
|---|---|---|
| a | $H^3(X_{f,g})$、Hodge 滤过、周期域、Gauss–Manin、Griffiths 横截 | 全缺；`WallCY3Intersection.lean` 头注释明写**不声称** Hodge 菱形；`FutureWork.md` 把 Leray／$R^1\pi_*$／$q>0$ 的 $H^q$ 列为开放 |
| b | 粗模空间 $M_{\mathfrak F}$、$M_{\Xi'}$（Birkar Moduli Thm.1.14） | 只有 `Core.CoarseModuliSpace` 的极小泛性质结构与 `CoarseModuliSpaceULift` 的**假设**位置，从未实例化；$M_{1,1}$ 只有 $k$-点层的双射 |
| c | $\rho_{\mathfrak R}$ 的准有限性（finite Torelli） | 只有抽象 `reconstruction_criterion_quasifinite` 与单射纤维的引理 |
| d | $\mathrm{Pic}(X_{f,g})\to\ZZ^2$ 的**满射**（NS 有限生成／Shioda–Tate 公式） | `weierstrassPicHom_injective` 有，满射无；`FutureWork.md` 记为 T2-a/T3-a 缺口 |
| e | 三条残余 `Prop` 的一般 $(π',σ')$ 证明 | `hsec'`、`hsecond` 是假设；`hdeg` 的非曲线内容仍是假设（`residual4_hdeg_iff_nonCurveB` 只做等价改写） |
| f | $\mathrm{NS}(\mathrm{Bl}_r\PP^2)=I_{1,r}$ 的**几何**实例化；Shioda 的 Mordell–Weil 格 | del Pezzo 只是数值对齐（八个开放项逐条列在 `FutureWork.md` T1-f） |
| g | $I_n$／$I_n^*$（$n\ge1$）层、split／non-split 细分 | `kodaira_residual_subset` 精确归结为 `multProjLocus shortDelta 7 ∪ depthProjLocus 4 6` |
| h | 「`Tate π V T c` 且极小 ⟹ 纤维 = `toKodairaFiber T`」的几何桥 | `FutureWork.md` 首条明写：端口只有词汇与存在性／指标，**没有**分量计数与特殊纤维几何的桥 |
| i | 加权射影空间／$\mathrm{PGL}_3$-商／GIT 稳定 | 完全没有；连群作用都没在 Lean 里装 |
| j | 模函子、商栈、域上下降 | 完全没有（$M_{1,1}$ 也只在 $k$-点层、代数闭、$\operatorname{char}\ne2,3$） |
| k | 族层 `IsSlc`／`IsKlt`、Kollár Def–Thm 4.7 | 未接（与 T4 项 3 重叠） |
| l | Mathlib 侧的 Hodge／Torelli／Kodaira | 实查：`Mathlib\AlgebraicGeometry`、`Mathlib\NumberTheory\ModularForms`、`Mathlib\Geometry\Manifold` 三处对 `Torelli|period domain|Hodge|Shioda|Mordell` **全部 0 命中**；`rg -i Kodaira` 对**整个 Mathlib 0 命中**；`Mathlib\AlgebraicGeometry\EllipticCurve` 只有 `IsomOfJ`／`NormalForms`／`Reduction`／`VariableChange`／`LFunction`／`DivisionPolynomial`／`Affine`／`Jacobian`／`Projective` 九组，其中与本题最近的正是 `exists_variableChange_of_j_eq` 与 `Reduction.IsMinimal`（见 §1.2、§1.8） |
| m | Aglib 侧 | 无 Hodge／周期（`Ports/Kodaira.lean` 头注释自陈「a Hodge-theoretic development that neither Mathlib `v4.34.1` nor Aglib has」） |

---

## ③ 证明要点 / 归约（编号）

以下 S1–S5 是**已形式化证明的骨架复述**（本文不重证，只把链条写清以便复核与写正文）；S6、S7 是**尚未存在**的路线，标明断点。**S3 后半与 S7 是本次的散文分析，不是 Lean 命题。**

### S1. 去标记（`residual4_demarking`）的四步

用 `Residual4` 的记号。**注意 `hsecond ⟹ σ' ⊆ σ` 是入口**（`residual4_hsecond_subset`，经 `residual4_hsecond_iff_subset`）：若 $\sigma'\ne\sigma$，在 $r=2$（或任意 $r\ge1$，`hsecond` 是 $\exists$-量词）处取 $E\sim r\sigma_d$ 含 $\sigma'$；$h^0(r\sigma)=1$（`weierstrassH0_eq_one`）使 $|r\sigma|$ 唯一于是 $E=r\sigma_d$，支集条件给 $\sigma'\subseteq\sigma$。这一步是全链里**唯一真正用到 $h^0$ 的地方**。

1. **纤维相容（`residual5_hdeg_iff_fibre_compat`）**：(hdeg) 与
   $\forall x,y\in X:\ \pi'(x)=\pi'(y)\Rightarrow\pi(x)=\pi(y)$
   **等价**。理由：在 $\ZZ^2$ 上 (hdeg) 的度结论 $3\le I(k_B,F')=I((0,3),(1,0))=0$ 被 `residual4I_kB_fibre` 与 `snapper_numeric_block_not_three_le` 反驳，所以 (hdeg) 逐字就是「$\pi(\pi'^{-1}\{b'\})$ 是单点」（`residual4_hdeg_iff_nonCurveB`）；单点 ⇒ 两个 $\pi'$-等值点有同一 $\pi$ 值。
2. **$\sigma'=\sigma$（`residual4_sigma_eq_of_subset`）**：已有 $\sigma'\subseteq\sigma$。反向：取 $x=\sigma(p)\in\sigma$；由 `hsec'.1`（$\pi'(\sigma')=B'$）有 $y\in\sigma'$ 使 $\pi'y=\pi'x$；由纤维相容 $\pi y=\pi x$；而 $\pi\circ\sigma=\mathrm{id}$（`residual5_pi_sigma`）给 $\pi(\sigma p)=p$，且 $y\in\sigma'\subseteq\sigma$ 故 $y=\sigma(q)$，比较得 $p=q$，于是 $x=\sigma(p)=\sigma(q)=y\in\sigma'$。
3. **$\pi'$ 过 $\pi$ 分解（`residual4_pi_factor`）**：令 $\alpha(p):=\pi'(\sigma(p))$。对任意 $x$，由 `hsec'.1` 取 $y\in\sigma'$ 使 $\pi'y=\pi'x$；纤维相容给 $\pi y=\pi x$；$y\in\sigma'=\sigma$ 故 $y=\sigma(\pi x)$；于是 $\pi'x=\pi'y=\pi'(\sigma(\pi x))=\alpha(\pi x)$。
4. **$\alpha$ 双射**：满射——任给 $b'\in B'$，`hsec'.1` 取 $y\in\sigma'$ 使 $\pi'y=b'$，写 $y=\sigma(\pi y)$（第 2 步后 $\sigma'=\sigma$），则 $b'=\alpha(\pi y)$；单射——$\alpha(p)=\alpha(p')$ 即 $\pi'(\sigma p)=\pi'(\sigma p')$，纤维相容给 $\pi(\sigma p)=\pi(\sigma p')$ 即 $p=p'$。

把第 3、4 步合起来给 `residual4_pi_factor` 的结论，再与第 2 步装成 `residual4_demarking`；`residual5_demarking`／`residual6_demarking` 是等价包上的同一结论（`Residual6` 还把 `hsec'` 的单射半边变成定理 `residual6_InjOn_of_fibre_compat`：单射性是 `hdeg` + `π` 在自身截面上单射的推论）。

**断点（诚实）**：$\sigma'\subseteq\sigma$ 这一入口来自 `hsecond`，这就是 `residual5_hsecond_iff_subset` 的假定内容；对**真几何**的 $(π',σ')$（不是 `Div = ℕ` 的线性等价模型）它仍是假设。同理 `hsec'` 的满射性是假设。这就是「三条残余 `Prop` 各自独立、删不掉」的内容（`residual4_hdeg_independent`、`residual4_hsec'_independent`、`residual4_hsecond_independent`，PR #95/#109/#116）。

### S2. $M_{1,1}(k)\cong\AA^1_j(k)$（`weierstrassJ_eq_iff_isomorphic` 的推导）

1. **正向（同 $j$ ⇒ 同轨）**：$j(f_1,g_1)=j(f_2,g_2)$ 交叉相乘得
   $f_1^3g_2^2=f_2^3g_1^2$（除需 $\Delta_i\ne0$ 与 $4\cdot27\cdot1728\ne0$）。分支：
   * $f_1=0$：则 $g_1\ne0$、$f_2=0$，取 $u^6=g_2/g_1$（代数闭域保证 $n$ 次根，`exists_pow_root_algClosed`）；
   * $g_1=0$：同理取 $u^4=f_2/f_1$；
   * 一般情形：$\lambda:=(g_2/g_1)/(f_2/f_1)$ 满足 $\lambda^2=f_2/f_1$、$\lambda^3=g_2/g_1$；取 $u^2=\lambda$ 即 $u^4=f_2/f_1$、$u^6=g_2/g_1$。
2. **反向**：`weierstrassJ_scale`（$u^{12}$ 可约）。
3. **满射**：$\{(0,1),(1,0),(3j(1728-j),2j(1728-j)^2)\}$ 三段见证，第三段用
   $\Delta=108\cdot1728\cdot j^2\cdot(1728-j)^3$。
4. **稳定子**：$(u^4f,u^6g)=(f,g)$ 与 $f,g\ne0$ 给 $u^4=u^6=1\Rightarrow u^2=1$；$g=0\Rightarrow u^4=1$；$f=0\Rightarrow u^6=1$。

**这条为什么是真的 Torelli**：模不变量 $j$ 是 $(f,g)\mapsto$ （带标度商的）模空间的**完全**分类函数；$\AA^1_j$ 的 $k$-点层商被 $j$ 切开，三处退化点正是 $\mu_2,\mu_4,\mu_6$。反过来说，「同一个 $j$ 是否就同一个模点」在 $g\ge2$ 上没有对应物——这就是缺口。

### S3. 维数 91／190／703／281 能说什么、不能说什么

**能说（已证）**：
* `finrank_homogeneousSubmodule_p2`：用 `MvPolynomial.basisRestrictSupport` + 星条计数（`monomialDegreeEquivSym` 到 `Sym (Fin 3) d`）给 $\dim_k=\binom{d+2}{2}$。于是 $91,190,703$ 与 $281$。
* `weierstrass_linearMap_not_surjective`：任何 $k$-线性 $V\to H^0(36)$ 不满（`LinearMap.finrank_le_finrank_of_surjective` 对 $281<703$ 矛盾）。
* `weierstrass_linearMap_exists_not_injective`：零线性映射非单射（显式见证 $X_0^{12}$）。

**不能说**：非线性映射 $(f,g)\mapsto 4f^3+27g^2$ 的纤维有限性／准有限性。$281<703$ 只说明像不满；它既不排除该非线性映射的**有限非单射**纤维，也不给出任何纤维是有限集。

**本次的散文分析（未形式化，但把语境说清）**：
* 该映射是二次的，微分 $d\Phi_{(f,g)}(h,k)=12f^2h+54gk$（特征 $\ne2,3$ 时）。$f,g\ne0$ 时像包含 $12f^2H^0(12)\oplus 54gH^0(18)$，秩 $\le 91+190=281<703$，所以 $\Phi$ **处处不是淹没**；"generic injectivity"（即 $d\Phi$ 在一般点单射）在这套计数下**既未被证也不可能由计数推出**。
* 一个需要纠正的直觉（`paper-draft.md` L501 的「固定 $\Delta_0$ 后 $4f^3+27g^2=\Delta_0$ 是正维超曲面」）：$\Delta_0$ 是 $H^0(36)$ 里的**一个向量**，条件 $\Phi(f,g)=\Delta_0$ 是 $703$ 条方程（拟 $703$ 个标量条件）而非一条；粗数上 $703>281$ 意味着一般 $\Delta_0$ 根本不在像里，而像内的 $\Delta_0$ 的纤维预期是 $0$ 维的（前提是 $\Phi$ 在一般点单射，这未被证）。真正已证的只有三条弱得多的东西：固定 $f$ 时 $g\mapsto\Delta(f,g)$ 的纤维恰是 $\pm g$ 二者之一（至多二元、非单射）；$f=0$ 时 $\Delta=27g^2$ 二对一；$f\ne0$ 有显式碰撞 $\Delta=31$。**故「$(f,g)$ 由 $\Delta$ 有限恢复」在系数层未证亦未被反驳**——而这也不是 Birkar 的 Torelli 问题（见 S6 第 0 步）。

### S4. 系数分层 → 模参数空间的分层（能做多少、不能做多少）

1. **深度轨迹**（`depthProjSet`／`depthProjLocus`／`depthBaseClosed`）用多元 Hasse 导数实现 $\operatorname{ord}_b(F)\ge a\wedge\operatorname{ord}_b(G)\ge b$；`isClosed_depthProjLocus` 由零点集；`isClosed_depthBaseClosed` 用 $\PP^m_R\to\Spec R$ 的无条件真性（补集投为闭即开）；`depthBaseOpens_preimage_eq` 是**精确**基变律（对任意 $\varphi:R\to+*S$ 与齐次 $F,G$）；`depthBaseOpens_baseChange_closed` 是字面 A3 的闭包性。
2. **七层**：`kodairaII`…`kodairaIIstar` 各为局部闭（`isLocallyClosed_diff_closed`），两两不交（由 `disjoint_of_cut_F`／`disjoint_of_cut_G` 生成 21 条），`kodaira_exhaustion` 说它们与 `depthProjLocus F G 2 3` 一起穷竭 `depthProjLocus F G 1 1`；`kodaira_residual_subset` 把 $I_n/I_n^*$（$n\ge1$）与分裂细分的残余归结为 `multProjLocus (shortDelta F G) 7 ∪ depthProjLocus F G 4 6`。
3. **一个诚实修正**（`FutureWork.md` T1-e (iv)）：七个**闭**的「至少 $T$」envelope 的并不变大，`iUnion_depthBaseClosed_eq_one_one` 说它塌成 `depthBaseClosed 1 1`，故朴素交集恰是 $I_0\cup I_1$ 轨迹；$U_{slc}:=$`depthBaseOpens F G 2 3` 的**变大**来自三个浅的**局部闭**层（II／III／IV）。这条对「模空间分层」的读法很要紧：不是「闭层 + 开补」的两级分法。
4. **不能做的部分**：层是**系数对** $(F,G)\in\PP^m_R$ 的层。要做「三重同构类的分层」，需要 (i) 商 $\mathcal W$（§1.7），(ii) $\mathrm{PGL}_3$-稳定与 GIT，(iii) 「同构类 = 轨道」这条 Torelli 型陈述。三条都没有。

### S5. 数值唯一 `residual4_normal_form`（$\ZZ^2$ 上的代数推导）

$A=(1,6)=s+2k'$ 取两分量：$1=s_1+2k'_1$、$6=s_2+2k'_2$。由 $I(s,C)=1$（即 $s_1C_1+(s_2-3s_1)C_2=1$）与 $I(k',C)=0$，线性组合给出 $C_1+3C_2=1$（代码里正是 `linear_combination hsigF' + 2*hkBF''`）。配合 nef 的两个半平面 $0\le I(D_{nef},C)=C_1$、$0\le I(H,C)=C_2$，得 $C_2=0$（否则 $C_1+3C_2\ge3>1$）、进而 $C_1=1$。于是 $k'\cdot F=k'_1=0$（因为 $I(k',(1,0))=k'_1$），$k'=(0,q)$，$s=A-2k'=(1,6-2q)$。

**它的意义就是「数值 Torelli」**：候选纤维化/截面的数值类被强制成唯一形；再做 `residual4_hsigF` 等四条（`residual4_numeric_block`）与 `residual2`–`residual3` 的遗忘映射，才把 `Residual3` 的 $7$ 条 `Prop` 压到 $3$ 条。**断点**：$H\cdot F'\ge0$ 是额外输入（非 nef 分支有显式反例），且几何到数值的通道（$\mathrm{Pic}\to\ZZ^2$ 满射）仍缺。

### S6. 要走 finite Torelli（O1），还需要哪三件，各自断在哪

* **第 0 步（口径必须固定）**：Birkar 规则的**源**是 $(X,A)$、**目标**是 $((X,B_{\mathrm{bdry}}),D_c)$（原话「a rule retains the pair $(X,B)$ and replaces the polarisation class $A$ by an effective divisor $D_{\mathfrak R}$」，本地核对在 `paper-draft.md` L500–L501）。因此「$\rho_{\mathfrak R}$ 准有限」问的是**固定 $X$ 后有几个 $A$ 给同一个 $D_c$**，**不是**「几个 $(f,g)$ 给同一个 $\Delta$」。若把 $D_c$ 只写成 $(\pi,\sigma)$ 的函数而把 $A$ 当自由参数，则 $D_c$ 不随 $A$ 变，判据 `reconstruction_criterion` 必然失效（仓库里就有这个反例：`weierstrassDecoupled_reconstruction_fails`，解耦极化 $A=(2,10)$）。**去标记定理正是让 $(1,b)$-极化的 $A$ 与 $(\pi,\sigma)$ 绑定的那一步**：$A\sim\sigma+b\pi^*(-K_B)$ 且 $(\pi,\sigma)$ 由 $A$ 唯一（A1）。所以源类 $\mathfrak F^b_{\mathrm{ell}}$ 的「无标记」写法是良定义的。
* **第 1 件**：$b$ 的恢复（已证：$b=I(A,\sigma)-I(\sigma,\sigma)$，`b_eq_inter_sigma_sub`；同一 $A$ 只有唯一的 $b$）。断点：只有数值层，$I$ 是 $\ZZ^2$ 格配对。
* **第 2 件**：$M_{\mathfrak F}$、$M_{\Xi'}$ 的存在与 $\rho_{\mathfrak R}$ 的有限型（O4）。断点：只有假设。
* **第 3 件**：纤维有限性（几何层）。断点：Birkar §3.3 的 finite Torelli 判据要「粗空间有限型 + 纤维有限」；本仓对「几何纤维」只有系数层的三条弱事实（§1.3）与 $h^0$ 层的唯一性。

### S7. 三重 Torelli（O2/O3/O6）：为什么今天连「陈述」都写不出

要写「$X_{f,g}$ 的 Torelli」，至少需要以下四件，**每一件都没有**：

1. **$H^3(X,\mathbb C)$ 与其 Hodge 滤过**。对椭圆纤维化 $\pi:X\to B$（$B$ 曲面），Leray 谱序列给出（粗看）
   $H^3(X)\cong H^0(B,R^3\pi_*\mathbb C)\oplus H^1(B,R^2\pi_*\mathbb C)\oplus H^2(B,R^1\pi_*\mathbb C)$，
   其中 $R^1\pi_*\mathbb C$ 在 $\Delta$ 之外是秩 $2$ 局部系，绕 $\Delta$ 各分支带 $SL_2(\mathbb Z)$ 单值化（节点型幂单、加性型有限阶），奇异纤维的消失圈进入 $R^2\pi_*\mathbb C$ 的支集（纤维可约时该支集维数更大）。**缺**：$R^1\pi_*$/Leray（`FutureWork.md` 明确开放）、monodromy 表示、$H^2(B,\cdot)$ 的层上同调。
2. **Hodge 结构理论**：$F^\bullet H^3$、Griffiths 横截、Gauss–Manin 联络、Hodge 滤过的形变。**缺**（Mathlib／Aglib 均为 0，见 §2.2 l/m）。
3. **周期域与周期映射** $\mathcal D\to\Gamma\backslash\mathcal D$，以及（如果要 global Torelli）**局域 Torelli 到全局**的桥（K3 层靠强 Lefschetz + $H^2$ 格；三层没有对应物）。
4. **$H^2$ 格与 $H^{1,1}$ 计数**（NS、Lefschetz $(1,1)$、强 Lefschetz、Noether–Lefschetz）。**缺**：连 $h^{1,1},h^{2,1}$ 都未声称（`WallCY3Intersection.lean` 明写不声称 Hodge 菱形）。

**故本项能承诺的「三重层」命题只有两类**：(a) 去标记（纤维化结构刚性，A1/A2，已证）；(b) 数值类唯一（$\ZZ^2$ 格，E，已证）。**复结构层的 Torelli 在本文语境中是开放数学问题，不作任何断言。**

---

## ④ 障碍与诚实性

### 4.1 硬障碍（按「去掉谁能让定理落地」排序）

1. **$H^3$／Hodge／周期域全缺**（O2、O3、O6 全部因此不能陈述）。这是最硬的一条：不是「证明没写」，是**名词都没有**。
2. **粗模空间只作假设**（O4、O1）。`Core.CoarseModuliSpace` 是极小泛性质结构；`CoarseModuliSpaceULift` 在 `WeierstrassOpenSubfunctorA3.lean` 里只作输入（`weierstrassOpenUpgradedRuleNoInput_moduli_morphism`、`OpenKltMinLocus.moduli_morphism`），**从未实例化**。因此「$\rho_{\mathfrak R}$ 准有限」在 Lean 里没有对象可陈述。
3. **几何到数值的通道断**：$\mathrm{Pic}(X_{f,g})\to\ZZ^2$ 的满射（O5）与真 $(π',σ')$ 的数值类（`residual5_hA'_of_pic_retraction` 隔离的那条假设）未闭合，所以 `Residual4` 的三条残余 `Prop` 中两条（`hsec'`、`hsecond`）对一般 $(π',σ')$ 仍是假设。
4. **$H\cdot F'\ge0$ 是额外输入**：非 nef 分支有显式反例 `snapper_numeric_block_nef_free_witness`，`Residual4` 只覆盖 nef 纤维类那一支。
5. **两层格未统一**：$\ZZ^2$（`Residual4`）与 $\ZZ^3$（`Residual3`）的数值数据不同，`Residual4.toResidual3` 换的是数值数据不是几何。
6. **分层的对象不对**：层是系数对 $(F,G)$ 的层，不是三重同构类的层；$\mathcal W$（§1.7）的商、加权射影空间、GIT 稳定性、$\mathrm{PGL}_3$ 作用都没有；而且「模型同构 $\iff$ 同一轨道」这条**本身就是一个未证的 Torelli 型陈述**。
7. **Kodaira 侧的两条几何缺口**：$I_n/I_n^*$（$n\ge1$）与 split／non-split 不在七层里（`kodaira_residual_subset`）；「Tate 算法 ⟹ 纤维是该 Kodaira 型」的几何桥未建（gln 端口只数 good 纤维的分量）。
8. **Shioda–Tate／NS 有限生成**：仓库只有 $(2+r)$ 秩的**格模型**（额外类按定义与 $F,H^2$ 正交），$\rho=2+\sum(m_v-1)+\operatorname{rank}MW$ 与 $\mathrm{NS}(\mathrm{Bl}_r\PP^2)=I_{1,r}$ 都未证。
9. **del Pezzo 只有数值对齐**：`DelPezzoLatticeCounts` 与 `DelPezzoFamily.anticanonicalDeg=9-r` 的对接是数值数据层（同 Gram 矩阵 $I_{1,r}$、同秩、同反典范度），不是 $\mathrm{NS}$ 的几何实例化。
10. **over-claim 风险（最该防的语义坑）**：把「去标记」写成「三重 Torelli」、把「$M_{1,1}(k)\cong\AA^1_j(k)$」写成「族层 Torelli」、把「$\ZZ^2$ 格唯一」写成「$\mathrm{Pic}(X_{f,g})$ 唯一」。三处都必须分开（见 4.3）。

### 4.2 文献援引的诚实声明（**本次未联网，不编定理号**）

本文**只按标准名称**提到下列结果，不写定理号、不写页码，也不声称核过原文；本地语料里除 Mathlib／Aglib 源码外没有这些文献的文本。

| 需要的标准结果 | 需要它做什么 | 本地有没有 |
|---|---|---|
| 复 K3 曲面的 global Torelli（Voisin／Huybrechts，教材级；原始为 Piatetski-Shapiro–Shafarevich） | 作为「曲面层 Torelli 可证、三层不可证」的对照 | **无**（Mathlib／Aglib 无 Hodge） |
| 周期域、Griffiths 横截、Gauss–Manin（Griffiths／Deligne 系） | O2/O3 的语言 | **无** |
| 椭圆曲面的 Shioda 理论（Mordell–Weil 格、Shioda–Tate 公式） | O5 的对照；$g=1$ 层的 $j$-分类与「格结构」的区别 | **无**（只有 $\ZZ^{2+r}$ 格模型；Google `formal-papers` 语料里有单例（$I_{1,9}$ 格 + `shiodaMapS` + `trivialSubmoduleS`，三重族），但钉在 Lean `v4.37` + `PaperLib`/`TauCeti`，**不能移植**，只能作独立参照——见 `scout-notes.md` L2118–2168） |
| Kodaira 奇异纤维分类（Kodaira／Tate 算法） | 层的语义 | **部分有**：gln 端口的 Tate 算法（`Ports/Gln/Kodaira`）＋七个短形式层（`Rules/WeierstrassKodairaStrata`）；**缺**几何桥、$I_n/I_n^*$、split／non-split |
| Birkar Moduli Theorem 1.14（$M_{\mathrm{slc}}$ 存在） | O4 | **只有引用**（`refs.tex` 的 `BirkarModuli`，`paper30b` 里按 `\cite[Thm.~1.14]{Birkar2026}` 记；`docs-cleanup-notes.md` 记过这条引用要从 `BirkarModuli` 与 `Birkar2026` 分清） |
| 三重 Torelli 的现状（含题面提到的 Gross–Popescu–Wilson） | 说明「三层 Torelli 不是已知定理」 | **无本地副本**，故**不作引用、不核其内容**、不当本项依据；题面自己也已把那条疑问否掉（「GPW? no」）。我们只作一个安全断言：**三重 Torelli 在一般性上不是本文工具链可陈述的命题** |
| Birkar §3.3 Torelli 四级（global／generic／finite(quasi-finite)／infinitesimal/reconstructible） | 把「已证」与「开放」放进正确的层级 | **有**（本地核对：源文件 L1342–1385，摘要在 `paper-draft.md` L498–L501；`Core.reconstruction_criterion` 精确对应 `prop-reconstruction-criterion` 行 1401–1430） |

### 4.3 语义坑（写成清单，避免以后再犯错）

1. **去标记 ≠ Torelli**：A1 只比较固定 $X_{f,g}$ 上的两个候选纤维化；它的结论「标记是极化的函数」是**源类一侧的刚性**。若写成「$X_{f,g}$ 的 Torelli 定理」，就是错。
2. **$M_{1,1}$ ≠ 族层**：`weierstrassJ_eq_iff_isomorphic` 的分类对象是**对数** $(f,g)\in k^2$（曲线层），不是 $(f,g)$ 多项式对（族层）。曲线层的 $j$ 分类不能提升成「$\PP^2$ 上族由 $j$ 分类」。
3. **$281<703$ 的三种误读**：① 推「$\Delta$ 映射准有限」（不成立，见 S3）；② 推「$\Delta$ 线性映射不满」（对但不相关，$\Delta$ 是二次的）；③ 反推「纤维正维」（没依据，见 S3）。
4. **闭 envelope 塌缩**（S4 第 3 条）：不要写「七层的闭包之补比 $I_0\cup I_1$ 大」。
5. **`hdeg` 在 $\ZZ^2$ 上不是度量词**：它逐字等价于「像不是曲线」（`residual4_hdeg_iff_nonCurveB`），这与 `Residual3`（$\ZZ^3$）里的形状不同（后者度结论 $3\le I(k_B,F')$ 是**可满足**的）。混用两个格的 `hdeg` 会写出假命题。
6. **`weierstrassJ_eq_iff_isomorphic` 与 Mathlib 重叠**：Mathlib 的 `WeierstrassCurve.exists_variableChange_of_j_eq`（可分闭域，一般方程）更强；我们只多了「短形式 + $k^\times$-轨道精细形」。**不要申报成独立于 Mathlib 的分类定理**。
7. **「$H^0$」** 在 `WeierstrassQuasiFinite.lean` 里是 `MvPolynomial.homogeneousSubmodule` 的 `Module.finrank`，不是重证过的层上同调；`h⁰(X,\OO_X(d\sigma))=1` 才是真 `Sheaf.H`（PR #98）。两种口径都要写清。
8. **稳定子是群阶不是堆**：$\{2,4,6\}$ 是 $k^\times$ 里相应方程的解集阶数（$\mu_2,\mu_4,\mu_6$），不是「$M_{1,1}$ 是粗模空间」。
9. **`Residual4` 的 `q` 不是模参数**：$q$ 是数值类的 $k_{B'}$-系数，对角自模型取 $q=3$（`weierstrassCY3DemarkingResidual4Self`）；它不是模空间的坐标。

### 4.4 不该混进来的

* Kollár Def–Thm 4.7 与族层 `IsSlc`/`IsKlt`（T4 项 3 的领地）；
* 一致 $\delta_3$ 的构造性与 HMX ACC（T4 项 4）；
* $1/3444$ 的全局证书与全局 $\mathrm{lct}=1/3444$；
* 字面 A3 超出 `minOpens46` 的部分（需 MMP）；
* 一般 $C(B)$ 的 Mordell–Weil 有限生成（`LangNeronFull` 只闭合函数域导子**输入**，不含秩有界）。

---

## ⑤ 拟入 §7 的段落（中文 LaTeX，与 `paper30b/sec7.tex` 风格一致）

**落点建议**：`paper30b/sec7.tex`（编译 §9「边界、逆向与冻结支线」）。它应与 L48（`\textbf{准有限性与重构核对（已审计）}`后的第 (4) 条「Torelli 与模空间」）与 L95 末句（「仍未做：……Birkar Moduli Theorem~1.14／一般 $d$-重的粗模空间，以及超越／几何有限 Torelli」）接上；若作者坚持插在「优先级账本」（L83）之后亦可。下面这段可直接粘（`\ref{thm:C-model}` 与 `\ref{sec:demark}` 已在正文定义）。

```latex
\textbf{Torelli 与模空间：能证的是「纤维化结构刚性」，不是三重 Torelli。}去标记定理~\ref{thm:C-model} 的模空间读法是：在 $(1,b)$-极化类 $\mathfrak F^{b}_{\mathrm{ell}}$（$b\ge2$）上，遗忘标记 $(\pi,\sigma)$ 的映射在标记数据层是单射——$\sigma'=\sigma$、$\pi'=\alpha\circ\pi$ 唯一（\texttt{residual4\_\allowbreak{}demarking}、\texttt{residual4\_\allowbreak{}pi\_\allowbreak{}factor}、\texttt{residual4\_\allowbreak{}sigma\_\allowbreak{}ne\_\allowbreak{}impossible}），故「带标记」与「无标记」这两个类在此重合（这也正是 \S\ref{sec:demark} 的残余清单能压到 \texttt{hdeg}、\texttt{hsec'}、\texttt{hsecond} 三条的前提）；这只是\textbf{纤维化结构层}的 Torelli 型刚性，不是复结构层的 Torelli。$g=1$ 层有真正的 Torelli：\texttt{weierstrassJ\_\allowbreak{}eq\_\allowbreak{}iff\_\allowbreak{}isomorphic} 与 \texttt{weierstrassJ\_\allowbreak{}surjective} 给 $M_{1,1}(k)\cong\mathbb A^{1}_{j}(k)$（$k$ 代数闭、$\operatorname{char}k\ne 2,3$），$j$ 相同的短 Weierstrass 对恰在 $k^{\times}$-轨道 $(u^{4}f,u^{6}g)$ 内重合，稳定子分别为 $\mu_{2},\mu_{4},\mu_{6}$（\texttt{weierstrass\_\allowbreak{}stabilizer\_\allowbreak{}generic} 等）；此条与 Mathlib 的 \texttt{WeierstrassCurve.\allowbreak{}exists\_\allowbreak{}variableChange\_\allowbreak{}of\_\allowbreak{}j\_\allowbreak{}eq}（可分闭域、一般方程）重叠，本文只把它当作短形式与轨道形的核对。参数空间侧：$H^{0}(\mathcal O(12))\oplus H^{0}(\mathcal O(18))$ 的维数为 $91+190=281$，目标 $H^{0}(\mathcal O(36))$ 为 $703$（\texttt{weierstrass\_\allowbreak{}p2\_\allowbreak{}h0\_\allowbreak{}values}、\texttt{weierstrass\_\allowbreak{}param\_\allowbreak{}finrank\_\allowbreak{}281}），$281<703$ 只排除线性满射，且确实存在非单射线性映射（\texttt{weierstrass\_\allowbreak{}linearMap\_\allowbreak{}not\_\allowbreak{}surjective}、\texttt{weierstrass\_\allowbreak{}linearMap\_\allowbreak{}exists\_\allowbreak{}not\_\allowbreak{}injective}），故它不证非线性拟有限；在 $f=0$ 的切片上 $\Delta=27g^{2}$ 的纤维至多 $\pm g$ 两元且非单射，在 $f\ne0$ 上已有显式碰撞 $\Delta=31$（$(1,1)$ 与 $(-17,27)$）；交数恢复 $b=I(A,\sigma)-I(\sigma,\sigma)$（\texttt{b\_\allowbreak{}eq\_\allowbreak{}inter\_\allowbreak{}sigma\_\allowbreak{}sub}）与重构判据的准有限性改写（\texttt{reconstruction\_\allowbreak{}criterion\_\allowbreak{}quasifinite}）只是参数级与抽象级。在 $\ZZ^{2}$ Snapper--Kleiman 格上数值类被钉死：\texttt{residual4\_\allowbreak{}normal\_\allowbreak{}form} 给出 $F'=(1,0)$、$k_{B'}=(0,q)$、$\sigma'=(1,6-2q)$，配上 nef 锥（\texttt{weierstrass\_\allowbreak{}nef\_\allowbreak{}iff}）、$H$-切片 Hodge 指数（\texttt{weierstrass\_\allowbreak{}hslice\_\allowbreak{}hodge\_\allowbreak{}index}）与 $\ZZ^{2+r}$ 的 Shioda--Tate 格模型（\texttt{weierstrassShiodaTatePairing}）即为本项的全部数值内容；其诚实边界是 $H\cdot F'\ge 0$ 为额外输入（非 nef 分支有显式见证 \texttt{snapper\_\allowbreak{}numeric\_\allowbreak{}block\_\allowbreak{}nef\_\allowbreak{}free\_\allowbreak{}witness}），真 $(\pi',\sigma')$ 的数值类仍等 \texttt{weierstrassPicHom} 的满射。十个 Kodaira 类型的系数分层已落地（\texttt{depthBaseOpens} 为 Zariski 开并满足精确基变律 \texttt{depthBaseOpens\_\allowbreak{}preimage\_\allowbreak{}eq}，七个短形式层局部闭、两两不交并与 $(2,3)$-深度轨迹一起穷竭 $(1,1)$-深度轨迹），但它是\textbf{系数对} $(f,g)$ 的分层，不是三重同构类的分层。\textbf{仍未做（诚实）}：三重 $X_{f,g}$ 的 Torelli（需 $H^{3}$、Hodge 滤过与周期域；本文无 $R^{1}\pi_{*}$、无 Leray，连 $h^{1,1},h^{2,1}$ 都未声称）、粗模空间存在性（\cite[Thm.~1.14]{Birkar2026} 只作 \texttt{CoarseModuliSpaceULift} 假设而未实例化）、几何有限 Torelli 与 $\rho_{\mathfrak R}$ 的准有限性；Shioda 的 Mordell--Weil 格理论只有格模型，$\mathrm{NS}(\mathrm{Bl}_{r}\PP^{2})=I_{1,r}$ 也只有数值对齐。
```

**若作者按「编译后的 §7」理解落点**：编译 §7 是 `sec5.tex`（算术侧面），那里放 Torelli 段落不合逻辑；请改用上面的 `sec7.tex` 落点，或把同一段（可删去末三分之一的 $H^0$/维数句）作为「去标记的模空间读法」插到 `sec6.tex` 定理 `\ref{thm:C-model}` 的证明要点之后（编译 §8）。**只插一处，不要两处都放**，以免重复申报。

---

## ⑥ 形式化成本

| 目标 | 需要的新机制 | 估计（行 / 声明） | 值不值 |
|---|---|---|---|
| 把 `M_{1,1}` 的 $k$-点分类与 Mathlib 对齐（避免重复申报） | 直接引用 `WeierstrassCurve.exists_variableChange_of_j_eq`（可分闭），把短形式命题降成推论 | ~50 行 / 5–10 条 | **值**（纯诚实性收益） |
| 把 `weierstrassJ_*` 推到一般（非短形式）Weierstrass | 同上 | ~80 行 | 低（Mathlib 已有） |
| 加权射影空间 $\PP(4^{91},6^{190})$ 与 $\mathbb G_m$（权 $(4,6)$）作用 | 群作用 `MulAction` + 加权齐次坐标模型（Mathlib 无 `WeightedProjectiveSpace`） | ~300–600 行 / 30+ 条 | 中（只给出「预期形状」，不推任何 Torelli） |
| 「模型同构 $\iff$ 同一 $\mathbb G_m\times\mathrm{Aut}(\PP^2)$-轨道」 | $\mathrm{PGL}_3$ 作用 + 商 + **一条新的 Torelli 型定理**（$g=1$ 层已知，三层未知） | **不可估**（三层这条就是开放问题） | **不值／不可行** |
| $\mathrm{Pic}(X_{f,g})\to\ZZ^2$ 满射（O5） | $R^1\pi_*$、Leray、NS 有限生成 | 数百至数千行，且依赖 Mathlib 缺件 | **高**（打通 `Residual4` 三条残余的最短路径） |
| 三条残余 `Prop` 中 `hdeg` 的非曲线内容（几何层） | $\pi'$ 纤维维数的几何论证（现只有 `Div = ℕ` 模型的等价改写） | ~200–500 行 | 高 |
| `hsec'`、`hsecond` 对一般 $(π',σ')$ | 真 $\pi'$-截面与真线性系（现为 `Div = ℕ` 模型）；$h^0(r\sigma)=1$ 已有 | ~300–800 行 | 高（去标记从条件定理变无条件定理的关键） |
| $I_n/I_n^*$（$n\ge1$）层的闭合 | $\mathrm{GL}_2$-下降（变量变换量词）或 constructible 轨迹 | ~300–800 行 | 中（当前精确归结为 `multProjLocus shortDelta 7 ∪ depthProjLocus 4 6`） |
| split / non-split 细分 | 「是平方」的 finite-étale／constructible 语言（不是 Zariski 闭） | ~200–400 行 | 中 |
| 「Tate 算法 ⟹ 纤维 = `toKodairaFiber T`」的几何桥 | 特殊纤维的分量计数（$\tilde E_8$ 等）；gln 端口只数 good 纤维分量 | ~1000+ 行 | 中 |
| $\mathrm{NS}(\mathrm{Bl}_r\PP^2)=I_{1,r}$ 的几何实例化 | 曲面相交／Pic 理论 | **不可行**（Mathlib 无） | 不值 |
| Shioda–Tate 公式 $\rho=2+\sum(m_v-1)+\operatorname{rank}MW$ | Mordell–Weil 群、纤维分量、相交格 | 不可估 | **开放数学** |
| $H^3(X_{f,g})$、Hodge 滤过、周期域、周期映射 | 全部 | 不可估 | **开放数学**（O2/O3/O6） |
| 粗模空间 $M_{\mathrm{slc}}$（Birkar Thm 1.14） | 模函子、有限型、分离性、properness | 不可估 | **外部定理** |

**本项交付的形态**：只写 `t4-proofs/05-torelli-moduli.md` 这一份散文件；**未**新增／修改任何 Lean 文件，故本仓库的 `Audit.lean` 登记与 `gate.sh`（`467` 文件 / `3227` 条审计、`114` 无公理、`3113` 只用标准公理，见 `main.tex` 摘要）**不需要更新**。若后续按上表落地新模块，须按仓库惯例在 `Audit.lean` 登记代表短名并过 `gate.sh`。

---

## 附：本次核对过的关键事实（供复核）

1. **HEAD**：`I:\birkar-local` → `f5f6f0269785cce36d8bd22dfca0024b81297f27`（PR #116）；任务书的 `fde0fdd9f6b7` 不在 `git log` 里。
2. **`weierstrass_cy3_demarking_core`**（`WeierstrassDemarkingCore.lean` L416）结论逐字：`C.σ' = C.σ ∧ ∃ α : B ≃ B', C.π' = (α : B → B') ∘ C.π`；同文件 `demarkingCore_bijective_of_comp`（L223）、`demarkingInput_sigma_ne_impossible`。
3. **`residual4_demarking`／`residual4_pi_factor`／`residual4_sigma_eq_of_subset`／`residual4_sigma_ne_impossible`／`residual4_hsecond_subset`** 在 `WeierstrassCY3DemarkingResidual5.lean`（PR #116）；`residual4_normal_form`、`residual4_hdeg_iff_nonCurveB`、`snapper_numeric_block_not_three_le`、`snapper_numeric_block_nef_free_witness`、`WeierstrassCY3DemarkingResidual4`（3 数据 + 3 `Prop`）在 `WeierstrassCY3DemarkingResidual4.lean`（PR #109）。
4. **`weierstrassJ_eq_iff_isomorphic`／`weierstrassJ_surjective`／`weierstrass_stabilizer_*`／`wDisc_scale`／`weierstrassJ_scale`** 在 `WeierstrassModuliAndHigherDim.lean`（PR #95）；文件头注释自陈「not Birkar's general Moduli Theorem 1.14 / coarse moduli scheme existence …, nor transcendental Hodge-theoretic Torelli」。
5. **`weierstrass_p2_h0_values`（91/190/703）／`weierstrass_param_finrank_281`／`weierstrass_linearMap_not_surjective`／`weierstrass_linearMap_exists_not_injective`／`b_eq_inter_sigma_sub`／`reconstruction_criterion_quasifinite`／`injective_fibres_quasifinite`／`weierstrassDiscriminant_fixed_f_eq_iff`／`weierstrassDiscriminant_fixed_f_fibre_properties`／`weierstrassDiscriminant_fNeZero_not_injective`** 在 `WeierstrassQuasiFinite.lean`（PR #63）。
6. **`weierstrassSnapperTriple`／`weierstrassCurvePairing`（Gram `[[1,-3],[0,1]]`, det 1）／`weierstrass_nef_iff`／`weierstrass_ample_cone_iff`／`weierstrass_hslice_hodge_index`／`weierstrassShiodaTatePairing`（秩 $2+r$）／`numericalPairingN1_proj`** 在 `WeierstrassSnapperNS.lean`（PR #94）；文件头「honest boundaries」自陈 $\mathrm{Pic}(X_{f,g})\to\ZZ^2$ 与 Leray 未构造。
7. **`depthBaseOpens`（L181）／`depthBaseOpens_preimage_eq`（L364）／`minOpens46_eq_depthBaseOpens`（L516）／`kodairaII`–`kodairaIIstar`（L596–628）／`kodaira_exhaustion`（L818）／`kodaira_residual_subset`（L882）／`uslc`（L933）** 在 `Rules/WeierstrassKodairaStrata.lean`（PR #112）。
8. **`toKodairaFiber`（`Ports/Gln/Kodaira/FiberBridge.lean` L74）及其 9 条 `rfl` 对应**；`not_depth_of_isMinimal`（`TateKodairaType.lean` L132–133）用 Mathlib 的 `WeierstrassCurve.IsMinimal`。**全仓无 `EllipticCurveDescription`、无 `WeakMinimal`/`StrongMinimal`**（`rg` 0 命中）。
9. **Mathlib（`I:\ref-mathlib`）**：`Mathlib/AlgebraicGeometry/EllipticCurve/IsomOfJ.lean` L331 `exists_variableChange_of_j_eq`（可分闭域、一般 Weierstrass、`VariableChange`）；`Mathlib/AlgebraicGeometry/EllipticCurve/Reduction.lean` L276 `IsMinimal`、L325–366 `HasGoodReduction`/`HasMultiplicativeReduction`/`HasAdditiveReduction`/`HasSplitMultiplicativeReduction`。**对 `Torelli|period domain|Hodge|Shioda|Mordell` 在 `Mathlib\AlgebraicGeometry`、`NumberTheory\ModularForms`、`Geometry\Manifold` 三处 0 命中；对 `Kodaira` 在整个 Mathlib 0 命中。**
10. **Aglib**：`I:\birkar-local\.lake\packages\Aglib` 存在；`Ports/Kodaira.lean` 头注释自陈缺 Hodge 发展。
11. **论文侧**：`sec7.tex` L48 末句「(4) \textbf{Torelli 与模空间}——模底自同构下的几何有限 Torelli、粗模空间存在性及模底自同构拟有限性均未主张形式化」；L95 末句「\textbf{仍未做（诚实）}：……Birkar Moduli Theorem~1.14／一般 $d$-重的粗模空间，以及超越／几何有限 Torelli」；`sec7.tex` L48 首句即本文件 §1.3 的「$91,190,703$ / $281<703$ 只排除线性满射」核对段。
12. **`docs/FutureWork.md` Tier 4 账本**（L104–L111）：T4 已落地四条（$M_{1,1}$ 粗模双射与稳定子；`Residual3` 七字段极小性与 $\ZZ^2$ 强制唯一；`Residual4` 七→三；`Residual5` 几何字段），每条都写「**Still open (honest)**: Birkar Moduli Theorem 1.14 / coarse moduli for general $d$-folds, and transcendental / geometric finite Torelli」。
13. **Birkar §3.3 层级**：本地核对（源文件 L1287 小节、L1342–1385 Torelli 四级、L1350–1356 准有限性段、L1389–1399 reconstructible 定义、L1401–1430 `prop-reconstruction-criterion`），摘要在 `paper-draft.md` L498–L501；`Core/DivisorRule.lean` 的 `reconstruction_criterion` 与之逐条对应。
14. **`Core.CoarseModuliSpace`（`DivisorRule.lean` L90，极小泛性质结构）与两份 `CoarseModuliSpaceULift` 假设位置**（`Rules/WeierstrassOpenSubfunctorA3.lean` L1453–1484）：无任何实例化。
15. **`WallCY3Intersection.lean` 的「honest boundaries」**明写不声称 Hodge 菱形（$h^{p,q}$ 一律未声称）。


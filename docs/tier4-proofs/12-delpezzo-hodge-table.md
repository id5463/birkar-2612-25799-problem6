# 12 — 十个 del Pezzo 底上的 Weierstrass 椭圆 Calabi–Yau 三重 Hodge 数表（自然语言 + LaTeX，**非 Lean**）

> 条目：`id5463/birkar-2612-25799-problem6`，Tier-4 未做清单「Wall 契约的 Hodge 菱形」的**推广**：
> 把 `06-hodge-diamond.md` 里唯一算出的 $\mathbb P^2$ 那一行 $(h^{1,1},h^{2,1},e)=(2,272,-540)$
> 扩成 **10 个光滑 del Pezzo 底的整张表**，每个数字都手算给出并互相交叉核对。
>
> 证据等级（沿用 `06` 的记号）：
> **[R]** = 由本仓已证 Lean 陈述直接读出（给文件名与声明名）；
> **[D]** = 本文由 [R] 与已命名标准输入推导（含逐行可复核的算术）；
> **[H]** = 依赖本仓 / Mathlib 均未形式化的经典几何或 Hodge 理论（诚实假设）；
> **[G]** = 猜测 / 记忆中的文献值，未获支持（本文**不**据此下结论）。
>
> 读入来源：`I:\birkar-local`（HEAD `f5f6f02`，`BirkarProblem6/StringTheory/`）、
> `I:\birkar-paper-draft\`（`t4-proofs/06-hodge-diamond.md`、`t4-proofs/07-ns-blowup-delpezzo.md`、
> `delpezzo-notes.md`、`delpezzo-align-notes.md`、`scout-notes.md`、`paper30b/sec7.tex`）。
> **未**改任何 Lean 文件，**未**运行 `lake`/`lean`，**未**联网（`[G]` 类文献对照一律标未验证）。

---

## 0. 一句话结论

对每个光滑 del Pezzo 底 $B$（$L=-K_B$ 丰盈，$d:=K_B^2=L^2=9-r$，$r=$ `delPezzoDegreeIndex`
$=0$ 为 $\mathbb P^2$、$1$ 为 $\mathbb P^1\times\mathbb P^1$ 与 $\mathrm{Bl}_1$、$r$ 为 $\mathrm{Bl}_r$），
在 $X_{f,g}\to B$ 光滑的非空 Zariski 开集 $U$ 上（$\omega_X\cong\mathcal O_X$），菱形中间两行是

$$\boxed{\;h^{2,1}(X)=29d+11=272-29r,\qquad h^{1,1}(X)=1+\rho(B)=11-d=r+2,\qquad e(X)=2\bigl(h^{1,1}-h^{2,1}\bigr)=-60d\;}$$

即 $e$ 只依赖 $d$ 且**线性**：$e=-540,-480,-480,-420,-360,-300,-240,-180,-120,-60$；$h^{2,1}=272,243,243,214,185,156,127,98,69,40$。
`06` 的 $\mathbb P^2$ 行（$272,2,-540$）在本表第 1 行被**逐字重现**；$e=-60d$ 有**两条互不相干的路**
（判别式分层求 $e$；模空间计数求 $h^{2,1}$ 再加 $e=2(h^{1,1}-h^{2,1})$）逐底吻合 —— 这是本文的主自检。

**本文的唯一新发现（并且是关于 `06` 的一处修正）**：朴素的「固定底」计数
$h^{2,1}_{\rm fix}=h^0(L^4)+h^0(L^6)-\dim\operatorname{Aut}(B)-1=31d+1-\dim\operatorname{Aut}(B)$
**只在底刚性时正确**。$r\le 4$（$d\ge 5$）时 $\dim\operatorname{Aut}(B)=2d-10$ 恰好把 $-60d$ 配平；
$r=5,6,7,8$（$d=4,3,2,1$）时朴素值**比真值少** $10-2d=2,4,6,8$，而 $10-2d$ 正是 $d$ 次 del Pezzo 曲面
**模空间的维数**（即底本身在形变、吹胀中心在移动）。因为 $\dim\operatorname{Aut}\ge 0$ 不可能再降，
这个差额**只能**来自底形变；补上后两条路全部闭合（§4）。表的主体列因此给 $h^{2,1}=29d+11$，
同时并列 $h^{2,1}_{\rm fix}$ 与差额 $h^1(T_B)$，不隐藏。

---

## 1. 数据与约定（`DelPezzoFamily` 到底encode了什么）

### 1.1 十个族与度数索引

`StringTheory/DelPezzoLatticeCounts.lean`（PR #114）的 `delPezzoDegreeIndex : DelPezzoFamily → ℕ`
与 `anticanonicalDeg_eq_nine_sub_index`（`F.anticanonicalDeg = 9 - index F`，`cases F <;> decide`）
给出十行：

| `DelPezzoFamily` | `.P2` | `.P1xP1` | `.Bl1` | `.Bl2` | `.Bl3` | `.Bl4` | `.Bl5` | `.Bl6` | `.Bl7` | `.Bl8` |
|---|---|---|---|---|---|---|---|---|---|---|
| `delPezzoDegreeIndex` $=r$ | $0$ | $1$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ | $8$ |
| `anticanonicalDeg` $=d=K_B^2$ | $9$ | $8$ | $8$ | $7$ | $6$ | $5$ | $4$ | $3$ | $2$ | $1$ |

### 1.2 $\mathbb P^1\times\mathbb P^1$ 与 $\mathrm{Bl}_1$ 怎么区分（两者 $d=8$、索引 $1$）

代码给它们**同一个** `delPezzoDegreeIndex = 1` 与**同一个** `anticanonicalDeg = 8`
（`delPezzo_lattice_degree_eight` 把这两件事连同 `dpForm 1 (dpAntiK 1) (dpAntiK 1) = 8` 写成一条合取），
并且在模块 docstring 里**明写**该索引只是**度数索引**，不代表 $\mathbb P^1\times\mathbb P^1$ 有 $\mathbb I_{1,1}$ 型
Picard 格：

* `gram_delPezzoLattice`：$\mathbb I_{1,r}$（基 $H_r,E_{r,1..r}$）Gram 矩阵是**奇**幺模格
  $\mathrm{diag}(1,-1,\dots,-1)$，秩 $1+r$ —— 这是 $\mathrm{Bl}_r\mathbb P^2$ 的 $\operatorname{NS}$ 型（[H] 几何实例化）；
* $\mathbb P^1\times\mathbb P^1$：`P1xP1Scheme` 的 $\mathcal O(a,b)$ 满足 $\mathcal O(a,b)\cdot\mathcal O(c,d)=ad+bc$，
  故 $L=\mathcal O(2,2)$ 给 $L^2 = 2\cdot2+2\cdot2=8$，其 Picard 格是**偶双曲平面** $\begin{pmatrix}0&1\\1&0\end{pmatrix}$
  （`ScalarDiscConverseDelPezzo.lean` 的 `p1xP1_anticanonical_self_intersection` 证 $2\cdot2+2\cdot2=8$），
  **不是** $\mathrm{diag}(1,-1)$。秩都是 $2$，格不同，但 Hodge 数只看得见秩。

**结论（对本文的用处）**：两者 $d=8$、$\rho(B)=2$、$\dim\operatorname{Aut}(B)=6$，故 Hodge 数**逐项相同**
$(h^{1,1},h^{2,1},e)=(3,243,-480)$；区别只在 $\operatorname{NS}$ 的格型，本文的 Hodge 表看不见它。

### 1.3 $\rho(B)=\operatorname{rank}\operatorname{NS}(B)$（[H] 几何输入）

$\rho(\mathbb P^2)=1$，$\rho(\mathbb P^1\times\mathbb P^1)=2$，$\rho(\mathrm{Bl}_r\mathbb P^2)=r+1$。
$\mathrm{Bl}_r$ 一侧的独立支持见 `t4-proofs/07-ns-blowup-delpezzo.md`（$\operatorname{Pic}(S)=\mathbb Z H\oplus\bigoplus_{i\le r}\mathbb Z E_i$
秩 $1+r$，以及 Lefschetz $(1,1)$ 路线给 $h^{1,1}(S)=1+r$）。统一写法：

$$\rho(B)=1+r=10-d .$$

---

## 2. 表（一行一个 base）

### 2.1 主表

$N_f:=h^0(L^4)$，$N_g:=h^0(L^6)$，$\mathrm{aut}:=\dim\operatorname{Aut}(B)$，
$h^1_T:=\dim H^1(T_B)=$ 该度数 del Pezzo 模空间维数，
$h^{2,1}_{\rm fix}:=N_f+N_g-\mathrm{aut}-1$（固定底 fiber 的参数计数），
$h^{2,1}:=h^{2,1}_{\rm fix}+h^1_T$（真值，含底形变）。

| base | $r$ | $d=K_B^2$ | $N_f=h^0(L^4)$ | $N_g=h^0(L^6)$ | $\mathrm{aut}$ | $h^1_T$ | $h^{2,1}_{\rm fix}$ | $h^{2,1}$ | $\rho(B)$ | $h^{1,1}$ | $e$ |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $\mathbb P^2$ | 0 | 9 | **91** | **190** | **8** | 0 | 272 | **272** | 1 | **2** | **−540** |
| $\mathbb P^1\times\mathbb P^1$ | 1 | 8 | 81 | 169 | 6 | 0 | 243 | **243** | 2 | 3 | −480 |
| $\mathrm{Bl}_1$ | 1 | 8 | 81 | 169 | 6 | 0 | 243 | **243** | 2 | 3 | −480 |
| $\mathrm{Bl}_2$ | 2 | 7 | 71 | 148 | 4 | 0 | 214 | **214** | 3 | 4 | −420 |
| $\mathrm{Bl}_3$ | 3 | 6 | 61 | 127 | 2 | 0 | 185 | **185** | 4 | 5 | −360 |
| $\mathrm{Bl}_4$ | 4 | 5 | 51 | 106 | 0 | 0 | 156 | **156** | 5 | 6 | −300 |
| $\mathrm{Bl}_5$ | 5 | 4 | 41 | 85 | 0 | **2** | 125 | **127** | 6 | 7 | −240 |
| $\mathrm{Bl}_6$ | 6 | 3 | 31 | 64 | 0 | **4** | 94 | **98** | 7 | 8 | −180 |
| $\mathrm{Bl}_7$ | 7 | 2 | 21 | 43 | 0 | **6** | 63 | **69** | 8 | 9 | −120 |
| $\mathrm{Bl}_8$ | 8 | 1 | 11 | 22 | 0 | **8** | 32 | **40** | 9 | 10 | −60 |

附带的 Betti 数（$b_2=h^{1,1}$，$b_3=2(1+h^{2,1})$，$e=b_0-b_1+b_2-b_3+b_4-b_5+b_6=2+2b_2-b_3$）：

| base | $\mathbb P^2$ | $\mathbb P^1\times\mathbb P^1$ | $\mathrm{Bl}_1$ | $\mathrm{Bl}_2$ | $\mathrm{Bl}_3$ | $\mathrm{Bl}_4$ | $\mathrm{Bl}_5$ | $\mathrm{Bl}_6$ | $\mathrm{Bl}_7$ | $\mathrm{Bl}_8$ |
|---|---|---|---|---|---|---|---|---|---|---|
| $b_2$ | 2 | 3 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| $b_3$ | 546 | 488 | 488 | 430 | 372 | 314 | 256 | 198 | 140 | 82 |
| $e$ | −540 | −480 | −480 | −420 | −360 | −300 | −240 | −180 | −120 | −60 |

$\mathbb P^2$ 行的 $b_3=546$、$e=-540$ 与 `06` §3.7 逐字一致 ✔。

### 2.2 闭式（全部手算验证过，$r=0,\dots,8$）

$$h^0(L^n)=1+\frac{d\,n(n+1)}{2},\qquad
N_f=1+10d=91-10r,\qquad N_g=1+21d=190-21r,$$
$$\dim\operatorname{Aut}(B)=\max(0,\,2d-10)=\max(0,\,8-2r),\qquad
h^1(T_B)=\max(0,\,10-2d)=\max(0,\,2r-8),$$
$$h^{2,1}_{\rm fix}=N_f+N_g-\mathrm{aut}-1=280-31r-\mathrm{aut}(r)
=\begin{cases}272-29r,& r\le 4,\\ 256-27r,& 5\le r\le 8,\end{cases}$$
$$\boxed{h^{2,1}=h^{2,1}_{\rm fix}+h^1(T_B)=29d+11=272-29r\quad(\text{对全部 }10\text{ 个 base 无条件闭式})}$$
$$h^{1,1}=1+\rho(B)=11-d=r+2,\qquad e=2(h^{1,1}-h^{2,1})=-60d=60(r-9).$$

> 题面给的闭式 $h^{2,1}=281-31r-\mathrm{aut}(r)-1$ 即 $280-31r-\mathrm{aut}(r)$，**作为固定底计数成立**
> （$r=1..8$ 与 $\mathbb P^1\times\mathbb P^1$ 全对；$\mathbb P^2$ 即 $r=0,\mathrm{aut}=8$ 给 $272$）；
> 但 $r\ge 5$ 时它**不是** $h^{2,1}$，见 §4(a) 的裁定。

---

## 3. 推导（编号步骤；标准输入逐条点名）

### 步骤 1（[D]）：$h^0(L^n)=1+d\,\frac{n(n+1)}{2}$ 与 $h^i=0\;(i\ge1)$

输入（经典，[H]）：**Kodaira 消灭**（曲面：$A$ 丰盈 $\Rightarrow H^i(B,K_B\otimes A)=0$，$i>0$）、
**曲面 Riemann–Roch** $\chi(\mathcal O_B(D))=\frac{D^2-D\cdot K_B}{2}+\chi(\mathcal O_B)$、
$\chi(\mathcal O_B)=1-q+p_g=1$（有理曲面）。

$L=-K_B$ 丰盈（del Pezzo 的定义），$L^n=K_B\otimes\bigl((n+1)(-K_B)\bigr)$ 且 $(n+1)L$ 丰盈，
故 $H^i(B,L^n)=0$（$i>0$，$n\ge 0$），$h^0(L^n)=\chi(L^n)$。取 $D=nL=-nK_B$：
$D^2=n^2d$，$D\cdot K_B=-nd$，于是

$$h^0(L^n)=\frac{n^2d+nd}{2}+1=1+\frac{d\,n(n+1)}{2}.$$

* $n=1$：$h^0(-K_B)=d+1$（$\mathbb P^2$：$10$；$\mathbb P^1\times\mathbb P^1$：$9$；$\mathrm{Bl}_8$：$2$，与
  「$1$ 次 del Pezzo 的 $|-K|$ 是一支椭圆铅笔」相符）；
* $n=4,6,12$：$N_f=1+10d$、$N_g=1+21d$、$h^0(L^{12})=1+78d$（$\mathbb P^2$：$91,190,703$）。

### 步骤 2（[D]+[R]）：$N_f,N_g$ 的**第二条独立算术**（本仓 `BlSection`／双齐次模型）

`ScalarDiscConverseDelPezzo.lean`（PR #81）给了两个线性系/多项式模型，直接把 $h^0$ 变成**数数**：

* `BlSection pts l F` $:=$ 「$F$ 为 $3l$ 次齐次平面形式，且在 $r$ 个中心各消失到阶 $\ge l$」
  （`blSectionSubmodule` 打包为子模，`blPullbackLinearMap_injective` 给单射）。
  $3l$ 次三元齐次式空间维数 $\binom{3l+2}{2}$；一点处阶 $\ge l$ 是 $\sum_{e=0}^{l-1}(e+1)=\frac{l(l+1)}2$ 条线性条件，
  $r$ 个中心（一般位置）共 $r\frac{l(l+1)}2$ 条，故**模型维数**
  $$\binom{3l+2}{2}-r\frac{l(l+1)}{2}=\frac{9l^2+9l+2-rl^2-rl}{2}=1+(9-r)\frac{l(l+1)}{2}\quad\checkmark$$
  与步骤 1 的 RR 公式**逐 $r\le8$、逐 $l\le12$ 恒等**（本文脚本验过 $9\times13=117$ 组）。
  $l=4$ 给 $91-10r$（$\binom{14}2=91$，每中心 $10$ 条）；$l=6$ 给 $190-21r$（$\binom{20}2=190$，每中心 $21$ 条）；
  $\mathrm{Bl}_8$：$91-80=11$、$190-168=22$ ✔。
* $\mathbb P^1\times\mathbb P^1$：`IsBihomogeneous` 给 $f$ 双次数 $(8,8)$、$g$ 双次数 $(12,12)$、$\Delta_0$ 双次数 $(24,24)$
  （`scalarDisc_p1xP1_cy3_boundary_iff_complex`），故 $N_f=(8+1)(8+1)=81$、$N_g=13^2=169$、
  $h^0(L^{12})=25^2=625$；与 $1+8\cdot\frac{n(n+1)}2$ 比较：$n=4$ 给 $81$、$n=6$ 给 $169$、$n=12$ 给 $625$ ✔。
* $\mathbb P^2$ 侧本仓另有 `blTwistH0_eq`（`BlrScheme.lean:456`）：`blTwistH0 k m = (3*m+2).choose 2`，
  $m=4,6,12$ 给 $91,190,703$ ✔。

> 注意条件独立的「一般位置」这一层是 [H]；模型维数的**恒等式**是 [D]（纯算术）。

### 步骤 3（[D]+[H]）：$\dim\operatorname{Aut}(B)=\max(0,2d-10)$ —— 三条互相独立的路线

**(3a) 切丛的 $\chi$（对全部十个 base 一致，最强的一条）。** 曲面切丛的 Hirzebruch–RR：
$$\chi(T_B)=2\chi(\mathcal O_B)+\tfrac12 c_1(T_B)\cdot(c_1(T_B)-K_B)-c_2(T_B),\qquad
c_1(T_B)=-K_B,\; c_2(T_B)=e(B)=12\chi(\mathcal O_B)-K_B^2 ,$$
代入 $\chi(\mathcal O_B)=1$ 得
$$\chi(T_B)=2-\tfrac12(2K_B^2)-12+K_B^2=2d-10 .$$
$h^2(T_B)=0$（$B$ 有理：$H^2(T)=H^0(\Omega^1\otimes K)$，从 $\mathbb P^2$ 出发用吹起的
$0\to T_{\mathrm{Bl}}\to\sigma^*T_{\mathbb P^2}\to i_*\mathcal O_E(1)^{\oplus?}\to0$ 归纳，
$H^2(T_{\mathbb P^2})=H^2(\mathcal O(1)^3)=0$、$H^1(\mathcal O_E(1))=0$；[H]），故
$$\dim\operatorname{Aut}(B)=h^0(T_B)=h^1(T_B)+\chi(T_B)=h^1(T_B)+2d-10 .$$
$h^1(T_B)\ge0$ 且 $h^1(T_B)=0$ 当 $d\ge5$（$d\ge5$ 的 del Pezzo 模空间是 $0$ 维：$\mathbb P^2$ 与 $\mathrm{Bl}_r$ ($r\le4$)
的唯一性，$\mathbb P^1\times\mathbb P^1$ 与 $\mathrm{Bl}_1$ 是两个离散点），得
$\dim\operatorname{Aut}(B)=2d-10=8,6,4,2,0$ 于 $d=9,8,7,6,5$ ✔ 与题面值**逐一吻合**。

**(3b) 环面 / Demazure 根（$r\le3$ 与 $\mathbb P^2$ 的独立算法）。** $\mathrm{Bl}_r\mathbb P^2$（$r\le3$）是**光滑全纯环面曲面**
（吹掉 $\mathbb P^2$ 的 $r$ 个环面不动点）。Demazure 定理（[H]）：
$\operatorname{Aut}_0(X_\Sigma)=T\rtimes U$，$\dim=T$ 的 $2$ 加 **Demazure 根数**（满足在恰好一条射线处取 $-1$、其余射线处 $\ge0$ 的
$m\in M$ 的个数）。逐例手算（射线取 $N=\mathbb Z^2$，$M$ 标准配对）：

* $\mathbb P^2$：射线 $(1,0),(0,1),(-1,-1)$，取值 $(a,b,-a-b)$，得 $6$ 根，$\dim=2+6=8$ ✔；
* $\mathrm{Bl}_1$：射线 $(1,0),(1,1),(0,1),(-1,-1)$，取值 $(a,a+b,b,-a-b)$，根为
  $(-1,1)$、$(1,-1)$、$(0,1)$、$(1,0)$ 共 $4$ 个，$\dim=2+4=6$ ✔；
* $\mathrm{Bl}_2$：射线 $(1,0),(1,1),(0,1),(-1,0),(-1,-1)$，取值 $(a,a+b,b,-a,-a-b)$，
  根为 $(0,1)$、$(-1,1)$ 共 $2$ 个，$\dim=2+2=4$ ✔；
* $\mathrm{Bl}_3$：射线再加 $(0,-1)$，六根成三对 $\pm$，只有一个 $-1$ 与其余 $\ge0$ 不可兼得，$0$ 根，
  $\dim=2+0=2$ ✔（即极大环面 $(\mathbb C^*)^2$）。

另一条对 $\mathrm{Bl}_1$、$\mathrm{Bl}_2$ 的核对：$\mathrm{Bl}_1=\mathbb F_1=\mathbb P(\mathcal O\oplus\mathcal O(1))$，
$\dim\operatorname{Aut}_0=\dim(\operatorname{Aut}$ of bundle$)+3=(h^0(\mathrm{End}\,\mathcal O\oplus\mathcal O(1))
-1)+3=(1+2+0+1-1)+3=6$ ✔；而两个点定死一个射影标架的 $4$ 个自由度（$PGL_3$ 稳定子 $8-4=4$）与 $4$ 吻合 ✔。

**(3c) $r\ge4$ 时 $\dim\operatorname{Aut}=0$（用格 + 射影标架，干净且与 `E(r)`/`Φ(r)` 表对齐）。**
设 $\varphi\in\operatorname{Aut}_0(B)$。$(-1)$-类集合 $\mathcal E(r)$ 是**有限**集合（本仓
`card_minusOneFinset_table`：$0,1,3,6,10,16,27,56,240$ 与 `finite_isMinusOne`），连通群 $\operatorname{Aut}_0$ 作用平凡，
故 $\varphi$ 固定每个 $(-1)$-类；又 $\varphi$ 固定 $K_B$。取吹落态射 $\sigma:B\to\mathbb P^2$（$\sigma^*\mathcal O(1)=H$，
$\sigma^*\colon H^0(\mathbb P^2,\mathcal O(1))\xrightarrow{\sim}H^0(B,H)$ 为 $3$ 维）。$\varphi^*H=H$ 给唯一
$g\in PGL_3$ 使 $\sigma\varphi=g\sigma$；$\varphi(E_i)=E_i$ 迫使 $g$ 固定每个中心 $p_i$。$r\ge4$ 且 $K_B$ 丰盈
$\Rightarrow$ 任三点不共线（否则严格变换的 $(-K_B)$-度为 $3-3=0$），故 $\{p_1,\dots,p_4\}$ 是**射影标架**，
$g=\mathrm{id}$，于是 $\varphi=\mathrm{id}$。所以 $\operatorname{Aut}(B)\
\hookrightarrow \operatorname{Aut}(\mathbb I_{1,r},K_r)$，后者是**有限**群
（$r=4..8$ 时 $(-2)$-根构成 $A_4,D_5,E_6,E_7,E_8$ 的根系，本仓 `card_rootFinset_table`
给 $20,40,72,126,240$；$r=3$ 为 $A_2\oplus A_1$ 的 $8$，$r=2$ 为 $A_1$ 的 $2$），故 $\operatorname{Aut}(B)$ 有限，
$\dim=0$ ✔。与 (3a) 的 $\chi(T_B)=2d-10<0$、$h^0=0$、$h^1=-(2d-10)=2,4,6,8$ 一致 ✔。

**汇总（[D]+[H]）**：$\dim\operatorname{Aut}=8,6,6,4,2,0,0,0,0,0$（按上表顺序）。

### 步骤 4（[D]+[H]）：$h^{1,1}=1+\rho(B)$

* **下界**：$[R]$ `weierstrassPicHom_injective` 给 $\mathbb Z\sigma\oplus\mathbb Z\pi^*\operatorname{NS}(B)\hookrightarrow\operatorname{Pic}(X)$
  （$\mathbb P^2$ 情形是 $\mathbb Z^2$）；连同 Lefschetz $(1,1)$ 与 $\pi^*\operatorname{NS}(B)$ 的秩 $\rho(B)$，
  给 $h^{1,1}\ge 1+\rho(B)$。
* **上界**：一般 $(f,g)$ 时 $\Delta$ 的奇点只有 $f=g=0$ 处的 $24d$ 个尖点（步骤 6），故纤维只有
  光滑椭圆、$I_1$、$II$，**全部不可约**（无纤维类）；Shioda–Tate 型公式
  $$\rho(X)=\rho(B)+1+\operatorname{rank}\operatorname{MW}+\textstyle\sum_v (m_v-1)$$
  在此给 $\rho(X)=\rho(B)+1+0+0$；再加一般成员上「额外 $(1,1)$ 类落进模空间真闭子集」的 Noether–Lefschetz 型论证。
* **形变不变性**（[H]）：$h^{p,q}$ 在光滑族上局部常值，故在 $U$ 上整体成立。
* 数值：$h^{1,1}=2,3,3,4,5,6,7,8,9,10$。

### 步骤 5（[D]+[H]）：$h^{2,1}$ 与「期望维数」

Weierstrass 数据是 $(B,L,f,g)$，$f\in H^0(L^4)$、$g\in H^0(L^6)$，模去
(i) 纤维标度 $(x,y)\mapsto(\lambda^2x,\lambda^3y)\Rightarrow(f,g)\mapsto(\lambda^{-4}f,\lambda^{-6}g)$（一个 $\mathbb C^*$，贡献 $-1$），
(ii) 底自同构 $\operatorname{Aut}(B)$（贡献 $-\dim\operatorname{Aut}(B)$），以及
(iii) **底本身的形变**（贡献 $h^1(T_B)$）。故参数空间维数（= 期望维数）

$$d_{\rm versal}=h^1(T_B)+\bigl(N_f+N_g\bigr)-\dim\operatorname{Aut}(B)-1
=\underbrace{h^1(T_B)}_{(iii)}+\underbrace{\bigl(N_f+N_g-\dim\operatorname{Aut}-1\bigr)}_{h^{2,1}_{\rm fix}\;\text{=固定底计数}} .$$

对 CY3（$H^i(\mathcal O_X)=0$，$i=1,2$，由 `06` §3.4 的 Leray 计算 [R]+[D]）有 $H^1(T_X)\cong H^{2,1}$，
故 $h^{2,1}\ge d_{\rm versal}$。将步骤 3a 的 $\dim\operatorname{Aut}=h^1(T_B)+2d-10$ 代入，$h^1(T_B)$ **相消**：

$$d_{\rm versal}=h^1_T+(2+31d)-(h^1_T+2d-10)-1=29d+11 .$$

结合步骤 4 与步骤 6 的 $e$（$h^{2,1}=h^{1,1}-e/2=(11-d)+30d=29d+11$）得**恰好** $h^{2,1}=d_{\rm versal}$，
即该族在一般成员处是 **versal**（[H] 的形变论证），并给闭式 $29d+11=272-29r$。

### 步骤 6（[D]+[H]）：$e=-60d$ 与 $2(h^{1,1}-h^{2,1})$ 的一致性

$e=\sum(-1)^{p+q}h^{p,q}=2(h^{1,1}-h^{2,1})$（[H]，由菱形对称性直接算，见 `06` §3.6(a)）。
代入步骤 4、5：$e=2\bigl((11-d)-(29d+11)\bigr)=-60d$。**同一数值由判别式分层独立算出**（§4(a)），逐底相等 —— 见下。

---

## 4. 交叉核对

### (a) 判别式分层独立算 $e$（**对每个 base 都做**）

设 $\Delta=4f^3+27g^2\in|L^{12}|=|-12K_B|$，$C=\{f=g=0\}$。一般 $(f,g)$ 时 $\Delta$ 的奇点只有 $C$ 上的普通尖点。

| 量 | 一般公式 | $\mathbb P^2$ 数值 | 来源 |
|---|---|---|---|
| $\Delta$ 的算术亏格 | $2p_a-2=\Delta\cdot(\Delta+K_B)=(-12K_B)(-11K_B)=132d$，$p_a(\Delta)=66d+1$ | $595$ ✔（与 `06` 的 595 一致） | [D] 伴随公式 |
| 尖点数 | $|C|=(L^4\cdot L^6)=(4L)(6L)=24L^2=24d$ | $216$ ✔（$12\cdot18$ Bézout 同值） | [D] 相交理论（**是 $24d$ 而非 $24d^2$**） |
| 正规化亏格 | $g(\nu\Delta)=p_a-|C|=42d+1$ | $379$ ✔（与 `06` 一致） | [D] |
| $e(\Delta)=e(\widetilde C)$ | $2-2g=-84d$ | $-756$ ✔ | [D] |
| $e(\Delta\setminus C)$ | $-84d-24d=-108d$ | $-972$ ✔ | [D] |
| $e(C)=|C|$ | $24d$ | $216$ ✔ | [D] |
| 逐层 Kodaira 局部 Euler 数（光滑 $0$、$I_1$ 取 $1$、$II$ 取 $2$） | — | — | [H] 经典 |
| $e(X)=e(B\setminus\Delta)\cdot0+e(\Delta\setminus C)\cdot1+e(C)\cdot2$ | $-108d+2\cdot24d=\mathbf{-60d}$ | $\mathbf{-540}$ ✔ | [D]+[H] |

逐底数值表：

| base | $d$ | $\#C=24d$ | $p_a(\Delta)=66d+1$ | $g(\nu\Delta)=42d+1$ | $e(\Delta\setminus C)=-108d$ | $e(X)=-60d$ | $2(h^{1,1}-h^{2,1})$ | 吻合？ |
|---|---|---|---|---|---|---|---|---|
| $\mathbb P^2$ | 9 | 216 | 595 | 379 | −972 | −540 | −540 | ✔ |
| $\mathbb P^1\times\mathbb P^1$ | 8 | 192 | 529 | 337 | −864 | −480 | −480 | ✔ |
| $\mathrm{Bl}_1$ | 8 | 192 | 529 | 337 | −864 | −480 | −480 | ✔ |
| $\mathrm{Bl}_2$ | 7 | 168 | 463 | 295 | −756 | −420 | −420 | ✔ |
| $\mathrm{Bl}_3$ | 6 | 144 | 397 | 253 | −648 | −360 | −360 | ✔ |
| $\mathrm{Bl}_4$ | 5 | 120 | 331 | 211 | −540 | −300 | −300 | ✔ |
| $\mathrm{Bl}_5$ | 4 | 96 | 265 | 169 | −432 | −240 | **−236**（用 $h^{2,1}_{\rm fix}=125$）/ **−240**（用 $h^{2,1}=127$） | ✔（仅修正后） |
| $\mathrm{Bl}_6$ | 3 | 72 | 199 | 127 | −324 | −180 | **−172**（fix）/ **−180**（修正） | ✔（仅修正后） |
| $\mathrm{Bl}_7$ | 2 | 48 | 133 | 85 | −216 | −120 | **−108**（fix）/ **−120**（修正） | ✔（仅修正后） |
| $\mathrm{Bl}_8$ | 1 | 24 | 67 | 43 | −108 | −60 | **−44**（fix）/ **−60**（修正） | ✔（仅修正后） |

$\mathbb P^1\times\mathbb P^1$ 侧还有一条**纯闭式**核对：$\Delta\in\mathcal O(24,24)$，$p_a=(24-1)(24-1)=529=66\cdot8+1$ ✔，
$g(\nu\Delta)=529-192=337$ ✔。

**裁定（诚实报告）**：朴素固定底计数 $h^{2,1}_{\rm fix}$ 在 $r=5,6,7,8$ 与判别式路差
$2,4,6,8$，恰为 $h^1(T_B)=10-2d=2r-8$（$d$ 次 del Pezzo 模空间维数）。
它对**不可能**由「$\dim\operatorname{Aut}$ 算错」解释 —— 因为 $\dim\operatorname{Aut}\ge0$ 已经是最小值 $0$，
朴素值只能**更小**；也**不可能**由「$\rho$ 算错」解释 —— $e$ 的差额是 $4,8,12,16$，要靠 $\rho$ 补就得
$\rho(\mathrm{Bl}_r)=r+3$（即 $\Delta\rho=2,4,6,8$），而 $\operatorname{Pic}(\mathrm{Bl}_r\mathbb P^2)
=\mathbb Z H\oplus\bigoplus_{i\le r}\mathbb Z E_i$ 秩 $1+r$ 有 `07-ns-blowup-delpezzo.md` 的独立支持。
唯一自洽解释是
**底的形变被漏掉**，且漏掉的正是在模空间里的那 $2r-8$ 维；补上后 $e$ 两条路对全部 10 个 base **逐一相等**（上表）。

> 这条裁定反过来给 $\dim\operatorname{Aut}$ 一个**上界**支持：$e=-60d$ 要求
> $\dim\operatorname{Aut}(B)=2d-10+h^1(T_B)\ge 2d-10$，而 $r\ge5$ 时 $2d-10<0$ 只可能与 $\dim\operatorname{Aut}=0$ 相容 ✔。

### (b) $h^{2,1}$ 的模空间计数

即步骤 5 的 $d_{\rm versal}=h^1_T+N_f+N_g-\mathrm{aut}-1$。它与 $2(h^{1,1}-h^{2,1})$ 给同一数是**构造使然**
（两者都落进 $29d+11$），所以 (b) 本身不是独立核对；真正独立的是 (a)。**文献对照**：我记忆里
$\mathbb P^2$ 底给 $(h^{1,1},h^{2,1})=(2,272)$、$\mathrm{Bl}_1/\mathbb P^1\times\mathbb P^1$ 底给 $(3,243)$，
与本文一致；但本轮**未**联网、**未**读任何外部表，故这条只能标 **[G]（未验证）**。
本文结论只依赖 (a)+(步骤 1–5)，不依赖该记忆。

### (c) $1/3444$ / $96$ 类数值

本文**不需要**它们：$1/3444$ 与 $96$ 属于阈值/权比值层（`Cy3Lct*`、`fNeZero`），与 Hodge 数据无关；
本表只用 $K_B^2$、$h^0(L^n)$、$\dim\operatorname{Aut}$、$\rho$、$h^1(T_B)$ 五个数值输入。

### (d) 附加：Wall / Snapper–Kleiman 数据在一般 base 上的推广（[D]，与 #94/#108 对齐）

$\sigma$ 零截面、$L=-K_B$、$d=L^2$；由 $\sigma^*\mathcal O_X(\sigma)=L^{-1}$ 与投影公式：
$$\sigma^3=d,\quad \sigma^2\pi^*L=-d,\quad \sigma(\pi^*L)^2=d,\quad (\pi^*L)^3=0,$$
故对 $D=a\sigma+b\,\pi^*L$：$D^3=d\bigl(a^3-3a^2b+3ab^2\bigr)$。
Leray 欧拉特征（$R^0\pi_*\mathcal O_X(a\sigma)=\mathcal O_B\oplus\bigoplus_{j=2}^a L^{-j}$，
$R^1\pi_*\mathcal O_X=L^{-1}$，[R]-docstring 输入）给
$$2\chi(X,a\sigma+b\pi^*L)=2+db(b+1)+2(a-1)+d\sum_{j=2}^a (b-j)(b-j+1)\quad(a\ge1),$$
$a=0$ 时 $\chi(X,b\pi^*L)=db$（线性 —— 仍是 $R^1\ne0$ 的指纹，$\mathbb P^2$ 的 $3b$ 即 $d=9$ 的特例 ✔）。
与 HRR $12\chi=2D^3+c_2\cdot D$ 比较定出 $c_2\cdot\sigma=12-2d$、$c_2\cdot\pi^*L=12d$
（$\mathbb P^2$：$-6$ 与 $108=3\cdot36$ ✔ 与 `weierstrassSecondChern_apply` 的 $c_2\sigma=-6$、$c_2H=36$ 一致），
且 Wall 的两条整除/奇偶条件逐底成立（$2d+(12-2d)=12$ ✔；$|-d-d|=2d$ 偶 ✔）。**与 `#108` 的契约相容**。

---

## 5. 可放进正文 §9（`paper30b/sec7.tex`）的 LaTeX 段（7–11 行）

```latex
{\sloppy
\textbf{十个 del Pezzo 底上的 Hodge 数表（新，条件于 Tier~4 假设；自然语言 + 手算，非 Lean）。}
把 \S\ref{sec:t4-conditional} 表中「Hodge 菱形」一行由 $\PP^{2}$ 推到全部 $10$ 类光滑 del Pezzo 底
（\texttt{DelPezzoFamily}，索引 $r=9-d$）：取 $L=-K_B$（丰盈，$K_B^{2}=d=9-r$），
Kodaira 消灭 + 曲面 Riemann--Roch 给 $h^{0}(L^{n})=1+d\,n(n+1)/2$，故 $h^{0}(L^{4})=1+10d=91-10r$、
$h^{0}(L^{6})=1+21d=190-21r$（与 \texttt{BlrScheme}/\texttt{ScalarDiscConverseDelPezzo} 的线性系模型数数
$\binom{3l+2}{2}-r\frac{l(l+1)}{2}$ 逐项恒等）；$\chi(T_B)=2d-10$ 给
$\dim\operatorname{Aut}(B)=\max(0,2d-10)=8,6,6,4,2,0,0,0,0,0$（另与环面 Demazure 根、$\mathbb I_{1,r}$ 格自同构两条独立路线吻合）。
在光滑轨迹 $U$ 上，Shioda--Tate 与 $\mathrm{MW}$ 秩 $0$ 给 $h^{1,1}=1+\rho(B)=11-d$，
模空间计数（含底形变维数 $h^{1}(T_B)=\max(0,10-2d)$）给 $h^{2,1}=29d+11=272-29r$，
于是 $e=2(h^{1,1}-h^{2,1})=-60d$；该 $e$ 又被判别式分层独立算出
（$p_{a}(\DD)=66d+1$、尖点 $|C|=(L^{4}\cdot L^{6})=24d$、$g(\nu\DD)=42d+1$、$e(\DD\setminus C)=-108d$、
$e(X)=-108d+2\cdot24d=-60d$），两条路对全部 $10$ 个底逐一相等。
十行的 $\PP^{2}$ 行复现 $(h^{1,1},h^{2,1},e)=(2,272,-540)$。\textbf{诚实边界}：这是\textbf{条件}推导
（依赖分次推前 $R^{0}/R^{1}$、$\omega_{X}\cong\OO_{X}$、Hodge 理论、Shioda--Tate、$\mathrm{MW}$ 秩 $0$ 与形变/versal 论证），
且朴素「固定底」计数 $280-31r-\mathrm{aut}(r)$ 在 $r\ge5$ 比真值少 $h^{1}(T_B)=2r-8$ —— 差额正是底模空间维数，
本文按 $e=-60d$ 的裁定给出修正值；仓库不声称任何 $h^{p,q}$。完整推导与交叉核对见 \texttt{docs/tier4-proofs/12}。\par}
```

**若要顺带补 Tier~4 七行表里「Hodge 菱形」那一格**（把第 113 行改写成条件命题），可加一句：

```latex
推广（$10$ 个 del Pezzo 底）：若上述推前/光滑性/versal 假设对底 $B$ 成立，则 $U$ 上
$h^{1,1}=11-d$、$h^{2,1}=29d+11$、$e=-60d$（$d=K_B^{2}$），$\PP^{2}$ 行为 $(2,272,-540)$ &
$8$ & C1 & 条件推导；两条独立路（判别式分层 / 模空间计数）逐底吻合；固定底计数在 $r\ge5$ 差 $h^{1}(T_B)=2r-8$
```

---

## 6. 给后来的 Lean agent 的形式化配方

**目标文件**：`BirkarProblem6/StringTheory/DelPezzoHodgeTable.lean`（namespace
`BirkarProblem6.StringTheory.DelPezzoHodgeTable`，`set_option autoImplicit false`，import
`BirkarProblem6.StringTheory.DelPezzoLatticeCounts`；顺手在 `BirkarProblem6.lean` 与 `Audit.lean` 中部插入）。
**全部内容是 $\mathbb N/\mathbb Z$ 算术**，不碰任何几何。

```lean
/-- 一行 del Pezzo Weierstrass Hodge 数据。 -/
structure DelPezzoHodgeRow where
  degIdx : ℕ      -- r = 9 - d
  d : ℤ            -- K_B^2 = 9 - r
  nf : ℤ           -- h^0(L^4) = 1 + 10 d
  ng : ℤ           -- h^0(L^6) = 1 + 21 d
  aut : ℤ          -- dim Aut(B) = max 0 (2d - 10)
  h1TB : ℤ         -- dim moduli(degree-d del Pezzo) = max 0 (10 - 2d)
  h21fix : ℤ       -- nf + ng - aut - 1
  h21 : ℤ          -- h21fix + h1TB = 29 d + 11
  rho : ℤ          -- 10 - d
  h11 : ℤ          -- 1 + rho = 11 - d
  euler : ℤ        -- 2 (h11 - h21) = -60 d
  deriving DecidableEq, Repr

def delPezzoHodgeTable : List DelPezzoHodgeRow := [ ... 10 行显式常量 ... ]
```

**要证的东西（每条 `decide` / `omega` / `norm_num` / `ring` 可过）**

1. `card_table : delPezzoHodgeTable.length = 10 := rfl`、`nodup := by decide`；
2. 逐行 `decide`：`hodgeRow_P2 : (⟨…⟩ : DelPezzoHodgeRow).h21 = 272 ∧ …h11 = 2 ∧ …euler = -540`
   （其余 9 行同形，共 10 条；这是把 $\mathbb P^2$ 三数钉成定理的最便宜方式）；
3. **闭式族定理**（对 $r\le 8$ 全称）：
   * `h0_L4_closed {r : ℕ} (hr : r ≤ 8) : (91 : ℤ) - 10 * r = 1 + (9 - r) * 10`（`ring`/`omega`）；
   * `h0_L6_closed`：`190 - 21 * r = 1 + (9 - r) * 21`；
   * `h21_closed`：`h21fix + h1TB = 272 - 29 * r = 29 * d + 11`（分段用 `omega`，$r \le 4$ 与 $5\le r\le8$ 各一条）；
   * `euler_closed`：`euler = -60 * d`；等价 `euler = 2 * (h11 - h21)`（`ring`）；
   * `aut_closed`：`aut = max 0 (2*d - 10)`（`Int.max` + `omega`）；
4. **交叉核对定理（两条路相等）**：
   * `disc_cusps (r) : #(C) = 24 * d`（模型层：`24 * d`；$\mathbb P^2$ 特例 `decide` 给 `216`）；
   * `disc_genus (r) : pa = 66 * d + 1`、`norm_genus : g = 42 * d + 1`；
   * `disc_euler (r) : -108 * d + 2 * (24 * d) = -60 * d`（`ring`）；
   * `euler_two_routes (r) (hr : r ≤ 8) : 2 * (h11 - h21) = -108 * d + 2 * (24 * d)`（`omega`）；
   * $\mathbb P^1\times\mathbb P^1$ 的闭式数数：`(8+1)^2 = 81`、`(12+1)^2 = 169`、`(24+1)^2 = 625`
     与 `1 + 8 * n * (n + 1) / 2` 在 $n=4,6,12$ 的比对（`decide`）；
   * `BlSection` 数数恒等式：`((3*l+2)*(3*l+1))/2 - r*(l*(l+1)/2) = 1 + (9-r)*(l*(l+1)/2)`
     对 `r : Fin 9`, `l : Fin 13` 可用 `decide`（有限全称，117 例）——若不想用 `Fin` 也可只做 3 条 `norm_num`；
5. **对齐**：`hodgeRow_of_delPezzoFamily (F : DelPezzoFamily) : ℤ` 把 `F.anticanonicalDeg`
   喂给上面（复用 `anticanonicalDeg_eq_nine_sub_index` 与 `delPezzoDegreeIndex`），
   证明表中 $d$ 列恰好是 `F.anticanonicalDeg`（`cases F <;> decide`）。

**尺寸估计**：`DelPezzoHodgeRow` + 10 行常量 + 约 20–25 条 `decide`/`omega` 短定理 + 文档串
≈ **200–400 行，约 1 天**（其中一半时间在 `Audit.lean` 的 `#print axioms` 与门禁清单，而非证明本身）。
**诚实边界**：这个模块只把**表里的算术**（$N_f,N_g,\mathrm{aut},h^{1,1},h^{2,1},e$ 与两条路的相等）
变成 Lean 定理；「这些数是 Hodge 数」这一层与 `06` 完全相同，仍是 [H]，不在形式化范围内。

---

## 7. 新 vs 已知（诚实清单）

1. **表本身是新的（本文的核心贡献）。** 本仓与 `scout-notes.md` 记录的 **7 次外部扫描**里，
   `Hodge`、`Calabi`、`Weierstrass elliptic Calabi`、`Kodaira type` 在 Google 语料（`formal-conjectures`、
   `formal-papers`、`PaperLib`、`formal-papers-2026`）里的内容查询是 **0 命中**
   （`scout-notes.md:3090–3095`）；`PaperLib` 只有 `CalabiYau/Quintic/HodgeWall.lean` 的
   **五次三维体** Hodge 数（`quinticHodgeDiamond = calabiYauThreefoldHodgeDiamond 1 101`）与
   `IsWallCalabiYauIntersection` 契约（`scout-notes.md:2052–2085,3106`），**没有**我们这条 Weierstrass
   del Pezzo 族的任何表；本仓 `WallCY3Intersection.lean:81–83` 明写「no Hodge diamond」，
   `paper30b/sec7.tex:92` 亦明写没证任何 Hodge 菱形。仓库的 del Pezzo 工作是**格计数**
   （`E(r)`/`Φ(r)` 两张表与度数对齐，PR #114）与**标量判别式逆向**（PR #81），都**不含** Hodge 数。
2. **$\mathbb P^2$ 那一行不是新的**（`06` 已算）。**新的是另外 9 行、统一的闭式 $29d+11$ / $-60d$、
   以及「固定底计数在 $r\ge5$ 缺 $h^1(T_B)$」这条修正**。
3. **仍是条件的（[H]）**：整张表与 `06` 共用同一组假设 ——
   (i) 分次推前 $R^0\pi_*\mathcal O_X(a\sigma)=\mathcal O_B\oplus\bigoplus_{j\ge2}L^{-j}$、
   $R^1\pi_*\mathcal O_X=L^{-1}$、$R^q=0$（$q\ge2$）（本仓仅 docstring，T2-a 缺口）；
   (ii) $X_{f,g}$ 在非空开集 $U$ 上光滑且 $\omega_X\cong\mathcal O_X$；
   (iii) Hodge 理论（Kähler 解释、$h^{p,q}$ 对称与形变不变性）；
   (iv) Shioda–Tate + $\operatorname{MW}$ 秩 $0$ + 无纤维类 + NL 型真闭子集论证（给 $h^{1,1}$ 上界）；
   (v) 形变/versal 论证（给 $h^{2,1}$ 下界等于 $d_{\rm versal}$）；
   (vi) 每条标准输入：Kodaira 消灭、曲面 RR、伴随公式、$\chi(T_B)=2d-10$、Del Pezzo 一般位置、
   环面 Demazure 定理（$r\le3$）、$(-1)/\!(-2)$-类格的有限自同构群、Kodaira 纤维局部 Euler 数表、
   Kodaira 尖点的普通性（$(f,g)$ 一般时 $\Delta$ 无非尖点奇点）。
4. **未证但已排除**：把朴素计数 $280-31r-\operatorname{aut}$ 当作 $h^{2,1}$（$r\ge5$ 与 $e=-60d$ 矛盾）；
   把 $\#C$ 当成 $24d^2$（应为 $24d$，$\mathbb P^2$ 给 $216$ 而非 $1944$）。

---

## 8. 证据等级总表（逐条声称）

| 声称 | 等级 | 依据 |
|---|---|---|
| 10 个族、索引、$d=9-r$ | **[R]** | `delPezzoDegreeIndex`、`anticanonicalDeg_eq_nine_sub_index`、`delPezzo_lattice_anticanonicalDegree` |
| $r\le8$ 的格 Gram 矩阵、秩 $1+r$、$(-K)^2=9-r$ | **[R]** | `gram_delPezzoLattice`、`dpAntiK_self`、`delPezzo_lattice_degree_eight` |
| $E(r)$/$\Phi(r)$ 两张表（$0,1,3,6,10,16,27,56,240$；$0,0,2,8,20,40,72,126,240$） | **[R]** | `card_minusOneFinset_table`、`card_rootFinset_table`、`finite_isMinusOne` |
| $h^0(L^n)=1+d\frac{n(n+1)}{2}$（$n\ge0$） | **[D]+[H]** | Kodaira 消灭 + 曲面 RR + $\chi(\mathcal O_B)=1$ |
| $N_f=91-10r$、$N_g=190-21r$ | **[D]** | 上式 + 与 `BlSection` 数数 $\binom{3l+2}{2}-r\frac{l(l+1)}{2}$ 逐项恒等（模型层 [R] 结构） |
| $\mathbb P^1\times\mathbb P^1$：$N_f=81$、$N_g=169$、$h^0(L^{12})=625$ | **[D]** | $\mathcal O(8,8),\mathcal O(12,12),\mathcal O(24,24)$ 的 $(a+1)(b+1)$ + `IsBihomogeneous` 次数 |
| $\dim\operatorname{Aut}=8,6,6,4,2,0,0,0,0,0$ | **[D]+[H]** | $\chi(T_B)=2d-10$＋$h^2(T)=0$；环面 Demazure 根；$\mathbb I_{1,r}$ 自同构有限＋射影标架论证 |
| $h^1(T_B)=\max(0,10-2d)$ | **[H]** | $d$ 次 del Pezzo 模空间维数（配置计数 $2r-8$、$r\ge5$ 归零） |
| $h^{1,1}=1+\rho(B)=11-d$ | **[D]+[H]** | 下界 `weierstrassPicHom_injective` [R] + Shioda–Tate/$\mathrm{MW}=0$/NL |
| $h^{2,1}=29d+11=272-29r$ | **[D]+[H]** | 模空间计数＋$e$ 路，两路相等；$\mathbb P^2$ 复现 272 |
| $h^{2,1}_{\rm fix}=280-31r-\mathrm{aut}(r)$ | **[D]** | 纯算术（$N_f+N_g-\mathrm{aut}-1$） |
| $e=-60d$（两路：分层 & $2(h^{1,1}-h^{2,1})$） | **[D]+[H]** | §4(a) 表 + §3 步骤 6；$\mathbb P^2=-540$ 复现 |
| $p_a(\Delta)=66d+1$、$\#C=24d$、$g(\nu\Delta)=42d+1$ | **[D]** | 伴随公式 + $(4L)(6L)=24L^2$ |
| 尖点普通性 / $\Delta$ 无其他奇点 / 纤维只有 $E,I_1,II$ | **[D]+[H]** | 一般 $(f,g)$ 的三方程维数计数（同 `06` §3.5–3.6(e)） |
| 推广的 Snapper–Kleiman/Wall 数据 $\sigma^3=d$、$c_2\sigma=12-2d$、$c_2\pi^*L=12d$ | **[D]** | 投影公式 + Leray $\chi$ + HRR（$\mathbb P^2$ 特例与 #94/#108 一致） |
| 「整张表」「$r\ge5$ 的差额 $=h^1(T_B)$」 | **新（本文）** | §0、§4(a)；`scout-notes.md` 7 轮 0 命中 |
| 任何一条 $h^{p,q}$ 的 Lean 形式化 | **不存在** | `WallCY3Intersection.lean:81–83`、`paper30b/sec7.tex:92` |

---

## 9. 缺口与建议

1. **两处最便宜的补强**（都仍是 [H]，不改变结论性质）：(a) 判别式分层需要的「一般 $(f,g)$ 时
   $\Delta$ 的奇点只有 $C$、全为普通尖点」这一层可做成方案/理想层判据（`06` §6 已估 100–200 行）；
   (b) $\chi(T_B)=2d-10$ 的曲面切丛 RR 在 Aglib 方案/局部环层上可实现（约一个模块）。
2. **不建议**在本轮做：Leray 谱序列、Shioda–Tate、Hodge 理论库 —— 与 `06` §4/§6 的判断一致。
3. **形式化顺序**：先落 §6 的 `DelPezzoHodgeTable.lean`（纯算术、1 天、零几何风险），
   把「十行表 + 两条路相等 + $\mathbb P^2$ 三数」变成定理；几何层继续留作条件。

---

*文件：`I:\birkar-paper-draft\t4-proofs\12-delpezzo-hodge-table.md`（本文）。*
*未改任何 Lean 源；未运行 `lake`/`lean`；未联网；全部数字由 PowerShell 脚本显式复算（$9\times13$ 组 RR↔线性系数数、10 行判别式↔$2(h^{1,1}-h^{2,1})$ 逐一比对）。*

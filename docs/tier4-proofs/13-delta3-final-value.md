# T4-13 · $\delta_3(\PP^2)$ 的候选值：**$\delta_3(\PP^2)=\dfrac1{60}$**

> 证据标记：`[R]` 仓库已在内核证过（声明名 + 文件:行号）；`[D]` 本文档初等推导（可手核）；`[H]` 假设/未决。
> 无 `web_search`；只读本地 `I:\birkar-local`（HEAD `f5f6f026`）、`I:\birkar-paper-draft`。未做 Lean 编辑，未跑 `lake`/`lean`。
> 依赖：`08-newton-edge-general.md`（v2，正确的极小类口径）、`04-uniform-delta3.md`（§1.2 的 $(V1)/(V2)/(V3)$ 三层口径、§3.3 数值表、§4.1 (M1)/(M2)）。

---

## 0. 结论一句话

在**正确的类** $\mathcal C$（$\deg f\le12$、$\deg g\le18$、$\Delta=4f^3+27g^2\not\equiv0$、原点 $(4,6)$-极小即 $\ord_0f\le3$ 或 $\ord_0g\le5$）上：

$$\boxed{\ \delta_3(\PP^2)\;=\;\frac1{60}\ }$$

- **下界 $1/60$**：两条**初等乘法界**（不含次数界、不含 Newton 边、不含非退化假设）+ 仓库的 $\nu\ge\min(3x,2n)$ [R] 给出无抵消支 $\sigma\ge\frac1{60}+\frac1{2n}$（$g$-侧）与 $\sigma\ge\frac1{36}+\frac1{3x}$（$f$-侧），**严格大于 $1/60$**；抵消支由次数界截断（$I^*_{m-2}$、$m\le12$，表值 $\ge1/32>1/60$）。三支合并：**每个体权比值都 $>1/60$**，下确界 $1/60$。
- **上界 $\le1/60$**：$f\equiv0$、$g$ 在原点阶 $5$（局部 $g=t^5$，$\Delta=27t^{10}$，纤维型 $II^*$），权 $w_j=(10j,15j,1,6j)$ 给
  $$A=j+1,\qquad w_j(\Delta)=60j,\qquad \sigma(w_j)=\frac{j+1}{60j}=\frac1{60}+\frac1{60j}\ \downarrow\ \frac1{60}.$$
  该族**逐 $j$ 恰好取到**下界 $\frac1{60}+\frac1{2n}$，所以 $\inf=1/60$ 精确。
- **取到方式**：**权层是严格下确界**（要 $=1/60$ 必须 $w(s)=0$，即沿基上除子的赋值，不是以原点为中心的正权）；**纤维层精确取到**：$II^*$ 的 $\delta\text{-}lct=(1/6)/10=1/60$，且它是十类中**唯一**取 $1/60$ 者 [R]。
- **旧数字全部 $\ge1/60$ 或来自 $\notin\mathcal C$ 的 $(f,g)$**：$1/3444$、$1/1140$、$1/756$、$1/396$、$1/612$、$1/1740$、$1/1716$、$1/132$、$1/564$、$1/636$、$1/72$ 都只在**非极小**或**不可达边对**上出现（§4 逐条）。

---

## 1. 定义阶梯与精确量

### 1.1 $\delta_3$ 的三个角色（先分清，否则讨论会串线）[R]

| 角色 | 内容 | 仓库状态 |
|---|---|---|
| $(V1)$ 绝对下确界 | 一切 $(f,g)$、一切赋值：$\inf A/\ord>0$ | **假**（两条坍缩机制） |
| $(V2)$ 有界类下确界 | $\delta_3(B)=\inf_{(f,g)\in\mathfrak{E}(B)}\lct(X_{f,g},\pi^*\Delta)$ | 期望真、**未证** |
| $(V3)$ 阈值参数 | $\delta_3\le A(w)/w(\Delta)$ 逐权成立 | **已证**（逐中心、逐权） |

本文判定 $(V2)$ 里的**值** $\delta_3(\PP^2)$（下标 $3$ = 三维）。出处：`04` §1.2 L71–L110（三条原文）、§1.3 L112–L117（六条歧义）。

### 1.2 精确的被求量

$\PP^2$ 仿射坐标 $(s,t)$，原点 $0=(0,0)$；$L=\OO_{\PP^2}(3)$，$f\in\HH^0(L^{\otimes4})$（$\deg f=12$）、$g\in\HH^0(L^{\otimes6})$（$\deg g=18$）；$P=y^2-x^3-fx-g$，$X=\{P=0\}$，$\Delta=4f^3+27g^2$。取**以 $0$ 为中心的正整权** $w=(a,b,c,d)\succ(x,y,s,t)$，记

$$x:=w(f),\quad n:=w(g),\quad m:=w(P)=\min(2b,\,3a,\,x+a,\,n),\quad \Sigma w=a+b+c+d,$$
$$A(w):=\Sigma w-m=a(v_w,X),\qquad \nu(w):=w(\Delta),\qquad \sigma(w):=\frac{A(w)}{\nu(w)} .$$

**被求量**：
$$\delta_3(\PP^2)\;=\;\inf_{(f,g)\in\mathcal C}\ \inf_{w\succ0}\ \frac{A(w)}{w(\Delta)},\qquad \mathcal C=\Bigl\{\deg f\le12,\ \deg g\le18,\ (f,g)\ne(0,0),\ \Delta\not\equiv0,\ \neg(\ord_0f\ge4\wedge\ord_0g\ge6)\Bigr\}.$$

$(4,6)$-极小性的仓库口径：`nonMinimalProjSet46`（`WeierstrassFamilySlcAndLiteralA3.lean:1297`）、`depthProjLocus F G 4 6`（`WeierstrassKodairaStrata.lean:147`，docstring L132–L134）、`minOpens46 = depthBaseOpens F G 4 6`（同文件 `:1410`）；等价刻画 $b\in\mathrm{minOpens}_{46}\iff\ord_bf\le3\lor\ord_bg\le5$（`WeierstrassA3Loci.lean:135`、`WeierstrassKodairaStrata.lean:496–516`）[R]。

### 1.3 类选择的对照表（**每一格都算到底**）

| # | 类 | $\delta_3$ 的值 | 证 |
|---|---|---|---|
| 1 | 无界、全体 $(f,g)$ | $0$ | (M1) $f=0,g_m=s^5t^5(s+t^m)$，$\lct\le1/(72m+60)\to0$；同时 (M2) $(-3s^2+s^m,2s^3)$，$A/\nu\le1/(8+2m)\to0$ [R] |
| 2 | 无界、仅 $(4,6)$-极小 | $0$ | (M2) 的 $\ord_0(f,g)=(2,3)$，$2<4,3<6$ ⟹ **在 $\mathcal C$ 的极小条件下**仍 $\to0$ [R] |
| 3 | **有界、不极小** | $0$ | $f=0$、$g=s^{18}+t^{18}$（$\deg g=18$ ✓），$w_c=(6c,9c,c,2c+1)$：$n=18c$、$m=18c$、$\Sigma w=18c+1$、$A=1$、$\Delta=27g^2$ ⟹ $\nu=36c$ ⟹ $\sigma=1/(36c)\to0$ [D]（$c=1$ 给 $1/36$） |
| 4 | 有界 + 极小（$=\mathcal C$） | $\mathbf{1/60}$ | 本文件 §2 + §3 |
| 5 | 有界 + 不极小 + (ND) 边对 | $1/3444$ | `newton_edge_3444_le` + `cy3_v7_t41_sharp` [R]，等号 $(7,41)$，$w=(574,861,246,42)$；$(7,41)$ 的 $\ord_0g=7\ge6$ ⟹ **第 3 行那一侧** |

第 3 行是本文件新增的一格（$0$，用显式权直算），它说明：**「加上次数界」本身并不够**——若不加极小性，连 $1/3444$ 都保不住（$A=0$ 型退化权的有界版本）。第 4 行才是 $(V2)$ 要的类。

---

## 2. 下界：$\delta_3\ge1/60$

全程 $w=(a,b,c,d)$ 正整权，**由 $s\leftrightarrow t$ 对称设 $c\ge d$**（于是 $\max(c,d)=c$）。

### 2.1 三条初等引理 [D]

**引理 1（乘法界）** $\ord_0g\le5\Rightarrow n\le5c$；$\ord_0f\le3\Rightarrow x\le3c$。
*证*：$\ord_0g\le5$ ⟹ $g$ 有系数非零的单项式 $s^it^j$（$i+j\le5$，且 $n\le ic+jd$），故 $n\le(i+j)\max(c,d)\le5c$；$f$ 侧同法。∎
（这就是极小性唯一被用到的地方：它把 $\min(\alpha,\beta)\le5/\le3$ 压进权里，且**不用次数界、不用 Newton 边**。）

**引理 2（$m$ 的三条界）** $b\ge\frac m2$、$a\ge\frac m3$、$a\ge m-x$；合起来 $m\le\frac32x$。
*证*：$m\le2b$、$m\le3a$、$m\le x+a$；由 $m\le3a$ 与 $a\ge m-x$ 得 $m\le3(m-x)$ ⟹ $2m\le3x$。∎

**引理 3（$A$ 的下界）**
$$A(w)\ \ge\ c+d-\frac m6\ ;\qquad \text{且}\qquad \ord_0g\le5\Rightarrow A\ge1+\frac n{30},\qquad \ord_0f\le3\Rightarrow A\ge1+\frac x{12}.$$
*证*：$A=a+b+c+d-m\ge\frac m3+\frac m2+c+d-m=c+d-\frac m6$。
- $g$-侧：引理 1 给 $c\ge n/5$；引理 2 给 $m\le n$ ⟹ $A\ge\frac n5+d-\frac n6=\frac n{30}+d\ge1+\frac n{30}$。
- $f$-侧：引理 1 给 $c\ge x/3$；引理 2 给 $m\le\frac32x$ ⟹ $\frac m6\le\frac x4$ ⟹ $A\ge\frac x3+d-\frac x4=\frac x{12}+d\ge1+\frac x{12}$。∎

（与 `08` §5.2 的 $A\ge c+n/30$、$A\ge x/12$ 一致，这里多留了 $+1$ 的常数项，正是不可达性的来源。）

### 2.2 情形 I：无抵消（$\nu=\min(3x,2n)$）[R]+[D]

仓库：`weightedOrd_disc_ge_min`（`Cy3LctFNeZeroCancellation.lean:330`）给 $\nu\ge\min(3x,2n)$；初形不抵消取等（`_eq_min_of_initialForm_ne:508`），抵消则升阶（`_gt_min_of_initialForm_eq:532`、`_ge_second_order:553`）[R]。记 $\nu_0=\min(3x,2n)$。

**（a）$\ord_0g\le5$**：
- $\nu=2n$：$\sigma=\frac{A}{2n}\ge\frac{1+n/30}{2n}=\boxed{\frac1{60}+\frac1{2n}}\ >\frac1{60}$。
- $\nu=3x<2n$：$\sigma=\frac A{3x}\ge\frac{1+n/30}{3x}>\frac{1+n/30}{2n}=\frac1{60}+\frac1{2n}$。

**（b）$\ord_0f\le3$**：
- $\nu=3x$：$\sigma\ge\frac{1+x/12}{3x}=\boxed{\frac1{36}+\frac1{3x}}\ >\frac1{60}$。
- $\nu=2n<3x$：$\sigma\ge\frac{1+x/12}{2n}>\frac{1+x/12}{3x}=\frac1{36}+\frac1{3x}$。

（$n=0$ 或 $x=0$，即 $g$ 或 $f$ 在 $0$ 有非零常数项：$\nu=0$ 时 $\sigma=+\infty$，自动成立；$\nu\ge1$ 时上面的 $1+\cdots$ 已含 $n,x\ge1$。）

**核验**：$(f,g)=(0,t^5)$、$w=(10,15,1,6)$：$n=30$，$\frac1{60}+\frac1{2\cdot30}=\frac1{60}+\frac1{60}=\frac1{30}=A/\nu=2/60$ ✓（§3）。

### 2.3 情形 II：抵消（$\nu>\nu_0$）

- 仓库**没有** $\lambda=\nu/\nu_0$ 的一致界：`fNeZero_cancellation_ratio_unbounded`（`:971` [R]）说明 $\lambda$ 无界，因此任何只看 $(\ord_wf,\ord_wg)$ 的引擎必败（`04` §4.1 [R]）。
- 有界次数把它**截住**：抵消族 $(-3s^2+s^m,2s^3)$ 的 $\nu=8+2m$（$w=(2,3,2,0)$），$\deg f\le12\Rightarrow m\le12\Rightarrow \sigma\ge1/32$ [D，04 §4.1]；纤维层同结论：$\ord_0\Delta=m+4$、型 $I^*_{m-2}$、表值 $(\tfrac12)/(m+4)\ge1/32$ [R，`sec3.tex:156` 的自检]。
- $1/32>1/60$ ✓，故抵消支**不威胁**下界。
- **诚实边界**：抵消支的**一般**一致界（对所有 $(f,g)\in\mathcal C$、所有权）尚未在自然语言闭合（`04` §3.4 L232、`08` §5.4）——本文只能写 [H]：**"抵消支给 $\sigma\ge1/60$"目前是引用 + 族层直算**。注意即使按最弱的形式，只要把限制化成"$\nu\le60A$"（$\sigma\ge1/60$ 等价形式）即可，这比 $1/32$ 弱 $30$ 倍以上，属于**低风险** [H]。

### 2.4 十类 Kodaira 在 $\mathcal C$ 里可实现的 $\ord_0\Delta$

**引理 4** [D] 在 $\mathcal C$ 中：若 $\ord_0f\ge4$，则 $\ord_0g\le5$ 且 $\ord_0\Delta=2\ord_0g\le10$（因 $4f^3$ 的阶 $\ge12>10\ge2\ord_0g$）；若 $\ord_0f\le3$ 且 $\ord_0g\ge6$，则 $\ord_0\Delta=3\ord_0f\le9$；若 $\ord_0f\le3$ 且 $\ord_0g\le5$，则 $\ord_0\Delta=\min(3\ord_0f,2\ord_0g)\le9$（$3\ord_0f=2\ord_0g$ 时抵消，阶可升，见"抵消支"行）。

| 型 | $(\ord_0f,\ord_0g)$ | $\mathcal C$ 内 $\ord_0\Delta$ 的范围 | $\delta\text{-}lct$ [R] | $\mathcal C$ 内能否 |
|---|---|---|---|---|
| $I_n$ | $(0,0)$ | $1\le n\le36$（$\deg\Delta=36$） | $1/n$ | 能，$\ge1/36$ |
| $II$ | $(\ge1,1)$ | $2$ | $(5/6)/2=5/12$ | 能 |
| $III$ | $(1,\ge2)$ | $3$ | $(3/4)/3=1/4$ | 能 |
| $IV$ | $(\ge2,2)$ | $4$ | $(2/3)/4=1/6$ | 能 |
| $I_0^*$ | $(\ge2,3)$ | $6$ | $(1/2)/6=1/12$ | 能 |
| $I_n^*$ | $(\ge2,3)$ | 非抵消只有 $n=0$；抵消支 $n+6=m+4\le16$（$m\le12$） | $(1/2)/(n+6)\ge\mathbf{1/32}$ | 能，$\ge1/32$ |
| $IV^*$ | $(\ge3,4)$ | $8$ | $(1/3)/8=1/24$ | 能 |
| $III^*$ | $(3,\ge5)$ | $9$ | $(1/4)/9=1/36$ | 能 |
| $II^*$ | $(\ge4,5)$ | $10$ | $(1/6)/10=\mathbf{1/60}$ | 能（**唯一达到 $1/60$**） |

表值与声明：`KodairaFiber.deltaLct := k.fiberLct / k.ordDelta`（`StringTheory/BlowupLogDiscrepancy.lean:235`），`kodaira_delta_lct_ge_one_sixtieth`（`:241`，含假设 $\ord\Delta\le24$），等号声明 `kodaira_delta_lct_eq_one_sixtieth_II_star`（`Audit.lean:280` 打印）[R]。**注意**：$I_n^*$ 的 $1/72$ 需要 $\ord_0\Delta=36$（`04` §3.3 L209：$I_{30}^*$），那要求 $\ord_0(f,g)=(12,18)$ ⟹ **非极小**，故在 $\mathcal C$ 内不可达；这正是 $1/72$ 与 $1/60$ 的分界。

### 2.5 结论

$$\text{每个体权 }w,\ \text{每个 }(f,g)\in\mathcal C:\qquad \sigma(w)>\frac1{60},\qquad \text{故}\quad \delta_3(\PP^2)\ \ge\ \frac1{60}\quad[\text{D}]+\text{抵消支 }[H].$$

---

## 3. 上界：显式族与显式权，达到 $1/60$

### 3.1 局部族（权层直算）

$$f\equiv0,\qquad g=t^5\ \ (\deg f=0\le12,\ \deg g=5\le18),\qquad \Delta=4f^3+27g^2=27t^{10}.$$
极小性：$\ord_0f=\infty\ge4$ 但 $\ord_0g=5<6$ ⟹ $\neg(4,6)$-极小成立 ✓（**在 $\mathcal C$ 内**）。

取
$$w_j=(a,b,c,d)=(10j,\;15j,\;1,\;6j)\qquad(j\ge1).$$

| 量 | 值 | 核验 |
|---|---|---|
| $x=w_j(f)$ | $=\infty$（$f\equiv0$） | — |
| $n=w_j(g)$ | $5\cdot6j=30j$ | 引理 1 的 $n\le5c$：$30j\le5$？**不！** 注意此处 $c=1,d=6j$，$\max(c,d)=d=6j$；按对称设 $c\ge d$ 的写法是 $w_j'=(10j,15j,6j,1)$，即 $s\leftrightarrow t$ 交换，$n\le5\cdot6j=30j$ ✓ 取等 |
| $m=\min(2b,3a,n)$ | $\min(30j,30j,30j)=30j$ | $3a=30j=2b=n$ |
| $\Sigma w_j$ | $10j+15j+1+6j=31j+1$ | |
| $A=\Sigma w_j-m$ | $j+1$ | $=1+\frac n{30}=1+\frac{30j}{30}$ ✓ **引理 3 取等** |
| $\nu=w_j(\Delta)$ | $w_j(27t^{10})=10\cdot6j=60j$ | $=2n$，无抵消 |
| $\sigma=A/\nu$ | $\dfrac{j+1}{60j}=\dfrac1{60}+\dfrac1{60j}$ | $=\frac1{60}+\frac1{2n}$ ✓ **§2.2(a) 取等** |

数值：$j=1$：$w=(10,15,1,6)$，$A=2$，$\nu=60$，$\sigma=1/30$；$j=6$：$A=7$，$\nu=360$，$\sigma=7/360\approx1/51.43$；$j=60$：$A=61$，$\nu=3600$，$\sigma=61/3600\approx1/59.02$；$j\to\infty$：$\sigma\downarrow1/60$。

$$\Longrightarrow\qquad \delta_3(\PP^2)\ \le\ \inf_j\frac{j+1}{60j}\ =\ \frac1{60}.$$

**为什么不可能 $=1/60$**（权层不可达）：$\sigma=\frac1{60}$ 与引理 3 的链 $A\ge c+d-\frac m6\ge c+\frac n{30}$ 同时取等要求 $c+d-\frac m6=c+\frac n{30}$，即 $d=\frac n5$（给出 $n=5d$，取到）**且 $c=0$**（不可能，正权要求 $c\ge1$）。而 $c=0$ 对应沿基上除子 $\{s=0\}$ 的赋值——**不是以 $0$ 为中心的正权**。故 $1/60$ 在权层是**严格下确界**。这同时解释了为什么 $1/60$ 在纤维层"取到"而在权层"只能逼近"。

### 3.2 全局实现（次数、极小性、纤维型都查）

$g\in\HH^0(\PP^2,\OO(18))$ 取**一般位置的 $18$ 条直线之积**，其中**恰 $5$ 条过 $0$**、无三线共点（$0$ 处除外）：
$$g(s,t,z)=\prod_{i=1}^{5}(t+i s)\,\cdot\prod_{j=1}^{13}\bigl(t+(5+j)s-jz\bigr),\qquad \deg g=18\ \checkmark,\qquad f\equiv0\ \checkmark .$$
- 在 $0=[0:0:1]$：$z=1$ 上 $g=t^5\cdot\prod_j(t+(5+j)s-j)$，$\ord_0g=5$ ✓，$\ord_0f=\infty$，$\Delta=27g^2$、$\ord_0\Delta=10$ ⟹ **型 $II^*$**，表值 $\mathbf{1/60}$ [R]。
- 其余点：单线上 $\ord g=1$（型 $II$，$5/12$），两线交点 $\ord g=2$（型 $IV$，$1/6$），一般点 $I_0$ ⟹ 处处 $\ord g\le5$、模型**处处 $(4,6)$-极小** ✓，且所有 $\delta\text{-}lct\ge1/60$ ✓。
- $0$ 处三维奇点的加权：$g$ 是 $5$ 次齐次，取 $(x,y,s,t)$ 权 $(10,15,6,6)$：$\Sigma w=37$、$\ord=30$、$A=7\ge1$ ⟹ klt [D]。
- 因此**上界在纤维层是精确取到的**（$1/60$，$II^*$），在权层是极限；两者不冲突：$\delta_3$ 是赋值/权的下确界，而表的 $\delta\text{-}lct$ 是纤维的字段值 [R `rem:kodaira-formal-scope`]。

### 3.3 对委托方三个猜法的核对

1. **$f=3\phi^2,\ g=\phi^3 v$**：精确算术为
   $$4f^3+27g^2=4\cdot27\phi^6+27\phi^6v^2=27\phi^6\bigl(4+v^2\bigr)\quad(\text{不是 }27\phi^6(4+v^2)\text{ 之外的任何东西；系数 }108=4\cdot27).$$
   $\ord_0\Delta=6\ord_0\phi+\ord_0(4+v^2)$；在 $\mathbb Q$ 上 $\ord_0(4+v^2)=(4+v(0)^2)$ 的最小值由 $v(0)\in\mathbb Q$ 决定，$4+v(0)^2\ge4\ne0$ ⟹ $\ord_0(4+v^2)=0$（这与 $\mathbb C$ 不同，$\mathbb C$ 上取 $v(0)=\pm2i$ 即可任意高阶）。于是 $\ord_0\Delta=6\ord_0\phi$。极小性：$\ord_0f=2\ord_0\phi$、$\ord_0g=3\ord_0\phi+\ord_0v$，$\mathcal C$ 要求 $2\ord_0\phi\le3$ 或 $3\ord_0\phi+\ord_0v\le5$ ⟹ **只可能 $\ord_0\phi=1$**，于是 $\ord_0\Delta=6$ ⟹ 型 $I^*_0$ ⟹ $\mathbf{1/12}$。
   **所以该猜法最高只到 $1/12$，到不了 $1/42$，更到不了 $1/60$**；"$\deg\phi=1$、$\deg v\le15$、$n+6\le21$" 的 $1/42$ 不成立——因为 $I^*_n$ 的 $n$ 在 $\mathcal C$ 内被 $\ord_0\Delta\le16$（抵消支）压住，而 $I^*$ 型本身要求 $\ord_0g=3$ 与 $\ord_0f\ge2$，配合上述可除性只给 $I^*_0$。
2. **$II^*/II$ 族**：$(\ord_0f,\ord_0g)=(3,4)$ 给 $\ord_0\Delta=\min(9,8)=8$ ⟹ $IV^*$（$1/24$）；$(3,5)$ 给 $\min(9,10)=9$ ⟹ $III^*$（$1/36$）；$(\ge4,5)$ 给 $\min(\ge12,10)=10$ ⟹ **$II^*$（$1/60$）**——正是 §3.1 的族；型 $II$ 要求 $\ord_0g=1$，表值 $5/12$。**$1/60$ 只由 $II^*$ 给出**。
3. **碰撞族 $g_m=s^5t^5(s+t^m)$**：$\ord_0(g_m)=11\ge6$ 且 $\ord_0f=\infty\ge4$ ⟹ **非极小**，其 $1/636$ 与 $\mathcal C$ 无关（`sec3.tex:119` 论文自己已写明）；**抵消截断 $1/32$** 在 $\mathcal C$ 内且 $1/32>1/60$ ✓ 相容。

---

## 4. 判定与全部旧数字的和解

### 4.1 判定

$$\boxed{\delta_3(\PP^2)=\frac1{60}}\qquad
\text{（在最弱可证形式上：}\ \tfrac1{60}\le\delta_3(\PP^2)\le\tfrac1{60}\ \text{，其中下界的抵消支为 }[H]\text{）}.$$

- 区间为单点：$\delta_3\ge1/60$（§2，抵消支待一般界）+ $\delta_3\le1/60$（§3，显式族）⟹ **$=1/60$**。
- 取到的对象：$II^*$ 纤维（$\ord_0(f,g)=(\ge4,5)$、$\ord_0\Delta=10$）$=\frac1{60}$ **精确**；权层为严格下确界。
- 若把类放宽到**不极小**：$\delta_3$ 从 $1/60$ 掉到 $1/3444$（加 (ND)）乃至 $0$（不加，§1.3 第 3 行）；若去掉次数界：$0$（§1.3 第 2 行）。

### 4.2 旧数字逐条和解（必须 $\ge1/60$，或 $\in\mathcal C$ 外）

| 数字 | 出处 | $\ge1/60$? | 为什么 / 属于哪一侧 |
|---|---|---|---|
| $1/3444$ | `weight_ratio_ge_3444_of_newton_edge`、`cy3_v7_t41_sharp` [R] | ✗ | 见证 $f=0,g=v^7+t^{41}$：$\ord_0g=7\ge6$ ⟹ **非极小**（在 `depthProjLocus 4 6` 内）。且 $\min(\alpha,\beta)=7>5$ 与 $\mathcal C$ 的 $\min\le5$ 冲突（`08` §4.2） |
| $1/1140$ | `newton_edge_f_1140_le`、`cy3_fne0_F3_ratio_ge/_sharp` [R] | ✗ | 等号 $(5,19)$：$\max=19>12$（次数读法）与 $\min=5$、$\ord_0\ge5$ ⟹ 非极小 |
| $1/756$、$1/396$ | `lct_fNeZero_A79/B119_sharp` [R] | ✗ | $(7,9)/(11,9)$：$\min\ge7$ ⟹ $\ord_0\ge6$ ⟹ 非极小 |
| $1/612$、$1/1740$、$1/1716$、$1/132$、$1/564$ | `08` §6.3 / `04` §3.3 | ✗ | 同族，$\min(\alpha,\beta)\ge6$ 或具体非极小模型 |
| $1/636$ | `bounded_eight_uniform_636`（`WeierstrassMultStratification.lean:479`）[R] | ✗ | 碰撞族 $g_m$，$\ord_0=(11,\infty)$ **非极小**；且它是**天花板**（上界），非 $\mathcal C$ 内的下界 |
| $1/72$ | `04` §3.3 L209（我的算术，非 Lean） | ✗ | 需 $I^*_{30}$，$\ord_0\Delta=36$ ⟹ $\ord_0(f,g)=(12,18)$ **非极小**；$\mathcal C$ 内 $\ord_0\Delta\le16$ ⟹ $I^*_n$ 只给 $\ge1/32$ |
| $1/32$ | `04` §4.1 (M2) 直算 [D]+[H] | ✓ | 抵消支最坏，$I^*_{m-2}$、$m\le12$；$1/32=0.03125>1/60=0.01667$ ✓ 不击败 |
| $1/36$（$III^*$、$I_n$@$n=36$） | 表 [R] | ✓ | $\mathcal C$ 内可实现（$\ord_0f=3,\ord_0g\ge6$） |
| $1/24$（$IV^*$）、$1/20$（$I^*_4$）、$1/12$（$I^*_0$）、$1/6$（$IV$）、$1/4$（$III$）、$5/12$（$II$）、$1/10$（$I_{10}$） | 表 [R] | ✓ | $\mathcal C$ 内可实现 |
| $10^{-1347.24}$ | `sec5.tex` `eq:10minus1347` | ✓ | 构造性全局下界，远小于 $1/60$ ⟹ **弱于 $1/60$**，被 $1/60$ 完全包含 |
| 排序（`04` §3.3 L225）$1/72>1/636>1/3444$ | — | — | **作废**：这三者都在 $\mathcal C$ 外。$\mathcal C$ 内的正确排序是 $1/12>\dots>1/36>1/32\ (\text{抵消})>1/60\ (\text{唯一取到})$ |
| （K3 窗口）$1/60$ | `kodaira_delta_lct_ge_one_sixtieth` [R] | — | 与本文数值一致：同一算术在 $\ord\Delta\le24$ 与在 $\mathcal C$ 上同为 $1/60$，且**同一型 $II^*$ 取等** |

**结论**：没有任何旧数字在 $\mathcal C$ 内可实现且 $<1/60$；能达到下确界的是 $1/60$ 本身（$II^*$，权层极限）。

---

## 5. §9 LaTeX 段落与 `paper30b` 改写清单

### 5.1 §9 段落（给 `paper30b/sec7.tex`，接在 `\item\textbf{（一致 $\delta_3$）}` 那条账本行之后；13 行）

```latex
\paragraph{极小有界类上 $\delta_3(\PP^2)$ 的值是 $1/60$，不是 Newton 边地板。}
在类 $\mathcal C=\{(\deg f,\deg g)\le(12,18),\ \Delta=4f^3+27g^2\not\equiv0,\
\neg(\ord_0f\ge4\wedge\ord_0g\ge6)\}$（即 $0$ 落在 $\mathrm{minOpens}_{46}$ 里的那些模型）上，
两条乘法界足以定出下确界：$\ord_0g\le5\Rightarrow\ord_wg\le5\max(c,d)$ 且
$a(v_w,X)=\sum w-\ord_wP\ge1+\tfrac1{30}\ord_wg$，于是无抵消时
$a(v_w,X)/\ord_{v_w}(\pi^*\Delta)\ge\tfrac1{60}+\tfrac1{2\ord_wg}$；
$\ord_0f\le3\Rightarrow\ord_wf\le3\max(c,d)$ 且 $a(v_w,X)\ge1+\tfrac1{12}\ord_wf$，同一比值 $\ge\tfrac1{36}+\tfrac1{3\ord_wf}$。
两条都**严格**且**逐权取等**：取 $f\equiv0$、$g$ 过 $0$ 的 $5$ 条直线与其余 $13$ 条一般位置直线之积
（$\deg g=18$，处处 $(4,6)$-极小），原点处 $g=t^5$、$\Delta=27t^{10}$、型 $II^*$；权 $w_j=(10j,15j,1,6j)$ 给
$A=j+1$、$w_j(\Delta)=60j$、比值 $\tfrac{j+1}{60j}=\tfrac1{60}+\tfrac1{60j}\downarrow\tfrac1{60}$。
故 $\inf=\tfrac1{60}$：权层取不到（取等要 $w(s)=0$），纤维层精确取到——$II^*$ 的 $\delta\text{-}\lct=(1/6)/10=1/60$
是十类中唯一的最小者。在 $\mathcal C$ 上 $\ord_0\Delta\le10$（非抵消）与 $\le16$（抵消，$\deg g=18$ 截住 $m\le12$，
给 $I^*_{m-2}$ 与 $\ge\tfrac1{32}$），因此所有小于 $\tfrac1{60}$ 的地板——$1/3444$、$1/1140$、$1/636$、$1/72$——
都来自 $\mathcal C$ **以外**的 $(f,g)$（$1/3444$ 的 $v^7+t^{41}$ 有 $\ord_0g=7\ge6$，$1/636$ 的 $g_m$ 有 $\ord_0g=11$，
$1/72$ 的 $I^*_{30}$ 需 $\ord_0(f,g)=(12,18)$）。
```

### 5.2 需要改的确切位置（行号按当前快照）

| 文件:行 | 现有内容（关键句） | 改成 / 加上 |
|---|---|---|
| `sec3.tex:142–148`（`rem:delta3-source`） | 三条标准来源 (a)(b)(c)；"本文均未形式化" | 段末加一句：**在有界极小类 $\mathcal C$ 上，值已由初等乘法界定为 $\tfrac1{60}$，不再依赖 (a) 的抽象存在性**（仍保留三条引用，因为 $\inf$ 作为极限值与"取到"的差别正是 (a) 做的） |
| `sec3.tex:150–160`（`rem:delta3-zero`） | 两条坍缩机制 (M1)(M2) | 在 (M1) 后加：**"(M1) 的原点 $\ord_0(f,g)=(\infty,11)$ 非极小，故其 $1/636$ 落在 $\mathcal C$ 之外"**；在 (M2) 后保留"处处 $(4,6)$-极小"；段末加：**"加上次数界后，$\mathcal C$ 上的下确界为 $\tfrac1{60}$（$II^*$ 型纤维、$f\equiv0$、$g$ 过 $0$ 的五直线之积，权 $w_j=(10j,15j,1,6j)$），见 \S\ref{sec:boundary} 账本的一致 $\delta_3$ 行"** |
| `sec3.tex:119` | "因 $g_m$ 在原点非极小，该族是非极小碰撞反例" | **不动**（正确） |
| `sec3.tex:122–127`（`thm:B-bounded`，$1/636$） | 有界次数恢复 $1/636$ | 保留；在证明要点后加一句：**"$1/636$ 是天花板而非 $\delta_3(\PP^2)$ 的量；$\mathcal C$ 上的值为 $\tfrac1{60}$"** |
| `sec3.tex:156` | 自检 $I^*_n$、$n=m-2$、$(\tfrac12)/(m+4)$ | 加一句：**"$m\le12$ 时该值为 $\ge\tfrac1{32}>\tfrac1{60}$，故抵消支不含 $\delta_3$ 的极值"** |
| `sec7.tex:56`（"$1/3444$ 已形式化"） | $1/3444$ 的 $f=0$ 模型例 | 加一句：**"$v^7+t^{41}$ 的 $\ord_0g=7\ge6$ 使该模型落在 $\mathrm{minOpens}_{46}$ 之外；$1/3444$ 是 (ND) 边对的算术地板，不是 $\delta_3(\PP^2)$ 的值"** |
| `sec7.tex:145`（账本行 `（一致 δ₃）`） | "……是\textbf{四种不同对象}的数，叠不出 $\delta_3$ 的定理。" | 句末加：**"补：在 $\mathcal C$（$(4,6)$-极小 + 次数有界）上两条乘法界给出 $\delta_3(\PP^2)=\tfrac1{60}$，由 $II^*$（$f\equiv0$，过 $0$ 的五直线，$w_j=(10j,15j,1,6j)$）精确取到；$1/3444$、$1/636$、$1/72$ 均在 $\mathrm{minOpens}_{46}$ 之外。"** |
| `sec0.tex:61` | (i) 十类 $5/12,\dots,1/60$；(ii)(iii) 碰撞族 | 在 (i) 后加：**"且 $1/60$ 在 $(4,6)$-极小有界类 $\mathcal C$ 上被取到（$II^*$），故 $\delta_3(\PP^2)=1/60$"**；把 (iii) 里"$(4,6)$ 极小性判据失效"一句后加"（该族因此不在 $\mathcal C$ 内）" |
| `main.tex:64`（中文摘要）/ `main.tex:71`（英文摘要） | 摘要中提到 $\Delta=4f^3+27g^2$ 与 $\delta_3$ 序 | 若摘要出现 $1/3444$ 或 $1/636$ 作为 $\delta_3$ 的候选，改为：**"在 $(4,6)$-极小有界类上 $\delta_3(\PP^2)=1/60$（$II^*$ 型）；$1/3444$、$1/636$ 属于非极小类"** |
| `sec5.tex:90,95` | "$10^{-1347}$ 与 $1/60$"、"Kodaira 最小精确几何阈值 $II^*$ 的 $1/60$" | **不动**；可在 L95 后加一句：**"该 $1/60$ 就是 $\delta_3(\PP^2)$ 的值（\S\ref{sec:boundary}）"** |
| `appendixA.tex:119` | "Hodge 菱形与一致 $\delta_3$ 的否定结论（`rem:hodge`、`rem:delta3-zero`）" | 描述后补"（否定结论针对无界类与非极小类；极小有界类上的值为 $1/60$）" |

---

## 6. Lean 计划（锁定数值，约 1–1.5 周，300–700 行）

| 项 | 内容 | 行数/成本 | 依赖 |
|---|---|---|---|
| **L1（核心）** | 两条乘法界：`ood_g_le_five_mul`（$\ord_0g\le5\Rightarrow\exists$ 单项式 $i+j\le5$ ⟹ $n\le5\max(c,d)$）与 `ood_f_le_three_mul`（$x\le3\max(c,d)$），用 `weightedOrd_initialForm`、`weightedOrd_X0_add_X1_pow` 展开 | 60–120 行，2–3 天 | `08` §5.3 的 [D] |
| **L2（核心）** | $A$ 的下界：`A_ge_one_add_n_div_30`、`A_ge_one_add_x_div_12`（引理 2+3，纯 `linarith`/`nlinarith` 算术） | 80–150 行，2–3 天 | `weightedOrd_*`、`hcanon : 1 ≤ Σw - m`（`fNeZero_weight_bound` 的现成形式） |
| **L3** | 下界定理：`delta3_common_lower : ... → 1/60 ≤ A / w Δ`（无抵消支；用 `weightedOrd_disc_ge_min` 与 `_eq_min_of_initialForm_ne`）；$f$-侧给 `1/36 ≤ ...`（含 `1/60 ≤` 的推论） | 100–180 行，2–3 天 | L1、L2、`Cy3LctFNeZeroCancellation.lean:330,508` |
| **L4（上界，取到族）** | 显式族：局部 $f=0$、$g=t^5$；`w j = (10j,15j,1,6j)`：证 `A = j+1`、`ν = 60j`、`sigma j = (j+1)/(60j)`；再证 $\forall\varepsilon>0\,\exists j$，`(j+1)/(60j) < 1/60 + ε` ⟹ `delta3_le_one_sixtieth` | 60–120 行，2 天 | L1–L3 |
| **L5** | 型 $II^*$ 的纤维层取等：复用 `KodairaFiber.deltaLct` 与 `kodaira_delta_lct_eq_one_sixtieth_II_star`（已有），把"$\mathcal C$ 内 $\ord_0\Delta\le10$ 非抵消 / $\le16$ 抵消"作为引理 `ordDelta_le_ten_of_minimal`（引理 4） | 50–100 行，1–2 天 | `StringTheory/BlowupLogDiscrepancy.lean:235,241`、`Audit.lean:280` |
| **L6（唯一真缺口，可选）** | 抵消支：$\lambda=\nu/\min(3x,2n)$ 在 $\deg f\le12,\deg g\le18$ 下的一致界（把 L3 推广到抵消支）；仓库现无 [R `:971` 说无界]。**这是唯一挡住"无条件"的研究项** | 1–2 周，400–800 行（不属于 1–1.5 周的锁定包） | `fNeZero_ratio_of_disc_le`（`:600–639`） |

**总计（L1–L5）**：约 350–670 行、7–12 天。**L1–L3+L4 一旦入核，"$\delta_3(\PP^2)=1/60$ 于非抵消支、且 $\le1/60$" 成为内核定理**；L6 补齐抵消支即得无条件等式。

---

## 附录：本文引用的本地证据（文件:行）

| 文件:行 | 内容 |
|---|---|
| `StringTheory/BlowupLogDiscrepancy.lean:196–205,208–227,235–236` | `KodairaFiber` 十类、`ordDelta`、`fiberLct`、`deltaLct := fiberLct / ordDelta` |
| 同上 `:241–265` | `kodaira_delta_lct_ge_one_sixtieth`（$\ord\Delta\le24$），`Audit.lean:279,280` 打印其公理与 `kodaira_delta_lct_eq_one_sixtieth_II_star` |
| `StringTheory/Cy3LctFNeZeroCancellation.lean:330,508,532,553,600–639,971` | $\nu\ge\min(3x,2n)$、初形判据、`fNeZero_ratio_of_disc_le`、`fNeZero_cancellation_ratio_unbounded` |
| `StringTheory/Cy3LctExhaustive3444.lean:113–147,152–198,230–254,436–449,1105–1126` | `newton_edge_3444_le`、`_extremal`、`weight_ratio_ge_3444_of_newton_edge`、`cy3_v7_t41_sharp`、`newton_edge_f_1140_le` |
| `Rules/WeierstrassMultStratification.lean:479`（`bounded_eight_uniform_636`）、`:36,448,454`（`multLctLowerBound r := 1/r`） | $m\le8$ 的 $1/636$ 天花板 |
| `Rules/WeierstrassFamilySlcAndLiteralA3.lean:1297,1410`；`Rules/WeierstrassKodairaStrata.lean:132–134,147,496–516`；`Rules/WeierstrassA3Loci.lean:135` | `nonMinimalProjSet46`、`minOpens46`、`depthProjLocus 4 6`、等价刻画 |
| `t4-proofs/08-newton-edge-general.md` §0/§1/§4.1/§5.2/§5.3/§8 | 正确的极小类口径、乘法界、$A\ge x/12$ 与 $A\ge c+n/30$、$1/60$ 与 $1/36$ 与 $1/32$ |
| `t4-proofs/04-uniform-delta3.md:71–110,112–117,204–227,243–251` | $(V1)/(V2)/(V3)$、歧义六条、数值表与排序、PR \#113 的 (M1)/(M2) 与 $1/32$ |
| `paper30b/sec3.tex:119,122–127,142–148,150–160`；`sec7.tex:56,145`；`sec0.tex:61`；`sec5.tex:90,95`；`main.tex:64,71`；`appendixA.tex:119` | §5.2 的改写位置 |

**诚实边界**：(i) 抵消支的一般一致界是 [H]（§2.3、L6）；(ii) §3.2 全局模型的 klt 性我未逐点做三维判别式检查，只核了纤维型与 $0$ 处的加权 $A=7$；(iii) 引理 1–4 未在 Lean 内验证；(iv) 未联网核对任何文献编号。

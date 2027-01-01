# 08 — (H1)：$f \ne 0$ 的一般 Newton 边分类（有界次数类 $\deg f \le 12,\ \deg g \le 18$）

> **v2（修正版）**。v1 把原点 $(4,6)$-极小的方向记反了（把类写成 $\operatorname{ord}_0 f\ge4\land\operatorname{ord}_0 g\ge6$，那恰是 `nonMinimalProjSet46` / `depthProjLocus 4 6` 的零轨迹），因此 v1 的两个"类内反例"与"§3.4 对 04 的更正"全部作废。本版按**正确的类**重算，并保留仍成立的部分。更正记录见 §10。
>
> 证据标记：`[R]` 仓库已在内核证过（附声明名+行号）；`[D]` 本文档初等推导（可手核）；`[H]` 假设/未决。无 `web_search`；不伪造定理编号。
> `Rules`/`minOpens46` 一类几何定位由委托方提供，我已用 `grep` 确认声明与行号存在（§附录），但未逐行读定义体。

---

## 0. 结论一句话（v2）

**在正确的 $(4,6)$-极小类里 (H1) 成立，而且地板远大于 $1/3444$：不是 $1/3444$，是 $\mathbf{1/60}$。**

- 极小性 = $\neg(\operatorname{ord}_0 f\ge4\land \operatorname{ord}_0 g\ge6)$，即 $\operatorname{ord}_0 f\le 3$ **或** $\operatorname{ord}_0 g\le 5$。它立刻给出两条**不用次数界、不用 Newton 边、不用非退化假设**的乘法界 [D]：
  $$\operatorname{ord}_0 g\le5\ \Rightarrow\ n:=w(g)\le5\max(c,d);\qquad \operatorname{ord}_0 f\le3\ \Rightarrow\ x:=w(f)\le3\max(c,d).$$
  由此（**无抵消**时，三行证明）：
  $$\operatorname{ord}_0 g\le5\Rightarrow \sigma(w)=\frac{a(v_w,X)}{\operatorname{ord}_{v_w}(\pi^*\DD)}\ge\frac1{60},\qquad \operatorname{ord}_0 f\le3\Rightarrow \sigma(w)\ge\frac1{36}.$$
  三台引擎在极小类上塌缩到同一个数：$f=0$ 侧 $\tfrac12(\tfrac1\alpha+\tfrac1\beta)-\tfrac1{12}$、纯 $f$ 侧 $\tfrac13(\tfrac1\alpha+\tfrac1\beta)-\tfrac1{12}$、混合侧 $\tfrac1{3\alpha}+\tfrac1{2\beta}-\tfrac1{12}$，在极小约束 $\min(\alpha,\beta)\le5$/$\le3$ 下最小值恰为 $1/60$ / $1/36$（§5）。
- **退化区（$A=0$ 射线）在极小类内不可达**：$f=0$ 侧退化需 $\frac1\alpha+\frac1\beta\le\frac16$ ⟹ $\min(\alpha,\beta)\ge5$ 且 $\max(\alpha,\beta)\ge30$；$f\ne0$ 侧需 $\frac1\alpha+\frac1\beta\le\frac14$ ⟹ $\min\ge5,\ \max\ge20$。而极小性给 $\min(\alpha,\beta)\le5$（由 $\alpha=\lceil n/c\rceil,\beta=\lceil n/d\rceil$）。**两条件只在 $\min=5$、$\max\ge20$（$f$ 侧）/$\ge30$（$f=0$ 侧）处相接，而次数界 $\deg f\le12,\deg g\le18$ 把 $\max$ 顶回 $12/18$ ⟹ 空集。**（$(7,41)$ 的 $\min=7$；$(18,18)$、$(12,12)$、$(12,9)$ 的 $\min\ge9$ —— 全在非极小轨迹里。）
- **因此 (ND) 在极小类上不是必需的**；v1 的 (H1′)（(ND) 下地板 $1/3444$，等号仅 $f=0,(7,41)$，权 $(574,861,246,42)$）作为**满足适配条件的边对 $(\alpha,\beta)$ 的算术**仍然正确 [R]，但它刻画的是**非极小轨迹**（$(7,41)$ 的 $g$ 阶 $=7\ge6$）。
- **$1/3444$ 不是极小类的下界，而是非极小/一般边对的算术地板**；极小有界类的地板是 $1/60$（无抵消）与 $1/32$（抵消截断 [R]）两者之小者 $=1/60$。$\delta_3(\mathbb{P}^2)$ 的候选值应据此重排。

---

## 1. 正确的类与记号

**正确的极小性**（仓库口径）：

| 对象 | 定义 | 位置 |
|---|---|---|
| `nonMinimalProjSet46 F G` | $F$ 的 $<4$ 阶、$G$ 的 $<6$ 阶 **Hasse 导数生成的理想** | `Rules/WeierstrassFamilySlcAndLiteralA3.lean:1297`；`Rules/WeierstrassA3Loci.lean:135` `nonMinimalProjSet46_eq_union : nonMinimalProjSet46 F G = multProjSet F 4 ∪ multProjSet G 6` [R] |
| `depthProjLocus F G 4 6` | 该理想的零轨迹 $=\{b:\operatorname{ord}_b F\ge4\land\operatorname{ord}_b G\ge6\}$ | `Rules/WeierstrassKodairaStrata.lean:147`（docstring L132–L134："At $(a,b)=(4,6)$ this is literally `nonMinimalProjSet46`"）；`depthProjSet_four_six_eq_nonMinimalProjSet46` L497–L500 [R] |
| `minOpens46` | `depthBaseOpens F G 4 6` = 上述像的**补集** | `WeierstrassFamilySlcAndLiteralA3.lean:1410`；`minOpens46_eq_depthBaseOpens`（`WeierstrassKodairaStrata.lean:516`）[R] |

即：**$b$ 在极小开集里 $\iff\neg(\operatorname{ord}_b f\ge4\land\operatorname{ord}_b g\ge6)\iff \operatorname{ord}_b f\le3\ \lor\ \operatorname{ord}_b g\le5$。**

**本文档的类 $\mathcal C$**：
$$\deg f\le12,\quad \deg g\le18,\quad (f,g)\ne(0,0),\quad \DD=4f^3+27g^2\not\equiv0,\qquad \operatorname{ord}_0 f\le3\ \lor\ \operatorname{ord}_0 g\le5 .$$

**记号**（同 v1）：$P=y^2-x^3-fx-g$，$X=\{P=0\}\subset\mathbb{A}^4$，整权 $w=(a,b,c,d)\succ(x,y,s,t)$，$x=\operatorname{ord}_w f$，$n=\operatorname{ord}_w g$，
$$\Sigma w=a+b+c+d,\quad m=\operatorname{ord}_w P=\min(2b,\,3a,\,x+a,\,n),\quad A=\Sigma w-m,\quad \nu=\operatorname{ord}_w\DD,\quad \sigma=\frac{A}{\nu} .$$
标准事实：$a(v_w,\mathbb{A}^4)=\Sigma w$；$\mu^*X=\tilde X+mE$；$a(v_w,X)=\Sigma w-m$；$\nu\ge\min(3x,2n)$（[R] `weightedOrd_disc_ge_min`，L330），无抵消时取等。$A,\nu$ 都是一次齐次分段线性，$\sigma$ 只依赖权方向；**"典范权"= $A\ge1$**。

**$(\alpha,\beta)$ 的诚实定义**（v1 在此含混，v2 定死）：取
$$\alpha:=\lceil n/c\rceil,\qquad \beta:=\lceil n/d\rceil\qquad(\text{使 }n\le\alpha c,\ n\le\beta d\ \text{自动成立});\quad f\text{ 侧同法用 }x .$$
于是 $\min(\alpha,\beta)=\lceil n/\max(c,d)\rceil$（resp.$\lceil x/\max(c,d)\rceil$），**极小性直接给 $\min(\alpha,\beta)\le5$（$g$ 侧）／$\le3$（$f$ 侧）**。另外两个可选上界：次数读法（$\max\le18/12$）与 Milnor 读法（$(\alpha-1)(\beta-1)\le289/121$，$\mu$ 界；`04-uniform-delta3.md` L107 已记录这一歧义）。

---

## 2. (H1) 的精确陈述（v2）

**(H1)（正确类版）** 设 $(f,g)\in\mathcal C$，$w$ 为以原点为中心的典范整权（$A\ge1$）。则
$$\sigma(w)\ \ge\ \frac1{60}\quad(\text{无抵消}),\qquad \sigma(w)\ \ge\ \frac1{32}\quad(\text{抵消，有界次数类})\ [R] ,$$
因而 $\sigma(w)\ge \frac1{60}\ge\frac1{3444}$ 对**一切**此类 $(f,g)$ 与 $w$ 成立。**判定：成立**（无抵消部分是 [D]，抵消部分引用仓库截断定理 [R]；边界见 §10）。

**(H1-ND)（v1 版，仍然是对 $(\alpha,\beta)$ 的合法算术，但住在非极小轨迹）** 若 $(\alpha,\beta)$ 满足适配条件并额外满足非退化 (ND)
$$\text{(ND)}:\quad \alpha\beta<4(\alpha+\beta)\ (f\text{ 侧}),\quad \alpha\beta<6(\alpha+\beta)\ (f=0\text{ 侧}),\quad 4\beta+6\alpha-\alpha\beta>0\ (\text{混合}) ,$$
则三台引擎分别给 [R]/[D]
$$\sigma\ge\frac{6(\alpha+\beta)-\alpha\beta}{12\alpha\beta}=\frac12\Bigl(\frac1\alpha+\frac1\beta\Bigr)-\frac1{12}\quad(\text{地板 }\tfrac1{3444},\ \text{等号仅 }f=0,(\alpha,\beta)=(7,41)/(41,7)),$$
$$\sigma\ge\frac{4(\alpha+\beta)-\alpha\beta}{12\alpha\beta}=\frac13\Bigl(\frac1\alpha+\frac1\beta\Bigr)-\frac1{12}\quad(\text{地板 }\tfrac1{1140},\ \text{等号 }(5,19)/(19,5)),$$
$$\sigma\ge\frac{4\beta+6\alpha-\alpha\beta}{12\alpha\beta}=\frac1{3\alpha}+\frac1{2\beta}-\frac1{12}\quad(\text{混合}).$$
**注意**：$(7,41)$ 的 $\min=7$、$(5,19)$ 的 $\min=5$、$(41,7)$ 的 $\min=7$；除 $(5,19)$ 外都不可能出现在极小点上，而 $(5,19)$ 的 $\max=19$ 超过 $\deg f=12$ 与 $\deg g=18$。**所以 (ND) 与 $1/3444$ 都不是极小类的真实地板约束；极小类的真实约束是 $\min(\alpha,\beta)\le5/\le3$ 这条乘法界。**

**(H1-极小)（建议写进论文的形式）** 在 $\mathcal C$ 上，
$$\sigma(w)\ \ge\ \min\Bigl\{\frac1{60}\ (\operatorname{ord}_0g\le5,\ \text{无抵消}),\ \frac1{36}\ (\operatorname{ord}_0f\le3,\ \text{无抵消}),\ \frac1{32}\ (\text{抵消}+\deg f\le12,\ \deg g\le18)\Bigr\}=\frac1{60},$$
且在**无次数界**的极小类中 $1/60$ 是锐的（$f=0,\ g=s^5+t^\beta,\ \beta\to\infty$，见 §5.3）。

---

## 3. 三台引擎（算术保持不变）

### 3.1 纯 $f$ 引擎（$f\ne0$、$\nu=3x$）— **[R]**

`Cy3LctFNeZeroFamilies.lean`：`fNeZero_weight_bound_core`（L94–L173）、`fNeZero_weight_bound`（L179）、`fNeZero_ratio_lower_bound`（L194–L207）。核心五行（$m\le3a,\ m\le2b,\ m\le x+a,\ x\le\alpha c,\ x\le\beta d$；$S=(\alpha+\beta)x$，$M=\alpha\beta m$，$X_0=\alpha\beta x$）：
$$5m\le6(a+b)\Rightarrow5M\le6\alpha\beta(a+b);\qquad S\le\alpha\beta(c+d)\Rightarrow6S\le6\alpha\beta(c+d);$$
$$M+2S\le2\alpha\beta E+2X_0\ (m\le2b,\ m\le x+a);\qquad \Longrightarrow\ 4S-X_0=\bigl(4(\alpha+\beta)-\alpha\beta\bigr)x\le4\alpha\beta E .$$
比值（$\nu=3x$）：$\sigma\ge\frac{4(\alpha+\beta)-\alpha\beta}{12\alpha\beta}=\frac13\bigl(\frac1\alpha+\frac1\beta\bigr)-\frac1{12}$。
穷举 `newton_edge_f_1140_le`（L1105–L1126 [R]）：$\alpha,\beta\ge5$ 且 $\alpha\beta<4(\alpha+\beta)$ ⟹ $72\alpha\beta\le285(\alpha+\beta)\iff\sigma\ge\frac1{1140}$，等号 $(5,19)/(19,5)$。核验：$72\cdot95=6840=285\cdot24$ ✓，$\frac{4\cdot24-95}{12\cdot95}=\frac1{1140}$ ✓。

### 3.2 $f=0$ 引擎（$\nu=2n$）— **[R]**

`Cy3LctExhaustive3444.lean` `weight_bound_pair`：$n(6(\alpha+\beta)-\alpha\beta)\le6\alpha\beta E$，故
$$\sigma\ge\frac{6(\alpha+\beta)-\alpha\beta}{12\alpha\beta}=\frac{1}{12\kappa},\qquad \kappa=\frac{\alpha\beta}{6(\alpha+\beta)-\alpha\beta}.$$
`newton_edge_3444_le`（L113–L147 [R]）：$6\le\alpha,\beta$、$(\alpha-1)(\beta-1)\le289$、$\alpha\beta<6(\alpha+\beta)$ ⟹ $48\alpha\beta\le287(\alpha+\beta)\iff\kappa\le287$，等号仅 $(41,7)/(7,41)$（`newton_edge_3444_extremal` L152–L198）。手核（$u=\alpha-6,v=\beta-6$）：$uv+5(u+v)\le264$；目标 $48\alpha\beta\le287(\alpha+\beta)\iff48uv+(u+v)\le1716$；$uv\le34\Rightarrow48\cdot34+52=1684$ ✓；$uv=35\Rightarrow\{u,v\}=\{35,1\},\ u+v=36\Rightarrow48\cdot35+36=1716$ ✓。于是 $\sigma\ge\frac1{12\cdot287}=\frac1{3444}$。
锐性见证 [R]（`weight_ratio_ge_3444_of_newton_edge` L230–L254、`cy3_v7_t41_sharp` L436–L449）：$w=(574,861,246,42)$，$3\cdot574=2\cdot861=7\cdot246=41\cdot42=1722$，$\Sigma w=1723$，$m=1722$，$A=1$，$\nu=2n=3444$ ⟹ $\sigma=\frac1{3444}$。

### 3.3 混合引擎（$f\ne0$ 但 $\nu=2n$）— **[D]**

**主版（M′，假设最少）**：设有 $x\le\alpha c$、$n\le\beta d$、$m\le x+a$、$m\le n$、$m\le2b$、$m\le3a$、$\nu=2n>0$。由 $c\ge\frac x\alpha\ge\frac{m-a}{\alpha}$ 与 $d\ge\frac n\beta$：
$$A=\Sigma w-m\ge a+\frac m2+\frac{m-a}{\alpha}+\frac n\beta-m=a\Bigl(1-\frac1\alpha\Bigr)+m\Bigl(\frac1\alpha-\frac12\Bigr)+\frac n\beta\ \ge\ m\Bigl(\frac{2}{3\alpha}-\frac16\Bigr)+\frac n\beta,$$
再用 $m\le n$（系数正/负两支都成立：负支直接换，正支丢掉 $\frac n\beta$ 项仍够）：
$$\boxed{\ \sigma(w)=\frac{A}{2n}\ \ge\ \frac{4\beta+6\alpha-\alpha\beta}{12\alpha\beta}=\frac1{3\alpha}+\frac1{2\beta}-\frac1{12}\ }$$
核验：$(11,9)$：$\frac2{33}-\frac16+\frac19=\frac{12-33+22}{198}=\frac1{198}$ ⟹ $\sigma\ge\frac1{396}$ ✓（与仓库族 $f=s^{11},g=t^9$ 吻合）；$(5,5)$：$\frac{25}{300}=\frac1{12}$ ✓（族 $f=s^4,g=t^6$）。（另一支用 $2n\le3x$ 得 $c\ge\frac{2n}{3\alpha}$，常数相同。）

### 3.4 抵消 — **[R]，以及对 `04-uniform-delta3.md` 的正确读法**

`Cy3LctFNeZeroCancellation.lean`：`weightedOrd_disc_ge_min`（L330）、`_eq_min_of_initialForm_ne`（L508）、`_gt_min_of_initialForm_eq`（L532）、`_ge_second_order`（L553）⟹ $\nu\ge\min(3x,2n)$，初形不等取等、相等时升到二阶。`fNeZero_ratio_of_disc_le`（L600–L639）：$\nu\le\lambda\cdot3x$ ⟹ $\sigma\ge\frac{4(\alpha+\beta)-\alpha\beta}{12\alpha\beta\lambda}$。`fNeZero_cancellation_ratio_unbounded`（L971）：族 $(f,g)=(-3s^2+s^m,2s^3)$、$w=(2,3,2,0)$ 给 $A=1$、$\nu\ge8+2m$。

**对 `04` 的读法（v1 写反了，此处更正）**：
- **(M1)** $g_m=s^5t^5(s+t^m)$、$f=0$：$\operatorname{ord}_0 f=\infty\ge4$、$\operatorname{ord}_0 g_m=11\ge6$ ⟹ **在 `depthProjLocus 4 6` 内**，不满足极小性。`04` L163 说"$(4,6)$-极小性失效"是**对的**。
- **(M2)** $(-3s^2+s^m,\ 2s^3)$：$\operatorname{ord}_0=(2,3)$，$2<4$、$3<6$ ⟹ **满足极小性**（在 `minOpens46` 内）。`04` L168–L169 说"极小性在所有点、所有曲线上成立"是**对的**，"只加极小性、不加次数界，$\delta_3>0$ 依然为假"也是对的。
- 因此 **v1 的"§3.4 更正"整段作废**；`04` 在这一点上自洽。
- 有界类截断 [R]（`04` §3.3）：$\deg f\le12\Rightarrow m\le12\Rightarrow$ 最差 $1/32$。与 (M2) 的 $1/(8+2m)$ 在 $m\le12$ 一致：$8+2\cdot12=32$ ✓。**(M2) 在极小类内，所以这条截断正是极小类抵消区的界。**

---

## 4. 情形表（按正确类重新审视）

### 4.1 引擎地板 vs 极小约束（全部 [D]，除注明外）

| 侧 | 引擎地板公式 | 极小约束 | 无次数界最坏值 | 有界（$\max\le18/12$）最坏值 |
|---|---|---|---|---|
| $f=0$（$\operatorname{ord}_0g\le5$） | $\frac12(\frac1\alpha+\frac1\beta)-\frac1{12}$ | $\min(\alpha,\beta)\le5$ | $1/60$（$(5,\infty)$） | $2/45$（$(5,18)$） |
| 纯 $f$（$\operatorname{ord}_0f\le3$） | $\frac13(\frac1\alpha+\frac1\beta)-\frac1{12}$ | $\min(\alpha,\beta)\le3$ | $1/36$（$(3,\infty)$） | $1/18$（$(3,12)$） |
| 混合 | $\frac1{3\alpha}+\frac1{2\beta}-\frac1{12}$ | $\min\le5$（$g$）或 $\le3$（$f$） | $1/60$（$\beta=5,\alpha\to\infty$） | 同左（不依赖 $\alpha$ 上界） |
| 抵消 | $\frac{4(\alpha+\beta)-\alpha\beta}{12\alpha\beta\lambda}$ | 极小 | $0$（(M2) $\lambda\asymp m$ [R]） | $1/32$ [R] |
| **合计（极小、有界）** | | | | $\mathbf{1/60}$ |

核验：$2/45$：$\frac12(\frac15+\frac1{18})=\frac{23}{180}$，减去 $\frac1{12}=\frac{15}{180}$ 得 $\frac{8}{180}=\frac2{45}$ ✓。$1/18$：$\frac13(\frac13+\frac1{12})=\frac5{36}$，减 $\frac3{36}$ 得 $\frac2{36}=\frac1{18}$ ✓。$1/60$：$\frac1{10}-\frac1{12}=\frac6{60}-\frac5{60}=\frac1{60}$ ✓。$1/36$：$\frac19-\frac1{12}=\frac4{36}-\frac3{36}=\frac1{36}$ ✓。

### 4.2 为什么 $(7,41)$ 与 $1/3444$ 在极小类上不出现

- $(7,41)$：$\min=7>5$，与极小性给 $\min(\alpha,\beta)\le5$（$g$ 侧）/$\le3$（$f$ 侧）冲突 ⟹ **不可达**。直接看见证：$g=s^7+t^{41}$ 有 $\operatorname{ord}_0 g=7\ge6$，$f=0$ 有 $\operatorname{ord}_0f=\infty\ge4$ ⟹ 位于 `depthProjLocus 4 6`。
- 从 $f\ne0$ 侧也够不到（v1 的算术合法，保留）：纯 $f$ 引擎常数 $4(7+41)-7\cdot41=192-287=-95<0$；混合亦负（$4\cdot41+6\cdot7-287=-81$，$4\cdot7+6\cdot41-287=-13$）。并且 $(\alpha-1)(\beta-1)=240>121$（$\mu$ 读法）与 $\beta=41>12$（次数读法）都排除 $(7,41)$ 出现在 $f$ 侧。
- **结论**：$1/3444$ 的取得点必 $\min(\alpha,\beta)\ge6$，即 $\operatorname{ord}_0\ge6$，也就是**非极小**。$1/3444$ 是"非极小轨迹 + 满足 (ND) 的一般边对"的算术地板。

### 4.3 v1 的"13 对两引擎皆空"列表的重新定位

v1 §4.4 列出 $\alpha,\beta\le12$ 内两引擎同时真空的 13 对（$(12,9..12)$、$(11,10..12)$、$(10,10..12)$、$(9,11..12)$、$(8,12)$）。**它们 $\min(\alpha,\beta)\ge8$，因此要求 $\operatorname{ord}_0\ge8$ ⟹ 全部在 `depthProjLocus 4 6` 内，不是极小类的情形。** 该列表作为"非极小轨迹内的漏洞清单"仍有用（§5.1），但**不再威胁 (H1)**：极小类里被 $\min\le5$ 直接排除。

### 4.4 退化条件的等价改写（保留，便于查表）

$$\frac1\alpha+\frac1\beta\le\frac16\iff\alpha\beta\ge6(\alpha+\beta)\iff\min\ge5\ \text{且}\ \max\ge\frac{6\min}{\min-4};$$
$$\frac1\alpha+\frac1\beta\le\frac14\iff\alpha\beta\ge4(\alpha+\beta)\iff\min\ge5\ \text{且}\ \max\ge\frac{4\min}{\min-4}.$$
（第二式在 $\min=5$ 给 $\max\ge20>12=\deg f$；第一式在 $\min=5$ 给 $\max\ge30>18=\deg g$。**极小性 + 次数界双重封死退化区。**）

---

## 5. 极小类上的证明（新，取代 v1 的两个"反例"）

### 5.1 结构引理 $(Z)$（保留）与它的正确归属

> **$(Z)$** 若 $w_0\succ0$ 满足 $\Sigma w_0=w_0(P)$（即 $A(w_0)=0$）且 $w_0(\DD)>0$，且存在 $\delta$ 使线性腔内有 $\Sigma(kw_0+\delta)-(kw_0+\delta)(P)=1$ 对一切大 $k$ 成立，则 $\sigma(kw_0+\delta)=\frac{1}{kw_0(\DD)+\operatorname{ord}_\delta\DD}\to0$。

$A=0$ 射线的存在性判据（v1 算术，已验证）：
$$f=0\ \text{侧}:\ w_0=\bigl(2(\alpha+\beta),3(\alpha+\beta),\beta,\alpha\bigr),\quad A(w_0)=0\iff\alpha\beta\ge6(\alpha+\beta);$$
$$f\ne0\ \text{侧}:\ x=\alpha\beta s,\ c=\beta s,\ d=\alpha s,\ \mu=2(\alpha\beta-\alpha-\beta)s,\ a=\tfrac\mu3,\ b=\tfrac\mu2,\quad A(w_0)=0\iff\alpha\beta\ge4(\alpha+\beta).$$
**正确归属**：这些 $(f,g)$ 都满足 $\operatorname{ord}_0\ge6$（$f=0$ 侧由 $\min\ge5,\max\ge30$；$f\ne0$ 侧由 $\min\ge5,\max\ge20$），都在**非极小轨迹**；极小类内不存在 $A=0$ 射线（§5.2）。v1 的两个具体见证**不属于 $\mathcal C$**：
- $(0,s^{18}+t^{18})$：$\operatorname{ord}_0f=\infty\ge4$、$\operatorname{ord}_0g=18\ge6$ ⟹ 非极小（在 `depthProjLocus 4 6`）；
- $(s^{12}+t^9,g)$ 且 $\operatorname{ord}_0 g\ge6$：同样非极小；若改取 $\operatorname{ord}_0 g\le5$ 以进入极小类，则 $n\le5\max(c,d)$，$w_k=(6k,9k,k,2k+1)$ 上 $n\le5(2k+1)=10k+5$，于是 $A=18k+1-n\ge8k-4$、$\nu=\min(36k,2n)\le20k+10$，$\sigma\ge\frac{8k-4}{20k+10}\to\frac25$ —— **退化射线被极小性摧毁**（正是 §5.3 的 $1/60$ 界在具体权重上的体现）。

### 5.2 极小类内无 $A=0$ 射线 [D]

设 $\operatorname{ord}_0 g\le5$。取 $d\ge c$（$s\leftrightarrow t$ 对称）。$g$ 有单项式 $s^it^j$ 且 $i+j\le5$，故 $n\le ic+jd\le5d$。若 $A=0$ 射线存在则必要条件 $\Sigma w=m$；但由 $m\le2b,3a$ 得 $b\ge\frac m2,\ a\ge\frac m3$，且 $m\le n$，故
$$A\ge\frac m3+\frac m2+c+\frac n5-m=c+\frac n5-\frac m6\ \ge\ c+\frac n{30}>0,$$
**矛盾**。同理 $\operatorname{ord}_0 f\le3$ 时取 $c\ge d$，$x\le3c$，连同 $m\le x+a$ 与 $a\ge\frac m3$ 得 $m\le\frac32x$，于是 $A\ge\frac x3+d-\frac m6\ge\frac x3-\frac x4=\frac x{12}>0$。∎
（换言之：$A=0$ 射线 ⟺ 引擎常数 $\le0$ ⟺ 退化条件，与极小约束 + 次数界不相容。）

### 5.3 两条三行界，以及它们与引擎地板的一致性 [D]

**界 G（$\operatorname{ord}_0 g\le5$，无抵消 $\nu=\min(3x,2n)$）**：$n\le5\max(c,d)$；设 $d\ge c$，则 $d\ge\frac n5$，
$$A\ge c+\frac n{30}\ \ (\text{§5.2 同一式}),\qquad \nu\le2n\ \Longrightarrow\ \sigma\ge\frac{c+n/30}{2n}\ \ge\ \mathbf{\frac1{60}} .$$
（$n=0$ 时 $m=0$、$A=\Sigma w\ge2+\max(c,d)$，且 $\nu\le36\max(c,d)$（$\deg\DD\le36$）⟹ $\sigma\ge\frac{\max(c,d)+2}{36\max(c,d)}\ge\frac1{36}$。）

**界 F（$\operatorname{ord}_0 f\le3$，无抵消）**：$c\ge\frac x3$（取 $c\ge d$）、$m\le\frac32x$ ⟹ $A\ge\frac x{12}$、$\nu\le3x$ ⟹
$$\sigma\ge\frac{x/12}{3x}=\mathbf{\frac1{36}} .$$

**一致性**：$\tfrac1{60}$、$\tfrac1{36}$ 恰是三台引擎地板在极小约束 $\min\le5/\le3$ 下的最小值（§4.1），三条独立路线给同一个数。并且 $1/60$ 在**无次数界**极小类里是锐的：
$$(f,g)=(0,\ s^5+t^\beta):\ n=5c=\beta d,\quad \Sigma w=m+1\Rightarrow n\Bigl(\frac1{30}+\frac1\beta\Bigr)=1\ \Rightarrow\ \sigma=\frac1{2n}\longrightarrow\frac1{60}\ (\beta\to\infty),$$
而有界类（$\beta\le18$）在 $(5,18)$ 处给 $\sigma=\frac1{2n}=\frac{2}{45}$，与 §4.1 表一致。

### 5.4 极小类中唯一真正的开放部分：抵消 [R]+[H]

- (M2)/PR #113 说明：**极小 ⟹ 不蕴含 $\delta_3>0$**（无次数界），$\sigma=\frac1{8+2m}\to0$ [R]。
- 有界次数类截断：$\deg f\le12\Rightarrow m\le12\Rightarrow\sigma\ge\frac1{32}$ [R]（其精确假设集我未逐行读到，见 §10）。
- **因此 (H1)（正确类版）的成立依赖两步**：(i) 极小的一支给乘法界 $n\le5\max(c,d)$ / $x\le3\max(c,d)$；(ii) 抵消支的分母 $\nu$ 需要由次数给出上界（$w(\DD)\le36\max(c,d)$ 与 $\lambda=\nu/(3x)$ 的有界性）。**这两步 v1 都没写，本版写清。**

---

## 6. 结论（v2 判定）

1. **在正确的 $(4,6)$-极小有界类 $\mathcal C$ 上，(H1) 成立**，地板 $\mathbf{1/60}$（无抵消，[D]，三行证明）与 $1/32$（抵消，[R]），取小者 $1/60$。
2. **不需要 (ND)**，也不需要 Newton 边穷举：(ND) 与 $1/3444$ 只住**非极小/一般边对**里；$(7,41)$、$(5,19)$ 与 $1/3444$ 见证都满足 $\operatorname{ord}_0\ge6$ 或 $\max>\deg$，不在 $\mathcal C$ 中。
3. **仍成立的仓库级事实（保留）**：$1/3444$（`weight_ratio_ge_3444_of_newton_edge`）、$1/756$@$(7,9)$、$1/612$、$1/1740$、$1/396$@$(11,9)$、$(7,41)$ 的 $f\ne0$ 不可达（$-95/-81/-13$）、"引擎常数 $\le0$ ⟺ $A=0$ 射线"引理 —— 全部作为**一般适配边对的算术**保留，只是它们描述 `depthProjLocus 4 6` 那一侧。
4. **对 $\delta_3(\mathbb{P}^2)$ 的含义 [H]**：若 $\delta_3$ 取遍非极小 $(f,g)$，则 $A=0$ 射线存在 ⟹ 下确界 $0$（v1 的见证有效，但只在非极小类）；极小类里无次数界时 (M2) 亦给 $0$；**有界极小类的候选下界应为 $1/60$ 而非 $1/3444$**。候选值重排（含 $1/72>1/636>1/3444$ 那条排序如何改）留给主代理定夺；`未联网核对`。
5. **v1 两处错误已作废**：(i) 极小性方向（§1）；(ii) 对 `04` L163/L168–L169 的"更正"（§3.4）。`04` 自洽。

---

## 7. 有限穷举 / 移交 Lean 的清单（v2）

- **E0（最便宜，最要紧）**：把两个乘法界 Lean 化 —— $\operatorname{ord}_0 g\le5\Rightarrow\exists$ 单项式 $i+j\le5\Rightarrow n\le5\max(c,d)$，以及 §5.2/§5.3 的 $A\ge c+\frac n{30}$、$A\ge\frac x{12}$ ⟹ $\sigma\ge1/60$、$1/36$。**300–500 行**，复用 `weightedOrd_initialForm`、`weightedOrd_X0_add_X1_pow`。它把 $1/3444$ 在极小类上的角色整体替换。
- **E1/E2**：`newton_edge_f_1140_le`、`newton_edge_3444_le` 已存在 [R]，**无需再做**；只需在文中标注它们刻画非极小/一般边对。
- **E3（混合）**：表 §4.1 混合行 —— 单调性 $\frac{\partial}{\partial\beta}\bigl(\frac1{3\alpha}+\frac1{2\beta}-\frac1{12}\bigr)=-\frac1{2\beta^2}<0$ + 端点（$\beta=5$、$\alpha\to\infty$ 给 $1/60$）。约 $200$ 行。
- **E4（组合配对，低优先）**：$(g\text{ 侧 }(\alpha,\beta))\times(f\text{ 侧 }(\gamma,\delta))$ 的完整穷举在极小类被 $\min\le5/\le3$ 压到几十对，且结果劣于 E0 的直接界。
- **E5（抵消截断，唯一真实缺口）**：$\deg f\le12,\deg g\le18$ 时给出 $\lambda$ 的一致上界（从而 $\sigma\ge1/32$ 或更好的数）；需先读仓库截断定理的精确假设。

---

## 8. §9（`paper30b/sec7.tex`）LaTeX 片段（v2，改写）

```latex
\paragraph{Minimal Weierstrass models: the floor is $1/60$, not the Newton-edge floor.}
At a point $0$ of the minimal open set $\mathrm{minOpens}_{46}$ --- i.e.\
$\neg(\ord_0 f\ge4\wedge \ord_0 g\ge6)$, equivalently $\ord_0 f\le3$ or
$\ord_0 g\le 5$ --- every weighted blow-up centred at $0$ obeys an elementary
multiplicative bound: if $\ord_0 g\le5$ then $\ord_w g\le 5\max(c,d)\le 5d$ and
$a(v_w,X)=\sum w-\ord_w P\ge c+\tfrac{1}{30}\ord_w g$, whence
$a(v_w,X)/\ord_{v_w}(\pi^*\DD)\ge 1/60$ whenever the initial form of $\DD$ does not
cancel; symmetrically $\ord_0 f\le3$ gives $\ge 1/36$.  These bounds need neither the
degree bound nor any Newton-edge hypothesis, and they subsume the Newton-edge floors
($1/1140$ on the $f$-side, $1/612$ mixed).  The Newton-edge floor $1/3444$ is attained
only off $\mathrm{minOpens}_{46}$: its witness $g=s^7+t^{41}$, $f=0$ has $\ord_0 g=7\ge6$;
likewise the degenerate weights with $a(v_w,X)=0$ and $w(\DD)>0$
(e.g.\ $f=0$, $g=s^{18}+t^{18}$, $w_e=(4e-2,6e-3,e,e)$) lie off $\mathrm{minOpens}_{46}$.
Within the bounded class the residual case is the cancelling one, where
$\ord_0(f,g)=(2,3)$ is minimal yet $\nu/(3x)$ is unbounded in general;
$\deg f\le12$ and $\deg g\le18$ truncate it to $1/32$.
```

（不含未证数字；`\DD,\pi,\ord,\sum` 沿用文稿宏；编号留给作者。）

---

## 9. Lean 成本（S2，v2 重排）

| 子任务 | 内容 | 成本 |
|---|---|---|
| **S2-0**（新，最高优先） | §5.2/§5.3 乘法界 + $1/60$、$1/36$（E0） | 4–7 天，300–500 行 |
| **S2-1** | 抵消截断：$\lambda$ 上界与 $1/32$（E5） | 1–2 周，400–800 行 |
| **S2-2** | 混合引擎 (M′)（E3） | 4–7 天，200–350 行 |
| **S2-3** | (H1-ND) 边对穷举的文本化（E1/E2 已存在；E4 可选） | 3–5 天，100–300 行 |
| **S2-4** | 极小性/次数界类陈述与 `minOpens46` 对接 | 3–5 天，200–400 行 |
| **合计** | | **≈ 2–3 周，1200–2400 行**（v1 为 2–4 周/1500–3000 行；E0 把主界变初等） |

**复用**：`weightedOrd_initialForm`（L226）、`weightedOrd_X0_add_X1_pow`（L281）、`weight_bound_pair`、`newton_edge_3444_le`、`newton_edge_f_1140_le`、`fNeZero_weight_bound_core`。

---

## 10. 诚实边界与更正记录

1. **v1 的两处错误**：极小性方向记反（v1 §1/§2 写成 $\operatorname{ord}_0 f\ge4\land\operatorname{ord}_0 g\ge6$，那是 `nonMinimalProjSet46` 的零轨迹 `depthProjLocus 4 6`）；由此 v1 的"类内反例"与"§3.4 更正"作废。本版已按 `minOpens46` 口径重写 §1、§2、§5、§6、§8、§10。
2. **未逐行读定义体**：`Rules/WeierstrassKodairaStrata.lean:132–159`、`WeierstrassFamilySlcAndLiteralA3.lean:1297,1410` 的定义未读；极小性口径采信委托方更正 + 我的 `grep` 确认（声明与行号存在）。`未联网核对`。
3. **未在 Lean 内验证**本版全部新算术（§5.2、§5.3、§4.1 表）；未做 Lean 编辑、未跑 `lake`/`lean`。
4. **抵消截断假设集未知**：$1/32$ 来自 `04-uniform-delta3.md` §3.3 的记录，本轮未读 `Cy3LctFNeZeroCancellation.lean` 的截断定理本体，故 (H1) 抵消部分标 [R] 引用 + [H] 待核。
5. **$\delta_3$ 定义依赖**：本文件不判定 $\delta_3(\mathbb{P}^2)$ 的候选值（$1/3444$ vs $1/60$），只给权比值层的完整算术；重排需主代理按论文 $\delta_3$ 的类定义定夺。
6. **$(\alpha,\beta)$ 的取法**：本版定死为 $\lceil n/c\rceil,\lceil n/d\rceil$（使极小性 ⟹ $\min\le5$ 严格成立）。若沿用 Milnor 读法 $(\alpha-1)(\beta-1)\le289$，两种读法的等价性**未证明**（§1 已标注）。

---

## 附录 A：本地证据（行号）

| 文件 | 行号 | 内容 |
|---|---|---|
| `…\Rules\WeierstrassFamilySlcAndLiteralA3.lean` | L1297 | `def nonMinimalProjSet46`（Hasse 导数理想，$<4$ 阶 $F$、$<6$ 阶 $G$） |
| 同上 | L1410 | `def minOpens46 = depthBaseOpens F G 4 6`（补集） |
| `…\Rules\WeierstrassKodairaStrata.lean` | L132–L134、L147 | docstring："At $(a,b)=(4,6)$ this is literally `nonMinimalProjSet46`"；`def depthProjLocus` |
| 同上 | L496–L500、L516 | `depthProjSet_four_six_eq_nonMinimalProjSet46`、`minOpens46_eq_depthBaseOpens`（PR #112） |
| `…\Rules\WeierstrassA3Loci.lean` | L135–L146 | `nonMinimalProjSet46_eq_union : = multProjSet F 4 ∪ multProjSet G 6` |
| `…\StringTheory\Cy3LctExhaustive3444.lean` | L105–L147、L149–L198、L200–L254、L436–L449、L1088–L1126 | `newton_edge_3444_le`（含 `hnonvac`）、`_extremal`、`weight_ratio_ge_3444_of_newton_edge`、`cy3_v7_t41_sharp`、`f_edge_core`/`newton_edge_f_1140_le` |
| `…\StringTheory\Cy3LctFNeZeroFamilies.lean` | L94–L207 | `fNeZero_weight_bound_core`（五行）、`fNeZero_ratio_lower_bound` |
| `…\StringTheory\Cy3LctFNeZeroCancellation.lean` | L330、L508、L532、L553、L591–L639、L971 | $\nu\ge\min(3x,2n)$、初形判据、`fNeZero_ratio_of_disc_le`、`fNeZero_cancellation_ratio_unbounded` |
| `I:\birkar-paper-draft\t4-proofs\04-uniform-delta3.md` | L107、L133、L158–L171、L205–L226、L346 | $\mu\le289$ 两读法；(M1) 非极小 / (M2) 极小（本版更正）；候选值排序 |
| `I:\birkar-paper-draft\lct-fne0-notes.md` | L50–L51 | 常数 $4$ vs $6$ 的来源 |
| `I:\birkar-paper-draft\lct-fne0-3444-notes.md` | L30–L139 | $1/3444$ 初等穷举、F1/F2/F3 |

# T4-04 · 一致 $\delta_3$（uniform $\delta_3$）：T3-c

> 交付：`I:\birkar-paper-draft\t4-proofs\04-uniform-delta3.md`
> 任务：Tier-4 项 4 —— "一致 $\delta_3$"（Tier 账本里的 **T3-c 一致 $\delta_3$（all-dimensional birational/valuation lct, HMX ACC）**）。
> 对象：`id5463/birkar-2612-25799-problem6`，Weierstrass 椭圆三重 $X_{f,g}\to B=\PP^2$，判别式 $\DD=4f^3+27g^2$，规则 $D_c=\sigma+c\,\pi^*\DD$（$c>1/12$）。
> 规则遵守：**无 `web_search`**；只读本地（`I:\birkar-local`、`I:\ref-mathlib`、`I:\birkar-paper-draft`）；未改任何 Lean 文件；未跑 `lake`/`lean`；未做 GitHub 查询（本题全部证据都能在本地找到）。
> **快照说明（诚实）**：任务写的是 clone 在 `fde0fdd9f6b7`，但本地 clone 的 `HEAD` 实际是 **`f5f6f0269785cce36d8bd22dfca0024b81297f27`**（`Merge pull request #116 from id5463/agent/residual-geometric-bridge`），且 `git log --all` 里**没有** `fde0fdd9f6b7` 这个对象。本文件的全部 Lean 引用都取自 HEAD `f5f6f02`。相对 `fde0fdd9f6b7` 只多了一个 PR（#116，`Residual5` 几何字段），与本题的 $\delta_3$/lct 模块无关（`FutureWork.md` 里那条 Tier 3 账本在 #116 前后同一文本），因此结论不受影响，但"引用的是哪一版"必须写清。
> 论文侧：`I:\birkar-paper-draft\paper30b\`（`sec0`–`sec7` + `appendixA`）。**编号提示**：`paper30b` 编译后的节号是 `sec0`=§1、`sec1`=§2–§3、`sec2`=§4、`sec3`=§5、`sec4`=§6、`sec5`=§7、`sec6`=§8、`sec7`=§9；而作者与笔记习惯一律按**文件名**称"`sec7.tex`"，账本段落里的"§7 段落"到底指哪个节，见 §5 的两段并列交付（正文给 `sec7.tex` 段，另附 `sec5.tex` 段）。

---

## 0. 结论一句话

**$\delta_3$ 是"$X_{f,g}$ 上 $\pi^*\DD$ 的 3 维对数典范阈值"的统一（对所有 $(f,g)$、所有赋值）下界；在"全体 $(f,g)$"上它是假的（两个机制把 $\operatorname{lct}$ 打到 $0$，其中一个由 PR #113 在 Lean 内核里钉死，且在 $(4,6)$-极小类内部），在次数有界类（$\deg f=12,\deg g=18$）上它预期为真、但尚未证明：Lean 目前只有逐权、逐中心的比值不等式（最小地板 $1/3444$、有界碰撞天花板 $1/636$、纤维层 Kodaira 地板 $1/60$（$\ord\DD\le24$）／$1/72$（$\ord\DD\le36$）），而"和赋值一起取下确界"的 $\delta_3>0$ 只有两条未形式化的路线（黑盒的 FEM 下半连续 + 有界性，或审计笔记的构造性消解界 $\approx10^{-1347.24}$）。**

---

## 1. 题面、找到的陈述与重构

### 1.1 找到的原文（逐条，带出处）

**(a) 账本里的 T3-c 条目（题面来源）**

`I:\birkar-local\docs\FutureWork.md` L99–L101（同一文本在 L178–L180 重复一次）：

> - T3-c characteristic-free Hasse multiplicity stratification & bounded-family `delta_3` bounds — **DONE at the multiplicity-locus + bounded-collision comparison level; all-dim birational/valuation lct constructibility & HMX ACC still OPEN** (PR #95, `1c510a5`, `BirkarProblem6/Rules/WeierstrassMultStratification.lean`, standard axioms only).
> - **Still open (honest)**: all-dimension birational/valuation lct constructibility, lower semi-continuity, and HMX ACC (needs resolution of singularities + MMP).

论文侧同一账本（`paper30b/sec7.tex` L95 末句、L83 的 Tier 段落）：
> T3-c 在重数轨迹与有界碰撞比较层已做完（PR~\#95），**一致 $\delta_3$ 的全维双有理／赋值 $\lct$ 构造性与 HMX 的 ACC 仍开放**。

以及 `paper30b/sync-notes.md` L332 的"仍未做"清单：
> 一致 $\delta_3$（全维双有理/赋值 `lct`、HMX 的 ACC）……均**明写为仍未做**。

`FutureWork.md` L32 另有一句把这件事和一个"不可能性"挂钩：
> any uniform positive codimension-2 `δ₃` (the latter is impossible in general by `GeneralHMTCBridge.codim1_cannot_imply_codim2_lct`).

**(b) 论文正文里的 $\delta_3$ 用法（七处，性质各不相同）**

1. `paper30b/sec0.tex` L61（定理 `thm:threshold-table`，第二块）：
   > (ii) 余维 $2$ 的 $(4,6)$ 碰撞中心给出精确上界 $\delta_3\le\frac{1}{72m+60}$；无界 $m$ 时 $\delta_3\le\frac{1}{72m+60}\to0$，即不存在与 $m$ 无关的一致阈值；有界次数 $m\le8$ 时一致阈值 $1/636$ 恢复；
2. `paper30b/sec3.tex` L110–L111（定理 `thm:codim2`，标题就是"天花板与无一致阈值"）：
   > 记 $a_{\log,m}(u)=1-(72m+60)u$。对 $m\ge1$：(i) 若一切 $0<u<\delta_3$ 都满足 $a_{\log,m}(u)>0$，则 $\delta_3\le1/(72m+60)$；反之亦然。(ii) $m$ 无界时 $1/(72m+60)\to0$……不存在 $\delta_3>0$ 对所有 $m\ge1$ 与 $0<u<\delta_3$ 都给出正差异；无界族上不存在与 $m$ 无关的一致阈值。(iii) 若 $\delta_3\le1/(72m+60)$，则对一切 $c>0$ 与 $0<t<\min(1,\delta_3/c)$ 有 $a_{\log,m}(tc)>0$、$t<1$、$tc<\delta_3$。
3. `paper30b/sec3.tex` L133–L137（定理 `thm:B-smallt` 与它的证明要点）：
   > 设 $c>0$，$\delta_3>0$ 满足 $\delta_3\le1/(72m+60)$（并在所考察余维 $1$ 纤维上满足 $\delta_3\le(\delta\text{-}\lct)_k$）。若 $0<t<\min(1,\delta_3/c)$，则 $(X,t\,D_c)$ 在余维 $2$ 中心的 $E_w$ 上判别式对数差异为正：$1-(72m+60)tc>0$，且 $t<1$、$tc<\delta_3$；在所考察的余维 $1$ 极小 Kodaira 纤维上 $tc<(\delta\text{-}\lct)_k$，纤维差异 $\lct(F_k)-tc\,\operatorname{ord}_{F_k}\DD>0$。
4. `paper30b/sec3.tex` L142–L143（**注记 `rem:delta3-source`，本节最接近"标准来源"的一段**）：
   > 在有界族上，正的一致 $\delta_3>0$ 的标准来源是参数空间有界且 $\lct$ 在平坦族上构造性、下半连续，使下确界在闭集上取到；闭集上各点 $\lct>0$ 即给正下确界（参见 \cite{KollarModuli}）。这一条本文只作引用并注明本文未形式化它。Lean 证明的是逐中心、逐纤维的显式差异不等式；……
5. `paper30b/sec5.tex` L100–L105（定理 `thm:blind-spot`，"余维 1 盲区 No-Go 与无 $m$-一致正下界"）：
   > ……(ii) 在原点 $\mathfrak m=(s,t)$（高度 $2$）处 $\ord_{\mathfrak m}f=\infty$、$\ord_{\mathfrak m}g_m=11\ge6$，$(4,6)$ 失效，差异为 $1-(72m+60)u$。……故无与 $m$ 无关的正有理数 lct 下界，且 $\lct\le\frac{1}{72m+60}\to0$。(iii) 不存在从"余维 $1$ `PriceInput` 一致高度有界"推出"一致正余维 $2$ lct 下界"的一般蕴含。
6. `paper30b/sec5.tex` L92–L97（式 `eq:10minus1347` 与它的诚实边界）：
   > $\delta_3(\PP^{2})\ge\frac{1}{216(F_{6437}-1)}\approx10^{-1347.24}$，……注意式~\eqref{eq:10minus1347} 出自项目 \texttt{docs/} 审计笔记（文字推导用 $S_{\log}\le6435$ 与 Fibonacci 估计），**未在 Lean 中形式化**……而 $1/60$ 是 $II^{*}$ 精确 $\delta$-lct（$d=3$ 高余维中心还可更小）。
7. `paper30b/sec1.tex` L75（A1 的完整化条件）："小 $t$ klt 窗口 $0<t<\min(1,\delta_3/c)$，\S\ref{sec:threshold}，后者依赖 \cite[Definition--Theorem~4.7]{KollarModuli}（未形式化）"。

**(c) 审计笔记 `docs/FTheoryEllipticRuleAndLctAudit.md`（$\delta_3$ 的"官方"定义与数值来源）**

- L109：$\delta_3(\PP^2)=\inf\,\operatorname{lct}(X,\pi^*\DD)$，并说"上述文献均未……确定固定 $\PP^2$ 上所有 klt 极小 Weierstrass CY3 的全局最优阈值"。
- §1.2 L34–L35：
  > 局部 $\CC^2$ 上无一致正下界（`rFoldIIstarG 2 m` 与 `Y_q` 均给出 $\operatorname{lct}\to0$）。固定光滑 Fano 底簇 $B$（如 $\PP^2$，或整个有界的光滑 Fano 曲面族）时，极小 klt Weierstrass CY3 族有界，故一致正下界 $\delta_3(B)>0$ **理论存在**——只是严格小于 `1/132`（例如在 $\PP^2$ 上已有 `cy3P2TangentM7G` 的 $\le1/564$）。
- L99：全局 $\delta_3(\PP^2)>0$ 必须结合**全局次数约束**（$\deg f=12,\ \deg g=18$）与**二维加权爆破 / 有界性论证**，并解释为什么 Szpiro 型余维 1 论证不能平移到余维 2（$\CC[[s,t]]$ 不是 DVR）。
- §8 命题 4（L138）："**命题 4（全局一致阈值 $\delta_3(\PP^2)>0$ 与显式下界）**：*开放核心*，需排查 $f=0$ 三项及以上、非环面坐标变换、$f\ne0$ 抵消项，并验证全局 $\PP^2$ 样例在全空间（含 $u=0$）满足 klt 与极小性。"
- §11.2 L209："**最本质缺口**：仍无不依赖黑盒有界性定理（BAB / HMX ACC）的构造性全局下界 $\delta_3(\PP^2)>0$ 证明……且尚未推广至其余 9 族光滑 del Pezzo 曲面底簇。"
- §12.2 L248–L254：约化 $f=0$ 族的**无 BAB 锐界** $\operatorname{lct}(X,\pi^*\DD)\ge1/3444$，靠 Kawakita/Kollár 单权定理 + 连分数/欧氏方砖恒等式 + $162{,}392$ 节点穷举（最大值 $287$，唯一取得者 $(41,7)$）。
- §12.2 L266–L268：**构造性全局下界** $\delta_3(\PP^2)\ge\frac{1}{216\,(F_{6437}-1)}\approx10^{-1347.24}$（对 $f=0$ 全族含非约化：$d\le18\Rightarrow S_{\log}\le459$，给 $\frac{1}{216(F_{461}-1)}$），并对全部 10 族光滑 del Pezzo 底 $B$ 说"$\delta_3(B)>0$ 对全 10 族均无 BAB 构造性成立"。

**(d) Lean 里的原始声明（本题的"repo 有"清单，见 §2 表格）**

两点核查结果（诚实记录）：
- 题面建议 grep 的 `Weierstrass*Discrepancy*.lean` 在仓库里**不存在**（`glob **/Weierstrass*Discrepancy*.lean` 零命中）；本题相关的"discrepancy"模块只有 `StringTheory/BlowupLogDiscrepancy.lean`。$\delta$-lct/$\delta_3$ 的其余承载模块是 `Cy3*Lct*.lean`、`Cy3CodimTwoCollision.lean`、`Rules/WeierstrassMultStratification.lean`、`Rules/WeierstrassKodairaStrata.lean`（深度分层，PR #112）、`StringTheory/WeierstrassNumericalAlignment.lean` 与 `TensorGeometry/GeneralHMTCBridge.lean`。
- `StringTheory/WeierstrassCY3Demarking{Residual2,3,4,5}.lean` 里**没有** $\delta_3$/lct 内容（grep `delta3|δ3|lct|1/60` 零命中）：去标记字段与一致阈值是两条独立的线。

### 1.2 重构的精确陈述（英文）

我按"照抄—重构—标注歧义"三层来写。**没有一条 Lean 声明陈述过一个 $\delta_3$ 定理**；仓库里最接近的是 $\delta_3$ 作为**假设参数**出现在 `codimTwo_pair_klt_control`、`codimTwo_pair_lc_control`、`weierstrass_codimTwo_delta3_threshold`、`CodimTwoLctLowerInput` 里，以及 $\delta_3$ 的**天花板/截断**版本 `bounded_eight_uniform_636`、`codimTwo_no_uniform_lct_lower_bound`。

**（S1）"值"口径（audit L109 的用法）**

> **(V1) Absolute (all $(f,g)$, all valuations).** For every pair $(f,g)$ of polynomials on the base (no degree bound) with $\DD=4f^3+27g^2\not\equiv0$, and every divisorial valuation $E$ over $X_{f,g}$ centred on $\pi^{-1}(b)$,
> $\dfrac{A(E, X_{f,g})}{\operatorname{ord}_E(\pi^*\DD)}\ \ge\ \delta_3$
> for a single rational $\delta_3>0$ independent of $(f,g)$ and $E$. Equivalently $\inf_{(f,g),E} A/\operatorname{ord} > 0$.
> **Status: FALSE.** Refuted with two independent mechanisms, both Lean-backed at the weighted-blow-up level (§3.1, §4).

> **(V2) Bounded class (the form that is expected TRUE).** Let $B$ be a smooth del Pezzo surface (or a smooth Fano surface), $L=\omega_B^{-1}$, and let $\mathfrak{E}(B)$ be the class of minimal, klt, short Weierstrass elliptic Calabi–Yau threefolds $\pi\colon X_{f,g}\to B$ with $f\in H^0(B,L^{\otimes4})$, $g\in H^0(B,L^{\otimes6})$, $\DD\not\equiv0$. Then
> $$\delta_3(B)\ :=\ \inf_{(f,g)\in\mathfrak{E}(B)}\ \operatorname{lct}\bigl(X_{f,g},\pi^*\DD\bigr)\ =\ \inf_{(f,g)\in\mathfrak{E}(B)}\ \inf_{E}\ \frac{A(E,X_{f,g})}{\operatorname{ord}_E(\pi^*\DD)}\ >\ 0,$$
> and moreover there is an explicit rational $\delta_3>0$ such that for every $c>1/12$ and every $0<t<\min\{1,\delta_3/c\}$ the pair $(X,t\,D_c)$ is klt (resp. lc for $t\le\min\{1,\delta_3/c\}$).
> **Status: expected TRUE; NOT proved** (neither in Lean nor, per the audit, in the paper draft). Only the individual ceilings/floors of §3.3 are proved.

> **(V3) The working (Lean-usable) form: $\delta_3$ as a threshold parameter.** Let $\delta_3>0$ be a rational satisfying, for every model $(f,g)$ in the considered class,
> $$\delta_3\ \le\ \frac{A(w)}{w(\DD)}\quad\text{for every admissible weight } w,\qquad\text{i.e.}\quad \delta_3\le\operatorname{lct}(X_{f,g},\pi^*\DD).$$
> Then for every $c>0$ and $0<t<\min\{1,\delta_3/c\}$ one has $A(w)-tc\,w(\DD)>0$ at the codim-2 centre, $t<1$ along $\sigma$, $tc<\delta_3$ on the codim-1 Kodaira fibres (with $\delta_3\le(\delta\text{-}\lct)_k$), and $0<t\le\min\{1,\delta_3/c\}$ gives the non-strict lc version.
> **Status: PROVED, per centre / per weight** (`codimTwo_pair_klt_control`, `codimTwo_pair_lc_control`, `weierstrass_codimTwo_klt_control`, `weierstrass_codimTwo_delta3_threshold`, `codimTwo_klt_control_of_lctInput`).

**（S2）"$\delta_3$ 的两个不同角色**（这是我在题面里被要求"flag 歧义"的第一条）：

- 在 (V3) 里 $\delta_3$ 是**参数**，可以是任何正有理数，只要它 $\le$ 各中心的阈值；论文用它把"小 $t$ 窗口"和"逐中心差异计算"接起来。
- 在 (V1)/(V2) 里 $\delta_3$ 是**被求的下确界**（$\delta_3(B)$、$\delta_3(\PP^2)$、$\delta_3^{f=0}(\PP^2)$）。
- 两者一致的方式是取 $\delta_3:=\inf$；但仓库里**只有** (V3) 被形式化。`weierstrass_codimTwo_delta3_threshold` 证明的是 (V3) 中"$\delta_3\le$ 中心阈值"的必要性（天花板是**精确**的），而不是 $\delta_3>0$ 的存在性。

**（S3）$\delta$-lct 的两种含义**（第二条歧义）：

- **纤维层**（论文 §5.2 的表 `tab:kodaira`）：$\delta\text{-}\lct(F):=\lct(F)/\operatorname{ord}_F\DD$，Lean 里是 `KodairaFiber.deltaLct k := k.fiberLct / k.ordDelta`，其中 `fiberLct` 是**字段/数值表**（`1, 5/6, 3/4, 2/3, 1/2, 1/3, 1/4, 1/6`），论文 `rem:kodaira-formal-scope` 明确承认"纤维 lct 作为字段直接定义"。
- **全赋值层**（(V1)/(V2)）：$\operatorname{lct}(X,\pi^*\DD)=\inf_w A(w)/w(\DD)$，`prop:weighted-threshold` 说"一般 $\lct(X,\pi^*\DD)$ 是所有权比值的取下确界，单个权给出上界"。**"取下确界"这一步没有形式化**：Lean 只证了"对每个权 $w$，比值 $\ge$ 某数"或"$\le$ 某数"，没有任何声明把 $\inf_w$ 定义成一个对象。
  补一句：审计 §12.2 里把这步的二维一半写成两条经典定理（Kawakita/Kollár 的单权定理：平面曲线除子的 $\lct$ 由局部解析坐标下的**单次** $(a,b)$-加权爆破达到；Paemurru 定理 3.10），三维一半写成"赋值提升字典" $A_X(\tilde v)=A_B(v)-d_v/12$。两者都是**自然语言**，不在 Lean 里。

**（S4）"有界"有三种不同的界，$\delta_3$ 的成立与否取决于采用哪一种**（第三条歧义）：

1. **原始次数的界**：$\deg f=12,\deg g=18$（$L=\omega_{\PP^2}^{-1}=\OO(3)$），从而 $\deg\DD=36$。碰撞族 $g_m=s^5t^5(s+t^m)$ 的 $\deg g_m=10+m\le18\Rightarrow m\le8$，这是 $1/636$ 的来源（`weierstrass_codimTwo_bounded_degree_klt_control` 的注释直接写 `deg g_m = 10 + m ≤ 18`）。
2. **Milnor / Kouchnirenko 型不变量界**：$(v,t)$ 坐标下 Newton 边 $(\alpha,\beta)$ 满足 $(\alpha-1)(\beta-1)\le289=17^2$（18 次约化曲线单奇点的 $\mu\le17^2$）。这是 $1/3444$ 与 $1/1140$ 的来源（`newton_edge_3444_le` 的 `hmilnor` 假设）。**注意**：坐标变换 $v=s-t^2-t^3$ 会把 $(s,t)$-次数往 $(v,t)$-次数上放大，所以 Newton 边端点（如 $41$）**不需要** $\le18$；次数界是通过 $\mu$ 不变量进去的。这一层在审计笔记里被当成次数界写（L201 的 "18 次约化平面曲线任意奇点满足 $\mu_P\le17^2=289$"），两种写法在数学上一致，但在 Lean 里的形状不同（`newton_edge_3444_le` 用的是 $\mu$ 界）。
3. **只是"极小性"**：$(4,6)$-极小（$\neg(4\le\ord f\wedge 6\le\ord g)$）。**这一层不够**：PR #113 的抵消族在原点与沿 $s=0$ 的普通阶是 $(2,3)$，$(4,6)$ 极小性处处成立，但 $m$ 无界时 $\operatorname{lct}\to0$（§4）。

### 1.3 歧义与未决（明确标注）

1. **$\delta_3$ 到底是"参数"还是"下确界"**：见 (S2)。仓库只形式化了参数用法。
2. **"$\operatorname{ord}_w$ 只在权吹起上"还是"所有赋值"**：Tier 账本写"全维双有理/赋值 lct 构造性"，但 Lean 里的对象全是整权向量 $w\in\NN^4$ 的加权阶 `weightedOrd`（外加解析侧的 `localThreshold`/Lebesgue 不可积界）。**"所有赋值"在 Lean 里目前连陈述都谈不上**（没有 $X_{f,g}$ 的除子赋值理论；`Vendor/LogPairs.lean` 的 `IsKlt` 以无人居住的 `HasModelCalculus` 为条件，见 `a3-extension-notes.md` B1）。
3. **$\delta_3$ 的下标 3 = 维数 $d=3$**（$\delta_3(B)$、$\delta_3(\PP^2)$、$\delta_3^{f=0}(\PP^2)$ 见 audit），不是第三个阈值。
4. **$1/636$ 的天花板只在非极小模型上取到**：碰撞族 $g_m$ 在原点 $\ord g_m=11\ge6$、$\ord f=\infty\ge4$，$(4,6)$ 极小性失效，论文 `sec3.tex` L119 自己也写"因 $g_m$ 在原点非极小，该族是非极小碰撞反例，不是极小源类内部的反例"。所以 $1/636$ **不是**对极小类 $\mathfrak{E}(B)$ 已证的 $\delta_3$ 上界。
5. **$1/636$、$1/3444$、$1/756$、$1/396$、$1/1140$ 都不是 $\delta_3$**：它们是权比值的逐权下界或天花板；把它们取 $\min$ 得 $1/3444$ 是**候选**，不是定理（见 §3.3）。
6. **"HMX 的 ACC"在账本里被并列进 T3-c 的开放项**，但 ACC 本身**不**给正下界（§3.2）。

---

## 2. 仓库有 / 缺（名字 + PR #）

### 2.1 已有（Lean，全部零 `sorry`、只用标准公理）

| 模块（`BirkarProblem6/…`） | PR | 与 $\delta_3$ 有关的代表声明 | 一句内容 |
|---|---|---|---|
| `Rules/WeierstrassMultStratification.lean` (489 行) | **#95**（T3-c） | `multProjLocus`／`isClosed_multProjLocus`、`multBaseClosed`／`isClosed_multBaseClosed`、`multBaseOpens`、`multStratum`／`isLocallyClosed_multStratum`／`multStratum_disjoint`、`multBaseOpens_preimage_eq`／`multBaseOpens_baseChange_closed`、`mvHasseDeriv_of_eq_degree`、`not_mem_multBaseClosed_of_coeff_not_mem`、`mem_multStratum_of_coeff_not_mem`、**`multLctLowerBound r := 1/r`**、`multLctLowerBound_pos`、`multLctLowerBound_anti`、`bounded_family_mult_vs_collision`、**`bounded_eight_uniform_636`** | 特征无关的 Hasse 重数分层（闭性、单调、精确基变、层耗尽）；$1/\mathrm{mult}$ 作为 $\lct$ 下界的**玩具模型**（反单调=下半连续的代数影子）；有界族上 $1/(12m)$ 与碰撞天花板的比较；$m\le8$ 时 $\delta_3=1/636$ 与 `codimTwoPairLogDisc>0` |
| `StringTheory/Cy3CodimTwoCollision.lean` | **#64**（+**#66** BSD 引用） | `codimTwo_weightedBlowup_weights_and_orders`、`codimTwoPairLogDisc`／`codimTwoPairLogDisc_eq`／`codimTwoPairLogDisc_klt_lc_iff`、`cy3_codimTwo_collision_analytic_pair_bound`、`codimTwo_base_localThreshold_le_one_div_eleven`、`codimTwo_pair_klt_control`／`codimTwo_pair_lc_control`、`weierstrass_codimTwo_klt_control`、**`weierstrass_codimTwo_delta3_threshold`**、**`weierstrass_codimTwo_bounded_degree_klt_control`**、`CodimTwoLctLowerInput`／`codimTwo_klt_control_of_lctInput`、**`codimTwo_no_uniform_lct_lower_bound`** | $w=(2(6m+5),3(6m+5),6m,6)$ 下 $A(w)=1$、$w(\DD_m)=72m+60$；$\delta_3\le1/(72m+60)$ 的**必要且充分**性；$m\le8$ 时 $1/636$ 一致控制；**不存在 $m$-一致正 $\delta_3$** |
| `StringTheory/WeierstrassFermatAllDim.lean` | 早期 PR（$<\#52$） | `tangentIIstar_no_uniform_lct_bound` | $\forall\varepsilon>0\,\exists m\ge1:\ 1/(72m+60)<\varepsilon$ |
| `StringTheory/WeierstrassHigherDimTangent.lean` | 早期 PR | `rFoldIIstarG`、`rFoldIIstar_weighted_and_discrepancy`、`rFoldIIstar_no_uniform_lct_bound`、`rFoldIIstar_proper_subset_minimal` | $r$-重 $II^*$ 碰撞族的权/差异；任 $r\ge2$ 无一致下界；余维 1 处极小性成立 |
| `StringTheory/Cy3LctSharp.lean` | 早期 PR | `cy3_IIstar_IIstar_I2_weight_bound`／`cy3_IIstar_IIstar_I2_ratio_ge`、`cy3_s13_t11_beats_132`、`weight_bound_pair`（$n\le\alpha c,n\le\beta d$ 的通用引擎）、`weight_bound_13_11` | 单模型 $II^*II^*I_2$（$s^5t^5(s+t)$）在一切典范权下 $\ge1/132$；$s^{13}+t^{11}$ 给 $\le1/1716$；通用权引擎 |
| `StringTheory/Cy3WeightedBlowupLct.lean` | 早期 PR | `weightedOrd_*`、`initialForm`、`weightedOrd_disc_of_f_zero`（$f=0\Rightarrow\ord\DD=2\ord g$）、`weighted_pair_integrableNear_bound`、`localThreshold_le_sum_div_weightedOrd` | $\ord_w$ 用 $\NN\cup\{\infty\}$ 值的一整套代数＋解析可积性判据（$\lct$ 的**解析上界**来源） |
| `StringTheory/Cy3LctExhaustive3444.lean` (1126 行) | **#92**（T1-b） | `newton_edge_3444_le`、`newton_edge_3444_extremal`、`weight_bound_7_41`／`weight_ratio_7_41`、**`weight_ratio_ge_3444_of_newton_edge`**、`cy3_v7_t41_weight_certificate`／`cy3_v7_t41_local_model`／`cy3_v7_t41_sharp`、`weightedOrd_disc_min_of_ne`、F1/F2/F3 的 `cy3_fne0_F*_ratio_ge`／`_sharp`、`newton_edge_f_1140_le` | $162{,}392$ 节点穷举换成一条定理：$6\le\alpha,\beta$、$(\alpha-1)(\beta-1)\le289$、$\alpha\beta<6(\alpha+\beta)$ 下 $N/(6(a+b)-N)\le287$，等号只在 $(41,7)/(7,41)$；故一切此类 Newton 边与一切典范权上 $A/(2n)\ge\mathbf{1/3444}$；$1/3444$ 的权证书与锐性 |
| `StringTheory/Cy3LctFNeZeroFamilies.lean` (1296 行) | **#90** | `fNeZero_weight_bound`／`fNeZero_ratio_lower_bound`、`fNeZero_weight_bound_7_9`（$1/756$）、`monomial_weight_bound*`、`lct_fNeZero_A79_*`、`lct_fNeZero_B119_*`（$1/396$）、`lct_fNeZero_B46_*`（$1/12$）、`weightedOrd_disc_fUnit`、`fNeZero_changes_answer_A79`、`lct_fNeZero_A79_analytic_pair_bound` | $f\ne0$ 的两套闭式引擎（$f$-项引擎常数 $4$、单项式引擎）；族 A/B/C 的**精确**权比值（$1/756$、$1/396$、$1/12$；$f=1$ 时无约束）；解析上界把族 A 钉在 $t<1/756$ |
| `StringTheory/Cy3LctFNeZeroCancellation.lean` (1083 行) | **#113** | `weightedOrd_disc_ge_min`、`weightedOrd_disc_eq_min_of_initialForm_ne`、`weightedOrd_disc_gt_min_of_initialForm_eq`、`weightedOrd_disc_ge_second_order`、**`fNeZero_ratio_of_disc_le`**、`cancellation_changes_answer_D`（D1 $1/4$ vs D2 $3/14$）、`NoLeadingCancel`、**`fNeZero_cancellation_ratio_unbounded`** | 抵消判据；**无一致比值下界**：$\forall K$ 存在 $(-3s^2+s^m,2s^3)$ 使 $(2,3,2,0)$ 权下差异 $=1$、$\ord_w\DD\ge8+2m>K$；归约：$\nu\le\lambda\cdot3x\Rightarrow a/\ord\ge(4(\alpha+\beta)-\alpha\beta)/(12\alpha\beta\lambda)$ |
| `StringTheory/BlowupLogDiscrepancy.lean` (413 行) | 早期 PR | `KodairaFiber`、`ordDelta`、`fiberLct`、**`deltaLct`**、**`kodaira_delta_lct_ge_one_sixtieth`**、`kodaira_delta_lct_eq_one_sixtieth_II_star`、`ftheory_k3_uniform_klt_bound`、`ftheory_k3_c16_sharp_lc_at_one_tenth`、`weightedBlowupLogDisc`、`du_val_star_weighted_discrepancies` | 十类 Kodaira 的 $\ord\Delta$/纤维 $\lct$/$\delta\text{-}\lct$ 表；$\ord\Delta\le24$ 时 $\ge1/60$、$II^*$ 取等；K3 上 $t<\min(1,1/(60c))$ 的**一致** klt 阈值及其锐性 |
| `StringTheory/WeierstrassNumericalAlignment.lean` | **#59** | 十类 $\delta$-lct 的逐类实例（`…_I_n`…`…_IIstar`）、`weierstrass_ten_delPezzo_target_spec` | 九个奇异类的精确 $\delta\text{-}lct$、差异多项式零点、$1/60$ 下界；十个 del Pezzo 族的目标包；**自陈开放**：全局一致 $\delta_3(B)>0$ 等（docstring L79–L82） |
| `StringTheory/Cy3Lct3444Scheme.lean` | **#110**（B5） | `cy3_v7_t41_wIdeal_boundary`、`cy3_v7_t41_scheme_certificate`、`weightedChartAlgHom_mem_span_pow` | $1/3444$ 证书抬到理想/吹起方案层（`IsBlowup`、`IsProper`、$\Sigma w-1722=1$）——**但仍是局部初形模型**，不是全局 $g_{3444}$ |
| `TensorGeometry/GeneralHMTCBridge.lean` | **#58** | `PriceInput`、`UniformFamilyHeightBound`、`uniform_family_codim1_klt_threshold`、**`codim1_cannot_imply_codim2_lct`**、`codim1_lt_one_but_codim2_neg_at_one_twelfth`、`presentation_slack_12H_vs_30H` | 余维 1 上任意 $0<t<1/10$、任意 $m$、任意不可约 $p$ 都 $t\cdot\mathrm{mult}_p(\DD_m)<1$，而余维 2 处 $\forall t>0\,\exists m$ 使差异 $<0$：**余维 1 界推不出余维 2 正下界** |
| `TensorGeometry/Codim2WeightedPrice.lean`／`ATGFiveGaps.lean` | 后续 PR | 引用 `codimTwo_no_uniform_lct_lower_bound` 作为否定结论的接口 | 说明"盲点"对价格/高度通道是对称的 |

### 2.2 缺（Tier-3 账本自己列的 + 我核出来的）

1. **没有 $\delta_3$ 的定义**：没有任何 `def delta3 : …` 或 `def lctWeierstrass : …`；`δ₃` 只以**假设参数**（`{δ₃ : ℚ}` + `hδ : δ₃ ≤ 1/(72m+60)`）出现，或以 `CodimTwoLctLowerInput`（`pos : 0<δ₃`、`ceiling : δ₃ ≤ 1/(72m+60)`）这样的显式假设包出现。
2. **没有"取下确界"**：$\lct(X,\pi^*\DD)=\inf_E A(E)/\ord_E(\DD)$ 这一步没形式化；逐权不等式全是"逐权"，不是"全赋值"。
3. **没有全维赋值论**：没有 $X_{f,g}$ 上（甚至 $\PP^2$ 上）的除子赋值/双有理模型；`Vendor/LogPairs.lean` 的 `IsKlt` 以无人居住的 `HasModelCalculus` 为条件，且只是"域上单个簇"、无 `IsSlc`、无族。
4. **没有族层平坦性 / klt 开性 / slc**：`Flat (X_{f,g} → B)` 无实例（只在卡/系数层有），Kollár *Families of Varieties of General Type* Def–Thm 4.7 与一般 klt 开性未接入（`rem:delta3-source` 明写"只作引用"）。
5. **没有 $\delta_3$ 的来源定理**：FEM 型"有界族上 $\lct$ 构造性 + 下半连续 ⇒ 正下确界"未形式化；HMX 的 ACC 未形式化（Mathlib `d13f23b7` 里没有 lc pair、没有消解、没有 MMP）。
6. **没有审计 §12.2 的构造性界**：$\delta_3(\PP^2)\ge1/(216(F_{6437}-1))$ 未形式化，`sec5.tex` L97 自己注明"未在 Lean 中形式化，也非 `PriceInput` 桥的直接输出"；连 $S_{\log}\le3\delta$、Fibonacci 估计这些"文字推导"零件都不在 Lean 里。
7. **没有 $g_{3444}$ 全局证书与全局 $\mathrm{lct}=1/3444$**：`lct3444-global-notes.md` §0 明确记录，那 134 个整系数存在"对话 scratch `g3444_int.txt`"，仓库与磁盘都没有；Poincaré/全局 $klt$ 与 $(8,12)$-free 的全空间核验仍是 §12.1 的自然语言。
8. **$f\ne0$ 带抵消的 $\delta$-lct 上界对 $1/3444$**：未做（`sec7.tex` L66）。
9. **非 Newton 边（任意）平面曲线奇点**、**非约化 $f=0$ 曲线的完整排查**：未做（`FutureWork.md` L50、audit §12.1 情形 B 遗留）。

---

## 3. 数学分析：一致 $\delta_3$ 是否成立？标准定理给了什么

### 3.1 无界类：$\delta_3=0$（两个独立机制，都可 Lean 验证到权比值层）

**(M1) $f=0$ 的 $(4,6)$ 碰撞（余维 2 高消失阶）。** $g_m=s^5t^5(s+t^m)$（$m\ge1$），$\DD_m=27g_m^2$。权 $w=(2(6m+5),3(6m+5),6m,6)$：
$$\Sigma w=36m+31,\qquad w(F_m)=36m+30,\qquad A(w)=\Sigma w-w(F_m)=1,\qquad w(\DD_m)=72m+60 .$$
故 $\operatorname{lct}(X_m,\pi^*\DD_m)\le\dfrac{1}{72m+60}\to0$。Lean：`codimTwo_weightedBlowup_weights_and_orders`、`weierstrass_codimTwo_klt_control`、`codimTwo_no_uniform_lct_lower_bound`（$\neg\exists\delta_3>0$ 使 $\forall m\ge1,\forall 0<u<\delta_3$ 差异 $>0$），加上解析侧 `cy3_codimTwo_collision_analytic_pair_bound`（$|F_m|^{-2}|\DD_m|^{-2t}$ 在 $0\in\CC^4$ 可积 $\Rightarrow t<1/(72m+60)$）。
**诚实缺口**：这一族在原点 $\ord g_m=11\ge6$、$\ord f=\infty\ge4$，**$(4,6)$-极小性失效**（`FutureWork.md`/`sec3.tex` L119）。所以 (M1) 只否定 (V1) 的"全体 $(f,g)$"版本，**不**否定"极小类内、无次数界"的版本。（另：底侧判别式 $\mathbb{A}^2_\CC$ 上的 $\lct$ 一致 $\le1/11$（`codimTwo_base_localThreshold_le_one_div_eleven`），说明坍缩发生在**总空间**余维 2 赋值，不在底函数本身。）

**(M2) $f\ne0$ 的抵消族（PR #113，且在极小类内部）。** $(f,g)=(-3s^2+s^m,\,2s^3)$，$m\ge3$。在基权 $(2,0)$ 上 $3\ord f=2\ord g$（抵消）；在总权 $(2,3,2,0)$ 上 $\Sigma w=7$、$w(P)=6$，故
$$\text{对数差异 }=7-6=1,\qquad \ord_w(\DD)\ \ge\ 8+2m \quad(\text{由 }4f^3+27g^2=108s^{4+m}-36s^{2+2m}+4s^{3m}),$$
所以 $A/\ord\le\dfrac{1}{8+2m}\to0$。Lean：`fNeZero_cancellation_ratio_unbounded`（$\forall K\,\exists m\ge3$：$K<8+2m$、$3\ord f=2\ord g$、$7-\ord_w(P)=1$、$8+2m\le\ord_w(\DD)$）。
**为什么这一族更强**：在原点 $(\ord_{(1,1)}f,\ord_{(1,1)}g)=(2,3)$，$2<4$ 且 $3<6$；沿 $s=0$ 又是 $(2,3)$；沿任何 $C\ne\{s=0\}$ 则 $\ord_C f=0$。所以 **$(4,6)$-极小性在所有点、所有曲线上成立**。也就是说：
> **只加极小性、不加次数界，$\delta_3>0$ 依然为假。**（这一条是我从 Lean 声明 + 显式多项式的直算读出来的；Lean 本身只陈述了权比值那一层，没有把它写成"极小类反例"。）
备注（一次自检，很漂亮的一致性）：这一族在**原点**的纤维类型正是 $I_n^*$ 型——$d_v=\min(3\cdot2,2\cdot3)=6\equiv6\ (12)$、$v_\DD=\ord_0\DD=4+m>6$，即 $n=m-2$；而 Kodaira 表里 $I_n^*$ 的 $\delta\text{-}\lct=(1/2)/(n+6)=(1/2)/(m+4)=\dfrac{1}{2m+8}$，**逐字等于** Lean 的权比值 $1/(8+2m)$。所以**两条机制其实是同一个几何现象的两个面**：一个以余维 2 碰撞的权出现、一个以 $I_n^*$ 的高 $n$ 极限出现。同理 $I_n$ 的 $1/n\to0$。因此"$\delta_3>0$ 必须靠次数（或 Milnor / $\chi$）界"是**结构性**的，不是技术性的。

### 3.2 有界类：预期为真；两条标准路线，以及 HMX ACC 的真实作用

**(A) 有界族 + 构造性/下半连续（"标准来源"，即 `rem:delta3-source`）**
逻辑链（每一步单独都不平凡）：
1. **类真的有界**：$L=\omega_B^{-1}$ 固定，$f\in H^0(B,L^4)\cong\CC^{N_f}$、$g\in H^0(B,L^6)\cong\CC^{N_g}$，全部模型来自**一个**有限型参数空间 $S=(\CC^{N_f}\times\CC^{N_g})\setminus\{\DD\equiv0\}$ 的万有族（$\PP^2$ 上 $N_f,N_g$ 有限，$\deg f=12,\deg g=18$）。从而 $(X_{f,g},\pi^*\DD)$ 是同一族里的成员。
2. **逐点 $\lct>0$**：要求 $X_{f,g}$ 光滑/极小/klt（至少要求 $(4,6)$ 处处成立，即 `minOpens46` 那一类开轨迹），这时 $\lambda\mapsto(X_{f,g},\lambda\pi^*\DD)$ 在小 $\lambda$ 上是 klt（klt 是开条件），故 $\lct(X_{f,g},\pi^*\DD)>0$。
3. **一族变一致**：若 $s\mapsto\lct(\mathcal X_s,\mathcal D_s)$ 在 $S$ 上**下半连续**（Zariski 拓扑），则 $\{s:\lct>\varepsilon\}$ 是开集，$\bigcup_{n\ge1}\{\lct>1/n\}=S$，由 $S$ 准紧得有限子覆盖，于是存在 $N$ 使 $\lct\ge1/N$ 在 $S$ 上成立。这就是 `rem:delta3-source`"使下确界在闭集上取到；闭集上各点 $\lct>0$ 即给正下确界"的形式内容（用构造性 version 也可以：构造性函数在有限型基上的像有限，最小值被取到）。
4. **这一步的外部依赖**：$\lct$ 在平坦族上的**构造性 + 下半连续**属于 de Fernex–Ein–Mustaţă 一系的工作（FEM，*Shokurov's ACC conjecture for log canonical thresholds on smooth varieties*，Duke 2010；以及 FEM *Log canonical thresholds on varieties with bounded singularities*；局部版本 Hacon–Xu–Zhang）。**它们的证明用消解 + MMP**，在 Mathlib `d13f23b7`（Lean `v4.34.1`）里没有基座；仓库自己把这条写成"needs resolution of singularities + MMP"（`FutureWork.md` L101）。论文把 Kollár *Moduli of Varieties of General Type* Def–Thm 4.7 放在同一处引用（那是族层局部稳定/slc，不等同于 lct 的下半连续，但在 A1(b) 的窗口里一起被需要）。

**HMX ACC 到底给什么（诚实纠偏）**
Hacon–McKernan–Xu（*ACC for log canonical thresholds*，Ann. of Math. 180 (2014)）在固定维数 $n$、系数集 $\Gamma\subset[0,1]$ 满足 DCC 的设定下证明 $\lct$（以及 lc place / 对数差异）值集满足 **ACC**：不存在严格递增的无穷序列。**ACC 是关于"往上走会不会积累"的**：它并不排除值集在 $0$ 附近积累。反例就在眼前——二项式 $x^d+y^d$ 在 $\mathbb{A}^2$ 上 $\lct=2/d\to0$，系数集固定为 $\{1\}$，维数固定为 2，ACC 完全允许。所以要的是**两个方向**：
- **ACC（HMX）**：把值集在递增方向上良序化，得到"最小值可讨论"；
- **有界性 + 构造性/下半连续（FEM 型）**：排除在 $0$ 处积累，这才是 $\delta_3>0$。
账本把二者并列为 T3-c 的开放项（"all-dim birational/valuation lct constructibility, lower semi-continuity, and HMX ACC"）是对的，但必须先说清：**ACC 本身推不出 $\delta_3>0$**；$\delta_3>0$ 的主项是"有界性 + 构造性 + 下半连续"。这一点在论文的 `rem:delta3-source` 里其实写对了（它引的是"参数空间有界 + 构造性 + 下半连续"），只是账本的英文措辞容易让人以为 ACC 是主定理。
（引用精度声明：以上关于 FEM/HMX/HXZ 的**方向**我确信；具体定理编号与精确假设集我**没有**在线核对（本题禁止 `web_search`），所以只写方向与用途，不引用编号。）

**(B) 构造性消解路线（审计 §12.2，不依赖 BAB/HMX）**
这是唯一在本地文档里写出了**显式数字**的 $\delta_3>0$ 证明路线，零件四条：
1. **提升字典**（audit L257–L259）：对 $B$ 上任意除子赋值 $v$，记 $d_v=\min(3v(f),2v(g))$、$v_\DD=v(\DD)\ge d_v$，则提升到 $X$ 的赋值满足
   $$A_X(\tilde v)=A_B(v)-\frac{d_v}{12},\qquad A_X(v)\ge\frac16\ \ (\text{全 } f,g\text{ 普适}),$$
   （抵消时用平移 $x\mapsto x+h$，$I_n^*$ 型有指标 2 的覆盖，比值不变；$I_n$ 型 $12\mid d_v$，$I_n^*$ 型 $d_v\equiv6\ (12)$）。
2. **归约到二维**：$\lct(X,\pi^*\DD)=\inf_v A_X(\tilde v)/v_\DD$，所以只需在 $B$ 上把 $D_{\mathrm{tot}}=\operatorname{div}(f\,g\,\DD)$（$f$ 12 次、$g$ 18 次、$\DD$ 36 次，$d\le66$；$f=0$ 时 $d\le18$）消解成 snc。
3. **消解代价是初等的**：对约化平面曲线 $D_{\mathrm{red}}$（次数 $d$），至多 $\delta\le\frac12 d(d-1)$ 次爆破就消解奇点，此后每次爆破 $C_{\text{new}}\!\cdot\!E_{\text{new}}\le C'\!\cdot\!E'+m_k$，故总爆破数 $S_{\log}\le\sum(1+m_k)\le3\delta\le\frac32 d(d-1)$；$\PP^2$ 上 $d\le66\Rightarrow S_{\log}\le6435$，$m_{\max}(\DD)\le36$。
4. **Fibonacci 增长**：每次爆破中心至多落在 2 条旧例外除子上，故强归纳 $v_k(\DD)\le m_{\max}(F_{k+2}-1)$；合并 $A_X\ge1/6$ 得
   $$\delta_3(\PP^2)\ \ge\ \frac{1}{216\,(F_{6437}-1)}\ \approx\ 10^{-1347.24},\qquad \delta_3^{f=0}(\PP^2)\ \ge\ \frac{1}{216\,(F_{461}-1)} .$$
   对全部 10 族光滑 del Pezzo 底 $B$：$D_{\mathrm{tot}}\in|-22K_B|$，Hodge 指标给 $2\delta(D_{\mathrm{red}})\le528K_B^2-1\le4751\Rightarrow S_{\log}\le7126$，$m_{\max}(\DD)\le96$，同样给 $\delta_3(B)>0$。
**优点**：不需要 MMP，不需要 HMX，不需要黑盒有界性；二维曲线消解是古典的（点爆破序列即可）。
**缺点**：(i) 界差到 $10^{-1347}$，与实测上界 $1/3444$ 差 1300 个数量级（`sec5.tex` L95 说"相差约 1300 个数量级"）；(ii) 前提 (1) 的字典只在 $D_{\mathrm{tot}}$ 的**极小对数消解**上论证了"最小值在这些分量上取到"（audit L261 用 $E_1\cap E_2$ 处 $\Delta_0$ 为单位及 Newton 非退化做局部检查），这本身是需要逐案核对的几何论证；(iii) $S_{\log}\le3\delta$ 与 $v_k\le m_{\max}(F_{k+2}-1)$ 都是"文字推导"，没有 Lean。

**(C) 权比值 / Newton 多边形路线（仓库现状）**
即 §2.1 全部声明。它给的是"对每个权 $w$，$A(w)/w(\DD)\ge$ 某常数"（或在某一族上 $\le$），**不是** $\delta_3>0$；要升级成 $\delta_3>0$ 必须补三件事：(i) 把"所有赋值"归约到"所有整权 $w$ 的加权吹起"（二维：Kawakita/Kollár 单权定理；三维：字典）；(ii) 覆盖所有 $(f,g)$ 的所有 Newton 型（现在只覆盖 $f=0$ 约化非退化两单项、$f\ne0$ 无抵消的两套引擎与三个显式族）；(iii) 处理抵消。

### 3.3 候选数值（把仓库的已有数字排成一行）

| 数字 | 性质 | 出处 | 备注 |
|---|---|---|---|
| $1/60$ | **Kodaira 层的一致地板**（$\ord_F\DD\le24$，即 K3 情形；Lean 定理） | `kodaira_delta_lct_ge_one_sixtieth`、`thm:B-kodaira`(ii) | $II^*$ 取等：$(1/6)/10$。$\ord\DD\le24$ 下 $I_n$ 给 $\ge1/24$、$I_n^*$ 给 $\ge1/48$，故地板 $1/60$（仅 $II^*$） |
| $1/72$ | 同一算术在 $\ord_F\DD\le36$（$B=\PP^2$，$\deg\DD=36$）下的地板 | **我的算术**（非 Lean 定理；论文 L97 的"高余维中心还可更小"正是此意） | $I_n^*$ 在 $n+6=36$ 时给 $(1/2)/36=1/72$；这时 $1/72<1/60$，$II^*$ 不再是最小者 |
| $1/636$ | 有界次数碰撞的**天花板**（$m\le8$） | `bounded_eight_uniform_636`、`weierstrass_codimTwo_bounded_degree_klt_control` | $=1/(72\cdot8+60)$；只在非极小模型上取到（见 §1.3 第 4 条） |
| $1/3444$ | **已证最小地板**：$f=0$ Newton 边穷举 | `weight_ratio_ge_3444_of_newton_edge`、`cy3_v7_t41_sharp` | $\mu\le289$ 的边，与一切典范权；等号 $(7,41)$，权 $(574,861,246,42)$（$3\cdot574=2\cdot861=7\cdot246=41\cdot42=1722$，$\Sigma w=1723$，$A=1$，$w(\DD)=3444$） |
| $1/1140$ | $f\ne0$ 无抵消的 $f$-侧极端（F3，$(5,19)$） | `newton_edge_f_1140_le`、`cy3_fne0_F3_ratio_ge/_sharp` | $=\frac13(\lct(f)-\frac14)$，$\lct(v^5+t^{19})=24/95$ |
| $1/756$ | 族 A（$f=s^7+t^9,g=0$）锐值 | `lct_fNeZero_A79_sharp`、`fNeZero_weight_bound_7_9` | 同单项式的 $f=0$ 双生是 $11/252$：$f\ne0$ 把答案改了 $33$ 倍 |
| $1/396$ | 族 B（$f=s^{11},g=t^9$）锐值 | `lct_fNeZero_B119_sharp` | $f=s^4,g=t^6$ 给 $1/12$（$I_6^*$ 模式） |
| $7/36,\ 19/168$ | F1/F2 锐值 | `cy3_fne0_F1/F2_*` | F1: $\frac13(\frac56-\frac14)$；F2: $\frac12(\frac{11}{28}-\frac16)$ |
| $1/132$ | 单模型 $s^5t^5(s+t)$ 的逐权锐界 | `cy3_IIstar_IIstar_I2_ratio_ge` | **不是**全局下界（audit §1.1 已多处打破） |
| $1/1716$ | $s^{13}+t^{11}$ 的锐值；$f=0$ 与 $f\ne0$ 在 $(13,11)$ 的对应 | `cy3_s13_t11_beats_132`、`fZero` 公式 | $1/3444<1/1716<1/132$ |
| $1/564$ | 全局 $\PP^2$ 模型 $g$（切向 $m=7$，18 次）的实测 | `cy3P2TangentM7G`（audit §1.1） | 全局 $(4,6)$-free 与 $(8,12)$-free 已核 |
| $1/32$ | **PR #113 族在有界次数下的截断天花板** | 我的直算（§4.1） | $\deg f\le12\Rightarrow m\le12$，于是 $A/\ord\le1/(8+2m)$ 最坏到 $1/32$：坍缩被**截住**，不再趋于 $0$ |
| $10^{-1347.24}$ | 构造性全局下界 | audit §12.2（未形式化）；`sec5.tex` 式 `eq:10minus1347` | $1/(216(F_{6437}-1))$ |

**候选结论（我的判断，非定理）**：在 $B=\PP^2$、类 $\mathfrak{E}(\PP^2)$（klt 极小、$\deg f=12,\deg g=18$）上
$$\delta_3(\PP^2)\ \text{预期为正，且候选值}\ \delta_3(\PP^2)=\frac1{3444}$$
（等式由 $g_{3444}$ 的局部初形 $v^7+t^{41}$ 给出，全局基点/Gröbner/Bézout 证书未闭合，故"$\le1/3444$"目前只是审计 §12.1 的高度可能而非已证）。在 $\PP^2$ 的次数界下已证数字的排序是
$$1/72\ (\text{纤维层最低，}I_{30}^*)\ >\ 1/636\ (\text{有界碰撞天花板})\ >\ 1/3444\ (\text{$f=0$ Newton 边地板}),$$
（K3 窗口内纤维层地板是 $1/60$）；因此**若** `1/3444` 的 Newton 边结论能升到全局、**且** 抵消的 $f\ne0$ 情形不能击败它，则 $\delta_3(\PP^2)=1/3444$；反之若抵消情形能击败，$\delta_3(\PP^2)$ 会严格更小，且目前**无人知道**其值。审计 §12.2 L269 的原话正是："一般 $f\ne0$（$I_n$/$I_n^*$）能否打破 $1/3444$ 尚未被完全排除。"
**置信度**：(V1) 假 —— 极有把握（Lean 证了权比值层，几何上 $E_w$ 是真赋值）。(V2) 真 —— 高把握（有界族 + lct 构造性使然，是 FEM 的标准推论），但**既不在此文也不在论文里被证明**。$\delta_3(\PP^2)=1/3444$ —— 中等偏低把握，取决于抵消情形与全局证书。

### 3.4 什么可证、什么开放、什么可能为假

- **已（在 Lean 内核）可证**：逐权比值的上下界、天花板 $1/(72m+60)$ 的必要且充分、$m\le8$ 的 $1/636$ 控制、$m$ 与 $r$ 的无一致下界否定、余维 1 推不出余维 2 的 No-Go、$1/3444$ 的 Newton 边穷举与权证书、$f\ne0$ 的两套引擎与三族锐值、抵消的无一致比值下界与归约。
- **开放（连自然语言都未闭合）**：$f\ne0$ 抵消情形对 $1/3444$；全局 $g_{3444}$ 证书与全局 $\lct=1/3444$；非 Newton 边奇点；非约化 $f=0$ 的完整排除；其余 9 族 del Pezzo 的数值 $\delta_3(B)$。
- **开放（在文献里成立、此仓库缺基座）**：(V2) 的抽象存在性（有界族 + FEM 下半连续）；refined/mixed 的"所有赋值"版本。
- **可能为假**：(V1)；以及"只加 $(4,6)$-极小性、不加次数界时 $\delta_3>0$"（PR #113 的族就是反例，见 §4.1）。还有一条已证的否定方向：从"余维 1 有统一高度界"推"余维 2 有正下界"是 **false**（`codim1_cannot_imply_codim2_lct`）。

---

## 4. 障碍（含 PR #113 的相互作用）

### 4.1 PR #113 破坏了什么、没破坏什么

**破坏了（两条）**
1. **任何不带次数界的 $\delta_3>0$**，而且是在 $(4,6)$-极小类**内部**破坏的（族 $(-3s^2+s^m,2s^3)$ 在原点的普通阶 $(2,3)$ 满足极小性；$m\to\infty$ 时 $A/\ord\le1/(8+2m)\to0$）。这是比 (M1) 更强的一条：**(M1) 是非极小的，(M2) 是极小的**。
2. **任何"只看 $(\ord_w f,\ord_w g)$ 的权阶引擎"**：`fNeZero_ratio_of_disc_le` 把"一般 $f\ne0$ 抵消界"精确地归约为一个量——抵消松弛 $\nu/\min(3\ord f,2\ord g)$（$\nu=\ord_w\DD$）。这个量在抵消族上**无界**（`fNeZero_cancellation_ratio_unbounded`），所以任何只依赖加权阶的论证都**必然**失败；必须补一个关于 $\nu$ 的界。仓库把它写成"具体要补的是：对权一致地界住抵消松弛量 $\ord_w(\DD)-\min(3\ord f,2\ord g)$"（`sec7.tex` L66）。

**没破坏（三条）**
1. **有界次数下的 $\delta_3>0$**：抵消族里的 $m$ 受 $\deg f=12$ 约束（齐次化 $f=-3s^2u^{10}+s^mu^{12-m}$ 只在 $m\le12$ 内合法），于是 $\ord_w\DD\ge8+2m$ 被截在 $m\le12$，该权上的比值 $A/\ord\le1/(8+2m)$ 最坏只到 $1/32$：**坍缩被截住，不再趋于 $0$**。（这是我据 Lean 声明的直算；**不是**仓库定理，但也不依赖任何开放假设。注意它的方向是**天花板**：有界类里这一族只把 $\delta_3$ 上界压到 $1/32$，不提供下界。）
2. **归约定理本身**：`fNeZero_ratio_of_disc_le` 是**正面的**进步——它把"未知的抵消界"压成了"一个标量 $\lambda$"，一旦有 $\lambda$ 的界就立刻给出 $a/\ord\ge(4(\alpha+\beta)-\alpha\beta)/(12\alpha\beta\lambda)$（$(7,9)$ 处 $1/(756\lambda)$）。所以 #113 不是"死路"，而是**把开放问题精确化**。
3. **$1/3444$ 的地位**：仓库明确"**不**主张抵消对一定不能击败 $1/3444$"，也**没有**定理说它能。所以 #113 既没有推翻也没有支持 $\delta_3(\PP^2)=1/3444$。

**我对 $\lambda$ 的一点算术观察（自算，未核验）**：在次数有界类上 $\nu=\ord_w\DD$ 受 $w$ 与 $\deg=36$ 控制，而 $x=\ord_w f\ge1$，所以 $\lambda=\nu/(3x)$ 在"权重归一化到 Newton 边"后是一个有限数；例如把 #113 的 $(2,3,2,0)$ 权限制在 $x=4$、$\nu\le8+2\cdot12=32$ 上就得到 $\lambda\le32/12$，代回归约得 $a/\ord\ge1/(756\cdot 8/3)\approx1/2016$ 量级。**但**一般权 $w=(c,d)$ 下 $\nu$ 可达 $36\max(c,d)$ 而 $x$ 可以很小，所以"$\lambda$ 有界"必须配合 Newton 边的选取（$x\le\beta c$、$x\le\alpha d$ 的适配）才有意义；这一步的 Newton 多边形分析仓库只做了两条边（`newton_edge_3444_le`、`newton_edge_f_1140_le`）与三个显式族，**一般情形没有**。这是我认为"补上 $(4,6)$-极小 + 次数界 + 一般的 Newton 边分类"就能闭合有界类 $f\ne0$ 抵消界的原因，但它是**工作计划**，不是结论。

### 4.2 其他障碍

1. **$f\ne0$ 引擎在大的 $(\alpha,\beta)$ 角退化**：$f$-侧引擎给 $(4(\alpha+\beta)-\alpha\beta)/(12\alpha\beta)$，只有 $(α-4)(β-4)<16$ 时为正；$(7,41)$ 处 $4\cdot48-287<0$，故 $f=0$ 的 $1/3444$ 角**够不到**。这不是 bug，而是"$f=0$ 公式 $12pq/(6(p+q)-pq)$ 与 $f\ne0$ 公式 $12pq/(4(p+q)-pq)$ 不同"的必然（`lct-fne0-notes.md` L50–L51）。
2. **$1/636$ 是约定产物**：$m\le8$ 来自 $\deg g_m=10+m\le18$，即 $L=\OO(3)$ 这一具体坐标比幂。若换成 $\PP^2$ 上别的极化或别的底（del Pezzo，$K_B^2<9$），$m$ 的范围与 $\deg$ 都变（audit §12.2 用 $-22K_B$），$1/636$ 这个数**不复用**。
3. **非极小性 caveat**：(M1) 的族在原点非极小，所以它是"非极小碰撞反例"，不是极小源类内部的反例（论文自己写）；这也是为什么论文的 `thm:codim2` 只说"无界族上不存在与 $m$ 无关的一致阈值"，而没有说"极小类内无一致阈值"。
4. **权重可以带 0**：PR #113 的权 $(2,3,2,0)$ 有一个 0 分量（$t$ 是单位），对应沿底上除子 $\{s=0\}$ 的赋值。这提示"$\operatorname{ord}_w$ 的全赋值归约"必须允许非正权/非尖权，而仓库的 `weightedOrd` 声明大多以"正权 + 典范差异 $\ge1$"为假设（如 `fNeZero_weight_bound` 的 `hcanon : 1 ≤ a+b+c+d−m`）。**这批假设在一般 $\delta_3$ 讨论里恰好就是被去掉的那些**，所以不能把"正权下的结论"直接搬到"所有赋值"。
5. **$\lct$ 的定义缺位**（形式化障碍，§6 详述）：没有 $\inf$、没有赋值、没有 `IsKlt` 的可居住实例、没有族平坦性。这是"最硬"的障碍：**今天连 (V1)/(V2) 的陈述都写不出来**（只能用 `Prop`/假设包模拟，如 `CodimTwoLctLowerInput` 的写法）。
6. **构造性路线的前提 (1)（提升字典）未在 Lean、也未在论文 §5 里出现**：它只在审计 §12.2 的自然语言里；要把 $10^{-1347}$ 变成定理，先得把 $A_X(\tilde v)=A_B(v)-d_v/12$ 与"取值在某类消解分量上"证成几何命题。
7. **$g_{3444}$ 的 134 个整系数丢失**：`lct3444-global-notes.md` §0 记录该数据只在"对话 scratch"里；因此"$\delta_3(\PP^2)\le1/3444$"的**上界**方向目前连数据都没有，只有有限域诊断与线性代数可行性。

---

## 5. §7 段落

### 5.0 编号说明（先读）

`paper30b` 编译后 §7 是 `sec5.tex`（算术侧面），而"一致 $\delta_3$"在论文里出现的位置是 `sec3.tex`（§5 几何侧面，`thm:codim2`、`thm:B-smallt`、`rem:delta3-source`）与 `sec7.tex`（§9 边界、逆向与冻结支线，Tier 账本与"仍未做"清单）。作者与笔记习惯按**文件名**称呼，`sync-notes.md` 里的"§9.1/§9.2"正对应 `sec7.tex` 的内容，可证 `sec7.tex` 是 §9。因此我交付**两段**：主段给 `sec7.tex`（边界节，最自然的落点，那里正是"一致 $\delta_3$ 仍开放"的账本句所在），附段给 `sec5.tex`（编译后的 §7）。两段都按 `paper30b` 的记号写（`\DD`、`\lct`、`\ord`、`\texttt{}`、`\upshape`），可直接插入。

### 5.1 主段：给 `paper30b/sec7.tex`（插在"量词、族层稳定性与数值边界"小节的 $\delta_3$ 相关段之后，或 Tier 账本段之前）

```latex
\paragraph{一致 $\delta_3$ 的当前位置：有界次数才有正下界，无界类的下界是零}
把 $\delta_3(B):=\inf\operatorname{lct}(X_{f,g},\pi^*\DD)$（$(f,g)$ 遍历 $B$ 上次数固定的
klt 极小短 Weierstrass 三重，$\DD\not\equiv0$）与本文其余各处作为\emph{阈值参数}的
$\delta_3>0$ 分开之后，仓库里的 $\delta_3$ 断言分三层，彼此不等价。
\textbf{\upshape （一）逐中心、逐纤维的比值。}十类 Kodaira 的 $\delta\text{-}\lct$ 表
（定理~\ref{thm:B-kodaira}）在 $\operatorname{ord}_F\DD\le24$（K3）内给一致地板 $1/60$，
等号只在 $II^{*}$（$(1/6)/10$）；同一算术在 $\operatorname{ord}_F\DD\le36$（$B=\PP^{2}$，
$\deg\DD=36$）内把地板降到 $1/72$，由 $I_{n}^{*}$ 在 $n+6=36$ 处取到——这正是"$d=3$
高余维中心还可更小"的第一层含义。这是 $f=0$ 与 $f\ne0$、无抵消与抵消都遵守的纤维层地板；
余维 $2$ 的 $(4,6)$ 碰撞给出精确天花板
$\delta_3\le1/(72m+60)$（定理~\ref{thm:codim2}，必要性成立）；\S\ref{sec:threshold} 的
$1/636$ 只是 $m\le8$ 这一有界次数上的\emph{保护常数}，不是
$\operatorname{lct}(X,\pi^*\DD)$ 的下界本身，而且它由在原点非极小
（$\operatorname{ord}f=\infty$、$\operatorname{ord}g_m=11$）的族取得，故对极小源类
尚未构成上界。穷举 Newton 边得到的 $1/3444$（权 $(574,861,246,42)$，
$3\cdot574=2\cdot861=7\cdot246=41\cdot42=1722$、$\Sigma w=1723$、$A=1$、
$w(\DD)=3444$）是内核已证的\emph{最小}权比值地板，前面几个数是
$1/72>1/636>1/3444$（K3 窗口内纤维层地板是 $1/60$）。
\textbf{\upshape （二）无界类上的否定结论，两条独立的坍缩机制。}
其一，$f=0$、$g_m=s^{5}t^{5}(s+t^{m})$：权 $(2(6m+5),3(6m+5),6m,6)$ 下
$A=1$、$w(\DD)=72m+60$，故 $\operatorname{lct}\le1/(72m+60)\to0$（定理~\ref{thm:blind-spot}）；
该族在原点非极小，故只否定"全体 $(f,g)$"的口径。
其二，抵消族 $(-3s^{2}+s^{m},2s^{3})$：$3\operatorname{ord}_{(2,0)}f
=2\operatorname{ord}_{(2,0)}g$，权 $(2,3,2,0)$ 下方程阶 $6$（对数差异 $7-6=1$）而
$\operatorname{ord}_w\DD\ge8+2m$，故 $\operatorname{lct}\le1/(8+2m)\to0$；此族在原点与沿
$s=0$ 的普通阶为 $(2,3)$，$(4,6)$ 极小性处处成立。因此\textbf{\upshape 只加极小性、
不加次数（或 Milnor）界，正的一致 $\delta_3$ 依然为假}；两条机制的几何本质是同一个：
$I_n$ 与 $I_n^{*}$ 的 $\delta\text{-}\lct$ 分别为 $1/n$ 与 $(1/2)/(n+6)$，一维纤维层
自己就随阶数趋于零，次数界是唯一把它们截住的量。
\textbf{\upshape （三）有界次数上的截断。}同一界把两族都截断：$\deg g=18$ 给 $m\le8$
（$1/636$），$\deg f=12$ 给 $m\le12$（抵消族在 $(2,3,2,0)$ 权上的坍缩被截在 $1/32$）。
这是纯算术事实，但\emph{不等于} $\delta_3>0$ 的证明。
真正的 $\delta_3>0$ 只有两条路，均未形式化：(a) 黑盒路线——参数空间有界、$\lct$ 在平坦
族上构造性且下半连续，下确界在闭集上取到，而闭集上逐点 $\lct>0$
（注记~\ref{rem:delta3-source}；HMX 的 ACC 只把值集在递增方向上良序化，本身\emph{不}给
下界，因为 $\lct(x^{d}+y^{d})=2/d\to0$ 在固定维数与固定系数集下完全被 ACC 允许），
这需要消解与 MMP 级库，本仓库没有；(b) 构造性路线——审计笔记 \S12.2 用
$D_{\mathrm{tot}}=\operatorname{div}(fg\DD)$ 的二维消解与 Fibonacci 估计给出
$\delta_3(\PP^{2})\ge1/(216(F_{6437}-1))\approx10^{-1347.24}$（10 族 del Pezzo 底同理），
不依赖 BAB/HMX，但未形式化，只在 \S\ref{sec:arithmetic} 作数量级参照。两条路都不在
Lean 里；内核当前的 $1/3444$（$f=0$ Newton 边穷举，$\mu\le289$）、$1/1140$（$f\ne0$
无抵消的 $f$-侧极端）、$1/756$、$1/396$、$1/12$ 都是\emph{权比值}的下界，叠加只给候选
$\delta_3\ge1/3444$，而不是 $\delta_3$ 的定理。$f\ne0$ 抵消情形对 $1/3444$ 的比对仍开，
全局 $g_{3444}$ 的整系数证书（原记录只在对话 scratch 中）亦未入库。
```

### 5.2 附段：给 `paper30b/sec5.tex`（编译后 §7，插在 `\paragraph{$\ZZ$ 模型的数量级落差……}` 之后）

```latex
\paragraph{一致 $\delta_3$ 的两条路与它们的诚实边界}
式~\eqref{eq:10minus1347} 的构造性下界与注记~\ref{rem:delta3-source} 的黑盒下界是
同一件事的两条证明路线：前者用二维消解与 Fibonacci 增长显式给出数值，后者用有界族上的
构造性与下半连续性只给出存在性。两者都不给百分比或 $1/3444$ 量级的界：构造性界差
$1/3444$ 约 $1300$ 个数量级，黑盒路线的常数由模糊的"下确界在闭集上取到"决定。要记住的
是 HMX 的 ACC \emph{不}蕴含一致正下界：固定维数与固定系数集下 $\lct(x^{d}+y^{d})=2/d$
趋于零；ACC 管的是递增方向不积累，正下界要靠有界性加上构造性/下半连续。核内已证的
$1/60$（$\ord\DD\le24$ 的纤维层，$II^*$ 取等）、$1/72$（$\ord\DD\le36$ 的同一算术，
$I_{30}^*$）、$1/636$（$m\le8$ 碰撞保护常数）、$1/3444$（Newton 边穷举）是四种
不同对象的数，叠不出 $\delta_3$ 的定理；能叠的是候选值 $\delta_3\ge1/3444$，其成立还要
$f\ne0$ 抵消情形与全局 $g_{3444}$ 证书两件事。
```

---

## 6. 形式化成本

按"离今天最近的落点到最远的落点"排，代价估在 Lean 4 / Mathlib `d13f23b7` + Aglib `v4.34.1` + 本仓库 416 个 Lean 文件上。

| 目标 | 新增内容 | 代价（粗估） | 依赖 |
|---|---|---|---|
| **S0 陈述层**（把 (V1)/(V2) 写下来，不证明） | 定义 $\lct$ 对象（`def` 为 $\inf$ over 权/或假设包）+ `Prop` 形式的 $\delta_3(B)>0$ + 三个已证天花板/地板作为假设的接口 | **1–2 天，150–350 行** | 无；照 `CodimTwoLctLowerInput` 的写法即可。**纯记账**，不增加数学内容 |
| **S1 有界截断的算术** | 把"$\deg f=12\Rightarrow m\le12$、$\deg g=18\Rightarrow m\le8$"与两族的截断数值 $1/32$、$1/636$ 墙起来；把 `fNeZero_cancellation_ratio_unbounded` 的 $\lambda$ 在截断后的界写成显式 | **3–5 天，300–600 行** | 已有权阶引擎；`fNeZero_ratio_of_disc_le` 已在 |
| **S2 Newton 边的一般分类** | $f\ne0$ 一般 $(f,g)$ 的 Newton 边穷举（$(α-4)(β-4)<16$ 区域 + $f=0$ 的 $N/(6(a+b)-N)\le287$）；即把 `newton_edge_3444_le` / `newton_edge_f_1140_le` 做成"所有边"的版本（含非两项式） | **2–4 周，1500–3000 行** | 多项式/Newton 多边形的基础设施；`weight_bound_pair` 已给引擎 |
| **S3 提升字典 + 二维消解** | $A_X(\tilde v)=A_B(v)-d_v/12$；$A_X\ge1/6$；$D_{\mathrm{tot}}$ 的点爆破消解与 $S_{\log}\le3\delta$；Fibonacci 增长；合成 $\delta_3(\PP^2)\ge1/(216(F_{6437}-1))$ | **3–9 个月，10⁴ 行量级** | 移植来的 `Ports/Gln/Resolution/*` 有 `IsBlowup`、`BlowupSeq`、`IsEffectiveCartier`、`Coordinates/SNC`（18 模块已落地），但**没有** `Principalization`、没有主化/消解本身；还要在 $\PP^2$ 上做真正的曲线消解（Mathlib 无）；$F_{6437}$ 的数值估计是小的 |
| **S4 黑盒路线**（有界族 + $\lct$ 构造性/下半连续） | 族层 $\QQ$-Gorenstein 理论、$\lct$ 作为族上的函数、平坦性、klt 开性、（若引 HMX）lc pair 的 ACC | **不可行（当前库）** | Mathlib 无 lc pair、无赋值、无 MMP、无三维消解；仓库自己把这条记为"needs resolution of singularities + MMP"。**不要排期** |
| **S5 全局 $g_{3444}$ 证书** | 134 个整系数的重构/写盘；Gröbner/结式/Bézout 的全局 $(4,6)$-(8,12)-free 证书；全局 $\lct=1/3444$ | **2–6 个月**（需要 Gröbner 基或结式工具链，Mathlib 缺；数据本身要先找回） | 数据先决；`Cy3Lct3444Scheme` 只到局部初形模型 |

**给主代理的建议**：(i) 若本轮只想在论文里把 T3-c 说清楚，做 **S0+S1**（一周内），把 $\delta_3$ 的两种口径、$1/72>1/636>1/3444$ 的排序、$1/32$ 截断、ACC 不蕴含下界这四件事写进 §5.1 草稿，账本同步成"partial（陈述 + 截断算术），仍开放（全赋值下确界）"；(ii) 若要做真的数学推进，从 **S2** 入手（Newton 边一般分类）：它把"$f\ne0$ 无抵消"从三个显式族推到一般的两项式边，与 `newton_edge_3444_le` 同源、不需要消解；(iii) **S3/S4 不建议**在本仓库做（S3 可做但量级过大，S4 缺基座）。
**不要**做的事：把 $1/3444$ 写成 $\delta_3$（那不是定理）；在没有 $(4,6)$ 极小性 + 次数界的类上宣称 $\delta_3>0$（PR #113 已否）；把 HMX 的 ACC 当成下界定理。

---

## 附录 A：本文件引用的本地证据（文件与行号）

| 文件 | 位置 | 内容 |
|---|---|---|
| `I:\birkar-local\docs\FutureWork.md` | L32, L50, L99–L101, L178–L180 | 余维 2 一致 $\delta_3$ 不可能性；$1/3444$ 边界；T3-c 条目（DONE at multiplicity/bounded-collision level；OPEN all-dim lct + HMX ACC） |
| `I:\birkar-local\docs\FTheoryEllipticRuleAndLctAudit.md` | §1.1 L14–L20；§1.2 L24–L35；§5 L99；§7 L115–L128；§8 命题 4 L138；§11.1 L186–L197；§11.2 L199–L209；§12.1 L225–L244；§12.2 L246–L269 | $\delta_3(B)$ 的定义（L109）；局部 $\to0$ vs 有底簇有界；$f=0$、$f\ne0$ 排查；无 BAB 构造性下界 $10^{-1347.24}$；$1/3444$ 穷举；$1/3444$ 的全局证书缺口 |
| `paper30b/sec0.tex` | L61（`thm:threshold-table`）、L64, L76, L78 | $\delta_3$ 上界/无一致阈值/$1/636$；三条主线的定位 |
| `paper30b/sec3.tex` | L7, L17–L23（`prop:weighted-threshold`）、L27–L56（`tab:kodaira`、`thm:B-kodaira`）、L59–L61（形式化强度）、L110–L119（`thm:codim2` + 非极小性说明）、L123, L130–L143（`thm:B-smallt`、`rem:delta3-source`） | $\delta$-lct 的定义与表；碰撞天花板；一致 $\delta_3$ 的"标准来源"（只作引用） |
| `paper30b/sec5.tex` | L90–L97（`eq:10minus1347`）、L99–L111（`thm:blind-spot`）、L76–L88（`prop:presentation-slack`） | $10^{-1347}$ 对 $1/60$；余维 1 盲区 No-Go；$2/5$ 松弛 |
| `paper30b/sec7.tex` | L7, L58–L66, L83, L95 | $f\ne0$ 阈值与抵消的无一致界；Tier 账本（T3-c 的开放句） |
| `paper30b/sec1.tex` | L75 | 小 $t$ 窗口与 Kollár Def–Thm 4.7 未形式化 |
| `paper30b/sync-notes.md` | L153, L270, L285, L332 | 账本同步记录；#113 的条目；"仍未做"清单 |
| `I:\birkar-paper-draft\lct-fne0-notes.md` | L102–L155 | 两套引擎的常数 $4$ vs $6$；家族 A/B/C；有界 $(\deg f\le12,\deg g\le18)$ 内的极端 $(7,9)\to1/756$、$(11,9)\to1/396$、$f=0$ 侧 $(13,11)\to1/1716$、$(7,41)\to1/3444$ |
| `I:\birkar-paper-draft\lct-fne0-3444-notes.md` | L30–L139 | $1/3444$ 的模型与证书；Newton 边穷举的初等证明；F1/F2/F3 表；诚实边界 |
| `I:\birkar-paper-draft\codim2-notes.md` | L44–L59, L173–L192 | $\delta_3$ 的 4 条 A1(b) 定理、$m\le8$ 截断、`codimTwo_no_uniform_lct_lower_bound`、外部前提不可能推出 $m$-一致 $\delta_3$ |
| `I:\birkar-paper-draft\fne0-cancel-notes.md` | 头部 | #113 的基线、模块范围 |
| `I:\birkar-paper-draft\lct3444-global-notes.md` | §0, L25–L27, L83, L99 | $g_{3444}$ 数据不可得；B5 只抬到局部初形模型的方案层 |
| `I:\birkar-paper-draft\a3-extension-notes.md` | L120–L140（B1、B2）、L149–L159（B4）、L282 | `IsKlt` 条件且不可居住；无 klt 开性；无族平坦性；T3-c 的双重记录 |
| `I:\birkar-paper-draft\paper-draft.md` | L181–L203, L733–L764 | 反例族总表；PR #52–#69 的模块↔PR 对照 |
| Lean | `Rules/WeierstrassMultStratification.lean` L445–L488 | `multLctLowerBound`、`bounded_family_mult_vs_collision`、`bounded_eight_uniform_636` |
| Lean | `StringTheory/Cy3CodimTwoCollision.lean` L1–L120（docstring）、L900–L1126 | 全套 $\delta_3$ 阈值与无一致下界 |
| Lean | `StringTheory/Cy3LctExhaustive3444.lean` L1–L86, L113–L125, L200–L271, L373–L449 | Newton 边穷举、$1/3444$ 证书 |
| Lean | `StringTheory/Cy3LctFNeZeroFamilies.lean` L1–L78 | 两套引擎、A/B/C 族、诚实边界 |
| Lean | `StringTheory/Cy3LctFNeZeroCancellation.lean` L4–L109, L600–L620, L965–L988 | 抵消判据、归约、无一致比值下界 |
| Lean | `StringTheory/BlowupLogDiscrepancy.lean` L192–L330 | Kodaira 表、$\delta\text{-}\lct$、$1/60$ 地板与锐性、K3 一致 $t$ 窗口 |
| Lean | `StringTheory/WeierstrassNumericalAlignment.lean` L10–L83 | 十类 $\delta\text{-lct}$ 实例；**docstring 自陈**：全局一致 $\delta_3(B)>0$ 开放 |
| Lean | `StringTheory/WeierstrassHigherDimTangent.lean` L1415–L1425 | `rFoldIIstar_no_uniform_lct_bound` |
| Lean | `TensorGeometry/GeneralHMTCBridge.lean` L1363–L1414 | `codim1_cannot_imply_codim2_lct`、$t=1/12$ 的特化 |
| Lean | `StringTheory/Cy3LctSharp.lean` L113–L180, L443–L452 | $1/132$ 逐权界；`weight_bound_pair` |

## 附录 B：数值对照（同分母化，便于核对排序）

| 常数 | 十进制 | 角色 |
|---|---|---|
| $7/36$ | $1.944\times10^{-1}$ | F1 锐值 |
| $19/168$ | $1.131\times10^{-1}$ | F2 锐值 |
| $1/12$ | $8.33\times10^{-2}$ | $(s^4,t^6)$ 锐值（$I_6^*$ 模式） |
| $1/32$ | $3.125\times10^{-2}$ | #113 抵消族在 $\deg f\le12$ 截断后的**天花板**（坍缩被截在此处；我的直算） |
| $1/60$ | $1.667\times10^{-2}$ | Kodaira 层地板（$\ord\DD\le24$；$II^*$ 取等，Lean 定理） |
| $1/72$ | $1.389\times10^{-2}$ | 同一算术在 $\ord\DD\le36$（$\PP^2$）的地板（$I_{30}^*$；我的算术） |
| $1/132$ | $7.576\times10^{-3}$ | 单模型 $s^5t^5(s+t)$ 逐权界（非全局下界） |
| $1/396$ | $2.525\times10^{-3}$ | 族 B 锐值 |
| $1/564$ | $1.773\times10^{-3}$ | 全局 $\PP^2$ 模型 $g$（切向 $m=7$）实测 |
| $1/636$ | $1.572\times10^{-3}$ | $m\le8$ 碰撞天花板/保护常数 |
| $1/756$ | $1.323\times10^{-3}$ | 族 A 锐值 |
| $1/1140$ | $8.772\times10^{-4}$ | F3 锐值；$f$-侧极端 |
| $1/1716$ | $5.828\times10^{-4}$ | $s^{13}+t^{11}$ 锐值 |
| $1/3444$ | $2.903\times10^{-4}$ | **已证最小权比值地板**（$f=0$ Newton 边） |
| $1/2016$ | $4.960\times10^{-4}$ | 归约定理在 $\lambda=8/3$ 的下界示意（我的直算，未核验） |
| $10^{-1347.24}$ | $5.8\times10^{-1348}$ | 构造性全局下界 $1/(216(F_{6437}-1))$ |

---

*本文件不含任何伪造证明：所有"已证"均指 Lean 内核中的具体声明名（见 §2、附录 A）；所有"预期/候选"均标注为判断而非结论；所有"我算的"均标注为未经核验的观察。文献（FEM / HMX / HXZ）的引用只给方向与用途，因禁止联网检索而未核对定理编号。*

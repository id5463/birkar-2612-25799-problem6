# 11 — 两条外部输入 **G = ATG Corollary 5.9** 与 **A = SimAdelic Theorem 1.3** 的精确定位（自然语言 / 非 Lean）

> **本文件是什么。** 把题面清单里「只能用外部已知定理」的那两条（C 部）——**G = ATG Corollary 5.9**
> 与 **A = SimAdelic Theorem 1.3**——钉成**精确数学陈述**：
> ① 从 `openai/math` 的 **LaTeX 原文**逐字取出 G 与 A（含它们引用的定义与编号），
> ② 逐字列出本仓用哪个 Lean 结构把它们编码（`PriceInput` / `UniformFamilyHeightBound` / `WeakSimAdelicInput`，字段 + 文件:行号），
> ③ 把 G/A → $t_0=\frac{1-\beta}{b\beta+qH_0}$ 这条阈值链写成编号步骤并标出每条假设的入点，
> ④ 分清「本仓已证」与「仍然外部」，
> ⑤ 给出可直接粘进 `sec7.tex`（编译 §9）的 4–10 行 LaTeX 段，
> ⑥ 给出可引用的预印本目录清单（并说明 `.tex` 有没有）。
>
> **本文件不是什么。**
> * **不是 Lean**：不改 `I:\birkar-local` 的任何文件，未运行 `lake` / `lean`。
> * **不是网搜成果**：本轮**未**使用 `web_search`，`openai/math` 全部经 `gh api`（题面允许的唯一通道）。
> * **不是新数学**：G/A 是外部预印本的定理，本文的增量只是**精确定位 + 逐字引文 + 缺口标定**。
> * **不伪造陈述**：凡本轮**未**亲眼核到的，一律标「**未核**」。
>
> **依据标签（本文件专用）**
>
> | 标签 | 含义 |
> |---|---|
> | `[R]` | **仓库已证**：由 `I:\birkar-local` 某条 Lean 声明直接读出（必给 `文件 : 声明名 : 行号`） |
> | `[X]` | **外部原文**：本轮从 `openai/math` 的 `.tex` **逐字**取到的环境正文（必给 路径 + 行号 + commit sha） |
> | `[D]` | **本稿推导**：由 `[R]`/`[X]` 推出，可逐行复核 |
> | `[H]` | **假设**：接口假设包里的字段，或未形式化的经典输入 |
> | `[G]` | **缺口**：仓库里**没有**的对象或定理；点名它是「工程缺口 / 库缺口 / 开放数学」 |
> | **未核** | 本轮没打开过原文或没读到的行，只按二手记述转引 |
>
> **读入来源（全部只读）**
> * 本地克隆 `I:\birkar-local`，`main` HEAD = **`f5f6f0269785cce36d8bd22dfca0024b81297f27`**（Thu Dec 31 14:22:04 2026 +0800，Merge PR #116）。**行号一律以此为准。**
> * 论文稿 `I:\birkar-paper-draft\paper30b\`（`sec0.tex`、`sec4.tex`、`sec5.tex`、`sec7.tex`、`refs.tex`、`main.tex`）。
> * 同目录 Tier dossier 的既有风格参照：`00-conditional-proofs.md`、`02-r1-pushforward-leray.md`。
> * 外部：`github.com/openai/math`，`main` commit **`a2bbc6fd79ca59f967fa6599169d1e688ca75185`**（`2026-12-31T22:34:17Z`，提交信息 *"Add December 31 mathematics manuscripts and Lean formalizations"*；仓库 `pushed_at` = `2026-12-31T22:34:20Z`）。
>
> **两条工具事实（复现要用）**
> 1. `gh api 'repos/openai/math/git/trees/main?recursive=1'` **是截断的**：返回 `entries=54918`、`blobs=53300`、**`truncated=true`**（在 `lean/OAI/…` 中途截断），因此**搜索 `preprints/` 必须单独取子树**：
>    `preprints` 的 tree sha = `1c52d9fd8876d2d960b99ab4b2f413af5bd4c69e`，`git/trees/<sha>?recursive=1` → **16720** 条、**未截断**。本文件里所有 `preprints/...` 路径均来自这棵子树。
> 2. 顶层目录只有：`.github`、`CONTENTS.md`、`LICENSE`、`README.md`、`history.md`、`lean`、`overview.pdf`、`overview.tex`、`preprints`、`reasoning_traces`。**G、A 的 `.tex` 源码都在 `preprints/.../build/main.tex` 里**（不是只有 PDF）。

---

## 0 结论（先读这一段）

**一句话**：**G 与 A 的原文都找到了，而且是 LaTeX 源码、不是 PDF 转述**——
**G = `preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex` 第 1297 行的 `corollary` 环境 `\label{modular:cor:hilbert}`**（"Invariant Hilbert-space functionals"），
**A = `preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex` 第 215 行的 `theorem` 环境 `\label{thm:A3}`**（"Simultaneous adelic comparison"）；
两者的**编号（5.9 / 1.3）已由共享定理计数器逐个环境数出并核对**；两者在本仓与本仓所称的原作者 Lean 库里**都未形式化**，本仓的做法是**把它们落到 `PriceInput`（+`UniformFamilyHeightBound`）与 `WeakSimAdelicInput` 两个显式接口上**，阈值定理只消费接口，故对外部定理的依赖是**条件**的。

**四条可核对的读数**

1. **G 的作用是「几何/凸性座架」而不是「一条数值不等式」**：5.9 的输出是一个**模谱泛函**（在任意实 Hilbert 空间中放置的任意有理张量上），关键性质是**固定张量的值只依赖各条腿之间的带标号距离**、**非零张量上联合凸**、**对腿位置正齐次**、**每条二进制导线的值 = 其 Hilbert 长度**，并在全部有限构型上相容。我们的 `diagLoss w a λ = w log m − w log ∑_j e^{−λ a_j/w}` 与 `soft_w` 就是这类"联合凸 + 正齐次"泛函的 Weierstrass 侧实例；G 是它的**外部存在性依据**。`[X]`+`[D]`
2. **A 的作用是「把逐张量样本升成一条与 $T$ 无关的概率律」**：我们的 `ColdPrice.exists_pf`（已随 60/60 闭包引入并审计）只给"对每个 $T,s,t$ 存在一组依赖 $(T,s,t)$ 的样本"，**给不出**支撑上的逐点上界 $P_\lambda(T)\le H(T)$（对所有 $T$ 同时）与固定测度的期望。A 正是这一步。`[R]`（`ColdPriceArchBridge.lean:54–61`、`ATGFiveGaps.lean:61–65`、`sec5.tex:186–188`）
3. **接口已自足**：`exists_bounded_weierstrass_weakSimAdelicInput`（`ATGFiveGaps.lean:610–616`）**确实给出一个被占用的 `WeakSimAdelicInput`**（族 = 有界短 Weierstrass 三次曲线 $|f|,|g|\le M$、$q=5$、$w=1$、$h_\infty=\mathrm{Price.arch}(\Phi)$、一致上界 $\log\sqrt{29+7M^2}$），且它经 `toPriceInput` 一步落到 `PriceInput` 再用 `uniform_family_codim1_klt_threshold` 得 $t_0$。**这条实例是自足的，不依赖 G 也不依赖 A**（它走 Hadamard + PID Smith，见该文件 `:608` 的注）。所以"外部"剩下的**只是**：**对一般族（尤其 $B=\PP^2$ 上的一般 $klt$ 短 Weierstrass 三重类）把 G/A 的样本律填进 `sampleVal`/`coldVal` 这两个字段**。`[R]`+`[D]`
4. **盲点 $H_0=22$ 与 G/A 无关，且对 G/A 免疫**：`tangentIIstarCodim1PriceInput_uniform_height`（`ATGFiveGaps.lean:392`）把 $f=0,g_m=s^5t^5(s+t^m)$ 的三个余维 1 分支（阶 $10,10,2$，和 $22$）做成 `PriceInput ℕ (Fin 3) 1` 且 `UniformFamilyHeightBound … 22`；`tangentIIstar_codim1_blind_spot_no_go` 与 `not_uniform_codim1_priceInput_implies_codim2_lct`（`:468–475`）证**任何**余维 1 `PriceInput` 高度界都推不出余维 2 的一致正 $\mathrm{lct}$ 下界。`Cy3CodimTwoCollision.lean:169–174` 把这写成「**即便 G、A 无条件成立也排除**」。`[R]`+`[D]`

**English (one paragraph).** We locate both external inputs in `openai/math` at commit `a2bbc6fd`:
**G** is the `corollary` labelled `modular:cor:hilbert` in
`preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex` (line 1297, numbered 5.9 in §5
"Modular comparison and Euclidean flats", following Theorem 5.8 `modular:thm:flat`),
and **A** is the `theorem` labelled `thm:A3` in
`preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex`
(line 215, numbered 1.3 after Definitions 1.1–1.2). Both `.tex` sources exist, so no PDF paraphrase is needed.
Neither is formalized, in our repository or in `openai/math`'s Lean tree. Our repository therefore does not
inject them as axioms; it encodes their **usable content** as two transparent `structure`s,
`PriceInput` (`TensorGeometry/GeneralHMTCBridge.lean:392`) with `UniformFamilyHeightBound` (`:422`),
and `WeakSimAdelicInput` (`TensorGeometry/ATGFiveGaps.lean:487`), and derives from the interface alone the
codimension-1 threshold `uniform_family_codim1_klt_threshold` (`:435`) with
$t_0=(1-\beta)/(b\beta+qH_0)$, sharp on the interface (`HMTCSharpness.lean`).
`exists_bounded_weierstrass_weakSimAdelicInput` (`:610`) inhabits `WeakSimAdelicInput` unconditionally on
bounded short Weierstrass cubics, so what remains external is exactly the **sample law for a general family**,
never the threshold arithmetic.

---

## 1 **G** 的原文：ATG **Corollary 5.9**（`modular:cor:hilbert`）

### 1.1 定位（`[X]`）

| 项 | 值 |
|---|---|
| 预印本 | OpenAI, *Arithmetic tensor geometry*（`history.md` 记作 **family 382** 的 "Transcendence" 配套稿之一） |
| 目录 | `preprints/Arithmetic-tensor-geometry-December-11-2026/` |
| `.tex` 源码 | **有**：`preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex`（**428909** 字节） |
| 其它文件 | `README.md`（1423 B）、`paper.pdf`（1113805 B） |
| 文档类与日期 | `\documentclass[11pt]{amsart}`；`\title[Arithmetic tensor geometry]{\large Arithmetic tensor geometry}`；`\author{OpenAI}`；**`\date{December 9, 2026}`**（注意：目录名是 December-11，`\date` 写的是 December 9） |
| 编号机制 | `\newtheorem{theorem}{Theorem}[section]` + `\sharedtheorem{proposition/lemma/corollary/definition/remark}`（`aliascnt`，全部**共享同一计数器**并按节重启） |
| 本条 | **`\label{modular:cor:hilbert}`，`main.tex` 第 1297 行**的 `\begin{corollary}[Invariant Hilbert-space functionals]` |
| 编号核对 | `\section` 依次在第 107 / 432 / 583 / 729 / **912** / 1438 … 行 ⟹ 第 912 行起是 **§5 "Modular comparison and Euclidean flats"**；该节内到 1297 行为止的定理类环境恰 9 个（第 938 行 `definition`、959 `lemma`、1057 `lemma`、1101 `lemma`、1144 `lemma`、1225 `lemma`、1235 `proposition`、**1279 `theorem`**、**1297 `corollary`**）⟹ **Theorem 5.8 = `modular:thm:flat`、Corollary 5.9 = `modular:cor:hilbert`**（与 `Cy3CodimTwoCollision.lean:154–156`、`sec5.tex:177` 所称一致） |
| 依赖的编号 | Theorem **5.8**（`modular:thm:flat`，第 1279 行）、Proposition **5.7**（`modular:prop:geometry`，1235）、Lemma **5.6**（`modular:lem:central-flat`，1225）、Definition **5.1**（`modular:def:modorder`，938）、Lemma **5.2**（`modular:lem:modorder`，959）、Lemma **5.3**（`modular:lem:strict`，1057） |

### 1.2 逐字原文（`[X]`；`atg11/build/main.tex` 第 1297–1303 行）

```latex
\begin{corollary}[Invariant Hilbert-space functionals]\label{modular:cor:hilbert}
There is a modular spectral functional for every rational tensor placed in any real
Hilbert space, compatible on all finite configurations. For each fixed
tensor its value depends only on the labeled distances between its legs. On nonzero tensors the system is jointly convex and
positively homogeneous in the leg positions. Each binary wire has value equal to
its Hilbert length.
\end{corollary}
```

**English statement (same words, restated).**
*Corollary 5.9 (Invariant Hilbert-space functionals).* There is a **modular spectral functional** for every
**rational tensor placed in any real Hilbert space**, compatible on all finite configurations. For each fixed
tensor its value depends only on the **labeled distances between its legs**. On nonzero tensors the system is
**jointly convex** and **positively homogeneous** in the leg positions. Each **binary wire** has value equal to
its **Hilbert length**.

> 六项内容可拆读：**(a)** 存在性对象 = 一个「模谱泛函」（modular spectral functional）；
> **(b)** 定义域 = 任意实 Hilbert 空间中放置的任意**有理**张量；
> **(c)** 相容性 = 对一切有限构型相容（isometry-invariant system on $\ell^2$）；
> **(d)** 语义 = 固定张量的值只依赖**带标号**的腿间距离（不是只依赖无标号距离多重集）；
> **(e)** 凸性/齐次性 = 在非零张量上**联合凸**、对**腿位置**正齐次（次数 1）；
> **(f)** 归一化 = 每条二进制导线的值 = 其 Hilbert 长度（这就是 `d(x,y)` 的规范化）。

### 1.3 证明（`[X]`；第 1304–1319 行，摘引骨架）

```latex
\begin{proof}
Apply the frame construction in the proof
of~\cite[Theorem~6.1]{OGeometry} to homogeneous modular
functionals supplied in each dimension by
Theorem~\ref{modular:thm:flat} and the dilation argument after
\eqref{modular:eq:read-entropy}. Specifically, for finitely many
pairs of congruent placements of nonzero tensors in a finite-dimensional subspace of
\(\ell^2\), one can choose a linear isometric embedding of that
subspace in a sufficiently high dimension so that the values within
each pair differ by less than any prescribed tolerance. ...
Taking a cluster
point gives the isometry-invariant system on \(\ell^2\). Each fixed placement
eventually embeds isometrically, so every modular comparison
persists by closedness. An arbitrary finite configuration in a real
Hilbert space has an isometric copy in \(\ell^2\). Its value is
independent of this choice, and any finite compatibility or
convexity condition can be checked by embedding the span of all
its points together.
\end{proof}
```

**证明用的两个外部件**：`\cite[Theorem 6.1]{OGeometry}` 的 frame 构造 + `\eqref{modular:eq:read-entropy}`（第 757 行）之后的 dilatation 论证；
`OGeometry` 的 `\bibitem` 在 ATG 的参考文献里指向 **`preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026`**（*Euclidean geometry in the asymptotic spectrum of tensors*，OpenAI Math Release preprint）。

### 1.4 G 所依赖的定义（全部 `[X]`，逐字）

**(i) 两误差二进预序 `modular:def:modorder`（Definition 5.1，第 938–949 行）** —— 这是 G 的**真正的输入**（也是 Theorem 5.8 的输入）：

```latex
\begin{definition}\label{modular:def:modorder}
For tensors $X,Y$ with dyadic entries in specified bases on
the same set of at least two points, write $X\preceq_{\rm M}Y$ if,
for every $\epsilon>0$ and every positive integer $c$, all sufficiently
large $n$ admit a restriction $P_n$ of at most $2^{\epsilon n}$ direct
copies of $Y^n$ such that
\[
             X^n=P_n+G_n+L_n,\qquad
 (G_n)_i\in2^{cn}\mathbb Z,\qquad |(L_n)_i|\le2^{-cn}.
\]
The restriction maps have dyadic entries of height $O_{X,Y,c,\epsilon}(n)$.
\end{definition}
```

**(ii) 模谱点（第 1047–1051 行，紧随 Lemma 5.2 之后）**：

```latex
A \emph{modular spectral point} is a spectral point over
\(\mathbb Q\) that is also monotone for \(\preceq_{\rm M}\).
We use \emph{modular} for values and spaces built from these
points. The modular spectrum is closed in the ordinary spectrum
and contains every bipartite flattening rank.
```

**(iii) 谱点 / 谱泛函 / 距离（§3，第 609–613、639–645、671–676 行）**：

```latex
Following Strassen~\cite[p.~119, (3.5)--(3.9)]{Strassen}
and~\cite[Section~2.1]{OGeometry}, a \emph{spectral point}
\(\varphi\) is a restriction-monotone
semiring homomorphism into \(\R_{\ge0}\) preserving zero and one.
```
```latex
At a fixed placement, a spectral functional of scale \(a>0\)
is \(H=a\log_2\varphi\). ...
\[ \delta(S)=H(D_S(2)),\qquad d(x,y)=\delta(\{x,y\}). \]
```
```latex
A \emph{spectral space} is a metric space carrying such values
on every finite placement, unchanged by insertion of trivial
factors, with the given distances as binary wire values.
```

**(iv) Theorem 5.8（`modular:thm:flat`，第 1279–1281 行）**：

```latex
\begin{theorem}[Euclidean flats for modular comparison]\label{modular:thm:flat}
For every positive integer \(d\) there is a modular spectral \(d\)-flat.
\end{theorem}
```

**(v) Proposition 5.7（`modular:prop:geometry`，第 1235–1237 行）**：

```latex
\begin{proposition}[Extension of a modular spectral space]\label{modular:prop:geometry}
Every finite modular spectral space embeds, with all its values, in a
complete geodesic $\operatorname{CAT}(0)$ modular spectral space.
\end{proposition}
```

> **对论文稿的一处措辞校准（低风险）**：`sec5.tex:177` 现在写「Theorem~5.8 的输入是\textbf{两误差二进预序} $X^n=P_n+G_n+L_n$」。
> 按原文，**两误差二进预序是 Definition 5.1（`modular:def:modorder`）**，Theorem 5.8 的**陈述**只有一句
> "For every positive integer $d$ there is a modular spectral $d$-flat"。建议改成
> 「Definition~5.1 的两误差二进预序 $\preceq_{\mathrm M}$ 供出模谱点，Theorem~5.8 给每个 $d$ 一个模谱 $d$-flat，Corollary~5.9 取极限得不变 Hilbert 空间版」。
> （`[X]` 逐字支持；`[D]` 校读。）

### 1.5 G 的形式化状态（`[X]`/`[R]`）

* **本仓**：**0 条** Lean 声明陈述 G。`modular:cor:hilbert` 这个词只在 **docstring** 里出现：
  `ColdPriceArchBridge.lean:58–60`（"They do **not** prove the modular spectral functional on invariant Hilbert spaces (`ATG` Corollary 5.9) …"）、
  `Cy3CodimTwoCollision.lean:154–160`、`sec5.tex:176–184`。`[R]`
* **`openai/math` 的 Lean 侧**：未形式化——这一判断在本仓由**范围文档**支撑：
  `Cy3CodimTwoCollision.lean:158–160` 引 `lean/docs/382.md`（"The Comparator statements do not cover the papers' general tensor bounds, adelic comparison of Hodge filtrations…"），
  `sec5.tex:184` 另引 `lean/docs/379.md`（把向无限维实 Hilbert 空间的推广列为未形式化）。
  本轮**只核了这两个文档存在**（`repos/openai/math/contents/lean/docs` 共 **259** 个文件，含 `379.md`(9679 B)、`382.md`(7353 B)、`385.md`(1968 B)、`384.md`、`386.md`–`391.md`、`376.md`(5001 B)），**未重新打开 `379.md`/`382.md` 的正文** ⟹ 结论标 **部分未核**（文档存在=已核；其措辞=转引自本仓，未核）。
* **`lean/` 代码侧**：本轮**未能**穷尽枚举（递归树被截断，见 §0 工具事实 1）。`lean/` 下 281 条路径匹配 `Adelic|Modular|Price|…`，其中**未见**以 ATG/SimAdelic 命名的模块；相关者为 `lean/OAI/AlgebraicGeometry/FunctionFieldBSD/SpectralPrices/{Exact,Existence,NoPatch,NonTree,Spec}.lean` 与 `lean/OAI/AlgebraicGeometry/FunctionFieldBSD/FrobeniusGraphDetection/Price.lean`（**本轮只看了路径，未读内容**）⟹ 标 **未核**。

---

## 2 **A** 的原文：SimAdelic **Theorem 1.3**（`thm:A3`）

### 2.1 定位（`[X]`）

| 项 | 值 |
|---|---|
| 预印本 | OpenAI, *Simultaneous adelic comparison and arithmetic tensor geometry*（family **385** 的 "Beal's conjecture and powerful progressions" 语境之外；`history.md` 把它列入 family 385 的相关稿，见 §7） |
| 目录 | `preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/`（**与题面、与本仓 `Cy3CodimTwoCollision.lean:161` 写的目录名完全一致**） |
| `.tex` 源码 | **有**：`.../build/main.tex`（**571409** 字节） |
| 其它文件 | `README.md`（1757 B）、`paper.pdf`（1300293 B） |
| 文档类与日期 | `\documentclass[11pt,twoside,a4paper]{article}`；`\title{\LARGE\bfseries Simultaneous adelic comparison\\[2pt] and arithmetic tensor geometry}`；`\author{OpenAI}`；`\date{December 14, 2026}` |
| 编号机制 | `\newtheorem{theorem}{Theorem}[section]`，`lemma/proposition/corollary/definition/example/remark` 全部 `[theorem]`（共享计数器） |
| 本条 | **`\label{thm:A3}`，`main.tex` 第 215 行**的 `\begin{theorem}[Simultaneous adelic comparison]` |
| 编号核对 | 第 85 行 `\section{Introduction}` = §1；节内第 137 行 `\begin{definition}[Restriction and direct sum]\label{def:restriction}` = **1.1**；第 174 行 `\begin{definition}[Tensor functional]\label{def:A-price}` = **1.2**；第 215 行 `\begin{theorem}[Simultaneous adelic comparison]\label{thm:A3}` = **1.3** ✓（其间无其它定理类环境） |
| 标签出现次数 | `thm:A3` 共 **16** 次（1 次定义 + 15 次引用）；本文件树里 `modular:cor:hilbert`、`modular:thm:flat` 在 Dec 14 稿中 **0** 次 ⟹ 两稿的引用边界干净 |

### 2.2 逐字原文（`[X]`；`simadelic14/build/main.tex` 第 215–245 行）

```latex
\begin{theorem}[Simultaneous adelic comparison]\label{thm:A3}
There is a geometric tensor functional \(H\) over \(\overline{\mathbb Q}\)
and, for each prime \(p\), a Borel probability law on pairs
\((v,P_1)\) consisting of a place \(v\mid p\) of \(\overline{\mathbb Q}\)
and a local tensor functional at \(v\) of scale one. On every
number field \(K\) the induced place has distribution \((n_w)_{w\mid p}\).

For each pair in the support, the formula
\begin{equation}\label{eq:A-scale}
       P_\lambda(T;\mathbf x)=\lambda P_1(T;\mathbf x/\lambda)
                  \qquad(\lambda>0)
\end{equation}
gives a local tensor functional at \(v\) of scale \(\lambda\),
continuous in \(\lambda\) for pointwise convergence. For every
nonzero integral placed tensor \(T\) and every \(\lambda>0\),
\begin{equation}\label{eq:A-height}
 P_\lambda(T)\le H(T),\qquad
 \sum_p\mathbb E_{\lambda,p}\big[H(T)-P_\lambda(T)\big]
                 \le\lambda h_\infty(T).
\end{equation}
The first inequality holds on the entire support of the law at
each prime, simultaneously for all \(T\) and \(\lambda\).
Here \(\mathbb E_{\lambda,p}\) is expectation under the induced law
of \((v,P_\lambda)\).
\end{theorem}
```

**English statement (same words, restated).**
*Theorem 1.3 (Simultaneous adelic comparison).* There is a **geometric tensor functional** $H$ over $\overline{\Q}$
and, for each prime $p$, a **Borel probability law** on pairs $(v,P_1)$ consisting of a place $v\mid p$ of
$\overline{\Q}$ and a local tensor functional at $v$ of scale one. On every number field $K$ the induced place has
distribution $(n_w)_{w\mid p}$.
For each pair in the support, the formula
$$P_\lambda(T;\mathbf x)=\lambda P_1(T;\mathbf x/\lambda)\qquad(\lambda>0)$$
gives a local tensor functional at $v$ of scale $\lambda$, continuous in $\lambda$ for pointwise convergence.
**For every nonzero integral placed tensor $T$ and every $\lambda>0$,**
$$P_\lambda(T)\le H(T),\qquad \sum_p\mathbb E_{\lambda,p}\big[H(T)-P_\lambda(T)\big]\le\lambda h_\infty(T).$$
The first inequality holds **on the entire support** of the law at each prime, **simultaneously for all $T$ and $\lambda$**.

### 2.3 A 所依赖的定义与记号（全部 `[X]`，逐字）

**(i) Definition 1.1 `def:restriction`（第 137–152 行）**：

```latex
\begin{definition}[Restriction and direct sum]\label{def:restriction}
Group the legs at each point of \(S\), using trivial
factors at missing points. A \emph{restriction} of
\(T\in\bigotimes_{x\in S}V_x\) is
\((\bigotimes_{x\in S}f_x)T\) for linear maps \(f_x:V_x\to W_x\).
It is integral if all entries of all the maps are integral.
A \emph{map at a point} acts at just that point.

The \emph{direct sum on \(S\)} of a nonempty finite family of tensors
uses the direct sum of the spaces at each point. Sum the images
of the tensors under the coordinate inclusions. Distinct summands
thus occupy disjoint blocks at \emph{every} point of \(S\).
\end{definition}
```

**(ii) Definition 1.2 `def:A-price`（第 174–185 行）**：

```latex
\begin{definition}[Tensor functional]\label{def:A-price}
A \emph{tensor functional} \(\Pi\) assigns a real number to each
nonzero placed tensor over \(k\) and \(-\infty\) to each zero tensor.
It obeys three rules.
\begin{enumerate}[label=\textup{(\roman*)}]
 \item Values add under products, and \(\Pi(c)=-\mathrm{val}(c)\)
 for scalars.
 \item An integral map at a point cannot increase the value.
 \item A direct sum on \(S\) has value
 \(\operatorname{soft}_{W(S)}\) of the summand values.
\end{enumerate}
\end{definition}
```

**(iii) 宽度 $W(S)$、软最大值、$h_\infty$、尺度归一化（第 160–212 行区间，逐字要点）**：

```latex
For \(n=(\cos\theta,\sin\theta)\) set
\[ h_S(n)=\max_{x\in S}n\cdot x,\qquad
 W(S)=\tfrac12\int_0^{2\pi} h_S(n)\,d\theta. \]
... For \(w>0\) put
\[
 \operatorname{soft}_w(a_1,\ldots,a_m)
   =w\log\sum_{j=1}^m e^{a_j/w},\qquad
 \operatorname{soft}_0(a_1,\ldots,a_m)=\max_j a_j,
\]
```
```latex
\[
 h_\infty(T)=\frac{1}{[K:\mathbb Q]}
       \sum_{\sigma:K\hookrightarrow\mathbb C}\log\|\sigma T\|_{\mathrm F}.
\]
```
```latex
Write \(T;\mathbf x\) to display the list of positions of the
legs of \(T\). A single random choice at each prime will suffice
for every scale. To scale the weight of the coefficients by
a factor \(\lambda\), we first divide all distances by \(\lambda\)
and then multiply the entire value by \(\lambda\).
```

**(iv) 定理之后的“一条律管所有张量”段（第 248–256 行，A 的“为何新”之自述）**：

```latex
\paragraph{One law for all tensors.}
OpenAI \cite[Theorem~A.1]{Adelic} constructed comparison laws over
each totally imaginary number field. Section~4.3 of \cite{ERH}
gives a common geometric functional over \(\overline{\mathbb Q}\)
and a height inequality using local suprema. A different local
functional may approach the supremum for each tensor. We pass the
laws themselves to \(\overline{\mathbb Q}\). Several functionals
may occur at the same place, but we can now evaluate all tensors
in a construction at the same realization, even at different scales,
before taking expectations.
```

**(v) README 的一句话（`simadelic14/README.md:5`，`[X]`）**：
> *"The paper compares local measurements of a tensor at all finite places with the cost of a change of coordinates at infinity. Theorem 1.3 makes the comparison simultaneously for every nonzero tensor with algebraic integer …"*（截断处为行尾）

### 2.4 A 的“与 $T$ 无关”这一步（`[D]`，对应本仓 `rem:G-A`）

A 的**直接前身**是 `Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026`（*Adelic comparison for tensors and Hodge filtrations*，**`\label{thm:Aprices}` 命中 8 次**）的 Theorem **A.1** 与 §H1：它给的是**逐张量**比较（每个 $T$ 取局部上确界 / 逐组取样本），A 把这些律搬到 $\overline{\Q}$ 上再要求**一条律**。差别恰是：

| | 前身（Dec 11 `Adelic` Thm A.1 / `ColdPrice.exists_pf`） | A（Dec 14 Thm 1.3） |
|---|---|---|
| 选择依赖 | 样本依赖 $(T,s,t)$ | **一条** Borel 律，逐素点固定 |
| 上界量词 | 逐张量（每个 $T$ 换一个泛函） | **支撑上对所有 $T,\lambda$ 同时** $P_\lambda(T)\le H(T)$ |
| 期望 | 不存在固定测度期望 | $\sum_p\E_{\lambda,p}[H-P_\lambda]\le\lambda h_\infty(T)$ |

这张表与 `sec5.tex:186–188`、`ATGFiveGaps.lean:482–486`、`AdelicBoundsAndThresholds.lean:16–18` 三处记述**互相一致**。`[R]`

---

## 3 本仓用什么 Lean 结构编码 G/A（字段逐字 + 行号）

依据：`I:\birkar-local` HEAD `f5f6f026`。

### 3.1 `PriceInput`（`[R]`；`TensorGeometry/GeneralHMTCBridge.lean:392–406`）

```lean
structure PriceInput (Family Place : Type*) (q : ℕ) where
  /-- Finite set of places (codimension-1 divisors / primes) tracked for member `x`. -/
  places : Family → Finset Place                                     -- 394
  /-- Nonnegative Smith / valuation exponents at each place `p ∈ places x`. -/
  exp : Family → Place → Fin q → ℝ                                   -- 396
  exp_nonneg : ∀ x p, p ∈ places x → ∀ j, 0 ≤ exp x p j               -- 397
  /-- Presentation-dependent comparison height `h(Φ_x) ≥ 0`. -/
  height : Family → ℝ                                                -- 399
  height_nonneg : ∀ x, 0 ≤ height x                                  -- 400
  /-- Geometric site width `w = W(S) > 0` (`1` for matrices, `3/2` for unit equilateral triangles). -/
  width : ℝ                                                          -- 402
  width_pos : 0 < width                                              -- 403
  /-- Simultaneous comparison inequality across all `p ∈ places x` and all scales `λ > 0`. -/
  comparison : ∀ x (lam : ℝ), 0 < lam →
    ∑ p ∈ places x, diagLoss width (exp x p) lam ≤ lam * height x    -- 405–406
```

* **字段数 = 7**（4 个数据字段 `places/exp/height/width` + 3 个正当性/不等式字段 `exp_nonneg/height_nonneg/width_pos` + `comparison`；按"签名"数则是 7 个）。
* **`comparison` 就是 A 的那条 $\sum_p \mathrm{loss}_p(\lambda)\le\lambda h$**，其中 $\mathrm{loss}_p(\lambda)$ 取 $\mathrm{diagLoss}\,w\,a_p\,\lambda$、$h$ 取 `height`（= $h_\infty$ 的角色）。`[D]`
* **`places` 是"有限位置集"**（对应 A 里对每个素数 $p$ 的律在数域 $K$ 上诱导的 $(n_w)_{w\mid p}$ 的支撑截断）。`[D]`

**转换与阈值（同文件）**：

```lean
def PriceInput.toSimultaneousComparisonBound {Family Place : Type*} {q : ℕ}
    (hq : 0 < q) (P : PriceInput Family Place q) (x : Family) :
    SimultaneousComparisonBound Place where ...                        -- 409–418
```
```lean
def UniformFamilyHeightBound {Family Place : Type*} {q : ℕ}
    (P : PriceInput Family Place q) (H₀ : ℝ) : Prop :=
  0 ≤ H₀ ∧ ∀ x : Family, P.height x ≤ H₀                              -- 422–424
```
```lean
theorem uniform_family_codim1_klt_threshold {Family Place : Type*} {q : ℕ}
    (hq : 0 < q) (P : PriceInput Family Place q) {H₀ b β : ℝ}
    (hU : UniformFamilyHeightBound P H₀)
    (hb : 0 ≤ b) (_hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hdenom : 0 < b * β + (q : ℝ) * H₀)
    (multB : Family → Place → ℝ)
    (hB_le : ∀ x p, p ∈ P.places x → multB x p ≤ β) :
    ∃ t₀ : ℝ,
      t₀ = (1 - β) / (b * β + (q : ℝ) * H₀) ∧
      0 < t₀ ∧
      (∀ x : Family, ∀ p ∈ P.places x, ∀ t : ℝ, 0 ≤ t → t < t₀ →
        multB x p + t * ((∑ j : Fin q, P.exp x p j) + b * multB x p) < 1) ∧
      (∀ x : Family,
        (((P.places x).filter fun p => (1 : ℝ) ≤ ∑ j : Fin q, P.exp x p j).card : ℝ) ≤
          (q : ℝ) * H₀)                                             -- 435–449
```

**`PriceInput` 的有占性见证（`[R]`）**：`exists_bounded_weierstrass_priceInput (M : ℕ)`（`:483–488`）对族
`Fam := { fg : ℤ × ℤ // weierstrassDiscriminant fg.1 fg.2 ≠ 0 ∧ |fg.1| ≤ M ∧ |fg.2| ≤ M }` 给
`∃ (P : PriceInput Fam ℕ 5), P.width = 1 ∧ UniformFamilyHeightBound P (Real.log (Real.sqrt (29 + 7 * (M:ℝ)^2)))`。

**接口上的锐紧性（`[R]`，行号由 grep 核）**：`TensorGeometry/HMTCSharpness.lean:161, 197, 242, 317` 等四处
以 `UniformFamilyHeightBound P H₀` 为前提做 $t_0$ 的**双向**刻画（论文侧对应 `sec5.tex:62–68` 的 `thm:hmtc-sharp`：`t<t₀` 的 iff、可接受集 $[0,t_0)$、非严格版 $[0,t_0]$ 与最大元、坏位置计数 $\le qH_0$ 且可达到）。
**本文件未逐行读该文件正文 ⟹ 具体声明名标"未核"**，只引 grep 命中的行号与论文稿的陈述。

**$H_0=22$ 盲点（`[R]`）**：`ATGFiveGaps.lean:38–40` 描述并在 `:392` 给
`tangentIIstarCodim1PriceInput_uniform_height : UniformFamilyHeightBound tangentIIstarCodim1PriceInput 22`
（`PriceInput ℕ (Fin 3) 1`，跟踪 $\{s=0,\ t=0,\ s+t^{m+1}=0\}$ 三支，判别式阶 $10,10,2$，总和 $22$，`width = 1`，`height _ = 22`）；
`:468–475` 的 `not_uniform_codim1_priceInput_implies_codim2_lct` 证**不存在**从"余维 1 `PriceInput` 一致高度界"到"一致正余维 2 `lct` 下界"的一般蕴含。

### 3.2 `WeakSimAdelicInput`（`[R]`；`TensorGeometry/ATGFiveGaps.lean:487–513`）

> 该结构的 docstring（`:479–486`）逐字写着本文的两条关键句：
> *"Minimal `t`-independent / sample-level adelic comparison bundle bridging the gap between `ColdPrice.ProductFormulaAt` and `GeneralHMTCBridge.PriceInput` (**toward `SimAdelic` Theorem 1.3**)."*
> 与 *"**Honest scope note**: `ColdPrice.exists_pf` only gives existential thermal samples `∃ P : ∀ v : s, ColdPrice.Sample H i t v` depending on `(T, s, t)` with no pointwise lower bound `diagLoss w (exp x p) λ ≤ w_p · (H(x) - P_p(x, λ))`, so `ColdPrice.exists_pf` does **not** by itself instantiate `WeakSimAdelicInput`. Supplying that tensor-independent sample law is precisely `SimAdelic` Theorem 1.3."*

```lean
structure WeakSimAdelicInput (Family Place : Type*) (q : ℕ) where
  /-- Finite set of nonarchimedean places (or codimension-1 divisors) tracked for member `x`. -/
  places : Family → Finset Place                                     -- 489
  /-- Nonnegative local place weight `w_p ≥ 0` (e.g. `1` over `ℚ`). -/
  placeWeight : Place → ℝ                                            -- 491
  placeWeight_nonneg : ∀ p, 0 ≤ placeWeight p                        -- 492
  /-- Nonnegative Smith / valuation exponents at each tracked place `p ∈ places x`. -/
  exp : Family → Place → Fin q → ℝ                                   -- 494
  exp_nonneg : ∀ x p, p ∈ places x → ∀ j, 0 ≤ exp x p j               -- 495
  /-- Archimedean comparison height `h_∞(x) ≥ 0` (e.g. `Price.arch` of the presentation). -/
  archHeight : Family → ℝ                                            -- 497
  archHeight_nonneg : ∀ x, 0 ≤ archHeight x                          -- 498
  /-- Geometric site width `w = W(S) > 0` (`1` for matrices, `3/2` for unit equilateral triangles). -/
  width : ℝ                                                          -- 500
  width_pos : 0 < width                                              -- 501
  /-- Cold price evaluation `H(x)` (analog of `H.real L T` in `ColdPrice.ProductFormulaAt`). -/
  coldVal : Family → ℝ                                               -- 503
  /-- Thermal sample evaluation `P_p(x, λ)` (analog of `(P v).price.real L T`), fixed over
  the single family `places x` uniformly in finite truncations `s`. -/
  sampleVal : Family → Place → ℝ → ℝ                                 -- 506
  /-- Rearranged weighted simultaneous adelic inequality:
  `∑ p ∈ places x, w_p · (H(x) - P_p(x, λ)) ≤ λ · archHeight x`. -/
  adelic_sum_le : ∀ x (lam : ℝ), 0 < lam →
    ∑ p ∈ places x, placeWeight p * (coldVal x - sampleVal x p lam) ≤ lam * archHeight x   -- 509–510
  /-- Pointwise dominance of weighted cold-minus-sample price drop over `diagLoss`. -/
  diagLoss_le_drop : ∀ x (lam : ℝ), 0 < lam → ∀ p ∈ places x,
    diagLoss width (exp x p) lam ≤ placeWeight p * (coldVal x - sampleVal x p lam)         -- 512–513
```

**字段与 A 的逐项对照（`[D]`）**：

| A（Theorem 1.3）里的对象 | `WeakSimAdelicInput` 字段 | 备注 |
|---|---|---|
| geometric tensor functional $H$ | `coldVal : Family → ℝ` | 单族上固定的"几何泛函值" |
| 局部张量泛函 $P_1$ 与 $P_\lambda=\lambda P_1(\cdot/\lambda)$ | `sampleVal : Family → Place → ℝ → ℝ`（$\lambda$ 作第三参数） | **律（测度）未编码**；只编码"在一个实现处取值" |
| **每条律与 $T$ 无关** | （无字段；正因如此才需要 A） | "fixed over the single family" 写在 docstring `:504–505` |
| 支撑上 $P_\lambda(T)\le H(T)$ 对所有 $T$ | `diagLoss_le_drop` 的**右端项** $w_p(H-P_p)\ge 0$ 语义 + 左侧 $\mathrm{diagLoss}\ge0$ | 只取"损失 ≤ 差值"，不陈述 $P\le H$ 本身 |
| $\sum_p \E_{\lambda,p}[H-P_\lambda]\le\lambda h_\infty(T)$ | `adelic_sum_le`（**期望换成逐位置求和**，权重 $w_p$） | 数域 $K$ 的 $(n_w)_{w\mid p}$ 权重由 `placeWeight` 承担 |
| $h_\infty(T)$ | `archHeight` | $=\tfrac12\log\sum_x T(x)^2=\log\|T\|_F$（`Price.arch`） |
| $W(S)$ | `width` | `1`（矩阵）/`3/2`（单位等边三角形） |
| "integral" | `exp_nonneg` + 位置集有限 | 见 `:488–495` |

**桥与见证（`[R]`）**：

```lean
def WeakSimAdelicInput.toPriceInput ... : PriceInput Family Place q := ...   -- 516–527
theorem weakSimAdelic_implies_uniform_codim1_threshold ...
  ∃ t₀, t₀ = (1 - β) / (b * β + (q : ℝ) * H₀) ∧ ...                          -- 531–546
theorem exists_bounded_weierstrass_weakSimAdelicInput (M : ℕ) :
    let Fam := { fg : ℤ × ℤ // weierstrassDiscriminant fg.1 fg.2 ≠ 0 ∧ |fg.1| ≤ M ∧ |fg.2| ≤ M }
    ∃ (W : WeakSimAdelicInput Fam ℕ 5), W.width = 1 ∧
      (∀ x : Fam, W.archHeight x = Price.arch (intMatrixToQ (sylvesterCubic x.1.1 x.1.2))) ∧
      UniformFamilyHeightBound W.toPriceInput (Real.log (Real.sqrt (29 + 7 * (M : ℝ) ^ 2)))   -- 610–616
```

配套的归一化桥 `sylvesterCubic_price_arch_eq_and_le`（`:568–575`）：$\mathrm{Price.arch}(\Phi_{f,g})=\tfrac12\log(29+5f^2+2g^2)=\log\|\Phi_{f,g}\|_F\le\log\sqrt{29+7M^2}$。

### 3.3 三处 docstring 的原文（`[R]`）

| 位置 | 逐字 |
|---|---|
| `GeneralHMTCBridge.lean:45–58` | "Explicit `PriceInput` interface … modeling `ColdPrice.exists_pf` / ATG Dec 14 Theorem 1.3 / Dec 11 Corollary 5.9. … `uniform_family_codim1_klt_threshold`: under `UniformFamilyHeightBound P H₀`, there is a **single** `t₀(q, b, β, H₀) > 0` valid simultaneously for the **entire family** … Note honestly that this controls codimension-1 multiplicities only — NOT full `klt`/`slc` or codimension-2 `δ₃ > 0`." |
| `GeneralHMTCBridge.lean:386–391` | "Explicit hypothesis interface capturing the simultaneous adelic / geometric comparison output of `ColdPrice.exists_pf` (OpenAI `openai/math`), Dec 14 ATG Theorem 1.3, Dec 11 Corollary 5.9, or a curve-base degree/height pairing … This is a **hypothesis bundle (`structure`)**, not an asserted axiom …" |
| `ColdPriceArchBridge.lean:56–60` | "These theorems strengthen and unify the finite-form ATG layer … They do **not** prove the modular spectral functional on invariant Hilbert spaces (`ATG` Corollary 5.9) or the tensor-independent single Borel probability law (`SimAdelic` Theorem 1.3)." |
| `Cy3CodimTwoCollision.lean:152–168` | "External preprint premises G and A (cited as conditional hypotheses only, never proved here): **ATG** … Theorem 5.8 (`modular:thm:flat` …) and **Corollary 5.9** (`modular:cor:hilbert` …) … **SimAdelic** … **Theorem 1.3** (`thm:A3` …) … The Dec 19 BSD preprint's restriction-family sketch cites ATG Theorem 5.8 and SimAdelic Theorem 1.3 …" |
| `AdelicBoundsAndThresholds.lean:16–18` | "OpenAI Dec 14, 2026 preprint *Simultaneous adelic comparison and arithmetic tensor geometry*, Theorem 1.3 (`thm:A3`): `P_λ(T) ≤ H(T)` and `∑_p E_{λ,p}[H(T) - P_λ(T)] ≤ λ * h_∞(T)`." |

> **口径提示（一处旧措辞要修）**：`GeneralHMTCBridge.lean:54` 与 `:387` 写 "**ATG Dec 14** Theorem 1.3 / Dec 11 Corollary 5.9"。
> 按原文，**Theorem 1.3 属 Dec 14 的 *Simultaneous adelic comparison and arithmetic tensor geometry***（不是 "ATG" 那份），
> **Corollary 5.9 属 Dec 11 的 *Arithmetic tensor geometry***。两稿的标题共享 "arithmetic tensor geometry" 字样，容易混。
> 正文 `sec5.tex` 的引用（`\cite{ATG}` Cor 5.9 / `\cite{SimAdelic}` Thm 1.3）是**对的**；Lean docstring 里的简称建议改成 `SimAdelic` Thm 1.3。`[X]`+`[D]`

---

## 4 从 G/A 到 $t_0$ 的阈值链（编号步骤，标出每条假设的入点）

**结论** $t_0=\dfrac{1-\beta}{b\beta+qH_0}$（族版），单成员版是 $h$ 替 $H_0$ —— 见 `sec5.tex:46–52`（`thm:B-hmtc`）与 `GeneralHMTCBridge.lean:435–449`。

| # | 步骤 | 依据 | 哪条假设在此进入 |
|---|---|---|---|
| **S0** | **G** 给"模谱泛函"的存在与性质（联合凸、正齐次、导线值=长度、按带标号距离取值）；**A** 给一条与 $T$ 无关的 Borel 律与支撑上 $P_\lambda\le H$，并给期望型不等式 $\sum_p\E[H-P_\lambda]\le\lambda h_\infty$ | `[X]`（§1.2、§2.2） | 这两条**在本仓一行都不进 Lean**；它们只解释 `PriceInput`/`WeakSimAdelicInput` 的**字段为何长这样** |
| **S1** | 取单成员同时比较数据：有限位置集 $S$、非负损失 $\mathrm{loss}_p(\lambda)=\mathrm{diagLoss}\,w\,a_p\,\lambda$、高度 $h\ge0$、$\sum_{p\in S}\mathrm{loss}_p(\lambda)\le\lambda h$ | `sec5.tex:11–17`（`def:diagloss`）、`:42–44`（`def:hmtc`）；Lean：`PriceInput`/`SimultaneousComparisonBound` | `[H]` 的 `comparison` 字段（来自 A 的 `eq:A-height`）；$w$ 来自 `W(S)`（来自 G/A 的 $\operatorname{soft}_{W(S)}$ 规则） |
| **S2** | `PriceInput` → `SimultaneousComparisonBound`：把逐成员数据打包成 `places/loss/height/height_nonneg/loss_nonneg/sum_le` | `[R]` `GeneralHMTCBridge.lean:409–418` | **`hq : 0 < q`**（用于 `diagLoss_nonneg`）；`width_pos`；`exp_nonneg`；`height_nonneg` |
| **S3** | 由"和 ≤ $\lambda h$（一切 $\lambda>0$）"取 $\lambda\to0^{+}$ 得**总重数界** $\sum_{p\in S}\sum_{j}a_{p,j}\le q h$（族版：$\le qH_0$） | `[R]` 调用点 `GeneralHMTCBridge.lean:452–455`（引理 `total_mult_le_of_width_comparison`，非同文件） | **先 `hU.2 x : P.height x ≤ H₀`**（即 `UniformFamilyHeightBound` 的第二个合取项），**再**乘 $\lambda>0$；另用 `hq`、`width_pos` |
| **S4** | 单点夹逼：$\sum_j a_{p,j}\le\sum_{p'}\sum_j a_{p',j}\le qH_0$ | `[R]` `:458–460`（`Finset.single_le_sum`） | `exp_nonneg`（保证项非负才能"部分和 ≤ 全和"） |
| **S5** | $\mathrm{mult}_B + t\bigl(\sum_j a_{p,j}+b\,\mathrm{mult}_B\bigr)\le \beta+t(b\beta+qH_0)$ | `[R]` `:462–465`（`nlinarith`） | **`hb : 0 ≤ b`**（乘 $t\ge0$ 保号）；**`hB_le : multB x p ≤ β`**；S4 |
| **S6** | $t<t_0$ 且 $t_0=\frac{1-\beta}{b\beta+qH_0}$ ⟺ $t(b\beta+qH_0)<1-\beta$，故左端 $<1$ | `[R]` `:466–467`（`lt_div_iff₀`） | **`hdenom : 0 < bβ+qH_0`**（才能乘过去）；**`hβ1 : β < 1`**（保证 $1-\beta>0$，从而 $t_0>0$，`:451`） |
| **S7** | 退化位置计数：$\#\{p\in S:\ 1\le\sum_j a_{p,j}\}\le qH_0$ | `[R]` `:468–477` | `exp_nonneg`（坏位置上 $\ge1$，好位置上 $\ge0$）；S3 |
| **S8** | `WeakSimAdelicInput` 版：`diagLoss_le_drop`（逐点支配）+ `adelic_sum_le`（加权同时比较）$\Rightarrow$ `comparison`，从而直接得到同一条 $t_0$ | `[R]` `ATGFiveGaps.lean:516–527, 531–546` | `placeWeight_nonneg`、`archHeight_nonneg`、`width_pos`、`exp_nonneg`、`hq`；阈值侧 `hH₀_nn : 0 ≤ H₀`、`hH_le : ∀ x, W.archHeight x ≤ H₀` |
| **S9** | 锐性：在抽象接口上 $t<t_0$ 是**充要**；可接受集 $[0,t_0)$、非严格版 $[0,t_0]$；坏位置计数 $=qH_0$ 可达到 | `sec5.tex:62–68`（`thm:hmtc-sharp`）；Lean `HMTCSharpness.lean`（grep 命中 `:161,197,242,317`；**声明名未核**） | 接口上不断言任何东西，故锐性**不依赖 G/A** |
| **S10** | 跨中心盲点：余维 1 的 $H_0=22$ 界**推不出**余维 2 的 $\lct\ge\delta>0$（对任意 $\delta$ 取 $m$ 与 $u$） | `[R]` `ATGFiveGaps.lean:392, 447–475`；`Cy3CodimTwoCollision.lean:169–174` | **与 G/A 无关**：这是 `[D]` 的否定结论（权重差异 $1-(72m+60)u$ 在 $u=1/(72m+60)\to0$ 处归零） |

**"`ColdPrice.exists_pf` 单独不能例示 `WeakSimAdelicInput`"这句话的精确落点**（`[R]`，三处同义）：
* `ATGFiveGaps.lean:482–486`（结构 docstring，"Honest scope note"）；
* `ATGFiveGaps.lean:61–65`（模块头，"**Honest scope note on Gap 4**"）；
* `ColdPriceArchBridge.lean:56–60`（模块头，"tensor-independent single Borel probability law (`SimAdelic` Theorem 1.3)"）。
**理由（`[D]`）**：`ColdPrice.exists_pf` 给的是 `∃ P : ∀ v : s, ColdPrice.Sample H i t v`，样本**依赖 $(T,s,t)$**，且**不含**下界 $\mathrm{diagLoss}\,w\,a\,\lambda\le w_p\,(H-P_p)$；而 `WeakSimAdelicInput` 的 `sampleVal` 是**族上固定**的函数、且要 `diagLoss_le_drop`。因此前身**既不给"律"，也不给"逐点支配"**；这两样正是 A 的"one law for all tensors"段所补。`[R]`+`[X]`

---

## 5 本仓已证 vs 仍然外部（逐条回答题面第 ⑤ 问）

### 5.1 已证（不依赖 G、A，也不依赖任何自定义公理）

| 内容 | 声明 | 位置 |
|---|---|---|
| `PriceInput` 接口的**存在性/有占性**（有界短 Weierstrass 三次曲线族、$q=5$、$w=1$、$H_0=\log\sqrt{29+7M^2}$） | `exists_bounded_weierstrass_priceInput` | `GeneralHMTCBridge.lean:483–488` |
| `WeakSimAdelicInput` 的**有占性**（同一族，且 `archHeight = Price.arch (sylvesterCubic …)`） | `exists_bounded_weierstrass_weakSimAdelicInput` | `ATGFiveGaps.lean:610–616` |
| `WeakSimAdelicInput` → `PriceInput`（无条件） | `WeakSimAdelicInput.toPriceInput` | `:516–527` |
| 阈值 $t_0=\frac{1-\beta}{b\beta+qH_0}$（族版 + 坏位置计数） | `uniform_family_codim1_klt_threshold`、`weakSimAdelic_implies_uniform_codim1_threshold` | `:435–449`；`:531–546` |
| 接口上的**锐紧性**（iff、区间、最大性、坏位置精确达到） | `HMTCSharpness.lean`（`UniformFamilyHeightBound` 命中 `:117,161,197,242,317,393,459,543–544,670`） | **声明名未核**；论文侧 `sec5.tex:62–68` |
| $H_0=22$ 一致界 + 盲点 No-Go | `tangentIIstarCodim1PriceInput_uniform_height`、`tangentIIstar_codim1_blind_spot_no_go`、`tangentIIstar_codim1_safe_fails_codim2`、`not_uniform_codim1_priceInput_implies_codim2_lct` | `ATGFiveGaps.lean:392, 405–475` |
| $\mathrm{Price.arch}$ 精确闭式与 $h_\infty$ 归一化桥 | `price_arch_int_eq_half_log`、`sylvesterCubic_price_arch_eq_and_le`、`price_arch_y2_eq_x3_plus_5`、`price_arch_nondiagTensor3` | `ColdPriceArchBridge.lean:77+`（据其模块头 `:26–33`）；`ATGFiveGaps.lean:568–575` |
| 有限形式的上游闭包（60/60 `ERH/Price`）与 `ColdPrice.exists_pf` 的**无条件**审计（无 `sorry`/`axiom`） | `ColdPrice.exists_pf` 等 | `ExternalCitations.lean:32–46`；`_r4_run.log:6452`（axioms = `[propext, Classical.choice, Quot.sound]`） |
| 整数矩阵 / 函数域的**无条件**同时比较（Hadamard + PID SNF；$k[t]$ 零损失） | `int_matrix_simultaneous_comparison`、`functionField_simultaneous_comparison` | `ExternalCitations.lean:73–77` |

### 5.2 仍然外部

| # | 外部项 | 它是谁 | 为何仍然外部 | 谁来补 |
|---|---|---|---|---|
| **E1** | **G** = ATG Cor 5.9 | 不变 Hilbert 空间上的模谱泛函（存在性 + 相容 + 只依赖带标号距离 + 联合凸 + 正齐次 + 导线值=长度） | 未形式化（本仓 0 条；`openai/math` 未覆盖，"未核"细节见 §1.5）；且它依赖 Definition 5.1 的两误差二进预序与 Theorem 5.8 的模谱 $d$-flat | **开放数学 + 库缺口**：需先有 Strassen 渐近谱理论级的形式化（`modular:lem:strict` 引 `WigdersonZuiddam`）与两误差半环理论 |
| **E2** | **A** = SimAdelic Thm 1.3 的**律**部分 | 对每个素数 $p$ 的 Borel 概率律 $\mu_{\lambda,p}$，支撑上 $P_\lambda(T)\le H(T)$ **对所有 $T$ 同时**、且 $\sum_p\E_{\lambda,p}[H-P_\lambda]\le\lambda h_\infty(T)$ | 未形式化；前身（Dec 11 Thm A.1 / `ColdPrice.exists_pf`）只给逐张量样本 | **库缺口（大）+ 开放数学（更大）**：需要概率测度层 + 紧性/极限 + 局部张量泛函层 |
| **E3** | A 到 `sampleVal`/`coldVal` 的**实例化** | 对**一般族**（特别是 $B=\PP^2$、$klt$ 短 Weierstrass 三重类）把 A 的 $H$ 与 $P_\lambda$ 填成 `WeakSimAdelicInput` 的两个字段 | `exists_bounded_weierstrass_weakSimAdelicInput` 只覆盖**有界整数盒** $|f|,|g|\le M$ 的族，且其 `coldVal/sampleVal` 是**另行构造**的（走 Hadamard/SNF，非来自 A）；**一般族无实例** | **工程缺口 + 依赖 E2**：即便 E2 无条件，把"律"落到"单族固定的 `sampleVal`"仍需选择/紧性论证 |
| **E4** | 余维 1 界 ⇒ 余维 2 $\lct$ | （**不是**外部缺口，而是**否定结论**） | `ATGFiveGaps.lean:468–475` 已证伪该蕴含；`Cy3CodimTwoCollision.lean:169–174` 说明即便 G、A 无条件也补不上 | 无需补；应写进边界 |
| **E5** | Kollár Def–Thm 4.7、一般 $C(B)$ Lang–Néron 的 Mordell–Weil/Néron–Severi 有限生成、三重 Torelli、方案层 `slc`/`kltOpens` | 与 G/A **并列**的其它外部项（见 `sec5.tex:190–193` 的"三层划分"） | 同上 | 见 `00-conditional-proofs.md` |

### 5.3 三个"零"的诚实声明

* **G 在 Lean 里 0 条声明**（仅 4 处 docstring / 3 处 `.tex` prose 点名）。
* **A 在 Lean 里 0 条声明**（仅以 `PriceInput`/`WeakSimAdelicInput` 的**字段**出现；A 的名字只在 docstring）。
* **我们从未把 G 或 A 注入为 `axiom`**：`ExternalCitations.lean:4–8` 明确"without introducing any `axiom` or `sorry`"；门禁扫描 478 个文件零 `sorry/admit/axiom`（`_r4_run.log:2641–2642`）；`PriceInput` 自身的 `#print axioms` 只报 `[propext, Classical.choice, Quot.sound]`（`_r4_run.log:6209`）。`[R]`

---

## 6 可直接粘进 `sec7.tex`（编译 §9）的 LaTeX 段（4–10 行）

**用法**：把下面 `\paragraph{...}` 起的整段插到 `sec7.tex` 中 `\textbf{第三方来源一句说明}` 那一段（`sec7.tex:78`）之后；
所用 `\cite` 键全在论文稿的 11 键白名单内（`ATG`、`SimAdelic`、`OpenAIMath`、`BirkarRepo`），不引入新键。

```latex
\paragraph{两条外部前提 G 与 A：原文已定位，仍未被任何一方形式化。}
$G$ 是 \cite{ATG} 的 \textbf{Corollary~5.9}（标签 \texttt{modular:\allowbreak{}cor:\allowbreak{}hilbert}，
不变 Hilbert 空间上的模谱泛函：对任意实 Hilbert 空间中放置的任意有理张量存在一个模谱泛函，在全部有限构型上相容，
固定张量的值只依赖其各条腿之间\textbf{带标号}的距离，在非零张量上联合凸且对腿位置正齐次，每条二进制导线的值等于其 Hilbert 长度），
$A$ 是 \cite{SimAdelic} 的 \textbf{Theorem~1.3}（标签 \texttt{thm:\allowbreak{}A3}：对每个素数 $p$ 预先给定一条与 $T$ 无关的
Borel 概率律，使支撑上 $P_\lambda(T)\le H(T)$ 对一切 $T,\lambda$ 同时成立，且
$\sum_p\mathbb E_{\lambda,p}[H-P_\lambda]\le\lambda h_\infty(T)$）。
两条的 \LaTeX{} 原文均已按 \cite{OpenAIMath} 的 \texttt{preprints/} 目录核对（提交 \texttt{a2bbc6fd}）：
前者在 \texttt{Arithmetic-tensor-geometry-December-11-2026/build/\allowbreak{}main.\allowbreak{}tex}（第 $1297$ 行起，
共享定理计数器在 \S5 内数出 $5.8$ 为 \texttt{modular:\allowbreak{}thm:\allowbreak{}flat}、$5.9$ 为本条），
后者在 \texttt{Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/\allowbreak{}main.\allowbreak{}tex}
（第 $215$ 行起，紧随 Definition~1.1、1.2）；两者的 \texttt{.tex} 源码俱在，故无一处按 PDF 转述。
二者\textbf{未被任何一方形式化}（范围文档 \texttt{lean/\allowbreak{}docs/\allowbreak{}379.md}、\texttt{382.md}、\texttt{385.md}），
本仓库因此不把它们作公理注入，而是把可用内容落到显式接口上：\texttt{PriceInput}（位置集、非负 Smith 指数、
比较高度 $h\ge0$、位点宽度 $w>0$ 与同时比较不等式 $\sum_p\mathrm{diagLoss}\,w\,a_p\,\lambda\le\lambda h$；
\texttt{TensorGeometry/GeneralHMTCBridge.\allowbreak{}lean} $392$--$406$ 行）与一致高度上界
\texttt{UniformFamilyHeightBound}（$422$--$424$ 行），阈值定理 \texttt{uniform\_\allowbreak{}family\_\allowbreak{}codim1\_\allowbreak{}klt\_\allowbreak{}threshold}
（$435$--$449$ 行）只消费该接口，故对 $G,A$ 的依赖是\textbf{条件}的且 $t_0=(1-\beta)/(b\beta+qH_0)$ 在接口上锐
（\texttt{TensorGeometry/HMTCSharpness.\allowbreak{}lean}）；\texttt{WeakSimAdelicInput}
（\texttt{TensorGeometry/ATGFiveGaps.\allowbreak{}lean} $487$--$513$ 行）再把 $A$ 的"S$\,$一条律$\,$S + 支撑逐点上界"写成字段，
"$\texttt{ColdPrice.exists\_\allowbreak{}pf}$ 单独不能例示它"这一缺口就精确落在 $482$--$486$ 行的注里，
而 $610$--$616$ 行已无条件给出一个有占的 \texttt{WeakSimAdelicInput}（有界短 Weierstrass 三次曲线族），
故仍然外部的只是"一般族的样本律"，不是阈值算术。
```

**English gloss（同一段的英文，供审读，不进 `.tex`）。**
*G* is Corollary 5.9 of `ATG` (`modular:cor:hilbert`: a modular spectral functional for every rational tensor placed in
any real Hilbert space, compatible on all finite configurations, depending only on the **labelled** leg distances,
jointly convex and positively homogeneous in the leg positions, with each binary wire worth its Hilbert length);
*A* is Theorem 1.3 of `SimAdelic` (`thm:A3`: one tensor-independent Borel probability law per prime, support-wise
$P_\lambda(T)\le H(T)$ simultaneously in $T$ and $\lambda$, plus $\sum_p\bE_{\lambda,p}[H-P_\lambda]\le\lambda h_\infty(T)$).
Both LaTeX sources were checked in `openai/math`'s `preprints/` at commit `a2bbc6fd`
(`Arithmetic-tensor-geometry-December-11-2026/build/main.tex:1297` and
`Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex:215`),
so neither is a PDF paraphrase. Neither is formalized anywhere; we inject no axioms and instead encode their usable
content as the interfaces `PriceInput` / `UniformFamilyHeightBound` (`GeneralHMTCBridge.lean:392`, `:422`) and
`WeakSimAdelicInput` (`ATGFiveGaps.lean:487`), on which the threshold theorem (`:435`) is unconditional and sharp;
what remains external is only the sample law for a general family, not the threshold arithmetic.

---

## 7 论文该引什么（预印本清单 + `.tex` 是否可得）

全部路径相对 `github.com/openai/math` 仓库根，`main` = **`a2bbc6fd79ca59f967fa6599169d1e688ca75185`**。

| 键 / 用途 | 标题 | 目录 | `.tex` | `.pdf` | README | 关键编号（本轮核对） |
|---|---|---|---|---|---|---|
| **`ATG`** —— **G 的出处** | *Arithmetic tensor geometry* | `preprints/Arithmetic-tensor-geometry-December-11-2026/` | **有** `build/main.tex`（428909 B） | 有（1113805 B） | 有（1423 B） | **Cor. 5.9** `modular:cor:hilbert`（1297 行）；Thm 5.8 `modular:thm:flat`（1279）；Prop 5.7 `modular:prop:geometry`（1235）；Lem 5.6 `modular:lem:central-flat`（1225）；Def 5.1 `modular:def:modorder`（938）；另 `thm:A3`（6207 行，"Transfer through a finite prime"）**与本表 A 同名不同物，勿混** |
| **`SimAdelic`** —— **A 的出处** | *Simultaneous adelic comparison and arithmetic tensor geometry* | `preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/` | **有** `build/main.tex`（571409 B） | 有（1300293 B） | 有（1757 B） | **Thm 1.3** `thm:A3`（215 行）；Def 1.1 `def:restriction`（137）；Def 1.2 `def:A-price`（174）；eq. `eq:A-scale`；eq. `eq:A-height`（标签原样） |
| `Adelic`（A 的前身） | *Adelic comparison for tensors and Hodge filtrations* | `preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/` | **有** `build/main.tex`（864284 B） | 有（2118817 B） | 有（1617 B） | `thm:Aprices` 命中 8 次（**未逐条定位**，仅计数）；`sec:H1` 命中 27 次 |
| `OGeometry`（Cor 5.9 的证明用它） | *Euclidean geometry in the asymptotic spectrum of tensors* | `preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/` | **未见**（目录未在本轮展开，**未核**）；`ATG` 的 `\bibitem{OGeometry}` 只链 `paper.pdf` | 有（由 bib 链接可知） | **未核** | 被 Cor 5.9 的证明引 `[Theorem 6.1]`、`[Section 2.2/2.3, Prop 3.3, Cor 3.4, Thm 4.3, Lemma 4.4]` |
| 12 月 19 日引用 G/A 的 BSD 稿（**family 386**） | *Finiteness of Tate–Shafarevich groups of abelian varieties over number fields* | `preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/` | **有** `build/main.tex`（2450902 B） | 有 | 有（2822 B） | 正文第 **401** 行 "\texttt{We use arithmetic tensor geometry \textbackslash{}cite\{ATG,SimAdelic\} to}"；文献表第 51025–51033 行给出两稿标题 |
| 12 月 25 日 BSD 稿（family 387） | *The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields* | `preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/` | 有（405285 B） | 有 | 有 | **本轮 grep 未见 ATG/SimAdelic 命中**（`bsd25_main`） |
| 12 月 19 日另一 BSD 稿 | *On the Birch and Swinnerton-Dyer Conjecture for elliptic curves over Q* | `preprints/On-the-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-19-2026/` | 有（3634790 B） | 有 | 有（2172 B） | **本轮 grep 未见 ATG/SimAdelic 命中** |
| 12 月 30/31 日（family 389） | *The arithmetic tensor curve*（I–XXIX，29 篇） | `preprints/The-arithmetic-tensor-curve-December-30-2026/`（**161** 个条目） | **有**：每篇 `XX/paper.tex` 均在（最大 `XXVI/paper.tex` = 12214704 B）；另有 `guide/guide.tex`（168082 B） | 有（每篇 + `guide/guide.pdf`） | 有（根 README 2609 B、每篇 README、`guide/README.md` 8446 B） | **`guide/guide.tex` 第 2979–2981 行**的 `\bibitem{AdelicTensorComparison}` 列了 SimAdelic 稿（只作参考）；**未**在 guide/README 中检到 `thm:A3` / `modular:cor:hilbert` / "Corollary 5.9" / "Theorem 5.8" 字样 ⟹ **未发现对该两条的重述或加强** |

### 7.1 新批次是否触及 G/A（题面第 2 问的后半）

* **12 月 31 日（`main` 提交 `a2bbc6fd`，提交信息 *"Add December 31 mathematics manuscripts and Lean formalizations"*）**：新增 family **388**（3D Navier–Stokes 稳健爆破，5 篇）、**390**（真空引力坍缩 / 宇宙监督失效，6 篇）、**391**（牛顿爆炸与半经典极限，5 篇）与 family **389**（*The arithmetic tensor curve*，29 篇 + guide）。`history.md` 的 12 月 31 日节把这四族并列。**G、A 所在的两份 12 月 11/14 日稿不在 12 月 31 日新增之列**（它们在 12 月 14 日节、family 385 "Beal's conjecture and powerful progressions" 的叙述中被 reintroduced）。`[X]`
* **family 389 是否加强 SimAdelic 比较？** 结论：**没有找到证据**。`guide/guide.tex` **第 2979–2981 行**有 `\bibitem{AdelicTensorComparison}`，正文是 *"OpenAI, \emph{Simultaneous adelic comparison and arithmetic tensor geometry}, preprint, December 14, 2026."*（链接到 `preprints/Simultaneous-adelic-comparison-…-December-14-2026/paper.pdf`）——即**只把它列入参考文献**，说明沿用了该比较、而非重述 Theorem 1.3；相邻的 `\bibitem` 还列了 *On the BSD conjecture for elliptic curves over Q*（Dec 19）、*The Riemann hypothesis for elliptic curves…*（Dec 19）、*Synthetic arithmetic cohomology I/II*（Dec 25），**未**列 `ATG`（Dec 11）。同文件 **第 2970 行**有 "preprint dated December 9, 2026, December 11 edition"——正与 §1.1 观察到的 ATG `\date{December 9, 2026}` + 目录名 December-11 的双日期吻合。`guide/README.md`、根 `README.md` 与 `history.md` 的 12 月 31 日节对该族的描述都是"证明 GL$_n$ 的 Grand Riemann Hypothesis 与 Generalized Ramanujan Conjecture、给出 canonical Langlands group、应用含强 Artin、Hasse–Weil、Fontaine–Mazur、Bloch–Kato"，**不提** adelic comparison 的新定理。**但**：30 篇 `paper.tex`（合计 > 60 MB）**本轮未逐篇下载 grep**，故"没有任何一篇引用或改写 Theorem 1.3"这一强断言标 **未核**；可核的是 **guide + README + history 层面无重述**。`[X]`+**未核**
* **12 月 25 日（family 387、*Synthetic arithmetic cohomology* I–IV、*Artin twists*、*Artin holomorphy*）**：`history.md` 记为 BSD 与合成算术上同调的四篇；本族 tex 的 grep **未见** ATG/SimAdelic 命中（已核两篇 BSD 稿）。**其余 13 篇未逐一下载** ⟹ **未核**。
* **12 月 19 日（family 386）**：**确实**引用了 `\cite{ATG,SimAdelic}`，与本仓 `Cy3CodimTwoCollision.lean:166–168` 的记述吻合。**逐字**（`Finiteness-of-Tate-Shafarevich-…/build/main.tex:401–403`，本轮已取原文）：
  *"We use arithmetic tensor geometry `\cite{ATG,SimAdelic}` to represent each multiple in `\eqref{eq:multiples}` by a point in a metric cone of filtrations. In the finite-dimensional model, the distance between two filtrations is the root mean square difference of the levels they assign to the vectors of a basis adapted to both."*
  该文文献表（第 51025–51033 行）按**标题**列出两稿（`\bibitem{ATG}` → *Arithmetic tensor geometry*；`\bibitem{SimAdelic}` → *Simultaneous adelic comparison and arithmetic tensor geometry*）。
  **诚实边界**：本轮**只**核到"按稿引用"（`\cite{ATG,SimAdelic}` 与 `\ref{eq:multiples}` 同现）与两稿标题；**未**在该文中定位到 "Theorem 5.8" / "Theorem 1.3" 的具体引用点 ⟹ 本仓所记"引 ATG Theorem 5.8 与 SimAdelic Theorem 1.3"的**定理编号层面**标 **未核**（"按稿引用"层面已核）。`[X]`+**未核**
* **Lean 侧**：`lean/docs/` 259 个文件里 **`379.md`、`382.md`、`385.md` 都在**（存在性已核；正文未核）。本轮**未能**判断 12 月 31 日那批"Lean formalizations"是否新增了与 G/A 有关的模块（递归树截断，`lean/` 无法穷尽枚举）⟹ **未核**；至少 `lean/` 中没有以 `SimAdelic`/`Simultaneous adelic` 命名的路径（截断部分是 `lean/OAI/…` 后半段）。

### 7.2 论文里该用的引法（建议）

1. `\cite{ATG}`：**Corollary 5.9**（`modular:cor:hilbert`）——G。若要写"支撑"，请写 **Definition 5.1 + Theorem 5.8 + Proposition 5.7 + Lemma 5.6**（见 §1.1 的编号表），不要只写 Theorem 5.8。
2. `\cite{SimAdelic}`：**Theorem 1.3**（`thm:A3`）——A；定义引 **Definition 1.1、Definition 1.2**，公式引 `eq:A-scale`、`eq:A-height`。
3. `\cite{Adelic}`（若 bib 有键）：**Theorem A.1**（`thm:Aprices`）——A 的直接前身（逐张量上确界版）。论文稿目前的白名单 11 键里**没有** `Adelic` 键，若要在正文加这句需同时加 `\bibitem`（**这是新增 bib 键，需谨慎**，本文件不代改 `refs.tex`）。
4. `\cite{OpenAIMath}`：范围文档 `lean/docs/379.md`、`382.md`、`385.md`，与 60/60 `ERH/Price` 闭包。
5. 建议在正文明确写出"**Corollary 5.9 属 Dec 11 的 *Arithmetic tensor geometry*；Theorem 1.3 属 Dec 14 的 *Simultaneous adelic comparison and arithmetic tensor geometry***"，以消除两稿共享标题词造成的混淆（本仓两处 Lean docstring 就有此简称混用，见 §3.3 的口径提示）。

---

## 附录 A：本轮核对台账（可复现）

| # | 动作 | 结果 |
|---|---|---|
| A1 | `git log -1` in `I:\birkar-local` | `HEAD = f5f6f0269785cce36d8bd22dfca0024b81297f27`，Thu Dec 31 14:22:04 2026 +0800，*Merge pull request #116* |
| A2 | 读 `GeneralHMTCBridge.lean:1–120, 380–509` | `PriceInput`(392)、`UniformFamilyHeightBound`(422)、`uniform_family_codim1_klt_threshold`(435)、`exists_bounded_weierstrass_priceInput`(483) 逐字已核 |
| A3 | 读 `ATGFiveGaps.lean:1–130, 430–629` | `WeakSimAdelicInput`(487)、`toPriceInput`(516)、`weakSimAdelic_implies_uniform_codim1_threshold`(531)、`exists_bounded_weierstrass_weakSimAdelicInput`(610) 逐字已核 |
| A4 | 读 `ColdPriceArchBridge.lean:1–80`、`Cy3CodimTwoCollision.lean:95–194`、`ExternalCitations.lean`（全文 193 行） | G/A 的 docstring 与 `modular:cor:hilbert`/`thm:A3` 写法已核 |
| A5 | grep（本仓）`SimAdelic\|Corollary 5\.9\|Theorem 1\.3\|modular:cor:hilbert\|invariant Hilbert\|Borel probability law\|Dec 14\|..` | 85 处命中，跨 14 个文件；`HMTCSharpness.lean` 的命中行号已记（**声明名未核**） |
| A6 | `gh api 'repos/openai/math/git/trees/main?recursive=1'` | 15 075 149 B；`entries=54918`、`blobs=53300`、**`truncated=true`** ⟹ 必须另取 `preprints` 子树 |
| A7 | `gh api 'repos/openai/math/git/trees/<preprints sha>?recursive=1'` | `sha=1c52d9fd…`、**`truncated=false`**、`entries=16720`（`preprints/` 下 **约 500+ 篇**目录） |
| A8 | `gh api repos/openai/math/contents/lean/docs` | 259 个文件；`379.md`(9679)、`382.md`(7353)、`385.md`(1968)、`378.md`(1090)、`376.md`(5001)、`386.md`–`391.md` 均在（**正文未核**） |
| A9 | 下载并 grep 三份 `.tex` + 两份 README + `CONTENTS.md` + `history.md` | `modular:cor:hilbert`：**仅** `atg11` 命中 1 次；`modular:thm:flat`：仅 `atg11` 7 次；`thm:A3`：`simadelic14` 16 次、`atg11` 7 次（**同名不同物**）；`thm:Aprices`：仅 `adelic11` 8 次 |
| A10 | 编号核对（共享计数器逐环境数） | ATG §5：938,959,1057,1101,1144,1225,1235,**1279**,**1297** ⟹ 5.8 / **5.9** ✓；SimAdelic §1：137,174,**215** ⟹ 1.1,1.2,**1.3** ✓ |
| A11 | `gh api repos/openai/math/contents/history.md` | 15 个批次节；12 月 31 日节新增 family 388/390/391/389；family 385（12 月 14 日）为 ATG 的语境 |
| A12 | grep Dec 30 `guide/guide.tex`、`guide/README.md`、根 `README.md`；Dec 19/25 两份 BSD `main.tex` | `guide.tex:2979–2981` 有 `\bibitem{AdelicTensorComparison}`（SimAdelic 稿，只入参考文献）；`guide.tex:2970` 有 "preprint dated December 9, 2026, December 11 edition"（与 ATG 的 `\date` 吻合）；guide/README 无 `thm:A3`/`Corollary 5.9`；Dec 19（family 386）`main.tex:401–403` 有 `\cite{ATG,SimAdelic}` + 文献表 51025–51033；Dec 25 稿无命中 |
| A13 | `gh api 'search/code?q=modular:cor:hilbert+repo:openai/math'` | 返回 `{"total_count":0,…}` ⟹ **不可用**：该字符串**确实**在 `AT/build/main.tex:1297` 里，说明 GitHub 代码搜索**未索引**这些 `preprints/…/main.tex`（文件过大或不在索引范围）。**这是一个零结果，不构成任何证据**，不得用来说明"没有 Lean 文件引用 Cor 5.9"。仅由它可得：无法用 code search 替代本地 grep 来做"Lean 侧是否形式化"的判定 |
| **未做** | 逐篇下载 family 389 的 30 篇 `paper.tex`；重读 `lean/docs/{379,382,385}.md`；穷尽枚举 `lean/`；读 `HMTCSharpness.lean` 正文；核 `seed` 别的 12 月 19/25 稿 | ⟹ 相应断言均标 **未核** |

**本文件是唯一产出。** 未改 `I:\birkar-local` 任何文件（未新增/未编辑 `.lean`），未改 `I:\birkar-paper-draft\paper30b\` 任何 `.tex`，
未运行 `lake` / `lean`，未使用 `web_search`；外部读取仅经 `gh api`（只读）。

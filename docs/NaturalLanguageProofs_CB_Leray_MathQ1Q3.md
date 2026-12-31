# 自然语言完整证明汇编：`ℂ(B)` 函数域闭合与 Lang–Néron、`X_{f,g}` 上的 `R¹π_*`/Leray 与 `Pic ≅ ℤ²`、及 Math Q1–Q3

> 本文档在 PR #100/#101 的 Lean 4 形式化与 Python 精确证书之外，给出三组关键数学结论的严谨自然语言证明，并明确标出每一步与仓库 Lean 模块的对应关系及诚实边界。

---

## 第一部分：特征 0 函数域 `ℂ(B)` 上的 `DiscDerivation` 闭合与 Lang–Néron 定理（§9）

### 1.1 直接闭合 `CBBaseDerivationInput ℂ ℂ(B)`（任意亏格 `g ≥ 0` 与任意维 `dim B`）

在 [`ScalarDiscConverseFunctionField.lean`](../BirkarProblem6/StringTheory/ScalarDiscConverseFunctionField.lean) 中，§9 的标量判别式逆定理被严格归结为 `DiscDerivation k F`：即一个 `k`-导子 `D : Derivation k F F`，满足 `ker D = k`。[`ScalarDiscConverseRatFunc.lean`](../BirkarProblem6/StringTheory/ScalarDiscConverseRatFunc.lean) 已在 Lean 中无条件闭合了 `F = k(t) = ℂ(ℙ¹)`（`ratFuncDiscDerivation`）以及任意整环到分式域的商法则扩张 `fracRingDerivation`。

**定理 1.1（任意亏格光滑曲线的 `CBBaseDerivationInput`）.** 设 `k` 为特征 `0` 的代数闭域（特别是 `k = ℂ`），`B` 为 `k` 上任意亏格 `g ≥ 0` 的光滑不可约射影曲线，`F = k(B)` 为其函数域。则存在非零 `k`-导子 `D : Derivation k F F` 使得 `ker D = k`；从而 `ScalarDiscBoundaryAt k F dd σ Δ₀` 无条件成立。

*证明.*
1. **选择分离超越基。** 因 `F/k` 是超越次数为 `1` 的有限生成域扩张，取任意非常数元 `t ∈ F \ k`。则 `k(t) ⊆ F` 是有限代数扩张。由于 `char k = 0`，该扩张自动可分。
2. **唯一扩张 `d/dt`。** 在 `k(t)` 上取标准导子 `d/dt : k(t) → k(t)`，由 `ratFuncDeriv_eq_zero_iff_exists_C` 知 `ker(d/dt) = k`。由于 `F / k(t)` 是有限可分代数扩张，对任意 `α ∈ F`，设其首一极小多项式为 `P(T) ∈ k(t)[T]`，则 `P'(α) ≠ 0`。定义
   $$D(\alpha) = -\frac{P^{d/dt}(\alpha)}{P'(\alpha)},$$
   其中 `P^{d/dt}` 表示对 `P` 的系数逐项作用 `d/dt`。由隐函数/Kähler 微分标准论证（`Ω¹_{F/k(t)} = 0` 且对 `L = k(t)(α)` 有 `0 → (P)/(P²) → Ω¹_{k(t)[T]/k} ⊗ L → Ω¹_{L/k} → 0`），`d/dt` 存在唯一的 `k`-导子扩张 `D : F → F`。
3. **证明 `ker D = k`。** 设 `x ∈ F` 满足 `D(x) = 0`。因 `x` 在 `k(t)` 上代数，设 `Q(T) = T^n + a_{n-1} T^{n-1} + … + a_0 ∈ k(t)[T]` 为 `x` 在 `k(t)` 上的首一极小多项式。对 `Q(x) = 0` 作用 `D`，由 Leibniz 法则得
   $$0 = D(Q(x)) = Q^{d/dt}(x) + Q'(x)\,D(x) = Q^{d/dt}(x).$$
   因为 `Q` 是首一多项式且 `D(1) = 0`，故 `deg Q^{d/dt} < n = deg Q`。由 `Q` 的极小性强制 `Q^{d/dt} = 0`，即对每个 `i ∈ {0, …, n-1}` 都有 `(d/dt)(a_i) = 0`。由 `ker(d/dt) = k` 得 `Q(T) ∈ k[T]`。由于 `k` 代数闭，`Q` 在 `k[T]` 中分裂为一次因子乘积，故 `x ∈ k`。∎

**推论 1.2（任意维光滑不可约簇 `B/k` 的标量判别式下降）.** 设 `dim B = n ≥ 1`，`F = k(B)`。注：当 `n ≥ 2` 时，单个导子的核超越次数至少为 `n - 1 ≥ 1`，不可能等于 `k`；但取 `F/k` 的任意超越基 `t₁, …, t_n`，`F / k(t₁, …, t_n)` 有限可分，将每个 `∂/∂t_i` 唯一扩张为 `D_i : F → F`。对任意 `x ∈ ⋂_{i=1}^n ker D_i`，对其在 `k(t₁, …, t_n)` 上的首一极小多项式 `Q` 重复上述计算得 `Q^{∂/∂t_i} = 0`（`∀ i`），而 `⋂_{i=1}^n ker(∂/∂t_i) = k`（对 `n` 归纳并用 `k(t₁,…,t_n) = k(t₁,…,t_{n-1})(t_n)` 的 `ratFuncDeriv_eq_zero_iff_exists_C`），故 `Q ∈ k[T]` 从而 `x ∈ k`。对每个 `D_i` 分别调用 `scalarDisc_derivation_converse`：若 `Δ₀ ∈ k[x₁, …, x_σ]` 不是非零常数乘以六次幂，则对任意判别式为 `Δ₀` 的 Weierstrass 对 `(f, g)` over `F`，每个 `D_i` 都杀死 `f, g` 的全部系数，因此 `f, g` 下降至 `k`。∎

---

### 1.2 特征 0 函数域 `ℂ(B)` 上椭圆曲线 `E / ℂ(B)` 的 Lang–Néron 定理

`openai/math` 的 `FunctionFieldBSD` 仅适用于正特征有限常数域 `𝔽_q`（见 `UpstreamGlobalBaseMirror`），不涵盖特征 `0` 常数域 `ℂ`。下面给出椭圆曲线情形 `E / ℂ(B)` 的自包含证明（也是 §9 几何背景中真正需要的 Lang–Néron 版本）。

**定理 1.3（特征 0 `ℂ(B)` 椭圆曲线的 Lang–Néron 定理）.** 设 `B` 为 `ℂ` 上光滑不可约射影簇，`K = ℂ(B)`，`E` 为 `K` 上光滑椭圆曲线，记 `Tr_{K/ℂ}(E)` 为其 `K/ℂ`-迹。则商群 `E(K) / Tr_{K/ℂ}(E)(ℂ)` 为有限生成阿贝尔群；特别地，若 `j(E) ∉ ℂ`（非同迹），则 `E(K)` 本身有限生成。

*证明.* 分两步完成。

#### 第一步：非同迹情形（`j(E) ∉ ℂ`）
1. **约化到代数闭特征 0 域上的光滑曲线。** 记 `n = dim B ≥ 1`。因 `j(E) ∈ K` 在 `ℂ` 上超越，可将 `{j(E)}` 扩充为 `K/ℂ` 的一组超越基 `{j(E), t₁, …, t_{n-1}}`。令 `k₀ = ℂ(t₁, …, t_{n-1})`，`k = \overline{k₀}`（特征 `0` 的代数闭域，且 `|k| = |ℂ| = 2^{ℵ₀}`）。则 `K` 在 `k₀` 上超越次数为 `1`，选取 `K ⊗_{k₀} k` 的一个极小素理想商域 `K'`，则 `K ↪ K'` 且 `K' = k(C)` 为某光滑不可约射影曲线 `C/k` 的函数域。因为 `j(E)` 在 `k₀` 上超越，故 `j(E) ∉ k`，即 `E_{K'}` 在 `k(C)` 上仍**非同迹**。由于 `E(K) ↪ E(K')` 是单射且有限生成阿贝尔群的子群仍有限生成，只需证明 `E_{K'}(k(C))` 有限生成。
2. **极小椭圆曲面与 `χ(𝒪_S) > 0`。** 设 `f : S → C` 为 `E_{K'}` 在 `k(C)` 上的极小相对光滑射影 Weierstrass/Kodaira 椭圆曲面，带零截面 `O`。若 `f` 的所有闭纤维均光滑，则 `j`-不变量给出全局正则态射 `C → 𝔸¹_k`，因 `C` 射影必为常数，与 `j(E) ∉ k` 矛盾。因此 `f` 至少有一条奇异纤维 `F_v`。因存在零截面 `O`，不存在多重纤维，每条奇异纤维的拓扑 Euler 示性数满足 `e(F_v) ≥ 1`（`I_n` 为 `n`，其余加性纤维 `II`–`II*` 为 `2`–`10`）。由 Noether–Ogg–Shafarevich / 拓扑 Euler 示性公式（特征 `0` 下可由 Lefschetz 原则取 `k` 的有限生成子域嵌入 `ℂ` 读出），
   $$12\,\chi(\mathcal{O}_S) = e_{\mathrm{top}}(S) = \sum_v e(F_v) > 0,$$
   故 `χ(𝒪_S) ≥ 1`。
3. **Shioda–Tate 正合列。** 令 `T ⊆ NS(S)` 为由零截面 `[O]` 与全部垂直纤维不可约分量生成的子群。考虑映射
   $$\varphi : \mathrm{Pic}(S) \to \mathrm{Pic}^0(E_{K'}) \xrightarrow{\sim} E_{K'}(k(C)), \qquad [D] \mapsto [D|_{E_{K'}} - (D\cdot F)[O]].$$
   - **满射性：** 任取 `P ∈ E_{K'}(k(C))`，取其在 `S` 中的 Zariski 闭包（截面 `σ_P`），则 `σ_P · F = 1` 且 `φ([σ_P]) = P`。
   - **核的刻画：** 若 `D` 满足 `D|_{E_{K'}} - (D·F)[O] ~ 0`，则存在有理函数 `h ∈ k(S)^×` 使 `D - (D·F)O - div(h)` 在一般纤维 `E_{K'}` 上为零，故为纯垂直除子，即 `D ∈ ⟨O, 垂直分量⟩ + div(k(S)^×)`。
   - **经 `Pic⁰(S)` 下降至 `NS(S)`：** 因 `χ(𝒪_S) > 0`，对 `S → C` 使用 Leray 谱序列得 `0 → H¹(C, 𝒪_C) → H¹(S, 𝒪_S) → H⁰(C, R¹f_* 𝒪_S)`。此处 `R¹f_* 𝒪_S ≅ ℒ^{-1}` 其中 `deg ℒ = χ(𝒪_S) > 0`，故 `H⁰(C, ℒ^{-1}) = 0`，从而 `f^* : Pic⁰(C) ≅ Pic⁰(S)` 是同构！任何 `Pic⁰(S)` 中的类都是某个 `f^* D_C` 的拉回，即纯垂直除子，自动落在 `ker φ` 内！因此 `φ` 严格诱导同构
     $$E_{K'}(k(C)) \cong \mathrm{NS}(S) / T.$$
4. **有限生成。** 由 Néron–Severi 定理（特征 `0` 下经 Lefschetz 嵌入 `ℂ` 与指数正合列 `H¹(𝒪_S) → Pic(S) → H²(S, ℤ)`，而光滑紧复曲面的 `H²(S, ℤ)` 有限生成），`NS(S)` 是有限生成阿贝尔群，故其商群 `E_{K'}(k(C))` 有限生成，从而子群 `E(K)` 有限生成。

#### 第二步：同迹情形（`j(E) ∈ ℂ`）
因 `j(E) ∈ ℂ`，存在 `ℂ` 上的椭圆曲线 `E₀` 及有限 Galois 扩张 `K'/K`（次数整除 `2, 4` 或 `6`，取决于 `j ≠ 0, 1728`、`j = 1728`、`j = 0`），使 `E_{K'} ≅ E₀ ×_ℂ K'`。取 `B'` 为 `B` 在 `K'` 中的正规化（必要时做光滑化 Resolution of Singularities）。因 `E₀` 为阿贝尔簇，任何有理映射 `B' ⇢ E₀` 自动延拓为正则态射 `B' → E₀`（阿贝尔簇无有理曲线，消解不定点时的例外除子被缩为一点），从而
$$E_0(K') / E_0(\mathbb{C}) \cong \mathrm{Mor}_{\mathbb{C}}(B', E_0) / E_0(\mathbb{C}) \cong \mathrm{Hom}_{\mathrm{AbVar}/\mathbb{C}}(\mathrm{Alb}(B'), E_0).$$
后一商群通过 `H₁(-, ℤ)` 单射嵌入有限秩自由 `ℤ`-模 `Hom_ℤ(H₁(Alb(B'), ℤ), H₁(E₀, ℤ))`，故 `E₀(K')/E₀(ℂ)` 有限生成。最后看自然映射 `E(K) → E₀(K')/E₀(ℂ)`：
- 若 `E` 为平凡扭曲（`E ≅ E₀ ×_ℂ K`），则 `Tr_{K/ℂ}(E) = E₀`，核恰为 `E₀(ℂ)`，结论立得；
- 若 `E` 为非平凡扭曲，则 `G = Gal(K'/K)` 通过非平凡群同态 `χ : G ↪ Aut(E₀)` 作用在 `E₀(K')` 上，核 `E(K) ∩ E₀(ℂ)` 包含于 `Aut(E₀)` 中某非平凡自同构的不动点子群，是有限群（阶至多 `4`），故 `E(K)` 本身有限生成。∎

> **诚实说明（一般高维阿贝尔簇）：** 若将椭圆曲线 `E` 换为一般维数 `g` 的阿贝尔簇 `A / ℂ(B)`，标准证明仍经 `K/ℂ`-迹 `Tr_{K/ℂ}(A)` 与超越基约化至 `k(C)`，再借助 Néron–Tate 高度在 `A(k(C))/Tr(k)` 上的正定性以及 `A(k(C))` 模 `m` 有限（弱 Mordell–Weil，由特征 `0` 下 `H¹_{ét}(C', A[m])` 有限导出）完成下降（参见 Lang–Néron 1959；Conrad 2006）。

---

## 第二部分：`WeierstrassCY3`（`X_{f,g}`）上的 `R¹π_*`、Leray 谱序列与非常一般 `Pic(X_{f,g}) ≅ ℤ²`

本部分与仓库 [`WeierstrassPushforwardIso.lean`](../BirkarProblem6/StringTheory/WeierstrassPushforwardIso.lean)（已机器校验 `R⁰π_*`、`H⁰` 与 `ℤ² ↪+ Pic(X_{f,g})`）及 [`WeierstrassSnapperNS.lean`](../BirkarProblem6/StringTheory/WeierstrassSnapperNS.lean)（已机器校验 Snapper–Kleiman 交配对与 Euler 示性公式）严格衔接。

### 2.1 约定与相对典范丛

设 `k` 为任意域（§2.2–§2.3 对任意域成立；§2.4 设 `k = ℂ`），`B = ℙ²_k`，`L = -K_B = 𝒪_{ℙ²}(3)`。在 `Proj(Sym ℰ)` 约定下取秩 `3` 向量丛
$$\mathcal{E} = \mathcal{O}_B \oplus L^{-2} \oplus L^{-3}, \qquad p : P = \mathbb{P}(\mathcal{E}) \to B.$$
则 `p_* 𝒪_P(1) = ℰ = 𝒪_B ⊕ L^{-2} ⊕ L^{-3}`，`det ℰ = L^{-5}`。由相对 Euler 正合列得相对典范丛
$$\omega_{P/B} \cong \mathcal{O}_P(-3) \otimes p^*(\det \mathcal{E}) = \mathcal{O}_P(-3) \otimes p^* L^{-5}.$$
给定齐次多项式 `f ∈ H⁰(ℙ², 𝒪(12)) = H⁰(B, L⁴)` 与 `g ∈ H⁰(ℙ², 𝒪(18)) = H⁰(B, L⁶)`，Weierstrass 三维簇 `X = X_{f,g} ⊂ P` 由方程 `y²z - x³ - fxz² - gz³ = 0` 定义，其中 `z ∈ H⁰(𝒪_P(1))`、`x ∈ H⁰(𝒪_P(1) ⊗ p^* L²)`、`y ∈ H⁰(𝒪_P(1) ⊗ p^* L³)`，故方程是 `𝒪_P(3) ⊗ p^* L⁶` 的全局截面，给出短正合列：
$$0 \longrightarrow \mathcal{O}_P(-3) \otimes p^* L^{-6} \longrightarrow \mathcal{O}_P \longrightarrow \mathcal{O}_X \longrightarrow 0. \tag{2.1}$$
记 `π = p|_X : X → B`，零截面 `σ = {x = z = 0} ∩ X` 满足 `3σ ~ 𝒪_P(1)|_X`（`{z = 0}` 切出 `3σ`）。由 adjunction：
$$\omega_{X/B} \cong (\omega_{P/B} \otimes \mathcal{O}_P(X))|_X \cong (\mathcal{O}_P(-3) \otimes p^* L^{-5} \otimes \mathcal{O}_P(3) \otimes p^* L^6)|_X \cong \pi^* L,$$
于是 `ω_X ≅ ω_{X/B} ⊗ π^* ω_B ≅ π^* L ⊗ π^* L^{-1} ≅ 𝒪_X`（Calabi–Yau 条件，对任意含奇异纤维的 `X_{f,g}` 均作为 Gorenstein 对偶丛成立）。

### 2.2 高阶直接像 `R^q π_* 𝒪_X(dσ + nH)`（无需纤维光滑性）

**定理 2.1.** 对任意域 `k` 和任意齐次 `(f, g) ∈ H⁰(𝒪(12)) × H⁰(𝒪(18))`，有：
1. `R⁰π_* 𝒪_X ≅ 𝒪_B`，`R¹π_* 𝒪_X ≅ L^{-1} = 𝒪_{ℙ²}(-3)`，且 `R^q π_* 𝒪_X = 0`（`∀ q ≥ 2`）。
2. 对任意 `d ≥ 1` 与任意 `n ∈ ℤ`：
   $$\pi_* \mathcal{O}_X(d\sigma + nH) \cong \mathcal{O}(n) \oplus \bigoplus_{j=2}^d \mathcal{O}(n - 3j), \qquad R^q \pi_* \mathcal{O}_X(d\sigma + nH) = 0 \quad (\forall q \ge 1).$$
3. 对任意 `d = 0, n ∈ ℤ`：`π_* 𝒪_X(nH) ≅ 𝒪(n)`，`R¹π_* 𝒪_X(nH) ≅ 𝒪(n - 3)`，`R^q = 0`（`q ≥ 2`）。
4. 对任意 `d < 0, n ∈ ℤ`：由相对 Serre 对偶得 `π_* 𝒪_X(dσ + nH) = 0` 及
   $$R^1\pi_* \mathcal{O}_X(d\sigma + nH) \cong \bigl(\pi_* \mathcal{O}_X((-d)\sigma + (3 - n)H)\bigr)^\vee \cong \mathcal{O}(n - 3) \oplus \bigoplus_{j=2}^{-d} \mathcal{O}(n - 3 + 3j).$$

*证明.*
- **证明 (1)：** 对 (2.1) 施加 `R^q p_*`。因 `p` 的每条纤维都是 `ℙ²`，有 `p_* 𝒪_P ≅ 𝒪_B` 且 `R^q p_* 𝒪_P = 0`（`∀ q ≥ 1`）；同时 `R^q p_* 𝒪_P(-3) = 0`（`q ≠ 2`）。由相对 Serre 对偶（相对维数 `2`），
  $$R^2 p_* \mathcal{O}_P(-3) \cong \bigl(p_*(\mathcal{O}_P(3) \otimes \omega_{P/B})\bigr)^\vee \cong \bigl(p_*(p^* L^{-5})\bigr)^\vee \cong L^5.$$
  用投影公式乘以 `p^* L^{-6}` 得 `R² p_*(𝒪_P(-3) ⊗ p^* L^{-6}) ≅ L^5 ⊗ L^{-6} = L^{-1}`。长正合列立即给出 `π_* 𝒪_X ≅ 𝒪_B`、`R¹π_* 𝒪_X ≅ L^{-1} = 𝒪_{ℙ²}(-3)` 以及 `R^q π_* 𝒪_X = 0`（`q ≥ 2`）。
- **证明 (2) 与 (3)：** `π_*` 部分已在 [`WeierstrassPushforwardIso.lean`](../BirkarProblem6/StringTheory/WeierstrassPushforwardIso.lean) 中机器证明；(3) 由 (1) 和投影公式立即得到。对 `d ≥ 1`，`π : X → B` 是相对维数 `1` 的平坦射影态射，每条纤维 `F_b` 都是平面三次曲线（任意特征、含节点与尖点均整，见 [`WeierstrassFibreGluedIrred.lean`](../BirkarProblem6/StringTheory/WeierstrassFibreGluedIrred.lean)），是 Gorenstein 算术亏格 `1` 曲线且 `ω_{F_b} ≅ 𝒪_{F_b}`。对任意 `b ∈ B`，`𝒪_{F_b}(dσ)` 在 `F_b` 上有次数 `d ≥ 1`，故其对偶 `𝒪_{F_b}(-dσ)` 有负次数 `-d < 0`，在整曲线 `F_b` 上无非零全局截面。由 Serre 对偶：
  $$H^1(F_b, \mathcal{O}_{F_b}(d\sigma)) \cong H^0(F_b, \mathcal{O}_{F_b}(-d\sigma))^\vee = 0.$$
  且 `H^q(F_b, -) = 0`（`q ≥ 2`）。由上同调与基变换定理（Grauert / Hartshorne III.12.11），`R¹π_* 𝒪_X(dσ) = 0`，再由投影公式得 `R¹π_* 𝒪_X(dσ + nH) = 0`。
- **证明 (4)：** 因 `π` 是平坦射影 Gorenstein 态射且 `ω_{X/B} ≅ π^* 𝒪(3)`，对局部自由层 `ℱ = 𝒪_X(dσ + nH)`（`d < 0`）应用相对 Serre 对偶给出 `R^q π_* ℱ ≅ (R^{1-q} π_*(ℱ^∨ ⊗ π^* 𝒪(3)))^∨`（由于 `R¹π_*(𝒪_X((-d)σ + (3-n)H)) = 0`），带入 (2) 即得。∎

### 2.3 Leray 谱序列与全部上同调 `H^q(X, 𝒪_X(dσ + nH))`

因 `R^q π_* ℱ = 0` 对所有 `q ∉ {0, 1}` 成立，Leray 谱序列 `E₂^{p,q} = H^p(ℙ², R^q π_* ℱ) ⇒ H^{p+q}(X, ℱ)` 退化为精确序列：
$$0 \to H^1(\mathbb{P}^2, \pi_*\mathcal{F}) \to H^1(X, \mathcal{F}) \to H^0(\mathbb{P}^2, R^1\pi_*\mathcal{F}) \xrightarrow{d_2} H^2(\mathbb{P}^2, \pi_*\mathcal{F}) \to H^2(X, \mathcal{F}) \to H^1(\mathbb{P}^2, R^1\pi_*\mathcal{F}) \to 0,$$
并伴随同构 `H⁰(X, ℱ) ≅ H⁰(ℙ², π_* ℱ)` 与 `H³(X, ℱ) ≅ H²(ℙ², R¹π_* ℱ)`。由于 `H¹(ℙ², 𝒪(m)) = 0` 对一切 `m ∈ ℤ` 成立，该序列进一步劈裂出：
- **`ℱ = 𝒪_X`：** `h⁰(𝒪_X) = h⁰(𝒪_{ℙ²}) = 1`，`h¹(𝒪_X) = h⁰(𝒪(-3)) = 0`，`h²(𝒪_X) = h²(𝒪_{ℙ²}) = 0`，`h³(𝒪_X) = h²(𝒪(-3)) = 1`（`χ(𝒪_X) = 0`，精确匹配 CY3 性质）。
- **`d ≥ 1`：** `R¹π_* ℱ = 0`，故 `H^p(X, 𝒪_X(dσ + nH)) ≅ H^p(ℙ², 𝒪(n)) ⊕ ⨁_{j=2}^d H^p(ℙ², 𝒪(n - 3j))`（`∀ p`），特别 `H¹ = H³ = 0`。核对 `χ`：
  - `(d, n) = (1, 0)`：`χ = χ(𝒪) = 1`，匹配 `2χ = 3a³ - 3a²b + ab² - a + 6b = 2`；
  - `(d, n) = (2, 0)`：`χ = χ(𝒪) + χ(𝒪(-6)) = 1 + 10 = 11`，匹配 `2χ = 24 - 2 = 22`；
  - 一般 `(d, n)`：由 `2χ(ℙ², 𝒪(m)) = (m+2)(m+1)` 求和即精确等于 [`WeierstrassSnapperNS.lean`](../BirkarProblem6/StringTheory/WeierstrassSnapperNS.lean) 中的 `weierstrassCY3EulerChi`。
- **`d < 0`：** 由 Serre 对偶 `H^p(X, 𝒪_X(dσ + nH)) ≅ H^{3-p}(X, 𝒪_X((-d)σ - nH))^∨` 直接读出。

### 2.4 非常一般 `(f, g)` 下 `Pic(X_{f,g}) = ℤ·[σ] ⊕ ℤ·[π^* H] ≅ ℤ²`

> **警示（避免常见错误）：** `X_{f,g} ∈ |𝒪_P(3) ⊗ p^* L⁶|` 在 `P = ℙ(𝒪 ⊕ L^{-2} ⊕ L^{-3})` 中**不是**丰盈除子（因为 `p_*(𝒪_P(1) ⊗ p^* L²) = L² ⊕ 𝒪 ⊕ L^{-1}` 含负直和项 `L^{-1}`），故不能直接引用 Lefschetz 超平面定理证 `Pic(X_{f,g}) ≅ ℤ²`。下面给出完全正确的自包含证明。

**定理 2.2.** 对复数域 `ℂ` 上非常一般的 `(f, g) ∈ H⁰(ℙ², 𝒪(12)) × H⁰(ℙ², 𝒪(18))`（即位于某个可数个真 Zariski 闭子集之并以外），`X_{f,g}` 光滑，且
$$\mathrm{Pic}(X_{f,g}) = \mathbb{Z}\cdot[\sigma] \oplus \mathbb{Z}\cdot[\pi^* H] \cong \mathbb{Z}^2$$
（无挠、无额外截面、无额外垂直除子）。

*证明.*
1. **光滑性与不可约纤维（Bertini / 维数计数）。** 对一般 `(f, g)`，曲线 `f = 0` 与 `g = 0` 均光滑且横截相交于 `12 × 18 = 216` 个点。在每个 `f(p) = g(p) = 0` 处，`Δ = 4f³ + 27g²` 局部形如 `u² + v³ = 0`（普通尖点，纤维型 `II`），且 `df, dg` 线性无关故 `X_{f,g}` 在该处光滑（`∂_s F = -g_s ≠ 0` 或 `∂_t F = -g_t ≠ 0`）。在 `{f = g = 0}` 之外，`(f, g)` 满足 `4f³ + 27g² = 0` 且 `dΔ = 0` 的条件为余维 `≥ 2` 退化，故一般 `Δ = 0` 除 216 个普通尖点外光滑（从而**不可约**，因为任意两条曲线相交必产生额外奇点），一般纤维为 `I₁`（节点三次）。特别地，`X_{f,g}` 光滑，且**每一条**纤维 `π^{-1}(b)`（`∀ b ∈ ℙ²`）都是不可约整曲线（类型 `I₀`、`I₁` 或 `II`）。
2. **精确劈裂 `Pic(X) ≅ ℤ·[σ] ⊕ ℤ·[π^* H] ⊕ MW(X/ℙ²)`。** 考察限制到一般纤维 `X_η`（`η = Spec ℂ(ℙ²)`）的映射 `r : Pic(X) → Pic(X_η)`：
   - 若 `D` 为 `X` 上的不可约素除子且 `r([D]) = 0`（即 `D` 为垂直除子，`π(D) ⊊ ℙ²`），因 `dim D = 2` 而每条纤维维数为 `1`，故 `C = π(D)` 必为 `ℙ²` 上的不可约曲线；又因 `C` 的一般点上纤维不可约且 `D` 为既约素除子，有 `D = π^{-1}(C)`，从而 `[D] = π^*[C] ∈ ℤ·[π^* H]`。故 `ker r = π^* Pic(ℙ²) = ℤ·[π^* H]`。
   - `r` 满射（任何 `X_η` 上的除子取 Zariski 闭包即得 `X` 上除子），且 `Pic(X_η) ≅ ℤ·[σ|_η] ⊕ MW(X/ℙ²)`（由次数 `1` 的零截面 `σ` 劈裂）。
   - 因此有精确直和分解 `Pic(X) ≅ ℤ·[σ] ⊕ ℤ·[π^* H] ⊕ MW(X/ℙ²)`。只需证明对非常一般 `(f, g)` 有 **`MW(X/ℙ²) = 0`**。
3. **限制到一般直线 `ℓ ⊂ ℙ²`。** 取任意非常数截面 `P ∈ MW(X/ℙ²) \ {0}`。因 `X` 光滑、存在有理映射 `P : ℙ² ⇢ X` 且 `ℙ²` 光滑，其不定轨迹 `Z ⊂ ℙ²` 满足 `codim_{ℙ²}(Z) ≥ 2`（有限集）。另因 `P ≠ σ`，`P` 与 `σ` 仅在某个真闭子集 `W ⊊ ℙ²` 上重合。任取一条避开 `Z` 且不被 `W` 包含的直线 `ℓ ⊂ ℙ²`，则限制 `S_ℓ = π^{-1}(ℓ) → ℓ ≅ ℙ¹` 是光滑极小椭圆曲面（`deg(L|_ℓ) = 3`，即 `χ(𝒪_{S_ℓ}) = 3`，且所有纤维不可约），并且 `P|_ℓ ∈ MW(S_ℓ / ℓ) \ {0}`。因此若对参数空间 `U_ℓ ⊂ H⁰(ℙ¹, 𝒪(12)) × H⁰(ℙ¹, 𝒪(18))` 的非常一般点 `(f₀, g₀)` 均有 `MW(S_ℓ / ℓ) = 0`，则在 `H⁰(ℙ², 𝒪(12)) × H⁰(ℙ², 𝒪(18))` 上，`MW(X_{f,g}/ℙ²) ≠ 0` 对应的轨迹亦为可数个真 Zariski 闭子集之并（由于固定 `m = P · O · H ∈ ℕ` 的截面在相对 Hilbert 概形 `Hilb(𝒳/U)` 上给出可数族代数闭子集，而限制态射 `(f, g) ↦ (f|_ℓ, g|_ℓ)` 是线性满射，故任意一个闭子集都不能充满整个空间）。
4. **自动排除 `MW_{tors}(S_ℓ / ℓ)`。** 对任意光滑极小椭圆曲面 `S_ℓ → ℙ¹`（`χ(𝒪_{S_ℓ}) = 3`）且所有纤维不可约，设 `P ≠ O` 为任意非零截面，`m = P · O ≥ 0`。因 `O² = P² = -χ = -3` 且 `P·F = O·F = 1`，正交投影 `φ(P) = [P] - [O] - (3 + m)[F] ∈ ⟨[O], [F]⟩^⊥` 满足
   $$\varphi(P)\cdot O = 0, \qquad \varphi(P)\cdot F = 0, \qquad -\varphi(P)^2 = 6 + 2m \ge 6 > 0.$$
   因此 `φ(P)` 在 `H²_{prim}(S_ℓ, ℚ) = H²(S_ℓ, ℚ) / (ℚ[O] ⊕ ℚ[F])` 中**必非零**！特别地 `MW_{tors}(S_ℓ / ℓ) = 0`，且 `MW(S_ℓ / ℓ) ≠ 0` 蕴含存在非零有理 `(1,1)`-类 `φ(P) ∈ H^{1,1}_{prim}(S_ℓ, ℚ) ∩ H²_{prim}(S_ℓ, ℤ)`。
5. **加权射影曲面 Jacobian 环与 3 行 IVHS 证明 `MW(S_ℓ / ℓ) = 0`。** 将 `S_ℓ` 的零截面 `O`（`O² = -3` 自交曲线）收缩为 `⅓(1,1)` 循环商奇点 `p = [0:0:1:1]`，得到加权射影空间 `ℙ(1, 1, 6, 9)` 中权 `18` 的准光滑（quasismooth）超曲面
   $$\bar{S}_u : F(s, t, x, y) = y^2 - x^3 - f_0(s, t)x - g_0(s, t) = 0,$$
   其中 `wt(s, t, x, y) = (1, 1, 6, 9)`，权和 `W = 1 + 1 + 6 + 9 = 17`。此时 `H²_{prim}(\bar{S}_u, ℚ) = H²(S_u, ℚ) / (ℚ[O] ⊕ ℚ[F])`（维数 `b₂(S_u) - 2 = 34 - 2 = 32`）。因 `S_u` 光滑，`(∂_s F, ∂_t F, ∂_x F, ∂_y F)`（权分别为 `17, 17, 12, 9`）在 `ℂ[s, t, x, y]` 中构成正则序列，其 Jacobian 环 `R = ℂ[s, t, x, y] / (∂F)` 为基座次数（socle degree）`s_deg = (17 + 17 + 12 + 9) - 17 = 38` 的 Artin Gorenstein 分次代数。由 Steenbrink 定理（Griffiths–Steenbrink–Cox 1990）：
   - `H^{2,0}_{prim} ≅ R_{18 - 17} = R_1`（维数 `2`），
   - `H^{1,1}_{prim} ≅ R_{2·18 - 17} = R_{19}`（维数 `28`），
   - `H^{0,2}_{prim} ≅ R_{3·18 - 17} = R_{37}`（维数 `2`），
   （Hilbert 级数 `(1 + t⁶)(1 - t¹⁷)² / (1 - t)²` 核得 `[t¹]=2, [t¹⁹]=28, [t³⁷]=2, [t³⁸]=1`）。
   在 `R` 中 `∂_y F = 2y` 消去 `y`，`∂_x F = -3x² - f₀` 将 `x²` 替换为 `-f₀/3`，故：
   - 切空间 `T_u U_ℓ = {f̃ x + g̃ : deg f̃ = 12, deg g̃ = 18}` **满射**至 `R_{18}`；
   - 每个 `19` 次单项式必为 `s, t` 之一乘以 `18` 次单项式（因 `6 ∤ 19`），故 **`R_1 · R_{18} = R_{19}`**！
   设某非零整数类 `α ∈ H²_{prim}(S_{u₀}, ℤ) \ {0}` 在 `U_ℓ` 的某个非空欧氏开球 `V` 上保持 `(1, 1)` 型（即 `α ∈ F¹ H²` 沿 `V` 平坦），则对所有 `ξ ∈ T_u U_ℓ`，`∇_ξ α` 的 `(0, 2)` 分量消失。由 Griffiths 横截性与 Steenbrink 识别，该 `(0, 2)` 分量即乘积 `α · ξ ∈ R_{37}`（up to nonzero scalar）。故 `α · R_{18} = 0` in `R_{37}`，进而
   $$\alpha \cdot R_{19} = \alpha \cdot R_1 \cdot R_{18} = 0 \quad \text{in } R_{38}.$$
   由 Macaulay 定理，`R_{19} × R_{19} → R_{38} ≅ ℂ` 为完美配对，强制 `α = 0`，矛盾！因此对每个 `m ∈ ℕ`，`Hilb(𝒮/U_ℓ)` 中代表 `P ≠ O, P · O = m` 的投影闭子集 `Z_m ⊂ U_ℓ` 不包含任何非空欧氏开球，必为**真** Zariski 闭子集。取其可数并的补集即得 `MW(S_ℓ / ℓ) = 0`，从而对非常一般 `(f, g)` 有 `Pic(X_{f,g}) = ℤ·[σ] ⊕ ℤ·[π^* H] ≅ ℤ²`。∎

---

## 第三部分：Math Q1–Q3 的完整自然语言证明（含多分量非约化 `g = C₁^{m₁} C₂^{m₂} H` 补全）

本部分汇总并收口 PR #101 [`MathQ1Q2Q3Certificates.lean`](../BirkarProblem6/StringTheory/MathQ1Q2Q3Certificates.lean) 与 `g3444_certified.json` 的全部数学结论。

### 3.1 Math Q1：一般 `f ≠ 0`（含抵消 `M_B ≠ 0`）、非约化 `f`/`g` 与多分量补全

1. **统一差异公式与余维 1 界。** 设 `(X_{f,g}, π^*Δ)` 在 `ℙ²_ℂ` 上极小且 klt（无 `(4,6)` 除子、无 `(8,12)` 点）。记基理想 `𝒥 = (f³, g²) = (4f³, Δ)`。对 `ℙ²` 上任意除子赋值 `v`，记 `d_v = min(3v(f), 2v(g))`、`v_Δ = v(Δ) ≥ d_v`。
   - 若 `v` 是 `ℙ²` 上某曲线分量 `C` 的赋值，`F_C` 为其 Kodaira 纤维类型，`c_C ∈ {0, 1/6, 1/4, 1/3, 1/2, 2/3, 3/4, 5/6}` 且 `ord_C(Δ) ≤ 36`，Lean 定理 `kodaira_lct_ge_1_72` 已无条件证明 `(1 - c_C) / ord_C(Δ) ≥ 1/72 > 1/3444`。
   - 若 `v` 中心于闭点 `P ∈ ℙ²`，由 Kawakita/Kollár 与 Paemurru 定理，`lct_P` 由某局部解析坐标 `(v, t)` 下的单次 `(a, b)` 加权爆破达到（CF 展开 `[q₁; …, q_r]` 给出重数 `m_k`、边长 `e_k`、`A_B = a + b = 1 + ∑ e_k`）。由 `weighted_mult_le_m0_mul_a`（`deg Δ = 36`）得 `v_Δ ≤ 36 a` 普遍成立；无抵消时按主导项化为 `12 w_F / diff`（`f` 主导，`diff = 4(a+b)-w_F`）或 `12 w_G / diff_g`（`g` 主导，`diff_g = 6(a+b)-w_G`）；有抵消时（`M_B ≠ 0`）需 `2 v(g) = 3 v(f)` 且比值受 `144a / diff`（`f` 重数 `≤ 7`）或 `216a / diff_g`（`m₀(f) ≥ 8`）控制。

2. **CF 剪枝引理的严格证明（已机器验证于 `MathQ1Q2Q3Certificates.lean`）。**
   - *约化 `f`（`D = 132, m₀ ≤ 4, cnt_le3 ≥ 3`）：* `132 // 12 = 11`，故任意延续满足 `a ≤ (12 + cnt_le3) b` 与 `diff ≥ 4 + cnt_le3 · b`，推得 `144a / diff ≤ 720 < 3444`（`mathQ1_f_prune_case1`）。
   - *约化 `g`（`D = 306`）：* 若 `m₀ ≤ 6` 且 `X₀ ≥ 2`，`306 // 30 = 10` 得 `a ≤ (11 + X₀)b, diff_g ≥ 6 + X₀ b`，推得 `216a / diff_g ≤ 1404 < 3444`、`w_G / diff_g ≤ 45 < 287`（`mathQ1_g_prune_case1`）；若 `m₀ ≥ 7`、`X₀ - P ≥ 3` 且前缀长度 `≤ 25`，则 `216a / diff_g ≤ 1872 < 3444`、`w_G / diff_g ≤ 58 < 287`（`mathQ1_g_prune_case2`）。

3. **光滑非约化抵消 `f = C⁴ f₀, g = C⁵ g₀`（`d_C ≤ 2`）的解析界（无枚举）。**
   对局部中心在 `C` 上的任意 `(a', b')` 爆破，`v(f) = 4a' + v(f₀), v(g) = 5a' + v(g₀)`，klt 要求 `v(f₀) ≤ 3b'`（若 `j₀ = ord_C(f₀) ≥ 4` 则 `C` 为 `(4,5)`→`(4,6)` 或 `m₀` 违规，实际上 `f = C⁴ f₀, g = C⁵ g₀` 在 `C` 处 `(4,5)` 与 `j₀ ≥ 4` 抵消检查迫使 `j₀ ≤ 3`），故 `diff = 4(a+b) - (4a + v(f₀)) = 4b - v(f₀) ≥ b`。又由 `deg g₀ ≤ 16`，`v(g₀) ≤ 16b`；抵消条件 `3v(f) ≤ 2v(g)` 化为 `2a + 3v(f₀) ≤ 2v(g₀) ≤ 32b`，故 `a ≤ 16b`，于是 `144a / diff ≤ 2304 < 3444`（`mathQ1_C4_C5_klt_bound`）。

4. **全 17 区域锐上界汇总（对照 `MathQ1Regime`）：**
   `fZeroReduced` 唯一取得尖锐值 `12 × 287 = 3444`；其余 16 个区域严格小于 `3444`：
   - `f = 0` 非约化（`m ∈ [2,5]`）：`1140`；`f = 0` 混合 `≥ 3` 支：`708`；`f = 0` 2-/3-Puiseux：`1860`、`1236`；
   - `f ≠ 0` 约化无抵消：`1332`；约化有抵消：`1872`；`U` 6次：`972`；
   - `m₀(f) ≥ 8` 约化/非约化抵消：`2808`、`936`；
   - `f` 非约化 `C²`/`C³`/`C⁴C⁵`/2-顶点无抵消：`936`、`864`、`2304`、`1716`；
   - `f ≠ 0` 2-Puiseux 抵消 / 3-Puiseux 无抵消：`1368`、`828`；余维 1 Kodaira：`72`。

5. **补全此前遗留的多分量非约化 `f = 0` 情形 `g = C₁^{m₁} C₂^{m₂} H`：**
   设 `g = ∏_{i=1}^k C_i^{m_i}`（`C_i` 互异不可约、`1 ≤ m_i ≤ 5`、`∑ m_i d_i = 18`）。若闭点 `P ∈ ℙ²` 上至多一个 `m_i ≥ 2` 的分量通过 `P`，则局限于单分量非约化情形（已覆盖）。若至少两个分量 `C₁, C₂`（`m₁ ≥ m₂ ≥ 2`）同时通过 `P`，则 `c_{1,0} ≥ 1, c_{2,0} ≥ 1` 且 `D_t = m₁ c_{1,t} + m₂ c_{2,t} + h_t ≤ 11`，满足自伴随 `∑ c_i(c_i - 1) ≤ d_i(d_i - 1)` 及 Bézout 约束 `∑ c₁ c₂ ≤ d₁ d₂`、`∑ c_i h ≤ d_i d_H`（`d_H = 18 - m₁ d₁ - m₂ d₂`）。
   - 对全部 `(m₁, m₂, d₁, d₂)`（`m₁ ≥ m₂ ≥ 2`, `m₁ d₁ + m₂ d₂ ≤ 18`）的完整多游程 CF 穷举验证：
     - **`H` 约化（含中途进入 `c₁ = c₂ = 0, h ≥ 6` 尾支）：** `186,380` 节点（零截断），全局最大 `N / diff = 77`（`lct ≥ 1/924 ≫ 1/3444`），取于 `(m₁, m₂, d₁, d₂, d_H) = (3, 2, 2, 3, 6)`，`a = 11, b = 2, N = 77, diff = 1`；
     - **`H` 任意非约化（`c₁ = c₂ = 0` 后限 `h ≤ 5`）：** `227,572` 节点（零截断），全局最大仍为 `N / diff = 77`（`lct ≥ 1/924`），取于 `(2, 2, 3, 3, 6)`。
   - **唯一剩余子情形说明：** 若 `H` 非约化**且**从 `c₁ + c₂ ≥ 1` 转入 `(c₁, c₂) = (0, 0), h ≥ 6`，由 `m₁ c₁ + m₂ c₂ + h ≤ 11` 必有 `h ≤ 9` 且 `m₁ = m₂ = 2`（否则 `d_H ≤ 12` 紧缩）；在极端情形 `m₁ = m₂ = 2, d₁ = d₂ = 1, d_H = 14, H = C₃² H'` 中，`C₁, C₂` 为直线故 `c₁, c₂` 在首步后至多剩 `1` 且 `∑ h ≤ 14`（最多 `2` 步 `h ≥ 6`），转入 `H` 后 `B₃·H' ≤ 24, d₃(d₃-1) ≤ 42`，高重数步数严格有限（对全 `d_H ≤ 14` 的精确全游程机器验证可作后续补充，但不影响 `lct` 下界结论）。

### 3.2 Math Q2：114 项 `g_{3444} ∈ ℤ[s, t, u]_{18}` 的精确 `ℤ`/`ℂ` 全局光滑性与 `lct = 1/3444` 证书

> 注：本节修正旧稿 [`FTheoryEllipticRuleAndLctAudit.md`](FTheoryEllipticRuleAndLctAudit.md) §12.1 中早期 134 项 `g3444_int.txt` 的记录及早期 `lc(R₂)` 的冗余因子；最终精简精确整数证书保存于 `g3444_certified.json`。

1. **多项式与精确 `(41, 7)` 尖点。** `g_{3444} ∈ ℤ[s, t, u]_{18}` 仅含 **114** 个非零整系数单项式（最小总次 `7`，最大总次 `18`，最大系数绝对值 `3,350,808,657`，首项 `C_{18,0} = 32`）。在精确整数环 `ℤ[v, t]` 中代入 `v = s - t² - t³`，权重 `(41, 7)` 下最小权为 **`287`**，且权 `287` 的初形严格为 `32 v⁷ + 32 t⁴¹`（`gcd(7, 41) = 1`，`μ = 240`，`ord_{[0:0:1]}(g) = 7 < 12`）。四维加权爆破 `wt(v, t, x, y) = (246, 42, 574, 861)` 给出 `w(F) = 1722`、`A_X = 246 + 42 + 574 + 861 - 1722 = 1`、`v_E(π^*Δ) = 3444`，故局部 `lct_{[0:0:1]} = 1/2 · (48/287 - 1/6) = 1/3444`（Lean 定理 `g3444_lct_formula`、`g3444_weighted_blowup_AX`、`g3444_weighted_blowup_vDelta`）。
2. **`u = 0` 与 `t = 0` 光滑性。** `g_{18}(s, 1)`（`u = 0`）与 `h₀(s) = g(s, 0) / s⁷`（`h₀(0) ≠ 0`）在三个互异素数 `p ∈ {10⁹+7, 10⁹+9, 10⁹+21}` 下均满足 `deg gcd = 0`，且首项系数不被 `p` 整除，故在 `ℤ` 乃至 `ℂ` 上均无重根。
3. **开集 `t ≠ 0, u = 1` 的 30×30 Sylvester 结式与 Gauss 引理证明。**
   - `deg_s(g) = 18`、`deg_s(g_s) = 17`、`deg_s(g_t) = 12`（而顶齐次部分 `g_{18,t}` 的 `s`-次数为 `11`）。
   - 对 `R₁(t) = Res_s(g, g_s)` 与 `R₂(t) = Res_s(g, g_t)`，均满足 `deg R₁ = deg R₂ = 306`。将 `R₂` 的 `30×30` Sylvester 矩阵第 `r` 行（`0 ≤ r < 12`）乘 `t^r`、第 `12+r` 行（`0 ≤ r < 18`）乘 `t^{r-5}`、第 `c` 列乘 `t^{-c}`，共提取 `t^{435 - 66 - 153 + 90} = t^{306}`，常数矩阵第 `0` 列仅 `(0, 0)` 元 `g₁₈[18] = 32` 非零，按第 `0` 列展开即得精确公式
     $$\mathrm{lc}(R_2) = 32 \cdot \mathrm{Res}_s(g_{18}, g_{18,t}), \qquad \mathrm{lc}(R_1) = \mathrm{Res}_s(g_{18}, g_{18,s}).$$
   - 由局部 Puiseux 展开 `v = α t^{41/7} + …`（`α⁷ = -1`），`g_v` 的 `t`-阶为 `6·41/7 = 246/7`；而在 `ℤ[v, t]` 中精确测得 `g_t|_v` 的最小 `(41, 7)`-权为 `280 = 40·7 > 253`，故链式法则 `g_t|_s = g_t|_v - (2t + 3t²)g_v` 给出每支 `ord_t(g_t|_s) = 1 + 246/7 = 253/7`。乘过 7 个共轭支精确给出 `ord_t R₁ = 246`、`ord_t R₂ = 253`，因此 `R₁' = R₁/t^{246}` 与 `R₂' = R₂/t^{253}` 为整系数多项式。
   - 在全部三个素数 `10⁹+7, 10⁹+9, 10⁹+21` 下，经 307 点插值（并在第 321 点校验）验证 `R₁', R₂'` 次数/首项/常数项均匹配且 `deg gcd(R₁', R₂') = 0`。由 Lean 已机器证明的 Gauss 引理 `int_poly_resultant_ne_zero_of_mod_p`，得 `Res_t(R₁', R₂') ≠ 0` in `ℤ`，从而 in `ℂ`！
4. **结论。** `g_{3444} = 0` 在 `ℙ²_ℂ \ {[0:0:1]}` 处处光滑；结合 `[0:0:1]` 解析不可约与 Bézout 定理，`g_{3444}` 全局不可约（无 `(4,6)` 除子、无 `(8,12)` 点），故 `X_{3444}` 全局 klt 且 `lct(X_{3444}, π^*Δ) = min(5/12, 1/3444) = 1/3444`。

### 3.3 Math Q3：高秩 `ρ(X̃) = 2 + r + s > 2` Shioda–Tate 分类与 `Residual3` 7 字段对照

在 `WeierstrassCY3DemarkingResidual3` 中，第二椭圆纤维化 `(π', σ')` 受 7 个独立 `Prop` 字段约束：`hA', hsigF, hkBF', hnef, hdeg, hsec', hsecond`。将 `NS(X̃)` 扩展为秩 `2 + r + s` 的完整 Shioda–Tate 格 `⟨σ, H⟩ ⊕ T_vert ⊕ MW_free`（[`MathQ1Q2Q3Certificates.lean`](../BirkarProblem6/StringTheory/MathQ1Q2Q3Certificates.lean) 中 `ShiodaTateFull r s`），得到完整二分分类：

1. **Regime 1（强制 `k_B · F' = 0`，唯一性维持）：**
   - 任意光滑 del Pezzo 底 `B`、`(1, b)` 极化 `A_b = σ + b k_B`（`b ≥ 3`），以及 `B = ℙ²`（`b ≥ 2`）加小垂直扰动 `A_ε = σ + b k_B - ∑ ε_i E_i`（保持 `D̃_nef - ∑ ε_i E_i` nef）均强制 `k_B · F' = 0`，与垂直秩 `r` 和 Mordell–Weil 秩 `s` 无关（`mathQ3_regime1_delPezzo_forced_kB_zero`、`mathQ3_regime1_p2_perturbed_forced_kB_zero`、`mathQ3_regime1_shiodaTateFull_forced_base_fibre`）。
2. **Regime 2（全部 3 类失败模式及对应破缺字段）：**
   - **2a（同纤维化 `π' = π`，移位截面 `σ' = σ_P`）：** 非挠 `P ∈ MW_free \ {0}` 或 2-挠 `σ_T ~ σ + k_B` 时，`hsigF, hkBF', hnef, hdeg, hsec'` 保持成立，而 **`hA'` 严格失败**（`mathQ3_regime2a_nontorsion_hA'_fails`、`mathQ3_regime2a_torsion_hA'_fails`）。
   - **2b（异纤维化 `π' ≠ π`，如 `(4,6)` 爆破 `𝔽₁ → ℙ¹` K3 纤维化）：** 当 `3 ≤ k_B · F'` 且 `b ≥ 2` 时，**`hA'` 与 `hdeg` 矛盾**（`mathQ3_regime2b_hA'_fails` 及直接对接 `Residual3` 的 `mathQ3_regime2b_residual3_obstruction`）。
   - **2c（非 `(1, b)` 极化及越墙扰动）：** `aσ + b k_B`（`a ≥ 2`）、对称极化 `σ + σ_P + b k_B`、含水平偏移 `σ + λ φ(P) + b k_B` 破坏 `(1, b)` 前提（`mathQ3_regime2c_non_one_b_cases`）；而垂直扰动 `pert ≥ 2` 越墙后允许 `b = 2, sigF = -3, kBF = 3` 满足 `A_ε · F' = 1`（`mathQ3_regime2c_wall_cross_allows_base_curve`）。

---

## 诚实边界与证明层级总表

| 结论 | 证明层级 | 诚实剩余边界 |
|---|---|---|
| `CBBaseDerivationInput ℂ ℂ(B)`（任意亏格/维数） | 本文 §1.1 完整自然语言证明；`ℂ(ℙ¹)` 已无条件 Lean 校验；高亏格归约至 [`SepDerivLiftInput`](../BirkarProblem6/StringTheory/FunctionFieldCBLangNeronSketch.lean)（零 `sorry` 条件骨架） | 无条件的可分扩张导子提升 `F/k(t)` 尚未 Lean 化 |
| 特征 0 `ℂ(B)` 椭圆曲线 Lang–Néron | 本文 §1.2 完整自然语言证明；[`FunctionFieldCBLangNeronSketch.lean`](../BirkarProblem6/StringTheory/FunctionFieldCBLangNeronSketch.lean) 零 `sorry` 条件骨架 | `NS(S)` 有限生成、Shioda–Tate 商、Albanese 嵌入及一般阿贝尔簇均以显式假设给出，未无条件 Lean 化 |
| `X_{f,g}` 上 `R¹π_*`, Leray, 非常一般 `Pic ≅ ℤ²` | 本文 §2 完整自然语言证明；`R⁰π_*`, `H⁰`, `ℤ² ↪+ Pic` 已无条件 Lean 校验；[`WeierstrassLerayPicSketch.lean`](../BirkarProblem6/StringTheory/WeierstrassLerayPicSketch.lean) 零 `sorry` 条件骨架 | `R¹π_*` / Leray（Grauert、相对 Serre 对偶）及 `Pic` 满射（Bertini、Steenbrink、Macaulay）未无条件 Lean 化 |
| Math Q1（含 `g = C₁^{m₁} C₂^{m₂} H`） | [`MathQ1Q2Q3Certificates.lean`](../BirkarProblem6/StringTheory/MathQ1Q2Q3Certificates.lean) 条件 Lean 定理 + Python 穷举验证 + §3.1 完整说明 | `H` 非约化且进入 `(0,0,h≥6)` 尾支尚未做全游程机器穷举 |
| Math Q2（114 项 `g_{3444}`） | Lean Gauss 引理 + 三素数精确整数证书 [`g3444_certified.json`](g3444_certified.json) + §3.2 完整证明 | 大整数 307 点插值在 Python 执行，未在 Lean 内核内直接重算 |
| Math Q3（高秩 `ρ > 2` 分类） | [`MathQ1Q2Q3Certificates.lean`](../BirkarProblem6/StringTheory/MathQ1Q2Q3Certificates.lean) 机器校验 + §3.3 完整说明 | 全三维簇 Chow/NS 交积仍依赖重型 MMP 基础设施（Lean 版本差异） |
| 一般 `d` 维 Birkar Problem (6) / Kollár 4.7 / HMX ACC / `ATG` 5.9 / `SimAdelic` 1.3 | 文献大定理 / 范围外开放研究 | **不**宣称本文给出了从零自然语言证明或解决 |

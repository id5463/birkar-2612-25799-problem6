# 06 — `X_{f,g}` 的 Hodge 菱形（自然语言证明 / 草图，非 Lean）

> 条目：`id5463/birkar-2612-25799-problem6`，Tier-4 未做清单中的「Wall 契约的 Hodge 菱形」
> （见 `I:\birkar-local\docs\FutureWork.md` 与 `I:\birkar-paper-draft\paper30b\sync-notes.md:269,332`、
> `paper30b\sec7.tex:92`：三处都明写「没有 / 未做 Hodge 菱形」）。
>
> 本文件用**自然语言 + LaTeX**给出结论与推导，并逐条标注其证据等级：
> **[R]** = 由本仓已证 Lean 陈述直接读出（给文件名与声明名）；
> **[D]** = 本文由 [R] 推导（含手算验证，可逐行复核）；
> **[H]** = 依赖本仓 / Mathlib 均未形式化的经典几何或 Hodge 理论（诚实假设，非「已证」）；
> **[G]** = 猜测 / 启发式，未获支持。
>
> 读入来源：`I:\birkar-local`（`BirkarProblem6/StringTheory/`、`docs/FutureWork.md`）、
> `I:\birkar-paper-draft\paper30b\`。**未**改任何 Lean 文件，**未**运行 `lake`/`lean`，
> 未访问网络（上游形态只据本仓 docstring 的转述）。

---

## 0. 一句话结论

对 `H⁰(ℙ²,O(12)) ⊕ H⁰(ℙ²,O(18))` 中的**一般** `(f,g)`（即 Weierstrass 三重态射模型
`X_{f,g} → B = ℙ²` 本身光滑的那一非空 Zariski 开集 `U` 上），`X_{f,g}` 是光滑 Calabi–Yau
三重态射，其 Hodge 菱形为

```
            1
         0     0
       0    2     0
    1   272   272   1
       0    2     0
         0     0
            1
```

即 `h^{0,0}=h^{3,3}=h^{3,0}=h^{0,3}=1`、`h^{1,0}=h^{0,1}=h^{2,0}=h^{0,2}=0`（这一圈是
**由 [R]+[D] 严格算出**）、`h^{1,1}=h^{2,2}=2`、`h^{2,1}=h^{1,2}=272`（这两组依赖 [H] 的
生成性/形变不变性论证），并有

* `χ(𝒪_X) = 1 − 0 + 0 − 1 = 0`（[D]，且与 `weierstrassCY3EulerChi k 0 0 = 0` [R] 一致）；
* `e(X) = 2(h^{1,1} − h^{2,1}) = 2(2 − 272) = −540`（[D]+[H]，由逐层 Kodaira 纤维求和算出）；
* `b₂ = 2`，`b₃ = 1 + 272 + 272 + 1 = 546`；
* `χ_top` 的两条独立路线（逐层纤维求和 `−540` ↔ 模空间计数 `272`）**交叉吻合**，这是本文的关键自检。

同时本文修正了两处容易出错的直觉（均由 [D] 严格排除，见 §3.3、§3.6）：
`H = π^*𝒪(1)` 时 `χ(𝒪_X(bH)) = 3b` 是**线性**而非二次——这正是 `R¹π_*𝒪_X = 𝒪(−3)` 的指纹，
**不是**符号错误；而「光滑纤维 `e = 0` ⇒ `e(X) = e(ℙ²)·0 = 0`」是**错的**，退化的奇异纤维
贡献 `−540 ≠ 0`，故 `h^{1,1} ≠ h^{2,1}`。

---

## 1. 精确陈述：一个「`X_{f,g}` 的 Hodge 菱形」形式化到底该说什么

### 1.1 数据

`k` 为特征 `0`（实际取 `ℂ` 做 Hodge 理论）的代数闭域，
`f ∈ H⁰(ℙ², 𝒪(12))`，`g ∈ H⁰(ℙ², 𝒪(18))`（即 `deg f = 12`，`deg g = 18`，
`Δ = 4f³ + 27g² ∈ H⁰(ℙ², 𝒪(36))`）。令

* `X_{f,g} = weierstrassCY3 k hf hg`（本仓九图卡粘贴模型，`StringTheory/WeierstrassSchemeDemarkingModel.lean`），
  `π = weierstrassPiP2 : X_{f,g} → ℙ²_k`，零截面 `σ = weierstrassSigmaP2 : ℙ²_k → X_{f,g}`；
* `σ ∈ Pic(X)`、`H := π^*𝒪_{ℙ²}(1) ∈ Pic(X)`；
* **CY 条件**：`ω_{X_{f,g}} ≅ 𝒪_{X_{f,g}}`（即 `K_X = 0`）。

### 1.2 上游已有陈述的形态（据本仓转述，可作形式化模板）

本仓 `StringTheory/WallCY3Intersection.lean:13,29–30,81–83` 记录了上游
`google-deepmind/formal-papers`（`PaperLib v4.37.0`，Lean `v4.37.0`，commit `829bf655…`）
文件 `PaperLib/AlgebraicGeometry/CalabiYau/Quintic/HodgeWall.lean`
（`namespace AlgebraicGeometry`，import `TauCeti.Geometry.Hodge.Dimension`）中已有的形态：

* `IsWallCalabiYauIntersection C c2 := (∀ x y z, C x y z = C y x z ∧ C x y z = C x z y) ∧ (∀ x y, 2 ∣ (C x x y − C x y y)) ∧ (∀ x, 12 ∣ (2·C x x x + c2 x))`；
* `calabiYauCubicForm C x = C x x x`；
* `calabiYauRiemannRochEuler C c2 x = (2·(C x x x : ℚ) + (c2 x : ℚ)) / 12`；
* 以及（本仓明写「**未**重述」的那一层）`calabiYauThreefoldHodgeDiamond`、`quinticHodgeDiamond`、
  `mirrorQuinticHodgeDiamond`、Betti 数、`χ_𝒪 = 0`、`e = 2(h¹¹ − h²¹)`、镜像交换。

即：上游把「Hodge 菱形」当作**抽象 Hodge 数元组 + 三个结构性恒等式**来陈述：
`h^{p,q} = h^{q,p}`（复共轭）、`h^{p,q} = h^{n−p,n−q}`（Serre/霍奇星）、
`χ_𝒪 = Σ_q (−1)^q h^{0,q} = 0`、`e = Σ_{p,q}(−1)^{p+q} h^{p,q} = 2(h¹¹ − h²¹)`。
注意：`TauCeti.Geometry.Hodge.Dimension` 未在本仓 vendor，且其 Lean 钉子 `v4.37.0`
与本仓 `v4.34.1` 不兼容，故无法直接 import。

### 1.3 建议的形式化陈述（英文精确版）

> **Definition (Weierstrass CY3 Hodge diamond).**
> Let `k` be a field of characteristic `0` admitting an embedding `k ↪ ℂ` (for the Hodge-theoretic
> layer), and let `f ∈ H⁰(ℙ²,𝒪(12))`, `g ∈ H⁰(ℙ²,𝒪(18))`. Assume `X_{f,g}` is smooth over `k`
> and `ω_{X_{f,g}} ≅ 𝒪_{X_{f,g}}`. Define
> `weierstrassHodgeDiamond k f g : ℕ × ℕ → ℕ` to be the table of `h^{p,q}` of `X_{f,g}`.
>
> **Statement (T4-Hodge).** There is a nonempty Zariski open `U ⊆ H⁰(𝒪(12)) ⊕ H⁰(𝒪(18))`
> (explicitly: `X_{f,g}` smooth) on which `weierstrassHodgeDiamond` is constant, and for
> `(f,g) ∈ U`:
> `h^{0,0} = h^{3,3} = h^{3,0} = h^{0,3} = 1`,
> `h^{1,0} = h^{0,1} = h^{2,0} = h^{0,2} = h^{3,1} = h^{1,3} = h^{3,2} = h^{2,3} = 0`,
> `h^{1,1} = h^{2,2} = 2`, `h^{2,1} = h^{1,2} = 272`.
> Consequently `χ(𝒪_{X_{f,g}}) = 0` and `e(X_{f,g}) = −540 = 2(h^{1,1} − h^{2,1})`.
>
> **Smooth-locus caveat.** `h^{p,q}` 只在 `U`（`X_{f,g}` 光滑）上定义良好且局部常值；
> 在 `U` 之外 `X_{f,g}` 沿 `Δ` 的「非尖点」奇点处是**奇异**三维体，需预解 `ρ: Y → X_{f,g}`
> 才得到光滑 CY3，`Y` 的 Hodge 数（尤其 `h^{1,1}`）可以更大（可约纤维的纤维类）：

must be part of the statement, not a footnote — 因为 `Δ` 的结点（`I₂`）与 `X_{f,g}` 的奇点集
是同一个集合（见 §3.7 的雅可比计算）。

---

## 2. 本仓有 / 无（逐条，附声明名与 PR 号）

### 2.1 有（可直接当定理用）

| 内容 | 文件 : 声明（PR） |
|---|---|
| `2·χ(X, aσ+bH) = 3a³ − 3a²b + ab² − a + 6b`（`∀ a b : ℤ`） | `WeierstrassSnapperNS.lean:471` `weierstrassCY3EulerChi_eq_poly`（#94） |
| `χ` 的**定义**即为「R⁰ 诸分支减 R¹」：`a=0` 时 `χ(𝒪(b)) − χ(𝒪(b−3))`，`a≥1` 时 `χ(𝒪(b)) + Σ_{j=2}^{a} χ(𝒪(b−3j))` | 同上 `:413–431` `weierstrassR0EulerChi`、`weierstrassCY3EulerChiNonneg`、`weierstrassCY3EulerChi` |
| `2χ(ℙ²_k, 𝒪(m)) = (m+2)(m+1)`（`∀ m : ℤ`） | 同上 `p2_eulerChar_twisting_int`；`p2_eulerChar_twisting_nat`（#94） |
| 三重交：`σ³ = 9`，`σ²·H = −3`，`σ·H² = 1`，`H³ = 0` | 同上 `weierstrassSnapperTriple`、`snapperTriple`（#94） |
| HRR 校验：`12·χ(X,D) = 2·D³ + c₂·D`，`c₂ = −6a + 36b` | 同上 `weierstrass_hrr_check`、`weierstrassSecondChern_apply`（#94） |
| `χ(X,−D) = −χ(X,D)`（Serre duality 一致） | 同上 `weierstrassCY3EulerChi_neg` |
| Wall 契约成立：`IsWallCalabiYauIntersection weierstrassTripleForm weierstrassSecondChern`；`calabiYauRiemannRochEuler = weierstrassCY3EulerChi` | `WallCY3Intersection.lean:355,375`（#108） |
| `σ^*𝒪_X(dσ + nH) = 𝒪(n − 3d)` | `WeierstrassLineBundles.lean` `weierstrassSigmaP2_pullback_picHom`（#97） |
| `h⁰(X, 𝒪_X(rσ)) = 1`；`Pic(X) ← ℤσ ⊕ ℤH` 单射 | `WeierstrassPushforwardIso.lean` `weierstrassH0_eq_one`、`weierstrassPicHom_injective`（#98） |
| 分次推前 `π_*𝒪_X(Dσ) = 𝒪_B ⊕ ⨁_{j=2}^{D} L^{−j}`（`L = 𝒪(3)`）作为**输入**；`H⁰(ℙ²,𝒪(−3j)) = 0`（`j ≥ 2`）；`h⁰(ℙ², π_*𝒪_X(Dσ)) = 1`；`H⁰` 加性 | `WeierstrassSigmaH0Sheaf.lean:11,20–46` `weierstrassPushSummand`、`weierstrassPushSheaf_twist_subsingleton`、`weierstrassPushSheafH0_eq_one` |
| 九图卡模型、`π = weierstrassPiP2`、`σ = weierstrassSigmaP2` | `WeierstrassSchemeDemarkingModel.lean` |
| 十类 Kodaira 纤维的框架 | `Rules/WeierstrassKodairaStrata.lean`（#112）、`StringTheory/WeierstrassNumericalAlignment.lean:310–520` |

### 2.2 无（本仓/上游都没有，或只有 docstring 断言）

1. **`R⁰π_*𝒪_X(aσ+bH) = 𝒪(b) ⊕ ⨁_{j=2}^{a} 𝒪(b−3j)` 与 `R¹π_*𝒪_X = 𝒪(−3)`：只有 docstring 断言，
   无定理。** 出处：`WeierstrassSnapperNS.lean:43`（「`R⁰π_*𝒪_X(aσ+bH) = …`（and `R¹π_*𝒪_X = 𝒪(-3)`
   for `a=0`）」）、`:75`（明写该项属 T2-a 缺口）、`:412`（`weierstrassR0EulerChi` 的 docstring 直接按
   该分解写定义）。
2. **全局推前分解本身未证**：`WeierstrassRelativeStructure.lean:100–111` 明写
   `π_*𝒪(1) ≅ 𝒪 ⊕ L^{−2} ⊕ L^{−3}` 未证，需相对 `Proj` 与分次比较。
3. **Leray 谱序列未构造**：`WeierstrassSnapperNS.lean:73–76` 明写「`CategoryTheory.Sheaf.H` 在
   `weierstrassCY3 k hf hg` 自身上的 Leray 计算未构造」；`paper30b/sync-notes.md:332` 把
   「`R¹π_*`／`q>0` 的 `H^q`／Leray」列为仍未做。
4. **没有任何 Hodge 数**：`WallCY3Intersection.lean:81–83` 明写
   「**No Hodge diamond.** The upstream `calabiYauThreefoldHodgeDiamond`, `quinticHodgeDiamond`,
   `mirrorQuinticHodgeDiamond`, Betti numbers, `χ_𝒪 = 0`, `e = 2(h11 - h21)`, and mirror exchange
   are **not** re-stated: our `X_{f,g}` has no formalized Hodge numbers here, and no `h^{p,q}` …」；
   `paper30b/sec7.tex:92` 明写「**没有**证任何 Hodge 菱形（Hodge 数是不同层的对象）」。
5. **`X_{f,g}` 光滑性、`ω_X ≅ 𝒪_X`、`c₃(X) = e(X)`、Hodge 分解 / Kähler 恒等式、`e = 2(h¹¹−h²¹)`
   全部无**（Mathlib `d13f23b7` 无 Hodge 理论；`Ports/Kodaira.lean:57`、`Ports/Adjunction.lean:74`
   亦明写需要复 Hodge 理论）。
6. **`Pic(X) →+ ℤ²` 的满射无**（有单射），故 `h^{1,1} ≥ 2` 可读，`h^{1,1} = 2` 不可读。

---

## 3. 计算（本文核心）

### 3.1 先把 `H` 钉住：`H = π^*𝒪_{ℙ²}(1)`

**[D]** 四个交数全部自洽于 `H = π^*h`（`h = c₁𝒪_{ℙ²}(1)`）、`N := σ^*𝒪_X(σ)`：
`H³ = 0`（`π^*` 自二维曲面）；`σ·H² = π_*(σ·π^*h²) = (π_*σ)·h² = 1·1 = 1`
（截面与每条纤维交于 1 点，∎）；而由 `weierstrassSigmaP2_pullback_picHom` [R]
（`d=1, n=0`）得 `N = σ^*𝒪_X(σ) = 𝒪_{ℙ²}(−3)`，于是用投影公式

* `σ² = σ_*(c₁ N)`（`σ` 是光滑 Cartier 因子，`σ^*𝒪_X(σ) = N`），
* `σ³ = ∫_X σ_*(c₁N)·c₁𝒪_X(σ) = ∫_σ c₁N·σ^*c₁𝒪_X(σ) = ∫_{ℙ²}(−3h)(−3h) = 9` ✔
* `σ²·H = ∫_X σ_*(c₁N)·π^*h = ∫_σ c₁N·h = ∫_{ℙ²}(−3h)(h) = −3` ✔

四个数与 `weierstrassSnapperTriple` [R]（`9, −3, 1, 0`）**逐一吻合**。这是一次真正的独立交叉核对：
`σ³, σ²H` 由 #97 的拉回公式重新导出，而非取用 #94 的表格。

### 3.2 分次推前 ⇒ `χ` 多项式（含手算一般性验证）

**[D] 命题 3.2.1.** 若
`R⁰π_*𝒪_X(aσ+bH) = 𝒪(b) ⊕ ⨁_{j=2}^{a} 𝒪(b−3j)`（`a ≥ 1`），
`R⁰π_*𝒪_X(bH) = 𝒪(b)`，`R¹π_*𝒪_X = 𝒪(−3)`，且 `R^q = 0`（`q ≥ 2`，因 `π` 相对维数 `1`），
则 Leray 退化给出

```
χ(X, aσ+bH) = χ(ℙ²,𝒪(b)) + Σ_{j=2}^{a} χ(ℙ²,𝒪(b−3j))        (a ≥ 1)
χ(X, bH)    = χ(ℙ²,𝒪(b)) − χ(ℙ²,𝒪(b−3))                      (a = 0)
```

这**逐字**就是 `weierstrassCY3EulerChi` 的定义 [R]。再用
`2χ(ℙ²,𝒪(m)) = (m+2)(m+1)` [R] 手算（`a ≥ 1`，记 `u_j = b−3j`，`Σj = a(a+1)/2 − 1`，
`Σj² = a(a+1)(2a+1)/6 − 1`）：

```
2χ = (b+2)(b+1) + Σ_{j=2}^a (u_j+2)(u_j+1)
   = b² + 3b + 2 + (a−1)b² − 6bΣj + 9Σj² + 3(a−1)b − 9Σj + 2(a−1)
   = a b² + (3a − 3a(a+1) + 6) b + (2a + 3a(a+1)(a−1))
   = 3a³ − 3a²b + ab² − a + 6b
```

与 `weierstrassCY3EulerChi_eq_poly` [R] **完全一致**。即：docstring 所断言的推前分解，
其 Leray 欧拉特征**正是**已证的 Snapper–Kleiman 多项式；这是 #94 内部唯一一条把
「推前分解」与「三重交数」缝起来的定理性证据。

### 3.3 `a = 0` 的「线性 in `b`」不是矛盾，而是 `R¹ = 𝒪(−3)` 的指纹（本任务要求核对的点）

若 `R¹π_*𝒪_X = 𝒪(−m)`（`m` 未知），则

```
2χ(𝒪_X(bH)) = (b+2)(b+1) − (b−m+2)(b−m+1)
             = [(b²+3b+2) − (b² + (3−2m)b + (2−m)(1−m))]
             = 2mb − m² + 3m .
```

立刻得到两个结论 **[D]**：

1. **`m = 3` 被唯一强迫**。已证多项式在 `a = 0` 处取 `6b`（`weierstrassCY3EulerChi_eq_poly` [R]）：
   比较 `2m = 6` 得 `m = 3`，且此时常数项 `−m² + 3m = −9 + 9 = 0` ✔。因此
   docstring 的 `R¹π_*𝒪_X = 𝒪(−3)` **不是独立猜测**，而是被已证的 χ 多项式在 `a = 0`
   的 `b`-系数唯一决定。
2. 「`a = 0` 时 `χ` 对 `b` 是线性而非二次」**完全正确地**来自 `R¹` 的贡献：`b²` 项在
   `χ(𝒪(b)) − χ(𝒪(b−3))` 中恰好相消，剩下的正是 `3b`。因此
   `χ(𝒪_X(bH)) = 3b` 与 `χ(𝒪_X(bH)) = χ(ℙ²,𝒪(b)) = binom(b+2,2)` 的差别**不是**符号问题，
   而是 `R¹π_*𝒪_X ≠ 0` 的必然结果。

数值核对表（全部由 §3.2 公式与 [R] 多项式双向核对，本文手算）：

| `(a,b)` | `D` | 推前分解 | `2χ`（推前） | `2χ`（[R] 多项式） | `χ` |
|---|---|---|---|---|---|
| `(0,0)` | `𝒪_X` | `𝒪 ⊕ 𝒪(−3)` | `1·2 − (−1)(−2) = 2−2 = 0` | `0` | `0` |
| `(0,1)` | `H` | `𝒪(1) ⊕ 𝒪(−2)` | `3·2 − 0·(−1) = 6` | `6` | `3` |
| `(1,0)` | `σ` | `𝒪`（`R¹=0`） | `2·1 = 2` | `2` | `1` |
| `(2,0)` | `2σ` | `𝒪 ⊕ 𝒪(−6)` | `2 + (−4)(−5) = 22` | `22` | `11` |
| `(3,0)` | `3σ` | `𝒪 ⊕ 𝒪(−6) ⊕ 𝒪(−9)` | `2 + 20 + (−7)(−8) = 78` | `78` | `39` |
| `(1,1)` | `σ+H` | `𝒪(1)` | `6` | `6` | `3` |
| `(2,1)` | `2σ+H` | `𝒪(1) ⊕ 𝒪(−5)` | `6 + (−3)(−4) = 18` | `18` | `9` |
| `(−1,0)` | `−σ` | Serre 对偶 | `−2` | `−2` | `−1` |

（`χ(𝒪_X(σ)) = 1` 且 `h⁰ = 1`（`weierstrassH0_eq_one` [R]）⇒ `h¹=h²=h³=0`，与 `χ=1` 相容；
`χ(𝒪_X(H)) = 3` 且 `h⁰(𝒪_X(H)) = h⁰(ℙ²,𝒪(1)) = 3` ⇒ 其余全零。）

第三条独立核对（典范丛公式）**[D]/[H]**：椭圆纤维化 `π: X → B` 有 `ω_{X/B} = π^*L`，
`L = (R¹π_*𝒪_X)^∨`；`ω_X = ω_π ⊗ π^*ω_B = π^*(L ⊗ ω_B)`，CY 条件 `ω_X ≅ 𝒪_X` 给
`L = ω_B^{−1} = 𝒪_B(3)`，故 `R¹π_*𝒪_X = L^{−1} = 𝒪_B(−3)`，与 (1) 一致。且此时
`R¹π_*𝒪_X = 𝒪(−3) = σ^*𝒪_X(σ) = N`——**法丛 `N`、相对对偶给出的 `R¹`、Snapper χ 强迫的 `m`
三者相等**，这是三条独立证据的会合。

### 3.4 Leray ⇒ `h^{0,q}`（即菱形的「边」），**这一步是本条目的真正新内容**

**[D]**（给定 §2.2(1) 的 docstring 断言，逻辑上无其他额外输入）取 `E₂^{p,q} =
H^p(ℙ², R^qπ_*𝒪_X)`，`q ∈ {0,1}`（相对维数 `1` ⇒ 其余为 `0`）：

* `R⁰ = 𝒪_B`：`H⁰ = k`，`H¹ = H² = 0`（`χ(𝒪_{ℙ²}) = (0+2)(0+1)/2 = 1`，`H¹=H²` 由
  `Ports.p2_h0_twist` 类标准消失）。
* `R¹ = 𝒪_B(−3)`：`H⁰ = 0`（负扭曲；本仓 `weierstrassPushSheaf_twist_subsingleton` [R] 证了
  `j ≥ 2` 的 `H⁰(ℙ²,𝒪(−3j)) = 0`，`j=1` 同理由 `p2_eulerChar_twisting_int` + 消失得），
  `H¹ = 0`，`H²(ℙ²,𝒪(−3)) ≅ k`（`χ(𝒪(−3)) = (−1)(−2)/2 = 1`，且 `h⁰=h¹=0` ⇒ `h²=1`）。
* 微分全为零：`E₂` 页只有 `E₂^{0,0} = k` 与 `E₂^{2,1} = k` 两个非零项，
  `d_r: E_r^{p,q} → E_r^{p+r, q−r+1}` 从 `(0,0)` 落到负 `q`、从 `(2,1)` 落到 `p ≥ 4`，均为零
  ⇒ `E₂ = E_∞` 退化。

结论：

```
h⁰(𝒪_X) = 1,  h¹(𝒪_X) = 0,  h²(𝒪_X) = 0,  h³(𝒪_X) = 1,
χ(𝒪_X) = 1 − 0 + 0 − 1 = 0  ✔  (= weierstrassCY3EulerChi k 0 0)
```

在 Kähler 情形 `h^{0,q} = dim H^q(X,𝒪_X)`，且 CY 条件给 `h^{3,0} = h⁰(K_X) = h⁰(𝒪_X) = 1`，
`h^{p,0} = h^{0,p}`，故菱形的**整条边**被钉死：

```
h^{0,0}=1,  h^{1,0}=h^{0,1}=0,  h^{2,0}=h^{0,2}=0,  h^{3,0}=h^{0,3}=1,
h^{3,1}=h^{1,3}=h^{0,2}=0,  h^{3,2}=h^{2,3}=h^{0,1}=0,  h^{3,3}=h^{0,0}=1.
```

顺带：`q := h^{0,1} = 0` 与 `p_g = h^{3,0} = 1`，于是 `χ(𝒪_X) = 1 − q + 0 − p_g = 0` ✔。
这正好把 `WallCY3Intersection.lean:82` 里「`χ_𝒪 = 0` … not re-stated」这一项在**数值层**
补上（#94 已证 `χ(𝒪_X)=0`，缺的一直是 Hodge 层的 `h^{0,q}` 分解，本节用 Leray 给出）。

### 3.5 `e(X)`：逐层 Kodaira 纤维求和（`e ≠ 0`）

**修正任务提示中的一个错误直觉**：`e(X) = e(ℙ²)·e(E) = 3·0 = 0` **只对光滑纤维化成立**。
对 `π` 作 `ℙ² = (B∖Δ) ⊔ (Δ∖C) ⊔ C` 的 Thom–Mather 分层（每层上 `π` 拓扑局部平凡）**[H]**：

```
e(X) = e(B∖Δ)·e(E_smooth) + e(Δ∖C)·e(I₁) + e(C)·e(II)
```

局部 Euler 数（经典 Kodaira 表，**[H]**）：光滑椭圆 `0`；结点有理曲线 `I₁`: `1`；
尖点有理曲线 `II`: `2`。

对**一般** `(f,g)` 的分层数据（[D]，纯代数计算）：
`C = {p : ord_p Δ ≥ 2}`。由 `Δ = 4f³+27g²`、`dΔ = 12f²df + 54g dg`：

* `f(p) = g(p) = 0` 处（Bézout：`{f=0}` 与 `{g=0}` 横截相交）恰有 `12·18 = 216` 点，
  且局部 `Δ = 27v² + 4u³ + O(u^4)` 为**尖点**；
* `f(p), g(p) ≠ 0` 时 `Δ(p) = dΔ(p) = 0` 需 `2f²df = −9g dg`（配合 `Δ=0` 共 3 个方程在
  二维底上）⇒ 对一般 `(f,g)` **无解**；
* 故对一般 `(f,g)`：`Δ` 是 36 次平面曲线，`|C| = 216`，全为尖点，无其他奇点。

于是 `g(νΔ) = p_a(Δ) − 216 = (35·34)/2 − 216 = 595 − 216 = 379`
（`ν: C̃ → Δ` 为正规化；尖点是拓扑同胚，故 `e(Δ) = e(C̃) = 2 − 2·379 = −756`），

```
e(Δ∖C) = −756 − 216 = −972,   e(C) = 216,
e(X)   = 0 + (−972)·1 + 216·2 = −540 .
```

（等价写法：`e(X) = e(Δ) + |C| = −756 + 216 = −540`。）

### 3.6 `h^{1,1}` 与 `h^{2,1}`

**（a）`e = 2(h^{1,1} − h^{2,1})`。** **[H]** 由菱形对称性直接算：
`e = 1 − 0 + (0+a+0) − (1+b+b+1) + (0+a+0) − 0 + 1 = 2a − 2b`，`a = h^{1,1}`，`b = h^{2,1}`。
故 `h^{1,1} − h^{2,1} = e/2 = −270`。

**（b）`h^{1,1} = 2`。** **[H]**（连同 [R] 的下界）

* 下界 `h^{1,1} ≥ 2`：`weierstrassPicHom_injective` [R] 给 `ℤ² = ℤσ ⊕ ℤH ↪ Pic(X)`，
  而 Lefschetz (1,1) 保证 `Pic/NS ⊆ H^{1,1}` **[H]**。
* 上界 `h^{1,1} ≤ 2`：一般 `(f,g)` 时纤维只有 `E`、`I₁`（不可约）、`II`（不可约），
  故无纤维类；Shioda–Tate `ρ = 2 + rank MW + Σ_v(m_v − 1)` 给 `ρ = 2 + 0 + 0 = 2`；
  再加上一般成员上 Noether–Lefschetz 型结论（额外 `(1,1)` 类构成模空间的真闭子集）。
* **一致性**：`h^{p,q}` 在光滑族中形变不变 **[H]**，故在 `U` 上为常数；
  于是 `(a,b) = (2, 272)` 在 `U` 上整体成立。

**（c）`h^{2,1} = 272`。** 由 (a)(b)：`h^{2,1} = h^{1,1} + 270 = 272`。

**（d）独立交叉核对（模空间计数）。** **[D]+[H]** Weierstrass 数据是
`(f,g) ∈ H⁰(𝒪(12)) ⊕ H⁰(𝒪(18))`，参数维数 `binom(14,2) + binom(20,2) = 91 + 190 = 281`；
冗余来自 `PGL₃ = Aut(ℙ²)`（`dim 8`）与 `ℂ*` 标度
（`(x,y) → (α²x, α³y)` 使 `(f,g) → (α^{−4}f, α^{−6}g)`，与 `Aut(𝒪(3)) = ℂ*` 合并为同一维）：
`281 − 8 − 1 = 272`。对 CY3（`H^i(𝒪)=0`，`i=1,2`）有 `H¹(T_X) ≅ H^{2,1}`，
故 `h^{2,1} ≥ 272`；结合 (c) 得 `h^{2,1} = 272` **恰好**，即该族是一般成员处的**泛（versal）**形变族。

两条完全不同的路线（逐层纤维求和 `e = −540` ↔ 模空间计数 `272`）给出同一对
`(h^{1,1}, h^{2,1}) = (2, 272)`，这是本文主要自检。

**（e）`U` 到底是什么（光滑轨迹）。** **[D]** `X_{f,g}` 的奇点集：令
`F = y² − x³ − fx − g`，`∂F/∂y = 2y`，`∂F/∂x = −3x² − f`，`∂F/∂b_i = −x∂_i f − ∂_i g`。
奇点需 `y=0`、`3x²=−f`、`x³+fx+g=0`、`x∂_if+∂_ig=0 (i=1,2)`。
分两种情形：

* `x = 0` 迫使 `f=g=0`，剩下条件 `dg(p) = 0`（3 个方程在底上）⇒ 一般 `(f,g)` **无**；
* `x ≠ 0` 时 `f(p) ≠ 0`、`x = −3g/2f`，代入得 `2f∂_ig − 3g∂_if = 0`；恰在 `Δ(p)=0` 上可验证
  `2f dg = 3g df ⟺ dΔ = 0`（用 `4f³ = −27g²`）。

故 **`X_{f,g}` 的奇点集 = `Δ` 在 `{f ≠ 0}` 部分的奇点集**（即 `Δ` 的结点 / 高阶奇点，
对应纤维 `I_n (n≥2)`、`III`、`IV`、`I_n*`、`II*` 等）。而 `f=g=0` 处的 216 个 `II` 点是
`Δ` 的尖点却**不是** `X_{f,g}` 的奇点（局部 `y² = x³ + b₁`，`∂/∂b₁ ≠ 0`），这解释了
「尖点纤维 + 光滑全空间」并不冲突。因此 `U = {(f,g) : Δ` 仅在 `{f=g=0}` 处奇异且全为尖点，
且 `dg ≠ 0` 于其上 `}` 是非空 Zariski 开集，`X_{f,g}` 在 `U` 上光滑，`K_X ≅ 𝒪_X`，
无需预解。`U` 之外需预解 `ρ: Y → X_{f,g}`，`Y` 的 `h^{1,1}` 可增大（[H]），
这正是 §1.3 的 smooth-locus caveat。

### 3.7 汇总表（qt 菱形 + 恒等式自检）

```
h^{0,0}=1                                  χ(𝒪)= h^{0,0} − h^{0,1} + h^{0,2} − h^{0,3}
h^{1,0}=h^{0,1}=0                               = 1 − 0 + 0 − 1 = 0  ✔ [D]
h^{2,0}=h^{0,2}=0                       e = Σ(−1)^{p+q}h^{p,q}
h^{3,0}=h^{0,3}=1                               = 2(h^{1,1} − h^{2,1})
h^{1,1}=h^{2,2}=2                               = 2(2 − 272) = −540 ✔ [D]+[H]
h^{2,1}=h^{1,2}=272                     b₂ = h^{2,0}+h^{1,1}+h^{0,2} = 0+2+0 = 2
h^{3,1}=h^{1,3}=h^{3,2}=h^{2,3}=0       b₃ = h^{3,0}+h^{2,1}+h^{1,2}+h^{0,3} = 546
h^{3,3}=1                               HRR: 2·0 + 0 = 12·χ(𝒪_X) = 0  ✔ [R]
```

`χ_top = b₀ − b₁ + b₂ − b₃ + b₄ − b₅ + b₆ = 1 − 0 + 2 − 546 + 2 − 0 + 1 = −540` ✔。

---

## 4. 缺口与障碍（诚实清单）

| # | 缺口 | 性质 | 影响本文哪一步 |
|---|---|---|---|
| 1 | `R⁰/R¹π_*` 的推前分解只有 docstring（`WeierstrassSnapperNS.lean:43,75,412`） | 本仓缺口（T2-a） | §3.2、§3.4 的前提；若无此前提则 `h^{0,q}` 无法从本仓推出 |
| 2 | 分次推前分解 `π_*𝒪(1) ≅ 𝒪 ⊕ L^{−2} ⊕ L^{−3}` 未证（`WeierstrassRelativeStructure.lean:100–111`） | 需相对 `Proj` + 分次比较 | 同上 |
| 3 | Leray 谱序列本身未在仓库构造（`WeierstrassSnapperNS.lean:73–76`） | 缺谱序列 / 导出畴基础设施 | §3.4 的 `E₂ ⇒ H^*` 这一步 |
| 4 | `X_{f,g}` 光滑性、`ω_X ≅ 𝒪_X` 未证 | 方案层几何 | §3.5–3.7 的 Kähler/Hodge 解释 |
| 5 | Hodge 理论整体不在 Mathlib `d13f23b7`（`Ports/Kodaira.lean:57`、`Ports/Adjunction.lean:74`） | 生态缺口 | 全部 `h^{p,q}` 的「是 Hodge 数」这一步 |
| 6 | 上游 `TauCeti.Geometry.Hodge.Dimension` 未 vendor、Lean 钉子 `v4.37.0` 与 `v4.34.1` 不兼容 | 版本不兼容 | 不能 import 上游 Hodge 菱形；只能原生重述（#108 已如此处理 Wall 契约） |
| 7 | `e = 2(h¹¹ − h²¹)`、`c₃ = e`、Thom–Mather 分层局部平凡性、Kodaira 局部 Euler 数表 | 经典几何，[H] | §3.5、§3.6 |
| 8 | `h^{1,1} = 2` 依赖 Shioda–Tate（`ρ = 2 + rank MW + Σ(m_v−1)`）、一般成员 `MW` 秩 0、NL 型真闭子集论证 | [H] | §3.6(b) |
| 9 | `Bézout 216`、`Δ` 的尖点计数、`p_a(Δ) = 595`、`g(νΔ) = 379` | [D]（古典代数几何计数，本文件手算） | §3.5 |
| 10 | 本仓有 Kodaira 十类**框架**（#112）但**没有**某个具体 `(f,g)` 的全局分层类数 | 计算缺口 | 若要在 Lean 里给出具体数字须补这部分 |

**明确不属于「已证」的**：`h^{1,1} = 2`、`h^{2,1} = 272`、`e = −540` 三条均非本仓定理；
它们由本文在 [H] 假设下推导出来，与 #94/#97/#98/#108 的已证数值**互相自洽**（这是本文
能提供的最强支持），但不构成 Lean 证明。

**未证但已排除的错误**：`e(X) = 0`（§3.5）；`χ(𝒪_X(bH))` 应为二次（§3.3）。

---

## 5. 可放进正文 §7 的段落（3–10 行）

> **Hodge 菱形（新，自然语言层）。** `X_{f,g}` 的 Hodge 菱形至今**没有**形式化陈述：本仓
> `StringTheory/WallCY3Intersection.lean`（PR #108）只重述了 Wall 的交数契约并验证 #94 的
> Snapper–Kleiman 数据（`σ³=9`、`σ²H=−3`、`σH²=1`、`H³=0`，`c₂·σ=−6`、`c₂·H=36`）满足它，
> 其 docstring 明写「no Hodge diamond」；`R¹π_*𝒪_X = 𝒪(−3)` 也只有 `WeierstrassSnapperNS.lean`
> 的 docstring 断言。本文给出自然语言层的完整推导：以 docstring 的分次推前
> `R⁰π_*𝒪_X(aσ+bH) = 𝒪(b) ⊕ ⨁_{j=2}^a 𝒪(b−3j)` 与 `R¹π_*𝒪_X = 𝒪(−3)` 为输入，
> Leray 给出 `h⁰=1, h¹=0, h²=0, h³=1`（即 `χ(𝒪_X)=1−0+0−1=0`，与已证的
> `weierstrassCY3EulerChi k 0 0 = 0` 一致），并注意 `a=0` 时 `χ(𝒪_X(bH)) = 3b` 的**线性**
> 性恰是 `R¹ = 𝒪(−3)` 的指纹：`2χ = (b+2)(b+1) − (b−m+2)(b−m+1) = 2mb − m² + 3m` 与已证多项式
> 的 `6b` 比较唯一强迫 `m = 3`。再以光滑纤维 `e=0` 但奇异纤维贡献非零的逐层 Kodaira 求和
> （`Δ_{36}` 的 216 个尖点、`g(νΔ) = 379`、`e(Δ∖C) = −972`、`e(C)=216`）得
> `e(X) = −540`，配合 `h^{1,1} = 2`（`ℤσ ⊕ ℤH`，无纤维类，`MW` 秩 0）得
> `h^{2,1} = 2 + 270 = 272`；模空间计数 `91 + 190 − 8 − 1 = 272` 与之独立吻合。故对一般
> `(f,g)`（即 `X_{f,g}` 光滑的开集上）菱形为 `1; 0,0; 0,2,0; 1,272,272,1; 0,2,0; 0,0; 1`。
> 此段**非**形式化结果：`R¹π_*`、Leray、光滑性、Hodge 理论四者在本仓与 Mathlib 均缺。

---

## 6. 形式化代价（粗估）

按依赖顺序，每项标注「是否可只借 Mathlib/Aglib 完成」：

1. **T2-a：`R⁰π_*𝒪_X(aσ+bH)` 与 `R¹π_*𝒪_X = 𝒪(−3)` 作为定理**
   （`WeierstrassSnapperNS.lean:75`、`WeierstrassRelativeStructure.lean:100–111` 明列的最缺项）。
   需相对 `Proj`、加权射影束上的分次比较、`π_*` 的有限性。**代价最大**（约等于一个 T2-a 子任务）。
   可作弱化版本：把推前分解作为**输入结构字段**（与 #98 `weierstrassPushSheaf` 现状一致），
   则 `χ` 层已足够、Hodge 层仍不够。
2. **Leray 谱序列（`E₂ ⇒ H^*`）对一个一维相对纤维化的态射**：Mathlib 无谱序列层；
   仓库现状（`:73–76`）也没有。若只求 `h^{0,q}`，可退化为**两次 Gysin/长正合**
   （`0 → H⁰(𝒪_B) → H⁰(𝒪_X) → H⁰(R¹) → H¹(𝒪_B) = 0` 之类）而绕开完整谱序列——**代价显著降低**，
   但仍是新基础设施。
3. **`X_{f,g}` 光滑性 ⟺ `Δ` 的奇点集 ⊆ `{f=g=0}`**：纯雅可比计算（§3.6(e)），
   在 Aglib 的方案 / 局部环层上**可实现**，代价中等（约一个 100–200 行模块）。
4. **`e = 2(h^{1,1} − h^{2,1})`、`c₃ = e`、`h^{p,q}` 的 Hodge 分解、Kodaira 局部 Euler 数表、
   形变不变性、Shioda–Tate、NL 型论证**：Mathlib `d13f23b7` **完全没有**，
   上游 `TauCeti.Geometry.Hodge.Dimension` 未 vendor 且钉子不兼容 ⇒ **不可近期形式化**；
   可行做法与 #108 对 Wall 契约的处理相同：**原生重述抽象契约**（把菱形写成
   `ℕ × ℕ → ℕ` 表 + 三个恒等式字段 `conjugate`、`serreStar`、`eulerChar`），
   并把具体数字 `(2, 272)` 作为**契约的一个 inhabitant** 提供（人证 + 数值自检），
   而不是证明它。
5. **`h^{1,1} = 2`**：需要 `Pic(X) →+ ℤ²` 的**满射**（现仅单射 `weierstrassPicHom_injective`）
   与 Shioda–Tate 的一般性版本 ⇒ 目前最远的一项。

**结论性建议（代价最小、诚实度最高）**：
(a) 立即可做且零几何风险的形式化产物 = 「Hodge 菱形**契约**」`WeierstrassHodgeDiamondContract`
（沿用 #108 `WallCY3Intersection.lean` 的做法：抽象表 + 恒等式字段 + `IsWallCalabiYauIntersection`
的接口），并把 `(h^{1,1}, h^{2,1}) = (2, 272)`、`e = −540`、
`h^{0,q} = (1,0,0,1)` 作为**数据字段 / 数值校验 lemma**（数值校验可完全由 #94 的
`weierstrassCY3EulerChi_eq_poly`、`weierstrassSecondChern`、三重交表在 Lean 内验证），
这样「菱形**报告**的数」与「χ 契约」之间的自洽在 Lean 内是**定理**，而「这些数真的是
`Hodge 数」仍是诚实声明的缺口。
(b) 中等代价：`X_{f,g}` 光滑性判据（§3.6(e)）；它把 §1.3 的 smooth-locus caveat 变成定理。
(c) 高代价 / 不建议近期做：Leray（哪怕退化版）+ T2-a + 任何真正的 Hodge 理论。

---

## 7. 证据等级总表（逐条声称）

| 声称 | 等级 | 依据 / 备注 |
|---|---|---|
| `2χ = 3a³−3a²b+ab²−a+6b` | **[R]** | `weierstrassCY3EulerChi_eq_poly`（#94） |
| `σ³=9, σ²H=−3, σH²=1, H³=0` | **[R]** | `weierstrassSnapperTriple`（#94）；**另**由本文 §3.1 从 #97 的拉回公式重导 ✔ |
| `c₂·σ=−6, c₂·H=36`，Wall 契约成立 | **[R]** | `weierstrassSecondChern`、`isWallCalabiYauIntersection_weierstrass`（#108） |
| `σ^*𝒪_X(σ) = 𝒪_{ℙ²}(−3)` | **[R]** | `weierstrassSigmaP2_pullback_picHom`（#97），`d=1,n=0` |
| `H = π^*𝒪(1)` | **[D]** | §3.1（`H³=0, σH²=1` + 拉回公式） |
| 推前分解的 Leray χ 与多项式一致 | **[D]** | §3.2 手算；`a=0` 与 `a≥1` 通式均验证 |
| `R¹π_*𝒪_X = 𝒪(−3)` 被 `χ` 多项式强迫（`m=3`） | **[D]** | §3.3；但**前提**是该推前分解（docstring）成立 |
| `R¹π_*𝒪_X = 𝒪(−3)`（独立第二条） | **[H]** | §3.3 典范丛公式 `ω_X ≅ 𝒪_X ⟹ L = ω_B^{−1}` |
| `h⁰=1, h¹=h²=0, h³=1`（`𝒪_X`） | **[D]** | §3.4 Leray；前提 = docstring 的 `R⁰/R¹` |
| `χ(𝒪_X) = 0` | **[R] as number** / **[D] as Leray** | `weierstrassCY3EulerChi k 0 0 = 0`；Leray 给 `1−1` |
| `h^{0,0}=h^{3,3}=h^{3,0}=h^{0,3}=1`，`h^{1,0}=h^{0,1}=h^{2,0}=h^{0,2}=0` | **[D]**（Kähler 解释 [H]） | §3.4 |
| `e(X) = −540` | **[D]+[H]** | §3.5：`|C|=216`、`g(νΔ)=379`、`e(Δ∖C)=−972`、Kodaira 局部 Euler 数 |
| `h^{1,1} − h^{2,1} = −270` | **[D]+[H]** | §3.6(a) `e = 2(h¹¹−h²¹)` |
| `h^{1,1} = 2` | **[H]** + **[R]** 下界 `≥2` | §3.6(b) Shioda–Tate + 无纤维类 + `MW` 秩 0 + NL |
| `h^{2,1} = 272` | **[D]+[H]** | §3.6(c)；独立核对：模空间计数 `281−9 = 272` §3.6(d) |
| 上表全部数字对一般 `(f,g)` 的**整族**成立 | **[H]** | §3.6(b) 形变不变性 |
| `X_{f,g}` 光滑 ⟺ `Δ` 的奇点集 ⊆ `{f=g=0}` | **[D]** | §3.6(e) 雅可比计算 |
| 「`e(X)=0`」 | **[G] 且已排除** | §3.5 反驳 |
| 「`χ(𝒪_X(bH))` 应为二次」 | **[G] 且已排除** | §3.3 反驳 |
| 任何一条 `h^{p,q}` 的 Lean 形式化 | **不存在** | `WallCY3Intersection.lean:81–83`、`paper30b/sec7.tex:92` |

---

*文件：`I:\birkar-paper-draft\t4-proofs\06-hodge-diamond.md`（本文）。*
*未改任何 Lean 源；未运行 `lake`/`lean`；未联网。*

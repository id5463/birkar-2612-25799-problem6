# 02 — `R¹π_*𝒪_X` 与 Leray 谱序列（`π : X_{f,g} → ℙ²_k`）

> **条目**：`id5463/birkar-2612-25799-problem6` 的 Tier-4 未做清单第 2 项
> （`I:\birkar-local\docs\FutureWork.md:85,95`「`R¹π_*` / 高阶 `H^q(X, 𝒪_X(dσ+nH))`（`q>0`）与 Leray 谱序列」；
> `paper30b\sec6.tex:123`「把 `R^1π_*` 立为层定理、`q>0` 的 `H^q` 与 Leray 谱序列仍**完全未做**」；
> `paper30b\sec7.tex:127`  honesty #4；`docs/FutureWork.md:166,174` 同）。
>
> **本文件**：自然语言证明 / 草图（**非 Lean**），中文行文 + LaTeX，§1 的每条陈述同时给英文。
> **证据等级标注**（与相邻条目 `06-hodge-diamond.md` 同一约定）：
> **[R]** = 由本仓已证 Lean 陈述直接读出（给文件名 + 声明名）；
> **[D]** = 本文由 [R] 推出（含手算，可逐行复核）；
> **[S]** = 经典标准定理（教科书 / EGA / Hartshorne / Stacks，**仓库与 Mathlib 均无形式化**，给名字并注明「编号未联网核对」）；
> **[H]** = 未获仓库或标准定理支持、必须假设的几何输入（诚实缺口）；
> **[G]** = 猜测。
>
> **读入来源**：`I:\birkar-local`（`BirkarProblem6/…`、`.lake/packages/Aglib`、`docs/FutureWork.md`）、
> `I:\ref-mathlib`（`d13f23b7`，`v4.34.1`）、`I:\birkar-paper-draft\paper30b\`。
> **未**修改任何 Lean 文件；**未**运行 `lake`/`lean`；**未**联网（教科书 / Stacks 的编号一律按离线记忆给出并标注）。

---

## 0 结论（先读这一段）

**一句话**：`R¹π_*𝒪_X` 不是"未知对象"而是**被仓库自己的欧拉特征公式唯一钉死的**——仓库把 `χ(X, 𝒪_X(aσ+bH))`
定义成 Leray 形状（`a = 0` 分支正好含 `−χ(ℙ², 𝒪(b−3))`），而这条 `−χ(𝒪(b−3))` 项**只能**来自
`R¹π_*𝒪_X = 𝒪_{ℙ²}(−3) = L⁻¹`（其中 `L = 𝒪_B(3) = ω_{ℙ²}⁻¹` 同时是底反典范类与 Hodge 丛
`π_*ω_{X/B}`，故 `R¹π_*𝒪_X` 是 Hodge 丛的**对偶**）；把 Leray 谱序列
`E₂^{p,q} = H^p(B, R^qπ_*𝒪_X)` 写出来后 `E₂` 只有 **两个非零项** `E₂^{0,0} = k`、`E₂^{2,1} = k`，
无微分可打，于是

$$
h^0(X,𝒪_X)=1,\quad h^1(X,𝒪_X)=h^2(X,𝒪_X)=0,\quad h^3(X,𝒪_X)=1,\qquad \chi(𝒪_X)=0,
$$

与 HRR 契约（`12χ = 2D³ + c₂·D`）在 `(a,b)=(0,0)`、与 Hodge 对称 `h^{3,0}=h^{0,3}`、与相邻条目
`06-hodge-diamond.md` §0 的「严格算出一圈」三方**逐项吻合**。**形式化缺口**在 `π` 的 `IsProper` / `Flat` /
`LocallyOfFinitePresentation` 三个实例、`R^q q>0` 的层机器、以及 Leray 本身；而在**本依赖 `Aglib`
里其实已经有** `(pushforward f).rightDerived n`（真正的 `R^n f_*`）与其平坦基变换比较，仓库自己
一格都没用上——这显著降低了"`R¹` 有没有库可用"的成本估计，但不改变"本仓一行未做"的事实。

**两条与本轮核对直接相关的判定（§2.3、§4.2′）**：(a) `WeierstrassSnapperNS.lean:41–44` 那句
「`R⁰π_*𝒪_X(aσ+bH) = 𝒪(b) ⊕ ⊕_{j=2}^a 𝒪(b−3j)`（and `R¹π_*𝒪_X = 𝒪(-3)` for `a = 0`）」**只是 docstring**，
没有任何 Lean 声明编码它；附近唯一的对象是**定义**（`weierstrassCY3EulerChiNonneg` 等）与恒等式定理。
(b) 把它逐字当真会出**表面矛盾**：只读 `R⁰` 时 `a = 0` 给 `χ = (b+2)(b+1)/2`（二次），而闭式给 `6b/2 = 3b`（线性）；
**这不是符号错、`H` 错、或 `χ` 指错对象**——两者之差恰好等于 `χ(B, R¹π_*𝒪_X⊗𝒪(b)) = (b−1)(b−2)/2 = χ(𝒪(b−3))`
（§4.2′ (∗)）。**需要更正的只是 docstring 缺的一句「`R¹π_*𝒪_X(aσ+bH) = 0`（`a ≥ 1`）」**，而 `(∗)` 反过来把
`R¹π_*𝒪_X ≅ 𝒪_B(−3)` 与 `rk = 1` 数值强制出来（L6 的第四条独立路线，不用相对对偶）。

**English (statement of what is proved here, not in Lean).** Let `k` be a field, `f ∈ k[s,t,u]₁₂`,
`g ∈ k[s,t,u]₁₈`, `X = X_{f,g} ⊂ P = ℙ_B(𝒪 ⊕ 𝒪(6) ⊕ 𝒪(9))` over `B = ℙ²_k`, `π = weierstrassPiP2`.
We argue (i) `π` is proper, flat and locally of finite presentation (Steps 1–3, [D]+[H] for properness);
(ii) `R^qπ_*𝒪_X = 0` for `q ≥ 2` (Step 4, [S]); (iii) `π_*𝒪_X ≅ 𝒪_B` and
`R¹π_*𝒪_X ≅ 𝒪_B(−3) = L⁻¹` is a **line bundle**, locally free of rank 1, where `L = π_*ω_{X/B} = 𝒪_B(3)`
is the Hodge bundle (Steps 5–7, [R]+[D]+[S]); (iv) `R¹π_*𝒪_X(dσ+nH) = 𝒪_B(n−3)` for `d=0` and `0` for
`d ≥ 1` (Step 8); (v) the Leray spectral sequence
`E₂^{p,q} = H^p(B, R^qπ_*𝒪_X) ⇒ H^{p+q}(X, 𝒪_X)` degenerates at `E₂` and yields
`h^i(X,𝒪_X) = (1,0,0,1)`, `χ(𝒪_X) = 0` (Steps 9–11, [S]+[D]). Every number is cross-checked against the
repo's rational Euler-characteristic polynomial `2χ = 3a³−3a²b+ab²−a+6b` (`weierstrassCY3EulerChi_eq_poly`,
PR #94) and against Wall's HRR contract (`weierstrassRiemannRochEuler_eq`).

---

## 1 精确陈述

### 1.1 对象与记号（全部来自仓库，不做额外改动）

按 `BirkarProblem6/StringTheory/WeierstrassSchemeDemarkingModel.lean`：

| 名字 | 仓库定义 | 备注 |
|---|---|---|
| `k` | 域 `[Field k]`（`weierstrassCY3` 只需 `[CommRing k]`） | **无** `CharZero`、**无** `IsAlgClosed` 假设 |
| `f, g` | `MvPolynomial (Fin 3) k`，`hf : f.IsHomogeneous 12`，`hg : g.IsHomogeneous 18` | 不假设 `Δ = 4f³+27g² ≠ 0`、不假设光滑 |
| `B` | `ProjectiveSpace k (Fin 3)`（Aglib 原生 `ℙ²_k`）；仓库内部同构方案 `p2Base k`（3 卡粘合） | |
| `P` | `bundleScheme k 3`（9 卡粘合 `Spec k[s,t,a,b]`） | `= ℙ_B(𝒪 ⊕ 𝒪(6) ⊕ 𝒪(9))`；坐标底扭 `(z,x,y) ↦ (0, 6, 9)`（`weightExp m : Fin 3 → ℕ = (2m, 3m, 0)`，m = 3） |
| `X` | `weierstrassCY3 k hf hg = weierstrassScheme k 3 hf hg` | 9 卡 `Spec k[s,t,a,b]/(W_{i,α})` 粘合 |
| `ι` | `weierstrassIncl : X ⟶ P` | `weierstrassIncl_isClosedImmersion`（真闭浸入，`[R]`） |
| `π` | `weierstrassPiP2 : X ⟶ ProjectiveSpace k (Fin 3)` | `= weierstrassPi ≫ p2GlueToProjectiveSpace` |
| `σ` | `weierstrassSigmaP2 : ProjectiveSpace k (Fin 3) ⟶ X` | 零截面 `[0:1:0]`；`weierstrassSigmaP2_comp_piP2 : σ ≫ π = 𝟙`（`[R]`） |
| `H` | `π^*𝒪_B(1)` | 格向量 `wH = (0,1)` |
| `𝒪_X(dσ+nH)` | `weierstrassDivLineBundle k hf hg d n`（`.val` 为层） | `d : ℕ`，`n : ℤ` |
| `L` | `𝒪_B(3) = ω_{ℙ²}⁻¹` | `𝒪_P(1) = 𝒪(z) ⊕ 𝒪(x) ⊕ 𝒪(y)` 的底扭 `(0, 2m, 3m)` |

**纤维**。见 `WeierstrassFibreIrreducible.lean` 的模块说明 `[R]`：卡 `(i,2)`（`z ≠ 0`）上
`weierstrassChartPoly_two = x₃² − x₂³ − f_i x₂ − g_i`，在 `k`-点 `(s₀,t₀,·,·)` 处的值**恰是**
`b₀² − (a₀³ + f_i(s₀,t₀)a₀ + g_i(s₀,t₀))`（`weierstrassChartPoly_two_eval4`）。三张纤维卡
`(i,0)/(i,1)/(i,2)` 上分别是

$$
y^2z-1-f z^2-g z^3,\qquad z-x^3-f x z^2-g z^3,\qquad y^2-x^3-f x-g,
$$

即在 `1` 处去齐次化的 `W = y²z − x³ − f x z² − g z³`（普通 `ℙ²` 的三张标准卡 `x=1`, `y=1`, `z=1`）。
所以**每根纤维是平面三次曲线** `E_b = V(W_b) ⊂ ℙ²_{κ(b)}`（`W ∈ H⁰(P, 𝒪_P(3)⊗π^*L⁶)`，`L⁶ = 𝒪(18)`）。
注意：`P ≅ Proj` 的**整体**同构未证（§4.6 (O9)），纤维层面的判读依赖 9 卡转移律的手工核对。

### 1.2 目标陈述 (L1)–(L7)

**(L1) 真性。** `IsProper (weierstrassPiP2 k 3 hf hg)`。
*English: for every field `k` and every homogeneous pair `(f,g)` of degrees `(12,18)`, the family morphism `π` is proper.*

**(L2) 平坦性。** `Flat (weierstrassPiP2 k 3 hf hg)`（`[Flat π]`）。
*English: `π` is flat (in fact each of the nine affine charts is free over the corresponding ring of the base chart).*

**(L3) 有限表示 / 有限型。** `LocallyOfFinitePresentation (weierstrassPiP2 k 3 hf hg)`（事实上 `LocallyOfFiniteType`）。
*English: `π` is locally of finite presentation (hence of finite type).*

**(L4) 高次直接像消失。** 在 (L1)–(L3) 下，`R^qπ_*𝒪_X = 0` 对一切 `q ≥ 2`。
*English: relative dimension 1 ⇒ `R^qπ_*𝒪_X = 0` for all `q ≥ 2`.*

**(L5) 零次直接像（`R⁰`）。**
$$
\pi_*\mathcal O_X \cong \mathcal O_B,\qquad
\pi_*\mathcal O_X(d\sigma+nH)\cong \mathcal O_B(n)\oplus\bigoplus_{j=2}^{d}\mathcal O_B(n-3j)\quad (d\ge0,\ n\in\mathbb Z).
$$
*English: the pushforward of `𝒪_X(dσ+nH)` is the free rank-(`1 + (d−1)₊`) direct sum of base line bundles
`𝒪_B(n) ⊕ ⊕_{j=2}^d 𝒪_B(n−3j)`; in particular `π_*𝒪_X ≅ 𝒪_B`.*

**(L6) 一次直接像（`R¹`）。** 存在线丛同构
$$
R^1\pi_*\mathcal O_X \cong \mathcal O_B(-3) = L^{-1},\qquad L := \pi_*\omega_{X/B} \cong \mathcal O_B(3),
$$
并且对一切 `n ∈ ℤ`：`R¹π_*𝒪_X(nH) ≅ 𝒪_B(n−3)`；对一切 `d ≥ 1`、`n ∈ ℤ`：`R¹π_*𝒪_X(dσ+nH) = 0`。
*English: `R¹π_*𝒪_X` is a line bundle, locally free of rank 1, isomorphic to the inverse of the Hodge bundle
`L = π_*ω_{X/B} ≅ 𝒪_B(3)`; twisting by `π^*𝒪(n)` shifts it, and twisting by any positive multiple of `σ` kills it.*

**(L7) Leray 谱序列与其退化。** 设 (L1)–(L3)。Leray 谱序列
$$
E_2^{p,q}=H^p\bigl(B,\ R^q\pi_*\mathcal O_X\bigr)\ \Longrightarrow\ H^{p+q}(X,\mathcal O_X)
$$
在 `E₂` 处退化（因 `dim B = 2`、相对维数 `1`，`E₂` 只填在格子 `0 ≤ p ≤ 2, 0 ≤ q ≤ 1` 上，且下表只有
两项非零），于是
$$
H^0(X,\mathcal O_X)\cong k,\quad H^1=H^2=0,\quad H^3(X,\mathcal O_X)\cong k,\quad \chi(\mathcal O_X)=0 .
$$
更一般地：对 `D = aσ+bH`（`a ≥ 1`），`H^i(X,𝒪_X(D)) ≅ H^i(B, π_*𝒪_X(D))`（因 `R¹` 项消失）；对
`D = bH`，
`H^i(X,𝒪_X(bH)) ≅ H^i(B,𝒪_B(b)) ⊕ H^{i-1}(B,𝒪_B(b-3))`（`i ≥ 1`）。
*English: `E₂^{p,q} = H^p(B, R^qπ_*𝒪_X) ⇒ H^{p+q}(X,𝒪_X)` degenerates at `E₂` since the only nonzero entries are
`E₂^{0,0} = k` and `E₂^{2,1} = k`; the abutment is `h^i(X,𝒪_X) = (1,0,0,1)` and `χ(𝒪_X) = 0`.*

---

## 2 仓库有／没有

### 2.1 有 `[R]`

| 内容 | 声明 | 位置 / PR |
|---|---|---|
| `π`、`σ`、闭浸入 `ι` | `weierstrassPiP2`、`weierstrassSigmaP2`、`weierstrassIncl`、`weierstrassIncl_isClosedImmersion` | `StringTheory/WeierstrassSchemeDemarkingModel.lean:3881–4210` |
| 截面恒等式 | `weierstrassSigmaP2_comp_piP2 : σ ≫ π = 𝟙` | 同上，L4199 |
| `ρ⁰` 层同构（**真层**，对象就是 Mathlib 的 `Scheme.Modules.pushforward`） | `weierstrassPushforwardIso (d : ℕ) (n : ℤ) : ⨁_{o∈{0}∪[2,d]} 𝒪_B(n−3·poleOrder o) ≅ π_*𝒪_X(dσ+nH)` | `StringTheory/WeierstrassPushforwardIso.lean:2794`（**PR #98**）；`pushTwist d n o = n − 3·poleOrder o`、`poleOrder none = 0`（`StringTheory/WeierstrassAffPoleBound.lean:47,71`） |
| `R⁰` 与 `H⁰` 的对接 | `weierstrassH0_equiv_pushSheafH0`（`H⁰(X,𝒪_X(dσ)) ≃ₗ[k] H⁰(B, weierstrassPushSheaf k d)`，经 Aglib `moduleCohomologyPushforwardMap_bijective_zero`）、`weierstrassH0_eq_one : h⁰(X,𝒪_X(dσ)) = 1` | `WeierstrassPushforwardIso.lean:2859,2909`（PR #98） |
| 底侧 `h⁰` 为真 Zariski 层上同调 | `weierstrassPushSheafH0_eq_one`（`= Module.finrank k (Sheaf.H … 0)`）、`weierstrassPushSheaf_twist_subsingleton`（负扭 `H⁰` 消失） | `StringTheory/WeierstrassSigmaH0Sheaf.lean`（PR #83） |
| 线丛格与 `σ`-拉回 | `weierstrassPicHom : ℤ×ℤ →⁺ Pic(X)`、`weierstrassPicHom_injective`、`weierstrassPicHom_base`、**`weierstrassSigmaP2_pullback_picHom : σ^*𝒪_X(dσ+nH) = 𝒪_B(n−3d)`**、特例 `σ^*𝒪_X(σ) = 𝒪_B(−3)` | `StringTheory/WeierstrassLineBundles.lean:1751,1827`（PR #97）；单射性 PR #98 |
| 欧拉特征（Leray 形状的**定义**） | `weierstrassR0EulerChi`、`weierstrassCY3EulerChiNonneg`（`a=0` 分支 `= χ(𝒪(b)) − χ(𝒪(b−3))`）、`weierstrassCY3EulerChi`（`a<0` 由 Serre 对偶延拓）、`weierstrassCY3EulerChi_eq_poly : 2χ = 3a³−3a²b+ab²−a+6b` | `StringTheory/WeierstrassSnapperNS.lean:413–483`（**PR #94**） |
| `ℙ²` 上精确 `χ`（一切 `m ∈ ℤ`，由真 `Sheaf.H`） | `p2_eulerChar_twisting_int : 2χ(ℙ²_k,𝒪(m)) = (m+2)(m+1)` | `WeierstrassSnapperNS.lean:394`（PR #94） |
| Snapper–Kleiman 三交 + 第二 Chern 类 + HRR 契约 | `weierstrassSnapperTriple_eq`（`σ³=9, σ²H=−3, σH²=1, H³=0` 的四条特化 `weierstrassSnapper_sig_cube` 等）、`weierstrassSecondChern`（`c₂·σ = −6, c₂·H = 36`）、`weierstrass_hrr_check`、`weierstrassRiemannRochEuler_eq`、`weierstrass_twelve_dvd`、`isWallCalabiYauIntersection_weierstrass` | `WeierstrassSnapperNS.lean`（PR #94）+ `StringTheory/WallCY3Intersection.lean:250–378` |
| 相对典范（**卡级**） | `ω_{X/B} ≅ 𝒪_X` 在光滑无限远卡与两张仿射光滑卡 + 卡框架上闭链原则 `iso_unit_of_chartFrame_coboundary`、`weierstrass_relativeCanonical_iso_unit_of_chartCoboundary`（带假设） | `StringTheory/WeierstrassRelativeCanonicalGlobal.lean`（**PR #88**） |
| 纤维整性（**任意域、任意支**） | `weierstrassAffineFibreRing_isDomain`、`weierstrassAffineFibreScheme_isIntegral`、`weierstrassChartPoly_two`、`weierstrassChartPoly_two_eval4`、`weierstrass_fibreIntegralAt` | `StringTheory/WeierstrassFibreIrreducible.lean`（`agent/fibre-irreducible`，24 条声明） |
| 纤维 `h⁰` 上半连续 + 两卡 Čech `H¹` 有限性（**代数核**） | `isClosed_setOf_le_fibreH0`、`isOpen_setOf_lt_fibreH0`、`fibreH0_add_finrank`、`isClosed_setOf_le_fibreDim`、`isOpen_setOf_setOf_surjective_baseChange_residueField`、`TwoChartCech.Sections.finite_H1_of_chartFinite` | `Ports/Gln/FibreSections/{TwoTermComplex,ResidueUpperSemicontinuity,ResidueSurjectiveLocusOpen,TwoChartCech,FiniteH1,…}.lean`（**PR #106**） |
| 仿射基下降（卡 → 整体） | `bijective_app_of_forall_isAffineOpen` 及推论 | `Ports/GlnGlobalSections.lean`（**PR #101**） |
| 原生射影 Weierstrass 模型的真性（`Spec R` 上） | `shortCurveScheme_isProper`（Aglib `WeierstrassCurve.Projective.structureMap_proper` 的实例化） | `StringTheory/WeierstrassProjective.lean:125` |
| `ℙ^m_R → Spec R` 真、闭映射 | `projSpaceOver_isProper`、`projOneOver_isProper`、`projSpaceOver_isClosedMap`、`projSpacePullback_isProper` | `Rules/WeierstrassFamilySlcAndLiteralA3.lean:119–146` |
| Mathlib 侧 | `Scheme.Modules.pushforward (f) : X.Modules ⥤ Y.Modules`（`Mathlib/AlgebraicGeometry/Modules/Sheaf.lean:165`）、`pushforward_obj_obj : Γ(π_*M, U) = Γ(M, π⁻¹U)`、`pullback ⊣ pushforward`、`Module.Flat` 与 `IsProper` 的封闭性质（`IsFinite → IsProper`、`IsProper` 复合、`IsProper` 对目标 Zariski 局部） | `I:\ref-mathlib` `@d13f23b7` |

**依赖 `Aglib`（`4f65be4e`，本仓 pin）里其实已经有的一条线**（本仓**一格未用**）：

* `AlgebraicGeometry.Cohomology.Functoriality.Pushforward.derivedPushforwardPlus`
  `: DerivedCategory.Plus Z.Modules ⥤ DerivedCategory.Plus X.Modules := (pushforward f).rightDerivedFunctorPlus`；
* `(Scheme.Modules.pushforward f).rightDerived n`：**真正的 `R^n f_*` 函子**（Mathlib 的
  `DerivedCategory/RightDerivedFunctorPlus` 之上）；
* `AlgebraicGeometry.Cohomology.BaseChange.HigherDirectImage.higherDirectImageFlatBaseChangeMap (n : ℕ)`
  与 `…_isIso_app`（`[Flat j] [QuasiCompact f] [QuasiSeparated f] [M.IsQuasicoherent]`）：
  **`R^n` 的平坦基变换同构**（EGA III 7.5 的一整类实例已在此依赖内形式化）；
* `Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus.SerreLeray(.Edge)`：Serre/Leray 的
  **导出范畴传输**（"Leray edge / 五点"形态，不是 `E₂`-谱序列模型）；
* `Sheaf.H`（任意 `q : ℕ` 的 Zariski 层上同调）+ `projectiveCohomologyDim`、`projectiveEulerChar`
  （`Cohomology/Projective/HilbertPolynomial/EulerCharacteristic.lean:55,63`）。

### 2.2 没有（诚实清单）

1. **`IsProper (weierstrassPiP2 …)`、`Flat (weierstrassPiP2 …)`、`LocallyOfFinitePresentation (weierstrassPiP2 …)`**：
   全仓 zero hit（`paper30b\sec2.tex:34` 自己也这么写：「模块证出了闭浸入 `ι`，未把 `π` 的整体平坦或真态射性另立定理」）。
   9 卡模型不是 `Proj`、不是 Aglib 的 `ProjectiveSpace`，所以 `projSpaceOver_isProper` / `structureMap_proper` 不能直接套。
2. **`R^qπ_*` (`q ≥ 1`) 的任何陈述**：无 `R¹π_*`，无 `R¹π_*𝒪_X = 𝒪(−3)`，无 `R^q = 0 (q ≥ 2)`。
3. **Leray 谱序列**：Mathlib 的 `Mathlib/Algebra/Homology/SpectralSequence/` 只有 `Basic.lean`、`ComplexShape.lean`
   （同调复形层的谱序列骨架），**没有** Grothendieck / Leray 谱序列；Aglib 的 `SerreLeray` 是导出范畴传输，不是 `E₂` 模型。
4. **`H^q(X, 𝒪_X)` 对 `q ≥ 1`**：`X` 侧只证了 `H⁰`（`weierstrassH0_equiv_pushSheafH0`、`weierstrassH0_eq_one`）。
   （`q ≥ 0` 的 `Sheaf.H` 在 `X` 上**可定义**，但无一条 `q ≥ 1` 的求值定理。）
5. **纤维 `h¹`**：`h¹(𝒪_{E_b}) = 1`（对一切支，含奇异/非约化）无陈述；纤维的 `0 → 𝒪(−3) → 𝒪 → 𝒪_E → 0`（或加权版的 `𝒪(−6)`）无陈述。
6. **相对 Serre 对偶 / `π_*ω_{X/B} = 𝒪_B(3)`**：只有卡级 `ω_{X/B} ≅ 𝒪_X`（仿射底、光滑卡），无 `π_*ω_{X/B}` 的层陈述，
   更无 `(R¹π_*𝒪_X)^∨ ≅ π_*ω_{X/B}`。
7. **`ω_X ≅ 𝒪_X` 的整体陈述**（CY 条件）：prose（`sec2.tex:60`），非定理——相邻条目 `01-pic-surjectivity.md` §1 也这么记。
8. **`X ≅ Proj(… )` 的整体同构**：prose（`sec6.tex:85`）。

### 2.3 五个指针的逐条核对：**docstring / 定义 / 定理**三分（防止把 prose 读成已证）

五个指针全部命中，但**没有一条把 `R⁰`／`R¹` 编码成关于 `π` 的 Lean 定理**。逐条：

| # | 位置（逐字核对） | 它是 docstring 还是 Lean 对象 | 判定 |
|---|---|---|---|
| 1 | `WeierstrassSnapperNS.lean:41–44`（模块 docstring）：「`weierstrassCY3EulerChi k a b` is defined from the actual `projectiveEulerChar` of the pushforward summands `R⁰π_* 𝒪_X(aσ + bH) = 𝒪(b) ⊕ ⨁_{j=2}^a 𝒪(b - 3j)` (and `R¹π_* 𝒪_X = 𝒪(-3)` for `a = 0`, extended to `a < 0` by Serre duality `χ(-D) = -χ(D)` on the CY3)」；同文件 L73–76：「**the Leray spectral sequence computing `weierstrassCY3EulerChi` directly from `CategoryTheory.Sheaf.H` on `weierstrassCY3 k hf hg` itself are not constructed here**: those depend on T2-a (`R^i π_*` as derived pushforward on the glued nine-chart scheme `X_{f,g}`) and 3-fold Chow/intersection infrastructure absent from `Aglib`」 | **纯 docstring**。附近唯一的 Lean 对象是**定义**：L413 `weierstrassR0EulerChi`、L420 `weierstrassCY3EulerChiNonneg`（`a = 0` 分支写的是 `χ(𝒪(b)) − χ(𝒪(b−3))`）、L429 `weierstrassCY3EulerChi`；定理只有 L457/L471 的多项式恒等式与 `WallCY3Intersection.lean:355` 的 HRR 相等 | 「Leray 形状」在本仓是**欧拉特征的定义**（数值公式），**不是关于 `π` 的定理**；`R⁰`／`R¹` 两条断言是 docstring 里的期望，无声明编码 ✔（= §2.2 第 2 条） |
| 2 | `WeierstrassSigmaH0Sheaf.lean`（PR #83）L97 `weierstrassPushSummand`、L107 `weierstrassPushSheaf = ⨁ …`、L116 `weierstrassPushSheafH0`；模块 docstring L11 与 **L59–70**：「we do not construct `R⁰π_* 𝒪_X(Dσ) ≅ 𝒪_B ⊕ ∑_{j=2..D} L^{-j}` as an isomorphism of module sheaves on `X` … **The graded pushforward identity itself … is not re-proved here** … **Only degree `0` is treated; higher direct images and `H^q` for `q > 0` are not**」 | 分级推前在 PR #83 是**在底 `B` 上给定的定义对象**（biproduct of twisting sheaves），`weierstrassSigmaH0_eq_pushSheafH0`／`weierstrassPushSheafH0EquivSections`（L53–55）只接**0 次**（Čech 秩 ↔ `Sheaf.H⁰` ↔ `Γ`） | ✔ 与 §2.2 第 4 条一致。**分级恒等式在 PR #83 是输入、在 PR #98 才是定理**（见 #5） |
| 3 | `WeierstrassRelativeStructure.lean:101–113`「**Prose left open (honest scope note): item 4 `π_* O(1) ≅ O ⊕ L⁻² ⊕ L⁻³`**」：未证；缺 (a) 一般底上 `P(𝒪_B⊕L²⊕L³)` 的**相对 `Proj`**（Aglib 的 `twistingSheaf` 只在 `ProjectiveSpace R ι` 上，本仓模型是 `scheme W = Proj (grading W)` over `Spec R`，`L` 平凡）；(b) 「relative Proj pushforward / graded-piece comparison over a general base, which is not available as a theorem in Mathlib v4.34.1 or Aglib at the pinned revision」 | 明确的 **honest scope note（prose）** | **直接佐证 §4.6 (O1)**：同一批缺失的相对-Proj 基建同时挡住 `π_*𝒪_P(1)` 的层分解与 `bundleScheme ≅ Proj`（进而 `IsProper π`）。注意对象不同：这里是**射影丛 `P` 的 `𝒪_P(1)`**，不是 `X` 的 `𝒪_X(dσ)`（后者 PR #98 已闭合） |
| 4 | `WeierstrassSchemeDemarkingModel.lean:2559`「## 4. Global weighted `𝒪_P(1)` pushforward decomposition (closing open item 4 on `ℙ²_k`)」内真正证的是：`BundleO1TwistGlobal k m d`（L2811，`𝒪_P(1)⊗p_P^*𝒪(d)` 的加权线性型 `α(X/Z)+β(Y/Z)+γ`，带 `u_{ij}^d` 与 `(X_j,Y_j,Z_j)=(u_{ij}^{2m}X_i,u_{ij}^{3m}Y_i,Z_i)` 的粘合）与 **`bundleO1TwistGlobalEquiv`（L2995）`≃ₗ[k]` `CechTwistGlobal k d × CechTwistGlobal k (d−2m) × CechTwistGlobal k (d−3m)`** | **整体截面的模线性等价**（`Γ` 层），配合 `baseUnitZPow`（L2562）、`CechTwistGlobal`（L2612）作可计算输送 | 「closing item 4」是**截面层**的关闭，且是 **`P` 的 `𝒪_P(1)`**、**非**层同构：§2.2 第 1、8 条与 (O1) 不变 |
| 5 | `WeierstrassPushforwardIso.lean`：`pushforwardFwd (d n) : ⨁ 𝒪_B(pushTwist d n o) ⟶ π_*𝒪_X(dσ+nH)`（L2029，**真层态射**，靶是 `Scheme.Modules.pushforward π`）；`fwdTuple_injective`（L2251）／`fwdTuple_surjective`（L2697）；`weierstrassPushforwardIso`（L2794）经 `PresheafOfModules.isoMk` + `SheafOfModules.fullyFaithfulForget.preimageIso` 组装 | **定理**（PR #98） | 指针里的 `pushforwardFwd_bij_on_chart` 实为 `fwdTuple_injective`/`fwdTuple_surjective`，且对**任意开 `V`** 而非只对卡：`π_*𝒪_X(dσ+nH) ≅ ⨁ 𝒪_B(n−3·poleOrder o)` 是**真层定理** ✔ |

**小结（这轮核对改了什么）**：§2.2 的八条**一条不减**；把「docstring 已声明 `R¹π_*𝒪_X = 𝒪(−3)`」这一常见误读钉死为 **prose**；
新增一条**措辞 bug**：L43–44 把 `R¹π_*𝒪_X = 𝒪(−3)` 说成「for `a = 0`」，**缺了「`a ≥ 1` 时 `R¹π_*𝒪_X(aσ+bH) = 0`」这句**——而缺的这句恰是 HRR 与 Leray 的数值接口（见 §4.2′，它也能被数值强制）；
新增一条**佐证**：相对-Proj 基建的缺失是全仓性的（#3），不只挡 `IsProper π`。

---

## 3 证明草图（编号步骤，每步点名标准定理）

约定：`[R]` 已证、`[S]` 标准定理、`[D]` 本文推导、`[H]` 诚实假设。
**第 1–3 步只补"假设"，不动几何内容；第 4–8 步是 `R^q` 的实质；第 9–11 步是 Leray。**

### Step 1（L1，真性）：`π` 真

1.1 `ι : X ⟹ P` 是真闭浸入 `[R]`（`weierstrassIncl_isClosedImmersion`）。Mathlib：
`IsClosedImmersion f ↔ IsProper f ∧ Mono f`（`AlgebraicGeometry/ZariskisMainTheorem.lean:393`），且
`[IsFinite f] → IsProper f`（`Morphisms/Proper.lean:69`），`IsProper` 对复合乘法封闭（同文件:58–67）。
故只需 `IsProper (bundleProj k 3)`：`P = bundleScheme k m ⟶ p2Base k`。

1.2 `p2Base k ≅ ProjectiveSpace k (Fin 3)`（`p2BaseIsoProjectiveSpace`，`[R]`）；`P` 是 `ℙ²`-丛
`ℙ_B(𝒪 ⊕ 𝒪(6) ⊕ 𝒪(9))`。因 `IsProper` 对**目标** Zariski 局部（`Proper.lean:77`），把目标限制到一张
基卡 `D_+(s_i)` 上：此时 `baseElem k i i = 1`、`bE = 1`，三张纤维卡 `(i,0)/(i,1)/(i,2)` 的转移单位
退化成**标准 `ℙ²` 比值**（`bundleChartToOverlap` 的 `bE^{weightExp m q.2}·bU^{weightExp m (…)}·fV` 中
`bE=bU=1`），于是 `π⁻¹(D_+(s_i))` 就是 `ℙ²_{k[s,t]}` 上的闭子概形 `V(W_i)`。
1.3 因此只需 `ℙ²_{k[s,t]} → Spec k[s,t]` 真（Mathlib/Aglib 的 `ProjectiveSpace.toSpec` 真性实例，
仓库已包成 `projSpaceOver_isProper`（`[R]`）；该实例本身来自 Aglib 的 `ProjectiveSpace`），
再用 `X ⊂ ℙ²` 的闭浸入 → 有限 → 真，与复合。**（`[D]` + 工程缺口：需要证明 3 卡粘合 = `Proj`，见 §4.6 (O1)）**

### Step 2（L2，平坦性）：`π` 平坦

`Flat` 对源与目标都 Zariski 局部，故只需在 9 张卡上验证 `k[s,t,a,b]/(W_{i,α})` 对 `k[s,t]` 平坦；
逐卡一步初等代数即可（`[D]`，可用仓库的 `isFlat_monicQuotient`（`Rules/CartierDivisorRuleInstance.lean:662`）
与 `affWeierstrassPoly_monic`（`WeierstrassAffPoleBound.lean:173`）把"monic ⇒ 平坦"做成一行）：

* **`α = 2`（`z=1`，仿射 Weierstrass 卡）**：`W = x₃² − x₂³ − f x₂ − g` 对 `x₃` **monic（2 次）**
  ⟹ 商环以 `{1, x₃}` 为基**自由秩 2** 于 `k[s,t,x₂]` ⟹ 平坦于 `k[s,t,x₂]` ⟹ 平坦于 `k[s,t]`。
  与仓库 docstring「`AdjoinRoot` 的秩 2 自由基」（`WeierstrassAffPoleBound`）完全一致。
* **`α = 1`（`y=1` 卡）**：`W = x₃ − x₂³ − f x₂ x₃² − g x₃³` 对 `x₂` **monic（3 次）**（首项 `−x₂³`）
  ⟹ 自由秩 3 于 `k[s,t,x₃]` ⟹ 平坦。
* **`α = 0`（`x=1` 卡）**：`W = x₂² x₃ − 1 − f x₃² − g x₃³`。**不是** monic，但恒等式
  `1 = x₃·(x₂² − f x₃ − g x₃²)` 说明 `x₃` 在商环中**可逆**，故商环 `≅ k[s,t,x₂,x₃,x₃⁻¹]/(x₂² − x₃⁻¹ − f x₃ − g x₃²)`，
  以 `{1, x₂}` 为基自由秩 2 于 `k[s,t,x₃,x₃⁻¹]` ⟹ 平坦。

结论：`Flat π` `[D]`（仓库未立此实例）。

### Step 3（L3，有限表示）

每张卡是 `MvPolynomial (Fin 4) k` 模一个**主理想**（`weierstrassIdeal_compat` `[R]`），
即 `k[s,t,a,b]/(W)` 是有限表示 `k`-代数且 `k[s,t] → 商环` 是有限型；9 张卡覆盖 ⟹
`LocallyOfFinitePresentation π`（`[D]`，需要把 9 卡覆盖的有限型数据拼成 `LocallyOfFinitePresentation`）。

### Step 4（L4）：`R^qπ_*𝒪_X = 0`（`q ≥ 2`）

4.1 **标准定理 [S]**：设 `π : X → B` 真、有限表示，纤维的维数 ≤ `d`，则 `R^qπ_*F = 0` 对 `q > d`
（EGA III 4.1.5「形式函数定理」+ 其关于 `R^q` 的推论；同型陈述见 Hartshorne III.11「形式函数定理」及
「relative dimension ⇒ `R^q = 0`」一条；**编号未联网核对**）。
4.2 本例 `d = 1`（纤维是平面三次曲线，Step 6 的 `h⁰, h¹` 计算本身也给出 `H^q(E_b,𝒪) = 0, q ≥ 2`），
故 `R^qπ_*𝒪_X = 0`（`q ≥ 2`）。
4.3 **便宜的替代（无需形式函数定理）**：每根纤维有 3 张仿射卡覆盖，Čech 复形长度为 `0 → C⁰ → C¹ → C² → 0`
即止，故 `H^q(E_b,𝒪_{E_b}) = 0`（`q ≥ 2`）**逐纤维**平凡（`[D]`，与仓库 PR #106 两卡 Čech 同型）。
但要把"逐纤维消失"升为**层**消失，仍需 4.1 或等价机器（`need R^q` 物件本身）。**这是 (L4) 的诚实成本点。**

### Step 5（纤维 `h⁰`/`h¹`）：平面三次曲线的上同调

在 `ℙ²_{κ(b)}` 上取 `W_b = y²z − x³ − f(b)xz² − g(b)z³ ≠ 0`（因 `y²z` 项恒在），`k[x,y,z]` 是域
⟹ `W_b` 是**非零因子**，得 Koszul 短正合列（**特征无关**，`[S]`）

$$
0 \longrightarrow \mathcal O_{\mathbb P^2}(-3) \xrightarrow{\ \cdot W_b\ } \mathcal O_{\mathbb P^2} \longrightarrow \mathcal O_{E_b} \longrightarrow 0 .
$$

长正合 + `ℙ²` 的线丛上同调（`h⁰(𝒪)=1`、`h⁰(𝒪(−3))=0`、`h¹(𝒪)=h¹(𝒪(−3))=0`、`h²(𝒪)=0`、
`h²(𝒪(−3))=h⁰(𝒪)^∨=1`；仓库用 `p2_eulerChar_twisting_int`（一切 `m ∈ ℤ`，`[R]`）+ `h⁰/h¹`  vanish
即可在**任意域**上给出 `h²(𝒪(−3)) = 1`）给出

$$
h^0(\mathcal O_{E_b})=1,\qquad h^1(\mathcal O_{E_b})=1,\qquad \chi(\mathcal O_{E_b})=0,\qquad p_a(E_b)=1 .
$$

**关键点（任务问的："`h¹ = 1` 是否对奇异支一致？"）**：**是，且只需 `W_b` 非零因子**，
与 `E_b` 是否约化、是否有节点 (I₁)/尖点 (II)/三重线无关——因为 `W_b ≠ 0` 恒真。这一步**不是**
"光滑椭圆曲线 `h¹=1`"的推广技巧，而是**算术亏格恒为 1**：`χ(𝒪_{E_b}) = 1 − 1 + 0 = 0` 与
`p_a = (3−1)(3−2)/2 = 1`。**（`[D]`；仓库无此陈述，§4.6 (O5)。）**

> **模型注意**：若把纤维读成加权平面 `ℙ(1,2,3)` 里的加权三次曲线，对应序列是
> `0 → 𝒪(−6) → 𝒪 → 𝒪_E → 0`，需要加权射影空间的线丛上同调（`H¹(𝒪(m))=0` 一切 `m`、
> `H²(𝒪(m)) ≅ H⁰(𝒪(−m−6))^∨`，Dolgachev, *Weighted projective varieties*，**特征 0**）；
> 答案同样是 `h⁰=h¹=1`。按 §1.1 的三张卡读法（`x=1, y=1, z=1` 标准去齐次化），纤维是**普通**平面三次曲线，
> 上面的 `𝒪(−3)` 版本成立且**特征无关**；两条读法给出同一对数字，但形式化前必须先钉死读法（(O9)）。

### Step 6（L5 与 `R⁰` 局部自由）

6.1 层同构 `π_*𝒪_X(dσ+nH) ≅ 𝒪_B(n) ⊕ ⊕_{j=2}^{d}𝒪_B(n−3j)` 已是**定理** `[R]`
（`weierstrassPushforwardIso`，PR #98）。取 `d=0`：索引型 `Option ↥(Finset.Icc 2 0)` 是**单元型**
（`Finset.Icc 2 0 = ∅`），`pushTwist 0 0 none = 0`，故 `π_*𝒪_X ≅ 𝒪_B`。
（仓库没把这个特化单独包一句，但它是 `weierstrassPushforwardIso_zero 0` 的直接推论 `[D]`。）
6.2 与纤维计算的一致性：`π_*𝒪_X ⊗ κ(b) = H⁰(E_b, 𝒪_{E_b}) = k`（Step 5）✓。
6.3 **Grauert 侧面** `[S]`：`π` 真、平坦、有限表示（Steps 1–3），`h⁰(E_b, 𝒪_{E_b}) = 1` 常数
⟹ `π_*𝒪_X` 局部自由秩 1 且基变换同构（Grauert 定理；Hartshorne III.12.9【编号未联网核对】；
EGA III 7.5 / 7.7.5【同上】；Aglib 已形式化的那一类是 `higherDirectImageFlatBaseChangeMap_isIso_app`
——注意 Aglib 的版本要求**基变换** `[Flat j]`，不是"常秩 ⇒ 局部自由"的 Grauert，方向不同）。
6.4 **`R⁰` 的另一条独立路线（免 Grauert）**：`h⁰(X,𝒪_X) = 1` 已由 `weierstrassH0_eq_one`（`d=0`）证出，
而 `H⁰(X,𝒪_X) ≅ H⁰(B, π_*𝒪_X)` 是 Aglib 的 `moduleCohomologyPushforwardMap_bijective_zero`（`R⁰` 的 Leray 边态射
双射）`[R]`。"`h⁰` 常值 + `B` 既约 + 纤维整 (Step 5 的 `[R]` 版 `weierstrass_fibreIntegralAt`)"
⟹ `π_*𝒪_X ≅ 𝒪_B` 的 Stein 分解/半连续路线也可以补上（`[D]`，需 `π` 真）。

### Step 7（L6）：`R¹π_*𝒪_X ≅ 𝒪_B(−3)` 是**线丛**

三条互相独立的论证，**全部给出同一答案**：

* **(a) 秩（Grauert / EGA III 7.9.4）** `[S]`：对真平坦有限表示相对曲线族，
  `χ(𝒪_{E_b}) = h⁰ − h¹` 常值（`= 0`，Step 5），局部自由秩满足 `rk R⁰ − rk R¹ = χ`。
  由 `rk R⁰ = 1`（Step 6）得 `rk R¹ = 1`：`R¹π_*𝒪_X` **局部自由秩 1**，即线丛。
  （"常 `h⁰` + 常 `h¹` ⇒ `R¹` 局部自由且基变换同构"正是 Grauert 定理的另一半；
  Hartshorne III.12.9/12.11【编号未联网核对】，EGA III 7.5.5 + 7.7.5 + 7.9.4【同上】。）
* **(b) 相对对偶** `[S]`：对平坦真 Gorenstein 相对曲线 + 线丛 `F`，
  `(R¹π_*F)^∨ ≅ (π_*ω_{X/B}⊗F^{-1})`（Grothendieck 对偶 / 相对 Serre 对偶；Hartshorne III.7 是光滑投影情形，
  相对版见 EGA III 7.11 / Deligne, *Cohomologie à supports propres*【编号未联网核对】）。
  取 `F = 𝒪_X`：`R¹π_*𝒪_X ≅ (π_*ω_{X/B})^∨`。
* **(c) Hodge 丛的值** `[D]`（只用仓库有的两条 `[R]`）：
  `ω_{X/B} = π^*L`（`sec2.tex:60` 的 prose；卡级形式化 `ω_{X/B}≅𝒪_X` 在仿射底上一致，因 `L|Spec R = 𝒪`），
  其中 `L = 𝒪_B(3) = ω_{ℙ²}⁻¹`（`P` 的坐标底扭 `(0, 2m, 3m)`；`W ∈ H⁰(P, 𝒪_P(3)⊗π^*L⁶)`，
  `ω_P = 𝒪_P(−3)⊗π^*L⁻⁶`，伴随给 `ω_X = 𝒪_X`，故 `ω_{X/B} = ω_X⊗π^*ω_B⁻¹ = π^*L`）。
  于是 `π_*ω_{X/B} = π_*π^*𝒪_B(3) = 𝒪_B(3)`（投影公式 / 结构层），故
  $$
  R^1\pi_*\mathcal O_X \;\cong\; \bigl(\pi_*\omega_{X/B}\bigr)^\vee \;=\; \mathcal O_B(-3)\;=\;L^{-1}.
  $$
  与 (b)(a) 三条路一致。
* **(d) 第四条（纯仓库、无对偶）** `[R]`：`σ^*𝒪_X(σ) = 𝒪_B(−3)`（`weierstrassSigmaP2_pullback_sigma`）。
  在 Gorenstein 相对曲线 + 截面 `σ ≅ B` 的伴随里 `ω_{X/B}|_σ = ω_{σ/B}⊗N^*_{σ/X} = N^*_{σ/X}`，
  而 `N_{σ/X} = 𝒪_X(σ)|_σ`，故 `ω_{X/B}|_σ ≅ 𝒪_B(3)` ⟹ `L = 𝒪_B(3)`（与 (c) 相合），
  再交给 (b) 得 `R¹π_*𝒪_X = 𝒪_B(−3)`。**这条把仓库唯一的 `σ`-拉回定理与 `R¹` 直接钉在一起，是最省检验的接口。**

### Step 8（`R¹` 的扭转版）

8.1 对 `d = 0`、`D = nH = π^*𝒪_B(n)`：**投影公式** `[S]`
`R¹π_*(π^*𝒪_B(n)) ≅ R¹π_*𝒪_X ⊗ 𝒪_B(n)` ⟹ `R¹π_*𝒪_X(nH) ≅ 𝒪_B(n−3)`。
8.2 对 `d ≥ 1`：纤维上 `D_b = 𝒪_{E_b}(d·σ(b))` 的次数 `= d ≥ 1`（因 `H|_{E_b} = 𝒪_{E_b}` 次数 0，
`σ(b)` 是 1 个点），而亏格 1 曲线上 `deg > 0 ⇒ H¹ = 0`（Serre 对偶 + `deg(−D) < 0` ⟹ `h⁰ = 0`）`[S]`。
⟹ `H¹(E_b, 𝒪_X(D)|_{E_b}) = 0` 对**一切** `b`，且由上半连续（仓库 PR #106 的 `isOpen_setOf_lt_fibreH0`/`isClosed_setOf_le_fibreH0` 是它的**代数核**；`[R]`）
左下集穷尽 ⟹ `R¹π_*𝒪_X(dσ+nH) = 0`（`[S]` 基变换 + Nakayama；等价说法：真基变换定理的"零 fibre ⇒ 零层"方向）。

### Step 9（L7）：Leray 谱序列的假设

**定理 [S]**（Grothendieck 谱序列；EGA III 0₁₂.?.?、Stacks Project「Leray spectral sequence」条目；
Hartshorne 无此定理的完整陈述，只有 III.8 的导出函子谱序列机器【编号未联网核对】）：
对概形间的态射 `π : X → Y`、`𝒪_X`-模（任意层），有
`E₂^{p,q} = H^p(Y, R^qπ_*F) ⇒ H^{p+q}(X, F)`。**这条本身只需要 `π_*` 与 `Γ` 左正合、纤维有足够内射**，
**不需要**真性/平坦性/有限表示。
真性、平坦性、有限表示（Steps 1–3）在本用例里被用在**别处**：
(i) `R^qπ_*𝒪_X` 相干/局部自由/基变换（Steps 6–8）；(ii) `R^q = 0 (q ≥ 2)`（Step 4）；
(iii) 各 `(p,q)` 项的有限维。
**因此 (L7) 的技术门槛不是谱序列，而是 `E₂` 页的求值。** 这是本条目最重要的成本判断。

### Step 10：`E₂` 页（`F = 𝒪_X`）

`dim B = 2` ⟹ `p ∈ {0,1,2}`；相对维数 1 + Step 4 ⟹ `q ∈ {0,1}`。代入 Steps 6–7：

* `q = 0`：`R⁰π_*𝒪_X = 𝒪_B` ⟹ `H⁰(ℙ²,𝒪)=k`，`H¹(ℙ²,𝒪)=H²(ℙ²,𝒪)=0`。
* `q = 1`：`R¹π_*𝒪_X = 𝒪_B(−3)` ⟹ `H⁰(𝒪(−3))=0`，`H¹(𝒪(−3))=0`，`H²(𝒪(−3))=k`（`= H⁰(𝒪(0))^∨`）。

故 `E₂` 页非零项**只有两项**：

$$
E_2^{0,0}=k \quad(\text{total }0),\qquad E_2^{2,1}=k\quad(\text{total }3).
$$

（都不用引入符号混淆：`E₂` 全表其余为 0。）受害于 `d_r : E_r^{p,q} → E_r^{p+r,q-r+1}`：
`(0,0)` 的一切靶 `(r,1−r)`（`r=1: (1,0)=0`；`r=2: (2,−1)=0`）为 0；`(2,1)` 的一切靶 `(2+r,2−r)`
（`r=1: (3,1)` 越界；`r=2: (4,0)` 越界）为 0。⟹ **`E₂ = E_∞`，谱序列退化**。

### Step 11（L7 的推论）：`h^i(X,𝒪_X)` 与 `χ`

由退化（收敛为有限过滤，总次数 0 与 3 各一格）：

$$
H^0(X,\mathcal O_X)=k,\quad H^1(X,\mathcal O_X)=H^2(X,\mathcal O_X)=0,\quad H^3(X,\mathcal O_X)=k .
$$

等价地写 Leray 的（两步）长正合（只需两列，不需整个谱序列）：

$$
\begin{aligned}
0&\to H^1(B,\pi_*\mathcal O_X)\to H^1(X,\mathcal O_X)\to H^0(B,R^1\pi_*\mathcal O_X)\to H^2(B,\pi_*\mathcal O_X)\\
&\to H^2(X,\mathcal O_X)\to H^1(B,R^1\pi_*\mathcal O_X)\to H^3(X,\mathcal O_X)\to H^2(B,R^1\pi_*\mathcal O_X)\to H^4(X,\mathcal O_X)=0 .
\end{aligned}
$$

逐项代入 Step 10 的数：`0 → 0 → H¹(X) → 0` 给 `H¹(X) = 0`；`0 → H²(X) → 0` 给 `H²(X)=0`；
`0 → H³(X) → k → 0` 给 `H³(X)=k`。`χ(𝒪_X) = 1 − 0 + 0 − 1 = 0`。

一般 `D = aσ+bH`（`a ≥ 1`）：`R¹π_*𝒪_X(D)=0`（Step 8.2）+ `R^q=0 (q≥2)` ⟹ Leray 退化到
`H^i(X,𝒪_X(D)) ≅ H^i(B, π_*𝒪_X(D)) = h^i(𝒪_B(b)) + Σ_{j=2}^{a} h^i(𝒪_B(b−3j))`；
`D = bH`：`H^i(X,𝒪_X(bH)) ≅ H^i(B,𝒪(b)) ⊕ H^{i−1}(B,𝒪(b−3))`（`i ≥ 1`）。

---

## 4 一致性检查与障碍（这是本条目最可检验的产出）

### 4.1 检查 A：`π_*𝒪_X ≅ 𝒪_B` 与 `h⁰ = 1` 三路吻合

* 层侧：`weierstrassPushforwardIso` at `(d,n)=(0,0)` ⟹ `π_*𝒪_X ≅ 𝒪_B` `[D]`（若要把 "`Option ↥∅` 单元型" 洗掉，只需一行 `Finset.Icc 2 0 = ∅`）。
* 上同调侧：`weierstrassH0_eq_one` 给 `h⁰(X,𝒪_X(dσ)) = 1`（一切 `d : ℕ`），与
  `h⁰(B,𝒪_B ⊕ ⊕_{j=2}^d 𝒪_B(−3j)) = 1 + 0 = 1`（`weierstrassPushSheafH0_eq_one`，`[R]`）逐位吻合。
* 纤维侧：`h⁰(E_b,𝒪) = 1`（Step 5）与 Grauert 的局部自由秩 1 吻合 ✓。

### 4.2 检查 B：`R¹π_*𝒪_X = 𝒪_B(−3)` 的**数值指纹**（最强的一条）

仓库的 `weierstrassCY3EulerChiNonneg`（`WeierstrassSnapperNS.lean:420`）在 `a = 0` 分支**显式**写的是

$$
\chi(X,\mathcal O_X(bH)) \;=\; \chi(\mathbb P^2,\mathcal O(b)) - \chi(\mathbb P^2,\mathcal O(b-3)) .
$$

手算：`χ(𝒪(b)) = (b+2)(b+1)/2`，`χ(𝒪(b−3)) = (b−1)(b−2)/2`，差 `= [(b²+3b+2) − (b²−3b+2)]/2 = 3b`。
即 `χ(𝒪_X(bH)) = 3b` 是**线性**的——而**没有** `R¹` 项时它是二次的 `(b+2)(b+1)/2`。

* 与仓库闭式 `2χ = 3a³−3a²b+ab²−a+6b` 在 `a=0` 一致：`2χ = 6b` ⟹ `χ = 3b` ✓（`weierstrassCY3EulerChi_eq_poly`，`[R]`）。
* 与 `06-hodge-diamond.md` §0 的观察一致（该文也把"线性"标为 `R¹π_*𝒪_X=𝒪(−3)` 的指纹）。
* **反推**：这条 `−χ(𝒪(b−3))` 项只能是 `−χ(B, R¹π_*𝒪_X⊗𝒪(b))`，即**必有** `R¹π_*𝒪_X = 𝒪_B(−3)`；
  换成 `𝒪_B(−d)`（`d ≠ 3`）或任何秩 `≥ 2` 的局部自由层，都会破坏 `2χ = 6b` 这条恒等式。

**结论：仓库的欧拉特征公式与"`R¹π_*𝒪_X = L⁻¹ = 𝒪_B(−3)` + 高次消失 + Leray 退化"三件套是双向一致的；
任何一侧改动都会立刻打破 `weierstrassCY3EulerChi_eq_poly`。这是一条真正可检验的一致性检验，并且它通过。**

### 4.2′ 二次 / 线性落差的判决：**不是错，是 `R¹` 的指纹；缺的只是 docstring 的一句**

设 Leray 两列成立（Steps 4–8、Step 11）。对 `D = bH`：

$$
\chi(X,bH)=\underbrace{\chi\bigl(B,\pi_*\mathcal O_X\otimes\mathcal O(b)\bigr)}_{=\ \chi(\mathbb P^2,\mathcal O(b))\ \text{(L5, }a=0\text{ branch)}}-\chi\bigl(B,R^1\pi_*\mathcal O_X\otimes\mathcal O(b)\bigr).
$$

HRR／闭式 `[R]`（`weierstrassCY3EulerChi_eq_poly k 0 b : 2χ = 6b` ⟹ `χ(X,bH) = 3b`）两式相减，**对一切 `b ∈ ℤ`**：

$$
\chi\bigl(B,\;R^1\pi_*\mathcal O_X\otimes\mathcal O_B(b)\bigr)\;=\;\frac{(b+2)(b+1)}{2}-3b\;=\;\frac{(b-1)(b-2)}{2}\;=\;\chi\bigl(\mathbb P^2,\mathcal O_B(b-3)\bigr).\tag{$\ast$}
$$

**判决（三种可能逐一排除）**：

* **不是符号错**：`H = π^*𝒪_B(1)`（`pushTwist d n none = n`）、`R⁰ = 𝒪_B`（L5）、`χ(ℙ²,𝒪(b)) = (b+2)(b+1)/2`（`p2_eulerChar_twisting_int`）都由 `[R]` 钉死；`(∗)` 右端算出来**正好**是 `χ(𝒪(b−3))`。
* **不是 `χ` 指错对象**：`weierstrassCY3EulerChi` 是 `χ(X,𝒪_X(aσ+bH))` 的**定义**（docstring L42–44 与 L429 一致），而 `a = 0` 分支**本来就含** `−χ(𝒪(b−3))` ⟹ 仓库的定义与 `[R]` 闭式从头到尾一致。
* **不是 `H` 的定义错**：`b = 1` 时 `(∗)` 右端 `= 0`，`χ(X,H) = χ(𝒪(1)) = 3` ✓（闭式 `6·1/2 = 3`）；`b = −1` 时 `χ(𝒪(−1)) = 0`、`(∗)` 右端 `= 3` ⟹ `χ(X,−H) = −3` ✓（Serre 对偶 `weierstrassCY3EulerChi_neg`）。

**需要更正的只有措辞**（这条对论文有用）：只读 `R⁰` 分解（docstring L43 前半句）时 `a = 0` 会算出**二次**的 `(b+2)(b+1)/2`，与闭式的**线性** `3b` 直接冲突——所以
**「`R¹π_*𝒪_X(aσ+bH) = 0`（`a ≥ 1`）」不能省**（docstring 只写「`R¹π_*𝒪_X = 𝒪(-3)` for `a = 0`」，缺这句）。建议把 `WeierstrassSnapperNS.lean:42–44` 改成：

> `R⁰π_*𝒪_X(aσ+bH) = 𝒪_B(b) ⊕ ⨁_{j=2}^{a}𝒪_B(b−3j)`（`a ≥ 0`）；`R¹π_*𝒪_X(nH) = 𝒪_B(n−3)`；`R¹π_*𝒪_X(aσ+bH) = 0`（`a ≥ 1`）；`R^qπ_*𝒪_X = 0`（`q ≥ 2`）。

论文 `sec6.tex:99`／`sec7.tex:127` 若出现「`χ` 等于 `R⁰` 直和的 `χ`」的写法，应在 `a = 0` 处显式补 `−χ(𝒪(b−3))`，否则读者算成二次、与 `2χ = 3a³−3a²b+ab²−a+6b` 打架。

**附加收获：`(∗)` 把 `R¹` 的唯一性也钉死（L6 的第四条独立路线，且不用相对对偶）**：

1. `b ↦ χ(B, R¹π_*𝒪_X ⊗ 𝒪(b))` 是 ℙ² 上凝聚层的 Hilbert 多项式；`(∗)` 说它 `= b²/2 − (3/2)b + 1`。ℙ² 上秩 `r`、`c₁ = c` 的向量丛其 Hilbert 多项式为 `r(b²/2 + 3b/2 + 1) + c\,b + (常数)`，对比 `b²`、`b` 的系数 ⟹ **`r = 1` 且 `c₁ = −3`**。
2. 与 Step 7(a) 的局部自由（Grauert）合用，ℙ² 上线丛由次数唯一决定 ⟹ **`R¹π_*𝒪_X ≅ 𝒪_B(−3)`**。此路只用 `[R]`（`p2_eulerChar_twisting_int` + `weierstrassCY3EulerChi_eq_poly`）+ Leray 两列 + Grauert，**不碰相对对偶、不碰 `π_*ω_{X/B}`**。
3. `a ≥ 1`：`weierstrassR0EulerChi_eq_poly`（`[R]`）说 `χ(𝒪(b)) + Σ_{j=2}^{a}χ(𝒪(b−3j))` **恰等于** `(3a³−3a²b+ab²−a+6b)/2`；并入 HRR 后得
   `χ(B, R¹π_*𝒪_X(aσ+bH)) = 0` 对一切 `b`、一切 `a ≥ 1`（注意投影公式已把 `R¹π_*𝒪_X(aσ+bH)` 写成 `R¹π_*𝒪_X(aσ) ⊗ 𝒪_B(b)`）
   ⟹ `R¹π_*𝒪_X(aσ+bH) = 0`（`a ≥ 1`）。**即上面那句"缺的措辞"同样被数值强制。**

（`(∗)` 只用到 Leray 两列 + `R^q = 0 (q ≥ 2)`；不走 Leray 时改走 Step 7 的相对对偶或 `σ^*𝒪_X(σ) = 𝒪_B(−3)` + 伴随，四条路给同一答案。）

### 4.3 检查 C：Leray 的 `h^{0,q}(X)` 与 HRR 契约、Hodge 对称

* Leray 给出 `h⁰(X,𝒪_X) = 1`、`h¹ = h² = 0`、`h³ = 1`（Step 11）。
* HRR：在 `X` 为 `ω_X ≅ 𝒪_X` 的 Calabi–Yau 三重态射时，`χ(𝒪_X) = 0`（因为 `h³(𝒪_X) = h⁰(ω_X) = h⁰(𝒪_X) = 1`
  —— Serre 对偶在 `n = 3`、`ω_X = 𝒪_X` 下给出 `H³(𝒪_X) = H⁰(ω_X)^∨`）。仓库闭式在 `(a,b)=(0,0)` 给 `2χ = 0` ⟹ `χ(𝒪_X) = 0` `[R]`，**吻合** ✓。
* Hodge 对称：`h^{3,0} = h⁰(ω_X) = 1`（需 `ω_X ≅ 𝒪_X`，`[H]`：prose 层），`h^{0,3} = h³(𝒪_X) = 1`（Leray，`[D]`）⟹ `h^{3,0} = h^{0,3}` ✓。
* `h^{1,0} = h^{0,1} = h¹(X,𝒪_X) = 0`、`h^{2,0} = h^{0,2} = h²(X,𝒪_X) = 0`（Leray `[D]`；与 `06-hodge-diamond.md` §0 菱形一致）。
  **注意**：`h^{0,q}` 这一整条（`q = 0..3`）是 Leray 的产出；`h^{p,0}`（`p=1,2`）的相等是 Hodge 对称
  （特征 0、光滑投影）这条**`[S]`+`[H]`**（需要 `X` 光滑或 `k = ℂ` 的 Hodge 理论）。两者**不是**同一层的事，
  所以检查 C 只主张 `h^{0,q}` 一侧由 Leray 严格算出，另一侧要 Hodge 理论。

### 4.4 检查 D：数值类上的 `K_X ≡ 0`

不必知道 `ω_X ≅ 𝒪_X` 的整体同构，数值类 `K_X` 就能从仓库已有定理钉死：

* `K_X·H² = deg ω_{X/B}|_{E_b} = deg ω_{E_b} = 0`（`p_a = 1`，Step 5）。
* `K_X·σ·H = (K_X|_σ)·h = (K_B − σ|_σ)·h`（伴随）`= (−3h + 3h)·h = 0`，用仓库定理
  `σ^*𝒪_X(σ) = 𝒪_B(−3)` `[R]`。
* 两个曲线类 `F = H²` 与 `C = σ·H` 生成 `N₁(X)`（在仓库的 `ℤσ⊕ℤH` 格模型里），而下降配对左右非退化
  （`numericalPairing_N1_left_injective` / `…_right_injective`，PR #94 `[R]`）⟹ `K_X ≡ 0` 数值上。（`[D]`，一条干净的独立核对。）

再看仓库 Snapper–Kleiman 数是否自洽：由 `σ|_σ = 𝒪_B(−3)`：
`σ³ = ∫_{ℙ²}(−3h)² = 9`、`σ²H = ∫_{ℙ²}(−3h)h = −3`、`σH² = deg σ^*h² = 1`、`H³ = 0`（`dim B = 2`）
——**逐条等于** `weierstrassSnapper_sig_cube` / `…_sig_sq_H` / `…_sig_H_sq` / `…_H_cube` 的 `9, −3, 1, 0` `[R]`。
即：`σ^*𝒪_X(σ) = 𝒪_B(−3)` 这条定理**同时**解释了 `R¹π_*𝒪_X = 𝒪_B(−3)` 与四个交点数的符号。

### 4.5 检查 E：一般 `D = aσ+bH` 的 `χ` 两路合流

* Leray（Step 11）+ Step 2 的 `χ(𝒪)` 值：`χ(X,D) = χ(B, R⁰) − χ(B, R¹)`。
  对 `a ≥ 1`：`R⁰` 项 `= χ(𝒪(b)) + Σ_{j=2}^{a} χ(𝒪(b−3j))`，`R¹` 项 `= 0`；
  对 `a = 0`：`χ(𝒪(b)) − χ(𝒪(b−3))`。**这逐字就是** `weierstrassCY3EulerChiNonneg` 的定义 `[R]`。
* 闭式：`2χ = 3a³−3a²b+ab²−a+6b` `[R]`。
* Wall HRR 契约：`12χ = 2D³ + c₂·D`，其中 `D³ = 9a³−9a²b+3ab²`（`weierstrassSnapperTriple_eq`）、
  `c₂·D = −6a+36b`（`weierstrassSecondChern`），故 `12χ = 18a³−18a²b+6ab²−6a+36b = 6·(3a³−3a²b+ab²−a+6b)`
  ——与闭式**一致**，仓库已证为定理 `weierstrassRiemannRochEuler_eq` / `weierstrass_hrr_check` `[R]`。

**手算抽样（三路必须同值）**

| `(a,b)` | Leray 两列（`R⁰`/`R¹`） | 闭式 `2χ` | `χ` | 直读 |
|---|---|---|---|---|
| `(0,0)` | `χ(𝒪)=1`, `−χ(𝒪(−3))=−1` | `0` | `0` | `h⁰=1, h³=1` ✓ |
| `(0,1)` | `χ(𝒪(1))=3`, `−χ(𝒪(−2))=−0` | `6` | `3` | `3b` ✓ |
| `(1,0)` | `χ(𝒪)=1`（`R¹=0`）, `Icc 2 1 = ∅` | `2` | `1` | `h⁰(X,𝒪_X(σ))=1`（`[R]`）✓ |
| `(2,0)` | `χ(𝒪)+χ(𝒪(−6)) = 1+10` | `22` | `11` | `h⁰=1`（其余 `h¹=0,..` 项由 `H^i(𝒪(−6))` 补足）✓ |
| `(0,−1)` | `χ(𝒪(−1))=0`, `−χ(𝒪(−4))=−3` | `−6` | `−3` | Serre 对偶 `χ(−H) = −χ(H) = −3`（`weierstrassCY3EulerChi_neg`）✓ |

（`χ(𝒪(−6)) = (−4)(−5)/2 = 10`，`χ(𝒪(−4)) = (−2)(−3)/2 = 3`，`χ(𝒪(−2)) = 0`，皆由 `p2_eulerChar_twisting_int` `[R]`。）

### 4.6 障碍清单（诚实，编号）

* **(O1) `π` 的 `IsProper` 不在仓库，且不能直接套 `projSpaceOver_isProper`。**
  9 卡粘合 `bundleScheme` 与 `Proj` / `ProjectiveSpace` 的整体同构是 prose（`sec6.tex:85`）。
  Step 1 的两条修补路：(i) 证 `bundleScheme k m ≅ Proj(⊕ Sym)` 再用 Aglib 的真性；
  (ii) 逐基卡把 3 卡粘合认成 `ℙ²_{k[s,t]}`（`bE=bU=1` 时转移就是标准比值），再搬 `projSpaceOver_isProper`。
  两者都要"3 卡 gluing = `Proj`"的粘合引理（仓库有 `p2BaseIsoProjectiveSpace` 这一先例，但那是 `ℙ²` 本身不是 `ℙ²`-丛）。
  **仓库自己已把这一条的根因写明**：`WeierstrassRelativeStructure.lean:101–113` 的 honest scope note 说
  「一般底上 `P(𝒪_B⊕L²⊕L³)` 的**相对 `Proj`** 没有，Aglib 的 `twistingSheaf` 只在 `ProjectiveSpace R ι` 上，
  且 relative Proj pushforward / graded-piece comparison over a general base 在 Mathlib v4.34.1 与 Aglib pinned revision
  都**不是定理**」——同一缺基建同时挡住 `π_*𝒪_P(1)` 的层分解与 `IsProper π`（见 §2.3 #3）。
* **(O2) `Flat π` 不在仓库。** Step 2 给出逐卡的自由性论证（α=2 秩 2、α=1 秩 3、α=0 用 `x₃` 可逆化到秩 2），
  三条都是"monic ⇒ 平坦"的初等事实（仓库 `isFlat_monicQuotient` 已有），成本低但未做。
* **(O3) `LocallyOfFinitePresentation π` 不在仓库。** 逐卡主理想 + 有限型，需 9 卡拼装。
* **(O4) `R^q` 的层机器（核心缺口）。** Mathlib 无 `R^q f_*`；Aglib **有**
  `(pushforward f).rightDerived n` 与 `derivedPushforwardPlus`（`Cohomology/Functoriality/Pushforward.lean:37`）
  以及平坦基变换 `higherDirectImageFlatBaseChangeMap_isIso_app`。于是 (L4)/(L6) 的形式化路线是：
  `R^n` 物件现成，缺的是（a）`R^q=0 (q ≥ 2)`（纤维维数/形式函数定理，仓库与 Aglib 均无），
  （b）`R^n` 与 `Sheaf.H^n` 的对接（Aglib 有 `rightDerivedSingleHomologyIso`，即 single 的 `R^n` ↔ 同调，
  这已很接近），（c）`R¹` 的具体取值。
* **(O5) 纤维 `h⁰ = h¹ = 1` 无陈述。** 需 `0 → 𝒪(−3) → 𝒪 → 𝒪_E → 0`（或加权版的 `𝒪(−6)`）与
  `h²(𝒪(−3)) = 1`。仓库有 `p2_eulerChar_twisting_int`（一切 `m`）但没有 `h¹(𝒪(m)) = 0` 的通例
  （只有零散的 vanish 引函，如 `projectiveSpace_twist_h0_vanishing_of_neg`），所以这条要补几步。
* **(O6) 特征与 `k`-一般性。** 仓库现有 `R⁰` 侧结论**全部对任意域**（`[Field k]`，`weierstrassPushforwardIso`
  与 `weierstrassH0_eq_one` 的变量块 `WeierstrassPushforwardIso.lean:176` 只有 `[Field k]`）。
  本文件的 Step 5（普通 `ℙ²` 读法）同样**特征无关**；只有换成**加权 `ℙ(1,2,3)` 读法**才需要特征 0 的加权上同调。
  Step 7(b) 的相对对偶与 Step 10 的 Leray 都**不**需要特征假设（只需 `[S]` 那一层）。
  Hodge 对称（检查 C 的另一半）**需要**特征 0 + 光滑，这是 `[S]+[H]`。
* **(O7) Leray 谱序列本身无库。** Mathlib `SpectralSequence` 只有 `Basic`/`ComplexShape`；
  Aglib `SerreLeray(.Edge)` 是导出范畴里的 Serre-类传输（**"五点/边态射"形态**，不是 `E₂` 页模型）。
  **成本关键观察**：本条目所有数字（L7 的结论）只需**两列**的 Leray 长正合（Step 11 那个 7 项序列），
  不需要完整 `E₂` 谱序列。若按"两列"落地，形式化门槛骤降（Aglib 的 `SerreLerayEdge` 已经就是这个形态）；
  只有想陈述"`E₂^{p,q}` 退化"这样的命题才需自建谱序列模型。
* **(O8) `π_*𝒪_X ≅ 𝒪_B` 未单独包装**（`weierstrassPushforwardIso` at `d=0` 的一行特化）。
* **(O9) 纤维模型的判读未钉死。** 三张纤维卡的三方程（`y²z−1−fz²−gz³`、`z−x³−fxz²−gz³`、`y²−x³−fx−g`）
  是普通 `ℙ²` 的标准去齐次化，但整仓从未声明"纤维 `= V(W_b) ⊂ ℙ²`"（更没有与 `Proj` 模型的同构）。
  形式化 Step 5 前必须先立这条（否则 `0 → 𝒪(−3) → 𝒪 → 𝒪_E → 0` 无对象可用）。
* **(O10) `Scheme.Modules.pushforward` 与 PR #106 的 Čech 层是两套。** 前者是 Mathlib 的层函子
  （`weierstrassPushforwardIso` 用的就是它）；后者是逐卡/两卡 Čech 模（`TwoChartCech.Sections`）。
  `R¹` 的陈述必须先决定用哪一套；本文件建议用前者（对象已有、Aglib `R^n` 也挂在它上面）。

### 4.7 对"`π` 是不是真的 proper/flat"的直接回答

* **proper**：在**仓库可用的方案层**意义下**未证**；但在数学上无误，且以 Step 1.2–1.3 的方式是**例行**的
  （闭浸入 + `ℙ²`-丛投影 + `IsProper` 的 Zariski 局部/复合）。真正缺的是"`bundleScheme ≅ ℙ²`-丛的 Proj 模型"那一条桥。
* **flat**：**未证**，但 Step 2 给出**逐卡自由**的强形式（比"平坦"更强：每张卡环是某个多项式环上的自由模），
  因此本文件认为这条是**零风险**的补做项。
* **finitely presented**：同 (O3)。

### 4.8 对"`h¹(𝒪_E) = 1` 是否对奇异支一致"的直接回答

**是**，Step 5 只用到 `W_b` 是非零因子（恒真：`y²z` 项恒在），与 `E_b` 的类型（光滑 / `I₁` 节点 / `II` 尖点 / 非约化）无关。
数值证据：`χ(𝒪_{E_b}) = 0`（`p_a = 1`）⟹ `h⁰ = 1`, `h¹ = 1`。**唯一前提**是纤维必须真的是某个 `ℙ²`（或 `ℙ(1,2,3)`）里的三次超曲面，
即 (O9)。若纤维被误认成别的模型（比方说"某个非平面的 3 次曲线"），`h¹` 可能跳——所以 (O9) 不是形式主义而是实质前提。

---

## 5 可入 `paper30b\sec7.tex` 的段落（3–10 行，中文，可直接采用）

> **`R¹π_*𝒪_X`、Leray 与 `h^{0,q}(X)`（prose 定位）。** 已有 `π_*𝒪_X(dσ+nH) ≅ 𝒪_B(n)⊕⊕_{j=2}^{d}𝒪_B(n−3j)`（PR~\#98）在 `d=0` 给 `π_*𝒪_X ≅ 𝒪_B`；
> 纤维（平面三次曲线）由 `0 → 𝒪(−3) → 𝒪 → 𝒪_E → 0` 得 `h⁰=h¹=1`、`p_a=1`（与纤维奇异性无关），
> 故 Grauert／同调与基变换（EGA III §7.5、Hartshorne III.12）给 `R¹π_*𝒪_X` 为**线丛**，
> 再由相对对偶 + `σ^*𝒪_X(σ) = 𝒪_B(−3)`（PR~\#97）或 Hodge 丛 `π_*ω_{X/B} = 𝒪_B(3)` 得 `R¹π_*𝒪_X ≅ 𝒪_B(−3) = L⁻¹`——
> 这与本仓欧拉特征公式**双向一致**（`a=0` 分支正是 `χ(𝒪(b))−χ(𝒪(b−3)) = 3b`，动 `R¹` 即破坏 `2χ = 3a³−3a²b+ab²−a+6b`，PR~\#94）。
> 把 Leray `E₂^{p,q}=H^p(B,R^qπ_*𝒪_X)` 写出（真、平坦、有限表示；相对维数 1 给 `R^q=0,\ q≥2`），
> `E₂` 只有 `E₂^{0,0}=k` 与 `E₂^{2,1}=k` 两项、无微分可打，故退化，给 `h^{0,q}=(1,0,0,1)` 与 `χ(𝒪_X)=0`
> ——`\S\ref{sec:hodge}` 菱形中标 `[R]+[D]` 的那一圈即来自此，与 HRR 契约及 `h^{3,0}=h^{0,3}` 不冲突。
> **顺带一条措辞更正**：`a = 0` 时若只写 `R⁰` 分解会算出二次的 `χ(𝒪(b)) = (b+2)(b+1)/2`，与闭式的线性 `3b` 冲突；
> 差值恰为 `χ(B, R¹π_*𝒪_X⊗𝒪(b)) = (b−1)(b−2)/2 = χ(𝒪(b−3))`，故 `R¹π_*𝒪_X = 𝒪_B(−3)` 与「`a ≥ 1` 时 `R¹ = 0`」两句都不可省
> （`WeierstrassSnapperNS.lean:41–44` 的 docstring 现缺后者）。
> **未做（三条）**：`π` 的 `IsProper/Flat/LocallyOfFinitePresentation`（`bundleScheme ≅ Proj` 的桥未搭）、`R^q(q≥1)` 层机器与 `R^q=0(q≥2)`、
> Leray 本身（本仓依赖 Aglib 已有 `rightDerived` 与平坦基变换，Mathlib 无谱序列模型；所需数字只需**两列** Leray 长正合，不必自建 `E₂`）。

---

## 6 形式化成本（估计，含依赖与风险）

| # | 组件 | 依赖 | 估计 | 风险 |
|---|---|---|---|---|
| 1 | `bundleScheme k m ≅ Proj`（3 卡/9 卡粘合 = 射影丛） | `p2BaseIsoProjectiveSpace` 先例、Aglib `ProjectiveBundle` | **1–3 周** | 中：需要粘合 + `Proj` 双向态射 |
| 2 | `IsProper π`（由 1 + `projSpaceOver_isProper` + 闭浸入） | 1、Mathlib `Proper` 封闭性 | **3–5 天** | 低 |
| 3 | `Flat π`（9 卡逐卡自由） | `isFlat_monicQuotient`、`Module.Flat` 复合 | **3–5 天** | 低 |
| 4 | `LocallyOfFinitePresentation π` | 逐卡主理想 + 9 卡拼装 | **3–5 天** | 低 |
| 5 | `π_*𝒪_X ≅ 𝒪_B`（`d=0` 特化） | `weierstrassPushforwardIso` | **1 行** | 无 |
| 6 | 纤维模型 `E_b = V(W_b) ⊂ ℙ²` + `0 → 𝒪(−3) → 𝒪 → 𝒪_E → 0` | (O9)；Mathlib 短正合层列 + 长正合 | **1–2 周** | 中：模型判读 |
| 7 | `h⁰(E_b,𝒪)=h¹(E_b,𝒪)=1`（任意域、任意支） | 6、`p2_eulerChar_twisting_int`、`projectiveSpace_twist_h0_vanishing_of_neg` | **1–2 周** | 低–中：要补 `h¹(𝒪(m))=0` 通例 |
| 8 | `R¹π_*` 物件 + `R¹π_*𝒪_X ≅ 𝒪_B(−3)` | Aglib `rightDerived`、Grauert（**无库**）或相对对偶（**无库**）+ `σ^*𝒪_X(σ)=𝒪_B(−3)` / Hodge 丛 | **2–6 周** | **高**：Grauert 与相对对偶都不是库定理，可能要自建 |
| 9 | `R^q = 0 (q ≥ 2)` | 形式函数定理（**无库**）或 Čech 长度 2 的schema 版 | **1–3 周** | 中–高 |
| 10 | Leray：**两列长正合**形态 | Aglib `SerreLerayEdge`（导出范畴形态，已很接近） | **1–3 周** | 中：把 `Sheaf.H` 侧接上 Aglib 导出范畴 |
| 11 | Leray：完整 `E₂` 谱序列模型 | 自建 `SpectralSequence`（Mathlib 只有骨架） | **2–4 月** | **很高**；**本条目不需要**（见 (O7)） |
| 12 | 汇总：`h^{0,q} = (1,0,0,1)`、`χ(𝒪_X)=0` | 8、9、10 | **3–5 天** | 低 |
| 13 | 修正 `WeierstrassSnapperNS.lean:41–44` docstring（补「`R¹(aσ+bH) = 0`，`a ≥ 1`」+ `R^q=0 (q≥2)`） | 无 | **0（纯文字）** | 无 |
| 14 | 相对-`Proj` 基建（`P(𝒪⊕L²⊕L³)` over 一般底） | 无库（`WeierstrassRelativeStructure.lean:101–113` 已列缺口） | **1–3 月** | **高**；第 1、2 项与 `π_*𝒪_P(1)` 的共同上游 |

**合计（不含 11）**：约 **2–4 个月**人力 + 一轮 PR；**若只做"可陈述的 `R¹` + 两列 Leray"，最短路径约 6–10 周，
风险集中在第 8 项**（Grauert / 相对对偶无库）。**若做 11，则翻倍以上且 ROI 很低**（11 不产出 12 之外的任何新数字）。
第 13 项是**零成本、纯文字**的修正，建议与下一轮 PR 一并做（它修的是论文可被读者算出来的表面矛盾，见 §4.2′）。
第 14 项是第 1、2 项的上游共同依赖；若它落地，`π_*𝒪_P(1)` 与 `IsProper π` 一并解决。

---

## 7 引用与标准定理清单（编号一律离线记忆，**未联网核对**）

* **[S] 1** Leray / Grothendieck 谱序列：`E₂^{p,q} = H^p(Y, R^qπ_*F) ⇒ H^{p+q}(X,F)`。
  出处：Grothendieck, *Sur quelques points d'algèbre homologique*（Tohoku Math. J. 1957）§2.1；
  EGA III（`Publ. IHÉS` 11, 1961）第 0₁₂ 章的谱序列机器；Stacks Project「Leray spectral sequence」条目；
  Weibel *An Introduction to Homological Algebra* 5.8。**Stacks Tag 号与 EGA 小节号本文未核对**（禁网）。
* **[S] 2** 同调与基变换 / Grauert：EGA III §7.5（`cohomologie et changement de base`，§7.5.5 的 `h⁰`
  常值 ⇒ `R⁰` 局部自由 + 基变换；§7.7/§7.8 的有限性；§7.9.4 的 `R^q` 局部自由）；
  Hartshorne *Algebraic Geometry* III §12（Thm 12.9 = Grauert，Thm 12.11 = cohomology and base change）；
  Mumford *Abelian Varieties* §5。**小节号按记忆给出，未核对**——引用时以 "EGA III §7.5–7.9 /
  Hartshorne III.12 / Mumford AV §5" 这种粗粒度写法最安全。
* **[S] 3** 形式函数定理 + 相对维数上界：EGA III §4.1.5（形式函数定理）与 §4.2 的推论
  （纤维维数 ≤ `d` ⇒ `R^q = 0`，`q > d`）。**同上，未核对。**
* **[S] 4** 相对 Serre 对偶 / Grothendieck 对偶：Hartshorne III.7（光滑投影情形）+ EGA III §7.11 /
  Deligne, *Cohomologie à supports propres*（SGA 4 XVII）。**未核对。**
* **[S] 5** 投影公式：Hartshorne III.8.3 / EGA III 0₁₂ 投影公式。**未核对。**
* **[S] 6** Koszul / 超曲面的 `0 → 𝒪(−d) → 𝒪 → 𝒪_E → 0`：Hartshorne II.8 / III.5（`ℙ^n` 的线丛上同调）。
* **[S] 7** 加权射影空间的线丛上同调（若采 `ℙ(1,2,3)` 读法）：Dolgachev, *Weighted projective varieties*
  （LNM 956）§1；**特征 0 假设**。
* **[S] 8** Hodge 对称 `h^{p,q} = h^{q,p}`：需要 `k = ℂ`（或特征 0）与光滑投影；本条目只在检查 C 用到。
* **[R]** 见 §2.1 表（带 PR #）；**[D]** 本文件 §3–§4 的推导；**[H]** 见 (O1)、(O9) 与检查 C 的 `ω_X ≅ 𝒪_X`。

---

## 8 待办（若要把本条目从 prose 变成 Lean）

0. **零成本、纯文字（建议立刻做）**：把 `StringTheory/WeierstrassSnapperNS.lean:41–44` 的 docstring 补成
   `R⁰π_*𝒪_X(aσ+bH) = 𝒪(b) ⊕ ⊕_{j=2}^a 𝒪(b−3j)`（`a ≥ 0`）、`R¹π_*𝒪_X(nH) = 𝒪(n−3)`、**`R¹π_*𝒪_X(aσ+bH) = 0`（`a ≥ 1`）**、
   `R^qπ_*𝒪_X = 0`（`q ≥ 2`）——因为按现措辞，读者在 `a = 0` 处会从 `R⁰` 算出二次的 `χ` 而与闭式的线性 `3b` 打架（§4.2′）。
   同时在 `sec6.tex:99`／`sec7.tex:127` 补上 `−χ(𝒪(b−3))` 那一项。
1. 先做 **(O2)+(O3)+(O8)**（三条都是一周内、零风险）——立刻消掉 `FutureWork.md:85,166` 里关于
   "`π` 的几何假设"的一半措辞。
2. 再做 **(O1)**（`bundleScheme ≅ Proj`）+ `IsProper π`；它的上游是 §6 表第 14 项（相对-`Proj` 基建，
   仓库已在 `WeierstrassRelativeStructure.lean:101–113` 记为缺口）——**先评这套基建值不值**，因为它是
   `π_*𝒪_P(1)` 与 `IsProper π` 的共同天花板。
3. 然后 **(O9)+Step 5**（纤维模型 + Koszul）——这是 `R¹` 的全部几何内容。
4. 最后 **(O4)+(O7 两列)**（`R¹` 物件 + 两列 Leray）——把 `h^{0,q}` 与 `χ(𝒪_X)` 立为定理。
5. 完整 `E₂` 谱序列模型**建议不做**（(O7)），除非将来要陈述"`E₂` 退化"本身。

# 10 — 两个完整自然语言证明：`Pic` 收缩 `r`；`R¹π_*𝒪_X = 𝒪_B(−3)` 与两列 Leray

> **项目** `id5463/birkar-2612-25799-problem6`；Weierstrass 椭圆 CY3 `X_{f,g} → B = ℙ²_k`，`y²z = x³ + f x z² + g z³`。
> **本文件**：自然语言（非 Lean）**两个自足证明**，中文行文 + LaTeX。
> **写入者已读**：`t4-proofs/01-pic-surjectivity.md`（339 行）、`02-r1-pushforward-leray.md`（655 行）、`00-conditional-proofs.md` §1（L86–505）/ §4（L1162–1517）、`06-hodge-diamond.md`（沿用其标签约定）。
> **写入者已核**（本轮亲核，非转抄）：
> * 仓库 `I:\birkar-local`，`git rev-parse --short HEAD` = `f5f6f026`；469 个 `.lean` 文件。
> * 依赖 Aglib 源码在盘：`I:\birkar-local\.lake\packages\Aglib`，`git rev-parse --short HEAD` = `4f65be4e`。
> * Mathlib `d13f23b7`（`I:\ref-mathlib`）本轮只按 `02` 的引述使用，**未**重核。
> **未**修改任何 Lean 文件；**未**运行 `lake`/`lean`；**未**联网（教科书/Stacks 编号一律按离线记忆给出，标「未联网核对」）。
>
> **证据标签**：**[R]** 仓内已证 Lean 声明（给 `文件:行`）；**[A]** Aglib 已证（给 `文件:行`）；**[D]** 本文由 [R]/[A] 推出（含手算）；**[S]** 经典标准定理（仓库与 Aglib 均无）；**[H]** 诚实几何假设（缺口）。

---

## §0 结论（一句话 + 关键新事实）

**一句话**：两件事都成立且**无新几何**——(1) `Pic(X)→⁺ℤ²` 的**收缩** `r(P)=(P·F,\ P·ℓ+3P·F)` 无条件可构造、`r∘weierstrassPicHom=id`，而"满射 / `Pic(X)≅ℤ²`"**为假**（反例 `k=ℂ, f=0, g=cq³`，见 §1.8）；(2) `R¹π_*𝒪_X ≅ 𝒪_B(−3)` 有四条互相独立的路线，两列 Leray 给 `h^i(X,𝒪_X)=(1,0,0,1)` 与 `χ(𝒪_X)=0`，与仓库自己的 `χ` 闭式和 HRR 契约双向一致。

**本轮亲核出的关键新事实（相对 `01`/`02` 的增量，全部有 `文件:行`）**

1. **Aglib 的"常 `h⁰` ⇒ `R⁰` 自由"（Grauert）不再是库缺口**：`Cohomology/Proper/Grauert.lean:37`
   `moduleCohomology_free_of_isLocallyConstant_of_proper`（`R` Noetherian reduced local，`IsProper f`，`M` 相干 + `relativeFlat`，
   `IsLocallyConstant (moduleFiberCohomologyDimension f M q)` ⇒ `Module.Free R (Sheaf.H (moduleAddSheaf X M) q)`）。
   配套：相干与基变换 `Proper/LocalCriterion.lean:46,60,76`、`χ` 局部常值 `Proper/EulerCharacteristic.lean:39,53`、
   `h^q` 上半连续 `Proper/Semicontinuity.lean:40,53`、秩一开集 `Proper/RankOneOpen.lean:56,90,97`、
   **纤维消失 ⇒ 层消失** `Proper/FiberVanishing.lean:49`（EGA III 7.7.5 的"零 fibre ⇒ 零层"方向）、
   纤维上同调维数 `Cohomology/Modules/Fibers.lean:40` `moduleFiberCohomologyDimension`（字面就是 `finrank_κ(p) H^q(fibre, M|fibre)`）。
   **这些在仓库里 0 次使用**（§2.9 的 grep）。因此 `02` §6 表第 8、9 项（Grauert / 形式函数）的成本应下调。
2. **Aglib 的曲线次数同态对 `Pic` 只覆盖"正则（光滑）曲线"**：`curveDegree`（`Curves/LineBundleDegree.lean:62`，要 `Properties X`，
   而 `Curves/Core.lean:84` 显示 `Properties` 含 `Smooth`）与 `picardDegree`（`Curves/Picard/DivisorInverse.lean:314`，要
   `[∀ x : ClosedPoint X, IsDiscreteValuationRing (stalk x)]`，变量块 L308–311）。**任意（可能奇异）整曲线**上 Aglib 只有
   `degDiv`/`divisorClassDegree`（`Curves/Picard/Degree.lean:54,88`，配合定理 `properCurveProductFormula`，
   `Curves/Picard/Degree/ProperCurveProductFormula.lean:39`），其上是**因子类群** `Divisor ⧸ principal`，接到 `PicardGroup`
   的桥 `divisorPicardEquiv`（`DivisorInverse.lean:286`）**仍要闭点 DVR 茎**。⟹ 见 §1.6（对 (H5) 的实质更正）。
3. **char 2 下该模型每根纤维几何奇异**：本文新算（§1.7）——`p = 2` 时 `∂W/∂y ≡ 0`，奇点恰是 `x²=f(b), y²=g(b)`，
   在 `k̄` 上恒有解 ⟹ **不是几何光滑**（`σ(b)` 仍光滑，故收缩不受影响）；char 3 时 `Δ(b)≠0 ⟺ f(b)≠0 ⟺ 纤维光滑`。这直接决定 §1.6 的取纤维策略。
4. **`01` §4.1 反例的"`rank Pic(X) ≥ 3`、`MW ⊇ E₀(ℂ)` 无限"是错的**：该族是常族的**二次挠（quadratic twist）**，
   覆盖 `C = {u² = q} ⊂ ℙ¹-丛` 是**双覆盖 ℙ² 沿光滑六次的 K3 曲面**，`Alb(C)=0` ⟹ 截面必为常截面 ⟹
   `MW = E₀[2] = (ℤ/2)²`（**有限、全挠**）。正确的结论是 **`Pic(X) ≠ ℤ²`（多出挠类）、秩仍 2**；要 `rank ≥ 3` 须另用非挠截面机制（§1.8(b)）。
   顺带：`01` §4.1 的缩放指数错误（应为 `u²=q(b)`）已在 `00` 附录 C.2.2 更正，本文 §1.8 采纳并逐行重算。
5. **`02` §4.2′ 的 Hilbert 多项式常数项需更正**：ℙ² 上秩 `r`、`c₁=c` 的向量丛 `χ(E(b)) = r·χ(𝒪(b)) + c b + χ(E) − r`
   （不是 `+χ(E)`）；比对 `(b²−3b+2)/2` 得 `r=1, c₁=−3, χ(E)=1`（原先的"常数项 ⇒ `χ(F)=1`"结论正确但推导差一个 `−r`）。
6. **`02` §3 的路线 (a)/(d) 有一步没写明**：`rk=1, c₁=−3` 与形状假设 `R¹ = 𝒪(−m) ⇒ m=3` 都**不需要** `Pic(ℙ²_k) ≅ ℤ`，
   但"把 `R¹` **认成** `𝒪_B(−3)`（线丛同构）"在纯数值路线上需要 `twistClassHom_p2` **满射**（仓库只有单射
   `WeierstrassPushforwardIso.lean:2924`）；走 (b)/(c)（相对对偶 + Hodge 丛）则不需要。见 §2.5 的四路线表。
7. **行号小更正**：`shortCurveScheme_isProper` 在 `WeierstrassProjective.lean:123`（非 125）；`projectiveEulerChar` 在
   `Cohomology/Projective/HilbertPolynomial/EulerCharacteristic.lean:65`（非 63）；`isFlat_monicQuotient`（`Rules/CartierDivisorRuleInstance.lean:662`）是 **private**，
   可用的公开件是 `weierstrassCubicPoly_quotient_flat`（同文件 `:691`）。
8. **平面三次纤维有两张仿射卡覆盖**（`z≠0` 的仿射部分 + `{z=0}∩E_b = V(−x³) ⊂ ℙ¹` 单点），故 Aglib 的**两卡** Čech 机器
   （`Cohomology/MayerVietoris/AffineComparison.lean:69` `twoAffine_isZero_rightDerived_add_two`、同目录 `FirstCohomology.lean:79,103`）
   可直接吃下 `H^q(E_b,𝒪)=0 (q≥2)` 与 `h¹` 的两卡余核计算——与仓库 PR #106 的 `TwoChartCech` 同型。

---

# Part 1 — `Pic(X_{f,g})` 的收缩 `r`（`residual5_hA'_of_pic_retraction`）

## 1.1 精确陈述

**记号**（全部取自仓库，不做改动）：`k` 为域（**含特征 2、3**）；`f, g : MvPolynomial (Fin 3) k`，`hf : f.IsHomogeneous 12`、`hg : g.IsHomogeneous 18`（**不**假设 `Δ = 4f³+27g² ≢ 0`，**不**假设纤维光滑，**不**假设 `k` 代数闭）。
`X := weierstrassCY3 k hf hg`（九张 `Spec k[s,t,a,b]/(W_{i,α})` 粘合）；`π := weierstrassPiP2 : X ⟶ B := ProjectiveSpace k (Fin 3)`；
`σ := weierstrassSigmaP2 : B ⟶ X`，`σ ≫ π = 𝟙`（`StringTheory/WeierstrassSchemeDemarkingModel.lean:4199`）；`H := π^*𝒪_B(1)`；
`ι := weierstrassPicHom k hf hg : ℤ × ℤ →⁺ PicardGroup X`（`StringTheory/WeierstrassLineBundles.lean:1406`，`def`），`(d,n) ↦ [𝒪_X(dσ+nH)]`，其中 `𝒪_X(dσ+nH) := weierstrassDivLineBundle k hf hg d n`（同文件 `:1395`）。
`PicardGroup X` 是 Aglib 的 `LineBundleClass X`（可逆层同构类，`AddCommGroup`）。

**仓库真正消费的假设**（逐字，`StringTheory/WeierstrassCY3DemarkingResidual5.lean:875`，PR #115）：

```lean
theorem residual5_hA'_of_pic_retraction (k : Type) [Field k] {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (r : PicardGroup (weierstrassCY3 k hf hg) →+ ℤ × ℤ)
    (hr : ∀ p : ℤ × ℤ, r (weierstrassPicHom k hf hg p) = p)
    {L' K' : PicardGroup (weierstrassCY3 k hf hg)}
    (h : weierstrassPicHom k hf hg (WeierstrassSnapperNS.wPolar 2) = L' + (K' + K')) :
    WeierstrassSnapperNS.wPolar 2 = r L' + (r K' + r K')
```

**命题 1（收缩存在，(S-split)）**。〔[D] + 缺口见 §1.6〕对任意域 `k`（含 `p=2,3`）与任意齐次 `(f,g)`（12/18 次），存在群同态
`r : PicardGroup X →⁺ ℤ × ℤ` 使 `∀ q : ℤ × ℤ,\ r (ι q) = q`。

**显式构造**：取 `k`-点 `b : Spec k ⟶ B`，`F := X ×_B Spec k`（纤维概形），`ι_F : F ⟶ X` 为其投影；
取坐标直线 `ι_ℓ : ℙ¹_k ⟶ B` 并令 `ℓ := σ ∘ ι_ℓ : ℙ¹_k ⟶ X`。定义
`φ_F := deg_F ∘ pullbackClass ι_F : Pic(X) →⁺ ℤ`，`φ_ℓ := deg_{ℙ¹} ∘ pullbackClass ι_ℓ : Pic(X) →⁺ ℤ`，
`r(P) := (φ_F(P),\ φ_ℓ(P) + 3 · φ_F(P))`。则 `r ∘ ι = id`，且 `r` **恰是 PR #94 的 Snapper–Kleiman 数值类映射**
`Pic(X) → N¹(X) = ℤ × ℤ`（§1.5）。

**英文（statement of what is proved here, not in Lean）.** Let `k` be a field (char. `2`, `3` allowed), `f ∈ k[x₀,x₁,x₂]₁₂`, `g ∈ k[x₀,x₁,x₂]₁₈`, `X = X_{f,g}`, `π : X → B = ℙ²_k`, `σ` the zero section, `H = π^*𝒪_B(1)`, and `ι = weierstrassPicHom`. **Claim.** There is a group homomorphism `r : Pic(X) →⁺ ℤ × ℤ` with `r ∘ ι = id`, given by `r(P) = (P·F, P·ℓ + 3 P·F)`, where `F = π^{-1}(b)` is a fibre and `ℓ ⊂ σ ≅ ℙ²_B` a line. No hypothesis on `Δ`, on smoothness, on `char k`, or on `k` being algebraically closed is used. **Non-claim.** `ι` is *not* surjective under these quantifiers (§1.8).

## 1.2 证明所需数据（逐条点名）

| 代号 | 内容 | 现状 |
|---|---|---|
| D1 | 纤维概形 `F = X ×_B Spec k` 与 `ι_F` | [H]，卡级方程 [R] |
| D2 | `IsProper π`（⇒ `IsProper (F → Spec k)`） | [H]（全仓无实例） |
| D3 | `F` 的 `IsIntegral`、`IsNoetherian`、`topologicalKrullDim F = 1` | 卡级 [R]，概形级 [H] |
| D4 | `ℓ ≅ ℙ¹_k` 且 `σ`、`ι_ℓ` 为闭浸入 | 部分 [R] |
| D5 | `deg_F : Pic(F) →⁺ ℤ`（`F` 整、真、1 维） | [A] 正则情形；**奇异情形见 §1.6** |
| D6 | `deg_{ℙ¹} : Pic(ℙ¹_k) →⁺ ℤ` 且 `deg 𝒪(1) = 1` | [A] |
| D7 | `H|_F ≅ 𝒪_F`、`𝒪_X(σ)|_F ≅ 𝒪_F(σ(b))`、`σ(b)` 为光滑 `k`-点 | [R]/[D] |
| D8 | `σ^*𝒪_X(dσ+nH) = 𝒪_B(n−3d)`（精确等式） | [R] |
| D9 | `ι` 单射 | [R] 无条件 |
| D10 | `r` = Snapper–Kleiman 数值类（对接 `weierstrassCurvePairing`） | [R] |

## 1.3 逐步证明

### Step 1（纤维作为概形；D1）
取 `k`-点 `b : Spec k ⟶ B`。仓库有 `weierstrassBasePt`（`StringTheory/WeierstrassFibreIrreducible.lean:268`）给出基卡上的 `k`-点机制；用 `b = [1:0:0]` 即可。令
`F := X ×_B Spec k`，`ι_F := pullback.fst π b : F ⟶ X`，`p_F := pullback.snd : F ⟶ Spec k`。
**依据**：Mathlib 的拉回存在性（`AlgebraicGeometry.Pullbacks`）。**缺口 G1**：仓库里纤维只以**集合** `π ⁻¹' {p}` 出现
（`weierstrassIsCurveX`，`WeierstrassCY3DemarkingResidual2.lean:517` 起）；`F` 作为**闭纤维概形**从未定义。

**卡级方程（即 `F` 的几何身份）** 〔[R]〕：`z ≠ 0` 卡（`α = 2`）上 `W = x₃² − x₂³ − f x₂ − g`（`weierstrassChartPoly_two`，
`WeierstrassFibreIrreducible.lean:227`），其在 `k`-点 `(s₀,t₀,·,·)` 处取值即 `b₀² − (a₀³ + f_i(s₀,t₀)a₀ + g_i(s₀,t₀))`
（`weierstrassChartPoly_two_eval4`，同文件 `:245`）。三张纤维卡 `(i,0)/(i,1)/(i,2)` 依次是
`y²z − 1 − f z² − g z³`、`z − x³ − f x z² − g z³`、`y² − x³ − f x − g`，
即普通 `ℙ²` 的 `x=1, y=1, z=1` 三卡的**去齐次化**。⟹ 每根纤维是 `ℙ²_{κ(b)}` 里的平面三次曲线
`E_b = V(W_b)`，`W_b = y²z − x³ − f(b) x z² − g(b) z³`。
**缺口 G1′**（比 G1 弱但要说清）：整仓**从未声明**"纤维 `= V(W_b) ⊂ ℙ²`"（`02` 的 (O9)），也没有与任何 `Proj` 模型的同构。

### Step 2（真性；D2）
需要 `IsProper (weierstrassPiP2 k 3 hf hg)`。三条输入：
(i) `weierstrassIncl : X ⟶ P` 是**闭浸入**（`WeierstrassSchemeDemarkingModel.lean:3881` 的 `weierstrassIncl` 与 `:3889` 的 `IsClosedImmersion` 实例 [R]），闭浸入 ⇒ 真；
(ii) `P = bundleScheme k 3` 沿 `bundleProj` 的投影：在每张基卡 `D₊(s_i)` 上 `bE = bU = 1`，三张纤维卡的转移单位退化成标准 `ℙ²` 比值，
故 `π⁻¹(D₊(s_i))` 是 `ℙ²_{k[s,t]}` 中的闭子概形 `V(W̄_i)`，而 `ℙ²_{k[s,t]} → Spec k[s,t]` 真（`Rules/WeierstrassFamilySlcAndLiteralA3.lean:119` `projSpaceOver_isProper` [R]）；
(iii) `IsProper` 对复合封闭、对目标 Zariski 局部封闭。
**依据**：[R] (i)+(ii) + [S]（闭浸入真；真性的复合/Zariski 局部性；Mathlib 已形式化其封闭性，命名见 `02` §3 Step 1，未联网核对）。
**缺口 G2（最贵的一格）**：`bundleScheme k m ≅ ℙ_B(𝒪 ⊕ 𝒪(2m) ⊕ 𝒪(3m))` 的**相对 `Proj` 桥**（"3 卡粘合 = `Proj`"）没有；
仓库自己在 `StringTheory/WeierstrassRelativeStructure.lean:101–113` 把同一条记成 honest scope note。同一条桥也挡 `IsProper π` 与 `π_*𝒪_P(1)` 的层分解。

### Step 3（平坦性；为 D2/D3 服务，**零风险**）
`Flat` 对源与目标都 Zariski 局部。九张卡上逐卡：
* `α = 2`：`W = x₃² − x₂³ − f x₂ − g` 对 `x₃` 首一（2 次）⟹ 商环以 `{1, x₃}` 为基**自由秩 2** 于 `k[s,t,x₂]` ⟹ 平坦；
* `α = 1`：`W = x₃ − x₂³ − f x₂ x₃² − g x₃³` 对 `x₂` 首一（3 次，首项 `−x₂³`）⟹ 自由秩 3 ⟹ 平坦；
* `α = 0`：`W = x₂² x₃ − 1 − f x₃² − g x₃³` 非首一，但恒等式 `1 = x₃(x₂² − f x₃ − g x₃²)` 使 `x₃` 在商环中可逆，
故商环 `≅ k[s,t,x₂,x₃,x₃⁻¹]/(x₂² − x₃⁻¹ − f x₃ − g x₃²)`，自由秩 2 ⟹ 平坦。
**依据**：`affWeierstrassPoly_monic`（`StringTheory/WeierstrassAffPoleBound.lean:173` [R]）与 `weierstrassCubicPoly_quotient_flat`（`Rules/CartierDivisorRuleInstance.lean:691` [R]，其内部用的 `isFlat_monicQuotient` 同文件 `:662` 是 **private**）。**缺口 G6**：9 卡拼装成整体 `Flat π`（纯工程）。

### Step 4（有限表示；D2 的配套）
每张卡是 `MvPolynomial (Fin 4) k` 模一个主理想（`weierstrassIdeal_compat`），即有限表现 `k`-代数且 `k[s,t] →` 商环有限型；九卡覆盖 ⟹ `LocallyOfFinitePresentation π`。**缺口 G7**（工程）。

### Step 5（整性与维数；D3）
* **整性** 〔[R]〕：`weierstrassAffineFibrePoly_irreducible`（`WeierstrassFibreIrreducible.lean:97`）与
  `weierstrassAffineFibreRing_isDomain`（`:104`）对**任意域、任意 `a,b ∈ k`**（含 `p=2,3`）证 `k[X] ↦ y²−x³−ax−b` 不可约 / 整；
  `weierstrassAffineFibreScheme_isIntegral`（`:215`）是卡级概形版；
  `weierstrassAffineCurvePoly_irreducible`（`:182`）、`weierstrassAffineCurveRing_isDomain`（`:190`）、
  `weierstrassAffineFibreScheme_irreducibleSpace`（`:206`）是 `Fin 2` 变量（`ℙ¹` 卡）版本。
  **投影闭合**：仿射三次曲线的闭包 = 平面三次曲线，只多一个点 `[0:1:0]` ⟹ 不可约；环是整环 ⟹ 约化 ⟹ **`IsIntegral` 对一切纤维（含节点 `I₁`、尖点 `II`、char 2 的野模型、以及 `Δ ≡ 0` 的退化支）都成立**。
* **`IsIntegral` 何时会失败（诚实说明）**：`IsIntegral` = 不可约 + 约化。上面的不可约性对**所有** `(a,b)` 成立，故**本模型下不失败**。真正会失败的是两个别的东西：
  (a) **几何整性 / 几何光滑性**（char 2，见 §1.7）；
  (b) **正则性**（`IsDiscreteValuationRing` 闭点茎）：节点/尖点纤维上失败——这正是 §1.6 的 G5 的要害。
  若换成**加权 `ℙ(1,2,3)` 读法**或**非 Weierstrass 的三次模型**（例如把 `W` 取成带重因子的 `(linear)²(linear)`），不可约性才会失败；本模型不会。
* **维数** 〔[A] 待实例化〕：`topologicalKrullDim F = 1`。Aglib 有生产者（`Curves/SmoothGeometry/*` 的
  `smoothClosedPointDimension`/`smoothFieldDimension`，见 `01` §2.1(4)）——但那些是**光滑**曲线上的；对奇异纤维用
  "整 + 真 ⇒ 1 维" 的替代（`TopologicalKrullDim` 对有限型整 1 维环）。**缺口 G3**（1–2 天）。
* **`IsProper (F → Spec k)`** 由 Step 2 + `IsProper` 的基变换稳定得到。

### Step 6（直线 `ℓ`；D4）
取坐标直线 `ι_ℓ : ℙ¹_k ⟶ B`（如 `{x₁ = 0}`，仓库有 `ProjectiveSpace k (Fin 2)`），令 `ℓ := σ ∘ ι_ℓ : ℙ¹_k ⟶ X`。
由于 `σ ≫ π = 𝟙`［R］，`ℓ` 是 `σ ≅ B` 里的直线。**缺口 G4**（1–2 天）：(i) `ι_ℓ` 是闭浸入；(ii) `σ` 是闭浸入（"有左逆 + `IsSeparated` ⇒ `Mono` ⇒ 闭浸入"）。两条仓库都没有。

### Step 7（次数同态；D5、D6）
* `deg_{ℙ¹}`：`ℙ¹_k` 光滑、真、几何连通 ⟹ Aglib 的 `Properties` 齐备，
  `curveDegree`（`Curves/LineBundleDegree.lean:62`）可用；`deg 𝒪(1) = 1` 由 `curveDegree_positiveLineBundle`
  （`Curves/Picard/PointDegree.lean:40`，`𝒪(p)` 对 `k`-有理点 `p` 的次数为 1）＋ `𝒪_{ℙ¹}(1) ≅ 𝒪(p)`。
* `deg_F`：**分两种情形，见 §1.6**。光滑纤维：`curveDegree` 直接用。奇异纤维：Aglib 现成件**不够**（这是本文对 `01` 的实质更正），
  要么走 §1.6 的方案 B（`χ` 定义次数），要么把 §1.7 的 "char 2 每根纤维都几何奇异" 作为必须面对的边界。**缺口 G5**。

### Step 8（两条泛函与在生成元上的取值；D7、D8）
定义 `φ_F := deg_F ∘ pullbackClass ι_F`、`φ_ℓ := deg_{ℙ¹} ∘ pullbackClass ι_ℓ`（复合两个 `AddMonoidHom`；
`pullbackClass` 的加法性用 Aglib 的 `pullbackClass_add`，`Modules/Invertible/PullbackTensor/Properties.lean:58`；
拉回可逆层仍可逆用 `pullback_locallyRankOne`，`Modules/Invertible/Pullback.lean`）。对 `q = (d,n)`：

$$\varphi_F(\iota(d,n))=\deg_F\bigl(\mathcal O_X(d\sigma+nH)|_F\bigr)=d\deg_F(\mathcal O_X(\sigma)|_F)+n\deg_F(\mathcal O_X(H)|_F).$$

* `𝒪_X(H)|_F`：`H = π^*𝒪_B(1)`，故 `𝒪_X(H)|_F = (π∘ι_F)^*𝒪_B(1) = b^*𝒪_B(1)`，而 `b : Spec k → B` 是 `k`-点 ⟹
  纤维是一维 `k`-向量空间 ⟹ `≅ 𝒪_F` ⟹ **`deg_F = 0`**（用 `pullbackClass_comp` + `deg 𝒪_F = 0`）。
* `𝒪_X(σ)|_F ≅ 𝒪_F(σ(b))`：`σ` 是 Cartier 除子且 `F ⊄ σ`（`σ` 覆盖基，`F` 在基上是一点）⟹ 限制仍是 Cartier 除子；
  `σ(b) = [0:1:0]` 是 `F` 的 **`k`-有理点**（故 `weight = 1`，或直接 `[κ(σ(b)):k] = 1`）⟹ **`deg_F = 1`**。
  *光滑性（3 行代数，**特征无关**）*：`W = y²z − x³ − f x z² − g z³`，在 `(x,y,z)=(0,1,0)` 处
  `∂W/∂z = y² − 2fxz − 3gz² = 1 ≠ 0`（对一切 `p`，含 `p=2,3`）⟹ `σ(b)` 恒为光滑点。
  *（`σ` 的卡级局部方程 `u_i = x/y` 见 `weierstrassSigmaCocycle`，仓库 20 处引用。）*
⟹ **`φ_F(ι(d,n)) = d·1 + n·0 = d`**。

$$\varphi_\ell(\iota(d,n))=\deg_{\mathbb P^1}\bigl(\iota_\ell^*\sigma^*\mathcal O_X(d\sigma+nH)\bigr).$$
由 [R] 的**精确等式** `weierstrassSigmaP2_pullback_picHom : σ^*𝒪_X(dσ+nH) = 𝒪_B(n−3d)`
（`StringTheory/WeierstrassLineBundles.lean:1751`）得 `= deg_{ℙ¹}(ι_ℓ^*𝒪_B(n−3d)) = n−3d`，
其中末用 `𝒪_B(m)|_ℓ ≅ 𝒪_{ℙ¹}(m)` 与 `deg 𝒪_{ℙ¹}(m) = m`。
两个特例更省：`σ^*𝒪_X(σ) = 𝒪_B(−3)`（`weierstrassSigmaP2_pullback_sigma`，同文件 `:1827`）给 `deg_ℓ 𝒪_X(σ) = −3`；
`𝒪_X(H)|_ℓ = ι_ℓ^*𝒪_B(1)` 给 `deg_ℓ 𝒪_X(H) = 1`；两者合起来 `φ_ℓ(ι(d,n)) = −3d + n`，**完全不需要一般公式**。

于是 `r(ι(d,n)) = (d,\ (n−3d) + 3d) = (d, n)`。∎（主命题 1 的"值正确"部分）

### Step 9（群同态性与馈给 Residual5；D9、D10）
`r` 是 `φ_F, φ_ℓ` 与常系数线性组合的复合，故是 `AddMonoidHom`（无需额外输入）。
`r ∘ ι = id` 已在 Step 8 逐点验证；**不需要** `ι` 的满射，也不需要知道 `Pic(X)` 的秩。把 `r` 与 `hr := Step 8` 代入
`residual5_hA'_of_pic_retraction`（`WeierstrassCY3DemarkingResidual5.lean:875`），该定理的两个假设即被实例化，
`Residual5` 的唯一缺口闭合，且**不改动** `Residual4`/`Residual5` 的任何字段。

**为什么这个 `r` 就是论文要的数值类** 〔[R]〕：`weierstrassCurvePairing_apply`（`StringTheory/WeierstrassSnapperNS.lean:639`）
给 `I(D, F) = D₁`（`F = (1,0) = H²`）、`I(D, ℓ) = D₂ − 3D₁`（`ℓ = (0,1)`，`σ ≅ ℙ²` 里的直线）。
而 `φ_F(D) = D·F = D₁`、`φ_ℓ(D) = D·ℓ = D₂ − 3D₁`，故 `r(D) = (D·F, (D·ℓ)+3(D·F)) = (D₁, D₂)`：
**`r` 恰是仓库 `ℤ²` 模型里的数值类映射 `Pic(X) → N¹(X)`**（`N¹` 在仓库里就实现为 `ℤ × ℤ`，配对酉模
`weierstrassCurvePairing_det`，同文件 `:663`）。口径完全一致，没有偷换。
抽样自检（与 `weierstrassSnapperTriple_eq`，`:505`，的 `σ³=9, σ²H=−3, σH²=1, H³=0` 一致）：
`r(ι(1,0)) = (1, −3+3) = (1,0)`✓；`r(ι(0,1)) = (0, 1)`✓；`r(ι(2,1)) = (2, 1−6+6) = (2,1)`✓。
Gram 矩阵自检：`I(u,v) = u₁v₁ + (u₂−3u₁)v₂`，`I((1,0),(1,0))=1`、`I((1,0),(0,1))=−3`、`I((0,1),(0,1))=1`、`det = 1`✓。

## 1.4 收缩 vs 满射（逻辑关系，别混）

* **(S-surj)** `Function.Surjective ι` — **假**（§1.8）。
* **(S-iso)** `Pic(X) ≃⁺ ℤ × ℤ` 且 `q ↦ ι q` — **假**（同上；仅在 `k=ℂ`、very general、先解消的光滑模型上**期望**为真）。
* **(S-split)** `∃ r, r ∘ ι = id` — **真且可构造**（§1.3）。
逻辑：`(S-iso) ⟺ (S-surj) + 单射（[R]：weierstrassPicHom_injective，WeierstrassPushforwardIso.lean:2962，无条件）⟹ (S-split)`；
反过来 `(S-split)` 只说 `im ι` 是 `Pic(X)` 的**直和项**：`Pic(X) ≅ ℤ² ⊕ ker r`，**完全不需要 `ker r = 0`**。
仓库消费的只是 `(S-split)`。**把"S-surj 是 Residual5 的前置条件"读进账本是错的。**

## 1.5 `ker r` 里住着什么（避免两个错论证）

对光滑纤维 `E_b`：`0 → Pic⁰(E_b) → Pic(E_b) →deg ℤ → 0`，`Pic⁰(E_b) ≅ E_b(k)`（`k=ℂ` 时 `≅ ℂ/Λ`，不可数、可除、非有限生成）。
* 这**不是** `Pic(X)=ℤ²` 的障碍：在后者假设下 `Pic(X) → Pic(E_b)` 的像只是 `ℤ·[𝒪_{E_b}(σ(b))]`（因 `𝒪_X(H)|_{E_b} ≅ 𝒪_{E_b}`），`Pic⁰` 那部分**根本不被碰到**。
* 但它**解释** `ker r`：`P ↦ [𝒪_X(P)] − [𝒪_X(σ)]` 在纤维上限制为 `P(b) − σ(b) ∈ Pic⁰(E_b)`，故 `ker r` 是"水平 / Mordell–Weil 型"类。
* **Gotcha 1**：不能写"因为 `Pic⁰(E_b) ≠ 0` 而 `Pic(X)=ℤ²`，矛盾"。矛盾不存在。
* **Gotcha 2**：对光滑 `X`（解消后）与 `k=ℂ`，`H¹(X,𝒪_X) = 0`（Part 2 也是这个结论），指数列给 `Pic⁰(X) = 0`、`Pic(X) = NS(X)` 自由有限秩——**秩可以 > 2**。

## 1.6 次数同态的现实（对 `01` (H5) 的实质更正；**本轮新核**）

Aglib（pin `4f65be4e`，源码在盘）里"曲线次数"有两条链，**都只对正则（光滑）曲线落在 `Pic` 上**：

| 件 | 文件:行 | 假设 |
|---|---|---|
| `degDiv : Divisor X →+ ℤ`（`weight x = finrank_k κ(x)`） | `Curves/Picard/Degree.lean:54`（`:49` `weight`，`:57` `degDiv_single`，`:62` `degDiv_apply`） | 仅 `[Field k]` |
| `PrincipalProductFormula X p` | 同文件 `:84` | 定义（条件输入） |
| `divisorClassDegree : (Divisor ⧸ principal) →+ ℤ` | 同文件 `:88`（`:94` 求值、`:98` 挠元次数 0） | `PrincipalProductFormula` + `[IsIntegral] [IsNoetherian]`（`:76`） |
| `ProperCurveProductFormula`（**命题**） | 同文件 `:108` | — |
| **`properCurveProductFormula`（定理！）** | `Curves/Picard/Degree/ProperCurveProductFormula.lean:39` | 无额外参数；由 `CommonQuotientDegree.principalProductFormula_of_structureH1_finite` + `Scheme.Cohomology.properStructureCohomologyFinite` 给出；**保留奇异曲线、任意域** |
| `principalProductFormula_of_proper` | `Curves/Picard/Degree.lean:114` | `[IsIntegral] [IsNoetherian] [IsProper p]` + `topologicalKrullDim X = 1` |
| `divisorPicardEquiv : (Divisor ⧸ principal) ≃+ PicardGroup X` | `Curves/Picard/DivisorInverse.lean:286` | **`[IsIntegral] [IsNoetherian]` + 闭点茎 `IsDiscreteValuationRing`**（变量块 `:72–73`、`:257–259`）+ `topologicalKrullDim ≤ 1` |
| `picardDegree : PicardGroup X →+ ℤ` | `Curves/Picard/DivisorInverse.lean:314`（`:320` 求值、`:318` `lineBundleDegree`、`:329` 对同构不变、`:335` 张量可加） | 同上 + `p : X ⟶ Spec k`、`PrincipalProductFormula` |
| `curveDegree : PicardGroup X.left →+ ℤ` | `Curves/LineBundleDegree.lean:62` | 5 个几何族 + `properCurveProductFormula` + **`Properties X`（含 `Smooth`，见 `Curves/Core.lean:84`）** |
| `curveDegree_positiveLineBundle`（`deg 𝒪(p) = 1`，任意域） | `Curves/Picard/PointDegree.lean:40` | `Properties X` + `k`-有理点 |
| `curveDegree_surjective_of_isAlgClosed` | 同文件 `:52` | `[IsAlgClosed k]` |

**结论（更正）**：`01` §2.1(4)/§6.1 写的"走 `degDiv` + `divisorClassDegree` + 连到 `Pic`，只需 `IsIntegral, IsNoetherian, IsProper, dim=1`"
**少了一步**：`divisorClassDegree` 定义在**因子类群**上，把它搬到 `Pic(F)` 的 `divisorPicardEquiv` 需要**闭点 DVR 茎**（即 `F` 在闭点正则）。
对节点 `I₁` / 尖点 `II` 纤维，这是**假**的。故 Step 7 的 `deg_F : Pic(F) →⁺ ℤ` 有两条可选出路：

* **方案 A（挑光滑纤维）**：取 `b` 使 `E_b` 光滑。判定（本文手算，特征无关地分类）：
  * `p ∤ 6`：`E_b` 光滑 ⟺ `Δ(b) ≠ 0`，其中 `Δ = 4f³+27g²`；只要 `Δ ≢ 0` 就有开集多（`k` 无限时）或逐点挑；
    `k` 有限时可能没有光滑的 `k`-纤维 ⟹ 需换到 `b` 为**泛点**（见方案 A′）。
  * `p = 3`：`∂W/∂y = 2yz = −yz`、`∂W/∂x = f z²`，`E_b` 光滑 ⟺ `f(b) ≠ 0`，而 `Δ = f³` ⟹ 同一判定。
  * `p = 2`：**每根纤维几何奇异**（§1.7）⟹ 方案 A 在 `p=2` **不可用**。
* **方案 A′（泛纤维）**：取 `b = η` 为 `B` 的泛点，`K := k(B) = Frac`，`F := X_η`（`K` 上的 Weierstrass 三次曲线）。
  此时 `K` 是**无限域且代数闭于自身意义下足够大**，`E_η` 光滑 ⟺ `Δ_η ≠ 0`（`p ∤ 6`）。
  评估改用 `σ(η) = [0:1:0]`（恒光滑）与 `H|_{X_η} ≅ 𝒪_{X_η}`（`b` 为泛点时 `b^*𝒪_B(1) = K`）——两步都照旧。
  代价：`σ(b)` 是 `K`-有理点，`weight = [K:K] = 1` 仍成立（[κ(p):k] 换成 `[K:K]`）；
  `ℓ` 那条泛函不变（`ℓ ≅ ℙ¹_k` 始终光滑）。
* **方案 B（通用、含奇异纤维与 `p=2`；本轮新提）**：对任意整、真、1 维 `F/k`，用
  `deg_F(L) := χ(F, L) − χ(F, 𝒪_F)`，`χ(F, ·) := ∑_q (−1)^q dim_k Sheaf.H(F, ·)`。
  仓库已经在 14 个文件里用 `Sheaf.H`（`p2_eulerChar_twisting_int`，`WeierstrassSnapperNS.lean:394`，就是它的产物），
  Aglib 有 `Scheme.Cohomology.moduleCohomology_finite_of_proper`（在 `Cohomology/Proper/FiberVanishing.lean:61` 被调用）与
  `Scheme.Cohomology.properStructureCohomologyFinite`（被 `Curves/Picard/Degree/ProperCurveProductFormula.lean:46` 调用）
  ⟹ `χ` 有限、定义无碍。
  加性用 `0 → L(−p) → L → L|_p → 0` 与 `χ(𝒪_F) = 1 − p_a = 0`（`p_a = 1`，`(3−1)(3−2)/2`）。
  **成本**：这是`缺”的一件（Aglib 无）。**建议**：先落方案 A/A′（零新数学，只需要 §1.7 的判别与 `Δ_η ≠ 0` 分支），
  把方案 B 留作 `p = 2` 与 `Δ ≡ 0` 的补丁；或者在论文层声明 `p ≠ 2` 时做 `r`、`p = 2` 时留作 open（诚实做法）。
  **注意**：`Δ ≡ 0`（恒等为零，如 `4f³ = −27g²`）时连泛纤维都奇异 ⟹ 方案 A/A′ 全部失效，必须方案 B。

**缺口 G5′（新）**：`deg` 之于**奇异** `Pic`，或 `Sheaf.H` 版 `χ` 加性，二者必居其一。估算：A/A′ 路线 3–5 天（判别 + 分情形）；
B 路线 **2–4 周**（两个 `Sheaf.H` 的有限维 + 长正合加性 + `p_a = 1`）。

## 1.7 char 2 纤维恒几何奇异（本文新算）

`W = y²z − x³ − f x z² − g z³` 在 `p = 2` 时：`∂W/∂x = −(3x² + f z²) = −(x² + f z²)`、`∂W/∂y = 2yz = 0`、
`∂W/∂z = y² − 2fxz − 3gz² = y² − g z²`。取 `z = 1`：奇点条件 `x² = f(b)`、`y² = g(b)`，且此时
`W = y² − x³ − fx − g = g − x·f − f x − g = 0` 自动满足（`x³ = x·x² = xf`）。
`k̄` 上 `x² = f(b)`、`y² = g(b)` 恒有解 ⟹ **`[x:y:1]` 是几何纤维的奇点；`p = 2` 时没有一根纤维几何光滑**。
另一方面 `σ(b) = [0:1:0]` 处 `∂W/∂z = 1 ≠ 0` ⟹ `σ(b)` 仍光滑 ⟹ **Step 8 的全部计算不受影响**（这是收缩在 char 2 仍成立的关键）。
顺带：`p = 2` 时 `Δ = 4f³ + 27g² = g²`，`p = 3` 时 `Δ = f³`——即 `Δ` 在 `p=2,3` 退化成另一个量，**所以"`Δ ≢ 0`"这一句在 `p=2` 不蕴含光滑**；这一点 `01` §4.5 提了一句，但未给出"每根纤维几何奇异"这个结论。

## 1.8 满射为假：反例（清洁重述 + 修正）

**引理 2（(S-surj) 为假，无条件，反例落在论文自己的源类 `𝔽_ell` 内）** 〔[D]〕
取 `k = ℂ`、`q ∈ H⁰(ℙ², 𝒪(6))` **无重因子**（每个高度 1 素点 `P` 上 `ord_P q ∈ {0,1}`）、`c ≠ 0`，令 `f := 0`、`g := c q³`。则：

1. **合法**：`f ∈ H⁰(𝒪(12))`、`g ∈ H⁰(𝒪(18))`、`Δ = 4f³+27g² = 27c²q⁶ ≢ 0`；
   `ord_P f = ∞ ≥ 4`、`ord_P g = 3 ord_P q ≤ 3 < 6` ⟹ 不满足 `ord f ≥ 4 ∧ ord g ≥ 6` ⟹ **`(4,6)`-极小**成立（论文 `def:ws` 的源类允许）。
2. **等纤维平凡（twist），不是乘积**：纤维 `y² = x³ + c q(b)³`。取 `u ∈ ℂ^×` 使 `u² = q(b)`，在标准缩放
   `(x,y) ↦ (u²x', u³y')` 下 `u⁶y'² = u⁶x'³ + c q(b)³ = u⁶x'³ + c u⁶ ⟹ y'² = x'³ + c`，即
   **每根 `q(b) ≠ 0` 的纤维 `≅ E₀ : y² = x³ + c`**。
   *（`01` §4.1 写的"代换 `x ↦ q(b)²x`, `y ↦ q(b)³y`"若字面取 `u = q(b)` 会给 `y'² = x'³ + c q(b)⁹`，不是 `E₀`；
   正确参数是 `u² = q(b)`。结论"等纤维平凡"不变——`00` 附录 C.2.2 已记，本文采正。）*
   `X` 因此是常族 `E₀ × ℙ²` 被**二次覆盖** `C := {u² = q} → ℙ²` **挠**出来的：`X_C ≅ E₀ × C`。
   `q` 无重因子 ⟹ `C` 光滑；`C → ℙ²` 是沿光滑六次的双覆盖 ⟹ `K_C = π^*(K_{ℙ²} + 3H) = π^*𝒪 = 𝒪` ⟹ **`C` 是 K3 曲面** ⟹ `Alb(C) = 0`
   ⟹ 任何 `C → E₀` 的态射是常值（恰当 Arbab 变体都退化）；下降数据是 `(P,u) ↦ (−P,−u)` ⟹ 截面必为**常截面**且 `P = −P`
   ⟹ **`MW(X_η / ℂ(B)) = E₀[2] = (ℤ/2)²`（有限、全挠）**。
   　**更正 `01` §4.1**："`X` 双有理于 `E₀ × ℙ²`" 与 "`MW ⊇ E₀(ℂ)`（无限）" 都不对；"`rank Pic ≥ 3`" 由本例**得不到**（`MW` 有限）。
3. **机制：额外截面**。`E₀(ℂ)[2]` 的三个非零点 `x₀³ = −c` 各给一条截面
   `P_{x₀} : b ↦ [z:x:y] = [1 : x₀ q(b) : 0]`。
   校验（**逐字恒等式，对一切 `b`，含 `q(b)=0`**）：`y²z = 0·1 = 0`；
   `x³ + f x z² + g z³ = x₀³ q³ + 0 + c q³ = (x₀³ + c) q³ = 0` ✓。且 `P_{x₀} ≠ σ`（在 `q(b)≠0` 处 `[1:x₀q:0] ≠ [0:1:0]`）。
4. **`P_{x₀}` 给出格外的类**。算它的数值类：`φ_F(P_{x₀}) = deg_F(𝒪(P_{x₀})|_F) = 1`（截面与纤维交 1 个 `k`-点）；
   `P_{x₀} ∩ σ = V(q)`（因 `x₀q(b) = 0` 且 `y = 0`），`ℓ ⊂ σ` 是一条直线 ⟹ `P_{x₀} ∩ ℓ = V(q) ∩ ℓ` = 6 点 ⟹
   `φ_ℓ(P_{x₀}) = 6`；而 `φ_ℓ(σ) = −3`。故
   **`r([𝒪_X(P_{x₀})]) = (1, 6 + 3·1) = (1, 9)`**，
   于是 `[𝒪_X(P_{x₀})] − ι(1,9) ∈ ker r`。**它非零**：限制到一根光滑纤维 `E_b`（`q(b)≠0`）上，
   `𝒪(P_{x₀})|_{E_b} = 𝒪_{E_b}(P_{x₀}(b))`、`ι(1,9)|_{E_b} = 𝒪_{E_b}(σ(b))`（因 `H|_{E_b} ≅ 𝒪_{E_b}`），
   两者若相等则 `[P_{x₀}(b)] = [σ(b)] ∈ Pic(E_b)`，由 Abel 定理（`E₀` 上 `Q ↦ 𝒪(Q) − 𝒪(σ(b))` 是双射）得 `P_{x₀}(b) = σ(b)`，
   矛盾（`q(b) ≠ 0`、`x₀ ≠ 0`）。
   
   ⟹ **`[𝒪_X(P_{x₀})] ∉ im ι`** ⟹ `(S-surj)` 假、`Pic(X) ≠ ℤ²`（`ker r` 非零，且有 2-挠），但**秩仍 2**。
   　（`01` 该处写"`[𝒪(P_{x₀})]−[𝒪(σ)] ∈ ker r` 非零、`rank ≥ 3`"：前一半的 `r`-值本文算出是 `(1,9)` 而非 `(0,0)`，
   结论"非零格类"却由另一条路（`≠ im ι`）得到，更强也更干净。）

**第二反例机制（非挠 ⇒ 秩 ≥ 3，需 [H]）** 〔[D]+[H]〕任取 `f ∈ H⁰(𝒪(12))`、`a ∈ H⁰(𝒪(6))`、`b₀ ∈ H⁰(𝒪(9))`，令
`g := b₀² − a³ − f a ∈ H⁰(𝒪(18))`（`b₀²`、`a³`、`fa` 都是 18 次 ✓）。
则 `P : b ↦ [1 : a(b) : b₀(b)]` 是截面：`y²z = b₀²`；`x³ + fxz² + gz³ = a³ + fa + (b₀²−a³−fa) = b₀²` ✓（逐字恒等）。
对一般的 `(f,a,b₀)`（此时 `Δ ≢ 0`、`(4,6)`-极小 在开集上成立），`P − σ` 在 `MW(E_{ℂ(B)})` 里非挠 ⟹ `[𝒪(P)] − ι(r(𝒪(P))) ∈ ker r` 非挠
⟹ **`rank Pic(X) ≥ 3`**。
*诚实标注*：需要一个 Shioda–Tate 型注入的三维版（或一个可手核的显式特化证书）——属 [H]。

**所以账本里那句话必须补量词**：`FutureWork` 的"surjectivity of `weierstrassPicHom`（`Pic(X) = ℤ²` for very general `f, g`）"只有在
**"very general `f,g`" + `k=ℂ` + "先解消后的光滑模型"** 三个限定下才是 open 命题；去掉任何一个就是**假命题**（上面的反例已满足 `(4,6)`-极小与 `Δ ≢ 0`）。
`（S-surj）/（S-iso）` 的真形式要 `h^{1,1}(X) = 2` 的 Noether–Lefschetz 型计算（`01` §6.2：≥10 年量级 / 建议不作形式化目标）。

## 1.9 Part 1 的诚实缺口清单 + Lean 成本

| # | 缺口 | 依据 / 现状 | 估 |
|---|---|---|---|
| G1 | 纤维**概形** `F = X ×_B Spec k` + `ι_F` | 仓库只有集合 `weierstrassIsCurveX`；Mathlib 有拉回 | 3–6 天 |
| G1′ | "`F = V(W_b) ⊂ ℙ²`"的整体判读 | 只有卡级 `weierstrassChartPoly_two`（`:227`） | 3–5 天 |
| G2 | `IsProper π`（经 `bundleScheme ≅ 相对 Proj`） | 全仓 zero hit；上游是 `WeierstrassRelativeStructure.lean:101–113` 自记的缺口 | **1–3 周**（风险中） |
| G3 | `topologicalKrullDim F = 1` | 仓库只有 3 处 `topologicalKrullDim`（`LogPairs`），与 `X`/纤维无关 | 1–2 天 |
| G4 | `σ`、`ι_ℓ` 是闭浸入 | 仓库只有 `σ ≫ π = 𝟙`（`:4199`） | 1–2 天 |
| G5 | `deg_{ℙ¹}` 实例化 | [A] 齐备（`curveDegree`、`curveDegree_positiveLineBundle`） | 1–2 天 |
| **G5′** | **`deg_F` 之于奇异纤维（更正）** | Aglib 的 `picardDegree`/`divisorPicardEquiv` 要闭点 DVR 茎；奇异时只有因子类群版。方案 A/A′（光滑/泛纤维，`p≠2`，`Δ≢0`）3–5 天；方案 B（`χ` 版次数）**2–4 周** | **3–5 天 或 2–4 周** |
| G6 | 9 卡拼装 `Flat π` | `weierstrassCubicPoly_quotient_flat`（`:691`）、`affWeierstrassPoly_monic`（`:173`）齐备 | 3–5 天（零风险） |
| G7 | 9 卡拼装 `LocallyOfFinitePresentation π` | 逐卡主理想 | 3–5 天 |
| G8 | `𝒪_X(σ)|_F ≅ 𝒪_F(σ(b))` 的小引理 | `weierstrassSigmaCocycle`（20 处引用）可复用 | 2–3 天 |

**总估**：**约 1200–2500 行 Lean / 2–5 周**（与 `01` §6.1 一致）；**若采方案 B（含 `p=2`、`Δ≡0`）再加 2–4 周**。
最贵的一格是 G2（`bundleScheme ≅ Proj` 桥），其次是 G5′。
**改动范围**：只加不减——新增 `weierstrassPicHom_hasRetraction`，`Residual4`/`Residual5` 字段一字不改。

---

# Part 2 — `R¹π_*𝒪_X`、两列 Leray 与 `h^{i}(X,𝒪_X)`

## 2.1 陈述 (L1)–(L7)

**(L1)** `IsProper π`。〔同 G2〕 **(L2)** `Flat π`。〔§1.3 Step 3，逐卡自由更强〕 **(L3)** `LocallyOfFinitePresentation π`。〔§1.3 Step 4〕
**(L4)** `R^qπ_*𝒪_X = 0`（`q ≥ 2`）。
**(L5)** `π_*𝒪_X ≅ 𝒪_B` 且 `π_*𝒪_X(dσ+nH) ≅ 𝒪_B(n) ⊕ ⨁_{j=2}^{d} 𝒪_B(n−3j)`（`d ≥ 0, n ∈ ℤ`）。
**(L6)** `R¹π_*𝒪_X ≅ 𝒪_B(−3) = L⁻¹`，其中 `L := π_*ω_{X/B} ≅ 𝒪_B(3)`；并且 `R¹π_*𝒪_X(nH) ≅ 𝒪_B(n−3)`（一切 `n`），
`R¹π_*𝒪_X(dσ+nH) = 0`（一切 `d ≥ 1`、`n ∈ ℤ`）。
**(L7)** 两列 Leray：`E₂^{p,q} = H^p(B, R^qπ_*𝒪_X) ⇒ H^{p+q}(X,𝒪_X)`，仅 `E₂^{0,0} = k`、`E₂^{2,1} = k` 非零 ⟹ 无微分可打 ⟹
`h^i(X,𝒪_X) = (1,0,0,1)`、`χ(𝒪_X) = 0`。

**英文.** `π` proper/flat/lfp; `R^qπ_*𝒪_X = 0` for `q ≥ 2`; `π_*𝒪_X ≅ 𝒪_B`; `R¹π_*𝒪_X ≅ 𝒪_B(−3)` as a line bundle; `R¹` twisted by `nH` is `𝒪(n−3)` and killed by any positive multiple of `σ`; the two-column Leray sequence degenerates and yields `h^i(X,𝒪_X) = (1,0,0,1)`, `χ(𝒪_X) = 0`. **No smoothness of `X`, no `Δ ≠ 0`, no char-0 and no algebraic closedness is used** (the only Hodge-theoretic input is `h^{p,0} = h^{0,p}`, which belongs to `06-hodge-diamond.md`).

## 2.2 纤维 `h⁰ = h¹ = 1`（**对奇异性一致**）

**命题 3** 〔[D]+[S]；缺口 (O9)〕设 `b ∈ B`，`E_b = V(W_b) ⊂ ℙ²_{κ(b)}`，`W_b = y²z − x³ − f(b)x z² − g(b) z³`。
则 `h⁰(𝒪_{E_b}) = 1`、`h¹(𝒪_{E_b}) = 1`、`χ(𝒪_{E_b}) = 0`、`p_a(E_b) = 1`。

**证明.** `W_b ≠ 0` 恒真（`y²z` 项恒在，与 `b`、特征、`(f,g)` 无关）。`κ(b)[x,y,z]` 是**域**上的多项式环 ⟹ `W_b` 是**非零因子**
（域上多项式环是 UFD，素元非零因子）⟹ Koszul 短正合（**特征无关**，[S] 超曲面 Koszul 列）：

$$0 \longrightarrow \mathcal O_{\mathbb P^2}(-3) \xrightarrow{\ \cdot W_b\ } \mathcal O_{\mathbb P^2} \longrightarrow \mathcal O_{E_b} \longrightarrow 0 .$$

`ℙ²` 的线丛上同调（[S] Hartshorne III.5，未联网核对）+ 仓库 [R]：`h⁰(𝒪)=1`、`h⁰(𝒪(−3))=0`、`h¹(𝒪)=h¹(𝒪(−3))=0`、`h²(𝒪)=0`，
以及 `h²(𝒪(−3)) = h⁰(𝒪(0))^∨ = 1`（任意域也可由 `p2_eulerChar_twisting_int : 2χ(ℙ²_k,𝒪(m)) = (m+2)(m+1)`，
`WeierstrassSnapperNS.lean:394` [R]，取 `m = −3` 得 `χ = 1` 配 `h⁰ = h¹ = 0` 读出）。长正合给
`h⁰(𝒪_{E_b}) = 1`、`h¹(𝒪_{E_b}) = 1`、`h² = 0`、`χ = 0`、`p_a = 1`。∎

**关键点（"`h¹=1` 是否对奇异支一致"）**：**是**，且**只用** `W_b` 非零因子——与 `E_b` 是光滑 / 节点 `I₁` / 尖点 `II` / 非约化无关。
这不是"光滑椭圆曲线 `h¹=1`"的推广，而是**算术亏格恒 1**：`p_a = (3−1)(3−2)/2 = 1`。
**加权读法的注意**：若把纤维读成 `ℙ(1,2,3)` 里的加权三次曲线，对应序列是 `0 → 𝒪(−6) → 𝒪 → 𝒪_E → 0`，答案同（`h⁰=h¹=1`），
但要加权射影空间的线丛上同调（Dolgachev，**特征 0**）。本文按 §1.3 三卡普通 `ℙ²` 读法，**特征无关**。
**（O9）**：形式化前必须先钉死读法；整仓从未声明"纤维 `= V(W_b)`"。

**两张仿射卡覆盖（本轮新提）**：`E_b ∩ D₊(z)` 是仿射三次曲线；`E_b ∩ V₊(z) = V(W_b|_{{z=0}}) = V(−x³) ⊂ ℙ¹` 是**单点**（仿射）；
两者交为空 ⟹ `E_b` 有**两张仿射卡覆盖**（仿射交集为 `∅`）⟹ Aglib 的两卡机器直接可用：
`Cohomology/MayerVietoris/AffineComparison.lean:69` `twoAffine_isZero_rightDerived_add_two` 给 `H^q(E_b,𝒪) = 0 (q ≥ 2)`（即 (L4) 的**逐纤维**版），
`Cohomology/MayerVietoris/FirstCohomology.lean:79` `twoAffineRightDerivedOneIsoCokernel` 给 `h¹` 的两卡余核计算
（与仓库 PR #106 的 `TwoChartCech` 同型）。这可以替代"三卡 Čech 长度 2"的说法，且更贴 Aglib 现有 API。

## 2.3 `R⁰` 与高次消失

**(L5) `R⁰`**：`weierstrassPushforwardIso`（`StringTheory/WeierstrassPushforwardIso.lean:2794`，`def`，PR #98，**真层同构**，
靶就是 Mathlib 的 `Scheme.Modules.pushforward`）：

$$\bigoplus_{o \in \{0\} \cup [2,d]} \mathcal O_B(n - 3\,\mathrm{poleOrder}\, o)\ \cong\ \pi_*\mathcal O_X(d\sigma+nH).$$

取 `d = 0`：`Finset.Icc 2 0 = ∅`、索引型 `Option ↥∅` 是单元型、`pushTwist 0 0 none = 0`
（`StringTheory/WeierstrassAffPoleBound.lean:47,71`）⟹ **`π_*𝒪_X ≅ 𝒪_B`**。**缺口 G9**（一行特化，仓库未单独包）。
与纤维侧一致：`π_*𝒪_X ⊗ κ(b) = H⁰(E_b,𝒪) = k`（§2.2）✓。
免 Grauert 的独立核对：`h⁰(X,𝒪_X) = 1` 是 `weierstrassH0_eq_one`（同文件 `:2909` [R]，一切 `d`），而 `H⁰(X,𝒪_X) ≅ H⁰(B,π_*𝒪_X)`
用 Aglib 的 `moduleCohomologyPushforwardMap_bijective_zero`（仓库已在 `WeierstrassPushforwardIso.lean:2872` 用它 [R]）。

**(L4) `R^q = 0 (q ≥ 2)`**：三条路，按可用性排序：
* **(i) 逐纤维 + 纤维消失 ⇒ 层消失**（**本轮新核，纯 Aglib**）：由 §2.2 的两卡覆盖，`H^q(E_b,𝒪) = 0` 对一切 `b`、`q ≥ 2`；
  代进 `Cohomology/Proper/FiberVanishing.lean:49` `subsingleton_moduleCohomology_of_subsingleton_fiber_of_proper`
  （`R` Noetherian，`IsProper f`，`M` 相干且 `relativeFlat`，fibrewise `H^q` 单点 ⇒ `H^q(X_tot, M) = 0`，证明走
  "residue 基变换满 ⟹ 基变换同构 + Nakayama"，即 EGA III 7.7.5 的"零 fibre ⇒ 零层"方向）⟹ 在**仿射基** `Spec R ⊂ B` 上 `H^q = 0`；
  再把 `R^{≥2}` 的茎在基卡上逐点求（`R^q` 对仿射基 = 相联的 `H^q`）⟹ `R^qπ_*𝒪_X = 0`。
  **需要的假设**：`IsProper π`（L1）、`Flat π`（L2）、相干性（L3）、以及 `R^q` 物件本身。
* **(ii) 形式函数定理**（[S] EGA III 4.1.5 + 4.2 的"纤维维数 ≤ d ⇒ `R^q = 0, q > d`"，**未联网核对**）：相对维数 `d = 1` 直接给。
  Aglib 亦已有形式函数方向的设备（`Cohomology/FormalFunctions/*`，含 `Local.lean` 的
  `((Scheme.Modules.pushforward f).rightDerived p).obj F` 的茎侧比较，见 `Cohomology/FormalFunctions/Local.lean:39,62`；
  `Proper/FibreDimension.lean:139` `closedFibre_dim_le_one_of_integral_source`）。**本轮新核**：`02` 说的"形式函数定理无库"应改为"有成套但尚未接到本用例"。
* **(iii) 逐纤维 Čech 长度**：见 §2.2 末（三卡/两卡），只能是逐纤维版，升到层仍需 (i) 或 `R^q` 物件。

**(L6) 扭转版**：`R¹π_*𝒪_X(nH) ≅ R¹π_*𝒪_X ⊗ 𝒪_B(n)`（**投影公式**，[S] Hartshorne III.8.3 / EGA III 0₁₂ 投影公式，未联网核对；
Aglib 有导出投影公式 `Cohomology/ProjectionFormula/Basic.lean:47` 与 `TensorPushforward.lean:52`）⟹ `≅ 𝒪_B(n−3)`。
`R¹π_*𝒪_X(dσ+nH) = 0 (d ≥ 1)`：纤维上 `𝒪_X(D)|_{E_b} = 𝒪_{E_b}(d·σ(b))`（因 `H|_{E_b} ≅ 𝒪_{E_b}`），次数 `d ≥ 1`；
亏格 1 曲线上 `deg > 0 ⇒ H¹ = 0`（Serre 对偶 + `deg(−D) < 0 ⇒ h⁰ = 0`，[S] Hartshorne III.7，未联网核对）⟹ 纤维 `H¹ = 0` 对**一切** `b`；
再由 `FiberVanishing.lean:49`（本轮新核）⟹ 层消失。**注意**：这一步在 §2.6 里还有一条**纯数值强制**的独立路线（不需 Serre 对偶）。

## 2.4 (L6) 的四条互相独立的路线（全部给同一答案）

记 `E := R¹π_*𝒪_X`。

### 路线 (a)：仓库 `χ` 闭式的数值强制（**不用 Grauert、不用对偶**）
由 (L5)（`R⁰ = 𝒪_B`）与 (L4)（`R^{≥2} = 0`）与两列 Leray（§2.5）对 `D = bH` 有
`χ(X, bH) = χ(B, π_*𝒪_X(bH)) − χ(B, E ⊗ 𝒪_B(b)) = χ(ℙ², 𝒪(b)) − χ(B, E(b))`。
仓库已证的闭式 `weierstrassCY3EulerChi_eq_poly`（`WeierstrassSnapperNS.lean:471` [R]，一切 `a,b ∈ ℤ`）：
`2χ(X, aσ+bH) = 3a³ − 3a²b + ab² − a + 6b`；在 `a = 0` 给 `2χ = 6b`，即 `χ(X,bH) = 3b`。两式相减，对**一切 `b ∈ ℤ`**：

$$\chi\bigl(B,\ E\otimes\mathcal O_B(b)\bigr)\;=\;\frac{(b+2)(b+1)}{2}-3b\;=\;\frac{(b-1)(b-2)}{2}\;=\;\chi\bigl(\mathbb P^2,\ \mathcal O_B(b-3)\bigr).\tag{$\ast$}$$

**若**已知 `E` 是线丛（Grauert，路线 (d)）**且**形状为 `𝒪_B(−m)`（或 `Pic(ℙ²_k) ≅ ℤ`，即 `twistClassHom_p2` 满射），
则 `χ(B, E(b)) = χ(𝒪(b−m)) = ((b−m)+2)((b−m)+1)/2`，比较 `b` 的系数：`(3−2m)/2 = −3/2 ⟹ m = 3`，常数项 `−m²+3m = 0` ✓ ⟹ **`E ≅ 𝒪_B(−3)`**。
**关键提醒（本轮补的诚实点）**：这一步的两个前提里，`twistClassHom_p2` **满射**仓库没有（只有
`twistClassHom_p2_injective`，`WeierstrassPushforwardIso.lean:2924` [R]）⟹ **纯数值路线不能独立完成"认成 `𝒪_B(−3)`"这一步**；
它独立完成的是"**数值指纹**"（秩与 `c₁`，见路线 (d)）和"若形状给定则 `m=3`"。要独立成文，须检测 §1.6 同类的缺口。

### 路线 (b)：`σ^*𝒪_X(σ) = 𝒪_B(−3)` + 伴随 + 相对对偶
由 [R] `weierstrassSigmaP2_pullback_sigma`（`WeierstrassLineBundles.lean:1827`）：`σ^*𝒪_X(σ) ≅ 𝒪_B(−3)`。
在 Gorenstein 相对曲线 + 截面 `σ ≅ B` 的伴随公式 `ω_{σ/B} = (ω_{X/B} ⊗ 𝒪_X(σ))|_σ`（[S]，EGA/伴随，未联网核对）中，
`ω_{σ/B} = ω_{B/B} = 𝒪_B`、`𝒪_X(σ)|_σ = 𝒪_B(−3)` ⟹

$$\omega_{X/B}\big|_\sigma \;\cong\; \mathcal O_B \otimes \mathcal O_B(3) = \mathcal O_B(3).$$

再配相对 Serre 对偶（[S] Hartshorne III.7 光滑投影情形 + EGA III §7.11 / Deligne SGA 4 XVII，**未联网核对**；
Grothendieck 对偶的平坦真相对曲线形式）：`(R¹π_*𝒪_X)^∨ ≅ π_*ω_{X/B}` ⟹

$$R^1\pi_*\mathcal O_X \;\cong\; \bigl(\pi_*\omega_{X/B}\bigr)^\vee \;\cong\; \mathcal O_B(-3).$$

**这条把仓库唯一的 `σ`-拉回定理与 `R¹` 直接钉在一起，是最省检验的接口**；前提是相对对偶（[H]，库无；但见 §2.9）。

### 路线 (c)：Hodge 丛与模型的典范计算
按模型约定（`WeierstrassSchemeDemarkingModel.lean` 头注；`π_*𝒪_P(1) ≅ 𝒪 ⊕ L⁻² ⊕ L⁻³`，`L = 𝒪_B(3)`）：
`ω_P = 𝒪_P(−3) ⊗ π^*L⁻⁶`，`W ∈ H⁰(P, 𝒪_P(3) ⊗ π^*L⁶)`，伴随 `ω_X = (ω_P ⊗ 𝒪_P(X))|_X ≅ 𝒪_X`（这是 **CY 条件**，prose，仓库无），
故 `ω_{X/B} = ω_X ⊗ π^*ω_B⁻¹ = π^*L`（`L = ω_B⁻¹ = 𝒪_B(3)`）。于是

$$\pi_*\omega_{X/B} = \pi_*\pi^*\mathcal O_B(3) = \mathcal O_B(3)\otimes \pi_*\mathcal O_X = \mathcal O_B(3)$$

（投影公式 + (L5)），交给路线 (b) 的相对对偶得 `E ≅ 𝒪_B(−3)`。

### 路线 (d)：ℙ² 上向量丛的 Hilbert 多项式 + 局部自由 ⟹ `rk = 1, c₁ = −3`
先由**常 `h⁰`/常 `h¹` 的 Grauert 侧面**得 `E` 局部自由：**本轮新核的 Aglib 名**是
`Cohomology/Proper/Grauert.lean:37` `moduleCohomology_free_of_isLocallyConstant_of_proper`
（`R` Noetherian reduced local，`IsProper f`，相干 + `relativeFlat`，`IsLocallyConstant (moduleFiberCohomologyDimension f M q)`
⇒ `Module.Free R (Sheaf.H (moduleAddSheaf X M) q)`；`R` 局部 ⟹ 移到 `B = ℙ²` 的每根茎上），
配 `Proper/EulerCharacteristic.lean:39`（`χ` 局部常值）、`Proper/Semicontinuity.lean:40`（`h^q` 上半连续）、
`Proper/RankOneOpen.lean:56,90,97`（秩一开集、`modulePointFiberEulerChar_eq_h0_sub_h1`，`:44`）。
本用例：`χ(𝒪_{E_b}) = 0` 常值（§2.2）、`h⁰(𝒪_{E_b}) = 1` 常值⟹ `rk R⁰ − rk R¹ = χ = 0` 且 `rk R⁰ = 1`（(L5)）⟹ **`rk E = 1`**，
`E` 局部自由（线丛）、基变换同构。**（注意方向：Aglib 的 `moduleCohomologyBaseChangeMap_isIso_of_epi_residue_of_proper`
（`Proper/LocalCriterion.lean:46`）要的不是"基变换平坦"，而是"residue 基变换满"——这正是 Grauert 的方向，与
`higherDirectImageFlatBaseChangeMap_isIso_app`（`BaseChange/HigherDirectImage.lean:131`，要 `[Flat j]`）**不是同一条**。）**

再由 `(*)：E` 是 ℙ² 上秩 `r`、`c₁ = c` 的向量丛，其 Hilbert 多项式为

$$\chi(\mathbb P^2, E(b)) = r\bigl(\tfrac{b^2+3b+2}{2}\bigr) + c\,b + \chi(E) - r$$

（**本轮更正**：`02` §4.2′ (d1) 写成 `+χ(F)`，少了一个 `−r`；两种写法给同样的结论）。比对 `(\*)` 的 `(b²−3b+2)/2`：

* `b²` 系数：`r/2 = 1/2` ⟹ **`r = 1`**；
* `b` 系数：`3r/2 + c = 3/2 + c = −3/2` ⟹ **`c₁ = −3`**；
* 常数项：`r + (χ(E) − r) = χ(E) = 1` ⟹ `χ(E) = 1`（与 `h⁰(E)=0, h¹(E)=0, h²(E)=1`，§2.5 一致 ✓）。

`rk = 1` + `c₁ = −3` + 局部自由 ⟹ `E` 是与 `𝒪_B(−3)` **同 Hilbert 多项式**的线丛；要写"`≅ 𝒪_B(−3)`"同路线 (a) 的前提
（`Pic(ℙ²_k) ≅ ℤ` 满射，仓库无；或走 (b)/(c)）。**反向也成立**：换成 `𝒪_B(−d)`（`d ≠ 3`）或任何秩 ≥ 2 的局部自由层，
立刻破坏 `2χ = 6b` ⟹ **`(*)$ 双向钉住 `rk=1, c₁=−3`**。

### `a ≥ 1` 的扭转版也被数值强制
`WeierstrassSnapperNS.lean` 的 `weierstrassR0EulerChi`（`:413` [R]）与 `weierstrassCY3EulerChiNonneg`（`:420` [R]）编码
"`R⁰` 直和的 `χ`"：`a ≥ 1` 分支是 `χ(𝒪(b)) + ∑_{j=2}^a χ(𝒪(b−3j))`；仓库的 `weierstrassR0EulerChi_eq_poly`
（`:433`，**private**、要 `ha : 1 ≤ a`）说这条**恰等于** `(3a³−3a²b+ab²−a+6b)/2`；并入 HRR 后得
`χ(B, E(aσ+bH)) = 0` 对一切 `b`、一切 `a ≥ 1`（投影公式已把 `E(aσ+bH)` 写成 `E(aσ) ⊗ 𝒪_B(b)`）⟹ `R¹π_*𝒪_X(aσ+bH) = 0`（`a ≥ 1`）。

## 2.5 两列 Leray（**不需要 E₂ 谱序列**）

**设定** [S] Grothendieck/Leray 谱序列（Grothendieck, *Tohoku* 1957 §2.1；EGA III 第 0₁₂ 章；Stacks "Leray spectral sequence" 条目；
Weibel 5.8——**编号未联网核对**）：对 `π : X → B` 与 `π⁻¹𝒪_B`-模 `𝒪_X`，`E₂^{p,q} = H^p(B, R^qπ_*𝒪_X) ⇒ H^{p+q}(X,𝒪_X)`。
这条本身**只**需要 `π_*` 与 `Γ` 左正合，**不需要**真/平坦/有限表示；那三条用在别处（`R^q` 的相干/局部自由/基变换、(L4)、各 `(p,q)` 有限维）。
**因此本项的技术门槛不是谱序列，而是 `E₂` 页求值**（`02` Step 9 的最重要成本判断）。

`dim B = 2` ⟹ `p ∈ {0,1,2}`；相对维数 1 + (L4) ⟹ `q ∈ {0,1}`。代入 (L5)(L6)：

* `q = 0`：`R⁰ = 𝒪_B` ⟹ `H⁰(ℙ²,𝒪) = k`、`H¹ = H² = 0`；
* `q = 1`：`R¹ = 𝒪_B(−3)` ⟹ `H⁰(𝒪(−3)) = 0`、`H¹(𝒪(−3)) = 0`、`H²(𝒪(−3)) = k`
  （`χ(𝒪(−3)) = (−1)(−2)/2 = 1`、`h⁰ = h¹ = 0` ⟹ `h² = 1`，用 `p2_eulerChar_twisting_int` [R]）。

故 `E₂` 页非零项**只有两项**：`E₂^{0,0} = k`（总次数 0）、`E₂^{2,1} = k`（总次数 3）。
微分 `d_r : E_r^{p,q} → E_r^{p+r, q−r+1}`：从 `(0,0)` 的靶 `(1,0)`（`r=1`）、`(2,−1)`（`r=2`）皆 0 或越界；
从 `(2,1)` 的靶 `(3,1)`、`(4,0)` 越界（`p ≤ 2`）⟹ **`E₂ = E_∞`，退化**。
（更省：只需**两列**的 Leray 长正合——**七个非零项**，不需整个谱序列模型：）

$$0 \to H^1(B,\pi_*\mathcal O_X) \to H^1(X,\mathcal O_X) \to H^0(B,R^1\pi_*\mathcal O_X) \to H^2(B,\pi_*\mathcal O_X) \to H^2(X,\mathcal O_X) \to H^1(B,R^1\pi_*\mathcal O_X) \to H^3(X,\mathcal O_X) \to H^2(B,R^1\pi_*\mathcal O_X) \to H^4(X,\mathcal O_X)=0.$$

由 `H¹(B,π_*𝒪_X) = H¹(ℙ²,𝒪) = 0`、`H⁰(B,R¹) = H⁰(𝒪(−3)) = 0`，左端四段 `0 → 0 → H¹(X) → 0` 给 `H¹(X,𝒪_X) = 0`；
由 `H²(B,π_*𝒪_X) = H²(ℙ²,𝒪) = 0` 与 `H¹(B,R¹) = H¹(𝒪(−3)) = 0`，中段 `0 → H²(X) → 0` 给 `H²(X,𝒪_X) = 0`；
右段 `0 → H³(X) → H²(B,R¹) = H²(ℙ²,𝒪(−3)) = k → H⁴(X,𝒪_X) = 0` 给 `H³(X,𝒪_X) ≅ k`（末项 `H⁴(X,·) = 0` 因 `dim B = 2` 与相对维数 1）。故

$$H^0(X,\mathcal O_X) = k,\qquad H^1(X,\mathcal O_X) = H^2(X,\mathcal O_X) = 0,\qquad H^3(X,\mathcal O_X) \cong k,\qquad \chi(\mathcal O_X) = 1 - 0 + 0 - 1 = 0 .$$

**一般 `D = aσ+bH`**：`a ≥ 1` 时 `R¹π_*𝒪_X(D) = 0`（§2.4 末）⟹ Leray 退化到
`H^i(X,𝒪_X(D)) ≅ H^i(B, π_*𝒪_X(D)) = h^i(𝒪_B(b)) + ∑_{j=2}^{a} h^i(𝒪_B(b−3j))`；
`a = 0` 时 `H^i(X,𝒪_X(bH)) ≅ H^i(B,𝒪_B(b)) ⊕ H^{i−1}(B,𝒪_B(b−3))`（`i ≥ 1`）。

## 2.6 一致性核对（把算术写出来）

**(A) `χ` 两路合流。** Leray 给 `χ(X, aσ+bH) = χ(B,R⁰) − χ(B,R¹)`：`a ≥ 1` 为 `χ(𝒪(b)) + ∑_{j=2}^a χ(𝒪(b−3j))`，
`a = 0` 为 `χ(𝒪(b)) − χ(𝒪(b−3))` = **逐字就是 `weierstrassCY3EulerChiNonneg`（`WeierstrassSnapperNS.lean:420`）的定义** [R]。
闭式 `2χ = 3a³−3a²b+ab²−a+6b` [R]（`:471`）。**HRR 契约** [R]（`weierstrass_hrr_check`，`:584`）：
`12χ = 2D³ + c₂·D`，`D³ = 9a³−9a²b+3ab²`（`weierstrassSnapperTriple_eq`，`:505`）、`c₂·D = −6a+36b`
⟹ `12χ = 18a³−18a²b+6ab²−6a+36b = 6(3a³−3a²b+ab²−a+6b)` ✓ **三路同值**。

| `(a,b)` | Leray `(R⁰ / R¹)` | `2χ`（闭式） | `χ` | 直读 |
|---|---|---|---|---|
| `(0,0)` | `χ(𝒪)=1`，`−χ(𝒪(−3))=−1` | `0` | `0` | `h⁰=1, h³=1` |
| `(0,1)` | `χ(𝒪(1))=3`，`−χ(𝒪(−2))=0` | `6` | `3` | `3b` |
| `(1,0)` | `χ(𝒪)=1`（`R¹=0`），`Icc 2 1 = ∅` | `2` | `1` | `h⁰(X,𝒪_X(σ))=1` [R] |
| `(2,0)` | `χ(𝒪)+χ(𝒪(−6)) = 1+10` | `22` | `11` | `h⁰=1`，余由 `H^i(𝒪(−6))` 补 |
| `(3,0)` | `1+10+χ(𝒪(−9)) = 1+10+28` | `78` | `39` | |
| `(0,−1)` | `χ(𝒪(−1))=0`，`−χ(𝒪(−4))=−3` | `−6` | `−3` | Serre 对偶 `weierstrassCY3EulerChi_neg`（`:486`） |

**(B) 与 Hodge 菱形（`06-hodge-diamond.md` §0）。** Leray 严格算出的是 `h^{0,q}` 整条：`(1,0,0,1)`。
`h^{3,0} = h⁰(ω_X) = h⁰(𝒪_X) = 1`（需 `ω_X ≅ 𝒪_X`，**[H] prose**）与 `h^{0,3} = h³(𝒪_X) = 1`（本项）一致 ⟹ `h^{3,0} = h^{0,3}` ✓；
`h^{1,0} = h^{2,0} = 0` 由 `h^1 = h^2 = 0` 与 Hodge 对称（`k=ℂ`、光滑投影，**[S]+[H]**）✓。
**分界要说清**：`h^{0,q}` 是本项产出；`h^{p,0} = h^{0,p}` 的**相等**是 Hodge 对称，属 `06`/§2 的假设，不是本项产出。

**(C) 数值类 `K_X ≡ 0`（不用整体 `ω_X ≅ 𝒪_X`）。** `K_X·H² = deg ω_{X/B}|_{E_b} = deg ω_{E_b} = 0`（`p_a = 1`，§2.2）；
`K_X·σ·H = (K_B − σ|_σ)·h = (−3h + 3h)·h = 0`，用 [R] `σ^*𝒪_X(σ) = 𝒪_B(−3)`。
两个曲线类 `F = H²`、`C = σ·H` 生成 `N₁(X)`（在仓库 `ℤσ ⊕ ℤH` 格模型里），下降配对左右非退化
（`weierstrassCurvePairing_left_injective`，`:670`；`weierstrassCurvePairing_right_nondegenerate`，`:680` [R]）⟹ `K_X ≡ 0` 数值上 ✓。

**(D) 三重交与 `σ^*` 的独立重导。** 由 `σ^*𝒪_X(σ) = 𝒪_B(−3)`：`σ² = σ_*(c₁N)`，
`σ³ = ∫_{ℙ²}(−3h)(−3h) = 9`、`σ²H = ∫_{ℙ²}(−3h)(h) = −3`、`σH² = deg σ^*𝒪(1) = 1`、`H³ = 0`（`dim B = 2`），
逐条等于 `weierstrassSnapperTriple` 的四个特化（`:499,:505`）✓。

## 2.7 docstring 更正（零成本、纯文字）

`StringTheory/WeierstrassSnapperNS.lean:42–44` 现措辞（**已逐字核对**）：

> `weierstrassCY3EulerChi k a b` is defined from the actual `projectiveEulerChar` of the pushforward summands
> `R⁰π_* 𝒪_X(aσ + bH) = 𝒪(b) ⊕ ⨁_{j=2}^a 𝒪(b - 3j)` (and `R¹π_* 𝒪_X = 𝒪(-3)` for `a = 0`, extended to `a < 0` by Serre duality `χ(-D) = -χ(D)` on the CY3).

**缺的一句**：`R¹π_*𝒪_X(aσ+bH) = 0`（`a ≥ 1`）与 `R^qπ_*𝒪_X = 0`（`q ≥ 2`）。
缺了它，只读 `R⁰` 分解会在 `a = 0` 处算出**二次**的 `(b+2)(b+1)/2`，与闭式的**线性** `3b` 直接打架；差值恰是
`χ(B, R¹⊗𝒪(b)) = (b−1)(b−2)/2 = χ(𝒪(b−3))`（即 `(*)$）⟹ **"线性"是 `R¹ ≠ 0` 的指纹，不是符号错、不是 `H` 定义错、不是 `χ` 指错对象**。
建议改成：

> `R⁰π_*𝒪_X(aσ+bH) = 𝒪_B(b) ⊕ ⨁_{j=2}^{a}𝒪_B(b−3j)`（`a ≥ 0`）；`R¹π_*𝒪_X(nH) = 𝒪_B(n−3)`；
> **`R¹π_*𝒪_X(aσ+bH) = 0`（`a ≥ 1`）**；`R^qπ_*𝒪_X = 0`（`q ≥ 2`）。

论文 `sec6.tex:99`/`sec7.tex:127` 若出现"`χ` 等于 `R⁰` 直和的 `χ`"，须在 `a = 0` 处显式补上 `−χ(𝒪(b−3))`。
（`02` §4.2′ 已析出这条；本文把它写进 Part 2 的交付。）另：`:71–76` 的 Honest boundaries 末句"3-fold Chow/intersection
infrastructure absent from `Aglib v4.34.1`"——**本轮亲核发现这句对 `v4.34.1` 过期**：pin `4f65be4e` 的 Aglib 已有
`Cohomology/Proper/{Grauert,LocalCriterion,EulerCharacteristic,Semicontinuity,RankOneOpen,FiberVanishing,FibreDimension}.lean`
与 `Cohomology/FormalFunctions/*`（见 §2.9）。建议只保留"本仓未接上"这一半，删掉"库缺"那一半。

## 2.8 Aglib 里现成、仓库 0 次使用的机器（**本轮亲核，pin `4f65be4e`**）

**仓库侧 grep**（`I:\birkar-local\BirkarProblem6`，469 个 `.lean`，递归 `Select-String`）：

| 模式 | 命中数 |
|---|---|
| `rightDerived` | **0** |
| `SerreLeray` | **0** |
| `higherDirectImage` | **0** |
| `derivedPushforwardPlus` | **0** |
| `moduleCohomologyBaseChangeMap` | **0** |
| `relativeFlat` | **0** |
| `Sheaf.H` | **14 个文件**（`Kodaira.lean` 27 处、`WeierstrassSigmaH0Sheaf.lean` 29 处、`WeierstrassPushforwardIso.lean` 20 处、…） |
| `projectiveEulerChar` | 15 |

**Aglib 侧（源码在盘，逐条读过）**：

| 内容 | 文件:行 | 备注 |
|---|---|---|
| `derivedPushforwardPlus f : DerivedCategory.Plus Z.Modules ⥤ DerivedCategory.Plus X.Modules`（`(pushforward f).rightDerivedFunctorPlus`） | `Cohomology/Functoriality/Pushforward.lean:37`（`:42` `derivedPushforwardPlusUnit`） | `02` 引的 `:37` 指的就是这一条（`rightDerived n` 是 Mathlib 的 `Functor.rightDerived`，不在此文件定义） |
| `higherDirectImageFlatBaseChangeMap (n)` / `_app` / **`_isIso_app`** / `_Iso` | `Cohomology/BaseChange/HigherDirectImage.lean:68,107,131,143` | 假设：`(h : IsPullback a b f j)`、`[Flat j]`（`:63–64`）、`[QuasiCompact f] [QuasiSeparated f]`、`[M.IsQuasicoherent]` |
| 导出投影公式 | `Cohomology/ProjectionFormula/Basic.lean:47`、`TensorPushforward.lean:52`、`StructureUnit.lean:139` | 给 `R¹(nH) ≅ R¹ ⊗ 𝒪(n)` |
| `Sheaf.H`（任意 `q : ℕ`） | 被 `Cohomology/Proper/Grauert.lean:45` 等直接使用 | 仓库已在用（14 文件） |
| `projectiveCohomologyDim` / `projectiveEulerChar` / `projectiveHilbertPolynomial` | `Cohomology/Projective/HilbertPolynomial/EulerCharacteristic.lean:55,65`；`Basic.lean:206` | 仓库已用（15 处 `projectiveEulerChar`） |
| **Grauert（常 `h⁰` ⇒ `R⁰` 自由）** | `Cohomology/Proper/Grauert.lean:37` | `R` Noetherian reduced **local**，`IsProper`，相干 + `relativeFlat` |
| 相干与基变换 / 自由判据 | `Cohomology/Proper/LocalCriterion.lean:46,60,76` | 要 "residue 基变换满"，**不是**要基变换平坦 |
| `χ` 局部常值 | `Cohomology/Proper/EulerCharacteristic.lean:39,53` | |
| `h^q` 上半连续 | `Cohomology/Proper/Semicontinuity.lean:40,53` | |
| 秩一开集、`χ = h⁰ − h¹` | `Cohomology/Proper/RankOneOpen.lean:44,56,90,97` | 直接给 `E` 局部自由秩 1 的路线 |
| **纤维消失 ⇒ 层消失**（EGA III 7.7.5 方向） | `Cohomology/Proper/FiberVanishing.lean:49` | 给 (L4) 与 `R¹(dσ+nH)=0` |
| 纤维上同调维数 `moduleFiberCohomologyDimension = finrank_κ(p) H^q(fibre, M|fibre)` | `Cohomology/Modules/Fibers.lean:40` | 与 Grauert 的"常维数"假设天然配对 |
| 形式函数方向（茎比较） | `Cohomology/FormalFunctions/Local.lean:39,62`、`LocalQuotientEquiv.lean:46`、`LocalThickeningEquiv.lean:47` | |
| `closedFibre_dim ≤ 1`（整源）等 | `Cohomology/Proper/FibreDimension.lean:139,94,125,180` | |
| 两卡 Čech：`twoAffine_isZero_rightDerived_add_two` / `twoAffineRightDerivedOneIsoCokernel` / `…_of_difference_surjective` | `Cohomology/MayerVietoris/AffineComparison.lean:69`；`FirstCohomology.lean:79,103` | 配 §2.2 的两卡覆盖 |
| `SerreLeray` / `SerreLerayEdge` = Serre 类传输（洁仪域形） | `Algebra/Homology/DerivedCategory/RightDerivedFunctorPlus/SerreLeray.lean:38,104`；`SerreLerayEdge.lean:34`（`rightDerived_property_of_positive_diagonal`）；`Serre.lean:136`；`LowDegreeEdge.lean:88` | **不是** `E₂` 谱序列模型 ⟹ `02` (O7) 不变 |
| 双有理 Leray 三角 / 边 | `Cohomology/Proper/DerivedStructure.lean:234,252,269,319,399,427` | 最接近"两列 Leray 边"的现成形状 |

**成本含义（对 `02` §6 表的修正）**：Grauert / 相干与基变换 / 纤维消失 / 上半连续 **不再是"库缺、要自建"**，
而是"**有库但未接本用例**"（要 `IsProper π`、`Flat π`、相干、以及 `R^q` 物件与 `Sheaf.H` 的对接）；
相对对偶（`(R^1)^∨ ≅ π_*ω_{X/B}`）与 `E₂` 谱序列模型仍然是库缺——但**二者都不必需**（前者路线 (d)/(a) 可绕，
后者两列长正合已够）。

## 2.9 Part 2 的诚实缺口清单 + Lean 成本

**(O1) `bundleScheme ≅ 相对 Proj` 桥**（`IsProper π` 的上游；仓库自记于 `WeierstrassRelativeStructure.lean:101–113`）：**1–3 周**，风险中。
**(O2) `Flat π`**：逐卡自由（§1.3 Step 3）：**3–5 天，零风险**。
**(O3) `LocallyOfFinitePresentation π`**：9 卡拼装：**3–5 天**。
**(O8) `π_*𝒪_X ≅ 𝒪_B`**（`weierstrassPushforwardIso` 的 `d = 0` 特化）：**1 行**。
**(O9) 纤维模型判读 `E_b = V(W_b) ⊂ ℙ²`**（加两卡覆盖）：**1–2 周**，风险中（读法必须先钉死）。
**(O5) 纤维 `h⁰=h¹=1`**（任意域、任意支）：**1–2 周**（`p2_eulerChar_twisting_int` + `ℙ²` 线丛 vanish；两卡 Čech 可大幅省）。
**(O4) `R^q` 物件 + `R¹π_*𝒪_X ≅ 𝒪_B(−3)`**：`rightDerived`/`derivedPushforwardPlus` 现成，Grauert 现成（本地版本），
缺的是"接到本用例"（`IsProper`+`Flat`+相干+`moduleFiberCohomologyDimension` 的常值性）：**2–4 周**，风险中（不再是 6 周量级的高风险）。
**(O6) 相对对偶**（`(R¹)^∨ ≅ π_*ω_{X/B}`）：**库缺**；若走 (d)/(a) 则**不需要**。
**(O7) Leray**：只需**两列长正合**（§2.5 的七项列），Aglib 的 `SerreLerayEdge` 已形近：**1–3 周**；
完整 `E₂` 模型 **2–4 月、风险很高、且不需要**（本项不产出任何新数字）。
**(O9′) `ω_X ≅ 𝒪_X` 与 `X ≅ Proj`**：仍是 prose（仓库无）。
**(O10) `Scheme.Modules.pushforward` 与 PR #106 的 Čech 层是两套**：先定哪一套（建议前者，`R^q` 挂其上）。

**合计（不含完整 `E₂`）**：**2–4 个月**人力 + 一轮 PR；**只做"可陈述的 `R¹` + 两列 Leray"最短路径 6–10 周**，
风险集中点从"库缺"下移到 (O1)（`Proj` 桥）与 (O9)（纤维读法）——**这是本轮核对的成本修正**。
零风险三件（`Flat`、`LFP`、`π_*𝒪_X ≅ 𝒪_B`）合计 **1–2 周**；`R¹` + 两列 Leray **6–10 周**。

---

# §3 可直接粘进 `paper30b\sec7.tex` 的 §9 段落（LaTeX，4–10 行）

**段落 1（Part 1：`Pic` 收缩；建议插在 `sec7.tex:127` 的诚实边界处，替换那句「就需要真 $\operatorname{Pic}(X_{f,g})\to^+\mathbb Z^2$ 的满射」）**

```latex
对于 $\operatorname{Pic}(X_{f,g})\to^{+}\mathbb{Z}^2$，真正被消费的其实是
\textbf{收缩}而非满射：PR~\#115 的 \texttt{residual5\_hA'\_of\_pic\_retraction}
只假设一个群同态 $r:\operatorname{Pic}(X_{f,g})\to^{+}\mathbb{Z}\times\mathbb{Z}$ 满足
$r(\mathcal O_X(d\sigma+nH))=(d,n)$，而 $r$ 有无条件构造
$r(P):=(P\cdot F,\;P\cdot\ell+3P\cdot F)$：取纤维 $F=\pi^{-1}(b)$（$k$-点 $b$）与
$\sigma\cong\mathbb P^2$ 中直线 $\ell$，两条输入
$\mathcal O_X(H)|_F\cong\mathcal O_F$、$\mathcal O_X(\sigma)|_F\cong\mathcal O_F(\sigma(b))$
（$\sigma(b)=[0:1:0]$ 恒为光滑 $k$-点，与特征无关），加 PR~\#97 的精确伴随
$\sigma^*\mathcal O_X(d\sigma+nH)=\mathcal O_{\mathbb P^2}(n-3d)$，即
$r(\mathcal O_X(d\sigma+nH))=(d,(n-3d)+3d)=(d,n)$；此 $r$ 正是 PR~\#94 的
Snapper--Kleiman 数值类（$I(D,F)=D_1$、$I(D,\ell)=D_2-3D_1$）。
\textbf{满射（$\operatorname{Pic}(X)\cong\mathbb Z^2$）无附加一般性条件时为假}：
$k=\mathbb C$、$q$ 无重因子六次、$f=0$、$g=cq^3$ 满足 $(4,6)$-极小与 $\Delta=27c^2q^6\not\equiv0$，
但二阶点 $x_0^3=-c$ 给额外截面 $P_{x_0}=[1:x_0q:0]$，而
$[\mathcal O_X(P_{x_0})]\notin\operatorname{im}(\texttt{weierstrassPicHom})$
（限制到光滑纤维 $E_b\cong y^2=x^3+c$ 上，$\mathcal O_{E_b}(P_{x_0}(b))\neq\mathcal O_{E_b}(\sigma(b))$），
故 $\operatorname{Pic}(X)\neq\mathbb Z^2$（本例的 Mordell--Weil 群为 $E_0[2]=(\mathbb Z/2)^2$，
族是常族被 K3 双覆盖 $u^2=q$ 挠出来的）；$\operatorname{Pic}(X)\cong\mathbb Z^2$ 只在
$k=\mathbb C$、very general、先解消的光滑模型上才期望成立，属 Noether--Lefschetz 型计算，本文不作断言。
```

**段落 2（Part 2：`R¹π_*𝒪_X`、两列 Leray、`h^{0,q}`）**

```latex
$\mathcal{R}^1$：已有 $\pi_*\mathcal O_X(d\sigma+nH)\cong\mathcal O_B(n)\oplus\bigoplus_{j=2}^{d}\mathcal O_B(n-3j)$
（PR~\#98）在 $d=0$ 给 $\pi_*\mathcal O_X\cong\mathcal O_B$；纤维（平面三次曲线）由 Koszul 列
$0\to\mathcal O(-3)\to\mathcal O\to\mathcal O_{E_b}\to0$ 得 $h^0=h^1=1$、$p_a=1$，
\textbf{与纤维是否奇异无关}（只用 $W_b\neq0$），故 Grauert／同调与基变换给 $R^1\pi_*\mathcal O_X$ 为线丛，
再由相对对偶配 $\sigma^*\mathcal O_X(\sigma)=\mathcal O_B(-3)$（PR~\#97）或 Hodge 丛
$\pi_*\omega_{X/B}=\mathcal O_B(3)$ 得 $R^1\pi_*\mathcal O_X\cong\mathcal O_B(-3)=L^{-1}$；
本条与本仓欧拉特征公式\textbf{双向一致}：$a=0$ 分支正是
$\chi(\mathcal O(b))-\chi(\mathcal O(b-3))=3b$，动 $R^1$ 即破坏 $2\chi=3a^3-3a^2b+ab^2-a+6b$（PR~\#94）。
把 Leray $E_2^{p,q}=H^p(B,R^q\pi_*\mathcal O_X)$ 写出（真、平坦、有限表示；相对维数 $1$ 给 $R^q=0,\ q\ge2$），
$E_2$ 只有 $E_2^{0,0}=k$ 与 $E_2^{2,1}=k$（$H^2(\mathbb P^2,\mathcal O(-3))=k$）两项、无微分可打故退化，给
$h^{0,q}=(1,0,0,1)$ 与 $\chi(\mathcal O_X)=0$ —— 与 HRR 契约及 $h^{3,0}=h^{0,3}$ 不冲突。
顺带一条措辞更正：$a=0$ 时只写 $R^0$ 分解会算出二次的 $(b+2)(b+1)/2$，与闭式线性 $3b$ 冲突，
差值恰为 $\chi(B,R^1\pi_*\mathcal O_X\otimes\mathcal O(b))=(b-1)(b-2)/2=\chi(\mathcal O(b-3))$，
故 $R^1\pi_*\mathcal O_X=\mathcal O_B(-3)$ 与「$a\ge1$ 时 $R^1=0$」两句都不可省。
\textbf{未做（三条）}：$\pi$ 的 $\mathrm{IsProper}/\mathrm{Flat}/\mathrm{LocallyOfFinitePresentation}$
（上游是 $P\cong\operatorname{Proj}$ 的相对射影丛桥）、$R^q\ (q\ge1)$ 的层机器与 $R^q=0\ (q\ge2)$、
Leray 本身（所需数字只需\textbf{两列} Leray 长正合，不必自建 $E_2$）。
```

**段落 3（状态句，一句）**

```latex
以上两条均为\textbf{自然语言证明}（条件完整、缺口逐条列明），\textbf{尚未}在 Lean 中落为定理；
状态为「证明已完成、形式化为待办」，而非「open」。
```

---

# §4 一页清单

1. **收缩 `r` 真且可构造**：`r(P)=(P·F, P·ℓ+3P·F)`，`r∘ι = id`；需要的只有"纤维概形 + 纤维真性 + 纤维整/1 维 + `deg_F`"，无 Hodge/MMP/解消。
2. **满射假**：`k=ℂ, f=0, g=cq³`（`q` 无重因子六次），`(4,6)`-极小 + `Δ≢0`，`[𝒪_X(P_{x₀})] ∉ im ι` ⟹ `Pic(X) ≠ ℤ²`；
   **更正**：该族是 K3 双覆盖挠出来的，`MW = E₀[2]` 有限，**秩 2 不 ≥3**；秩 ≥3 需另用 `g = b₀²−a³−fa` 的非挠截面机制（[H]）。
3. **`deg` 的边界（新）**：Aglib 的 `deg: Pic → ℤ` 要曲线光滑（`curveDegree` 要 `Properties`；`picardDegree` 要闭点 DVR 茎）；
   奇异纤维上只有因子类群版；**`p = 2` 时每根纤维几何奇异（新算）** ⟹ 要么限制 `p ≠ 2`，要么做 `χ` 版次数（2–4 周）。
4. **`R¹π_*𝒪_X = 𝒪_B(−3)`** 四路线：χ 强制（`(∗)`）、`σ`-拉回 + 相对对偶、Hodge 丛、Hilbert 多项式（`r=1, c₁=−3`）；
   已更正 Hilbert 多项式常数为 `χ(E) − r`；已指出纯数值路线认成 `𝒪_B(−3)` 需 `twistClassHom_p2` 满射（仓库无）。
5. **两列 Leray**：`E₂` 只有 `(0,0)=k`、`(2,1)=k` ⟹ 退化 ⟹ `h^i(X,𝒪_X)=(1,0,0,1)`、`χ(𝒪_X)=0`；不需 `E₂` 模型。
6. **docstring 更正**：`WeierstrassSnapperNS.lean:42–44` 缺 `R¹π_*𝒪_X(aσ+bH)=0 (a≥1)` 与 `R^q=0 (q≥2)`；其 `:71–76` 的"库缺"一句对 `4f65be4e` 已过期。
7. **Aglib 已备、仓库 0 次用**：`derivedPushforwardPlus`（`Functoriality/Pushforward.lean:37`）、
   平坦基变换（`BaseChange/HigherDirectImage.lean:68,131`）、Grauert `Proper/Grauert.lean:37`、相干与基变换 `Proper/LocalCriterion.lean:46,60,76`、
   纤维消失 `Proper/FiberVanishing.lean:49`、`χ` 局部常值 `EulerCharacteristic.lean:39`、上半连续 `Semicontinuity.lean:40`、
   秩一 `RankOneOpen.lean:56,97`、纤维维数 `Modules/Fibers.lean:40`、两卡 Čech `MayerVietoris/*`、`SerreLeray(.Edge)`；**仓库 grep 全为 0**（`Sheaf.H` 例外，14 文件）。
8. **成本**：Part 1 约 1200–2500 行 / 2–5 周（含 `p=2` 补丁 +2–4 周）；Part 2 只做 `R¹` + 两列 Leray 6–10 周（零风险三件 1–2 周），
   `E₂` 模型不值得做。

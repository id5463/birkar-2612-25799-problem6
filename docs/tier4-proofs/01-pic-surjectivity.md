# Tier-4 封存条目 01 — `Pic(X_{f,g}) →⁺ ℤ²` 的满射性（`weierstrassPicHom` 的收缩）

**结论（先给一句话）**
把条目写成「`weierstrassPicHom : ℤ² →⁺ Pic(X_{f,g})` **满射**」是**错的**：它作为无附加一般性条件的陈述在仓库现有的假设（任意域 `k`、任意齐次 `f, g`）下**为假**（存在 `ρ(X) ≥ 3` 的反例，见 §4.1–§4.2）；即使在 `k = ℂ`、`(f,g)` 极一般（very general）的层面对**光滑**模型成立，也属于 Hodge 理论/Noether–Lefschetz 级别的事实，仓库与 Mathlib 都没有任何可用输入。**但**仓库真正消费的 `Residual5` 输入 `residual5_hA'_of_pic_retraction` **不需要满射**，只需要 `weierstrassPicHom` 是一个**可收缩（split）单射**：存在 `r : Pic(X) →+ ℤ × ℤ` 使 `r ∘ weierstrassPicHom = id`。这个弱形式**可以无条件地显式构造**（两条「对曲线取次数」的整数泛函，见 §3），代价只是「纤维作为概形 + 真性 + 曲线次数同态」三件工程，**不需要知道 `Pic(X)` 的秩**。因此该 Tier-4 条目应**改写**为「构造收缩 `r`」，而不是「证满射」。

---

## 元信息（读取记录）

* 仓库：`id5463/birkar-2612-25799-problem6`，本地 clone `I:\birkar-local`。
* 本地 `main` HEAD = `f5f6f0269785cce36d8bd22dfca0024b81297f27`（Merge PR #116）。任务里提到的 `fde0fdd9f6b7` 在本地 clone 中**不存在**（`git cat-file` 报 `Not a valid object name`）；用 `gh api` 查得远端 `main` 头是 `fde0fdd9f6` = "Merge pull request #117 from id5463/agent/ci-oleans-artifact"，**PR #117 只动 CI（oleans artifact 缓存）**，不含 Lean 数学内容。所以 §2 读到的 Lean 内容与远端 `main` 一致。
* 依赖：Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`（`v4.34.1`，`I:\ref-mathlib`）+ `Aglib 4f65be4eafa8964bd1f7a83682e99aa8165bd418`（`I:\birkar-local\.lake\packages\Aglib`）。
* 未修改任何 Lean 仓库文件；本文件是 prose。
* **重要更正**：`PicardGroup` 不在 Mathlib，而在 **Aglib**：`AlgebraicGeometry.Scheme.Modules.Invertible.PicardGroup := LineBundleClass X`（`Aglib/AlgebraicGeometry/Modules/Invertible/Dual.lean:231`），即「可逆模层（线丛）的同构类」构成的 `AddCommGroup`（`Dual.lean:221` 的 `lineBundleClassAddCommGroup`，逆元就是线性对偶层 `dualLineBundle`）。

---

## ① 精确陈述（中文 + English）

### 1.1 对象

按仓库方案层定义（`BirkarProblem6/StringTheory/WeierstrassSchemeDemarkingModel.lean`）：

```
bundleScheme k m                          -- ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(2m) ⊕ 𝒪(3m))（九卡粘合，行 ~3800 区域）
weierstrassGlue k m hf hg : Scheme.GlueData
weierstrassScheme k m hf hg := (weierstrassGlue k m hf hg).glued     -- 行 3868
weierstrassCY3 k hf hg := weierstrassScheme k 3 hf hg                -- 行 3875（m = 3）
weierstrassIncl  : weierstrassScheme k m hf hg ⟶ bundleScheme k m    -- 行 3881，IsClosedImmersion（行 3889）
weierstrassPi    : weierstrassScheme k m hf hg ⟶ p2Base k            -- 行 3897
weierstrassPiP2  : weierstrassScheme k m hf hg ⟶ ProjectiveSpace k (Fin 3)  -- 行 3904
weierstrassSigmaP2 : ProjectiveSpace k (Fin 3) ⟶ weierstrassScheme k m hf hg -- 行 4170
```

* `k : Type` 是**任意域**（`[Field k]`；`weierstrassCY3` 本身只要 `[CommRing k]`，但 `weierstrassPicHom` 需要 `[Field k]`），**特征 2、3 不排除**。
* `f, g : MvPolynomial (Fin 3) k`，`hf : f.IsHomogeneous 12`、`hg : g.IsHomogeneous 18`；**不假设 `Δ = 4f³ + 27g² ≠ 0`**，也不假设纤维光滑。
* `X = weierstrassCY3 k hf hg` 是**九张仿射卡 `Spec k[s,t,a,b]/(W_{i,α})` 粘合**出来的相对 Weierstrass 三次纤维化 `π = weierstrassPiP2`：基 `B = ProjectiveSpace k (Fin 3) = ℙ²_k`，纤维是平面三次曲线 `y²z = x³ + f x z² + g z³`。
* `σ = weierstrassSigmaP2` 是零截面 `[0:1:0]`，且 **`σ ≫ π = id`**（`weierstrassSigmaP2_comp_piP2`，行 4199）。
* `H := π^* 𝒪_{ℙ²}(1)`（对应格向量 `wH = (0,1)`）。
* 关于「`X` 是不是真的 CY3 / 投影三维簇」——**诚实说明**：
  * 按仓库自己记录的约定（`WeierstrassSchemeDemarkingModel.lean` 行 53–57：`π_*𝒪_P(1) ≅ 𝒪 ⊕ L⁻² ⊕ L⁻³`，`L = 𝒪(m)`；坐标 `x ∈ H⁰(𝒪_P(1) ⊗ π^*L²)`、`y ∈ H⁰(𝒪_P(1) ⊗ π^*L³)`、`z ∈ H⁰(𝒪_P(1))`），Weierstrass 方程是 `H⁰(P, 𝒪_P(3) ⊗ π^*L⁶)` 的全局截面。于是
    `ω_P = 𝒪_P(-3) ⊗ π^*(ω_B ⊗ det(𝒪⊕L⁻²⊕L⁻³)) = 𝒪_P(-3) ⊗ π^*L⁻⁶`，
    伴随公式给出 `ω_X = (ω_P ⊗ 𝒪_P(X))|_X ≅ 𝒪_X`（`L = ω_B^{-1} = 𝒪(3)`，故 `π^*L⁻⁶ ⊗ π^*L⁶ = 𝒪`）。**这是 CY 条件**。
  * 但 `X` 在 `Δ = 0` 这条曲线上**总是奇异的**（Weierstrass 模型在 `I₁`/`II` 型纤维处有节点/尖点），所以 `X` 是 **klt、Gorenstein、`ω_X ≅ 𝒪_X`** 的三维簇，**不是光滑三维簇**；`k` 非代数闭时连「klt」也只在 prose 层。
  * 仓库里**没有** `X` 的整体 `IsProper`、没有 `topologicalKrullDim X = 3`、没有 `ω_X ≅ 𝒪_X`（`WeierstrassRelativeCanonicalGlobal.lean` / `…Smooth.lean` 只证相对典范 `ω_{X/B}` 在**光滑仿射卡**上平凡，见 PR #88 / 后续）。「`X` 是投影 CY 三维簇」在仓库中仍是 prose，不是定理。

### 1.2 `weierstrassPicHom`

`BirkarProblem6/StringTheory/WeierstrassLineBundles.lean`（PR #97）：

```
weierstrassSigmaLineBundle (d : ℤ) : LineBundle X
weierstrassDivLineBundle  (d n : ℤ) : LineBundle X          -- 𝒪_X(dσ + nH)，行 1395
weierstrassPicHom : ℤ × ℤ →+ PicardGroup (weierstrassCY3 k hf hg)   -- 行 1406
      (d, n) ↦ classOf X (weierstrassDivLineBundle k hf hg d n)
weierstrassPicHom_base (n : ℤ) :                            -- 行 1602
      weierstrassPicHom (0, n) = pullbackClass π (ProjectiveSpace.twistClassHom k (Fin 3) n)
weierstrassSigmaP2_pullback_picHom (d n : ℤ) :              -- 行 1751
      pullbackClass σ (weierstrassPicHom (d, n)) =
        ProjectiveSpace.twistClassHom k (Fin 3) (n - 3 * d)
weierstrassSigmaP2_pullback_sigma : σ^*𝒪_X(σ) = 𝒪_{ℙ²}(-3)  -- 行 1827
```

`weierstrassPicHom_injective`（`WeierstrassPushforwardIso.lean` 行 2962，PR #98）：`Function.Injective (weierstrassPicHom k hf hg)`，**无条件**（任意 `k`、任意 `(f, g)`）。证明用到 `twistClassHom_p2_injective`（同文件行 2924：`ProjectiveSpace.twistClassHom k (Fin 3) : ℤ →+ Pic(ℙ²_k)` 单射）＋ `weierstrassPushforwardIso`（行 2794：`π_*𝒪_X(dσ+nH) ≅ ⊕_{o ∈ {0}∪[2,d]} 𝒪_{ℙ²}(n-3·poleOrder o)`）＋ `weierstrassH0_eq_one`（行 2909）。

### 1.3 三个候选陈述（精确区分！）

记 `X = weierstrassCY3 k hf hg`、`ι := weierstrassPicHom k hf hg : ℤ × ℤ →+ PicardGroup X`。

* **(S-surj) 满射**（仓库 Tier 2 / Tier 3-a 账本里写的「Still open」）：
  `∀ p : PicardGroup X, ∃ q : ℤ × ℤ, ι q = p`，等价地 `Function.Surjective ι`。
* **(S-iso)**：`∃ e : (ℤ × ℤ) ≃+ PicardGroup X, ∀ q, e q = ι q`（即 `Pic(X) ≅ ℤ²`）。
* **(S-split) 收缩 / 可裂单射**（**这才是 `Residual5` 需要的**）：
  `∃ r : PicardGroup X →+ ℤ × ℤ, ∀ q : ℤ × ℤ, r (ι q) = q`

三者关系：`(S-iso) ⟺ (S-surj) + 单射（已知）⟹ (S-split)`；反过来 `(S-split) ⟹ ι` 的像 `ℤ²` 是 `Pic(X)` 的**直和项**，`Pic(X) ≅ ℤ² ⊕ ker r`，**完全不需要 `ker r = 0`**。所以 **(S-split) 严格弱于 (S-surj)，且本文件的主张是：`(S-split)` 真且可构造，`(S-surj)` 假（作为仓库当前量词的陈述）。**

### 1.4 仓库真正消费的假设（原文）

`BirkarProblem6/StringTheory/WeierstrassCY3DemarkingResidual5.lean:875`（PR #115）：

```lean
theorem residual5_hA'_of_pic_retraction (k : Type) [Field k] {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (r : PicardGroup (weierstrassCY3 k hf hg) →+ ℤ × ℤ)
    (hr : ∀ p : ℤ × ℤ, r (weierstrassPicHom k hf hg p) = p)
    {L' K' : PicardGroup (weierstrassCY3 k hf hg)}
    (h : weierstrassPicHom k hf hg (WeierstrassSnapperNS.wPolar 2) = L' + (K' + K')) :
    WeierstrassSnapperNS.wPolar 2 = r L' + (r K' + r K')
```

即：**一个 `AddMonoidHom` 收缩 `r`（满足 `r ∘ ι = id`）就够**。`L'`、`K'` 可以是**任意** Picard 类（实际应用里它们取 `[𝒪_X(σ')]` 和 `[𝒪_X(kB')]`，`σ'` 是第二条椭圆纤维化的截面）。`(S-surj)` 在这个定理里**从未被用到**。

### 1.5 English versions of the exact statements

**Setting.** `k` is an arbitrary field (characteristic 2 and 3 allowed); `f, g ∈ k[x₀,x₁,x₂]` are homogeneous of degrees 12 and 18 (`hf : f.IsHomogeneous 12`, `hg : g.IsHomogeneous 18`); no smoothness, no discriminant-nonvanishing and no (4,6)-minimality assumption.

**`X`.** `X := weierstrassCY3 k hf hg` is the scheme glued from nine affine charts `Spec k[s,t,a,b]/(W_{i,α})` (rows 3860–3878 of `WeierstrassSchemeDemarkingModel.lean`): the relative Weierstrass cubic `y²z = x³ + f x z² + g z³` inside the projective bundle `bundleScheme k 3 ≅ ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(6) ⊕ 𝒪(9))` over `B = ProjectiveSpace k (Fin 3)`, cut out by a closed immersion (`weierstrassIncl`, row 3881). `π := weierstrassPiP2 : X ⟶ ℙ²_k`, `σ := weierstrassSigmaP2 : ℙ²_k ⟶ X` with `σ ≫ π = id` (row 4199). `H := π^*𝒪_{ℙ²}(1)`. With the convention recorded in the file's header (`π_*𝒪_P(1) ≅ 𝒪 ⊕ L⁻² ⊕ L⁻³`, `L = 𝒪(3)`), the Weierstrass equation is a section of `𝒪_P(3) ⊗ π^*L⁶`, hence `ω_P = 𝒪_P(-3) ⊗ π^*L⁻⁶` and `ω_X = (ω_P ⊗ 𝒪_P(X))|_X ≅ 𝒪_X`; `X` is therefore a (klt, Gorenstein) Calabi–Yau threefold — **but it is singular along `{Δ = 0}` whenever `Δ ≠ 0`, so `X` is not smooth**, and none of `IsProper`, `dim X = 3`, `ω_X ≅ 𝒪_X` is formalized in the repo.

**`PicardGroup X`.** `AlgebraicGeometry.Scheme.Modules.Invertible.PicardGroup X := LineBundleClass X` (Aglib `Modules/Invertible/Dual.lean:231`): isomorphism classes of invertible module sheaves on `X`, an `AddCommGroup` whose inverse is the linear dual.

**`weierstrassPicHom`.** `weierstrassPicHom k hf hg : ℤ × ℤ →+ PicardGroup X`, `(d, n) ↦ [𝒪_X(dσ + nH)]`, with `weierstrassPicHom (0,n) = π^*𝒪_{ℙ²}(n)`, `σ^*𝒪_X(dσ+nH) = 𝒪_{ℙ²}(n−3d)`, and `weierstrassPicHom_injective` (unconditional injectivity).

**The three candidate statements.**
* **(S-surj)** `Function.Surjective (weierstrassPicHom k hf hg)`.
* **(S-iso)** `PicardGroup X ≃+ (ℤ × ℤ)` sending `q ↦ ι q`.
* **(S-split)** `∃ r : PicardGroup X →+ ℤ × ℤ, ∀ q : ℤ × ℤ, r (ι q) = q`.

Implied logic: `(S-iso) ⟺ (S-surj) ∧ injective ⟹ (S-split)`; `(S-split)` says only that `im ι` is a **direct summand** of `Pic(X)`, so `Pic(X) ≅ ℤ² ⊕ ker r`.

**What the repo consumes.** `residual5_hA'_of_pic_retraction` needs exactly `(S-split)` (the `r` and `hr` hypotheses above) — nothing about `Pic(X)` having rank 2.

**Verdict of this note.** `(S-surj)`/`(S-iso)` is **false** under the repo's quantifiers (`∀ k, ∀ f, ∀ g`, §4) and only expected to hold for very general `(f,g)` over `k = ℂ` via Hodge theory; `(S-split)` is **true and constructible** (two curve-degree functionals, §3), though not yet formalized.

---

## ② 仓库里有什么（grep 结果 + PR 号）

| 名称 | 文件 : 行 | 内容 | PR |
|---|---|---|---|
| `weierstrassCY3`, `weierstrassScheme`, `weierstrassGlue` | `WeierstrassSchemeDemarkingModel.lean` 3868 / 3875 / 3860 | 九卡粘合的三维簇 | — |
| `bundleScheme`, `bundleGlue`, `bundleProj`, `bundleProjToP2` | 同上（`bundleScheme k m ≅ ℙ_{ℙ²}(𝒪⊕𝒪(2m)⊕𝒪(3m))`） | 环境投影丛 | — |
| `weierstrassIncl` + `IsClosedImmersion` | 3881 / 3889 | `X ⊂ P` 闭浸入 | — |
| `weierstrassPi`, `weierstrassPiP2`, `weierstrassPiP2_surjective` | 3897 / 3904 / 4221 | 纤维化 `π` | — |
| `weierstrassSigmaP2`, `weierstrassSigmaP2_comp_piP2` | 4170 / 4199 | 零截面及 `σ ≫ π = id` | — |
| `weierstrassSigmaLineBundle`, `weierstrassDivLineBundle` | `WeierstrassLineBundles.lean` 1391 / 1395 | 真实线丛 `𝒪_X(dσ+nH)`（12 卡 Čech 覆盖） | #97 |
| `weierstrassPicHom` | 1406 | `ℤ × ℤ →+ Pic(X)` | #97 |
| `weierstrassPicHom_base` | 1602 | `𝒪_X(nH) = π^*𝒪_{ℙ²}(n)` | #97 |
| `weierstrassSigmaP2_pullback_picHom` | 1751 | `σ^*𝒪_X(dσ+nH) = 𝒪_{ℙ²}(n−3d)` | #97 |
| `weierstrassSigmaP2_pullback_sigma` | 1827 | `σ^*𝒪_X(σ) = 𝒪(−3)` | #97 |
| `weierstrassPushforwardIso`, `_zero` | `WeierstrassPushforwardIso.lean` 2794 / 2833 | `π_*𝒪_X(dσ+nH) ≅ ⊕ 𝒪_{ℙ²}(n−3j)` | #98 |
| `weierstrassH0_eq_one` | 2909 | `h⁰(X, 𝒪_X(dσ)) = 1` | #98 |
| `twistClassHom_p2_injective` | 2924 | `ℤ →+ Pic(ℙ²_k)` **单射**（**无满射**） | #98 |
| `weierstrassPicHom_injective` | 2962 | `ℤ² ↪+ Pic(X)`，**无条件** | #98 |
| `weierstrassCurvePairing`, `weierstrassCurvePairing_apply` | `WeierstrassSnapperNS.lean` 622 / 639 | `N¹ × N₁ → ℤ`，Gram `[[1,−3],[0,1]]`，`D·F = D₁`，`D·ℓ = D₂ − 3D₁` | #94 |
| `wSig/wH/wKB/wDnef/wPolar` | 540–552 | `σ=(1,0)`, `H=(0,1)`, `kB=(0,3)`, `A_b = σ + b·kB` | #94 |
| `weierstrassCurvePairing_det/_left_injective/_right_nondegenerate` | 663 / 670 / 680 | 酉模、左右非退化 | #94 |
| `OneCycle`, `oneCyclePairing`, `divisorNumEquiv`, `curveNumEquiv`, `N1Group`, `N1CurveGroup`, `numericalPairingN1`, `IsNumNef`, `numPullbackHom`/`numPushforwardHom` | 同文件；§7 有叙述 | 一般方案级数值等价空间 | #94 |
| `residual4SigCls`, `residual4KB`, `residual4FibreClass`, `residual4_normal_form` | `WeierstrassCY3DemarkingResidual4.lean` 122 / 126 / 130 / 275 | 数值正规形 `σ'=(1,6−2q)`, `kB'=(0,q)`, `F=(1,0)` | #109 |
| `residual4_hA'`, `residual4_hsigF`, `residual4_hkBF'`, `residual4_hnef` | 172 等 | 四条数值字段成为定理 | #109 |
| `weierstrassPicHom_residual4_hA'` | `…Residual5.lean` 797 | `𝒪_X(A) = 𝒪_X(σ')⊗𝒪_X(kB')^{⊗2}` 的线丛形式 | #115 |
| `weierstrassPicHom_numerical_unique` | 817 | 单射的推论：落在格里的类数值类唯一 | #115 |
| `weierstrassSigmaP2_pullback_residual4Sig/_residual4KB/_wPolar_two` | 825 / 836 / 847 | `𝒪(3−2q)`、`𝒪(q)`、`𝒪(3)` | #115 |
| `residual4_sigma_self_intersection` | 861 | `σ^*𝒪_X(σ) = 𝒪(−3)` | #115 |
| **`residual5_hA'_of_pic_retraction`** | 875 | **唯一缺口：收缩 `r`** | #115 |
| `residual5_snapperTriple_sig_H`, `residual5_pullback_picHom_eq_triple`, `residual5_hA'_triple_degrees` | `WeierstrassResidualGeometricBridge.lean` 119 / 133 / 148 | 三重交 `σ·(dσ+nH)·H = n−3d`；`3 = (3−2q)+2q` | #116 |
| `weierstrassIsCurveX`, 纤维相关 | `(…Residual2).lean` 517 起 | 纤维谓词是**集合层** `π ⁻¹' {p}`，**没有纤维概形** | 早期 PR（见 `docs/FutureWork.md`） |

### 2.1 仓库里**没有**的（逐条，后面 §3/§6 要用）

1. **没有** `Pic(ℙ²_k) ≅ ℤ`：只有 `twistClassHom_p2_injective`（单射）。**没有** `Pic(X) ≅ ℤ²`，**没有** `Pic(X)` 任何秩/有限生成性结论。
2. **没有** `IsProper (weierstrassPiP2 k 3 hf hg)`，**没有** `X` 的 proper/投影性；`weierstrassIncl` 的 `IsClosedImmersion` 是唯一几何性质。
3. **没有** 纤维作为概形：`X` 的 fibre 只以**集合** `π ⁻¹' {p}` 出现（`weierstrassIsCurveX`）。没有 `X ×_{ℙ²} Spec κ(b)`、没有 `topologicalKrullDim (fibre) = 1`、没有纤维的 `IsProper`。
4. **没有** 曲线次数理论（仓库侧）：`degDiv`、`divisorClassDegree`、`curveDegree`、`properCurveProductFormula` 都在 **Aglib** 里，而仓库只 import 了 `Aglib.AlgebraicGeometry.Curves` 的**一个**模块（`Curves/RiemannRoch/EulerCharacteristic.lean`，被某个 `Intersection.lean` 引用），没用过次数机器。**好消息**（已核）：Aglib 侧的这条链是**无条件**的 —— `properCurveProductFormula : ProperCurveProductFormula` 是**定理**（`Curves/Picard/Degree/ProperCurveProductFormula.lean:39`，由已证的曲线 `H¹` 有限性给出，且**保留奇异曲线与任意域**），`curveDegree` 挂的 5 个几何族输入也都有已证生产者（`Curves/SmoothGeometry/{Normality,Regularity,Dimension,Components}.lean` 里的 `smoothFieldNormality`、`smoothFieldRegularity`、`smoothClosedPointDimension`、`smoothFieldDimension`、`normalComponentsOpen`）。详见 §6.1。
5. **没有** `H¹(X, 𝒪_X) = 0`、`R¹π_*𝒪_X`、Serre 对偶、Leray 谱序列 → 因此「`Pic^0(X) = 0`、`Pic(X) = NS(X)` 离散」在仓库里**不可用**（`Residual5` 头文件也自记 `R¹π_*` 未做）。
6. **没有** 光滑性：`X` 在 `Δ = 0` 上恒奇异（见 §1.1），所以任何需要「`X` smooth」的路线（Lefschetz、Kodaira 消失、Hodge 理论）都要先替换成「klt + `ω_X ≅ 𝒪_X`」的版本或需要先做（小）解消。
7. **没有** `Cl(X)` / Weil 除子：`PicardGroup` 只处理可逆层；`X` 非局部阶乘时 `Cl(X) ≠ Pic(X)`，而仓库只谈 `Pic(X)`。

---

## ③ 证明骨架（分编号步骤，逐步标注依据与缺口）

### 3.1 主定理（本文件主张可证的版本）

**命题 A（收缩存在，`(S-split)`，无条件）.** 对任意域 `k`（含特征 2、3）与任意齐次 `f`（12 次）、`g`（18 次），存在群同态
`r : PicardGroup (weierstrassCY3 k hf hg) →+ ℤ × ℤ` 使 `∀ q, r (weierstrassPicHom k hf hg q) = q`。

构造：取两个「对曲线取次数」的整数泛函
`φ_F, φ_ℓ : Pic(X) →+ ℤ`，
`r(P) := (φ_F(P), φ_ℓ(P) + 3 · φ_F(P))`。

**Step 1（选纤维曲线 `F`）.** 取 `k`-点 `b : Spec k ⟶ ℙ²_k`（`[1:0:0]` 足够，`ℙ²_k` 的 `k`-点由仓库的 `p2Glue`/`weierstrassBasePt` 机制给出）。令
`F := X ×_{ℙ²_k} Spec k`（纤维概形，`π` 沿 `b` 的拉回），
`ι_F : F ⟶ X` 是投影。`F` 是 `k` 上的（可能奇异、但整的）算术亏格 1 曲线：仿射卡上正是
`Spec k[x,y]/(y² − x³ − f_i(b) x − g_i(b))`。
*依据*：仓库有纤维的**卡级方程**（`weierstrassChartPoly`, 行 3792）与**整性**（`WeierstrassFibreIrreducible.lean`：`weierstrassAffineFibreRing_isDomain`、`weierstrassAffineFibreScheme_isIntegral`，任意特征、无论光滑/节点/尖点）。
*缺口（G1）*：纤维**概形** `π ⁻¹ᵁ` 的闭纤维（base change）本身未定义；还需要 `F` 的 `IsProper`（来自 `π` 的真性，G2）与 `topologicalKrullDim F = 1`（G3）。

**Step 2（选直线 `ℓ ⊂ σ ≅ ℙ²`）.** 取 `ℓ := σ ∘ ι_ℓ`，其中 `ι_ℓ : ℙ¹_k = ProjectiveSpace k (Fin 2) ⟶ ℙ²_k` 是一条坐标直线（如 `x₁ = 0`）。`ℓ ≅ ℙ¹_k` 是 `X` 里的 `k`-有理曲线，而且是 `σ ≅ ℙ²_k` 里的直线，因此 `ℓ^*∘σ^* = (σ ∘ ι_ℓ)^*`。
*依据*：`pullbackClass_comp`（Aglib `Modules/Invertible/Pullback.lean`）、`σ ≫ π = id`（行 4199）。
*缺口（G4）*：把 `ℙ¹_k ⟶ ℙ²_k` 作为闭浸入、以及 `σ` 是闭浸入（`σ` 是截面，应是闭浸入，仓库只说 `σ ≫ π = id`）都要补。

**Step 3（次数同态）.** 对任何域 `k` 上的真、整、维数 1 的 `k`-概形 `C`，存在群同态
`deg_C : PicardGroup C →+ ℤ`，满足 (i) `deg_C 𝒪_C = 0`；(ii) `deg_C 𝒪_C(p) = [κ(p):k]` 对闭点 `p`；(iii) 对 `k`-有理点 `p`，`deg_C 𝒪_C(p) = 1`。
*依据*：Aglib `AlgebraicGeometry.Scheme.OverField.Curve.Picard.Degree`
（`Curves/Picard/Degree.lean`：`weight`、`degDiv : Divisor →+ ℤ`、`divisorClassDegree (hprod : PrincipalProductFormula) : (Divisor ⧸ principal) →+ ℤ`、`principalProductFormula_of_proper`、`ProperCurveProductFormula`；
`Curves/LineBundleDegree.lean:62`：`curveDegree : PicardGroup X.left →+ ℤ`；
`Curves/Picard/PointDegree.lean:40`：`curveDegree_positiveLineBundle` 即 `deg 𝒪(p) = 1`）。
*关键点（已核实，不是缺口）*：`ProperCurveProductFormula` 在 Aglib 里**已被证明**（`Curves/Picard/Degree/ProperCurveProductFormula.lean:39` 的 `theorem properCurveProductFormula`，由已证的曲线 `H¹` 有限性给出，注释明写"Singular curves, arbitrary fields, residue weights and the original order definition are retained"）；`curveDegree` 挂的 5 个几何族输入也各有已证生产者（`Curves/SmoothGeometry/{Normality,Regularity,Dimension,Components}.lean`）。所以 `curveDegree` 对**光滑**真曲线无条件可用；对**可能奇异**的纤维 `F_b` 走 `degDiv` + `divisorClassDegree` + `principalProductFormula_of_proper`（只需 `IsIntegral`, `IsNoetherian`, `IsProper`, `dim = 1`，同样无条件）；对 `ℓ ≅ ℙ¹_k`（光滑）与 `𝒪(p)` 的 `deg = 1` 用 `curveDegree_positiveLineBundle`。
*缺口（G5，仅剩「搬过来」）*：仓库尚未 import 这些 Aglib 模块（现存唯一 Aglib `Curves` import 是 `Curves/RiemannRoch/EulerCharacteristic.lean`）；`F_b` 的 `IsIntegral` / `IsNoetherian` / `IsProper` / `topologicalKrullDim = 1` 要现搭（见 §6.1）。

**Step 4（两条泛函）.** 定义
`φ_F := deg_F ∘ pullbackClass ι_F : Pic(X) →+ ℤ`，
`φ_ℓ := deg_{ℙ¹} ∘ pullbackClass ι_ℓ : Pic(X) →+ ℤ`。
两者都是群同态（复合两个 `AddMonoidHom`，`pullbackClass` 的加法性用 Aglib 的 `pullbackClass_add`，见 `Modules/Invertible/PullbackTensor/Properties.lean:58`）。
*依据*：`pullback_locallyRankOne`（拉回可逆层仍可逆，Aglib `Pullback.lean`）。
*缺口*：无（纯组装），但要 `deg` 的两份实例。

**Step 5（在 `ι` 的像上求值）.** 对 `q = (d, n)`：
* `φ_F(ι(d,n)) = deg_F ( 𝒪_X(dσ+nH)|_F ) = d · deg_F(𝒪_X(σ)|_F) + n · deg_F(𝒪_X(H)|_F)`（用 `ι`、`pullbackClass`、`φ_F` 三者都是同态）。
  * `𝒪_X(H)|_F = (π ∘ ι_F)^*𝒪_{ℙ²}(1) = (b 常值映射)^*𝒪_{ℙ²}(1) ≅ 𝒪_F`，故 **`deg_F = 0`**（用 `pullbackClass_comp` + Step 3(i)；`b` 是 `k`-点使 `Spec k → ℙ²_k` 上的拉回是一维 `k`-向量空间）。
  * `𝒪_X(σ)|_F ≅ 𝒪_F(σ(b))`：`σ` 是 Cartier 除子，`F ⊄ σ`（`σ` 覆盖基），限制仍是 Cartier 除子；而 `σ(b) = [0:1:0]` 是 `F` 的 `k`-有理点，且**恒为光滑点**（方程 `F = y²z − x³ − fxz² − gz³` 在 `[0:1:0]` 处 `∂F/∂z = y² = 1 ≠ 0`）。故 **`deg_F = 1`**（Step 3(ii)/(iii)）。
  * 于是 `φ_F(ι(d,n)) = d·1 + n·0 = d`。
* `φ_ℓ(ι(d,n)) = deg_{ℙ¹}(𝒪_X(dσ+nH)|_ℓ) = deg_{ℙ¹}((σ∘ι_ℓ)^* 𝒪_X(dσ+nH)) = deg_{ℙ¹}(ι_ℓ^* 𝒪_{ℙ²}(n−3d))`，
  由 PR #97 的 `weierstrassSigmaP2_pullback_picHom`（精确等式，非仅数值同调）与 `𝒪_{ℙ²}(m)|_{ℓ} = 𝒪_{ℙ¹}(m)`、`deg_{ℙ¹} 𝒪(m) = m` 得 `= n − 3d`。
* 于是 `r(ι(d,n)) = (d, (n−3d) + 3d) = (d, n)`。**证毕。**
*缺口（G6）*：`deg_{ℙ¹}(twistClassHom ... m) = m` 这一条要在 `ℙ¹_k` 上做一次 `𝒪(1) = 𝒪(p)`（`p` 为 `k`-点）的计算，即 Aglib 的 `curveDegree_positiveLineBundle` 实例化；`𝒪_X(σ)|_F ≅ 𝒪_F(σ(b))` 要写「Cartier 除子的限制」这一条小引理（仓库的 `weierstrassSigmaCocycle` 已把 `σ` 的局部方程 `u_i = x/y` 算到卡级，可复用）。

### 3.2 为什么这个 `r` 就是论文要的「数值类」

把 `r` 与 PR #94 的 Snapper–Kleiman 配对对上：`weierstrassCurvePairing_apply`（`WeierstrassSnapperNS.lean:639`）给出
`I(D, F) = D₁`（`F = (1,0) = H²`，纤维类），`I(D, ℓ) = D₂ − 3D₁`（`ℓ = (0,1)`，`σ ≅ ℙ²` 里的直线）。
而 `φ_F(D) = D·F = D₁`、`φ_ℓ(D) = D·ℓ = D₂ − 3D₁`，所以
`r(D) = (D·F, D·ℓ + 3·D·F) = (D₁, D₂)`，
**即 `r` 恰是仓库 `ℤ²` 模型里的数值类映射 `Pic(X) → N¹(X)`**（`N¹(X)` 在仓库里就实现为 `ℤ × ℤ`，配对酉模：`weierstrassCurvePairing_det`）。于是 `residual5_hA'_of_pic_retraction` 的假设 `hr` 由 Step 5 满足，其结论就是 `residual4_hA'` 的线丛版。口径完全一致，没有偷换。

### 3.3 满射路线为什么走不通（三条标准路线的逐条检查）

**(i) Lefschetz / (1,1) 定理 / 超曲面 Pic.** `X ⊂ P` 是 `P = ℙ_{ℙ²}(𝒪⊕𝒪(6)⊕𝒪(9))`（光滑 **4 维** 4-fold，`dim P = 2 + 2`）里类 `3H_P + 6π^*H_B` 的**效 Cartier 超曲面**（`weierstrassIncl` 是闭浸入），故 `dim X = 3`。该除子类**丰**：`O_P(1)` 与 `π^*L` 都全局生成（`𝒪⊕𝒪(6)⊕𝒪(9)` 全局生成 ⟹ `O_P(1)` 全局生成），且任何曲线 `C ⊂ X` 上：`C` 被 `π` 收缩时 `H_P·C = deg(O_P(1)|_C) > 0`（`O_P(1)` 在纤维 `ℙ²` 上丰），否则 `H_B·C > 0`。**在 `X` 光滑的前提下**，复 Lefschetz 超平面定理（`dim P = 4`，`dim X = 3`，`i = 2 < 3`）给
`H²(P,ℤ) ≅ H²(X,ℤ)`，从而 `NS(P) ⊆ NS(X)`（**含**，不是等于）。
问题：`NS(X) = H²(X,ℤ) ∩ H^{1,1}(X)`，而 `H^{1,1}(X) ⊋ H^{1,1}(P)` 一般成立（`X` 的 Hodge 分解比 `P` 的大）。要证 `Pic(X) ≅ ℤ²` 就必须证**极一般成员 `h^{1,1}(X) = 2`** —— 这是 Noether–Lefschetz 型定理（需要参数空间、可数并的闭 Noether–Lefschetz 轨迹、Hodge 结构变分），Mathlib 一条都没有。
另外 `X` **不光滑**（§1.1），而 Lefschetz 超平面定理要求光滑；要么先作（小）解消（`X` 沿 `Δ = 0` 有 `A₁`/`A_n` 型奇点），要么换成奇点版（`H²` 的混合 Hodge 理论）——仓库两者都无。
还有：`Pic(P) = ℤ·H_P ⊕ ℤ·π^*H_B` 本身在仓库里**也没有**（只有 `Pic(ℙ²_k)` 的 `twistClassHom` 单射）。

**(ii) 类群 / Chow.** 一般「`X` 是超曲面 ⇒ `Cl(X) = Cl(P)/ℤ[X]`」是**假的**。反例：`E × ℙ¹ ⊂ ℙ² × ℙ¹`（`E` 平面三次）有 `Cl(X) = ℤ²`，而 `Cl(ℙ²×ℙ¹)/ℤ[E×ℙ¹] = ℤ ⊕ ℤ/3`，秩 1 ≠ 2。三次曲面 `S ⊂ ℙ³` 有 `Pic(S) = ℤ⁷ ≠ ℤ`，而 `Cl(ℙ³)/ℤ·3H = ℤ/3`，秩 0 ≠ 7。真正的结论（超曲面 `Pic = ℤ`）走的是 **cohomology + Lefschetz**，不是类群序列。所以我们**不能**用类群捷径拿到 `Pic(X) = ℤ²`；类群序列只能给出「`Pic(P) ↪ Pic(X)`」这一半。而且 `X` 非局部阶乘（`I₁` 纤维处有三维节点，三维节点的局部类群 `ℤ`），`Cl(X) ⊋ Pic(X)` 有可能，仓库只处理 `Pic`。

**(iii) 正合列 / 纤维限制.** `π^* : Pic(ℙ²) → Pic(X)`、`σ^* : Pic(X) → Pic(ℙ²)` 给出 `σ^* ∘ π^* = id`（`σ ≫ π = id`），所以 `π^* Pic(ℙ²)` 是 `Pic(X)` 的直和项；`ι` 的像 `ℤ²` 正是 `π^*Pic(ℙ²) ⊕ ℤ[𝒪_X(σ)]` 在 `(σ, H)` 坐标下的形式。这条路给出的是 **分裂**，不是满射；核 `ker r` 是「数值平凡类」，它在几何上对应纤维限制落在 `Pic⁰(E_b)` 的部分（见 §4.3）。这条路是 §3.1 采用的，也是唯一一条仓库/依赖库里工具齐备的路。

---

## ④ 障碍 / 到底成不成立（反例检索）

### 4.1 `(S-surj)` 在仓库量词下**为假**：等纤维平凡（isotrivial）反例，仍落在论文的源类 `𝔽_ell` 内

取 `k = ℂ`，`q ∈ H⁰(ℙ², 𝒪(6))` 是**无重因子**的六次曲线（`ord_P q ∈ {0,1}` 对每个高度 1 素点 `P`），`c ≠ 0`，令
`f := 0`，`g := c · q³`。
则 `f ∈ H⁰(𝒪(12))`、`g ∈ H⁰(𝒪(18))`，`Δ = 4f³ + 27g² = 27 c² q⁶ ≢ 0`，且
`ord_P f = ∞ ≥ 4`、`ord_P g = 3·ord_P q ≤ 3 < 6`，
所以 `(4,6)`-**极小**成立（不满足 `ord f ≥ 4 ∧ ord g ≥ 6`）：**这是论文 §1 Definition `def:ws` 里允许的源类成员**。
几何：每个 `q(b) ≠ 0` 的纤维 `y² = x³ + c q(b)³` 都同构于常曲线 `E₀ : y² = x³ + c`（代换 `x ↦ q(b)²x`, `y ↦ q(b)³y`），即**等纤维平凡**（isotrivial），`X` 双有理于 `E₀ × ℙ²`。
后果：`E₀(ℂ)` 的每个点（比如三个二阶点 `(x₀, 0)`，`x₀³ = −c`）都给出 `X → ℙ²` 的截面
`P_{x₀} : b ↦ [z : x : y] = [1 : x₀ q(b) : 0]`
（校验：`y²z = 0 = x₀³q³ + c q³ = (x₀³+c) q³` ✓）。这些截面与 `σ` 不同，且一般地给出独立于 `σ, H` 的除子类：`[𝒪_X(P_{x₀})] − [𝒪_X(σ)] ∈ ker r` 非零（其沿纤维的限制是 `Pic⁰(E_b) ≅ E₀(ℂ)` 的非平凡元）。于是 **`rank Pic(X) ≥ 3`（事实上 `MW(E_{ℂ(ℙ²)}) ⊇ E₀(ℂ)` 无限），`Pic(X) ≇ ℤ²`**。
*诚实标注*：这个反例里 `X` 沿 `{q = 0}` 退化得更厉害（`I₀*` 型纤维），`Pic(X)` 与解消后的 `Pic` 不同；但无论如何 `Pic(X)` 不是 `ℤ²`。这条反例只需要「`X` 上存在非平凡的水平除子类」，而这一点由显式截面直接给出。

### 4.2 一般「额外截面」机制（光滑纤维情形下的同类反例）

任取 `f ∈ H⁰(𝒪(12))`、`a ∈ H⁰(𝒪(6))`、`b ∈ H⁰(𝒪(9))`，令
`g := b² − a³ − f·a ∈ H⁰(𝒪(18))`
（`b²`、`a³`、`fa` 都是 18 次 ✓）。则 `P : b_0 ↦ [1 : a(b_0) : b(b_0)]` 是 `π` 的截面（校验 `y²z = b² = a³ + fa + g` ✓），且 `P ≠ σ`。
对一般的 `(f, a, b)`（即 `(f, g)` 落在这个子族的**一般点**，此时 `Δ ≢ 0`、`(4,6)`-极小在整个开集上成立），`P − σ` 在 `MW(E_{ℂ(ℙ²)})` 里非挠（在 `ℙ²` 的一般点做特殊化即可见非挠）。于是
`[𝒪_X(P)] − [𝒪_X(σ)] ∈ Pic(X)` 非零且落在 `ker r` 里 ⟹ **`Pic(X) ⊋ ℤ²`**，`rank Pic(X) ≥ 3`。
*诚实标注*：「`P − σ` 一般非挠」是标准的特殊化论证（非平凡性在 `MW ⊗ ℚ` 上由一般点特殊化检测），但**需要** `MW ⊗ ℚ ↪ NS(X_{res}) ⊗ ℚ / (ℤσ + ℤH)` 这一 Shioda–Tate 型注入的三维版；这是 §4.4 里列为「需要外部定理」的部分。

**结论**：`(S-surj)` 作为 `∀ k [Field k] {f g}` 的全称陈述是**确定地错的**：反例 §4.1 已经够（`k = ℂ`，且 `(f,g)` 仍满足论文的 `(4,6)`-极小与 `Δ ≢ 0` 假设）。所以账本里「surjectivity of `weierstrassPicHom`（`Pic(X) = ℤ²` for very general `f, g`）」这句话**必须带上 `very general` 与 `k = ℂ`（且指解消后的光滑模型）**，否则是假命题。

### 4.3 纤维限制 `Pic(X) → Pic(E_b)` 不是障碍，但它**指出**多余类住在哪里

对光滑纤维 `E_b`（椭圆曲线，有 `k`-点 `σ(b)`）：
`0 → Pic⁰(E_b) → Pic(E_b) →deg ℤ → 0`，且 `Pic⁰(E_b) ≅ E_b(k)`（对 `k = ℂ`，`E_b(ℂ) ≅ ℂ/Λ`，**不可数、可除、非有限生成**）。
* 这**不是** `Pic(X) = ℤ²` 的障碍：在 `Pic(X) = ℤ² = ℤ[𝒪_X(σ)] ⊕ ℤ[𝒪_X(H)]` 的假设下，`Pic(X) → Pic(E_b)` 的像只是 `ℤ·[𝒪_{E_b}(σ(b))]`（`𝒪_X(H)|_{E_b} ≅ 𝒪_{E_b}` 在核里），而 `Pic⁰(E_b) = E_b(k)` 那部分**根本不被碰到**，完全自洽。
* 但它**解释** `ker r`（即 `Pic(X)/ℤ²`）：`P ↦ [𝒪_X(P)] − [𝒪_X(σ)]` 在纤维上的限制是 `P(b) − σ(b) ∈ Pic⁰(E_b)`，所以 `ker r` 是「水平 / Mordell–Weil 型」类，`Pic(X) ≅ ℤ² ⊕ (MW 型部分) ⊕ (垂直部分)`。§4.1–§4.2 的反例都把类造在 `ker r` 里。
* **Gotcha（要避免的错论证）**：不能写「因为 `Pic⁰(E_b) ≠ 0` 而 `Pic(X) = ℤ²`，矛盾」。矛盾不存在；上段正是说明为什么不矛盾。
* **另一个 gotcha**：对**光滑** `X`（解消后）与 `k = ℂ`，`H¹(X, 𝒪_X) = 0`（Weierstrass CY3 的 `h^{1,0} = h^{2,0} = 0`，标准事实），指数列给 `0 → Pic⁰(X) → Pic(X) → NS(X) → 0` 且 `Pic⁰(X) = 0`，`Pic(X) = NS(X)` 是**自由阿贝尔有限秩**（`NS ⊆ H²(X,ℤ)` 无挠）。所以正确的形象是：**`Pic(X)` 离散、自由，但秩可以 > 2**；`NS(X)`（解消后）的秩 = `ρ(X)`。这时「`Pic(X)` 是否含非挠 `Pic⁰(E_b)` 元」一点不矛盾，因为 `Pic(X) → Pic(E_b)` 不在 `Pic⁰` 上离散。

### 4.4 `very general` 版本期望为真（但不是定理，也不在仓库）

对 `k = ℂ` 的一般（very general）`(f,g)`：`X` 的**解消** `ρ = 2`，`h^{1,1} = 2`、`h^{2,1} = 272`、`χ = 2(2 − 272) = −540`。
**自洽性核对（不是证明）**：参数数目 `h⁰(𝒪(12)) + h⁰(𝒪(18)) = C(14,2) + C(20,2) = 91 + 190 = 281`；模掉 `Aut ℙ² = PGL₃`（`dim 8`）与 `(x,y) ↦ (u²x, u³y)` 的 1 维缩放：`281 − 8 − 1 = 272 = h^{2,1}` ✓（与 `h^{1,1} = 2`、`χ = −540` 三数一致）。
这条「`ρ = 2`」的标准论证要么是 Noether–Lefschetz（`H^{1,1}(X)` 在极一般成员处取最小值 2），要么是单值化（monodromy）在 `H²` 上的不变部分计算。两者都远超仓库与 Mathlib 的现有 API。**因此：把 `(S-surj)` 记作「open」，并注明「仅在 `k = ℂ`、very general、且是先解消后的光滑模型上才期望为真」，是唯一诚实的记法。**

### 4.5 基域 `k` 的层面（非代数闭、特征 2/3）

* `k` 非代数闭时，`Pic(X_k) → Pic(X_k̄)^{Gal}` 单射、余核落在 `Br(k)` 里（Hilbert 90 对 `G_m` 一般失败），所以 `Pic(X_k)` **可能比**极大代数闭闭包上的不变部分**更小**，**不会更大**。这意味着即使 `ρ(X_{k̄}) = 2`，也不能从「`k̄` 上成立」推出「`k` 上 `(S-surj)`」；反过来「`k` 上满射 ⟹ `k̄` 上满射」倒是大致成立。**所以 `(S-surj)` 的可能性随 `k` 变小而变差。**
* 特征 2、3 时 Weierstrass 方程 `y²z = x³ + f x z² + g z³`（仓库就写成这个标准形式，**不是**长 Weierstrass 形式）的偏导退化：`p = 2` 时 `∂F/∂y = 2yz = 0`，`p = 3` 时 `∂F/∂x = −3x² − fz² = −fz²`；`Δ = 4f³ + 27g²` 在 `p = 2` 退化成 `g²`、在 `p = 3` 退化成 `f³`，奇点类型（纤维类型）完全不同。对 §3.1 的收缩构造**无影响**：唯一用到的非退化性是 `σ(b) = [0:1:0]` 处 `∂F/∂z = y² = 1 ≠ 0`，与特征无关。
* **奇异纤维不影响 Step 1–5**：`deg` 只需要 `F` 整、真、1 维（Aglib `degDiv`/`divisorClassDegree` 路线），不需要光滑；`σ(b)` 恒光滑。

---

## ⑤ 可直接放进 §7 的一段（3–10 行，中文，标记状态）

> **Tier-4 条目（`Pic(X_{f,g}) →⁺ ℤ²` 的满射性）的诚实状态：满射这一形式应记为 open，且作为无一般性条件的陈述是\emph{假}的；真正需要的形式是\emph{收缩}，它可构造但尚未形式化。** 反例落在论文自己的源类 $\mathfrak F_{\mathrm{ell}}$ 内：$k=\mathbb C$、$q$ 无重因子六次、$f=0$、$g=cq^3$ 满足 $(4,6)$-极小且 $\Delta=27c^2q^6\not\equiv0$，但每根光滑纤维同构于常曲线 $E_0:y^2=x^3+c$，二阶点 $x_0^3=-c$ 给出额外截面 $P_{x_0}=[1:x_0q:0]$，故 $\operatorname{Pic}(X)\supsetneq\mathbb Z^2$、$\operatorname{rank}\operatorname{Pic}(X)\ge3$；同理「选 $g=b^2-a^3-fa$ 强行加一个一般截面」也在开集上给出 $\operatorname{rank}\ge3$。§3.2 已把这类多余类定位在 $\ker r$（纤维限制落到 $\operatorname{Pic}^0(E_b)\cong E_b(k)$ 的水平类）。另一方面，仓库真正消费的假设是 PR~\#115 的 \texttt{residual5\_hA'\_of\_pic\_retraction} 里那一个\emph{收缩} $r:\operatorname{Pic}(X_{f,g})\to^+\mathbb Z^2$（$r\circ\texttt{weierstrassPicHom}=\mathrm{id}$），它严格弱于满射（$\operatorname{Pic}(X)\cong\mathbb Z^2\oplus\ker r$ 即可），并且有无条件构造：取纤维 $F=\pi^{-1}(b)$（$b\in\mathbb P^2(k)$）与 $\sigma\cong\mathbb P^2$ 中的直线 $\ell$，令 $r(P):=(P\cdot F,\ P\cdot\ell+3P\cdot F)$，则 $r(\mathcal O_X(d\sigma+nH))=(d,(n-3d)+3d)=(d,n)$，其中两条输入分别是 $H|_F\cong\mathcal O_F$、$\mathcal O_X(\sigma)|_F\cong\mathcal O_F(\sigma(b))$ 且 $\sigma(b)$ 是 $F$ 的 $k$-有理光滑点，以及 PR~\#97 的精确伴随 $\sigma^*\mathcal O_X(d\sigma+nH)=\mathcal O_{\mathbb P^2}(n-3d)$；这个 $r$ 正是 PR~\#94 的 Snapper--Kleiman 数值类（$I(D,F)=D_1$、$I(D,\ell)=D_2-3D_1$）。因此账本应把它改写成「构造收缩 $r$」；剩余缺口是工程性的：纤维的概形化、$\pi$（或纤维自身）的真性、纤维的整性与维数，以及把 Aglib 现成的曲线次数机器（\texttt{degDiv}/\texttt{divisorClassDegree}/\texttt{curveDegree}，其乘积公式 \texttt{properCurveProductFormula} 在 Aglib 里已是\emph{定理}，且保留奇异曲线与任意域）import 进来并实例化。而「$\operatorname{Pic}=\mathbb Z^2$ 本身」（$k=\mathbb C$、very general、先解消）需要 $h^{1,1}=2$ 的 Noether--Lefschetz 型计算，本文不作断言。

---

## ⑥ 形式化成本估算

### 6.1 命题 A（收缩 `r`）——推荐目标

工作量按 Lean 行数估：**约 1200–2500 行，2–5 周**（含试错）。分解：

| 模块 | 需要的内容 | 现有可复用 |
|---|---|---|
| (a) 纤维概形 `F_b` | `X ×_{ℙ²_k} Spec k`（或 `π` 沿 `b` 的 base change）、`ι_F`、与仿射卡 `Spec k[x,y]/(y²−x³−f_i(b)x−g_i(b))` 的同构 | 仓库的卡级纤维方程 `weierstrassChartPoly`（`…DemarkingModel.lean:3792`）、`weierstrassAffineFibreScheme_isIntegral`（`WeierstrassFibreIrreducible.lean`）；Mathlib `AlgebraicGeometry.Pullbacks`、`Fiber.lean` |
| (b) 真性 / 维数 | `IsProper π`（→ `IsProper F_b`）、`topologicalKrullDim F_b = 1` | **全缺**。`IsClosedImmersion weierstrassIncl` 不够；需要「`bundleProj` 真 + 闭浸入真」的合成。Mathlib 有 `IsProper`、`IsClosedImmersion.isProper`、`Proper.comp`（需确认命名），`bundleProj` 的真性要让 `bundleScheme` 与 Aglib 的 `ProjectiveSpace`/相对 `Proj` 对上，是本表最贵的一格 |
| (c) 曲线次数 | `degDiv`、`divisorClassDegree`、`curveDegree`、`curveDegree_positiveLineBundle`、`properCurveProductFormula` | **Aglib 全有且（已核）无遗留条件输入**：`Curves/Picard/Degree.lean`、`Curves/LineBundleDegree.lean:62`、`Curves/Picard/PointDegree.lean:40`、`Curves/Picard/Degree/ProperCurveProductFormula.lean:39`（定理）、`Curves/SmoothGeometry/*`（5 个几何族的已证生产者）；仓库侧只差 import |
| (d) 限制可逆层 | `pullbackClass`、`pullbackClass_add`、`pullbackClass_comp`、`pullback_locallyRankOne` | **Aglib 全有**：`Modules/Invertible/Pullback.lean:68` 起、`PullbackTensor/Properties.lean:58` |
| (e) 两次求值 | `H|_F ≅ 𝒪_F`（常值映射拉回平凡）、`𝒪_X(σ)|_F ≅ 𝒪_F(σ(b))` 且 `σ(b)` 光滑 `k`-点、`deg_{ℙ¹} 𝒪(m) = m` | PR #97 的 `weierstrassSigmaCocycle` 提供 `σ` 的卡级方程 `u_i = x/y`；`σ ≫ π = id`（行 4199）；`[0:1:0]` 处 `∂F/∂z ≠ 0` 是 3 行代数 |
| (f) 组装 | `r := (φ_F, φ_ℓ + 3φ_F)`，`r ∘ weierstrassPicHom = id` 的逐点计算 | `weierstrassSigmaP2_pullback_picHom`（行 1751）直接可以用 |

**风险点（要如实记账）**：

1. **次数同态不是风险（已核）**：`properCurveProductFormula` 是 Aglib 的**定理**，`degDiv`/`divisorClassDegree` 路线对「整 + 真 + 1 维 + Noether」的**奇异**曲线也成立，`curveDegree` 的 5 个几何族输入都有已证生产者。唯一要做的只是把这些模块 import 进仓库（目前仓库只用了 `Curves/RiemannRoch/EulerCharacteristic.lean` 一处）与实例化。
2. **`X` 不光滑**，所以不能用任何「光滑 `X`」版本的工具（Kodaira 消失、Serre 对偶、Lefschetz）；对 `F_b` 用 `degDiv`/`divisorClassDegree` 路线（**只**需 `IsIntegral`, `IsNoetherian`, `IsProper`, `topologicalKrullDim = 1`）可以绕过光滑性，但 `F_b` 的 `IsIntegral`（整性）目前仓库只有**仿射卡环**层面（`WeierstrassFibreIrreducible.lean`），把「所有卡都整且粘合」刷成「`F_b` 是整概形」要自己写。
3. **`σ(b)` 的 `deg = 1`** 最便宜：`degDiv (single σ(b) 1) = weight σ(b)`，而 `σ(b)` 是 `k`-有理点 ⟹ `weight = 1`（`weight_eq_one` 的版本要 `[IsAlgClosed k]`，这里是手算式 `κ(σ(b)) = k`）；不需要 `σ(b)` 光滑，`𝒪_F(σ(b))` 只要作为 Cartier 除子存在（`σ` 是 Cartier 除子且 `F ⊄ σ`）。
4. **`IsProper π` / `IsProper F_b`** 是最贵的一格；如果目标只到 `residual5_hA'_of_pic_retraction` 的 `hr`，只需 `F_b` 自身的真性（`F_b → Spec k` 的真性），可由「`bundleScheme` 沿 `ℙ² → Spec k` 的真性 + `weierstrassIncl` 闭浸入」合成，但 `bundleScheme` 的真性同样没有现成的。

### 6.2 命题 (S-surj) / (S-iso)——不建议立项

需要的输入，按最小需求列：

1. `Pic(ℙ²_k) ≅ ℤ`（现在只有 `twistClassHom_p2_injective`）。这一条是「`ℙ²` 的线丛分类」的完整计算，仓库/依赖库里都没有（Aglib 有 `Curves/ProjectiveLine/*` 但那是 `ℙ¹`）。
2. `Pic(P) ≅ ℤ²`，`P = ℙ_{ℙ²}(𝒪⊕𝒪(6)⊕𝒪(9))`（环境投影丛的线丛分类）。
3. `Pic(P) → Pic(X)` 的单射（复 Lefschetz 超平面定理，需 `X` 光滑 ⟹ 先解消；解消的存在性、`ρ` 的变化都要写）。
4. `h^{1,1}(X) = 2` 对 very general `(f, g)`（Noether–Lefschetz / monodromy）。**Mathlib 里 `Hodge` 结构、monodromy、Noether–Lefschetz 一条都没有**；这不是「几千行 Lean」的量级，是「先造一个 Hodge 理论库」的量级。就其本身，**不可行**。
5. 若要处理非代数闭 `k`：Galois 下降 + `Br(k)`（Hilbert 90 失败），又一层外部理论。

**估算：≥ 10 年量级 / 或直接记为「不作形式化目标」。** 因此仓库账本里把 Tier 2 / Tier 3-a 的「surjectivity still open」保留为 open 是对的，但**应加注**：这条 open 项**不是** `Residual5` 的前置条件（`residual5_hA'_of_pic_retraction` 只需要 (S-split)），否则会把一个可闭合的条目挂在一条不可闭合的条目上。

### 6.3 若只想先补 `Residual5` 的缺口而不做 (a)(b)

两条路，按成本从低到高：

* **路 1（推荐）：直接造 `r`**（= §6.1）。写一条 Lean 引理
  `theorem weierstrassPicHom_hasRetraction (k : Type) [Field k] {f g} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) : ∃ r : PicardGroup (weierstrassCY3 k hf hg) →+ ℤ × ℤ, ∀ q, r (weierstrassPicHom k hf hg q) = q`
  然后 `residual5_hA'_of_pic_retraction` 的 `r` 和 `hr` 两个假设就直接被实例化，`Residual5` 的这一条缺口闭合，且**不改动** `Residual4`/`Residual5` 的任何字段（只加不减）。
* **路 2（只在两枚具体类上做，比 `(S-split)` 更弱，但**不能**直接喂 `residual5_hA'_of_pic_retraction`）**：把 `Residual4` 里的 `L'`、`K'` 换成**数值类元**（即改假设为「`[𝒪_X(σ')]`、`[𝒪_X(kB')]` 落在 `ℤ·[𝒪_X(σ)] + ℤ·[𝒪_X(H)]` 的格点里」）。注意这个削弱**不是** `(S-split)`：`(S-split)` ⟹ 该假设（收 `r` 之后 `r(L')` 就是格点坐标），反之只需那两枚类，不需要全局 `r`。改假设会动 `Residual4` 的结构体（与仓库「不修改已合并模块」的政策冲突），且只是把 open 项挪了个位置，**没有减少 open 的数目**。故不推荐。

**结论**：与其加假设，不如把 `r` 造出来（§6.1）。

---

## 附：一页结论清单

1. `weierstrassPicHom : ℤ × ℤ →+ Pic(X)` 是**无条件单射**（PR #98）。
2. 它的**满射性**在仓库的量词下（任意域、任意 `(f,g)`）**为假**；在 `k = ℂ`、very general、解消后的光滑模型上**期望为真**（`ρ = 2`，`h^{1,1}=2, h^{2,1}=272, χ=−540`，模空间计数 `91+190−8−1 = 272` 自洽），但需要 Noether–Lefschetz/Hodge 理论，**仓库与 Mathlib 都没有**。因此「满射」只能记为 **open（且不加 `very general` 时是假命题）**。
3. `residual5_hA'_of_pic_retraction` **不需要满射**，只需**收缩** `r`（像为直和项）。收缩**可无条件构造**：`r(P) = (P·F, P·ℓ + 3·P·F)`，其中 `F` 是纤维、`ℓ ⊂ σ ≅ ℙ²` 是直线；这正是 PR #94 的 Snapper–Kleiman 数值类映射。用到的输入只有：`H|_F ≅ 𝒪_F`、`𝒪_X(σ)|_F ≅ 𝒪_F(σ(b))`（`σ(b)` 为光滑 `k`-有理点，`∂F/∂z = y² ≠ 0`）、PR #97 的 `σ^*𝒪_X(dσ+nH) = 𝒪_{ℙ²}(n−3d)`，以及**曲线次数同态**（Aglib 有且已核为无条件：`properCurveProductFormula` 是定理、`curveDegree` 的 5 个几何族输入都有已证生产者；仓库只差 import 与实例化）。
4. 因此本 Tier-4 条目应改写为「**构造收缩 `r`**」，成本约 1200–2500 行 Lean / 2–5 周（最贵的一格是 `π` 或纤维的真性，加上纤维概形化与 `IsIntegral`/`dim = 1`）；「满射 `Pic(X) ≅ ℤ²`」应作为另一个**不在同一依赖链上**的条目，标记为「需新库，暂不作形式化目标」。
5. 反例（落在论文 `𝔽_ell` 内）：`k = ℂ`、`f = 0`、`g = c q³`（`q` 无重因子六次）满足 `(4,6)`-极小与 `Δ ≢ 0`，但 `Pic(X) ⊋ ℤ²`、`rank ≥ 3`。

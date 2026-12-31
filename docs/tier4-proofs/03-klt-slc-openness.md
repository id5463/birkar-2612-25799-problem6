# Tier-4 第 3 项：族层 `IsSlc` / `IsKlt` 及其开性（Kollár *FoVG* Def–Thm 4.7 领地）

**自然语言证明与诚实缺口分析（非 Lean）**
仓库 `id5463/birkar-2612-25799-problem6`（本地克隆 `I:\birkar-local`，**`main` 头部实为 `f5f6f02`
「Merge pull request #116」**；题面所记的 `fde0fdd9f6b7` 在本克隆对象库里不存在——`git cat-file -t` 报
`Not a valid object name`，故本文所有行号/名字以本克隆 `f5f6f02` 为准；工作区另有未跟踪文件），
论文 `I:\birkar-paper-draft\paper30b`（§7 `sec7.tex`，§1 `sec1.tex`，§3 `sec3.tex`），
笔记 `a3-extension-notes.md`、`a3-loci-notes.md`、`scout-notes.md`、`paper30b/sync-notes.md`。
规则：本次只用本地读与 `I:\gln-repo`、`I:\ref-mathlib` 的离线核对，未联网，未改动 Lean 仓库，未跑 `lake`/`lean`。

---

## 0. 一句话结论

**族层 `IsSlc` / `IsKlt` 与其开性目前三样都没有——谓词没有、族没有、定理没有；而纤维方向（平面三次曲线 `E_b`）该有的几何几乎全在仓里，只差一层 scheme 级谓词。**

具体地：`kltOpens` 是 `OpenKltMinLocus` 的**输入字段**（`Rules/WeierstrassOpenSubfunctorA3.lean` L360–364），
仓里唯一的 klt 词汇 `Vendor/LogPairs.IsKlt` 是「域上、逐簇、对 `LogPair`、且挂在**无实例**的 class
`HasModelCalculus` 上」；`IsSlc`、Serre `S₂`、`G₁`、半正规（seminormal）、`Diff`（正规化差异）、
`ℚ`-Gorenstein 一概**不存在**。gln 的 `TauCeti.AlgebraicGeometry.{IsKltOn, IsLogCanonicalOn, IsPltExceptional}`
（`I:\gln-repo\fp\analytic_logdisc.lean`，未移植）是**赋值族级**的抽象谓词，**没有族、没有开性**。
要证的定理形状是

```
{s ∈ S : (X_{\bar s}, Δ_{\bar s}) is slc}  is Zariski open in S
```

（及其 klt / lc 变体），前提是 `π : X ⟶ S` 平坦、真、有限表现、几何纤维纯维、`K_{X/S}` 在余维 1 `ℚ`-Cartier、
`Supp Δ` 不含纤维。**它不是从已证的 Kodaira/深度分层或 `ResidueUpperSemicontinuity` 能推出来的**：
前者给出的是**系数基**上的开性（`Uslc = depthBaseOpens F G 2 3`），却**仍允许 `II/III/IV` 型纤维点**，
故 `Uslc` 不是 slc 轨迹；后者是纤维 `h⁰` 上半连续，与赋值差异同形不同物。

---

## ① 精确陈述

### 1.1 仓里现有的两套 klt 词汇，以及逐字内容

**(A) `BirkarProblem6/Vendor/LogPairs.lean`**（atlas-lean 的裁剪移植）。

```
structure NormalVariety (k : Type u) [Field k] (n : ℕ) where
  X : Over (Spec (CommRingCat.of k))
  [integral] [noetherian] [separated] [finiteType] [quasiCompact]
  normal : IsNormalIntegral X.left                  -- ∀ x, IsIntegrallyClosed (stalk x)
  dimension : topologicalKrullDim X.left = (n : ℕ)

structure LogPair (k) (n) where
  variety : NormalVariety k n
  canonical : CanonicalData variety                  -- 有理 n-形式 + 每个余维 1 点处 canonical frame
  boundary : RealWeil variety                        -- 有效实 Weil 除子 (PrimePoint →₀ ℝ)
  effective : ∀ p, 0 ≤ boundary p
  adjoint : CartierCombination variety               -- 归一化 K + Δ 的 Cartier 组合
  normalized : adjoint.divisor = realCast (canonicalDivisor canonical) + boundary

structure BirationalModel (P : LogPair k n) where
  variety : NormalVariety k n
  map : variety.X ⟶ P.variety.X      -- [IsProper] [IsBirationalMorphism]
  data : BirationalData P variety map

class HasModelCalculus (P : LogPair k n) : Prop where
  data : ∀ (W : NormalVariety k n) (f : W.X ⟶ P.variety.X) [IsProper f.left],
    IsBirationalMorphism f.left → Nonempty (BirationalData P W f)

def logDiscrepancy (M : BirationalModel P) (p : PrimePoint M.variety) : ℝ :=
  1 + (canonicalDivisor M.data.canonical p : ℝ) - pulledCombinationCoefficient M P.adjoint p

def IsKlt (P : LogPair k n) : Prop :=
  HasModelCalculus P ∧ ∀ M : BirationalModel P, ∀ p : PrimePoint M.variety, 0 < logDiscrepancy M p

def IsLogCanonical (P : LogPair k n) : Prop :=
  HasModelCalculus P ∧ ∀ M : BirationalModel P, ∀ p : PrimePoint M.variety, 0 ≤ logDiscrepancy M p

theorem IsKlt.isLogCanonical : IsKlt P → IsLogCanonical P
def IsQFactorial (V : NormalVariety k n) : Prop :=
  ∀ D : IntegerWeil V, ∃ m : ℕ, 0 < m ∧ ∃ C : CartierLine V, C.divisor = m • D
```

要点（三条，全部关键）：

1. **它是「域上、逐簇、对」的谓词**：`normal variety over a FIELD k`，`LogPair k n` 是**对**，
   没有底 `S`、没有相对对象、没有「族」、没有「纤维 vs 总空间」的区分。
2. **`HasModelCalculus` 是 `class` 且全仓无实例**。仓内唯一见证是 `Vendor/LogPairsWitness.lean`
   的 `normalVarietyC : NormalVariety ℂ 0`（`n = 0`、`Spec ℂ`；`coheight_specC_ne_one` 证余维 1 点集为空）。
   所以 `IsKlt P` 在 `n = 3` 上**条件化且基本不可居留**：`IsKlt P` 的证明项要先给出 `HasModelCalculus P`。
3. **没有 `IsSlc`**。半正规、`S₂`、`G₁`、`Diff`（正规化差异：`Diff := ∑_q d_q q`，`d_q` 是 `ν^*(ω_Y)` 的
   生成元在 `q` 的**极点阶**；约定 `ν^*(K_Y) = K_{Y^ν} + Diff`，与仓里 `WeierstrassNodalSLC` 一致）
   在仓里**一个字都没有**；
   没有 `ℚ`-Cartier / `ω^{[m]}` 谓词（`IsQFactorial` 是最接近的，且只对整 Weil 除子）。

**(B) gln 的 `TauCeti.AlgebraicGeometry.{IsLogCanonicalOn, IsKltOn, IsPltExceptional}`**
（`I:\gln-repo\fp\analytic_logdisc.lean` L408/423/437；**未移植进本仓**）：

```
def IsLogCanonicalOn (S : Set E) (center : E → Set X) (a₀ : E → ℝ)
    (mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)) (Δ : RealWeilDivisor I) (V : Set X) : Prop
-- 对一切 e ∈ S，若 center e 与 V 交非空且非平凡，则 0 ≤ 1 + a₀ e - mult_e Δ
def IsKltOn ...      -- 同上，严格 0 <
def IsPltExceptional (S exc : Set E) (a₀) (mult) (Δ) : Prop   -- 只对例外除子
```

配套（同文件，全部是**代数性质**，没有任何开性）：`IsKltOn.isLogCanonicalOn`、`mono_set`、`mono_valuations`、
`combo`（凸性）、`IsKltOn.isDivisorialLogTerminalOn`、以及两个 `ℙ¹` 坐标权玩具例（`finTwoCoordMult`，
L967/L975/L1009/L1016：证 `IsKltOn` 成立 / 不成立）。**读法**：这是 `Vendor/LogPairs.IsKlt`
同一个「形状」的抽象版（赋值集 `E` + 中心映射 + 多重性函数），**只提供词汇，不含开性，不能 discharge `kltOpens`**。

### 1.2 真正缺的 `Prop`（英文精确陈述）

**（P1）纤维谓词**。设 `k` 为特征 `0` 域，`Y` 为 `k` 上真、有限型、纯维 `d` 的概形，`Δ` 为 `Y` 上有效 `ℚ`-Weil 除子。

```
IsSlcFiber (k) (Y) (Δ) : Prop
  := (∀ x : Y, Serre_S2 (stalk x))                                   -- S₂
   ∧ (∀ x : Y, coheight x ≤ 1 → Gorenstein (stalk x))                -- G₁
   ∧ (Δ is a boundary: ∀ x, 0 ≤ coeff_x Δ ∧ coeff_x Δ ≤ 1 ∧ ⌊Δ⌋ = 0)
   ∧ (∀ x : Y, Seminormal (stalk x))                                  -- 半正规
   ∧ (∃ m > 0, ω_Y^{[m]} is invertible at every codim-1 point)        -- 余维 1 处 ℚ-Gorenstein
   ∧ (let ρ : Y^{sn} → Y be the seminormalization, Diff_ρ the divisorial difference:
        K_{Y^{sn}} + Δ^{sn} + Diff_ρ = ρ^*(K_Y + Δ)
        ∧ (Y^{sn}, Δ^{sn} + Diff_ρ) is lc at every point of Y^{sn})

IsKltFiber (k) (Y) (Δ) : Prop
  := (∀ (Z → Y proper birational) [Z normal] (E prime divisor on Z),
        0 < a(E ; Y, Δ))                                            -- 严格差异；亦蕴含 Y 正规、⌊Δ⌋=0
```

**约定（必须写死，否则全部陈述会串味）**：「`Y` 是 slc / klt」= 「对 `(Y, 0)` 是 slc / klt」。
`slc`、`klt`、`lc` 都是**对**的性质，不是簇的性质。

**（P1′）等价形式（对 `Δ = 0`）**：`IsSlcFiber` 可以用「`Y` 半正规 + `ν : Y^ν → Y` 正规化 +
`Diff := ∑_q d_q q`（`d_q` = `ν^*(ω_Y)` 的生成元在 `q` 处的**极点阶**；约定
`ν^*(K_Y) = K_{Y^ν} + Diff`，与仓里 `WeierstrassNodalSLC` 的 `ν^*K_C = K_{\tilde C} + p_1 + p_2` 一致）
且**每个** `d_q ≤ 1`」来陈述；这就是 Kollár 的 `slc` 判据的 normalization/半正规形式。
**两条要分开记，别合并**：`Y` 半正规（Swan 判据）与 `d_q ≤ 1`（`Diff` 界）是**两个独立条件**，
一个满足另一个可以失败（`IV` 的普通三重点是反例，见 1.3 表）。
`IsKltFiber` 蕴含 `Y` 正规，所以对 `Δ = 0` 有 `IsKltFiber ⟹ Y` 正则（低维时可逆）。

**（P2）族谓词**。设 `S` 为约化局部 Noether 的 `ℚ`-概形（特征 `0`，论文的 `\mathfrak F` 设定），`π : X ⟶ S`。

```
IsSlcFamily (S) (π : X ⟶ S) (Δ : QWeilDivisor X) : Prop
  := Flat π ∧ LocallyOfFinitePresentation π ∧ IsProper π
   ∧ (∀ s : S, ∀ κ : Field, ∀ s̄ : Spec κ ⟶ S factoring through s,
        IsSlcFiber κ (X ×_S Spec κ) (Δ ×_S Spec κ))      -- 几何纤维逐点
```

**（O）开性定理——本项真正要的定理**。两种写法（等价，但第二种才是数学内容）：

```
-- (O-iso)：整体轨迹的开性
theorem isOpen_slcFibreLocus
    (S : Scheme.{u}) [reduced, locally noetherian, char 0]
    (π : X ⟶ S) [Flat π] [LocallyOfFinitePresentation π] [IsProper π]
    [geometric fibres of pure dimension d]
    (Δ : QWeilDivisor X) [Δ effective, no fibre of π is contained in Supp Δ]
    [K_{X/S} is ℚ-Cartier at every codim-1 point of X]
  : IsOpen { s : S | IsSlcFiber κ(s̄) (X_s̄) (Δ_s̄) }

-- (O-pt)：真正的内容（与 IsOpen 形式可互推，因为 IsOpen ⟺ 每个点有邻域）
theorem isSlcFiber_openAt (s₀ : S) :
    IsSlcFiber κ(s₀̄) (X_s₀̄) (Δ_s₀̄) →
    ∃ U : S.Opens, s₀ ∈ U ∧ ∀ s ∈ U, IsSlcFiber κ(s̄) (X_s̄) (Δ_s̄)

-- 同形变体：把 IsSlcFiber 换成 IsKltFiber（严格差异）、IsLcFiber（非负差异）。
```

**（I）`kltOpens` 的 discharge 形状**（把输入字段变成定理；与仓里 `OpenKltMinLocus` 逐字对齐）：

```
-- weierstrassParamScheme = Spec (MvPolynomial (Fin 2) (ULift ℤ)) = Spec ℤ[f, g]
theorem exists_kltOpens :
    ∃ V : (weierstrassParamScheme.{u}).Opens,
      (∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ weierstrassParamScheme.{u}),
          s.base ⁻¹' (V : Set _) =
            { p : Spec (CommRingCat.of R) |
              IsKltFiber (κ(p)) (X_{s(p)}) (t • σ_{s(p)} + (t * c) • π^* div(Δ_{s(p)})) })
    ∧ (∀ (R) [CommRing R] (s : …),
          Set.range s.base ⊆ (V : Set _) ↔
            ∀ p : Spec (CommRingCat.of R), IsKltFiber (κ(p)) (X_{s(p)}) (…))
```

第二合取式（**极大性 clause**）**已经免费**：由
`Ports/GlnLocallyClosedLocus.exists_opens_forall_range_subset_iff_eq_univ_of_forall_isOpen`
加上 `Rules/WeierstrassA3Maximality.opens_le_of_forall_range_subset_spec`；
所以 `kltOpens` 从输入字段变成可计算开集，**只差（P1）+（O）**，别的都不差。

### 1.3 「在什么对象上」——三个读法必须分开，且各不相同

题目问：(a) 总空间 `X_{f,g}`（三维）、(b) 纤维 `E_b`（平面三次曲线）、(c) 对 `(X_{f,g}, π^*Δ)`。
**答案是：三个都在用，但它们是三个不同维度的陈述，而且 `kltOpens` 要的是 (a)+(c)，不是 (b)。**

设几何底 `B = ℙ²`，`π : X_{f,g} ⟶ B`，短 Weierstrass 方程 `y² = x³ + f x + g`，`Δ = 4f³ + 27g²`，
`D_c = σ + c π^*\div Δ`（`\div Δ = 12K_B` 的截面），参数基 `S = Spec ℤ[f,g]`（或 `Spec ℤ[1/6][f,g]`）。

| 读法 | 对象 | 维数 | `slc` 的含义 | 仓里状态 |
| --- | --- | --- | --- | --- |
| **(b) 曲线级** | `(E_b, 0)`，`E_b = X_b ⊂ ℙ²` | 1 | 半正规 **且** `Diff` 系数 ≤ 1（合起来即：约化 + 只有结点）| 代数证书齐，**谓词缺** |
| **(b′) 平面对级** | `(ℙ², E_b)` 或 `(𝔸², E_b)` | 2 | 反伴随等价于 `(E_b, 0)` slc | 数值表逐行齐（`fiberLct`）|
| **(c) 三维对级** | `(X_{f,g}, t σ + t c π^*\div Δ)` | 3 | 小 `t` 窗口内的 klt/lc | 只有逐赋值差异（数值/权重）|
| **(a) 成员级** | `X_{f,g}` 本身（参数基 `S` 的纤维）| 3 | `(X_{f,g}, 0)` / `𝔉 ⊂ 𝔉_{slc}(d, …)`，`d = 3` | **无**（`kltOpens` 要的正是这个）|

**为什么 (b) 与 (b′) 等价、且不能与 (c) 混**：

- `t = 1` 时 `(ℙ², E_b)` **从不** klt（`E_b` 本身是系数 1 的分支，`a(E_b) = 1 − 1 = 0`），所以「`(ℙ², E_b)` 是 klt」
  这句话对 `t = 1` 是**假**的；`(ℙ², t E_b)` 对 `t < \lct` klt。仓里 `BlowupLogDiscrepancy.lean` 把这个门槛
  逐类型证死了：
  - `node_log_discrepancy_and_klt_iff : (0 < 1 − t ∧ 0 < 2 − 2t) ↔ t < 1`（`I_1` 结点，1 次吹起）
  - `cusp_log_discrepancies_and_klt_iff : … ↔ t < 5/6`（`II` 尖点，3 次吹起，拉回重数 `2,3,6`）
  - `tacnode_log_discrepancies_and_klt_iff : … ↔ t < 3/4`（`III`，2 次吹起）
  - `triple_point_log_discrepancy_and_klt_iff : … ↔ t < 2/3`（`IV`，1 次吹起）
  - `du_val_star_weighted_discrepancies`（加权吹起 `weightedBlowupLogDisc`）：`1−2c, 1−3c, 1−4c, 1−6c`
    即 `I_0^* ↦ 1/2`、`IV^* ↦ 1/3`、`III^* ↦ 1/4`、`II^* ↦ 1/6`；
  - 汇总成 `KodairaFiber.fiberLct`：`I n ↦ 1`（**所有 `n ≥ 0`**）、其余七类 `< 1`。

- 于是 `t = 1` 的读数是：**`(𝔸², E_b)` 是 lc ⟺ `fiberLct ≥ 1` ⟺ Kodaira 型是 `I_n`**。
  三条等价链（**注意第一条的第二环，见下方更正**）：
  ```
  (E_b, 0) slc  ⟺  E_b 半正规 ∧ ν^*(ω_{E_b}) 至多单极点（即 Diff 极点阶 ≤ 1）  ⟺  型 ∈ {I_n : n ≥ 0}
  (E_b, 0) klt  ⟺  E_b 光滑（klt 蕴含正规）                                     ⟺  型 = I_0
  (ℙ², E_b) lc  ⟺  (E_b, 0) slc（E_b 是 ℙ² 的 Cartier 除子时的反伴随）           ⟺  型 ∈ {I_n : n ≥ 0}
  ```
  **更正（重要，别再说成「半正规就够」）**：1 维约化曲线时 `S₂`、`G₁`、余维 1 的 lc **自动**，
  但 `slc` 还剩**两件**而不是一件：①半正规；②正规化差异 `Diff`（`d_q` = `ν^*(ω_C)` 生成元在 `q` 处的
  极点阶，约定 `ν^*(K_C) = K_{\tilde C} + Diff`）**每个系数 ≤ 1**。**半正规单独不蕴含 slc**：
  `IV` 的普通三重点 `k[[x,y]]/(xy(x+y)) ⊂ k[[t]]³`（像 `{(f_1,f_2,f_3): f_1(0)=f_2(0)=f_3(0)}`）
  是**半正规**的（若 `b²,b³ ∈ A`，令 `c_i = f_i(0)`，则 `c_1²=c_2²=c_3²` 且 `c_1³=c_2³=c_3³` 迫使 `c_i` 全等，
  故 `b ∈ A`），但 `ν^*(ω_C)` 在三条分支上各是**二阶极点**（`η = dx/F_y = dx/(x²+2xy)`，在 `x=0` 上用
  `dy/y²`），即 `Diff = 2Q_1+2Q_2+2Q_3`，系数 `2 > 1` ⟹ **不 lc ⟹ 不 slc**。与 `lct = 2/3 < 1` 一致 ✓。
  同理 `II`（`Diff = 2Q`，`lct = 5/6`）、`III`（两分支各 `2Q_i`，`lct = 3/4`）都是系数超界的失败；
  `I_1`（node）是 `Diff = p_1 + p_2`，系数恰为 1 ⟹ lc ⟹ slc；`I_n (n≥2)` 在每个结点处 `1+1` ⟹ slc。
  **这正好是仓里 `fiberLct` 表的分界线**：`fiberLct = 1` 的恰好是 `I_n`。已审计数值与几何判据**逐行一致**，
  这是本项最扎实的一条「事后核对」，但它**不是** scheme 级的 `IsSlc`/`IsLc` 定理。

- 逐类型表（`E_b` 作为**曲线**的 slc / klt，与 `(ℙ², E_b)` 的 lc）：

  | 型 | 既约 | 半正规 | `Diff` 系数 ≤ 1 | `(E_b,0)` slc | `(E_b,0)` klt | `(ℙ²,E_b)` lc | `fiberLct` | `ord Δ` |
  | --- | --- | --- | --- | --- | --- | --- | --- | --- |
  | `I_0` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | 1 | 0 |
  | `I_n (n≥1)` | ✓ | ✓（全是结点）| ✓（每个结点处 `1+1`）| ✓ | ✗ | ✓ | 1 | n |
  | `II` 尖点 | ✓ | ✗（`k[t²,t³] ∌ t`）| ✗（`2Q`）| ✗ | ✗ | ✗（`1 > 5/6`）| 5/6 | 2 |
  | `III` 双切 | ✓ | ✗ | ✗（`2Q_1+2Q_2`）| ✗ | ✗ | ✗（`1 > 3/4`）| 3/4 | 3 |
  | `IV` 三重点 | ✓ | **✓** | ✗（`2+2+2`）| ✗ | ✗ | ✗（`1 > 2/3`）| 2/3 | 4 |
  | `I_n^*` | ✗（某支重数 2）| ✗ | ✗ | ✗ | ✗ | ✗ | 1/2 | n+6 |
  | `IV^*` | ✗ | ✗ | ✗ | ✗ | ✗ | ✗ | 1/3 | 8 |
  | `III^*` | ✗ | ✗ | ✗ | ✗ | ✗ | ✗ | 1/4 | 9 |
  | `II^*` | ✗ | ✗ | ✗ | ✗ | ✗ | ✗ | 1/6 | 10 |

  三条容易记错、必须写明的：
  - **尖点 `II` 作为曲线不 slc**（`k[t²,t³] ∌ t` 而 `t², t³ ∈`，Swan 判据失败；且 `Diff` 系数 2），
    同时 `(𝔸², E_b)` 在 `t = 1` 处**也不 lc**（`lct = 5/6 < 1`）。两句不矛盾，且与 `fiberLct = 5/6` 一致。
  - **`II` 也不 klt at `t = 1`**（`1 > 5/6`）；「尖点处 `(𝔸², E_b)` 是 klt」是**错**的；
    正确的是 `(𝔸², t E_b)` 对 `t < 5/6` 是 klt。
  - **`IV` 是「半正规但非 slc」的活样本**：不要用半正规当 1 维 slc 的充要条件。

- **`(c)` 才是论文实际用的对**：`π^*Δ` 含整条纤维（`b ∈ \div Δ`），所以 `(X, t σ + tc π^*Δ)` 沿一个
  `II` 纤维的局部读数是 `t c` 乘上纤维差异，即 `\lct(F_k) − t c \,\ord_{F_k} Δ`（`sec3.tex` 的表与
  `kodairaLctPoly`：`(kodairaLctPoly k).eval t = k.fiberLct − t·k.ordDelta`）。这就是小 `t` 窗口
  `0 < t < min(1, δ_3/c)` 的来路，也是 `ftheory_k3_uniform_klt_bound`（K3 情形 `∑ ord Δ = 24` 时
  `0 ≤ t < min 1 (1/(60c))` 给 `(X, t D_c)` 处处 klt）的来路。**注意这是「逐赋值差异」结论，不是族定理**
  （`sec3.tex` `rem:delta3-source` 自己写明）。

- **`(a)` 是 `kltOpens` 要的**：`kltOpens ⊆ weierstrassParamScheme = Spec ℤ[f, g]` 是**参数/系数基**上的开集，
  而 `totalOpens = kltOpens ⊓ minOpens ⊓ D(Δ)`。所以 `kltOpens` 的语义只能是
  「使**成员** `X_{f,g}`（三维）局部稳定 / 纤维 slc / 对 `(X_{f,g}, tD_c)` klt 的那些 `(f, g)`」。
  把 (b) 的平面三次曲线判据当成 `kltOpens` 是**范畴错误**：`E_b` 是 `π : X ⟶ B` 的纤维，
  不是 `X ⟶ S` 的纤维。

---

## ② 仓里有什么 / 缺什么（逐条，带名字）

### 2.1 有（已审计、standard axioms only）

**纤维方向（(b)/(b′) 级），几乎全有**

- `I_0 ∪ I_1` 二择一与显式几何：`smoothOrNodal16_fiber_dichotomy`、`nodal_cubic_factorization`、
  `nodal_shifted_equation_and_tangent_cone`、`nodal_unique_singular_point`、
  `I1_discriminant_and_total_space_smooth`、`weierstrass_infinity_smooth_open` /
  `_disjoint_affineChart` / `_disjoint_nodal_singular`（`Rules/WeierstrassFamilySlcAndLiteralA3.lean` §2）。
- **结点作为曲线的半正规 + 正规化差异**（这一组就是 `slc` 判据的代数内容）：
  `nodalNormHom : nodalCubicRing k c →+* k[t]`、`nodal_normal_form`、`nodalNormHom_injective`、
  **`nodal_mem_range_iff_eval_eq`**（`P ∈ range ν ⟺ P(α) = P(−α)`，字面就是半正规的粘合条件）、
  `nodalConductor` / `mem_nodalConductor_iff`、`nodalPreimageEquiv : k[t]/(t²−c) ≃+* k × k`、
  `nodal_pullback_du`、**`nodal_diff_partial_fraction`**（`1/(t²−c) = (1/2α)/(t−α) + (−1/2α)/(t+α)`）、
  **`nodal_residue_sum_zero`**（两简单极点留数和 0 ⟹ `a(p_1) = a(p_2) = 0`，
  即 `ν^*K_C = K_{\tilde C} + p_1 + p_2`）（`Rules/WeierstrassNodalSLC.lean`，PR #95）。
- 十类 Kodaira 的 `lct` / `δ-lct` 数值与显式吹起、权重证书：`KodairaFiber.{ordDelta, fiberLct, isSingular, deltaLct}`、
  `cusp_three_blowup_pullbacks`、`cusp/tacnode/triple_point/node_log_discrepancy*_and_klt_iff`（`t=1` 判定逐类给出）、
  `du_val_star_weighted_discrepancies`、`weightedBlowupLogDisc`、
  `kodaira_delta_lct_ge_one_sixtieth`、`kodaira_delta_lct_eq_one_sixtieth_II_star`、
  `ftheory_k3_uniform_klt_bound`、`ftheory_k3_c16_sharp_lc_at_one_tenth`（`StringTheory/BlowupLogDiscrepancy.lean`）；
  `kodairaLctPoly` / `kodairaLctPoly_eval` 与十类实例化（`WeierstrassNumericalAlignment.lean`）。
- **类型层（独立移植）**：`Ports/Gln/Kodaira`（12 模块 / 222 声明，`tate_exists`、`IsType.unique`、
  `index_eq_of_tate`、`Kodaira.components`），桥 `toKodairaFiber` 与
  `ordDelta_toKodairaFiber_*`（`Ports/Gln/Kodaira/FiberBridge.lean`，全部 `rfl`）。
  **诚实边界**：类型层与上面 `lct` 数值层**未合并成一条定理**（`sec3.tex` L63 自陈）。
- **深度分层与七个短式 Kodaira 分层**（系数基/`ℙ^m_R` 上）：
  `depthProjSet/Locus/BaseClosed/BaseOpens`、`depthProjLocus_eq_inter`、`isClosed_depthBaseClosed`、
  `depthBaseClosed_anti`、`depthBaseOpens_mono`、`depthBaseOpens_preimage_eq`（精确基变律）、
  `depthBaseOpens_baseChange_closed`、`minOpens46_eq_depthBaseOpens`、
  七个局部闭分层 `kodairaII/III/IV/I0star/IVstar/IIIstar/IIstar`（`isLocallyClosed_*`、21 条 `disjoint_*`、
  `kodaira_exhaustion`、`kodaira_residual_subset`）、
  `uslc = depthBaseOpens F G 2 3`、`uslc_isOpen`、`uslc_le_minOpens46`、
  `depthBaseOpens_one_one_le_uslc`、`depthBaseOpens_one_one_lt_uslc`、`uslc_lt_minOpens46`、
  **`depthBaseClosed_iUnion_bad_eq`**（闭包络坍塌：朴素补集恰为深度 `(1,1)`）
  （`Rules/WeierstrassKodairaStrata.lean`，PR #112）。
- **开子函子的函子点表示 + 极大性**：
  `GlnLocallyClosedLocus.exists_opens_forall_range_subset_iff_eq_univ_of_forall_isOpen`（含
  `Set.range s.base ⊆ V ↔ U R s = univ` 极大性合取式）、`exists_isClosedImmersion_…`、
  `exists_isOpenImmersion_isClosedImmersion_…`（局部闭四段链）、
  `WeierstrassA3Maximality.exists_opens_forall_preimage_eq_of_opens`、
  `exists_comp_ι_eq_iff_preimage_eq_univ`、**`opens_le_of_forall_range_subset_spec`（极大性）**、
  `multBaseOpens_maximal`（PR #105）。
- **`ω` 在光滑轨迹上无条件平凡**（**注意：此文件在工作区未跟踪，尚未并入 main**）：
  `weierstrass_smoothLocus_omega_iso_unit`、`weierstrass_smoothLocus_isLocallyRankOne`、
  `weierstrass_smoothLocus_omega_classOf_eq_zero`、
  `affineSmoothRing_omega_basis_one` / `_zero`、`infinitySmoothRing_omega_basis`
  （`StringTheory/WeierstrassRelativeCanonicalSmooth.lean`，任意交换环 `R`，含 char 2/3）。
  这给出**余维 1 处 `G₁`/`\omega` 可逆**的一半：在 `X^{sm}` 上 `ω_{X/S} ≅ 𝒪`。配合
  `I1_discriminant_and_total_space_smooth`（沿 `I_1` 总空间光滑、`I_1` 结点不在总空间奇点里），
  `I_0 ∪ I_1` 上 `G₁` 是齐的。
- **卡层平坦**：`weierstrassCubicPoly_quotient_flat`、`weierstrassDiscriminantUniv_quotient_flat`、
  `weierstrassCoeffStructure_flat`、`isRelativeEffectiveCartier_comap_of_flat`、
  `Rules/CartierZeroDivisorSum.flat_ker_mul_subschemeι_comp`；
  以及 `CommonAmbientSecDisc.flatπ`——**把 `Flat π` 当输入字段**（`Rules/WeierstrassCommonAmbientRule.lean` L595）。
- **半连续的同类先例**（**不是 klt 开性**）：`isClosed_setOf_le_fibreDim`、`isClosed_setOf_le_fibreH0`、
  `fibreH0_add_finrank`、`isOpen_setOf_lt_fibreDim` / `isOpen_setOf_lt_fibreH0`（PR #106，
  `Ports/Gln/FibreSections/ResidueUpperSemicontinuity.lean`）；
  `isOpen_setOf_surjective_baseChange_residueField`（`ResidueSurjectiveLocusOpen.lean`）。

### 2.2 缺（缺到连定理都写不出来）

1. **`IsSlc` 谓词**：全仓 0 次出现（grep 只有论文/注释里的文字）。
2. **scheme 级 `IsKlt` / `IsLc` 谓词**：只有 `Vendor/LogPairs.IsKlt`（域上、逐簇、挂在无实例 class 上）。
3. **`S₂`、`G₁`、半正规、`Diff`、`ℚ`-Cartier-at-codim-1、`ω^{[m]}`**：**没有任何 scheme 级谓词**。
   仓里只有具体代数陈述（`nodal_mem_range_iff_eval_eq` 等），不是可求值的 `Prop`。
4. **族层谓词**（`IsSlcFamily` / 几何纤维求值）与**相对对**：无。
5. **`Flat (scheme W → Spec R)`**（粘合的 Weierstrass 族对一般基；`X_{f,g} → B` 亦然）：只有卡层平坦 +
   把 `Flat` 当输入字段（`CommonAmbientSecDisc.flatπ`）。`X_{f,g}` 的 9 卡粘合模型只在 `k` 是域时构造过
   （`StringTheory/WeierstrassSchemeDemarkingModel.lean`、`WeierstrassLineBundles.lean`）。
6. **开性定理**（lc/klt/slc 在平坦族中开、局部稳定性、lct 下半连续）：无，且**无 vendor 支撑**：
   `Ports/{Adjunction,Intersection,Kodaira}` 来自 `AxiomMath/MMP` 的 Kodaira 消失／Serre 对偶／相交，**没有 klt**；
   `AxiomMath/MMP` 的 `Singularities/{Slc, Deminormal, Semismooth, Snc}/**` 被 Stacks 阻塞（`scout-notes.md` §2.7）；
   gln 无 slc；`openai/math` 只有逐簇 `IsKltBoundary`（`NumericalDimension/{KltMembers, LocalKltMembers, …}`）
   与 `ResolutionOfSingularities/{Desingularization, MarkedIdeal, Excellence}.lean` 的解消**存在性**，无开性。
7. **`\omega` 的余维 1 可逆性沿总空间奇异轨迹**：`WeierstrassRelativeCanonicalSmooth.lean` 只覆盖
   `X^{sm}`；`affineJacobian W 0 = affineJacobian W 1 = 0` 的轨迹上没有 `G₁`。
8. **`\mathbb{Q}`-Gorenstein 性**（`K_{X/S}` 在余维 1 处 `ℚ`-Cartier）：无。

---

## ③ 证明要点 / 归约（编号）

下面给「要证什么 → 怎么证 → 哪一步是硬墙」的完整链条。**没有假证明**：凡是文中未闭合的一步，明确标为缺口。

### S1. 归约：`slc` 拆成五件互相独立的开条件

按 Kollár 的定义，`(Y, Δ)` slc = ①`S₂` ②`G₁`（余维 1 Gorenstein / `K + Δ` 在余维 1 `ℚ`-Cartier）
③半正规 ④余维 1 处 lc ⑤半正规化上的 `K`-公式与 lc（`K_{Y^{sn}} + Δ^{sn} + Diff = ρ^*(K_Y + Δ)`，且
`(Y^{sn}, Δ^{sn} + Diff)` lc）。⑤ 里就包含「`Diff` 系数 ≤ 1」那一半，与 ③ 是**两件**事。

对 `Δ = 0` 且 `\dim Y = d`：
- `d = 1`、`Y` 约化时 ①②④ 自动（约化 1 维 ⟹ Cohen–Macaulay ⟹ `S₂`；余维 1 点局部环是域 ⟹ Gorenstein ∧ lc），
  于是 **`(Y,0)` slc ⟺ `Y` 半正规 ∧ `Diff` 系数 ≤ 1（即半正规化/正规化上至多单极点）**。
  这一步的两个条件是独立的：`IV` 的普通三重点半正规而 `Diff` 系数 2（不 slc）。
- `d = 3`（我们的成员 `X_{f,g}`）时①②③④⑤ 都不自动，**这就是硬墙所在**。

因此「开性定理」实际要主张五句独立的话（各自都是一个 open 条件）：
`{s : fibres are S₂} ⋂ {s : fibres are G₁} ⋂ {s : fibres are seminormal} ⋂ {s : fibres are lc in codim 1}
⋂ {s : fibres are lc on the seminormalization}` 都开。

### S2. 纤维方向（(b)/(b′)）判据的完整链条——**已可核对，缺的只是谓词**

```
(E_b,0) slc
 ⟺ E_b 半正规 ∧ ν^*(ω_{E_b}) 至多单极点（Diff 极点阶 ≤ 1）   （1 维约化曲线，S₂/G₁/余维1 lc 自动）
 ⟺ 型 ∈ {I_n : n ≥ 0}
 ⟸ 逐类型核验：
     · I_0：光滑 ⟹ 半正规 ∧ Diff = 0；且 klt；仓里 `weierstrass_smooth_I0_every_point_smooth_chart`
     · I_1：结点 ⟹ 半正规（`nodal_mem_range_iff_eval_eq`），Diff = p₁+p₂（系数恰 1，`nodal_residue_sum_zero`）
     · II：k[t²,t³] ∌ t（t²,t³ ∈）⟹ 非半正规；且 Diff = 2Q ⟹ 系数 2 > 1
     · III：两支相切，k[[u,v]]/(v²−u⁴)，`b=(u,0)` 有 b²,b³ ∈ A、b ∉ A ⟹ 非半正规；Diff 两支各 2
     · IV：三支两两横截，k[[x,y]]/(xy(x+y)) **半正规**（Swan 判据通过，见 1.3 的更正）
            但 Diff = 2Q₁+2Q₂+2Q₃，系数 2 > 1 ⟹ 仍不 slc
     · I_n^*, IV^*, III^*, II^*：有重数 ≥ 2 的分支 ⟹ 非既约 ⟹ slc 定义已失败（边界系数 ⌊Δ⌋ ≠ 0）
```

反伴随半边（把曲线级换成平面对级，独立可实现）：

```
(ℙ², E_b) lc  ⟺  (E_b, 0) slc          -- E_b 是 ℙ² 的 Cartier 除子，K_{ℙ²}+E_b|_{E_b} = K_{E_b} ⟹ 对 Δ=0 的 Diff=0
 ⟺  型 ∈ {I_n}
 ⟸  与仓里 `fiberLct` 表逐行一致：`fiberLct = 1` ⟺ `I_n` ⟺ `t=1` 处 `(𝔸², tE_b)` 仍 lc；
      `fiberLct < 1` ⟺ 七类奇异非乘性型 ⟹ `t=1 > lct` ⟹ 不 lc
 ⟸  显式证书（仓里有）：`node/cusp/tacnode/triple_point_log_discrepancy*_and_klt_iff` 在 `t=1` 取值，
     `du_val_star_weighted_discrepancies` 的 `1−2c/1−3c/1−4c/1−6c`
```

**这一步是本次唯一「零新几何、只差一层谓词」的部分**：几何证书（多项式分解、吹起重数、权重、
半正规粘合条件、`ν^*K = K+p_1+p_2`）全部已审计在仓里；缺的是一个 scheme 级 `IsSlcFiber`/`IsLcFiber`
让这些证书能**组装成**「`(ℙ², E_b)` lc」这一句。

### S3. (c) 三维对级 `(X, tσ + tc π^*Δ)`：已闭合到什么程度

```
局部读数 = 纤维 lct − t·c·ord_F Δ        （仓里 `kodairaLctPoly_eval` 就是这个多项式）
小 t 窗口 0 < t < min(1, δ_3/c) 的策略：
  · 沿 σ：`1 − t > 0`；`a_σ(p) = 1 − t`                 （`sectionLogDisc`）
  · 沿约化纤维：`1 − tc > 0`                            （`fiberBoundaryLogDisc`）
  · 沿奇异纤维：`lct(F_k) − tc·ordΔ > 0`               （`kodairaLctPoly` 零点）
  · 沿余维 2 权吹起中心：`1 − (72m+60)·tc > 0`          （`thm:B-smallt`，`worker` 在 `Cy3Lct*`）
 K3（∑ ord Δ = 24）时 `0 ≤ t < min 1 (1/(60c))` ⟹ `(X, tD_c)` 处处 klt（`ftheory_k3_uniform_klt_bound`）
```

**这些全部是「逐中心、逐纤维、逐权」的 `ℚ`-算术**，不是族上的一致陈述（`sec3.tex` `rem:delta3-source` 自陈）。
它们是 `(O)` 的**局部输入**，但**不能**推 `(O)`：`(O)` 缺的恰恰是「对 `s` 一致」这一步。

### S4. 开性定理 `(O)` 的标准证明框架（Kollár；三步，各自一道墙）

设 `S = Spec A`、`A` 局部 Noether 特征 0、光纤 `X_0 = X_{\bar s_0}`，假设 `(X_0, Δ_0)` slc。

**第 1 步（`G₁` / `\omega` 可逆：开）。**
`\omega_{X/S}` 是凝聚层；「在纤维的每个余维 1 点可逆」是「余维 1 处 `\omega\otimes κ(x)` 维数为 1 且生成」，
由 Nakayama + 上/下半连续（`\dim(\omega\otimes κ(x))` 上半连续、生成性开）在 `S` 上开；用 `π` 真把
坏轨迹投成 `S` 的闭集，与 `X_0 ⊂` 好轨迹 矛盾 ⟹ 得邻域。**需要的机器涉及 `\omega` 的相干基变**。
本仓只有**两项复形**级的半连续（`ResidueUpperSemicontinuity`），不足。

**第 2 步（lc 那半边：差异半连续）。**
标准路线两条：
- (a) **Kollár 式**：在邻域上取 `(X, Δ)` 的对数解消 `σ : Y → X`；因 `(X_0, Δ_0)` slc，沿纤维上的差异
  `a(E) = 1 + \ord_E(K_{Y/S} − σ^*(K_{X/S}+Δ))` 非负（严格正）。对 `Y` 上每个 `E`，`\ord_E` 是局部环上的
  `ℤ`-值函数（在系数数据上是取整线性）。取有限个 `E` 就能封住纤维上的所有中心 ⟹ 在邻域上仍非负。
  **墙**：`E` 的一致性（单纤维的解消能否在邻域上「铺开」）需要**有界性 + Noether 逼近**，
  这正是 Kollár *FoVG* 的内容。
- (b) **半连续式**：`\lct` 在族上**下半连续且可构造**（Ambro / de Fernex–Ein–Mustaţă 一线），
  以及 **Hacon–Xu** 的 ACC。由 lsc：`\{s : \lct(X_{\bar s}, Δ_{\bar s}) > 1\}` 开 ⟹ **klt 轨迹开**。
  对 lc（`\lct ≥ 1`）还需一句「`lc` 是开条件」，这是 Kollár 的定理，不是 lsc 的直接推论
  （`\{lct ≥ 1\}` 是开集之交，不自动开）。

**第 3 步（`S₂` + 半正规 + `Diff` 界：平坦族中开）。**
- 半正规与 `Diff` 界要**分开**处理：半正规是 Swan 型条件（`b²,b³ ∈ A ⟹ b ∈ A`，或 `κ(x) = κ(\bar x)`
  且局部环由「一致函数」生成），在族上由正规化的铺开得到；`Diff` 界是整/半整值函数的不等式
  （`d_Q ≤ 1`，即 `ν^*(ω)` 的极点阶），由整值线性函数的半连续性得到。两者都不含 `S₂`。
- `S₂`：**单看不是开条件**；Kollár 的办法是先由**有界的体积**（`slc` + 体积落在 DCC 集合）把族归约到
  「局部稳定」（*FoVG* Def–Thm 4.7 的角色），再加体积半连续（`h⁰` 那一类）才得到 `S₂`。
  仓里关于 `h⁰` 的两项复形半连续，是**这一步的远亲**，不是它本身。

### S5. 与 `kltOpens` 的接线（**这一步今天就能写，不需要 `(O)` 之外的新数学**）

```
给定 (P1) 一个可求值的纤维/成员谓词  F(s) := IsKltFiber κ(s̄) (X_s̄) (t σ_mod + tc π^* Δ_mod)
且给定 (O-pt)  F 的开性
则 F 关于基变稳定（几何纤维在基变下逐点对应，是纯集合论事实，一行）
则 gln 的 `exists_opens_forall_range_subset_iff_eq_univ_of_forall_isOpen` 给
   V : weierstrassParamScheme.Opens  使  s.base ⁻¹' V = {p | F(p)}  对每个测试点 s 成立，
   且  Set.range s.base ⊆ V ↔ F 处处成立（极大性）
故 `kltOpens := V` 从「输入字段」变成「由点态开性算出的开集」，
   而 `OpenKltMinLocus.totalOpens`、`literal_a3_on_smooth_min_locus` 等一切依赖它的陈述自动升级。
「任何更大者都不行」由 `WeierstrassA3Maximality.opens_le_of_forall_range_subset_spec` 给出（已证）。
```

**于是 `kltOpens` 到底是哪一个 `F`** 必须先在论文里钉死。按 `sec1.tex` 与 `sec7.tex` 的措辞
（「族局部稳定（小 `t` klt 窗口）…依赖 `\cite[Definition--Theorem~4.7]{KollarModuli}`」），
`F` 应该是 **成员级 + 小 `t` 环对**：
`F = (X_{f,g} 局部稳定) ∧ ((X_{f,g}, tσ + tc π^*\div Δ) 在 0 < t < min(1, δ_3/c) 上 klt)`。
**不是**平面三次曲线级（那是 `π : X → B` 的纤维，见 1.3）。

### S6. 现在能证的**部分定理**（老老实实列三条，各自可独立 PR）

**Part-1（Tier 1/2 形状，便宜）：`Flat (scheme W → Spec R)` 的粘合。**
`weierstrassCubicPoly_quotient_flat` 给仿射卡 `R[x,y]/(y²−x³−fx−g)` 对 `R` 平坦（关于 `y` 首一，
作为 `R[x]`-模自由）；`Flat` 对源在 Zariski 局部（`HasRingHomProperty.instIsZariskiLocalAtSource`），
所以取 `scheme W` 的有限仿射卡覆盖 + 局部化保持平坦，即得 `Flat`。这把
`CommonAmbientSecDisc.flatπ` 从输入字段降为可选输入。**代价 10–20 条声明，1 轮。**

**Part-2（Tier 2/3 形状）：谓词层 + `(ℙ², E_b)` 的 `I_0 ∪ I_1` 实例。**
- 定义 `IsSlcFiber` / `IsKltFiber` / `IsLcFiber`（`S₂`、`G₁`、半正规、边界系数、`ℚ`-Cartier-at-codim-1
  可以先用**明确的**局部环性质写；`Diff`-公式先按 `ν^*K = K + Diff` 的除法器形式写 Statement，
  不必先证一般理论）。
- 基础 API：`IsKltFiber → IsSlcFiber`、`IsSlcFiber → IsLcFiber`、正规 ⟹ (`S₂` ∧ `G₁` ∧ 半正规)、
  光滑 ⟹ klt、单调性、空 `Δ` 特例（40–70 条，纯管道，无几何）。
- 实例：`I_0`（光滑 ⟹ slc ∧ klt）用 `weierstrass_smooth_I0_no_singular_prime`；
  `I_1`（结点 ⟹ slc）用 `nodal_mem_range_iff_eval_eq` + `nodal_pullback_du` + `nodal_residue_sum_zero`
  + `I1_discriminant_and_total_space_smooth`（给 `G₁`/`ω` 可逆那半）+ `weierstrass_smoothLocus_omega_iso_unit`
  （**注意该文件未在 main 上**）。约 15–25 条。

**Part-3（Tier 3 形状，中等）：`(ℙ², E_b)` 的十类型 lc 判定（`t = 1`）。**
把 `node/cusp/tacnode/triple_point_log_discrepancy*_and_klt_iff` 在 `t = 1` 求值，
配合 `du_val_star_weighted_discrepancies`（`c = 1` 时四个星号型全 `< 0`），组装成
「型 ∈ `{I_n}` ⟺ `t = 1` 处 `(𝔸², E_b)` lc」，再与 `kodaira_exhaustion`、`uslc = depthBaseOpens 2 3` 拼成
「`p ∈ uslc` ⟹ 纤维点的型落在 `{I_0, I_1, II, III, IV}`，其中 lc 恰为 `I_0, I_1`」。约 30–50 条。
**这不叫开性定理，叫类型层 lc 判据。**

**明确说清楚：以下三件事今天做不到**（不是「难」，是「墙」）：
1. 一般 `d`-维（`d = 3`）纤维、底维 `≥ 2`、总空间奇 `\mathbb{Q}`-Gorenstein 的开性（`(O)` 本体）。
2. Kollár 局部稳定性（*FoVG* Def–Thm 4.7）——需要体积的有界性 + 半连续 + 向量丛层机器。
3. `S₂` 在平坦族中的开性（`h⁰` 半连续不够用）。

### S7. 「纤维方向的 1 维开性」也不是便宜替代品（一条否决论证）

有人会想：既然 `(b)/(b′)` 的几何齐了，能否直接在系数基 `Spec ℤ[f,g]` 上把
`{p : 纤维点全是 slc 型}` 证成开集？**不能，且命题本身不成立（按现有数据）。**
理由：slc 型轨迹 = `D(Δ)` ∪ `⋃_{n≥1} I_n`-层；非 slc 型 = `II ∪ III ∪ IV ∪ I_0^* ∪ … ∪ II^*`，
这是**七个局部闭分层**的并（`WeierstrassKodairaStrata` 的分层是 `isLocallyClosed_*`，不是闭）。
局部闭集在真投影下的像是**可构造的**（Chevalley），不保证开也不保证闭。仓里
`depthBaseClosed_iUnion_bad_eq` 已经证明「把七个闭包络并起来求补」会坍塌成 `depthBaseClosed 1 1`——
即**朴素做法恰好给出 `I_0 ∪ I_1` 的深度 `(1,1)` 补集，而不是 slc 轨迹**。
另一方面 `uslc = depthBaseOpens F G 2 3` 是**真开集**，但它只排除深度 `≥ (2,3)`，
所以它**仍允许 `II/III/IV` 型纤维点**（这三型的深度对是 `(1,1),(1,2),(2,2)`，全 `< (2,3)`）⟹ `uslc` 不是 slc 轨迹。
结论：**开性必须来自 `(O)` 那条定理，不能来自分层**。唯一「严格开且与 klt 有关」的现成集是 `D(Δ)`（光滑纤维）

- `D(f) ∪ D(g)`（`I_0 ∪ I_1`），而 `D(f) ∪ D(g)` 上 slc 是**无条件真**的（`smoothOrNodal16_fiber_dichotomy`
+ Part-2）。这就是「能立即落地的开性结论」的全部：**限定在 `S_{I_0 ∪ I_1}` 上，逐纤维 slc 是定理；
一般 `kltOpens` 不是。**

---

## ④ 障碍与诚实性

### 4.1 硬障碍（按「去掉谁能让定理落地」排）

| 编号 | 障碍 | 现状 | 去掉它需要 |
| --- | --- | --- | --- |
| B1 | **没有 `IsSlc` 谓词** | 仓里 0 出现 | 纯 predicate 层 + scheme 级 `S₂/G₁/半正规/Diff` 词汇（可做，Tier 2）|
| B2 | **没有 scheme 级 `IsKlt`/`IsLc`** | 只有 `Vendor/LogPairs.IsKlt`：域上、逐簇、挂在无实例 class `HasModelCalculus` 上 | 同上 + 一般差异定义（`Vendor` 形状可复用）|
| B3 | **没有族谓词 / 相对对** | 无 | 相对 `LogPair`；几何纤维求值 |
| B4 | **没有 `Flat (X → S)`** | 仅卡层 + 当输入字段 `CommonAmbientSecDisc.flatπ` | 卡覆盖 + Zariski 局部性（**可做**，S6 Part-1）|
| B5 | **没有 `\omega` 沿总空间奇轨迹的可逆性 / `\mathbb{Q}`-Gorenstein** | 仅 `X^{sm}` 上（且该文件**未在 main**）| 沿 `affineJacobian = 0` 的 codim-1 Gorenstein |
| B6 | **没有开性定理** | 无，且**无 vendor**（`AxiomMath/MMP` 无 klt，其 `Singularities/Slc` 被 Stacks 阻塞；gln 无 slc；`openai/math` 只有逐簇 `IsKltBoundary` 与解消存在性）| Kollár *FoVG* + Hironaka 一致版 + `\lct` lsc（MMP 级，**月级，未闭合**）|
| B7 | `\lct` 的构造性/下半连续 + ACC | 无 | de Fernex–Ein–Mustaţă / Hacon–Xu 一线（未 vendored）|

### 4.2 文献援引的诚实声明（**本次未联网，不编定理号**）

- 论文与仓里注释都写 `\cite[Definition--Theorem~4.7]{KollarModuli}`（= Kollár, *Families of Varieties of
  General Type*, Cambridge Tracts 231, 2023），并记了它的**两种**角色：
  (a) 族局部稳定性判据；(b) 平坦族中 klt/lc/slc 轨迹的开性。
  **我离线无法核对 4.7 的确切措辞与编号**，所以本文只按数学内容写出要证的定理形状，
  **不声称与 4.7 逐字对应**，也不写「4.7 就是某某」这种断言。
- 同理：`Kollár, Singularities of pairs`、`Kollár, Singularities of the Minimal Model Program`、
  `Kollár–Mori, Birational Geometry of Algebraic Varieties` 三本/篇里，我**不写具体定理号**；
  只写「lc/klt/slc 在平坦族中开」与「`\lct` 下半连续 + 可构造」这两个**标准结论**，
  归属记为「Kollár；Ambro / de Fernex–Ein–Mustaţă / Hacon–Xu 一线」，并注明具体编号未离线核对。
- 一篇**不需要**（且不要写进论文）的：把「Kollár–Mori 有 klt/slc 族开性」当依据——我不记得 KM 里有
  族上开性定理；论文里应引 Kollár 的专著，别引 KM。

### 4.3 语义坑（写成清单，避免以后再犯错）

1. **`slc`/`klt`/`lc` 是对的性质**；「`E_b` 是 slc」必须读「`(E_b, 0)` 是 slc」。
2. **`t = 1` 时 `(ℙ², E_b)` 从不 klt**（`a(E_b) = 1 − 1 = 0`）。「尖点处 `(𝔸², E_b)` 是 klt」是错的；
   正确的是 `(𝔸², tE_b)` 对 `t < 5/6` klt、`t = 1` 既不 lc 也不 klt。
3. **`II`（尖点）作为曲线不 slc**（非半正规，且 `Diff = 2Q`），但 `\lct(𝔸², E_b) = 5/6 > 0`；
   「klt」与「slc」不是强弱链上同一件事，`\lct > 0` 与 `\lct ≥ 1` 是两回事。
3′. **半正规 ≠ slc（1 维也不够）**：`IV` 的普通三重点 `k[[x,y]]/(xy(x+y))` 半正规但 `Diff` 系数为 2，
   不 slc；「半正规就够」是错的，必须同时有 `Diff` 系数 ≤ 1（或半正规化上的 lc）。
4. **`slc` 型的十类分界恰好是 `fiberLct = 1` 的那半**（`I_n`），这与 `t=1` 的 lc 判定一致；不是巧合，
   是反伴随 + 边界系数 `≤ 1`（`Diff ≤ 1`）的必然。
5. **`uslc = depthBaseOpens F G 2 3` 不是 slc 轨迹**（允许 `II/III/IV`），`minOpens46` 也不是 klt 轨迹
   （严格夹在 `D(Δ)` 与 `D(f) ∪ D(g)` 之间）；再多 `minOpens46` 工作换不来 `kltOpens`。
6. **「klt 对特殊化不封闭」**（`sec1.tex` `rem:restricted` (i)）：所以「开性」是**开**（不是特殊化封闭），
   且必须排除纤维被 `Supp Δ` 含、`\lfloor Δ\rfloor ≠ 0` 的情形。
7. **半连续先例不能替代**：`isClosed_setOf_le_fibreH0` 是纤维 `h⁰` 上半连续（两项复形），
   与 klt 开性同形不同物；不能由此推 `kltOpens`。
8. **`fiberLct` 是字段（定义即字面值）**，不是由几何 lc 推出的定理（`sec3.tex` L60 自陈：
   「纤维 lct 作为字段直接定义，全局几何 lct 下确界等同属经典 Kodaira 输入而未在 Lean 重证」）。
   所以「十类 lct 已形式化」应读成「十类的 `ℚ` 值表与吹起/权重算术已形式化」。
9. **`WeierstrassRelativeCanonicalSmooth.lean` 尚未在 main 上**（`git status`：`?? …/WeierstrassRelativeCanonicalSmooth.lean`）。
   凡是依赖 `weierstrass_smoothLocus_omega_iso_unit` 的结论，都要先过 PR。
10. **类型层（`Ports/Gln/Kodaira`）与 `lct` 数值层未合并**（`sec3.tex` L63）。

### 4.4 未被本次工作触及、也不该混进来的

`Birkar` §3.1 的其它 A1 条件（相对 Mumford 除子、`MCl` 严格等式、`IsAmple`）、
`Pic(X_{f,g}) →+ ℤ²` 的满射、`R¹π_*`、`I_n`/`I_n^*` 的 `π ∤ b₂` 与 split/non-split 细分（仓里明确舍弃）、
`Residual3` 的 7 条 open `Prop`——都与本项正交。

---

## ⑤ 拟入 §7 的段落（3–10 行，中文 LaTeX，与 `paper30b/sec7.tex` 风格一致）

> 建议插在 `sec7.tex` L54「\textbf{族层 \texttt{slc} 未接。}」那一段**之后**（紧跟其后），或替换它。
> 逐字可粘贴（`sec7.tex` 现有 `\textbf{族层 \texttt{slc} 未接。}` 段保留，本段作「缺什么」的定位段）。

```latex
\textbf{族层 \texttt{IsSlc}／\texttt{IsKlt} 与其开性：缺什么。}本项（Tier~4 第 3 项）只作定位与归约，不含新 Lean 声明。仓里唯一的 klt 词汇是 \texttt{Vendor/\allowbreak{}LogPairs} 的 \texttt{IsKlt}\,$P:=\texttt{HasModelCalculus}\,P\wedge\forall M\,p,\ 0<\texttt{logDiscrepancy}\,M\,p$：它是\textbf{域上、逐簇、对}（\texttt{LogPair}）的谓词，且 \texttt{HasModelCalculus} 是\textbf{无实例}的 class（仓内唯一见证是 $n=0$ 的 $\Spec\mathbb C$）；\texttt{IsSlc}、$S_2$／$G_1$／半正规／$\mathrm{Diff}$／余维 $1$ 的 $\QQ$-Cartier 一概不存在。gln 的 \texttt{TauCeti.\allowbreak{}AlgebraicGeometry.\allowbreak{}IsKltOn}／\texttt{IsLogCanonicalOn}／\texttt{IsPltExceptional}（\texttt{fp/analytic\allowbreak{}logdisc}，未移植）是\textbf{赋值族级}的抽象谓词（对数差异 $1+a_0(e)-\mathrm{mult}_e(\Delta)$，带 \texttt{mono\_set}、\texttt{mono\_valuations}、\texttt{combo} 等），\textbf{没有族、没有开性}；故 \texttt{kltOpens} 只能保持为 \texttt{OpenKltMinLocus} 的\textbf{输入}字段。要把它算成定理需三件：(P) scheme 级、可对几何纤维求值的 \texttt{IsSlc}／\texttt{IsKlt} 谓词；(F) 粘合族的 \texttt{Flat}（现仅卡层，\texttt{scheme W}\,$\to$\,\texttt{Spec}\,$R$ 的粘合可由卡覆盖＋Zariski 局部性补出，尚待组装）；(O) 开性定理本身——平坦、有限表现、真、几何纤维纯维、$K_{X/S}$ 在余维 $1$ $\QQ$-Cartier 且 $\mathrm{Supp}\,\Delta$ 不含纤维时 $\{s:(X_{\bar s},\Delta_{\bar s})\text{ 为 lc／klt／slc}\}$ 在 $S$ 中 Zariski 开。纤维方向已基本闭合：十类上 \texttt{KodairaFiber.\allowbreak{}fiberLct} 恰在 $I_n$（$n\ge0$）取 $1$、其余七类取 $5/6,3/4,2/3,1/2,1/3,1/4,1/6$，与「$(\PP^2,E_b)$ lc $\iff$ $(E_b,0)$ slc $\iff$（$E_b$ 半正规且 $\nu^*\omega_{E_b}$ 至多单极点，即正规化差异 $\mathrm{Diff}$ 系数 $\le1$）$\iff$ 型为 $I_n$」逐行一致（$IV$ 的普通三重点半正规但 $\mathrm{Diff}$ 系数为 $2$，故半正规单独不够，这条更正必须连同表格一起写）；$I_0\cup I_1$ 上所需的 $G_1$ 由 \texttt{weierstrass\_\allowbreak{}smoothLocus\_\allowbreak{}omega\_\allowbreak{}iso\_\allowbreak{}unit} 与沿 $I_1$ 总空间光滑（\texttt{I1\_\allowbreak{}discriminant\_\allowbreak{}and\_\allowbreak{}total\_\allowbreak{}space\_\allowbreak{}smooth}）给出，半正规与 $\nu^*K_C=K_{\tilde C}+p_1+p_2$ 由 \texttt{nodal\_\allowbreak{}mem\_\allowbreak{}range\_\allowbreak{}iff\_\allowbreak{}eval\_\allowbreak{}eq} 与 \texttt{nodal\_\allowbreak{}residue\_\allowbreak{}sum\_\allowbreak{}zero} 给出。\textbf{仍未闭合}：(P)(F)(O) 三件；Kollár \cite[Definition--Theorem~4.7]{KollarModuli} 与一般 MMP 开性未接入；且分层不能替代开性——非 slc 型是七个\textbf{局部闭}层之并，\texttt{uslc}=\texttt{depthBaseOpens}\,$F\,G\,2\,3$ 是真开集但仍允许 $II,III,IV$ 型纤维点，\texttt{depthBaseClosed\_\allowbreak{}iUnion\_\allowbreak{}bad\_\allowbreak{}eq} 又证闭包络并之补恰为深度 $(1,1)$，故 \texttt{Uslc} 与 \texttt{minOpens46} 皆非 slc／klt 轨迹。
```

（另：若 §7 需要一句进 Tier 账本，用：**Tier 4 第 3 项**——谓词层与 `Flat` 粘合可各成一 PR；
开性本体属 Tier 3「需 MMP 级库」的未闭合项。）

---

## ⑥ 形式化成本

| 件 | 依赖 | 声明数（估） | 轮数 | 风险 | 能去掉哪条 |
| --- | --- | --- | --- | --- | --- |
| **F** `Flat (scheme W → Spec R)` 粘合 | `weierstrassCubicPoly_quotient_flat` + 有限卡覆盖 + `instIsZariskiLocalAtSource` | 10–20 | 1 | 低–中（`Proj` 图与卡覆盖簿记）| `CommonAmbientSecDisc.flatπ` 由输入变定理；B4 |
| **P-词** `IsSlcFiber`/`IsKltFiber`/`IsLcFiber` + 基础 API | Mathlib `IsIntegrallyClosed`、`coheight`、局部环性质 | 40–70 | 1–2 | 低（纯谓词管道，无几何）| B1、B2 的一半 |
| **P-例** `I_0 ∪ I_1` 实例（`(ℙ²,E_b)` lc / `(E_b,0)` slc / `E_b` 光滑 ⟹ klt） | `nodal_mem_range_iff_eval_eq`、`nodal_pullback_du`、`nodal_residue_sum_zero`、`I1_…_smooth`、`weierstrass_smoothLocus_omega_iso_unit`（**未在 main**）| 15–25 | 1 | 中（要先落 `ω` 那份 PR）| 在 `S_{I_0∪I_1}` 上把「逐纤维 slc」由算术升为**谓词**陈述 |
| **P-判** 十类型 `t=1` lc 判定（`(ℙ²,E_b)` lc ⟺ 型 ∈ `{I_n}`） | 四个 `*_and_klt_iff` 在 `t=1`、`du_val_star_weighted_discrepancies(c=1)`、`kodaira_exhaustion`、`uslc` | 30–50 | 1–2 | 中（把「型」与「深度对」对接需 case 拆分）| 把 `sec3` 的数值表升级成类型层 lc 判据 |
| **O-1** `G₁` 开性（`\omega` 余维 1 可逆开） | 相干层基变（本仓仅两项复形级半连续）| 30–60 + 需先搬更多 base-change | 2–3 | 中–高 | B5、B6 的第 1 步 |
| **O-2** 固定解消下的差异半连续（`ℤ`-线性不等式） | 仅需整/有理线性算术 | 30–50 | 1–2 | 低 | **不**独立成立（缺一致性）|
| **O-3** 开性本体（lc/klt/slc 在平坦族中开、局部稳定性） | Hironaka 一致版 + 有界性 + `\lct` lsc + `S₂` 开性 | 月级 | — | **极高，未闭合** | B6、B7；无任何 vendor |

**建议顺序**：F（1 轮）→ P-词（1–2 轮）→ P-例 + P-判（1–2 轮，先把 `I_0 ∪ I_1` 与十类型判据做到）；
**`(O)` 之前不要写任何把它当定理的论文句子**——论文现在（`sec1.tex` L75/L96、`sec3.tex` L143、`sec7.tex` L52/L54/L99）
已经把这一条写成「未形式化 / 未接入」，是准确的，别动。

---

## 附：本次核对过的关键事实（供复核）

- `Rules/WeierstrassOpenSubfunctorA3.lean` L360–364：`structure OpenKltMinLocus` 两字段
  `kltOpens : (weierstrassParamScheme).Opens`、`minOpens : …`；L369–370
  `totalOpens L = L.kltOpens ⊓ L.minOpens ⊓ weierstrassSmoothParamOpens`。
- `Rules/CartierDivisorRuleInstance.lean` L586/L590/L593：`ZUniv = ULift ℤ`、
  `weierstrassCoeffRing = MvPolynomial (Fin 2) ZUniv`、`weierstrassParamScheme = Spec weierstrassCoeffRing`。
- `Rules/WeierstrassFamilySlcAndLiteralA3.lean` L1788/L1812：`Z16Univ = Localization.Away 6`、
  `weierstrassCoeffRing16 = MvPolynomial (Fin 2) Z16Univ`；L2177–2182 `openKltMinLocusOfProj46`；
  L2715–2726 `isFiberSLC_smoothOrNodal`（`singLogDisc`/`sectionLogDisc`/`fiberBoundaryLogDisc`）。
- `Vendor/LogPairs.lean` L87–95（`NormalVariety`）、L257–263（`LogPair`）、L309–316（`BirationalModel`）、
  L320–322（`HasModelCalculus`）、L344–354（`IsKlt`/`IsLogCanonical`/`IsKlt.isLogCanonical`）、L362–363（`IsQFactorial`）。
- `Vendor/LogPairsWitness.lean` L53–65（`normalVarietyC : NormalVariety ℂ 0`）、L78+（`coheight_specC_ne_one`）。
- `StringTheory/BlowupLogDiscrepancy.lean` L60–160（四个 `*_and_klt_iff`）、L167–190（权重/星号）、
  L196–236（`KodairaFiber` / `fiberLct` / `deltaLct`）、L241–275（`1/60` 界 + `II^*` 锐性）、L286+（K3 窗口）。
- `Rules/WeierstrassKodairaStrata.lean` L929–975（`uslc = depthBaseOpens F G 2 3` 与其单调链、基变律）、
  L988+（`depthBaseClosed_iUnion_bad_eq` 坍塌）。
- `git -C I:\birkar-local status --short`：`?? BirkarProblem6/StringTheory/WeierstrassRelativeCanonicalSmooth.lean`
  （**未跟踪**）；main 头部 `f5f6f02`（PR #116 合并）。

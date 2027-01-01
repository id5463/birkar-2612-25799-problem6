# 09 — `δ₃(ℙ²) > 0` 的「**标准来源**」链（有界次数类）：可逐步核对的引用论证

> **交付**：`I:\birkar-paper-draft\t4-proofs\09-delta3-standard-source.md`
> **任务**：B2 + Part C。把 `t4-proofs/00-conditional-proofs.md` §5（`rem:delta3-source` 那一段）与
> `t4-proofs/04-uniform-delta3.md` §3.2(A) 里那句「参数空间有界 + `lct` 在平坦族上构造性、下半连续 ⇒ `δ₃>0`」
> **拆成可逐步核对的编号链条**；把 (M1)(M2) 写成**域限制（次数界）的必要性陈述**；诚实列出**仍缺**的三件事；
> 交一段可直接粘贴到 `paper30b/sec7.tex`（编译 §9）的 LaTeX；并做**Part C 引用卫生清单**。
> **对象**：`id5463/birkar-2612-25799-problem6`，Weierstrass 椭圆三重 `X_{f,g} → ℙ²`，`Δ = 4f³ + 27g²`，
> `D_c = σ + c π^*Δ`（`c > 1/12`）。
>
> **纪律（本文件遵守什么）**：**无 `web_search`**；未做任何 GitHub 查询（本地证据已足够，故 `gh api` 未使用）；
> 只读本地 `I:\birkar-local`、`I:\birkar-paper-draft`；**未改任何 Lean 文件**；**未跑 `lake` / `lean`**；
> 未新增 Lean 声明。
>
> **快照**：`I:\birkar-local` 的 `HEAD` 实为 **`f5f6f0269785cce36d8bd22dfca0024b81297f27`**
> （`git rev-parse HEAD` 已在本轮核对；`git log -1` = `f5f6f02 Merge pull request #116`）。
> 本文件所有 Lean 行号以该 commit 为准。
> 论文侧 `paper30b` 编译后节号：`sec0`=§1、`sec1`=§2–§3、`sec2`=§4、`sec3`=§5、`sec4`=§6、`sec5`=§7、
> `sec6`=§8、**`sec7`=§9**。作者与笔记习惯按**文件名**称呼，故下文「§9 段落」= `sec7.tex` 段。
>
> **两条输入缺口（诚实记录，非本文件的省略）**：
> 1. 题面提到的 `I:\birkar-paper-draft\hmtc-notes.md` **不存在**（`glob` 与递归列目录均零命中）。
>    该目录下与 HTMC 有关的只有 **`hmtc-instances-notes.md`**（PR #85，`HMTCNumberFieldInstances.lean`，
>    525 行 / 25 声明），其内容与 `δ₃` 只有一处交集：§「Honest scope / not done」末句
>    「no uniform positive codimension-2 `δ₃` (impossible in general by
>    `GeneralHMTCBridge.codim1_cannot_imply_codim2_lct`)」。本文件按后者取证。
> 2. 题面提到的 `08-newton-edge-general.md` **本轮尚不在** `I:\birkar-paper-draft\t4-proofs\` 中
>    （该目录现为 `00`–`07` 八份）。本文件把它记作**他人正在写的并行项**，并在 §3 的 (H1) 里点名依赖它。
>
> **引用精度**：本文件出现的**每一条**经典定理都只写「作者 + 书名/篇名 + 粗粒度节号（若记忆有把握）」，
> 并在标题后或句末标 **`未联网核对`**。**没有任何一个定理编号是编造的**；凡记不清的编号，一律写成
> 「§X 附近/未联网核对」或干脆不给编号。凡有 Stacks Project 标签能确认的（只有少数），另行注明仍属未核对。

---

## 0. 结论一句话 + 三条读数

**结论一句话**：`δ₃(ℙ²) > 0` 在有界次数类上**预期为真、但当前未证**；它的「标准来源」是一条**四段链**
（参数空间有限型 → 类在其中**可构造** → `lct` 在其上**下半连续**（且可构造） → 逐点 `lct > 0` + 拟紧性给一致正下界），
**链条的每一步都能写成精确陈述**，但第 2、3 段依赖 **de Fernex–Ein–Mustaţă 一线 + 消解 + MMP**，本仓库与
Mathlib `d13f23b7` 都**没有**基座；**HMX 的 ACC 单独推不出 `δ₃>0`**（自带反例 `lct(x^d+y^d)=2/d→0` 在固定维数、
固定系数集 `{1}` 下**完全被 ACC 允许**）；而链条的**域限制（`deg f=12`、`deg g=18`）是必要的**——两条机制
（M1）`codimTwo_no_uniform_lct_lower_bound` 与（M2）`fNeZero_cancellation_ratio_unbounded` 都在核内钉死到权比值层，
且（M2）在**处处 (4,6)-极小**的类内部；次数界把两族**截住**（`m≤8` 给 `1/636`、`m≤12` 给 `1/32`），但那是**上限**，
不是下界。

**读数 1（链条的承重步）**：整条链里**唯一**非平凡的几何输入是 **L1**（`lct` 在族上构造性 + 下半连续）。
**B1/B2/B3 已在 Lean 里有实质对应**（参数空间 `weierstrassParamScheme = Spec ℤ[f,g]`、`S_{Δ≠0} = D(Δ)`、
`minOpens46` 的开性、`91/190/281` 的 `finrank` 等式）；**P1 是初等的**（klt 在系数上是开条件，见 §2.4）；
**A1 是纯拓扑**（Noether 拟紧 + 有限子覆盖）。**L1 之外全部不欠账。**

**读数 2（`1/N` 的语义）**：链给的是**存在**一个正有理数 `δ₃ = 1/N`，**不给数值**。核内已有的
`1/60, 1/72, 1/636, 1/3444, 1/1140, 1/756, 1/396` 是**七种不同对象**的数（纤维层地板 / 约定常数 / 逐权地板 /
天花板），它们叠不出 `δ₃`；`sec7.tex:132` 的「四种不同对象的数」一句应读作「**至少**四种」。
判据算术：`1/72 > 1/636 > 1/3444`（十进制 `1.389e-2 > 1.572e-3 > 2.903e-4`）。

**读数 3（ACC 的真实角色）**：在**有界类**上 ACC 甚至**不是工具而是推论**——A2（可构造 + 下半连续 ⇒ 像集有限）
直接给出「值集无无穷递增链」。把 ACC 当作 `δ₃>0` 的主定理，是把**序性质**当成**正性**。

---

## 1. 记号、两个口径、以及「类」到底限制在哪

### 1.1 记号（全部取自仓库，不改动）

- `B = ℙ²_ℂ`，`L = ω_B^{-1} = \mathcal O_B(3)`；`K_B = -3H`。
- `f ∈ H⁰(B, L^{⊗4}) = H⁰(ℙ², \mathcal O(12))`（`deg f = 4·3 = 12`）、
  `g ∈ H⁰(B, L^{⊗6}) = H⁰(ℙ², \mathcal O(18))`（`deg g = 6·3 = 18`）、
  `Δ = 4f³ + 27g² ∈ H⁰(B, L^{⊗12}) = H⁰(ℙ², \mathcal O(36))`（`deg Δ = 12·3 = 36`）。
- `π : X_{f,g} → B` 短 Weierstrass 椭圆三重（`y² = x³ + fx + g`），`σ` 零截面，
  `D_c = σ + c π^*Δ`（`c > 1/12`）。
- 对数差异（Reid 版）：沿除子赋值 `E` 为 `A(E, X)`；沿整权加权吹起 `E_w` 为
  `A(w) = Σw - w(方程)`；`lct(X, D) := inf_E A(E,X)/ord_E(D)`。
- `δ₃(B) := inf_{(f,g) ∈ 𝔈(B)} lct(X_{f,g}, π^*Δ)`。

### 1.2 两个口径必须分开（沿用 `00` §5 的口径，不改）

- **(V-参数)** `δ₃ > 0` 是**阈值参数**：任何正有理数，只要 `δ₃ ≤ lct(X_{f,g}, π^*Δ)` 对类中一切模型成立。
  论文正文消费的是这个用法；**仓库里只有这一用法被形式化**
  （`weierstrass_codimTwo_delta3_threshold`、`codimTwo_klt_control_of_lctInput`、
  `bounded_eight_uniform_636`）。
- **(V-值)** `δ₃(B)` 是**被求的下确界**。仓库里**一条都没有**：无 `def delta3`、无 `def lct`、
  无赋值论、无 `inf` 对象（详见 §3 的 (H3) 与 `00` §6）。

**本文件谈的是 (V-值) 的「存在性来源」**；步骤 A1 的输出正好可以回喂给 (V-参数)，这是两个口径唯一接上的地方。

### 1.3 「类」的三层梯度（这是域限制的**精确**位置）

记 `𝔈₀` = 全体齐次 `(f,g)`（`deg f = 12`、`deg g = 18`、`Δ ≢ 0`）；`𝔈₁` = 只加 `(4,6)`-极小性；`𝔈₂ = 𝔈(ℙ²)` = klt + 极小。

| 层 | 限制 | `δ₃ > 0`？ | 依据 |
|---|---|---|---|
| `𝔈₀` | 无（只次数界 + `Δ≢0`） | **真，非空的正面结论**：它是本文件的**目标**（不涉及 M1/M2） | 本文件 §2 |
| （去次数界） | 只有 `Δ≢0`、无次数界 | **假** | (M1) `codimTwo_no_uniform_lct_lower_bound` |
| （去次数界、加极小性） | `Δ≢0` + `(4,6)`-极小、无次数界 | **假** | (M2) `fNeZero_cancellation_ratio_unbounded` |
| `𝔈₁` | `deg` 界 + `(4,6)`-极小 | 预期真（`𝔈₂ ⊂ 𝔈₁`，故 `𝔈(ℙ²)` 的结论更强） | 本文件 §2 |
| `𝔈₂` | `deg` 界 + klt + 极小 | 预期真、未证 | 本文件 §2 |

**注意表格第一行与第四行的关系**：本文件 §2 的链在 `𝔈₀`（**只**次数界）上就已跑通：因为 `(B1)(B2)(B3)`
只用到「次数界 ⇒ 参数空间有限型」，`(P1)` 只用到「每个成员 `(X_{f,g}, 0)` klt」（可由 `𝔈₂` 的定义给出），
`(L1)(A1)` 只用几何。**klt/极小性不是链的前提，而是 (P1) 的前提。**

---

## 2. 链条：编号 1–11，每步「陈述 → 引用 → 假设 → 我们满足吗」

编号约定：**B**（有界性）、**L**（`lct` 的族性质）、**P**（逐点正性）、**A**（取到下确界）、**X**（ACC 的边界）。
每步后面的 [`R`] / [`H`] / [`G`] 沿用 `00-conditional-proofs.md` 的依据标签（`[R]` 仓库已证、`[D]` 本稿推导、
`[H]` 假设/未形式化的经典定理、`[G]` 缺口）。

### 2.1 B 段：类真的有界（四步）

---

****Step B1（参数空间是有限型的仿射空间，且判别式零轨迹是闭子概形。**）**

> **陈述.** 设 `V = ℂ^{N_f} × ℂ^{N_g}`，则 `dim V = N_f + N_g < ∞`，且
> `S := V \ {Δ ≡ 0}` 是 `V` 中的**主开**（`D(Δ)`），`V` 与 `Z(Δ) ↪ V` 都是有限型 `ℂ`-概形。
> **数值（本轮核对）**：`dim H⁰(ℙ², \mathcal O(d)) = C(d+2, 2)`，故
> `N_f = C(14,2) = 91`、`N_g = C(20,2) = 190`、
> `N_f + N_g = 281`、`N_Δ = dim H⁰(\mathcal O(36)) = C(38,2) = 703`。

> **引用（本步不需要经典定理，两步都是初等线性代数）.**
> `dim H⁰(ℙ², \mathcal O(d)) = C(d+2,2)` 是 `3` 个变元的 `d` 次单项式计数（Stars and bars）。
> 这一步**不需要** Hodge/正合/上同调消失——**这正是它在本链里便宜的原因**。

> **仓库/类满足吗？** **`[R]` 满足（在 `Module.finrank` 层）.** 三条具体声明：
> - `BirkarProblem6/StringTheory/WeierstrassQuasiFinite.lean:157`
>   `theorem finrank_homogeneousSubmodule_p2 : Module.finrank k (homogeneousSubmodule (Fin 3) k n) = p2H0Choose n`
>   （`p2H0Choose d := Nat.choose (d + 2) 2`，`:113`）。
> - 同文件 `:183` `theorem weierstrass_p2_h0_values : … = 91 ∧ … = 190 ∧ … = 703`；
> - 同文件 `:193` `theorem weierstrass_param_finrank_281 : finrank k (V₁₂ × V₁₈) = 281`。
> **`[R]` 部分满足（在概形层，但参数是 `ℤ[f,g]` 两个生成元，不是 281 个系数）**：
> `weierstrassParamScheme = Spec (ℤ[f,g])`（`Rules/CartierDivisorRuleInstance.lean:590,593`），
> `weierstrassSmoothParamOpens = basicOpen Δ_univ`（`Rules/WeierstrassOpenSubfunctorA3.lean:117`）**字面就是** `S_{Δ≠0}`，
> `weierstrassDiscriminantQuotMap : Spec(ℤ[f,g]/⟨Δ⟩) ↪ weierstrassParamScheme`（同文件 `:410`）**字面就是** `Z(Δ)` 的闭浸入。
> **`[G]` 未满足的部分**：`ℙ²`-特化的**281 维参数概形**没有独立的方案层对象——`openKltMinLocusOfProj46`
> （`Rules/WeierstrassFamilySlcAndLiteralA3.lean:2177`）通过 `ev : R →+* weierstrassCoeffRing` 把
> ℙ²-系数嵌入 `ℤ[f,g]`，而不是把 `ℙ²` 的 `281` 个系数当作独立坐标。
> **这一项的缺口等级 = 工程缺口（把 `weierstrassParamScheme` 换成 `ℙ(H⁰(12) ⊕ H⁰(18))` 的 `Proj`），不是数学缺口。**

---

**Step B2（一个族：`(X_{f,g}, π^*Δ)` 是同一族里的成员。）**

> **陈述.** 存在 `S⁰` 上的（万有）簇 `𝒳 → S⁰` 与 `S⁰` 上的有效除子 `𝒟`，使
> `(𝒳_s, 𝒟_s) = (X_{f(s),g(s)}, π^*Δ_{f(s),g(s)})`。从而 `𝔈(ℙ²)` 的一切成员是**同一个族的成员**，
> 而不是一族各自独立的对象。

> **引用.** **不需要经典定理**；它要的是**构造**（把 `y² - x³ - fx - g` 与 `Δ = 4f³+27g²` 做成
> `S⁰` 上的相对对象）。技术上需要「相对 `Proj` / 分次推前」基建——这正是汇编附录 A 的 **(A1)**。

> **仓库/类满足吗？** **`[R]` 部分**：`CartierDivisorRuleInstance.lean:699` `weierstrassCubicDivisorObj` 与
> `:692` 的 `RingHom.Flat` 给出仿射卡 `ℤ[f,g][x,y]/(y²-x³-fx-g)` 对 `ℤ[f,g]` 的平坦性；
> `Rules/WeierstrassOpenSubfunctorA3.lean:391` `baseChange_isUnit_discriminant` 给出
> `U = S_klt ∩ S_min ∩ S_{Δ≠0}` 上的**基变闭性**（字面量词 A3）。
> **`[G]`**：`Flat (𝒳 → S)` 的**族层**实例（汇编附录 A 的 **(A3)** 三条不可互推：仿射卡族 / 九卡粘合 /
> 族层）；`IsProper π`（**(A2)**，全仓零命中）；相对 `Proj`（**(A1)**）。
> **本步不影响 §2.4 的逻辑结论**：链的拓扑内核只用「`S⁰` 有限型」+「`lct` 是 `S⁰` 上的函数」，
> 而 `lct` 的定义不需要 `𝒳 → S⁰` 是平坦的（见 Step L1 的诚实边界）。

---

**Step B3（类 `𝔈(ℙ²)` 是 `S⁰` 中的**可构造**子集。）**

> **陈述.** `𝔈(ℙ²) = { s ∈ S⁰ : (𝒳_s, 0) 为 klt } ∩ { s : X_{f,g} 极小 }` 是 `S⁰` 中的可构造集
> （有限个局部闭子集的并）。等价地，无需把类闭起来：**可构造**已经够用（见 Step A1 的注记）。

> **引用.** 要的是「`klt` 与 `(4,6)`-极小性都是 `S⁰` 上的可构造条件」。
> * `(4,6)`-极小性是**Zariski 开**的：它等价于 `π(Z_{4,6})` 的补。**这一点本仓库已证**（见下）。
> * `klt` 是否可构造：对**有界**族（固定维数 + 每个纤维 klt）这是 **Kollár 式开性 / 有限解消的一致铺开**
>   的产物，即 **Kollár, *Families of Varieties of General Type*, CUP 2023（Cambridge Tracts 231）
>   「Definition–Theorem 4.7」所辖的局部稳定性判据** —— **未联网核对**（该书的 Def–Thm 编号本仓库与
>   论文均按 `\cite[Definition--Theorem~4.7]{KollarModuli}` 引用，但**无人离线核过该编号**）。
>   相关的、独立的一线是 **de Fernex–Ein–Mustaţă**（见 Step L1）。

> **仓库/类满足吗？**
> * **`[R]` 满足（`(4,6)`-极小这一半，且是无条件、任意环上的）**：
>   `Rules/WeierstrassFamilySlcAndLiteralA3.lean:1410` `def minOpens46`、
>   `:1416` `theorem minOpens46_isOpen`（字面 `IsOpen`）、
>   `:1422` `theorem minOpens46_eq_compl : (minOpens46 F G) = (nonMinimalBaseSet46 F G)ᶜ`、
>   `:1575` `theorem minOpens46_preimage_eq`（**任意环同态下的精确基变不变性**）；
>   `Rules/WeierstrassMultStratification.lean:446` 起是**重数分层**版：
>   `multProjLocus` / `multBaseClosed` 的 Zariski 闭性、`multStratum` 的局部闭性 + 两两不交
>   （`isLocallyClosed_multStratum`、`multStratum_disjoint`）、`multBaseOpens` 的 Zariski 开性。
>   **这就是 B3 那半句的 Lean 实体。**
> * **`[G]` 未满足（`klt` 这一半）**：`00` §6 与 `t4-proofs/03-klt-slc-openness.md` 已把
>   `IsSlc` / `IsKlt` 的**谓词本体**记为「三件皆无」（谓词、族、定理）；
>   仓里唯一的 klt 词汇 `Vendor/LogPairs.lean:344` `def IsKlt` 以
>   `:320` `class HasModelCalculus` 为前提，而后者**无实例**——仓库自己在
>   `Rules/WeierstrassA3Loci.lean:96` 写明「conditional on `HasModelCalculus`, a class with no instance」。
> * **一个重要的诚实简化**：**链不需要 `klt` 是可构造的**，只要 `𝔈(ℙ²)` **是某个可构造集的子集**
>   （取 `T := S⁰` 即可，只要 `P1` 在 `T` 的每一点成立——但 `P1` 只在 `𝔈(ℙ²)` 上成立，所以取
>   `T := 𝔈(ℙ²)`）。因此 B3 的**真实需求**是：**`𝔈(ℙ²)` 可构造**。
>   最便宜的**替代**是：把类**缩小**到 `𝔈′ := { klt ∧ 极小 ∧ Δ≢0 } ∩ (某个显式构造的可构造集 ⊇ 𝔈(ℙ²))`；
>   在 `𝔈′` 上链仍然给 `δ₃ > 0`，代价是这个 `δ₃` 只保护 `𝔈′`。**这条替代路线今天就能写出来**（见 §2.4 的备注）。

---

**Step B4（`S⁰` 是 Noether 的 ⟹ 任何可构造子集**拟紧**。）**

> **陈述.** `ℂ`-有限型概形是 Noether 拓扑空间；可构造子集是有限个局部闭子集的并，每个局部闭子集是
> 有限型 Noether 空间（因而**拟紧**）。特别地 `𝔈(ℙ²)` 拟紧。

> **引用.** **纯拓扑/纯代数，无需经典定理**。`Noether ⟹ 拟紧` 是 `Spec A`（`A` Noether 环）的标准性质；
> Stacks Project 有对应引理（**未联网核对**具体 tag；记忆中的 tag 附近是拓扑一章的 `Noetherian` 一节，
> 但**本文件不写具体 tag，以免编造**）。

> **仓库/类满足吗？** **`[R]` 满足（在 `ℤ[f,g]` 层）**：
> `Rules/WeierstrassOpenSubfunctorA3.lean:325` `theorem weierstrassParamScheme_isLocallyNoetherian`、
> `:340` `theorem weierstrassOpenSubscheme_isLocallyNoetherian`、
> `:334` `theorem weierstrassOpenSubscheme_isReduced`。
> **注**：这里给的是 `locally Noetherian`（对 `Spec ℤ[f,g]` 而言，`ℤ[f,g]` 是 Noether 环，`Spec` 拟紧，
> 故 yes）。`𝔈(ℙ²)` 的**可构造性**仍属 Step B3 的 `[G]`；`B4` 只消费 B3 的**结论**。

---

### 2.2 L 段：`lct` 的族性质（**全链唯一的承重步**）

---

**Step L1（`lct` 在族上：**可构造** + **下半连续**。）**

> **陈述（本链需要的**精确**版本，记作 (FEM-lsc)）.** 设 `f : 𝒳 → S` 是 `ℂ` 上有限型概形之间的态射，
> `S` 约化，`𝒟` 是 `𝒳` 上的有效 `ℚ`-Cartier 除子（或「一族对 `(𝒳_s, 𝒟_s)`」）。则函数
> `s ↦ lct(𝒳_s, 𝒟_s) ∈ [0, ∞]` 是 **Zariski 可构造**的且**下半连续**的：
> 对每个 `c ∈ ℚ_{>0}`，`{s : lct(𝒳_s, 𝒟_s) > c}` 在 `S` 中 **Zariski 开**，
> 且 `lct` 在 `S` 上取**有限**多个值。
>
> **只要 lsc 的这一半就够 A1**；**A2 才需要可构造性**（见下）。

> **引用（本文件能说到的最精确程度；编号一律 `未联网核对`）.**
> 这一族结论在文献里有**两条不同的线**，且**不是同一篇论文**：
> 1. **族上 `lct` 的可构造性 + 下半连续 / 离散性**：
>    **de Fernex–Ein–Mustaţă**，*Log canonical thresholds on varieties with bounded singularities*
>    （会议文集；**卷期页码未联网核对**）与 **Hacon–Xu–Zhang** 一线——**归属与编号全部 `未联网核对`**。
>    另有一条更早的、**独立**的 `lsc` 来源：**`lct` 的下半连续等价于「klt/lc 在族对中开」**，
>    后者是 **Kollár** 的定理（*Singularities of the Minimal Model Program* / *Singularities of pairs* 一线，
>    **章节未联网核对**），也出现在 **Kollár, *Families of Varieties of General Type***
>    （**Def–Thm 4.7 的编号未联网核对**）所辖的局部稳定性判据里。
> 2. **值集的 ACC（递增方向）**：**Hacon–McKernan–Xu**, *ACC for log canonical thresholds*,
>    **Ann. of Math.（Annals of Mathematics）180 (2014)** —— **年卷页未联网核对**（记忆中的出处；
>    本仓库与论文一致引作 HMX 的 ACC，只写方向与用途，**不引定理编号**）。
> 3. **`lct` 与理想（而非除子）的版本**、以及**光滑簇固定维数**的 ACC：
>    **de Fernex–Ein–Mustaţă**, *Shokurov's ACC conjecture for log canonical thresholds on smooth varieties*,
>    **Duke Math. J. 152 (2010)** —— **年卷页未联网核对**。
>
> **关键警告（Part C 的条目之一，先在这里点出）**：论文 `sec3.tex:142–143` 的 `rem:delta3-source`
> 用 `\cite{KollarModuli}` 引「`lct` 在平坦族上构造性、下半连续」。**该书的 Def–Thm 4.7 管辖的是
> 「族局部稳定 / `slc` 在族中的开性」，不是「`lct` 的可构造性 + 下半连续」**。两者**相关但不相同**：
> * 「`lc` / `klt` 在族中开」⟺ `lct` 的 lsc（见 `t4-proofs/03-klt-slc-openness.md:435–438`）；
> * 「`lct` 可构造 / 值集离散」是**另一条**定理（FEM/HXZ 线）；
> * 「值集 ACC」是**第三条**（HMX）。
> **`rem:delta3-source` 把三条压成一条引用。** 本文件按 `00` §5 的口径把三条分开写，并标注引用错位。

> **假设（(FEM-lsc) 自身需要什么）.** 至少： (a) `S` 有限型且约化； (b) 每个纤维维数固定、`K_𝒳/S` 在余维 1
> `ℚ`-Cartier； (c) `𝒟` 不把纤维整根吞掉； (d) 纤维上的对在某个有界性/局部稳定假设下（Kollár 那里是
> **有界体积 + 系数集 DCC**；FEM 那里是**解消 + MMP**）。
> **本证的证明技术**：**Hironaka 消解 + MMP**（在有界族上取「一致的」对数解消，把 `lct` 写成有限个
> 有理函数的 min；`min` 的 lsc 由「有限个开条件之交」给出）。

> **仓库/类满足吗？**
> * **`[H]` 完全未满足（本链唯一的 `[H]`）.** 仓库对应的原话是
>   `I:\birkar-local\docs\FutureWork.md:99–101`：
>   「all-dim birational/valuation lct constructibility & HMX ACC still OPEN」与
>   「**Still open (honest)**: all-dimension birational/valuation lct constructibility,
>   lower semi-continuity, and HMX ACC (**needs resolution of singularities + MMP**)」。
>   Mathlib `d13f23b7`（Lean `v4.34.1`）**无 lc pair、无除子赋值、无消解、无 MMP**；
>   仓库侧**唯一**的、真正落地的是 `lct` 的**重数玩具模型**
>   `Rules/WeierstrassMultStratification.lean:446` `def multLctLowerBound r := 1/r`
>   与 `:448` `multLctLowerBound_pos`、`:453` `multLctLowerBound_anti`
>   （**反单调 = 下半连续的代数影子**），以及 `multStratum` 的可构造分层。
>   **这是「`lct` 的 lsc」在仓库里唯一有实体的影子，且它只对重数 `mult`，不对 `lct`。**
> * **`[G]` 我们的类是否满足 (FEM-lsc) 的假设**：不知道，**因为假设 (a)–(d) 的 (d) 就是待证的**。
>   严格说，(FEM-lsc) 在有界族上的应用是**循环的**：它需要族的「有界性」或「每个纤维 klt + 一致解消」，
>   而「一致解消」在有界族上是 Kollár 局部稳定性定理的结论，而后者**同样是未形式化的经典定理**。
>   **诚实描述**：本链把**一个**黑盒（HMX/FEM）换成**两个**经典黑盒（(FEM-lsc) +(bounded-family 的
>   一致解消)），两者都在 Kollár / FEM / HXZ 一线；**不是**把 open 变成 proved。

---

### 2.3 P 段：逐点 `lct > 0`

---

**Step P1（每个成员的 `lct` 严格为正 —— 这是全链的**正性**来源。）**

> **陈述.** 设 `s ∈ 𝔈(ℙ²)`，即 `(X_s, 0)` 为 klt（`𝔈₂` 的定义）。则
> `lct(X_s, π^*Δ_s) > 0`。

> **证明（两步，都初等，但都请在 `𝔈₂` 上读）**
> 1. **`(X_s, 0)` klt ⟹ `(X_s, ε π^*Δ_s)` 对 `0 < ε ≪ 1` klt**：取 `X_s` 的一个对数解消
>    `μ : Y → X_s`（`Y` 光滑、`μ^*Δ_s ∪ Exc(μ)` 是 snc）。klt 的判据是**有限个严格不等式**：
>    `(i)` 每个 `μ^*Δ_s` 与例外的系数 `< 1`，`(ii)` 每个差异 `a_i(0) > -1`。
>    把 `Δ_s` 换成 `ε Δ_s`，`(i)` 的系数乘 `ε`、`(ii)` 的差异变成 `a_i(0) + ε·ord_{E_i}Δ_s`；
>    因为 `ord_{E_i}Δ_s ∈ ℤ_{≥0}` 固定，取 `ε` 小于 `min_i (a_i(0)+1)/ord_{E_i}Δ_s` 即得。
>    **这一步只要**在 `X_s` 上存在一个对数解消 = **Hironaka 消解（三维）**，`未联网核对` 具体出处
>    （Hironaka, *Ann. of Math.* 1964 —— **年卷未联网核对**）。
> 2. **klt 的等价刻画**：`lct(X_s, π^*Δ_s) = sup{c ≥ 0 : (X_s, c π^*Δ_s) 为 klt}`，
>    故由 (1) 有 `lct ≥ ε > 0`。
>
> **这个论证是**逐点**的、**不用**族、**不用** MMP、**不用** HMX。**

> **仓库/类满足吗？**
> * **`[R]` 部分满足（「klt 是开条件」在显式模型上已证）**：`rem:delta3-source` 前面的
>   `thm:B-smallt` 与其 Lean 实体 `weierstrass_codimTwo_klt_control`
>   （`Cy3CodimTwoCollision.lean:1032`）、`codimTwoPairLogDisc_klt_lc_iff` 给出**逐中心**的严格正差异；
>   **逐个 Kodaira 纤维**的严格正差异由
>   `BlowupLogDiscrepancy.lean:241` `kodaira_delta_lct_ge_one_sixtieth`
>   （`ord_F Δ ≤ 24` 时 `δ-lct ≥ 1/60`）给出。
> * **`[H]` 未满足（有一个具体的洞）**：`P1` 的 (1) 需要**三维对数解消**；Mathlib 无。
>   **另一个更便宜的替代**：把 `P1` 的「`(X_s, 0)` klt」换成**可证的具体条件**
>   ——例如 `X_s` **光滑**（`weierstrass_smooth_I0_no_singular_prime` 那一类）时，
>   `lct > 0` 只需**局部环是正则的** + `π^*Δ_s` 有效，完全初等（`A(E) ≥ 1` 对一切 `E` 过光滑点）。
>   **注意**：`𝔈(ℙ²)` 的成员**不必**光滑（极小 Weierstrass 模型的纤维可以退化），所以这个替代**缩小**了类。
>   这是 `00` §5 的 (H4) 那条 `[H]` 的精确化：**要么**三维消解，**要么**把类缩到光滑轨迹。
> * **`[R]` 满足（「类非空 + 光滑轨迹非空」）**：`WeierstrassFamilySlcAndLiteralA3.lean:1757`
>   `theorem minOpens46_s4_t6_eq_top`（`(s⁴, t⁶)` 在 `ℙ¹_R` 上 `minOpens46 = ⊤`）是一个非空性见证。

---

### 2.4 A 段：从 `S⁰` 拟紧 + lsc 到一致的 `1/N`

---

**Step A1（**覆盖论证**：只要 lsc + 拟紧，就给一致正有理数 `δ₃ = 1/N`。）**

> **陈述.** 设 `T ⊆ S⁰` 可构造（或有限个局部闭子集之并），`g : T → (0, ∞]` 在 `T` 上**下半连续**
> （即 `{g > c} ∩ T` 对 `T` 相对开），且 `g(s) > 0` 对一切 `s ∈ T`。则存在 `N ∈ ℤ_{≥1}` 使
> `g(s) ≥ 1/N` 对一切 `s ∈ T`。
>
> **证明（三行，无经典定理）.**
> 1. `T` 可构造 ⟹ `T = ⋃_{i=1}^k T_i`，`T_i` 局部闭 ⟹ `T_i` 是有限型 Noether 空间 ⟹ `T_i` 拟紧（Step B4）。
> 2. `T_i = ⋃_{n ≥ 1} (T_i ∩ {g > 1/n})`（由 `g > 0`），开覆盖；拟紧 ⟹ 存在 `N_i` 使
>    `T_i ⊆ {g > 1/N_i}`。
> 3. 取 `N = max_i N_i`，则 `T ⊆ {g > 1/N}`，即 `g ≥ 1/N > 0` 在 `T` 上。

> **把 `T := 𝔈(ℙ²)`、`g := s ↦ lct(𝒳_s, π^*Δ_s)` 代入即 `δ₃(ℙ²) ≥ 1/N > 0`。**

> **引用.** **纯拓扑 + Step L1 一件**。`拟紧` 与 `有限子覆盖` 是定义级的。
> **注意本步不需要**任何「下确界被取到」的陈述——只要**正下界**。

> **仓库/类满足吗？** **`[D]`（本稿推导）**：无仓库对应；`[H]` 由 Step L1 给出。
> 仓库里**唯一**同形的已有事实是 `Rules/WeierstrassMultStratification.lean:464`
> `bounded_family_mult_vs_collision`：同一个覆盖论证的**重数玩具版**（`1/(12m)` 对 `m ≤ M` 一致正），
> 其 Proof 只有一行 `bounded_family_mult_vs_collision`，说明**这一步在形式上已经在仓库里被验证过一遍**
> ——只是对象是 `mult` 而不是 `lct`。

---

**Step A2（**加强版**：可构造 + lsc ⟹ 像集有限 ⟹ 下确界**取到**。）**

> **陈述.** 若 `g` 在 `T` 上**可构造**（`{g ≤ c}` 可构造）且 `T` 拟紧，则 `g(T)` 是**有限**集，
> 故 `g` 在 `T` 上**取到最小值**。结合 A1：`min_T g ≥ 1/N > 0`，且 `min` 在某个 `s₀ ∈ T` 上取到。
> 更强地（Step A3）：在 `T` 是「`S⁰` 的一个局部闭子集」时，`min` 在 `T` 的某个**闭点**处取到，
> 可以用「闭层」的语言写成「下确界在闭集上取到」（这正是 `rem:delta3-source` 的措辞）。

> **证明.** `T` 拟紧且 Noether；若 `g(T)` 无限，则 `{T ∩ g^{-1}(v)}` 给 `T` 的一个无限可构造划分，
> 而 Noether 空间不存在无限可构造划分（标准事实，`未联网核对`；See Stacks 一线）。故 `g(T)` 有限，
> `min` 取到。

> **引用.** 「构造性函数在有限型基上像有限」+「Noether 空间无无限可构造划分」——**均属标准事实**，
> 具体编号 `未联网核对`。**本步是纯陈述性的加强，A1 已够 `δ₃>0`；但论文里那句
> 「使下确界在闭集上取到」需要本步。**

> **仓库/类满足吗？** **`[D]` + `[H]`(L1 的可构造性那一半)**：无仓库对应。
> **诚实边界**：`g` 的可构造性比 lsc **更强**（A1 只要 lsc），所以**若** (FEM-lsc) 的版本只有 lsc，
> 就**只**有 `δ₃ ≥ 1/N`，**没有**「取到」；论文 `rem:delta3-source` 的「取到」因此必须引**可构造性**那一条，
> 不能只引「开性/lsc」那一条。**这是 Part C 的第二个引用卫生条目。**

---

**Step A3（把 `δ₃ = 1/N` 接回 **(V-参数)**：小 `t` 窗口。）**

> **陈述.** 设 `δ₃ = 1/N > 0` 由 A1 给出（对 `T = 𝔈(ℙ²)`）。则对每个 `(f,g) ∈ 𝔈(ℙ²)`、每个 `c > 1/12`、
> 每个 `0 < t < min{1, δ₃/c}`，`(X_{f,g}, t D_c)` 的逐中心对数差异严格为正 ⟹ klt。

> **引用.** **仓库已证（逐中心）**：`weierstrass_codimTwo_klt_control`（`:1032`）、
> `weierstrass_codimTwo_delta3_threshold`（`:1047`）、`codimTwo_pair_klt_control`（`:1001`）；
> 以及 `bounded_eight_uniform_636`（`WeierstrassMultStratification.lean:479`）。
> 需要 `δ₃ ≤ 1/(72m+60)`（每个出现的 `m`）这一**逐模型**前提 —— 这由 `δ₃ = min lct ≤ lct ≤ 1/(72m+60)`
> 自动给出（`codimTwoPairLogDisc_eq` + `weierstrass_codimTwo_delta3_threshold`）。

> **仓库/类满足吗？** **`[R]` 满足（逐中心/逐纤维/逐权）**；**`[H]`（把「逐中心」拼成「klt」需要 lc pair 的谓词）**，
> 即 `00` §5 (H1)。**这一步是 `rem:delta3-source` 明写的「Lean 证明的是逐中心、逐纤维的显式差异不等式」。**

---

### 2.5 X 段：为什么 HMX 的 ACC **单独**推不出 `δ₃ > 0`

---

**Step X1（ACC 是关于**递增**方向的；它在 `0` 处完全不设防。）**

> **陈述.** 设 `V ⊆ [0,∞]` 是一个值集。**ACC（ascending chain condition）** = 「`V` 中不存在无穷严格递增序列」。
> 则：
> 1. ACC **不**排除 `V` 在 `0` 处**从上面积累**（`V = {2/d : d ≥ 1}` 满足 ACC）；
> 2. ACC **不**蕴含「`V` 有下限」甚至不蕴含「`V` 有最小元」（`V = {2/d}` 无最小元）；
> 3. ACC **只**禁止**向上**积累。要到 `δ₃ > 0`，需要的是**另一种**信息。

> **自带反例（**无条件，三行**）.** 取 `x^d + y^d` 在 `𝔸²_ℂ` 上：
> `lct(x^d + y^d) = 1/d + 1/d = 2/d → 0`，
> **维数固定为 `2`，系数集固定为 `{1}`（有限集，当然满足 DCC）**，
> 而 `{2/d}` 满足 ACC（无无穷递增子序列）。⟹ ACC 允许 `lct → 0`。
>
> **更贴题的同形反例（本仓库已有）**：`codimTwo_no_uniform_lct_lower_bound`
> （`Cy3CodimTwoCollision.lean:1114`）证明的正是这个形状的否定；
> 它的证明核心是 `tangentIIstar_no_uniform_lct_bound`（`WeierstrassFermatAllDim.lean:611`）：
> `∀ ε > 0, ∃ m ≥ 1, 1/(72m+60) < ε`，即值集 `{1/(72m+60)}` 是一条**严格递减**趋于 `0` 的序列。

> **仓库/类满足吗？** **`[R]` 满足**（两条 Lean 定理就是上面两句的核内版本）+ **`[D]`**（`x^d+y^d` 的算术）。

---

**Step X2（在有界类上，ACC 甚至不是工具而是**推论**。）**

> **陈述.** 若 Step L1 的**可构造性**成立且 `𝔈(ℙ²)` 拟紧，则 `lct` 的像集 `V = lct(𝔈(ℙ²))` **有限**
> （Step A2），故 `V` **自动满足 ACC**。
> ⟹ 在有界类里，**HMX 的 ACC 不提供任何有界类独有的信息**；有界类的正下界**完全**靠
> 「有限型参数空间 + lsc（+ 可构造）+ 逐点正」这三件事。

> **引用.** Step A2 的标准事实。**没有新的经典定理。**

> **仓库/类满足吗？** `[D]`。⟹ **账本把 ACC 与 `δ₃` 并列（`FutureWork.md:99–101`）是对的，
> 但账本的英文措辞容易让人以为 ACC 是主定理；`sec7.tex:113` 的「HMX 的 ACC 不蕴含」一句
> 已经把方向写对。**本文件在此把量化关系钉死：**

> **三种「定理」的分工（一页版）**
>
> | 定理 | 方向 | 给什么 | 能不能单独给 `δ₃>0` |
> |---|---|---|---|
> | FEM/HXZ 的 lct **可构造 + 下半连续** | 「`lct` 是 `S` 上的好函数」 | `{lct > c}` 开；像集有限 | **不能**（还得有 `S` 有限型 + `lct>0`，即 A1+P1） |
> | **Kollár 的 `lc`/`klt` 在族中开** | 同上（等价形态） | `lsc`（不直接给可构造） | **不能**（同上，且不给「取到」） |
> | **HMX 的 ACC** | 「值集**向上**良序」 | 无向上积累 | **不能**（`2/d→0` 就是它的反例） |
> | **本链的 A1** | 把三者拼起来 | `δ₃ ≥ 1/N > 0` | **能**（条件是 L1 + P1 + B1/B3） |

---

## 3. (M1) / (M2)：域限制（次数界）的**必要性**陈述

> 本节的任务是把两条机制写成**精确的否定命题**，并给出**截断算术**。
> **两条都是「天花板」方向（`δ₃` 的**上界**），都不给下界。**这一点必须写在最前面，否则全节串味。

### 3.1 (M1) 非极小碰撞族：`codimTwo_no_uniform_lct_lower_bound`

> **Lean 定理（已核，`Cy3CodimTwoCollision.lean:1114`）.**
> ```
> theorem codimTwo_no_uniform_lct_lower_bound :
>     ¬ ∃ δ₃ : ℚ, 0 < δ₃ ∧ ∀ (m : ℕ), 1 ≤ m → ∀ u : ℚ,
>       0 < u → u < δ₃ → 0 < codimTwoPairLogDisc m u
> ```
> 配合 `codimTwoPairLogDisc_eq`（`:796`）`codimTwoPairLogDisc m u = 1 - (72m+60)·u`，
> 这句话读作：**不存在**一个正有理数，使它在余维 2 中心 `E_w` 上对所有 `m ≥ 1` 都保护得动。
>
> **几何内容（`codimTwo_weightedBlowup_weights_and_orders`，`:811`）.** `f = 0`、
> `g_m = s⁵t⁵(s + t^m)`（`m ≥ 1`）、`Δ_m = 27 g_m²`；在**总空间**权
> `w = (2(6m+5), 3(6m+5), 6m, 6)`（`(x, y, s, t)`；**基权 `(w_s, w_t) = (6m, 6)`**）下：
> `Σw = 36m + 31`、`ord_w(F_m) = 6(6m+5) = 36m+30`、`A(w) = Σw - ord_w(F_m) = 1`、`ord_w(Δ_m) = 72m+60`。
> ⟹ `lct(X_m, π^*Δ_m) ≤ 1/(72m+60) → 0`。
>
> **口径注记（本轮把 `00` §5 ④(1) 遗留的一处内部不一致补上）.** `00` §5 ④(1) 与
> `04` §3.1 都注意到：若把 `(2(6m+5), 3(6m+5))` 误读成 `(w_s, w_t)`，则 `w(s⁵t⁵) = 5(12m+10)+5(18m+15) = 150m+125
> ≠ 36m+30`。**这个不一致的原因是分量顺序**：`tangentIIstarWeight m` 的 4 个分量按 `(x, y, s, t)` 排
> （Lean：`weightedOrd ![w₀,w₁,w₂,w₃] (weierstrassTotalEq 0 (tangentIIstarG m))`，见 `:816–821`）。
> 按此顺序逐项复核（**全部相等**）：
> ```
> w(g_m) = w(s⁵t⁵(s+t^m)) = 5(6m) + 5(6) + 6m = 36m + 30
> w(x³)  = 3·2(6m+5) = 36m + 30
> w(y²)  = 2·3(6m+5) = 36m + 30
> ```
> ⟹ `ord_w(F_m) = 36m+30`（**三项同权**，初形非零），`A(w) = (36m+31) − (36m+30) = 1` ✓，
> `ord_w(Δ_m) = 2·ord_w(g_m) = 2(36m+30) = 72m+60` ✓。
> **`00` §5 ④(1) 的四个数（`36m+31`、`36m+30`、`1`、`72m+60`）现在逐项自洽，且不再标「据报告」。**
>
> **必要性读法.** 定理说：**任何**一致正阈值都**必须**对 `m` 有界；`m` 正是
> `deg g_m = 5 + 5 + max(1, m) = 10 + m` 的线性函数。故
> 「`δ₃ > 0`」⟹「`m` 有界」⟺「`deg g` 有界」⟺（在 `ℙ²` 上）`deg g = 18`。
>
> **截断算术（本轮复核，`[D]`）.** 把 `g_m` 齐次化为 `ℙ²` 上的 `18` 次形：
> `g_m ↦ s⁵t⁵(s u^{m-1} + t^m)·u^{8-m}`，需要 `8 - m ≥ 0`，即
> **`deg g = 18` ⟹ `m ≤ 8`**。于是这条族在次数界内的**最坏**权比值是
> `1/(72·8 + 60) = 1/636`。
> **Lean 侧对应**：`Cy3CodimTwoCollision.lean:1067`
> `theorem weierstrass_codimTwo_bounded_degree_klt_control (m : ℕ) (hm8 : m ≤ 8) …`
> 与 `WeierstrassMultStratification.lean:479`
> `theorem bounded_eight_uniform_636 {m} (hm : m ≤ 8) {u} (hu : u < 1/636) :
>   (1/636 : ℚ) ≤ 1/(72m+60) ∧ 0 < codimTwoPairLogDisc m u`。
> **方向声明**：`1/636` 是**保护常数 / 天花板**（`δ₃ ≤ lct ≤ 1/(72m+60)` 的具体值），**不是**下界。
> 且该族在原点 `ord_{(1,1)} g_m = 11 ≥ 6`、`ord f = ∞`，**`(4,6)`-极小性失效** ——
> 故 (M1) 只否定「全体 `(f,g)`」口径（论文 `sec3.tex:119` 自己写明），**不**否定「极小类内、无次数界」。

### 3.2 (M2) 抵消族（**极小类内部**）：`fNeZero_cancellation_ratio_unbounded`

> **Lean 定理（已核，`Cy3LctFNeZeroCancellation.lean:971`，PR #113）.**
> ```
> theorem fNeZero_cancellation_ratio_unbounded (K : ℕ) :
>     ∃ m : ℕ, 3 ≤ m ∧ K < 8 + 2*m ∧
>       (3 : ℕ) • weightedOrd ![2, 0] (slackF m) = (2 : ℕ) • weightedOrd ![2, 0] slackG ∧
>       (7 - (weightedOrd ![2, 3, 2, 0] (weierstrassTotalEq (slackF m) slackG)).toNat) = 1 ∧
>       ((8 + 2*m : ℕ) : ℕ∞) ≤ weightedOrd ![2, 3, 2, 0] (baseLift (weierstrassDiscriminant (slackF m) slackG))
> ```
> 其中 `slackF m = -3 s² + s^m`、`slackG = 2 s³`。
>
> **几何内容.** 基权 `(2, 0)` 上 `3 ord f = 2 ord g`（**抵消**）；总权 `(2, 3, 2, 0)` 上
> `Σw = 7`、`ord_w(P) = 6` ⟹ 对数差异 `7 - 6 = 1`；而
> `Δ = 108 s^{4+m} - 36 s^{2+2m} + 4 s^{3m}`（`s⁶` 项**恰好抵消**），逐项 `w(s) = 2` 给权 `8+2m, 4+4m, 6m`，
> `m ≥ 3` 时 `8+2m` 最小 ⟹ `ord_w(Δ) ≥ 8+2m`。故 `lct ≤ 1/(8+2m) → 0`。
>
> **必要性的两层（比 (M1) 强）**
> 1. **「只看 `(ord_w f, ord_w g)` 的权阶引擎必然失败」**：
>    `fNeZero_ratio_of_disc_le` 把一般 `f ≠ 0` 抵消界**归约**为一个标量
>    `λ = ν / min(3 ord f, 2 ord g)`（`ν = ord_w Δ`）；本定理说 `λ` 在这个族上**无界**，
>    所以任何只依赖加权阶的论证**必然**失败（`sec7.tex:66` 把它写成「对权一致地界住抵消松弛量」）。
> 2. **极小性不是充分条件**：在原点 `(ord_{(1,1)} f, ord_{(1,1)} g) = (2, 3)`（`2 < 4`、`3 < 6`），
>    沿 `s = 0` 又是 `(2, 3)`，沿任何 `C ≠ {s = 0}` 则 `ord_C f = 0`
>    ⟹ **`(4,6)`-极小性在所有点、所有曲线上成立**。
>    ⟹ 「只加 `(4,6)`-极小性、不加次数（或 Milnor）界，`δ₃>0` 依然为假」。
>    *（这是从 Lean 声明 + 显式多项式的直算读出的；Lean 本身只陈述了权比值那一层。）*
>
> **截断算术（本轮复核，`[D]`）.** `f = -3s² + s^m` 齐次化到 `deg f = 12`：
> `f ↦ -3 s² u^{10} + s^m u^{12-m}`，需要 `12 - m ≥ 0`，即 **`deg f = 12` ⟹ `m ≤ 12`**。
> 于是坍缩被截在 `1/(8 + 2·12) = 1/32`。
> **方向声明**：`1/32` 同样是**天花板**（这一族在有界类里把 `δ₃` 上界压到 `1/32`），**不是下界**；
> 而且它是本文件的直算，**非仓库定理**，但**不依赖任何开放假设**。

### 3.3 两条机制是**同一个几何现象**的两个面

> **一致性自检（逐字相等）.** 在 (M2) 的原点：
> `d_v = min(3·2, 2·3) = 6 ≡ 6 (mod 12)`、`v_Δ = ord_0 Δ = 4 + m > 6`（`m ≥ 3`）
> ⟹ 纤维型是 `I*_n` 且 **`n = v_Δ − 6 = m − 2`**。
> Kodaira 表给 `δ-lct(I*_n) = (1/2)/(n+6)`。代入 `n = m−2`：
> ```
> (1/2)/(n+6) = (1/2)/(m−2+6) = (1/2)/(m+4) = 1/(2m+8) = 1/(8+2m)
> ```
> **逐字等于** Lean 的权比值 `1/(8+2m)`。同理由 `δ-lct(I_n) = 1/n → 0`。
>
> **仓库对应（已核）**：`BlowupLogDiscrepancy.lean:201` `| I_star (n : ℕ)`（注 `ord(Δ) = n+6`、
> `lct(X,F) = 1/2`）、`:208` `def KodairaFiber.ordDelta`（`:213` `| .I_star n => n + 6`）、
> `:219` `def KodairaFiber.fiberLct`（`:224` `| .I_star _ => 1/2`）、
> `:235` `def KodairaFiber.deltaLct := k.fiberLct / k.ordDelta`，
> 以及 `:241` `kodaira_delta_lct_ge_one_sixtieth`。
>
> **结论（结构性，不是技术性）**：`δ₃ > 0` **必须**靠次数（或 Milnor/`χ`）界；这一点被
> 「余维 2 权比值 = 余维 1 纤维 `δ-lct`」这个等式在核内钉死。**次数界把两族同时截住的算术，
> 正好是 §2 链条里 `S⁰` 有限型的同一件事在退化端点的显影。**

### 3.4 必要性陈述的最终形状（可直接写成 Lean 的 `Prop`）

> 记 `𝔈_deg` = 次数有界类（`deg f = 12`、`deg g = 18`、`Δ ≢ 0`）。
> * **(Nec-1)** `¬ ∃ δ₃ > 0, ∀ m ≥ 1, ∀ u ∈ (0, δ₃), 0 < codimTwoPairLogDisc m u` — **Lean: 已证**。
>   等价形式：任何一致 `δ₃ > 0` 都迫使 `m` 有界 ⟺ `deg g` 有界。
> * **(Nec-2)** `∀ K, ∃ (f, g) = (-3s²+s^m, 2s³), m ≥ 3, 3•ord_{(2,0)}f = 2•ord_{(2,0)}g,
>   A_{(2,3,2,0)} = 1, ord_{(2,3,2,0)}Δ ≥ 8+2m > K` — **Lean: 已证**。
>   等价形式：任何一致 `δ₃ > 0` 都迫使 `m` 有界 ⟺ `deg f` 有界（且该族**处处 (4,6)-极小**）。
> * **截断（`[D]`，非定理）**：`deg g = 18 ⟹ m ≤ 8 ⟹ 1/636`；`deg f = 12 ⟹ m ≤ 12 ⟹ 1/32`。

---

## 4. 有界类定理**还缺什么**（诚实清单，三件）

### 4.1 (H1) 一般 `f ≠ 0` 的 Newton 边分类 —— **未做**，另一 agent 正在写 `08-newton-edge-general.md`

- **缺什么**：把「所有整权 `w` 上的 `A(w)/w(Δ)` 下界」做成**一般边**的定理。
- **现状（已核）**：只覆盖
  * `f = 0` 约化非退化两单项：`Cy3LctExhaustive3444.lean` 的
    `newton_edge_3444_le` / `newton_edge_3444_extremal` / `weight_ratio_ge_3444_of_newton_edge`
    （`6 ≤ α, β`、`(α−1)(β−1) ≤ 289`、`αβ < 6(α+β)` 下 `N/(6(a+b)−N) ≤ 287`，等号唯 `(41,7)/(7,41)`）；
  * `f ≠ 0` **无抵消**的两套引擎（`f`-项引擎常数 `4`、单项式引擎；`Cy3LctFNeZeroFamilies.lean`，PR #90）
    与三个**显式族** A79 / B119 / B46；
  * `f`-侧穷举 `newton_edge_f_1140_le`（`5 ≤ α, β`、`αβ < 4(α+β)` 下 `72αβ ≤ 285(α+β)`，等号 `(5,19)`）
    与 F1/F2/F3 三族（`Cy3LctExhaustive3444.lean`，PR #92）。
- **已知的硬边界（必须写进任何一般化定理的假设里）**：
  * `f ≠ 0` 的 `f`-侧引擎给 `(4(α+β) − αβ)/(12αβ)`，**只在 `(α−4)(β−4) < 16` 时为正**；
  * 在 `(7,41)` 处 `4·48 − 287 < 0`，故 **`f = 0` 的 `1/3444` 角 `f ≠ 0` 引擎够不到**；
  * `f`-项公式 `12pq/(4(p+q)−pq)` 与 `f = 0` 公式 `12pq/(6(p+q)−pq)` **不同**（常数 `4` vs `6`）；
  * **抵消**（`3 ord f = 2 ord g`）在一般权上是 **1/32 天花板**而不是可证下界（(Nec-2)）。
- **依赖**：`08-newton-edge-general.md`（并行 agent）。

### 4.2 (H2) 全局 `g_3444` 证书 —— 134 个整系数**已丢失**

- **缺什么**：`δ₃(ℙ²) ≤ 1/3444` 的**上界**方向。
- **现状（已核）**：`lct3444-global-notes.md` §0 明记：
  「the explicit global data for `g_{3444}` is **not available** anywhere reachable」；
  那 134 个非零整系数（`g_{3444} ∈ ℤ[s,t,u]_{18}`，分母 `lcm = 32`，最大系数 11 位）
  只在「对话 scratch `g3444_int.txt`」，**仓库与磁盘都没有**
  （搜过 `I:\birkar-paper-draft`、`I:\birkar-fne0`、`I:\birkar-lctfne0` 与整个 repo tree）。
- **核内只有局部初形**：`cy3_v7_t41_wIdeal_boundary` / `cy3_v7_t41_scheme_certificate`
  （`Cy3Lct3444Scheme.lean`，PR #110）只是**局部初形模型** `y² = x³ + (v⁷ + t⁴¹)` 在
  `w = (574, 861, 246, 42)` 上的方案层提升；**不是** `ℙ²` 上的全局 `g_{3444}`。
- **⟹ 「`δ₃ ≤ 1/3444`」**目前连数据都没有**。全局上**已手证**的最好上界是 `1/2940`
  （审计 §11.1：`g_{2940}` 的全局不可约性 + 逐奇点核查，**自然语言**，非 Lean）。
- **⟹ (H2) 只影响「`δ₃` 的**值**」，不影响 §2 链的「`δ₃ > 0`」。** 这一点必须讲清，否则会把
  「缺一个 134 系数的多项式」误写成「缺 `δ₃>0`」。

### 4.3 (H3) `inf` 对象本身 —— Lean 里**连陈述都写不出来**

- **缺什么**：三个对象：
  1. `lct(X, D) := inf_E A(E)/ord_E(D)`（`E` 遍历一切除子赋值）；
  2. `δ₃(B) := inf_{(f,g) ∈ 𝔈(B)} lct`（**(V-值)** 口径的 `inf`）；
  3. `IsKlt`（lc pair 的**可居住**实例），以及族层 `IsSlc`/`IsKlt`。
- **现状（逐条已核）**：
  * **无 `def delta3` / `def lctWeierstrass`**；`δ₃` 只以**假设参数**出现
    （`{δ₃ : ℚ}` + `hδ : δ₃ ≤ 1/(72m+60)`，见 `weierstrass_codimTwo_delta3_threshold`），
    或显式假设包 `CodimTwoLctLowerInput`（`Cy3CodimTwoCollision.lean:1091`：`pos : 0 < δ₃`、
    `ceiling : δ₃ ≤ 1/(72m+60)`）。
  * **无除子赋值论**（`ℙ²` 上甚至也没有）；仓库里的对象全是**整权向量** `w ∈ ℕ⁴` 的 `weightedOrd`。
  * **`IsKlt` 不可居住**：`Vendor/LogPairs.lean:344` `def IsKlt P := HasModelCalculus P ∧ ∀ M p, 0 < logDiscrepancy M p`，
    其中 `:320` `class HasModelCalculus` 要求**每个**双有理模型 `W → X` 上的数据，
    **全仓无实例**（仓库自陈：`Rules/WeierstrassA3Loci.lean:96`「a class with no instance」）。
    且只是「域上单个簇」，**无 `IsSlc`、无族**（`00` §6 的表）。
  * **无族层平坦性**：`Flat (𝒳 → S)` 三条不可互推（`00` 附录 A 的 **(A3)**）；
    `IsProper π` 全仓零命中（**(A2)**）；相对 `Proj` 不是定理（**(A1)**）。
- **⟹ 这一天连 §1.2(S1)(S2) 的 (V-值) 陈述都写不出来**，只能用 `Prop`/假设包模拟；
  **所以 `δ₃ > 0` 在 Lean 里的「可陈述版本」必须走 `CodimTwoLctLowerInput` 的形状**（`00` §5 已建议）。

### 4.4 三条「不在缺什么里」的提醒（避免夸大）

1. **`(FEM-lsc)` 不是「一条引用换一个定理」**：应用它需要「有界族的一致对数解消」，而那是
   Kollár 局部稳定性线，**另一个**未形式化经典黑盒。链把黑盒数目从 1 变成 2。
2. **`1/N` 不是数值**：A1 给存在性。论文里任何把 `δ₃` 写成 `1/3444` / `1/636` / `10^{-1347}` 的句子，
   都必须注明那是**候选 / 天花板 / 另一条路线**。
3. **A3 的「klt」结论**（把小 `t` 窗口拼成 `(X, t D_c)` klt）需要 lc pair 的谓词（(H3)），
   不是 A1 的直接推论。

---

## 5. 可直接粘贴的 §9（`sec7.tex`）LaTeX 段落

**落点**：`I:\birkar-paper-draft\paper30b\sec7.tex`，插在
`\paragraph{Tier~4 七项的条件定理形态}` 那一块（L122–L136）之后、
`\paragraph{Tier~4 条件定理的假设清单：十四条共用假设}`（L139）之前。
**只需插一处**（`00` §5.1 已给过该节的 `δ₃` 主段；这一段**不重复**那些数值，只补**链条**）。
**新增 `\cite` 键**：本段只用已存在的 `\cite{KollarModuli}`；若要给 HMX/FEM 加 `\cite`，需先在
`refs.tex` 补 `\bibitem`（现成的条目文字见 §6.4）。

### 5.1 主段（**10 行**，合题面「4–10 行」的要求；**只插这一处**）

```latex
{\sloppy\paragraph{有界次数类上一致 $\delta_{3}>0$ 的来源链与两处缺口}\label{rem:delta3-chain}
把注记~\ref{rem:delta3-source} 那一句拆开，它是一条四段链：$L=\omega_{\PP^{2}}^{-1}=\OO(3)$ 给 $f\in H^{0}(\OO(12))\cong\mathbb C^{91}$、$g\in H^{0}(\OO(18))\cong\mathbb C^{190}$、$\Delta\in H^{0}(\OO(36))\cong\mathbb C^{703}$（$\dim H^{0}(\PP^{2},\OO(d))=\binom{d+2}{2}$：$\binom{14}{2}=91$、$\binom{20}{2}=190$、$\binom{38}{2}=703$），参数空间是有限型的 $\mathbb C^{281}$，去掉闭集 $\{\Delta\equiv0\}$ 得主开 $S^{0}$，于是 $(X_{f,g},\pi^{*}\DD)$ 是\textbf{\upshape 同一个族}的成员。
第二，类在 $S^{0}$ 中可构造：$(4,6)$-极小性是 Zariski 开条件（核内无条件已证：\texttt{minOpens46} 的开性、余集刻画与任意基变不变性），$\{\Delta\equiv0\}$ 是闭子概形，Noether 性给出拟紧。
第三，\emph{这一步是全链唯一的承重步，也是唯一未形式化的一步}：$\lct$ 在平坦族上\emph{可构造}且\emph{下半连续}，使 $\{s:\lct>1/n\}$ 开、$\bigcup_{n\ge1}\{\lct>1/n\}=S^{0}$，由拟紧性取有限子覆盖即得 $\exists N$ 使 $\lct\ge1/N$ 在类上成立。
第四，逐点正性：$(X_{f,g},0)$ 既为 klt，而 klt 在系数上是开条件（在一个对数解消上只需有限个严格不等式），故 $(X_{f,g},\varepsilon\pi^{*}\DD)$ 对 $0<\varepsilon\ll1$ 仍 klt，于是 $\lct>0$；四步合成给 $\delta_{3}(\PP^{2})\ge1/N>0$，并可回喂定理~\ref{thm:B-smallt} 的小 $t$ 窗口。
\textbf{\upshape 三句必须同时说清。}(a) 全体 $(f,g)$ 上 $\delta_{3}>0$ 为\textbf{\upshape 假}：定理~\ref{thm:codim2} 与注记~\ref{rem:delta3-zero} 的两条机制均钉死到权比值层，且后一条（抵消族 $(-3s^{2}+s^{m},2s^{3})$）\emph{处处} $(4,6)$-极小，故只加极小性、不加次数界仍为假。
(b) HMX 的 \texttt{ACC} \textbf{\upshape 不}蕴含 $\delta_{3}>0$：固定维数与固定系数集下 $\lct(x^{d}+y^{d})=2/d\to0$ 完全被 \texttt{ACC} 允许——\texttt{ACC} 管递増方向，正下界靠有限型参数空间加下半连续；在有界类里 \texttt{ACC} 反是\textbf{\upshape 推论}（第二步配第三步即给像集有限）。
(c) 次数界把两条坍缩截在 $\deg g=18\Rightarrow m\le8\Rightarrow1/636$ 与 $\deg f=12\Rightarrow m\le12\Rightarrow1/32$，但那是\emph{上界}，不是 $\delta_{3}>0$ 的证明。
\textbf{\upshape 故结论只是条件定理，缺口两处。}(i) 第三步依赖一般族 $\lct$ 的可构造性与下半连续，属 de Fernex--Ein--Musta\c{t}\u{a} 一线、需要消解与 MMP，本文只作引用、未形式化；注意 \cite{KollarModuli} 的 Definition--Theorem~4.7 管的是族局部稳定性与 \texttt{slc} 开性，\emph{不}是 $\lct$ 的可构造性，两者不可混引。
(ii) 上界方向缺全局 $g_{3444}$ 的整系数证书（原记录只在对话 scratch 中），故 $\delta_{3}(\PP^{2})\le1/3444$ 连数据都不在库，已手证的全局上界是 $1/2940$；数值仍开。\par}
```

**统计**：`10` 行（首行 `{\sloppy\paragraph{…}\label{rem:delta3-chain}`，其后 9 行正文，末行以 `\par}` 收尾）；
含 1 个已有 `\cite{KollarModuli}`、0 个新 `\cite`；
标签 `rem:delta3-chain` 与既有 `rem:delta3-source`（`sec3.tex:142`）、`thm:B-smallt`（`sec3.tex:132`）、
`thm:codim2`（`sec3.tex:110`）、`rem:delta3-zero`（`sec3.tex:146`）、`sec:threshold`（`sec3.tex:5`）
**均已核对存在且不冲突**（本轮 `Select-String` 逐条核过）。

### 5.2 加长版（**可选**；把 §2 的链条编号写进正文——若作者要「可逐步核对」的版本就用这一段替 5.1）

```latex
{\sloppy
\paragraph{有界次数类上一致 $\delta_{3}>0$ 的来源链，以及它的两处缺口}\label{rem:delta3-chain}
把 \S\ref{sec:threshold} 的注记~\ref{rem:delta3-source} 那句「参数空间有界且 $\lct$ 在平坦族上构造性、
下半连续」拆开，它其实是一条四段链，每一步都能单独核对。
\textbf{\upshape （一）类真的有界。}$L=\omega_{\PP^{2}}^{-1}=\OO(3)$，故
$f\in H^{0}(\OO(12))\cong\mathbb C^{91}$、$g\in H^{0}(\OO(18))\cong\mathbb C^{190}$
（$\dim H^{0}(\PP^{2},\OO(d))=\binom{d+2}{2}$：$\binom{14}{2}=91$、$\binom{20}{2}=190$、
$\binom{38}{2}=703$ 是 $\Delta\in H^{0}(\OO(36))$ 的面数），参数空间是有限型的 $\mathbb C^{281}$，
去掉闭集 $\{\Delta\equiv0\}$ 得主开 $S^{0}$；于是 $(X_{f,g},\pi^{*}\DD)$ 是\textbf{\upshape 同一个族}的成员。
\textbf{\upshape （二）类在 $S^{0}$ 中可构造。}$(4,6)$-极小性是 Zariski 开条件（核内无条件已证：
\texttt{minOpens46} 的开性、余集刻画与任意基变不变性），$\{\Delta\equiv0\}$ 是闭子概形，
故 $S$ 的任一由开、闭与 $\{\Delta\neq0\}$ 给出的相对化都可构造；Noether 性给出其拟紧。
\textbf{\upshape （三）}\emph{这一步是全链唯一的承重步，也是唯一未形式化的一步}：
$\lct$ 在平坦族上\emph{可构造}且\emph{下半连续}（de Fernex--Ein--Musta\c{t}\u{a} 一线；
见下文缺口 (i)），使 $\{s:\lct>1/n\}$ 开、$\bigcup_{n\ge1}\{\lct>1/n\}=S^{0}$，
由拟紧性取有限子覆盖即得 $\exists N$ 使 $\lct\ge1/N$ 在类上成立。
\textbf{\upshape （四）逐点正性。}$(X_{f,g},0)$ 既为 klt，则在系数上是开条件
（在一个对数解消上只需有限个严格不等式），故 $(X_{f,g},\varepsilon\pi^{*}\DD)$ 对 $0<\varepsilon\ll1$
仍 klt，于是 $\lct>0$。四步合成即 $\delta_{3}(\PP^{2})\ge1/N>0$，并可回喂给
定理~\ref{thm:B-smallt} 的小 $t$ 窗口。\textbf{\upshape 先说清它不是什么。}
(a)"全体 $(f,g)$"上 $\delta_{3}>0$ 为\textbf{假}，两条独立机制均钉死到权比值层；
(b)"只加 $(4,6)$-极小性、不加次数界"上仍为\textbf{假}（抵消族处处 $(4,6)$-极小）；
(c)HMX 的 \texttt{ACC} \textbf{不}蕴含 $\delta_{3}>0$：固定维数与固定系数集下
$\lct(x^{d}+y^{d})=2/d\to0$ 完全被 \texttt{ACC} 允许——\texttt{ACC} 管递増方向，正下界靠
有限型参数空间加下半连续（在有界类里 \texttt{ACC} 甚至是推论：链的第二步与第三步已给像集有限）。
(d)次数界把两条坍缩截在 $m\le8\to1/636$ 与 $m\le12\to1/32$，这是\emph{上界}，不是 $\delta_{3}>0$ 的证明。
\textbf{\upshape 两处缺口。}(i) 第三步依赖一般族 $\lct$ 的可构造性与下半连续，需要消解与 MMP
（本文只作引用，未形式化；\cite{KollarModuli} 的 Def--Thm~4.7 管的是族局部稳定性与 \texttt{slc} 开性，
不是 $\lct$ 的可构造性，两者不可混引）；(ii) 上界方向缺全局 $g_{3444}$ 的整系数证书，
故 $\delta_{3}(\PP^{2})\le1/3444$ 连数据都不在库中，已手证的全局上界是 $1/2940$。
结论应写成\textbf{条件定理}：类有界加 $\lct$ 的构造性与下半连续 $\Rightarrow\delta_{3}(\PP^{2})>0$，
数值仍开。\par}
```

**统计（加长版）**：正文 `32` 行（按 `\textbf{\upshape （一）}…（四）}` 四段 + 三句口径 + 两处缺口）；含 1 个已有 `\cite`、
0 个新 `\cite`；标签 `rem:delta3-chain` 与既有 `rem:delta3-source`（`sec3.tex:142`）、`thm:B-smallt`
（`sec3.tex:132`）、`rem:delta3-zero`（`sec3.tex:146`）**不冲突**。

**为什么它不与已有段落重复**：`sec7.tex:113` 的表行、`:132` 的 (5)、( `:145` 末段) 都只给
「条件命题 + 假/真状态 + ACC 不蕴含」；**没有一处**给出 (B1)(B3)(L1)(P1)(A1) 这条**五步链**，
也没有一处说明「在有界类里 ACC 是推论」以及「Kollár Def–Thm 4.7 与 FEM 的 `lct`-lsc 不可混引」。

---

## 6. **Part C：引用卫生（citation hygiene）清单**

> 规则：**每一条**给 (a) 陈述（或谨慎转述）、(b) 假设、(c) 本汇编里**哪几项**用它、(d) 编号状态标记。
> **编号状态只有三种**：`粗粒度安全`（只给节号而不给命题号）、`未联网核对`（给的是记忆中的年卷页/编号，
> **本文件未离线核实**）、`不可给编号`（本文件拒绝给号）。
> **本文件不写任何记忆中没把握的命题号。**

### 6.1 十二条（按题面的顺序）

| # | 引用 | 陈述 / 谨慎转述 | 假设 | 用它的项 | 编号状态 |
|---|---|---|---|---|---|
| 1 | **Hartshorne, *Algebraic Geometry*, V.3**（「吹起一点」的四条公式） | `Bl_P S` 的 `Pic` 与相交数：`E² = -1`、`H·E = 0`、`Pic(Bl) = Pic(S) ⊕ ℤ`、`K_{Bl} = f^*K_S + E` | `S` 光滑曲面，`P ∈ S` 闭点；`S` 射影（`Pic = Cl` 时需正规/光滑） | `07-ns-blowup-delpezzo.md`（§3 的曲线⇒类与类⇒曲线两半、`07:106`）；`00` §3 的 `I_{1,r}` 实例化 | **粗粒度安全**（只给章节点 `V.3`，**不给命题号**） |
| 2 | **Lefschetz `(1,1)` 定理** | 对光滑射影簇 `X`（或 Kähler 流形）：`NS(X) = H²(X,ℤ) ∩ H^{1,1}(X)`（即 `H²(X,ℤ) → H²(X,𝒪_X)` 核 = 整除子类） | `X` 光滑射影（复数域上）；走 Kähler 读法需紧 Kähler | `00` §2（`h^{1,1} ≥ 2` 的下界一半、`00:635`）；审计 §3（「`p=1` 已无条件成立」） | **粗粒度安全**（不引编号；定理名通用） |
| 3 | **Castelnuovo 判据（有理曲面 / `(-1)` 曲线）** | 两条独立陈述：(i)「`(-1)`-类 ⟺ 不可约 `(-1)`-曲线」的 Castelnuovo/Flatley 判据；(ii)「`H¹(𝒪)=H²(𝒪)=0` ⟹ 曲面是有理曲面，故 `Pic = NS`，`H²(𝒪)=0` 使指数列截断」 | (i) 有理曲面或特征 0 下的光滑射影曲面；(ii) 光滑射影曲面 | `00` §3（`00:864` 的 `IsMinusOne` 解释、`00:881`、`00:965`）；`07` §3 两半 | **粗粒度安全**（不引编号） |
| 4 | **Grauert / cohomology and base change** | 「常 `h⁰` ⟹ `R⁰` 局部自由且基变同构」；「常 `h¹` ⟹ `R¹` 局部自由且基变同构」；更一般：`h^i(d)` 上/下半连续，以及基变映射是 `h⁰` 自然的 | `π` 真、平坦、有限表现；`S` 局部 Noether；层凝聚 | `00` §1 的 **(H7a)**、`00:226–234`、`00:312`；`02-r1-pushforward-leray.md`（Leray 两列） | **未联网核对**（本汇编统一写法 **「EGA III §7.5–7.9 / Hartshorne III.12 / Mumford *Abelian Varieties* §5」**，并**明标未联网核对**） |
| 5 | **相对 Serre 对偶 / Grothendieck 对偶** | `(R¹π_*𝒪_X)^∨ ≅ π_*ω_{X/B}`（光滑射影情形）；一般情形的 Grothendieck 对偶 | `π` 真、有限表现；`K_{X/B}` 存在（`X → S` 在余维 1 上 `ℚ`-Cartier，或直接用 `f^!`） | `00` §1 的 **(H7b)**、`00:228–235`；`02` 的 `R¹` 线丛 attestation | **未联网核对**（写法 **「Hartshorne III.7（光滑射影情形）+ EGA III §7.11 / Deligne, *Cohomologie à supports propres*(SGA 4 XVII)」**，**明标未联网核对**） |
| 6 | **Leray 谱序列** | `E₂^{p,q} = H^p(B, R^qπ_*F) ⟹ H^{p+q}(X,F)`；在本模型上两列长正合退化（`R^q = 0, q≥2` 且 `R¹` 在 `B=ℙ²` 上为线丛，故 `H^p(B,−)` 无高阶） | `π : X → B` 真（或紧）且层的复合函子取分次推前 | `00` §1（两条长正合）、§2（Hodge 菱形的 `h^{0,q}` 边）；`02-r1-pushforward-leray.md`（655 行全文，`Leray` 命中 126 次） | **粗粒度安全**（谱序列本身标准；阶梯边界的条件由本仓自证） |
| 7 | **Shioda–Tate 公式** | 对椭圆曲面 `π : S → C`（带零截面约化纤维）：`ρ(S) = ρ(C) + rank MW + Σ_v(m_v − 1)` | `π` 为带零截面的椭圆曲面（Kodaira 各纤维类型的分支计数）；`k` 代数闭且 `char k = 0` | `00` §2（`00:632`，给 `ρ=2+0+0=2`）；`00` §7；`07` §2.2（`NS` 有限生成） | **粗粒度安全**（公式本身；**不给编号**） |
| 8 | **Kollár, *Families of Varieties of General Type*, CUP 2023（Cambridge Tracts 231），`Definition–Theorem 4.7`** | 局部稳定族（`slc` 族 + 有界体积）的判据 / 族层 `slc` 的开性；小 `t` klt 窗口的族级输入 | `S` 约化局部 Noether、特征 0；`π` 平坦/有限表现/真、几何纤维纯维；`K_{X/S}` 余维 1 `ℚ`-Cartier；`Supp Δ` 不含纤维；体积有界 | `00` §5 (H4)、§6 (H5)；`03-klt-slc-openness.md:534,542`；`sec1.tex:75,96`；`sec3.tex:143`（`rem:delta3-source`）；**本文件 §2.2** | **未联网核对**（该编号由论文与仓里注释**一致**引作 `\cite[Definition--Theorem~4.7]{KollarModuli}`，但**无人离线核过**；**且 §6.2 指出它在 `rem:delta3-source` 处被**错位**使用**） |
| 9 | **HMX 的 ACC**（Hacon–McKernan–Xu, *ACC for log canonical thresholds*） | 固定维数 `n`、系数集 `Γ ⊂ [0,1]` 满足 DCC 时，`lc` 阈值（以及 lc place / 对数差异）的**值集**满足 **ACC**（无无穷严格递增序列） | 维数固定；系数集 DCC；对合适类别的 `lc` 对 | `00` §5 (H3)、`00:1871`；`03:436`；`sec7.tex:113,145`；**本文件 §2.5（X1/X2）** | **未联网核对**（出处的**方向与用途**确信，**年卷页不核**；且**明确不引任何定理编号**） |
| 10 | **de Fernex–Ein–Mustaţă 的 `lsc`** | (a) `lct` 在族上**可构造**且**下半连续**（`{lct > c}` 开、像集有限）；(b) 光滑簇/理想版本的 `lct` 值集 **ACC** | (a) 族有限型、`K_{𝒳/S}` 适当、对在有界/局部稳定类中；(b) 光滑、维数固定 | `00` §5 (H3)、`00:1615–1619`；`03:435,530,542`；**本文件 §2.2（唯一 `[H]`）** | **未联网核对**（归到 **FEM 一线 + Hacon–Xu–(Zhang)**，两篇篇名见 §2.2；**年卷页不核**）；`03:542` 的做法一致：**「归属记为 Kollár；Ambro / de Fernex–Ein–Mustaţă / Hacon–Xu 一线，并注明具体编号未离线核对」** |
| 11 | **Manin / Dolgachev / Demazure（del Pezzo）** | del Pezzo 曲面的分类与「一般位置」判据：`r ≤ 8` 时 `-K` 丰盈 ⟺ `K² = 9−r > 0`；「一般位置」= 互异、无三点共线、无六点共圆锥、无八点在带结点三次曲线上 | 代数闭域、`char k = 0`；`r ≤ 8` 点 | `00` §3（`00:1063`）：`r ≤ 8` 才有 del Pezzo；`07-ns-blowup-delpezzo.md:46,155`（Demazure 判据） | **未联网核对**（`07:297` 声明「按章节引用、不给命题号」；本文件同） |
| 12 | **Beauville / Fulton 的相交理论** | (a) 吹起一点的相交公式（`E²=−1`、`H·E=0`、`H²` 不变）；(b) `Bl_P` 的 Chow 环 / `π_*` 与 `π^*` 的投影公式；(c) `Hodge 指标定理`（`Λ ⊂ H^{1,1}` 上符号差） | (a) 光滑曲面；(b) `Bl_P S`（正则中心）；(c) 光滑射影簇、`L` 丰盈（在曲面 `B` 上即 `L² > 0` 时） | `07` （`07:106`、`07:297`）；审计 §12.2（构造性下界里的 `2δ(D_red) ≤ 528K_B² − 1` 用 Hodge 指标） | **粗粒度安全**（`07:297` 已明确按章引用：Beauville *Complex Algebraic Surfaces* Ch. II、Fulton *Intersection Theory* §3.3） |

### 6.2 两处**引用错位**（本文件新查出来的，必须记进账本）

1. **`rem:delta3-source` 的 `KollarModuli` 引用错位.**
   `sec3.tex:142–143` 写「正的一致 `δ₃>0` 的标准来源是参数空间有界且 `lct` 在平坦族上构造性、
   下半连续……（参见 `\cite{KollarModuli}`）」。但
   * 该书的 **Def–Thm 4.7** 管的是**局部稳定性 / `slc` 在族中的开性**（`00` §6、`03:534`）；
   * 「`lct` **可构造**」是 **FEM/HXZ** 一线（`00:1615–1619`）；
   * 「值集 **ACC**」是 **HMX**（`00:1871`）。
   三者**相关但不相同**：`lc`/`klt` 在族中开 ⟺ `lct` 的 **lsc**（`03:435–438`），但 lsc 不给「可构造」，
   而「下确界在闭集上取到」（Step A2）**需要**可构造性。
   **建议改法**：把那一句拆成两条引用——开性/lsc 引 Kollár（+ FEM），可构造/ACC 引 FEM/HXZ + HMX；
   **或者**（更诚实）改写为「可构造性与下半连续属 de Fernex–Ein–Mustaţă 一线的未形式化经典定理，
   本文只作引用」。
2. **`00` §5 ④(1) 的 `w(s⁵t⁵)` 不一致，根因是分量顺序，不是数.**
   `00` §5 ④(1) 自己标了「据报告而非本稿重导」。**原因已查明**（§3.1）；
   按 `(x, y, s, t)` 顺序，四个数 `36m+31 / 36m+30 / 1 / 72m+60` **逐项自洽**，
   可以去掉「据报告」的标注。**这条是口径更正，不是引用问题但同属卫生范围。**

### 6.3 三个**禁止**（本文件遵守，也建议账本同样写）

1. **不编造编号**：`Hartshorne V.3`、`Castelnuovo`、`Shioda–Tate` 这类**只给名字/章节**；
   `HMX`/`FEM` 这类**只给作者+篇名+方向**，年卷页一律 `未联网核对`。
2. **不把「未联网核对」写成省略**：本汇编中每条经典引用都带这个标记；本文件同样。
3. **不把推论当定理**：例如 `(FEM-lsc)` 需「有界族的一致解消」这一**第二个**黑盒（§4.4-1）；
   在有界类里 **ACC 是推论**（§2.5 X2）；`1/636`、`1/32` 是**上界**（§3.1、§3.2）。

### 6.4 `refs.tex` 现况 + 三条现成的 `\bibitem`（供作者决定是否加入）

`paper30b/refs.tex`（74 行）**只**有：`Birkar2026`、`KollarModuli`、`Stacks`、`KatzMazur`、`ATG`、
`SimAdelic`、`OpenAIMath`、`Lean4`、`Mathlib`、`Aglib`、`BirkarRepo`。
**没有** HMX / FEM / Hacon–Xu / Kollár *Singularities of the MMP* / Ambrose 的条目。
若 §5 的段落想加 `\cite`，需先进 `refs.tex`。现成文字（**年卷页待核**，加 `未联网核对` 注释）：

```latex
\bibitem{HMX}
C.~D. Hacon, J.~McKernan and C.~Xu,
\emph{ACC for log canonical thresholds},
Annals of Mathematics \textbf{180} (2014), 523--571. % 年卷页：未联网核对
\bibitem{FEM}
T.~de Fernex, L.~Ein and M.~Musta\c{t}\u{a},
\emph{Shokurov's ACC conjecture for log canonical thresholds on smooth varieties},
Duke Mathematical Journal \textbf{152} (2010), no.~1, 93--114. % 年卷页：未联网核对
\bibitem{FEMb}
T.~de Fernex, L.~Ein and M.~Musta\c{t}\u{a},
\emph{Log canonical thresholds on varieties with bounded singularities},
in: Algebraic Geometry---Seattle 2005, Proc.\ Sympos.\ Pure Math.\ \textbf{80},
Part~1, AMS, 2009, 221--257. % 卷期页码：未联网核对
```
**注意**：以上三行的**年卷页/页码都是记忆值**，本文件**未离线核对**；**若不能核，建议写成无编号形式**
（只给作者+篇名+`preprint`/`to appear`），这比一个错号更安全。

---

## 附录 A：本文件引用的**本地证据**（文件 : 行号 / 声明名，全部本轮已核）

| 类型 | 位置 | 内容 |
|---|---|---|
| `git` | `I:\birkar-local` | `HEAD = f5f6f0269785cce36d8bd22dfca0024b81297f27`；`git log -1` = `f5f6f02 Merge pull request #116` |
| Lean | `BirkarProblem6/StringTheory/WeierstrassQuasiFinite.lean:113` | `def p2H0Choose (d : ℕ) : ℕ := Nat.choose (d + 2) 2` |
| Lean | `…/WeierstrassQuasiFinite.lean:157` | `theorem finrank_homogeneousSubmodule_p2 : Module.finrank k (homogeneousSubmodule (Fin 3) k n) = p2H0Choose n` |
| Lean | `…/WeierstrassQuasiFinite.lean:183` | `theorem weierstrass_p2_h0_values : … = 91 ∧ … = 190 ∧ … = 703` |
| Lean | `…/WeierstrassQuasiFinite.lean:193` | `theorem weierstrass_param_finrank_281`（`91 + 190 = 281`） |
| Lean | `…/StringTheory/Cy3CodimTwoCollision.lean:791` | `def codimTwoPairLogDisc (m : ℕ) (u : ℚ) : ℚ` |
| Lean | `…/Cy3CodimTwoCollision.lean:796` | `theorem codimTwoPairLogDisc_eq : codimTwoPairLogDisc m u = 1 - (72m+60)·u` |
| Lean | `…/Cy3CodimTwoCollision.lean:811` | `theorem codimTwo_weightedBlowup_weights_and_orders`（`Σw = 36m+31`、`ord_w(F_m) = 6(6m+5)`、`ord_w(Δ_m) = 72m+60`、差 `1`） |
| Lean | `…/Cy3CodimTwoCollision.lean:1001 / 1017` | `codimTwo_pair_klt_control` / `codimTwo_pair_lc_control` |
| Lean | `…/Cy3CodimTwoCollision.lean:1032` | `weierstrass_codimTwo_klt_control` |
| Lean | `…/Cy3CodimTwoCollision.lean:1047` | `weierstrass_codimTwo_delta3_threshold`（`δ₃ ≤ 1/(72m+60)` **必要**） |
| Lean | `…/Cy3CodimTwoCollision.lean:1067` | `weierstrass_codimTwo_bounded_degree_klt_control (hm8 : m ≤ 8)` |
| Lean | `…/Cy3CodimTwoCollision.lean:1091` | `structure CodimTwoLctLowerInput (m) (δ₃) : Prop`（`pos`、`ceiling`） |
| Lean | `…/Cy3CodimTwoCollision.lean:1100` | `codimTwo_klt_control_of_lctInput` |
| Lean | `…/Cy3CodimTwoCollision.lean:1114` | **`codimTwo_no_uniform_lct_lower_bound`**（§3.1 的 `Nec-1`） |
| Lean | `…/StringTheory/WeierstrassFermatAllDim.lean:611` | `theorem tangentIIstar_no_uniform_lct_bound (ε) (hε : 0 < ε) : ∃ m ≥ 1, 1/(72m+60) < ε` |
| Lean | `…/StringTheory/Cy3LctFNeZeroCancellation.lean:971` | **`fNeZero_cancellation_ratio_unbounded (K : ℕ)`**（§3.2 的 `Nec-2`） |
| Lean | `…/Rules/WeierstrassMultStratification.lean:446 / 448 / 453` | `def multLctLowerBound r := 1/r`；`_pos`；`_anti`（**lsc 的重数玩具模型**） |
| Lean | `…/Rules/WeierstrassMultStratification.lean:464` | `bounded_family_mult_vs_collision`（**覆盖论证的重数玩具版**） |
| Lean | `…/Rules/WeierstrassMultStratification.lean:479` | `bounded_eight_uniform_636 {m} (hm : m ≤ 8) {u} (hu : u < 1/636) : …` |
| Lean | `…/Rules/WeierstrassFamilySlcAndLiteralA3.lean:1410 / 1416 / 1422 / 1575` | `def minOpens46`；`_isOpen`；`_eq_compl`；`_preimage_eq`（**B3 的 `(4,6)` 半边**） |
| Lean | `…/Rules/WeierstrassFamilySlcAndLiteralA3.lean:1757` | `minOpens46_s4_t6_eq_top`（**非空性见证**） |
| Lean | `…/Rules/WeierstrassFamilySlcAndLiteralA3.lean:2177 / 2187` | `openKltMinLocusOfProj46`；`literal_a3_on_smooth_min_locus` |
| Lean | `…/Rules/WeierstrassOpenSubfunctorA3.lean:117 / 325 / 334 / 340` | `weierstrassSmoothParamOpens := basicOpen Δ`（**= `S_{Δ≠0}`**）；`weierstrassParamScheme_isLocallyNoetherian`；`weierstrassOpenSubscheme_isReduced/-isLocallyNoetherian` |
| Lean | `…/Rules/WeierstrassOpenSubfunctorA3.lean:369 / 391` | `totalOpens = kltOpens ⊓ minOpens ⊓ S_{Δ≠0}`；`baseChange_isUnit_discriminant` |
| Lean | `…/Rules/WeierstrassOpenSubfunctorA3.lean:410` | `weierstrassDiscriminantQuotMap : Spec(ℤ[f,g]/⟨Δ⟩) ↪ weierstrassParamScheme`（**`Z(Δ)` 的闭浸入**） |
| Lean | `…/Rules/CartierDivisorRuleInstance.lean:590 / 593 / 599` | `weierstrassCoeffRing = ℤ[f,g]`；`weierstrassParamScheme = Spec ℤ[f,g]`；`weierstrassDiscriminantUniv` |
| Lean | `…/StringTheory/BlowupLogDiscrepancy.lean:201 / 208 / 213 / 219 / 224 / 235 / 241` | `I_star (n : ℕ)`；`ordDelta`（`I_star n ↦ n+6`）；`fiberLct`（`I_star _ ↦ 1/2`）；`deltaLct := fiberLct/ordDelta`；`kodaira_delta_lct_ge_one_sixtieth` |
| Lean | `…/Vendor/LogPairs.lean:320 / 344` | `class HasModelCalculus`（**无实例**）；`def IsKlt`（以它为条件） |
| Lean | `…/Rules/WeierstrassA3Loci.lean:96` | 仓库自陈：「conditional on `HasModelCalculus`, a class with no instance」 |
| 文档 | `I:\birkar-local\docs\FutureWork.md:99–101, 178–180, 204` | T3-c 账本条（**all-dim lct constructibility + HMX ACC still OPEN**）；`fNeZero_cancellation_ratio_unbounded` 的能力描述 |
| 文档 | `I:\birkar-local\docs\FTheoryEllipticRuleAndLctAudit.md:109` | `δ₃(ℙ²) = inf lct(X, π^*Δ)` 的**官方**定义 |
| 文档 | 同上 `:34–35, 99, 138, 209, 248–254, 266–268` | 有界底座「理论存在」；全局次数约束的必要性；命题 4 开放；构造性下界 `10^{-1347.24}` |
| 文档 | 同上 `:196–197, 227–237` | `1/2940` 已手证全局；`1/3444` 的 134 系数在「对话 scratch」 |
| 汇编 | `I:\birkar-paper-draft\t4-proofs\00-conditional-proofs.md:1517–1888`（§5） | 本文件的上游；**§6.2-2 的口径更正针对其 ④(1)** |
| 汇编 | `…\00-conditional-proofs.md:1892–2110`（§6） | 族层 `IsSlc`/`IsKlt` 与开性（**本文件 (H3) 的引用处**） |
| 报告 | `…\04-uniform-delta3.md:156–186`（§3.2） | 「标准来源」与「HMX ACC 的真实作用」的初版 |
| 报告 | `…\03-klt-slc-openness.md:428–446, 530, 542` | lsc 与开性的关系；**「编号未离线核对」的标准写法** |
| 笔记 | `I:\birkar-paper-draft\lct3444-global-notes.md` §0 | **134 个整系数不可得** |
| 笔记 | `I:\birkar-paper-draft\lct-fne0-3444-notes.md` §2–§3 | 穷举引擎、`1/3444` 证书、诚实边界 |
| 笔记 | `I:\birkar-paper-draft\lct-fne0-notes.md` §「Honest scope」 | 两套引擎、`1/756` / `1/396` / `1/12`、**无全局陈述** |
| 笔记 | `I:\birkar-paper-draft\hmtc-instances-notes.md:80–81` | （**`hmtc-notes.md` 不存在**，本文件用这份的）「no uniform positive codimension-2 `δ₃`」句 |
| 论文 | `I:\birkar-paper-draft\paper30b\sec3.tex:142–143` | `rem:delta3-source`（**§6.2-1 的错位引用**） |
| 论文 | `…\sec3.tex:146–152` | `rem:delta3-zero`（两条机制 + `I*_{m-2}` 自检 + 截断 + ACC 警告） |
| 论文 | `…\sec7.tex:113, 132, 141, 145` | 表行、条件定理 (5)、十四条假设、末段 J/F 与 open 清单 |
| 论文 | `…\main.tex:34–51` | 宏：`\lct`、`\ord`、`\mult`、`\ZZ`、`\QQ`、`\PP`、`\OO`、`\sO`、`\DD` |
| 论文 | `…\refs.tex`（74 行） | **无 HMX/FEM 条目**（§6.4） |

## 附录 B：数值对照（本轮全部重算）

| 量 | 值 | 角色 |
|---|---|---|
| `N_f = C(14,2)` | `91` | `dim H⁰(ℙ², O(12))` |
| `N_g = C(20,2)` | `190` | `dim H⁰(ℙ², O(18))` |
| `N_Δ = C(38,2)` | `703` | `dim H⁰(ℙ², O(36))` |
| `N_f + N_g` | `281` | 参数空间维数（`- 8 (PGL₃) - 1 = 272 = h^{2,1}`） |
| `Σw`（M1） | `36m + 31` | `2(6m+5)+3(6m+5)+6m+6` |
| `ord_w(F_m)`（M1） | `36m + 30` | **三项同权**：`y²`、`x³`、`g_m` 都是 `36m+30` |
| `A(w) = Σw − ord_w F`（M1） | `1` | 对数差异 |
| `ord_w(Δ_m)`（M1） | `72m+60` | `= 2·ord_w(g_m)` |
| `m` 截断（M1） | `deg g = 10+m ≤ 18 ⟹ m ≤ 8` | 齐次化 `s⁵t⁵(su^{m-1}+t^m)u^{8-m}` 需 `8−m ≥ 0` |
| 最坏权比值（M1，截断后） | `1/(72·8+60) = 1/636 ≈ 1.572e-3` | **上界/保护常数**（`bounded_eight_uniform_636`） |
| `Σw`（M2） | `7` | 权 `(2,3,2,0)` |
| `ord_w(P)`（M2） | `6` | 对数差异 `7−6 = 1` |
| `ord_w(Δ)`（M2） | `≥ 8 + 2m` | `4f³+27g² = 108s^{4+m} − 36s^{2+2m} + 4s^{3m}` |
| `m` 截断（M2） | `deg f = m ≤ 12` | 齐次化 `-3s²u^{10}+s^mu^{12-m}` 需 `12−m ≥ 0` |
| 最坏权比值（M2，截断后） | `1/(8+24) = 1/32 = 3.125e-2` | **上界**（本文件直算，非Lean定理） |
| `d_v`（M2 原点） | `min(3·2, 2·3) = 6 ≡ 6 (12)` | 指向 `I*_n` |
| `v_Δ = ord_0 Δ`（M2） | `4 + m`（`m ≥ 3` 时 `> 6`） | `n = v_Δ − 6 = m − 2` |
| `δ-lct(I*_n)` | `(1/2)/(n+6)` | 代入 `n=m−2`：`(1/2)/(m+4) = 1/(2m+8) = 1/(8+2m)` **逐字等于权比值** |
| `lct(x^d+y^d)` | `2/d → 0` | **ACC 的反例**（维数 2、系数集 `{1}` 固定） |
| 排序 | `1/72 (1.389e-2) > 1/636 (1.572e-3) > 1/3444 (2.903e-4)` | 三个**不同对象**的数 |
| 构造性下界 | `1/(216(F_{6437}−1)) ≈ 10^{-1347.24}` | 审计 §12.2（未形式化） |
| 全局已手证上界 | `1/2940`（`g_{2940}` 手证） | 审计 §11.1；`1/3444` 缺 134 系数数据 |

## 附录 C：本文件相对上游的三处增量（不是重复）

1. **把「标准来源」拆成 11 步（B1–B4 / L1 / P1 / A1–A3 / X1–X2）并给每步的假设与满足性**（§2）。
   上游 `00` §5 是 18 步的**混合**（含构论路线），`04` §3.2 是 4 句的**摘要**；**没有人把
   「参数空间有限型 → 可构造 → lsc → 逐点正 → 拟紧覆盖」这条**五段**链单独拆开写过**。
2. **查清并修正 `00` §5 ④(1) 的 `w(s⁵t⁵)` 缺口**：根因是**权分量顺序**（`(x,y,s,t)` 而非 `(s,t,x,y)`），
   四个数逐项自洽（§3.1）。
3. **两处引用卫生发现**（§6.2）：`rem:delta3-source` 把「可构造性」与「开性」混引到同一本书的
   Def–Thm 4.7；「在有界类里 ACC 是**推论**而非工具」的量化关系（§2.5 X2、§2.5 的三种定理分工表）。

---

*本文件不含任何伪造证明或伪造的定理编号：所有「已证」均指 `I:\birkar-local` 的具体声明名（附录 A，
行号以 `f5f6f026` 为准）；所有「本稿推导 / 直算」都标注为 `[D]`；所有经典引用都带 `未联网核对`
或「粗粒度安全（不引编号）」的标记；未做 `web_search`、未做 GitHub 查询、未改任何 Lean 文件、
未跑 `lake` / `lean`。*

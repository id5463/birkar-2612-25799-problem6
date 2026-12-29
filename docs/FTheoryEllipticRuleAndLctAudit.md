# F-Theory 椭圆纤维化除子规则、`1/132` 边界复核与 2026-12 外部生态调研

> 本文记录 2026-12-22 阶段性讨论与核实结论（**纯数学蓝图与调研笔记，暂未修改任何 `.lean` 代码**）。
> 仓库总纲与硬契约见 [`../README.md`](../README.md)。

---

## 1. 对 `1/132` 边界的精确复核（直接回答“是不是不能被打破”）

**结论：`1/132` 不是全局下界。它仅对单个模型 $y^2 - x^3 - s^5 t^5 (s + t) = 0$ 是锐界，且本仓库自己就已经在多处打破了 `1/132`。**

### 1.1 本仓库已形式化证明的界

| 模型 / 源码位置 | 局部或全局 | 精确结论 | 是否打破 `1/132` |
|---|---|---|---|
| `y² - x³ - s⁵t⁵(s+t) = 0`（[`Cy3LctSharp.lean`](../BirkarProblem6/StringTheory/Cy3LctSharp.lean)） | 局部 `II* + II* + I_2` | 对**该模型自身**的所有加权爆破（`a ≥ 1`）证明 `wDisc / (2 · wOrder) ≥ 1/132`（`cy3_IIstar_IIstar_I2_ratio_ge`），在 `(22,33,6,6)` 处取等；并推广到 `s^{e₁}t^{e₂}(s+t)^{e₃}`（`e₁, e₂ ≤ 5`, `e₁+e₂+e₃ ≤ 11`） | 基准 `1/132` |
| `cy3P2TangentM7G`（[`WeierstrassHigherDimTangent.lean`](../BirkarProblem6/StringTheory/WeierstrassHigherDimTangent.lean)） | **全局** $\mathbb{P}^2_{\mathbb{C}}$ 上 CY3 | 全空间 `(4,6)`-free 与 `(8,12)`-free 均已核实；`lct ≤ 1/564` | **是**（`1/564 < 1/132`） |
| `cy4P3TangentG`（[`WeierstrassHigherDimTangent.lean`](../BirkarProblem6/StringTheory/WeierstrassHigherDimTangent.lean)） | **全局** $\mathbb{P}^3_{\mathbb{C}}$ 上 CY4 | `f = 0`, `g = b₀⁵b₁⁵b₂⁵(b₀b₁b₃⁷+b₀⁹+b₁⁹+b₂⁹)`（24 次），`a = 1`, `w(Δ) = 708`, `lct ≤ 1/708` | **是**（`1/708 < 1/132`） |
| `g_{13,11} = s¹³ + t¹¹`（[`Cy3LctSharp.lean`](../BirkarProblem6/StringTheory/Cy3LctSharp.lean) `cy3_s13_t11_beats_132` & [`Cy3WeightedBlowupLct.lean`](../BirkarProblem6/StringTheory/Cy3WeightedBlowupLct.lean)） | 局部 `ℂ⁴` 原点 | 权 `![286, 429, 66, 78]` 下 `a = 1`, `w(Δ) = 1716`, `lct ≤ 1/1716` | **是**（`1/1716 < 1/132`） |
| `rFoldIIstarG r m`（[`WeierstrassHigherDimTangent.lean`](../BirkarProblem6/StringTheory/WeierstrassHigherDimTangent.lean)） | 任意 `r ≥ 2`, `m ≥ r - 1` | `a(E_w, X, t · π^*Δ) = 1 - (72m + 60)t`，在 `m → ∞` 时 `1/(72m+60) → 0`（对 `r = 2`，即 $s^5 t^5 (s + t^m)$，恰为 $1/(12(6m+5))$） | **是**（局部趋于 `0`） |

### 1.2 本次新增的纯数学核验（尚未形式化）

1. **`r = 2` 族 `X_k : y² - x³ - s⁵t⁵(s + t^k) = 0` 的 klt / canonical 核查与约化判别式**：
   - 在二维基上取对数对 $(\mathbb{C}^2, \frac{1}{6}\operatorname{div}(g_k)) = (\mathbb{C}^2, \frac{5}{6}\{s=0\} + \frac{5}{6}\{t=0\} + \frac{1}{6}\{s+t^k=0\})$。逐次在原点做普通爆破：每次例外除子 $E_j$ 的重数贡献为 $\frac{5}{6}+\frac{5}{6}+\frac{1}{6}=\frac{11}{6}$，故 $a(E_j, \mathbb{C}^2, \frac{1}{6}\operatorname{div}(g_k)) = 2 - \frac{11}{6} = \frac{1}{6} > 0$，拉回系数为 $\frac{5}{6}$。$k$ 次爆破后 $\{s'=0\}$ 与 $\{s_k+1=0\}$ 分离，仅剩系数 $\le \frac{5}{6} < 1$ 的 snc 交点，因此对所有 $k \ge 1$ 均为 klt（从而 Gorenstein 的 $X_k$ 为 canonical）。
   - 由两行线性规划恒等式 $c + d = \frac{k}{6k+5}(6c+5d) + \frac{1}{6k+5}(5c+(5+k)d)$，所有正权满足 $a + b + c + d - L \ge \frac{L}{6(6k+5)}$，在权 $(2(6k+5), 3(6k+5), 6k, 6)$ 处取得 `a = 1`, `ord(Δ_k) = 12(6k+5) = 72k+60`（与仓库 `rFoldIIstarG 2 k` 完全一致）。
   - **约化判别式同样趋于 `0`**：$\Delta_k^{\mathrm{red}} = s \cdot t \cdot (s + t^k)$ 在同一权下消失阶为 $6k + 6 + 6k = 12k + 6$，故 $\operatorname{lct}(X_k, \pi^*\Delta_k^{\mathrm{red}}) \le \frac{1}{12k+6} \to 0$。
2. **极简 Brieskorn–Pham 序列 `Y_q : y² - x³ - s⁶ - t^q = 0`（$q \ge 1$）**：
   - 超平面截面 $H = \{t = 0\} \cap Y_q : y^2 - x^3 - s^6 = 0$ 为单椭圆 $\tilde{E}_8$ 奇点（lc）。由 adjunction 逆定理，$(Y_q, H)$ 为 lc，故对所有过原点的例外除子 $a(E, Y_q) = a(E, Y_q, H) + \operatorname{ord}_E(H) \ge 1$（canonical / klt）。
   - 权 $(2q, 3q, q, 6)$ 下 $L = 6q$，`a = (6q+6) - 6q = 6`，`ord(Δ_q) = 12q`，故 $\operatorname{lct}(Y_q, \pi^*\Delta_q) \le \frac{1}{2q} \to 0$。
3. **局部极值对 `Z_{7,41} : y² - x³ - s⁷ - t⁴¹ = 0`**：
   - 因 $\frac{1}{7} + \frac{1}{41} = \frac{48}{287} = \frac{1}{6} + \frac{1}{1722}$，取权 `(574, 861, 246, 42)` 得 $L = 1722$、`a = 1`、`ord(Δ) = 3444`，比 `s¹³ + t¹¹`（`1/1716`）更小：**`1/3444 < 1/1716 < 1/132`**。
4. **局部 vs 全局 Fano 底簇的严格区分**：
   - 局部 `ℂ²` 上无一致正下界（`rFoldIIstarG 2 m` 与 `Y_q` 均给出 $\operatorname{lct} \to 0$）。
   - 固定光滑 Fano 底簇 $B$（如 $\mathbb{P}^2$，或整个有界的光滑 Fano 曲面族）时，极小 klt Weierstrass CY3 族有界，故一致正下界 $\delta_3(B) > 0$ **理论存在**——只是严格小于 `1/132`（例如在 $\mathbb{P}^2$ 上已有 `cy3P2TangentM7G` 的 `≤ 1/564`）。注意给局部分子加高次扰动嵌入 $\mathbb{P}^2$ 时，必须逐点核实无穷远线 $u = 0$ 处不出现非 canonical `(4,6)` 点。

---

## 2. 路线 A（F-theory 椭圆纤维化子函子 $\mathfrak{F}_{\mathrm{ell}}$）与 §2.6 / §3.1 契约核对

- **防撞车**：`arXiv:2612.25799v1` 全文 `discriminant`、`canonical bundle formula`、`Weierstrass` 均为 0 次命中；§5.22 仅处理 jet evaluation morphisms（`Prop 5.23`）。
- **候选规则**：在光滑射影 Fano 底簇 $B$（$L = \omega_B^{-1}$ 丰盈）上的极小短 Weierstrass 椭圆 CY $d$-簇 $\pi : (X, \sigma) \to B$（要求 $\Delta \not\equiv 0$ 且 $X$ 为 klt）上定义
  $$D_c(X, \sigma) := \sigma + c \cdot \pi^*\Delta, \qquad \Delta = 4f^3 + 27g^2 \in H^0(B, L^{\otimes 12}).$$
- **丰盈性精确条件**：由 $K_X = 0$ 与伴随公式 $\sigma|_\sigma = K_B$ 得 $D_c|_\sigma = (12c - 1)(-K_B)$，连同 $D_c \cdot F = 1 > 0$，**$c > \frac{1}{12}$** 是丰盈性的必要条件（$d = 2$ K3 上 $D_c \cdot \sigma = 2(12c-1)$, $D_c^2 = 48c - 2$）。
- **§2.6 稳定性精确量词**：§2.6 要求 $(X, B + t D)$ 对**充分小的 $t > 0$** 为 slc（不是要求 $t = 1$）。因此 $c > \frac{1}{12}$ 不与 $\operatorname{lct}(X, \pi^*\Delta) < \frac{1}{12}$ 矛盾；**真正的逐点硬障碍**是非 klt 尖点——[`WeierstrassHigherDim.lean`](../BirkarProblem6/StringTheory/WeierstrassHigherDim.lean) 的 `cy3_cuspidal_IIstar_non_klt`（$y^2 - x^3 - (s^2-t^3)^5 = 0$）在权 `(10,15,3,2)` 下 `a(E_w, X) = 0` 且 `ord(Δ) = 60 > 0`，故对**所有** $t > 0, c > 0$ 都有 $a(E_w, X, t c \pi^*\Delta) = -60tc < 0$。这严格强制 $\mathfrak{F}_{\mathrm{ell}}$ 排除落在 $\{\Delta = 0\}$ 上的 lc 中心。
- **剩余硬关**：
  1. 在**所有**光滑 Fano 底簇（或固定 $\mathbb{P}^2$）的 klt 极小 Weierstrass CY3 上确定全局一致阈值 $\delta_3 > 0$（或其与 `Szpiro`/算术张量界之间的可证下界）；
  2. **去标记化**：在 $d \ge 3$ 上如何仅凭无标记 $(X, A)$ 典范恢复 $\sigma$ 与 $\pi$（$d=2$ K3 已由 `weierstrass_k3_reconstruct_sigma` 完成）；
  3. 允许退化边界（含 $\Delta \equiv 0$ 或多重纤维）上的相对 Mumford 拉回与闭包分析。

---

## 3. 路线比较与 `hHC` 接口定位

| 路线 | 是否需未证前提 | 除子位置 | 契约纯度 / 撞车风险 | 与 ATG 接口 |
|---|---|---|---|---|
| **A：F-theory $\mathfrak{F}_{\mathrm{ell}}$**（当前主线） | 不需要 `hHC` | 天然在纤维 $X$ 上（$\sigma + c\pi^*\Delta$） | 需显式限定为带纤维化与 $\sigma$ 的子函子；原文无撞车 | 最直接（判别式/导子/Szpiro + 局部赋值） |
| **C：典范 Fourier–Mukai 核**（首选备选） | 不需要 `hHC` | 天然在纤维 $X$ 上（$\Phi_{\mathcal{K}}(\mathcal{E}_0)$ 余核） | 仅需 $(X, A)$，契约最纯、撞车最低 | 中强（中心荷、斜率与滤过） |
| **B：Heterotic $(X, V)$** | 不需要 `hHC` | 默认在参数空间，须转到 $X$ 上态射 | 须由 $(X, A)$ 典范造 $V$（避开 §6.30 的 $M_A$） | 强（矩阵束 DVR 初等因子 + 双误差 planar ATG） |
| **储备：CY3 + `hHC` 霍奇对应** | 需 `hHC` **且**闭链代表唯一性 | 经 $\Phi_Z$ 落回 $X$ | 存在同调等价 ≠ 典范闭链代表缺口 | 强（$H^3$ 霍奇滤过 + $I_3$ 三重相交） |

关于**算术张量几何与几何体的分工**：算术张量几何无法脱离几何体单独构建除子，且原始编码速率/价格依赖积分基与缩放（整体乘以 `2` 可在 $q_n = n$ 时被同余误差项 $G_n$ 吸收）。正确分工是：由几何体/自然层态射 $\varphi : \mathcal{E} \to \mathcal{F}$ 及其基底无关的 $\operatorname{Fitt}_0(\operatorname{coker}\varphi)$、DVR 初等因子决定支撑与重数；由算术张量几何（限制单调性、双误差界、切片秩、判别式–导子界、`diagLoss_hasDerivAt_zero`）提供整族一致上界。

关于**霍奇猜想**：$p = 1$（除子）已由 Lefschetz $(1,1)$-定理无条件成立，Problem (6) 的核心难点（有效性、唯一/等变性、slc 边界基变换、一致阈值 $c' > 0$）并不被霍奇猜想自动解决。若后续开启 $p \ge 2$ 对应路线，按本仓 CI 门禁仅允许写成显式前提 `def ... : Prop`（严禁 `sorry`/`axiom`）。

---

## 4. 2026-12 外部调研索引（超越 `openai/math` 与 `alpoge-anon-claude`）

### 4.1 文献：`Spinor parity` 与 *Three tests*（Chenxiao Tian，Princeton，2026-12）
- ResearchGate `419488472` 页面标题/摘要为 *Three tests of arithmetic tensor geometry in heterotic unification*（提及 cubic price defect、多 Higgs 拷贝失效边界、阻断满秩的滤过），但该条目下挂的公开 PDF 正文实际为姊妹篇 *Spinor parity and arithmetic tensor geometry in heterotic unification*（2026-12-18，已读 §1–§10.1）。待拿到 *Three tests* 正文 PDF 后补读。
- *Spinor parity* 已提炼出的三条反陷阱警示：
  1. **基底/缩放依赖（§4.1）**：原始 ATG 双误差速率不可直接作 §3.1 等变除子；
  2. **非唯一性与多拷贝失效（§2.1）**：子空间限制与多 Higgs 拷贝会破坏秩律唯一性；
  3. **Schottky–Igusa 陷阱（§6.1）**：独立 Siegel 坐标下非零的系数（如 `[Q₀²](Θ_E^(4) - Θ_D^(4))`）在物理 Jacobian 子轨迹上恒为零——构造任何候选除子必须校验其在目标几何子轨迹上不恒零。
- 有用技术原型：§2 对称矩阵束 $A : V \to \operatorname{Sym}^2 F^*$ 的 DVR 初等因子论证（$\det A = d q^{N/2}$），§4.1 引用 OpenAI 2026-12 planar ATG 的有限双误差下界 `(4.2)`，§9.1 CY3 上稳定 `SU(4)` 丛的三线性耦合 $H^1(X,V)\otimes H^1(X,V)\otimes H^1(X,\Lambda^2 V)\to H^3(X,\Lambda^4 V)\cong\mathbb{C}$。

### 4.2 小众但高价值的 Lean 4 仓库
- **`smithian/atg`**（`v4.37.0`，18 模块）：Cayley `2×2×2` 超行列式 `GL₂×³` 不变性、Chevalley 赋值切片秩归约、PID Smith 标准型与双误差稳定性。
- **`tamnd/mmp-lean`**（`v4.35.0` / Apache-2.0）：仅依赖 Mathlib 定义无消解的除子赋值 `log discrepancy`、`IntersectionData` 与 toric MMP；开放猜想只写 `def : Prop`。
- **`saasom/effective-rational-szpiro`**（`v4.35.0` / Apache-2.0，已入 `PalomarArchive`）：无条件有效有理数 Szpiro、面积 Faltings 高度，以及**绕开 Kodaira 分类**的全素数（含 `2,3`）局部指标与 Tamagawa 乘积界（注意其 Tate 判别式导子尚未等同于独立 Galois 导子）。
- **`YijunYuan/ArakelovGeometry`**（`v4.35.0` / Apache-2.0）：Chen–Moriwaki adelic 向量丛、滤过与张量斜率理论。
- **`wxkj99/calabi-yau`**（**`v4.34.1` 同版本** / Apache-2.0）：Yau 的 Calabi 猜想形式化（`lean-toolchain` 与 `lakefile.toml` 均为 `v4.34.1`，README 文案略滞后）。
- **`chris-dare-dev/derived-alg-geo-lean`**（`v4.35.0`）：含 `Divisors`、`IntersectionTheory`、`DerivedCategory`、`Stability`（Bridgeland）及 Fourier–Mukai 前置。
- **`sntntHb/serre-invariant-orbits-counterexample-lean4`**（`v4.36.0` / MIT / 仅 `Init`）：证伪 Pertusi–Stellari 问题 5.16 的极小反例工程样板。
- **待深查新仓**：`kimihiro64/hodge-tensor`、`nemonesciat/Arithmetic-Tensor-Geometry`、`parsifal-wang-1995/hermite-trace-rank`、`mirjanic/posture`。
- **同系参考与警示**：`openai/math`（`25d68c07`，`v4.34.1`）含 `OAI/NumberTheory/ABC/`（333 文件）、`Price/`（60 文件）、`FunctionFieldBSD.lean`、`TateDivisorsSurface.lean`（体量极大，不可整库 vendor）；`cadamcat/mumford-tate-lean`（`v4.34.1` 同 Mathlib commit，复现需 ≥192 GB RAM）；`lsernau/abc-lean`（Alpöge–Claude 可读瘦身版）；`david44hello/paper_absolute-hodge-tensors-degree-free-heights` 仅形式化初等步骤与条件推演；另可跟踪 `PalomarArchive`（`palomar-registry.org`）与 `hexagonmath.org`。

---

## 5. `saasom/effective-rational-szpiro` 源码核查结论

已直接核读 `SzpiroKO/Content.lean`、`SzpiroTamagawa/Solution.lean` 与 `SzpiroTamagawa/ComponentBound.lean`：

- **可平移至余维 1（特征 $0$ 曲线的 DVR $\mathcal{O}_{B,C}$，无 `2, 3` 野素数）**：
  1. `SzpiroKO.common` 不经 Kodaira 分类，仅凭极小性（$\operatorname{ord}_C(f) < 4$ 或 $\operatorname{ord}_C(g) < 6$）导出 $\operatorname{ord}_C(\gcd(f^3, g^2)) \le 10$；
  2. `ComponentBound.local_bound` 将坏素理想按**尖点/加性约化**（指标 $\le 4$）与**乘法约化**（指标 $\le \operatorname{ord}_p(\Delta)$）二分，绕开逐类枚举 Kodaira 纤维。
- **不可直接平移至余维 2（二维正则局部环 $\mathbb{C}[[s,t]]$）**：
  $\mathbb{C}[[s,t]]$ 不是离散赋值环，余维 1 极小性无法排除余维 2 处任意高的加权消失阶（即 `rFoldIIstarG 2 k` 与 `Y_q` 给出局部 $\operatorname{lct} \to 0$ 的根源）。因此全局 $\delta_3(\mathbb{P}^2) > 0$ 必须结合**全局次数约束**（$\deg f = 12,\; \deg g = 18$）与**二维加权爆破 / 有界性论证**。

---

## 6. 2026 年椭圆 CY 文献防撞车补充

1. **`arXiv:2611.37923v1`（2026-11-27，Seung-Joo Lee）**：综述 6D $\mathcal{N}=(1,0)$ F-theory 椭圆 CY3 显式界——张量多重态 $T \le 567$（底曲面 Picard 秩 $\rho(Z) \le 568$，借助 $(Z, \Lambda_Z + M_Z)$ 一致 lc 条件）与阿贝尔矢量 $N = \operatorname{rk}\mathrm{MW}(\pi) \le 18$（有理纤维化底）、$N \le 28$（$\mathbb{P}^2$ 底，见 `arXiv:2603.24666v3`，2026-12-11 更新）。
2. **`arXiv:2607.27048`（2026-07-29）**：非乘积型椭圆 CY4 有界性与 Hodge 丛 b-Cartier 指标。
3. **`arXiv:2511.16562v5`（2026-03-22）**：与 Sylvester 数列 `2, 3, 7, 43, ...` 相关的完备模空间塔 $\mathcal{E}_n$；第 5 节已将 Weierstrass 极小形式、canonical 判据、纤维 `lct` 公式、典范丛公式、Tate 算法与 Kodaira 分类推广至高维。

**差异定位**：上述文献均未构建总空间 $X$ 上 $D_c = \sigma + c\pi^*\Delta$ 的 Birkar §3.1 函子除子规则，也未确定固定 $\mathbb{P}^2$ 上所有 klt 极小 Weierstrass CY3 的全局最优阈值 $\delta_3(\mathbb{P}^2) = \inf \operatorname{lct}(X, \pi^*\Delta)$。

---

## 7. 固定 $\mathbb{P}^2$ 极值初检与自纠记录

在 $B = \mathbb{P}^2$（$\deg f = 12,\; \deg g = 18,\; \deg \Delta = 36$）上：

- **`f = 0`（$j = 0$）**：
  - 次数 $\le 18$ 的全部 Brieskorn–Pham 型 $s^p + t^q$（klt 充要条件 $(p-6)(q-6) < 36$）中最小值为 `s^{11} + t^{13}`（`1/1716`）；
  - 次数 $\le 18$ 的全部双单项式 $s^{a_1}t^{b_1} + s^{a_2}t^{b_2}$（排除余维 1 非极小与原点 `(8,12)`）中最小者仍为 `s^{11} + t^{13}`（`1/1716`），其次 $st^9 + s^{14}t$（`1/1500`）与 $t^{17} + s^7t^4$（`1/1428`）；
  - 无次数上限时 Brieskorn–Pham 最小值为 `s^7 + t^{41}`（`1/3444`），对应 Sylvester 数 $s_2 = 7$ 与 $s_3 - 2 = 41$。
- **自纠记录（`(s² - t³)⁵` 微扰陷阱）**：
  先前猜测给 $(s^2 - t^3)^5$ 加权重大于 $30$ 的微扰（如 $st^{14}$，权 `31`）可得到 klt 比值 `1/1860`。但在尖点消解图表 $(z, e)$（$s = z^3 a,\; t = z^2,\; e = a^2 - 1$）中展开后，微扰仅贡献 $z^{31}$，例外除子 $\{z = 0\}$ 仍满足 $\operatorname{ord}_z(g) = 30$ 与 $a(E_{\mathrm{cusp}}) = 0$，**仍为 lc 而非 klt**。若要恢复 klt，微扰权须严格小于 $30$（如 $s^3 t^{10}$，权 `29`，此时 $a = 1/6$、$\operatorname{ord}(\Delta) = 58$，比值 `1/348`）。
- **`f ≠ 0` 乘法/节点抵消（$f = -3u^2,\; g = 2u^3 + \epsilon$）**：
  换元 $x \mapsto x + u$ 后得 $y^2 - x^2(x + 3u) - \epsilon = 0$；余维 1 极小性禁止 $u$ 沿曲线重数 $\ge 2$。精确有理数验算样例：
  - $u = s^3 + t^3,\; \epsilon = t^{17}$：比值 `1/40`；
  - $u = s^3 + t^4,\; \epsilon = t^{17}$：比值 `1/87`；
  - $u = s^3 + t^4,\; \epsilon = s^{18}$：比值 `1/108`。

---

## 8. 路线 A 的 6 命题自然语言蓝图

输入为带标记子函子 $\mathfrak{F}_{\mathrm{ell}}$（固定 $B = \mathbb{P}^2$ 或光滑 Fano 曲面上的 klt 极小短 Weierstrass CY3，带零截面 $\sigma$ 且 $\Delta \not\equiv 0$）；输出 $D_c = \sigma + c\pi^*\Delta$（$c \in \mathbb{Q}_{>1/12}$）。

1. **命题 1（良定义、等变性与基变换）**：$D_c$ 为相对 Mumford 除子，在 $f \mapsto u^4 f,\; g \mapsto u^6 g$ 与底簇同构下不变，且与不落出 $\mathfrak{F}_{\mathrm{ell}}$ 的基变换相容。*现状*：已有仓内代数与 `Scheme` 拉回骨架，待封装至全局射影相对 Mumford 除子。
2. **命题 2（丰盈性与 $\sigma'$）**：由 $D_c|_\sigma = (12c-1)(-K_B)$ 与 $D_c \cdot F = 1$ 得 $c > \frac{1}{12}$，并固定体积 $((12c)^3 - (12c-1)^3)(-K_B)^2$。*现状*：代数公式已证，待补含奇异纤维总空间的完整丰盈性证明。
3. **命题 3（非 klt 障碍定理）**：若 $X$ 有 lc 中心落在 $\{\Delta = 0\}$ 上，则对所有 $t > 0$ 违反 §2.6 稳定性（`cy3_cuspidal_IIstar_non_klt`）。*现状*：已闭合。
4. **命题 4（全局一致阈值 $\delta_3(\mathbb{P}^2) > 0$ 与显式下界）**：*开放核心*，需排查 `f = 0` 三项及以上、非环面坐标变换、`f ≠ 0` 抵消项，并验证全局 $\mathbb{P}^2$ 样例在全空间（含 $u = 0$）满足 klt 与极小性。
5. **命题 5（退化边界与完备化闭包）**：明确 $\Delta_0 \equiv 0$ 或非 klt `(4,6)`/`(8,12)` 退化处的处理（开子函子 vs 参照 `arXiv:2511.16562v5` 紧化边界）。*现状*：待定。
6. **命题 6（去标记化判定）**：判定 $d = 3$ 能否仅凭无标记 $(X, A)$ 等变恢复 $\sigma$ 与 $\pi$；若不能，须诚实保留 $\mathfrak{F}_{\mathrm{ell}}$ 子函子限定或转向路线 C。*现状*：待定。

---

## 9. 执行进度（C → A → B 均已完成）

1. **C（已完成）**：同步 `saasom` 核查、2026 文献核查、$\mathbb{P}^2$ 初检与 6 命题蓝图至本文件（提交 `bae4e4c`）。
2. **A（已完成）**：完成 `f = 0` 退化族与 Newton 边穷举、以及全局 $\mathbb{P}^2_{\mathbb{C}}$ 模型 $g = s^{11}u^7 + t^{13}u^5 + s^{18} + t^{18}$ 的全空间核验（见第 10.1 节）。
3. **B（已完成）**：精读 `arXiv:2611.37923v1` §3 与 `arXiv:2511.16562v5` §5，摘录可借鉴引理（见第 10.2 节）。
4. **旧 PR 处理（已关闭，2026-12-25）**：PR #18（`agent/flex-universal`，`d = 1` 冻结线）已于 2026-12-25 关闭（未合并）——域层面 flex 结论已由 `WeierstrassFlexProjective.lean` 的 `projectiveFlex_isRelativeEffectiveCartier`（任意 `3 ≠ 0` 域、含 `Δ = 0`）覆盖；非域通用底 `Spec ℤ[1/3][f, g]` 上的打包命题留在 `d = 1` 冻结档案（该支线复活时再考虑重开）。

---

## 10. 步骤 A 与 步骤 B 核实结果

### 10.1 步骤 A：命题 4 盲区排查与全局 $\mathbb{P}^2_{\mathbb{C}}$ 记录刷新（`1/564 → 1/1716`）

1. **全局 $\mathbb{P}^2_{\mathbb{C}}$ 模型 $g(s,t,u) = s^{11}u^7 + t^{13}u^5 + s^{18} + t^{18}$（$f = 0$）全空间核验**：
   - 偏导：$g_s = s^{10}(11u^7+18s^7)$，$g_t = t^{12}(13u^5+18t^5)$，$g_u = u^4(7s^{11}u^2+5t^{13})$。
   - **无穷远线 $u = 0$**：$g_s = 18s^{17} = 0$ 且 $g_t = 18t^{17} = 0 \implies s = t = 0$，无奇点。
   - **仿射图 $u = 1$**：若 $s = 0$ 或 $t = 0$，由 $g_u = 0$ 得原点 $(0,0)$；若 $s^7 = -11/18$ 且 $t^5 = -13/18$，则 $g_u = 0$ 蕴含 $|7s^{11}|^{35} = |5t^{13}|^{35}$，即 $7^{35}\cdot 11^{55}\cdot 18^{36} = 5^{35}\cdot 13^{91}$，由 **$11$-adic 赋值**（左 `55`、右 `0`）严格排除。
   - **不可约性与无 `(4,6)`/`(8,12)`**：$g = 0$ 在全 $\mathbb{P}^2_{\mathbb{C}}$ 上**仅有唯一奇点 `[0:0:1]`**；结合 `(13,11)` 加权初形 $s^{11} + t^{13}$（$\gcd(11,13) = 1$，不可约；且 $w(s^{18})=234>143,\; w(t^{18})=198>143$）与 Bézout 定理，**$g$ 在全 $\mathbb{P}^2_{\mathbb{C}}$ 不可约**（无 `(4,6)` 除子），且 $\operatorname{ord}_{[0:0:1]}(g) = 11 < 12$（无 `(8,12)` 点）。
   - **结论**：$X : y^2 = x^3 + g$ 全局光滑于 `[0:0:0:1]` 之外，在 `[0:0:0:1]` 为 Newton 非退化 canonical/klt 奇点，且 $\operatorname{lct}(X, \pi^*\Delta) = \frac{1}{1716}$。因此 **$\delta_3(\mathbb{P}^2) \le \frac{1}{1716}$**（较仓库此前全局 $\mathbb{P}^2$ 纪录 `1/564` 严格压低逾三倍）。
2. **`f = 0`、$\deg g \le 18$ 扩展穷举**：
   - 全部 `(p, q)` 尖点乘积 $s^a t^b (s^p - t^q)^m$（$1 \le p < q \le 18,\; m \le 5,\; a, b \le 5,\; \deg \le 18,\; \operatorname{ord}_0 < 12$）中仅 7 例 $\le 1/1200$，**首位仍为 $s^{11} - t^{13}$（`1/1716`）**（次优 `1/1500`、`1/1428`）。
   - 全部 2 顶点 Newton 边（满足 $\min(a_1,a_2) \le 5,\; \min(b_1,b_2) \le 5$，交对角线于 $5.9 \le t_0 < 6$）共 50 条，**首位仍为 `(0,13)-(11,0)`（$t_0 = 143/24$，`1/1716`）**。注：多顶点 Newton 非退化多项式的紧边仍由两顶点决定，故上述扫描覆盖了全部 `(s, t)` 坐标下 Newton 非退化的 `f = 0` 曲线。
   - **仍待闭合的盲区**：非环面多 Puiseux 对曲线与一般 `f ≠ 0` 抵消项（超出了 $f = -3u^2, g = 2u^3 + \epsilon$ 特例）。
   - **更正（见第 11 节对抗自检）**：上述“多顶点仍由两顶点决定，故覆盖全部 `(s, t)` 下 Newton 非退化曲线”仅适用于**固定 `(s, t)` 坐标**，遗漏了曲线坐标变换 $v = s - \varphi(t)$（Paemurru `arXiv:2404.18238v1` 定理 3.10 的弱正则化条件）。引入 $v = s - t^2$ 后 `1/1716` 立即被 **`1/2940`** 打破；引入 $v = s - t^2 - t^3$ 后线性代数进一步给出 **`1/3444`** 局部可行解。

### 10.2 步骤 B：从两篇 2026 论文摘录的可借鉴引理

1. **`arXiv:2611.37923v1` §3.2–§3.3（Seung-Joo Lee，`T ≤ 567` 爆破预算）**：
   - **水平重数望远镜预算（`(3.12)–(3.17)`）**：在 $1/6$-lc 边界且 $12 B_i$ 为整除子的有理纤维化曲面上，每步正水平重数满足 $h_i \ge \frac{1}{12}$ 且 $-K_{Z_{i+1}}\cdot B_{i+1}^{\mathrm{h}} = -K_{Z_i}\cdot B_i^{\mathrm{h}} - h_i$；由 $(1-b)C^2 \ge -2$（$b \le 5/6$）得 $C^2 \ge -12$，两端界为 `≤ 8` 与 `≥ -20`，给出 $\sum h_i \le 28 \implies r_+ \le 336$。
   - **垂直交点差异间隙计数（`(3.18)–(3.19)`）**：两支系数 $b_1, b_2 \le 5/6$ 的 snc 垂直分支交点上的爆破由互素正整数对 $(u, v)$ 标记，系数 $b_{u,v} = 1 - u(1-b_1) - v(1-b_2)$；有效性强制 $u + v \le 6$（仅 **11** 对）。
   - **二次典范丛公式预算（`(3.20)–(3.23)`）**：$\sum_x \mu_x^{\mathrm{sf}} \le 2$ 将高费用纤维（$\mu \ge 3/4$）限为至多 2 条，收紧至 $r \le 336 + 66|X_2| + 115|X_3| \le 566$（$T \le 567$）。
   - *对命题 4 的用途*：该「$1/6$ 差异间隙 + 全局度数预算」机制正好可迁移到 $\mathbb{P}^2$ 上 `12 B = 2 div(g)`（$f = 0$ 时）的局部爆破深度估计。
2. **`arXiv:2511.16562v5` §5.2–§5.4（完备模空间塔 $\mathcal{E}_n$）**：
   - **`Theorem 5.8` 与 `Lemma 5.7`**：对曲线基 $C$ 上的极小形式族，经循环基变换 $\tau = \tau'^r$ 消去 $\nu_p = \min_I \overline{\mathrm{val}}_p t_I$ 分母并做加权爆破，得精确纤维阈值 **$\operatorname{lct}(X, X_p) = 1 - \nu_p$**。
   - **`Corollary 5.9–5.10`**：$X$ 在 $X_p$ 附近 lc $\iff \nu_p \le 1$；canonical（$\iff$ klt，因 Gorenstein）$\iff \nu_p < 1$ 且一般纤维 canonical。
   - **`Theorem 5.14`**：显式典范丛公式 $K_{X/C} = \pi^*(\sum_p \nu_p p + j_n^* \mathcal{O}_{E_n}(1))$，将模部分识别为加权射影模空间 $E_n$ 上 $\mathcal{O}_{E_n}(1)$ 的拉回。
   - *对命题 4/5 的边界提示*：该文结论适用于**一维曲线基 $C$**（含一参数退化族 $T$）；将其推广至二维基 $\mathbb{P}^2$ 的余维 2 点正是本仓库命题 4 的独立增量所在。

---

## 11. 对抗性自检（2026-12-22）：打破 `1/1716` 与全蓝图缺陷审计

### 11.1 自纠一：`1/1716` 在全局 $\mathbb{P}^2_{\mathbb{C}}$ 上已被严格打破（`1/2940`，及候选 `1/3444`）

1. **错误根源**：第 10.1 节仅扫描了固定 `(s, t)` 坐标下的 Newton 边。按 Paemurru（`arXiv:2404.18238v1` 定理 3.10 与命题 3.2），从 Newton 多面体读取二维奇点 $\operatorname{lct}$ 必须先做曲线坐标变换 $v = s - \varphi(t)$ 使之弱正则化。取 $v = s - t^2$ 时，18 次多项式 $u^p s^q t^r$（$2p + q + r \le 18$）在 $(v, t)$ 下的主项约束从 $i + j \le 18$ 放宽为 **$4i + j \le 36$**（条件为法向 $a > 2b$）。
2. **手证全球 $\mathbb{P}^2_{\mathbb{C}}$ 模型 $g_{2940}(s, t, u) = t \cdot h(s, t, u)$，$h = (su - t^2)^7 u^3 + s^{17}$（`f = 0`，18 次）**：
   - **全部奇点**：$h_t = -14tu^3(su-t^2)^6 = 0$ 逐支核查（$t = 0$ 得 $s^7(u^{10}+s^{10})=0$，$h_u = 10s^8u^9$ 仅剩 `[0:0:1]`；$u = 0$ 得 $s^{17}=0$ 即 `[0:1:0]`；$su = t^2$ 得 $s^{17}=0$ 即 `[0:0:1]`）。故 $h = 0$ 在全 $\mathbb{P}^2_{\mathbb{C}}$ 仅有两个奇点 `[0:0:1]` 与 `[0:1:0]`。
   - **交点与不可约性**：$t = 0$ 与 $h = 0$ 除 `[0:0:1]` 外交于 10 个互异点 $s_0^{10} = -1$（$u = 1$），该处 $h_s(s_0, 0, 1) = -10 s_0^6 \ne 0$，均为横截节点（`lct = 1`）。在 `[0:0:1]` 处令 $v = s - t^2$，得 $h = v^7 + (v+t^2)^{17} = v^7 + t^{34} + \text{高权项}$（权 `(34, 7)`，`gcd = 1`，解析不可约）；在 `[0:1:0]` 处（$t = 1$），$h = (su-1)^7u^3 + s^{17} = -u^3 + s^{17} + \text{高权项}$（权 `(3, 17)`，`gcd = 1`，解析不可约）。由 Bézout 定理，$h$ 全局不可约，从而 $g_{2940}$ 约化（无 `(4,6)` 除子），且 $\operatorname{ord}_{[0:0:1]}(g_{2940}) = 8 < 12$、$\operatorname{ord}_{[0:1:0]}(g_{2940}) = 3 < 12$（无 `(8,12)` 点）。
   - **精确阈值**：在 `[0:1:0]` 处 $\operatorname{lct} = \frac{1}{3} + \frac{1}{17} = \frac{20}{51} > \frac{1}{6}$；在 `[0:0:1]` 处 $(34, 7)$-初形为 $t(v^7 + t^{34})$（原点外光滑且重数 $1 < \frac{245}{41}$），由 Paemurru 命题 3.2 得 $\operatorname{lct}_{[0:0:1]}(\mathbb{P}^2, \operatorname{div} g_{2940}) = \frac{41}{245} = \frac{1}{6} + \frac{1}{1470}$。因 $f = 0 \implies M_{B'} \equiv 0$，典范丛公式给出全局 klt/canonical CY3 $X_{2940}$ 的精确阈值
     $$\operatorname{lct}(X_{2940}, \pi^*\Delta) = \frac{1}{2}\left(\frac{41}{245} - \frac{1}{6}\right) = \frac{1}{2940} < \frac{1}{1716}.$$
     直接验算四维加权爆破 $(x, y, v, t)$ 权 $(490, 735, 204, 42)$：$w(F) = 1470$，权和 $= 1471$（$A = 1$），$w(\Delta) = 2940$，完全吻合。
3. **候选极值 `1/3444`（$v = s - t^2 - t^3$，未完成全局基点证书）**：
   - 在 $\mathbb{C}[s,t]_{\le 18}$（190 维）中要求 $g(v + t^2 + t^3, t)$ 消除所有 $41i + 7j < 287$ 的单项式共 167 个线性方程。在 $\mathbb{F}_{10^9+7}$、$\mathbb{F}_{10^9+9}$ 与 $\mathbb{F}_{101}$ 上均验证 $\operatorname{rank}(M) = 167$、添加 $(0,41)$ 与 $(7,0)$ 两目标条件后 $\operatorname{rank} = 169$（21 维自由空间），故在 $\mathbb{Q}$ 上必存在实现初形 $v^7 + t^{41}$（$\operatorname{lct} = \frac{48}{287}$，比值 $\frac{1}{3444}$）的 18 次多项式。
   - 限制检查：$s=0, t=0, u=0, s=t+1, s=t^2+t^3$ 上 22 个基多项式的最大公因式在 `[0:0:1]` 外无公共零点，且在 $\mathbb{F}_{101}^2 \setminus \{(0,0)\}$ 与 $u=0$ 上无公共零点。但**尚未**在 $\mathbb{Q}$ 上给出基点轨迹 $\mathrm{Bs}(V) = \{[0:0:1]\}$ 的严格 Gröbner 证书，故目前严格写为：**`1/2940` 已手证全局成立，`1/3444` 仅完成了线性代数可行性及有限域诊断**。

### 11.2 Milnor 界、`f ≠ 0` 排查与非约化盲区

1. **约化 `f = 0` 曲线的 Milnor 数边界**：18 次约化平面曲线任意奇点满足 $\mu_P \le 17^2 = 289$。遍历所有满足 $i_1, j_2 \le 5,\; 6 \le i_2 \le 79,\; 6 \le j_1 \le 149$、Kouchnirenko Milnor 下界 $\le 289$ 且 $\frac{1}{2}(\operatorname{lct} - \frac{1}{6}) \le \frac{1}{1716}$ 的双顶点 Newton 边（共 16 条）后，最小者唯一为 `(0, 41)-(7, 0)`（$\mu = 240$，`1/3444`），其次为 `(0, 35)-(7, 1)`（$\mu = 211$，`1/2940`）等。
   - 双 Puiseux 对不可约曲线（$n_1 \ge 2, n_2 \ge 2$）满足 $\operatorname{lct} = \frac{n_1+m_1}{n_1 m_1 n_2}$，受 $m_1 n_2 \le 18$ 约束，最小间隙仅 `1/420`（`(5,7), n₂=2`）。
2. **`f ≠ 0` 补充排查**：
   - 未移位情形（$\deg f \le 12 \implies \mu_P(f) \le 121$）：$\frac{1}{3}(\operatorname{lct}(f) - \frac{1}{4})$ 最小为 `(0,19)-(5,0)`（`1/1140`）。
   - 移位抵消情形（$f = -3u^2 + \alpha,\; g = 2u^3 - u\alpha + \beta,\; \deg u \le 6$）：$\mu_P(u) \le 25$ 下最小 $\operatorname{lct}(u) - \frac{1}{2}$ 为 `1/48`（`pts = (0,24), (2,1)`，如 $u = t(v^2 + t^{23})$）。由 Bézout 定理，$u$ 与不整除它的 18 次 $\beta$ 相交数 $\le 108 \implies w(\beta) \le 216 \implies \text{比值} \ge 1/360$（类似地 $\beta = 0$ 时 $u \cdot \alpha \le 72 \implies w(\alpha) \le 144 \implies \text{比值} \ge 1/384$）。
3. **尚未闭合的命题 4 盲区**：
   - 未完成非约化 18 次 `f = 0` 曲线的穷举排除证明；
   - 一般 `f ≠ 0` 且 $j$ 非常数（$M_B \ne 0$，在 $\{f^3 = g^2 = 0\}$ 不定locus 爆破后模部分贡献非零）时的完整分析缺失；
   - **最本质缺口**：仍无不依赖黑盒有界性定理（BAB / HMX ACC）的构造性全局下界 $\delta_3(\mathbb{P}^2) > 0$ 证明（`arXiv:2611.37923v1` 的 $T \le 567$ 依赖有理纤维化底簇，不直接适用于 $\mathbb{P}^2$），且尚未推广至其余 9 族光滑 del Pezzo 曲面底簇。

### 11.3 6 命题蓝图的逐条重新审计（对照 `arXiv:2612.25799v1` 原文）

- **命题 1（相对 Mumford 除子与基变换）**：在 $k \sigma + p \pi^*\Delta$（$c = p/k,\; c' = 1/k$）形式下，`3σ = {z = 0} ∩ X` 且 $\sigma$ 落于光滑纤维轨迹，故在固定 $(\pi, \sigma)$ 的 klt 极小子函子 $\mathfrak{F}_{\mathrm{ell}}$ 上是良定义的相对 Cartier/Mumford 除子。
- **命题 2（丰盈性——较第 8 节收紧）**：在 $\mathbb{P}(\mathcal{O}_B \oplus L^{\otimes 2} \oplus L^{\otimes 3})$ 中，$z = 0$ 切出 $3\sigma \sim \mathcal{O}_{\mathbb{P}}(1)|_X$；故 $3(\sigma + c\pi^*\Delta) \sim (\mathcal{O}_{\mathbb{P}}(1) \otimes \pi^*L^{\otimes 36c})|_X$。因 $\pi_*\mathcal{O}_{\mathbb{P}}(1) = \mathcal{O}_B \oplus L^{-2} \oplus L^{-3}$，对所有 $c > \frac{1}{12}$ 令 $\varepsilon = 36c - 3 > 0$，有 $(\pi_*\mathcal{O}_{\mathbb{P}}(1)) \otimes L^{3+\varepsilon} = L^{3+\varepsilon} \oplus L^{1+\varepsilon} \oplus L^{\varepsilon}$（丰盈直和），从而 $\mathcal{O}_{\mathbb{P}}(1) \otimes \pi^*L^{36c}$ 在整个 $\mathbb{P}^2$ 丛上丰盈，限制到 $X$（含任意奇异纤维）亦严格丰盈。*注*：仍需在最终陈述中核对 `Proj(Sym)` 与 Grothendieck 约定符号一致。
- **命题 5（边界完备化——修正第 8 节过度担忧）**：核读原文 §3.11 与 `Corollary 6.20` 后确认，Birkar 本人允许 $\mathfrak{F}$ 为**开子函子**（如 $\mathfrak{E}_F^{\mathrm{jet}}$），经模映射 $\rho$ 取像闭包正规化 $\overline{\rho(M)}^{\mathrm{red}}$ 即可得紧化。故排除 $\Delta \equiv 0$ 与非 klt 退化的开子函子并不违反 §3.1/§3.11 契约。
- **命题 6（去标记化与等变性——真正硬障碍之一）**：原文问题 `(6)` 面向无标记的极化簇 $(X, A)$。在 CY3 上，Mordell–Weil 群平移会保持 $\pi^*\Delta$ 而移动零截面 $\sigma$，且多重椭圆纤维化也破坏唯一性；仅取 $A^{d-1}\cdot \sigma$ 极小截面会在模空间壁处跳跃，破坏 §3.1 基变换相容性。故若无法解决去标记化，路线 A 严格只能算“带标记椭圆子函子上的规则”，不可宣称为无降格的全 CY3 解。
- **额外遗留问题（§3.7 准有限性）**：对 $f = 0$，除子 $\Delta = 27 g^2$ 决定 $g$ 至多差符号（同构）；对一般 $f \ne 0$，从单条判别式曲线 $\Delta = 4f^3 + 27g^2$ 能否至多有限个等价类恢复 $(f, g)$ 尚未核验。

---

## 12. 项 1、2、3 完整核验结论（2026-12-22，纯自然语言 + 计算机辅助代数校验）

> 按用户指示：**未关闭 PR #18**，**未修改任何 `.lean` 代码**，**暂未推送 GitHub**。

### 12.1 项 1：`g_{3444}` 的 $\mathbb{Z}/\mathbb{C}$ 严格光滑性证书与非约化 `f = 0` 排查

1. **显式整系数多项式 $g_{3444} \in \mathbb{Z}[s, t, u]_{18}$**：
   - 保存于 [docs/g3444_certified.json](g3444_certified.json)：**114** 个非零整系数的本原 18 次多项式（`gcd = 1`，`max|coeff| = 3350808657`，10 位十进制数字）。
   - 精确大整数验算：`g_{3444}(v + t² + t³, t)` 对全部 $41i + 7j < 287$ 的单项式系数**严格为 `0`**；权重 `287` 上仅存 $32 v^7 + 32 t^{41}$。故 `[0:0:1]` 处重数 $7 < 12$、$\mu_{[0:0:1]} = 6\times 40 = 240$、解析不可约（$\gcd(7,41)=1$），且由 Paemurru 命题 3.2 得 $\operatorname{lct}_{[0:0:1]}(\mathbb{P}^2, \operatorname{div} g_{3444}) = \frac{48}{287}$。
   - **整系数结式约化光滑性证明（不用 Bertini，覆盖整个 $\mathbb{P}^2_{\mathbb{C}} \setminus \{[0:0:1]\}$）**：
     - 核得 $C_{18,0} = 32$、$C_{17,1} = 0$（事实上所有 $j > 0$ 的项均满足 $i \le 12$）、$C_{0,18} = 661343$、$g_{3444}(s, 0)$ 最低项为 $32 s^7$（最高项 $32 s^{18}$）。故 $\mathrm{lc}_s(g) = 32$、$\mathrm{lc}_s(g_s) = 576$ 均为与 $t$ 无关的常数，对三个素数 $p \in \{10^9+7,\, 10^9+9,\, 10^9+21\}$ 均不整除。
     - **无穷远线 $u = 0$**：$C_{18,0} = 32,\; C_{0,18} = 661343 \not\equiv 0 \pmod p$，且三个素数下均有 $\deg\gcd(g_{18}(s,1), g_{18}'(s,1)) = 0$，无奇点。
     - **直线 $t = 0, u = 1$**：记 $h_0(s) = g(s,0)/s^7$；三个素数下均有 $\mathrm{lc}(h_0) = 32,\; h_0(0) = 32 \not\equiv 0 \pmod p$ 且 $\deg\gcd(h_0, h_0') = 0$，故 $s = 0$ 为 $\mathbb{C}$ 上唯一公共根。
     - **开集 $t \ne 0, u = 1$**：在 $N = 320 > 306$ 个点插值 $R_1(t) = \mathrm{Res}_s(g, g_s)$ 与 $R_2(t) = \mathrm{Res}_s(g, g_t)$（加权次数上界严格为 $18 \times 17 = 306$）。三个素数下均得：
       $$\deg R_1 = 306,\;\operatorname{ord}_t R_1 = 246;\quad \deg R_2 = 306,\;\operatorname{ord}_t R_2 = 253;\quad \deg\gcd(R_1/t^{246},\, R_2/t^{253}) = 0,$$
       且精确满足 $\mathrm{lc}(R_2) \equiv 32\,\mathrm{Res}_s(g_{18}, \partial_t g_{18}) \pmod p$。三组 $\mathrm{Res}_t(R_1', R_2') \bmod p$ 分别为 `615065386`（$10^9+7$）、`388359527`（$10^9+9$）、`649637382`（$10^9+21$），均非零；同时 $R_1'$ 的首项与常数项、$R_2$ 的首项均不被三素数整除。结合局部 Puiseux 参数化知 $\mathbb{Z}$ 上精确有 $R_1 = t^{246} R_1'$、$R_2 = t^{253} R_2'$，由 Gauss 引理（Lean 端见 `int_poly_resultant_ne_zero_of_mod_p`）得 $\mathrm{Res}_t(R_1', R_2') \ne 0$（在 $\mathbb{Z}$ 与 $\mathbb{C}$ 上均成立）。
     - 由 Bézout 定理与 `[0:0:1]` 解析不可约，$g_{3444}$ 全局不可约（无 `(4,6)` 除子、无 `(8,12)` 点），从而 $X_{3444}$ 全局 klt/canonical 且精确满足 $\operatorname{lct}(X_{3444}, \pi^*\Delta) = \frac{1}{2}\left(\frac{48}{287} - \frac{1}{6}\right) = \frac{1}{3444}$。
2. **非约化 `f = 0` 18 次曲线排查**（$g = \prod C_r^{m_r},\; 1 \le m_r \le 5,\; \sum m_r d_r = 18$）：
   - **情形 A（$C_1$ 光滑，$m_1 \in \{2,3,4,5\}$）**：由 $(C_1 \cdot H)_P \le d_1(18 - m_1 d_1)$ 遍历全部 $(m_1, j_1)-(i_2, j_2)$ 边，最小值仅 `1/2436`（`(2,29)-(7,0)`，严格 $> 1/3444$）。另核对 $B_1^2 B_2^2 H$ 情形（`m₁ = 4, j₁ ≤ 40`）无 $\le 1/1716$ 的边。
   - **情形 B（$C_1$ 奇异不可约，$m_1 \in \{2,3,4,5\}$，允许 $H = C_1^k Q + R$）**：
     - $m_1 = 5$ 强制 $\operatorname{lct}(C_1) > 5/6$，不可实现（非 klt）；
     - 1-Puiseux 对（含 $A_{q-1}$ 两支）与 2-Puiseux 对（同时检验 $E_1$ 与 $E_2$）在 $2\delta(C_1) \le (d_1-1)(d_1-2)$ 与保守上界 $w(H) \le k w(C_1) + d_1(h - k d_1)$ 下均满足 $\text{比值} \ge 1/1356$；
     - $\ge 3$-Puiseux 对不可约曲线有 $n_1 n_2 n_3 \ge 8$ 且 $\operatorname{lct}(C_1) \le \frac{5}{24} < \frac{1}{3}$，故对任意 $m_1 \ge 2$ 均为非 klt。
   - **遗留说明**：情形 B 中 $\ge 3$ 个混合解析分支（例如尖点+光滑分支，$m_1 = 2, d_1 \in \{6,7,8\}$）仅用 $(r, q)$ 近似估算，未做完全有限枚举；但其一致正下界仍由第 12.2 节的构造性定理无条件兜底。

### 12.2 项 2：`f ≠ 0`（含 $M_B \ne 0$）、约化 `f = 0` 锐界证明与无 BAB 构造性下界

1. **约化 `f = 0` 的无 BAB 锐界定理：$\operatorname{lct}(X, \pi^*\Delta) \ge \frac{1}{3444}$**：
   - 在二维光滑曲面 $\mathbb{P}^2$ 上，由 Kawakita/Kollár（`arXiv:2105.11945` 定理 1.1）与 Paemurru 定理 3.10，$\operatorname{lct}_P(\mathbb{P}^2, D)$ 总由某个局部解析坐标 $(v, t)$ 下的**单次** $(a, b)$ 加权爆破 $F$（$a \ge b \ge 1$ 互素）达到。
   - 将 $a/b$ 展为连分数 $[q_1; q_2, \dots, q_r]$，对应的普通爆破重数 $m_1 \ge \dots \ge m_s \ge 1$ 与欧氏方砖边长 $e_k$ 满足精确恒等式：
     $$A_{\mathbb{P}^2}(F) = a + b = 1 + \sum_{k=1}^s e_k, \qquad N = \operatorname{ord}_F(D) = \sum_{k=1}^s e_k m_k, \qquad \sum_{k=1}^s e_k^2 = ab,$$
     且满足：① $m_1 \le 11$（排除 `(8,12)` 非 klt 点）；② $2\delta_P(D) = \sum m_k(m_k-1) \le d^2 - 3d + 2R \le 18\times 17 = 306$；③ 邻近不等式（每个游程末端 $M_j[-1] \ge \sum M_{j+1} + M_{j+2}[0]$）；④ $6(a+b) - N \ge 1$。
   - 对于第一游程含 $m \le 5$ 的情形，设 $P = b\sum_{M_1, m\ge 7}(m-6) \le 13b$、$X = \sum_{m\le 5} e_k(6-m)$、$Q = b\sum_{M_1, m\ge 6} m \le 73b$。利用 $m \le 5(6-m)$（$1\le m\le 5$）得 $N \le Q + 5X \le 138b + 5(X-P)$ 与 $\mathrm{diff} = 6 + (X-P)$；故只要 $X - P \ge b$，必有 $N/\mathrm{diff} < 5 + 138 = 143 < 287$。因此只需在 $\sum_{M_1,m\le 5}(6-m) \le \sum_{M_1,m\ge 7}(m-6)$ 内有限枚举。
   - **穷举结果**（1.39 秒，162,392 节点）：在全部满足 ①–④ 的序列中，$N/(6(a+b)-N)$ 的全局最大值严格为 **`287`**（唯一取得者 $(a, b) = (41, 7),\; N = 287,\; \mathrm{diff} = 1$，游程 `[[7,7,7,7,7],[6],[1,1,1,1,1,1]]`）。结合第 12.1 节的 $g_{3444}$，**约化 `f = 0` 族的精确锐阈值为 $\frac{1}{3444}$**（不依赖任何 BAB / HMX 有界性定理）。
2. **一般 `f ≠ 0`（含 $M_B \ne 0$，即 $j = [4f^3:\Delta]$ 不定轨迹爆破）的精确差异公式**：
   - 令 $\mathcal{J} = (f^3, g^2) = (4f^3, \Delta) \subset \mathcal{O}_B$（特征 0 下为 $j$ 的基理想）。对 $B$ 上任意除子赋值 $v$，记 $d_v = v(\mathcal{J}) = \min(3v(f), 2v(g))$，$v_\Delta = v(\Delta) \ge d_v$。
   - 无论是否发生 $4f_v^3 + 27g_v^2 = 0$ 抵消（抵消时取 $h_v = -\frac{3g_v}{2f_v} \in \mathrm{Frac}(\mathrm{gr}_v\mathcal{O}_B)$ 平移 $x \mapsto x + h$，无需开方），提升到 $X$ 的赋值均给出 $A_X(\tilde{v}) = A_B(v) - \frac{d_v}{12}$（`I_n^*` 即 $d_v \equiv 6 \pmod{12}$ 且 $v_\Delta > d_v$ 时，分母 2 的指标 2 覆盖给出 $A_X = 2A_B(v) - \frac{d_v}{6}$ 与 $v(\Delta)$ 加倍，比值不变）。特别地：
     - $X$ 为 klt $\implies (B, \mathcal{J}^{1/12})$ 为 klt；
     - 因 $\min(3a, 2b) \not\equiv 1,5,7,11 \pmod{12}$，恒有 $12 A_B(v) - d_v \ge 2$，即 **$A_X(v) \ge \frac{1}{6}$**（全 $f, g$ 普适！）。
   - 无抵消时（$v_\Delta = d_v$）：比值化为 $\frac{1}{3}(\operatorname{lct}(f)-\frac{1}{4})$（`deg f ≤ 12` 下最小 `1/1140`）或 $\frac{1}{2}(\operatorname{lct}(g)-\frac{1}{6})$（`1/3444`）。
   - 有抵消时（$M_B \ne 0$，仅发生在 `I_n` 即 $12\mid d_v$ 或 `I_n^*` 即 $d_v\equiv 6\pmod{12}$）：在 $D_{\mathrm{tot}} = \operatorname{div}(f\cdot g\cdot \Delta)$ 的极小对数消解 $\mu : B' \to B$ 上，任何交点 $E_1 \cap E_2$ 因 $\Delta_0$ 为单位，仅允许“同为 `I_n`/`I_n^*`”（由恒等式 $x'' = x' - h'$ 化为 $y'^2 = x'''^3 + u x_1^{\varepsilon_1} x_2^{\varepsilon_2} x'''^2 + u' x_1^{\delta_1-2\varepsilon_1} x_2^{\delta_2-2\varepsilon_2}$，Newton 非退化）或“同一主项严格主导”（`d_E = p d_1 + q d_2`，无抵消），从而 $\operatorname{lct}(X, \pi^*\Delta)$ 在 $\mu^* D_{\mathrm{tot}}$ 的分量上取到最小值。
   - **全族（含 $f \ne 0, M_B \ne 0$ 与非约化）的无 BAB 构造性正下界**：
     - 对任意约化平面曲线 $D_{\mathrm{red}}$（次数 $d$），消解奇点至多 $\delta \le \frac{1}{2}d(d-1)$ 次爆破，此后每次爆破满足 $C_{\mathrm{new}}\cdot E_{\mathrm{new}} = C'\cdot E' + m_k(1-m_E) \le C'\cdot E' + m_k$，故化为 snc 的总爆破数 $S_{\mathrm{log}} \le \sum (1+m_k) \le 3\delta \le \frac{3}{2}d(d-1)$。
     - 每次爆破中心至多落在 2 条旧例外除子上，故强归纳得 $v_k(\Delta) \le m_{\max}(F_{k+2} - 1)$。
     - 在 $\mathbb{P}^2$ 上：$d \le 12+18+36 = 66 \implies S_{\mathrm{log}} \le 6435$，$m_{\max}(\Delta) \le 36$，连同 $A_X(E_k) \ge \frac{1}{6}$ 得：
       $$\delta_3(\mathbb{P}^2) \ge \frac{1}{216\,(F_{6437} - 1)} \approx 10^{-1347.24} > 0$$
       （对 `f = 0` 全部含非约化曲线，有 $d \le 18 \implies S_{\mathrm{log}} \le 459$，给出 $\delta_3^{f=0}(\mathbb{P}^2) \ge \frac{1}{216(F_{461}-1)}$）。
     - 在全部 10 族光滑 del Pezzo 曲面 $B$（$K_B^2 \in \{1..9\}$）上：$D_{\mathrm{tot}} \in |-22 K_B|$，由 Hodge 指标定理得 $2\delta(D_{\mathrm{red}}) \le 484 K_B^2 + 44 K_B^2 - 1 = 528 K_B^2 - 1 \le 4751 \implies S_{\mathrm{log}} \le 7126$，且由非常丰盈线性系（$|-K_B|$ 对 $d\ge 3$、$|-2K_B|$ 对 $d=2$、$|-3K_B|$ 对 $d=1$）得 $m_{\max}(\Delta) \le 96$，故 $\delta_3(B) > 0$ 对全 10 族均无 BAB 构造性成立。
     - *坦诚差距*：构造性下界 $10^{-1347}$ 与已知实测上界 $1/3444$ 之间仍有极大数值鸿沟；一般 $f \ne 0$（`I_n`/`I_n^*`）能否打破 $1/3444$ 尚未被完全排除。

### 12.3 项 3：命题 6（去标记化）突破与路线 C（Fourier–Mukai）对照

1. **路线 A 在纯极化子函子 $\mathfrak{F}_{\mathrm{ell}, b}$ 上实现无标记唯一重构（含任意 `rk MW ≤ 28` 与多重椭圆纤维化）**：
   - 取整数 $b \ge 3$（对 $B = \mathbb{P}^2$ 甚至 $b \ge 2$ 即可），仅输入**纯极化** CY3 对 $(X, A)$（不附加 $(\pi, \sigma)$ 标记），限定极化形如 $A \sim \sigma + b\pi^*(-K_B)$（例如 $b = 3$ 时 $A^3 = 171$ on $\mathbb{P}^2$，且 $D_{1/4} = \sigma + \frac{1}{4}\pi^*\Delta \sim_{\mathbb{Q}} A$！）。
   - **唯一性证明（3 行）**：因 $D_{1/12} = \sigma + \frac{1}{12}\pi^*\Delta \sim_{\mathbb{Q}} \sigma + \pi^*(-K_B)$ nef（第 11.3 节命题 2），故 $A = D_{1/12} + (b - 1)\pi^*(-K_B)$。若存在另一极小 Weierstrass 纤维化 $(\pi', \sigma')$ 亦满足 $A \sim_{\mathbb{Q}} \sigma' + b\pi'^*(-K_B)$，则其一般纤维 $F'$ 满足 $1 = A\cdot F' \ge (b-1)\bigl((-K_B)\cdot \pi_*(F')\bigr)$；因 $b - 1 \ge 2 > 1$（$\mathbb{P}^2$ 上 $3(b-1)\ge 3 > 1$），强制 $(-K_B)\cdot \pi_*(F') = 0$，即 $\pi$ 将 $F'$ 缩为一点。由刚性引理得 $\pi = \alpha \circ \pi'$（$\alpha : B' \xrightarrow{\sim} B$），故 $\sigma' \sim_{\mathbb{Q}} \sigma$。再由 $N_{\sigma/X} = \omega_B$（$-K_B$ 丰盈）与正合列 $0\to\mathcal{O}_X((m-1)\sigma)\to\mathcal{O}_X(m\sigma)\to\mathcal{O}_B(mK_B)\to 0$ 归纳得 $h^0(X, \mathcal{O}_X(m\sigma)) = 1$（$\forall m \ge 1$），故 **$\sigma' = \sigma$** 严格唯一！
   - **等变性**：任何极化同构 $\varphi : (X_1, A_1) \xrightarrow{\sim} (X_2, A_2)$ 自动将 $(\pi_1, \sigma_1, \Delta_1)$ 推至 $(\pi_2, \sigma_2, \Delta_2)$，从而 $\varphi^* D_c(X_2, A_2) = D_c(X_1, A_1)$；Mordell–Weil 平移 $T_P$ 改变极化 $A \mapsto T_P^* A$，反而保持规则严格等变。
   - **诚实边界**：该证明不适用于任意非 $(1, b)$ 型极化（例如 $A = \sigma_0 + \sigma_P + 10 H_B$，因 $h^0(\sigma_0 + \sigma_P)$ 可能 $\ge 2$），也不适用于非椭圆 CY3（如五次三维簇）；此外仍需将单点唯一性推广到任意（含非约化）基概形 $S$ 上的族，并核验一般 $f \ne 0$ 情形 §3.7 准有限性（从 $\Delta = 4f^3 + 27g^2$ 能否至多有限恢复 $(f, g)$）。
2. **与路线 C（纯 $(X, A)$ 上典范 Fourier–Mukai 核）对照结论**：
   - 在一般非椭圆 CY3 上，对角厚化核 $\mathcal{O}_{X\times X}/\mathcal{I}_\Delta^{m+1}$ 的 FM 变换退化为 Birkar §5 的射流丛 $P_X^m(A)$；$\mathcal{I}_\Delta/\mathcal{I}_\Delta^2 \cong \Delta_*\Omega_X^1$ 及球扭曲 $\mathrm{ST}_{\mathcal{O}_X}(\mathcal{O}_X(A))$ 均退化为 Birkar §6.30 的评估丛 $M_A$（直接撞车）。真正不对角且非退化的 FM 核在一般 CY3 上高度依赖 Bridgeland 稳定性条件存在性（BMT 猜想对一般五次簇仍开放）。
   - 在椭圆 CY3 上，相对 Poincaré 核 $\mathcal{P}$ on $X \times_B X$ 的退化轨迹本质仍回归判别式 $\pi^*\Delta$（即路线 A 的导出范畴表述）。
   - **阶段性决策建议**：维持**路线 A（纯极化子函子 $\mathfrak{F}_{\mathrm{ell}, b}$，$b = 3, c = 1/4$ 或一般 $c > 1/12$）为主线**，路线 C 仅作远期对照储备；下一步需优先补完「族上基概形 $S$ 的相对化 + 一般 $f \ne 0$ 的 §3.7 准有限性」，随后即可视用户确认进入 Lean 4 形式化规划。



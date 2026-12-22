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
4. **待确认旧 PR**：PR #18（`agent/flex-universal`，`d = 1` 冻结线）是否关闭。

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



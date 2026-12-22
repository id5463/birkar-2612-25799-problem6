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

## 5. 下一步可执行项

1. **核查并借鉴 `saasom/effective-rational-szpiro`**：读其 `SzpiroTamagawa/Solution.lean` 与 `SzpiroKO/Content.lean`，评估其绕开 Kodaira 分类控制局部指标的手法能否平移至二维基环 $\mathbb{C}[[s, t]]$ 上的判别式与 `lct` 下界。
2. **形式化补全 `Y_q` / `Z_{7,41}` 与约化判别式 Corollary**（仅在确定值得入仓后，按蓝图→Lean 骨架→CI 门禁流程推进）。
3. **并行对照 `smithian/atg` 与 `kimihiro64/hodge-tensor`**，以及在等 *Three tests* PDF 期间评估路线 C（纯 $(X, A)$ 上的典范 Fourier–Mukai 核）。
4. **待确认旧 PR**：PR #18（`agent/flex-universal`，`d = 1` 冻结线）是否关闭。

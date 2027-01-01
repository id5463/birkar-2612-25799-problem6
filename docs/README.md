# `docs/` 索引（index）

> 本目录全部是 `.md` / `.json` / `.txt` —— **不含一行 Lean，不参与 `gate.sh`**（门禁只扫描 `BirkarProblem6/**/*.lean` 与根 `BirkarProblem6.lean`）。
> 增删本目录的任何文件**不改变**门禁数字（`main` = `a0e437c4`：**478** Lean files / **3412** audited declarations，其中 **119** axiom-free、**3293** standard；CI run `53022355049`）。**2027-01 vendor trim（#129）后**：**453** tracked `.lean` = gate 扫描 **452** + `Audit.lean`（不扫），`OK: Audited 3376 declarations (119 axiom-free, 3257 standard)`。

| 文件 | 内容 |
|---|---|
| `NOVELTY.md` | **为什么是新的**：主结果表（N1–N14）逐条给精确陈述 + Lean 锚点 + 先验技术 + 缺席证据 + 可证伪检查 + 诚实保留；另含「不是新的」（先验、移植/引用代码、重述 vs 新证、外部输入 G/A） |
| `EVIDENCE.md` | **为什么是正确的**：门禁协议（`gate.sh` 三步 + 计数一致性）、逐条结果的 Lean 声明与审计行、10 项独立交叉核对、未验证/不算验证清单、已知更正、裁判 N 分钟核对配方 |
| `FutureWork.md` | 优先级 backlog（Tier 1 → Tier 4）与**逐项状态**、PR 号、模块名、门禁快照历史。**账本本体** |
| `FTheoryEllipticRuleAndLctAudit.md` | 判别式几何的 lct 审计：十类 Kodaira 阈值、$1/(72m+60)$、$1/3444$ 与 §12 的枚举记录、$g_{3444}$ 的系数来源 |
| `NaturalLanguageProofs_CB_Leray_MathQ1Q3.md` | 自然语言证明：$C(B)$ 的 Néron–Lang 边界、`R¹π_*` / Leray 两列、Math Q1–Q3 |
| `g3444_certified.json` | $g_{3444}\in\mathbb Z[s,t,u]_{18}$ 的系数表（2,237 B，116 条键 `"P,Q"`；含 `"7,0": 32`、`"18,0": 32`） |
| `tier4-proofs/` | **Tier-4 自然语言证明档案**（**非 Lean、不参与门禁**）：`README.md` 索引 + `00-conditional-proofs.md`（7 项封存项的条件证明汇编、附录 A 的 14 条去重假设、附录 C 的口径更正）+ `01`–`07` 逐项单篇报告。诚实边界见其 `README.md` §5；**该目录的增删不改变门禁数字** |
| `archive/LogPairsAglibDraft.lean.txt` | 归档的 WIP 草稿（`.txt`，不参与门禁） |

* 证据等级标签（`tier4-proofs/` 与 `NOVELTY.md` / `EVIDENCE.md` 共用）：`[R]` 仓库已证（必给 `文件:声明名`）· `[D]` 本稿推导 · `[H]` 假设 / 未形式化的经典定理 · `[G]` 缺口；结论强度刻度 **C3 → C0** 见 `tier4-proofs/README.md` §3。
* 论文仓 `id5463/birkar-problem6-paper` 的 `tier4-proofs/` 是本目录 `tier4-proofs/`（以及 `NOVELTY.md`、`EVIDENCE.md`）的镜像。

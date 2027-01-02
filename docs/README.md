# `docs/` 索引（index）

> **⚠️ 唯一事实源（Single Source of Truth）**
> 本目录中的手写 Markdown 文档（`HANDOFF.md`、`LEVEL3-AGENDA.md`、`PROPOSITIONS.md`、`NOVELTY.md`、`EVIDENCE.md`、`FutureWork.md`）跨多轮提交手工维护，**包含已过期的文件数、声明数、PR 号和状态快照**。
> 请**不要**以手写文档里的数字或状态作为当前事实依据：
> - **文件结构、模块导入图、`Props/` 覆盖、`Vendor/OAI` 实际可达性、禁用词扫描**：以自动生成的 [`FILE_MAP.md`](FILE_MAP.md)（由 `python3 scripts/repo_audit.py --write` 生成，可用 `--check` 校验）为准。
> - **定理陈述与证明状态**：以 `BirkarProblem6/**/*.lean` 源码与 [`../Audit.lean`](../Audit.lean) 为准。
> - **构建与公理审计结果**：以 GitHub Actions `Lean Action CI` 最新运行输出为准。

## 当前有效索引

| 文件 | 角色 | 可靠性 |
| --- | --- | --- |
| [`FILE_MAP.md`](FILE_MAP.md) | 由 [`../scripts/repo_audit.py`](../scripts/repo_audit.py) 自动生成的全仓文件图、目录统计、`Props/` 覆盖、`Vendor/OAI` 可达性与卫生检查 | **自动生成 / 实时可靠** |
| [`g3444_certified.json`](g3444_certified.json) | $g_{3444} \in \mathbb{Z}[s,t,u]_{18}$ 的系数数据 | 数据文件 |

## 历史手写文档（保留原路径以兼容 Lean docstring 引用；阅读时请对照源码）

| 文件 | 说明 |
| --- | --- |
| [`HANDOFF.md`](HANDOFF.md) | 历史交接文档（快照停在 PR #129 附近） |
| [`LEVEL3-AGENDA.md`](LEVEL3-AGENDA.md) | 历史月度路线图（部分条目已被后续 PR 实现） |
| [`PROPOSITIONS.md`](PROPOSITIONS.md) | 历史 P 编号命题账本（手工计数，可能滞后于 `main`） |
| [`NOVELTY.md`](NOVELTY.md) | 历史 N 编号新颖性记录（含先验与检索记录） |
| [`EVIDENCE.md`](EVIDENCE.md) | 历史审计与核对笔记 |
| [`FutureWork.md`](FutureWork.md) | 历史任务 backlog（从 PR #78 起累计，191 KB） |
| [`FTheoryEllipticRuleAndLctAudit.md`](FTheoryEllipticRuleAndLctAudit.md) | 判别式几何与 lct / `g_3444` 历史审计笔记（多处 Lean docstring 引用） |
| [`NaturalLanguageProofs_CB_Leray_MathQ1Q3.md`](NaturalLanguageProofs_CB_Leray_MathQ1Q3.md) | 自然语言证明笔记（多处 Lean docstring 引用） |
| [`tier4-proofs/`](tier4-proofs/README.md) | Tier-4 自然语言条件证明档案（`00`–`13` + `README.md`，非 Lean、不参与 `gate.sh`） |
| [`archive/LogPairsAglibDraft.lean.txt`](archive/LogPairsAglibDraft.lean.txt) | 归档 WIP 草稿（`.txt`，不参与 `gate.sh`） |

## 本地结构审计命令

```bash
python3 scripts/repo_audit.py --write   # 重新生成 docs/FILE_MAP.md
python3 scripts/repo_audit.py --check   # 校验文件图新鲜度与结构不变量
```

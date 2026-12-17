# 复核争点的增量验证实验

[English](en/incremental-review.md)

预览换版后，哪些 T01 绑定检查需要重跑？[本地脚本](../scripts/incremental_review.py) 从 [#2152](https://github.com/lean-cn-law/lean-cn-law/pull/2152) 的固定提交 [A](https://github.com/lean-cn-law/lean-cn-law/commit/37a0b0fc8474f34ba190597d4d515896e869300d) 和 [B](https://github.com/lean-cn-law/lean-cn-law/commit/05c888abf3743147b77de3fc362370a211982dee) 读取两份 Git 数据，逐份核对 SHA-256 后再解析。脚本只运行当前检出的校验器。已有两份提交时可跳过第一行。

```sh
git fetch --no-tags https://github.com/lean-cn-law/lean-cn-law.git refs/pull/2152/head
python scripts/incremental_review.py --audit A B A
python -m unittest scripts.tests.test_incremental_review
```

## 从空缓存开始

| 版本 | 争点 | 新增 | 变更 | 移出 | 执行 | 复用 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| A | 193 | 193 | 0 | 0 | 193 | 0 |
| B | 273 | 80 | 137 | 0 | 217 | 56 |
| A | 193 | 0 | 137 | 80 | 0 | 193 |

两份预览的 sourceRef 相同，旧的 193 个争点键也都保留。但原有 28 道题中有 16 道换版，137 个绑定因此失效。另 12 道题对应 56 次命中。回到 A 时，80 个争点移出当前集合，连同相对 B 发生变化的 137 个争点在内，全部 193 个争点都能找到原版结果。

逐版全跑需调用 `review_points.validate` 659 次，调度器实际调用 410 次。可选的 `--audit` 另做 659 次全量校验，逐条比对输出。以上只计调用次数。每次仍会完整预检，不能据此推断总耗时或 Lean 验证提速。

## 核对与复跑

- 加 `--details` 可逐版查看 JSON，每个争点记录题号、争点号、T01 原生键、输入和结果摘要及首次运行时的预览哈希，另列移出项。变更相对本次调用的上一个版本计算，复用则查找全部缓存历史。
- 默认使用内存缓存。跨进程复用可用 `--cache replay.sqlite` 指向仓库外的可信本地路径。每版成功后单独提交事务。校验和可发现意外损坏，无法证明外来缓存可信。
- 每次查缓存前都检查演示标记、语料版本、题目、锚点和争点键。任务摘要覆盖完整题包、清单、争点身份、Python 版本和校验器源码。同题其他争点变化也可能触发整题重跑。预览哈希单独用于溯源，避免无关改动导致全量失效。
- 探针使用判断为 `unknown` 的合成模型记录。缓存只保存结构校验摘要，不授予人工批准、不导入意见，也不衡量未建立关联的法律依赖覆盖率。证据边界见 [#2148](https://github.com/lean-cn-law/lean-cn-law/pull/2148) 的提案。

## TaskSpec 与真实 Lean 验证

[验证器](../scripts/incremental_lean.py) 先按 [TaskSpec 草案](leanlawbench.md) 校验完整的 6 题 holdout，再对冻结轨迹中的有界提案调用原有 `Task.judge`。未命中时，Lean 先搜索反例，再证明全称命题或具体反例，并核对公理白名单。命中时，程序检查本地回执的校验和，并逐字比对规范化的原始裁决，包括证明文本和反例值。失配会中止该批并回滚，失败批次不纳入统计。

在已安装仓库依赖的可信 Git 检出中运行以下 Bash 命令。使用空的本地输出目录，保存逐条对照记录。

```sh
mkdir -p .cache/lean-replay
python scripts/leanlawbench_tasks.py export holdout > .cache/lean-replay/tasks.json
python scripts/benchmark_lean_replay.py .cache/lean-replay/tasks.json --repeats 3 > .cache/lean-replay/pairs.jsonl
python scripts/benchmark_lean_replay.py --summarize .cache/lean-replay/pairs.jsonl
```

单独运行 `python scripts/incremental_lean.py .cache/lean-replay/tasks.json coder-1.5b` 会全量验证。加 `--cache .cache/lean-replay/local.sqlite` 可跨进程复用。两类实验共用 [SQLite 回执逻辑](../scripts/replay_cache.py)，各用独立的摘要域。每题的缓存键包含完整题面、有界提案、工具链版本、核验程序、协议、模块依赖摘要和 Lake 配置。模型名和轮次保留作溯源。

[配对实验](../scripts/benchmark_lean_replay.py) 每轮清空证据缓存，按 coder-1.5b、general-0.5b、midpoint、coder-1.5b 顺序运行。每步交替安排无缓存和增量两个独立子进程的先后。计时从启动验证进程到接收完整输出并退出，包含任务绑定、环境检查、Lake 依赖检查、SQLite 读写和实际 Lean 调用。Lake 构建与操作系统页缓存保持可用。计时不含模型推理、提示重建或父进程汇总。完整 Agent 评测仍由原执行器负责。

命中率以全部提案为分母。错误复用率以命中提案为分母，分子是与本次无缓存 Lean 结果不一致的命中数，零命中记为 `null`。汇总同时报告每轮总时长的中位数和每轮配对节省比例的中位数。首次三组与重复回放分列。

### 原始基线（回放协议 v1，整树失效）

| 阶段 | 全量中位秒数 | 增量中位秒数 | 命中 / 提案 | 错误 / 命中 |
| --- | ---: | ---: | ---: | ---: |
| coder-1.5b | 11.958 | 11.767 | 0/45 | — |
| general-0.5b | 11.035 | 2.148 | 33/42 | 0/33 |
| midpoint | 11.724 | 5.192 | 21/45 | 0/21 |
| coder-1.5b (repeat) | 11.895 | 0.303 | 45/45 | 0/45 |

本地 WSL、Python 3.12.3、Lean 4.36.0，三轮配对。首次三组的总耗时中位数从 34.717 秒降到 18.998 秒，命中 54/132。计入最后一次重放后为 46.612 秒和 19.299 秒。99 次命中覆盖 15 个不同的缓存键，包含 54 次证明与 45 次反例，未观察到错误复用。重复试验并非独立新题，不能推出未知任务的错误率为零。

## 按模块导入关系失效

[依赖图工具](../scripts/lean_replay_graph.py) 用固定的 Lean 4.36.0 `--deps-json --stdin` 批量读取仓库跟踪的 CnLaw 模块。每个任务以题面模块为根。节点摘要覆盖模块名、源码、直接导入和各项目子节点的递归摘要。Init、Std、Lean 由可信工具链统一绑定。共用模块只计算一次。未解析的项目模块、循环、导入解析失败或不支持的外部包会中止运行。查缓存前仍用 `lake --rehash build` 构建直接项目导入。

`lean-proposal-replay/2` 按题绑定根摘要，提交号和完整图只作溯源。无关模块的改动可以沿用原结果。协议和 TaskSpec 的冻结检查继续生效，题面或协议漂移会拒绝执行。运行器与 Lake 配置属于全局输入，变更会使全部旧键失效。仅在可信、固定的工具链和干净检出中使用。适用范围限于这六题的 Lean 导入关系，无法据此判断法条解释之间的影响，也没有跟踪任意外部文件读取。

在两个可信检出中用同一版脚本、相同任务清单和同一个本地 SQLite 路径先后运行。每组、每个执行器使用独立的新缓存。以下 Bash 示例假定 `OLD` 和 `NEW` 指向已准备的两个目录，输出写在当前目录。

```sh
python "$OLD/scripts/incremental_lean.py" tasks.json coder-1.5b --cache check.sqlite > before.json
python "$NEW/scripts/incremental_lean.py" tasks.json coder-1.5b --cache check.sqlite > after.json
python "$NEW/scripts/incremental_lean.py" tasks.json coder-1.5b > fresh.json
python "$NEW/scripts/lean_replay_graph.py" before.json after.json
```

比较器在新旧图中分别给出到每个变更模块的最短路径，移除的依赖仍保留旧路径。它只解释本地报告，不能授权复用。核验时用 `benchmark_lean_replay.compare` 将 `fresh.json` 和 `after.json` 解码后的对象逐条对照。

### 真实换版对照

在隔离目录按表中提交检出 CnLaw 源码和 Lake 配置，使用本分支同一套脚本与冻结轨迹。每组都分别运行两个模型和二分法，先在旧版填充，再在新版复用并独立全跑。六个快照各六题，逐题可达的项目导入集合与 Lake 生成的 `*.setup.json` 中的 `importArts` 全部一致。

| 提交 | 失效任务 | 重跑 | 命中 | 错误复用 |
| --- | --- | ---: | ---: | ---: |
| `635c0004 → 991d56a1` | `intakeTimely`, `recoveryClear` | 9 | 35 | 0 |
| `778fd15a → 46558977` | `recoveryClear` | 3 | 41 | 0 |
| `e4124c09 → f22dbdf7` | — | 0 | 44 | 0 |

第一组的 `Basic` 同时被直接和间接导入。第二组的 `LegalModel.Attributes` 等变更仅沿 `LookupProvisionGenerated` 影响一题。第三组的提交改变了 CnLaw 树，六题的导入闭包均未改变。三组是固定历史样本，无法推断其他题目的错误率。

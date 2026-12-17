# LeanLawBench 任务输入与执行记录（讨论稿）

[English](en/leanlawbench.md) · [分工与讨论 #2000](https://github.com/lean-cn-law/lean-cn-law/issues/2000) · [运行时](semantic-agent-runtime.md) · [法源参考集](element-reference.md)

从可信检出根目录执行，使用 Python 3.11+、仓库固定的 Lean 4.36.0 及已构建的依赖。输出存入本地，勿提交生成的 JSON。以下命令使用 UTF-8 重定向。最后一条无需模型，会重新运行 Lean。

```sh
python scripts/leanlawbench_tasks.py export paragraph > paragraph.json
python scripts/leanlawbench_tasks.py check paragraph paragraph.json
python scripts/leanlawbench_tasks.py export mutation > mutation.json
python scripts/leanlawbench_tasks.py check mutation mutation.json
python scripts/leanlawbench_tasks.py export holdout > public.json
python scripts/leanlawbench_agents.py frozen holdout public.json --workers 3 > runs.json
```

## 题面与版本

`taskspec/0.1-draft` 按完整批次交换 JSON 数组。`task_id` 稳定定位一道题，`task_version` 从 1 起。事实、法源版本、验证目标、指定推导链或题目本身的作答限制改变，应升题版。只修链接可放在题外。更换执行器不改题。协议单独固定预算、搜索策略、提示与验证器。首次发布均为 `public_regression`，不作盲测。

| 批次 | 输入与边界 |
| --- | --- |
| paragraph | 从核心样本重建 1,800 款，核对部门、法律、版本、条款位置、原文与精证语料出处。只给出六个字段名，排除初标答案、Lean 预测和规则实现。只验证题面，未判分。 |
| mutation | 从可信源码重建 32 个历史存活变异。固定基准、模块、声明、行、编辑前后内容、指纹与两版摘要。只比较模块内行为。 |
| dev / holdout | 两个开发题和六个已公开的历史留出题。按函数及源码摘要绑定，目标为所有自然数上的阈值等价。 |

所有题的 `law_binding.status` 均为 `unreviewed`。后两类的 `refs` 为空。法条核对不代表已有独立法学双标，模型内的证明也不证明法律适用正确。

单题摘要取 Python `json.dumps` 的排序键、ASCII 转义、无空白分隔符、禁止非有限数的 UTF-8 编码再算 SHA-256。批次摘要对按题号索引的对象同样处理。重复 JSON 键、重复题、未知题、缺题及各字段漂移均拒绝，顺序可变。更新固定摘要前应复核题版与输入差异。

## 同题对齐

将 [#1891](https://github.com/lean-cn-law/lean-cn-law/pull/1891) 的历史组默认 JSON 报告另存为 `search.json`。本工具不依赖其代码。

```sh
python scripts/semantic_survivor_feedback.py > probe.json
python scripts/leanlawbench_tasks.py join probe.json search.json
```

`inputs_only` 只校验输入，单列排除物业对照。保留各自报告的结果和证据行摘要，不执行报告中的代码，不采信其汇总或认证证明。`social-24` 的全称等价与有限搜索未命中可以并存。未附下游证据的 `downstream_ref: null` 不能计作扫描通过。后续由下游执行器另存提交、计划、基线、实际检查和拒绝位置，区分无下游、未完成、已检查未检出和新增拒绝。

## 有界调度与复验

以下示例假定本机回环地址上已有兼容 OpenAI 的服务。也支持 `ollama`。仅显式命令行参数选择端口。不同模型用不同别名，变更权重后用新目录和新别名，别名不证明模型身份。

```sh
python scripts/leanlawbench_tasks.py export dev > dev.json
python scripts/leanlawbench_agents.py run dev dev.json --directory runs --agent openai coder 23861 --agent midpoint midpoint 0
python scripts/leanlawbench_agents.py replay dev dev.json --directory runs --agent openai coder 0 --agent midpoint midpoint 0
```

最多 8 个独立执行器，1–3 路并行，各自独占检查点，单题最多四轮。相同命令可续跑，已预留但无回复的一轮仍计费。结果按指定顺序输出。任务摘要关联逐题记录，协议摘要、首轮和末轮状态、实际轮次、模型耗时、已知用量与未知用量次数分列。耗时和用量来自记录，离线只重建提示、提案裁决和证明。实时运行完成后也会再次离线检查。任何一路失败均不输出完整批次汇总，保留已有检查点。

`frozen` 只接受仓库原有三份公开轨迹，沿用指定的历史协议迁移。执行器读取 Lean 的 JSON 诊断，原始计划与轨迹保持不变。重复执行时可用 `--workers 1` 对照并行结果。测试命令为 `python -m unittest discover -s scripts/tests -p test_leanlawbench.py`。

## 跨执行器兼容性

[JSON Schema](../scripts/leanlawbench.schema.json) 供接入方预检批次或回执的结构。CLI 另核对精确类型、完整成员和源码绑定。解码时先拒绝重复 JSON 键。整数字段使用十进制整数，不接受小数、指数写法或布尔值。

```sh
python scripts/leanlawbench_tasks.py export mutation > mutation.json
python scripts/leanlawbench_tasks.py receipt mutation mutation.json > receipt.json
python scripts/leanlawbench_tasks.py check-receipt mutation receipt.json
python scripts/leanlawbench_tasks.py plan-downstream mutation.json > plan.json
```

独立执行器应从自己解码的输入计算 `task-receipt/0.1-draft`，以上参考命令可生成对照。逐题返回 `task_id`、`task_version` 和完整题面摘要 `task_sha256`。批次另带 `profile` 和按题号索引的对象摘要 `tasks_sha256`。递归排序对象键，保留数组内部顺序，非 ASCII 字符按 UTF-16 码元使用小写四位转义，不做 Unicode 归一化。回执记录顺序可变。回执只核对输入，不能证明实际执行、执行者身份或结论正确。

开发题 `boundary/reviewOnTime` 恢复原始源码绑定后升至第 2 版，请重新导出 dev 并启动新运行。其他三批摘要不变。缺题、重复、题版漂移、交换两题摘要或批次漂移均退出 2。例如 `semantic_mutation/constitutional-01` 的摘要仍为 `6509afca887c51299a63b0b0229077e01a00bd4c9ca469fdc2ab00a5bfc918c6`。

`plan-downstream` 只接收完整变异组，调用变异引擎的 dry-run 重新选取编辑，重建两版摘要并比对目标后返回回执。逐模块列出当前检出的计划与未检查来源。此步不复编下游，基线和变体的实查证据须单独保存。

## 核对一次直接下游编译

在含采集器的干净 Git 检出中运行。采集要求 Linux 或 WSL2 原生文件系统（例如 ext4），可读的 `/proc`、`findmnt` 和固定 Lean 工具链。源码和输出均放在 Linux 侧，输出目录须在仓库外。下列命令在新目录构建计划依赖，固定源码和产物摘要，再以 Lake 禁止构建模式复查。串行执行，每次直接调用 Lean 默认限时 120 秒，可用 `--timeout` 调整。不要提交运行目录或日志。

```sh
BASE=$(git rev-parse HEAD)
OUT=$(mktemp -d "$HOME/bench.XXXXXXXX")
python3 scripts/leanlawbench_tasks.py export mutation > "$OUT/tasks.json"
python3 scripts/leanlawbench_tasks.py receipt mutation "$OUT/tasks.json" > "$OUT/receipt.json"
python3 scripts/leanlawbench_tasks.py check-receipt mutation "$OUT/receipt.json"
python3 scripts/leanlawbench_tasks.py plan-downstream "$OUT/tasks.json" > "$OUT/plan.json"
python3 scripts/downstream_evidence.py collect --base "$BASE" --tasks "$OUT/tasks.json" --out "$OUT/run" > "$OUT/collected.json"
python3 scripts/downstream_evidence.py verify --base "$BASE" --tasks "$OUT/tasks.json" --run "$OUT/run" > "$OUT/report.json"
```

`verify` 也可在其他平台的同一干净提交上运行。它从源码重建题目、编辑和计划，仅核对一个完整运行目录，不调用 Lean，不执行记录里的命令。缺记录、记录错序或与原清单不符会使核对失败。每次采集各自生成 `run_id`。退出成功表示记录自洽，不能鉴别整包重写或证明执行者身份。要确认可复现性，应在同一提交的另一干净检出独立采集，逐题比较调用次序、结论、首拒位置与未跑原因。

这 32 题来自历史局部和当时下游均未拒绝的变体，不能据此估计总体检出率。以 `507a4c4d` 的计划为例，4 组原版共 13 次下游调用，变体计划 103 次，其中 48 次重放入选条件，55 次涉及相对旧计划新增的四个文件。计划不代表实跑。仅检查扫描器在 CnLaw、CnLawNormVerify 和 scripts/judgments 找到的普通直接导入，不含聚合根或传递复编。独立见证只编译，不执行 main。

- `no_direct_importers` 表示局部通过且计划为空，未发现已知缺口。
- `complete_no_new_rejection` 表示非空计划中原版和变体均通过。
- `downstream_proof_rejected` 要求原版全过、变体局部通过，首次失败能归属到下游证明。后缀按协议停跑。
- `incomplete` 保留基线失败、局部失败、超时、环境问题、加载未证或覆盖缺口。先查 `records` 的调用、原因和未跑项，再按编号回查原始日志。

## 比较两次采集

沿用上一步的文件和 `OUT` 绝对路径。另选同一提交、已构建依赖的干净检出运行。索引会调用该检出中的下游核验脚本，分别核对两个运行目录，请先确认脚本可信。

```sh
BASE=$(git rev-parse HEAD)
python3 scripts/downstream_evidence.py collect --base "$BASE" --tasks "$OUT/tasks.json" --out "$OUT/repeat" > "$OUT/repeated.json"
python3 scripts/semantic_survivor_feedback.py > "$OUT/probe.json"
python3 scripts/semantic_counterexample_agent.py > "$OUT/search.json"
python3 scripts/leanlawbench_tasks.py join "$OUT/probe.json" "$OUT/search.json" > "$OUT/join.json"
python3 scripts/bench_execution_index.py --checkout "$PWD" --base "$BASE" \
  --tasks "$OUT/tasks.json" --receipt "$OUT/receipt.json" --run "$OUT/run" "$OUT/repeat" \
  --probe "$OUT/probe.json" --search "$OUT/search.json" --join "$OUT/join.json" > "$OUT/index.json"
```

在 `mutation.comparison` 中，即使 `changed` 为空，也要查看 `incomplete`。两次运行编号相同、计划或预算不同时，工具拒绝比较。逐题分别比较原版和变体，检查每条记录内部的调用顺序、首拒位置、覆盖缺口与未执行原因。前题停跑会改变后续调用的绝对序号，因此比较时忽略绝对序号和耗时。两份记录一致也无法证明执行者身份。

`mutation.first_run_view` 把第一次采集与上报的行为和证明逐题关联。可选的 `--supplement` 沿用 `bench_evidence_view.py` 的格式。冲突题见 `paused`。标为 `protocol_stop` 的未跑项不计入执行数。

每个可选的 `--replay FILE` 读取一份 [#2246](https://github.com/lean-cn-law/lean-cn-law/pull/2246) 的 `lean-proposal-replay/2` 报告。工具核对六题回执、冻结事件，并根据报告提供的环境和根节点摘要检查任务键。它不重建导入图，也不重跑 Lean。回放结果以报告值单列在 `holdout`，与 32 道变异题分开。索引不能授权缓存复用或代替法学复核。

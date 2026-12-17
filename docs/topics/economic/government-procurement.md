# 政府采购的评审、履约与救济

**没有取得推荐资格的投标人，能改变另一品牌的推荐人吗？** 在下面的综合评分算例中可以。新报价先进入评标基准价，改变了原有投标人的价格分。按品牌选出最高分者在这一步之后。

[法源与定理](../../mapping/economic/government-procurement.md) · [反例与计算边界](government-procurement-scoring.md) · [实务对照](government-procurement-cases.md) · [待复核问题](government-procurement-review.md) · [English](../../en/topics/economic/government-procurement.md)

## 五份报价，两个不同的名单

这是同一合同项下的单一产品货物采购。采用综合评分法，价格权重 50%，没有政策扣除。投标人均通过需要的前置审查，非价格分已经加权。比较两个独立的投标名单，原有四人的输入保持不变。每份得分为非价格分加上 50 乘以最低评审价与本方评审价之比，计算中不取整。

| 投标人 | 品牌 | 报价 | 非价格分 | 只有甲乙丙丁 | 加入戊后 |
|---|---|---:|---:|---:|---:|
| 甲 | X | 100 | 35 | **85** | 79 |
| 乙 | X | 125 | 44 | 84 | **396/5** |
| 丙 | Y | 110 | 20 | 720/11 | 60 |
| 丁 | Z | 120 | 20 | 185/3 | 170/3 |
| 戊 | Y | 88 | 0 | — | 50 |

基准价从 100 降至 88。戊低于同品牌的丙，但 X 品牌的首位由甲换成乙。见 [nonleader_switch](../../../CnLaw/Examples/GovernmentProcurement/Cases.lean) 与 [brand_pool_iff](../../../CnLaw/Semantics/Economic/GovernmentProcurement/Agreement.lean)。后者证明在共同适用范围内，精确计分后得到的同品牌最高分集合与既有筛选规则一致。并列时仍须另行确定代表。模型不推定授标、违规或串通。

若改用事先固定的参考价会怎样？[Repair.lean](../../../CnLaw/Examples/GovernmentProcurement/Repair.lean) 中的 `calibrated_unique` 证明，在所有人共用基准价并按上述比例计分的公式族里，要求人人不超满分且有人得到满分，便唯一确定基准价为最低评审价。固定参考价再封顶可以隔离其他报价，却可能无人得到满分，或使不同报价同分。这是反事实试验。

## 哪些前提会改变结果

- **异常低价审查。** [第二组算例](../../../CnLaw/Examples/GovernmentProcurement/Spillover.lean)有六份报价合计 5,305。预算 1,000，未设最高限价。另加一份报价 995 或 996，450 恰好处在均值触发线两侧，次低价与限价触发线均为 450。只有严格低于才命中相应数值条件。审查未决时没有排名，能否证明合理性作为外部事实输入。这个算例按投标人逐一取样，包含同品牌报价，不反复重取样。
- **不同阶段的家数。** 投标、资格、符合性、低价审查通过和品牌推荐分别计数。综合评分下，相同品牌是否也合并计入实质响应家数，见[两种读法](../../../CnLaw/Semantics/Economic/GovernmentProcurement/Readings.lean)。不适用品牌规则的服务项目单独处理。
- **添购与追加。** 单一来源添购和履约中追加分别审查原合同、采购需要、同一供应商及本路径累计数。两条路径的金额判断有各自的适用条件。即使两本台账都未越过 10%，也不能据此认定可合并追加 20%。
- **期限。** 签约、质疑、投诉和暂停分别使用法定时间单位。日历、实际收件时间和暂停期间不足以确定时，应检查待定分支。[Timeline.lean](../../../CnLaw/Semantics/Economic/GovernmentProcurement/Cross/Timeline.lean) 在同一时间轴上对照这些期限。

## 从规则查到证据

[规则目录](../../../CnLaw/Semantics/Economic/GovernmentProcurement)中的 Route、Party、Tender、Policy、Collusion、Abandon、Fulfil、Contest 分别处理采购方式、当事人、招标程序、政策、串通、废标、合同和救济。Formal、Deepen、Extern 补充分项条件和转引规范。Cross 对照衔接问题。原有采购模块继续独立构建。

- [核心条文目录](../../../data/government_procurement/articles.csv)保留三部规范共 255 条的原文摘要值。[关联表](../../../data/government_procurement/relations.csv)记录核对路径，主题关联不等于法定转引。
- [逐条表](../../../data/government_procurement/coverage.csv)中，`modeled` 指表中所列范围已有可执行规则，`partial` 需同时阅读 `gap`，`context` 只作背景。查 `module`、`definition` 和 `theorem` 可定位完整声明名。法源绑定内含原文摘录，全文及版别由[来源表](../../../data/government_procurement/sources.csv)定位。待登记的配套文件保留独立标识。
- [36 份公开材料](../../../data/government_procurement/cases.json)仅作校准。80 个争点中，45 个一致、12 个依赖外部输入、9 个不一致、14 个未覆盖。公开材料没有写明的事实及意见分歧不由证明补齐。

## 本地复算

在仓库根目录使用项目指定的 Lean 工具链。核验程序用 Python 标准库按分数复算，检查 72 份评分回放、110 份全过程回放和证据引用。

```sh
python scripts/government_procurement/check.py
python scripts/government_procurement/run.py < data/government_procurement/examples/before.json
python scripts/government_procurement/run.py < data/government_procurement/examples/nonleader.json
python scripts/government_procurement/run.py audit < data/government_procurement/examples/threshold.json
```

前两个 JSON 输出的 `base` 放大了 100 倍，分别为 10000、8800。最后一例返回 `stage = review`、`pending = [1]`、`ranks = []`。报价在同一包内使用同一正整数单位。普通计分输入没有低价审查字段。全过程输入中的 `review` 为 0 表示待核、1 表示已证明合理、2 表示未能证明。只在触发时使用。

这套模型与算例移植自 RuleGauge 政府采购专题（2026 年 12 月 13 日快照）。保留[原 MIT 许可与署名](../../../data/government_procurement/LICENSE)。适用条件、法律解释和个案事实仍需独立复核。

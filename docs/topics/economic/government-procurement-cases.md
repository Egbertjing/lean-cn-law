# 公开案例的 80 个争点

[36 份公开材料与逐争点记录](../../../data/government_procurement/cases.json)列出文号、网址、案情年份、外部认定、模型结果和原因。同一材料可含多个争点。样本按规则选择，不能据此估计整个领域的准确率。

| 结果 | 争点数 | 如何理解 |
|---|---:|---|
| 一致 | 45 | 依据记载事实和列明的假设，可得到与文书相容的结论。 |
| 依赖输入的一致 | 12 | 决定结论的关键判断已经作为输入给出。 |
| 不一致 | 9 | 需比较版本、送达事实和规范读法。 |
| 未覆盖 | 14 | 模型没有对应规则，或争点涉及事实认定。 |

## 逐一核对九处不一致

| 材料 | 核对重点 | 回放定理 |
|---|---|---|
| [G19](http://www.ccgp.gov.cn/aljd/202606/t20260617_26766539.htm) | 2017 年项目早于 2026 年低价审查规则。应按采购时点核对。 | [`g19_outside_window`](../../../CnLaw/Examples/GovernmentProcurement/Real/Merits.lean) |
| [G22](http://www.ccgp.gov.cn/aljd/202606/t20260617_26766800.htm) | 文书日期相差一个工作日。质疑函实际送达日未写明。 | [`g22_expired`](../../../CnLaw/Examples/GovernmentProcurement/Real/Timing.lean) |
| [G25](http://www.ccgp.gov.cn/aljd/202606/t20260617_26767103.htm) | 与 G22 类似，不能从文书日期直接推定收件日。 | [`g25_expired`](../../../CnLaw/Examples/GovernmentProcurement/Real/Timing.lean) |
| [G29](http://www.ccgp.gov.cn/aljd/202606/t20260617_26767541.htm) | 模型检查是否获取文件，尚缺投诉主体履约能力这一条件。 | [`g29_no_capacity_screen`](../../../CnLaw/Examples/GovernmentProcurement/Real/Timing.lean) |
| [N3ca-03](https://czj.gz.gov.cn/zwgk/zfgs/content/post_8702179.html) | 广州对迟答复只责令改正，模型默认路径还给出警告。 | [`n3ca03_gz_late_reply_warned`](../../../CnLaw/Examples/GovernmentProcurement/Real/Round3A.lean) |
| [N3ca-04](http://www.jiangmen.gov.cn/bmpd/jmsczj/ztzl/fzjs/xzzf/content/post_2851446.html) | 收到质疑函的日期影响 3 月 14 日答复是否超期。 | [`n3ca04_jm_receipt_split`](../../../CnLaw/Examples/GovernmentProcurement/Real/Round3A.lean) |
| [N3ca-05](https://snipa.shaanxi.gov.cn/zfxxgk/fdzdgknr/czxxgk/zfcg/202301/t20230129_2484858.html) | 陕西对不答复也仅责令改正。比较两种警告条件。 | [`n3ca05_sx_unanswered`](../../../CnLaw/Examples/GovernmentProcurement/Real/Round3A.lean) |
| [N3cb-04](https://zfcg.czj.ningbo.gov.cn/cat/cat51/con_51_1203.html) | 宁波认可该依法无须招标的工程采用竞争性磋商。 | [`n3cb04_consultation_refused`](../../../CnLaw/Examples/GovernmentProcurement/Real/Round3B.lean) |
| [N3cb-08](https://zfcg.czj.ningbo.gov.cn/cat/cat51/con_51_1146.html) | 同品牌是否减少实质响应家数是文书第二项理由，不决定本案结果。 | [`n3cb08_merge_reading`](../../../CnLaw/Examples/GovernmentProcurement/Real/Round3B.lean) |

## 样本来源与筛选

- **中国政府采购网“指导性案例”栏目**（<http://www.ccgp.gov.cn/aljd/>），2026 年 12 月 13 日抓取。栏目共有财政部指导性案例 11–43 号，以及 2025 年 12 月发布的 10 个专项整治典型案例；1–10 号指导性案例不在栏目内。入选 16 个指导性案例和 1 个典型案例，优先选模型已有规则的争点：期限、视为串通、废标、评分规则、低价、资格条件、处理结果。没选的主要因为争点模型完全没有，例如采购需求编制、进口产品认定、节能清单、专家抽取、营商环境类解释。
- **中国政府采购网“监督处罚”栏目**（<http://www.ccgp.gov.cn/jdjc/jdcf/>）中地方财政部门的处理决定，入选福建、吉林、青海 3 份，它们写有日期和事实。财政部“政府采购信息公告”栏目的投诉处理结果公告只列出结论，没有事实，所以一份都没用。
- 指导性案例栏目没有公开原处理决定的文号，`cases.json` 记的是案例编号和发布日期。吉林案有文号（吉财采购〔2025〕576号），福建案、青海案只有落款日期。
- `cases.json` 只记单位名称，指导性案例原本就用字母化名，没有自然人姓名。事实要点是自行概括的，没有复制文书原文。

## 方法与输入约定

- 每个争点对应一条或多条 Lean 定理（`CnLaw/Examples/GovernmentProcurement/Real/`）。`Timing.lean` 放期限，`Merits.lean` 放实体争点，`Dates.lean` 放日历。
- 文书没提到的形式要件（签字盖章、份数、管辖等）一律按“齐全”输入，只让日期和主体资格决定结果。影响结论却未写明的事实，在定理里写成两种取值分别给出结论，例如质疑送达日、是否获取文件、青海案的补正期限。
- 对文件的质疑，文书只写了公告日、没写供应商哪天拿到文件，起算日取财政部令第 87 号第十八条 5 个工作日提供期的届满日，但不晚于质疑当天。这是对质疑人最有利的合法读法，这样日期上的争点只落在投诉期限上。对中标结果的质疑，按最严的读法，从公告当天起算。
- 节假日安排来自国务院办公厅：2017 年[国办发明电〔2016〕17号](https://www.gov.cn/zhengce/content/2016-12/01/content_5141603.htm)，2018 年[〔2017〕12号](https://www.gov.cn/zhengce/content/2017-11/30/content_5243579.htm)，2019 年[〔2018〕15号](https://www.gov.cn/zhengce/content/2018-12/06/content_5346276.htm)及劳动节调整[〔2019〕3号](https://www.gov.cn/zhengce/content/2019-03/22/content_5375877.htm)，2020 年[〔2019〕16号](https://www.gov.cn/zhengce/content/2019-11/21/content_5454164.htm)，2022 年[〔2021〕11号](https://www.gov.cn/zhengce/content/2021-10/25/content_5644835.htm)，2025 年〔2024〕12号（新华社[受权发布全文](https://www.news.cn/politics/20241112/46dcf0de740844dd824ff54b5be5af2e/c.html)）。前五份的放假与调休日期已对照 gov.cn 原文逐条核对。2020 年春节延长（〔2020〕1号）和 2025 年的安排没有逐字核对原文，但本批案例用到的时间段（2020 年 9–10 月、2025 年 8–9 月）都不受影响。
- 财库〔2022〕3号的 200 万元门槛沿用模型已有的编码，案例整理时未另行取得它在官方站点上的原文页。

## 局限

- 样本不是随机抽的：指导性案例本身偏向“投诉成立”和有教育意义的争议，而且入选时偏向模型有规则的争点。
- 模型的低价规则只适用于公开招标，视为串通规则只针对投标；福建案（竞争性谈判）按同一结构做比对，已在案例中注明。
- 部分“一致”是带条件的：G13 只能判定“存在合规的排布”，G35 的处理结果是“合格候选人够数则另行确定，否则重新采购”，青海案取决于未载明的补正期限。在这些地方，模型给出的条件和官方的一致，而不是单一答案。

## 复现

在仓库根目录运行 `python scripts/government_procurement/check.py`。程序会核对引用的回放定理和争点数。典型对照见 [G41 收到答复与尚未答复](../../../CnLaw/Examples/GovernmentProcurement/Real/Timing.lean)。

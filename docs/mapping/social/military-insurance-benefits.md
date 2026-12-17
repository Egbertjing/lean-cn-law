## 军人伤亡保险给付与退役后保险年限

[《中华人民共和国军人保险法》](https://www.nhsa.gov.cn/art/2012/4/27/art_104_6421.html) · `cn_06_021` · 2012-04-27 通过 · 2012-07-01 施行 · 2026-12-17 核对

模块 `CnLaw.Semantics.Social.MilitaryInsurance.Benefits` · 命名空间 `CnLaw.Semantics.MilitaryInsurance.Benefits`

| 条款 | 条件与边界 | 定理 |
| --- | --- | --- |
| 7、8 | 因战或因公可分别触发死亡或残疾给付。仅因病时，死亡不满足第7条，致残仍要查第10条。主体、伤亡事件或记录一致性未确认时，两项均未决。 | `death_iff`、`disability_iff`、`illness_only`、`outside_case` |
| 9 | 比较两类计付材料。性质和相应标准依规定确定后，残疾计付还须有评定等级。缺材料不直接否定给付资格。 | `grade_matters` |
| 10(1.1–1.4) | 逐项核实故意犯罪、醉酒或吸毒、自残或自杀，以及法律、行政法规或军事法规规定的其他情形是否导致本次伤亡。任一成立阻却两类给付。全部否定才能排除阻却。 | `exclusion_of_cause`、`exclusion_clear_iff`、`both_blocked` |
| 11 | 已评级的因战或因公致残者退役参加工作后旧伤复发，查相应工伤待遇。否认退役后参加工作却确认其后复发，结论未决。 | `relapse_iff`、`inconsistent_relapse` |
| 16(1–2) | 退役后参加职工基本养老保险，军方须转入关系和相应资金，地方须接续。缺资金时义务已触发但未全部履行。独立核算职工养老年限时仍合并三段。 | `transfer_complete_iff`、`pension_without_completion`、`pension_missing_iff` |
| 49 | 退役后参加失业保险才按本条视同缴费。否认参保却有正的退役后缴费时长，返回未决。漏计服役段仅在该段为零时不影响总数。 | `participation_matters`、`inconsistent_contributions`、`unemployment_missing_iff`、`service_omitted_iff` |

国家医保局所载上述条文与固定镜像一致。[国家税务总局法规库](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193024/content.html)标注全文有效，第10条引导句末用半角冒号。模型采用国家医保局的全角标点。

适用主体和记录一致性由外部核实。因果关系、兜底情形的适用依据、评级与标准均需另核。例如已知醉酒，但是否导致伤亡未核，其他事由均否定时，除外仍未决。第11条不以曾领取伤亡保险金为条件。

各险种分别按同一精确单位合并入伍前缴费、服现役、退役后缴费三段。确认无该段记零，缺任一段或适用范围未确认则不给总数。第16条第2款规定合并计算，两条中只有第49条明示视同缴费。不推算金额或判定养老金、失业保险金领取资格。

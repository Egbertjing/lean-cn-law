## 社区建设、跨区域服务与学校教育由谁负责

[《中华人民共和国民族团结进步促进法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2026/art_a91340a51a38461eaec1b8fb48291d66.html)（`cn_02_055`）于 2026-03-12 通过，自 2026-07-01 施行。2026-12-17 逐段核对市场监管总局网页，所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/民族团结进步促进法` 一致。查阅[现行有效法律目录](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html)并检索 2026-08-28 后的修改、废止决定，未发现本法变更。[2026-11-06 修改十五部法律的决定](https://www.sh.msa.gov.cn/hsfg/content.jspx?cid=5FF7C5BF513041BEE0630B4F0AC65B5F)不涉及本法。

[模型](../../../CnLaw/Semantics/Constitutional/EthnicUnity/CommunityServices.lean)与[登记](../../../data/semantic_coverage/ethnic-unity-community-services.json)只覆盖下列分句。模块与命名空间均为 `CnLaw.Semantics.Constitutional.EthnicUnity.CommunityServices`。沿用本法第 65 条的[版本登记](../../../CnLaw/Semantics/Constitutional/EthnicUnity/Editions.lean)。

| 条款 | 核验事项 | 条件与边界 | 定理 |
| --- | --- | --- | --- |
| 22 | 县级以上政府统筹 | 经济社会发展规划和公共资源配置均须纳入同一统筹安排。中央人民政府若被填入地方层级，履行情况未决。 | `coordination_iff`、`authority_boundary` |
| 23(3) | 地方政府组织社区参与 | 社区建设、治理、活动各要核实组织和引导。地方政府身份已知时，即使低于县级或层级待查，也能核这一款。 | `participation_iff`、`local_boundary` |
| 24 | 跨区域人口流动 | 已跨区域且至少一端确属民族地区，即满足地域条件。起点确定为其他地区而终点待查时，地域条件未决。加强平台共建与信息共享缺一不可。 | `area_iff`、`mobility_iff`、`unknown_destination` |
| 24–25 | 同一行程的资料冲突 | 按同一时点和划分，记录为未跨区域却把两端分别认作民族地区和其他地区，地域判断未决。即使已确认公民就业也不能据此确认保障义务。 | `inconsistent_area` |
| 25 | 就业创业公民权益 | 另核公民身份，就业、创业任一即可。两者均否时，仍可能满足第 24 条两项措施。分别输出保障对象和该政府的义务是否成立。 | `protection_iff`、`mobility_without_work` |
| 26(3) | 学校及其他教育机构 | 须兼顾学校和学生特点，并促进共同学习、共同生活、共同成长进步。考察的是措施，不要求学生已达到特定结果。 | `school_iff` |
| 50(1) | 工作安排与经费 | 国民经济和社会发展规划、年度计划都要纳入两项工作。两份文件齐备时，相关经费未列入预算则不满足，是否列入待查则未决。 | `provision_iff`、`budget_independent`、`missing_level` |

第 22、24、25、50 条的“县级以上”按通常文义含县级。模型将中央人民政府计入，地方政府按实核层级判断。主体不符、身份未明或层级条件未确认时，不认定已履行或未履行。第 25 条仍单独返回对象判断。核实某一必要条件不成立即可否定合取，事实待查本身不等于否定。

“民族地区”由外部按同一口径认定，不能用个人民族身份代替。第 22 条只查统筹，第 23 条只查共同参与，第 24 条不评价便利化成效，第 25 条不涉及培训及职业服务，第 26 条不涉及招生和教师交流，第 50 条不涉及财政部门监督。上述判断不推导处罚。第 31、54、57–64 条见[责任与救济专题](ethnic-unity-liability.md)。

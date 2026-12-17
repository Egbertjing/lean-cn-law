## 个人信息出境条件对照：条例第三十五条与个保法第三十八条

[《网络数据安全管理条例》](https://flk.npc.gov.cn/detail?id=ff808181927f0e7b0192949a1da4355d)（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，已入库 `network_data_security_regulation`）第三十五条列出八项条件；[《个人信息保护法》](https://flk.npc.gov.cn/detail?id=ff8081817b6472a3017b656cc2040044)（2021-11-01 施行，`cn_05_064`）第三十八条第一款列出四项。[Lean 模型](../../../CnLaw/Semantics/Economic/DataExport/Conditions.lean)把各项条件是否成立作为输入，并列对照字面读法与吸收读法。

- 包含。个保法第一款的评估、认证、标准合同、其他条件四项，与条例第一至三项、第八项对应。满足个保法字面清单的，也满足条例清单（`pipl_subset_regulation`）。
- 新增列出的条件。条例第四至七项为合同所确需、跨境人力资源管理所确需、履行法定职责或者法定义务所确需、紧急情况。其中前两项和紧急情况也出现在 2024 年《促进和规范数据跨境流动规定》第五条第一至三项。
- 差别刻画。条例允许而个保法字面清单不允许，当且仅当第四至七项之一成立且个保法四项均不成立（`difference_iff`、`added_ground_only_regulation`）。两份字面清单结论不同时，只可能是这一方向（`disagreement_one_direction`）。
- 竞争解释与多解释建模。个保法第三十八条第一款第四项包括“行政法规规定的其他条件”，条例是行政法规。模型通过 `piplAbsorbingRule` 及 `CnLaw.Interpretation`（`piplLiteralCandidate`、`piplAbsorbingCandidate`、`piplInterpretationModel`）并列建模吸收读法，证明吸收读法下两份清单一致（`absorbing_reading_agrees`），且在仅具备条例新增四项之一时两种候选解释存在 `DisagreeOn` 分歧（`candidates_disagree_on_added_grounds`），不预设单一裁断。

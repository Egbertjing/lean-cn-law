## 数据出境的豁免情形与办理路径判定

[《促进和规范数据跨境流动规定》](https://www.cac.gov.cn/2024-03/22/c_1712776611775634.htm)（国家互联网信息办公室令第 16 号，2024-03-22 公布并施行）第三条至第八条、第十条，衔接[《个人信息保护法》](https://flk.npc.gov.cn/detail?id=ff8081817b6472a3017b656cc2040044)（2021-11-01 施行）第十三条、第三十八条至第四十条，以及[《网络数据安全管理条例》](https://flk.npc.gov.cn/detail?id=ff808181927f0e7b0192949a1da4355d)（2025-01-01 施行）第三十五条。[Lean 模型](../../../CnLaw/Semantics/Economic/DataExport/Routes.lean)把一次出境的事实（是否关键信息基础设施运营者、本次出境是否含重要数据或个人信息、各项豁免情形、自当年 1 月 1 日起累计出境人数）映射到 `Option Route`（`some .exempt`、`some .contractOrCert`、`some .assessment` 或 `none` fail-closed）。豁免情形是否成立、是否属重要数据，均由外部认定。人数分支口径为：非 CIIO 且无第三至六条豁免、未触发安全评估时，仅敏感个人信息为 0 且非敏感个人信息不满 100,000 人适用第五条第四项免予办理；1 至 9,999 人敏感个人信息或 100,000 以上不满 1,000,000 人非敏感个人信息适用第八条订立标准合同或通过认证（敏感个人信息在第五条第四项与第八条之间的解释分歧留待法学复核）。

- 本次出境属性、当年累计人数与 fail-closed 边界。`personalInfo` 与 `importantData` 描述本次出境数据属性，`nonSensitive` 与 `sensitive` 为自当年 1 月 1 日起累计人数；仅在本次含个人信息且无豁免情形时才读取累计人数，故当年此前批次的历史累计人数不影响不含个人信息的第三条豁免或重要数据安全评估路径（`non_personal_route_independent_of_counts`、`batch_vs_ytd_regression_table`）。无豁免情形且本次既不含个人信息也不含重要数据时，不适用第五条第四项、第七条与第八条，判定 fail-closed 返回 `none`（`volume_none_iff`、`route_none_iff`）。
- 第三条、第四条、第五条第一至三项、第六条第二款。任一豁免情形成立，路径即为 `some .exempt`，与当年累计人数、是否关键信息基础设施运营者无关（`exempt_ground_wins`），依据是第七条、第八条末句“属于本规定第三条、第四条、第五条、第六条规定情形的，从其规定”。
- 第五条末句与第四条。第五条所称向境外提供的个人信息不包括重要数据，故本次出境数据含重要数据时，第五条第一至三项不作为豁免；第四条同样显式校验 `f.personalInfo && !f.importantData`；第三条要求不含个人信息或者重要数据。
- 第七条、第八条与主体/数据边界。没有豁免情形时，路径等于 `volumeRoute`（`no_ground_volume`）：仅在 `!f.ciio && f.personalInfo` 且未触发安全评估时，敏感为 0 且非敏感不满 10 万按第五条第四项免予办理，其余（含 1 至 9,999 人敏感个人信息）落入第八条标准合同或认证；CIIO 或本次不含个人信息绝不落入 `.contractOrCert`（`ciio_never_contract_or_cert`、`non_personal_never_contract_or_cert`）。`route_assessment_iff`、`route_contract_iff`、`route_exempt_iff`、`route_total` 分别刻画充要条件与完备划分。
- 一致性。完整判定与 `volumeRoute` 不同的，只可能是豁免情形成立并改判为免予办理（`route_changes_only_to_exempt`）。
- 个保法第三十九条、2024 年规定第十条。免予办理仅免除申报、订立标准合同、认证三道手续，告知、单独同意及影响评估义务不在本模型判定范围内，第三十九条是否存在其他例外留待法学复核。

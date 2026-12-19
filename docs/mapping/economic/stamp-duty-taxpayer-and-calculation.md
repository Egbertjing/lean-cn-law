## 印花税纳税人两类、应纳税额、两税目与两方分别计算、营业账簿增加部分

《中华人民共和国印花税法》 · cn_05_063 · 2021-06-10 通过，2022-07-01 施行 · 核对 2026-12-17

模块 `CnLaw.Semantics.Economic.StampDuty.TaxpayerAndCalculation` · 命名空间 `CnLaw.Semantics.Economic.StampDuty.TaxpayerAndCalculation`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 1 | 在境内书立应税凭证、进行证券交易的单位和个人为纳税人，在境外书立在境内使用的应税凭证的单位和个人亦应缴纳；两类为本条穷尽列举，任一类成立即为纳税人且另一类未定不影响结论，两类均被否定时地位被否定，其余组合保留未定。 | `taxpayerStatus_established_iff`, `taxpayerStatus_negated_iff`, `taxpayerStatus_undetermined_cases` |
| 8（辅引 4） | 应纳税额按照计税依据乘以适用税率计算，税目、税率依照所附《印花税税目税率表》执行；计税依据越大税额不减，计税依据为零时税额为零，负计税依据或者负税率不产生金额、不编码为零。 | `taxAmount_of_nonneg`, `taxAmount_invalid_none`, `taxAmount_monotone_basis`, `taxAmount_zero_basis` |
| 9 | 同一应税凭证载有两个税目事项并分别列明金额的，按照各自适用的税目税率分别计算；未分别列明金额的，按总金额从高适用税率。从高结果恒不低于分别计算结果，两税率相等时两结果相等；是否分别列明未定、金额越界或者税率为负时不产生金额。 | `twoItemAmount_listed`, `twoItemAmount_unlisted`, `twoItemAmount_undetermined_none`, `twoItemAmount_invalid_none`, `twoItemAmount_unlisted_ge_listed`, `twoItemAmount_equal_rates` |
| 10 | 同一应税凭证由两方当事人书立的，按照各自涉及的金额分别计算应纳税额，合计为两方金额之和乘以适用税率；负金额或者负税率不产生金额。 | `twoPartyAmounts_of_nonneg`, `twoPartyAmounts_invalid_none`, `twoPartyAmounts_sum` |
| 11 | 已缴纳印花税的营业账簿，以后年度记载的实收资本（股本）、资本公积合计金额增加的，按照增加部分乘以适用税率计算应纳税额，增加越多税额不减；合计金额未增加时本条不给出结论，不编码为零税额，负金额或者负税率不产生金额。 | `ledgerIncreaseAmount_of_increase`, `ledgerIncreaseAmount_no_increase_none`, `ledgerIncreaseAmount_invalid_none`, `ledgerIncreaseAmount_monotone_current` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S063）。第3条证券交易出让方已有既有登记，第6、7、12、13、14条已有既有模块，本专题不重证；附表各税目具体税率数值不在本专题内，适用税率由外部核定。待法学复核：三个以上税目事项与三方以上当事人的从高、分别计算口径是否需另建模；营业账簿合计金额减少时是否退税或者抵减以后年度，本条未明示。

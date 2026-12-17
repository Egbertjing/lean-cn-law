# 律师事务所设立条件与分所人数、年限门槛

[《中华人民共和国律师法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=107061)2026-08-28 第四次修正，2026-09-01 施行。 `cn_04_027`

模块与命名空间 `CnLaw.Semantics.Administrative.Lawyer.FirmFormation`

按同一申请核实共同条件及相应形式的附加条件。年数是依法核定的完整年数，三年处罚窗口另核。缺数保留未定。跨形式对比固定共同条件，只比较附加门槛。审核程序、申请材料和许可结果均在范围外。

| 条文与模型 | 核验场景与边界 | 已证定理 |
|---|---|---|
| [第17条](../../../CnLaw/Semantics/Administrative/Lawyer/FirmFormation.lean#L58) | 名称、住所和章程，律师资格，设立人经历及三年内处罚，资产数额均须核实。处罚记录不明不能视为无处罚。 | `CnLaw.Semantics.Administrative.Lawyer.FirmFormation.common_iff`<br>`CnLaw.Semantics.Administrative.Lawyer.FirmFormation.unknown_suspension_not_cleared` |
| [第18条](../../../CnLaw/Semantics/Administrative/Lawyer/FirmFormation.lean#L84) | 合伙所至少三名合伙人，各设立人均须有三年执业经历。双达线后仍取决于共同条件。 | `CnLaw.Semantics.Administrative.Lawyer.FirmFormation.partnership_iff`<br>`CnLaw.Semantics.Administrative.Lawyer.FirmFormation.two_partners_insufficient`<br>`CnLaw.Semantics.Administrative.Lawyer.FirmFormation.partnership_at_minima` |
| [第19条](../../../CnLaw/Semantics/Administrative/Lawyer/FirmFormation.lean#L109) | 四年经历可达到合伙所年限，个人所须满五年。设立人三年内受过停止执业处罚会阻断两种形式。 | `CnLaw.Semantics.Administrative.Lawyer.FirmFormation.individual_iff`<br>`CnLaw.Semantics.Administrative.Lawyer.FirmFormation.four_years_distinguish_forms`<br>`CnLaw.Semantics.Administrative.Lawyer.FirmFormation.five_years_preserve_common`<br>`CnLaw.Semantics.Administrative.Lawyer.FirmFormation.suspension_blocks_both` |
| [第22条](../../../CnLaw/Semantics/Administrative/Lawyer/FirmFormation.lean#L147) | 分所看合伙所成立年数和执业律师人数。成立满三年，19名与20名结果不同。人员再多也不能补足所龄不明。 | `CnLaw.Semantics.Administrative.Lawyer.FirmFormation.branch_threshold_iff`<br>`CnLaw.Semantics.Administrative.Lawyer.FirmFormation.branch_nineteen_twenty`<br>`CnLaw.Semantics.Administrative.Lawyer.FirmFormation.branch_age_unknown` |

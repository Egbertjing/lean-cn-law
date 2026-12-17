# 公共文化服务保障法中的资金监督、限期改正与个人处分

[《中华人民共和国公共文化服务保障法》](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202008/t20200804_1973824.html)2016-12-25 通过，2017-03-01 施行。 `cn_04_064`

模块与命名空间 `CnLaw.Semantics.Administrative.PublicCulture.FundingOversight`

每次核同一事项、同一单位和需要判断责任的个人。第56至58条选取地方政府场景。考核或信息公开有缺口时，是否构成违法失职仍须另查。主体资格、情节严重程度和直接责任身份由外部认定。结果只表示相应法定条件，未定事实不视为已排除。

| 条文与模型 | 核验场景与边界 | 已证定理 |
|---|---|---|
| [第55条](../../../CnLaw/Semantics/Administrative/PublicCulture/FundingOversight.lean#L28) | 任何单位和个人均受资金禁令约束。侵占或挪用任一成立即命中，排除须两项均否定。 | `CnLaw.Semantics.Administrative.PublicCulture.FundingOversight.funding_breach_iff`<br>`CnLaw.Semantics.Administrative.PublicCulture.FundingOversight.funding_clear_iff` |
| [第56条](../../../CnLaw/Semantics/Administrative/PublicCulture/FundingOversight.lean#L49) | 确定补贴或奖励时，征询反馈、考核评价制度、公众参与和评价结果的运用分别核实。征询不能代替参与评价。 | `CnLaw.Semantics.Administrative.PublicCulture.FundingOversight.assessment_iff`<br>`CnLaw.Semantics.Administrative.PublicCulture.FundingOversight.feedback_cannot_replace_participation`<br>`CnLaw.Semantics.Administrative.PublicCulture.FundingOversight.decision_basis_pending` |
| [第57条](../../../CnLaw/Semantics/Administrative/PublicCulture/FundingOversight.lean#L70) | 已完成公众参与的考评，仍须及时公开信息并主动接受社会监督。 | `CnLaw.Semantics.Administrative.PublicCulture.FundingOversight.openness_iff`<br>`CnLaw.Semantics.Administrative.PublicCulture.FundingOversight.participation_does_not_discharge_openness` |
| [第58条](../../../CnLaw/Semantics/Administrative/PublicCulture/FundingOversight.lean#L95) | 地方政府违法失职时责令限期改正。个人处分还要求情节严重及直接责任身份。 | `CnLaw.Semantics.Administrative.PublicCulture.FundingOversight.omission_discipline_iff`<br>`CnLaw.Semantics.Administrative.PublicCulture.FundingOversight.omission_without_seriousness` |
| [第59条](../../../CnLaw/Semantics/Administrative/PublicCulture/FundingOversight.lean#L122) | 只看第一项。主体须是地方各级政府或县级以上政府有关部门。直接责任人员未核明时可分别判断单位改正和个人处分。 | `CnLaw.Semantics.Administrative.PublicCulture.FundingOversight.funding_correction_iff`<br>`CnLaw.Semantics.Administrative.PublicCulture.FundingOversight.funding_discipline_iff`<br>`CnLaw.Semantics.Administrative.PublicCulture.FundingOversight.prohibition_wider_than_correction`<br>`CnLaw.Semantics.Administrative.PublicCulture.FundingOversight.unknown_responsibility` |

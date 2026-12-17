# 医师法中的分情形告知、紧急救治与用药同意

[《中华人民共和国医师法》](https://qsy.jinan.gov.cn/colqsy10166/art/2025/art_qsy10166_qsy69124.html)2021-08-20 通过，2022-03-01 施行。 `cn_04_076`

模块与命名空间 `CnLaw.Semantics.Administrative.Physicians.ClinicalConsent`

每次核对同一医师的具体行为。告知对象、书面形式、紧急批准和事前同意是不同的核验事项。各行仅判定列明的路径，某一路径不成立不能推出整个行为违法。事实不足时保留未定，医学判断及个案适用由外部核定。

| 条文与模型 | 核验场景与边界 | 已证定理 |
|---|---|---|
| [第25条](../../../CnLaw/Semantics/Administrative/Physicians/ClinicalConsent.lean#L46) | 手术等特别程序按能否及是否适宜向患者说明分流。患者能够且适宜听取说明时，亲属同意不能补足患者未同意。 | `CnLaw.Semantics.Administrative.Physicians.ClinicalConsent.specific_consent_iff`<br>`CnLaw.Semantics.Administrative.Physicians.ClinicalConsent.inappropriate_uses_relative`<br>`CnLaw.Semantics.Administrative.Physicians.ClinicalConsent.relative_cannot_replace_patient` |
| [第26条](../../../CnLaw/Semantics/Administrative/Physicians/ClinicalConsent.lean#L75) | 医学临床研究须同时核对合规、伦理、伦理审查和书面知情同意。审查通过仍须取得书面同意。 | `CnLaw.Semantics.Administrative.Physicians.ClinicalConsent.research_iff`<br>`CnLaw.Semantics.Administrative.Physicians.ClinicalConsent.review_cannot_replace_writing` |
| [第27条](../../../CnLaw/Semantics/Administrative/Physicians/ClinicalConsent.lean#L106) | 区分拒绝急救与立即实施相应措施。授权负责人批准不能补足意见无法取得这一事实，未获批准也不能倒推可以拒绝急救。 | `CnLaw.Semantics.Administrative.Physicians.ClinicalConsent.immediate_route_iff`<br>`CnLaw.Semantics.Administrative.Physicians.ClinicalConsent.refusal_independent_of_approval`<br>`CnLaw.Semantics.Administrative.Physicians.ClinicalConsent.delegate_preserves_unknown_opinion`<br>`CnLaw.Semantics.Administrative.Physicians.ClinicalConsent.refusal_without_immediate_route` |
| [第29条](../../../CnLaw/Semantics/Administrative/Physicians/ClinicalConsent.lean#L137) | 说明书未明确的用法须有特殊情况、患者事先明确知情同意和循证依据。第25条的近亲属程序不自动满足这一同意要件。 | `CnLaw.Semantics.Administrative.Physicians.ClinicalConsent.unlisted_use_iff`<br>`CnLaw.Semantics.Administrative.Physicians.ClinicalConsent.evidence_still_required`<br>`CnLaw.Semantics.Administrative.Physicians.ClinicalConsent.relative_path_does_not_supply_patient_consent` |

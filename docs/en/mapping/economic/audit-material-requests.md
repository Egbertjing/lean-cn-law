## Duplicate audit requests, verification and correction under the Audit Law

[Official text in Chinese](https://www.audit.gov.cn/n10018889/n10137162/n10137201/c10191187/content.html) (amended 2021-10-23, effective 2022-01-01, `cn_05_021`). Module and namespace `CnLaw.Semantics.Economic.Audit.MaterialRequests`.

Articles 34–36 and 47 of the Audit Law. Match one authority, audited entity, record and audit need. Jurisdiction, procedure, relevance to the audit and other conditions require independent checks. System inspection is limited to the information system branch. Falsity, incompleteness and obstruction require separate evidence. The final check covers correction orders only.

| Article and proof | Scope and result | Theorem |
| --- | --- | --- |
| [Art. 34](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L44) | Financial and accounting records qualify directly. Operational and management records require a revenue or spending link. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.scope_iff` |
| [Art. 34](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L50) | For management records alone, delivery and duplication cannot establish a missing link. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.management_link` |
| [Art. 35](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L66) | The bar requires actual acquisition through the statutory channels, sufficiency for the need and a duplicate request. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.bar_iff` |
| [Art. 35](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L71) | Access alone does not establish the bar if nothing was obtained. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.access_alone` |
| [Art. 34](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L86) | The limited request test requires a covered record and exclusion of the duplicate bar. Other conditions are checked separately. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.request_iff` |
| [Art. 34](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L91) | For a repeated request for financial records obtained through the specified channels, unresolved sufficiency leaves the test open. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.in_scope_repeat` |
| [Art. 34](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L96) | A new item does not trigger this bar even if earlier records were sufficient for other needs. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.fresh_material` |
| [Art. 34](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L110) | Cooperation is required when analysis of acquired records calls for verification with the audited entity. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.cooperation_iff` |
| [Art. 34](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L114) | The bar on resubmission can coexist with a duty to cooperate in factual verification. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.verify_without_resubmission` |
| [Art. 36](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L131) | During an audit, system security, reliability and economy are alternative inspection subjects. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.inspection_iff` |
| [Art. 36](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L136) | A check confined to system economy still requires an ongoing audit. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.economy_alone` |
| [Art. 47](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L165) | The audit authority must order correction for refusal or delay in responding to a lawful request, provision of false or incomplete records, or refusal or obstruction of an authorized check. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.correction_iff` |
| [Art. 47](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L172) | Refusal of a barred duplicate request alone fails the correction test. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.refused_repeat` |
| [Art. 47](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L177) | Separately established obstruction of a lawful inspection suffices without a refusal to provide records. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.obstruction_independent` |

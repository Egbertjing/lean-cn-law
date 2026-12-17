## Escalating warnings, activating response and returning requisitioned property

[Emergency Response Law of the People’s Republic of China](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202609/t20260904_4850732.html) (revised 2024-06-28, effective 2024-11-01, `cn_04_049`). The cited text matches the pinned mirror `lexifina/china-law@8cfb75cf/法律/突发事件应对法`. The [amending decision of 2026-11-06](https://www.sh.msa.gov.cn/hsfg/content.jspx?cid=5FF7C5BF513041BEE0630B4F0AC65B5F) took effect on promulgation and did not change the cited provisions.

Module `CnLaw.Semantics.Administrative.EmergencyMeasures.WarningResponse`, theorem prefix `CnLaw.Semantics.EmergencyResponse.Measures`.

| Provision | Facts and conclusions | Theorems |
| --- | --- | --- |
| 2.1, 2.3 | Four event categories. For public health matters, apply this law here only if other laws have no provision on the issue. An applicable special rule or unresolved coverage leaves the downstream assessment open. | `health_priority`, `missing_kind` |
| 60.3 | Citizens, legal persons and other organizations must report immediately upon discovering an event or abnormal signs of a possible event. A recipient outside its remit must transfer immediately. An uncertain remit leaves transfer open. | `report_iff`, `transfer_boundary` |
| 63.2 | Natural disasters, accidents and public health events must admit advance warning. Levels 1 through 4 correspond to red, orange, yellow and blue. Social security events fall outside this scale. | `grading_scope`, `signal_pairs` |
| 64.1 | For eligible events, imminence or rising likelihood requires the competent local government at county level or above to issue the alert, decide and announce entry into the warning period and simultaneously report to the next higher government. | `issue_iff` |
| 66.1, 67.1 | After both issuance and the declaration for the area, levels 3 and 4 trigger the basic measures. Levels 1 and 2 retain them and require more. If only the precise level is unknown, the basic duty stands and the additional duty is unresolved. | `basic_iff`, `additional_iff`, `missing_level` |
| 66.1.2, 66.1.4 | Check orders to collect and report, disclosure of channels and enhanced monitoring, forecasting and warning. Separately check regular public release of forecasts and assessments plus management of related reporting. Each group requires all its elements. | `monitoring_iff`, `publication_iff` |
| 67.1 | When additional measures are due, 0 qualifying instances fail the minimum, 1 and 2 meet it and an unknown count remains unresolved. Basic measures do not count. | `minimum_iff`, `minimum_edges`, `missing_count` |
| 72.1, 73.1 | After occurrence, either government role triggers immediate activation and a report to superiors. Article 73 requires the government exercising unified leadership to take at least one measure for the first three categories. Organization alone leaves that assessment open. | `activation_iff`, `disposal_iff`, `organizer_only` |
| 12.1 | Completion of use or the end of emergency handling triggers prompt return. Requisition itself warrants fair and reasonable compensation. Subsequent damage or loss is checked separately. | `return_iff`, `loss_ground` |

Determine scope and actors issue by issue. Reporting, warning-period measures and requisition consequences take applicability as external evidence. Grading, issuance, activation and disposal use Article 2 directly. Mark disputed facts as unresolved. A duty to issue does not establish issuance. Warning level does not determine response level. Suitability for the event and potential harm requires separate review, as do feasibility of return after loss, compensation amounts and number of payments. Only the listed conditions are modeled. Independent source-to-rule comparison and legal review remain pending.

[Personal data and archives](https://github.com/lean-cn-law/lean-cn-law/pull/2208) covers Articles 83–87, 92, 94 and 99 separately.

---

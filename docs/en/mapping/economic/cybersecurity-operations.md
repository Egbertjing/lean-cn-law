## Network operations and additional duties for critical information infrastructure

[Cybersecurity Law of the People’s Republic of China](https://www.cac.gov.cn/2025-12/29/c_1768735112911946.htm) · `cn_05_048` · amended 2025-10-28 · [effective 2026-01-01](https://www.cac.gov.cn/2025-10/29/c_1763461514706581.htm)

Module `CnLaw.Semantics.Economic.Cybersecurity.Operations` · Namespace `CnLaw.Semantics.Cybersecurity.Operations`

The passages used here match the repository mirror and the text published by the Cyberspace Administration of China. Each row covers selected requirements only.

| Provision | Conditions and effects | Proofs |
| --- | --- | --- |
| 23.1.3 | Monitoring and recording must each cover operations and security incidents. Retention must also follow applicable rules. At 0 or 5 months the duration test fails, at 6 or 7 it passes. | `retention_iff`, `retention_edges`, `logging_iff` |
| 24.1 | The provider must never install malware. Upon discovering a defect, vulnerability or other covered risk in its product or service, it must act immediately to remedy it, notify users promptly as prescribed and report to the competent department. | `response_missing_iff`, `ban_independent` |
| 26.1 | The rule covers network access, domain registration, fixed and mobile phone enrollment, publishing and instant messaging. Request real identity information at signing or confirmation. Failure to supply it bars the service even without express refusal. | `listed_duties`, `no_service`, `open_scope` |
| 27.1 | All network operators must prepare a plan. After a harmful cybersecurity incident, check immediate activation, corresponding remedies and reporting as prescribed. | `incident_gap`, `inconsistent_activation` |
| 36.1.4 | Critical information infrastructure operators must prepare a plan and conduct regular drills. Doing both cannot cure a 5-month retention period. If critical status is unknown, the log test still applies to a confirmed network operator. | `cumulative`, `general_survives` |
| 39.1 | For a critical infrastructure operator, domestic storage applies to personal information or important data collected and generated in domestic operations. A strictly necessary business transfer abroad triggers the ordinary assessment route absent a contrary law or administrative regulation. | `storage_iff`, `assessment_iff`, `special_pending` |
| 40.1 | Count assessments conducted in the same year by the operator or through a cybersecurity service agency. A total of 0 fails, 1 or 2 suffices. Zero on one route with the other unknown leaves the count unresolved. The combined test also requires filing findings and improvements with the responsible protection department. | `annual_count`, `annual_unknown`, `annual_filing`, `annual_edges` |

### Evidence and limits

Check applicability and the actor’s capacity externally. An unconfirmed or ineligible actor leaves that judgment unresolved. Unknown facts stay open unless another fact settles the question. A reported activation or drill with no plan leaves the corresponding test unresolved. Filing material for an assessment when both counts are zero leaves the combined test unresolved.

Use verified whole months of continuous retention. “At least” includes equality. No fixed day conversion applies here. For unlisted services, verify the reach of the open wording separately. Unknown identity evidence differs from confirmed non-provision. Supplying information alone gives no general permission.

For Article 39, determine origin and classification externally. The proviso is applied to outbound assessment. If another provision governs or its applicability is uncertain, leave that assessment unresolved. This model decides neither filing exemptions nor export permission. Article 40 counts only assessments covering both network security and potential risks. The year, timeliness and regularity require external verification. No penalties or general compliance findings follow.

## Electricity supply, advance notice and accident liability

[Electric Power Law of the People’s Republic of China](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_c219d97d97a348d9b08b36c3a8a2485e.html) · `cn_05_025`. The [third amendment](https://hbj.nea.gov.cn/xxgk/fdzdgknr/hbjgfl/flwj/202311/t20231105_196016.html) took effect on 2018-12-29. See the [list of laws in force](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=18). The cited passages matched the pinned mirror when checked against the official web text on 2026-12-17.

Module `CnLaw.Semantics.Economic.ElectricPower.Supply` · Namespace `CnLaw.Semantics.ElectricPower.Supply`

| Provision | Conditions and limits | Proofs |
| --- | --- | --- |
| 25.2 | Check grid structure and the reasonableness of supply when drawing boundaries. Other factors remain open. An established area meets the configuration with 1 supply office. Counts of 0 or at least 2 fail it. A missing count stays unresolved. | `division_iff`, `count_edges` |
| 25.3 | For creation and changes, check the supplier’s application, joint review and approval by the competent power authority with relevant departments at the same level, then licence issuance. Early issuance fails the sequence. | `licence_iff` |
| 26.1 | The local office owes supply under national rules to users in its area. A local applicant may be an organization or individual and need not already be a user. Refusal must contravene national rules to breach the prohibition. | `service_iff`, `new_applicant` |
| 28.1 | Check national standards separately from timely handling of quality problems caused by public supply facilities. | `quality_iff` |
| 29.1 | Normal generation and supply systems trigger continuity. Advance notice under applicable rules is required when maintenance, lawful restrictions, unlawful use or another verified ground necessitates interruption. Both triggers can hold together. | `notice_iff`, `continuity_iff`, `maintenance_overlap` |
| 54.1 | Potentially dangerous work by any organization or individual in a legally designated protection zone requires both power authority approval and safety measures before work starts. Outside the zone this test gives no clearance decision. | `works_iff`, `approval_alone` |
| 59.2 | Assess losses from substandard supply and from actual interruption without required advance notice separately. Each breach must cause user loss. Attributing loss to an interruption that did not occur leaves the notice claim unresolved. | `loss_iff`, `damages_iff`, `no_interruption` |
| 60.1–2 | First verify the power enterprise and accident harm to a user or third party. Force majeure or the user’s own fault must cause the accident to excuse liability. Liability requires both grounds ruled out. Without verified status and harm the result stays open. | `cause_iff`, `liability_iff`, `exemption_iff`, `outside_case` |

Use one actor and event at a time. Conflicting evidence on a fact leaves it unresolved. Article 25(3) checks the procedure without deciding licence validity. Article 29 gives no automatic permission to interrupt supply. Check notice or announcement requirements separately under [Article 28 of the Electricity Supply and Use Regulations](https://www.nea.gov.cn/2017-11/02/c_136723015.htm). The model takes compliance as input and computes no deadline.

Article 59 covers only the two paths above. Article 60 leaves unresolved causal attribution in mixed cases to legal review. The model does not allocate damages or decide claims under Article 60(3). Independent comparison with extracted rules and legal review remain pending. No legislative defect is asserted.

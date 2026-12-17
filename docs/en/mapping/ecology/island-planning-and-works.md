## Island planning, coastal works and territorial sea base points

[Island Protection Law of the People’s Republic of China](https://www.mee.gov.cn/ywgz/fgbz/fl/202303/t20230314_1019567.shtml) · cn_07_016 · adopted 2009-12-26 · effective 2010-03-01. The quoted passages match the fixed mirror `lexifina/china-law@8cfb75cf/法律/海岛保护法`. The [amendment decision of 2026-11-06](https://www.sh.msa.gov.cn/hsfg/content.jspx?cid=5FF7C5BF513041BEE0630B4F0AC65B5F) took effect on publication and did not change the provisions cited here.

Module `CnLaw.Semantics.Ecology.IslandProtection.PlanningAndWorks` · namespace `CnLaw.Semantics.IslandProtection.PlanningAndWorks`

| Provision | Conditions and limits | Proofs |
| --- | --- | --- |
| 9.1 | The State Council’s ocean authority leads national drafting with peer departments and military authorities and submits the plan to the State Council for approval. | `national_route` |
| 10.1 | The ocean authority of a coastal province or autonomous region leads with both partners. Submission to its own government for approval and filing with the State Council are separate checks. | `provincial_route` |
| 10.2–3 | A coastal municipality directly under the central government must include the special island plan in its city master plan. The special plan must specify protection measures by category. | `municipal_content` |
| 24.1 | Land, water and energy assessments and a lawful environmental impact assessment leave the combined result open if compliance with environmental capacity remains unknown. | `assessment_iff`, `capacity_pending` |
| 25.1 | Ecological safeguards may be built first or alongside the project. Either arrangement still requires prior planning. | `sequence_iff`, `simultaneous_still_needs_plan` |
| 26.1 | For a building or facility on an inhabited island beach, this removal duty requires both lack of lawful approval and serious damage to the island and surrounding marine ecosystem. Missing evidence alone cannot establish lack of approval. | `demolition_iff` |
| 16.2, 27.1 | Changing the coastline of an island in a nature reserve is prohibited. On inhabited islands, coastline changes and reclamation links are strictly restricted, including coastline changes outside the express application route. | `reserve_ban_iff`, `other_coast_change` |
| 27.1 | Where necessary reclamation or enclosure changes the coastline, or a reclamation link is necessary, check submission of the project justification, approved impact report and other required documents, plus sea-use approval. A complete record does not lift the reserve ban. | `application_iff`, `paperwork_iff`, `approval_does_not_displace_ban` |
| 37.1–2 | The provincial-level government draws the boundary and files it with the State Council’s ocean authority. Works inside are covered regardless of terrain risk. Other activities require a possibility of altering terrain or landforms. | `delineation_iff`, `zone_scope_iff`, `nonwork_risk` |
| 37.2 | Only necessary works to protect the base point qualify, with scientific review, consent from the State Council’s ocean authority and lawful approval procedures after consent. Filing cannot replace consent. For works, contradictory records denying consent but affirming completion after consent leave both outputs open. | `exception_iff`, `inconsistent_consent`, `consent_alone_insufficient`, `filing_cannot_replace_consent` |

Check one plan or project at a time. Articles 24–27 concern inhabited islands here. The evidence must establish official roles, location, necessity, damage and procedural history. Unknown facts remain open unless another fact decides the condition. The model does not infer location from filing or determine approval validity, penalties, planning bases or project quotas.

The checks cover the specified clauses. Independent comparison with a reviewed statutory snapshot and legal review remain pending. The overlapping checks do not establish a legislative defect.

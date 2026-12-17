## When must a union participate in investigations and negotiations?

[Trade Union Law of the People’s Republic of China](https://fgw.sh.gov.cn/cmsres/a5/a5f076bdd04149498bc651dec82c681b/b7ed9c73b2a91b1dec794c231775af3b.pdf) · `cn_06_006` · [amended 2021-12-24, effective 2022-01-01](https://gsswtzb.gov.cn/theme/show-5214.html). On 2026-12-17 the quoted passages matched the fixed mirror `lexifina/china-law@8cfb75cf/法律/工会法`. The [2026-08-28 catalogue](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html) records this amendment. The [2026-11-06 decision](https://www.sh.msa.gov.cn/hsfg/content.jspx?cid=5FF7C5BF513041BEE0630B4F0AC65B5F) does not cover this law. No later amendment or repeal was found.

Module `CnLaw.Semantics.Social.UnionParticipation.CollectiveRights` · Namespace `CnLaw.Semantics.UnionParticipation.CollectiveRights`

| Provision | Conditions and limits | Theorems |
| --- | --- | --- |
| 26 | A union may investigate a possible infringement of workers’ lawful rights. Relevant units must assist once the union investigates the matter. A prior finding of infringement is unnecessary. | `cooperation_iff` |
| 27 | Union participation is mandatory in investigations and handling of work-related casualties or other serious threats to workers’ health. A right to investigate alone does not establish this duty. | `participation_iff`, `inquiry_without_mandatory_participation` |
| 28 | A stoppage or slowdown triggers the union’s duty to negotiate for workers. If the reasonableness of a demand remains unknown, the unit’s duty to resolve it remains open. | `resolution_iff`, `pending_demand` |
| 39.1 | Major management and development matters require hearing the union. Meetings on workers’ immediate interests require a union representative. Assess topics beyond the 7 listed categories individually. Both duties can apply. | `listed_meeting`, `other_meeting`, `hearing_without_attendance`, `unknown_unit` |
| 54.1.3 | Obstructing participation in an investigation of another infringement can meet this item even without a health hazard under Article 27. | `obstruction_iff`, `other_infringement` |
| 54.1.4 | Refusal to negotiate on equal terms must lack justification. A confirmed refusal with unresolved justification leaves the item open. | `refusal_iff` |
| 56 | A union staff member must breach this law and harm workers’ or the union’s interests for the common grounds for correction or discipline. Removal under the charter additionally requires seriousness, compensation requires resulting loss. Unknown or out-of-scope roles leave all three open. | `staff_basis_iff`, `staff_outside`, `independent_consequences`, `violation_needed` |

Articles 26, 28 and 39 cover enterprises, public institutions and social organizations. An unknown or unlisted unit leaves the result open. Classify listed topics by substance. Unclassified topics with insufficient evidence remain open.

Article 54 tests only the two listed grounds, without deciding government action. Article 56 assumes the same wrongful act throughout, leaving sanction selection, damages amounts and criminal liability outside scope. These are partial models pending independent text comparison and legal review. No legislative defect is claimed.

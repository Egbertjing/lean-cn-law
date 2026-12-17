---

## Which works must protect navigation, and when do costs shift?

The [Waterway Law of the People’s Republic of China](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202307/t20230724_3205765.html) (cn_05_046) was adopted on 2014-12-28 and first took effect on 2015-03-01. [Part 6 of the amending decision](https://fgw.beijing.gov.cn/fgwzwgk/2024zcwj/flfggz/fl/202004/t20200422_3727774.htm) changed Article 28(3) with effect on promulgation, 2016-07-02. The [NPC list of laws in force, page 20](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=20) lists the 2016 amendment. On 2026-12-17 we compared the 7 selected articles with the 2014 mirror and found the same wording.

The [model](../../../../CnLaw/Semantics/Economic/Waterways/Protection.lean) and [new evidence records](../../../../data/semantic_coverage/waterway-protection.json) concern one project at a time. Article 27 supplies the scope input for the existing [assessment model](../../../../CnLaw/Semantics/Economic/Waterways/Assessment.lean). A special project within the Article 27 exception still needs a separate check for Article 28 exclusions.

| Article | Conditions and limits | Proofs |
|---|---|---|
| 24 | A structure built over or through a waterway must meet the navigation requirements of its planned technical grade. Bridges are one example. | `crossing_failure` |
| 25(1) | A permanent barrier dam on a navigable river requires a passage facility of the planned grade. Planning, design, construction, acceptance and commissioning must each coincide with the main project. Unknown acceptance timing leaves compliance open even if all other checks pass. | `dam_fulfilled`, `acceptance_unknown` |
| 25(2) | Difficulty maintaining original navigation capacity during dam construction triggers remedial measures at the developer’s expense. Examples include temporary channels and transshipment around the dam. | `relief_pending` |
| 25(3) | If a previously non-navigable river can carry traffic after dam construction, concurrent construction or reserving space suffices. A contrary national provision displaces only the default allocation of construction costs to the transport authority. | `passage_options`, `distinct_rivers` |
| 26(1) | A structure facing a river, lake or sea must also lie within the protection area for this paragraph to apply. | `bank_failure` |
| 27 | Any of the three references suffices. Article 25(3) alone does not qualify. Special works such as flood control or water supply qualify for the exception to the ban on worsening navigation conditions only when carried out under a law, administrative regulation or State Council provision. | `related_iff`, `lowering_iff` |
| 31 | Where construction affects normal operation, the waterway and maritime authorities make temporary adjustments as needed. Once the impact ends, they must promptly reverse actual adjustments. Emergency flood works displace only the cost rule. Denying adjustment while attributing it to flood response leaves restoration and costs unresolved. | `adjustment_iff`, `inconsistent_adjustment`, `emergency_restore` |
| 32 | Check each temporary facility or remnant affecting navigation. The developer must remove it promptly and before completion acceptance. Removal at acceptance is too late. | `clearance_iff`, `not_before_acceptance` |
| 33(1–2) | Endangerment does not require actual damage. Construction-caused damage triggers repair or lawful compensation. An outstanding remedy is confirmed only if both alternatives are ruled out. | `redress_pending`, `special_still_bound` |

**Limits** The statute fixes the duty holder. Project classification, protection boundaries, technical compliance, synchrony, causation and timeliness require external findings. Unknown facts remain open unless other evidence decides the question. Article 25(2) supplies no calculation here for compensation to vessels. Article 31 restoration and costs require actual adjustment without separate proof of initial necessity. Failure to establish compliance under Article 32 does not by itself establish a late-removal penalty. The analysis found no sufficient basis to identify a conflict of rules.

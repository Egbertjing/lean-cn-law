## Classification authority, access and duties on departure

[Law of the PRC on Guarding State Secrets](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2024/art_4870c40a6f8249389684d03786d41639.html) (`cn_04_013`, revised 2024-02-27, effective 2024-05-01). The [NPC register](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=10) lists this revision. The quoted law matches the pinned mirror. The [implementing regulations](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2024/art_8f6dddff03bf45eb907697833dab7eb9.html) apply here only from 2024-09-01.

Module `CnLaw.Semantics.Administrative.StateSecrets.Control`, namespace `CnLaw.Semantics.StateSecrets.Control`.

| Article | Facts and effect | Proof |
| --- | --- | --- |
| 16(1–2) | The principal or a designated classification officer must review and approve the handler’s specific proposal. Denying a proposal while confirming its subsequent approval leaves the record unresolved. | `review_iff`, `inconsistent_record` |
| 17(2) | Central state and provincial organs and their authorized bodies can reach all three grades. Cities divided into districts and their authorized bodies reach only the lower two. Where ordinary authorization is exceptionally unavailable, a separate grant must still be verified. | `top_authority`, `city_only` |
| 17(3) | Under regulation 17(2), protect first when authority is lacking. Refer immediately to the superior or, absent one, to a competent sector or secrecy department. | `referral_iff` |
| 19 | Set the grade under the applicable classification schedule and determine duration and access scope at the same time. Regulation 17(3) separately requires identifying and marking specific secret elements where identifiable. | `initial_iff`, `marking_trigger` |
| 21(3) | For work-related access outside the existing circle, the principal or a designee must approve. Express rules of the original classifier also bind. Approval alone is inconclusive if their existence is unknown. | `extra_rules`, `approval_alone` |
| 25 | Regulation 25(1) requires proposing the grade, duration and access scope and taking protective measures. Top-secret proposals and all proposals by central state organs go to the national secrecy department. Others go to its provincial counterpart. | `destination`, `provincial_case`, `top_not_provincial` |
| 25 | Regulation 25(1–2) counts reporting from the proposal and decision time after receipt. Each allows 9 or 10 working days and fails at 11. Missing counts cannot establish joint timeliness. | `deadlines_iff`, `unknown_days`, `adjacent_days` |
| 37 | Provision abroad or to a body set up domestically by an overseas party, or work-related access for engaged overseas personnel, invokes national rules. Regulation 44 requires assessment, a confidentiality agreement and follow-up on implementation. Article 21 approval cannot replace the agreement. | `foreign_iff`, `safeguards_iff`, `approval_without_agreement` |
| 46 | On departure the unit must provide reminders and education, recover classified media and administer the post-service restriction period. Employment and travel abroad in breach of rules are barred during it. Duties for secrets known to the person continue after it ends. | `departure_iff`, `after_period` |

Each check concerns one matter within the stated scope. Verify the actor, actual authority, validity of grants, timing and working-day counts externally. Unresolved facts stay unknown. A failed step does not decide liability or authorize disclosure. Article 17(2) covers original classification only. Special powers under paragraph 4 and derivative classification are separate.

Article 25 here concerns matters meeting the law but absent from the classification schedule. Disputes over existing classifications follow regulation 26 separately. The model omits provincial filing, any further approval under specific rules, and the length of post-service restrictions. The [existing topic](state-secrets.md) covers articles 14, 20, 23 and 24.

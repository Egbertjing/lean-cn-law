## Rural land contract arbitration — scope, mediation and awards

[Law of the PRC on Mediation and Arbitration of Rural Land Contracting Disputes](https://xxgk.qinshui.gov.cn/xzf/qszrzyj/fdzdgknr/gzdt/202312/t20231208_1900079.shtml) · `cn_09_008` · adopted 2009-06-27 · effective 2010-01-01. The quoted passages match the pinned mirror `lexifina/china-law@8cfb75cf/法律/农村土地承包经营纠纷调解仲裁法`. The [NPC catalogue](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=30) lists the original enactment. As of 2026-12-17, the search found no amendment or repeal after 2026-08-28. The [2026-11-06 decision](https://www.sh.msa.gov.cn/hsfg/content.jspx?cid=5FF7C5BF513041BEE0630B4F0AC65B5F) does not concern this law.

Module `CnLaw.Semantics.Procedural.RuralLandArbitration.ScopeAward` · namespace `CnLaw.Semantics.RuralLandArbitration.ScopeAward`

| Article | Facts and effect | Proofs |
| --- | --- | --- |
| 2(2)–(3) | At least one ground must apply — contract, transfer, recovery or adjustment, confirmation, infringement, or another dispute specified by law or regulation. Transfer forms remain open. Disputes arising from expropriation of collectively owned land and its compensation are excluded even if another ground matches. An unverified exclusion prevents confirmation. | `scope_iff`, `taking_overrides` |
| 10(2) | Each party signs, seals or fingerprints the agreement. The formal test also requires the mediator’s signature and the mediation body’s seal. | `agreement_iff` |
| 11(3) | Both parties must acknowledge receipt of the tribunal’s mediation instrument. Both readings require a prompt award if the withdrawing party has yet to acknowledge receipt. | `receipt_effect`, `reversal_divergence`, `before_own_receipt` |
| 13(1) | Count farmer representatives and relevant professionals together, once per person. At least half of all members must qualify, rounding up for odd totals. Missing figures, zero membership or overcounts give no determination. | `share_iff`, `share_unknown`, `half_boundary` |
| 44(2) | For a three-member tribunal under Art. 27(1), agreement of the two other arbitrators controls. Otherwise, with all opinions known, the presiding arbitrator’s view controls. Missing opinions do not establish a split. | `majority_or_chief`, `award_unknown` |
| 47 | Finish within 60 days of acceptance. Extension requires complexity warranting more time, director approval and written notice to the parties. Use the actual extension, capped at 30 days. At 90 days, 29 extra days fall short, 30 suffice numerically and 31 exceed the cap. | `duration_iff`, `extension_checks`, `duration_unknown`, `duration_edges` |
| 48 | A dissatisfied party may sue within 30 days of its own receipt. If neither sues, days 31 and 30 do not establish effectiveness by lapse. Day 31 for both does. | `challenge_iff`, `challenge_edges`, `effective_iff` |

### Question for legal review

Under Art. 11(3), suppose the withdrawing party alone has acknowledged receipt. Reading receipt as completion by both parties triggers a prompt award. Reading it as acknowledgment by the withdrawing party does not trigger that particular duty. Neither reading establishes effectiveness at that point. [Arbitration Rules, Arts. 29–30](https://www.forestry.gov.cn/c/www/gkbmgz/300092.jhtml) also distinguish effectiveness and withdrawal. [Supreme People’s Court interpretation, Arts. 2–3](https://www.court.gov.cn/zixun/xiangqing/282621.html) addresses suits over the original dispute. These sources do not expressly settle this sequence. No legislative defect is asserted.

### Limits

Test each claim separately. Art. 2 informs the scope input in the existing Arts. 20–24 model. Art. 34 and the default scenario remain outside this topic. Art. 13 tests composition alone. Art. 44 governs the tribunal, not committee elections.

Supply legally counted days after adjusting for the trigger, excluded time and applicable holiday extensions. [Rules, Arts. 54 and 58](https://www.forestry.gov.cn/c/www/gkbmgz/300092.jhtml) cover arbitration timing, including exclusions such as appraisal. The model checks duration, extension grounds and approval, and written notice separately. It does not compute dates, the notice deadline or invalidity. Art. 48 assumes one party per side with no other right holders. Unknown receipt time leaves that party’s test open. Court acceptance and withdrawal of suit require separate review.

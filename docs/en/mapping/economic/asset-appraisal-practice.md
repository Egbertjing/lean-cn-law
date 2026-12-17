## Asset appraisal practice, report signatures and contractual rights

The [Asset Appraisal Law of the People’s Republic of China](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4a57124de6414b9eb2db48bfcdaef0c3.html) was adopted on 2016-07-02 and took effect on 2016-12-01. The [NPC list of laws in force](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=20) lists the 2016 enactment. All 10 extracts match the fixed mirror `lexifina/china-law@8cfb75cf/法律/资产评估法`. The introductory lines of Articles 14 and 20 use an ASCII colon on the regulator’s page and a full-width colon in the mirror. Those lines are outside the extracts.

Law `cn_05_047` · Module and namespace `CnLaw.Semantics.Economic.AssetAppraisal.Practice`

| Provision | Facts and limits | Proofs |
| --- | --- | --- |
| 8(1), (2) | For a verified professional, passing the qualification exam establishes appraiser status. Classification in the other group requires confirmed non-passage, professional knowledge and practical experience. Unknown exam status or inconsistent evidence leaves the category open. | `appraiser_iff`, `other_iff`, `unresolved_iff` |
| 5 | A practising professional must have joined an institution and practise at exactly 1 institution. Confirmed failure to join defeats compliance even if the count is unknown. | `affiliation_iff`, `missing_count` |
| 14(1)(2) | Count distinct institutions at the same time. A count of 0 fails Article 5. Neither 0 nor 1 triggers the concurrent practice ban. The inclusive threshold covers both 2 and 3. | `concurrent_iff`, `practice_boundary` |
| 14(1)(5), (7) | Signing without handling the engagement triggers item 5. Even a professional who handled it triggers item 7 by signing a false report or one with a material omission. | `unhandled_iff`, `signature_iff` |
| 20(1)(6) | On the same report with a material omission, a professional’s signature triggers the personal prohibition even before the institution issues it. The institutional prohibition requires issuance. | `issue_iff`, `signed_before_issue` |
| 18 | If the client withholds required material or supplies it untruthfully, the institution may lawfully refuse the demand for performance. An unverified contractual relationship leaves both contractual rights unresolved. | `refusal_iff`, `parties_unverified` |
| 19 | Demanding a false report or otherwise unlawfully interfering with the result suffices. If required material is withheld and a false-report demand is ruled out, unresolved interference leaves the right to terminate open. | `termination_iff`, `withheld_only` |
| 30 | A client who objects to the report may ask the institution for an explanation. Each request is assessed separately. A request solely for reassessment remains unresolved. | `explanation_iff`, `other_request` |

Identity, actual participation, materiality and unlawful interference require external evidence. A failed or unresolved identity check leaves the assessment open. A negative result concerns only the cited condition. It establishes neither immunity nor the effect of a contract or report.

Existing models cover institutional staffing (15), assignment (24), methods and internal review (26), signatures and seals (27–28) and retention (29). This topic examines individual conduct and the parties’ rights separately.

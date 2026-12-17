## Military casualty benefits and insurance periods after discharge

[Military Insurance Law of the People's Republic of China](https://www.nhsa.gov.cn/art/2012/4/27/art_104_6421.html) · `cn_06_021` · Adopted 2012-04-27 · Effective 2012-07-01 · Checked 2026-12-17

Module `CnLaw.Semantics.Social.MilitaryInsurance.Benefits` · Namespace `CnLaw.Semantics.MilitaryInsurance.Benefits`

| Article | Conditions and limits | Theorems |
| --- | --- | --- |
| 7, 8 | War or duty can qualify either outcome. Illness alone falls outside Article 7 but can qualify disability subject to Article 10. Both tests remain undecided without a confirmed subject, event and consistent record. | `death_iff`, `disability_iff`, `illness_only`, `outside_case` |
| 9 | With the classification and corresponding standard determined under applicable rules, disability calculation also requires a rating. Missing evidence alone does not defeat eligibility. | `grade_matters` |
| 10(1.1–1.4) | Check causation for intentional crime, intoxication or drug use, self-injury or suicide, and other grounds prescribed by laws, administrative regulations or military regulations. Any established ground bars both benefits. All must be ruled out for clearance. | `exclusion_of_cause`, `exclusion_clear_iff`, `both_blocked` |
| 11 | A rated war or duty disability can trigger work injury benefits on recurrence after discharge and subsequent employment. Denying that employment while confirming recurrence after it leaves the case undecided. | `relapse_iff`, `inconsistent_relapse` |
| 16(1–2) | Post-discharge employee pension participation triggers military transfer of the relationship and funds and local continuation. Missing funds leave performance incomplete. The separate employee pension calculation still combines all three periods. | `transfer_complete_iff`, `pension_without_completion`, `pension_missing_iff` |
| 49 | Service counts as unemployment insurance contributions under this article upon post-discharge participation. Denial with positive later contributions is inconclusive. Omitting service preserves the sum only at zero service. | `participation_matters`, `inconsistent_contributions`, `unemployment_missing_iff`, `service_omitted_iff` |

The National Healthcare Security Administration text matches the mirror for these provisions. The [State Taxation Administration](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193024/content.html) marks the full text effective and uses a half-width colon after the introduction to Article 10. The model follows the healthcare administration’s full-width punctuation.

The caller verifies scope and record consistency. Cause, applicable additional grounds, rating and standards require external evidence. If intoxication is known but causation is unresolved and all other grounds are ruled out, exclusion remains undecided. Article 11 does not require prior insurance payment.

For each scheme, add pre-entry contributions, active service and post-discharge contributions in the same exact unit. A confirmed absence counts as zero. Any missing period or unconfirmed scope withholds the total. Article 16(2) calls for aggregation. Only Article 49 expressly deems service contributions in this comparison. No benefit amounts or entitlement to a pension or unemployment payment are determined.

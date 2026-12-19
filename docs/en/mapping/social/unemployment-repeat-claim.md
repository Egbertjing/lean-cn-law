## Checking unpaid unemployment benefits across successive returns to work

[Social Insurance Law](https://jiangsu.chinatax.gov.cn/art/2018/12/29/art_23636_1723.html), Article 46 (amended 2018-12-29, `cn_06_020`), [Unemployment Insurance Regulation](https://xzfg.moj.gov.cn/front/law/detail?LawID=517), Article 17 (State Council Order 258, effective 1999-01-22), and [Measures for Claiming and Paying Unemployment Benefits](https://rsj.liaoyuan.gov.cn/xxgk/zcwj/202605/t20260521_737509.html), Article 15(2) (third revision, 2024-06-14).

Module `CnLaw.Semantics.Social.UnemploymentInsurance.RepeatClaim` · Namespace `CnLaw.Semantics.UnemploymentRepeatClaim`

These checks cover ordinary claims after prior receipt, involuntary job loss, registration and a confirmed intention to seek work. The model combines periods under the Law. The Regulation and Measures permit combination. Local awards require independent evidence even when within national limits.

| Check | Test | Theorems |
| --- | --- | --- |
| Fresh contributions | After at least one year, validate the new award before adding the balance. With 59 new months, a 13-month award requires review. Reusing 12 past contribution months would let it pass. | `combined_record_iff`, `reused_credit_iff` |
| Return to work | Paid and unpaid months must sum to the capped award. Excess payments require review. | `next_balance_iff`, `overpayment_invalid_iff` |
| Short spell | When work resumed during receipt, both work and new contributions lasted less than a year and no new award was entered, only a positive balance can resume. | `short_resume_iff` |
| Using the uncapped sum | The overstatement equals the smaller of the previous excess and the room below the new cap. At the cap, totals alone cannot reveal it. | `excess_visible_iff`, `carried_excess_exact` |

A balance of 14 months plus 12 new months yields 24 after capping. Five paid months leave 19. Recording 21 instead raises the next total from 23 to 24 with four new months. With five new months both totals are 24. This synthetic test cannot establish duplicate entries without actual records.

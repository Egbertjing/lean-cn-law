## After a timely complaint, was the investigation completed on time?

Articles 20(1)–(2) and 17 of the [Regulations on Labor Security Inspection](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=128) (State Council Order 423, issued 1 November 2004, effective 1 December 2004) govern separate periods. The [joint review](../../../../CnLaw/Semantics/Social/LaborInspection/JointReview.lean) retains both findings.

Suppose a violation occurred on 29 February 2020. There was no departmental discovery or report. The first complaint came on 1 March 2022. The case was then opened and the investigation completed before review. The existing Article 20 model includes the second calendar anniversary, clips a missing date to month end and applies no further adjustment.

| Verified facts | Article 20 | Article 17 |
|---|---|---|
| One-off violation, completion on working day 60 | Time-barred | Timely |
| Continuous or continuing violation ending 1 March 2020, same duration | No bar under this article | Timely |
| Same end date, completion on working day 75, complex case, actual 30-working-day extension, approval by the head of the labor security department unknown | No bar under this article | Unresolved. Timely with approval, late without it |

Under `basic_review` and `timely_event_overrun`, completion within 60 working days leaves the time bar to be checked independently. Timely discovery, a report or a complaint cannot make completion beyond 90 working days timely. A late complaint record alone cannot rule out an earlier complaint. Under `pending_iff`, timeliness is unresolved exactly on working days 61–90 when no extension condition is disproved and at least one remains unknown. `agrees_with_verified` proves agreement with the existing investigation model on fully verified facts.

Working days from case opening are counted externally. The model leaves classification of conduct, complaint acceptance, penalty validity, wage recovery and arbitration limitation periods outside its scope.

`review_limitation` and `review_completion` preserve both results for all inputs. `review_extension` gives the pair on working days 61 through 90. For a leap-day event and a first complaint on the second anniversary, the time bar does not apply. If the case was complex and an extension actually occurred, completion on day 76 is unresolved, timely or late according to whether approval is unknown, given or refused.

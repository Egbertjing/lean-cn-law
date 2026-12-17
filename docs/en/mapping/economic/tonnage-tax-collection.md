## Vessel tonnage tax from port entry to recovery

The [PRC Vessel Tonnage Tax Law](https://gss.mof.gov.cn/gszhs/falvlagui/202012/t20201231_3638669.htm) (`cn_05_051`) first took effect on 2018-07-01. The [2018-10-26 amendment is listed as effective](https://www.sh.msa.gov.cn/hsfg/content.jspx?cid=79A689D4F7AC3229E0533A0820C6BA3C). On 2026-12-17 the cited text matched the pinned mirror `lexifina/china-law@8cfb75cf/法律/船舶吨税法`. No later amendment was found in the search covering dates after 2026-08-28. The [2026-11-06 decision](https://www.sh.msa.gov.cn/hsfg/content.jspx?cid=5FF7C5BF513041BEE0630B4F0AC65B5F) does not amend this law.

Module and namespace `CnLaw.Semantics.Economic.TonnageTax.Collection`.

| Provision | Test and limits | Proof |
| --- | --- | --- |
| 1.1 | A voyage must originate at a port outside China and enter a domestic port. Exemptions are assessed separately. | `voyage_iff` |
| 3.1–3 | Chinese registration suffices for preference. Alternatively, the flag state or region must have signed a treaty or agreement with China granting reciprocal most-favoured-nation treatment for vessel taxes and fees. Only other confirmed taxable vessels receive the ordinary rate. | `rate_routes`, `rate_pending` |
| 4.2 | Each declaration by the person responsible for a taxable vessel requires a separate check. A valid choice consists of one distinct term listed in the schedule. Unconfirmed capacity or a missing list leaves the result open. | `one_only`, `choice_subject` |
| 8.1 | Accrual falls on the entry date for a confirmed taxable voyage. Invalid dates yield no date. | `entry_day` |
| 10.1.1 | During the licence term a repair day counts under item 1 only without passenger or cargo transfers. The daily test also covers refuge, quarantine and alteration. | `repair_day` |
| 14.1 | A change in net tonnage caused by repair or alteration during the term preserves validity. Evidence is required at clearance. Cargo handling defeats the daily extension under Article 10 item 1 while validity continues. | `proof_at_clearance`, `valid_without_extension` |
| 12.1 | Counting from Customs’ issue of the payment voucher, days 14 and 15 are timely. Day 16 incurs 1 day of charges at 5/10000 of arrears per day through settlement. | `payment_limits`, `timely_iff`, `late_amount` |
| 17.1 | Once Customs discovers a shortfall or omission, collection is normally mandatory within 1 year of the due date. If the vessel’s violation caused it, Customs may recover within 3 years with a daily charge of 5/10000 of the shortfall from the due date. Both windows include their last day. | `recovery_pending`, `recovery_edges`, `distinct_clocks` |
| 17.2 | After Customs discovers excess collection, the 24-hour notice period includes second 86400. The combined test also requires interest at the bank’s demand deposit rate for the same period. | `refund_edges` |

Article 4 tests one choice per filing. Eligibility under the schedule is supplied externally. Article 8 covers the entry day only, leaving renewal aside. Article 10 covers item 1 only, excluding requisition and documentary checks. The existing Article 9 exemption proof remains separate. Article 17 covers paragraphs 1 and 2 only. Vessel-initiated claims and steps after receipt of notice are outside scope.

Article 12 assumes a single settlement with unchanged principal. External counting and rollover rules place the last timely day at index 15. Each subsequent day counts towards arrears. Principal is in fen and charges retain precision of 1/10000 fen without settlement rounding. Payment of 10000 fen on day 17 incurs 2 days of charges totalling 10 fen.

Article 17 takes a nonnegative day offset from the due date to Customs’ action. Start-day inclusion, holiday policy and calendar require external determination. Excluding the first day with no rollover, 367 days after 2023-03-01 the ordinary window has closed while the violation window remains open. If causation is uncertain, authority to recover remains unresolved in this example. Recovery charges require separate confirmation of lawful recovery and chargeable days. There is no automatic addition to Article 12 charges. Unconfirmed taxable status or capacity does not establish an exemption.

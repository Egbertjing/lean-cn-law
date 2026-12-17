## Arbitration agreements, foreign-related tribunals and award review

[Arbitration Law of the People’s Republic of China](https://www.jingyuan.gov.cn/zfxxgk/bmhxzxxgk/bmdw/rlzyhshbzj/fdzdgknr/lzyj/zcfg/art/2025/art_a4a3102929594a33a0352cbcbc1eb04a.html), revised 2025-09-12 and effective 2026-03-01 under Article 96. The cited passages in the Jingyuan county government text match the pinned mirror `lexifina/china-law@8cfb75cf/法律/仲裁法`.

`CnLaw.Semantics.Procedural.Arbitration.ForeignReview` (`cn_09_004`)

| Article | Test and limits | Proof |
| --- | --- | --- |
| 27(1,3) | A contract clause or another written agreement before or after the dispute suffices for form. Deemed existence requires an assertion on application, no denial before the first hearing, a tribunal prompt and a record. Silence alone falls short. | `distinct_bases`, `deemed_iff` |
| 72 | Count 3 calendar months from receipt. Missing or invalid receipt gives no end date. A missing, invalid or non-later filing date leaves the comparison open. The day before and the last day are within the unadjusted period. The next day exceeds it. | `missing_end`, `period_unknown`, `period_order`, `period_edges` |
| 81(2) | Absent a clear seat agreement, consult the agreed rules. Only if they contain no provision does the tribunal choose in light of the circumstances and convenience of dispute resolution. Unknown rules leave that authority unresolved. | `tribunal_last`, `seat_priority` |
| 82(1) | For a two-party dispute check the foreign element and written agreement. Maritime disputes need no registration test. Otherwise check each enterprise against the statutory areas. The ad hoc route also requires a Chinese seat, qualified members and adherence to agreed rules. Deemed existence alone supplies no proof of writing. | `enterprise_iff`, `special_iff`, `deemed_without_writing` |
| 82(1) | For a tribunal constituted under this route, count from the following day through the 3rd working day. File party names, seat, composition and rules with the arbitration association. Insufficient calendar data leaves timing unresolved. | `filing_iff`, `filing_unknown`, `filing_edges` |
| 83(1,2) | A party must prove a ground verified by a collegiate court panel. Lack of agreement, notice or hearing defects, composition or procedure contrary to rules, or excess of scope or authority can suffice. Other causes preventing presentation must be beyond the respondent’s responsibility. A court finding against the award on public interest grounds independently requires annulment. | `grounds_iff`, `annul_iff` |
| 84(1,2) | Refusal of enforcement imports Article 83(1) with the respondent bearing proof. A different or unverified role leaves this route unresolved. The independent public interest test concerns enforcement of the award. | `refusal_iff`, `different_roles` |

Article 27 covers form and deemed existence only. Court priority under Article 31 already has a proof. Articles 28 and 42–49 are not registered again. Article 81 covers seat selection order only. Article 82 excludes interim measures and consequences of incomplete filing. Other areas require national designation. Check each party separately. Unverified or conflicting evidence is unknown. Pair proof and verification for the same specific ground in the same proceeding. Failure to establish a ground does not compel dismissal or enforcement.

Article 72 excludes the starting day and uses month end if no corresponding date exists. Holiday extensions and transit are outside this calculation. From 2026-11-30 to 2027-02-28 is 90 days, while 2026-05-01 to 2026-08-01 is 92 days. The earlier 90-day approximation cannot replace calendar months. Filing uses an external workday schedule. Filing on or before formation remains unresolved.

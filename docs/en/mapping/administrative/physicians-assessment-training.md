## When may a physician resume practice after failing a periodic assessment?

Module `CnLaw.Semantics.Administrative.Physicians.AssessmentTraining`, namespace `CnLaw.Semantics.Physicians.AssessmentTraining`.

The [Physicians Law of the People's Republic of China](https://wjw.beijing.gov.cn/zwgk_20040/zcwj2022/flfg/202304/t20230407_2992842.html) (`cn_04_076`) was adopted on 2021-08-20 and took effect on 2022-03-01. The Beijing Municipal Health Commission lists it as effective. Quoted passages match the pinned mirror `lexifina/china-law@8cfb75cf/法律/医师法`. The [2026-11-06 decision amending fifteen laws](https://www.sh.msa.gov.cn/hsfg/content.jspx?cid=5FF7C5BF513041BEE0630B4F0AC65B5F) did not affect this law. A search for amendments after 2026-08-28 found no change to it.

Residency completion, expansion of practice scope and periodic assessment involve separate evaluations. A passing residency result cannot establish permission to resume practice if suspension has expired but the reassessment result is unknown.

| Provision | Question and boundary | Proof |
| --- | --- | --- |
| 14(3) | The ordinary route to expanding scope requires relevant training and a passing assessment. Even with both, reliance on this route remains open if special qualifications under a law or administrative regulation apply or their applicability is unknown. | `physician_expansion_route`, `physician_special_reserved` |
| 24(1) | Concealing, forging or altering medical records or related materials each triggers the prohibition. Destruction also requires a finding that it was unauthorized. | `physician_records_prohibition` |
| 24(2) | A truthful medical certificate is still prohibited if unrelated to the scope of practice or inconsistent with the practice category. Falsity alone also suffices. | `physician_certificate_prohibition` |
| 38(1) | The national residency system and incentives for clinical teaching must be accompanied by benefits during training, strict process management and rigorous final assessment. | `physician_residency_safeguards` |
| 40(1) | A healthcare institution must allocate staff reasonably and ensure continuing medical education for its physicians under both the applicable rules and the plan. Following the plan alone is insufficient. | `physician_education_guarantee` |
| 42(2) | A health authority at or above county level can assess directly. A healthcare institution or professional organization needs its delegation. Simplification requires lengthy practice and no adverse conduct record. It gives no exemption. | `physician_assessor_authority`, `physician_simplification_conditions` |
| 42(2) | The cycle is 3 years, calculated as 36 calendar months. Neither 2 nor 4 years qualifies. An invalid reference date yields no date. | `physician_cycle_exact`, `physician_cycle_neighbors` |
| 42(3) | The delegate must report the result for filing to the health authority that granted registration. Reporting only elsewhere does not suffice. | `physician_result_recipient` |
| 42(4) | The range includes both endpoints. For whole months, 2 and 7 fall outside, while 3, 4, 5 and 6 qualify. An invalid reference date also yields no expiry date. | `physician_pause_exact`, `physician_pause_neighbors` |
| 42(4) | On failure, the health authority at or above county level must order suspension and require relevant professional training. A valid term cannot compensate for omitted training. | `physician_order_requirements`, `physician_training_not_optional` |
| 42(4) | After actual suspension for this failure, reassessment is due on expiry. An early result cannot establish permission. On or after expiry, a pass establishes permission under this clause. Invalid dates or unconfirmed suspension leave both issues open. | `physician_retest_sequence`, `physician_retest_invalid`, `physician_retest_timing`, `physician_due_on_anniversary` |
| 49(3) | Obstruction of lawful practice and disruption of normal work or life are independent grounds. The second prohibition requires a qualifying means, such as insult, defamation, threats or beating, and infringement of dignity or personal safety. | `physician_interference_routes` |

### Assumptions and unresolved facts

- Each check concerns one matter and only the conditions listed. Status, delegation, conduct and results require external verification. Missing or conflicting evidence leaves the affected fact unresolved. Conflicting identification as both the direct authority and an eligible delegate leaves authority and filing performance unresolved. Delegate eligibility is checked separately. Filing performance remains open without confirmed eligibility. Other means under Article 49 also require external classification.
- Add calendar months to a verified reference date, using the last day if the target month lacks a matching day. The model takes the resulting date as the first day of maturity. For example, 2023-11-30 plus 3 months gives 2024-02-29. Passing a day earlier cannot establish permission. The calculation does not determine the order's start time or exclude fractional terms. Training is checked separately. The model adds no requirement to prove completion after passing reassessment.
- The [existing registration and practice model](physicians-practice.md) covers Article 15 on practice at multiple institutions. That provision requires relevant formalities. Article 42(3) concerns filing assessment results. A second failure implicates Article 17(1)(4). This model only denies the Article 42 route and makes no decision on cancellation or penalties.

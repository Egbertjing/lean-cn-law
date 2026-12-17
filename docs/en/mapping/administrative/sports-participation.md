## School exercise and remedies in sports disputes

[Sports Law of the People’s Republic of China](https://www.sport.gov.cn/n10503/c24405484/content.html) · cn_04_025 · revised 2022-06-24 · effective 2023-01-01 · checked 2026-12-17

Module `CnLaw.Semantics.Administrative.Sports.Participation` · namespace `CnLaw.Semantics.Sports.Participation`

| Provision | Conditions and effects | Proofs |
| --- | --- | --- |
| 26.1 | Schools must provide the full prescribed PE curriculum and protect class time. Meeting the daily exercise minimum cannot cure a diverted class. | `classes_iff` |
| 27.1 | On-campus extracurricular sport must enter the teaching plan and align with PE content. Schools must also ensure at least 1 hour of daily exercise for students while at school. In whole seconds, 3599 falls short and 3600 and 3601 qualify. Missing duration leaves the time test open. | `exercise_iff`, `missing_duration`, `duration_edges` |
| 92.1–2 | A challenge to a listed management decision, an athlete registration or transfer dispute, or another competitive sport dispute can qualify. Arbitrability under the Arbitration Law or a labour dispute under the Labour Dispute Mediation and Arbitration Law independently excludes jurisdiction. Separately check a basis such as an agreement, charter or event rules. | `screening_iff`, `exclusion_controls` |
| 95.2 | After a positive Article 92 screen, absence of an internal mechanism or failure to handle the matter promptly opens this route. Unknown availability does not establish absence. Timely handling closes only this route. | `internal_iff`, `unknown_mechanism` |
| 96.1 | For a challenge to a decision of a sports social organisation, athlete management unit or event organiser, or to an internal outcome, count from receipt of that document. Days 20 and 21 qualify and day 22 exceeds the limit. No finding of lateness without an established trigger and count. | `challenge_iff`, `challenge_unknown`, `challenge_edges` |
| 98.1 | Any of six grounds suffices. They concern error in applying law or regulations, lack of jurisdiction, a composition or procedural breach capable of affecting fairness, forged evidence relied on, concealment by the other party of evidence capable of affecting fairness, and listed arbitrator misconduct in the case. Either Article 92 exclusion establishes the jurisdictional ground for the same matter. | `ground_iff`, `excluded_award` |
| 98.1 | The party must apply to the intermediate people’s court where the sports arbitration commission is located. From receipt of the award, days 29 and 30 qualify and day 31 exceeds the limit. Missing days leave timing unresolved. | `petition_iff`, `petition_edges`, `missing_award_time` |
| 98.2 | The court must set aside the award if a collegiate panel verifies any listed ground or the court finds a violation of the public interest. The latter finding suffices even when all six grounds fail. | `public_interest` |

The daily test covers students, including primary and secondary pupils. School performance alone establishes no arbitration jurisdiction. For Article 92(1)(1), verify the issuer, the anti-doping or other management rule, the decision and the challenge together. The examples of sanctions remain open. For a registration dispute with a valid basis and no Arbitration Law exclusion, unresolved labour status leaves jurisdiction open.

Use one party, matter and receipt per time test. Supply legally counted days, with 0 for the receipt day and inclusive upper limits. [Sports Arbitration Rules](https://www.sport.gov.cn/gdnps/files/c26011408/26015072.pdf), Articles 8, 13 and 14, address counting from the following day, applications and internal handling. Check extensions and court deadlines separately. The model computes no calendar dates, predicts no acceptance and omits the renewed proceedings under Article 98(3).

Compared with `lexifina/china-law@8cfb75cf/法律/体育法`, the official introduction to Article 98(1) ends in “申请撤销裁决：” where the mirror has “申请撤销裁决:”. The model uses the official full-width colon. Other quoted passages match the pinned text apart from layout.

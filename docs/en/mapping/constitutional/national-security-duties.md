## National security decisions, review powers and limits on restrictions

[National Security Law of the People’s Republic of China](https://www.szns.gov.cn/xxgk/bmxxgk/qsfj/xxgk/zcfg/zcfgjgfxwj/content/post_10698811.html) · cn_02_040 · effective 2015-07-01 · [validity record](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201507/t20150727_781243.html). The cited text matches the pinned mirror.

Module `CnLaw.Semantics.Constitutional.NationalSecurity.Duties` · namespace `CnLaw.Semantics.NationalSecurity.Duties`

| Article | Conditions and limits | Proofs |
| --- | --- | --- |
| 35.1–2 | The National People’s Congress (NPC) decides questions of war and peace. Its Standing Committee may decide on a declaration of war during an NPC recess given armed attack or the need to fulfil a treaty on joint defence against aggression. | `war_roles` |
| 35.2, 37 | The Standing Committee decides on a state of emergency nationwide or in individual provinces, autonomous regions or municipalities as a whole. The State Council decides for parts of such units under law. Unknown territory leaves jurisdiction open. | `territorial_split`, `unknown_area` |
| 64 | An exceptionally serious event must endanger national security. Check the specific need, allocation of powers, remaining authority and procedure. Partial mobilization still goes to the Standing Committee even though an emergency in part of a provincial unit goes to the State Council. | `regional_area_decision`, `no_area_no_routing`, `mobilization_needs`, `outside_deciders` |
| 36 | For a presidential declaration or mobilization order, check for a valid prior NPC or Standing Committee decision supporting that act. A State Council decision alone does not satisfy this test. | `matching_basis`, `council_alone` |
| 38 | The Central Military Commission’s unified command clause requires both military action and a national security purpose. It does not establish decision-making authority under Article 64. | `command_not_decision` |
| 40.1–2 | Local people’s congresses and their standing committees ensure observance and implementation within their jurisdictions. The county-level minimum applies only to standing committees. Local government management requires territorial and legal grounds. | `county_qualifier`, `separate_management` |
| 59 | Foreign investment, specified items, key technologies, network information technology products or services, construction projects involving national security, and other major matters or activities all require actual or potential impact. Significance in the residual category needs evidence. | `review_iff`, `residual_risk` |
| 60 | After confirming scope and central department status, check separate statutory or administrative regulatory authority to decide and to give an opinion. Evidence of the latter leaves the former dependent on its own evidence. | `decision_iff`, `opinion_only` |
| 83 | When national security work requires special measures restricting citizens’ rights and freedoms, lawful conduct and compliance with the limit of actual need are both required. The combined test remains visible when applicability is uncertain. | `restrictions_iff`, `need_limit` |

Read with [the 2018 Constitution](https://www.cac.gov.cn/2018-03/22/c_1122572643.htm), Articles 67(19)–(21), 80 and 89(16). For each matter, use the same territory and stage. Enter unresolved or conflicting evidence as undetermined. An actor outside the branch leaves the result open. A failed condition concerns only that test.

The model leaves specific procedures, the content of prior decisions, sector-specific review authority and the actual limit of need to external evidence. It does not decide how supervision is allocated under Article 60, confer powers under Article 83 or revisit protection and benefits under Articles 80–81. Independent comparison with extracted rules and legal review remain pending.

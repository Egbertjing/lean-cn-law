## Drug testing, community treatment and decisions on compulsory isolation

[Anti-Drug Law of the People’s Republic of China](https://xz.spb.gov.cn/xzyzglj/c100065/c100066/202306/18b41a8d9a364a7f95e8ca43b44051d6.shtml), adopted 2007-12-29, effective 2008-06-01. The [NPC list of effective laws](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=14) identifies the 2007 text. The quoted passages match the repository mirror.

Module `CnLaw.Semantics.Administrative.DrugControl.Treatment` · Namespace `CnLaw.Semantics.DrugControl.Treatment` · `cn_04_051`

| Provision | Conditions and limits | Proofs |
| --- | --- | --- |
| 32(1) | Police may conduct necessary testing of suspected users. Compulsion also requires refusal and approval by the head of a public security organ at county level or above or its dispatched agency. Refusal alone leaves unresolved approval pending. | `forced_test_iff`, `approval_pending` |
| 33(1)–(2) | Community treatment lasts exactly 36 calendar months. Neither 35 nor 37 months qualifies, nor do 36 months plus extra days. An alternative to the registered domicile must be the current place of residence with a fixed abode. | `exact_term`, `plan_iff` |
| 35(2) | A serious breach or renewed use during community treatment requires participating staff to report promptly to police. A serious breach also counts under Article 38. Reporting alone does not impose isolation. | `report_iff`, `breach_link` |
| 38(1)–(2) | Addiction plus refusal of community treatment, use during it, serious breach or subsequent relapse supplies the factual basis under paragraph 1. Item 2 has no separate repeat-use test. Severe addiction combined with difficulty overcoming it through community treatment separately permits a direct police decision. | `listed_iff`, `direct_without_list` |
| 38(1)(4) | Pending legal review. Relapse after community treatment alone satisfies an either-history reading but fails a both-histories reading. With addiction confirmed and all other grounds negated, uncertainty on this item leaves paragraph 1 unresolved. | `history_difference` |
| 39(1)–(2) | Pregnancy precludes compulsory isolation despite a listed ground. For a woman currently nursing her own child, the age test holds at 11 completed months and fails at 12 or 13. | `pregnancy_overrides`, `nursing_limit` |
| 39(1)–(2) | Absent other protection, non-application is discretionary at 15 but this discretion ends at 16 and remains unavailable at 17. Non-application under paragraph 1 leads to community treatment. Unconfirmed addiction leaves referral unresolved. Lack of referral does not mandate isolation. | `discretion_limit`, `unknown_ages`, `outside_scope` |
| 40(1) | Police must prepare the decision document and serve the person before enforcement. Simultaneous service fails. A service record contradicting confirmed non-preparation leaves the result unresolved. | `before_execution`, `service_evidence` |

[Regulations on Drug Rehabilitation](https://xzfg.moj.gov.cn/front/law/detail?LawID=1852) (revised 2026-10-29), Articles 20–21 and 25–26, provide context for serious breach, reporting and competent authorities. The model takes those findings externally. It neither infers addiction from testing nor decides actual jurisdiction. Conflicting evidence is entered as unknown. Both readings of Article 38(1)(4) await review and neither is adopted. This comparison establishes no legislative defect.

The term check uses completed calendar months and any remainder. It does not compute dates. The existing `DrugControl.Release` module covers Article 47 (2 years plus up to 1 year of extension) and Article 48 (up to 3 years of community rehabilitation after release). Article 33 sets a fixed 3-year term for a different measure. Voluntary admission under Article 38(3) and notifications under Article 40 are outside this model.

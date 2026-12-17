## Veterans’ reporting, employment and benefit decisions

[Law of the People’s Republic of China on the Protection of Veterans](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202609/t20260930_4887184.html) · `cn_06_026` · adopted 2020-11-11 · effective 2021-01-01

The [NPC list of laws in force](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=24) identifies the 2020 text. On 2026-12-17 the cited passages matched the repository snapshot and the Beijing municipal government text.

Module `CnLaw.Semantics.Social.VeteransProtection.Support` · Namespace `CnLaw.Semantics.VeteransProtection.Support`

| Provision | Conditions and limits | Theorems |
| --- | --- | --- |
| 14.1 | A veteran must report with military proof of discharge to the competent department at the placement destination. The first and last permissible days count. Outside that interval the report fails this test. Unconfirmed status, reversed bounds or missing dates leave it unresolved. | `report_iff`, `report_edges`, `report_last`, `report_unresolved` |
| 15.1 | A card is confirmed outstanding at reception only if the competent department received the veteran and had not issued the card then. Proper reporting alone does not establish reception. | `pending_iff` |
| 16.1–2 | Timely transfer of the personnel file by the service unit to the local department at discharge leaves a separate question open. Did that department duly receive, keep and forward the file to the relevant unit? Each step needs evidence. | `files_iff`, `separate_records` |
| 26.1–3 | For transferred officers and sergeants or conscripts assigned jobs, receiving government organs, mass organizations and public institutions must provide staffing guarantees. State enterprises must sign employment contracts and secure corresponding benefits. Priority in lawful layoffs is assessed separately for veterans received through transfer or job assignment. | `placement_split`, `placement_unknown`, `retention_iff` |
| 42.1 | Only the first sentence is modeled. The listed employers may relax age and education requirements appropriately when recruiting veterans. An unresolved comparison with other candidates leaves priority open while the scope of relaxation remains known. No waiver of years of experience follows. | `hiring_split`, `hiring_unknown` |
| 44.1 | Add service time and post-discharge time at the current employer in the same exact unit. A recorded 0 preserves the service total, 1 adds one unit, and missing employment time leaves only verified service credit. | `credit_iff`, `credit_missing`, `credit_zero` |
| 78.1 | Cancellation and recovery of unlawful gains by the local department at county level or above require deception and benefits obtained through it. Denial of deception paired with an affirmative causal claim remains unresolved. | `fraud_iff`, `fraud_evidence` |
| 79.1–2 | Even with a violation or crime established, suspension, reduction and cancellation each require a basis under national rules. A veteran contesting such a provincial department decision may seek administrative reconsideration or bring administrative proceedings even when the substantive basis remains unverified. | `treatment_iff`, `challenge_iff`, `review_without_basis` |

[Regulations on Veterans’ Placement, Article 51](https://www.mee.gov.cn/zcwj/gwywj/202408/t20240802_1083259.shtml) distinguish placement routes. The 30-day period for self-employed placement of sergeants and conscripts runs from approval of discharge. The model accepts verified day indices and leaves calendar computation and consequences of delay outside its scope.

Each inquiry concerns the same person and event. Supply unknown values for unverified or conflicting classifications. A negative result addresses only the stated condition. Articles 78–79 supply no automatic split between current-year and remaining benefits based on sentencing or disciplinary demotion. The model leaves duration, filing and disciplinary sanctions outside its scope. Articles 21–23 and 27 remain in `RetirementPay`.

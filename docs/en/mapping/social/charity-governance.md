## Charity governance and filing duties

[Charity Law of the People’s Republic of China](https://mzt.fj.gov.cn/mgj/flfg/202409/t20240906_6513071.htm) · `cn_06_024` · amended 2023-12-29, [effective 2024-09-05](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=99528)

Module `CnLaw.Semantics.Social.Charity.Governance` · namespace `CnLaw.Semantics.Charity.Governance`

| Provision | Conditions and consequences | Proofs |
| --- | --- | --- |
| 9, 10.1 | All seven conditions must hold for new registration. If only the last is unresolved, both grant with public notice and refusal with written reasons remain unresolved. | `grant_iff`, `residual_condition` |
| 10.1, 10.3 | Day 30 from acceptance is timely. From day 31 check special need, approval by the State Council’s civil affairs department, appropriateness and actual extension. An extra 60 days can cover day 90. An extra 61 exceeds the cap. Day 91 or later is always late. | `ordinary_days`, `extension_iff`, `missing_extension`, `outer_limit` |
| 14.2 | For a founder, major donor or manager dealing with the organization, disclosure does not excuse participation in the decision. Both findings remain unresolved for an unknown or out-of-scope role. | `independent_duties`, `outside_roles` |
| 16.1.2, 16.1.3 | For a sentence for an intentional crime, count from completion of punishment. For a former head, count from revocation of the organization’s registration certificate or its suppression. Either ground suffices. | `separate_clocks`, `unknown_start`, `both_starts_missing` |
| 18.3 | The recipient of liquidation assets must be a charity with the same or a similar purpose. Follow the charter if it provides for transfer. Otherwise the registering civil affairs department must oversee transfer and give public notice. An eligible recipient alone cannot resolve an unknown charter. | `transfer_iff`, `uncertain_charter` |
| 45.1 | The trustee files the relevant documents with the local civil affairs department at county level or above. Day 7 from signing is timely and day 8 is late. | `initial_iff` |
| 48 | Breach or difficulty performing duties permits the settlor to replace the trustee. Refiling arises only upon replacement. The new trustee reports the change to the original filing department. Day 7 from replacement is timely and day 8 is late. | `change_grounds`, `refiling_iff`, `power_without_change`, `missing_filing_days` |
| 73 | The special duty to file the plan after launch requires public fundraising in response to a major emergency and inability to file beforehand. Day 10 after launch is timely and day 11 is late. | `emergency_iff`, `missing_supplement` |

The model takes legally counted days after calendar adjustments as external facts. “Within” and “must not exceed” include the endpoint. Missing counts remain unresolved, though independent facts can settle a result. For example, denial of approval rules out reliance on an extension even if its length is unknown. Article 10 covers new registration only.

Article 16 treats “not exceeding five years” as including the last day. The input is a signed day offset from that externally verified date (−1, 0, +1). Before the clock starts or when its start is unknown, timing remains unresolved. This test does not decide eligibility during imprisonment or probation, or assess items 1 and 4.

Each test concerns one case and the actors specified above. Conflicting evidence on a fact must be supplied as unresolved. The two trustee filings have separate clocks and recipients. Neither tax treatment nor the validity of replacement is inferred. Independent comparison against extracted rules and legal review remain pending.

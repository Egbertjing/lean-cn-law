---

## Budget support, financing and payment for small and medium-sized enterprises

The [SME Promotion Law of the People’s Republic of China](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250306_1958895.html) (cn_05_033) was revised on 2017-09-01 and took effect on 2018-01-01. On 2026-12-17 the quotations from all 8 paragraphs on the National Bureau of Statistics website matched the pinned text at `lexifina/china-law@8cfb75cf/法律/中小企业促进法`. The [list of laws in force](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html) lists this revision. No amendment or repeal was found after 2026-08-28.

The module and namespace are `CnLaw.Semantics.Economic.SMESupport.FundingAndPayment`. The first column gives article and paragraph. Actor status, business scope, performance and causation require external evidence. Unknown facts remain unresolved. An actor outside the specified class receives no finding of exemption.

| Provision | Result and limits | Theorems |
| --- | --- | --- |
| 8.1, 8.2 | The central budget must include both an SME budget line and dedicated funding. Local governments at or above county level must allocate funds in their own budgets. Performance also depends on local circumstances. | `central_both`, `local_performance` |
| 10.2 | A qualifying local government, including at county level, may establish a development fund even if it omitted the allocation. Permission imposes no duty to establish a fund. | `permission_despite_omission`, `local_scope` |
| 16.2 | For national policy financial institutions, the test asks whether they provide SME financial services in multiple forms within their business scope. It implies no entitlement to a particular loan. | `service_requirements`, `service_actor` |
| 20.1 | When an SME applies for secured financing against a receivable, the payer of that receivable must promptly confirm the debt relationship. Uncertain timing cannot establish delay. | `confirmation_missed`, `timing_unknown` |
| 40.2 | Deduct goods and services SMEs cannot supply from the department’s annual government procurement project budget. Reserve at least 30% of the balance for SMEs and at least 60% of the actual SME reservation for small and micro enterprises. Cross multiplication in fen includes both endpoints and tests 1 fen on either side. | `both_shares`, `annual_edges`, `inner_edges` |
| 40.2 | A missing report, no positive balance, or either reservation exceeding its parent amount leaves both tests unresolved. With a positive balance and zero reserved, the first fails and the second remains unresolved. | `unusable_report`, `zero_reserved`, `fixed_eighteen` |
| 53.1, 53.2 | If a state organ, public institution or large enterprise owes an SME overdue payment in breach of contract for goods, works or services, the SME can demand payment. Compensation additionally requires loss caused by the delay. Timely confirmation can coexist with default. Both claims remain unresolved if paragraph 1 is unproven. | `default_elements`, `outside_or_unknown`, `independent_loss`, `confirmation_and_default` |

With an eligible budget of 100 yuan and 18 yuan reserved for small and micro enterprises, increasing the SME reservation from 30 to 40 yuan lowers their share from 60% to 45%. This disproves a fixed 18% test against the annual base. In a budget of 101 fen with reservations of 30 and 18 fen, increasing the exclusion from 0 to 1 fen changes the first test from failure to success.

The exclusion and both reservations must use consistent project data. Deduction implements the exception as read here. Individual projects require separate review under [Articles 6 to 8 of the procurement measures](https://gks.mof.gov.cn/guizhangzhidu/202012/P020201228514483258334.pdf). [Article 16 paragraph 2 of the SME payment regulations](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_1dec471c11084d128a63d746383b6139.html) gives specified payers 30 days from the SME’s request to confirm the debt. This model neither computes that deadline nor extends it to all payers. See the [existing topic on inspections and charges](sme-inspections-and-charges.md).

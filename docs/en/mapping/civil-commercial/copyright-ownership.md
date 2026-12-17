---

## Copyright ownership, exhibition of originals and uses without permission

[Copyright Law of the People’s Republic of China](https://wb.flk.npc.gov.cn/flfg/PDF/3d00c03d87cf4863878081a3e1b54638.pdf) (`cn_03_004`), [amended in 2020](https://www.ncac.gov.cn/xxfb/ywxx/202011/t20201112_47358.html), effective 2021-06-01. The [NPC list of laws in force](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf) identifies this edition. The 7 articles match the pinned mirror `lexifina/china-law@8cfb75cf/法律/著作权法`.

New module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.CopyrightOwnership`. The first 2 rows register existing proofs from `JointWork` and `EmploymentWork` in the same directory. The remaining rows give new proofs, limited to the questions shown.

| Provision | Facts and effects | Theorems |
| --- | --- | --- |
| 14(2) | When coauthors cannot agree and there is no proper reason to object, one may not block another’s exercise of rights. Assignment, exclusive licensing and pledging are excluded. | `cannot_block_iff`, `text_difference` |
| 18(1)–(2) | For an ordinary work made in the course of employment, the author holds copyright and the employer has priority within its business. In special cases the author retains attribution and the employer holds the other rights. The resources route also requires a qualifying work and employer responsibility. | `ordinary_iff`, `split_iff` |
| 18(1) | For the author of an ordinary employment work, licensing a third party within 2 years of delivery is barred here if the mode matches the employer’s use and consent is absent. Missing classification, invalid dates or a missing final-day clock leave the result open. | `unknown_work`, `ordinary_bar`, `anniversary`, `closing_minute`, `invalid_delivery` |
| 19 | The commissioned creator takes by default if there is no contract or no clear allocation. Unknown terms, a missing holder under clear terms, or a named contractual holder despite a finding of no clear terms leave ownership unresolved. | `commission_owner`, `commission_pending` |
| 20(1)–(2) | Transfer of the original alone leaves other rights unchanged. Its owner holds the exhibition right for fine art and photographs. The publication-right defence separately checks transfer by the author while unpublished and exhibition of that original by the transferee. | `transferred_commission`, `display_only`, `exhibition_iff` |
| 24(1.9), 24(1.12) | Both routes require publication. Free performance requires no audience charge, no performer pay and no profit motive. Accessible provision must reach persons with reading disabilities in a form they can perceive. Both routes check author and title credits, normal use and absence of unreasonable prejudice to legitimate interests. | `performance_iff`, `accessible_iff`, `independent_limits` |
| 42(2) | For a sound recording of another’s musical work already lawfully recorded by another, absence of an opt-out permits recording without permission subject to remuneration. A prohibition by the copyright holder bars use under this route. | `recording_routes` |
| 46(1)–(2) | Radio and television stations need permission to broadcast another’s unpublished work. Publication removes this requirement. Payment remains due under this article even when publication is unresolved. | `broadcast_fee`, `unresolved_use` |

[Implementing Regulations](https://xzfg.moj.gov.cn/law/download?LawID=598&t=1780015724168&type=pdf) (effective 2013-03-01), article 9, lists only assignment for inseparable works. The existing comparison identifies exclusive licensing and pledging as textual differences. The current statute governs the exercise test. Exclusion alone does not establish invalidity.

Article 12(2) of the Regulations uses delivery. Under the general method of [Civil Code](https://www.court.gov.cn/zixun/xiangqing/233181.html) (effective 2021-01-01) articles 201–204, only post-delivery acts are considered on delivery day. Counting begins the next day. A missing anniversary falls on the last day of the month, with statutory holiday rollover. The cutoff minute and 1 minute before are within time, 1 minute after is late. The holiday schedule and cutoff require evidence. The 2 years do not determine the end of priority use.

Article 24 tests compliance with credit duties alongside the permission and payment exemptions. Separate review is needed for agreements or modes of use making attribution impossible under article 19 of the Regulations. Articles 42 and 46 address their own licensing and remuneration routes only. Actual payment, rates and broadcast signal rights are outside scope. Parties, publication, manner of use and prejudice require external evidence. Failure of a route alone does not establish infringement.

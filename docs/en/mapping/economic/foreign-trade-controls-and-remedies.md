## Import and export controls, investigations and trade remedies

[Foreign Trade Law of the People's Republic of China](https://www.mofcom.gov.cn/zfxxgk/gkml/art/2025/art_fdc193e921ce4a298fe46e85c242b54e.html) · `cn_05_020` · revised 2025-12-27 · effective 2026-03-01

The selected provisions match the Ministry of Commerce text and the pinned mirror after removal of layout whitespace. Module and namespace are `CnLaw.Semantics.Economic.ForeignTrade.ControlsAndRemedies`.

| Provision | Conditions and limits | Theorems |
| --- | --- | --- |
| 17(2) | For goods under automatic licensing, an application by the consignee or consignor before customs declaration triggers mandatory approval. An ineligible or unverified applicant leaves the effect unresolved. Customs separately checks submission of the certificate. | `automatic_iff`, `proof_separate` |
| 17(3), 21(1) | Free technology trade requires contract filing with the competent department or its delegate. Restricted technology requires licensing. Conflicting affirmative classifications leave both routes unresolved. | `filing_route`, `technology_conflict`, `restricted_technology` |
| 18(1.4, 1.7) | Domestic shortage, effective conservation of potentially exhaustible resources, or establishing or accelerating the establishment of a specific domestic industry can support measures for goods or technology. A shortage can coexist with unrestricted goods. | `goods_ground_iff`, `ground_without_control` |
| 21(1–2) | Quota and licence controls are expressly listed for restricted goods. Other methods require separate review. Either listed control requires permission under State Council rules from the competent department alone or with other relevant departments. A quota alone is insufficient. | `goods_permission_iff`, `quota_without_permission` |
| 29(1.3, 1.4) | For international services, the purposes of establishing a specific domestic service industry, accelerating its establishment or safeguarding the national foreign exchange balance each suffice. | `service_ground_iff` |
| 41(1.3) | For trade order purposes, the competent department may lawfully investigate matters needed to assess remedies alone or jointly. Without confirmed participation by that department, authority remains unresolved. | `inquiry_iff` |
| 42(1–3) | Launch requires notice. Written questionnaires, hearings, field investigations and commissioned investigations are alternatives. Other methods need separate support. A report or ruling based on results also requires notice. This cannot replace launch notice. | `methods_iff`, `notices_iff` |
| 45 | For dumped foreign products entering China, price must be strictly below normal value. A price 1 fen below qualifies on price, equality or 1 fen above fails. Missing prices leave the result unresolved unless another necessary condition fails. | `dumping_iff`, `normal_edges`, `price_missing` |
| 47 | Imported products may receive subsidies directly or indirectly from the exporting country or region. Even with material retardation, an indirect subsidy with unverified specificity cannot establish all elements. | `subsidy_iff`, `indirect_obstruction` |
| 48 | A large increase in import volume must cause serious injury or a threat of serious injury to a domestic industry producing like or directly competing products. Material retardation of establishment alone cannot substitute. | `safeguard_iff`, `obstruction_not_serious_injury` |

Articles 18 and 29 cover only the listed items here. Catalogue status and actual controls require separate evidence. Article 17 tests the certificate condition alone for customs purposes. Article 21 does not equate tariff quotas with ordinary quotas. Each assessment concerns the same transaction and direction. Disputed facts remain unresolved. A confirmed alternative suffices and a disproved necessary condition defeats the particular test.

Under Articles 45 and 47 each measure requires its own causal evidence of material injury or threat to an established domestic industry, or material retardation of establishment. Prices use exact fen for the same quantity and currency. If comparison is unavailable, the pair is omitted. Article 48 uses a separate seriousness standard. Investigation findings under Article 44, necessity and the final exercise of discretion require separate review. No finding of a legislative defect follows.

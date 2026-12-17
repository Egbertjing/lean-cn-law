## Establishment, donor naming and operation of public libraries

The [Public Library Law of the People’s Republic of China](https://zwgk.mct.gov.cn/zfxxgkml/zcfg/fl/202012/t20201204_905426.html) (`cn_04_067`) first took effect on 2018-01-01. Entry 67 under administrative law in the [NPC list of laws in force](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=15) records the 2018 amendment. The [amending decision](https://www.xinhuanet.com/politics/2018-10/27/c_1123620808.htm) took effect upon promulgation on 2018-10-26. The cited passages match both the amended text published by the Ministry of Culture and Tourism and the repository snapshot.

Module `CnLaw.Semantics.Administrative.PublicLibrary.EstablishmentAndOperations`, namespace `CnLaw.Semantics.PublicLibrary.EstablishmentAndOperations`.

| Article | Test and boundary | Theorems |
| --- | --- | --- |
| 15(1) | All six requirements apply together. Even with sufficient start-up funds and every other requirement met, an unverified stable source of operating funds leaves readiness unresolved. | `ready_iff`, `funding_boundary` |
| 16 | Read with Article 15. A charter without a plan for residual assets fails the joint check. The listed matters are a minimum. | `charter_iff`, `missing_plan` |
| 17 | Match formation, change and termination to their respective filings. An outstanding duty requires a confirmed event with its own filing missing. Formation registration cannot cover a later change. | `pending_iff`, `change_after_formation` |
| 20(1–3) | For donor naming, special collections and themed events have no founder restriction. The library, its building and other facilities require a qualifying founder under paragraph 2 (citizens, legal persons and other organizations). Both routes require legal compliance, national and public interests, public order and good morals. | `naming_iff`, `founder_boundary` |
| 24(1–2) | All libraries must collect widely in line with their mission and users’ needs and comply with the law. A government-founded library can meet both checks yet fail to collect local materials systematically or to preserve and pass on local culture. | `collection_checks`, `missing_local` |
| 28(1) | Poor custody and arbitrary disposal are separate findings. If disposal occurred without following the competent authority’s rules, breach of the conditional duty remains unresolved while genuine necessity is unknown. | `breach_iff`, `disposal_independence` |
| 28(2) | Even with fire and theft protection, fragile materials require special measures under national rules and standards without also having to be ancient or rare. | `special_gap`, `fragile_item` |
| 29(2) | The prohibition covers commercial use of facilities, equipment or premises unrelated to library services. For known commercial use with an uncertain link to services, the result remains unresolved. | `business_iff`, `relation_unverified` |

Each check concerns the same proposed or existing public library. Resolve conflicting evidence as unknown. Assess suitability, registration formalities, founder status, necessity and compliance externally. A missing statutory basis does not imply a general prohibition or permission. No penalty follows from the model.

Article 38 already distinguishes opening on rest days from providing some opening hours on statutory holidays in `PublicServices.Culture`. Articles 33, 43, 44, 50 and 53 remain in `PublicLibrary.ReaderRights`, including free services, charging and reader privacy. The text contains no explicit low-price or mortgage prohibition. Articles 28 and 29 do not supply one by inference. Other applicable rules require separate review.

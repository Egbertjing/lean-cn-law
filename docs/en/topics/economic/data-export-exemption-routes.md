# Outbound data transfers: do exemptions override the headcount thresholds?

Outbound data governance distinguishes three procedural routes—security assessment, standard contract or certification, and exemption—alongside cumulative calendar-year thresholds (100,000 non-sensitive, 1,000,000 non-sensitive, and 10,000 sensitive individuals). A common practical question is: even when cumulative counts have passed a line, does a transfer that falls under international trade (non-PI, non-important data), overseas-collected transit processing, contract necessity, cross-border HR, emergencies, or outside a free-trade-zone negative list still require a procedure? This note models that layer.

Sources, checked verbatim against the official texts: the [2024 Provisions](https://www.cac.gov.cn/2024-03/22/c_1712776611775634.htm), the [Personal Information Protection Law](https://flk.npc.gov.cn/detail?id=ff8081817b6472a3017b656cc2040044), and the [Regulations on Network Data Security Management](https://flk.npc.gov.cn/detail?id=ff808181927f0e7b0192949a1da4355d).

## 1. Exemptions come first, and batch attributes must stay separate from YTD cumulative counts

Articles 3 and 4 each state an exemption. Article 5 lists four items; the first three are contract necessity, cross-border HR and emergencies, and only the fourth is the count below 100,000. Article 6 covers free-trade-zone negative lists. The last sentence of both Article 7 and Article 8 says that cases falling under Articles 3 to 6 follow those articles.

The model strictly separates current-batch attributes (`personalInfo`, `importantData`) from cumulative counts since 1 January (`nonSensitive`, `sensitive`): an enterprise that transferred personal information in an earlier batch during the same year (for example `nonSensitive = 1`) may later send a batch containing only international trade data without personal information (`personalInfo = false`) or only important data (`importantData = true, personalInfo = false`). Those combinations are not contradictory. Cumulative counts are therefore consulted only when no exemption holds and the current batch contains personal information (`personalInfo = true`), as proved in `non_personal_route_independent_of_counts` and `batch_vs_ytd_regression_table`.

In `route` (returning `Option Route`), exemptions take precedence (`exempt_ground_wins`, e.g., a CIIO transferring employee data for cross-border HR would fall under Article 7(1), but Article 5(2) plus the last sentence of Article 7 exempts it). Without an exemption, Article 7 triggers `some .assessment` when applicable; only when `!f.ciio && f.personalInfo` and no assessment trigger fires does the count branch decide between Article 5(4) (`sensitive = 0 && nonSensitive < 100,000` -> `some .exempt`) and Article 8 (1–9,999 sensitive individuals or 100,000–999,999 non-sensitive individuals -> `some .contractOrCert`). CIIOs and batches without personal information never fall into `.contractOrCert` (`ciio_never_contract_or_cert`, `non_personal_never_contract_or_cert`), and unexempted transfers containing neither personal information nor important data fail closed as `none`.

## 2. Important data bounds the exemptions

The last sentence of Article 5 says the personal information it covers excludes important data, so the model makes Article 5(1)–(3) fail when the transfer contains important data. Article 3 itself requires that the data contain neither personal information nor important data. Article 4 covers personal information collected abroad with no domestic personal information or important data introduced; in addition to the external input `overseasCollected`, `art4` explicitly checks `f.personalInfo && !f.importantData`, so Article 4 does not apply when the transfer lacks personal information or includes important data.

Article 6(2) speaks of "data" outside the negative list without distinguishing important data. Each zone draws its own list; the model leaves `ftzOutsideList` to external determination.

## 3. Link to the PIPL

PIPL Article 38 lists security assessment, certification, standard contract and other conditions. Article 40 requires assessment for CIIOs and handlers above the prescribed quantity, but adds that where laws, regulations or CAC rules allow no assessment, those rules apply. The 2024 exemptions enter through this reference.

Article 13 concerns the lawful basis for processing and is a separate question from the outbound route. Article 39 requires notice and separate consent for outbound transfers, and Article 10 of the 2024 Provisions restates notice, separate consent and impact assessment. Those obligations lie outside this route-selection model, which only decides the assessment, standard contract and certification procedures.

## 4. Questions for legal review

1. Article 35(6) of the Regulations (necessary for statutory duties or obligations) is not listed in Article 5 of the 2024 Provisions. Whether it exempts from outbound procedures or only supplies a lawful basis is not stated directly. The model does not treat it as an exemption.
2. Whether data outside a negative list under Article 6(2) may include important data.
3. Whether separate consent under PIPL Article 39 is excused by the cases in Article 13(2) (this model covers only the three outbound procedures and does not adjudicate separate consent).
4. Whether 1–9,999 sensitive personal information individuals fall under Article 8 (modeled here: Article 5(4) applies only when `sensitive = 0 && nonSensitive < 100,000`, while 1–9,999 sensitive individuals fall under Article 8) or under an alternative reading of Article 5(4) is left for doctrinal review.

## 5. Model limits

The model does not decide whether an exemption holds, and does not cover the recipient's country, assessment validity (Article 9) or liability.

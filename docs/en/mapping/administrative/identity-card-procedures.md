## Resident identity cards, from application to inspection and disclosure liability

The [Resident Identity Card Law of the People’s Republic of China](https://jtgl.beijing.gov.cn/jgj/jgxx/flfg/fl/203777/index.html) was amended on 2011-10-29. The amendment took effect on 2012-01-01. The [list of laws in force on 2026-08-28](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html) records the 2011 edition. No later amendment was found. The passages quoted from the Beijing traffic police website match the fixed mirror `lexifina/china-law@8cfb75cf/法律/居民身份证法`. The introduction to Article 15(1) ends with a half-width colon online and a full-width colon in the mirror. The quotation ends before it.

National identifier `cn_04_042`, module `CnLaw.Semantics.Administrative.IdentityCard.Procedures`, namespace `CnLaw.Semantics.IdentityCard.Procedures`. Each assessment concerns one person and event. Conflicting evidence leaves the affected fact unresolved.

| Provision | Decision and limits | Proof |
| --- | --- | --- |
| 2, 7(2) | Resident Chinese citizens must apply from age 16. Below 16, a guardian applies if the citizen opts in. Unknown age or unconfirmed scope leaves both duties unresolved. | `filing_routes` |
| 7(1) | The window runs from the 16th birthday through the corresponding day 3 calendar months later. Use month end if necessary, as in 2023-11-30 to 2024-02-29. Invalid dates and earlier filings yield no timeliness decision. | `filing_end_spec`, `window_limits` |
| 11(1)–(2) | Loss normally requires a replacement application. Below 16 the special rule makes it optional. | `loss_routes` |
| 3(3) | Initial applications, renewals and replacements require fingerprint registration. Unknown registration leaves omission unresolved. | `fingerprint_omission` |
| 12(2) | A temporary card application requires both a pending application of any of these kinds and urgent need. | `temporary_iff` |
| 12(1) | Police must issue within 60 days of form submission. An appropriate extension for transport difficulties adds at most 30 days. A 29-day extension cannot cover day 90. | `cap_limits`, `timely_iff`, `unknown_extension`, `extension_limits` |
| 15(1) | Suspicion, lawful scene control, a serious public security emergency or a qualifying venue requires a need to identify the relevant person. Item 5 requires another statutory basis. Police must act lawfully on duty and show credentials first. | `venue_iff`, `grounds_iff`, `inspection_iff` |
| 15(3) | Inspection leaves the seizure ban in place. Only public security organs enforcing residential surveillance under criminal procedure law fall within the exception. The exception alone grants no power. | `seizure_exception`, `inspection_without_seizure` |
| 19(1), (3) | Check staff coverage, acquisition through duties or services, personal data recorded on the card and disclosure. Unresolved criminal status leaves criminal and administrative routes open. Established conduct causing harm to others still triggers civil liability. | `breach_iff`, `liability_routes`, `missing_classification`, `civil_iff` |

### Reading the results

- The model reuses `ResidentCard.application` from Public Services. Article 5 validity periods remain registered there. Article 7 uses the corresponding day excluding the starting day from the count, without deciding venue or holiday adjustments. Article 11 covers loss only.
- Article 12 takes a verified elapsed day count. Extensions over 30 days fail the cap test. On days 61 through 90, if neither transport difficulty nor appropriateness is ruled out, an unknown extension or one exceeding 30 days leaves timeliness unresolved. No truncation is assumed. Beyond day 90 issuance is late. Fingerprint collection difficulties and temporary card processing speed are outside scope.
- The 5 transport locations in Article 15(1), item 4 need no major event. The other venue route requires both a major event in progress and designation by the government of a city divided into districts. Inspection authority remains unresolved for an unconfirmed or ineligible actor. Refusal is outside scope.
- Article 19 leaves the list of entities open. Staff coverage requires external verification. Unconfirmed or ineligible actors get no liability decision. Penalties, confiscation and the existing paragraph 2 fine proof for responsible personnel are outside scope.

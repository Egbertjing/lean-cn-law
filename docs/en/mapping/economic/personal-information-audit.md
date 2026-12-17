# Personal information protection officers, periodic audits and audits concerning minors

A processor currently handles information about exactly 10 million people. Do the officer designation and biennial audit requirements have the same threshold? Can a biennial audit alone establish compliance with annual duties concerning minors?

The comparison applies after publication of the regulator’s Q&A on 29 April 2026. Following question 1, count distinct people whose information is currently processed. Multiple records about one person count once. Exclude people whose information has all been deleted. Processing involving minors is assessed over the year under review, so a current headcount cannot establish it.

## Comparing the triggers

Assume a personal information processor conducting an audit in China outside the exclusions in Article 19 of the Audit Measures. “No” concerns only the stated numerical trigger.

| Current headcount | Officer under Art. 12(1) | Art. 4, strictly greater | Art. 4, inclusive per Q&A |
| ---: | --- | --- | --- |
| 999,999 | No | No | No |
| 1,000,000 | Yes | No | No |
| 1,000,001 | Yes | No | No |
| 9,999,999 | Yes | No | No |
| 10,000,000 | Yes | No | Yes |
| 10,000,001 | Yes | Yes | Yes |

[The Personal Information Protection Law](https://www.cac.gov.cn/2021-08/20/c_1631050028355286.htm) took effect on 1 November 2021. Article 52(1) leaves the headcount for designation to the national cyberspace authority. Article 54 sets a general periodic audit duty with no headcount floor in the article. This model checks designation only. Disclosure of contact details and filing with the authorities are separate questions. See the [filing notice](https://www.cac.gov.cn/2025-07/18/c_1754553420421538.htm).

Articles 2(1) and 19 of the [Personal Information Protection Compliance Audit Measures](https://www.cac.gov.cn/2025-02/14/c_1741233507681519.htm) (CAC Order No. 18, effective 1 May 2025) define the scope. The Measures exclude state organs and organizations empowered by laws or regulations to administer public affairs. Exclusion removes only the numerical requirements derived here from these Measures. Duties arising under other rules are assessed separately.

Article 37 of the [Regulations on the Protection of Minors in Cyberspace](https://www.samr.gov.cn/wljys/gzzd/art/2024/art_43b2ac59aefd427aabe333df54d68f0a.html) (State Council Order No. 766, effective 1 January 2024) concerns the year under review. Even at 500,000 people, where this article applies, check an annual audit by the processor or a professional institution and timely reporting to the relevant authorities. Meeting a general biennial minimum cannot replace these checks. An audit without timely reporting is insufficient. A claimed report on an audit that neither route completed calls for verification. The scope covers minors beyond those under 14 and does not depend on age identification by the processor. See the [reporting notice](https://www.cac.gov.cn/2025-12/29/c_1768735145606358.htm).

## Question for legal review

Question 1 of the [CAC’s April 2026 Q&A](https://www.cac.gov.cn/2026-04/29/c_1779200509387274.htm) includes the threshold itself, citing the “exceeding 10 million” wording in Article 4. Question 2 also gives reference intervals under a national standard for counts up to and including 10 million. How should the guidance be reconciled at exactly 10 million, and is there further applicable authority? The two readings diverge only at equality. The publication date marks the start of this comparison. The Q&A is treated as guidance, with no finding of legislative error or binding interpretive priority.

Each item addresses its own provision. Status, headcount, location, relevant period and the accuracy of the evidence require external verification. Unknown counts stay unknown while independently decidable matters remain separate. The model leaves specific deadlines, simplified or non-duplicative arrangements for small processors, regulator-ordered audits, cross-border transfers, sanctions and overall compliance outside its scope.

## Provisions and proofs

Module `CnLaw.Semantics.Economic.PersonalInformation.PeriodicAudit` uses namespace `CnLaw.Semantics.PersonalInformation.PeriodicAudit`.

| Provision or question | Proofs |
| --- | --- |
| Audit Measures Arts. 2 and 19, scope and exclusions | `scope_iff`, `excluded_keeps_other_bases` |
| Law Art. 52(1) and Measures Art. 12(1) | `officer_iff`, `two_years_implies_officer` |
| Law Art. 54 and Measures Art. 4 | `periodic_below_threshold`, `strict_iff`, `guidance_iff`, `threshold_edges`, `count_unknown` |
| Divergence in the shared domain | `disagreement_iff`, `candidate_disagreement`, `reading_windows`, `no_consensus_at_equality` |
| Regulations concerning minors, Art. 37 | `annual_iff`, `annual_independent`, `annual_performance_iff`, `annual_not_confirmed`, `conflicting_report` |

The Law uses its national registry identifier. The other instruments are identified by title, effective date and provision. Any provisions lacking independent machine comparison remain open for review.

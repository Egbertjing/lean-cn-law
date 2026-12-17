## Can a provider refuse service after withdrawal, and what safeguards apply to children's data?

[Personal Information Protection Law of the People's Republic of China](https://www.cac.gov.cn/2021-08/20/c_1631050028355286.htm) (`cn_05_064`), adopted 2021-08-20, effective 2021-11-01. The excerpts checked on 2026-12-17 match the pinned mirror `lexifina/china-law@8cfb75cf/法律/个人信息保护法`. The [2026-11-06 decision amending 15 laws](https://www.sh.msa.gov.cn/hsfg/content.jspx?cid=5FF7C5BF513041BEE0630B4F0AC65B5F) did not amend this law.

Module `CnLaw.Semantics.Economic.PersonalInformation.ConsentSafeguards`, namespace `CnLaw.Semantics.PersonalInformation.ConsentSafeguards`.

| Provision | Test and limits | Theorems |
| --- | --- | --- |
| 14.1 | Consent-based processing requires an informed, voluntary and explicit decision. This test covers the quality of consent only. | `quality_iff` |
| 15.1–2 | Lack of a convenient channel leaves the right to withdraw intact. Withdrawal leaves the effect of prior processing based on that consent unchanged. This neither validates the original processing nor authorizes continued use. | `channel_gap`, `prior_effect_iff` |
| 16 | Refusal of goods or services on grounds of dissent or withdrawal breaches this rule if processing is unnecessary for provision. Unknown necessity leaves a withdrawal-based refusal unresolved. | `refusal_iff`, `necessity_boundary` |
| 28.1–2 | Use completed years at processing. Age 13 suffices for sensitivity. At 14 and 15 check other grounds. Unknown age with all other grounds ruled out leaves sensitivity open. Sensitive processing requires a specific purpose, sufficient necessity and strict safeguards. | `child_iff`, `age_boundary`, `protection_iff` |
| 29 | Check separate consent where consent is required. Independently check any applicable written requirement under laws or administrative regulations. Separate consent can still lack written form. | `separate_gap_iff`, `writing_gap_iff` |
| 30 | Unless notice may be omitted under this law, additional notice covers both necessity and impact on individual rights and interests. A consent exception alone does not establish a notice exemption. | `notice_gap_iff`, `exempt_notice` |
| 31.1–2 | Below 14, check consent from parents or another guardian where consent is required. An independent basis leaves the special rules requirement intact. With unknown age, no independent basis and neither consent, the guardian consent issue remains open. | `guardian_gap_iff`, `rules_gap_iff`, `independent_still_needs_rules`, `unknown_age` |
| 28–29, 31 | Below 14, with no independent basis, parental consent without separate consent or strict safeguards still leaves two gaps. | `child_consent_limits` |

Assume one handler and one processing activity within the law. Missing or conflicting evidence leaves a fact unresolved. Applicability of Article 13(1), items 2–7, is externally verified. Following paragraph 2 and the [compliance audit guidelines](https://www.cac.gov.cn/2025-02/14/c_1741233507681519.htm) on consent-based processing, an independent basis removes the separate and guardian consent gaps under this law for that activity. If the relevant sensitivity or age condition holds, the basis is uncertain and the relevant consent is absent, the gap remains unresolved. Any remaining written requirement under other laws or administrative regulations is assessed separately.

Parental authority, necessity, other sensitivity grounds and notice exemptions require external findings. The Article 16 exception removes only that prohibition. No counterexample establishes a legislative defect. These proofs do not determine overall lawfulness.

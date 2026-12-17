---

## National common language and script · Requirements by setting

A Chinese-language publication needing foreign text calls for an annotation check. A foreign-language broadcast calls for an approval check. A public service sign raises separate questions about concurrent use and the prominence of standard Chinese characters.

The [Law of the PRC on the Standard Spoken and Written Chinese Language](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=104475) (`cn_02_036`) was revised on 2025-12-27 and took effect on 2026-01-01. On 2026-12-17 the excerpts were checked against the Ministry of Commerce and [market regulator’s text](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_9609977550394ce59646b2aa74759083.html) and matched the pinned mirror `lexifina/china-law@8cfb75cf/法律/国家通用语言文字法`. The [2026-08-28 catalogue](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html) lists this edition. No later amendment or repeal was found. The [2026-11-06 decision amending 15 laws](https://www.sh.msa.gov.cn/hsfg/content.jspx?cid=5FF7C5BF513041BEE0630B4F0AC65B5F) does not cover this law.

Module `CnLaw.Semantics.Constitutional.CommonLanguage.SectorStandards`. Theorem prefix `CnLaw.Semantics.CommonLanguage.SectorStandards`.

| Provision | Rule and limits | Proofs |
| --- | --- | --- |
| 10 | The default applies to official business of a state organ once a statutory exception is ruled out. If one applies, consult that law. Without established scope or a finding on the exception, application remains unresolved. | `official_default`, `official_defer` |
| 11(1–2) | Schools and other educational institutions use the national common language and script as the basic medium of instruction. The standards for textbooks they use apply separately. Instruction can take place without textbooks. Only the first sentence of paragraph 2 is included. | `teaching_scope`, `textbook_scope` |
| 12(1–2) | Chinese-language publications must meet the standards. A need to use foreign languages or scripts triggers necessary annotations in the national common language and script. Uncertainty about need leaves the general requirement intact. | `annotation_trigger`, `publication_independent` |
| 13(1–2) | Radio and television stations use Putonghua as their basic broadcast language. A need to broadcast in a foreign language requires approval by the State Council’s radio and television authority. Missing approval requires evidence of its absence. | `approval_required`, `approval_missing` |
| 14(1) | Sentence 2 only. Signs, advertisements, notices, signboards and comparable displays using foreign and Chinese text together for public service needs must use standard Chinese characters and give them prominence. Mere presence falls short. Contradictory reports of absence and prominence or unestablished scope leave compliance unresolved. | `prominence_trigger`, `concurrent_text`, `prominence_matters`, `display_defer` |
| 17 | Information processing and information technology products qualify independently. Portals, mobile apps and comparable online platforms qualify if government-sponsored or providing public services. The standards requirement concerns the national common language and script actually used there. | `digital_trigger`, `product_independent`, `app_service` |
| 21(1–2) | Jobs using Putonghua as a working language require speaking ability. Announcers, presenters, film, television and stage actors, teachers and state organ staff separately face national proficiency standards. Training tailored to circumstances is triggered by falling short. | `training_scope`, `teacher_grade_unknown`, `ability_without_listed_role` |

Each check concerns the same object and use. Comparable displays and platforms beyond the named examples require separate classification. On the app route alone, a non-government app providing public services qualifies. If that service status is unknown, coverage remains unresolved. Article 17 alone imposes no universal mandate to use the language on every platform.

Enter missing or conflicting evidence as unresolved. A negative trigger establishes no exemption from liability. Annotation adequacy, criteria for prominence, textbook selection, job-specific levels and industry standards under Article 21(3) require separate review. The [existing topic](common-language.md) covers Articles 15, 16, 18, 19, 29, 30 and 31, including audiovisual use, dialect and character permissions, and liability. These permissions are outside the individual checks here. No overall legality assessment is made.

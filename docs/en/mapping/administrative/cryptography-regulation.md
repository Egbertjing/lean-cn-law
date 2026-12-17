## Cryptography categories, protected information and commercial regulation

The [Cryptography Law of the People's Republic of China](https://www.oscca.gov.cn/sca/xxgk/2023-06/04/content_1057225.shtml) (`cn_04_070`) was adopted on 2019-10-26 and took effect on 2020-01-01. The [list of laws in force](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=15) identifies the 2019 enactment. On 2026-12-17 the 13 excerpts were checked against the [NPC Standing Committee Gazette](https://wb.flk.npc.gov.cn/flfg/PDF/ae21d83445074060a3228ae9c4ee528f.pdf), the national cryptography authority's text and the pinned mirror. No discrepancies were found.

Module `CnLaw.Semantics.Administrative.Cryptography.Regulation`, namespace `CnLaw.Semantics.Cryptography.Regulation`.

| Article | Conditions that change the result | Theorems |
| --- | --- | --- |
| 6(2) | Across the three categories, only core cryptography fits top secret information and only commercial cryptography fits information outside state secrets. | `category_partition` |
| 7(1) | The inclusive ceilings are top secret for core and confidential for ordinary cryptography. Both cover the lowest secret grade. | `secret_levels` |
| 8(1) | A grade on information marked outside state secrets requires review. For a known state secret of unknown grade, core fits, ordinary remains undecided and commercial does not fit. | `uncertain_classification` |
| 14 | Wired or wireless transmission of state secrets and systems storing or processing them each trigger protection. Check the category against the grade and require both encryption and authentication. | `protection_iff`, `missing_grade` |
| 25(1–2) | For a commercial cryptography operator, the voluntary route alone under Articles 25–26 requires all three interests to be absent. Testing and certification bodies need qualifications and compliance with law, regulations and technical rules. | `voluntary_iff`, `agency_iff` |
| 26(1) | National security, the national economy and public welfare, or the public interest triggers required listing. The product must pass testing and certification by a qualified body before sale or supply. A later pass is too late. | `product_iff`, `late_pass` |
| 26(2) | Use of both categories requires certification of the service by a commercial cryptography certification body. With one category, the two assumptions diverge. Insufficient evidence leaves the result open. | `service_certification`, `single_category`, `scope_disagreement` |
| 27(1) | An operator of critical information infrastructure subject to a protection mandate must use commercial cryptography and carry out an application security assessment itself or through a commercial cryptography testing body. | `assessment_iff`, `assessment_scope` |
| 28(1–2) | Import licensing requires a national security or public interest ground and an encryption function. Export control also covers international obligations of China and does not require encryption. Commercial cryptography used in mass consumer products is excepted from both. | `trade_iff`, `export_only`, `consumer_override` |
| 29 | Check recognition by the national cryptography authority for institutions using commercial cryptography in e-government electronic certification. General electronic certification alone does not suffice. | `recognition_iff`, `recognition_limits` |

### Limits and question for review

Each check concerns one object at one time. Missing or contradictory evidence leaves the affected fact undetermined. Where scope and performance are separate outputs, performance is assessed only within confirmed scope. Article 7 borrows the three grade names from the state secrets module without importing secrecy periods. Article 14 checks only the specified measures.

Under Article 26(2), does use of either critical network equipment or a specialized cybersecurity product alone suffice? Article 21 of the [Regulations on Commercial Cryptography](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_10e1c1e13f6d49bda70487902a92112d.html) uses the same wording. The [national cryptography authority's guidance](https://www.oscca.gov.cn/sca/xxgk/2020-03/26/content_1060687.shtml) points to the service catalogue. Review the specific service and applicable catalogue. The model compares either category with requiring both. It establishes no conflict of authority or legislative defect.

Articles 25–26 address required listing without inferring actual listing or permission. Article 27 checks that an assessment takes place, leaving the outcome, coordination and procurement review separate. Article 28 covers statutory grounds and the exception. Lists, licensing and presentation under Articles 31–33 of the regulations need separate checks. Article 29 omits administration of electronic signatures and data messages. Existing penalty work on Articles 35, 36, 37 and 39 is not registered again.

## From premarital examination to consent for surgery

The [Maternal and Infant Health Care Law of the PRC][law] (cn_06_011) took effect on 1995-06-01. The [second amendment][decision] of 2017-11-04 took effect on 2017-11-05. The passages used here match the Beijing Municipal Health Commission text and the pinned copy.

Module `CnLaw.Semantics.Social.MaternalInfantHealth.MedicalAdvice`

| Article | Facts that change the result and limits of the rule | Proof |
| --- | --- | --- |
| 8(1)–(2) | Coverage requires checks for serious hereditary diseases, designated infectious diseases and relevant mental illnesses. Once a premarital examination has taken place, the institution owes a certificate even without a positive finding. Whether the examination took place is assessed separately. | `complete_iff`, `outstanding_iff` |
| 9 | After examination, a designated infection in its infectious period or a relevant mental illness during an episode triggers medical advice and postponement of marriage by both parties. Delay in giving advice does not postpone their duty. | `defer_iff`, `advice_missing` |
| 16 | A finding or suspicion of serious hereditary disease in a couple of reproductive age triggers advice. The couple must take appropriate measures based on that advice. The model separately checks whether advice is available to act on. | `suspicion_and_basis`, `measures_basis_iff` |
| 17 | After a prenatal examination, a finding or mere suspicion of fetal abnormality calls for prenatal diagnosis. Until diagnosis takes place, Article 18 lacks a prerequisite. | `diagnosis_iff`, `suspicion_before_diagnosis` |
| 18(1)–(3) | After diagnosis, any of three grounds requires the physician to explain the situation to both spouses and advise termination. They are serious fetal hereditary disease, serious fetal defect, or serious maternal illness making continued pregnancy potentially life-threatening or seriously harmful to the woman's health. If only the last health risk remains uncertain and all alternatives are ruled out, the result is unresolved. | `advice_iff`, `health_risk_decides` |
| 19(1) | Check consent and a signed opinion separately for termination and ligation under this law. Check the guardian instead if the patient lacks capacity. Unclear capacity leaves the result unresolved. Even when Article 18 applies, personal agreement without signature fails the personal requirement. | `consent_iff`, `capacity_pending`, `advice_without_signature`, `guardian_signature` |

Disease classification under Article 38 and related rules, disease phase, severity, causation, capacity and guardianship require external evidence. Missing or conflicting evidence leaves the fact unresolved. Article 9 does not decide marital validity. Premarital disclosure of serious illness under [Civil Code Article 1053][code] requires a separate classification.

Articles 4, 17 and 21 of the [implementing measures][rules] (2023 revision) address informed choice, selection of measures and disease lists. The model neither prescribes a particular measure nor authorizes compulsory diagnosis. Article 24 of the [prenatal diagnosis rules][prenatal] (2019 revision) addresses the spouses' choice of plan and written informed consent after a fetal abnormality is found, and selection by close relatives if the woman lacks cognitive capacity. Assess that process separately from surgical consent under Article 19. Kinship alone does not establish guardianship. The model tests paragraph 1 alone, leaving coordination of these procedures, authorization and free services outside its conclusions. Independent comparison with source records and legal review are pending.

[law]: https://wjw.beijing.gov.cn/zwgk_20040/zcwj2022/flfg/202304/t20230407_2992827.html
[decision]: https://www.caac.gov.cn/XXGK/XXGK/FLFG/201712/t20171211_47957.html
[code]: https://nmca.miit.gov.cn/zwgk/zcwj/flfg/art/2021/art_fa4b2d35db784827b280bc785e8df7d5.html
[rules]: https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=97800
[prenatal]: https://www.nhc.gov.cn/wjw/c100221/202201/681c3d285fe149abb8fcf2779f6aef21/files/%E4%BA%A7%E5%89%8D%E8%AF%8A%E6%96%AD%E6%8A%80%E6%9C%AF%E7%AE%A1%E7%90%86%E5%8A%9E%E6%B3%95.pdf

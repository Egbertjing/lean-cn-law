## Contract formation, probation and limits at departure

[Labor Contract Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html) · cn_06_018 · [amended 2012-12-28, effective 2013-07-01](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201307/t20130701_780700.html). Checked on 2026-12-17. No subsequent amendment was found after 2026-08-28. The [2026-11-06 decision](https://www.sh.msa.gov.cn/hsfg/content.jspx?cid=5FF7C5BF513041BEE0630B4F0AC65B5F) does not amend this law.

All 26 excerpts match the official text and the pinned mirror `lexifina/china-law@8cfb75cf/法律/劳动合同法`. The regulator's page uses ASCII colons after the introductions in 14.2, 41.1 and 41.2 where the mirror uses full-width colons. Excerpts end before those marks.

`CnLaw.Semantics.Social.LaborContractFormation.Terms`

| Provision | Test and limits | Lean proof |
| --- | --- | --- |
| 10.2 | Where employment began without simultaneous written execution, signing by the end of 1 calendar month from commencement is timely. If the rule does not apply or timing is unknown, the result is undetermined. | `written_window` |
| 14.2.1–2 | Continuous service of 10 years qualifies. Initial introduction of the contract system or re-contracting on restructuring a state enterprise also requires less than 10 years to retirement under item 2. Exactly 10 years remaining defeats that item but leaves item 1 available. | `reform_overlap`, `uncertain_years` |
| 14.2 | A worker requesting or accepting a contract or renewal without requesting a fixed term can qualify through service or renewal after 2 consecutive fixed terms. Only the latter requires absence of grounds under Article 39 and Article 40 items 1 and 2. A fixed-term request defeats this duty. Inconsistent choices remain unresolved. | `open_term_iff`, `fixed_request` |
| 19.1–3 | Only 1 probation agreement per pair. Task contracts and terms below 3 months preclude probation. Fixed terms starting at 3, 12 and 36 months allow up to 1, 2 and 6 months respectively. Open-ended contracts allow up to 6 months. Even a short repeat fails. | `probation_bands`, `probation_limits` |
| 21.1 | During confirmed probation, absence of all 3 grounds triggers the bar on employer dismissal. Dismissal without giving reasons is flagged independently even where an exception applies. | `dismissal_limits` |
| 23.2 | For a worker under a confidentiality duty, check for a restriction in either the employment or confidentiality agreement and agreed monthly compensation throughout the post-employment restriction. Only the terms are assessed. | `monthly_terms` |
| 24.1–2 | Check senior management, senior technical staff or others with confidentiality duties. The post-employment activity must meet the statutory description of working for a competitor or operating independently. Only then test the inclusive cap of 2 years or 24 months. | `restriction_scope`, `restriction_limit` |
| 41.1 | At least 20 workers or, below 20, at least 10% of staff. Cutting 19 meets the threshold out of 190 but fails out of 191. A total of 0 or cuts exceeding headcount leaves the result unresolved. | `scale_exact`, `scale_transition` |
| 41.1.1–4 | Any of statutory reorganization, severe business difficulties, listed adjustments still requiring cuts after contract changes, or other major changes in underlying economic conditions preventing performance suffices. A production shift alone does not. | `grounds_iff` |
| 41.1 | Given size and grounds, explain to the union or all staff at least 30 days in advance, hear the union or workers, then report the plan to the labor authority before cuts. | `procedure_iff`, `missing_evidence` |
| 41.2 | Retention priority covers longer fixed terms, open-ended contracts, or households without another employed member and with an elderly or minor dependent. Contradictory classifications of the same contract remain unresolved. | `priority_iff`, `priority_conflict` |

### Scope and evidence

Assume ordinary full-time employment under this law. A missing fact remains unknown unless another fact settles the test. Calendar periods are established externally. Count completed years for service and remaining time, completed months for the contract, and round any partial month upward only for comparison with an upper limit. Same-day signing may take 0 months. A 0-month probation proposal or part-time work is outside this test. Article 19 reuses `LaborContract.Basic` for the caps.

For Article 14, the qualifying renewal after 2 terms is an input. See [Interpretation II, Articles 10–11](https://www.court.gov.cn/zixun/xiangqing/472691.html) and [example 2 published by the Supreme People's Court](https://www.court.gov.cn/zixun/xiangqing/431252.html) for the worker's choice. The older consent comparison stays in `LaborContract.Basic`. Item 2 implies item 1 on identical service facts. This does not establish a legislative defect.

For Article 23, omitted compensation does not settle claims under Interpretation I, Article 36. Article 24 does not decide access to secrets or proportionality under [Interpretation II, Article 13](https://www.court.gov.cn/zixun/xiangqing/472691.html). Under Article 41, the order of hearing and reporting is externally verified. Longer duration is a factual assessment. No ranking among priority groups, individual protection under Article 42 or overall lawfulness is inferred. Independent text-to-rule comparison and legal review remain pending.

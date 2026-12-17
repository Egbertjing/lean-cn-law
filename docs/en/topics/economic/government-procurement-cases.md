# Case checks for government procurement

The [source records](../../../../data/government_procurement/cases.json) preserve the public decision URLs, facts, issue-level assessments and reasons in Chinese. A case can contain several issues. This is a purposive sample, so the counts cannot estimate accuracy across procurement disputes.

| Outcome | Issues | How to interpret it |
|---|---:|---|
| Agreement | 45 | The recorded facts and the stated model assumptions admit the published outcome. |
| Agreement conditional on an external finding | 12 | A decisive finding was supplied to the model. |
| Difference | 9 | Inspect the factual, interpretation and timing differences below. |
| Outside the model | 14 | No equivalent decision rule, or the question concerns a disputed fact. |

## Nine differences to examine

| Record | Point to check | Lean example |
|---|---|---|
| [G19](http://www.ccgp.gov.cn/aljd/202606/t20260617_26766539.htm) | The 2017 tender predates the 2026 review trigger. Check which date governs. | [`g19_outside_window`](../../../../CnLaw/Examples/GovernmentProcurement/Real/Merits.lean) |
| [G22](http://www.ccgp.gov.cn/aljd/202606/t20260617_26766800.htm) | Receipt of the challenge may change a one-working-day discrepancy. | [`g22_expired`](../../../../CnLaw/Examples/GovernmentProcurement/Real/Timing.lean) |
| [G25](http://www.ccgp.gov.cn/aljd/202606/t20260617_26767103.htm) | As in G22, the decision does not establish the receipt date. | [`g25_expired`](../../../../CnLaw/Examples/GovernmentProcurement/Real/Timing.lean) |
| [G29](http://www.ccgp.gov.cn/aljd/202606/t20260617_26767541.htm) | The model checks access to the tender documents but omits capacity to perform. | [`g29_no_capacity_screen`](../../../../CnLaw/Examples/GovernmentProcurement/Real/Timing.lean) |
| [N3ca-03](https://czj.gz.gov.cn/zwgk/zfgs/content/post_8702179.html) | Guangzhou ordered correction for a late reply without the warning predicted by the default. | [`n3ca03_gz_late_reply_warned`](../../../../CnLaw/Examples/GovernmentProcurement/Real/Round3A.lean) |
| [N3ca-04](http://www.jiangmen.gov.cn/bmpd/jmsczj/ztzl/fzjs/xzzf/content/post_2851446.html) | The receipt date changes whether a reply on 14 March is late. | [`n3ca04_jm_receipt_split`](../../../../CnLaw/Examples/GovernmentProcurement/Real/Round3A.lean) |
| [N3ca-05](https://snipa.shaanxi.gov.cn/zfxxgk/fdzdgknr/czxxgk/zfcg/202301/t20230129_2484858.html) | Shaanxi also ordered correction without a warning. Compare both routes. | [`n3ca05_sx_unanswered`](../../../../CnLaw/Examples/GovernmentProcurement/Real/Round3A.lean) |
| [N3cb-04](https://zfcg.czj.ningbo.gov.cn/cat/cat51/con_51_1203.html) | The decision accepts competitive consultation for works exempt from mandatory tendering. | [`n3cb04_consultation_refused`](../../../../CnLaw/Examples/GovernmentProcurement/Real/Round3B.lean) |
| [N3cb-08](https://zfcg.czj.ningbo.gov.cn/cat/cat51/con_51_1146.html) | The same-brand count is a second reason given in the decision. It did not determine the result. | [`n3cb08_merge_reading`](../../../../CnLaw/Examples/GovernmentProcurement/Real/Round3B.lean) |

## Reading the evidence

The first 20 records cover 49 issues. The following 16 deliberately exercise revised branches and cover 31. When a document is silent on signatures or copies, the replay assumes the filing is complete. Conditional results retain their conditions. For example, G13 demonstrates a feasible timeline, and G41 varies whether a reply has already arrived. Review dates, delivery dates and dates of publication must be distinguished.

See the [Chinese case notes](../../../topics/economic/government-procurement-cases.md) for annual calendar sources. Run `python scripts/government_procurement/check.py` from the repository root to verify case references and recompute the counts.

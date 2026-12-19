## Which commuting injuries changed status after the Work Injury Insurance Regulation was amended?

[CommuteRevision](../../../../CnLaw/Semantics/Social/WorkInjury/CommuteRevision.lean) compares Articles 14(6) and 16 of the [2003 historical text](https://www.shanghai.gov.cn/nw9813/20200906/0001-9813_701.html) (State Council Order 375, effective 1 January 2004) and the [2010 revision](https://www.shanwei.gov.cn/swrsj/zcfg/content/post_289540.html) (Order 586, effective 1 January 2011). Items 7 and 8 of the amendment changed accident categories, responsibility and exclusions together.

Assume an employee was injured on the commute and only the exclusions shown in the table apply. If the commuting requirements alone fail, other grounds under Article 14 or 15 may still apply. In both versions, an established Article 16 exclusion bars recognition of the same injury under either article, including treatment as a deemed work injury.

| Established facts | 2003 | 2010 |
| --- | --- | --- |
| Motor vehicle traffic accident, employee primarily responsible | Pass | Fail |
| Bicycle-only traffic accident, employee not primarily responsible | Fail | Pass |
| Motor vehicle traffic accident, employee not primarily responsible | Pass | Pass |
| Third row with injury caused by a negligent crime | Fail | Pass |
| Third row with injury caused by an intentional crime | Fail | Fail |

- `incomparable` uses the first two rows to disprove both inclusions. `gained_iff` and `lost_iff` characterize both directions exactly. Accident categories may overlap and cannot be inferred solely from the employee’s mode of travel. `revised_iff` applies the responsibility test to traffic, urban rail, passenger ferry and train accidents.
- `historical_bar_iff` and `revised_bar_iff` cover all exclusions. The original text addresses harm caused by crime, public security violations or drunkenness. The revision lists intentional crime, drunkenness or drug use. Both cover self-harm and suicide. Each input denotes an established ground in this case. A past conviction or history of drug use alone is insufficient. Verify causation separately when applying the [ministry’s third implementation opinion](https://chinajob.mohrss.gov.cn/h5/c/2025-11-21/464912.shtml). Grounds may overlap.
- For the four supported administrative findings under Article 6 of the [SPC interpretation](https://www.court.gov.cn/fabu/xiangqing/6775.html) (effective 1 September 2014), `existing_model_bridge` reuses the existing commute model only for the revision. Article 1 addresses documentary evidence, rebuttal and specific evidence for intentional crime. If documents are missing or unclear and the agency has made a finding, courts must review the evidence. `fault_decisive_iff` compares the two possible findings without presuming absence of fault.
- Under the amendment’s final paragraph, `transition` applies the revision to accidents since the original regulation took effect if recognition was still pending on 1 January 2011. Completed cases are historical comparisons only. Reopening and annulment are outside scope.

`evidence_exact` gives both outcomes in order for every route, accident and exclusion input. For an on-route passenger ferry accident without exclusions, only the second outcome passes. With the trip off route or the drug-use exclusion established, both fail. `route_exact` and `transition_exact` check the route and transition entry points for all inputs.

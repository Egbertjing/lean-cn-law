# Government procurement from scoring to remedies

**Can a bid that loses within its own brand change the nominee of another brand?** Yes, under the assumptions below. All admissible prices enter the benchmark before the highest score for each brand is selected.

[Sources and proofs](../../mapping/economic/government-procurement.md) · [Scoring experiments](government-procurement-scoring.md) · [Case checks](government-procurement-cases.md) · [Review queue](government-procurement-review.md) · [中文](../../../topics/economic/government-procurement.md)

## One additional price

Take a single product in one goods contract. All bids have passed screening. The price weight is 50%, no preference applies, and quality scores are already weighted. Compare two rosters with unchanged original bids. Add 50 times the ratio of the lowest evaluated price to the bidder’s price to each quality score. Keep fractions exact.

| Bid | Brand | Price | Quality | Without E | With E |
|---|---|---:|---:|---:|---:|
| A | X | 100 | 35 | **85** | 79 |
| B | X | 125 | 44 | 84 | **396/5** |
| C | Y | 110 | 20 | 720/11 | 60 |
| D | Z | 120 | 20 | 185/3 | 170/3 |
| E | Y | 88 | 0 | — | 50 |

E scores below C within Y, but the benchmark falls from 100 to 88. B overtakes A within X. See [nonleader_switch](../../../../CnLaw/Examples/GovernmentProcurement/Cases.lean). On the shared domain, [brand_pool_iff](../../../../CnLaw/Semantics/Economic/GovernmentProcurement/Agreement.lean) proves that exact scores on a common positive scale yield the same within-brand leaders as the existing selection module. Ties still require a decision. The result gives no finding about an award or misconduct.

[Repair.lean](../../../../CnLaw/Examples/GovernmentProcurement/Repair.lean) tests an alternative. Within the common proportional formula, capping everyone's score at the maximum and requiring someone to reach it force the benchmark to be the minimum evaluated price. Fixing a reference price in advance and clipping scores can isolate unrelated prices but may leave no one at full credit or tie distinct prices.

## Boundaries worth checking

- **Low-price review.** Six original bids total 5,305. With a budget of 1,000 and no separate ceiling, adding 995 or 996 changes whether 450 falls strictly below half the mean. Both other numeric thresholds equal 450. [Spillover.lean](../../../../CnLaw/Examples/GovernmentProcurement/Spillover.lean) counts bidders individually, including those sharing a brand, in a single sample. An unresolved review stops ranking. The committee's assessment remains external.
- **Head counts.** Keep filing, qualification, conformity, review and recommendation separate. [Readings.lean](../../../../CnLaw/Semantics/Economic/GovernmentProcurement/Readings.lean) exhibits a difference between counting bidders and counting brands. A pure service outside the brand rule is treated separately.
- **Contract additions.** A single-source follow-on and a supplement during performance have separate predicates and ledgers. Passing both numerical checks does not authorize a combined 20% addition.
- **Time.** [Timeline.lean](../../../../CnLaw/Semantics/Economic/GovernmentProcurement/Cross/Timeline.lean) compares signing, challenges, complaints and suspension on one calendar. Verify the applicable units, service dates, holidays and suspensions.

## Evidence and replay

The [rule modules](../../../../CnLaw/Semantics/Economic/GovernmentProcurement) cover procurement method, parties, tender procedure, policy, collusion, termination, performance and complaints. Formal, Deepen and Extern cover additional conditions and cross-references. Cross compares interacting rules.

The [index](../../../../data/government_procurement/articles.csv) retains fingerprints for 255 articles. The [provision table](../../../../data/government_procurement/coverage.csv) records the exact scope of each model. For partial entries read the remaining limits in `gap`. Context entries do not claim theorem coverage. The [source list](../../../../data/government_procurement/sources.csv) identifies official editions. Source bindings can contain excerpts. Supplementary instruments awaiting registration keep their own identifiers.

From the repository root run the independent fraction calculations, 72 scoring replays, 110 end-to-end replays and reference checks with the pinned Lean toolchain.

```sh
python scripts/government_procurement/check.py
python scripts/government_procurement/run.py < data/government_procurement/examples/before.json
python scripts/government_procurement/run.py < data/government_procurement/examples/nonleader.json
python scripts/government_procurement/run.py audit < data/government_procurement/examples/threshold.json
```

The first two JSON outputs report scaled benchmarks of 10000 and 8800. The last one returns `review`, pending bidder 1 and an empty ranking. Use a common positive integer price unit per lot. When triggered, the review field takes 0 for pending, 1 for a substantiated price or 2 for failure to substantiate it.

Adapted from RuleGauge’s government procurement work dated 13 December 2026. [MIT notice](../../../../data/government_procurement/LICENSE). Legal interpretation and case facts require independent review.

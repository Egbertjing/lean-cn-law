# Scoring experiments and limits

Consider bids that survive all required screening. Let each bid have weighted quality points `q`, a positive evaluated price `p` and the same maximum price points `W`. At the minimum evaluated price `b`, the total is `q + W × b / p`. Use exact fractions throughout. The [Chinese derivation](../../../topics/economic/government-procurement-scoring.md) gives integer constructions and boundary proofs.

## When can the leader change?

For a cheaper bid A and a more expensive bid B, A's price advantage is `W × b × (1/pA − 1/pB)`. A new low price reduces this advantage. With fixed quality scores a strict reversal can therefore favor the more expensive incumbent. In the [five-bid example](government-procurement.md), A and B tie at a benchmark of 90. A leads at 100 and B leads at 88. The new bid loses within its own brand.

A high price can also change the roster **before** scoring. In [Spillover](../../../../CnLaw/Examples/GovernmentProcurement/Spillover.lean) six offers total 5,305. Adding a seventh at 995 makes 450 exactly half the mean. At 996 the strict test fires. The two other thresholds both equal 450, and there is no independent expert trigger. The budget is 1,000 with no separate ceiling. The calculation includes two bidders of the same brand in the sample.

| Seventh price | Review of 450 | Benchmark | Bidder 2 | Bidder 3 |
|---:|---|---:|---:|---:|
| 995 | No trigger | 450 | 59 | **59.5** |
| 996 | Pending | — | — | — |
| 996 | Substantiated | 450 | 59 | **59.5** |
| 996 | Excluded after review | 900 | **84** | 82 |

[OwnPrice](../../../../CnLaw/Examples/GovernmentProcurement/OwnPrice.lean) separates a change in a bidder's own price at fixed membership from a change in someone else's review status. In its four-bid example only prices 91–93, combined with the other low bidder failing the review, yield a sole first place for bidder 2 in both ranking columns. This statement covers the 33 specified price and outcome combinations only.

## Reading an end-to-end result

Use a single positive integer price unit, unique bidder IDs and the applicable policy and review facts. The goods example uses a single product. Pure services use bidder IDs independently of brand. `limit = 0` means the tender has no separate ceiling. Enter externally confirmed facts for qualification, conformity and any expert trigger.

| Stage | What remains to check |
|---|---|
| `noOpen`, `noEvaluate`, `shortPool` | Distinguish insufficient submissions, insufficient qualified bidders and insufficient eligible entries before review. |
| `review`, `shortValid` | Resolve all pending reviews before counting survivors. |
| `brandPending`, `invalidDecision` | Supply exactly one eligible representative for each tied brand using the prescribed process. |
| `ranked` | Compare the original-price and adjusted-price columns. An overall tie can remain. |

## Reproduction

Run `python scripts/government_procurement/check.py`. The [fraction-based evaluator](../../../../scripts/government_procurement/low_price_review/oracle.py) and [integer checks](../../../../scripts/government_procurement/low_price_review/verify.py) cover 99 process fixtures and an experimental grid of 110,592 evaluations. For 55,296 pairs varying the discount alone, 4,236 pairs change the representative or rank. Among 8,652 qualifying resampling controls, 324 introduce a new review. The main model uses a single fixed sample. See the [result counts](../../../../data/government_procurement/low_price_review/results.json) and [inputs](../../../../data/government_procurement/low_price_review/scenarios.json). These frequencies describe the grid only.

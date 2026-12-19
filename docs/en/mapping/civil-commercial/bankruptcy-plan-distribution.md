## Who must wait after a court ends execution of a reorganization plan?

[PRC Enterprise Bankruptcy Law](https://xzfy.moj.gov.cn/c/2021-01-06/487747.shtml), Article 93(2)–(3), adopted 27 August 2006, effective 1 June 2007 (`cn_03_020`). Module `CnLaw.Semantics.CivilCommercial.Bankruptcy.PlanDistribution`, namespace `CnLaw.Semantics.Bankruptcy.PlanDistribution`.

| Provision | Test and scope | Proofs |
| --- | --- | --- |
| 93(2) | Once the court terminates execution, adjustment commitments lapse and payments remain effective. Deduct plan payments from the original claim in fen. No balance is returned for an absent or unconfirmed order, a zero claim or payments exceeding the claim. | `account_unavailable`, `payment_preserved` |
| 93(2)–(3) | For a reconciled account, the catch-up test requires a positive balance and a recovery rate no higher than any peer’s. These conditions suffice for that test. | `account_gate_iff` |
| 93(3) | Universal equality blocks everyone if any two rates differ. Under catch-up, someone passes exactly when a balance remains. All who pass have the same rate. With a balance outstanding, the readings disagree on whether anyone passes exactly when rates differ. | `unequal_blocks_all`, `catchUp_exists_iff`, `tied_minima`, `disagreement_iff` |

[An objection to screening item 17](https://github.com/lean-cn-law/lean-cn-law/issues/443#issuecomment-7644015999) questions whether lower-paid peers must also wait (`db18654231f3`). At recoveries of 20/100, 20/200 and 0/50, only the third creditor passes the catch-up test. At 5/50 the third ties with the second and both pass. Universal equality blocks all three in both rounds. Each reading remains `unverified`.

Supply the full same-rank group for one round, including the claimant and unpaid peers. The model assumes cumulative payments divided by the original claim. Resolve invalid accounts before drawing group conclusions. The tests leave funding, actual payouts, restitution and security interests open.

`lapse_exact` preserves all three states of the order. `equal_member_iff` and `catch_up_member_iff` test the unpaid share, membership and cross products for each person. `reading_correspondence` fixes both candidates’ scope and result, and `order_invariant` proves that reordering preserves each person’s result. With 1/3 and 2/6, the 2/6 record qualifies under both readings in either position.

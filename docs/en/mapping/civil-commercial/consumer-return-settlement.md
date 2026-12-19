## How does a refund in two instalments differ from a single full refund?

[Article 18(2) of the Regulations for Implementing the Law of the PRC on the Protection of Consumer Rights and Interests](https://www.mee.gov.cn/zcwj/gwywj/202403/t20240320_1068830.shtml) (State Council Order No. 778, promulgated 15 March 2024, effective 1 July 2024) maps to `returnSettlement` in [ReturnSettlement.lean](../../../../CnLaw/Semantics/CivilCommercial/ConsumerProtection/ReturnSettlement.lean).

A receipt shows RMB 100 and the consumer paid RMB 80. If the trader fails to prove the difference and refunds RMB 80 followed by RMB 20, the initial shortfall is RMB 20 and the remaining balance is zero. With proof, a single RMB 80 refund suffices. The same pricing rule applies when the actual price is higher.

| Check | Result | Lean evidence |
| --- | --- | --- |
| Applicability | The trader performs a return obligation under national rules or an agreement with the consumer. Negative and unresolved findings remain distinct and neither yields amounts. | `applies_iff`, `no_basis_no_amount` |
| Price evidence | Confirmed failure to prove a difference leaves the receipt price controlling even if the actual price is missing. Other cases reuse `refundPrice`. Equal prices resolve uncertain proof. Different prices with unresolved proof leave the amount open. | `invoice_basis`, `proven_difference`, `equal_prices`, `uncertain_difference`, `missing_actual`, `missing_invoice` |
| Refund history | Missing records differ from a confirmed empty history. Compare the first positive refund and the total with the amount due. Excess payments leave zero shortfall. | `missing_records`, `first_le_sum`, `single_payment_iff`, `split_refund`, `balance_le_initial` |

This reading treats the second sentence as changing the price basis while retaining the single-payment requirement. Group transfers across channels into verified refund events in chronological order. Amounts are in fen. The shortfalls describe the record at review time and leave entitlement, lateness and treatment of excess payments open.

`settlement_exact` gives both exact shortfalls for any sequence of refunds and all evidence states under statutory, agreed and concurrent grounds. With only an agreement, a proven difference, a receipt for 120 fen and 90 fen paid, refunds of 40 and 50 fen leave first and cumulative shortfalls of 50 and 0 fen. Swapping the prices gives 80 and 30 fen.

`basis_exact` and `basis_negated_iff` show that prices and refund records do not affect the status of the grounds for a return. A negative result requires and follows from a negative finding on trader status or on both statutory and contractual grounds. With only contractual grounds established, unverified and disproved trader status both leave the amount absent. The former remains unresolved.

## Normal labour and pay components in a minimum wage check

[Minimum Wage Provisions](https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020211230630480094696.pdf), Ministry of Labour and Social Security Order No. 21, issued 20 January 2004 and effective 1 March 2004, Articles 3, 5 and 12. The [Lean model](../../../../CnLaw/Semantics/Social/WagePayment/MinimumWageComponents.lean) checks one full month or one hour in integer fen.

Suppose a full-time employee takes statutory paid annual leave and the monthly floor is CNY 2,000. Eligible wages of CNY 1,999.99 still fall one fen short even with one fen in overtime pay. If two records describe the same allowance as night work and heat exposure, it is excluded once.

| Provision | Check | Theorems |
|---|---|---|
| Arts. 3 and 12(3) | Contractual work within the applicable hours, qualifying statutory leave and lawful social activities during statutory hours qualify. Only failure attributable to the worker triggers the exception. Other causes require separate rules. Unknown facts remain unresolved. | `deemed_normal`, `exception_iff`, `no_service` |
| Art. 5 | Use monthly rates for full-time employment and hourly rates for part-time employment. Missing or zero rates and mismatched units yield no figure. | `floor_pending_iff`, `gap_pending_iff` |
| Art. 12(1) | Exclude overtime, special working condition allowances and statutory welfare benefits from wages due. Count matching entries once per ID. Equal amounts under distinct IDs remain separate. Conflicting amounts or inclusion decisions require review. | `duplicate_ignored`, `conflicting_rows_pending`, `excluded_cannot_fill`, `meets_iff` |
| Art. 12(2) | For piecework, commissions and similar forms with verified scientific and reasonable quotas, check actual pay separately using the same exclusions as a modelling assumption. Unverified or unreasonable quotas leave the wages-due check intact. Ordinary time pay uses paragraph 1 alone. | `quota_comparison`, `due_independent`, `paid_pending_iff` |

Verify coverage, work facts, local rates and local rules externally. Split mixed items and reconcile IDs by worker, period and underlying item. Missing statements and classifications remain unresolved. A confirmed empty statement totals zero. A zero gap meets the floor. The gap alone establishes neither arrears nor damages. Locality selection, partial-period conversions and deductions are outside scope.

`monthly_exact` and `hourly_exact` preserve the positive rate selected regardless of the other field. `selected_payment` connects that rate, the statement units and the quota condition to both amounts. With rates of 200,000 fen per month and 2,000 fen per hour, amounts of 199,999 and 1,999 fen each fall short by one fen in the correct unit. An hourly comparison with a monthly amount due leaves only that result unresolved if the paid statement is valid.

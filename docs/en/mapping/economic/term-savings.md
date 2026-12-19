## Which part of a personal lump-sum time deposit earns the demand rate?

This model covers ordinary personal RMB lump-sum time deposits as of 18 December 2026. Opening and deposit coincide and the certificate rate matches the applicable posted opening rate. The model compares verified day indices with the actual maturity date. It does not convert calendar months into fixed day counts.

| Withdrawal | Posted rate | Lean checks |
|---|---|---|
| Ordinary early withdrawal, full or partial | Demand rate on withdrawal for the amount drawn. The balance earns the opening term rate if held to maturity. | `early_split`, `cent_boundary` |
| A statutory holiday prevents withdrawal at maturity and the customer withdraws the day before the institution's holiday starts | Early paperwork, maturity interest. The holiday can start before maturity. | `holiday_iff`, `holiday_term`, `unresolved_holiday` |
| At maturity, with or without a rate change | Opening term rate throughout the original term | `maturity`, `adjustment_invariant` |
| Overdue without agreed automatic renewal | The same principal earns the opening term rate for the original term and the withdrawal-day demand rate only for the excess period. | `adjacent_days`, `overdue` |

`selectPlan` in `CnLaw/Semantics/Economic/Finance/TermSavings.lean` uses integer fen. Drawing RMB 99.99 early from RMB 100 leaves one fen, subject to separate processing requirements. Nonpositive principal or request, overdrawing, maturity at or before opening and withdrawal before opening are input errors. Missing dates or unresolved holiday eligibility do not imply ordinary early withdrawal. See `invalid_amount`, `invalid_dates` and `missing_dates`.

Check the depositor's wishes and any effective automatic renewal agreement covering this maturity. After maturity, an agreement yields `rollover` and uncertainty yields `checkAgreement`. Both retain only the original term rate basis. Verify actual renewal, new principal, term and rate separately. At and after maturity only the amount drawn is assessed. Article 29 certificate and identification requirements for depositors and agents, withdrawal counts, minimum balances, quotes, day counts, conversions, rounding, authorization and deposit insurance remain outside the model.

Article 30 of the implementing rules does not address partial withdrawals separately. Applying the holiday exception to the amount withdrawn in part is an interpretation used for this model. It does not determine whether the bank must accept the request.

### Sources and versions

- [Savings Administration Regulations](https://www.nfra.gov.cn/cbircweb/download/downloadPdf?docId=879944&itemId=927&zcfg=0), State Council Order 107, effective 1 March 1993, revised by Order 588 on 8 January 2011. Articles 18, 23–26, 29, 38 and 40. Earlier transitional deposits are excluded.
- [PBOC Circular 7 of 1993](https://www.pbc.gov.cn/zhengwugongkai/attachDir/2025/11/2025111818021649458.pdf), effective 14 January 1993, Articles 15(2), 26–28 and 30. The usual initial minimum does not establish a residual minimum. Read Article 28 subject to the renewal exception in Article 25 of the Regulations. [PBOC Circular 77 of 1999](https://www.pbc.gov.cn/zhengwugongkai/attachDir/2025/11/2025111818141394547.pdf#page=5), effective 1 April 1999, Article 11 supplies the maturity rule. The printed 存人日 is read in context as the deposit date.
- [Implementation background for Circular 129 of 2005](https://fzggw.cq.gov.cn/zwxx/xwbd/202003/t20200319_5773730.html) concerns discretion for other products and does not establish unrestricted early interest terms for this product. The [Q3 2015 monetary policy report](https://www.pbc.gov.cn/goutongjiaoliu/113456/113469/2973791/2015110619161324598.pdf#page=21) describes removal of deposit rate ceilings. The [Q4 2020 report](https://jrj.sh.gov.cn/cmsres/52/52d90c03469f4a86a9dcca3338215f06/acddb74fad389db27ef3f1561ab38bc9.pdf#page=13) covers Circular 59 of 2020 and the phaseout of early rates tiered by elapsed term. These materials supply no transaction-specific rate.
- [PBOC Order 5 of 2026](https://jrj.sh.gov.cn/ZXYW178/20261130/7904add2df274653a50fabceebd97ead.html), Article 31, takes effect on 21 March 2027, repeals the above 1999 and 2005 instruments and addresses inconsistent 1993 interest rules. The [PBOC explanation](https://jr.jl.gov.cn/jrzc/zcjd/202612/t20261203_3691569.html) distinguishes existing contracts from new ones. For a deposit spanning the change, establish which rules govern the contract before applying this model.

`holiday_missing_iff` and `holiday_excluded_iff` distinguish missing evidence from exclusion using the raw facts and dates. `early_missing_iff` gives the exact pending cases for valid early withdrawals. For a withdrawal on day 99 with collection at maturity blocked, a holiday starting on day 100 is adjacent and one starting on day 101 is not. An unknown start leaves the rate unresolved.

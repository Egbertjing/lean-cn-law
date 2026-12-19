## 退货时，分两次退足与一次退清有什么区别？

[《中华人民共和国消费者权益保护法实施条例》第18条第2款](https://www.mee.gov.cn/zcwj/gwywj/202403/t20240320_1068830.shtml)（国务院令第778号，2024年3月15日公布，2024年7月1日起施行）对应 [ReturnSettlement.lean](../../../CnLaw/Semantics/CivilCommercial/ConsumerProtection/ReturnSettlement.lean) 中的 `returnSettlement`。

凭证写明100元，消费者实付80元。经营者未能证明差价，先退80元再退20元，首次少退20元，累计缺口为零。若经营者能够证明差价，一次退80元就没有缺口。实付价高于凭证价时也按同一规则处理。

| 核对事项 | 判断 | Lean 证据 |
| --- | --- | --- |
| 适用依据 | 经营者依国家有关规定或与消费者约定履行退货义务。未确认适用时保留否定或未定状态，不给出金额。 | `applies_iff`、`no_basis_no_amount` |
| 价款证据 | 确认未能证明差价时按凭证价，即使实付金额未录入。其他情形复用 `refundPrice`。两价相同无需等待证明结论，两价不同且证明状态未定时暂不计算。 | `invoice_basis`、`proven_difference`、`equal_prices`、`uncertain_difference`、`missing_actual`、`missing_invoice` |
| 履行记录 | 缺记录与确认尚未退款分开处理。按时间顺序取首笔正额退款和累计退款，分别计算不足部分，超额时缺口记零。 | `missing_records`、`first_le_sum`、`single_payment_iff`、`split_refund`、`balance_le_initial` |

模型将第二句理解为改变计价依据，沿用第一句的一次性要求。一次履行涉及多个支付渠道时，需先核实并归并同一次履行的入账。金额以分计。缺口仅反映核对时的金额，不判断退货权是否成立、是否逾期或如何处理超付。

`settlement_exact` 对法定、约定以及二者同时成立的路径证明首次与累计缺口的精确值，覆盖任意退款记录和证据缺失。仅有约定、差价已证，凭证价120分、实付90分，分次退40分和50分，缺口为50分与0分。对调两种价格，缺口变为80分与30分。

`basis_exact` 和 `basis_negated_iff` 证明退货依据的核对结果与价格和退款记录无关。只有经营者身份被否定，或法定、约定两种依据均被否定，第一项才是否定。仅约定依据成立时，经营者身份尚待核实与已被否定都不输出金额，但前者仍须保留待核状态。

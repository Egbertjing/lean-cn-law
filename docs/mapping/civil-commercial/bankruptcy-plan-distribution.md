## 重整计划执行终止后，谁还需要等待分配？

[《中华人民共和国企业破产法》](https://xzfy.moj.gov.cn/c/2021-01-06/487747.shtml)第93条第2、3款，2006年8月27日通过，2007年6月1日施行（`cn_03_020`）。模块 `CnLaw.Semantics.CivilCommercial.Bankruptcy.PlanDistribution`，命名空间 `CnLaw.Semantics.Bankruptcy.PlanDistribution`。

| 条款 | 判断及适用范围 | 证明 |
| --- | --- | --- |
| 93(2) | 法院裁定终止执行后，调整承诺失效，计划内已受清偿仍有效。按调整前核定债权额（分）扣除已受清偿。无裁定、裁定待查、原额为零或受偿超过原额，均不输出余额。 | `account_unavailable`、`payment_preserved` |
| 93(2)–(3) | 对成功核账的债权，补差条件等价于余额为正且本人受偿比例不高于任何其他同顺位债权人。 | `account_gate_iff` |
| 93(3) | 若要求全员比例相等，任意两人比例不同就会阻断全组。若允许先补差，只要有人未足额受偿就有人通过，通过者比例相同。有余额时，两种解释就“有没有人通过”产生分歧，当且仅当组内存在比例差。 | `unequal_blocks_all`、`catchUp_exists_iff`、`tied_minima`、`disagreement_iff` |

[民商法复核帖第17项的异议](https://github.com/lean-cn-law/lean-cn-law/issues/443#issuecomment-7644015999)质疑初筛线索 `db18654231f3` 将等待条件同样施加给落后者。例如三人累计受偿额与原债权额分别为 20/100、20/200、0/50，补差读法下只有第三人通过。第三人补至 5/50 时，第二、三人并列。全员相等读法下这两轮都无人通过。两种解释均为 `unverified`。

调用方须提供同一轮完整的同顺位名单，包含本人和零受偿者。按累计受偿额与调整前债权额比较是模型假设。核账失败须查明原因，不能删掉该人后推断整组结论。模型只检查余额及比例条件，未判断资金是否充足、实际分配金额、返还义务或担保效力。

`lapse_exact` 保留裁定的三种事实状态。`equal_member_iff` 和 `catch_up_member_iff` 逐人检验余额、成员身份和与全表的交叉乘积。`reading_correspondence` 固定两种候选读法的范围和结论，`order_invariant` 证明重排不影响任一人的判断。比例为1/3与2/6时，2/6的记录排在第二或第一，两种读法下均通过。

## 财产案件上诉预交与受理费减半

[《诉讼费用交纳办法》](https://www.court.gov.cn/jianshe/xiangqing/5092.html)（国务院令第481号，2007年4月1日起施行）第13条第（一）项、第15至17条、第20条第1款、第22条第2款，与[民诉法解释](https://ipc.court.gov.cn/zh-cn/news/view-6228.html)（2022年修正，4月10日起施行）第202、206条。[PropertyFeeReview](../../../CnLaw/Semantics/Procedural/CivilProcedure/PropertyFeeReview.lean) 复用 [CourtFees](../../../CnLaw/Semantics/Procedural/CivilProcedure/CourtFees.lean) 的分档计费与上诉基数。

- 先核实是否应预交，包括追索劳动报酬可不预交等例外。按同一方的上诉方式分组，输入不服部分金额（分）。共同上诉只按已核共同请求额计一份，分别上诉逐份计算。两人分别上诉各5000元，各预交50元。共同上诉且核定总额1万元时，只预交50元。共同金额缺失时保留待核项，不相加推定。见 `joint_one`、`individual_count`、`separate_parties`。
- 调解结案、当事人申请撤诉、适用简易程序，任一事由适用时按同一笔全额减半一次。按撤诉处理不自动填作申请撤诉。预交与减半分步核算，不推定已作决定或实际退费。见 `once`、`summary_withdrawal`、`appeal_withdrawal`、`missing_iff`。
- `whole_fen_iff` 证明全额以十万分之一元计时，单位数能被2000整除才可在减半后精确写成整分，反之亦然。`second_band_fen` 证明在1万元以上至10万元（含）一档，简易程序申请撤诉时，这等价于超出1万元的部分为80分的整数倍。10000.01元与10000.80元分别算得25.000125元和25.01元。模型不指定实收舍入方式。

`individual_exact` 从每人原始上诉请求逐项计算预交额。分别上诉的请求为1万元、未核、2万元时，依次为50元、待核、300元。`groups_exact` 通过组间拼接保留每组顺序和每个缺失位置。

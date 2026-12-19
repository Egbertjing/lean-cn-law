## 政府采购方式的事由对照

同一项目确实来不及招标，两份模型为什么可能给出不同结果？[MethodGrounds](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodGrounds.lean#L55) 直接采用传入的紧急事由。[Route](../../../CnLaw/Semantics/Economic/GovernmentProcurement/Route/Choice.lean#L110) 还核对紧迫情况能否预见、是否因采购人拖延所致。把单纯的时限事实和审查后的事由分开，即可核对两种输入下的结果。

依据[《政府采购法》](https://www.sac.gov.cn/xxgk/flfg/art/2015/art_554940d0594a40a6a877dfebf36f9f44.html)（2014 年 8 月 31 日修正，`cn_05_032`）第 29 至 32 条和[《实施条例》](https://www.mof.gov.cn/zhengwuxinxi/zhengcefabu/201502/t20150227_1195516.htm)（国务院令第 658 号，2015 年 3 月 1 日施行）第 26、27 条。限同一货物或服务项目。这里只核对普通采购事由，工程、公开招标门槛、批准及程序另核。

### 如何核对

[对照模块](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodAgreement.lean)用 `FactStatus.ofBool` 将已查明的布尔事实转成“成立”或“否定”，比较完整返回值。未决事实不能直接当作否定。所有定理位于 `RuleGauge.MethodAgreement`，见[登记分片](../../../data/semantic_coverage/procurement-method-agreement.json)。

| 条款 | 事实及适用边界 | 证明 |
| --- | --- | --- |
| 第 29 条 | 邀请招标。项目特殊性与由此引起的供应范围限制共同对应 `specialLimited`。公开招标费用占比过大是独立路径。 | [`invitation_agrees`](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodAgreement.lean#L35) |
| 第 30 条、条例第 26 条 | 竞争性谈判。逐项传递招标失败和需求不确定的事实。总价无法预估的原因须事先核定。对紧急路径先核对条例条件，两种判断一致。 | [`negotiation_agrees`](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodAgreement.lean#L56) |
| 第 30 条第三项 | 若把时间不足直接当作紧急事由，何时会改变整项判断？见下方四项事实对照。 | [`urgency_gap_iff`](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodAgreement.lean#L65)、[`delay_pair`](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodAgreement.lean#L75) |
| 第 31 条第三项 | 单一来源添购。既往添购和本次金额按分累计，上限为原合同采购金额的 10%。零额可能满足上限，仍须排除本次没有添购的情形。 | [`top_up_agrees`](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodAgreement.lean#L86)、[`zero_increment`](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodAgreement.lean#L110) |
| 第 31 条、条例第 27 条 | 唯一来源按 `Route.Grounds.uniqueSource` 核定，涉及不可替代技术或特殊公共服务要求与供应唯一性的因果联系。紧急情况下不能向其他供应商采购的原因另核。添购路径关闭时仍检查前两项。 | [`sole_source_agrees`](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodAgreement.lean#L99) |
| 第 31 条第三项 | 恰好达到上限时，继续向原供应商采购的必要性若未查明，保留待定。超出一分即足以否定添购项。 | [`pending_at_cap`](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodAgreement.lean#L118) |
| 第 32 条 | 询价。规格和标准均统一才对应 `uniform`。还须核实现货及价格条件。同样的输入若改为服务，两边都拒绝询价。 | [`inquiry_agrees`](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodAgreement.lean#L132) |

### 可独立复算的边界

- **时间不足。** 分别切换时间不足、不可预见、采购人拖延、已招标但无人投标四项事实，其余事由均排除。16 种组合中，直接传入时限事实只在一种组合下改变结果。此时招标来不及，情况可预见且由采购人拖延所致，也没有其他成立的事由。只去掉拖延这一原因，两个判断均成立。若已有无人投标这一独立事由，即使紧急路径不成立，谈判事由仍成立。
- **累计添购。** 原合同 10,000 分，已添购 900 分，项目一致性要求已证实。再添购 100 分恰好达到上限，是否必须向原供应商添购决定该项能否成立。若再添购 101 分，累计超限一分。这个上限只约束第三项，不能用它否定全部单一来源事由。

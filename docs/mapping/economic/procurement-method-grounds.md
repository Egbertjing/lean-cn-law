## 政府采购四种采购方式的法定事由与累计添购上限

[《中华人民共和国政府采购法》](https://www.sac.gov.cn/xxgk/flfg/art/2015/art_554940d0594a40a6a877dfebf36f9f44.html)（2014-08-31 修正，`cn_05_032`）。模块及命名空间 `CnLaw.Semantics.Economic.GovernmentProcurement.MethodGrounds`。

政府采购法第29至32条，限货物或服务。按同一项目分别核各项事由。邀请招标、竞争性谈判、单一来源和询价分别输出事由。累计额跨越一成只排除添购项。

| 条文与证明 | 场景与结论 | 定理 |
| --- | --- | --- |
| [第29条](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodGrounds.lean#L34) | 邀请招标可基于特殊性所致的供应范围限制，也可独立基于公开招标费用占比过大。 | `CnLaw.Semantics.Economic.GovernmentProcurement.MethodGrounds.invitation_iff` |
| [第29条](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodGrounds.lean#L39) | 费用路径已排除时，有限供应范围仍须有项目特殊性依据。 | `CnLaw.Semantics.Economic.GovernmentProcurement.MethodGrounds.limited_alone` |
| [第30条](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodGrounds.lean#L79) | 分开核验三类招标失败、技术或性质导致的需求不明、紧急时效、总价无法预先计算。 | `CnLaw.Semantics.Economic.GovernmentProcurement.MethodGrounds.negotiation_iff` |
| [第30条](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodGrounds.lean#L87) | 招标所需时间不能满足用户紧急需要时，其他项不明也能满足谈判事由。 | `CnLaw.Semantics.Economic.GovernmentProcurement.MethodGrounds.urgency_independent` |
| [第30条](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodGrounds.lean#L91) | 规格和要求均可确定时，技术复杂本身不满足第二项。 | `CnLaw.Semantics.Economic.GovernmentProcurement.MethodGrounds.complexity_alone` |
| [第31条](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodGrounds.lean#L108) | 添购同时核原项目一致性或服务配套、原供应商续购必要性和累计上限。 | `CnLaw.Semantics.Economic.GovernmentProcurement.MethodGrounds.addition_iff` |
| [第31条](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodGrounds.lean#L115) | 累计额恰达一成可通过金额测试，再多一分即失败。 | `CnLaw.Semantics.Economic.GovernmentProcurement.MethodGrounds.last_fen` |
| [第31条](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodGrounds.lean#L123) | 原合同金额除以十余九分时，既往一分添购仍能改变本次结果。 | `CnLaw.Semantics.Economic.GovernmentProcurement.MethodGrounds.prior_matters` |
| [第31条](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodGrounds.lean#L148) | 唯一来源、紧急且不能另购、合格添购为替代事由。 | `CnLaw.Semantics.Economic.GovernmentProcurement.MethodGrounds.sole_source_iff` |
| [第31条](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodGrounds.lean#L153) | 添购超限且非唯一供应商，仍须独立核对不可预见紧急情况与另购障碍。 | `CnLaw.Semantics.Economic.GovernmentProcurement.MethodGrounds.over_cap` |
| [第31条](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodGrounds.lean#L159) | 发生不可预见紧急情况，能否另购未明，其他两项均不成立时保留待定。 | `CnLaw.Semantics.Economic.GovernmentProcurement.MethodGrounds.urgent_but_alternatives_unknown` |
| [第32条](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodGrounds.lean#L173) | 询价须是货物，且规格与标准统一、现货充足、价格变动小。 | `CnLaw.Semantics.Economic.GovernmentProcurement.MethodGrounds.inquiry_iff` |
| [第32条](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodGrounds.lean#L179) | 纯服务不走本条询价路径。 | `CnLaw.Semantics.Economic.GovernmentProcurement.MethodGrounds.services_excluded` |
| [第32条](../../../CnLaw/Semantics/Economic/GovernmentProcurement/MethodGrounds.lean#L182) | 现货是否充足未明时，价格稳定也不足以确定事由。 | `CnLaw.Semantics.Economic.GovernmentProcurement.MethodGrounds.uncertain_stock` |

一般适用条件、公开招标门槛、第27条批准及实施条例等程序另核。特殊性、供应唯一性和因果关系由外部查明。未证实的事实保留待定，金额均用已核实的分值。既有 ProcurementPanel 检查人员构成，第49条处理补充合同。本题核采购方式选择前的实体事由。

## 印花税的计价替代、两类免税凭证和申报管辖

[《中华人民共和国印花税法》](https://jiangsu.chinatax.gov.cn/art/2021/6/10/art_23636_1288.html)（2021-06-10 通过，2022-07-01 施行，`cn_05_063`）。模块及命名空间 `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue`。

| 法条与证明 | 事实与结论 | 定理 |
| --- | --- | --- |
| [第6条](../../../CnLaw/Semantics/Economic/StampDuty/PriceAndVenue.lean#L37) | 未列明金额时，零结算额仍为金额。结算情况待核不能越过顺位。 | `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.settled_value_controls`, `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.settlement_missing` |
| [第6条](../../../CnLaw/Semantics/Economic/StampDuty/PriceAndVenue.lean#L43) | 确实不能确定结算金额时，依法应执行政府定价或指导价的，不能用市价填补该口径缺口。 | `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.controlled_price_only`, `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.settlement_unavailable_iff` |
| [第7条](../../../CnLaw/Semantics/Economic/StampDuty/PriceAndVenue.lean#L73) | 以过户登记时的前一交易日为准。确认无收盘价才用面值，记录待核不够。 | `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.previous_close_first`, `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.face_only_without_close`, `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.valuation_missing_iff` |
| [第12条](../../../CnLaw/Semantics/Economic/StampDuty/PriceAndVenue.lean#L106) | 须核实非营利性医疗卫生机构作为采购方。仅作卖方不满足该路径。 | `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.medical_exemption_iff`, `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.seller_not_buyer` |
| [第12条](../../../CnLaw/Semantics/Economic/StampDuty/PriceAndVenue.lean#L127) | 个人订立电子订单仍须核对相对方是否为电子商务经营者。 | `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.electronic_order_iff`, `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.counterparty_unresolved` |
| [第13条](../../../CnLaw/Semantics/Economic/StampDuty/PriceAndVenue.lean#L151) | 境内主体转移不动产产权以不动产所在地为准。普通凭证按机构所在地或个人的书立地、居住地分流。 | `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.realty_override`, `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.personal_venue_iff`, `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.entity_location` |
| [第14条](../../../CnLaw/Semantics/Economic/StampDuty/PriceAndVenue.lean#L175) | 境外主体的境内代理人待查时，不能确定扣缴，也不默认自行申报。 | `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.agent_or_self`, `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.agent_unresolved` |

第6、7条分别限未列明金额的应税合同或产权转移书据、无转让价格的证券交易。不能仅因字段缺失启用替代计价。金额均按本笔计税依据的分值输入，须先核实数量、时点及适用的价格规则。已列金额的处理可对照 `CnLaw.Semantics.StampTaxSchedules`。

第12条只检查第七、八项的凭证资格。医疗卫生机构设立须经县级以上人民政府卫生健康行政部门批准或备案，见[财政部、税务总局公告2022年第22号第四部分](https://app.www.gov.cn/govdata/gov/202206/30/486707/article.html)。第13条限境内纳税人的非证券凭证。第14条只分流境外单位或个人的非证券扣缴与自行申报，申报地点另见[税务机关答复](https://tianjin.chinatax.gov.cn/11200000000/0300/030005/20231030142446878.shtml)。

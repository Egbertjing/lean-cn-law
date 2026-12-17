## 区分城建税纳税与扣缴主体并核验两税对应时序

[《中华人民共和国城市维护建设税法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193055/content.html)（2020-08-11 通过，2021-09-01 施行，`cn_05_057`）。模块及命名空间为 `CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming`。

| 法条 | 事实、范围与结论 | 定理 |
| --- | --- | --- |
| [第1条](../../../CnLaw/Semantics/Economic/Taxation/MaintenanceTaxTiming.lean#L32) | 境内缴纳两税之一即可满足主体条件。一项已排除、另一项未核仍待定。 | `CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming.taxpayer_iff`, `CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming.either_tax_suffices` |
| [第6条](../../../CnLaw/Semantics/Economic/Taxation/MaintenanceTaxTiming.lean#L58) | 制定减免规定须有法定需要和适用情形。已规定而未报备才认定报备缺口。 | `CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming.discretion_iff`, `CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming.reporting_iff` |
| [第6条](../../../CnLaw/Semantics/Economic/Taxation/MaintenanceTaxTiming.lean#L69) | 有权而尚未规定无报备缺口。已作规定但报备待查则不下结论。 | `CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming.authority_without_measure`, `CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming.uncertain_report` |
| [第7条](../../../CnLaw/Semantics/Economic/Taxation/MaintenanceTaxTiming.lean#L110) | 每项主税须和对应城建税的纳税义务发生时间一致，并确认同时缴纳。两项均适用时逐项成立。 | `CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming.timing_iff`, `CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming.paired_iff` |
| [第7条](../../../CnLaw/Semantics/Economic/Taxation/MaintenanceTaxTiming.lean#L121) | 增值税、消费税两项时点可以不同。对调对应城建税发生日则不通过。 | `CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming.swapped_dates`, `CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming.separate_dates` |
| [第7条](../../../CnLaw/Semantics/Economic/Taxation/MaintenanceTaxTiming.lean#L132) | 发生时点或缴纳证据不足保留待查，已证未同时缴纳可以排除。 | `CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming.payment_unverified`, `CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming.missing_date` |
| [第8条](../../../CnLaw/Semantics/Economic/Taxation/MaintenanceTaxTiming.lean#L158) | 任负一项主税扣缴义务满足主体条件。消费税一侧的缺口须单独核查。 | `CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming.agent_iff`, `CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming.consumption_gap_iff` |
| [第8条](../../../CnLaw/Semantics/Economic/Taxation/MaintenanceTaxTiming.lean#L169) | 纳税与扣缴身份可不同。两项均须扣缴时，也可能只缺增值税一侧。 | `CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming.distinct_roles`, `CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming.one_gap_only` |

第1条的主体判断与第3条不征收的税额分开。第6条覆盖重大公共基础设施建设、特殊产业和群体、重大突发事件应对等情形，需要、适用范围、国务院规定和报全国人大常委会备案的事实逐项核实。不据此计算税额或断定个案享受优惠。

第7条先按税种核清相应城建税应缴。`PairEvidence` 仅对应一项主税，`none` 表示缺少可比的发生时点。已适用两项时才合并核验。按[国家税务总局公告2021年第26号](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5194992/content.html)第五项外部核对同一缴纳地点、同一缴纳期限内一并缴纳，不能只比较到账时刻。第三项增值税免抵税额的专门申报口径另核。

第8条分别确认单位或个人有无各项扣缴义务。只有相应主税已扣缴且存在应扣城建税时才核验履行，未到核验时点填待定。未判断主税本身的扣缴违规、滞纳金或处罚。示例均为合成输入。

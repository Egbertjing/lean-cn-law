## 核验摩托车购置税门槛、一次征收与登记前缴税

[《中华人民共和国车辆购置税法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193038/content.html)（2018-12-29 通过，2019-07-01 施行，`cn_05_054`）。模块及命名空间为 `CnLaw.Semantics.Economic.Taxation.VehicleAcquisitionFiling`。

| 法条 | 事实、范围与结论 | 定理 |
| --- | --- | --- |
| [第1条](../../../CnLaw/Semantics/Economic/Taxation/VehicleAcquisitionFiling.lean#L32) | 境内取得并自用还须严格超过150毫升，正分数恰等于门槛时排除。 | `CnLaw.Semantics.Economic.Taxation.VehicleAcquisitionFiling.motorcycle_iff`, `CnLaw.Semantics.Economic.Taxation.VehicleAcquisitionFiling.threshold_excluded` |
| [第1条](../../../CnLaw/Semantics/Economic/Taxation/VehicleAcquisitionFiling.lean#L44) | 150.1 毫升满足排量条件，自用仍须核实。零分母不能确定排量。 | `CnLaw.Semantics.Economic.Taxation.VehicleAcquisitionFiling.fractional_excess`, `CnLaw.Semantics.Economic.Taxation.VehicleAcquisitionFiling.invalid_scale` |
| [第3条](../../../CnLaw/Semantics/Economic/Taxation/VehicleAcquisitionFiling.lean#L62) | 本次购置且同一车辆已征才适用不再征收。历史待查时保留待定。 | `CnLaw.Semantics.Economic.Taxation.VehicleAcquisitionFiling.bar_iff`, `CnLaw.Semantics.Economic.Taxation.VehicleAcquisitionFiling.history_unverified` |
| [第11条](../../../CnLaw/Semantics/Economic/Taxation/VehicleAcquisitionFiling.lean#L84) | 只匹配纳税人所在地的机关，须确认无须登记。登记要求待定时核对两个候选地域的一致性。 | `CnLaw.Semantics.Economic.Taxation.VehicleAcquisitionFiling.office_iff`, `CnLaw.Semantics.Economic.Taxation.VehicleAcquisitionFiling.residence_only` |
| [第12条](../../../CnLaw/Semantics/Economic/Taxation/VehicleAcquisitionFiling.lean#L120) | 申报与缴纳分别核第60日。任一拖至第61日即超普通期限，已超期不因另一项缺证而改变。 | `CnLaw.Semantics.Economic.Taxation.VehicleAcquisitionFiling.ordinary_deadline`, `CnLaw.Semantics.Economic.Taxation.VehicleAcquisitionFiling.last_day_and_next`, `CnLaw.Semantics.Economic.Taxation.VehicleAcquisitionFiling.missing_evidence` |
| [第13条](../../../CnLaw/Semantics/Economic/Taxation/VehicleAcquisitionFiling.lean#L148) | 缴税须先于办理注册登记。仅知同日留待查证，确知同时则不满足。 | `CnLaw.Semantics.Economic.Taxation.VehicleAcquisitionFiling.before_registration_iff`, `CnLaw.Semantics.Economic.Taxation.VehicleAcquisitionFiling.same_day_unresolved` |
| [第13条](../../../CnLaw/Semantics/Economic/Taxation/VehicleAcquisitionFiling.lean#L159) | 第30日缴税但登记在先，或第61日缴税但登记在后，两项要求互不推出。 | `CnLaw.Semantics.Economic.Taxation.VehicleAcquisitionFiling.deadlines_independent` |

第1条限主体已确认为单位或个人、车辆已确认为摩托车的情形，取得并自用依第2条核定。正分数 `(n,d)` 表示 `n/d` 毫升，不截断小数。缺证、零分母或非正排量待查。第3条查同一车辆已征记录，不能仅凭二手车身份或曾获免税推定已征。第14条减免条件消失另核。

第11至13条分别以已确认适用相应义务的应税车辆为前提。登记要求由外部核定。购置当日发生纳税义务，普通期限按外部核定的经过日数比较，同日为零。只比较购置后已发生的申报、缴税行为，不处理购置日期争议、节假日顺延、延期和未履行的逾期认定。缴税与注册登记的实际先后另行取证，`none` 表示资料不足。第13条第二款电子信息核对另核。示例均为合成输入。

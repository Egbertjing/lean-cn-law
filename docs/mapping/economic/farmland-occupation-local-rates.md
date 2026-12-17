## 耕地占用税的地区税额、调幅与搬迁免征面积

[《中华人民共和国耕地占用税法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193037/content.html)（2018-12-29 通过，2019-09-01 施行，`cn_05_053`）。模块及命名空间 `CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates`。

| 法条与证明 | 事实与结论 | 定理 |
| --- | --- | --- |
| [第3条](../../../CnLaw/Semantics/Economic/FarmlandOccupation/LocalRates.lean#L25) | 面积按有理数输入。分母或税额为零不作普通计税，固定税额下按实际面积成比例计征。 | `CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates.charge_unavailable`, `CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates.exact_charge`, `CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates.proportional_area` |
| [第4条](../../../CnLaw/Semantics/Economic/FarmlandOccupation/LocalRates.lean#L61) | 分母零待核。一、二、三亩等号各属前一档，超过三亩才进最后一档。 | `CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates.band_unavailable`, `CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates.band_boundaries`, `CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates.above_three` |
| [第5条](../../../CnLaw/Semantics/Economic/FarmlandOccupation/LocalRates.lean#L94) | 人均半亩本身不入围。可增部分的上限含等号，超一分即失败。 | `CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates.uplift_unavailable`, `CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates.uplift_iff`, `CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates.half_mu_excluded`, `CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates.uplift_cap` |
| [第7条](../../../CnLaw/Semantics/Economic/FarmlandOccupation/LocalRates.lean#L129) | 经批准搬迁的免征面积与减半面积之和等于实际面积，仅超原宅基地部分适用减半。 | `CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates.relocation_partition`, `CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates.relocation_full_iff`, `CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates.relocation_excess` |
| [第8条](../../../CnLaw/Semantics/Economic/FarmlandOccupation/LocalRates.lean#L155) | 用途改变后仍享有优惠则不触发本条。优惠待核时不能自动补缴。 | `CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates.supplemental_iff`, `CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates.changed_use_pending` |
| [第12条](../../../CnLaw/Semantics/Economic/FarmlandOccupation/LocalRates.lean#L175) | 假设第四条第二款基准为四份。降低三份超限，误用第五条上调后的六份会误判。 | `CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates.reduction_unavailable`, `CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates.reduction_limits`, `CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates.wrong_basis` |

第4条用相同单位的分子、分母表示人均亩数，返回每平方米的幅度端点（分）。分母为零返回待定。第5条和第12条共用按第4条第2款依法确定的正数基准，分别是向上和向下的数值检查。第12条限第1款其他农用地的应税用途，不含第3款不缴税情形。地方程序、省级平均税额及是否行使裁量须另核。

第3条一般计税及第7条搬迁面积用相同分母的平方米数，精确值按所示比例解释。搬迁限规定用地标准以内经批准搬迁的农村居民新建自用住宅，不含另有全免的情形。第8条只核补缴触发条件，未计算补缴差额。

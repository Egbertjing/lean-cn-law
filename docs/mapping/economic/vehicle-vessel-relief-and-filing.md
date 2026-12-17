## 车船税的减免权限、纳税地点与车辆手续

[《中华人民共和国车船税法》](https://shanghai.chinatax.gov.cn/zcfw/zcfgk/ccs/202110/t460471.html)（2019-04-23 修正施行，`cn_05_044`）。模块及命名空间 `CnLaw.Semantics.Economic.VehicleVesselTax.ReliefAndFiling`。

| 法条与证明 | 事实与结论 | 定理 |
| --- | --- | --- |
| [第4条](../../../CnLaw/Semantics/Economic/VehicleVesselTax/ReliefAndFiling.lean#L32) | 节能与新能源各可独立入围。仅剩严重灾害一项时，仍须查因灾纳税困难。其他特殊原因还须确有减免必要。 | `CnLaw.Semantics.Economic.VehicleVesselTax.ReliefAndFiling.national_ground_iff`, `CnLaw.Semantics.Economic.VehicleVesselTax.ReliefAndFiling.disaster_needs_hardship`, `CnLaw.Semantics.Economic.VehicleVesselTax.ReliefAndFiling.special_cause_only` |
| [第5条](../../../CnLaw/Semantics/Economic/VehicleVesselTax/ReliefAndFiling.lean#L61) | 公共交通车船独立判断。农村居民拥有列举车型，但主要使用地未明，不能单凭身份认定符合农村用车条件。 | `CnLaw.Semantics.Economic.VehicleVesselTax.ReliefAndFiling.provincial_class_iff`, `CnLaw.Semantics.Economic.VehicleVesselTax.ReliefAndFiling.residence_not_enough`, `CnLaw.Semantics.Economic.VehicleVesselTax.ReliefAndFiling.public_transport_independent` |
| [第7条](../../../CnLaw/Semantics/Economic/VehicleVesselTax/ReliefAndFiling.lean#L98) | 依法无需登记只看所有人或管理人所在地，一般路径看登记地或扣缴义务人所在地。 | `CnLaw.Semantics.Economic.VehicleVesselTax.ReliefAndFiling.exempt_from_registration`, `CnLaw.Semantics.Economic.VehicleVesselTax.ReliefAndFiling.ordinary_location` |
| [第7条](../../../CnLaw/Semantics/Economic/VehicleVesselTax/ReliefAndFiling.lean#L106) | 登记义务未核实，两种判断矛盾时保留待定，完全一致时沿用共同结果。 | `CnLaw.Semantics.Economic.VehicleVesselTax.ReliefAndFiling.conflicting_locations`, `CnLaw.Semantics.Economic.VehicleVesselTax.ReliefAndFiling.coincident_locations` |
| [第10条](../../../CnLaw/Semantics/Economic/VehicleVesselTax/ReliefAndFiling.lean#L134) | 登记申请、定期检验申请均触发提交义务。纳税证明与免税证明择一，另核是否完成核查。 | `CnLaw.Semantics.Economic.VehicleVesselTax.ReliefAndFiling.submission_trigger`, `CnLaw.Semantics.Economic.VehicleVesselTax.ReliefAndFiling.checked_proof_iff` |
| [第10条](../../../CnLaw/Semantics/Economic/VehicleVesselTax/ReliefAndFiling.lean#L144) | 申请定期检验只交免税证明可满足提交环节。两种证明都没交时，不能以核查记录补足。 | `CnLaw.Semantics.Economic.VehicleVesselTax.ReliefAndFiling.proof_not_verification`, `CnLaw.Semantics.Economic.VehicleVesselTax.ReliefAndFiling.missing_both_proofs` |

第4、5条只识别可授权的对象与事由。灾害和纳税困难须有因果联系，农村车辆限摩托车、三轮汽车和低速载货汽车。实际减免还取决于国务院办法、地方规定与适用期。第7条按一个候选地点核对，不将登记资料缺失解释为依法免登记。第10条第2款以车辆所有人或管理人为对象，只核登记或定期检验申请及证明与核查的先后。提交含依法可采的证明方式，未评价行政机关最终决定。

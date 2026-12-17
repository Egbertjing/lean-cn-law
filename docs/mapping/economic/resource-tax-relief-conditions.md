## 资源税的自用例外、矿山界限与减征核算

[《中华人民共和国资源税法》](https://shanghai.chinatax.gov.cn/zcfw/zcfgk/zys/202005/t453526.html)（2019-08-26 通过，2020-09-01 施行，`cn_05_056`）。模块及命名空间 `CnLaw.Semantics.Economic.ResourceTax.ReliefConditions`。

| 法条与证明 | 事实与结论 | 定理 |
| --- | --- | --- |
| [第5条](../../../CnLaw/Semantics/Economic/ResourceTax/ReliefConditions.lean#L33) | 自用产品须作直接材料并构成最终应税产品实体，实体要件未明时不确认不缴税。 | `CnLaw.Semantics.Economic.ResourceTax.ReliefConditions.continuous_use_iff`, `CnLaw.Semantics.Economic.ResourceTax.ReliefConditions.physical_input_only` |
| [第16条](../../../CnLaw/Semantics/Economic/ResourceTax/ReliefConditions.lean#L54) | 以原设计可采储量为分母，零分母未定。设计年限超过十五年时，两成含等号。 | `CnLaw.Semantics.Economic.ResourceTax.ReliefConditions.reserves_missing`, `CnLaw.Semantics.Economic.ResourceTax.ReliefConditions.reserve_threshold`, `CnLaw.Semantics.Economic.ResourceTax.ReliefConditions.reserve_boundary` |
| [第16条](../../../CnLaw/Semantics/Economic/ResourceTax/ReliefConditions.lean#L79) | 设计期恰好十五年不足。符合设计期时，剩余五年可满足年限标准，两种指标结论仍可不同。 | `CnLaw.Semantics.Economic.ResourceTax.ReliefConditions.life_threshold`, `CnLaw.Semantics.Economic.ResourceTax.ReliefConditions.short_design`, `CnLaw.Semantics.Economic.ResourceTax.ReliefConditions.distinct_measures` |
| [第6条](../../../CnLaw/Semantics/Economic/ResourceTax/ReliefConditions.lean#L109) | 天然气含硫化氢每立方米三十克入围，油气田水深三百米本身不入围。 | `CnLaw.Semantics.Economic.ResourceTax.ReliefConditions.gas_reduction_iff`, `CnLaw.Semantics.Economic.ResourceTax.ReliefConditions.gas_boundaries` |
| [第6条](../../../CnLaw/Semantics/Economic/ResourceTax/ReliefConditions.lean#L136) | 衰竭指标成立仍要核其他限制，例如再次进入不得重复享受。 | `CnLaw.Semantics.Economic.ResourceTax.ReliefConditions.mine_reduction_iff`, `CnLaw.Semantics.Economic.ResourceTax.ReliefConditions.mine_reentry_blocked` |
| [第7条](../../../CnLaw/Semantics/Economic/ResourceTax/ReliefConditions.lean#L161) | 开采尾矿可独立进入地方决定范围，不以遭受重大损失为前提。 | `CnLaw.Semantics.Economic.ResourceTax.ReliefConditions.provincial_ground_iff`, `CnLaw.Semantics.Economic.ResourceTax.ReliefConditions.tailings_without_loss` |
| [第8条](../../../CnLaw/Semantics/Economic/ResourceTax/ReliefConditions.lean#L179) | 天然气满足数值门槛也不能克服核算失败，准确性待核与已知无法准确提供有别。 | `CnLaw.Semantics.Economic.ResourceTax.ReliefConditions.accounting_iff`, `CnLaw.Semantics.Economic.ResourceTax.ReliefConditions.inaccurate_records`, `CnLaw.Semantics.Economic.ResourceTax.ReliefConditions.reduction_pending` |

计量仅接受指定精度的确值，不得先舍入再比较。水深用厘米，硫化氢含量用毫克每立方米，年限用整月，原设计可采储量与剩余量使用同一精确单位。每次只核一座矿山，分别给出两条指标路径，不允许借此任意切换标准。第6条的天然气模型只核高含硫和深水天然气，未判断其他项目。第7条只核地方可决定的对象，第8条单独核算与准确提供均须满足。

[财政部、税务总局公告2025年第12号](https://jiangsu.chinatax.gov.cn/art/2025/11/12/art_23636_11221.html)自2025-12-01施行。第六部分对连续生产要求直接材料构成最终应税产品实体。第八部分要求同一应税产品的多项减征原则上择一，衰竭期指标一经选择不得变更，原设计可采储量不明时按剩余年限。实际享受另核备查材料、累计数量或时长限制、停止后再次进入不得重复等情形。模型不推定这些后续条件已具备。

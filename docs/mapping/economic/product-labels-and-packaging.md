## 产品标识免附、包装警示与责令改正事由

[《中华人民共和国产品质量法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=66099)（2018-12-29 修正，`cn_05_013`）。模块及命名空间 `CnLaw.Semantics.Economic.ProductQuality.Labels`。

产品质量法第27、28、36条与第54条首段。每次核同一产品及其包装。分开核验免附、事先告知和风险警示。以储运注意事项缺失反查第二十八条包装缺口与第二十七条标识缺口的关系。

| 条文与证明 | 场景与结论 | 定理 |
| --- | --- | --- |
| [第27条](../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L36) | 免附以裸装为前提，食品与其他因特点难以附加标识的产品分开核验。 | `CnLaw.Semantics.Economic.ProductQuality.Labels.omission_iff` |
| [第27条](../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L41) | 裸装非食品还须核附标困难，事实未明时保留待定。 | `CnLaw.Semantics.Economic.ProductQuality.Labels.unpacked_difference` |
| [第27条](../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L71) | 分别核对事先告知及警示义务，每条路径均需触发条件及两种方式均缺失。 | `CnLaw.Semantics.Economic.ProductQuality.Labels.gap_iff` |
| [第27条](../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L79) | 事前已给资料，使用不当易损坏产品且缺少两种警示，仍有缺口。 | `CnLaw.Semantics.Economic.ProductQuality.Labels.advance_not_warning` |
| [第27条](../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L84) | 已给事前资料并有中文警示说明时，两个特定缺口均排除。 | `CnLaw.Semantics.Economic.ProductQuality.Labels.alternative_warning` |
| [第27条](../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L123) | 完全未附标识时，是否违反取决于能否免附。 | `CnLaw.Semantics.Economic.ProductQuality.Labels.missing_label` |
| [第27条](../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L129) | 已有标识时须核内容，另把真实性和剩余项目缺口纳入。 | `CnLaw.Semantics.Economic.ProductQuality.Labels.existing_label` |
| [第28条](../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L149) | 法定特殊产品同时核包装质量、警示方式和储运标注。 | `CnLaw.Semantics.Economic.ProductQuality.Labels.packaging_iff` |
| [第28条](../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L158) | 储运不能倒置的产品即使包装质量合格，漏标储运注意事项仍有缺口。 | `CnLaw.Semantics.Economic.ProductQuality.Labels.upright_needs_precautions` |
| [第36条](../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L176) | 核实销售事实及第二十七条不符，才能认定本条销售者缺口。 | `CnLaw.Semantics.Economic.ProductQuality.Labels.seller_iff` |
| [第36条](../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L181) | 销售者转引第二十七条时保留裸装食品免附规则。 | `CnLaw.Semantics.Economic.ProductQuality.Labels.seller_exemption` |
| [第54条](../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L201) | 已证实销售标识缺口时满足责令改正事由。 | `CnLaw.Semantics.Economic.ProductQuality.Labels.seller_implies_correction` |
| [第54条](../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L205) | 有包装且产品及包装均无标识时，无须证明已售即可满足改正事由。 | `CnLaw.Semantics.Economic.ProductQuality.Labels.packaged_without_label` |
| [第54条](../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L210) | 若已排除标识不符，单独的储运标注缺口不能触发第五十四条首段。 | `CnLaw.Semantics.Economic.ProductQuality.Labels.storage_gap_alone` |

真实性、检验合格证明、中文名称厂名厂址、规格等标注及限用日期另核并作为其他缺口输入。第54条只判断责令改正事由，停产停售、罚款和没收不在结论内。既有 ProductQuality.Remedies 核复检、产品质量和损害救济，本题追踪销售标识转引及改正事由。

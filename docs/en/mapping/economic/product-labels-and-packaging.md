## Product Quality Law on labels, packaging and correction orders

[Official text in Chinese](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=66099) (2018 amendment, `cn_05_013`). Module and namespace `CnLaw.Semantics.Economic.ProductQuality.Labels`.

Articles 27, 28, 36 and the opening clause of Article 54 of the Product Quality Law. Assess one product and its packaging. Truthfulness, certification, Chinese names and address, specifications and date information enter as separately verified remaining defects. Unknown facts are preserved. Only grounds for a correction order are assessed. Production or sales restrictions, fines and confiscation are outside scope.

| Article and proof | Scope and result | Theorem |
| --- | --- | --- |
| [Art. 27](../../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L36) | Omission requires unpackaged goods and either food status or difficulty attaching a label due to product characteristics. | `CnLaw.Semantics.Economic.ProductQuality.Labels.omission_iff` |
| [Art. 27](../../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L41) | Unpackaged non-food items still require evidence of difficulty. Missing evidence stays unresolved. | `CnLaw.Semantics.Economic.ProductQuality.Labels.unpacked_difference` |
| [Art. 27](../../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L71) | Each failure needs its own trigger and absence of both permitted methods. | `CnLaw.Semantics.Economic.ProductQuality.Labels.gap_iff` |
| [Art. 27](../../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L79) | Advance materials do not cure missing warnings for products easily damaged by misuse. | `CnLaw.Semantics.Economic.ProductQuality.Labels.advance_not_warning` |
| [Art. 27](../../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L84) | Advance materials and a Chinese warning satisfy both selected notice tests. | `CnLaw.Semantics.Economic.ProductQuality.Labels.alternative_warning` |
| [Art. 27](../../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L123) | With no label, the omission exception determines the result. | `CnLaw.Semantics.Economic.ProductQuality.Labels.missing_label` |
| [Art. 27](../../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L129) | For an existing label include truthfulness and remaining defects checked separately. | `CnLaw.Semantics.Economic.ProductQuality.Labels.existing_label` |
| [Art. 28](../../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L149) | Test packaging quality, warnings and storage or transport instructions for covered products. | `CnLaw.Semantics.Economic.ProductQuality.Labels.packaging_iff` |
| [Art. 28](../../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L158) | Good packaging quality cannot cure absent handling precautions for products that must stay upright. | `CnLaw.Semantics.Economic.ProductQuality.Labels.upright_needs_precautions` |
| [Art. 36](../../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L176) | The seller check requires sale of this product and an Article 27 defect. | `CnLaw.Semantics.Economic.ProductQuality.Labels.seller_iff` |
| [Art. 36](../../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L181) | The seller rule preserves the unpackaged food exception. | `CnLaw.Semantics.Economic.ProductQuality.Labels.seller_exemption` |
| [Art. 54](../../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L201) | A confirmed seller defect establishes the ground for correction. | `CnLaw.Semantics.Economic.ProductQuality.Labels.seller_implies_correction` |
| [Art. 54](../../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L205) | Missing labels on both product and packaging establish the ground without proof of sale. | `CnLaw.Semantics.Economic.ProductQuality.Labels.packaged_without_label` |
| [Art. 54](../../../../CnLaw/Semantics/Economic/ProductQuality/Labels.lean#L210) | A handling defect alone cannot trigger this correction ground when Article 27 compliance is confirmed. | `CnLaw.Semantics.Economic.ProductQuality.Labels.storage_gap_alone` |

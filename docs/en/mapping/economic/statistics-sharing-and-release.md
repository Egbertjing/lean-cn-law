## Statistics Law on interagency reporting and public access

[Official text in Chinese](https://www.stats.gov.cn/xxgk/zcfggz/tjfl2020/202410/P020241211632705411409.pdf) (2024 amendment, `cn_05_003`). Module and namespace `CnLaw.Semantics.Economic.Statistics.Sharing`.

Articles 23, 25, 27 and 29 of the Statistics Law. Match the direction of transfer, the institutional role and the same version of the data. Transfer conditions, timeliness and safeguards require separate review. The existing Statistics.Survey model addresses Article 28. Identity protection, including possible inference from aggregates, and other legal confidentiality grounds enter separately.

| Article and proof | Scope and result | Theorem |
| --- | --- | --- |
| [Art. 23](../../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L44) | Test the county threshold for statistical agencies and relevant departments separately from township governments. | `CnLaw.Semantics.Economic.Statistics.Sharing.retention_iff` |
| [Art. 23](../../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L49) | Every entity covered by the sharing mechanism duty also has the record management duty. | `CnLaw.Semantics.Economic.Statistics.Sharing.sharing_implies_retention` |
| [Art. 23](../../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L56) | Township status triggers the first duty alone. | `CnLaw.Semantics.Economic.Statistics.Sharing.township_only` |
| [Art. 25](../../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L76) | The same-level provision duty covers needed administrative records and material for national accounts. | `CnLaw.Semantics.Economic.Statistics.Sharing.provide_iff` |
| [Art. 25](../../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L81) | Survey material from a department's own survey falls under the same-level reporting rule. | `CnLaw.Semantics.Economic.Statistics.Sharing.report_iff` |
| [Art. 25](../../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L85) | Neither same-level duty applies between different levels under this paragraph. | `CnLaw.Semantics.Economic.Statistics.Sharing.different_level` |
| [Art. 25](../../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L89) | Both duties may cover the same material needed for national accounts and obtained by departmental survey. | `CnLaw.Semantics.Economic.Statistics.Sharing.overlapping_material` |
| [Art. 25](../../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L104) | The reverse flow requires a matching department and relevant statistical material. | `CnLaw.Semantics.Economic.Statistics.Sharing.inbound_iff` |
| [Art. 27](../../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L120) | Check level, survey origin and department identity for publisher designation only. | `CnLaw.Semantics.Economic.Statistics.Sharing.publisher_iff` |
| [Art. 27](../../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L125) | Reporting to a statistical agency does not make that recipient the surveying department. | `CnLaw.Semantics.Economic.Statistics.Sharing.report_does_not_transfer` |
| [Art. 29](../../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L152) | The duty of timely public access requires a qualifying survey and exclusion of identity protection and all other confidentiality grounds. | `CnLaw.Semantics.Economic.Statistics.Sharing.public_duty_iff` |
| [Art. 29](../../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L159) | Excluding identity protection alone does not resolve other confidentiality grounds. | `CnLaw.Semantics.Economic.Statistics.Sharing.confidentiality_pending` |
| [Art. 29](../../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L164) | Publisher identity cannot override protection of survey subjects. | `CnLaw.Semantics.Economic.Statistics.Sharing.protected_department_data` |
| [Art. 29](../../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L169) | Administrative records without survey origin may require internal provision without triggering this public access duty. | `CnLaw.Semantics.Economic.Statistics.Sharing.internal_only` |

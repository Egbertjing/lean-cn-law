## 统计资料同级提供、部门公布主体与保密例外

[《中华人民共和国统计法》](https://www.stats.gov.cn/xxgk/zcfggz/tjfl2020/202410/P020241211632705411409.pdf)（2024-09-13 修正，`cn_05_003`）。模块及命名空间 `CnLaw.Semantics.Economic.Statistics.Sharing`。

统计法第23、25、27、29条。按同一传递方向、机构身份及资料版本核定。比较乡镇政府和县级以上机构的制度义务，区分同级提供、按制度报送、调查部门公布主体及公众查询。

| 条文与证明 | 场景与结论 | 定理 |
| --- | --- | --- |
| [第23条](../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L44) | 县级以上统计机构、有关部门和乡镇政府分支分别核对。 | `CnLaw.Semantics.Economic.Statistics.Sharing.retention_iff` |
| [第23条](../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L49) | 本条第二款主体均落入第一款保存、管理制度范围。 | `CnLaw.Semantics.Economic.Statistics.Sharing.sharing_implies_retention` |
| [第23条](../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L56) | 乡镇政府负第一款义务，不能单凭该身份推出第二款义务。 | `CnLaw.Semantics.Economic.Statistics.Sharing.township_only` |
| [第25条](../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L76) | 同级提供义务涵盖统计所需行政记录和国民经济核算所需资料。 | `CnLaw.Semantics.Economic.Statistics.Sharing.provide_iff` |
| [第25条](../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L81) | 部门组织实施统计调查取得的有关资料按制度向同级统计机构报送。 | `CnLaw.Semantics.Economic.Statistics.Sharing.report_iff` |
| [第25条](../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L85) | 跨级时两路均不能援用本款的同级义务。 | `CnLaw.Semantics.Economic.Statistics.Sharing.different_level` |
| [第25条](../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L89) | 核算资料同时属于本部门调查资料时，两类义务范围可以重合。 | `CnLaw.Semantics.Economic.Statistics.Sharing.overlapping_material` |
| [第25条](../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L104) | 统计机构向本级政府有关部门提供有关统计资料，单独核对方向和资料。 | `CnLaw.Semantics.Economic.Statistics.Sharing.inbound_iff` |
| [第27条](../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L120) | 按层级、调查来源与本部门身份核公布主体，不判断公开许可。 | `CnLaw.Semantics.Economic.Statistics.Sharing.publisher_iff` |
| [第27条](../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L125) | 报送同级统计机构不使收件机构成为本条的原调查部门。 | `CnLaw.Semantics.Economic.Statistics.Sharing.report_does_not_transfer` |
| [第29条](../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L152) | 核调查来源，逐项排除身份保护及其他法定保密事由。 | `CnLaw.Semantics.Economic.Statistics.Sharing.public_duty_iff` |
| [第29条](../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L159) | 已排除身份保护，其他法定保密依据未明时仍待核。 | `CnLaw.Semantics.Economic.Statistics.Sharing.confidentiality_pending` |
| [第29条](../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L164) | 拟公布者确是调查部门，资料受身份保护仍不能触发本条公开义务。 | `CnLaw.Semantics.Economic.Statistics.Sharing.protected_department_data` |
| [第29条](../../../CnLaw/Semantics/Economic/Statistics/Sharing.lean#L169) | 单纯行政记录须同级提供时，不因提供义务产生本条公开义务。 | `CnLaw.Semantics.Economic.Statistics.Sharing.internal_only` |

同级提供只核义务范围，传递条件、时效和保密措施另核。汇总后仍可推断身份的资料也须核保护状态。其他法定保密事由未明时不得直接认定应公开。既有 Statistics.Survey 核第二十八条禁令。本题将该条保护状态作为外部输入，区分报送、公布主体与及时公开。

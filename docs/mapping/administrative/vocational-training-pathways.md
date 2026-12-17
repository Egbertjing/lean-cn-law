# 职业教育法中的上岗培训、学徒培养协议和证书用途

[《中华人民共和国职业教育法》](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202304/t20230428_3083946.html)2022-04-20 修订，2022-05-01 施行。 `cn_04_029`

模块与命名空间 `CnLaw.Semantics.Administrative.VocationalEducation.TrainingPathways`

前三行核验各项义务的缺口。缺口未成立不代表整体合规。最后一行核验取得培训证书和转化学分的条件。主体关系、岗位分类、培训和资格的适用性由外部查明，证据不足保留未定。

| 条文与模型 | 核验场景与边界 | 已证定理 |
|---|---|---|
| [第24条](../../../CnLaw/Semantics/Administrative/VocationalEducation/TrainingPathways.lean#L55) | 技术工种与特定职业可能交叠。即使持适用的特种作业资格，仍须分别核实培训和上岗前安全生产教育。 | `CnLaw.Semantics.Administrative.VocationalEducation.TrainingPathways.technical_gap_iff`<br>`CnLaw.Semantics.Administrative.VocationalEducation.TrainingPathways.specified_gap_iff`<br>`CnLaw.Semantics.Administrative.VocationalEducation.TrainingPathways.overlapping_trades` |
| [第28条](../../../CnLaw/Semantics/Administrative/VocationalEducation/TrainingPathways.lean#L91) | 联合办学仅签约而未约定各方权利义务，仍有缺口。委托实施职业教育的合同单独核验。 | `CnLaw.Semantics.Administrative.VocationalEducation.TrainingPathways.joint_gap_iff`<br>`CnLaw.Semantics.Administrative.VocationalEducation.TrainingPathways.mandate_gap_iff`<br>`CnLaw.Semantics.Administrative.VocationalEducation.TrainingPathways.signed_without_terms` |
| [第30条](../../../CnLaw/Semantics/Administrative/VocationalEducation/TrainingPathways.lean#L119) | 企业与职业学校联合招生并以工学结合方式培养学徒时核学徒培养协议。单有职工培训不能触发该款。 | `CnLaw.Semantics.Administrative.VocationalEducation.TrainingPathways.apprenticeship_gap_iff`<br>`CnLaw.Semantics.Administrative.VocationalEducation.TrainingPathways.no_joint_recruitment`<br>`CnLaw.Semantics.Administrative.VocationalEducation.TrainingPathways.distinct_agreements` |
| [第51条](../../../CnLaw/Semantics/Administrative/VocationalEducation/TrainingPathways.lean#L142) | 培训证书条件与特定岗位资格分别认定。职业培训成果还须经职业学校认定才进入学分转化路径，实际转化另核。 | `CnLaw.Semantics.Administrative.VocationalEducation.TrainingPathways.training_certificate_iff`<br>`CnLaw.Semantics.Administrative.VocationalEducation.TrainingPathways.certificate_without_required_qualification`<br>`CnLaw.Semantics.Administrative.VocationalEducation.TrainingPathways.credit_route_iff`<br>`CnLaw.Semantics.Administrative.VocationalEducation.TrainingPathways.credit_tracks_recognition` |

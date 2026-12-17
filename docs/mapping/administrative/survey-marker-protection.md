## 测绘法测量标志保护、用后查验与违规致损

[《中华人民共和国测绘法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=91395)（2017-04-27第二次修订，2017-07-01施行，`cn_04_018`）。模块与命名空间均为 `CnLaw.Semantics.Administrative.SurveyingMapping.MarkerProtection`。

本专题限已确认属于永久性或临时性的测量标志。永久性以第41条第二款为准。两类标志在使用中均受第一款损毁、擅自移动禁令保护。场地规则只及永久性标志。事实不能查清时保留待定，授权、控制范围及危害由外部认定。

其余模型聚焦永久性标志，按相应法定主体分别核验。第44条只按观察时点记录使用后的查验缺口。第64条只判断第五项的警告、责令改正条件，毁损因果另核。未触发该项不排除第一项等其他事由。本专题不判迁建批准、罚款、处分、赔偿或刑责。

| 法条与证明 | 适用事实与结论 | 定理 |
| --- | --- | --- |
| [第41条](../../../CnLaw/Semantics/Administrative/SurveyingMapping/MarkerProtection.lean#L32) | 对已知为永久性或临时性的标志，永久性或正在使用满足对象条件，损毁或擅自移动任一满足行为条件。 | `CnLaw.Semantics.Administrative.SurveyingMapping.MarkerProtection.interference_iff` |
| [第41条](../../../CnLaw/Semantics/Administrative/SurveyingMapping/MarkerProtection.lean#L38) | 正在使用，虽类别待核，擅自移动即受禁止。 | `CnLaw.Semantics.Administrative.SurveyingMapping.MarkerProtection.active_marker` |
| [第41条](../../../CnLaw/Semantics/Administrative/SurveyingMapping/MarkerProtection.lean#L42) | 损毁闲置标志时，是否触发该禁令随永久性而定。 | `CnLaw.Semantics.Administrative.SurveyingMapping.MarkerProtection.idle_marker` |
| [第41条](../../../CnLaw/Semantics/Administrative/SurveyingMapping/MarkerProtection.lean#L60) | 用地侵占和控制范围内危害安全及使用效能分别核验。 | `CnLaw.Semantics.Administrative.SurveyingMapping.MarkerProtection.site_iff` |
| [第41条](../../../CnLaw/Semantics/Administrative/SurveyingMapping/MarkerProtection.lean#L67) | 在用临时标志受损毁禁令保护，不能套用永久性标志的两项场地规则。 | `CnLaw.Semantics.Administrative.SurveyingMapping.MarkerProtection.temporary_scope` |
| [第42条](../../../CnLaw/Semantics/Administrative/SurveyingMapping/MarkerProtection.lean#L82) | 建设单位设立明显标记和委托当地有关单位指派专人保管缺一不可。 | `CnLaw.Semantics.Administrative.SurveyingMapping.MarkerProtection.installation_iff` |
| [第44条](../../../CnLaw/Semantics/Administrative/SurveyingMapping/MarkerProtection.lean#L104) | 测绘人员使用永久性标志须持作业证件并保证完好。 | `CnLaw.Semantics.Administrative.SurveyingMapping.MarkerProtection.surveyor_iff` |
| [第44条](../../../CnLaw/Semantics/Administrative/SurveyingMapping/MarkerProtection.lean#L109) | 即使持证且完好，未查验的缺口仍取决于使用是否结束。 | `CnLaw.Semantics.Administrative.SurveyingMapping.MarkerProtection.after_use` |
| [第44条](../../../CnLaw/Semantics/Administrative/SurveyingMapping/MarkerProtection.lean#L114) | 建设单位已委托仍可能缺查验，查验完成也不能替代使用人的完好义务。 | `CnLaw.Semantics.Administrative.SurveyingMapping.MarkerProtection.entrusted_but_unchecked` |
| [第45条](../../../CnLaw/Semantics/Administrative/SurveyingMapping/MarkerProtection.lean#L131) | 县级以上测绘地理信息主管部门须按规定检查并维护。 | `CnLaw.Semantics.Administrative.SurveyingMapping.MarkerProtection.maintenance_iff` |
| [第45条](../../../CnLaw/Semantics/Administrative/SurveyingMapping/MarkerProtection.lean#L136) | 保管人已查验且主管部门已检查，仍须核维护。 | `CnLaw.Semantics.Administrative.SurveyingMapping.MarkerProtection.different_roles` |
| [第64条](../../../CnLaw/Semantics/Administrative/SurveyingMapping/MarkerProtection.lean#L155) | 仅核第五项。违反本法，违规操作使用永久性标志并由此造成毁损，触发警告和责令改正。 | `CnLaw.Semantics.Administrative.SurveyingMapping.MarkerProtection.improper_use_iff` |
| [第64条](../../../CnLaw/Semantics/Administrative/SurveyingMapping/MarkerProtection.lean#L160) | 未保证完好且已认定违法和违反规程，毁损因果待核时第五项仍待定。 | `CnLaw.Semantics.Administrative.SurveyingMapping.MarkerProtection.causation_open` |

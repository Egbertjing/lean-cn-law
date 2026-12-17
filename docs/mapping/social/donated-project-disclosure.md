## 公益事业捐赠法工程建设、竣工通报与受赠公开

[《中华人民共和国公益事业捐赠法》](https://pjzx.mof.gov.cn/zhengceguiding/201212/t20121225_720768.htm)（1999-06-28通过，1999-09-01施行，`cn_06_014`）。模块与命名空间均为 `CnLaw.Semantics.Social.PublicWelfareDonation.ProjectDisclosure`。

第13条限捐赠财产兴建的公益事业工程项目。约定内容、审批手续、施工组织与质量分项举证。竣工后按观察时点查通报缺项，不另设天数，不推定协议无效或违法迟延。

对同一受赠人，第19条只核两项制度，第20条第一款核同年度政府报告内容和有关部门财务审计的权限条件，第22条另核社会公开范围。各接收人实际取得的信息分别举证，事实待核时保留待定。审计必要性外核，不推断实际执行。

| 法条与证明 | 适用事实与结论 | 定理 |
| --- | --- | --- |
| [第13条](../../../CnLaw/Semantics/Social/PublicWelfareDonation/ProjectDisclosure.lean#L50) | 签约和资金、建设、管理、使用约定五项同时成立。 | `CnLaw.Semantics.Social.PublicWelfareDonation.ProjectDisclosure.contract_iff` |
| [第13条](../../../CnLaw/Semantics/Social/PublicWelfareDonation/ProjectDisclosure.lean#L57) | 办理审批手续、满足两种施工组织方式之一及工程质量达标须兼备。 | `CnLaw.Semantics.Social.PublicWelfareDonation.ProjectDisclosure.execution_iff` |
| [第13条](../../../CnLaw/Semantics/Social/PublicWelfareDonation/ProjectDisclosure.lean#L64) | 虽已签约，缺少使用约定即有缺项。 | `CnLaw.Semantics.Social.PublicWelfareDonation.ProjectDisclosure.missing_use_terms` |
| [第13条](../../../CnLaw/Semantics/Social/PublicWelfareDonation/ProjectDisclosure.lean#L70) | 双方共同组织施工可满足组织条件，仍须核手续和质量。 | `CnLaw.Semantics.Social.PublicWelfareDonation.ProjectDisclosure.joint_organization` |
| [第13条](../../../CnLaw/Semantics/Social/PublicWelfareDonation/ProjectDisclosure.lean#L76) | 只有捐赠人组织施工，不满足任一路径。 | `CnLaw.Semantics.Social.PublicWelfareDonation.ProjectDisclosure.donor_alone` |
| [第13条](../../../CnLaw/Semantics/Social/PublicWelfareDonation/ProjectDisclosure.lean#L101) | 竣工后向捐赠人通报，建设、资金使用、质量验收缺一即有缺口。 | `CnLaw.Semantics.Social.PublicWelfareDonation.ProjectDisclosure.notice_gap_iff` |
| [第13条](../../../CnLaw/Semantics/Social/PublicWelfareDonation/ProjectDisclosure.lean#L109) | 缺验收情况时，缺口是否成立取决于是否竣工。 | `CnLaw.Semantics.Social.PublicWelfareDonation.ProjectDisclosure.missing_acceptance` |
| [第19条](../../../CnLaw/Semantics/Social/PublicWelfareDonation/ProjectDisclosure.lean#L123) | 财务会计制度与受赠财产使用制度必须分别建立健全。 | `CnLaw.Semantics.Social.PublicWelfareDonation.ProjectDisclosure.governance_iff` |
| [第20条](../../../CnLaw/Semantics/Social/PublicWelfareDonation/ProjectDisclosure.lean#L143) | 向政府有关部门报告同年度使用和管理情况才覆盖两项。 | `CnLaw.Semantics.Social.PublicWelfareDonation.ProjectDisclosure.annual_report_iff` |
| [第20条](../../../CnLaw/Semantics/Social/PublicWelfareDonation/ProjectDisclosure.lean#L148) | 报告不全不当然触发审计，完整报告也不排除有必要的审计。 | `CnLaw.Semantics.Social.PublicWelfareDonation.ProjectDisclosure.audit_independence` |
| [第22条](../../../CnLaw/Semantics/Social/PublicWelfareDonation/ProjectDisclosure.lean#L165) | 接受、使用、管理三方面均须向社会公开。 | `CnLaw.Semantics.Social.PublicWelfareDonation.ProjectDisclosure.disclosure_iff` |
| [第22条](../../../CnLaw/Semantics/Social/PublicWelfareDonation/ProjectDisclosure.lean#L170) | 竣工通报和年度报告齐备，公开使用与管理情况后仍须查是否公开受赠情况。 | `CnLaw.Semantics.Social.PublicWelfareDonation.ProjectDisclosure.separate_audiences` |
| [第22条](../../../CnLaw/Semantics/Social/PublicWelfareDonation/ProjectDisclosure.lean#L176) | 三项全公开仍可能缺年度使用报告及向捐赠人的资金通报。 | `CnLaw.Semantics.Social.PublicWelfareDonation.ProjectDisclosure.publication_alone` |

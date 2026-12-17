## 预防未成年人犯罪法不良行为干预、学校告知与返校条件

[《中华人民共和国预防未成年人犯罪法》](https://tjca.miit.gov.cn/zwgk/zcwj/flfg/art/2021/art_9e4015c0908a45d1ae98d0bc6bc95899.html)（2020-12-26修订，2021-06-01施行，`cn_06_013`）。模块与命名空间均为 `CnLaw.Semantics.Social.JuvenileEducation.EarlyIntervention`。

主体身份、不良行为的第28条认定、发现事实、辖区、情节及是否及时均须外核。监护人含父母或其他监护人。第31条只判断本条权限，不决定具体措施，不排除第33条等其他依据。第32条仅核决定采取管理教育措施后的告知，单独处分是否兼属该措施须另核。

第34条不从普通缺勤推定旷课或逃学，已经认定的事件不再追加次数要求。正当理由未核实保留待定。第37条限同一监护人或学校发现未成年人组织或参加实施不良行为团伙后，另核是否发现该团伙有违法犯罪嫌疑。不以定罪作为报告前提。

| 法条与证明 | 适用事实与结论 | 定理 |
| --- | --- | --- |
| [第29条](../../../CnLaw/Semantics/Social/JuvenileEducation/EarlyIntervention.lean#L38) | 监护人发现不良行为后，未及时制止或未加强管教，任一即有缺项。 | `CnLaw.Semantics.Social.JuvenileEducation.EarlyIntervention.guardian_gap_iff` |
| [第30条](../../../CnLaw/Semantics/Social/JuvenileEducation/EarlyIntervention.lean#L54) | 公安机关、居委会或村委会发现本辖区情形，须及时制止并督促监护人履责。 | `CnLaw.Semantics.Social.JuvenileEducation.EarlyIntervention.local_gap_iff` |
| [第30条](../../../CnLaw/Semantics/Social/JuvenileEducation/EarlyIntervention.lean#L59) | 仅制止而缺少后续行动，两类主体分开判断，辖区事实影响第30条。 | `CnLaw.Semantics.Social.JuvenileEducation.EarlyIntervention.separate_follow_up` |
| [第31条](../../../CnLaw/Semantics/Social/JuvenileEducation/EarlyIntervention.lean#L79) | 不良行为已认定，拒不改正或情节严重任一成立才满足本条裁量门槛。 | `CnLaw.Semantics.Social.JuvenileEducation.EarlyIntervention.discretion_iff` |
| [第31条](../../../CnLaw/Semantics/Social/JuvenileEducation/EarlyIntervention.lean#L84) | 两项均无时仍须加强管理教育且不得歧视。任一成立均可进入裁量。 | `CnLaw.Semantics.Social.JuvenileEducation.EarlyIntervention.baseline_without_discretion` |
| [第32条](../../../CnLaw/Semantics/Social/JuvenileEducation/EarlyIntervention.lean#L102) | 学校已决定采取管理教育措施却未及时告知监护人，告知义务有缺项。 | `CnLaw.Semantics.Social.JuvenileEducation.EarlyIntervention.notice_gap_iff` |
| [第32条](../../../CnLaw/Semantics/Social/JuvenileEducation/EarlyIntervention.lean#L107) | 即使第31条门槛满足，未告知时是否有缺项仍取决于是否已有决定。 | `CnLaw.Semantics.Social.JuvenileEducation.EarlyIntervention.discretion_before_decision` |
| [第34条](../../../CnLaw/Semantics/Social/JuvenileEducation/EarlyIntervention.lean#L130) | 旷课或逃学即触发学校联系并了解情况的义务，不另要求多次。 | `CnLaw.Semantics.Social.JuvenileEducation.EarlyIntervention.contact_iff` |
| [第34条](../../../CnLaw/Semantics/Social/JuvenileEducation/EarlyIntervention.lean#L135) | 学校与监护人督促返校另需正当理由已排除。 | `CnLaw.Semantics.Social.JuvenileEducation.EarlyIntervention.urge_return_iff` |
| [第34条](../../../CnLaw/Semantics/Social/JuvenileEducation/EarlyIntervention.lean#L140) | 理由待核时先联系了解，督促返校条件待定。 | `CnLaw.Semantics.Social.JuvenileEducation.EarlyIntervention.reason_outstanding` |
| [第37条](../../../CnLaw/Semantics/Social/JuvenileEducation/EarlyIntervention.lean#L162) | 在已发现组织或参加实施不良行为团伙的路径，发现该团伙有违法犯罪嫌疑即须立即向公安机关报告。 | `CnLaw.Semantics.Social.JuvenileEducation.EarlyIntervention.report_iff` |
| [第37条](../../../CnLaw/Semantics/Social/JuvenileEducation/EarlyIntervention.lean#L167) | 仅发现参加即须及时制止，是否另须立即报告取决于是否发现该团伙有嫌疑。 | `CnLaw.Semantics.Social.JuvenileEducation.EarlyIntervention.same_group` |

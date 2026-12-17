## 家庭教育中谁应参与，谁应提供指导？

[《中华人民共和国家庭教育促进法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_5e7f62e58b53493da4a434e840eef947.html)（`cn_06_028`）于2021-10-23通过，依第55条自2022-01-01施行。[截至2026-08-28的现行有效法律目录](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html)列出该版本。2026-12-17核对，所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/家庭教育促进法` 一致。

模块与命名空间均为 `CnLaw.Semantics.Social.FamilyEducation.Duties`。每次核对一个家庭、主体或活动。事实分为成立、否定、未定。主体不符或身份未核时，个案判断未定。证据冲突须先把有争议的事实标为未定。下表的履行缺项指义务已触发且至少一项要求确定未做到，不能据此直接认定责任。

| 条款 | 核验问题与边界 | 证明 |
| --- | --- | --- |
| 19 | 父母或其他监护人与中小学校、幼儿园、婴幼儿照护服务机构、社区的密切配合单独核对。即使社区未提供活动，仍可核对配合情况。积极参加限于所查对象提供的公益性家庭教育指导或实践活动。 | `participation_iff`、`community_no_offer` |
| 21 | 依法委托他人代为照护后，定期了解须涵盖学习、生活和心理。确定没有定期了解心理状况，即使另两项未知，也能确定缺项。周期由外部核实。 | `inquiry_trigger_iff`、`inquiry_complete_iff`、`mental_state_gap` |
| 29 第1、2款 | 家庭有需求，指导机构应及时服务。监护人履责存在一定困难时，另查是否根据具体情况与相关部门协作并提供针对性服务。两项可以并存，未设申请手续或固定天数。 | `timely_without_targeted`、`timely_gap_iff`、`targeted_gap_iff` |
| 31 | 指导机构开展指导服务活动时，直接或变相组织营利性教育培训均命中禁令。仅查明变相组织且排除直接组织时，营利性未定则结果未定。 | `training_iff`、`disguised_only`、`agency_unverified` |
| 34 | 法院审理离婚案件，夫妻有未成年子女即应向双方提供指导。只对一方提供不够，无须等待离婚判决。 | `divorce_duty_iff`、`both_spouses_iff` |
| 36 第1款 | 自然人、法人、非法人组织均可依法设立非营利性家庭教育服务机构。其他法定设立要求另核。超出本款许可范围不能直接推出禁止，设立也不能证明第31条的指导机构身份。 | `formation_iff`、`missing_identity` |
| 42 | 具备条件的中小学校、幼儿园应为站点开展公益性家庭教育指导服务活动提供支持。将教育行政部门指导理解为履行方式。已提供支持但指导事实未核，义务成立，履行有无缺项未定。仅凭社区身份不能作学校判断。 | `support_iff`、`support_gap_iff`、`guidance_pending`、`community_distinction` |

第17条第1款第2项的共同参与是合理运用的方法之一，未将其转成每次活动双方必须到场的条件。第20条分居或离异父母的配合、拒绝或怠于履行、阻碍另一方及法律另有规定的例外，以及第21条联系被委托人和未成年人、共同履责，见既有 `CnLaw.Semantics.Social.CareAndAccess.Care`。本次细化其中定期了解的内容，不重复证明联系义务。第43、48至52条的干预和责任见 `CnLaw.Semantics.Social.FamilyEducation.Interventions`。本专题未判定处罚或立法缺陷。

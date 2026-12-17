## 工会何时有权调查、必须参加或应当协商？

[《中华人民共和国工会法》](https://fgw.sh.gov.cn/cmsres/a5/a5f076bdd04149498bc651dec82c681b/b7ed9c73b2a91b1dec794c231775af3b.pdf) · `cn_06_006` · [2021-12-24 修正，2022-01-01 施行](https://gsswtzb.gov.cn/theme/show-5214.html)。2026-12-17 核对，所引官方原文与固定镜像一致（`lexifina/china-law@8cfb75cf/法律/工会法`）。[2026-08-28 现行有效法律目录](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html)列此版本，[2026-11-06 修改决定](https://www.sh.msa.gov.cn/hsfg/content.jspx?cid=5FF7C5BF513041BEE0630B4F0AC65B5F)不涉及本法，未检出后续修正或废止决定。

模块 `CnLaw.Semantics.Social.UnionParticipation.CollectiveRights` · 命名空间 `CnLaw.Semantics.UnionParticipation.CollectiveRights`

| 条款项 | 前提、结果与边界 | 定理 |
| --- | --- | --- |
| 26 | 工会可调查侵犯职工合法权益的问题。工会已就此开展调查时，有关单位应协助。无须先认定侵权。 | `cooperation_iff` |
| 27 | 调查处理因工伤亡事故或其他严重危害职工健康的问题，均须工会参加。普通权益问题可调查，单凭这一点不能推出必须参加。 | `participation_iff`, `inquiry_without_mandatory_participation` |
| 28 | 停工或怠工均触发工会代表职工协商的义务。具体要求是否合理尚未查明时，单位解决该要求的义务待定。 | `resolution_iff`, `pending_demand` |
| 39.1 | 研究经营管理和发展的重大问题须听取意见。开会讨论涉及职工切身利益的问题须有工会代表参加。明列7类以外的议题另核切身利益，两项义务可并存。 | `listed_meeting`, `other_meeting`, `hearing_without_attendance`, `unknown_unit` |
| 54.1.3 | 妨碍工会参加其他侵权问题的调查处理，也可符合该项，无须同时满足第27条的健康危害条件。 | `obstruction_iff`, `other_infringement` |
| 54.1.4 | 须查明拒绝平等协商且没有正当理由。理由待核时，已知拒绝仍不足以认定该项。 | `refusal_iff` |
| 56 | 工会工作人员违反本法且损害职工或工会权益，才具备责令改正或处分的共同条件。依章罢免另看情节严重，赔偿另看造成损失。身份不符或未明时三项均待定。 | `staff_basis_iff`, `staff_outside`, `independent_consequences`, `violation_needed` |

第26、28、39条分别按企业、事业单位、社会组织核对。单位未核实或不在明列范围内时，结论待定。明列议题按实质归类，无法归类且切身利益证据不足时保留未决。

第54条只查上述两项事由，不判政府如何处理。第56条按同一违法损害行为理解各分句，不选择处分方式，不计算赔偿额，不判断刑事责任。这里只覆盖所列规则，逐条原文与规则的独立对照及法学复核待开展，未主张立法缺陷。

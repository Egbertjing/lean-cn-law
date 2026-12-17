## 规划许可、条件变更与规划修改补偿

[《中华人民共和国城乡规划法》](https://www.mee.gov.cn/ywgz/fgbz/fl/201906/t20190605_705768.shtml)自 2008-01-01 施行，[第二次修正](https://www.samr.gov.cn/fgs/fzxc/art/2023/art_eaa1a373f7c94d239a4d4d0d49dacfbb.html)自 2019-04-23 施行。生态环境部所载下列引文与固定镜像 `lexifina/china-law@8cfb75cf/法律/城乡规划法` 一致。[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=14)列明 2019 年修正。截至 2026-12-17，未检出 2026-08-28 后修改或废止本法的决定。[2026-11-06 修改 15 部法律的决定](https://www.sh.msa.gov.cn/hsfg/content.jspx?cid=5FF7C5BF513041BEE0630B4F0AC65B5F)未涉及本法。

`cn_04_050` · [CnLaw.Semantics.Administrative.UrbanPlanning.Permits](../../../CnLaw/Semantics/Administrative/UrbanPlanning/Permits.lean) · 命名空间 `CnLaw.Semantics.UrbanPlanning.Permits`

| 条款 | 条件、效果与边界 | 定理 |
| --- | --- | --- |
| 36.1–2 | 国家规定须批准或核准且划拨国有土地使用权，建设单位才须在报送前申请选址意见书。任一条件确定不成立即无须申请。 | `siting_iff`, `exemption_iff` |
| 37.1–2 | 城市、镇规划区内的划拨项目完成相应项目手续后须申请建设用地规划许可。仅备案的项目也可触发这项义务。申请用地前还须实际取得该证。 | `allocation_steps`, `filing_only` |
| 38.1–2 | 城市、镇规划区内未确定规划条件的地块不得出让国有土地使用权。领证前须取得相应项目文件并签订出让合同。两项手续齐备不能消除先前禁令，也不证明合同有效。 | `grant_bar`, `collection_iff` |
| 40.2 | 需编制修建性详细规划而未提交才构成该项缺件。核发另查是否同时符合控制性详细规划和规划条件。只核这两项符合性，不能推定材料齐全或已经发证。 | `additional_missing`, `conformity_iff` |
| 43.1–2 | 确需变更须申请，内容不符合控制性详细规划仍不得批准。依法变更后，规划主管部门须及时通报同级土地主管部门并公示，建设单位另须及时向有关政府土地主管部门报备案。 | `necessary_but_barred`, `separate_duties` |
| 44.2 | 自行拆除须在批准的使用期限内完成。按“内”含终点，完成时间相对终点为 −1、0 时均合时，+1 时迟延。时间未核且已自行拆除时待定。尚未自行拆除只说明未完成，不推定逾期。 | `removal_iff`, `removal_edges` |
| 50.1 | 选址意见书、建设用地规划许可证、建设工程规划许可证、乡村建设规划许可证任一先发，依法修改城乡规划并因此损害被许可人合法权益，即须依法补偿。仅有选址意见书也满足文书条件。 | `compensation_iff`, `opinion_alone` |
| 64 | 无证或持证违规建设须停建。两份报告同时肯定这两种互斥情形时全部待核。能改正消除影响则限期改正。不能改正时，能拆则限期拆除，不能拆则进入没收路径。 | `stop_iff`, `conflicting_reports`, `correction_controls`, `irreversible_routes`, `pending_correction` |

每次核对同一项目，主体限表中法定对象。未核定事实保留未决。计时单位和批准终点由外部核实。补偿限同一被许可人和同一次修改，不涉及第 2 款及金额。第 64 条限依法须持工程规划许可证的建设。违法已确定、改正和拆除可行性均未核时，仅停建确定。模型不选择没收对象，不判断罚款。

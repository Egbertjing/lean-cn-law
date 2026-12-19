## 义务教育中的重点校与重点班、教科书和收费

[《中华人民共和国义务教育法》](https://wb.flk.npc.gov.cn/flfg/PDF/d7b6432843a84794ad1d8007f529d708.pdf)（`cn_04_008`）。[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf)列至2018年修正。依[主席令第22号](https://www.sdcourt.gov.cn/jningweisfy/385991/385992/7106187/index.html)，第二次修正自2018-12-29公布之日起施行。第63条保留2006-09-01修订文本施行日。2026-12-17逐字比对网页工具返回的全国人大常委会公报文本和固定镜像。第53条第1款第1项的项号，公报文本为`（一）`，镜像为`（一)`。该项从项号后起引，所引文字一致。

模块 `CnLaw.Semantics.Administrative.CompulsoryEducation.SchoolManagement`，命名空间 `CnLaw.Semantics.CompulsoryEducation.SchoolManagement`。

| 条款 | 改变结论的事实 | 证明 |
| --- | --- | --- |
| 22.1 | 县级以上政府及其教育行政部门不得划分重点与非重点学校，学校不得分设重点与非重点班。两项分别核实，机关层级不符时该机关结论待定。 | `classes_without_school_ranking`、`wrong_level` |
| 22.2 | 原属公办的学校，无论名义，直接或变相改变性质均受禁。 | `conversion_iff` |
| 53.1 | 上述机关划分学校或改变公办学校性质，任一即触发上级政府或其教育行政部门责令限期改正并通报批评。个人行政处分还须情节严重且负直接责任。学校分班不代入本款。 | `personal_discipline_iff`、`ranking_alone`、`authority_unverified` |
| 25 | 学校已收费但与国家规定是否抵触未明，违规收费待定。向学生直接或变相推销商品、服务，或采用另经核实的同类方式，还须借此谋利。 | `promotion_iff`、`fee_rule_pending` |
| 38.2 | 国家机关工作人员、教科书审查人员任一身份即受编写限制。直接、变相参与均计入。 | `authorship_iff` |
| 39.2 | 出版、选用分别核当时是否已经审定。出版后才完成审定，不能消除出版时的违反。选用时审定状态未明，已选用也待核。 | `intervening_review`、`selection_independent` |
| 44.2 | 各级政府对家庭经济困难的适龄儿童、少年负免费供书义务。寄宿待核只影响本款生活费补助。不能据本款否定其他政策保障。 | `living_support_iff`、`books_independent` |
| 56.1 | 学校违规收费，县级政府教育行政部门应责令退还。所查个人的直接责任待定，处分待定。 | `refund_iff`、`refund_without_personal_finding` |
| 56.2 | 学校借推销等方式谋利，县级政府教育行政部门应通报批评。没收另查违法所得，处分另查直接责任。学校身份不符或否定该行为却确认其违法所得，相关处置待核。 | `promotion_consequences`、`conflicting_proceeds`、`outside_school` |
| 56.3 | 审查人员变相参与编写，即触发县级以上政府或其教育行政部门依职权限期纠正及行政处分。没收另查违法所得。两类身份均未获确证，处置待定。 | `reviewer_indirect`、`writer_outside_scope` |

每次核对适用本法的同一事项，证据不足或冲突的事实待定。直接责任人员包括直接负责的主管人员和其他直接责任人员。第56条分别核实各行为的违法所得。某项条件不成立不能推出全面免责。模型不指定个案承办机关，不计算金额或期限。

第57条关于学校分设重点班、选用未经审定教科书的责任已有 `SchoolAccess` 模块处理。本专题不重复证明，也不自行认定具体分班安排是否属于重点班。

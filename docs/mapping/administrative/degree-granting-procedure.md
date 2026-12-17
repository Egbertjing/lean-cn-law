---

## 学位授予条件、答辩与评定委员会决议

[《中华人民共和国学位法》全文（教育部全国青少年普法网转载人大网）](https://qspfw.moe.gov.cn/html/sublaws/20240428/21723.html)于 2024-04-26 通过，依第45条自 2025-01-01 施行。[全国人大现行有效法律目录第15页](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=15)列有该版本。第9、10、19–21、24–28条正文和标点与固定镜像 `lexifina/china-law@8cfb75cf/法律/学位法` 一致。全国目录编号为 `cn_04_079`。

模块与命名空间为 `CnLaw.Semantics.Administrative.Degree.GrantingProcedure`。每行单独判断所列要件。事实分为已确认、已否定和未核定。必要条件已否定时，其他事实未核定也不能补足该条件。

| 条款 | 核对的事实与边界 | 定理 |
| --- | --- | --- |
| [19](../../../CnLaw/Semantics/Administrative/Degree/GrantingProcedure.lean#L48) | 本科教育、课程考核通过或学分修满、毕业环节审查通过，以及理论知识技能水平和研究或实践初步能力。毕业环节可有其他形式。 | `bachelor_iff` |
| [20](../../../CnLaw/Semantics/Administrative/Degree/GrantingProcedure.lean#L144) | 接受硕士研究生教育，课程或学分、研究或实践训练、论文或规定的实践成果答辩三组分别满足一项。另核坚实的基础理论、系统的专门知识及对应能力。专业硕士未通过论文答辩时，其他条件齐备，规定成果答辩通过即可满足本条。 | `master_iff`、`professional_work` |
| [21](../../../CnLaw/Semantics/Administrative/Degree/GrantingProcedure.lean#L161) | 博士阶段同样核对上述三组条件。另须理论坚实全面、知识系统深入。学术学位要求独立研究能力和研究创新，专业学位要求独立实践能力和实践创新。研究创新不能替代实践创新。硕博申请类型未核时均待定。 | `doctorate_iff`、`professional_innovation`、`unknown_track` |
| [25(1)–(2)](../../../CnLaw/Semantics/Administrative/Degree/GrantingProcedure.lean#L194) | 对同一论文或实践成果，分别核对组织答辩前是否送专家评阅、进入答辩前是否已经评阅且符合单位规定。仅送出尚不能证明可以进入答辩。 | `review_steps` |
| [26(1)、(3)](../../../CnLaw/Semantics/Administrative/Degree/GrantingProcedure.lean#L227) | 硕士至少3人。博士至少5人，其中至少2位外单位专家。赞成票达到全体的2/3即达线，3人需2票，5人需4票。总数为0或票数超员时待定。外单位专家超员只影响博士试算，结果待定。 | `defense_vote_iff`、`panel_iff`、`invalid_defense`、`defense_cutoff`、`unanimous_panels` |
| [27(2)](../../../CnLaw/Semantics/Administrative/Degree/GrantingProcedure.lean#L280) | 博士答辩委员会认为未达博士而已达硕士水平，申请人未曾获得本单位该学科、专业硕士学位且本人同意，委员会可以建议授予硕士学位，仍须报评定委员会审定。 | `recommendation_iff` |
| [10(1)–(2)](../../../CnLaw/Semantics/Administrative/Degree/GrantingProcedure.lean#L315) | 第9条第1款第3项将授予与不授予列入特别出席要求的事项。评定委员会至少9人且为单数，至少全体2/3出席，赞成须严格超过全体1/2。9人中6人出席、4票赞成，出席达线，决议差1票。 | `council_iff`、`unknown_council`、`council_cutoffs`、`present_majority_insufficient` |
| [24](../../../CnLaw/Semantics/Administrative/Degree/GrantingProcedure.lean#L356) | 学士申请由评定委员会组织审查，另核会议投票数量。 | `bachelor_decision_iff` |
| [28](../../../CnLaw/Semantics/Administrative/Degree/GrantingProcedure.lean#L372) | 硕博申请须依据答辩委员会决议、已审核申请并满足评定会议数量要求。答辩未通过也能形成决议。学士与硕博的其他程序条件均无已知缺失时，会议数字未核则待定。 | `graduate_decision_iff`、`missing_minutes` |

按出席成员每人至多1票核对记录。评定委员会总数为0、出席超过全体或赞成超过出席，数量判断待定。答辩试算使用已核数字，两种委员会均按全体计票。第9条仅作辅助依据。模型只查评定委员会本身开会投票的情形，不判断议案方向、委员职务资格、分委员会授权、答辩公开或最终授予效力。

第20、21条没有把实践成果答辩限于专业学位。何种成果符合规定、能力和创新评价均须外部核定。第18条一般条件、第22条具体标准、第27条第1款重新申请及单位授权审批另查。第23条受理期限和第37、39–41条不利决定、事前告知与复核已有专题，未重复登记。

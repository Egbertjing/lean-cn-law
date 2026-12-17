## 农村集体经济组织法第26–31、57、61条：成员大会召集、罢免与表决程序

[《中华人民共和国农村集体经济组织法》](https://flk.npc.gov.cn/)（2024年6月28日通过，2025年5月1日施行，现行有效，`cn_03_024`；2026年12月15日核对）。全国法律骨架为 `CnLawNational.S.CivilCommercial.S024`。Lean 模块：[`CnLaw/Semantics/CivilCommercial/CollectiveEconomy/MemberAssembly.lean`](../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/MemberAssembly.lean)，命名空间 `CnLaw.Semantics.CivilCommercial.CollectiveEconomy`。

本专题只核验成员大会、成员代表大会和理事会的组织与表决程序。仓库既有 `CnLaw.Findings.NationalAudit.CivilCommercial` 已就第22、27、29条新设组织首次会议、第28条与第22条登记衔接、第40/42条收益量化、第60条派生诉讼门槛给出发现；本模块不重复这些同名定理，也不把本专题的候选问题定性为 `legislativeDefect`。

### 一、逐条核验与公开定理

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第26条第1款 | 成员大会由具有完全民事行为能力的全体成员组成，是权力机构；十三项职权逐项登记。第（四）项包含选举、罢免理事会成员、监事会成员或者监事。 | `recallCouncil_is_assemblyPower` |
| 第26条第2款 | 需由成员大会审议决定的重要事项，应先经乡镇党委、街道党工委或者村党组织研究讨论；重要且未研究讨论时构成前置程序缺失，事实不明时保留未定。 | `partyStudyBreach_eq_established_iff`、`partyStudy_boundary` |
| 第27条第1款 | 会议召开十日前通知全体成员；九日通知即使内容完整也不满足，十日通知在内容完整时满足。三分之二以上具有完全民事行为能力的成员参加；在线参加和向同一户内具有完全民事行为能力的其他家庭成员的书面委托计入出席，委托事实不明时保留未定。 | `notice_boundary`、`presenceStatus_of_base`、`presenceStatus_proxy_unknown`、`presenceStatus_proxy_invalid`、`presenceStatus_proxy_overflow`、`presence_boundary` |
| 第27条第2款 | 每年至少召开一次，由理事会召集，由理事长、副理事长或者理事长指定的成员主持。理事会未召集或者无合格主持人时，会议组织要件被否定。 | `annualMeeting_boundary`、`councilSession_established_iff`、`councilSession_requires_council`、`councilSession_requires_presider`、`literalRecall_established_iff` |
| 第27条第3款 | 一人一票；决定须经成员大会全体成员三分之二以上同意，包含恰好三分之二的端点。本模型以具有完全民事行为能力的成员数为基数，该口径待法学复核。 | `twoThirdsReached_iff`、`twoThirdsRequired_le_iff`、`twoThirdsRequired_endpoint`、`decisionPasses_boundary` |
| 第28条第2款 | 成员代表一般每五户至十五户选举一人，代表人数应当多于二十人，并且有适当数量的妇女代表。二十人不满足，二十一人满足；每名代表对应的户数逐项检查。 | `representativeCount_boundary`、`apportionmentValid_iff`、`apportionment_boundary` |
| 第28条第3款 | 成员代表任期为五年，可以连选连任；模型只固定任期年数。 | `representativeTermYears_eq` |
| 第28条第4款 | 成员代表大会按章程行使成员大会部分职权，但第（一）、（三）、（八）、（十）、（十二）项除外。第（四）项罢免理事会成员不在保留范围，但第28条不直接授予，仍须章程规定。 | `reservedToMembersAssembly_iff`、`representativeCompetence_reserved`、`representativeCompetence_open`、`representativeCompetence_boundary` |
| 第28条第5款 | 一人一票；决定须经全体成员代表三分之二以上同意。与第27条第3款共用同一门槛计算，但基数改为全体代表。 | `representativeDecisionModel_iff`、`representativeCandidate_boundary` |
| 第29条第1款 | 理事会一般由三至七名单数成员组成；三、五、七满足，二、四、六、八不满足。理事会成员任期五年。近亲属回避的具体范围未建模。 | `councilSizeValid_iff`、`councilSize_boundary`、`councilTermYears_eq` |
| 第29条第2款 | 理事长是农村集体经济组织的法定代表人；副理事长、理事不因本款成为法定代表人。 | `isLegalRepresentative_iff`、`legalRepresentative_boundary` |
| 第30条第1款第（一）项 | 理事会对成员大会、成员代表大会负责，召集、主持并向其报告工作；三项中任何一项未履行即不符合本项。本条其余各项未建模。 | `councilDutyBreach_iff`、`councilDuty_boundary` |
| 第31条 | 理事会会议须有三分之二以上成员出席；决定须经全体理事过半数同意。五人理事会出席四人、赞成三人成立；出席三人或者赞成二票不成立；人数不合规时保留未定。 | `councilQuorumRequired_le_iff`、`councilMajorityRequired_le_iff`、`councilThreshold_endpoint`、`councilMeetingPasses_iff`、`councilMeeting_boundary` |
| 第57条第2款 | 撤销权须自知道或者应当知道撤销事由之日起一年内行使，且自决定作出之日起不超过五年；知道后第十二个月仍可行使，第十三个月消灭；知道较晚但超过决定后五年的，仍因五年期间消灭。 | `revocationTimely_iff`、`revocation_boundary` |
| 第61条 | 字面列举章程、成员大会决定、成员代表大会决定三类可责令改正对象；理事会决定不在字面范围，故不能直接据此责令理事会召集。 | `art61Reaches_councilDecision`、`art61Order_councilDecision`、`art61_boundary` |

### 二、核心候选问题：理事会拒绝召集时的罢免程序

第26条第（四）项把罢免理事会成员的职权交给成员大会；第27条第2款却只规定成员大会由理事会召集，由理事长、副理事长或者理事长指定的成员主持。若理事会拒绝召集或者拒不指定主持人，按第27条字面规则，会议组织要件被否定，即使赞成票达到全体成员三分之二，罢免决议也不能成立。Lean 以 `literalRecall_requires_council` 与 `literalRecall_requires_presider` 证明这一条件关系，并以 `literalRecall_positive_control` 作合成对照：同一六十人、四十票的表决结果，理事会召集并主持时成立；仅把理事会召集改为否定，或者仅把四十票改为三十九票，即不成立。

这不是说现行法必然没有救济，而是说第27条字面文本没有给出替代召集机制。模块并列六个候选解释，全部标记为 `unverified`：

| 候选 | 依据与待核点 | 状态 |
| --- | --- | --- |
| 字面解释：只能由理事会召集 | 第27条第2款 | `unverified` |
| 章程另定召集主体 | 第20条第3项允许章程载明机构；第27条第2款未明文允许章程另定 | `unverified` |
| 监事会或者监事召集 | 第26条第（五）项、第30条第（一）项只写理事会召集 | `unverified` |
| 乡镇人民政府、街道办事处或者县级农业农村主管部门责令召集 | 第61条字面只覆盖章程和成员大会、成员代表大会决定 | `unverified` |
| 成员自行召集 | 第26条成员大会为权力机构；第27条第2款未规定联名门槛和程序 | `unverified` |
| 成员代表大会行使第（四）项职权 | 第28条第4款未排除第（四）项；但成员代表大会本身由理事会召集 | `unverified` |

`candidate_outcomes_differ` 证明字面解释与章程替代召集候选在同一案件上给出相反结论：理事会拒绝召集、但章程另定的召集主体已经召集，通知、出席、主持人、一人一票和六十人中的四十票均满足时，字面解释认为罢免决议不能成立，章程候选认为可以成立。`no_verified_conclusion` 进一步说明：由于全部候选均未核验，候选集合不能推出唯一现行结论。该结果只证明解释分歧与待核状态，不把任何候选写成现行法，也不认定立法瑕疵。新增 15 个公开分歧定理：其中 14 个补齐其余 14 对，另一个在同一压缩见证集上重证字面–章程对，使 `compactWitnessA`、`compactWitnessB`、`compactWitnessC` 三个合成事实覆盖六候选全部 `C(6,2)=15` 对。六候选在三个见证上的布尔签名依次为字面 `100`、章程 `010`、监事会 `001`、上级责令 `011`、成员自行 `101`、成员代表大会 `110`，互不相同；原 `candidate_outcomes_differ` 保留不变。两位布尔见证至多产生 `2²=4` 种签名，不足以区分六候选，所以三个见证达到 Boolean 信息论下界；这只说明所选合成见证集的规模，不声称找出了现实事实空间中的唯一最优测试集，也不改变六候选全部 `.unverified` 的法学判断。

### 三、合成回归

- 通知：九日通知为否定，十日通知在内容完整时为成立，十日通知但未通知全体成员仍为否定。
- 出席：六十名具有完全民事行为能力的成员，四十人现场出席满足三分之二；三十九人不满足；三十人加十份合格书面委托满足；委托未核定时保留未定。
- 表决：六十人需四十票，三十九票不足；赞成票超过全体成员数时视为资料不一致，保留未定。
- 代表人数：二十人为否定，二十一人为成立；每名代表对应五户或十五户为成立，四户、十六户、空列表为否定。
- 理事会：三人、五人、七人为合规，四人、六人、八人为不合规；五人理事会出席四人、赞成三人成立，出席三人或者赞成二票不成立。
- 撤销权：知道后第十二个月仍可行使，第十三个月消灭；决定后第六十个月仍可行使，第六十一个月消灭；时间顺序不合理时保留未定。
- 第61条：章程、成员大会决定、成员代表大会决定违法时触发责令改正；理事会决定不触发。

### 四、未建模边界与待法学复核

未建模：成员身份确认、收益分配的具体计算、登记程序、合并分立批准程序、成员代表选举程序、罢免事由、诉讼程序、近亲属的具体范围，以及“适当数量妇女代表”“成员较多”等开放标准的具体认定；第30条其余各项、第58–60条、第62–64条未在本模块展开（第60条已有既有发现）。

待法学复核：

1. 第27条第2款“由理事会召集”是否为排他性规定；第20条第3项“机构”能否解释为允许章程另定召集主体。
2. 监事会或者监事、乡镇人民政府、街道办事处、县级农业农村主管部门能否召集或者责令召集；第61条是否可通过体系解释扩张到理事会拒绝召集。
3. 成员自行召集是否需要联名门槛、以何比例、由谁主持；本条未规定时能否由章程补充。
4. 第28条第4款是否允许成员代表大会行使第（四）项罢免权；成员代表大会本身由理事会召集时，是否同样受制于理事会拒绝召集。
5. 第57条撤销理事会拒绝召集的决定后，能否当然产生召集义务；撤销判决是否包含责令召集。
6. 第27条第3款“成员大会全体成员”的基数是否等于第26条“具有完全民事行为能力的全体成员”；本模型暂按后者计算。
7. “十日前”的自然日计算、通知送达方式、书面委托的“同一户内”范围。
8. “近亲属”的具体范围、“一般每五户至十五户”的章程例外、“适当数量妇女代表”的认定。

上述问题均待法学复核；本模块不将任何候选定性为立法瑕疵、解释空白或者有意留白，也不把形式化结论当作有权解释。

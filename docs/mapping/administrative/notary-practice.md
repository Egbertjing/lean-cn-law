## 公证机构如何设立，谁能任职，哪些申请不予办理？

[《中华人民共和国公证法》](https://sfj.beijing.gov.cn/sfj/zwgk/2024zcwj/744120751/fl91/744123068/index.html)（cn_04_047）于 2017-09-01 第二次修正，[本版自 2018-01-01 施行](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=62924)。所引条文与固定镜像一致。

模块 `CnLaw.Semantics.Administrative.Notarization.Practice`，命名空间 `CnLaw.Semantics.Notarization.Practice`。

| 条款 | 查明哪些事实会改变结果 | 定理 |
| --- | --- | --- |
| 8 | 自有名称、固定场所、必要资金均具备时，1 名公证员不够，2 名即达标，人数不明则待定。批准另查。 | `office_iff`, `missing_counts` |
| 18 | 中国国籍、25 至 65 周岁（两端均含）和第 3 项品行要求为共同条件。通常路径另查考试取得资格和考核合格。实习满 2 年，或其他法律职业经历满 3 年且实习满 1 年。 | `common_iff`, `ordinary_iff`, `training_unknown` |
| 19 | 法学教学或研究人员须具高级职称。另一类须为本科以上学历、法定工作满 10 年的公务员或律师。两类均须符合共同条件、已离开原岗位并通过考核，不叠加第 18 条第 4、5 项。 | `special_iff`, `distinct_routes`, `career_unknown` |
| 20 | 两条路径至少一条成立，并排除无或限制民事行为能力、因故意犯罪或职务过失犯罪受刑罚、开除公职、公证员或律师执业证书被吊销。未判断任命完成。 | `entry_iff` |
| 23(1.1) | 同一公证员同时在 2 家以上机构执业触及禁令。先后转所不累加。 | `multiple_iff` |
| 24(1.2) | 在职者年满 65 周岁或因健康不能继续履职即具备本项免职事由。排除健康事由且国籍、品行合格时，与共同条件重叠恰在 65 周岁。第 23、24 条均在身份未确认时返回未定。 | `removal_iff`, `age_intersection`, `outside_office`, `missing_age` |
| 25(1–2) | 一般可选住所地、经常居住地、行为地或事实发生地。涉及不动产时保留所在地，委托、声明、赠与、遗嘱还可选一般地点。是否涉及不动产未明且两种结果不同时待定。 | `general_iff`, `property_iff`, `away_from_property`, `unresolved_property` |
| 31 | 逐项核对监护代理、利害关系、专业技术鉴定或评估、争议、虚构隐瞒或虚假材料、材料不足或拒绝补充、事项不真实或不合法、违背社会公德、拒付规定公证费。任一项成立即命中。其余 8 项排除且未拒绝补充，材料充分性未明则待定。 | `refusal_iff`, `evidence_pending` |

人数、周岁和已满整年数由外部核定。“以上”“以下”和“满”均计入本数。事实不明或证据矛盾时，该项记为未定。已知事实足以决定结果时，仍可作出判断。例如实习满 2 年，无须查清其他法律职业经历年数即可满足年限要求。

第 19 条参照[《公证员执业管理办法》第 7、8 条](https://www.moj.gov.cn/policyManager/attach/downloadFile?realfilename=6ae4b5748e144b2eafe09e50478e973c-2021-12-28.pdf#page=2)核对共同条件。第 18、24 条的年龄交点已有单点证明（`NationalZ3Discoveries.notary_art18_art24_age_65_overlap`）。这里区分申请与在职两种情形，不能从交点推出任命和免职同时发生，未认定立法瑕疵。

第 25 条只核申请地点，执业区域和跨区域通办另查。第 31 条只核法定事由，未命中不能推出应当出证。[《公证程序规则》第 48 条第 6 项](https://fsssfj.fushun.gov.cn/sfj/96c612bd-21d1-4288-9ef1-565c510854ba/dddfb591-cb42-4b54-878a-0361e3aa7f5a/20220726131851077117.pdf#page=15)对材料不足另查能否补充。仍可补充且未拒绝时的处理，以及第 30 条自受理起 15 个工作日和不可抗力、补充证明材料、核实情况所需时间的扣除，见[既有出证模型](notarization-issuance.md)。

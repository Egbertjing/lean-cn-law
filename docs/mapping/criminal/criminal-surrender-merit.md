## 《刑法》第67条第1款自首与第68条立功的成立边界

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第六十七条第一款、第六十八条；配套核对[《最高人民法院关于处理自首和立功具体应用法律若干问题的解释》](https://wb.flk.npc.gov.cn/sfjs/PDF/d8c117cba58444b2b6df1c7aee834017.pdf)（法释〔1998〕8号，1998-05-09 施行）与[《最高人民法院关于处理自首和立功若干具体问题的意见》](https://www.court.gov.cn/fabu/xiangqing/2484.html)（法发〔2010〕60号，2010-12-22 印发）。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.SurrenderAndMerit` · 命名空间 `CnLaw.Semantics.CriminalSurrenderAndMerit` · 与既有 `CnLaw.Semantics.OtherOffenceDisclosure`（第六十七条第二、三款）互补，不重复。

| 条款 / 依据 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 刑法 67(1) 自首成立 | 自动投案与如实供述自己的罪行两项同时成立才成立一般自首；任一要件否定即不成立，缺证保留未定。 | `art67p1_surrender_iff`, `art67p1_missing_auto_surrender`, `art67p1_unknown_truthful` |
| 刑法 67(1) 从宽许可；1998 年解释 3；2010 年意见 8 | 自首成立时从轻、减轻许可成立；犯罪较轻另产生免除许可；均属“可以”，不解释为必须从宽。2010 年意见“一般应依法从轻、减轻”仅作辅助说明。 | `art67p1_leniency_iff`, `art67p1_leniency_missing_minor`, `art67p1_no_surrender_no_leniency` |
| 2010 年意见 1（形迹可疑路径） | 仅因形迹可疑被盘问、教育后主动交代，且未发现与犯罪有关物品的，视为自动投案；发现与犯罪有关物品的，该路径不能认定自动投案。 | `art67_suspicious_route_iff`, `art67_suspicious_items_defeat` |
| 1998 年解释 1(1)；2010 年意见 1（亲友送案路径） | 经亲友规劝、陪同投案，或亲友报案/通知后送去投案的，视为自动投案；亲友捆绑送案，或亲友带领侦查人员抓捕时无拒捕并如实供认的，不能认定自动投案，但可参照自首酌情从轻。三类事实分别记录，冲突输入不自动择一。 | `art67_relative_routes_iff`, `art67_relative_bound_delivery` |
| 2010 年意见 2（主要犯罪事实） | 已交代犯罪情节重于未交代、或已交代数额多于未交代的，一般认定为如实供述主要犯罪事实；无法区分或数额相当的一般不认定；投案时未交代主要事实但在司法机关掌握主要事实之前主动交代的，认定。以非负整数权重比较数额或危害，等值默认不认定。 | `art67_main_facts_iff`, `art67_main_facts_edges` |
| 2010 年意见 2（身份情况） | 身份等情况与真实情况有差别但不影响定罪量刑的，认定为如实供述；自动投案后隐瞒真实身份等情况且影响定罪量刑的，不能认定为如实供述。 | `art67_identity_truthful_iff` |
| 1998 年解释 1(2)（翻供） | 自动投案并如实供述后又翻供的，原则上不能认定自首；一审判决前又能如实供述的，应当认定自首。 | `art67_recantation_iff`, `art67_recantation_edges` |
| 1998 年解释 1(2)（共同犯罪） | 共同犯罪人除如实供述本人罪行，还须供述所知的同案犯；主犯还须供述所知其他同案犯的共同犯罪事实，才认定自首。主犯身份未定时保留未定。 | `art67_joint_principal_iff`, `art67_joint_nonprincipal_iff`, `art67_joint_unknown_principal` |
| 刑法 68；1998 年解释 5（一般立功） | 揭发他人犯罪行为经查证属实、提供重要线索得以侦破其他案件、阻止他人犯罪活动、协助司法机关抓捕其他犯罪嫌疑人、其他有利于国家和社会的突出表现，任一成立即有立功表现。 | `art68_merit_iff`, `art68_merit_edges` |
| 刑法 68；1998 年解释 7（重大立功） | 案件类重大表现（检举揭发重大犯罪、侦破重大案件重要线索、阻止重大犯罪、协助抓捕重大犯罪嫌疑人）须符合可能判处无期徒刑以上刑罚、案件在本省或全国有较大影响或其他案件标准之一；对国家和社会有其他重大贡献等非案件类表现不套用案件标准，单独成立即可认定重大立功。 | `art68_major_merit_iff`, `art68_major_merit_exact`, `art68_major_merit_negated_iff`, `art68_major_merit_edges`, `art68_other_major_contribution_independent` |
| 2010 年意见 4（来源排除） | 通过非法手段、违反监管规定、职务获取或亲友提供的他人犯罪线索，不能认定有立功表现；三类排除均不成立时来源合规。 | `art68_merit_source_valid_iff`, `art68_merit_source_exclusion` |
| 2010 年意见 5（协助抓捕） | 按安排约至指定地点、当场指认辨认、带领侦查人员抓获、提供司法机关尚未掌握的其他案件犯罪嫌疑人联络方式或藏匿地址等行为之一，并使司法机关抓获其他犯罪嫌疑人的，属于协助抓捕；仅提供基本情况或犯罪前、犯罪中掌握的同案犯联络方式、藏匿地址的，不能认定。 | `art68_assist_arrest_iff`, `art68_assist_basic_info_only`, `art68_assist_no_capture` |
| 刑法 68 从宽许可 | 一般立功成立时，从轻、减轻许可成立；重大立功成立时，减轻、免除许可成立；均属“可以”。 | `art68_leniency_iff`, `art68_leniency_missing_major`, `art68_no_merit_no_leniency` |

**未纳入本模块。** 刑法第六十七条第二、三款准自首与坦白（既有 `OtherOffenceDisclosure` 已覆盖）、第六十八条以外与自首立功相连的减刑假释裁量、2009 年职务犯罪特别意见（法发〔2009〕13号）、立功线索查证程序（2010 年意见 6）、证据材料审查（2010 年意见 7）、共同犯罪量刑平衡（2010 年意见 8 末段）、具体从宽幅度及个案裁量，以及“犯罪较轻”的实体标准均不在本模块定理范围内。

**适用说明。** 2010 年意见第一部分“一般应依法从轻、减轻处罚”与刑法“可以”的规范关系、2010 年意见第二部分“一般认定/一般不认定”的例外空间、以及 1998 年解释“亲友规劝、陪同投案/送去投案”与 2010 年意见“亲友带领侦查人员抓捕”的实务边界，均在模块中保留分层，不写成已确认缺陷。模块主法源为 `cn_08_001`（`2024-03-01`），司法解释法源使用 `.pending` 明示文号与施行/印发日期，不冒充全国法律骨架编号。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SurrenderAndMerit`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SurrenderAndMerit.lean --check-downstream`（抽样 24/24 与全量 48/48 个变异均被本模块定理或法源条号自检拦截，0 存活）；公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块所有引文逐字核对自 `corpus/criminal_law_general.md`、最高人民法院官网 2010 年意见页面及 1998 年司法解释官方文本；新增全国覆盖登记见 [`data/semantic_coverage/criminal-surrender-merit.json`](../../../data/semantic_coverage/criminal-surrender-merit.json)。

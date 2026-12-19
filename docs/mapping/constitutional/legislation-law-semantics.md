## 《中华人民共和国立法法》全法核心程序、权限位阶与备案审查建模

[《中华人民共和国立法法》全文](https://hubca.miit.gov.cn/zwgk/zcwj/flfg/art/2023/art_617433c825534c34a1104d67a6254ba2.html)（`cn_02_035`）于 2023-03-13 经第十四届全国人民代表大会第一次会议第二次修正，自 2023-03-15 施行，全文共 6 章 120 条。所引原文逐字核对自仓库固定语料 `corpus/legislation_law.md`（与固定镜像 `lexifina/china-law@8cfb75cf/法律/立法法` 一致）。

本专题在既有权限与适用冲突模型（`CnLaw.Semantics.Constitutional.Legislation.CompetenceReview` 与 `Conflict`，已登记第 11 至 13、81、82、104 至 106 条）的基础上，于独立目录 `CnLaw/Semantics/Constitutional/LegislationLaw/` 下按章分设九个纯内核模块，补齐其余全部 112 条尚未登记条款并扩展第 81 条报批审查期限模型，使本法在仓库语义覆盖中达到 120/120 条全覆盖。所有自然月/年期限均采用公历精确日期引擎 `CnLaw.Kernel.TimePeriod`，表决过半数门槛复用 `CnLaw.VotingThreshold.strictHalf`，未查明事实统一保留三态未决值 `FactStatus.undetermined`。

### 一、模块结构与条款覆盖总览

| 模块（`CnLaw.Semantics.Constitutional.LegislationLaw.*`） | 覆盖条款 | 核心建模内容 | 代表公开定理 |
| --- | --- | --- | --- |
| `GeneralAndAuthority` | 第 1 至 10、14 至 16 条 | 总则适用两层级、立法原则与规范质量要件、全国人大与常委会立法分工、闭会期间部分补充修改边界、授权立法终止、禁止转授及改革试点暂时调整或停止适用 | `art2_rules_use_relevant_provisions_tier`、`art10_npcsc_recess_amendment_iff`、`art15_subdelegation_invalidates_exercise`、`art16_followup_tracks_maturity` |
| `NpcProcedure` | 第 17 至 28 条 | 主席团及七类中央机关提案、代表团或 30 名以上代表联名门槛、提前 1 个公历月分发草案、专门委员会及宪法和法律委员会统一审议、撤回、重大问题授权、全体代表严格过半数通过及主席令公布 | `art18_thirty_deputy_threshold`、`art20_one_month_cutoff_boundary`、`art27_strict_majority_boundary`、`art27_exact_half_fails` |
| `StandingCommitteeProcedure` | 第 29 至 47 条 | 委员长会议及六类中央机关提案、10 名以上组成人员联名与不列入说明义务、提前 7 日分发与代表列席、三审常态与两审/一审例外、未采纳意见反馈、论证听证与 30 日公开征求意见、单独表决、搁置满 2 个公历年终止或延期及打包表决 | `art30_ten_member_threshold_and_non_inclusion_duty`、`art33_single_reading_requires_narrow_consensus_or_emergency`、`art40_thirty_day_comment_boundary`、`art44_strict_majority_and_deferral`、`art45_before_two_years_not_terminable` |
| `InterpretationAndWork` | 第 48 至 59 条 | 全国人大常委会专属法律解释权与两类法定事由、六类中央机关与省级人大常委会权限不对称、过半数公告及同等效力、法典编纂与立法规划、修法对照本及列入议程前无条件撤回 | `art48_exclusive_to_npcsc_and_requires_ground`、`art49_provincial_npcsc_cannot_submit_related_bill`、`art52_interp_strict_majority_boundary`、`art58_amendment_requires_comparison_text`、`art59_unconditional_before_agenda_blocked_after` |
| `SupportingAndTechnical` | 第 60 至 71 条 | 未获全国人大通过法律案专属重提规则、明示施行日期、主席令三要素与常委会公报标准文本、单独废止主席令例外、编章节条款项目体例与题注、配套规定 1 个公历年期限及逾期说明义务、立法后评估与询问答复备案 | `art60_npc_rejected_bill_must_return_to_npc`、`art62_only_npcsc_gazette_is_standard_text`、`art65_numbering_styles_exact`、`art66_overdue_without_explanation_fails` |
| `AdministrativeRegulations` | 第 72 至 79 条 | 国务院执行性/职权性/授权性三类事项及成熟提请立法义务、年度计划与常委会衔接、重要草案起草分工与不公布不免除广泛征求意见、法制机构审查、国防行政法规联合令、国务院公报标准文本及改革试点调整 | `art72_delegated_mature_requires_law_request`、`art74_no_publication_exception_preserves_consultation`、`art77_joint_order_restricted_to_defense`、`art78_only_state_council_gazette_standard` |
| `LocalLegislation` | 第 80 至 81、83 至 90 条 | 省级地方性法规不抵触边界、设区的市报批 4 个公历月批准期限与抵触分支无期限反例、区域协同立法、经济特区/浦东新区/海南自贸港三类独立授权来源、自治/单行条例分级批准与变通三道红线、特别重大事项大会通过保留及地方公报标准文本 | `art81_conflict_branch_has_no_statutory_deadline`、`art84_distinct_authorization_bases`、`art85_three_adaptation_red_lines`、`art88_approval_required_before_municipal_or_autonomous_announcement` |
| `RulesAndSpecialNorms` | 第 91 至 97、117 至 120 条 | 部门规章六类主体与无依据双项禁令、跨两部门以上禁止单方制定、地方政府先行规章实施满 2 个公历年提请立法义务、第 91 条非部委主体与第 95 条会议形式双读法错配反例、军事法规规章内部实施、监察法规无明文备案期限、两高司法解释 30 日备案及第 120 条原施行日与 2023 版生效边界 | `art91_no_basis_blocks_rights_reduction_and_power_expansion`、`art92_two_or_more_departments_forbids_unilateral`、`art93_provisional_two_year_triggers_local_legislation`、`art91_art95_non_ministry_meeting_mismatch`、`art119_thirty_day_filing_and_local_court_bar`、`art120_2023_amendment_effective_boundary` |
| `ApplicationAndReview` | 第 98 至 103、107 至 116 条 | 宪法最高效力与中央/地方位阶偏序、变通地域优先、同等效力与同机关适用、改变撤销五项事由与七项权限矩阵、公布后 30 日备案与变通说明、审查要求与审查建议分流、两个公历月反馈期限及三项第五章核心冲突反例 | `art99_central_hierarchy_strict_asymmetric`、`art103_new_general_vs_old_special_unresolved`、`art108_art112_autonomous_region_revocation_deadlock`、`art110_art113_request_feedback_gap`、`art118_supervision_regulation_filing_and_review_gap` |

### 二、已用纯内核证明的五项待法学复核规范冲突与程序缺口

所有证明均严格忠实于法定原文（不擅自增补原文之外的兜底条款），并在下表中如实标注配套规范背景，最终定性（立法技术瑕疵、待补解释空白或立法有意留白）留交法学专家独立复核：

1. **第 108 条第 1 项与第 112 条第 3 款：全国人大常委会批准的自治区自治/单行条例撤销程序死锁**（`art108_art112_autonomous_region_revocation_deadlock`）
   - 经全国人大常委会批准的自治区自治条例和单行条例落入第 110 条第 1 款审查要求范围；审查认为违背宪法和第 85 条第 2 款且制定机关不予修改废止时，第 112 条第 3 款不区分批准机关，一律要求向委员长会议提出撤销议案并由委员长会议决定提请全国人大常委会审议决定。但第 108 条第 1 至 2 项将撤销“全国人大常委会批准的自治条例和单行条例”的权力排他性赋予全国人民代表大会，否定常委会自身撤销权，且第 112 条未设移送全国人大的程序出口。
2. **第 81 条第 1 款：设区的市地方性法规报批审查的抵触分支缺乏不批准决定期限**（`art81_conflict_branch_has_no_statutory_deadline`）
   - 省、自治区人大常委会审查设区的市报请批准的地方性法规时，“认为不抵触”分支具有明确的四个公历月批准期限（以 `Ymd.addMonthsClamped? 4` 精确刻画，如 `2024-10-31` 报批对应 `2025-02-28`），而“认为相抵触”分支在原文中无不批准决定的法定终结期限（第 81 条第 2 款同省政府规章抵触情形亦仅要求“作出处理决定”而无期限），可能造成报批程序无期限悬置。实务上部分地方立法条例对此设有配套期限，尚待法学复核确认。
3. **第 91 条第 1 款与第 95 条第 1 款：非部委部门规章制定主体的法定决定会议形式错配**（`art91_art95_non_ministry_meeting_mismatch`）
   - 第 91 条第 1 款授权中国人民银行、审计署、具有行政管理职能的直属机构及法律规定的机构制定部门规章，但第 95 条第 1 款字面仅规定“经部务会议或者委员会会议决定”。本模型并列刻画严格文义读法（四类非部委主体无明文对应会议形式）与结合第 94 条国务院《规章制定程序条例》的体系读法，证出两读法在四类主体上的确切分歧。
4. **第 110 条第 1 至 2 款与第 113 条：正式审查要求提出机关未列入第 113 条法定反馈名单**（`art110_art113_request_feedback_gap`）
   - 第 110 条严格区分六类中央及省级机关的“审查要求”（第 1 款）与其他主体及公民的“审查建议”（第 2 款），而第 113 条规定的审查情况反馈对象精确对应第 2 款“提出审查建议”的四类主体，字面遗漏第 1 款审查要求机关（与第 115 条并列写明“审查要求或者审查建议”形成对照）。实务中“按照规定要求”可衔接 2023 年全国人大常委会关于完善和加强备案审查制度的决定补充反馈程序，本定理如实呈现立法法本法文本层面的不对称。
5. **第 107 至 112 条与第 118 条：监察法规在本法文本内缺少备案日数上限及明文审查撤销路径**（`art118_supervision_regulation_filing_and_review_gap`）
   - 第 118 条仅规定国家监察委员会制定的监察法规“报全国人民代表大会常务委员会备案”，既无第 109 条或第 119 条第 2 款的 30 日备案期限，亦未列入第 108 条撤销权限及第 110、112 条审查要求与撤销程序明列对象，仅在第 111 条第 1 款全国人大侧主动审查留有开放“等”字钩子。2019 年全国人大常委会关于授予国家监察委员会制定监察法规职权的决定已另行赋予常委会撤销权，故本定理严格限定为《立法法》本法文本内的结构衔接缺口，交由法学专家结合配套授权决定定性。

### 三、版本与模型边界说明

- **版别复用**：全部九个模块统一复用 `CnLaw.Semantics.Constitutional.Legislation.Editions.legislationFamily`，不重复声明版本家族或手写施行日常量；第 120 条如实记录 2023 年修正文本保留“自 2000 年 7 月 1 日起施行”原制定条文与 2023-03-15 修正决定生效日的并存边界。
- **公历期限约定**：第 20 条（1 个月前）、第 45 条（满两年）、第 66 条（一年内）、第 81 条（四个月内）、第 93 条第 5 款（满两年）、第 112 条第 1 款（两个月内）均采用 `CnLaw.Kernel.TimePeriod` 公历月/年运算（无对应日取月末，不作节假日顺延）；第 31 条（七日前）、第 40 条（三十日）、第 109 条（三十日内）、第 119 条第 2 款（三十日内）严格按法定日数计算。
- **既有模块隔离**：未改动原有 `CnLaw/Semantics/Constitutional/Legislation/` 下任何历史文件及 `data/semantic_coverage/legislation-competence-review.json`。

## 《军人地位和权益保障法》主体外延、荣誉撤销、待遇优待与救济责任核验（第 2、32、34、38、42、44、48、50、52、53、57、60–62、66–69、71 条）

`CnLaw/Semantics/Administrative/ServicememberStatus/ServicememberStatus.lean` 基于全国性法律目录已锁定文本《中华人民共和国军人地位和权益保障法》（`cn_04_075`，2021 年 6 月 10 日第十三届全国人民代表大会常务委员会第二十九次会议通过，中华人民共和国主席令第八十六号公布，2021 年 8 月 1 日起施行；[全国人大官方全文](http://www.npc.gov.cn/npc/c2/c30834/202106/t20210610_311890.html)，与仓库固定镜像 `lexifina/china-law@8cfb75cf` 逐字核对上述 19 条无异文；29 条公开定理，零 `sorry`、零自定义公理）对本法施行界碑、现役军人及武警适用范围、军人家属与遗属外延不对称、荣誉撤销双重门槛、待遇保障与抚恤优待差异化门槛、司法优先与检察公益诉讼及法律责任并行进行正面核验与差异显性化证明，不新增立法缺陷条目。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 71 条：仅当输入是合法公历日期且不早于 2021 年 8 月 1 日时，才判定本法已施行。 | `effectiveDate`, `inForceOn` | `art71_in_force_iff`（仅核验施行时间边界，不计入深度语义覆盖登记） |
| 第 2、44、69 条：解放军与武警部队服现役的军官（警官）、军士（警士）、义务兵适用范围，已确认非现役者排除，其他情况下职级缺证则待定及依法退出现役人员依第 44 条转致《退役军人保障法》体系 | `ArmedForceBranch`, `RankCategory`, `coveredActivePersonnel`, `routedToVeteransLaw` | `art2_art69_active_personnel_iff`, `art2_art69_non_active_negated`, `art2_art69_missing_rank_undetermined`, `art44_discharged_routed_to_veterans_law_iff` |
| 第 68 条第 1、2 款：军人家属（配偶、父母/扶养人、未成年子女、不能独立生活成年子女）与三类遗属（配偶、父母/扶养人、子女、由其承担抚养义务的兄弟姐妹）的法定外延包含关系与不对称边界（能独立生活成年子女及受抚养兄弟姐妹仅属遗属，非受抚养兄弟姐妹两类均不纳入） | `RelativeKind`, `isMilitaryFamilyMember`, `isBereavedRelative` | `art68_family_implies_bereaved`, `art68_family_vs_bereaved_asymmetry` |
| 第 32 条第 2 款：军人荣誉终身享有与撤销双重法定门槛（须同时具备法定事由与法定程序，缺一禁止撤销） | `honorRevocationPermitted` | `art32p2_revocation_permitted_iff`, `art32p2_missing_ground_or_procedure_prohibited` |
| 第 34 条第 1 款：薪酬双轨制（军官与军士实行工资制度，义务兵实行供给制生活待遇制度） | `PayRegime`, `payRegimeForRank` | `art34p1_supply_system_iff_conscript` |
| 第 38 条第 1、2 款：确因工作需要未休假或未休满假经济补偿、禁止因配偶依法享受探亲假而辞退、解聘或解除劳动关系（含返岗后），以及探亲路费部队保障主体不含“父母（扶养人）”与第 68 条第 1 款军人家属范围之差异 | `unusedLeaveCompensationEligible`, `spouseVisitDismissalProhibited`, `visitTravelExpenseRelativeEligible`, `visitTravelExpenseCovered` | `art38p1_compensation_iff`, `art38p2_spouse_visit_dismissal_prohibited_iff`, `art38p2_parent_excluded_from_visit_travel_expense` |
| 第 42 条第 1 款：配偶及法定子女随军落户职级门槛（军官无附加职级条件、军士须符合规定条件、义务兵排除）及军人父母随子女落户独立门槛 | `accompanyHukouEligible`, `parentFollowChildHukouEligible` | `art42p1_accompany_hukou_iff`, `art42p1_conscript_excluded`, `art42p1_parent_follow_child_hukou_iff` |
| 第 48 条第 2、3 款：三类均享受抚恤金和其他待遇，颁发烈士证书、发放烈士褒扬金各自均以评定为烈士为充要条件 | `DeathPensionCategory`, `DeathPensionSpec`, `deathPensionFor` | `art48_martyr_commendation_exclusive` |
| 第 50 条第 2、3 款：住房优待两层门槛（军人家属与三类遗属均享优先解决，仅三类遗属叠加享有当地人民政府优惠） | `PreferentialSubject`, `HousingPreferentialResult`, `art50HousingPreferential` | `art50_family_vs_bereaved_housing_split` |
| 第 52 条第 2 款、第 53 条：随军配偶按原单位性质分轨安置、第 52 条第 2 款“应当优先安排就业”未列入病故军人遗属（对比第 50 条三类遗属并列口径）以及国有企业“应当”聘用与有条件民营企业“可以”聘用的规范强度分流 | `PriorWorkplaceKind`, `SpousePlacementTrack`, `art52SpousePlacement`, `art52PriorityEmploymentEligible`, `EnterpriseKind`, `HiringObligationLevel`, `art53HiringObligation` | `art52p2_spouse_placement_iff`, `art52p2_bereaved_illness_omission_vs_art50`, `art53_soe_mandatory_vs_private_non_mandatory` |
| 第 57 条第 2 款：交通优待三轨分流（市内公共交通免费仅限军人；境内长途优先购票乘车含军人、三类遗属及随同出行家属，不含单独出行军人家属；票价优惠仅限残疾军人） | `TransitPreferentialSpec`, `art57p2TransitPreferential` | `art57p2_three_track_split` |
| 第 60、61、62、66、67 条：第 60 条法院优先立案、审理和执行，第 61 条法律援助与司法救助的优先条件仅看维权是否遇到困难，不随侵害认定或起诉状态变化（其他法定条件另核）、人民检察院公益诉讼三重合取实质要件、骗取荣誉待遇抚恤优待取消与行政处罚，以及民事责任独立于治安管理处罚和刑事责任 | `RightsRemedySpec`, `art60Art61RightsRemedy`, `art62PublicInterestSuitEligible`, `art66FraudRevocationAndPenalty`, `art67CivilLiabilityAttached` | `art60_court_priority_and_procuratorate_iff`, `art61_legal_aid_and_judicial_relief_iff`, `art61_priority_independent_of_infringement_and_suit`, `art62_public_interest_suit_iff`, `art62_missing_public_interest_or_duty_impact_negated`, `art66_fraud_revocation_iff`, `art67_civil_independent_of_public_sanctions` |

**建模边界、配套核查与待法学复核事项**：
- `inForceOn` 先用 `Ymd.ofDay?` 校验 `YYYYMMDD` 输入，无效日期返回 `false`。是否服现役、法定事由、法定程序、工作需要、符合规定条件及公益诉讼三重要件均以 `CnLaw.Organization.FactStatus` 三值逻辑表达，合取中已知否定优先，否则缺证保持 `.undetermined`。
- 第 68 条“军人家属”与“遗属”严格遵循法律术语相对性，仅在本法作用域内定义，不与《民法典》近亲属或《退役军人保障法》相关概念合并。
- **待法学复核差异**：第 52 条第 2 款“应当优先安排就业”仅明列“烈士、因公牺牲军人的遗属和符合规定条件的军人配偶”，未列入“病故军人的遗属”（与第 50、57、60、61、68 条并列三类遗属的体例不同；类似体例亦见于第 55 条第 3、4 款升学优待）。[2024 年修订《军人抚恤优待条例》第 46 条](https://app.www.gov.cn/govdata/gov/202408/13/518214/article.html)的优先安排就业一句同样未列病故军人遗属。该差异属立法有意区分（`constructiveLeave`）还是规范空白（`interpretiveGap`），留待法学复核。
- 军人工资标准、烈士评定与残疾等级评定、随军落户与住房保障具体条件由国务院、中央军事委员会及配套《军人抚恤优待条例》《退役军人保障法》另行规范，不作为本模块硬编码前提。

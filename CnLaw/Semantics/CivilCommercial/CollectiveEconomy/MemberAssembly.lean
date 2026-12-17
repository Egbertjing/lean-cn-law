import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国农村集体经济组织法》成员大会、成员代表大会与理事会程序

2024年6月28日通过，2025年5月1日起施行，现行有效。
官方来源：https://flk.npc.gov.cn/（2026-12-15 核对现行有效文本）

本模块依次核验：
- 第26条第1款成员大会的十三项职权、第2款重要事项先经党组织研究讨论；
- 第27条会前十日通知、三分之二以上成员参加、每年至少一次、由理事会召集并
  由理事长、副理事长或者理事长指定的成员主持、一人一票及全体成员三分之二
  以上同意；
- 第28条成员代表大会的设立、代表人数与任期、职权除外事项及表决门槛；
- 第29条理事会三至七名单数、理事长法定代表人及任期；
- 第30条第1款第（一）项理事会召集、主持并报告工作的职责；
- 第31条理事会会议三分之二以上出席、全体理事过半数同意；
- 第57条第2款撤销权的一年与五年期间；
- 第61条责令改正的字面适用范围。

核心候选问题：第26条第（四）项把罢免理事会成员的职权交给成员大会，第27条
第2款却只规定成员大会由理事会召集、由理事长、副理事长或者理事长指定的成员
主持。理事会拒绝召集或者拒不指定主持人时，条文没有规定成员自行召集、监事会
召集、乡镇人民政府或者街道办事处责令召集等替代程序。本模块忠实建模字面规则，
证明该情形下罢免决议无法形成，并并列若干候选解释；所有候选均标为
`unverified`，只证明解释分歧，不擅自定性为立法瑕疵。

未建模边界：成员身份确认、收益分配的具体计算、登记程序、合并分立批准程序、
近亲属的具体范围、成员代表选举程序、罢免事由、诉讼程序，以及“适当数量妇女
代表”“成员较多”等开放标准的具体认定。条文引文逐字取自任务提供的现行有效
文本；本模块不补造官方链接或商业数据库片段。
-/

namespace CnLaw.Semantics.CivilCommercial.CollectiveEconomy

open CnLaw CnLaw.Organization

/-- 三值合取中任一否定项支配全式；仅用于本模块的会议要件证明。 -/
@[legal_auxiliary "三值合取中否定项支配全式的证明辅助，不承载独立法律判断"]
private theorem all_negated_of_mem {xs : List FactStatus} {x : FactStatus}
    (hx : x ∈ xs) (h : x = .negated) : FactStatus.all xs = .negated := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [FactStatus.all]
    by_cases hy : y = .negated
    · subst hy
      rfl
    · have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with hxy | hxs
        · subst hxy
          exact absurd h hy
        · exact hxs
      rw [ih hx']
      cases y <;> rfl

/-- `ofBool` 等于成立当且仅当布尔值为真；用于简化边界证明。 -/
@[legal_auxiliary "布尔值转三值事实的证明辅助，不承载独立法律判断", simp] private theorem ofBool_eq_established_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

/-! ## 第26条：成员大会的组成、职权与重要事项前置研究 -/

@[legal_source] def art26p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 26, "1"⟩
  quotation := "农村集体经济组织成员大会由具有完全民事行为能力的全体成员组成，是本农村集体经济组织的权力机构，依法行使下列职权： （一）制定、修改农村集体经济组织章程； （二）制定、修改农村集体经济组织内部管理制度； （三）确认农村集体经济组织成员； （四）选举、罢免农村集体经济组织理事会成员、监事会成员或者监事； （五）审议农村集体经济组织理事会、监事会或者监事的工作报告； （六）决定农村集体经济组织理事会成员、监事会成员或者监事的报酬及主要经营管理人员的聘任、解聘和报酬； （七）批准农村集体经济组织的集体经济发展规划、业务经营计划、年度财务预决算、收益分配方案； （八）对农村土地承包、宅基地使用和集体经营性财产收益权份额量化方案等事项作出决定； （九）对集体经营性建设用地使用、出让、出租方案等事项作出决定； （十）决定土地补偿费等的分配、使用办法； （十一）决定投资等重大事项； （十二）决定农村集体经济组织合并、分立等重大事项； （十三）法律法规和农村集体经济组织章程规定的其他职权。"

@[legal_source] def art26p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 26, "2"⟩
  quotation := "需由成员大会审议决定的重要事项，应当先经乡镇党委、街道党工委或者村党组织研究讨论。"

/-- 第26条第1款十三项职权的逐项表示。第（十三）项是开放兜底，仍作为一个
独立项登记；本类型不把“等”字扩展为具体新职权。 -/
@[legal_model, legal_non_action] inductive AssemblyPower where
  | amendCharter
  | amendInternalRules
  | confirmMembership
  | electOrRecallOfficers
  | reviewReports
  | decideRemunerationAndAppointment
  | approvePlansAndBudget
  | decideLandContractAndShares
  | decideCollectiveConstructionLand
  | decideLandCompensation
  | decideMajorInvestment
  | decideMergerDivision
  | otherPowersByLawOrCharter
  deriving DecidableEq, Repr

@[legal_model] def assemblyPowers : LegalModel (List AssemblyPower) :=
  ⟨{ source := art26p1
     methods := [.literal, .systematic]
     conclusion := "成员大会的职权按第26条第1款十三项逐项列举；第（四）项同时包含选举和罢免理事会成员、监事会成员或者监事。"
     scopeNote := "本表只登记成员大会的法定职权范围，不判断某一具体事项是否落入某项，也不判断成员代表大会能否行使（见第28条）。"
     assumptions := ["按原文项号逐项登记，第（十三）项作为开放兜底保留为独立项。"]
     externalFacts := ["具体事项的性质及是否属于某一项职权，仍需结合事实和章程认定。"] },
   [.amendCharter, .amendInternalRules, .confirmMembership, .electOrRecallOfficers,
    .reviewReports, .decideRemunerationAndAppointment, .approvePlansAndBudget,
    .decideLandContractAndShares, .decideCollectiveConstructionLand,
    .decideLandCompensation, .decideMajorInvestment, .decideMergerDivision,
    .otherPowersByLawOrCharter]⟩

@[legal_model] def assemblyPowersMapping : LegalModel.EnumerationMapping assemblyPowers :=
  { entries := [
      ("制定、修改农村集体经济组织章程", [.amendCharter]),
      ("内部管理制度", [.amendInternalRules]),
      ("确认农村集体经济组织成员", [.confirmMembership]),
      ("选举、罢免农村集体经济组织理事会成员", [.electOrRecallOfficers]),
      ("工作报告", [.reviewReports]),
      ("聘任、解聘和报酬", [.decideRemunerationAndAppointment]),
      ("集体经济发展规划", [.approvePlansAndBudget]),
      ("宅基地使用", [.decideLandContractAndShares]),
      ("集体经营性建设用地", [.decideCollectiveConstructionLand]),
      ("土地补偿费", [.decideLandCompensation]),
      ("投资等重大事项", [.decideMajorInvestment]),
      ("合并、分立", [.decideMergerDivision]),
      ("其他职权", [.otherPowersByLawOrCharter]) ] }

/-- 防误报；不作为缺陷入库；待法学复核。罢免理事会成员属于第26条第1款第（四）项
成员大会职权，而不是理事会自身可以终局决定的职权。 -/
theorem recallCouncil_is_assemblyPower :
    AssemblyPower.electOrRecallOfficers ∈ assemblyPowers.expected := by
  simp [assemblyPowers]

/-- 第26条第2款：重要事项未先经党组织研究讨论时，构成前置程序缺失。未定事实
保留为未定，不把“没有证据”当作“已经研究讨论”。 -/
@[legal_model] def partyStudyBreach (important studied : FactStatus) : FactStatus :=
  important.and studied.not

@[legal_model] def partyStudyModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art26p2
     methods := [.literal, .systematic]
     conclusion := "只有属于需由成员大会审议决定的重要事项，才触发先经乡镇党委、街道党工委或者村党组织研究讨论的前置要求；未研究讨论即构成本款违反。"
     scopeNote := "不判断某一事项是否属于“重要事项”，也不判断研究讨论的具体形式和记录要求。"
     externalFacts := ["事项是否属于重要事项、是否已经研究讨论及其证明。"] },
   partyStudyBreach⟩

/-- 防误报；不作为缺陷入库；待法学复核。前置程序违反仅在“重要事项”且“未研究
讨论”同时成立时确认。 -/
theorem partyStudyBreach_eq_established_iff (important studied : FactStatus) :
    partyStudyBreach important studied = .established ↔
      important = .established ∧ studied = .negated := by
  cases important <;> cases studied <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。合成边界：重要且未研究讨论时触发，
重要且已研究讨论、或者非重要事项时不触发，事实不明时保留未定。 -/
theorem partyStudy_boundary :
    partyStudyBreach .established .negated = .established ∧
    partyStudyBreach .established .established = .negated ∧
    partyStudyBreach .negated .negated = .negated ∧
    partyStudyBreach .established .undetermined = .undetermined := by
  decide

/-! ## 第27条：成员大会的通知、出席、召集、主持与表决 -/

@[legal_source] def art27p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 27, "1"⟩
  quotation := "农村集体经济组织召开成员大会，应当将会议召开的时间、地点和审议的事项于会议召开十日前通知全体成员，有三分之二以上具有完全民事行为能力的成员参加。成员无法在现场参加会议的，可以通过即时通讯工具在线参加会议，或者书面委托本农村集体经济组织同一户内具有完全民事行为能力的其他家庭成员代为参加会议。"

@[legal_source] def art27p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 27, "2"⟩
  quotation := "成员大会每年至少召开一次，并由理事会召集，由理事长、副理事长或者理事长指定的成员主持。"

@[legal_source] def art27p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 27, "3"⟩
  quotation := "成员大会实行一人一票的表决方式。成员大会作出决定，应当经本农村集体经济组织成员大会全体成员三分之二以上同意，本法或者其他法律法规、农村集体经济组织章程有更严格规定的，从其规定。"

/-- 通知是否满足“会议召开十日前”。`delivered` 表示时间、地点和审议事项是否
已经通知全体成员；迟于十日的，即使已经通知也不满足本款。日期按自然日计，
起算与送达方式由外部核定。 -/
@[legal_model] def noticeStatus (daysBefore : Nat) (delivered : FactStatus) : FactStatus :=
  if 10 ≤ daysBefore then delivered else .negated

@[legal_model] def noticeModel : LegalModel (Nat → FactStatus → FactStatus) :=
  ⟨{ source := art27p1
     methods := [.literal]
     conclusion := "会议召开十日前通知全体成员是法定最低提前量；九日通知即使内容完整也不满足，十日通知在内容完整时满足。"
     scopeNote := "只核提前量和“已通知全体成员”这一外部事实，不判断通知的具体送达方式、送达证明或者会议时间、地点、审议事项的记载是否充分。"
     assumptions := ["以自然日计算“十日前”，会议召开当日不计入提前量。"]
     externalFacts := ["实际通知日、会议召开日、通知对象及通知内容。"] },
   noticeStatus⟩

/-- 防误报；不作为缺陷入库；待法学复核。九日通知一律不满足，十日通知在内容
完整时满足；十日通知但未通知全体成员仍不满足。 -/
theorem notice_boundary :
    noticeStatus 9 .established = .negated ∧
    noticeStatus 10 .established = .established ∧
    noticeStatus 10 .undetermined = .undetermined ∧
    noticeStatus 10 .negated = .negated := by
  decide

/-- 三分之二以上门槛的精确整数表达：以交叉相乘判断，避免除法取整误差。
`total` 为门槛基数，`count` 为实际数。 -/
@[legal_model] def twoThirdsReached (total count : Nat) : Bool :=
  decide (2 * total ≤ 3 * count)

@[legal_model] def twoThirdsReachedModel : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := art27p1
     methods := [.literal]
     conclusion := "“三分之二以上”包含恰好三分之二，故以 2 × 基数 ≤ 3 × 实际数表示，边界端点计入。"
     scopeNote := "只表达比例门槛，不判断基数由哪些成员构成。"
     assumptions := ["基数与实际数均为非负整数，计数口径由外部核定。"] },
   twoThirdsReached⟩

/-- 防误报；不作为缺陷入库；待法学复核。交叉相乘与“三分之二以上”同义，
包含恰好三分之二的端点。 -/
theorem twoThirdsReached_iff (total count : Nat) :
    twoThirdsReached total count = true ↔ 2 * total ≤ 3 * count := by
  unfold twoThirdsReached
  simp

/-- 达到三分之二以上所需的最少人数（向上取整）。此定义用于展示门槛人数，
实际判断仍使用 `twoThirdsReached` 的交叉相乘，避免除法误差。 -/
@[legal_model] def twoThirdsRequired (total : Nat) : Nat :=
  (2 * total + 2) / 3

@[legal_model] def twoThirdsRequiredModel : LegalModel (Nat → Nat) :=
  ⟨{ source := art27p3
     methods := [.literal]
     conclusion := "成员大会决定须经全体成员三分之二以上同意；三人的三分之二为二人，一人的三分之二为一人。"
     scopeNote := "只给出门槛人数，不判断基数是全体成员还是具有完全民事行为能力的成员，该口径待法学复核。"
     assumptions := ["人数按向上取整计算，端点计入。"] },
   twoThirdsRequired⟩

/-- 防误报；不作为缺陷入库；待法学复核。最少人数与交叉相乘门槛等价。 -/
theorem twoThirdsRequired_le_iff (total count : Nat) :
    twoThirdsRequired total ≤ count ↔ 2 * total ≤ 3 * count := by
  unfold twoThirdsRequired
  rw [Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 3)]
  omega

/-- 防误报；不作为缺陷入库；待法学复核。最少人数的具体端点：六十人需四十人，
三人需二人，一人需一人。 -/
theorem twoThirdsRequired_endpoint :
    twoThirdsRequired 60 = 40 ∧
    twoThirdsRequired 3 = 2 ∧
    twoThirdsRequired 1 = 1 := by
  decide

/-- 成员大会的出席计数。`eligible` 为具有完全民事行为能力的成员总数；
`proxiesQualify` 表示全部书面委托是否均符合第27条第1款（同一户内、具有完全
民事行为能力的其他家庭成员、书面形式）。委托事实不明时保留未定；现场与在线
人数本身已经达到门槛时，不再因委托不明而否定出席。 -/
@[legal_model] structure Attendance where
  eligible : Nat
  onsite : Nat
  online : Nat
  proxied : Nat
  proxiesQualify : FactStatus

/-- 不计委托的现场与在线出席人数。 -/
@[legal_auxiliary "第27条第1款在线参加与现场参加合并计数的纯计算辅助定义"]
def basePresence (a : Attendance) : Nat :=
  a.onsite + a.online

/-- 计入合格书面委托后的出席人数。 -/
@[legal_auxiliary "第27条第1款同户内书面委托合并计数的纯计算辅助定义"]
def fullPresence (a : Attendance) : Nat :=
  a.onsite + a.online + a.proxied

@[legal_model] def presenceStatus (a : Attendance) : FactStatus :=
  if a.eligible < basePresence a then .undetermined
  else if 2 * a.eligible ≤ 3 * basePresence a then .established
  else
    match a.proxiesQualify with
    | .established =>
        if fullPresence a ≤ a.eligible then
          .ofBool (decide (2 * a.eligible ≤ 3 * fullPresence a))
        else .undetermined
    | .negated => .negated
    | .undetermined => .undetermined

@[legal_model] def presenceModel : LegalModel (Attendance → FactStatus) :=
  ⟨{ source := art27p1
     methods := [.literal, .systematic]
     conclusion := "成员大会须有三分之二以上具有完全民事行为能力的成员参加；在线参加和向同一户内具有完全民事行为能力的其他家庭成员的书面委托均计入出席。"
     scopeNote := "只核出席人数与门槛，不判断参会者是否确实具有完全民事行为能力、是否属于本组织成员，也不判断委托书真伪。"
     assumptions := ["`proxiesQualify` 表示全部委托均符合本款；其被否定时，本模型保守地不计入任何委托人数。",
                     "现场、在线与委托人数之和超过具有完全民事行为能力的成员总数时，视为计数资料不一致，保留未定。"]
     externalFacts := ["具有完全民事行为能力的成员总数、现场与在线人数、每份委托是否符合同一户内及书面要求。"] },
   presenceStatus⟩

/-- 防误报；不作为缺陷入库；待法学复核。现场与在线人数已经达到三分之二且不
超过有完全民事行为能力的成员总数时，出席成立。 -/
theorem presenceStatus_of_base (a : Attendance)
    (hle : basePresence a ≤ a.eligible)
    (hq : 2 * a.eligible ≤ 3 * basePresence a) :
    presenceStatus a = .established := by
  unfold presenceStatus
  have hnot : ¬ a.eligible < basePresence a := by omega
  simp [hnot, hq]

/-- 防误报；不作为缺陷入库；待法学复核。现场与在线人数不足，且全部委托是否
合格尚未核定时，出席保留未定。 -/
theorem presenceStatus_proxy_unknown (a : Attendance)
    (hle : basePresence a ≤ a.eligible)
    (hq : ¬ 2 * a.eligible ≤ 3 * basePresence a)
    (h : a.proxiesQualify = .undetermined) :
    presenceStatus a = .undetermined := by
  unfold presenceStatus
  have hnot : ¬ a.eligible < basePresence a := by omega
  simp [hnot, hq, h]

/-- 防误报；不作为缺陷入库；待法学复核。现场与在线人数不足，且委托不符合
第27条第1款时，出席不成立。 -/
theorem presenceStatus_proxy_invalid (a : Attendance)
    (hle : basePresence a ≤ a.eligible)
    (hq : ¬ 2 * a.eligible ≤ 3 * basePresence a)
    (h : a.proxiesQualify = .negated) :
    presenceStatus a = .negated := by
  unfold presenceStatus
  have hnot : ¬ a.eligible < basePresence a := by omega
  simp [hnot, hq, h]

/-- 防误报；不作为缺陷入库；待法学复核。委托全部合格，但现场、在线与委托人数
之和超过具有完全民事行为能力的成员总数时，计数资料不一致，保留未定。 -/
theorem presenceStatus_proxy_overflow (a : Attendance)
    (hle : basePresence a ≤ a.eligible)
    (hq : ¬ 2 * a.eligible ≤ 3 * basePresence a)
    (h : a.proxiesQualify = .established)
    (hover : a.eligible < fullPresence a) :
    presenceStatus a = .undetermined := by
  unfold presenceStatus
  have hnot : ¬ a.eligible < basePresence a := by omega
  have hnotFull : ¬ fullPresence a ≤ a.eligible := by omega
  simp [hnot, hq, h, hnotFull]

/-- 防误报；不作为缺陷入库；待法学复核。合成边界：四十人现场出席满足六十人
的三分之二；三十九人不满足；三十人加十份合格委托满足；委托未核定时保留未定。 -/
theorem presence_boundary :
    presenceStatus ⟨60, 40, 0, 0, .negated⟩ = .established ∧
    presenceStatus ⟨60, 39, 0, 0, .negated⟩ = .negated ∧
    presenceStatus ⟨60, 30, 0, 10, .established⟩ = .established ∧
    presenceStatus ⟨60, 30, 0, 10, .undetermined⟩ = .undetermined := by
  decide

/-! ## 第27条第2款：年度会议、召集与主持 -/

/-- 年度内至少召开一次成员大会；`meetings` 为当年度实际召开次数。 -/
@[legal_model] def annualMeetingStatus (meetings : Nat) : FactStatus :=
  .ofBool (decide (0 < meetings))

@[legal_model] def annualMeetingModel : LegalModel (Nat → FactStatus) :=
  ⟨{ source := art27p2
     methods := [.literal]
     conclusion := "成员大会每年至少召开一次；当年度零次即不满足“至少一次”。"
     scopeNote := "只核年度次数，不判断是否由理事会召集、是否有效或者会议质量。"
     assumptions := ["以一个自然年度为统计窗口；年度起止由外部核定。"]
     externalFacts := ["当年度实际召开次数及会议是否属于成员大会。"] },
   annualMeetingStatus⟩

/-- 防误报；不作为缺陷入库；待法学复核。零次不满足，一次以上满足。 -/
theorem annualMeetingStatus_iff (meetings : Nat) :
    annualMeetingStatus meetings = .established ↔ 0 < meetings := by
  unfold annualMeetingStatus
  rw [ofBool_eq_established_iff]
  simp [decide_eq_true_eq]

/-- 防误报；不作为缺陷入库；待法学复核。合成边界：零次为否定，一次为成立。 -/
theorem annualMeeting_boundary :
    annualMeetingStatus 0 = .negated ∧
    annualMeetingStatus 1 = .established := by
  decide

/-- 一次成员大会的完整事实记录。字段分为通知、出席、召集、主持、表决和若干
候选解释所需的替代召集事实。`councilConvenes` 只表示理事会是否已经召集本次
会议，不表示理事会是否有权拒绝；`authorizedPresider` 表示是否由理事长、
副理事长或者理事长指定的成员主持。 -/
@[legal_model] structure RecallCase where
  attendance : Attendance
  noticeDays : Nat
  noticeDelivered : FactStatus
  councilConvenes : FactStatus
  authorizedPresider : FactStatus
  oneVotePerMember : FactStatus
  yes : Nat
  charterConvenes : FactStatus
  supervisoryConvenes : FactStatus
  orderedConvenes : FactStatus
  membersSelfConvene : FactStatus
  selfConvocationQualified : FactStatus
  representativeAssembly : FactStatus
  charterConfersRecall : FactStatus
  representativesConvene : FactStatus
  representativeCount : Nat
  representativeYes : Nat

/-- 第27条第1款至第2款的字面会议有效性：十日通知、出席门槛、理事会召集、
理事长、副理事长或者理事长指定的成员主持，四项同时具备。 -/
@[legal_model] def councilSession (c : RecallCase) : FactStatus :=
  FactStatus.all [noticeStatus c.noticeDays c.noticeDelivered,
    presenceStatus c.attendance, c.councilConvenes, c.authorizedPresider]

@[legal_model] def councilSessionModel : LegalModel (RecallCase → FactStatus) :=
  ⟨{ source := art27p2
     methods := [.literal, .systematic]
     supporting := [⟨art27p1, .relatedProvision, "通知与出席门槛由第27条第1款规定。"⟩]
     conclusion := "成员大会由理事会召集，由理事长、副理事长或者理事长指定的成员主持；未由理事会召集或者无合格主持人时，会议不具备本款要求的组织要件。"
     scopeNote := "只核会议组织要件，不判断召集通知是否已经实际送达每一名成员，也不判断主持人是否另有章程依据。"
     assumptions := ["四项要件按强 Kleene 合取处理；任一要件被否定即整体否定，事实不明时整体不明。"]
     externalFacts := ["通知、出席、理事会召集与主持人身份等事实。"] },
   councilSession⟩

/-- 防误报；不作为缺陷入库；待法学复核。理事会未召集时，会议组织要件被否定。 -/
theorem councilSession_requires_council (c : RecallCase)
    (h : c.councilConvenes = .negated) : councilSession c = .negated := by
  unfold councilSession
  exact all_negated_of_mem (by simp [h]) h

/-- 防误报；不作为缺陷入库；待法学复核。无理事长、副理事长或者理事长指定的
成员主持时，会议组织要件被否定。 -/
theorem councilSession_requires_presider (c : RecallCase)
    (h : c.authorizedPresider = .negated) : councilSession c = .negated := by
  unfold councilSession
  exact all_negated_of_mem (by simp [h]) h

/-- 防误报；不作为缺陷入库；待法学复核。会议组织要件成立当且仅当通知、出席、
理事会召集与合格主持人四项均成立。 -/
theorem councilSession_established_iff (c : RecallCase) :
    councilSession c = .established ↔
      noticeStatus c.noticeDays c.noticeDelivered = .established ∧
      presenceStatus c.attendance = .established ∧
      c.councilConvenes = .established ∧
      c.authorizedPresider = .established := by
  unfold councilSession
  rw [FactStatus.all_eq_established_iff]
  constructor
  · intro h
    exact ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp)⟩
  · rintro ⟨h1, h2, h3, h4⟩ x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4

/-- 第27条第3款的表决门槛。`total` 为成员大会全体成员数，`yes` 为赞成票数；
赞成票超过全体成员数时视为计票资料不一致，保留未定。 -/
@[legal_model] def decisionPasses (total yes : Nat) : FactStatus :=
  if yes ≤ total then .ofBool (twoThirdsReached total yes) else .undetermined

@[legal_model] def decisionModel : LegalModel (Nat → Nat → FactStatus) :=
  ⟨{ source := art27p3
     methods := [.literal, .systematic]
     conclusion := "成员大会决定须经全体成员三分之二以上同意，表决基数为全体成员，而不是出席成员；一人一票是表决方式。"
     scopeNote := "只核计票门槛，不判断表决程序、委托投票、计票记录或者章程更严格规定的适用；本函数不判断基数口径，`literalRecall` 以具有完全民事行为能力的成员数作为该基数，是否与“全体成员”完全等同待法学复核。"
     assumptions := ["`total` 为成员大会全体成员数；`yes` 为有效赞成票数，弃权票不计入赞成。",
                     "赞成票超过全体成员数时视为资料不一致，保留未定。"]
     externalFacts := ["全体成员数、有效赞成票数及表决程序。"] },
   decisionPasses⟩

/-- 防误报；不作为缺陷入库；待法学复核。表决成立当且仅当赞成票不超过全体
成员数且达到三分之二。 -/
theorem decisionPasses_iff (total yes : Nat) :
    decisionPasses total yes = .established ↔
      yes ≤ total ∧ 2 * total ≤ 3 * yes := by
  unfold decisionPasses
  by_cases h : yes ≤ total
  · simp only [h, ite_true]
    rw [ofBool_eq_established_iff, twoThirdsReached_iff]
    exact ⟨fun h2 => ⟨trivial, h2⟩, fun h2 => h2.2⟩
  · simp [h]

/-- 防误报；不作为缺陷入库；待法学复核。六十人需四十票，三十九票不足；
赞成票超过全体成员数时保留未定。 -/
theorem decisionPasses_boundary :
    decisionPasses 60 40 = .established ∧
    decisionPasses 60 39 = .negated ∧
    decisionPasses 60 61 = .undetermined := by
  decide

/-- 第27条字面规则下的罢免决议：会议组织要件、一人一票和表决门槛三项同时
成立。第26条第（四）项把罢免理事会成员的职权交给成员大会，但本定义不预设
成员大会已经可以召开；理事会是否召集是外部事实。 -/
@[legal_model] def literalRecall (c : RecallCase) : FactStatus :=
  FactStatus.all [councilSession c, c.oneVotePerMember,
    decisionPasses c.attendance.eligible c.yes]

@[legal_model] def literalRecallModel : LegalModel (RecallCase → FactStatus) :=
  ⟨{ source := art27p2
     methods := [.literal, .systematic]
     supporting := [⟨art27p1, .relatedProvision, "通知、出席与在线、委托参加规则。"⟩,
                    ⟨art27p3, .relatedProvision, "一人一票及全体成员三分之二以上同意的表决门槛。"⟩,
                    ⟨art26p1, .relatedProvision, "第（四）项把罢免理事会成员的职权交给成员大会。"⟩]
     conclusion := "罢免理事会成员的决议须在由理事会召集、由理事长、副理事长或者理事长指定的成员主持的成员大会上，经全体成员三分之二以上同意。"
     scopeNote := "只核第27条字面程序，不判断理事会拒绝召集时是否存在章程、司法解释或者上级机关责令等替代召集机制；这些候选解释另列。"
     assumptions := ["全体成员数取具有完全民事行为能力的成员数；该基数口径待法学复核。"]
     externalFacts := ["理事会是否召集、主持人身份、通知与出席、一人一票及赞成票数。"] },
   literalRecall⟩

/-- 防误报；不作为缺陷入库；待法学复核。理事会未召集时，即使赞成票达到
三分之二，第27条字面规则下的罢免决议也不能成立。 -/
theorem literalRecall_requires_council (c : RecallCase)
    (h : c.councilConvenes = .negated) : literalRecall c = .negated := by
  have hc : councilSession c = .negated := councilSession_requires_council c h
  unfold literalRecall
  exact all_negated_of_mem (by simp [hc]) hc

/-- 防误报；不作为缺陷入库；待法学复核。理事长、副理事长或者理事长指定的
成员未主持时，即使理事会已经召集且赞成票达到三分之二，罢免决议也不能成立。 -/
theorem literalRecall_requires_presider (c : RecallCase)
    (h : c.authorizedPresider = .negated) : literalRecall c = .negated := by
  have hc : councilSession c = .negated := councilSession_requires_presider c h
  unfold literalRecall
  exact all_negated_of_mem (by simp [hc]) hc

/-- 防误报；不作为缺陷入库；待法学复核。字面罢免决议成立当且仅当会议组织
要件、一人一票与表决门槛均成立。 -/
theorem literalRecall_established_iff (c : RecallCase) :
    literalRecall c = .established ↔
      councilSession c = .established ∧
      c.oneVotePerMember = .established ∧
      c.yes ≤ c.attendance.eligible ∧
      2 * c.attendance.eligible ≤ 3 * c.yes := by
  unfold literalRecall
  rw [FactStatus.all_eq_established_iff]
  constructor
  · intro h
    have h1 := h (councilSession c) (by simp)
    have h2 := h c.oneVotePerMember (by simp)
    have h3 := h (decisionPasses c.attendance.eligible c.yes) (by simp)
    exact ⟨h1, h2, (decisionPasses_iff _ _).mp h3⟩
  · rintro ⟨h1, h2, h3, h4⟩ x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact (decisionPasses_iff _ _).mpr ⟨h3, h4⟩

/-- 合成对照：理事会召集且主持人合格时，六十人中的四十票成立；仅把理事会
召集改为否定，同一表决结果即不能成立；仅把四十票改为三十九票，也不成立。 -/
@[legal_auxiliary "合成回归夹具，不是法律规则"]
def councilWitness : RecallCase where
  attendance := { eligible := 60, onsite := 40, online := 0, proxied := 0, proxiesQualify := .negated }
  noticeDays := 10
  noticeDelivered := .established
  councilConvenes := .established
  authorizedPresider := .established
  oneVotePerMember := .established
  yes := 40
  charterConvenes := .negated
  supervisoryConvenes := .negated
  orderedConvenes := .negated
  membersSelfConvene := .negated
  selfConvocationQualified := .negated
  representativeAssembly := .negated
  charterConfersRecall := .negated
  representativesConvene := .negated
  representativeCount := 0
  representativeYes := 0

/-- 防误报；不作为缺陷入库；待法学复核。合成对照证明：同一六十人、四十票
的表决结果，理事会召集时成立；理事会未召集时不成立；三十九票不足。 -/
theorem literalRecall_positive_control :
    literalRecall councilWitness = .established ∧
    literalRecall { councilWitness with councilConvenes := .negated } = .negated ∧
    literalRecall { councilWitness with yes := 39 } = .negated ∧
    literalRecall { councilWitness with yes := 40 } = .established := by
  unfold literalRecall councilSession presenceStatus decisionPasses twoThirdsReached
  decide

/-! ## 第28条：成员代表大会 -/

@[legal_source] def art28p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 28, "2"⟩
  quotation := "设立成员代表大会的，一般每五户至十五户选举代表一人，代表人数应当多于二十人，并且有适当数量的妇女代表。"

@[legal_source] def art28p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 28, "3"⟩
  quotation := "成员代表的任期为五年，可以连选连任。"

@[legal_source] def art28p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 28, "4"⟩
  quotation := "成员代表大会按照农村集体经济组织章程规定行使本法第二十六条第一款规定的成员大会部分职权，但是第一项、第三项、第八项、第十项、第十二项规定的职权除外。"

@[legal_source] def art28p5 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 28, "5"⟩
  quotation := "成员代表大会实行一人一票的表决方式。成员代表大会作出决定，应当经全体成员代表三分之二以上同意。"

/-- 代表人数“多于二十人”：二十人不满足，二十一人满足。 -/
@[legal_model] def representativeCountStatus (count : Nat) : FactStatus :=
  .ofBool (decide (20 < count))

@[legal_model] def representativeCountModel : LegalModel (Nat → FactStatus) :=
  ⟨{ source := art28p2
     methods := [.literal]
     conclusion := "成员代表人数应当多于二十人；二十人处于门槛之外，二十一人满足。"
     scopeNote := "只核人数下限，不判断代表是否依法选举产生，也不判断妇女代表是否达到“适当数量”。"
     externalFacts := ["实际代表人数及代表资格。"] },
   representativeCountStatus⟩

/-- 防误报；不作为缺陷入库；待法学复核。二十人不满足，二十一人满足。 -/
theorem representativeCountStatus_iff (count : Nat) :
    representativeCountStatus count = .established ↔ 20 < count := by
  unfold representativeCountStatus
  rw [ofBool_eq_established_iff]
  simp [decide_eq_true_eq]

/-- 防误报；不作为缺陷入库；待法学复核。代表人数下限的端点。 -/
theorem representativeCount_boundary :
    representativeCountStatus 20 = .negated ∧
    representativeCountStatus 21 = .established := by
  decide

/-- 每一名代表所对应的户数是否落在“五户至十五户”的法定默认区间。列表的每个
元素是一名代表对应的户数；空列表视为没有代表，不满足。“一般”是否允许章程
另定例外，属于待法学复核事项，本模型只核默认区间。 -/
@[legal_model] def apportionmentValid (householdsPerRepresentative : List Nat) : FactStatus :=
  if householdsPerRepresentative.isEmpty then .negated
  else
    .ofBool (householdsPerRepresentative.all (fun n => decide (5 ≤ n ∧ n ≤ 15)))

@[legal_model] def apportionmentModel : LegalModel (List Nat → FactStatus) :=
  ⟨{ source := art28p2
     methods := [.literal]
     conclusion := "每名成员代表一般对应五户至十五户；每一名代表对应的户数均在该区间内时，符合本款默认规则。"
     scopeNote := "只核每名代表对应的户数区间，不判断代表总数、妇女代表比例、选举程序或者“一般”允许的章程例外。"
     assumptions := ["列表元素是一名代表对应的户数；空列表表示没有代表。"]
     externalFacts := ["每名代表实际对应的户数及选举单位划分。"] },
   apportionmentValid⟩

/-- 防误报；不作为缺陷入库；待法学复核。列表非空且每个元素均在五至十五户
之间时满足；空列表、四户或者十六户均不满足。 -/
theorem apportionmentValid_iff (counts : List Nat) :
    apportionmentValid counts = .established ↔
      counts ≠ [] ∧ ∀ n ∈ counts, 5 ≤ n ∧ n ≤ 15 := by
  cases counts with
  | nil => simp [apportionmentValid]
  | cons x xs =>
    simp [apportionmentValid, List.all_eq_true, decide_eq_true_eq, Bool.and_eq_true]

/-- 防误报；不作为缺陷入库；待法学复核。合成边界：五户、十五户满足，四户、
十六户、空列表不满足，多人均在区间内满足。 -/
theorem apportionment_boundary :
    apportionmentValid [5] = .established ∧
    apportionmentValid [15] = .established ∧
    apportionmentValid [4] = .negated ∧
    apportionmentValid [16] = .negated ∧
    apportionmentValid [] = .negated ∧
    apportionmentValid [5, 15] = .established := by
  decide

/-- 成员代表任期五年。 -/
@[legal_model] def representativeTermYears : Nat := 5

@[legal_model] def representativeTermModel : LegalModel Nat :=
  ⟨{ source := art28p3
     methods := [.literal]
     conclusion := "成员代表每届任期五年，可以连选连任；本模型只固定任期年数，不限制连任届数。"
     scopeNote := "不判断任期起止日、补选或者提前终止。"
     assumptions := ["一年按十二个日历月计，具体起止日由选举程序核定。"] },
   representativeTermYears⟩

/-- 防误报；不作为缺陷入库；待法学复核。成员代表任期为五年。 -/
theorem representativeTermYears_eq : representativeTermYears = 5 := rfl

/-- 第28条第4款保留给成员大会、不得由成员代表大会行使的职权：第（一）、
（三）、（八）、（十）、（十二）项。第（四）项罢免理事会成员不在保留之列，
但成员代表大会能否实际行使仍取决于章程。 -/
@[legal_model] def reservedToMembersAssembly (p : AssemblyPower) : Bool :=
  p == .amendCharter || p == .confirmMembership || p == .decideLandContractAndShares ||
    p == .decideLandCompensation || p == .decideMergerDivision

@[legal_model] def reservedPowerModel : LegalModel (AssemblyPower → Bool) :=
  ⟨{ source := art28p4
     methods := [.literal, .systematic]
     conclusion := "第（一）、（三）、（八）、（十）、（十二）项职权保留给成员大会；其余各项可以由成员代表大会按照章程规定行使。"
     scopeNote := "只登记法定保留范围，不判断章程是否已经将某一非保留职权授予成员代表大会。"
     externalFacts := ["章程对成员代表大会职权的具体规定。"] },
   reservedToMembersAssembly⟩

/-- 防误报；不作为缺陷入库；待法学复核。保留范围恰好是第（一）、（三）、
（八）、（十）、（十二）项。 -/
theorem reservedToMembersAssembly_iff (p : AssemblyPower) :
    reservedToMembersAssembly p = true ↔
      p = .amendCharter ∨ p = .confirmMembership ∨
      p = .decideLandContractAndShares ∨ p = .decideLandCompensation ∨
      p = .decideMergerDivision := by
  cases p <;> decide

/-- 成员代表大会对某一项职权的法定可能性：保留项一律否定；非保留项取决于
章程，故不直接肯定，保留为未定。 -/
@[legal_model] def representativeCompetence (p : AssemblyPower) : FactStatus :=
  if reservedToMembersAssembly p then .negated else .undetermined

@[legal_model] def representativeCompetenceModel : LegalModel (AssemblyPower → FactStatus) :=
  ⟨{ source := art28p4
     methods := [.literal, .systematic]
     conclusion := "保留项不得由成员代表大会行使；非保留项须有章程规定才能行使，本条本身不直接授予。"
     scopeNote := "不判断章程是否已经作出授权，也不判断成员代表大会的会议是否有效召集。"
     externalFacts := ["章程对成员代表大会职权的具体规定。"] },
   representativeCompetence⟩

/-- 防误报；不作为缺陷入库；待法学复核。保留项被否定。 -/
theorem representativeCompetence_reserved (p : AssemblyPower)
    (h : reservedToMembersAssembly p = true) :
    representativeCompetence p = .negated := by
  unfold representativeCompetence
  simp [h]

/-- 防误报；不作为缺陷入库；待法学复核。非保留项不因本条直接成立，保留为
未定，须另行核对章程。 -/
theorem representativeCompetence_open (p : AssemblyPower)
    (h : reservedToMembersAssembly p = false) :
    representativeCompetence p = .undetermined := by
  unfold representativeCompetence
  simp [h]

/-- 防误报；不作为缺陷入库；待法学复核。第（四）项罢免理事会成员不在保留
范围；但第28条不直接授予成员代表大会，仍需章程规定。 -/
theorem representativeCompetence_boundary :
    representativeCompetence .amendCharter = .negated ∧
    representativeCompetence .confirmMembership = .negated ∧
    representativeCompetence .decideLandContractAndShares = .negated ∧
    representativeCompetence .decideLandCompensation = .negated ∧
    representativeCompetence .decideMergerDivision = .negated ∧
    representativeCompetence .electOrRecallOfficers = .undetermined := by
  decide

/-- 第28条第5款与第27条第3款共用同一三分之二门槛计算，但基数改为全体成员
代表。 -/
@[legal_model] def representativeDecisionModel : LegalModel (Nat → Nat → FactStatus) :=
  ⟨{ source := art28p5
     methods := [.literal, .systematic]
     conclusion := "成员代表大会决定须经全体成员代表三分之二以上同意，表决基数为全体代表，而不是出席代表。"
     scopeNote := "只核计票门槛，不判断会议召集、通知、代表资格或者章程授权范围。"
     assumptions := ["`total` 为全体成员代表数；`yes` 为有效赞成票数。"]
     externalFacts := ["全体代表数、有效赞成票数及会议实际召开情况。"] },
   decisionPasses⟩

/-- 防误报；不作为缺陷入库；待法学复核。第28条第5款与第27条第3款共用同一
三分之二门槛；本定理把成员代表大会的表决门槛绑定到第28条第5款，基数为全体
成员代表。 -/
theorem representativeDecisionModel_iff (total yes : Nat) :
    representativeDecisionModel.expected total yes = .established ↔
      yes ≤ total ∧ 2 * total ≤ 3 * yes :=
  decisionPasses_iff total yes

/-! ## 第29条：理事会组成、任期与法定代表人 -/

@[legal_source] def art29p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 29, "1"⟩
  quotation := "农村集体经济组织设理事会，一般由三至七名单数成员组成。理事会设理事长一名，可以设副理事长。理事长、副理事长、理事的产生办法由农村集体经济组织章程规定。理事会成员之间应当实行近亲属回避。理事会成员的任期为五年，可以连选连任。"

@[legal_source] def art29p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 29, "2"⟩
  quotation := "理事长是农村集体经济组织的法定代表人。"

/-- 理事会人数是否落在“三至七名单数”：三、五、七满足；二、四、六、八不满足。
“一般”是否允许章程另定例外，本模型不判断。 -/
@[legal_model] def councilSizeValid (count : Nat) : Bool :=
  decide (3 ≤ count ∧ count ≤ 7 ∧ count % 2 = 1)

@[legal_model] def councilSizeModel : LegalModel (Nat → Bool) :=
  ⟨{ source := art29p1
     methods := [.literal]
     conclusion := "理事会一般由三至七名单数成员组成；三、五、七满足，偶数人数不满足。"
     scopeNote := "只核人数与单数，不判断“一般”是否允许章程另定例外，也不判断成员产生程序。"
     externalFacts := ["理事会实际人数及章程对组成的特别规定。"] },
   councilSizeValid⟩

/-- 防误报；不作为缺陷入库；待法学复核。理事会人数满足三至七且为单数。 -/
theorem councilSizeValid_iff (count : Nat) :
    councilSizeValid count = true ↔ 3 ≤ count ∧ count ≤ 7 ∧ count % 2 = 1 := by
  unfold councilSizeValid
  simp

/-- 防误报；不作为缺陷入库；待法学复核。三、五、七满足；二、四、六、八不满足。 -/
theorem councilSize_boundary :
    councilSizeValid 3 = true ∧
    councilSizeValid 5 = true ∧
    councilSizeValid 7 = true ∧
    councilSizeValid 2 = false ∧
    councilSizeValid 4 = false ∧
    councilSizeValid 6 = false ∧
    councilSizeValid 8 = false := by
  decide

/-- 理事会成员任期五年。 -/
@[legal_model] def councilTermYears : Nat := 5

@[legal_model] def councilTermModel : LegalModel Nat :=
  ⟨{ source := art29p1
     methods := [.literal]
     conclusion := "理事会成员每届任期五年，可以连选连任；本模型只固定任期年数，不限制连任届数。"
     scopeNote := "不判断任期起止日、补选或者提前终止。"
     assumptions := ["一年按十二个日历月计，具体起止日由选举程序核定。"] },
   councilTermYears⟩

/-- 防误报；不作为缺陷入库；待法学复核。理事会成员任期为五年。 -/
theorem councilTermYears_eq : councilTermYears = 5 := rfl

/-- 理事会中的角色：理事长、副理事长、理事。 -/
@[legal_model, legal_non_action] inductive CouncilRole where
  | chair
  | viceChair
  | member
  deriving DecidableEq, Repr

@[legal_model] def councilRoles : LegalModel (List CouncilRole) :=
  ⟨{ source := art29p1
     methods := [.literal]
     conclusion := "理事会设理事长一名，可以设副理事长；理事长、副理事长、理事均由章程规定产生办法。"
     scopeNote := "只登记角色类别，不判断具体人员、人数或者产生程序。"
     externalFacts := ["章程规定的产生办法及实际任职情况。"] },
   [.chair, .viceChair, .member]⟩

@[legal_model] def councilRolesMapping : LegalModel.EnumerationMapping councilRoles :=
  { entries := [("理事长", [.chair]), ("副理事长", [.viceChair]), ("理事", [.member])] }

/-- 理事长是农村集体经济组织的法定代表人；副理事长和理事不是本款所指的
法定代表人。 -/
@[legal_model] def isLegalRepresentative (role : CouncilRole) : Bool :=
  role == .chair

@[legal_model] def legalRepresentativeModel : LegalModel (CouncilRole → Bool) :=
  ⟨{ source := art29p2
     methods := [.literal]
     conclusion := "只有理事长是农村集体经济组织的法定代表人；副理事长、理事不因本款成为法定代表人。"
     scopeNote := "不判断章程是否另设法定代表人、实际任职或者登记状态。"
     externalFacts := ["实际任职及登记情况。"] },
   isLegalRepresentative⟩

/-- 防误报；不作为缺陷入库；待法学复核。理事长是法定代表人，副理事长和理事
不是。 -/
theorem isLegalRepresentative_iff (role : CouncilRole) :
    isLegalRepresentative role = true ↔ role = .chair := by
  cases role <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。角色边界：理事长、副理事长、理事。 -/
theorem legalRepresentative_boundary :
    isLegalRepresentative .chair = true ∧
    isLegalRepresentative .viceChair = false ∧
    isLegalRepresentative .member = false := by
  decide

/-! ## 第30条第1款第（一）项：理事会召集、主持、报告工作 -/

@[legal_source] def art30p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 30, "1"⟩
  quotation := "理事会对成员大会、成员代表大会负责，行使下列职权： （一）召集、主持成员大会、成员代表大会，并向其报告工作； （二）执行成员大会、成员代表大会的决定； （三）起草农村集体经济组织章程修改草案； （四）起草集体经济发展规划、业务经营计划、内部管理制度等； （五）起草农村土地承包、宅基地使用、集体经营性财产收益权份额量化，以及集体经营性建设用地使用、出让或者出租等方案； （六）起草投资方案； （七）起草年度财务预决算、收益分配方案等； （八）提出聘任、解聘主要经营管理人员及决定其报酬的建议； （九）依照法律法规和农村集体经济组织章程管理集体财产和财务，保障集体财产安全； （十）代表农村集体经济组织签订承包、出租、入股等合同，监督、督促承包方、承租方、被投资方等履行合同； （十一）接受、处理有关质询、建议并作出答复； （十二）农村集体经济组织章程规定的其他职权。"

/-- 理事会第30条第1款第（一）项的三项职责履行情况：召集、主持、报告工作。 -/
@[legal_model] structure CouncilDutyPerformance where
  convenes : FactStatus
  presides : FactStatus
  reports : FactStatus

/-- 三项职责中任何一项未履行，即构成本项职责违反；全部履行则不构成；事实
不明时保留未定。 -/
@[legal_model] def councilDutyBreach (d : CouncilDutyPerformance) : FactStatus :=
  d.convenes.not.or (d.presides.not.or d.reports.not)

@[legal_model] def councilDutyModel : LegalModel (CouncilDutyPerformance → FactStatus) :=
  ⟨{ source := art30p1
     methods := [.literal, .systematic]
     conclusion := "理事会对成员大会、成员代表大会负责，召集、主持并向其报告工作；三项中任何一项未履行，即不符合本项。"
     scopeNote := "只核第（一）项的三项职责，不判断第30条其余各项，也不判断未履行时是否有替代召集或者强制履行机制。"
     assumptions := ["三项职责按强 Kleene 逻辑处理；一项确定未履行即整体确定违反，全部履行则整体不违反。"]
     externalFacts := ["理事会是否召集、主持并报告工作。"] },
   councilDutyBreach⟩

/-- 防误报；不作为缺陷入库；待法学复核。召集、主持、报告三项中任一未履行
即构成职责违反。 -/
theorem councilDutyBreach_iff (d : CouncilDutyPerformance) :
    councilDutyBreach d = .established ↔
      d.convenes = .negated ∨ d.presides = .negated ∨ d.reports = .negated := by
  rcases d with ⟨a, b, c⟩
  unfold councilDutyBreach
  cases a <;> cases b <;> cases c <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。合成边界：未召集即违反；三项均履行
不违反；召集事实不明且其余履行时保留未定。 -/
theorem councilDuty_boundary :
    councilDutyBreach ⟨.negated, .established, .established⟩ = .established ∧
    councilDutyBreach ⟨.established, .established, .established⟩ = .negated ∧
    councilDutyBreach ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 第31条：理事会会议出席与表决 -/

@[legal_source] def art31p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 31, "1"⟩
  quotation := "理事会会议应当有三分之二以上的理事会成员出席。"

@[legal_source] def art31p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 31, "2"⟩
  quotation := "理事会实行一人一票的表决方式。理事会作出决定，应当经全体理事的过半数同意。"

/-- 理事会会议达到三分之二以上出席所需的最少人数（向上取整）。 -/
@[legal_model] def councilQuorumRequired (size : Nat) : Nat :=
  (2 * size + 2) / 3

@[legal_model] def councilQuorumModel : LegalModel (Nat → Nat) :=
  ⟨{ source := art31p1
     methods := [.literal]
     conclusion := "理事会会议须有三分之二以上理事会成员出席；五人理事会需四人，三人理事会需二人，七人理事会需五人。"
     scopeNote := "只给出门槛人数，不判断出席人员资格或者会议召集程序。"
     assumptions := ["人数按向上取整计算，端点计入。"] },
   councilQuorumRequired⟩

/-- 防误报；不作为缺陷入库；待法学复核。最少出席人数与三分之二交叉相乘
门槛等价。 -/
theorem councilQuorumRequired_le_iff (size present : Nat) :
    councilQuorumRequired size ≤ present ↔ 2 * size ≤ 3 * present := by
  unfold councilQuorumRequired
  rw [Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 3)]
  omega

/-- 理事会决定须经全体理事过半数同意所需的最少赞成人数。 -/
@[legal_model] def councilMajorityRequired (size : Nat) : Nat :=
  size / 2 + 1

@[legal_model] def councilMajorityModel : LegalModel (Nat → Nat) :=
  ⟨{ source := art31p2
     methods := [.literal]
     conclusion := "理事会决定须经全体理事过半数同意；五人理事会需三票，三人理事会需二票，七人理事会需四票。"
     scopeNote := "只给出门槛人数，不判断表决程序或者回避事项。"
     assumptions := ["过半数不含半数，故五人理事会三票、三人理事会二票。"] },
   councilMajorityRequired⟩

/-- 防误报；不作为缺陷入库；待法学复核。最少赞成人数与全体理事过半数等价。 -/
theorem councilMajorityRequired_le_iff (size yes : Nat) :
    councilMajorityRequired size ≤ yes ↔ 2 * yes > size := by
  unfold councilMajorityRequired
  omega

/-- 防误报；不作为缺陷入库；待法学复核。门槛端点：五人理事会出席四人、
赞成三人；三人理事会出席二人、赞成二人；七人理事会出席五人、赞成四人。 -/
theorem councilThreshold_endpoint :
    councilQuorumRequired 3 = 2 ∧
    councilQuorumRequired 5 = 4 ∧
    councilQuorumRequired 7 = 5 ∧
    councilMajorityRequired 3 = 2 ∧
    councilMajorityRequired 5 = 3 ∧
    councilMajorityRequired 7 = 4 := by
  decide

/-- 理事会会议决定是否成立。`size` 为理事会成员数，`present` 为出席人数，
`yes` 为赞成票数。理事会人数不属于三至七名单数时，本模型不判断其决定效力，
保留未定；出席或赞成票数超过成员数时视为资料不一致，保留未定。 -/
@[legal_model] def councilMeetingPasses (size present yes : Nat) : FactStatus :=
  if councilSizeValid size then
    if present ≤ size then
      if 2 * size ≤ 3 * present then
        if yes ≤ size then .ofBool (decide (2 * yes > size)) else .undetermined
      else .negated
    else .undetermined
  else .undetermined

@[legal_model] def councilMeetingModel : LegalModel (Nat → Nat → Nat → FactStatus) :=
  ⟨{ source := art31p1
     methods := [.literal, .systematic]
     supporting := [⟨art31p2, .relatedProvision, "一人一票及全体理事过半数同意的表决门槛。"⟩]
     conclusion := "理事会会议须有三分之二以上成员出席，决定须经全体理事过半数同意；出席不足时决定不成立。"
     scopeNote := "只核出席与赞成票门槛，不判断会议召集、议事方式、回避或者章程另有更严格规定。"
     assumptions := ["理事会人数须先符合第29条三至七名单数；人数不合规时，本模型不判断决定效力，保留未定。",
                     "出席或赞成票超过理事会成员数时视为资料不一致，保留未定。"]
     externalFacts := ["理事会成员数、实际出席人数、有效赞成票数及会议程序。"] },
   councilMeetingPasses⟩

/-- 防误报；不作为缺陷入库；待法学复核。理事会人数合规时，决定成立当且仅当
出席不超过成员数、达到三分之二、赞成不超过成员数且超过全体理事半数。 -/
theorem councilMeetingPasses_iff (size present yes : Nat)
    (hsize : councilSizeValid size = true) :
    councilMeetingPasses size present yes = .established ↔
      present ≤ size ∧ 2 * size ≤ 3 * present ∧
      yes ≤ size ∧ 2 * yes > size := by
  unfold councilMeetingPasses
  simp only [hsize, ite_true]
  by_cases hp : present ≤ size
  · simp only [hp, ite_true]
    by_cases hq : 2 * size ≤ 3 * present
    · simp only [hq, ite_true]
      by_cases hy : yes ≤ size
      · simp only [hy, ite_true]
        rw [ofBool_eq_established_iff]
        simp [decide_eq_true_eq]
      · simp [hy]
    · simp [hq]
  · simp [hp]

/-- 防误报；不作为缺陷入库；待法学复核。合成边界：五人理事会出席四人、赞成
三人成立；出席三人或者赞成二票不成立；人数不合规时保留未定。 -/
theorem councilMeeting_boundary :
    councilMeetingPasses 5 4 3 = .established ∧
    councilMeetingPasses 5 3 3 = .negated ∧
    councilMeetingPasses 5 4 2 = .negated ∧
    councilMeetingPasses 4 4 4 = .undetermined := by
  decide

/-! ## 第57条第2款：撤销权的一年与五年期间 -/

@[legal_source] def art57p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 57, "2"⟩
  quotation := "受侵害的农村集体经济组织成员自知道或者应当知道撤销事由之日起一年内或者自该决定作出之日起五年内未行使撤销权的，撤销权消灭。"

/-- 撤销权行使期间的事实记录。三个字段均以“月”为单位：`decisionMonth` 为决定
作出之月，`knownMonth` 为知道或者应当知道撤销事由之月，`filedMonth` 为实际
行使撤销权之月。月按日历月计，具体日由外部核定。 -/
@[legal_model] structure RevocationClock where
  decisionMonth : Nat
  knownMonth : Nat
  filedMonth : Nat

/-- 撤销权是否仍在期间内：必须同时未超过“知道之日起一年”和“决定作出之日起
五年”两个期间。前者先届满时撤销权消灭；后者作为最长期间，即使知道较晚，
超过五年仍消灭。时间顺序不合理时保留未定。 -/
@[legal_model] def revocationTimely (c : RevocationClock) : FactStatus :=
  if c.decisionMonth ≤ c.knownMonth ∧ c.knownMonth ≤ c.filedMonth then
    .ofBool (decide (c.filedMonth ≤ c.knownMonth + 12 ∧
      c.filedMonth ≤ c.decisionMonth + 60))
  else .undetermined

@[legal_model] def revocationModel : LegalModel (RevocationClock → FactStatus) :=
  ⟨{ source := art57p2
     methods := [.literal, .systematic]
     conclusion := "撤销权须自知道或者应当知道撤销事由之日起一年内行使，且自决定作出之日起不超过五年；任一期间届满未行使，撤销权消灭。"
     scopeNote := "只核期间界限，不判断起诉、受理、撤诉或者善意相对人保护；第57条第1款的实体侵害要件另核。"
     assumptions := ["一年按十二个日历月计，五年按六十个日历月计；最后一日计入期间。",
                     "决定作出之月不晚于知道之月、知道之月不晚于行使之月；否则视为事实顺序不一致，保留未定。"]
     externalFacts := ["决定作出、知道或者应当知道撤销事由、实际行使撤销权的日期。"] },
   revocationTimely⟩

/-- 防误报；不作为缺陷入库；待法学复核。时间顺序合理时，撤销权在期间内当且
仅当同时未超过一年和五年两个期间。 -/
theorem revocationTimely_iff (c : RevocationClock)
    (h1 : c.decisionMonth ≤ c.knownMonth)
    (h2 : c.knownMonth ≤ c.filedMonth) :
    revocationTimely c = .established ↔
      c.filedMonth ≤ c.knownMonth + 12 ∧
      c.filedMonth ≤ c.decisionMonth + 60 := by
  unfold revocationTimely
  simp [h1, h2, decide_eq_true_eq, Bool.and_eq_true]

/-- 防误报；不作为缺陷入库；待法学复核。合成边界：知道后第十二个月仍可行使，
第十三个月消灭；知道较晚但已超过决定后五年的，仍因五年期间消灭；时间顺序
不合理时保留未定。 -/
theorem revocation_boundary :
    revocationTimely ⟨0, 0, 12⟩ = .established ∧
    revocationTimely ⟨0, 0, 13⟩ = .negated ∧
    revocationTimely ⟨0, 50, 60⟩ = .established ∧
    revocationTimely ⟨0, 50, 61⟩ = .negated ∧
    revocationTimely ⟨10, 5, 5⟩ = .undetermined := by
  decide

/-! ## 第61条：责令改正的字面适用范围 -/

@[legal_source] def art61 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 61, "1"⟩
  quotation := "农村集体经济组织章程或者农村集体经济组织成员大会、成员代表大会所作的决定违反本法或者其他法律法规规定的，由乡镇人民政府、街道办事处或者县级人民政府农业农村主管部门责令限期改正。"

/-- 第61条字面列举的可责令改正对象：章程、成员大会决定、成员代表大会决定。
理事会决定不在本款字面范围内；该构造子只用于范围对照。 -/
@[legal_model, legal_non_action] inductive CorrectableInstrument where
  | charter
  | membersAssemblyDecision
  | representativesDecision
  | councilDecision
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第61条只列举章程、成员大会和成员代表大会的决定，理事会决定不在字面范围，仅用于对照"]
  CorrectableInstrument.councilDecision

@[legal_model] def correctableInstruments : LegalModel (List CorrectableInstrument) :=
  ⟨{ source := art61
     methods := [.literal]
     conclusion := "第61条字面列举章程、成员大会决定和成员代表大会决定三类对象。"
     scopeNote := "只登记字面对象范围，不判断理事会决定是否可以通过其他规范或者解释获得救济。"
     externalFacts := ["被审查对象究竟是章程、成员大会决定、成员代表大会决定还是理事会决定。"] },
   [.charter, .membersAssemblyDecision, .representativesDecision]⟩

@[legal_model] def correctableInstrumentsMapping :
    LegalModel.EnumerationMapping correctableInstruments :=
  { entries := [("章程", [.charter]),
                ("成员大会", [.membersAssemblyDecision]),
                ("成员代表大会", [.representativesDecision])] }

/-- 第61条字面是否覆盖某一类对象。理事会决定不覆盖。 -/
@[legal_model] def art61Reaches (instrument : CorrectableInstrument) : Bool :=
  match instrument with
  | .charter => true
  | .membersAssemblyDecision => true
  | .representativesDecision => true
  | .councilDecision => false

@[legal_model] def art61ReachesModel : LegalModel (CorrectableInstrument → Bool) :=
  ⟨{ source := art61
     methods := [.literal]
     conclusion := "章程、成员大会决定和成员代表大会决定属于第61条字面对象；理事会决定不属于。"
     scopeNote := "只作字面范围判断，不判断理事会拒绝召集是否构成其他可诉行为，也不判断上级机关能否依据其他规范责令召集。"
     externalFacts := ["被审查对象的性质。"] },
   art61Reaches⟩

/-- 防误报；不作为缺陷入库；待法学复核。第61条字面不覆盖理事会决定。 -/
theorem art61Reaches_councilDecision :
    art61Reaches .councilDecision = false := rfl

/-- 第61条责令改正的触发：只有落入字面对象范围且该对象违法时，才触发责令
限期改正；范围外对象一律不触发本款。 -/
@[legal_model] def art61Order (instrument : CorrectableInstrument) (illegal : FactStatus) :
    FactStatus :=
  if art61Reaches instrument then illegal else .negated

@[legal_model] def art61OrderModel : LegalModel (CorrectableInstrument → FactStatus → FactStatus) :=
  ⟨{ source := art61
     methods := [.literal, .systematic]
     conclusion := "章程、成员大会决定或者成员代表大会决定违法时，由乡镇人民政府、街道办事处或者县级人民政府农业农村主管部门责令限期改正；理事会决定不落入本款字面对象。"
     scopeNote := "只核本款字面触发条件，不判断违法性认定、责令主体管辖或者不履行责令的后果。"
     assumptions := ["`illegal` 表示有权机关已经认定该对象违反本法或者其他法律法规。"]
     externalFacts := ["对象性质、违法性认定及责令主体。"] },
   art61Order⟩

/-- 防误报；不作为缺陷入库；待法学复核。理事会决定即使被认定违法，也不因
第61条字面触发责令改正。 -/
theorem art61Order_councilDecision (illegal : FactStatus) :
    art61Order .councilDecision illegal = .negated := by
  unfold art61Order
  simp [art61Reaches_councilDecision]

/-- 防误报；不作为缺陷入库；待法学复核。合成边界：章程、成员大会决定、成员
代表大会决定违法时触发；理事会决定不触发。 -/
theorem art61_boundary :
    art61Order .charter .established = .established ∧
    art61Order .membersAssemblyDecision .established = .established ∧
    art61Order .representativesDecision .established = .established ∧
    art61Order .councilDecision .established = .negated := by
  decide

/-! ## 候选解释：理事会拒绝召集时的替代路径

以下候选解释只用于并列展示同一案件上的不同结论，全部标为 `unverified`。
它们不是现行法结论，也不表示本条已经存在立法瑕疵；具体性质待法学复核。
-/

/-- 替代召集路径下的会议组织要件：通知、出席、替代召集人、合格主持人。
`convened` 表示该候选路径所称的召集主体已经实际召集。 -/
@[legal_auxiliary "候选解释共用的会议组织要件计算，不是现行法规则"]
def alternativeSession (c : RecallCase) (convened : FactStatus) : FactStatus :=
  FactStatus.all [noticeStatus c.noticeDays c.noticeDelivered,
    presenceStatus c.attendance, convened, c.authorizedPresider]

/-- 替代召集路径下的罢免决议：会议组织要件、该路径要求的额外资格、一人一票
与表决门槛。`qualified` 为 `.established` 表示该路径不另设资格门槛；成员自行
召集路径则用 `selfConvocationQualified` 表示其资格事实。 -/
@[legal_auxiliary "候选解释共用的罢免决议计算，不是现行法规则"]
def alternativeRecall (c : RecallCase) (convened qualified : FactStatus) : FactStatus :=
  FactStatus.all [alternativeSession c convened, qualified,
    c.oneVotePerMember, decisionPasses c.attendance.eligible c.yes]

/-- 成员代表大会路径：已设立成员代表大会、章程将第（四）项职权授予成员代表
大会、成员代表大会已经召开，并经全体代表三分之二以上同意。第28条第5款的
表决门槛与第27条第3款共用计算，但基数改为全体代表。 -/
@[legal_auxiliary "候选解释中的成员代表大会罢免路径计算，不是现行法规则"]
def representativeRecall (c : RecallCase) : FactStatus :=
  FactStatus.all [c.representativeAssembly, c.charterConfersRecall,
    c.representativesConvene, c.oneVotePerMember,
    decisionPasses c.representativeCount c.representativeYes]

/-- 字面解释：只有理事会召集、理事长、副理事长或者理事长指定的成员主持的
成员大会才能形成罢免决议。 -/
@[legal_auxiliary "字面解释候选，状态 unverified，不是现行法规则"]
def literalCandidate : Interpretation.Candidate RecallCase :=
  { id := "literal-art27"
    provisionId := "cn_03_024#art27"
    methods := [.literal]
    basis :=
      { kind := .statutoryText
        sourceTitle := "中华人民共和国农村集体经济组织法"
        effectiveDate := some 20250501
        scopeNote := "第27条第2款字面规则：成员大会由理事会召集，由理事长、副理事长或者理事长指定的成员主持。" }
    status := .unverified
    applies := fun _ => True
    holds := fun c => literalRecall c = .established }

/-- 候选解释：章程另定召集主体并已实际召集。第20条第3项要求章程载明机构，
第27条第2款未明文排除章程另定召集主体，但是否允许存在解释空间。 -/
@[legal_auxiliary "章程替代召集候选，状态 unverified，不是现行法规则"]
def charterCandidate : Interpretation.Candidate RecallCase :=
  { id := "charter-alternative-convener"
    provisionId := "cn_03_024#art20#art27"
    methods := [.systematic, .purposive]
    basis :=
      { kind := .statutoryText
        sourceTitle := "中华人民共和国农村集体经济组织法"
        effectiveDate := some 20250501
        scopeNote := "第20条第3项允许章程载明机构；第27条第2款只规定理事会召集，未明文允许章程另定。候选解释待核。" }
    status := .unverified
    applies := fun _ => True
    holds := fun c => alternativeRecall c c.charterConvenes .established = .established }

/-- 候选解释：监事会或者监事召集。第26条第（五）项和第30条第（一）项只写
成员大会、成员代表大会由理事会召集；监事会召集属于解释候选，不是明文。 -/
@[legal_auxiliary "监事会召集候选，状态 unverified，不是现行法规则"]
def supervisoryCandidate : Interpretation.Candidate RecallCase :=
  { id := "supervisory-board-convener"
    provisionId := "cn_03_024#art26#art30"
    methods := [.systematic, .purposive]
    basis :=
      { kind := .statutoryText
        sourceTitle := "中华人民共和国农村集体经济组织法"
        effectiveDate := some 20250501
        scopeNote := "监事会负责监督，但第27条第2款未授予其召集权；候选解释待核。" }
    status := .unverified
    applies := fun _ => True
    holds := fun c => alternativeRecall c c.supervisoryConvenes .established = .established }

/-- 候选解释：乡镇人民政府、街道办事处或者县级人民政府农业农村主管部门
责令后召集。第61条字面只覆盖章程和成员大会、成员代表大会决定，未明文规定
责令召集；候选解释待核。 -/
@[legal_auxiliary "上级责令召集候选，状态 unverified，不是现行法规则"]
def orderedCandidate : Interpretation.Candidate RecallCase :=
  { id := "government-ordered-convener"
    provisionId := "cn_03_024#art61"
    methods := [.systematic, .purposive]
    basis :=
      { kind := .statutoryText
        sourceTitle := "中华人民共和国农村集体经济组织法"
        effectiveDate := some 20250501
        scopeNote := "第61条字面未规定责令召集；能否由乡镇人民政府、街道办事处或者县级农业农村主管部门责令召集，候选解释待核。" }
    status := .unverified
    applies := fun _ => True
    holds := fun c => alternativeRecall c c.orderedConvenes .established = .established }

/-- 候选解释：成员自行召集。第26条把成员大会定为权力机构，但第27条第2款
未规定成员联名召集的数量和程序；本候选以 `selfConvocationQualified` 表示
该解释所要求的资格事实，具体门槛本身仍待法学复核。 -/
@[legal_auxiliary "成员自行召集候选，状态 unverified，不是现行法规则"]
def selfCandidate : Interpretation.Candidate RecallCase :=
  { id := "members-self-convener"
    provisionId := "cn_03_024#art26#art27"
    methods := [.purposive]
    basis :=
      { kind := .statutoryText
        sourceTitle := "中华人民共和国农村集体经济组织法"
        effectiveDate := some 20250501
        scopeNote := "第26条成员大会为权力机构；第27条第2款未规定成员自行召集的门槛。候选解释待核。" }
    status := .unverified
    applies := fun _ => True
    holds := fun c => alternativeRecall c c.membersSelfConvene c.selfConvocationQualified = .established }

/-- 候选解释：已设立成员代表大会且章程将第（四）项职权授予成员代表大会。
第28条第4款只排除第（一）、（三）、（八）、（十）、（十二）项，第（四）项
不在排除之列；但成员代表大会本身由理事会召集，可能面临同一召集问题。 -/
@[legal_auxiliary "成员代表大会罢免候选，状态 unverified，不是现行法规则"]
def representativeCandidate : Interpretation.Candidate RecallCase :=
  { id := "representative-assembly-recall"
    provisionId := "cn_03_024#art28"
    methods := [.systematic, .literal]
    basis :=
      { kind := .statutoryText
        sourceTitle := "中华人民共和国农村集体经济组织法"
        effectiveDate := some 20250501
        scopeNote := "第28条第4款未排除第（四）项；章程授权和成员代表大会实际召开仍需核定。" }
    status := .unverified
    applies := fun _ => True
    holds := fun c => representativeRecall c = .established }

/-- 六种候选解释并列。全部未完成法学复核，不能自动进入现行规则集。 -/
@[legal_auxiliary "候选解释集合，全部 unverified，不是现行法规则"]
def candidates : List (Interpretation.Candidate RecallCase) :=
  [literalCandidate, charterCandidate, supervisoryCandidate, orderedCandidate,
    selfCandidate, representativeCandidate]

/-- 防误报；不作为缺陷入库；待法学复核。六个候选解释的状态均为 `unverified`。 -/
@[legal_auxiliary "候选解释状态核验，不是法定结论"]
theorem candidates_all_unverified :
    candidates.all (fun cand => cand.status == .unverified) = true := by
  unfold candidates literalCandidate charterCandidate supervisoryCandidate
    orderedCandidate selfCandidate representativeCandidate
  rfl

/-- 防误报；不作为缺陷入库；待法学复核。未核验的候选解释不进入现行规则集，
故任何候选都不能单独构成现行法结论。 -/
@[legal_auxiliary "候选解释状态核验，不是法定结论"]
theorem no_candidate_current (cand : Interpretation.Candidate RecallCase)
    (hmem : cand ∈ candidates) : cand.isCurrent = false := by
  simp only [candidates, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

/-- 防误报；不作为缺陷入库；待法学复核。由于全部候选均未核验，任何案件都不能
由本候选集合推出唯一现行结论；这不等于法条没有规定，只表示解释尚未复核。 -/
@[legal_auxiliary "候选解释未核验状态的核验，不是法定结论"]
theorem no_verified_conclusion (day : Nat) (c : RecallCase) (P : Prop) :
    ¬ Interpretation.ConclusionAt candidates day c P := by
  rintro ⟨⟨cand, hmem, helig⟩, _⟩
  have hcurrent : cand.isCurrent = true := helig.1
  have hfalse : cand.isCurrent = false := no_candidate_current cand hmem
  rw [hfalse] at hcurrent
  cases hcurrent

/-- 同一案件上的候选分歧：理事会拒绝召集、但章程另定的召集主体已经召集，
且通知、出席、主持人、一人一票和六十人中的四十票均满足。字面解释认为罢免
决议不能成立；章程替代召集候选认为可以成立。此定理只证明解释分歧，不证明
哪一解释正确。 -/
@[legal_auxiliary "候选分歧的合成回归夹具，不是法律规则"]
def charterWitness : RecallCase where
  attendance := { eligible := 60, onsite := 40, online := 0, proxied := 0, proxiesQualify := .negated }
  noticeDays := 10
  noticeDelivered := .established
  councilConvenes := .negated
  authorizedPresider := .established
  oneVotePerMember := .established
  yes := 40
  charterConvenes := .established
  supervisoryConvenes := .negated
  orderedConvenes := .negated
  membersSelfConvene := .negated
  selfConvocationQualified := .negated
  representativeAssembly := .negated
  charterConfersRecall := .negated
  representativesConvene := .negated
  representativeCount := 0
  representativeYes := 0

/-- 防误报；不作为缺陷入库；待法学复核。字面解释与章程替代召集候选在同一
案件上给出相反结论；仅证明候选解释存在分歧。 -/
@[legal_auxiliary "候选解释分歧的合成核验，不是法定结论"]
theorem candidate_outcomes_differ :
    Interpretation.DisagreeOn (fun c => c = charterWitness)
      literalCandidate.holds charterCandidate.holds := by
  refine ⟨charterWitness, rfl, Or.inr ⟨?_, ?_⟩⟩
  · unfold charterCandidate alternativeRecall alternativeSession noticeStatus
      presenceStatus decisionPasses twoThirdsReached
    decide
  · intro h
    have hneg : literalRecall charterWitness = .negated :=
      literalRecall_requires_council charterWitness rfl
    have h' : literalRecall charterWitness = .established := h
    rw [hneg] at h'
    cases h'

/-! ## 六候选的共同适用域与压缩区分见证

三个混合见证在各候选上给出互不相同的三位布尔签名：
字面 `100`、章程 `010`、监事会 `001`、上级责令 `011`、成员自行 `101`、
成员代表大会 `110`。两位布尔签名至多有 `2²=4` 种，不足以区分六候选，
所以三个见证达到信息论下界。这里的最小性仅指所选见证集合；不主张候选
已经穷尽现实解释，也不构成对任何解释的法学支持。 -/

/-- 六候选的共同适用域。每个候选的 `applies` 均为真；每个分歧见证同时满足
这一共同适用域。 -/
@[legal_auxiliary "六候选共同适用域的合成核验，不是现行法规则"]
def candidatePairDomain (c : RecallCase) : Prop :=
  literalCandidate.applies c ∧ charterCandidate.applies c ∧
  supervisoryCandidate.applies c ∧ orderedCandidate.applies c ∧
  selfCandidate.applies c ∧ representativeCandidate.applies c

@[legal_auxiliary "同时激活字面、成员自行与成员代表大会路径的压缩合成见证，不是法律规则"]
def compactWitnessA : RecallCase :=
  { charterWitness with
    councilConvenes := .established
    charterConvenes := .negated
    membersSelfConvene := .established
    selfConvocationQualified := .established
    representativeAssembly := .established
    charterConfersRecall := .established
    representativesConvene := .established
    representativeCount := 60
    representativeYes := 40 }

@[legal_auxiliary "同时激活章程、上级责令与成员代表大会路径的压缩合成见证，不是法律规则"]
def compactWitnessB : RecallCase :=
  { charterWitness with
    orderedConvenes := .established
    representativeAssembly := .established
    charterConfersRecall := .established
    representativesConvene := .established
    representativeCount := 60
    representativeYes := 40 }

@[legal_auxiliary "同时激活监事会、上级责令与成员自行路径的压缩合成见证，不是法律规则"]
def compactWitnessC : RecallCase :=
  { charterWitness with
    charterConvenes := .negated
    supervisoryConvenes := .established
    orderedConvenes := .established
    membersSelfConvene := .established
    selfConvocationQualified := .established }

@[legal_auxiliary "候选解释共同适用域的合成核验，不是法定结论"]
private theorem candidatePairDomain_always (c : RecallCase) : candidatePairDomain c := by
  simp [candidatePairDomain, literalCandidate, charterCandidate, supervisoryCandidate,
    orderedCandidate, selfCandidate, representativeCandidate]

@[legal_auxiliary "三个见证在六候选上的布尔签名核验，不是法定结论"]
private theorem compactWitness_outcomes :
    (literalCandidate.holds compactWitnessA ∧
      ¬ charterCandidate.holds compactWitnessA ∧
      ¬ supervisoryCandidate.holds compactWitnessA ∧
      ¬ orderedCandidate.holds compactWitnessA ∧
      selfCandidate.holds compactWitnessA ∧
      representativeCandidate.holds compactWitnessA) ∧
    (¬ literalCandidate.holds compactWitnessB ∧
      charterCandidate.holds compactWitnessB ∧
      ¬ supervisoryCandidate.holds compactWitnessB ∧
      orderedCandidate.holds compactWitnessB ∧
      ¬ selfCandidate.holds compactWitnessB ∧
      representativeCandidate.holds compactWitnessB) ∧
    (¬ literalCandidate.holds compactWitnessC ∧
      ¬ charterCandidate.holds compactWitnessC ∧
      supervisoryCandidate.holds compactWitnessC ∧
      orderedCandidate.holds compactWitnessC ∧
      selfCandidate.holds compactWitnessC ∧
      ¬ representativeCandidate.holds compactWitnessC) := by
  unfold literalCandidate charterCandidate supervisoryCandidate orderedCandidate selfCandidate
    representativeCandidate compactWitnessA compactWitnessB compactWitnessC charterWitness
    literalRecall councilSession noticeStatus presenceStatus decisionPasses twoThirdsReached
    alternativeRecall alternativeSession representativeRecall
  decide

/-- 字面与监事会候选在见证 A 上结论相反（签名 `100` 对 `001`）。 -/
@[legal_auxiliary "候选解释分歧的合成核验，不是法定结论"]
theorem candidate_disagree_literal_supervisory :
    Interpretation.DisagreeOn (fun c => c = compactWitnessA ∧ candidatePairDomain c)
      literalCandidate.holds supervisoryCandidate.holds := by
  rcases compactWitness_outcomes with ⟨⟨hL, _, hS, _, _, _⟩, _, _⟩
  exact ⟨compactWitnessA, ⟨rfl, candidatePairDomain_always compactWitnessA⟩, Or.inl ⟨hL, hS⟩⟩

/-- 字面与上级责令候选在见证 C 上结论相反（签名 `100` 对 `011`）。 -/
@[legal_auxiliary "候选解释分歧的合成核验，不是法定结论"]
theorem candidate_disagree_literal_ordered :
    Interpretation.DisagreeOn (fun c => c = compactWitnessC ∧ candidatePairDomain c)
      literalCandidate.holds orderedCandidate.holds := by
  rcases compactWitness_outcomes with ⟨_, _, ⟨hL, _, _, hO, _, _⟩⟩
  exact ⟨compactWitnessC, ⟨rfl, candidatePairDomain_always compactWitnessC⟩, Or.inr ⟨hO, hL⟩⟩

/-- 字面与成员自行候选在见证 C 上结论相反（签名 `100` 对 `101`）。 -/
@[legal_auxiliary "候选解释分歧的合成核验，不是法定结论"]
theorem candidate_disagree_literal_self :
    Interpretation.DisagreeOn (fun c => c = compactWitnessC ∧ candidatePairDomain c)
      literalCandidate.holds selfCandidate.holds := by
  rcases compactWitness_outcomes with ⟨_, _, ⟨hL, _, _, _, hF, _⟩⟩
  exact ⟨compactWitnessC, ⟨rfl, candidatePairDomain_always compactWitnessC⟩, Or.inr ⟨hF, hL⟩⟩

/-- 字面与成员代表大会候选在见证 B 上结论相反（签名 `100` 对 `110`）。 -/
@[legal_auxiliary "候选解释分歧的合成核验，不是法定结论"]
theorem candidate_disagree_literal_representative :
    Interpretation.DisagreeOn (fun c => c = compactWitnessB ∧ candidatePairDomain c)
      literalCandidate.holds representativeCandidate.holds := by
  rcases compactWitness_outcomes with ⟨_, ⟨hL, _, _, _, _, hR⟩, _⟩
  exact ⟨compactWitnessB, ⟨rfl, candidatePairDomain_always compactWitnessB⟩, Or.inr ⟨hR, hL⟩⟩

/-- 章程与监事会候选在见证 B 上结论相反（签名 `010` 对 `001`）。 -/
@[legal_auxiliary "候选解释分歧的合成核验，不是法定结论"]
theorem candidate_disagree_charter_supervisory :
    Interpretation.DisagreeOn (fun c => c = compactWitnessB ∧ candidatePairDomain c)
      charterCandidate.holds supervisoryCandidate.holds := by
  rcases compactWitness_outcomes with ⟨_, ⟨_, hC, hS, _, _, _⟩, _⟩
  exact ⟨compactWitnessB, ⟨rfl, candidatePairDomain_always compactWitnessB⟩, Or.inl ⟨hC, hS⟩⟩

/-- 章程与上级责令候选在见证 C 上结论相反（签名 `010` 对 `011`）。 -/
@[legal_auxiliary "候选解释分歧的合成核验，不是法定结论"]
theorem candidate_disagree_charter_ordered :
    Interpretation.DisagreeOn (fun c => c = compactWitnessC ∧ candidatePairDomain c)
      charterCandidate.holds orderedCandidate.holds := by
  rcases compactWitness_outcomes with ⟨_, _, ⟨_, hC, _, hO, _, _⟩⟩
  exact ⟨compactWitnessC, ⟨rfl, candidatePairDomain_always compactWitnessC⟩, Or.inr ⟨hO, hC⟩⟩

/-- 章程与成员自行候选在见证 A 上结论相反（签名 `010` 对 `101`）。 -/
@[legal_auxiliary "候选解释分歧的合成核验，不是法定结论"]
theorem candidate_disagree_charter_self :
    Interpretation.DisagreeOn (fun c => c = compactWitnessA ∧ candidatePairDomain c)
      charterCandidate.holds selfCandidate.holds := by
  rcases compactWitness_outcomes with ⟨⟨_, hC, _, _, hF, _⟩, _, _⟩
  exact ⟨compactWitnessA, ⟨rfl, candidatePairDomain_always compactWitnessA⟩, Or.inr ⟨hF, hC⟩⟩

/-- 章程与成员代表大会候选在见证 A 上结论相反（签名 `010` 对 `110`）。 -/
@[legal_auxiliary "候选解释分歧的合成核验，不是法定结论"]
theorem candidate_disagree_charter_representative :
    Interpretation.DisagreeOn (fun c => c = compactWitnessA ∧ candidatePairDomain c)
      charterCandidate.holds representativeCandidate.holds := by
  rcases compactWitness_outcomes with ⟨⟨_, hC, _, _, _, hR⟩, _, _⟩
  exact ⟨compactWitnessA, ⟨rfl, candidatePairDomain_always compactWitnessA⟩, Or.inr ⟨hR, hC⟩⟩

/-- 监事会与上级责令候选在见证 B 上结论相反（签名 `001` 对 `011`）。 -/
@[legal_auxiliary "候选解释分歧的合成核验，不是法定结论"]
theorem candidate_disagree_supervisory_ordered :
    Interpretation.DisagreeOn (fun c => c = compactWitnessB ∧ candidatePairDomain c)
      supervisoryCandidate.holds orderedCandidate.holds := by
  rcases compactWitness_outcomes with ⟨_, ⟨_, _, hS, hO, _, _⟩, _⟩
  exact ⟨compactWitnessB, ⟨rfl, candidatePairDomain_always compactWitnessB⟩, Or.inr ⟨hO, hS⟩⟩

/-- 监事会与成员自行候选在见证 A 上结论相反（签名 `001` 对 `101`）。 -/
@[legal_auxiliary "候选解释分歧的合成核验，不是法定结论"]
theorem candidate_disagree_supervisory_self :
    Interpretation.DisagreeOn (fun c => c = compactWitnessA ∧ candidatePairDomain c)
      supervisoryCandidate.holds selfCandidate.holds := by
  rcases compactWitness_outcomes with ⟨⟨_, _, hS, _, hF, _⟩, _, _⟩
  exact ⟨compactWitnessA, ⟨rfl, candidatePairDomain_always compactWitnessA⟩, Or.inr ⟨hF, hS⟩⟩

/-- 监事会与成员代表大会候选在见证 C 上结论相反（签名 `001` 对 `110`）。 -/
@[legal_auxiliary "候选解释分歧的合成核验，不是法定结论"]
theorem candidate_disagree_supervisory_representative :
    Interpretation.DisagreeOn (fun c => c = compactWitnessC ∧ candidatePairDomain c)
      supervisoryCandidate.holds representativeCandidate.holds := by
  rcases compactWitness_outcomes with ⟨_, _, ⟨_, _, hS, _, _, hR⟩⟩
  exact ⟨compactWitnessC, ⟨rfl, candidatePairDomain_always compactWitnessC⟩, Or.inl ⟨hS, hR⟩⟩

/-- 上级责令与成员自行候选在见证 A 上结论相反（签名 `011` 对 `101`）。 -/
@[legal_auxiliary "候选解释分歧的合成核验，不是法定结论"]
theorem candidate_disagree_ordered_self :
    Interpretation.DisagreeOn (fun c => c = compactWitnessA ∧ candidatePairDomain c)
      orderedCandidate.holds selfCandidate.holds := by
  rcases compactWitness_outcomes with ⟨⟨_, _, _, hO, hF, _⟩, _, _⟩
  exact ⟨compactWitnessA, ⟨rfl, candidatePairDomain_always compactWitnessA⟩, Or.inr ⟨hF, hO⟩⟩

/-- 上级责令与成员代表大会候选在见证 C 上结论相反（签名 `011` 对 `110`）。 -/
@[legal_auxiliary "候选解释分歧的合成核验，不是法定结论"]
theorem candidate_disagree_ordered_representative :
    Interpretation.DisagreeOn (fun c => c = compactWitnessC ∧ candidatePairDomain c)
      orderedCandidate.holds representativeCandidate.holds := by
  rcases compactWitness_outcomes with ⟨_, _, ⟨_, _, _, hO, _, hR⟩⟩
  exact ⟨compactWitnessC, ⟨rfl, candidatePairDomain_always compactWitnessC⟩, Or.inl ⟨hO, hR⟩⟩

/-- 成员自行与成员代表大会候选在见证 C 上结论相反（签名 `101` 对 `110`）。 -/
@[legal_auxiliary "候选解释分歧的合成核验，不是法定结论"]
theorem candidate_disagree_self_representative :
    Interpretation.DisagreeOn (fun c => c = compactWitnessC ∧ candidatePairDomain c)
      selfCandidate.holds representativeCandidate.holds := by
  rcases compactWitness_outcomes with ⟨_, _, ⟨_, _, _, _, hF, hR⟩⟩
  exact ⟨compactWitnessC, ⟨rfl, candidatePairDomain_always compactWitnessC⟩, Or.inl ⟨hF, hR⟩⟩

/-- 三见证也区分原有字面与章程候选（签名 `100` 对 `010`）。
原 `candidate_outcomes_differ` 保留不变；本定理仅补足同一压缩集上的对照。 -/
@[legal_auxiliary "候选解释分歧的合成核验，不是法定结论"]
theorem candidate_disagree_literal_charter_compact :
    Interpretation.DisagreeOn (fun c => c = compactWitnessA ∧ candidatePairDomain c)
      literalCandidate.holds charterCandidate.holds := by
  rcases compactWitness_outcomes with ⟨⟨hL, hC, _, _, _, _⟩, _, _⟩
  exact ⟨compactWitnessA, ⟨rfl, candidatePairDomain_always compactWitnessA⟩, Or.inl ⟨hL, hC⟩⟩

/-- 防误报；不作为缺陷入库；待法学复核。代表机关路径的合成对照：已设立成员
代表大会、章程授予第（四）项职权、代表会议召开且六十名代表中四十票赞成时，
该候选路径成立；未设立成员代表大会或者章程未授权时，该路径不成立。 -/
@[legal_auxiliary "候选解释路径的合成回归，不是法定结论"]
theorem representativeCandidate_boundary :
    representativeRecall
        { charterWitness with
          representativeAssembly := .established
          charterConfersRecall := .established
          representativesConvene := .established
          representativeCount := 60
          representativeYes := 40 } = .established ∧
    representativeRecall
        { charterWitness with
          representativeAssembly := .negated
          charterConfersRecall := .established
          representativesConvene := .established
          representativeCount := 60
          representativeYes := 40 } = .negated := by
  unfold representativeRecall decisionPasses twoThirdsReached
  decide

/-! ## 公开摘要

本模块证明的字面规则与候选分歧均只用于形式化核验，不构成对现行法的有权解释。
核心结论是：在第27条字面规则下，理事会拒绝召集或者拒不指定主持人时，成员大会
无法形成有效的罢免决议；第28条成员代表大会路径、章程另定召集、监事会召集、
上级责令召集和成员自行召集均只是待法学复核的候选解释。第61条字面不覆盖理事会
决定，故不能直接据此责令理事会召集。上述结论均待法学复核，不作为缺陷入库。
-/

end CnLaw.Semantics.CivilCommercial.CollectiveEconomy

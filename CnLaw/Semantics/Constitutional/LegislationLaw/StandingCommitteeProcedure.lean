import CnLaw.Semantics.Constitutional.Legislation.Editions
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeWork
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.VotingThreshold

/-!
# 《中华人民共和国立法法》全国人大常委会立法程序（第29至47条）

对应 2023 年第二次修正文本（2023-03-13 修正，2023-03-15 施行，语料 `corpus/legislation_law.md`）。
本模块建模第二章第三节全部十九条：提案主体与联名人数门槛（第29至30条）、提前七日分发草案与邀请代表列席
（第31条）、三审制常态与两审/一审例外触发条件（第32至33条）、分组审议答询与专门委员会及宪法和法律委员会
统一审议（第34至38条）、论证会/听证会/公开征求意见不少于三十日与立法前评估（第39至42条）、撤回与单独表决
及全体组成人员过半数通过（第43至44条，复用 `CnLaw.VotingThreshold.strictHalf`）、搁置或暂不付表决满两年
终止或延期审议（第45条，公历年采用 `CnLaw.Kernel.TimePeriod`）、打包修法合并或分别表决（第46条）及主席令
公布（第47条）。
-/
namespace CnLaw.Semantics.Constitutional.LegislationLaw.StandingCommitteeProcedure

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.VotingThreshold
open CnLaw.Semantics.Constitutional.Legislation.Editions
open CnLaw.Semantics.OrganizationAuthority

/-! ## 第29条：委员长会议及六类国家机关向常委会提出法律案 -/

@[legal_model, legal_non_action] inductive NpcscOrganSponsor where
  | councilOfChairpersons
  | stateCouncil
  | centralMilitaryCommission
  | nationalSupervisionCommission
  | supremeCourt
  | supremeProcuratorate
  | specialCommittee
  deriving DecidableEq, Repr

@[legal_model] def npcscOrganSponsors : LegalModel (List NpcscOrganSponsor) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 29) "1"
       "委员长会议可以向常务委员会提出法律案，由常务委员会会议审议。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 29) "2"
       "国务院、中央军事委员会、国家监察委员会、最高人民法院、最高人民检察院、全国人民代表大会各专门委员会，可以向常务委员会提出法律案，由委员长会议决定列入常务委员会会议议程，或者先交有关的专门委员会审议、提出报告，再决定列入常务委员会会议议程。如果委员长会议认为法律案有重大问题需要进一步研究，可以建议提案人修改完善后再向常务委员会提出。",
       .relatedProvision, "第2款列举六类经委员长会议决定列入常委会会议议程的提案机关。"⟩]
     conclusion := "委员长会议提案直接由常委会会议审议；其余六类机关提案须由委员长会议决定列入议程，且存在重大问题时可建议修改完善后再提。"
     scopeNote := "常委会组成人员十人以上联名提案见第30条。" },
   [.councilOfChairpersons, .stateCouncil, .centralMilitaryCommission,
    .nationalSupervisionCommission, .supremeCourt, .supremeProcuratorate, .specialCommittee]⟩

@[legal_model] def npcscOrganSponsorTerms : LegalModel.EnumerationMapping npcscOrganSponsors :=
  { entries := [
      ("委员长会议", [.councilOfChairpersons]),
      ("国务院", [.stateCouncil]),
      ("中央军事委员会", [.centralMilitaryCommission]),
      ("国家监察委员会", [.nationalSupervisionCommission]),
      ("最高人民法院", [.supremeCourt]),
      ("最高人民检察院", [.supremeProcuratorate]),
      ("全国人民代表大会各专门委员会", [.specialCommittee])
    ] }

@[legal_model, legal_organization_use] def npcscOrganSponsorRefs :
    OrganizationReferences npcscOrganSponsorTerms :=
  ⟨fun
    | .councilOfChairpersons =>
        some (.organizationType CnLaw.Semantics.Constitution.CommitteeWork.chairMeetingType)
    | .stateCouncil => some (.organization stateCouncilOrgId)
    | .centralMilitaryCommission => some (.organization centralMilitaryCommissionOrgId)
    | .nationalSupervisionCommission => some (.organization nationalSupervisionCommissionOrgId)
    | .supremeCourt => some (.organization supremeCourtOrgId)
    | .supremeProcuratorate => some (.organization supremeProcuratorateOrgId)
    | .specialCommittee => none⟩

@[legal_model] def art29AgendaAdmission :
    LegalModel (NpcscOrganSponsor → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 29) "2"
       "国务院、中央军事委员会、国家监察委员会、最高人民法院、最高人民检察院、全国人民代表大会各专门委员会，可以向常务委员会提出法律案，由委员长会议决定列入常务委员会会议议程，或者先交有关的专门委员会审议、提出报告，再决定列入常务委员会会议议程。如果委员长会议认为法律案有重大问题需要进一步研究，可以建议提案人修改完善后再向常务委员会提出。"
     methods := [.literal, .systematic]
     supporting := [⟨npcscOrganSponsors.reading.source, .relatedProvision, "第1款委员长会议提案直接交常委会审议。"⟩]
     conclusion := "委员长会议提案直接进入审议；其余六类机关提案须委员长会议决定列入议程且未因重大问题被退回修改。"
     scopeNote := "先交专门委员会审议再列入的情形由委员长会议列入决定综合体现。"
     externalFacts := ["委员长会议是否决定列入议程、是否建议提案人修改完善后再提出。"] },
   fun sponsor councilListed returnedForRevision => match sponsor with
     | .councilOfChairpersons => .established
     | _ => councilListed.and returnedForRevision.not⟩

theorem art29_council_direct_others_gated (s : NpcscOrganSponsor) (listed ret : FactStatus) :
    art29AgendaAdmission.expected .councilOfChairpersons listed ret = .established ∧
    (s ≠ .councilOfChairpersons → art29AgendaAdmission.expected s listed .established = .negated) := by
  constructor
  · rfl
  · intro hne
    cases s <;> cases listed <;> simp_all [art29AgendaAdmission, FactStatus.not, FactStatus.and]

/-! ## 第30条：常委会组成人员十人以上联名提案与不列入说明义务 -/

@[legal_model] structure MemberBillInput where
  jointMemberCount : Nat
  councilDecidedInclude : FactStatus
  reportedToNpcscOrExplainedToSponsor : FactStatus
  deriving DecidableEq, Repr

/-- 第30条返回 `(联名人数达标, 程序处置合规)`：不列入议程时必须向常委会会议报告或向提案人说明。 -/
@[legal_model] def art30MemberJointBill : LegalModel (MemberBillInput → FactStatus × FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 30) "1"
       "常务委员会组成人员十人以上联名，可以向常务委员会提出法律案，由委员长会议决定是否列入常务委员会会议议程，或者先交有关的专门委员会审议、提出是否列入会议议程的意见，再决定是否列入常务委员会会议议程。不列入常务委员会会议议程的，应当向常务委员会会议报告或者向提案人说明。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 30) "2"
       "专门委员会审议的时候，可以邀请提案人列席会议，发表意见。",
       .relatedProvision, "第2款补充专门委员会审议时可邀请提案人列席。"⟩]
     conclusion := "联名提案门槛为10人以上（含10人）；决定不列入常委会会议议程时，负有向常委会会议报告或向提案人说明的强制义务。"
     scopeNote := "先交专门委员会意见属中间环节，最终不列入仍须履行报告或说明义务。"
     externalFacts := ["联名组成人员人数、委员长会议是否决定列入议程、不列入时是否报告或说明。"] },
   fun i =>
     let eligible := FactStatus.ofBool (decide (10 ≤ i.jointMemberCount))
     let disposalOk := match i.councilDecidedInclude with
       | .established => eligible
       | .negated => eligible.and i.reportedToNpcscOrExplainedToSponsor
       | .undetermined => .undetermined
     (eligible, disposalOk)⟩

theorem art30_ten_member_threshold_and_non_inclusion_duty (n : Nat) :
    ((art30MemberJointBill.expected ⟨n, .established, .negated⟩).1 = .established ↔ 10 ≤ n) ∧
    (art30MemberJointBill.expected ⟨10, .negated, .negated⟩).2 = .negated ∧
    (art30MemberJointBill.expected ⟨10, .negated, .established⟩).2 = .established := by
  refine ⟨?_, rfl, rfl⟩
  simp [art30MemberJointBill, FactStatus.ofBool]
  by_cases h : 10 ≤ n <;> simp [h]

/-! ## 第31条：会议举行七日前分发草案与邀请代表列席 -/

@[legal_model] structure Art31PreSessionFacts where
  sessionDate : Ymd
  distributionDate : Ymd
  specialCircumstance : FactStatus
  invitedRelevantNpcDeputies : FactStatus
  deriving DecidableEq, Repr

/-- 第31条：除特殊情况外应当在会议举行7日前发给组成人员，且审议时应当邀请有关全国人大代表列席。 -/
@[legal_model] def art31PreSessionCompliance : LegalModel (Art31PreSessionFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 31) "1"
       "列入常务委员会会议议程的法律案，除特殊情况外，应当在会议举行的七日前将法律草案发给常务委员会组成人员。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 31) "2"
       "常务委员会会议审议法律案时，应当邀请有关的全国人民代表大会代表列席会议。",
       .relatedProvision, "第2款设定邀请有关全国人大代表列席会议的义务。"⟩]
     conclusion := "提前7日分发草案（精确日序计算）可因特殊情况豁免，但邀请有关全国人大代表列席不受该例外豁免。"
     scopeNote := "日期无效时分发期限保留未决；含7日界日当日有效。"
     externalFacts := ["会议举行日、草案分发日、是否存在特殊情况及是否邀请有关代表列席。"] },
   fun f =>
     let timely :=
       if f.distributionDate.valid then
         match f.sessionDate.subDays? 7 with
         | some cutoff => FactStatus.ofBool (f.distributionDate.le cutoff)
         | none => .undetermined
       else .undetermined
     (timely.or f.specialCircumstance).and f.invitedRelevantNpcDeputies⟩

theorem art31_special_exception_does_not_waive_deputy_invitation (s d : Ymd) :
    art31PreSessionCompliance.expected ⟨s, d, .established, .negated⟩ = .negated := by
  simp only [art31PreSessionCompliance]
  cases (if d.valid then
    match s.subDays? 7 with
    | some cutoff => FactStatus.ofBool (d.le cutoff)
    | none => .undetermined
  else .undetermined) <;> rfl

example : art31PreSessionCompliance.expected ⟨⟨2025, 4, 20⟩, ⟨2025, 4, 13⟩, .negated, .established⟩ = .established ∧
    art31PreSessionCompliance.expected ⟨⟨2025, 4, 20⟩, ⟨2025, 4, 14⟩, .negated, .established⟩ = .negated := by decide

/-! ## 第32至33条：三审制常态与两审/一审例外 -/

/-- 第32条三审各阶段及必要时联组/全体会议要求。 -/
@[legal_model] structure ThreeReadingFacts where
  readingsCompleted : Nat
  firstReadingExplanationAndGroup : FactStatus
  secondReadingRevisionBriefingAndGroup : FactStatus
  thirdReadingResultReportAndGroup : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art32ThreeReadingDefault : LegalModel (ThreeReadingFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 32) "1"
       "列入常务委员会会议议程的法律案，一般应当经三次常务委员会会议审议后再交付表决。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 32) "2"
         "常务委员会会议第一次审议法律案，在全体会议上听取提案人的说明，由分组会议进行初步审议。",
         .relatedProvision, "第2款规定一审程序。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 32) "3"
         "常务委员会会议第二次审议法律案，在全体会议上听取宪法和法律委员会关于法律草案修改情况和主要问题的汇报，由分组会议进一步审议。",
         .relatedProvision, "第3款规定二审程序。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 32) "4"
         "常务委员会会议第三次审议法律案，在全体会议上听取宪法和法律委员会关于法律草案审议结果的报告，由分组会议对法律草案修改稿进行审议。",
         .relatedProvision, "第4款规定三审程序。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 32) "5"
         "常务委员会审议法律案时，根据需要，可以召开联组会议或者全体会议，对法律草案中的主要问题进行讨论。",
         .relatedProvision, "第5款规定根据需要可开联组或全体会议。"⟩]
     conclusion := "常态三审制须满3次常委会会议审议且依次完成一审说明初审、二审修改汇报与三审结果报告。"
     scopeNote := "符合第33条例外情形可减为两审或一审。"
     externalFacts := ["已完成常委会审议次数及各次审议法定环节完成情况。"] },
   fun f => FactStatus.all [FactStatus.ofBool (decide (3 ≤ f.readingsCompleted)),
     f.firstReadingExplanationAndGroup, f.secondReadingRevisionBriefingAndGroup,
     f.thirdReadingResultReportAndGroup]⟩

theorem art32_fewer_than_three_readings_fails_default (n : Nat) (h : n < 3) :
    art32ThreeReadingDefault.expected ⟨n, .established, .established, .established⟩ = .negated := by
  have hn : ¬ 3 ≤ n := by omega
  simp [art32ThreeReadingDefault, hn, FactStatus.ofBool, FactStatus.all, FactStatus.and]

/-- 第33条：缩减审议次数（两审/一审）的法定条件。 -/
@[legal_model] structure ExpeditedReadingFacts where
  readingsCompleted : Nat
  broadConsensus : FactStatus
  singleMatterOrPartialAmendment : FactStatus
  emergencySituation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33ExpeditedVoteAllowed : LegalModel (ExpeditedReadingFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 33) "1"
       "列入常务委员会会议议程的法律案，各方面的意见比较一致的，可以经两次常务委员会会议审议后交付表决；调整事项较为单一或者部分修改的法律案，各方面的意见比较一致，或者遇有紧急情形的，也可以经一次常务委员会会议审议即交付表决。"
     methods := [.literal]
     conclusion := "三审以上默认可达交付表决次数；两审须各方面意见比较一致；一审须（事项单一或部分修改且意见比较一致）或遇有紧急情形；零审不得交付表决。"
     scopeNote := "仅判定审议次数豁免门槛，不代替第36、44条的统一审议与表决要件。"
     externalFacts := ["审议次数、各方面意见是否比较一致、是否调整事项单一或部分修改、是否遇有紧急情形。"] },
   fun f =>
     if 3 ≤ f.readingsCompleted then .established
     else if f.readingsCompleted == 2 then f.broadConsensus
     else if f.readingsCompleted == 1 then
       (f.singleMatterOrPartialAmendment.and f.broadConsensus).or f.emergencySituation
     else .negated⟩

theorem art33_single_reading_requires_narrow_consensus_or_emergency (c s e : FactStatus) :
    art33ExpeditedVoteAllowed.expected ⟨1, c, s, e⟩ = .established ↔
      (s = .established ∧ c = .established) ∨ e = .established := by
  cases c <;> cases s <;> cases e <;> decide

/-! ## 第34至38条：分组审议答询、专门委员会审议、统一审议与分歧报告 -/

@[legal_model] structure GroupDeliberationFacts where
  sponsorAttendedAndAnswered : FactStatus
  groupRequestedBriefing : Bool
  relevantOrganBriefed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art34GroupDeliberation : LegalModel (GroupDeliberationFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 34) "1"
       "常务委员会分组会议审议法律案时，提案人应当派人听取意见，回答询问。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 34) "2"
       "常务委员会分组会议审议法律案时，根据小组的要求，有关机关、组织应当派人介绍情况。",
       .relatedProvision, "第2款规定小组要求时有关机关组织的介绍情况义务。"⟩]
     conclusion := "分组审议时提案人必须派员听取意见答询；小组提出要求时有关机关组织必须派员介绍情况。"
     scopeNote := "未提要求时不触发第2款义务。"
     externalFacts := ["提案人派员答询情况、小组是否提出介绍要求及有关机关组织是否派员。"] },
   fun f => f.sponsorAttendedAndAnswered.and
     (if f.groupRequestedBriefing then f.relevantOrganBriefed else .established)⟩

theorem art34_sponsor_attendance_mandatory (req : Bool) (b : FactStatus) :
    art34GroupDeliberation.expected ⟨.negated, req, b⟩ = .negated := by
  cases req <;> cases b <;> decide

@[legal_model] structure NpcscSpecialCommitteeFacts where
  onAgenda : FactStatus
  committeeDeliberated : FactStatus
  opinionsPrintedForNpcsc : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art35SpecialCommitteeDeliberation :
    LegalModel (NpcscSpecialCommitteeFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 35) "1"
       "列入常务委员会会议议程的法律案，由有关的专门委员会进行审议，提出审议意见，印发常务委员会会议。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 35) "2"
       "有关的专门委员会审议法律案时，可以邀请其他专门委员会的成员列席会议，发表意见。",
       .relatedProvision, "第2款规定可邀请其他专门委员会成员列席发表意见。"⟩]
     conclusion := "列入常委会会议议程的法律案须由有关专门委员会审议并印发审议意见。"
     scopeNote := "邀请其他专门委员会成员列席为裁量性程序。"
     externalFacts := ["议程状态、有关专门委员会审议及审议意见印发状态。"] },
   fun f => FactStatus.all [f.onAgenda, f.committeeDeliberated, f.opinionsPrintedForNpcsc]⟩

theorem art35_committee_opinion_required (a d p : FactStatus) :
    art35SpecialCommitteeDeliberation.expected ⟨a, d, p⟩ = .established ↔
      a = .established ∧ d = .established ∧ p = .established := by
  cases a <;> cases d <;> cases p <;> decide

@[legal_model] structure NpcscUnifiedReviewFacts where
  unifiedByConstitutionLawCommittee : FactStatus
  constitutionalityAndDissentExplained : FactStatus
  unadoptedCommitteeOpinionExists : Bool
  feedbackGivenToSpecialCommittee : FactStatus
  invitedSpecialCommitteeMembers : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36UnifiedReview : LegalModel (NpcscUnifiedReviewFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 36) "1"
       "列入常务委员会会议议程的法律案，由宪法和法律委员会根据常务委员会组成人员、有关的专门委员会的审议意见和各方面提出的意见，对法律案进行统一审议，提出修改情况的汇报或者审议结果报告和法律草案修改稿，对涉及的合宪性问题以及重要的不同意见应当在修改情况的汇报或者审议结果报告中予以说明。对有关的专门委员会的审议意见没有采纳的，应当向有关的专门委员会反馈。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 36) "2"
       "宪法和法律委员会审议法律案时，应当邀请有关的专门委员会的成员列席会议，发表意见。",
       .relatedProvision, "第2款设定邀请有关专门委员会成员列席的强制义务（“应当”）。"⟩]
     conclusion := "统一审议须说明合宪性问题与重要不同意见、强制邀请有关专门委员会成员列席，且对未采纳的专门委员会意见必须反馈。"
     scopeNote := "第2款用词为“应当邀请”，区别于第35条第2款的“可以邀请”。"
     externalFacts := ["统一审议、说明内容、是否存在未采纳意见及反馈、是否邀请有关专门委员会成员列席。"] },
   fun f =>
     let fbGate := if f.unadoptedCommitteeOpinionExists then f.feedbackGivenToSpecialCommittee else .established
     FactStatus.all [f.unifiedByConstitutionLawCommittee, f.constitutionalityAndDissentExplained,
       fbGate, f.invitedSpecialCommitteeMembers]⟩

theorem art36_unadopted_opinion_requires_feedback (u c inv : FactStatus) :
    art36UnifiedReview.expected ⟨u, c, true, .negated, inv⟩ = .negated ∧
    art36UnifiedReview.expected ⟨u, c, false, .negated, .negated⟩ = .negated := by
  cases u <;> cases c <;> cases inv <;> decide

@[legal_model] def art37CommitteePlenaryMeeting : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 37) "1"
       "专门委员会审议法律案时，应当召开全体会议审议，根据需要，可以要求有关机关、组织派有关负责人说明情况。"
     methods := [.literal]
     conclusion := "专门委员会审议法律案必须召开全体会议；要求有关机关负责人说明情况则根据需要裁量决定。"
     scopeNote := "不包含非专门委员会内部工作调研。"
     externalFacts := ["专门委员会是否召开全体会议审议该法律案。"] },
   fun plenaryHeld => plenaryHeld⟩

theorem art37_plenary_required (h : FactStatus) :
    art37CommitteePlenaryMeeting.expected h = .established ↔ h = .established := by
  cases h <;> decide

@[legal_model] def art38InterCommitteeDivergenceReport :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 38) "1"
       "专门委员会之间对法律草案的重要问题意见不一致时，应当向委员长会议报告。"
     methods := [.literal]
     conclusion := "专门委员会之间就重要问题意见不一致时，必须向委员长会议报告；无重要分歧时不触发报告义务。"
     scopeNote := "未规定委员长会议作出协调决定的时限。"
     externalFacts := ["专门委员会之间是否存在对重要问题的意见不一致、是否已向委员长会议报告。"] },
   fun majorDisagreement reportedToCouncil =>
     majorDisagreement.not.or reportedToCouncil⟩

theorem art38_disagreement_requires_report :
    art38InterCommitteeDivergenceReport.expected .established .negated = .negated ∧
    art38InterCommitteeDivergenceReport.expected .established .established = .established ∧
    art38InterCommitteeDivergenceReport.expected .negated .negated = .established := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 第39至42条：论证会、听证会、公开征求意见（不少于三十日）、意见整理与立法前评估 -/

@[legal_model] structure ConsultationDutiesFacts where
  generalOpinionsHeard : FactStatus
  specializedFeasibilityNeeded : Bool
  symposiumHeldAndReported : FactStatus
  majorDivergenceOrInterestShift : Bool
  hearingHeldAndReported : FactStatus
  draftCirculatedToStakeholders : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art39ConsultationDuties : LegalModel (ConsultationDutiesFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 39) "1"
       "列入常务委员会会议议程的法律案，宪法和法律委员会、有关的专门委员会和常务委员会工作机构应当听取各方面的意见。听取意见可以采取座谈会、论证会、听证会等多种形式。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 39) "2"
         "法律案有关问题专业性较强，需要进行可行性评价的，应当召开论证会，听取有关专家、部门和全国人民代表大会代表等方面的意见。论证情况应当向常务委员会报告。",
         .relatedProvision, "第2款设定专业可行性评价的强制论证会及报告义务。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 39) "3"
         "法律案有关问题存在重大意见分歧或者涉及利益关系重大调整，需要进行听证的，应当召开听证会，听取有关基层和群体代表、部门、人民团体、专家、全国人民代表大会代表和社会有关方面的意见。听证情况应当向常务委员会报告。",
         .relatedProvision, "第3款设定重大分歧或重大利益调整的强制听证会及报告义务。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 39) "4"
         "常务委员会工作机构应当将法律草案发送相关领域的全国人民代表大会代表、地方人民代表大会常务委员会以及有关部门、组织和专家征求意见。",
         .relatedProvision, "第4款设定定向发送草案征求意见义务。"⟩]
     conclusion := "广泛听取意见与定向发送草案为一般义务；专业可行性评价触发论证会及报告，重大分歧或重大利益调整触发听证会及报告。"
     scopeNote := "是否达到“专业性较强”“重大利益调整”门槛须由外部事实核定。"
     externalFacts := ["各方意见听取、定向发送、论证会触发条件及召开报告、听证会触发条件及召开报告。"] },
   fun f =>
     let symp := if f.specializedFeasibilityNeeded then f.symposiumHeldAndReported else .established
     let hear := if f.majorDivergenceOrInterestShift then f.hearingHeldAndReported else .established
     FactStatus.all [f.generalOpinionsHeard, symp, hear, f.draftCirculatedToStakeholders]⟩

theorem art39_hearing_mandatory_on_major_interest_shift (g s c : FactStatus) (sp : Bool) :
    art39ConsultationDuties.expected ⟨g, sp, s, true, .negated, c⟩ = .negated := by
  cases g <;> cases sp <;> cases s <;> cases c <;> decide

@[legal_model] structure PublicCommentFacts where
  councilDecidedNoPublication : FactStatus
  publishedAfterMeeting : FactStatus
  commentDays : Nat
  shorterPeriodJustified : FactStatus
  feedbackSummaryPublicized : FactStatus
  deriving DecidableEq, Repr

/-- 第40条：向社会公布征求意见一般不少于30日（经委员长会议决定不公布的除外），并通报征求意见情况。 -/
@[legal_model] def art40PublicComment : LegalModel (PublicCommentFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 40) "1"
       "列入常务委员会会议议程的法律案，应当在常务委员会会议后将法律草案及其起草、修改的说明等向社会公布，征求意见，但是经委员长会议决定不公布的除外。向社会公布征求意见的时间一般不少于三十日。征求意见的情况应当向社会通报。"
     methods := [.literal]
     conclusion := "未经委员长会议决定不公布的，应当公布草案及说明、征求意见一般不少于30日并向社会通报情况。"
     scopeNote := "法条原文明确按日（“三十日”）计期，且“一般”允许确有正当理由缩短时限。"
     externalFacts := ["委员长会议是否决定不公布、公布状态、征求意见日数、缩短理由及情况通报状态。"] },
   fun f =>
     let periodOk := (FactStatus.ofBool (decide (30 ≤ f.commentDays))).or f.shorterPeriodJustified
     let publishedPath := FactStatus.all [f.publishedAfterMeeting, periodOk, f.feedbackSummaryPublicized]
     f.councilDecidedNoPublication.or publishedPath⟩

theorem art40_thirty_day_comment_boundary (days : Nat) :
    art40PublicComment.expected ⟨.negated, .established, days, .negated, .established⟩ =
      .established ↔ 30 ≤ days := by
  simp only [art40PublicComment, FactStatus.or, FactStatus.all, FactStatus.and, FactStatus.ofBool]
  by_cases h : 30 ≤ days <;> simp [h]

@[legal_model] structure OpinionCompilationFacts where
  collectedGroupAndPublicOpinions : FactStatus
  sentToConstitutionAndSpecialCommittees : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art41OpinionCompilation : LegalModel (OpinionCompilationFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 41) "1"
       "列入常务委员会会议议程的法律案，常务委员会工作机构应当收集整理分组审议的意见和各方面提出的意见以及其他有关资料，分送宪法和法律委员会、有关的专门委员会，并根据需要，印发常务委员会会议。"
     methods := [.literal]
     conclusion := "常委会工作机构须收集整理分组审议与各方面意见并分送宪法和法律委员会及有关专门委员会；印发常委会会议按需决定。"
     scopeNote := "仅核对必经的收集整理与分送义务。"
     externalFacts := ["意见收集整理及分送状态。"] },
   fun f => f.collectedGroupAndPublicOpinions.and f.sentToConstitutionAndSpecialCommittees⟩

theorem art41_compilation_iff (c s : FactStatus) :
    art41OpinionCompilation.expected ⟨c, s⟩ = .established ↔
      c = .established ∧ s = .established := by
  cases c <;> cases s <;> decide

@[legal_model] structure PreAdoptionAssessmentFacts where
  beforeResultReport : FactStatus
  assessmentConducted : Bool
  explainedInResultReport : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art42PreAdoptionAssessment :
    LegalModel (PreAdoptionAssessmentFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 42) "1"
       "拟提请常务委员会会议审议通过的法律案，在宪法和法律委员会提出审议结果报告前，常务委员会工作机构可以对法律草案中主要制度规范的可行性、法律出台时机、法律实施的社会效果和可能出现的问题等进行评估。评估情况由宪法和法律委员会在审议结果报告中予以说明。"
     methods := [.literal]
     conclusion := "立法前评估本身为裁量性程序（“可以”），但一旦在提出审议结果报告前开展评估，宪法和法律委员会须在审议结果报告中予以说明。"
     scopeNote := "未开展评估不构成违反本条。"
     externalFacts := ["是否开展评估、是否在提出审议结果报告前完成、是否在报告中说明。"] },
   fun f =>
     if f.assessmentConducted then f.beforeResultReport.and f.explainedInResultReport
     else .established⟩

theorem art42_conducted_assessment_must_be_explained (b : FactStatus) :
    art42PreAdoptionAssessment.expected ⟨b, true, .negated⟩ = .negated ∧
    art42PreAdoptionAssessment.expected ⟨b, false, .negated⟩ = .established := by
  cases b <;> decide

/-! ## 第43至44条：撤回程序、全体组成人员过半数通过与重要条款单独表决 -/

@[legal_model] structure NpcscWithdrawalFacts where
  onAgenda : FactStatus
  beforeVoteSubmission : FactStatus
  reasonsExplained : FactStatus
  councilConsented : FactStatus
  reportedToNpcsc : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art43NpcscWithdrawal : LegalModel (NpcscWithdrawalFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 43) "1"
       "列入常务委员会会议议程的法律案，在交付表决前，提案人要求撤回的，应当说明理由，经委员长会议同意，并向常务委员会报告，对该法律案的审议即行终止。"
     methods := [.literal]
     conclusion := "列入常委会会议议程后的撤回须在交付表决前提出、说明理由、经委员长会议同意并向常委会报告。"
     scopeNote := "列入议程前撤回见第59条。"
     externalFacts := ["议程状态、是否未交付表决、说明理由、委员长会议同意及向常委会报告情况。"] },
   fun f => FactStatus.all [f.onAgenda, f.beforeVoteSubmission,
     f.reasonsExplained, f.councilConsented, f.reportedToNpcsc]⟩

theorem art43_withdrawal_requires_council_consent (o b r rep : FactStatus) :
    art43NpcscWithdrawal.expected ⟨o, b, r, .negated, rep⟩ = .negated := by
  cases o <;> cases b <;> cases r <;> cases rep <;> decide

@[legal_model] structure NpcscVoteInput where
  votingDraftByConstitutionLawCommittee : FactStatus
  submittedByCouncil : FactStatus
  deferredAfterSeparateVote : FactStatus
  yesVotes : Nat
  totalMembers : Nat
  deriving DecidableEq, Repr

/-- 第44条：由常务委员会全体组成人员的过半数通过；经单独表决后委员长会议决定暂不付表决的，不产生通过效力。 -/
@[legal_model] def art44NpcscPassage : LegalModel (NpcscVoteInput → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 44) "1"
       "法律草案修改稿经常务委员会会议审议，由宪法和法律委员会根据常务委员会组成人员的审议意见进行修改，提出法律草案表决稿，由委员长会议提请常务委员会全体会议表决，由常务委员会全体组成人员的过半数通过。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 44) "2"
         "法律草案表决稿交付常务委员会会议表决前，委员长会议根据常务委员会会议审议的情况，可以决定将个别意见分歧较大的重要条款提请常务委员会会议单独表决。",
         .relatedProvision, "第2款规定重要条款单独表决。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 44) "3"
         "单独表决的条款经常务委员会会议表决后，委员长会议根据单独表决的情况，可以决定将法律草案表决稿交付表决，也可以决定暂不付表决，交宪法和法律委员会、有关的专门委员会进一步审议。",
         .relatedProvision, "第3款规定单独表决后可决定交付表决或暂不付表决。"⟩]
     conclusion := "通过门槛为常委会全体组成人员严格过半数（`totalMembers < 2 * yesVotes`），且须未被委员长会议在单独表决后决定暂不付表决。"
     scopeNote := "复用 CnLaw.VotingThreshold.strictHalf；总人数为0或票数越界时保持未决。"
     externalFacts := ["表决稿提出与提请状态、是否暂不付表决、全体组成人员总数及赞成票数。"] },
   fun v =>
     let voteOk :=
       if v.totalMembers == 0 || v.yesVotes > v.totalMembers then .undetermined
       else FactStatus.ofBool (strictHalf.meets v.yesVotes v.totalMembers)
     FactStatus.all [v.votingDraftByConstitutionLawCommittee, v.submittedByCouncil,
       v.deferredAfterSeparateVote.not, voteOk]⟩

theorem art44_strict_majority_and_deferral (total yes : Nat) (hpos : 0 < total) (hle : yes ≤ total) :
    (art44NpcscPassage.expected ⟨.established, .established, .negated, yes, total⟩ = .established ↔
      total < 2 * yes) ∧
    art44NpcscPassage.expected ⟨.established, .established, .established, yes, total⟩ = .negated := by
  have h0 : (total == 0 || decide (total < yes)) = false := by
    simp [show total ≠ 0 by omega, show ¬ total < yes by omega]
  constructor
  · simp only [art44NpcscPassage, h0, Bool.false_eq_true, ↓reduceIte, FactStatus.not,
      FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, true_and]
    simp only [strictHalf, RatioThreshold.meets, Nat.one_mul, FactStatus.ofBool]
    by_cases h : total < 2 * yes <;> simp [h]
  · simp [art44NpcscPassage, FactStatus.not, FactStatus.all, FactStatus.and]

/-! ## 第45条：搁置审议或暂不付表决满两年终止或延期审议（公历年计算） -/

/-- 第45条：搁置满两年或暂不付表决经过两年未再列入议程时，委员长会议可决定终止审议（并向常委会报告）或必要时延期审议。 -/
@[legal_model] structure ShelvedBillInput where
  shelvedOrDeferredStart : Ymd
  checkDate : Ymd
  majorDisagreementShelved : FactStatus
  deferredNotRelisted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art45TwoYearTerminationEligible : LegalModel (ShelvedBillInput → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 45) "1"
       "列入常务委员会会议审议的法律案，因各方面对制定该法律的必要性、可行性等重大问题存在较大意见分歧搁置审议满两年的，或者因暂不付表决经过两年没有再次列入常务委员会会议议程审议的，委员长会议可以决定终止审议，并向常务委员会报告；必要时，委员长会议也可以决定延期审议。"
     methods := [.literal]
     conclusion := "自搁置或暂不付表决起算满两个公历年（`addYearsClamped? 2`，含两周年当日），且具备两类事由之一时，方触发委员长会议终止或延期审议权。"
     scopeNote := "采用公历年精确计算；日期无效或倒序返回未决。终止审议尚须向常委会报告。"
     assumptions := ["无对应日（如闰日2月29日加两年）取目标月月末（2月28日）。"]
     externalFacts := ["搁置或暂不付表决起算日、核查日及事由成立状态。"] },
   fun i =>
     let twoYearsElapsed :=
       if i.checkDate.valid && !i.checkDate.lt i.shelvedOrDeferredStart then
         match i.shelvedOrDeferredStart.addYearsClamped? 2 with
         | some cutoff => FactStatus.ofBool (cutoff.le i.checkDate)
         | none => .undetermined
       else .undetermined
     twoYearsElapsed.and (i.majorDisagreementShelved.or i.deferredNotRelisted)⟩

theorem art45_before_two_years_not_terminable (s d : Ymd) (cutoff : Ymd)
    (hadd : s.addYearsClamped? 2 = some cutoff) (hv : d.valid = true)
    (hge : d.lt s = false) (hbefore : cutoff.le d = false) (m defr : FactStatus) :
    art45TwoYearTerminationEligible.expected ⟨s, d, m, defr⟩ = .negated := by
  simp [art45TwoYearTerminationEligible, hv, hge, hadd, hbefore, FactStatus.ofBool, FactStatus.and]

example : art45TwoYearTerminationEligible.expected ⟨⟨2024, 2, 29⟩, ⟨2026, 2, 27⟩, .established, .negated⟩ = .negated ∧
    art45TwoYearTerminationEligible.expected ⟨⟨2024, 2, 29⟩, ⟨2026, 2, 28⟩, .established, .negated⟩ = .established := by decide

/-! ## 第46条：多部法律同类事项打包修改的合并表决与分别表决 -/

@[legal_model, legal_non_action] inductive BundledVoteMode where
  | jointVote
  | separateVote
  deriving DecidableEq, Repr

@[legal_model] def bundledVoteModes : LegalModel (List BundledVoteMode) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 46) "1"
       "对多部法律中涉及同类事项的个别条款进行修改，一并提出法律案的，经委员长会议决定，可以合并表决，也可以分别表决。"
     methods := [.literal]
     conclusion := "打包修改多部法律同类个别条款时，经委员长会议决定可采合并表决或分别表决两种方式。"
     scopeNote := "未经委员长会议决定不得自行选择打包表决方式。" },
   [.jointVote, .separateVote]⟩

@[legal_model] def bundledVoteModeTerms : LegalModel.EnumerationMapping bundledVoteModes :=
  { entries := [("合并表决", [.jointVote]), ("分别表决", [.separateVote])] }

@[legal_model] def art46BundledVoteAuthorized :
    LegalModel (FactStatus → FactStatus → BundledVoteMode → FactStatus) :=
  ⟨{ source := bundledVoteModes.reading.source
     methods := [.literal]
     conclusion := "须同时满足多部法律同类事项个别条款一并提案且经委员长会议决定，合并表决或分别表决方为合法。"
     scopeNote := "两种模式均须以委员长会议决定为前提。"
     externalFacts := ["是否属多部法律同类事项个别条款一并提案、是否经委员长会议决定。"] },
   fun sameKindBundled councilDecided _ => sameKindBundled.and councilDecided⟩

theorem art46_requires_council_decision (s c : FactStatus) (m : BundledVoteMode) :
    art46BundledVoteAuthorized.expected s c m = .established ↔
      s = .established ∧ c = .established := by
  cases m <;> cases s <;> cases c <;> decide

/-! ## 第47条：常委会通过的法律由国家主席签署主席令公布 -/

@[legal_model] structure NpcscPromulgationFacts where
  passedByNpcsc : FactStatus
  signedByPresidentOrder : FactStatus
  promulgated : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art47NpcscPromulgation : LegalModel (NpcscPromulgationFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 47) "1"
       "常务委员会通过的法律由国家主席签署主席令予以公布。"
     methods := [.literal]
     conclusion := "常委会通过的法律同样须经国家主席签署主席令予以公布。"
     scopeNote := "签署人当日任职核验另见 Constitutional.Legislation.Promulgation。"
     externalFacts := ["常委会通过状态、主席令签署状态及公布状态。"] },
   fun f => FactStatus.all [f.passedByNpcsc, f.signedByPresidentOrder, f.promulgated]⟩

theorem art47_promulgation_iff (p s g : FactStatus) :
    art47NpcscPromulgation.expected ⟨p, s, g⟩ = .established ↔
      p = .established ∧ s = .established ∧ g = .established := by
  cases p <;> cases s <;> cases g <;> decide

end CnLaw.Semantics.Constitutional.LegislationLaw.StandingCommitteeProcedure

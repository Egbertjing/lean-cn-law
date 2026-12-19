import CnLaw.Semantics.Constitutional.Legislation.Editions
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.VotingThreshold

/-!
# 《中华人民共和国立法法》全国人民代表大会立法程序（第17至28条）

对应 2023 年第二次修正文本（2023-03-13 修正，2023-03-15 施行，语料 `corpus/legislation_law.md`）。
本模块建模第二章第二节全部十二条：提案主体与议程决定（第17至18条）、闭会期间常委会先行审议与提前
一个月向代表分发草案（第19至20条，公历月采用 `CnLaw.Kernel.TimePeriod`）、代表团审议与专门委员会
及宪法和法律委员会统一审议（第21至23条）、常务主席召集会议（第24条）、交付表决前撤回（第25条）、
重大问题授权常委会进一步审议（第26条）、全体代表过半数表决通过（第27条，复用
`CnLaw.VotingThreshold.strictHalf`）以及国家主席签署主席令公布（第28条）。
-/
namespace CnLaw.Semantics.Constitutional.LegislationLaw.NpcProcedure

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.VotingThreshold
open CnLaw.Semantics.Constitutional.Legislation.Editions
open CnLaw.Semantics.OrganizationAuthority

/-! ## 第17条：主席团及七类国家机关向全国人大提出法律案 -/

/-- 第17条第1至2款明列的八类机构提案主体。 -/
@[legal_model, legal_non_action] inductive NpcOrganSponsor where
  | presidium
  | npcsc
  | stateCouncil
  | centralMilitaryCommission
  | nationalSupervisionCommission
  | supremeCourt
  | supremeProcuratorate
  | specialCommittee
  deriving DecidableEq, Repr

@[legal_model] def npcOrganSponsors : LegalModel (List NpcOrganSponsor) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 17) "1"
       "全国人民代表大会主席团可以向全国人民代表大会提出法律案，由全国人民代表大会会议审议。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 17) "2"
       "全国人民代表大会常务委员会、国务院、中央军事委员会、国家监察委员会、最高人民法院、最高人民检察院、全国人民代表大会各专门委员会，可以向全国人民代表大会提出法律案，由主席团决定列入会议议程。",
       .relatedProvision, "第2款列举七类经主席团决定列入会议议程的提案机关。"⟩]
     conclusion := "主席团提案直接交大会审议；常委会等七类机关提案由主席团决定列入会议议程。"
     scopeNote := "代表团及三十名以上代表联名提案另见第18条。" },
   [.presidium, .npcsc, .stateCouncil, .centralMilitaryCommission,
    .nationalSupervisionCommission, .supremeCourt, .supremeProcuratorate, .specialCommittee]⟩

@[legal_model] def npcOrganSponsorTerms : LegalModel.EnumerationMapping npcOrganSponsors :=
  { entries := [
      ("全国人民代表大会主席团", [.presidium]),
      ("全国人民代表大会常务委员会", [.npcsc]),
      ("国务院", [.stateCouncil]),
      ("中央军事委员会", [.centralMilitaryCommission]),
      ("国家监察委员会", [.nationalSupervisionCommission]),
      ("最高人民法院", [.supremeCourt]),
      ("最高人民检察院", [.supremeProcuratorate]),
      ("全国人民代表大会各专门委员会", [.specialCommittee])
    ] }

@[legal_model, legal_organization_use] def npcOrganSponsorRefs :
    OrganizationReferences npcOrganSponsorTerms :=
  ⟨fun
    | .npcsc => some (.organization npcscOrgId)
    | .stateCouncil => some (.organization stateCouncilOrgId)
    | .centralMilitaryCommission => some (.organization centralMilitaryCommissionOrgId)
    | .nationalSupervisionCommission => some (.organization nationalSupervisionCommissionOrgId)
    | .supremeCourt => some (.organization supremeCourtOrgId)
    | .supremeProcuratorate => some (.organization supremeProcuratorateOrgId)
    | .presidium | .specialCommittee => none⟩

/-- 第17条：判断机构提案是否进入大会会议议程（主席团直接交审议；其余七类须主席团决定列入）。 -/
@[legal_model] def art17AgendaAdmission :
    LegalModel (NpcOrganSponsor → FactStatus → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 17) "2"
       "全国人民代表大会常务委员会、国务院、中央军事委员会、国家监察委员会、最高人民法院、最高人民检察院、全国人民代表大会各专门委员会，可以向全国人民代表大会提出法律案，由主席团决定列入会议议程。"
     methods := [.literal, .systematic]
     supporting := [⟨npcOrganSponsors.reading.source, .relatedProvision, "第1款主席团提案直接由大会会议审议。"⟩]
     conclusion := "主席团提案无需另经主席团列入决定；其余七类机关提案进入议程取决于主席团决定列入。"
     scopeNote := "本模型仅判定列入议程的程序要件，不评价法律案实体内容。"
     externalFacts := ["主席团是否已决定将该法律案列入大会会议议程。"] },
   fun sponsor presidiumListed => match sponsor with
     | .presidium => .established
     | _ => presidiumListed⟩

theorem art17_presidium_direct_others_require_listing (s : NpcOrganSponsor) (listed : FactStatus) :
    art17AgendaAdmission.expected .presidium listed = .established ∧
    (s ≠ .presidium → art17AgendaAdmission.expected s listed = listed) := by
  constructor
  · rfl
  · intro hne
    cases s <;> simp_all [art17AgendaAdmission]

/-! ## 第18条：代表团或三十名以上代表联名提出法律案 -/

/-- 第18条代表提案核验输入。 -/
@[legal_model] structure DeputyBillInput where
  isSingleDelegation : Bool
  jointDeputyCount : Nat
  presidiumDecidedInclude : FactStatus
  referredToCommitteeFirst : Bool
  committeeOpined : FactStatus
  sponsorInvitedToCommittee : FactStatus
  deriving DecidableEq, Repr

/-- 第18条：一个代表团或30名以上代表联名具备提案资格；先交专门委员会审议时须先提出意见，再由主席团决定。 -/
@[legal_model] def art18DeputyBillEligibility : LegalModel (DeputyBillInput → FactStatus × FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 18) "1"
       "一个代表团或者三十名以上的代表联名，可以向全国人民代表大会提出法律案，由主席团决定是否列入会议议程，或者先交有关的专门委员会审议、提出是否列入会议议程的意见，再决定是否列入会议议程。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 18) "2"
       "专门委员会审议的时候，可以邀请提案人列席会议，发表意见。",
       .relatedProvision, "第2款规定专门委员会审议时可邀请提案人列席发表意见。"⟩]
     conclusion := "资格门槛为1个代表团或至少30名代表联名（含本数）；列入议程须主席团决定，如先交专门委员会须经其提出意见。"
     scopeNote := "邀请提案人列席为裁量性程序（“可以”），未邀请不必然阻断列入议程。"
     externalFacts := ["联名代表人数、是否先交专门委员会、专门委员会意见及主席团最终列入决定。"] },
   fun i =>
     let eligible := FactStatus.ofBool (i.isSingleDelegation || decide (30 ≤ i.jointDeputyCount))
     let committeeGate := if i.referredToCommitteeFirst then i.committeeOpined else .established
     (eligible, (eligible.and committeeGate).and i.presidiumDecidedInclude)⟩

theorem art18_thirty_deputy_threshold (n : Nat) (inc : FactStatus) :
    (art18DeputyBillEligibility.expected ⟨false, n, inc, false, .undetermined, .undetermined⟩).1 =
      .established ↔ 30 ≤ n := by
  simp [art18DeputyBillEligibility, FactStatus.ofBool]
  by_cases h : 30 ≤ n <;> simp [h]

/-! ## 第19条：闭会期间先向常委会提出法律案与征求代表意见 -/

/-- 第19条闭会期间先行审议与征求代表意见核验输入。 -/
@[legal_model] structure RecessPreDeliberationFacts where
  npcInRecess : FactStatus
  deliberatedByNpcscProcedure : FactStatus
  npcscDecidedSubmitToNpc : FactStatus
  explainedToPlenary : FactStatus
  consultedDeputiesAndFedBack : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19RecessSubmission : LegalModel (RecessPreDeliberationFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 19) "1"
       "向全国人民代表大会提出的法律案，在全国人民代表大会闭会期间，可以先向常务委员会提出，经常务委员会会议依照本法第二章第三节规定的有关程序审议后，决定提请全国人民代表大会审议，由常务委员会向大会全体会议作说明，或者由提案人向大会全体会议作说明。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 19) "2"
       "常务委员会依照前款规定审议法律案，应当通过多种形式征求全国人民代表大会代表的意见，并将有关情况予以反馈；专门委员会和常务委员会工作机构进行立法调研，可以邀请有关的全国人民代表大会代表参加。",
       .relatedProvision, "第2款设定征求代表意见并反馈的必经义务。"⟩]
     conclusion := "闭会期间先向常委会提出的法律案，须经常委会依第二章第三节审议、征求代表意见并反馈、决定提请大会并向大会全体会议作说明。"
     scopeNote := "立法调研邀请代表属裁量性规定（“可以”），不作为必要否决条件。"
     externalFacts := ["闭会期间状态、常委会审议及决定、大会说明、征求意见与反馈核定结果。"] },
   fun f => FactStatus.all [f.npcInRecess, f.deliberatedByNpcscProcedure,
     f.npcscDecidedSubmitToNpc, f.explainedToPlenary, f.consultedDeputiesAndFedBack]⟩

theorem art19_requires_deputy_feedback (f : RecessPreDeliberationFacts) :
    art19RecessSubmission.expected f = .established →
      f.deliberatedByNpcscProcedure = .established ∧ f.consultedDeputiesAndFedBack = .established := by
  intro h
  simp only [art19RecessSubmission, FactStatus.all_eq_established_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  exact ⟨h.2.1, h.2.2.2.2⟩

/-! ## 第20条：会议举行一个月前将法律草案发给代表（公历月计算） -/

@[legal_auxiliary "计算分发日相对公历提前界日的有符号日差，无效日期返回 none"]
def signedDayDelta (event : Ymd) (limit : Option Ymd) : Option Int :=
  if event.valid then limit.map (fun d => (event.toOrdinal : Int) - d.toOrdinal) else none

/-- 第20条：常委会决定提请大会审议的法律案，应当在会议举行的一个月前将法律草案发给代表。
采用 `CnLaw.Kernel.TimePeriod` 的 `subMonthsClamped? 1` 精确公历月倒推，并列给出含界日与严格早于界日口径。 -/
@[legal_model] def art20DistributionTimely : LegalModel (Ymd → Ymd → FactStatus × FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 20) "1"
       "常务委员会决定提请全国人民代表大会会议审议的法律案，应当在会议举行的一个月前将法律草案发给代表，并可以适时组织代表研读讨论，征求代表的意见。"
     methods := [.literal]
     conclusion := "以会议举行日倒推一个公历月（无对应日取月末）为界日；前项检验不晚于界日（含界日），后项检验严格早于界日。"
     scopeNote := "仅核对提前一个月分发草案的公历日期边界；代表研读讨论为“可以”条款。"
     assumptions := ["不作法定节假日顺延调整，无效日期或无法倒推返回未决。"]
     externalFacts := ["全国人大会议举行日与法律草案实际发给代表之日。"] },
   fun sessionDate distributionDate =>
     match signedDayDelta distributionDate (sessionDate.subMonthsClamped? 1) with
     | none => (.undetermined, .undetermined)
     | some n => (.ofBool (decide (n ≤ 0)), .ofBool (decide (n < 0)))⟩

theorem art20_invalid_date_undetermined (s d : Ymd)
    (h : d.valid = false ∨ s.subMonthsClamped? 1 = none) :
    art20DistributionTimely.expected s d = (.undetermined, .undetermined) := by
  rcases h with h | h <;> simp [art20DistributionTimely, signedDayDelta, h]

theorem art20_one_month_cutoff_boundary (s d lim : Ymd)
    (hsub : s.subMonthsClamped? 1 = some lim) (hd : d.valid = true) :
    (art20DistributionTimely.expected s d = (.established, .established) ↔
      d.toOrdinal < lim.toOrdinal) ∧
    (art20DistributionTimely.expected s d = (.established, .negated) ↔
      d.toOrdinal = lim.toOrdinal) ∧
    (art20DistributionTimely.expected s d = (.negated, .negated) ↔
      lim.toOrdinal < d.toOrdinal) := by
  simp only [art20DistributionTimely, signedDayDelta, hd, hsub, Option.map_some, ↓reduceIte]
  by_cases hlt : d.toOrdinal < lim.toOrdinal
  · have h1 : (d.toOrdinal : Int) - lim.toOrdinal ≤ 0 := by omega
    have h2 : (d.toOrdinal : Int) - lim.toOrdinal < 0 := by omega
    simp [h1, h2, FactStatus.ofBool, hlt, show d.toOrdinal ≠ lim.toOrdinal by omega,
      show ¬ lim.toOrdinal < d.toOrdinal by omega]
  · by_cases heq : d.toOrdinal = lim.toOrdinal
    · simp [heq, FactStatus.ofBool]
    · have h1 : ¬ (d.toOrdinal : Int) - lim.toOrdinal ≤ 0 := by omega
      have h2 : ¬ (d.toOrdinal : Int) - lim.toOrdinal < 0 := by omega
      have hgt : lim.toOrdinal < d.toOrdinal := by omega
      simp [h1, h2, FactStatus.ofBool, hlt, heq, hgt]

-- 2024-03-05 举行大会，倒推 1 公历月为 2024-02-05；闰年 2024-03-31 倒推 1 公历月钳位为 2024-02-29。
example : art20DistributionTimely.expected ⟨2024, 3, 5⟩ ⟨2024, 2, 4⟩ = (.established, .established) ∧
    art20DistributionTimely.expected ⟨2024, 3, 5⟩ ⟨2024, 2, 5⟩ = (.established, .negated) ∧
    art20DistributionTimely.expected ⟨2024, 3, 5⟩ ⟨2024, 2, 6⟩ = (.negated, .negated) ∧
    art20DistributionTimely.expected ⟨2024, 3, 31⟩ ⟨2024, 2, 29⟩ = (.established, .negated) := by decide

/-! ## 第21条：大会全体会议听取说明与各代表团审议 -/

/-- 第21条代表团审议程序核验输入。 -/
@[legal_model] structure DelegationDeliberationFacts where
  plenaryHeardExplanation : FactStatus
  delegationsDeliberated : FactStatus
  sponsorAttendedAndAnswered : FactStatus
  delegationRequestedBriefing : Bool
  relevantOrganBriefed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21DelegationDeliberation :
    LegalModel (DelegationDeliberationFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 21) "1"
       "列入全国人民代表大会会议议程的法律案，大会全体会议听取提案人的说明后，由各代表团进行审议。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 21) "2"
         "各代表团审议法律案时，提案人应当派人听取意见，回答询问。",
         .relatedProvision, "第2款设定提案人派员听取意见并回答询问的强制义务。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 21) "3"
         "各代表团审议法律案时，根据代表团的要求，有关机关、组织应当派人介绍情况。",
         .relatedProvision, "第3款设定经代表团要求时有关机关组织派员介绍情况的义务。"⟩]
     conclusion := "列入议程的法律案须经大会听取说明、各代表团审议及提案人派员答询；代表团提出要求时有关机关须派员介绍情况。"
     scopeNote := "仅核对第21条三款程序要件，不代替宪法和法律委员会统一审议。"
     externalFacts := ["说明听取、各代表团审议、提案人答询及代表团是否要求有关机关介绍情况。"] },
   fun f =>
     let briefGate := if f.delegationRequestedBriefing then f.relevantOrganBriefed else .established
     FactStatus.all [f.plenaryHeardExplanation, f.delegationsDeliberated,
       f.sponsorAttendedAndAnswered, briefGate]⟩

theorem art21_briefing_required_when_requested (p d s : FactStatus) :
    art21DelegationDeliberation.expected ⟨p, d, s, true, .negated⟩ = .negated := by
  cases p <;> cases d <;> cases s <;> decide

/-! ## 第22条：有关专门委员会审议 -/

@[legal_model] structure SpecialCommitteeReviewFacts where
  onAgenda : FactStatus
  committeeDeliberated : FactStatus
  opinionsSubmittedToPresidium : FactStatus
  printedForSession : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22SpecialCommitteeReview :
    LegalModel (SpecialCommitteeReviewFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 22) "1"
       "列入全国人民代表大会会议议程的法律案，由有关的专门委员会进行审议，向主席团提出审议意见，并印发会议。"
     methods := [.literal]
     conclusion := "列入大会议程的法律案须由有关专门委员会审议、向主席团提出审议意见并印发会议。"
     scopeNote := "专门委员会审议意见是宪法和法律委员会统一审议的法定依据之一（第23条）。"
     externalFacts := ["列入议程状态、专门委员会审议、提交主席团及印发会议情况。"] },
   fun f => FactStatus.all [f.onAgenda, f.committeeDeliberated,
     f.opinionsSubmittedToPresidium, f.printedForSession]⟩

theorem art22_review_conjunction (f : SpecialCommitteeReviewFacts) :
    art22SpecialCommitteeReview.expected f = .established ↔
      f.onAgenda = .established ∧ f.committeeDeliberated = .established ∧
      f.opinionsSubmittedToPresidium = .established ∧ f.printedForSession = .established := by
  simp only [art22SpecialCommitteeReview, FactStatus.all_eq_established_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]

/-! ## 第23条：宪法和法律委员会统一审议与合宪性说明 -/

@[legal_model] structure UnifiedDeliberationFacts where
  unifiedByConstitutionLawCommittee : FactStatus
  basedOnDelegationAndCommitteeOpinions : FactStatus
  reportAndRevisedDraftToPresidium : FactStatus
  constitutionalityAndDissentExplained : FactStatus
  approvedByPresidiumAndPrinted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23UnifiedDeliberation :
    LegalModel (UnifiedDeliberationFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 23) "1"
       "列入全国人民代表大会会议议程的法律案，由宪法和法律委员会根据各代表团和有关的专门委员会的审议意见，对法律案进行统一审议，向主席团提出审议结果报告和法律草案修改稿，对涉及的合宪性问题以及重要的不同意见应当在审议结果报告中予以说明，经主席团会议审议通过后，印发会议。"
     methods := [.literal]
     conclusion := "宪法和法律委员会统一审议须汇集代表团及专门委员会意见，在审议结果报告中说明合宪性问题和重要不同意见，经主席团审议通过后印发会议。"
     scopeNote := "仅核对统一审议程序完整性，不替代合宪性实体审查结论。"
     externalFacts := ["统一审议主体、意见采纳基础、报告说明事项及主席团审议通过印发情况。"] },
   fun f => FactStatus.all [f.unifiedByConstitutionLawCommittee,
     f.basedOnDelegationAndCommitteeOpinions, f.reportAndRevisedDraftToPresidium,
     f.constitutionalityAndDissentExplained, f.approvedByPresidiumAndPrinted]⟩

theorem art23_missing_constitutionality_explanation_fails (u b r a : FactStatus) :
    art23UnifiedDeliberation.expected ⟨u, b, r, .negated, a⟩ = .negated := by
  cases u <;> cases b <;> cases r <;> cases a <;> decide

/-! ## 第24条：主席团常务主席召开团长会议或专门性问题讨论会 -/

@[legal_model] structure ExecutiveChairConferenceFacts where
  onAgenda : FactStatus
  convenedByExecutiveChairpersons : FactStatus
  majorOrSpecializedIssue : FactStatus
  reportedToPresidium : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24ExecutiveChairConference :
    LegalModel (ExecutiveChairConferenceFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 24) "1"
       "列入全国人民代表大会会议议程的法律案，必要时，主席团常务主席可以召开各代表团团长会议，就法律案中的重大问题听取各代表团的审议意见，进行讨论，并将讨论的情况和意见向主席团报告。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 24) "2"
       "主席团常务主席也可以就法律案中的重大的专门性问题，召集代表团推选的有关代表进行讨论，并将讨论的情况和意见向主席团报告。",
       .relatedProvision, "第2款补充重大专门性问题代表讨论会及其向主席团报告义务。"⟩]
     conclusion := "主席团常务主席在必要时可召开团长会议或专门性问题代表讨论会，两类会议均须将讨论情况和意见向主席团报告。"
     scopeNote := "属必要时的任意性协调程序；一旦召开，向主席团报告为强制要件。"
     externalFacts := ["法律案列入议程状态、召集主体、议题性质及是否向主席团报告。"] },
   fun f => FactStatus.all [f.onAgenda, f.convenedByExecutiveChairpersons,
     f.majorOrSpecializedIssue, f.reportedToPresidium]⟩

theorem art24_conference_must_report_to_presidium (o c m : FactStatus) :
    art24ExecutiveChairConference.expected ⟨o, c, m, .negated⟩ = .negated := by
  cases o <;> cases c <;> cases m <;> decide

/-! ## 第25条：列入大会议程后交付表决前的撤回程序 -/

@[legal_model] structure NpcWithdrawalFacts where
  onAgenda : FactStatus
  beforeVoteSubmission : FactStatus
  reasonsExplained : FactStatus
  presidiumConsented : FactStatus
  reportedToPlenary : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25BillWithdrawal : LegalModel (NpcWithdrawalFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 25) "1"
       "列入全国人民代表大会会议议程的法律案，在交付表决前，提案人要求撤回的，应当说明理由，经主席团同意，并向大会报告，对该法律案的审议即行终止。"
     methods := [.literal]
     conclusion := "列入议程后撤回法律案须在交付表决前提出、说明理由、经主席团同意并向大会报告，四项俱全审议方终止。"
     scopeNote := "列入会议议程前的无条件撤回权另见第59条；常委会审议中撤回见第43条。"
     externalFacts := ["议程状态、是否尚未交付表决、说明理由、主席团同意与向大会报告情况。"] },
   fun f => FactStatus.all [f.onAgenda, f.beforeVoteSubmission,
     f.reasonsExplained, f.presidiumConsented, f.reportedToPlenary]⟩

theorem art25_withdrawal_requires_presidium_consent (o b r p : FactStatus) :
    art25BillWithdrawal.expected ⟨o, b, r, .negated, p⟩ = .negated ∧
    art25BillWithdrawal.expected ⟨o, .negated, r, p, .established⟩ = .negated := by
  cases o <;> cases b <;> cases r <;> cases p <;> decide

/-! ## 第26条：重大问题授权常委会进一步审议 -/

/-- 第26条大会授权常委会进一步审议的两种模式。 -/
@[legal_model, legal_non_action] inductive FurtherDeliberationMandate where
  | decideAndReportNextSession
  | proposeAmendmentForNextSession
  deriving DecidableEq, Repr

@[legal_model] def furtherDeliberationMandates : LegalModel (List FurtherDeliberationMandate) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 26) "1"
       "法律案在审议中有重大问题需要进一步研究的，经主席团提出，由大会全体会议决定，可以授权常务委员会根据代表的意见进一步审议，作出决定，并将决定情况向全国人民代表大会下次会议报告；也可以授权常务委员会根据代表的意见进一步审议，提出修改方案，提请全国人民代表大会下次会议审议决定。"
     methods := [.literal]
     conclusion := "大会经主席团提出并由全体会议决定，可二选一授权常委会作出决定并报告下次会议，或提出修改方案提请下次大会审议决定。"
     scopeNote := "常委会行使该授权须以大会全体会议明示决定为前提。" },
   [.decideAndReportNextSession, .proposeAmendmentForNextSession]⟩

@[legal_model] def furtherDeliberationMandateTerms :
    LegalModel.EnumerationMapping furtherDeliberationMandates :=
  { entries := [
      ("作出决定，并将决定情况向全国人民代表大会下次会议报告", [.decideAndReportNextSession]),
      ("提出修改方案，提请全国人民代表大会下次会议审议决定", [.proposeAmendmentForNextSession])
    ] }

@[legal_model] structure Art26DelegationFacts where
  majorIssueNeedsStudy : FactStatus
  proposedByPresidium : FactStatus
  decidedByPlenary : FactStatus
  mandate : FurtherDeliberationMandate
  nextSessionFollowUpDone : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26FurtherDeliberationDelegation :
    LegalModel (Art26DelegationFacts → FactStatus) :=
  ⟨{ source := furtherDeliberationMandates.reading.source
     methods := [.literal]
     conclusion := "授权常委会进一步审议须存在重大问题、经主席团提出、由大会全体会议决定，并按所选模式完成向下次大会报告或提请审议决定。"
     scopeNote := "仅核对第26条程序链条。"
     externalFacts := ["重大问题认定、主席团提出、大会全体会议决定及下次会议衔接完成情况。"] },
   fun f => FactStatus.all [f.majorIssueNeedsStudy, f.proposedByPresidium,
     f.decidedByPlenary, f.nextSessionFollowUpDone]⟩

theorem art26_requires_plenary_decision (m p n : FactStatus) (kind : FurtherDeliberationMandate) :
    art26FurtherDeliberationDelegation.expected ⟨m, p, .negated, kind, n⟩ = .negated := by
  cases kind <;> cases m <;> cases p <;> cases n <;> decide

/-! ## 第27条：表决稿提出与全体代表过半数通过 -/

@[legal_model] structure NpcVoteInput where
  revisedDraftDeliberatedByDelegations : FactStatus
  votingDraftByConstitutionLawCommittee : FactStatus
  submittedToPlenaryByPresidium : FactStatus
  yesVotes : Nat
  totalDeputies : Nat
  deriving DecidableEq, Repr

/-- 第27条：法律草案表决稿由全体代表的过半数通过（`strictHalf`: `totalDeputies < 2 * yesVotes`，严格大于半数）。 -/
@[legal_model] def art27NpcPassage : LegalModel (NpcVoteInput → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 27) "1"
       "法律草案修改稿经各代表团审议，由宪法和法律委员会根据各代表团的审议意见进行修改，提出法律草案表决稿，由主席团提请大会全体会议表决，由全体代表的过半数通过。"
     methods := [.literal]
     conclusion := "须完成代表团审议、宪法和法律委员会提出表决稿、主席团提请表决，且赞成票严格超过全体代表总数的一半（有效基数大于0且票数不越界）。"
     scopeNote := "复用 CnLaw.VotingThreshold.strictHalf；总代表数为0或赞成票超过总代表数时返回未决（防失真）。"
     externalFacts := ["修改稿审议与提请程序状态、全体代表法定总数及实际赞成票数。"] },
   fun v =>
     let voteOk :=
       if v.totalDeputies == 0 || v.yesVotes > v.totalDeputies then .undetermined
       else FactStatus.ofBool (strictHalf.meets v.yesVotes v.totalDeputies)
     FactStatus.all [v.revisedDraftDeliberatedByDelegations,
       v.votingDraftByConstitutionLawCommittee, v.submittedToPlenaryByPresidium, voteOk]⟩

theorem art27_strict_majority_boundary (total yes : Nat) (hpos : 0 < total) (hle : yes ≤ total) :
    art27NpcPassage.expected ⟨.established, .established, .established, yes, total⟩ = .established ↔
      total < 2 * yes := by
  have h0 : (total == 0 || decide (total < yes)) = false := by
    simp [show total ≠ 0 by omega, show ¬ total < yes by omega]
  simp only [art27NpcPassage, h0, Bool.false_eq_true, ↓reduceIte, FactStatus.all_eq_established_iff,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, true_and]
  simp only [strictHalf, RatioThreshold.meets, Nat.one_mul, FactStatus.ofBool]
  by_cases h : total < 2 * yes <;> simp [h]

theorem art27_exact_half_fails (k : Nat) (hk : 0 < k) :
    art27NpcPassage.expected ⟨.established, .established, .established, k, 2 * k⟩ = .negated := by
  have h1 : ¬ (2 * k = 0 ∨ 2 * k < k) := by omega
  have hnot : ¬ 2 * k < 2 * k := Nat.lt_irrefl _
  simp [art27NpcPassage, h1, strictHalf, RatioThreshold.meets, hnot, FactStatus.ofBool,
    FactStatus.all, FactStatus.and]

/-! ## 第28条：全国人大通过的法律由国家主席签署主席令公布 -/

@[legal_model] structure NpcPromulgationFacts where
  passedByNpc : FactStatus
  signedByPresidentOrder : FactStatus
  promulgated : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28NpcPromulgation : LegalModel (NpcPromulgationFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 28) "1"
       "全国人民代表大会通过的法律由国家主席签署主席令予以公布。"
     methods := [.literal]
     conclusion := "全国人大通过的法律须经国家主席签署主席令并予以公布。"
     scopeNote := "主席令载明事项及刊载标准文本见第62条；签署人任职核验另见 Constitutional.Legislation.Promulgation。"
     externalFacts := ["全国人大通过状态、主席令签署状态及公布完成状态。"] },
   fun f => FactStatus.all [f.passedByNpc, f.signedByPresidentOrder, f.promulgated]⟩

theorem art28_promulgation_requires_presidential_order (p g : FactStatus) :
    art28NpcPromulgation.expected ⟨p, .negated, g⟩ = .negated ∧
    art28NpcPromulgation.expected ⟨.established, .established, .established⟩ = .established := by
  cases p <;> cases g <;> decide

end CnLaw.Semantics.Constitutional.LegislationLaw.NpcProcedure

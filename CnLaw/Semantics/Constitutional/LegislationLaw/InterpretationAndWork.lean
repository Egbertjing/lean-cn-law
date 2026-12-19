import CnLaw.Semantics.Constitutional.Legislation.Editions
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Kernel.VotingThreshold

/-!
# 《中华人民共和国立法法》法律解释与立法工作统筹（第48至59条）

对应 2023 年第二次修正文本（2023-03-13 修正，2023-03-15 施行，语料 `corpus/legislation_law.md`）。
本模块建模第二章第四节全部六条（法律解释权归属与两类解释事由、中央六类机关与省级人大常委会
区分性的解释要求权、草案拟订列入议程、审议修改、全体组成人员过半数通过公告及与法律同等效力）
以及第二章第五节前半部六条（全国人大及其常委会主导作用、科学民主依法立法与法典编纂、立法规划
与年度/专项计划、提前参与起草与委托起草、法律案文本说明及修法对照本、列入议程前无条件撤回权）。
-/
namespace CnLaw.Semantics.Constitutional.LegislationLaw.InterpretationAndWork

open CnLaw CnLaw.Organization CnLaw.VotingThreshold
open CnLaw.Semantics.Constitutional.Legislation.Editions
open CnLaw.Semantics.OrganizationAuthority

/-! ## 第48条：法律解释权归属全国人大常委会与两类法定解释事由 -/

@[legal_model] structure StatutoryInterpretationInput where
  interpreter : OrgId
  meaningNeedsClarification : FactStatus
  newSituationBasisUnclear : FactStatus
  deriving DecidableEq, Repr

/-- 第48条：法律解释权专属全国人大常委会，且须满足两类法定解释事由之一。 -/
@[legal_model] def art48StatutoryInterpretation :
    LegalModel (StatutoryInterpretationInput → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 48) "1"
       "法律解释权属于全国人民代表大会常务委员会。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 48) "2"
         "法律有以下情况之一的，由全国人民代表大会常务委员会解释：\n（一）法律的规定需要进一步明确具体含义的；\n（二）法律制定后出现新的情况，需要明确适用法律依据的。",
         .relatedProvision, "第2款明定两类法定解释事由。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 48) "2.1"
         "（一）法律的规定需要进一步明确具体含义的；",
         .relatedProvision, "第2款第1项：条文具体含义待明确。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 48) "2.2"
         "（二）法律制定后出现新的情况，需要明确适用法律依据的。",
         .relatedProvision, "第2款第2项：出现新情况致适用法律依据待明确。"⟩]
     conclusion := "法律解释权专属于全国人大常委会，并须具备“需进一步明确具体含义”或“制定后出现新情况需明确适用依据”两项事由之一。"
     scopeNote := "仅核对机关专属权与法定事由，两高具体应用法律解释另见第119条。"
     externalFacts := ["解释机关身份、两类法定事由的核定状态。"] },
   fun i =>
     (FactStatus.ofBool (i.interpreter == npcscOrgId)).and
       (i.meaningNeedsClarification.or i.newSituationBasisUnclear)⟩

theorem art48_exclusive_to_npcsc_and_requires_ground (org : OrgId) (m n : FactStatus) :
    (org ≠ npcscOrgId → art48StatutoryInterpretation.expected ⟨org, m, n⟩ = .negated) ∧
    (art48StatutoryInterpretation.expected ⟨npcscOrgId, m, n⟩ = .established ↔
      m = .established ∨ n = .established) := by
  constructor
  · intro hne
    have hb : (org == npcscOrgId) = false := beq_eq_false_iff_ne.mpr hne
    simp [art48StatutoryInterpretation, hb, FactStatus.ofBool, FactStatus.and]
  · simp [art48StatutoryInterpretation, FactStatus.ofBool, FactStatus.and]
    cases m <;> cases n <;> decide

/-! ## 第49条：提出法律解释要求与提出相关法律案的主体区分 -/

@[legal_model, legal_non_action] inductive InterpretationRequester where
  | stateCouncil
  | centralMilitaryCommission
  | nationalSupervisionCommission
  | supremeCourt
  | supremeProcuratorate
  | npcSpecialCommittee
  | provincialNpcsc
  deriving DecidableEq, Repr

@[legal_model] def interpretationRequesters : LegalModel (List InterpretationRequester) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 49) "1"
       "国务院、中央军事委员会、国家监察委员会、最高人民法院、最高人民检察院、全国人民代表大会各专门委员会，可以向全国人民代表大会常务委员会提出法律解释要求或者提出相关法律案。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 49) "2"
       "省、自治区、直辖市的人民代表大会常务委员会可以向全国人民代表大会常务委员会提出法律解释要求。",
       .relatedProvision, "第2款规定省级人大常委会仅可提出法律解释要求。"⟩]
     conclusion := "六类中央机关可提出法律解释要求或相关法律案；省级人大常委会仅可提出法律解释要求，不可径行向全国人大常委会提出法律案。"
     scopeNote := "反映第1款与第2款权限不对称设计。" },
   [.stateCouncil, .centralMilitaryCommission, .nationalSupervisionCommission,
    .supremeCourt, .supremeProcuratorate, .npcSpecialCommittee, .provincialNpcsc]⟩

@[legal_model] def interpretationRequesterTerms :
    LegalModel.EnumerationMapping interpretationRequesters :=
  { entries := [
      ("国务院", [.stateCouncil]),
      ("中央军事委员会", [.centralMilitaryCommission]),
      ("国家监察委员会", [.nationalSupervisionCommission]),
      ("最高人民法院", [.supremeCourt]),
      ("最高人民检察院", [.supremeProcuratorate]),
      ("全国人民代表大会各专门委员会", [.npcSpecialCommittee]),
      ("省、自治区、直辖市的人民代表大会常务委员会", [.provincialNpcsc])
    ] }

@[legal_model, legal_organization_use] def interpretationRequesterRefs :
    OrganizationReferences interpretationRequesterTerms :=
  ⟨fun
    | .stateCouncil => some (.organization stateCouncilOrgId)
    | .centralMilitaryCommission => some (.organization centralMilitaryCommissionOrgId)
    | .nationalSupervisionCommission => some (.organization nationalSupervisionCommissionOrgId)
    | .supremeCourt => some (.organization supremeCourtOrgId)
    | .supremeProcuratorate => some (.organization supremeProcuratorateOrgId)
    | .npcSpecialCommittee | .provincialNpcsc => none⟩

/-- 第49条返回 `(可提出法律解释要求, 可提出相关法律案)`。 -/
@[legal_model] def art49StandingMatrix :
    LegalModel (InterpretationRequester → Bool × Bool) :=
  ⟨{ source := interpretationRequesters.reading.source
     methods := [.literal, .systematic]
     supporting := interpretationRequesters.reading.supporting
     conclusion := "全部七类主体均可提法律解释要求；仅第1款六类中央机关同时可提相关法律案，省级人大常委会不享有提出相关法律案权限。"
     scopeNote := "公民及其他组织提出法律询问答复另见第69条。" },
   fun r => match r with
     | .provincialNpcsc => (true, false)
     | _ => (true, true)⟩

theorem art49_provincial_npcsc_cannot_submit_related_bill (r : InterpretationRequester) :
    (art49StandingMatrix.expected r).1 = true ∧
    ((art49StandingMatrix.expected r).2 = true ↔ r ≠ .provincialNpcsc) := by
  cases r <;> decide

/-! ## 第50至53条：法律解释草案拟订、审议修改、表决公告与同等效力 -/

@[legal_model] structure InterpAgendaFacts where
  draftedByWorkingBody : FactStatus
  councilListedOnAgenda : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art50InterpDraftAndAgenda : LegalModel (InterpAgendaFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 50) "1"
       "常务委员会工作机构研究拟订法律解释草案，由委员长会议决定列入常务委员会会议议程。"
     methods := [.literal]
     conclusion := "法律解释草案由常委会工作机构研究拟订，并由委员长会议决定列入常委会会议议程。"
     scopeNote := "仅核对拟订与列入议程两步前置程序。"
     externalFacts := ["工作机构是否拟订草案、委员长会议是否决定列入议程。"] },
   fun f => f.draftedByWorkingBody.and f.councilListedOnAgenda⟩

theorem art50_agenda_iff (d l : FactStatus) :
    art50InterpDraftAndAgenda.expected ⟨d, l⟩ = .established ↔
      d = .established ∧ l = .established := by
  cases d <;> cases l <;> decide

@[legal_model] structure InterpDeliberationFacts where
  deliberatedByNpcsc : FactStatus
  reviewedAndRevisedByConstitutionLawCommittee : FactStatus
  votingDraftProposed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art51InterpDeliberation : LegalModel (InterpDeliberationFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 51) "1"
       "法律解释草案经常务委员会会议审议，由宪法和法律委员会根据常务委员会组成人员的审议意见进行审议、修改，提出法律解释草案表决稿。"
     methods := [.literal]
     conclusion := "法律解释草案须经常委会会议审议，并由宪法和法律委员会根据审议意见审议修改后提出表决稿。"
     scopeNote := "未要求适用法律案的三审制。"
     externalFacts := ["常委会会议审议、宪法和法律委员会审议修改及提出表决稿情况。"] },
   fun f => FactStatus.all [f.deliberatedByNpcsc,
     f.reviewedAndRevisedByConstitutionLawCommittee, f.votingDraftProposed]⟩

theorem art51_deliberation_conjunction (d r v : FactStatus) :
    art51InterpDeliberation.expected ⟨d, r, v⟩ = .established ↔
      d = .established ∧ r = .established ∧ v = .established := by
  cases d <;> cases r <;> cases v <;> decide

@[legal_model] structure InterpVoteFacts where
  yesVotes : Nat
  totalMembers : Nat
  announcedByNpcsc : FactStatus
  deriving DecidableEq, Repr

/-- 第52条：法律解释由常务委员会全体组成人员过半数通过，由常务委员会发布公告公布（而非主席令）。 -/
@[legal_model] def art52InterpPassageAndAnnouncement : LegalModel (InterpVoteFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 52) "1"
       "法律解释草案表决稿由常务委员会全体组成人员的过半数通过，由常务委员会发布公告予以公布。"
     methods := [.literal]
     conclusion := "法律解释须经全体常委会组成人员严格过半数通过，并由常务委员会发布公告公布（区别于第47条法律的主席令公布）。"
     scopeNote := "复用 CnLaw.VotingThreshold.strictHalf；无效基数或越界票数保留未决。"
     externalFacts := ["常委会全体组成人员总数、赞成票数及常委会发布公告状态。"] },
   fun f =>
     let voteOk :=
       if f.totalMembers == 0 || f.yesVotes > f.totalMembers then .undetermined
       else FactStatus.ofBool (strictHalf.meets f.yesVotes f.totalMembers)
     voteOk.and f.announcedByNpcsc⟩

theorem art52_interp_strict_majority_boundary (total yes : Nat) (hpos : 0 < total) (hle : yes ≤ total) :
    art52InterpPassageAndAnnouncement.expected ⟨yes, total, .established⟩ = .established ↔
      total < 2 * yes := by
  have h0 : (total == 0 || decide (total < yes)) = false := by
    simp [show total ≠ 0 by omega, show ¬ total < yes by omega]
  simp only [art52InterpPassageAndAnnouncement, h0, Bool.false_eq_true, ↓reduceIte,
    FactStatus.and_established, strictHalf, RatioThreshold.meets, Nat.one_mul, FactStatus.ofBool]
  by_cases h : total < 2 * yes <;> simp [h]

@[legal_model, legal_non_action] inductive StatutoryForceInstrument where
  | nationalLaw
  | npcscStatutoryInterpretation
  deriving DecidableEq, Repr

@[legal_model] def statutoryForceInstruments : LegalModel (List StatutoryForceInstrument) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 53) "1"
       "全国人民代表大会常务委员会的法律解释同法律具有同等效力。"
     methods := [.literal]
     conclusion := "全国人大常委会的法律解释在规范位阶上与法律具有同等法律效力。"
     scopeNote := "不适用于司法解释或工作机构询问答复。" },
   [.nationalLaw, .npcscStatutoryInterpretation]⟩

@[legal_model] def statutoryForceInstrumentTerms :
    LegalModel.EnumerationMapping statutoryForceInstruments :=
  { entries := [
      ("法律", [.nationalLaw]),
      ("全国人民代表大会常务委员会的法律解释", [.npcscStatutoryInterpretation])
    ] }

@[legal_model] def art53EqualForceWithLaw : LegalModel (StatutoryForceInstrument → Bool) :=
  ⟨{ source := statutoryForceInstruments.reading.source
     methods := [.literal]
     conclusion := "全国人大常委会法律解释与法律同等效力。"
     scopeNote := "其自身仍受宪法最高效力约束（第98条）。" },
   fun _ => true⟩

theorem art53_interpretation_has_statutory_force :
    art53EqualForceWithLaw.expected .npcscStatutoryInterpretation =
    art53EqualForceWithLaw.expected .nationalLaw := rfl

/-! ## 第54至59条：立法主导作用、多元立法形式、立法规划、起草参与、提案材料与议程前撤回 -/

@[legal_model] structure LeadingRoleFacts where
  actor : OrgId
  organizationCoordination : FactStatus
  leadingRoleExercised : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art54LegislativeLeadingRole : LegalModel (LeadingRoleFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 54) "1"
       "全国人民代表大会及其常务委员会加强对立法工作的组织协调，发挥在立法工作中的主导作用。"
     methods := [.literal]
     conclusion := "全国人大及其常委会承担加强立法组织协调与发挥立法主导作用的法定职责。"
     scopeNote := "具体规划与提前起草机制见第56、57条。"
     externalFacts := ["机关身份、组织协调及主导作用落实情况。"] },
   fun f =>
     let organOk := FactStatus.ofBool (f.actor == npcOrgId || f.actor == npcscOrgId)
     FactStatus.all [organOk, f.organizationCoordination, f.leadingRoleExercised]⟩

theorem art54_leading_role_belongs_to_npc_or_npcsc (o c l : FactStatus) :
    art54LegislativeLeadingRole.expected ⟨stateCouncilOrgId, c, l⟩ = .negated ∧
    art54LegislativeLeadingRole.expected ⟨npcOrgId, .established, .established⟩ = .established ∧
    art54LegislativeLeadingRole.expected ⟨npcscOrgId, .established, .established⟩ = .established := by
  cases o <;> cases c <;> cases l <;> decide

@[legal_model, legal_non_action] inductive LegislativeForm where
  | enactLaw
  | amendLaw
  | repealLaw
  | interpretLaw
  | compileCode
  deriving DecidableEq, Repr

@[legal_model] def legislativeForms : LegalModel (List LegislativeForm) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 55) "1"
       "全国人民代表大会及其常务委员会坚持科学立法、民主立法、依法立法，通过制定、修改、废止、解释法律和编纂法典等多种形式，增强立法的系统性、整体性、协同性、时效性。"
     methods := [.literal]
     conclusion := "第55条明确列出制定、修改、废止、解释法律及编纂法典五种法定立法形式。"
     scopeNote := "2023年修法新增“编纂法典”与系统性、整体性、协同性、时效性要求。" },
   [.enactLaw, .amendLaw, .repealLaw, .interpretLaw, .compileCode]⟩

@[legal_model] def legislativeFormTerms : LegalModel.EnumerationMapping legislativeForms :=
  { entries := [
      ("制定", [.enactLaw]),
      ("修改", [.amendLaw]),
      ("废止", [.repealLaw]),
      ("解释法律", [.interpretLaw]),
      ("编纂法典", [.compileCode])
    ] }

@[legal_model] structure Art55QualityFacts where
  form : LegislativeForm
  scientificDemocraticLawful : FactStatus
  systemicHolisticSynergisticTimely : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art55LegislativeApproach : LegalModel (Art55QualityFacts → FactStatus) :=
  ⟨{ source := legislativeForms.reading.source
     methods := [.literal]
     conclusion := "无论采取制定、修改、废止、解释法律还是编纂法典，均须坚持科学、民主、依法立法并增强系统性、整体性、协同性与时效性。"
     scopeNote := "法典编纂仍须遵循本法第二章基本法律或普通法律程序。"
     externalFacts := ["科学民主依法立法及四性指标的评估结果。"] },
   fun f => f.scientificDemocraticLawful.and f.systemicHolisticSynergisticTimely⟩

theorem art55_codification_shares_quality_mandate (s t : FactStatus) (form : LegislativeForm) :
    art55LegislativeApproach.expected ⟨form, s, t⟩ = .established ↔
      s = .established ∧ t = .established := by
  cases form <;> cases s <;> cases t <;> decide

@[legal_model] structure LegislativePlanFacts where
  preparedByWorkingBody : FactStatus
  studiedDeputyProposalsAndOpinions : FactStatus
  demonstratedAndAssessed : FactStatus
  approvedByCouncilOfChairpersons : FactStatus
  publishedToPublic : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art56LegislativePlanning : LegalModel (LegislativePlanFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 56) "1"
       "全国人民代表大会常务委员会通过立法规划和年度立法计划、专项立法计划等形式，加强对立法工作的统筹安排。编制立法规划和立法计划，应当认真研究代表议案和建议，广泛征集意见，科学论证评估，根据经济社会发展和民主法治建设的需要，按照加强重点领域、新兴领域、涉外领域立法的要求，确定立法项目。立法规划和立法计划由委员长会议通过并向社会公布。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 56) "2"
       "全国人民代表大会常务委员会工作机构负责编制立法规划、拟订立法计划，并按照全国人民代表大会常务委员会的要求，督促立法规划和立法计划的落实。",
       .relatedProvision, "第2款明确由常委会工作机构负责编制拟订与督促落实。"⟩]
     conclusion := "立法规划与年度、专项立法计划须由常委会工作机构编制拟订、研究代表议案建议与广泛征集论证，并经委员长会议通过后向社会公布。"
     scopeNote := "未向社会公布或未经委员长会议通过即欠缺程序完备性。"
     externalFacts := ["编制主体、代表议案研究、科学论证评估、委员长会议通过及公开情况。"] },
   fun f => FactStatus.all [f.preparedByWorkingBody, f.studiedDeputyProposalsAndOpinions,
     f.demonstratedAndAssessed, f.approvedByCouncilOfChairpersons, f.publishedToPublic]⟩

theorem art56_plan_must_be_approved_and_published (p s d : FactStatus) :
    art56LegislativePlanning.expected ⟨p, s, d, .negated, .established⟩ = .negated ∧
    art56LegislativePlanning.expected ⟨p, s, d, .established, .negated⟩ = .negated := by
  cases p <;> cases s <;> cases d <;> decide

@[legal_model] structure DraftingParticipationFacts where
  earlyParticipationByCommitteeOrWorkingBody : FactStatus
  comprehensiveMajorBill : Bool
  organizedByCommitteeOrWorkingBody : FactStatus
  expertOrCommissionedDraftingUsed : Bool
  deriving DecidableEq, Repr

@[legal_model] def art57DraftingParticipation :
    LegalModel (DraftingParticipationFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 57) "1"
       "全国人民代表大会有关的专门委员会、常务委员会工作机构应当提前参与有关方面的法律草案起草工作；综合性、全局性、基础性的重要法律草案，可以由有关的专门委员会或者常务委员会工作机构组织起草。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 57) "2"
       "专业性较强的法律草案，可以吸收相关领域的专家参与起草工作，或者委托有关专家、教学科研单位、社会组织起草。",
       .relatedProvision, "第2款允许专业性强草案吸收专家参与或委托起草。"⟩]
     conclusion := "有关专门委员会或常委会工作机构提前参与起草系强制义务（“应当”）；组织起草重要草案与委托专家/科研单位/社会组织起草系裁量权（“可以”）。"
     scopeNote := "不因未行使委托起草裁量权而违反本条。"
     externalFacts := ["是否提前参与起草工作。"] },
   fun f => f.earlyParticipationByCommitteeOrWorkingBody⟩

theorem art57_early_participation_mandatory (m e : Bool) (org : FactStatus) :
    art57DraftingParticipation.expected ⟨.negated, m, org, e⟩ = .negated ∧
    art57DraftingParticipation.expected ⟨.established, m, org, e⟩ = .established := by
  exact ⟨rfl, rfl⟩

@[legal_model] structure BillPackageFacts where
  hasDraftText : FactStatus
  hasExplanation : FactStatus
  hasReferenceMaterials : FactStatus
  isAmendment : Bool
  hasComparisonText : FactStatus
  explainsNecessityFeasibilityContent : FactStatus
  explainsConstitutionalityAndDissentCoordination : FactStatus
  deriving DecidableEq, Repr

/-- 第58条：提出法律案的材料清单；修改法律的还必须提交修改前后对照文本。 -/
@[legal_model] def art58BillSubmissionPackage : LegalModel (BillPackageFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 58) "1"
       "提出法律案，应当同时提出法律草案文本及其说明，并提供必要的参阅资料。修改法律的，还应当提交修改前后的对照文本。法律草案的说明应当包括制定或者修改法律的必要性、可行性和主要内容，涉及合宪性问题的相关意见以及起草过程中对重大分歧意见的协调处理情况。"
     methods := [.literal]
     conclusion := "提案材料须齐备草案文本、完整说明（含必要性可行性、主要内容、合宪性意见与重大分歧协调情况）及必要参阅资料；属修改法律的另须附修改前后对照文本。"
     scopeNote := "新制定法律不触发修改前后对照文本要件。"
     externalFacts := ["各项提交材料的齐备状态及本案是否属于修改法律。"] },
   fun f =>
     let cmpGate := if f.isAmendment then f.hasComparisonText else .established
     FactStatus.all [f.hasDraftText, f.hasExplanation, f.hasReferenceMaterials,
       cmpGate, f.explainsNecessityFeasibilityContent,
       f.explainsConstitutionalityAndDissentCoordination]⟩

theorem art58_amendment_requires_comparison_text :
    art58BillSubmissionPackage.expected
      ⟨.established, .established, .established, true, .negated, .established, .established⟩ = .negated ∧
    art58BillSubmissionPackage.expected
      ⟨.established, .established, .established, false, .negated, .established, .established⟩ = .established := by
  exact ⟨rfl, rfl⟩

/-- 第59条：在列入会议议程前，提案人享有无须审批的撤回权（区别于第25、43条列入议程后的审批撤回）。 -/
@[legal_model] def art59PreAgendaWithdrawalRight :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 59) "1"
       "向全国人民代表大会及其常务委员会提出的法律案，在列入会议议程前，提案人有权撤回。"
     methods := [.literal]
     conclusion := "只要尚未列入会议议程，提案人即可径行撤回法律案，无须主席团或委员长会议同意。"
     scopeNote := "一旦列入会议议程，须改依第25条（大会）或第43条（常委会）履行说明理由、审批与报告程序。"
     externalFacts := ["是否尚未列入会议议程、提案人是否请求撤回。"] },
   fun alreadyOnAgenda sponsorRequestsWithdrawal =>
     alreadyOnAgenda.not.and sponsorRequestsWithdrawal⟩

theorem art59_unconditional_before_agenda_blocked_after :
    art59PreAgendaWithdrawalRight.expected .negated .established = .established ∧
    art59PreAgendaWithdrawalRight.expected .established .established = .negated := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.Constitutional.LegislationLaw.InterpretationAndWork

import CnLaw.Semantics.Constitutional.Legislation.Editions
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国立法法》行政法规（第72至79条）

对应 2023 年第二次修正文本（2023-03-13 修正，2023-03-15 施行，语料 `corpus/legislation_law.md`）。
本模块完整建模第三章全部八条：国务院制定行政法规的两类法定事项及授权立法成熟后提请制定法律义务
（第72条）、国务院年度立法计划与部门报请立项（第73条）、起草主体分工与广泛征求意见及公开征求意见
例外（第74条）、法制机构审查与审查报告（第75条）、决定程序转致国务院组织法（第76条）、总理签署
国务院令与国防建设行政法规联合签署令（第77条）、三类刊载载体与国务院公报标准文本（第78条）以及
国务院改革试点暂时调整或停止适用行政法规部分规定（第79条）。
-/
namespace CnLaw.Semantics.Constitutional.LegislationLaw.AdministrativeRegulations

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitutional.Legislation.Editions
open CnLaw.Semantics.OrganizationAuthority

/-! ## 第72条：行政法规制定权限、两类事项与授权立法成熟后提请立法义务 -/

@[legal_model, legal_non_action] inductive AdminRegMatterBasis where
  | executeNationalLaw
  | art89StateCouncilAdminPower
  | npcDelegatedPriorRegulation
  deriving DecidableEq, Repr

@[legal_model] def adminRegMatterBases : LegalModel (List AdminRegMatterBasis) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 72) "2"
       "行政法规可以就下列事项作出规定：\n（一）为执行法律的规定需要制定行政法规的事项；\n（二）宪法第八十九条规定的国务院行政管理职权的事项。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 72) "2.1"
         "（一）为执行法律的规定需要制定行政法规的事项；",
         .relatedProvision, "第2款第1项：执行性行政法规事项。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 72) "2.2"
         "（二）宪法第八十九条规定的国务院行政管理职权的事项。",
         .relatedProvision, "第2款第2项：宪法第89条国务院职权事项。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 72) "3"
         "应当由全国人民代表大会及其常务委员会制定法律的事项，国务院根据全国人民代表大会及其常务委员会的授权决定先制定的行政法规，经过实践检验，制定法律的条件成熟时，国务院应当及时提请全国人民代表大会及其常务委员会制定法律。",
         .relatedProvision, "第3款：授权先制定的行政法规及其条件成熟后的提请立法义务。"⟩]
     conclusion := "行政法规事项分为执行法律、宪法第89条行政管理职权及依全国人大或其常委会授权先制定三类。"
     scopeNote := "绝对法律保留与禁止授权事项边界见 CompetenceReview（第11至12条）。" },
   [.executeNationalLaw, .art89StateCouncilAdminPower, .npcDelegatedPriorRegulation]⟩

@[legal_model] def adminRegMatterBasisTerms : LegalModel.EnumerationMapping adminRegMatterBases :=
  { entries := [
      ("为执行法律的规定需要制定行政法规的事项", [.executeNationalLaw]),
      ("宪法第八十九条规定的国务院行政管理职权的事项", [.art89StateCouncilAdminPower]),
      ("根据全国人民代表大会及其常务委员会的授权决定先制定的行政法规", [.npcDelegatedPriorRegulation])
    ] }

@[legal_model] structure Art72AdminRegFacts where
  issuer : OrgId
  conformsToConstitutionAndLaw : FactStatus
  basis : AdminRegMatterBasis
  validDelegationExists : FactStatus
  testedAndMature : FactStatus
  requestedNationalLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第72条返回 `(制定行政法规权限合规, 授权立法成熟后提请制定法律义务已履行)`。 -/
@[legal_model] def art72AdminRegAuthority :
    LegalModel (Art72AdminRegFacts → FactStatus × FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 72) "1"
       "国务院根据宪法和法律，制定行政法规。"
     methods := [.literal, .systematic]
     supporting := [⟨adminRegMatterBases.reading.source, .relatedProvision, "第2款规定两类常态行政法规事项。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 72) "3"
         "应当由全国人民代表大会及其常务委员会制定法律的事项，国务院根据全国人民代表大会及其常务委员会的授权决定先制定的行政法规，经过实践检验，制定法律的条件成熟时，国务院应当及时提请全国人民代表大会及其常务委员会制定法律。",
         .relatedProvision, "第3款规定条件成熟时及时提请制定法律义务。"⟩]
     conclusion := "国务院根据宪法和法律制定行政法规；属授权先制定的须具合法授权，且经实践检验条件成熟后国务院必须及时提请全国人大或其常委会制定法律。"
     scopeNote := "授权本身合法性另受第12、13条约束。"
     externalFacts := ["制定主体、合宪合法性、授权有效性、实践成熟度及是否已提请制定法律。"] },
   fun f =>
     let actorOk := FactStatus.ofBool (f.issuer == stateCouncilOrgId)
     let basisOk := match f.basis with
       | .executeNationalLaw | .art89StateCouncilAdminPower => .established
       | .npcDelegatedPriorRegulation => f.validDelegationExists
     let enactOk := FactStatus.all [actorOk, f.conformsToConstitutionAndLaw, basisOk]
     let followUpOk := match f.basis with
       | .npcDelegatedPriorRegulation => f.testedAndMature.not.or f.requestedNationalLaw
       | _ => .established
     (enactOk, followUpOk)⟩

theorem art72_delegated_mature_requires_law_request (c v : FactStatus) :
    (art72AdminRegAuthority.expected ⟨stateCouncilOrgId, c, .npcDelegatedPriorRegulation, v, .established, .negated⟩).2 = .negated ∧
    (art72AdminRegAuthority.expected ⟨npcscOrgId, c, .executeNationalLaw, v, .negated, .negated⟩).1 = .negated := by
  cases c <;> cases v <;> decide

/-! ## 第73条：国务院年度立法计划与部门报请立项 -/

@[legal_model] structure StateCouncilPlanFacts where
  draftedByLegalAffairsBody : FactStatus
  approvedByStateCouncil : FactStatus
  lawProjectsAlignedWithNpcscPlan : FactStatus
  departmentNeedsRegulation : Bool
  departmentRequestedProject : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art73AnnualPlanAndProjectRequest :
    LegalModel (StateCouncilPlanFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 73) "1"
       "国务院法制机构应当根据国家总体工作部署拟订国务院年度立法计划，报国务院审批。国务院年度立法计划中的法律项目应当与全国人民代表大会常务委员会的立法规划和立法计划相衔接。国务院法制机构应当及时跟踪了解国务院各部门落实立法计划的情况，加强组织协调和督促指导。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 73) "2"
       "国务院有关部门认为需要制定行政法规的，应当向国务院报请立项。",
       .relatedProvision, "第2款设定部门认为需要制定行政法规时的报请立项义务。"⟩]
     conclusion := "国务院年度立法计划须由国务院法制机构拟订、报国务院审批并与全国人大常委会立法规划计划衔接；有关部门认为需要制定行政法规的须报请立项。"
     scopeNote := "仅核对立项与计划衔接的程序要件。"
     externalFacts := ["拟订主体、审批状态、与常委会计划衔接状态及部门立项报请情况。"] },
   fun f =>
     let reqGate := if f.departmentNeedsRegulation then f.departmentRequestedProject else .established
     FactStatus.all [f.draftedByLegalAffairsBody, f.approvedByStateCouncil,
       f.lawProjectsAlignedWithNpcscPlan, reqGate]⟩

theorem art73_law_projects_must_align_with_npcsc (d a r : FactStatus) (need : Bool) :
    art73AnnualPlanAndProjectRequest.expected ⟨d, a, .negated, need, r⟩ = .negated := by
  cases d <;> cases a <;> cases need <;> cases r <;> decide

/-! ## 第74条：行政法规起草分工、广泛听取意见与公开征求意见例外 -/

@[legal_model, legal_non_action] inductive AdminRegDrafter where
  | relevantDepartment
  | stateCouncilLegalAffairsBody
  deriving DecidableEq, Repr

@[legal_model] def adminRegDrafters : LegalModel (List AdminRegDrafter) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 74) "1"
       "行政法规由国务院有关部门或者国务院法制机构具体负责起草，重要行政管理的法律、行政法规草案由国务院法制机构组织起草。行政法规在起草过程中，应当广泛听取有关机关、组织、人民代表大会代表和社会公众的意见。听取意见可以采取座谈会、论证会、听证会等多种形式。"
     methods := [.literal]
     conclusion := "一般行政法规由国务院有关部门或国务院法制机构起草；重要行政管理的草案须由国务院法制机构组织起草。"
     scopeNote := "反映常规起草与重要草案组织起草的分工边界。" },
   [.relevantDepartment, .stateCouncilLegalAffairsBody]⟩

@[legal_model] def adminRegDrafterTerms : LegalModel.EnumerationMapping adminRegDrafters :=
  { entries := [
      ("国务院有关部门", [.relevantDepartment]),
      ("国务院法制机构", [.stateCouncilLegalAffairsBody])
    ] }

@[legal_model] structure Art74DraftingFacts where
  isImportantAdminManagement : Bool
  drafter : AdminRegDrafter
  broadlyConsultedStakeholders : FactStatus
  publishedForPublicComment : FactStatus
  stateCouncilDecidedNoPublication : FactStatus
  deriving DecidableEq, Repr

/-- 第74条：国务院决定不公布可豁免公开草案，但不能豁免起草过程中广泛听取意见的义务。 -/
@[legal_model] def art74DraftingAndConsultation : LegalModel (Art74DraftingFacts → FactStatus) :=
  ⟨{ source := adminRegDrafters.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 74) "2"
       "行政法规草案应当向社会公布，征求意见，但是经国务院决定不公布的除外。",
       .relatedProvision, "第2款设定公开征求意见义务及国务院决定不公布的例外。"⟩]
     conclusion := "重要行政管理草案必须由国务院法制机构组织起草；国务院决定不公布仅豁免向社会公布，不免除第1款广泛听取各方意见的义务。"
     scopeNote := "座谈会、论证会、听证会属可选听取形式。"
     externalFacts := ["是否属重要行政管理草案、起草主体、广泛听取意见状态及公布或豁免决定。"] },
   fun f =>
     let drafterOk :=
       if f.isImportantAdminManagement then FactStatus.ofBool (f.drafter == .stateCouncilLegalAffairsBody)
       else .established
     let pubOk := f.publishedForPublicComment.or f.stateCouncilDecidedNoPublication
     FactStatus.all [drafterOk, f.broadlyConsultedStakeholders, pubOk]⟩

theorem art74_no_publication_exception_preserves_consultation (imp : Bool) (d : AdminRegDrafter) :
    art74DraftingAndConsultation.expected ⟨imp, d, .negated, .negated, .established⟩ = .negated ∧
    art74DraftingAndConsultation.expected ⟨true, .relevantDepartment, .established, .established, .negated⟩ = .negated := by
  cases imp <;> cases d <;> decide

/-! ## 第75条：国务院法制机构审查与审查报告 -/

@[legal_model] structure Art75ReviewFacts where
  submittedDraftExplanationDissentMaterials : FactStatus
  submittedToLegalAffairsBody : FactStatus
  reviewReportAndRevisedDraftToStateCouncil : FactStatus
  reportExplainedMainIssues : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art75LegalAffairsReview : LegalModel (Art75ReviewFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 75) "1"
       "行政法规起草工作完成后，起草单位应当将草案及其说明、各方面对草案主要问题的不同意见和其他有关资料送国务院法制机构进行审查。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 75) "2"
       "国务院法制机构应当向国务院提出审查报告和草案修改稿，审查报告应当对草案主要问题作出说明。",
       .relatedProvision, "第2款规定法制机构提交审查报告及草案修改稿的义务。"⟩]
     conclusion := "起草完成后须报送完整草案材料由国务院法制机构审查，并由其向国务院提出说明主要问题的审查报告和草案修改稿。"
     scopeNote := "未经法制机构审查提交的草案不符合第75条流程。"
     externalFacts := ["报送材料完整度、审查主体及审查报告与修改稿提交状态。"] },
   fun f => FactStatus.all [f.submittedDraftExplanationDissentMaterials,
     f.submittedToLegalAffairsBody, f.reviewReportAndRevisedDraftToStateCouncil,
     f.reportExplainedMainIssues]⟩

theorem art75_review_conjunction (m s r e : FactStatus) :
    art75LegalAffairsReview.expected ⟨m, s, r, e⟩ = .established ↔
      m = .established ∧ s = .established ∧ r = .established ∧ e = .established := by
  cases m <;> cases s <;> cases r <;> cases e <;> decide

/-! ## 第76条：行政法规决定程序转致国务院组织法 -/

@[legal_model] def art76DecisionProcedure : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 76) "1"
       "行政法规的决定程序依照中华人民共和国国务院组织法的有关规定办理。"
     methods := [.literal]
     conclusion := "行政法规的会议决定程序依法转致《中华人民共和国国务院组织法》有关规定办理。"
     scopeNote := "具体常务会议或全体会议表决规则由国务院组织法专题建模，本条仅建立法定转致锚点。"
     externalFacts := ["该行政法规是否已依照《中华人民共和国国务院组织法》有关规定履行决定程序。"] },
   fun followedStateCouncilOrganicLaw => followedStateCouncilOrganicLaw⟩

theorem art76_decision_follows_organic_law (ok : FactStatus) :
    art76DecisionProcedure.expected ok = .established ↔ ok = .established := by
  cases ok <;> decide

/-! ## 第77条：总理签署国务院令公布与国防建设行政法规联合签署令 -/

@[legal_model, legal_non_action] inductive AdminRegPromulgationOrder where
  | stateCouncilOrderByPremier
  | jointStateCouncilCmcOrder
  deriving DecidableEq, Repr

@[legal_model] def adminRegPromulgationOrders : LegalModel (List AdminRegPromulgationOrder) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 77) "1"
       "行政法规由总理签署国务院令公布。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 77) "2"
       "有关国防建设的行政法规，可以由国务院总理、中央军事委员会主席共同签署国务院、中央军事委员会令公布。",
       .relatedProvision, "第2款规定有关国防建设的行政法规可共同签署发布。"⟩]
     conclusion := "一般行政法规仅由总理签署国务院令公布；有关国防建设的行政法规既可由总理单独签署，也可由总理与中央军委主席共同签署公布。"
     scopeNote := "非国防建设行政法规不得使用国务院与中央军委联合令。" },
   [.stateCouncilOrderByPremier, .jointStateCouncilCmcOrder]⟩

@[legal_model] def adminRegPromulgationOrderTerms :
    LegalModel.EnumerationMapping adminRegPromulgationOrders :=
  { entries := [
      ("由总理签署国务院令公布", [.stateCouncilOrderByPremier]),
      ("由国务院总理、中央军事委员会主席共同签署国务院、中央军事委员会令公布", [.jointStateCouncilCmcOrder])
    ] }

@[legal_model] def art77OrderAuthorized :
    LegalModel (FactStatus → AdminRegPromulgationOrder → FactStatus) :=
  ⟨{ source := adminRegPromulgationOrders.reading.source
     methods := [.literal, .systematic]
     supporting := adminRegPromulgationOrders.reading.supporting
     conclusion := "总理签署国务院令对各类行政法规均有效；共同签署国务院、中央军委令仅在有关国防建设的行政法规时合法。"
     scopeNote := "反映第2款“可以”所赋予的国防建设专题选择权。"
     externalFacts := ["该行政法规是否属于有关国防建设的行政法规。"] },
   fun isNationalDefense order => match order with
     | .stateCouncilOrderByPremier => .established
     | .jointStateCouncilCmcOrder => isNationalDefense⟩

theorem art77_joint_order_restricted_to_defense (d : FactStatus) :
    art77OrderAuthorized.expected d .stateCouncilOrderByPremier = .established ∧
    art77OrderAuthorized.expected .negated .jointStateCouncilCmcOrder = .negated ∧
    art77OrderAuthorized.expected .established .jointStateCouncilCmcOrder = .established := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 第78条：行政法规刊载载体与国务院公报标准文本 -/

@[legal_model, legal_non_action] inductive AdminRegMedium where
  | stateCouncilGazette
  | govLegalInfoWebsite
  | nationalNewspaper
  deriving DecidableEq, Repr

@[legal_model] def adminRegMedia : LegalModel (List AdminRegMedium) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 78) "1"
       "行政法规签署公布后，及时在国务院公报和中国政府法制信息网以及在全国范围内发行的报纸上刊载。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 78) "2"
       "在国务院公报上刊登的行政法规文本为标准文本。",
       .relatedProvision, "第2款确立国务院公报文本的唯一标准文本地位。"⟩]
     conclusion := "行政法规须在国务院公报、中国政府法制信息网及全国发行报纸刊载，以国务院公报文本为标准文本。"
     scopeNote := "标准文本规则与第62条（法律）和第97条（规章）分别对应。" },
   [.stateCouncilGazette, .govLegalInfoWebsite, .nationalNewspaper]⟩

@[legal_model] def adminRegMediumTerms : LegalModel.EnumerationMapping adminRegMedia :=
  { entries := [
      ("国务院公报", [.stateCouncilGazette]),
      ("中国政府法制信息网", [.govLegalInfoWebsite]),
      ("在全国范围内发行的报纸", [.nationalNewspaper])
    ] }

@[legal_model] def art78IsStandardText : LegalModel (AdminRegMedium → Bool) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 78) "2"
       "在国务院公报上刊登的行政法规文本为标准文本。"
     methods := [.literal]
     conclusion := "仅国务院公报刊登的行政法规文本为标准文本。"
     scopeNote := "中国政府法制信息网与全国发行报纸用于及时公开传播。" },
   fun m => m == .stateCouncilGazette⟩

theorem art78_only_state_council_gazette_standard (m : AdminRegMedium) :
    art78IsStandardText.expected m = true ↔ m = .stateCouncilGazette := by
  cases m <;> decide

/-! ## 第79条：国务院改革试点暂时调整或者暂时停止适用行政法规部分规定 -/

@[legal_model] structure StateCouncilPilotFacts where
  issuer : OrgId
  reformDevelopmentNeed : FactStatus
  specificMatterSpecified : FactStatus
  periodAndScopeSpecified : FactStatus
  partialAdminRegProvisionsOnly : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art79AdminRegPilotAdjustment :
    LegalModel (StateCouncilPilotFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 79) "1"
       "国务院可以根据改革发展的需要，决定就行政管理等领域的特定事项，在规定期限和范围内暂时调整或者暂时停止适用行政法规的部分规定。"
     methods := [.literal]
     conclusion := "仅国务院可基于改革发展需要，就特定事项在规定期限和范围内暂时调整或停止适用行政法规的部分规定。"
     scopeNote := "国务院无权借本条暂时调整或停止适用全国人大及其常委会制定的法律（法律调整见第16条）。"
     externalFacts := ["决定机关身份、改革发展需要、特定事项、规定期限范围及仅涉行政法规部分规定。"] },
   fun f => FactStatus.all [FactStatus.ofBool (f.issuer == stateCouncilOrgId),
     f.reformDevelopmentNeed, f.specificMatterSpecified,
     f.periodAndScopeSpecified, f.partialAdminRegProvisionsOnly]⟩

theorem art79_requires_state_council_and_bounded_scope (f : StateCouncilPilotFacts)
    (h : f.issuer ≠ stateCouncilOrgId) :
    art79AdminRegPilotAdjustment.expected f = .negated := by
  have hb : (f.issuer == stateCouncilOrgId) = false := beq_eq_false_iff_ne.mpr h
  simp [art79AdminRegPilotAdjustment, hb, FactStatus.ofBool, FactStatus.all, FactStatus.and]

end CnLaw.Semantics.Constitutional.LegislationLaw.AdministrativeRegulations

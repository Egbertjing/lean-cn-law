import CnLaw.Semantics.Constitutional.Legislation.Editions
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国立法法》总则与国家立法权（第1至10条、第14至16条）

对应 2023 年第二次修正文本（2023-03-13 修正，2023-03-15 施行，语料 `corpus/legislation_law.md`）。
本模块按条建模第一章总则（适用范围与分级适用、立法基本原则与规范质量要件）及第二章第一节
尚未登记的立法权限条文（全国人大与常委会立法权分工、闭会期间部分补充修改边界、授权立法终止、
禁止转授以及改革试点暂时调整或停止适用法律规定）。第11至13条已由同法律专题
`CnLaw.Semantics.Constitutional.Legislation.CompetenceReview` 覆盖，本模块不重复登记。

所有待证事实均采用三态 `FactStatus`（已核定成立 / 已核定否定 / 事实未决），不将未查明事实塌缩为否定。
-/
namespace CnLaw.Semantics.Constitutional.LegislationLaw.GeneralAndAuthority

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitutional.Legislation.Editions
open CnLaw.Semantics.OrganizationAuthority

/-! ## 第1条：立法目的与宪法依据 -/

/-- 第1条规定的立法目的与宪法依据要件。 -/
@[legal_model] structure LegislativePurposeFacts where
  constitutionalBasis : FactStatus
  standardizeActivity : FactStatus
  improveQuality : FactStatus
  safeguardDemocracy : FactStatus
  ruleOfLawGoal : FactStatus
  deriving DecidableEq, Repr

/-- 第1条：规范立法活动、健全国家立法制度并以宪法为制定依据。 -/
@[legal_model] def legislativePurpose : LegalModel (LegislativePurposeFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 1) "1"
       "为了规范立法活动，健全国家立法制度，提高立法质量，完善中国特色社会主义法律体系，发挥立法的引领和推动作用，保障和发展社会主义民主，全面推进依法治国，建设社会主义法治国家，根据宪法，制定本法。"
     methods := [.literal]
     conclusion := "立法活动须具备宪法依据并契合规范立法、提升质量、保障民主与法治建设目标。"
     scopeNote := "仅刻画总则目的与宪法依据的规范核对框架，不代替具体合宪性审查结论。"
     externalFacts := ["待审查立法活动是否具有宪法依据及各项立法目的要素的核定结果。"] },
   fun f => FactStatus.all [f.constitutionalBasis, f.standardizeActivity, f.improveQuality,
     f.safeguardDemocracy, f.ruleOfLawGoal]⟩

theorem art1_purpose_requires_constitutional_basis (f : LegislativePurposeFacts) :
    legislativePurpose.expected f = .established ↔
      f.constitutionalBasis = .established ∧
      f.standardizeActivity = .established ∧
      f.improveQuality = .established ∧
      f.safeguardDemocracy = .established ∧
      f.ruleOfLawGoal = .established := by
  simp only [legislativePurpose, FactStatus.all_eq_established_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]

/-! ## 第2条：本法适用范围与规章分级适用 -/

/-- 第2条区分直接适用本法与依照有关规定执行的规范性文件类别。 -/
@[legal_model, legal_non_action] inductive NormScopeCategory where
  | nationalLaw
  | administrativeRegulation
  | localRegulation
  | autonomousOrSeparateRegulation
  | departmentalRule
  | localGovernmentRule
  deriving DecidableEq, Repr

@[legal_model] def normScopeCategories : LegalModel (List NormScopeCategory) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 2) "1"
       "法律、行政法规、地方性法规、自治条例和单行条例的制定、修改和废止，适用本法。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 2) "2"
       "国务院部门规章和地方政府规章的制定、修改和废止，依照本法的有关规定执行。",
       .relatedProvision, "第二款补充国务院部门规章与地方政府规章两类。"⟩]
     conclusion := "第2条将六类规范性文件分为第一款直接适用与第二款依照有关规定执行两个层级。"
     scopeNote := "军事法规、军事规章、监察法规及司法解释另见附则第117至119条。" },
   [.nationalLaw, .administrativeRegulation, .localRegulation,
    .autonomousOrSeparateRegulation, .departmentalRule, .localGovernmentRule]⟩

@[legal_model] def normScopeCategoryTerms : LegalModel.EnumerationMapping normScopeCategories :=
  { entries := [
      ("法律", [.nationalLaw]),
      ("行政法规", [.administrativeRegulation]),
      ("地方性法规", [.localRegulation]),
      ("自治条例和单行条例", [.autonomousOrSeparateRegulation]),
      ("国务院部门规章", [.departmentalRule]),
      ("地方政府规章", [.localGovernmentRule])
    ] }

/-- 第2条的立法行为类别（制定、修改、废止）。 -/
@[legal_model, legal_non_action] inductive NormLifecycleStage where
  | enactment
  | amendment
  | repeal
  deriving DecidableEq, Repr

@[legal_model] def normLifecycleStages : LegalModel (List NormLifecycleStage) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 2) "1"
       "法律、行政法规、地方性法规、自治条例和单行条例的制定、修改和废止，适用本法。"
     methods := [.literal]
     conclusion := "本法覆盖规范性文件的制定、修改和废止三个环节。"
     scopeNote := "不包括未经法定程序的一般内部工作文件。" },
   [.enactment, .amendment, .repeal]⟩

@[legal_model] def normLifecycleStageTerms : LegalModel.EnumerationMapping normLifecycleStages :=
  { entries := [("制定", [.enactment]), ("修改", [.amendment]), ("废止", [.repeal])] }

/-- 第2条适用模式判定：第一款直接适用本法（`true`），第二款依照有关规定执行（`false`）。 -/
@[legal_model] def directApplicationTier : LegalModel (NormScopeCategory → NormLifecycleStage → Bool) :=
  ⟨{ source := normScopeCategories.reading.source
     methods := [.literal, .systematic]
     supporting := normScopeCategories.reading.supporting
     conclusion := "法律、行政法规、地方性法规、自治条例和单行条例直接适用本法；部门规章与地方政府规章依照有关规定执行。"
     scopeNote := "反映第一款与第二款的分级适用结构；规章具体规则另见第四章第二节及第五章。" },
   fun cat _ => match cat with
     | .nationalLaw | .administrativeRegulation | .localRegulation
     | .autonomousOrSeparateRegulation => true
     | .departmentalRule | .localGovernmentRule => false⟩

theorem art2_rules_use_relevant_provisions_tier (stage : NormLifecycleStage) :
    directApplicationTier.expected .nationalLaw stage = true ∧
    directApplicationTier.expected .administrativeRegulation stage = true ∧
    directApplicationTier.expected .localRegulation stage = true ∧
    directApplicationTier.expected .autonomousOrSeparateRegulation stage = true ∧
    directApplicationTier.expected .departmentalRule stage = false ∧
    directApplicationTier.expected .localGovernmentRule stage = false := by
  cases stage <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 第3至9条：立法指导思想、宪法符合性、全过程人民民主、科学立法与改革法治统一 -/

/-- 第3条：坚持党的领导与指导思想、法治体系建设要件。 -/
@[legal_model] structure PartyGuidanceFacts where
  partyLeadership : FactStatus
  guidingIdeology : FactStatus
  socialistRuleOfLawSystem : FactStatus
  modernizationOnRuleOfLawTrack : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def partyGuidancePrinciple : LegalModel (PartyGuidanceFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 3) "1"
       "立法应当坚持中国共产党的领导，坚持以马克思列宁主义、毛泽东思想、邓小平理论、“三个代表”重要思想、科学发展观、习近平新时代中国特色社会主义思想为指导，推进中国特色社会主义法治体系建设，保障在法治轨道上全面建设社会主义现代化国家。"
     methods := [.literal]
     conclusion := "第3条要求立法坚持党的领导、遵循法定指导思想并服务法治体系和现代化建设。"
     scopeNote := "属总则性指导原则，具体审查标准须结合立法实践另行核定。"
     externalFacts := ["各项指导原则要素的核定状态。"] },
   fun f => FactStatus.all [f.partyLeadership, f.guidingIdeology,
     f.socialistRuleOfLawSystem, f.modernizationOnRuleOfLawTrack]⟩

theorem art3_guidance_conjunction (f : PartyGuidanceFacts) :
    partyGuidancePrinciple.expected f = .established ↔
      f.partyLeadership = .established ∧ f.guidingIdeology = .established ∧
      f.socialistRuleOfLawSystem = .established ∧ f.modernizationOnRuleOfLawTrack = .established := by
  simp only [partyGuidancePrinciple, FactStatus.all_eq_established_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]

/-- 第4条：经济建设中心、改革开放与新发展理念要件。 -/
@[legal_model] structure DevelopmentPrincipleFacts where
  economicConstructionCenter : FactStatus
  reformAndOpeningUp : FactStatus
  newDevelopmentPhilosophy : FactStatus
  chineseModernization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def developmentPrinciple : LegalModel (DevelopmentPrincipleFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 4) "1"
       "立法应当坚持以经济建设为中心，坚持改革开放，贯彻新发展理念，保障以中国式现代化全面推进中华民族伟大复兴。"
     methods := [.literal]
     conclusion := "第4条将经济建设、改革开放、新发展理念与中国式现代化列为立法发展原则。"
     scopeNote := "2023年修法由原第3条拆分形成独立条文（沿革见 LegislativePrinciples）。"
     externalFacts := ["立法项目与四项发展导向要素的契合评估。"] },
   fun f => FactStatus.all [f.economicConstructionCenter, f.reformAndOpeningUp,
     f.newDevelopmentPhilosophy, f.chineseModernization]⟩

theorem art4_development_principle_conjunction (f : DevelopmentPrincipleFacts) :
    developmentPrinciple.expected f = .established ↔
      f.economicConstructionCenter = .established ∧ f.reformAndOpeningUp = .established ∧
      f.newDevelopmentPhilosophy = .established ∧ f.chineseModernization = .established := by
  simp only [developmentPrinciple, FactStatus.all_eq_established_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]

/-- 第5条：合宪性、法定权限程序、整体利益与法制统一要件。 -/
@[legal_model] structure ConstitutionalLegalityFacts where
  conformsToConstitutionTextPrinciplesSpirit : FactStatus
  withinStatutoryCompetence : FactStatus
  followsStatutoryProcedure : FactStatus
  nationalOverallInterest : FactStatus
  preservesLegalSystemUnity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def constitutionalLegalityPrinciple :
    LegalModel (ConstitutionalLegalityFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 5) "1"
       "立法应当符合宪法的规定、原则和精神，依照法定的权限和程序，从国家整体利益出发，维护社会主义法制的统一、尊严、权威。"
     methods := [.literal]
     conclusion := "第5条要求同时满足宪法符合性（规定、原则和精神）、法定权限、法定程序、国家整体利益及法制统一。"
     scopeNote := "任一要件被否定即不符合第5条；具体撤销与备案审查见第五章。"
     externalFacts := ["合宪性审查、权限审查、程序审查及整体利益评估结论。"] },
   fun f => FactStatus.all [f.conformsToConstitutionTextPrinciplesSpirit,
     f.withinStatutoryCompetence, f.followsStatutoryProcedure,
     f.nationalOverallInterest, f.preservesLegalSystemUnity]⟩

theorem art5_legality_fails_on_competence_or_procedure_defect
    (c p n u : FactStatus) :
    constitutionalLegalityPrinciple.expected ⟨c, .negated, p, n, u⟩ = .negated ∧
    constitutionalLegalityPrinciple.expected ⟨c, p, .negated, n, u⟩ = .negated := by
  cases c <;> cases p <;> cases n <;> cases u <;> decide

/-- 第6条：全过程人民民主、人权保障、立法公开与公众参与要件。 -/
@[legal_model] structure DemocraticLegislationFacts where
  wholeProcessPeoplesDemocracy : FactStatus
  respectsHumanRights : FactStatus
  promotesFairnessAndJustice : FactStatus
  reflectsPeoplesWill : FactStatus
  legislativeOpenness : FactStatus
  multiChannelParticipation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def democraticLegislationPrinciple :
    LegalModel (DemocraticLegislationFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 6) "1"
       "立法应当坚持和发展全过程人民民主，尊重和保障人权，保障和促进社会公平正义。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 6) "2"
       "立法应当体现人民的意志，发扬社会主义民主，坚持立法公开，保障人民通过多种途径参与立法活动。",
       .relatedProvision, "第二款明定人民意志、立法公开与多途径参与要件。"⟩]
     conclusion := "第6条将全过程人民民主、人权与公平正义保障及立法公开、多途径参与结合为民主立法准则。"
     scopeNote := "具体公开征求意见与听证、论证程序另见第39、40、74条。"
     externalFacts := ["民主立法及公开参与各项要件的核定状态。"] },
   fun f => FactStatus.all [f.wholeProcessPeoplesDemocracy, f.respectsHumanRights,
     f.promotesFairnessAndJustice, f.reflectsPeoplesWill,
     f.legislativeOpenness, f.multiChannelParticipation]⟩

theorem art6_democracy_requires_openness_and_participation (f : DemocraticLegislationFacts) :
    democraticLegislationPrinciple.expected f = .established →
      f.legislativeOpenness = .established ∧ f.multiChannelParticipation = .established := by
  intro h
  simp only [democraticLegislationPrinciple, FactStatus.all_eq_established_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- 第7条：科学立法与规范明确可执行要件。 -/
@[legal_model] structure ScientificLegislationFacts where
  groundedInReality : FactStatus
  fitsDevelopmentAndReform : FactStatus
  rationalRightsAndDuties : FactStatus
  rationalPowersAndResponsibilities : FactStatus
  clearAndSpecific : FactStatus
  targetedAndExecutable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def scientificLegislationPrinciple :
    LegalModel (ScientificLegislationFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 7) "1"
       "立法应当从实际出发，适应经济社会发展和全面深化改革的要求，科学合理地规定公民、法人和其他组织的权利与义务、国家机关的权力与责任。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 7) "2"
       "法律规范应当明确、具体，具有针对性和可执行性。",
       .relatedProvision, "第二款设定法律规范明确、具体、有针对性与可执行的质量标准。"⟩]
     conclusion := "第7条要求权利义务与权力责任配置科学合理，且法律规范明确、具体、具有针对性和可执行性。"
     scopeNote := "本条不直接宣告模糊规范无效，但为立法评估与审查提供质量基准。"
     externalFacts := ["规范明确性、可执行性及权责配置合理性的实务评估。"] },
   fun f => FactStatus.all [f.groundedInReality, f.fitsDevelopmentAndReform,
     f.rationalRightsAndDuties, f.rationalPowersAndResponsibilities,
     f.clearAndSpecific, f.targetedAndExecutable]⟩

theorem art7_norm_quality_requires_executability (f : ScientificLegislationFacts) :
    scientificLegislationPrinciple.expected f = .established →
      f.clearAndSpecific = .established ∧ f.targetedAndExecutable = .established := by
  intro h
  simp only [scientificLegislationPrinciple, FactStatus.all_eq_established_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- 第8条：社会主义核心价值观、德法结合与中华民族共同体意识要件。 -/
@[legal_model] structure CoreValuesFacts where
  socialistCoreValues : FactStatus
  lawAndVirtueCombined : FactStatus
  chineseNationalCommunity : FactStatus
  spiritualCivilization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def coreValuesPrinciple : LegalModel (CoreValuesFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 8) "1"
       "立法应当倡导和弘扬社会主义核心价值观，坚持依法治国和以德治国相结合，铸牢中华民族共同体意识，推动社会主义精神文明建设。"
     methods := [.literal]
     conclusion := "第8条将核心价值观、依法治国与以德治国结合、中华民族共同体意识及精神文明建设确立为立法价值导向。"
     scopeNote := "属价值指引条款，不替代法律责任的法定构成要件。"
     externalFacts := ["立法内容与四项价值导向要素的一致性核定。"] },
   fun f => FactStatus.all [f.socialistCoreValues, f.lawAndVirtueCombined,
     f.chineseNationalCommunity, f.spiritualCivilization]⟩

theorem art8_core_values_conjunction (f : CoreValuesFacts) :
    coreValuesPrinciple.expected f = .established ↔
      f.socialistCoreValues = .established ∧ f.lawAndVirtueCombined = .established ∧
      f.chineseNationalCommunity = .established ∧ f.spiritualCivilization = .established := by
  simp only [coreValuesPrinciple, FactStatus.all_eq_established_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]

/-- 第9条：在法治下推进改革与在改革中完善法治相统一要件。 -/
@[legal_model] structure ReformRuleOfLawFacts where
  adaptsToReformNeeds : FactStatus
  reformUnderRuleOfLaw : FactStatus
  improveLawThroughReform : FactStatus
  guidesAndSafeguardsReform : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def reformRuleOfLawPrinciple : LegalModel (ReformRuleOfLawFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 9) "1"
       "立法应当适应改革需要，坚持在法治下推进改革和在改革中完善法治相统一，引导、推动、规范、保障相关改革，发挥法治在国家治理体系和治理能力现代化中的重要作用。"
     methods := [.literal]
     conclusion := "第9条要求改革与法治双向统一；具体改革授权暂停或调整法律适用须另符合第16条。"
     scopeNote := "总则原则不单独授予突破现行法律的权力，改革试点授权见第16条与第79条。"
     externalFacts := ["立法与改革需求的衔接核定状态。"] },
   fun f => FactStatus.all [f.adaptsToReformNeeds, f.reformUnderRuleOfLaw,
     f.improveLawThroughReform, f.guidesAndSafeguardsReform]⟩

theorem art9_reform_unity_requires_both_axes (f : ReformRuleOfLawFacts) :
    reformRuleOfLawPrinciple.expected f = .established →
      f.reformUnderRuleOfLaw = .established ∧ f.improveLawThroughReform = .established := by
  intro h
  simp only [reformRuleOfLawPrinciple, FactStatus.all_eq_established_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  exact ⟨h.2.1, h.2.2.1⟩

/-! ## 第10条：全国人大及其常委会国家立法权分工与授权 -/

/-- 第10条第1款：行使国家立法权的两个中央机关。 -/
@[legal_model] def nationalLegislativeOrgans : LegalModel (List OrgId) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 10) "1"
       "全国人民代表大会和全国人民代表大会常务委员会根据宪法规定行使国家立法权。"
     methods := [.literal]
     conclusion := "国家立法权由全国人民代表大会和全国人民代表大会常务委员会行使。"
     scopeNote := "复用宪法具名中央机关身份，具体分工见本条第2至4款。" },
   [npcOrgId, npcscOrgId]⟩

@[legal_model] def nationalLegislativeOrganTerms :
    LegalModel.EnumerationMapping nationalLegislativeOrgans :=
  { entries := [
      ("全国人民代表大会", [npcOrgId]),
      ("全国人民代表大会常务委员会", [npcscOrgId])
    ] }

@[legal_model, legal_organization_use] def nationalLegislativeOrganRefs :
    OrganizationReferences nationalLegislativeOrganTerms :=
  ⟨fun id => some (.organization id)⟩

/-- 第10条第2至4款：国家立法权四类立法事项类型。 -/
@[legal_model, legal_non_action] inductive NationalLawSubject where
  | criminalBasicLaw
  | civilBasicLaw
  | stateOrganBasicLaw
  | otherBasicLaw
  | nonBasicLaw
  | recessPartialAmendmentToNpcLaw
  | npcDelegatedLaw
  deriving DecidableEq, Repr

@[legal_model] def nationalLawSubjects : LegalModel (List NationalLawSubject) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 10) "2"
       "全国人民代表大会制定和修改刑事、民事、国家机构的和其他的基本法律。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 10) "3"
         "全国人民代表大会常务委员会制定和修改除应当由全国人民代表大会制定的法律以外的其他法律；在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改，但是不得同该法律的基本原则相抵触。",
         .relatedProvision, "第3款规定其他法律及闭会期间部分补充修改。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 10) "4"
         "全国人民代表大会可以授权全国人民代表大会常务委员会制定相关法律。",
         .relatedProvision, "第4款规定全国人大授权常委会制定相关法律。"⟩]
     conclusion := "第10条区分四类基本法律、其他法律、闭会期间对全国人大法律的部分补充修改以及授权常委会制定的相关法律。"
     scopeNote := "具体某部法律是否属于基本法律需结合宪法与立法实践认定。" },
   [.criminalBasicLaw, .civilBasicLaw, .stateOrganBasicLaw, .otherBasicLaw,
    .nonBasicLaw, .recessPartialAmendmentToNpcLaw, .npcDelegatedLaw]⟩

@[legal_model] def nationalLawSubjectTerms : LegalModel.EnumerationMapping nationalLawSubjects :=
  { entries := [
      ("刑事", [.criminalBasicLaw]),
      ("民事", [.civilBasicLaw]),
      ("国家机构的", [.stateOrganBasicLaw]),
      ("其他的基本法律", [.otherBasicLaw]),
      ("其他法律", [.nonBasicLaw]),
      ("部分补充和修改", [.recessPartialAmendmentToNpcLaw]),
      ("相关法律", [.npcDelegatedLaw])
    ] }

/-- 第10条权限核验输入。 -/
@[legal_model] structure Art10CompetenceInput where
  actor : OrgId
  subject : NationalLawSubject
  npcInRecess : FactStatus
  consistentWithBasicPrinciples : FactStatus
  npcDelegationGranted : FactStatus
  deriving DecidableEq, Repr

/-- 第10条：全国人大与常委会立法权限判定。 -/
@[legal_model] def art10Competence : LegalModel (Art10CompetenceInput → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 10) "3"
       "全国人民代表大会常务委员会制定和修改除应当由全国人民代表大会制定的法律以外的其他法律；在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改，但是不得同该法律的基本原则相抵触。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 10) "2"
         "全国人民代表大会制定和修改刑事、民事、国家机构的和其他的基本法律。",
         .relatedProvision, "第2款确定全国人大对基本法律的制定和修改权。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 10) "4"
         "全国人民代表大会可以授权全国人民代表大会常务委员会制定相关法律。",
         .relatedProvision, "第4款确定全国人大向常委会的专门立法授权。"⟩]
     conclusion := "全国人大可制定修改四类基本法律；常委会可制定修改其他法律，闭会期间对全国人大法律作部分补充修改不得抵触基本原则，并可依全国人大授权制定相关法律。"
     scopeNote := "仅核对第10条所列两机关权限边界；其余机关不享有国家立法权。"
     externalFacts := ["是否处于全国人大闭会期间、是否抵触原法律基本原则、是否已获全国人大授权。"] },
   fun i =>
     if i.actor == npcOrgId then
       match i.subject with
       | .criminalBasicLaw | .civilBasicLaw | .stateOrganBasicLaw | .otherBasicLaw => .established
       | .nonBasicLaw | .recessPartialAmendmentToNpcLaw | .npcDelegatedLaw => .negated
     else if i.actor == npcscOrgId then
       match i.subject with
       | .criminalBasicLaw | .civilBasicLaw | .stateOrganBasicLaw | .otherBasicLaw => .negated
       | .nonBasicLaw => .established
       | .recessPartialAmendmentToNpcLaw => i.npcInRecess.and i.consistentWithBasicPrinciples
       | .npcDelegatedLaw => i.npcDelegationGranted
     else .negated⟩

theorem art10_npcsc_recess_amendment_iff (recess consistent deleg : FactStatus) :
    art10Competence.expected ⟨npcscOrgId, .recessPartialAmendmentToNpcLaw, recess, consistent, deleg⟩ =
      .established ↔ recess = .established ∧ consistent = .established := by
  simp [art10Competence, npcOrgId, npcscOrgId, FactStatus.and_eq_established_iff]

theorem art10_npcsc_cannot_enact_basic_law_without_delegation (recess consistent deleg : FactStatus) :
    art10Competence.expected ⟨npcscOrgId, .criminalBasicLaw, recess, consistent, deleg⟩ = .negated ∧
    art10Competence.expected ⟨npcscOrgId, .civilBasicLaw, recess, consistent, deleg⟩ = .negated := by
  exact ⟨rfl, rfl⟩

/-! ## 第14条：授权立法事项条件成熟后制定法律与授权终止 -/

/-- 第14条：实践检验成熟触发及时立法，法律制定后相应授权自动终止。 -/
@[legal_model] structure DelegationLifecycleState where
  testedByPractice : FactStatus
  conditionsMature : FactStatus
  nationalLawEnacted : FactStatus
  deriving DecidableEq, Repr

/-- 第14条返回 `(应当及时制定法律, 相应立法事项的授权已终止)`。 -/
@[legal_model] def delegationMaturityAndTermination :
    LegalModel (DelegationLifecycleState → FactStatus × FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 14) "1"
       "授权立法事项，经过实践检验，制定法律的条件成熟时，由全国人民代表大会及其常务委员会及时制定法律。法律制定后，相应立法事项的授权终止。"
     methods := [.literal]
     conclusion := "须同时经过实践检验且条件成熟才触发及时制定法律；一旦法律制定，相应授权即终止。"
     scopeNote := "仅判断授权终止的法定条件；法律制定后原行政法规的废止或修改另按程序办理。"
     externalFacts := ["是否经过实践检验、制定法律条件是否成熟、相应法律是否已经制定。"] },
   fun s => (s.testedByPractice.and s.conditionsMature, s.nationalLawEnacted)⟩

theorem art14_enacted_law_terminates_delegation (tested mature : FactStatus) :
    (delegationMaturityAndTermination.expected ⟨tested, mature, .established⟩).2 = .established ∧
    ((delegationMaturityAndTermination.expected ⟨tested, mature, .negated⟩).1 = .established ↔
      tested = .established ∧ mature = .established) := by
  simp [delegationMaturityAndTermination, FactStatus.and_eq_established_iff]

/-! ## 第15条：被授权机关严格依决定行权与禁止转授 -/

/-- 第15条：严格按授权决定行使权力，且绝对禁止将授予权力转授给其他机关。 -/
@[legal_model] structure DelegatedExerciseFacts where
  strictlyWithinDecision : FactStatus
  subdelegatedToOtherOrgan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def delegatedPowerCompliance : LegalModel (DelegatedExerciseFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 15) "1"
       "被授权机关应当严格按照授权决定行使被授予的权力。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 15) "2"
       "被授权机关不得将被授予的权力转授给其他机关。",
       .relatedProvision, "第2款设定绝对禁止转授红线。"⟩]
     conclusion := "被授权机关行权合法须同时满足严格遵守授权决定且未将权力转授其他机关。"
     scopeNote := "越权或转授的撤销后果另见第108条第7项。"
     externalFacts := ["是否严格在授权决定范围内行使权力、是否存在转授行为。"] },
   fun f => f.strictlyWithinDecision.and f.subdelegatedToOtherOrgan.not⟩

theorem art15_subdelegation_invalidates_exercise (strict : FactStatus) :
    delegatedPowerCompliance.expected ⟨strict, .established⟩ = .negated := by
  cases strict <;> rfl

theorem art15_compliance_iff (strict subdeleg : FactStatus) :
    delegatedPowerCompliance.expected ⟨strict, subdeleg⟩ = .established ↔
      strict = .established ∧ subdeleg = .negated := by
  cases strict <;> cases subdeleg <;> decide

/-! ## 第16条：改革试点暂时调整或者暂时停止适用法律部分规定 -/

/-- 第16条第2款：改革试点后续三类法定处置路径。 -/
@[legal_model, legal_non_action] inductive ReformPilotFollowUp where
  | amendRelevantLaw
  | extendAuthorizationPeriod
  | restoreStatutoryProvision
  deriving DecidableEq, Repr

@[legal_model] def reformPilotFollowUps : LegalModel (List ReformPilotFollowUp) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 16) "2"
       "暂时调整或者暂时停止适用法律的部分规定的事项，实践证明可行的，由全国人民代表大会及其常务委员会及时修改有关法律；修改法律的条件尚不成熟的，可以延长授权的期限，或者恢复施行有关法律规定。"
     methods := [.literal]
     conclusion := "试点后续分为实践可行时及时修法，以及修法条件尚不成熟时延长授权期限或恢复施行原规定。"
     scopeNote := "不替代具体试点授权决定的期限与地域范围审查。" },
   [.amendRelevantLaw, .extendAuthorizationPeriod, .restoreStatutoryProvision]⟩

@[legal_model] def reformPilotFollowUpTerms :
    LegalModel.EnumerationMapping reformPilotFollowUps :=
  { entries := [
      ("及时修改有关法律", [.amendRelevantLaw]),
      ("延长授权的期限", [.extendAuthorizationPeriod]),
      ("恢复施行有关法律规定", [.restoreStatutoryProvision])
    ] }

/-- 第16条第1款：改革试点授权决定的合法要件。 -/
@[legal_model] structure ReformPilotDecisionFacts where
  issuer : OrgId
  reformDevelopmentNeed : FactStatus
  specificMatterSpecified : FactStatus
  periodAndScopeSpecified : FactStatus
  partialProvisionsOnly : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def reformPilotAuthorization :
    LegalModel (ReformPilotDecisionFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 16) "1"
       "全国人民代表大会及其常务委员会可以根据改革发展的需要，决定就特定事项授权在规定期限和范围内暂时调整或者暂时停止适用法律的部分规定。"
     methods := [.literal]
     conclusion := "仅全国人大或其常委会可基于改革发展需要，就特定事项在规定期限与范围内授权暂时调整或停用法律部分规定。"
     scopeNote := "国务院对行政法规的同类授权见第79条；本条不得用于无期限或全法停止适用。"
     externalFacts := ["授权机关身份、改革发展需要、特定事项界定、期限范围及仅涉部分规定的核定状态。"] },
   fun f =>
     let actorOk := FactStatus.ofBool (f.issuer == npcOrgId || f.issuer == npcscOrgId)
     FactStatus.all [actorOk, f.reformDevelopmentNeed, f.specificMatterSpecified,
       f.periodAndScopeSpecified, f.partialProvisionsOnly]⟩

/-- 第16条第2款：按实践证明是否可行及修法条件是否成熟判断可选后续路径。 -/
@[legal_model] def reformPilotFollowUpAllowed :
    LegalModel (FactStatus → FactStatus → ReformPilotFollowUp → FactStatus) :=
  ⟨{ source := reformPilotFollowUps.reading.source
     methods := [.literal]
     conclusion := "实践证明可行时触发及时修改有关法律；修法条件尚不成熟时可延长授权期限或恢复施行原法律规定。"
     scopeNote := "延长授权期限与恢复施行均以修改法律条件尚不成熟为前提。"
     externalFacts := ["试点事项是否经实践证明可行、修改法律条件是否成熟。"] },
   fun provenFeasible amendMature action => match action with
     | .amendRelevantLaw => provenFeasible
     | .extendAuthorizationPeriod | .restoreStatutoryProvision => amendMature.not⟩

theorem art16_pilot_requires_npc_or_npcsc (f : ReformPilotDecisionFacts)
    (h : f.issuer ≠ npcOrgId ∧ f.issuer ≠ npcscOrgId) :
    reformPilotAuthorization.expected f = .negated := by
  have hb : (f.issuer == npcOrgId || f.issuer == npcscOrgId) = false := by
    simp [beq_eq_false_iff_ne, h.1, h.2]
  simp [reformPilotAuthorization, hb, FactStatus.ofBool, FactStatus.all, FactStatus.and]

theorem art16_followup_tracks_maturity (feasible : FactStatus) :
    reformPilotFollowUpAllowed.expected .established .established .amendRelevantLaw = .established ∧
    reformPilotFollowUpAllowed.expected feasible .negated .extendAuthorizationPeriod = .established ∧
    reformPilotFollowUpAllowed.expected feasible .negated .restoreStatutoryProvision = .established ∧
    reformPilotFollowUpAllowed.expected feasible .established .extendAuthorizationPeriod = .negated := by
  exact ⟨rfl, rfl, rfl, rfl⟩

example : art10Competence.expected ⟨npcOrgId, .criminalBasicLaw, .undetermined, .undetermined, .undetermined⟩ = .established := by decide
example : art10Competence.expected ⟨stateCouncilOrgId, .nonBasicLaw, .established, .established, .established⟩ = .negated := by decide

end CnLaw.Semantics.Constitutional.LegislationLaw.GeneralAndAuthority

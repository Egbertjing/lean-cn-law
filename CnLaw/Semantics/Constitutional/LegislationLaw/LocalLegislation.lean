import CnLaw.Semantics.Constitutional.Legislation.Editions
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国立法法》地方性法规、自治条例和单行条例（第80至81条、第83至90条）

对应 2023 年第二次修正文本（2023-03-13 修正，2023-03-15 施行，语料 `corpus/legislation_law.md`）。
本模块建模第四章第一节尚未覆盖的九条（第80、83至90条）并补充第81条设区的市地方性法规报批审查
期限程序模型与边界反例证明（第81条事项范围与第82条先行立法已由 `CompetenceReview` 覆盖）：
- **第81条报批期限不对称反例（反隐藏冲突）**：第81条第1款对省、自治区人大常委会“认为不抵触”情形
  设定明确的四个公历月批准期限（采用 `CnLaw.Kernel.TimePeriod`），但对“认为相抵触”情形未设定不批准
  决定期限（第81条第2款亦仅就同省政府规章抵触要求“作出处理决定”而无期限），本模块忠实建模两分支
  并证明抵触分支无静默法定终结期限（待法学复核定性）。
- **第84至85条**：经济特区法规（全国人大授权）、浦东新区法规（全国人大常委会授权）、海南自由贸易港
  法规（法律规定）三类授权路径及民族自治地方自治条例/单行条例分级报批与变通三道红线。
- **第86至90条**：特别重大事项大会通过保留、程序转致与统一审议报告、四类公布公告规则、地方公报
  标准文本及地方基层立法联系点。
-/
namespace CnLaw.Semantics.Constitutional.LegislationLaw.LocalLegislation

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Constitutional.Legislation.Editions
open CnLaw.Semantics.OrganizationAuthority

/-! ## 第80条：省级地方性法规制定权与不抵触前提 -/

@[legal_model] structure ProvincialRegulationFacts where
  enactedByProvincialPeopleCongressOrStandingCommittee : FactStatus
  fitsLocalConditionsAndActualNeeds : FactStatus
  noConflictWithConstitutionLawAdminReg : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art80ProvincialLocalRegulation :
    LegalModel (ProvincialRegulationFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 80) "1"
       "省、自治区、直辖市的人民代表大会及其常务委员会根据本行政区域的具体情况和实际需要，在不同宪法、法律、行政法规相抵触的前提下，可以制定地方性法规。"
     methods := [.literal]
     conclusion := "省级人大及其常委会制定地方性法规须符合本行政区域具体情况和实际需要，且不同宪法、法律、行政法规相抵触。"
     scopeNote := "不受第81条第1款设区的市四方面事项范围限制；法律保留事项另见第11条与第82条第2款。"
     externalFacts := ["主体资格、地方具体情况与实际需要、是否同上位法相抵触。"] },
   fun f => FactStatus.all [f.enactedByProvincialPeopleCongressOrStandingCommittee,
     f.fitsLocalConditionsAndActualNeeds, f.noConflictWithConstitutionLawAdminReg]⟩

theorem art80_conflict_with_superior_law_blocks (p n : FactStatus) :
    art80ProvincialLocalRegulation.expected ⟨p, n, .negated⟩ = .negated := by
  cases p <;> cases n <;> decide

/-! ## 第81条：设区的市地方性法规报批四个月批准期限与抵触分支无期限反例 -/

/-- 第81条第1款省、自治区人大常委会合法性审查的法定结论类型。 -/
@[legal_model, legal_non_action] inductive LegalityReviewFinding where
  | noConflict
  | conflictWithSuperiorNorm
  deriving DecidableEq, Repr

@[legal_model] def legalityReviewFindings : LegalModel (List LegalityReviewFinding) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 81) "1"
       "设区的市的人民代表大会及其常务委员会根据本市的具体情况和实际需要，在不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触的前提下，可以对城乡建设与管理、生态文明建设、历史文化保护、基层治理等方面的事项制定地方性法规，法律对设区的市制定地方性法规的事项另有规定的，从其规定。设区的市的地方性法规须报省、自治区的人民代表大会常务委员会批准后施行。省、自治区的人民代表大会常务委员会对报请批准的地方性法规，应当对其合法性进行审查，认为同宪法、法律、行政法规和本省、自治区的地方性法规不抵触的，应当在四个月内予以批准。"
     methods := [.literal]
     conclusion := "第81条第1款以“认为同宪法、法律、行政法规和本省、自治区的地方性法规不抵触”作为四个月批准义务的触发条件，与“相抵触”形成二分。"
     scopeNote := "同省政府规章抵触情形另见第81条第2款。" },
   [.noConflict, .conflictWithSuperiorNorm]⟩

@[legal_model] def legalityReviewFindingTerms :
    LegalModel.EnumerationMapping legalityReviewFindings :=
  { entries := [
      ("不抵触", [.noConflict]),
      ("相抵触", [.conflictWithSuperiorNorm])
    ] }

/-- 第81条第1款报批决定法定期限：仅“认为不抵触”分支存在自报批日起四个公历月
（`Ymd.addMonthsClamped? 4`）的明文批准期限；“认为相抵触”分支法条原文未设定不批准决定的法定终结期限，
忠实返回 `none`（反隐藏冲突铁律，不擅自补造四个月不批准期限）。 -/
@[legal_model] def art81ApprovalDecisionDeadline :
    LegalModel (Ymd → LegalityReviewFinding → Option Ymd) :=
  ⟨{ source := legalityReviewFindings.reading.source
     methods := [.literal]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 81) "2"
       "省、自治区的人民代表大会常务委员会在对报请批准的设区的市的地方性法规进行审查时，发现其同本省、自治区的人民政府的规章相抵触的，应当作出处理决定。",
       .relatedProvision, "第2款对同省政府规章抵触亦仅要求作出处理决定而未设定具体期限。"⟩]
     conclusion := "认为不抵触时法定期限为报批日加四个公历月（无对应日取月末）；认为相抵触时原文无不批准决定的法定终结期限（返回 none）。"
     scopeNote := "揭示第81条批准与不批准分支期限不对称的程序悬置风险，待法学专家定性（立法技术瑕疵或由地方立法条例填补的解释空白）。"
     assumptions := ["报批起算日须为有效公历日期；不作节假日顺延。"]
     externalFacts := ["省人大常委会收到报请批准之日及合法性审查初步结论。"] },
   fun submissionDate finding => match finding with
     | .noConflict => submissionDate.addMonthsClamped? 4
     | .conflictWithSuperiorNorm => none⟩

/-- 第81条报批期限不对称反例定理：任一有效报批日起，不抵触分支必有四个公历月的明确批准届满日，
而认为与上位法相抵触分支在立法法原文中无任何法定终结期限（`none`），程序可被无限期搁置。 -/
theorem art81_conflict_branch_has_no_statutory_deadline (sub : Ymd) (lim : Ymd)
    (hadd : sub.addMonthsClamped? 4 = some lim) :
    art81ApprovalDecisionDeadline.expected sub .noConflict = some lim ∧
    art81ApprovalDecisionDeadline.expected sub .conflictWithSuperiorNorm = none := by
  simp [art81ApprovalDecisionDeadline, hadd]

example : art81ApprovalDecisionDeadline.expected ⟨2024, 10, 31⟩ .noConflict = some ⟨2025, 2, 28⟩ ∧
    art81ApprovalDecisionDeadline.expected ⟨2024, 10, 31⟩ .conflictWithSuperiorNorm = none := by decide

/-- 第81条第3至5款：非豁免设区的市与自治州分步启动及既有较大市法规继续有效规则。 -/
@[legal_model] structure CityPhasingAndGrandfatherFacts where
  isProvincialCapitalSezOrApprovedLargerCity : Bool
  provincialNpcscFixedStartTime : FactStatus
  filedWithNpcscAndStateCouncil : FactStatus
  isPreExistingOutsideScope : Bool
  deriving DecidableEq, Repr

/-- 第81条第3至5款返回 `(具备启动制定资格, 既有超范围地方性法规继续有效)`。 -/
@[legal_model] def art81PhasingAndGrandfathering :
    LegalModel (CityPhasingAndGrandfatherFacts → FactStatus × FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 81) "3"
       "除省、自治区的人民政府所在地的市，经济特区所在地的市和国务院已经批准的较大的市以外，其他设区的市开始制定地方性法规的具体步骤和时间，由省、自治区的人民代表大会常务委员会综合考虑本省、自治区所辖的设区的市的人口数量、地域面积、经济社会发展情况以及立法需求、立法能力等因素确定，并报全国人民代表大会常务委员会和国务院备案。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 81) "4"
         "自治州的人民代表大会及其常务委员会可以依照本条第一款规定行使设区的市制定地方性法规的职权。自治州开始制定地方性法规的具体步骤和时间，依照前款规定确定。",
         .relatedProvision, "第4款规定自治州比照设区的市行使职权并依第3款确定启动步骤和时间。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 81) "5"
         "省、自治区的人民政府所在地的市，经济特区所在地的市和国务院已经批准的较大的市已经制定的地方性法规，涉及本条第一款规定事项范围以外的，继续有效。",
         .relatedProvision, "第5款确立原三类城市既有超范围地方性法规继续有效。"⟩]
     conclusion := "原三类城市直接具备启动资格且既有超范围法规继续有效；其余设区的市及自治州须由省级人大常委会确定启动时间并报全国人大常委会和国务院备案。"
     scopeNote := "仅核对启动步骤与存量继续有效规则，具体法规仍须个案报批。"
     externalFacts := ["城市类别、省级启动时间决定与双备案状态、是否属既有超范围法规。"] },
   fun f =>
     let startOk :=
       if f.isProvincialCapitalSezOrApprovedLargerCity then .established
       else f.provincialNpcscFixedStartTime.and f.filedWithNpcscAndStateCouncil
     let grandfathered :=
       FactStatus.ofBool (f.isProvincialCapitalSezOrApprovedLargerCity && f.isPreExistingOutsideScope)
     (startOk, grandfathered)⟩

theorem art81_non_exempt_city_needs_schedule_and_filing (s fl : FactStatus) (old : Bool) :
    (art81PhasingAndGrandfathering.expected ⟨false, s, fl, old⟩).1 = .established ↔
      s = .established ∧ fl = .established := by
  simp [art81PhasingAndGrandfathering, FactStatus.and_eq_established_iff]

/-! ## 第83条：区域协同立法 -/

@[legal_model] structure RegionalCoordinatedLegislationFacts where
  provincialOrMunicipalOrPrefectureLegislature : FactStatus
  regionalCoordinatedDevelopmentNeed : FactStatus
  enactedCollaboratively : FactStatus
  appliedWithinOwnOrDesignatedRegion : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art83RegionalCoordinatedLegislation :
    LegalModel (RegionalCoordinatedLegislationFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 83) "1"
       "省、自治区、直辖市和设区的市、自治州的人民代表大会及其常务委员会根据区域协调发展的需要，可以协同制定地方性法规，在本行政区域或者有关区域内实施。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 83) "2"
       "省、自治区、直辖市和设区的市、自治州可以建立区域协同立法工作机制。",
       .relatedProvision, "第2款规定可建立区域协同立法工作机制。"⟩]
     conclusion := "省级与设区的市、自治州人大及其常委会可根据区域协调发展需要协同制定地方性法规，并在本行政区域或有关区域内实施。"
     scopeNote := "协同制定仍须各自履行相应级别的法定通过、批准及备案程序。"
     externalFacts := ["参与主体资格、区域协调发展需要、协同制定状态及实施地域范围。"] },
   fun f => FactStatus.all [f.provincialOrMunicipalOrPrefectureLegislature,
     f.regionalCoordinatedDevelopmentNeed, f.enactedCollaboratively,
     f.appliedWithinOwnOrDesignatedRegion]⟩

theorem art83_regional_legislation_conjunction (p n c r : FactStatus) :
    art83RegionalCoordinatedLegislation.expected ⟨p, n, c, r⟩ = .established ↔
      p = .established ∧ n = .established ∧ c = .established ∧ r = .established := by
  cases p <;> cases n <;> cases c <;> cases r <;> decide

/-! ## 第84条：经济特区法规、浦东新区法规与海南自由贸易港法规 -/

@[legal_model, legal_non_action] inductive SpecialAuthorizedLocalReg where
  | specialEconomicZone
  | pudongNewArea
  | hainanFreeTradePort
  deriving DecidableEq, Repr

@[legal_model] def specialAuthorizedLocalRegs : LegalModel (List SpecialAuthorizedLocalReg) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 84) "1"
       "经济特区所在地的省、市的人民代表大会及其常务委员会根据全国人民代表大会的授权决定，制定法规，在经济特区范围内实施。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 84) "2"
         "上海市人民代表大会及其常务委员会根据全国人民代表大会常务委员会的授权决定，制定浦东新区法规，在浦东新区实施。",
         .relatedProvision, "第2款规定上海市人大及其常委会依全国人大常委会授权制定浦东新区法规。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 84) "3"
         "海南省人民代表大会及其常务委员会根据法律规定，制定海南自由贸易港法规，在海南自由贸易港范围内实施。",
         .relatedProvision, "第3款规定海南省人大及其常委会依法律规定制定海南自由贸易港法规。"⟩]
     conclusion := "第84条区分三类特殊授权法规，其上位授权来源分别为全国人大授权决定、全国人大常委会授权决定及法律直接规定，且均限各自特定区域实施。"
     scopeNote := "备案时均须说明变通情况（见第109条第5项）。" },
   [.specialEconomicZone, .pudongNewArea, .hainanFreeTradePort]⟩

@[legal_model] def specialAuthorizedLocalRegTerms :
    LegalModel.EnumerationMapping specialAuthorizedLocalRegs :=
  { entries := [
      ("经济特区", [.specialEconomicZone]),
      ("浦东新区法规", [.pudongNewArea]),
      ("海南自由贸易港法规", [.hainanFreeTradePort])
    ] }

@[legal_model] structure Art84AuthorizedRegFacts where
  kind : SpecialAuthorizedLocalReg
  hasNpcAuthorizationDecision : FactStatus
  hasNpcscAuthorizationDecision : FactStatus
  hasStatutoryAuthorization : FactStatus
  appliedOnlyInDesignatedZone : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art84SpecialAuthorizedRegValid :
    LegalModel (Art84AuthorizedRegFacts → FactStatus) :=
  ⟨{ source := specialAuthorizedLocalRegs.reading.source
     methods := [.literal, .systematic]
     supporting := specialAuthorizedLocalRegs.reading.supporting
     conclusion := "经济特区法规须全国人大授权决定，浦东新区法规须全国人大常委会授权决定，海南自贸港法规须法律规定，且均须限定在对应特区/新区/自贸港范围内实施。"
     scopeNote := "三类授权来源彼此不可混用。"
     externalFacts := ["授权来源核定状态及法规实施地域范围。"] },
   fun f =>
     let authOk := match f.kind with
       | .specialEconomicZone => f.hasNpcAuthorizationDecision
       | .pudongNewArea => f.hasNpcscAuthorizationDecision
       | .hainanFreeTradePort => f.hasStatutoryAuthorization
     authOk.and f.appliedOnlyInDesignatedZone⟩

theorem art84_distinct_authorization_bases (zone : FactStatus) :
    art84SpecialAuthorizedRegValid.expected ⟨.specialEconomicZone, .negated, .established, .established, zone⟩ = .negated ∧
    art84SpecialAuthorizedRegValid.expected ⟨.pudongNewArea, .established, .negated, .established, zone⟩ = .negated ∧
    art84SpecialAuthorizedRegValid.expected ⟨.hainanFreeTradePort, .established, .established, .negated, zone⟩ = .negated := by
  cases zone <;> decide

/-! ## 第85条：自治条例和单行条例的分级批准生效与变通三道红线 -/

@[legal_model, legal_non_action] inductive EthnicAutonomousTier where
  | autonomousRegion
  | autonomousPrefecture
  | autonomousCounty
  deriving DecidableEq, Repr

@[legal_model] def ethnicAutonomousTiers : LegalModel (List EthnicAutonomousTier) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 85) "1"
       "民族自治地方的人民代表大会有权依照当地民族的政治、经济和文化的特点，制定自治条例和单行条例。自治区的自治条例和单行条例，报全国人民代表大会常务委员会批准后生效。自治州、自治县的自治条例和单行条例，报省、自治区、直辖市的人民代表大会常务委员会批准后生效。"
     methods := [.literal]
     conclusion := "自治区级报全国人大常委会批准生效；自治州、自治县级报省级人大常委会批准生效。"
     scopeNote := "仅民族自治地方的人民代表大会（而非其常委会）有权制定自治条例和单行条例。" },
   [.autonomousRegion, .autonomousPrefecture, .autonomousCounty]⟩

@[legal_model] def ethnicAutonomousTierTerms :
    LegalModel.EnumerationMapping ethnicAutonomousTiers :=
  { entries := [
      ("自治区", [.autonomousRegion]),
      ("自治州", [.autonomousPrefecture]),
      ("自治县", [.autonomousCounty])
    ] }

@[legal_model] structure AutonomousRegulationFacts where
  tier : EthnicAutonomousTier
  enactedByAutonomousPeoplesCongress : FactStatus
  approvedByNpcsc : FactStatus
  approvedByProvincialNpcsc : FactStatus
  adaptsLawOrAdminReg : Bool
  contravenesBasicPrinciples : FactStatus
  adaptsConstitutionOrAutonomyLaw : FactStatus
  adaptsEthnicSpecificProvisions : FactStatus
  deriving DecidableEq, Repr

/-- 第85条：分级报批生效，且依法作出变通规定时不得触碰三道禁止红线。 -/
@[legal_model] def art85AutonomousRegulationValid :
    LegalModel (AutonomousRegulationFacts → FactStatus) :=
  ⟨{ source := ethnicAutonomousTiers.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 85) "2"
       "自治条例和单行条例可以依照当地民族的特点，对法律和行政法规的规定作出变通规定，但不得违背法律或者行政法规的基本原则，不得对宪法和民族区域自治法的规定以及其他有关法律、行政法规专门就民族自治地方所作的规定作出变通规定。",
       .relatedProvision, "第2款设定变通规定的三项禁止边界。"⟩]
     conclusion := "须由民族自治地方人民代表大会制定、经对应层级常委会批准生效；若含变通规定，须同时不违背法律或行政法规基本原则、不变通宪法与民族区域自治法、不变通专门就民族自治地方所作规定。"
     scopeNote := "违反本条第2款的撤销权限归属见第108条第1、2项。"
     externalFacts := ["制定主体、批准机关批准状态、是否含变通及三项红线审查结果。"] },
   fun f =>
     let approvalOk := match f.tier with
       | .autonomousRegion => f.approvedByNpcsc
       | .autonomousPrefecture | .autonomousCounty => f.approvedByProvincialNpcsc
     let adaptOk :=
       if f.adaptsLawOrAdminReg then
         FactStatus.all [f.contravenesBasicPrinciples.not,
           f.adaptsConstitutionOrAutonomyLaw.not,
           f.adaptsEthnicSpecificProvisions.not]
       else .established
     FactStatus.all [f.enactedByAutonomousPeoplesCongress, approvalOk, adaptOk]⟩

theorem art85_three_adaptation_red_lines (t : EthnicAutonomousTier) (a1 a2 b1 b2 : FactStatus) :
    art85AutonomousRegulationValid.expected ⟨t, .established, a1, a2, true, .established, b1, b2⟩ = .negated ∧
    art85AutonomousRegulationValid.expected ⟨t, .established, a1, a2, true, b1, .established, b2⟩ = .negated ∧
    art85AutonomousRegulationValid.expected ⟨t, .established, a1, a2, true, b1, b2, .established⟩ = .negated := by
  cases t <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

/-! ## 第86至90条：特别重大事项大会通过、程序转致、四类公布公告、公报标准文本与地方联系点 -/

@[legal_model] def art86MajorLocalMatterReservedToCongress :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 86) "1"
       "规定本行政区域特别重大事项的地方性法规，应当由人民代表大会通过。"
     methods := [.literal]
     conclusion := "涉及本行政区域特别重大事项的地方性法规必须由本级人民代表大会通过，不得由常委会替代通过。"
     scopeNote := "非特别重大事项可由本级人大常委会通过。"
     externalFacts := ["是否属于本行政区域特别重大事项、是否由人民代表大会通过。"] },
   fun isMajorMatter passedByPeoplesCongress => isMajorMatter.not.or passedByPeoplesCongress⟩

theorem art86_major_matter_cannot_bypass_plenary :
    art86MajorLocalMatterReservedToCongress.expected .established .negated = .negated ∧
    art86MajorLocalMatterReservedToCongress.expected .established .established = .established ∧
    art86MajorLocalMatterReservedToCongress.expected .negated .negated = .established := by
  exact ⟨rfl, rfl, rfl⟩

@[legal_model] structure LocalProcedureFacts where
  prescribedBySameLevelPeoplesCongress : FactStatus
  conformsToLocalOrganicLawAndCh2Ref : FactStatus
  unifiedDeliberationBodySubmittedReportAndDraft : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art87LocalLegislativeProcedure : LegalModel (LocalProcedureFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 87) "1"
       "地方性法规案、自治条例和单行条例案的提出、审议和表决程序，根据中华人民共和国地方各级人民代表大会和地方各级人民政府组织法，参照本法第二章第二节、第三节、第五节的规定，由本级人民代表大会规定。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 87) "2"
       "地方性法规草案由负责统一审议的机构提出审议结果的报告和草案修改稿。",
       .relatedProvision, "第2款设定统一审议机构提出审议结果报告和草案修改稿的强制要求。"⟩]
     conclusion := "地方立法程序由本级人大依法规定，且地方性法规草案必须由负责统一审议的机构提出审议结果报告和草案修改稿。"
     scopeNote := "仅核对总体程序授权与统一审议报告要件。"
     externalFacts := ["本级人大立法程序规定、上位法参照符合性及统一审议报告提交状态。"] },
   fun f => FactStatus.all [f.prescribedBySameLevelPeoplesCongress,
     f.conformsToLocalOrganicLawAndCh2Ref,
     f.unifiedDeliberationBodySubmittedReportAndDraft]⟩

theorem art87_unified_deliberation_report_required (p c : FactStatus) :
    art87LocalLegislativeProcedure.expected ⟨p, c, .negated⟩ = .negated := by
  cases p <;> cases c <;> decide

/-- 第88条四类地方性法规及自治/单行条例的法定公告公布主体。 -/
@[legal_model, legal_non_action] inductive LocalNormOrigin where
  | provincialCongress
  | provincialStandingCommittee
  | municipalOrPrefectureLocalReg
  | autonomousOrSeparateReg
  deriving DecidableEq, Repr

@[legal_model] def localNormOrigins : LegalModel (List LocalNormOrigin) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 88) "1"
       "省、自治区、直辖市的人民代表大会制定的地方性法规由大会主席团发布公告予以公布。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 88) "2"
         "省、自治区、直辖市的人民代表大会常务委员会制定的地方性法规由常务委员会发布公告予以公布。",
         .relatedProvision, "第2款：省级人大常委会制定。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 88) "3"
         "设区的市、自治州的人民代表大会及其常务委员会制定的地方性法规报经批准后，由设区的市、自治州的人民代表大会常务委员会发布公告予以公布。",
         .relatedProvision, "第3款：设区的市、自治州地方性法规报经批准后公布。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 88) "4"
         "自治条例和单行条例报经批准后，分别由自治区、自治州、自治县的人民代表大会常务委员会发布公告予以公布。",
         .relatedProvision, "第4款：自治条例和单行条例报经批准后公布。"⟩]
     conclusion := "四类地方规范须分别由对应的大会主席团或本级人大常委会发布公告公布，后两类须以报经批准为前置条件。"
     scopeNote := "均采用发布公告形式，不使用行政命令或主席令。" },
   [.provincialCongress, .provincialStandingCommittee,
    .municipalOrPrefectureLocalReg, .autonomousOrSeparateReg]⟩

@[legal_model] def localNormOriginTerms : LegalModel.EnumerationMapping localNormOrigins :=
  { entries := [
      ("省、自治区、直辖市的人民代表大会制定的地方性法规", [.provincialCongress]),
      ("省、自治区、直辖市的人民代表大会常务委员会制定的地方性法规", [.provincialStandingCommittee]),
      ("设区的市、自治州的人民代表大会及其常务委员会制定的地方性法规", [.municipalOrPrefectureLocalReg]),
      ("自治条例和单行条例", [.autonomousOrSeparateReg])
    ] }

@[legal_model, legal_non_action] inductive LocalAnnouncementIssuer where
  | congressPresidium
  | sameLevelStandingCommittee
  deriving DecidableEq, Repr

@[legal_model] def localAnnouncementIssuers : LegalModel (List LocalAnnouncementIssuer) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 88) "1"
       "省、自治区、直辖市的人民代表大会制定的地方性法规由大会主席团发布公告予以公布。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 88) "2"
       "省、自治区、直辖市的人民代表大会常务委员会制定的地方性法规由常务委员会发布公告予以公布。",
       .relatedProvision, "第2款常务委员会发布公告。"⟩]
     conclusion := "省级大会制定的由大会主席团发布公告；其余三类均由本级常务委员会发布公告。"
     scopeNote := "仅区分大会主席团与常务委员会两类公告发布机关。" },
   [.congressPresidium, .sameLevelStandingCommittee]⟩

@[legal_model] def localAnnouncementIssuerTerms :
    LegalModel.EnumerationMapping localAnnouncementIssuers :=
  { entries := [("大会主席团", [.congressPresidium]), ("常务委员会", [.sameLevelStandingCommittee])] }

@[legal_model] def art88LocalPromulgationValid :
    LegalModel (LocalNormOrigin → LocalAnnouncementIssuer → FactStatus → FactStatus) :=
  ⟨{ source := localNormOrigins.reading.source
     methods := [.literal, .systematic]
     supporting := localNormOrigins.reading.supporting
     conclusion := "省级大会制定须由大会主席团公告；其余三类须由本级常委会公告，且设区市/自治州地方性法规及自治/单行条例必须先报经批准。"
     scopeNote := "未经批准提前发布公告不符合第88条第3、4款。"
     externalFacts := ["是否已报经法定上级机关批准。"] },
   fun origin issuer priorApprovalObtained => match origin with
     | .provincialCongress => FactStatus.ofBool (issuer == .congressPresidium)
     | .provincialStandingCommittee => FactStatus.ofBool (issuer == .sameLevelStandingCommittee)
     | .municipalOrPrefectureLocalReg | .autonomousOrSeparateReg =>
         (FactStatus.ofBool (issuer == .sameLevelStandingCommittee)).and priorApprovalObtained⟩

theorem art88_approval_required_before_municipal_or_autonomous_announcement (a : FactStatus) :
    art88LocalPromulgationValid.expected .provincialCongress .congressPresidium a = .established ∧
    art88LocalPromulgationValid.expected .municipalOrPrefectureLocalReg .sameLevelStandingCommittee .negated = .negated ∧
    art88LocalPromulgationValid.expected .autonomousOrSeparateReg .sameLevelStandingCommittee .negated = .negated := by
  exact ⟨rfl, rfl, rfl⟩

@[legal_model, legal_non_action] inductive LocalPublicationMedium where
  | localNpcscGazette
  | npcWebsite
  | localNpcWebsite
  | regionalNewspaper
  deriving DecidableEq, Repr

@[legal_model] def localPublicationMedia : LegalModel (List LocalPublicationMedium) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 89) "1"
       "地方性法规、自治条例和单行条例公布后，其文本以及草案的说明、审议结果报告等，应当及时在本级人民代表大会常务委员会公报和中国人大网、本地方人民代表大会网站以及在本行政区域范围内发行的报纸上刊载。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 89) "2"
       "在常务委员会公报上刊登的地方性法规、自治条例和单行条例文本为标准文本。",
       .relatedProvision, "第2款确立本级常委会公报文本的标准文本地位。"⟩]
     conclusion := "须在四类法定载体刊载，且以本级常务委员会公报刊登文本为标准文本。"
     scopeNote := "2023年修法新增中国人大网刊载要求。" },
   [.localNpcscGazette, .npcWebsite, .localNpcWebsite, .regionalNewspaper]⟩

@[legal_model] def localPublicationMediumTerms :
    LegalModel.EnumerationMapping localPublicationMedia :=
  { entries := [
      ("本级人民代表大会常务委员会公报", [.localNpcscGazette]),
      ("中国人大网", [.npcWebsite]),
      ("本地方人民代表大会网站", [.localNpcWebsite]),
      ("在本行政区域范围内发行的报纸", [.regionalNewspaper])
    ] }

@[legal_model] def art89IsStandardText : LegalModel (LocalPublicationMedium → Bool) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 89) "2"
       "在常务委员会公报上刊登的地方性法规、自治条例和单行条例文本为标准文本。"
     methods := [.literal]
     conclusion := "仅本级常务委员会公报刊登的地方性法规、自治条例和单行条例文本为标准文本。"
     scopeNote := "其余三类载体用于公开传播。" },
   fun m => m == .localNpcscGazette⟩

theorem art89_only_local_gazette_is_standard (m : LocalPublicationMedium) :
    art89IsStandardText.expected m = true ↔ m = .localNpcscGazette := by
  cases m <;> decide

@[legal_model] structure LocalOutreachFacts where
  establishedByProvincialOrMunicipalNpcsc : FactStatus
  actualNeedPresent : FactStatus
  gathersLocalDraftOpinions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art90LocalGrassrootsOutreach : LegalModel (LocalOutreachFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 90) "1"
       "省、自治区、直辖市和设区的市、自治州的人民代表大会常务委员会根据实际需要设立基层立法联系点，深入听取基层群众和有关方面对地方性法规、自治条例和单行条例草案的意见。"
     methods := [.literal]
     conclusion := "享有地方立法权的省级及设区的市、自治州人大常委会根据实际需要设立基层立法联系点。"
     scopeNote := "与第70条全国人大常委会工作机构联系点制度相呼应。"
     externalFacts := ["设立主体层级、实际需要及听取意见职能落实情况。"] },
   fun f => FactStatus.all [f.establishedByProvincialOrMunicipalNpcsc,
     f.actualNeedPresent, f.gathersLocalDraftOpinions]⟩

theorem art90_local_outreach_conjunction (e n g : FactStatus) :
    art90LocalGrassrootsOutreach.expected ⟨e, n, g⟩ = .established ↔
      e = .established ∧ n = .established ∧ g = .established := by
  cases e <;> cases n <;> cases g <;> decide

end CnLaw.Semantics.Constitutional.LegislationLaw.LocalLegislation

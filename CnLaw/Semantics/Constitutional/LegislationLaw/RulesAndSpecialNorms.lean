import CnLaw.Semantics.Constitutional.Legislation.Editions
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Economic.Audit.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国立法法》规章与附则特殊规范（第91至97条、第117至120条）

对应 2023 年第二次修正文本（2023-03-13 修正，2023-03-15 施行，语料 `corpus/legislation_law.md`）。
本模块建模第四章第二节规章全部七条（第91至97条）及第六章附则全部四条（第117至120条），
重点证明两类关键边界与冲突：
1. **第91条与第95条部门规章决定会议形式错配反例（反隐藏冲突）**：第91条第1款将部门规章制定主体
   扩展至中国人民银行、审计署、具有行政管理职能的直属机构及法律规定的机构，而第95条第1款字面仅
   规定“部务会议或者委员会会议决定”。本模块并列建模严格文义读法与结合第94条国务院程序规定的体系
   读法，证出两读法在四类非部委规章主体上的确定分歧（待法学专家定性）。
2. **第93条第5款先行地方政府规章实施满两年提请立法期限**：采用 `CnLaw.Kernel.TimePeriod` 的
   `Ymd.addYearsClamped? 2` 精确公历年边界（拒绝 730 天硬编码近似）。
3. **第117至120条**：军事法规/规章武装力量内部实施、国家监委监察法规制定与报全国人大常委会备案
   （无明文备案期限，配合 `ApplicationAndReview` 证明审查撤销衔接缺口）、两高司法解释30日备案及
   地方司法机关禁止解释、第120条保留 2000-07-01 原施行日条文与 2023-03-15 修正施行日差异。
-/
namespace CnLaw.Semantics.Constitutional.LegislationLaw.RulesAndSpecialNorms

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Constitutional.Legislation.Editions
open CnLaw.Semantics.OrganizationAuthority

/-! ## 第91条：部门规章六类制定主体与无上位依据双项禁令 -/

@[legal_model, legal_non_action] inductive DepartmentalRulemaker where
  | ministry
  | commission
  | peoplesBankOfChina
  | nationalAuditOffice
  | directAdminAgency
  | statutorilyAuthorizedAgency
  deriving DecidableEq, Repr

@[legal_model] def departmentalRulemakers : LegalModel (List DepartmentalRulemaker) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 91) "1"
       "国务院各部、委员会、中国人民银行、审计署和具有行政管理职能的直属机构以及法律规定的机构，可以根据法律和国务院的行政法规、决定、命令，在本部门的权限范围内，制定规章。"
     methods := [.literal]
     conclusion := "第91条第1款赋予部、委员会、人民银行、审计署、具有行政管理职能的直属机构及法律规定的机构共六类主体部门规章制定权。"
     scopeNote := "审计署复用于组织法已登记机关身份；其余类别依本条第1款界定。" },
   [.ministry, .commission, .peoplesBankOfChina, .nationalAuditOffice,
    .directAdminAgency, .statutorilyAuthorizedAgency]⟩

@[legal_model] def departmentalRulemakerTerms :
    LegalModel.EnumerationMapping departmentalRulemakers :=
  { entries := [
      ("国务院各部、委员会", [.ministry, .commission]),
      ("中国人民银行", [.peoplesBankOfChina]),
      ("审计署", [.nationalAuditOffice]),
      ("具有行政管理职能的直属机构", [.directAdminAgency]),
      ("法律规定的机构", [.statutorilyAuthorizedAgency])
    ] }

@[legal_model, legal_organization_use] def departmentalRulemakerRefs :
    OrganizationReferences departmentalRulemakerTerms :=
  ⟨fun
    | .nationalAuditOffice => some (.organization naoOrgId)
    | _ => none⟩

@[legal_model] structure DepartmentalRuleFacts where
  issuer : DepartmentalRulemaker
  withinDepartmentRemit : FactStatus
  implementsSuperiorNorm : FactStatus
  hasSuperiorBasis : FactStatus
  reducesCitizenRightsOrAddsObligations : FactStatus
  expandsOwnPowerOrReducesStatutoryDuty : FactStatus
  deriving DecidableEq, Repr

/-- 第91条第2款：无上位法依据时，既不得减损公民法人权利或增加义务，亦不得增加本部门权力或减少法定职责。 -/
@[legal_model] def art91DepartmentalRuleValid : LegalModel (DepartmentalRuleFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 91) "2"
       "部门规章规定的事项应当属于执行法律或者国务院的行政法规、决定、命令的事项。没有法律或者国务院的行政法规、决定、命令的依据，部门规章不得设定减损公民、法人和其他组织权利或者增加其义务的规范，不得增加本部门的权力或者减少本部门的法定职责。"
     methods := [.literal, .systematic]
     supporting := [⟨departmentalRulemakers.reading.source, .relatedProvision, "第1款确定部门规章制定主体与权限范围。"⟩]
     conclusion := "部门规章须在本部门权限内执行上位规范；欠缺法律或国务院行政法规、决定、命令依据时，不得减损权利/增加义务，亦不得扩权/减责。"
     scopeNote := "涉两部门以上职权须另受第92条约束。"
     externalFacts := ["权限范围、执行上位规范属性、上位法依据及是否存在减损权利/增义/扩权/减责条款。"] },
   fun f =>
     let restrictionHit := f.reducesCitizenRightsOrAddsObligations.or f.expandsOwnPowerOrReducesStatutoryDuty
     let basisGate := f.hasSuperiorBasis.or restrictionHit.not
     FactStatus.all [f.withinDepartmentRemit, f.implementsSuperiorNorm, basisGate]⟩

theorem art91_no_basis_blocks_rights_reduction_and_power_expansion (m : DepartmentalRulemaker)
    (r e : FactStatus) :
    art91DepartmentalRuleValid.expected ⟨m, .established, .established, .negated, .established, e⟩ = .negated ∧
    art91DepartmentalRuleValid.expected ⟨m, .established, .established, .negated, r, .established⟩ = .negated := by
  cases m <;> cases r <;> cases e <;> decide

/-! ## 第92条：涉及两个以上国务院部门职权范围的协调规则 -/

@[legal_model, legal_non_action] inductive CrossDepartmentAction where
  | submitToStateCouncilForAdminReg
  | enactJointDepartmentalRule
  | enactUnilateralRule
  deriving DecidableEq, Repr

@[legal_model] def crossDepartmentActions : LegalModel (List CrossDepartmentAction) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 92) "1"
       "涉及两个以上国务院部门职权范围的事项，应当提请国务院制定行政法规或者由国务院有关部门联合制定规章。"
     methods := [.literal]
     conclusion := "涉及两个以上部门职权范围的，须提请国务院制定行政法规或由有关部门联合制定规章，禁止单部门独自制定。"
     scopeNote := "仅涉单一部门职权范围时不触发本条联合要求。" },
   [.submitToStateCouncilForAdminReg, .enactJointDepartmentalRule, .enactUnilateralRule]⟩

@[legal_model] def crossDepartmentActionTerms :
    LegalModel.EnumerationMapping crossDepartmentActions :=
  { entries := [
      ("提请国务院制定行政法规", [.submitToStateCouncilForAdminReg]),
      ("由国务院有关部门联合制定规章", [.enactJointDepartmentalRule]),
      ("制定规章", [.enactUnilateralRule])
    ] }

@[legal_model] def art92CrossDepartmentCompliance :
    LegalModel (Nat → CrossDepartmentAction → FactStatus → FactStatus) :=
  ⟨{ source := crossDepartmentActions.reading.source
     methods := [.literal]
     conclusion := "涉2个以上部门职权时仅可提请国务院制定行政法规或由全部有关部门联合制定规章；单一部门事项可单部门制定；涉0部门无权限。"
     scopeNote := "联合制定须涵盖全部相关职权部门。"
     externalFacts := ["涉及国务院部门数量及联合制定是否涵盖全部有关部门。"] },
   fun deptCount action allRelevantJoined =>
     if deptCount == 0 then .negated
     else if 2 ≤ deptCount then
       match action with
       | .submitToStateCouncilForAdminReg => .established
       | .enactJointDepartmentalRule => allRelevantJoined
       | .enactUnilateralRule => .negated
     else .established⟩

theorem art92_two_or_more_departments_forbids_unilateral (n : Nat) (h : 2 ≤ n) (j : FactStatus) :
    art92CrossDepartmentCompliance.expected n .enactUnilateralRule j = .negated ∧
    art92CrossDepartmentCompliance.expected n .submitToStateCouncilForAdminReg j = .established := by
  have h0 : n ≠ 0 := by omega
  simp [art92CrossDepartmentCompliance, h0, h]

/-! ## 第93条：地方政府规章权限、设区的市四类事项与先行规章满两年提请立法期限 -/

@[legal_model] structure LocalRuleFacts where
  isMunicipalOrPrefecture : Bool
  withinCityFourTopicsOrGrandfathered : FactStatus
  synchronizedWithLocalRegStart : FactStatus
  hasSuperiorBasis : FactStatus
  reducesRightsOrAddsObligations : FactStatus
  isProvisionalBeforeLocalReg : Bool
  effectiveDate : Ymd
  checkDate : Ymd
  continuingMeasuresNeeded : FactStatus
  submittedLocalRegBill : FactStatus
  deriving DecidableEq, Repr

/-- 第93条返回 `(规章制定合法性, 先行规章实施满两年提请制定地方性法规义务履行情况)`。
第5款“实施满两年”采用 `CnLaw.Kernel.TimePeriod` 的 `Ymd.addYearsClamped? 2` 精确公历年计算。 -/
@[legal_model] def art93LocalGovernmentRule :
    LegalModel (LocalRuleFacts → FactStatus × FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 93) "5"
       "应当制定地方性法规但条件尚不成熟的，因行政管理迫切需要，可以先制定地方政府规章。规章实施满两年需要继续实施规章所规定的行政措施的，应当提请本级人民代表大会或者其常务委员会制定地方性法规。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 93) "1"
         "省、自治区、直辖市和设区的市、自治州的人民政府，可以根据法律、行政法规和本省、自治区、直辖市的地方性法规，制定规章。",
         .relatedProvision, "第1款确定地方政府规章制定主体与上位法依据。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 93) "2"
         "地方政府规章可以就下列事项作出规定：\n（一）为执行法律、行政法规、地方性法规的规定需要制定规章的事项；\n（二）属于本行政区域的具体行政管理事项。",
         .relatedProvision, "第2款确定两类地方政府规章事项。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 93) "3"
         "设区的市、自治州的人民政府根据本条第一款、第二款制定地方政府规章，限于城乡建设与管理、生态文明建设、历史文化保护、基层治理等方面的事项。已经制定的地方政府规章，涉及上述事项范围以外的，继续有效。",
         .relatedProvision, "第3款限定设区市及自治州政府规章四方面事项及存量继续有效。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 93) "4"
         "除省、自治区的人民政府所在地的市，经济特区所在地的市和国务院已经批准的较大的市以外，其他设区的市、自治州的人民政府开始制定规章的时间，与本省、自治区人民代表大会常务委员会确定的本市、自治州开始制定地方性法规的时间同步。",
         .relatedProvision, "第4款规定非豁免设区市/自治州启动时间同步规则。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 93) "6"
         "没有法律、行政法规、地方性法规的依据，地方政府规章不得设定减损公民、法人和其他组织权利或者增加其义务的规范。",
         .relatedProvision, "第6款设定无上位法依据不得减损权利或增加义务红线。"⟩]
     conclusion := "设区的市/自治州政府规章须符合四方面事项及同步启动要求，均受无上位法依据不得减损权利增义约束；先行规章实施满两个公历年且需继续实施行政措施的，必须提请本级人大或其常委会制定地方性法规。"
     scopeNote := "日期无效或倒序时两周年期限状态保留未决。"
     assumptions := ["实施满两年按公历两周年（无对应日取月末，含两周年当日）计算，不作节假日顺延。"]
     externalFacts := ["层级类别、四类事项与同步启动状态、上位法依据、减损权利增义属性、施行日与核查日、是否需继续实施及提请立法状态。"] },
   fun f =>
     let cityGate :=
       if f.isMunicipalOrPrefecture then f.withinCityFourTopicsOrGrandfathered.and f.synchronizedWithLocalRegStart
       else .established
     let rightsGate := f.hasSuperiorBasis.or f.reducesRightsOrAddsObligations.not
     let enactOk := cityGate.and rightsGate
     let provisionalFollowUp :=
       if !f.isProvisionalBeforeLocalReg then .established
       else if !f.effectiveDate.valid || !f.checkDate.valid || f.checkDate.lt f.effectiveDate then .undetermined
       else match f.effectiveDate.addYearsClamped? 2 with
         | none => .undetermined
         | some twoYearDate =>
           if twoYearDate.le f.checkDate then
             f.continuingMeasuresNeeded.not.or f.submittedLocalRegBill
           else .established
     (enactOk, provisionalFollowUp)⟩

theorem art93_provisional_two_year_triggers_local_legislation (eff chk cut : Ymd)
    (heff : eff.valid = true) (hchk : chk.valid = true) (hord : chk.lt eff = false)
    (hadd : eff.addYearsClamped? 2 = some cut) (hdue : cut.le chk = true) :
    (art93LocalGovernmentRule.expected
      ⟨false, .established, .established, .established, .negated, true, eff, chk, .established, .negated⟩).2 = .negated ∧
    (art93LocalGovernmentRule.expected
      ⟨false, .established, .established, .established, .negated, true, eff, chk, .established, .established⟩).2 = .established := by
  simp [art93LocalGovernmentRule, heff, hchk, hord, hadd, hdue, FactStatus.not, FactStatus.or]

example : (art93LocalGovernmentRule.expected
      ⟨false, .established, .established, .established, .negated, true, ⟨2024, 2, 29⟩, ⟨2026, 2, 27⟩, .established, .negated⟩).2 = .established ∧
    (art93LocalGovernmentRule.expected
      ⟨false, .established, .established, .established, .negated, true, ⟨2024, 2, 29⟩, ⟨2026, 2, 28⟩, .established, .negated⟩).2 = .negated := by decide

/-! ## 第94条：规章制定程序参照第三章由国务院规定 -/

@[legal_model] def art94RuleProcedureByStateCouncil : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 94) "1"
       "国务院部门规章和地方政府规章的制定程序，参照本法第三章的规定，由国务院规定。"
     methods := [.literal]
     conclusion := "部门规章与地方政府规章具体制定程序由国务院参照第三章规定（实务配套《规章制定程序条例》）。"
     scopeNote := "第95条系法律直接设定的会议决定程序，二者衔接争议见下方第95条双读法模型。"
     externalFacts := ["是否符合国务院规定的规章制定程序。"] },
   fun conformsToStateCouncilProcedure => conformsToStateCouncilProcedure⟩

theorem art94_procedure_delegation_iff (ok : FactStatus) :
    art94RuleProcedureByStateCouncil.expected ok = .established ↔ ok = .established := by
  cases ok <;> decide

/-! ## 第95条：规章会议决定形式及第91条非部委主体错配反例（双读法分歧证明） -/

@[legal_model, legal_non_action] inductive StatutoryRuleMeeting where
  | ministryExecutiveMeeting
  | commissionMeeting
  | localGovExecutiveMeeting
  | localGovPlenaryMeeting
  deriving DecidableEq, Repr

@[legal_model] def statutoryRuleMeetings : LegalModel (List StatutoryRuleMeeting) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 95) "1"
       "部门规章应当经部务会议或者委员会会议决定。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 95) "2"
       "地方政府规章应当经政府常务会议或者全体会议决定。",
       .relatedProvision, "第2款规定地方政府规章须经政府常务会议或全体会议决定。"⟩]
     conclusion := "第95条字面列出部门规章两类会议（部务会议、委员会会议）及地方政府规章两类会议（政府常务会议、全体会议）。"
     scopeNote := "第95条第1款未为人民银行、审计署、直属机构及法律规定机构明列相应会议形式。" },
   [.ministryExecutiveMeeting, .commissionMeeting,
    .localGovExecutiveMeeting, .localGovPlenaryMeeting]⟩

@[legal_model] def statutoryRuleMeetingTerms : LegalModel.EnumerationMapping statutoryRuleMeetings :=
  { entries := [
      ("部务会议", [.ministryExecutiveMeeting]),
      ("委员会会议", [.commissionMeeting]),
      ("政府常务会议", [.localGovExecutiveMeeting]),
      ("全体会议", [.localGovPlenaryMeeting])
    ] }

/-- 第95条第1款双读法并列模型：
- 第一分量（严格文义读法）：仅国务院各部与委员会原生设有部务会议或委员会会议，其余四类第91条主体
  在字面文本上无对应法定会议形式（返回 `none`）；
- 第二分量（结合第94条国务院配套程序的体系读法）：允许四类非部委主体依国务院《规章制定程序条例》
  以本机构相应行政决策会议决定（返回 `true`）。
本模型如实暴露两读法分歧，不擅自掩盖第91条与第95条文本错配。 -/
@[legal_model] def art95DepartmentalMeetingReadings :
    LegalModel (DepartmentalRulemaker → Option StatutoryRuleMeeting × Bool) :=
  ⟨{ source := statutoryRuleMeetings.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨departmentalRulemakers.reading.source, .relatedProvision, "第91条第1款列明六类部门规章制定主体。"⟩,
       ⟨art94RuleProcedureByStateCouncil.reading.source, .relatedProvision, "第94条授权国务院规定规章制定程序，系体系补足读法依据。"⟩]
     conclusion := "严格文义下，仅部与委员会匹配第95条第1款明列的部务会议/委员会会议；人民银行、审计署、直属机构及法律规定机构四类主体在立法法文本上欠缺对应会议形式（返回 none），与第94条体系读法形成明确分歧。"
     scopeNote := "供法学复核者结合《规章制定程序条例》定性为解释空白或立法技术瑕疵。" },
   fun issuer => match issuer with
     | .ministry => (some .ministryExecutiveMeeting, true)
     | .commission => (some .commissionMeeting, true)
     | .peoplesBankOfChina | .nationalAuditOffice
     | .directAdminAgency | .statutorilyAuthorizedAgency => (none, true)⟩

/-- 第91条与第95条主体—会议错配反例定理：第91条授权的全部四类非部委规章制定主体，
在第95条第1款严格文义下均无对应的明文法定会议形式（`none`），而体系读法承认其相应会议，两读法确切分歧。 -/
theorem art91_art95_non_ministry_meeting_mismatch (r : DepartmentalRulemaker) :
    ((art95DepartmentalMeetingReadings.expected r).1 = none ↔
      r ≠ .ministry ∧ r ≠ .commission) ∧
    (art95DepartmentalMeetingReadings.expected r).2 = true := by
  cases r <;> decide

/-! ## 第96至97条：规章签署公布首长与公报标准文本 -/

@[legal_model, legal_non_action] inductive RuleSigningHead where
  | departmentHead
  | provincialGovernor
  | autonomousRegionChair
  | mayor
  | autonomousPrefectureGovernor
  deriving DecidableEq, Repr

@[legal_model] def ruleSigningHeads : LegalModel (List RuleSigningHead) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 96) "1"
       "部门规章由部门首长签署命令予以公布。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 96) "2"
       "地方政府规章由省长、自治区主席、市长或者自治州州长签署命令予以公布。",
       .relatedProvision, "第2款列明四类地方政府规章签署首长。"⟩]
     conclusion := "部门规章由部门首长签署命令公布；地方政府规章按层级分别由省长、自治区主席、市长或自治州州长签署命令公布。"
     scopeNote := "反映规章首长负责制签署规则。" },
   [.departmentHead, .provincialGovernor, .autonomousRegionChair,
    .mayor, .autonomousPrefectureGovernor]⟩

@[legal_model] def ruleSigningHeadTerms : LegalModel.EnumerationMapping ruleSigningHeads :=
  { entries := [
      ("部门首长", [.departmentHead]),
      ("省长", [.provincialGovernor]),
      ("自治区主席", [.autonomousRegionChair]),
      ("市长", [.mayor]),
      ("自治州州长", [.autonomousPrefectureGovernor])
    ] }

@[legal_model] def art96SigningHeadMatchesCategory : LegalModel (Bool → RuleSigningHead → Bool) :=
  ⟨{ source := ruleSigningHeads.reading.source
     methods := [.literal, .systematic]
     supporting := ruleSigningHeads.reading.supporting
     conclusion := "参数为 true 表示部门规章（仅匹配部门首长）；参数为 false 表示地方政府规章（匹配四类地方行政首长）。"
     scopeNote := "仅核对规章类别与签署首长类别的对应关系。" },
   fun isDepartmentalRule head => match isDepartmentalRule, head with
     | true, .departmentHead => true
     | false, .provincialGovernor | false, .autonomousRegionChair
     | false, .mayor | false, .autonomousPrefectureGovernor => true
     | _, _ => false⟩

theorem art96_department_and_local_heads_disjoint (h : RuleSigningHead) :
    art96SigningHeadMatchesCategory.expected true h = true ↔
      art96SigningHeadMatchesCategory.expected false h = false := by
  cases h <;> decide

@[legal_model, legal_non_action] inductive RulePublicationMedium where
  | stateCouncilOrDeptGazette
  | localGovGazette
  | govLegalInfoWebsite
  | newspaper
  deriving DecidableEq, Repr

@[legal_model] def rulePublicationMedia : LegalModel (List RulePublicationMedium) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 97) "1"
       "部门规章签署公布后，及时在国务院公报或者部门公报和中国政府法制信息网以及在全国范围内发行的报纸上刊载。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 97) "2"
         "地方政府规章签署公布后，及时在本级人民政府公报和中国政府法制信息网以及在本行政区域范围内发行的报纸上刊载。",
         .relatedProvision, "第2款规定地方政府规章刊载载体。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 97) "3"
         "在国务院公报或者部门公报和地方人民政府公报上刊登的规章文本为标准文本。",
         .relatedProvision, "第3款确立对应公报刊登文本的标准文本地位。"⟩]
     conclusion := "部门规章以国务院公报或部门公报文本为标准文本；地方政府规章以本级人民政府公报文本为标准文本。"
     scopeNote := "网站与报纸文本不作为标准文本。" },
   [.stateCouncilOrDeptGazette, .localGovGazette, .govLegalInfoWebsite, .newspaper]⟩

@[legal_model] def rulePublicationMediumTerms : LegalModel.EnumerationMapping rulePublicationMedia :=
  { entries := [
      ("国务院公报或者部门公报", [.stateCouncilOrDeptGazette]),
      ("本级人民政府公报", [.localGovGazette]),
      ("中国政府法制信息网", [.govLegalInfoWebsite]),
      ("报纸", [.newspaper])
    ] }

@[legal_model] def art97IsStandardText : LegalModel (Bool → RulePublicationMedium → Bool) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 97) "3"
       "在国务院公报或者部门公报和地方人民政府公报上刊登的规章文本为标准文本。"
     methods := [.literal]
     conclusion := "部门规章仅国务院公报/部门公报为标准文本；地方政府规章仅本级人民政府公报为标准文本。"
     scopeNote := "两类规章公报不得互相替代。" },
   fun isDepartmentalRule m => match isDepartmentalRule, m with
     | true, .stateCouncilOrDeptGazette => true
     | false, .localGovGazette => true
     | _, _ => false⟩

theorem art97_standard_text_distinct_by_rule_kind (m : RulePublicationMedium) :
    (art97IsStandardText.expected true m = true ↔ m = .stateCouncilOrDeptGazette) ∧
    (art97IsStandardText.expected false m = true ↔ m = .localGovGazette) := by
  cases m <;> decide

/-! ## 第117至120条：军事法规规章、监察法规、两高司法解释与原施行日条文 -/

@[legal_model] structure MilitaryNormFacts where
  isMilitaryRegulation : Bool
  enactedByCmc : FactStatus
  enactedByTheaterServiceOrPap : FactStatus
  withinRemitAndSuperiorBasis : FactStatus
  appliedWithinArmedForcesOnly : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art117MilitaryNormValid : LegalModel (MilitaryNormFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 117) "1"
       "中央军事委员会根据宪法和法律，制定军事法规。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 117) "2"
         "中国人民解放军各战区、军兵种和中国人民武装警察部队，可以根据法律和中央军事委员会的军事法规、决定、命令，在其权限范围内，制定军事规章。",
         .relatedProvision, "第2款规定战区、军兵种与武警部队制定军事规章权限。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 117) "3"
         "军事法规、军事规章在武装力量内部实施。",
         .relatedProvision, "第3款限定武装力量内部实施范围。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 117) "4"
         "军事法规、军事规章的制定、修改和废止办法，由中央军事委员会依照本法规定的原则规定。",
         .relatedProvision, "第4款规定修废办法由中央军委依照本法原则规定。"⟩]
     conclusion := "军事法规由中央军委制定，军事规章由各战区、军兵种及武警部队在权限内制定，两者均严格限于武装力量内部实施。"
     scopeNote := "对武装力量以外社会公众不直接产生普遍拘束力。"
     externalFacts := ["制定主体、上位依据权限及是否限于武装力量内部实施。"] },
   fun f =>
     let actorOk := if f.isMilitaryRegulation then f.enactedByCmc else f.enactedByTheaterServiceOrPap
     FactStatus.all [actorOk, f.withinRemitAndSuperiorBasis, f.appliedWithinArmedForcesOnly]⟩

theorem art117_military_norms_confined_to_armed_forces (isReg : Bool) (c t b : FactStatus) :
    art117MilitaryNormValid.expected ⟨isReg, c, t, b, .negated⟩ = .negated := by
  cases isReg <;> cases c <;> cases t <;> cases b <;> decide

/-- 第118条：国家监察委员会制定监察法规并报全国人大常委会备案；
本条原文未规定具体备案日数上限（返回 `none`），与第109条、第119条第2款的30日期限形成结构反差。 -/
@[legal_model] structure SupervisionRegulationFacts where
  issuer : OrgId
  hasConstitutionLawAndNpcscDecisionBasis : FactStatus
  filedWithNpcsc : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art118SupervisionRegulation :
    LegalModel (SupervisionRegulationFacts → FactStatus × Option Nat) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 118) "1"
       "国家监察委员会根据宪法和法律、全国人民代表大会常务委员会的有关决定，制定监察法规，报全国人民代表大会常务委员会备案。"
     methods := [.literal]
     conclusion := "第一分量核验国家监察委员会主体、法定依据及报全国人大常委会备案义务；第二分量如实记录第118条本身未设具体备案日数上限（none）。"
     scopeNote := "跨条文核对监察法规在第五章备案审查与撤销条款中的缺口见 ApplicationAndReview；2019年全国人大常委会授权决定另见配套规范说明。"
     externalFacts := ["制定机关身份、宪法法律及常委会有关决定依据、是否报全国人大常委会备案。"] },
   fun f =>
     let valid := FactStatus.all [FactStatus.ofBool (f.issuer == nationalSupervisionCommissionOrgId),
       f.hasConstitutionLawAndNpcscDecisionBasis, f.filedWithNpcsc]
     (valid, none)⟩

theorem art118_supervision_regulation_has_no_explicit_filing_days (f : SupervisionRegulationFacts) :
    (art118SupervisionRegulation.expected f).2 = none ∧
    (f.issuer ≠ nationalSupervisionCommissionOrgId →
      (art118SupervisionRegulation.expected f).1 = .negated) := by
  constructor
  · rfl
  · intro hne
    have hb : (f.issuer == nationalSupervisionCommissionOrgId) = false := beq_eq_false_iff_ne.mpr hne
    simp [art118SupervisionRegulation, hb, FactStatus.ofBool, FactStatus.all, FactStatus.and]

/-- 第119条：最高法、最高检司法解释的特定条文针对性、遇第48条第2款情形的提请义务、
自公布之日起30日内报全国人大常委会备案义务，以及禁止其他审判、检察机关作出具体应用解释。 -/
@[legal_model] structure JudicialInterpretationFacts where
  issuer : OrgId
  targetsSpecificStatutoryArticles : FactStatus
  conformsToLegislativePurposeAndIntent : FactStatus
  triggersArt48Para2 : Bool
  requestedNpcscInterpOrBill : FactStatus
  publishedDate : Ymd
  filedDate : Ymd
  deriving DecidableEq, Repr

@[legal_model] def art119JudicialInterpretation :
    LegalModel (JudicialInterpretationFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 119) "2"
       "最高人民法院、最高人民检察院作出的属于审判、检察工作中具体应用法律的解释，应当自公布之日起三十日内报全国人民代表大会常务委员会备案。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 119) "1"
         "最高人民法院、最高人民检察院作出的属于审判、检察工作中具体应用法律的解释，应当主要针对具体的法律条文，并符合立法的目的、原则和原意。遇有本法第四十八条第二款规定情况的，应当向全国人民代表大会常务委员会提出法律解释的要求或者提出制定、修改有关法律的议案。",
         .relatedProvision, "第1款规定内容边界及遇第48条第2款时的提请义务。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 119) "3"
         "最高人民法院、最高人民检察院以外的审判机关和检察机关，不得作出具体应用法律的解释。",
         .relatedProvision, "第3款严格禁止两高以外的审判、检察机关作出具体应用法律解释。"⟩]
     conclusion := "仅最高人民法院与最高人民检察院有权作出具体应用法律解释；须主要针对具体条文并符合立法原意，遇第48条第2款情形须提请全国人大常委会，且须自公布之日起30日内报全国人大常委会备案。"
     scopeNote := "法条原文明确按日（“三十日内”）计期，采用 Ymd.addDays? 30 精确核验。"
     externalFacts := ["发文机关、针对具体条文与合原意状态、是否触及第48条第2款及提请状态、公布日与备案日。"] },
   fun f =>
     let actorOk := FactStatus.ofBool (f.issuer == supremeCourtOrgId || f.issuer == supremeProcuratorateOrgId)
     let refGate := if f.triggersArt48Para2 then f.requestedNpcscInterpOrBill else .established
     let filingOk :=
       if !f.publishedDate.valid || !f.filedDate.valid || f.filedDate.lt f.publishedDate then .undetermined
       else match f.publishedDate.addDays? 30 with
         | none => .undetermined
         | some lim => FactStatus.ofBool (f.filedDate.le lim)
     FactStatus.all [actorOk, f.targetsSpecificStatutoryArticles,
       f.conformsToLegislativePurposeAndIntent, refGate, filingOk]⟩

theorem art119_thirty_day_filing_and_local_court_bar :
    art119JudicialInterpretation.expected
      ⟨supremeCourtOrgId, .established, .established, false, .negated, ⟨2025, 8, 1⟩, ⟨2025, 8, 31⟩⟩ = .established ∧
    art119JudicialInterpretation.expected
      ⟨supremeCourtOrgId, .established, .established, false, .negated, ⟨2025, 8, 1⟩, ⟨2025, 9, 1⟩⟩ = .negated ∧
    art119JudicialInterpretation.expected
      ⟨stateCouncilOrgId, .established, .established, false, .negated, ⟨2025, 8, 1⟩, ⟨2025, 8, 10⟩⟩ = .negated := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第120条：条文保留2000年7月1日原施行日表述，与2023年修正决定2023年3月15日施行日的版本边界核对。
严格复用 `legislationFamily.textAt`（`CnLaw.Semantics.Constitutional.Legislation.Editions`），不重造版本家族或虚假效力事件。 -/
@[legal_model] def art120EditionTextAtDay :
    LegalModel (CnLaw.TemporalValidity.Day → CnLaw.Edition.Lookup) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 120) "1"
       "本法自2000年7月1日起施行。"
     methods := [.literal, .historical]
     conclusion := "2023年修正文本第120条保留原2000年制定施行日文字；现行有效文本的真实版本切换以统一版别档案为准（2023-03-14 适用2015年版，2023-03-15 起适用2023年版）。"
     scopeNote := "如实反映附则条文保留原施行日与修正决定施行日的历史留存现象（同 ValidityEvents.unresolved 记录），不伪造单条效力事件。" },
   fun day => legislationFamily.textAt [.amended2015, .amended2023] day⟩

theorem art120_2023_amendment_effective_boundary :
    art120EditionTextAtDay.expected 20230314 = .unique CnLaw.Generated.EditionHistory.editionVersion_legislation_law_2015 ∧
    art120EditionTextAtDay.expected 20230315 = .unique CnLaw.Generated.EditionHistory.editionVersion_legislation_law := by
  decide

end CnLaw.Semantics.Constitutional.LegislationLaw.RulesAndSpecialNorms

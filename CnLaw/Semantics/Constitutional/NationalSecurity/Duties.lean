import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeDecisions

/-!
# 《中华人民共和国国家安全法》决定权限、审查职责与公民权利限制
2015-07-01 公布施行。https://www.gjbmj.gov.cn/n1/2018/0601/c409088-30029401.html

第35至38、40、64条分开决定、宣布、军事指挥和地方职责。
第59、60条由审查对象查到部门权限。第83条独立核对特别措施。
每次只查同一事项、同一地域和同一阶段。未核定或相互矛盾的证据输入未定。
否定只针对所查要件，不判定其他授权或个案效力。
-/

namespace CnLaw.Semantics.NationalSecurity.Duties
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.Constitution.CommitteeDecisions (Area)

@[legal_auxiliary "通用三值判断，仅在适用范围已证实时输出结果"]
private def withinScope (s result : FactStatus) : FactStatus :=
  if s = .established then result else .undetermined

@[legal_auxiliary "三值范围判断的逻辑化简"]
private theorem withinScope_iff (s r : FactStatus) :
    withinScope s r = .established ↔ s = .established ∧ r = .established := by
  cases s <;> simp [withinScope]

@[legal_auxiliary "三值析取的逻辑化简"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第35、37条与第64条。先核法定分工，再查特别重大事件的决定条件。 -/

@[legal_model] def decisionMakers : LegalModel (List OrgId) :=
  ⟨{ source := .inEdition ⟨"cn_02_040", "2015-07-01"⟩ 64 "1" "全国人民代表大会、全国人民代表大会常务委员会或者国务院"
     methods := [.literal]
     conclusion := "三机关按事项分工，列名不产生通用决定权。"
     scopeNote := "仅识别该分句的明列范围，个案归属及权限另核。" },
   [npcOrgId, npcscOrgId, stateCouncilOrgId]⟩

@[legal_model] def decisionMakersMapping : LegalModel.EnumerationMapping decisionMakers :=
  { entries := [("全国人民代表大会", [npcOrgId]),
                ("全国人民代表大会常务委员会", [npcscOrgId]),
                ("国务院", [stateCouncilOrgId])] }

@[legal_model, legal_organization_use] def decisionMakersRefs : OrganizationReferences decisionMakersMapping :=
  ⟨fun id => some (.organization id)⟩


@[legal_model] def committeeAreas : LegalModel (List Area) :=
  ⟨{ source := .inEdition ⟨"cn_02_040", "2015-07-01"⟩ 35 "2" "全国或者个别省、自治区、直辖市"
     methods := [.literal]
     conclusion := "常委会决定的地域包括全国或个别省级行政区整体。"
     scopeNote := "仅识别该分句的明列范围，个案归属及权限另核。" },
   [.nationwide, .individualProvince, .individualAutonomousRegion, .individualMunicipality]⟩

@[legal_model] def committeeAreasMapping : LegalModel.EnumerationMapping committeeAreas :=
  { entries := [("全国", [.nationwide]),
                ("个别省、自治区、直辖市", [.individualProvince, .individualAutonomousRegion, .individualMunicipality])] }


@[legal_model] def councilAreas : LegalModel (List Area) :=
  ⟨{ source := .inEdition ⟨"cn_02_040", "2015-07-01"⟩ 37 "1" "省、自治区、直辖市的范围内部分地区"
     methods := [.literal]
     conclusion := "国务院此项限省级行政区内部分地区。"
     scopeNote := "仅识别该分句的明列范围，个案归属及权限另核。" },
   [.subprovincial]⟩

@[legal_model] def councilAreasMapping : LegalModel.EnumerationMapping councilAreas :=
  { entries := [("省、自治区、直辖市的范围内部分地区", [.subprovincial])] }

/-- 核定的紧急状态地域按宪法分类。地域不明或无法归类时用 none。 -/
@[legal_model] def emergencyRole : LegalModel (OrgId → Option Area → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_040", "2015-07-01"⟩ 37 "1"
       "国务院根据宪法和法律，制定涉及国家安全的行政法规，规定有关行政措施，发布有关决定和命令；实施国家安全法律法规和政策；依照法律规定决定省、自治区、直辖市的范围内部分地区进入紧急状态；"
     supporting := [⟨.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 35 "2"
       "全国人民代表大会常务委员会依照宪法规定，决定战争状态的宣布，决定全国总动员或者局部动员，决定全国或者个别省、自治区、直辖市进入紧急状态，",
       .relatedProvision, "常委会的决定事项与地域。"⟩,
       ⟨CommitteeDecisions.emergencyAreas.reading.source, .relatedProvision, "宪法第67条第21项。"⟩,
       ⟨CommitteeDecisions.subprovincialAreas.reading.source, .relatedProvision, "宪法第89条第16项。"⟩]
     methods := [.literal, .systematic]
     conclusion := "按地域分别核对常委会与国务院的紧急状态决定权。"
     scopeNote := "仅查明列地域，其他机关不据此断定有无权限。"
     externalFacts := ["机关身份、拟决定的地域。"] },
   fun actor area => match area with
     | none => .undetermined
     | some a =>
       if actor = npcscOrgId then .ofBool (committeeAreas.expected.contains a)
       else if actor = stateCouncilOrgId then .ofBool (councilAreas.expected.contains a)
       else .undetermined⟩

theorem territorial_split (a : Area) :
    (emergencyRole.expected npcscOrgId (some a) = .established ↔ a ≠ .subprovincial) ∧
    (emergencyRole.expected stateCouncilOrgId (some a) = .established ↔ a = .subprovincial) := by
  cases a <;> decide

theorem unknown_area (id : OrgId) : emergencyRole.expected id none = .undetermined := rfl

/-- 全国人大查战争与和平问题，常委会另查决定战争状态宣布的宪法事由。 -/
@[legal_model] def warRole :
    LegalModel (OrgId → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_040", "2015-07-01"⟩ 35 "1"
       "全国人民代表大会依照宪法规定，决定战争和和平的问题，行使宪法规定的涉及国家安全的其他职权。"
     supporting := [⟨.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 35 "2"
       "全国人民代表大会常务委员会依照宪法规定，决定战争状态的宣布", .relatedProvision, "另核常委会权限。"⟩,
       ⟨CommitteeDecisions.warDecisionBinding.reading.source, .relatedProvision, "宪法第67条第19项的闭会及事由限制。"⟩]
     methods := [.literal, .systematic]
     conclusion := "全国人大须核实议题性质，常委会须闭会期间且具备任一法定事由。"
     scopeNote := "只查权限要件，不从和平议题推定已决定进入战争状态。"
     externalFacts := ["全国人大议题是否属于战争与和平、全国人大闭会、遭受武装侵犯、必须履行共同防止侵略条约。"] },
   fun id topic recess attack treaty =>
     if id = npcOrgId then topic
     else if id = npcscOrgId then
       CommitteeDecisions.warDecisionBinding.expected id .declarationOfWarState recess attack treaty
     else .undetermined⟩

theorem war_roles (q r a t : FactStatus) :
    warRole.expected npcOrgId q r a t = q ∧
    (warRole.expected npcscOrgId q r a t = .established ↔
      r = .established ∧ (a = .established ∨ t = .established)) := by
  exact ⟨rfl, by change r.and (a.or t) = _ ↔ _; rw [FactStatus.and_eq_established_iff, either]⟩

/-- 第64条所需状态或动员范围。 -/
@[legal_model, legal_non_action] inductive CrisisMatter where
  | emergency | war | general | regional
  deriving DecidableEq

@[legal_model] def matters : LegalModel (List CrisisMatter) :=
  ⟨{ source := .inEdition ⟨"cn_02_040", "2015-07-01"⟩ 64 "1" "紧急状态、战争状态或者进行全国总动员、局部动员"
     methods := [.literal]
     conclusion := "需要针对同一事项，局部动员不等于部分地区进入紧急状态。"
     scopeNote := "仅识别该分句的明列范围，个案归属及权限另核。" },
   [.emergency, .war, .general, .regional]⟩

@[legal_model] def mattersMapping : LegalModel.EnumerationMapping matters :=
  { entries := [("紧急状态", [.emergency]),
                ("战争状态", [.war]),
                ("进行全国总动员", [.general]),
                ("局部动员", [.regional])] }

/-- 各分支的专门事实按同一拟议决定核实。 -/
@[legal_model] structure Crisis where
  exceptional : FactStatus -- 发生危及国家安全的特别重大事件
  necessary : CrisisMatter → FactStatus -- 分事项核定需要
  procedure : FactStatus -- 该机关的法定程序
  remainingAuthority : FactStatus -- 本模型未展开的其余权限条件
  area : Option Area -- 紧急状态地域
  warQuestion : FactStatus -- 全国人大议题与拟进入战争状态相对应
  recess : FactStatus -- 全国人大闭会
  attack : FactStatus -- 国家遭受武装侵犯
  treaty : FactStatus -- 必须履行共同防止侵略条约

@[legal_model] def crisisDecision : LegalModel (OrgId → CrisisMatter → Crisis → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_040", "2015-07-01"⟩ 64 "1"
       "发生危及国家安全的特别重大事件，需要进入紧急状态、战争状态或者进行全国总动员、局部动员的，由全国人民代表大会、全国人民代表大会常务委员会或者国务院依照宪法和有关法律规定的权限和程序决定。"
     methods := [.literal, .systematic]
     supporting := [⟨warRole.reading.source, .relatedProvision, "战争与和平议题。"⟩,
       ⟨CommitteeDecisions.warDecisionBinding.reading.source, .relatedProvision, "宪法第67条第19项的战争状态宣布条件。"⟩,
       ⟨CommitteeDecisions.emergencyAreas.reading.source, .relatedProvision, "宪法第67条第21项的地域范围。"⟩,
       ⟨CommitteeDecisions.subprovincialAreas.reading.source, .relatedProvision, "宪法第89条第16项的部分地区。"⟩,
       ⟨emergencyRole.reading.source, .relatedProvision, "国务院部分地区决定权。"⟩,
       ⟨.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 35 "2"
         "全国人民代表大会常务委员会依照宪法规定，决定战争状态的宣布，决定全国总动员或者局部动员，决定全国或者个别省、自治区、直辖市进入紧急状态，",
         .relatedProvision, "分别确定常委会的三类职权。"⟩]
     conclusion := "事件、相应需要、分工、其他权限和程序均须核实。动员两种范围均查常委会。"
     scopeNote := "只核明列分工。分工不合或待核时保留未定，不推定无其他授权。"
     externalFacts := ["事件、需要、机关身份、地域、战争决定事由及其余权限与程序。"] },
   fun id m c =>
     let role := match m with
       | .emergency => emergencyRole.expected id c.area
       | .war => warRole.expected id c.warQuestion c.recess c.attack c.treaty
       | .general | .regional => FactStatus.ofBool (id == npcscOrgId)
     if id ∈ decisionMakers.expected then
       withinScope role (c.exceptional.and ((c.necessary m).and (c.remainingAuthority.and c.procedure)))
     else .undetermined⟩

theorem regional_area_decision (c : Crisis) (h : c.area = some .subprovincial) :
    crisisDecision.expected npcscOrgId .emergency c = .undetermined ∧
    (crisisDecision.expected stateCouncilOrgId .emergency c = .established ↔
      c.exceptional = .established ∧ c.necessary .emergency = .established ∧
      c.remainingAuthority = .established ∧ c.procedure = .established) := by
  simp only [crisisDecision, h]
  refine ⟨rfl, ?_⟩
  change FactStatus.and _ (FactStatus.and _ (FactStatus.and _ _)) = _ ↔ _
  simp only [FactStatus.and_eq_established_iff]

theorem no_area_no_routing (id : OrgId) (c : Crisis) (h : c.area = none) :
    crisisDecision.expected id .emergency c = .undetermined := by
  simp only [crisisDecision, h, unknown_area, withinScope]
  split <;> rfl

theorem mobilization_needs (c : Crisis) (m : CrisisMatter) (h : m = .general ∨ m = .regional) :
    crisisDecision.expected npcscOrgId m c = .established ↔
      c.exceptional = .established ∧ c.necessary m = .established ∧
      c.remainingAuthority = .established ∧ c.procedure = .established := by
  rcases h with rfl | rfl <;>
    change FactStatus.and _ (FactStatus.and _ (FactStatus.and _ _)) = _ ↔ _ <;>
    simp only [FactStatus.and_eq_established_iff]

theorem outside_deciders (id : OrgId) (m : CrisisMatter) (c : Crisis)
    (h : id ∉ [npcOrgId, npcscOrgId, stateCouncilOrgId]) :
    crisisDecision.expected id m c = .undetermined := by
  exact ite_eq_right h

/-! ## 第36、38条。主席的宣布或发令与中央军委统一指挥分别核对。 -/

@[legal_model] def presidentialBasis :
    LegalModel (OrgId → CrisisMatter → (OrgId → CrisisMatter → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_040", "2015-07-01"⟩ 36 "1"
       "中华人民共和国主席根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定，宣布进入紧急状态，宣布战争状态，发布动员令，"
     methods := [.literal, .systematic]
     supporting := [⟨crisisDecision.reading.source, .relatedProvision, "决定机关按事项行使权限。"⟩,
       ⟨constitutionFamily.source .amended2018 80 "1"
         "中华人民共和国主席根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定，公布法律，任免国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长，授予国家的勋章和荣誉称号，发布特赦令，宣布进入紧急状态，宣布战争状态，发布动员令。",
         .relatedProvision, "宪法第80条将宣布和发布与决定分列。"⟩]
     conclusion := "两机关按权限提供相应决定依据，按事项查任一有权机关的先行决定，不要求每次共同决定。"
     scopeNote := "限主席宣布对应状态或发布相应动员令。只查依据，不判已经宣布。"
     externalFacts := ["主体、每一机关是否已有合法且内容支持本次行为的决定。"] },
   fun id m prior =>
     if id = presidencyOrgId then (prior npcOrgId m).or (prior npcscOrgId m)
     else .undetermined⟩

theorem matching_basis (m : CrisisMatter) (p : OrgId → CrisisMatter → FactStatus) :
    presidentialBasis.expected presidencyOrgId m p = .established ↔
      p npcOrgId m = .established ∨ p npcscOrgId m = .established :=
  either _ _

theorem council_alone (m : CrisisMatter) :
    presidentialBasis.expected presidencyOrgId m
      (fun id _ => .ofBool (id == stateCouncilOrgId)) = .negated := by rfl

@[legal_model] def unifiedCommand : LegalModel (OrgId → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_040", "2015-07-01"⟩ 38 "1"
       "中央军事委员会领导全国武装力量，决定军事战略和武装力量的作战方针，统一指挥维护国家安全的军事行动，"
     methods := [.literal]
     conclusion := "中央军委统一指挥的这一分句兼看军事行动属性与维护国家安全目的。"
     scopeNote := "不从指挥职责推出第64条决定权。"
     externalFacts := ["机关、军事行动性质和目的。"] },
   fun id military security =>
     if id = centralMilitaryCommissionOrgId then military.and security else .undetermined⟩

theorem command_not_decision (a s : FactStatus) (m : CrisisMatter) (c : Crisis) :
    (unifiedCommand.expected centralMilitaryCommissionOrgId a s = .established ↔
      a = .established ∧ s = .established) ∧
    crisisDecision.expected centralMilitaryCommissionOrgId m c = .undetermined :=
  ⟨FactStatus.and_eq_established_iff a s, outside_deciders _ _ _ (by decide)⟩


/-! ## 第40条前两款。地方保证执行与管理职责。 -/

@[legal_model] def guarantors : LegalModel (List OrgType) :=
  ⟨{ source := .inEdition ⟨"cn_02_040", "2015-07-01"⟩ 40 "1" "地方各级人民代表大会和县级以上地方各级人民代表大会常务委员会"
     methods := [.literal]
     conclusion := "县级以上限定常委会，含县级，不限定地方人大。"
     scopeNote := "仅识别该分句的明列范围，个案归属及权限另核。" },
   [localCongressType, localStandingCommitteeType]⟩

@[legal_model] def guarantorsMapping : LegalModel.EnumerationMapping guarantors :=
  { entries := [("地方各级人民代表大会", [localCongressType]),
                ("县级以上地方各级人民代表大会常务委员会", [localStandingCommitteeType])] }

@[legal_model, legal_organization_use] def guarantorsRefs : OrganizationReferences guarantorsMapping :=
  ⟨fun id => some (.organizationType id)⟩


@[legal_model] def managers : LegalModel (List OrgType) :=
  ⟨{ source := .inEdition ⟨"cn_02_040", "2015-07-01"⟩ 40 "2" "地方各级人民政府"
     methods := [.literal]
     conclusion := "地方政府依法律法规负责本行政区域内的管理。"
     scopeNote := "仅识别该分句的明列范围，个案归属及权限另核。" },
   [localGovernmentType]⟩

@[legal_model] def managersMapping : LegalModel.EnumerationMapping managers :=
  { entries := [("地方各级人民政府", [localGovernmentType])] }

@[legal_model, legal_organization_use] def managersRefs : OrganizationReferences managersMapping :=
  ⟨fun id => some (.organizationType id)⟩

@[legal_model] def guarantee : LegalModel (OrgType → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_040", "2015-07-01"⟩ 40 "1"
       "地方各级人民代表大会和县级以上地方各级人民代表大会常务委员会在本行政区域内，保证国家安全法律法规的遵守和执行。"
     methods := [.literal]
     conclusion := "只对常委会核县级以上，两个主体均核本行政区域。"
     scopeNote := "仅查保证遵守和执行职责的地域范围，主体不合时未定。"
     externalFacts := ["地方机关类别、县级以上资格、是否在本行政区域内。"] },
   fun kind county inside =>
     if kind ∈ guarantors.expected then
       if kind = localStandingCommitteeType then withinScope county inside else inside
     else .undetermined⟩

@[legal_model] def management : LegalModel (OrgType → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_040", "2015-07-01"⟩ 40 "2"
       "地方各级人民政府依照法律法规规定管理本行政区域内的国家安全工作。"
     methods := [.literal]
     conclusion := "政府管理须核辖区和法律法规依据。"
     scopeNote := "不据管理职责推定审查决定权。"
     externalFacts := ["机关类别、辖区、管理依据。"] },
   fun kind inside basis =>
     if kind ∈ managers.expected then inside.and basis else .undetermined⟩

theorem county_qualifier (level territory : FactStatus) :
    guarantee.expected localCongressType level territory = territory ∧
    (guarantee.expected localStandingCommitteeType level territory = .established ↔
      level = .established ∧ territory = .established) :=
  ⟨rfl, withinScope_iff level territory⟩

theorem separate_management (t b : FactStatus) :
    (management.expected localGovernmentType t b = .established ↔
      t = .established ∧ b = .established) ∧
    management.expected localCongressType t b = .undetermined ∧
    guarantee.expected localGovernmentType b t = .undetermined :=
  ⟨FactStatus.and_eq_established_iff t b, rfl, rfl⟩

/-! ## 第59、60条。审查对象、影响与部门分工。 -/

/-- 各项可重叠。兜底项包括其他重大事项和其他重大活动，须另核重大性。 -/
@[legal_model, legal_non_action] inductive Subject where
  | investment | specificItem | keyTechnology | networkProduct | networkService
  | securityProject | otherMajorMatter | otherMajorActivity
  deriving DecidableEq

@[legal_model] def subjects : LegalModel (List Subject) :=
  ⟨{ source := .inEdition ⟨"cn_02_040", "2015-07-01"⟩ 59 "1" "外商投资、特定物项和关键技术、网络信息技术产品和服务、涉及国家安全事项的建设项目，以及其他重大事项和活动"
     methods := [.literal]
     conclusion := "网络信息技术修饰产品和服务，其他事项或活动须核重大性。"
     scopeNote := "仅识别该分句的明列范围，个案归属及权限另核。" },
   [.investment, .specificItem, .keyTechnology, .networkProduct, .networkService, .securityProject, .otherMajorMatter, .otherMajorActivity]⟩

@[legal_model] def subjectsMapping : LegalModel.EnumerationMapping subjects :=
  { entries := [("外商投资", [.investment]),
                ("特定物项", [.specificItem]),
                ("关键技术", [.keyTechnology]),
                ("网络信息技术产品和服务", [.networkProduct, .networkService]),
                ("涉及国家安全事项的建设项目", [.securityProject]),
                ("其他重大事项和活动", [.otherMajorMatter, .otherMajorActivity])] }

@[legal_model] def reviewScope :
    LegalModel ((Subject → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_040", "2015-07-01"⟩ 59 "1"
       "国家建立国家安全审查和监管的制度和机制，对影响或者可能影响国家安全的外商投资、特定物项和关键技术、网络信息技术产品和服务、涉及国家安全事项的建设项目，以及其他重大事项和活动，进行国家安全审查，有效预防和化解国家安全风险。"
     methods := [.literal]
     conclusion := "至少一项对象归属与实际或可能影响相结合，兜底项也查影响。"
     scopeNote := "只查一般审查范围，不判断特定制度的申报标准。"
     externalFacts := ["同一事项按各完整限定语的归属、实际影响、潜在影响。"] },
   fun belongs actual potential =>
     (subjects.expected.foldr (fun k rest => (belongs k).or rest) .negated).and
       (actual.or potential)⟩

theorem review_iff (b : Subject → FactStatus) (a p : FactStatus) :
    reviewScope.expected b a p = .established ↔
      (∃ k, b k = .established) ∧ (a = .established ∨ p = .established) := by
  simp only [reviewScope, subjects, List.foldr, FactStatus.and_eq_established_iff, either]
  constructor
  · rintro ⟨h, hp⟩
    refine ⟨?_, hp⟩
    rcases h with h|h|h|h|h|h|h|h|h <;> first | exact ⟨_, h⟩ | contradiction
  · rintro ⟨⟨k, hk⟩, hp⟩
    refine ⟨?_, hp⟩
    cases k <;> simp [hk]

theorem residual_risk (p : FactStatus) :
    reviewScope.expected (fun | .otherMajorActivity => .established | _ => .negated)
      .negated p = p := by cases p <;> decide

/-- 分别输出该部门作决定、提出意见的权限条件。监督执行的具体分配不在此判定。 -/
@[legal_model] def reviewRoles : LegalModel
    ((Subject → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_040", "2015-07-01"⟩ 60 "1"
       "中央国家机关各部门依照法律、行政法规行使国家安全审查职责，依法作出国家安全审查决定或者提出安全审查意见并监督执行。"
     methods := [.literal, .systematic]
     supporting := [⟨reviewScope.reading.source, .relatedProvision, "先查同一事项的一般审查范围。"⟩]
     conclusion := "中央国家机关部门须按法律、行政法规分别核实决定与意见权限，不能相互推定。"
     scopeNote := "未核实主体或审查范围时两项未定，不判断实际决定或监督履行。"
     externalFacts := ["主体身份、该部门对本事项的决定权限及意见权限，均含相应审查职责依据。"] },
   fun b a p central decision opinion =>
     let s := central.and (reviewScope.expected b a p)
     (withinScope s decision, withinScope s opinion)⟩

theorem decision_iff (b : Subject → FactStatus) (a p c d o : FactStatus) :
    (reviewRoles.expected b a p c d o).1 = .established ↔
      (c = .established ∧ (∃ k, b k = .established) ∧
        (a = .established ∨ p = .established)) ∧ d = .established := by
  simp only [reviewRoles, withinScope_iff, FactStatus.and_eq_established_iff, review_iff]

theorem opinion_only (b : Subject → FactStatus) (a p d : FactStatus)
    (h : reviewScope.expected b a p = .established) :
    reviewRoles.expected b a p .established d .established = (d, .established) := by
  simp only [reviewRoles, h]
  rfl

/-! ## 第83条。限制公民权利和自由的特别措施。 -/

/-- 第一项单独给出两项要求是否满足，第二项只在本条适用时报告。 -/
@[legal_model] def restriction : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_040", "2015-07-01"⟩ 83 "1"
       "在国家安全工作中，需要采取限制公民权利和自由的特别措施时，应当依法进行，并以维护国家安全的实际需要为限度。"
     methods := [.literal]
     conclusion := "依法进行与未超过实际需要须同时满足，不以已进入紧急状态为前提。"
     scopeNote := "仅核本条两项要求，不授予采取措施的权力，不推定其他对象适用。"
     externalFacts := ["国家安全工作背景、需要采取所述限制公民权利和自由的特别措施、依法进行、未超过维护国家安全实际需要。"] },
   fun work needed lawful limited =>
     let test := lawful.and limited
     (test, withinScope (work.and needed) test)⟩

theorem restrictions_iff (w n l b : FactStatus) :
    (restriction.expected w n l b).2 = .established ↔
      (w = .established ∧ n = .established) ∧ l = .established ∧ b = .established := by
  simp only [restriction, withinScope_iff, FactStatus.and_eq_established_iff]

theorem need_limit (b : FactStatus) :
    restriction.expected .established .established .established b = (b, b) := by
  cases b <;> decide

example : restriction.expected .established .undetermined .established .negated =
    (.negated, .undetermined) := by decide

example : reviewRoles.expected (fun _ => .established) .established .undetermined
    .negated .established .established = (.undetermined, .undetermined) := by decide

/- 回归核对易混的条款位置，尤其是第35条两款、地方两类职责及宪法辅引。 -/
example :
    [decisionMakers.provision, committeeAreas.provision, councilAreas.provision,
     emergencyRole.provision, warRole.provision, matters.provision, crisisDecision.provision,
     presidentialBasis.provision, unifiedCommand.provision, guarantors.provision, managers.provision,
     guarantee.provision, management.provision, subjects.provision, reviewScope.provision,
     reviewRoles.provision, restriction.provision].map (fun p => (p.article, p.paragraph)) =
    [(64,"1"), (35,"2"), (37,"1"), (37,"1"), (35,"1"), (64,"1"), (64,"1"),
     (36,"1"), (38,"1"), (40,"1"), (40,"2"), (40,"1"), (40,"2"), (59,"1"),
     (59,"1"), (60,"1"), (83,"1")] := by decide

example :
    (emergencyRole.supporting ++ warRole.supporting ++ crisisDecision.supporting ++
      presidentialBasis.supporting).map (fun s => s.provision.article) =
    [35, 67, 89, 35, 67, 35, 67, 67, 89, 37, 35, 64, 80] := by decide

example :
    decisionMakers.expected.map decisionMakersRefs.referent =
      [some (.organization npcOrgId), some (.organization npcscOrgId),
       some (.organization stateCouncilOrgId)] ∧
    guarantors.expected.map guarantorsRefs.referent =
      [some (.organizationType localCongressType), some (.organizationType localStandingCommitteeType)] ∧
    managers.expected.map managersRefs.referent = [some (.organizationType localGovernmentType)] := by
  decide

end CnLaw.Semantics.NationalSecurity.Duties

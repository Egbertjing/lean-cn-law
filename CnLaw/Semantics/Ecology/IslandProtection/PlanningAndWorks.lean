import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 《中华人民共和国海岛保护法》规划报送与工程限制
2009-12-26 通过，2010-03-01 施行。所引条款未受 2026-11-06 修改决定影响。
https://www.mee.gov.cn/ywgz/fgbz/fl/202303/t20230314_1019567.shtml

第9、10条核编制协作及报送，第24至27条核有居民海岛开发、施工与岸线手续，
再与第16、37条的地域限制对照。每次只核同一规划或同一项目。
三值事实分别表示已证实、已否定、尚待核实。手续结果不裁判项目效力或处罚。
-/

namespace CnLaw.Semantics.IslandProtection.PlanningAndWorks
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans

/-! ## 规划编制和报送。报批、备案分别取证。 -/

/-- 规划报送的接收方。地方政府限沿海省、自治区本级。 -/
@[legal_model, legal_non_action] inductive Recipient where
  | council | province
  deriving DecidableEq

@[legal_model] def nationalRecipient : LegalModel (List Recipient) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", 9, "1"⟩, "报国务院审批。"⟩
     methods := [.literal]
     conclusion := "全国规划报国务院审批。"
     scopeNote := "只列审批接收方。" }, [.council]⟩

@[legal_model] def nationalTerms : LegalModel.EnumerationMapping nationalRecipient :=
  { entries := [("国务院", [.council])] }

@[legal_model, legal_organization_use] def nationalRefs : OrganizationReferences nationalTerms :=
  ⟨fun | .council => some (.organization stateCouncilOrgId) | .province => none⟩

@[legal_model] def provincialRecipients : LegalModel (List Recipient) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", 10, "1"⟩,
        "报省、自治区人民政府审批，并报国务院备案。"⟩
     methods := [.literal]
     conclusion := "省域规划报本省、自治区政府审批，另报国务院备案。"
     scopeNote := "不含沿海直辖市的专项规划。" }, [.province, .council]⟩

@[legal_model] def provincialTerms : LegalModel.EnumerationMapping provincialRecipients :=
  { entries := [("省、自治区人民政府", [.province]), ("国务院", [.council])] }

@[legal_model, legal_organization_use] def provincialRefs : OrganizationReferences provincialTerms :=
  ⟨fun | .province => some (.organizationType localGovernmentType)
       | .council => some (.organization stateCouncilOrgId)⟩

/-- 牵头事实按所核层级认定。两项会同事实分别核实，报送记录按目的和接收方查询。 -/
@[legal_model] structure Plan where
  oceanLead : FactStatus
  peerDepartments : FactStatus
  military : FactStatus
  submitted : Recipient → FactStatus

@[legal_model] def national : LegalModel (Plan → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", 9, "1"⟩,
        "国务院海洋主管部门会同本级人民政府有关部门、军事机关，依据国民经济和社会发展规划、全国海洋功能区划，组织编制全国海岛保护规划，报国务院审批。"⟩
     methods := [.literal]
     conclusion := "国务院海洋主管部门牵头，两类会同主体均参与，并向国务院报批。"
     scopeNote := "仅查编制主体和报批去向，不核编制依据或审批结果。"
     externalFacts := ["国务院海洋主管部门组织编制、本级有关部门和军事机关会同、报批记录。"] },
   fun p => FactStatus.all ([p.oceanLead, p.peerDepartments, p.military] ++
     nationalRecipient.expected.map p.submitted)⟩

@[legal_model] def provincial : LegalModel (Plan → (Recipient → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", 10, "1"⟩,
        "沿海省、自治区人民政府海洋主管部门会同本级人民政府有关部门、军事机关，依据全国海岛保护规划、省域城镇体系规划和省、自治区土地利用总体规划，组织编制省域海岛保护规划，报省、自治区人民政府审批，并报国务院备案。"⟩
     methods := [.literal]
     conclusion := "沿海省、自治区政府海洋主管部门牵头，会同编制后分别查本级报批和国务院备案。"
     scopeNote := "限省域规划的主体与报送，不判断规划依据、实际批准或备案期限。"
     externalFacts := ["本级海洋主管部门组织编制、本级有关部门和军事机关会同、两类报送记录。"] },
   fun p filed => FactStatus.all ([p.oceanLead, p.peerDepartments, p.military] ++
     provincialRecipients.expected.map fun
       | .province => p.submitted .province
       | .council => filed .council)⟩

theorem national_route (p : Plan) :
    national.expected p = .established ↔ p.oceanLead = .established ∧
      p.peerDepartments = .established ∧ p.military = .established ∧
      p.submitted .council = .established := by
  change FactStatus.all [p.oceanLead, p.peerDepartments, p.military, p.submitted .council] = .established ↔ _
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]

theorem provincial_route (p : Plan) (filed : Recipient → FactStatus) :
    provincial.expected p filed = .established ↔ p.oceanLead = .established ∧
      p.peerDepartments = .established ∧ p.military = .established ∧
      p.submitted .province = .established ∧ filed .council = .established := by
  change FactStatus.all [p.oceanLead, p.peerDepartments, p.military, p.submitted .province, filed .council] = .established ↔ _
  simp only [FactStatus.all,
    FactStatus.and_eq_established_iff, and_true]

/-- 即使向国务院报批，也不能据此补齐省域规划的备案证据。 -/
example : provincial.expected ⟨.established, .established, .established,
    fun _ => .established⟩ (fun _ => .undetermined) = .undetermined := by decide

@[legal_model] def municipal : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", 10, "2"⟩,
        "沿海直辖市人民政府组织编制的城市总体规划，应当包括本行政区域内海岛保护专项规划。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_07_016", "2009-12-26", 10, "3"⟩,
        "省域海岛保护规划和直辖市海岛保护专项规划，应当规定海岛分类保护的具体措施。"⟩, .relatedProvision, "直辖市专项规划须规定分类保护具体措施。"⟩]
     conclusion := "沿海直辖市城市总体规划须纳入本行政区域专项规划，该专项规划还须列具体措施。"
     scopeNote := "只核直辖市两项内容要求。"
     externalFacts := ["纳入专项规划、专项规划规定分类保护具体措施。"] },
   fun included measures => included.and measures⟩

theorem municipal_content (i m : FactStatus) :
    municipal.expected i m = .established ↔ i = .established ∧ m = .established :=
  FactStatus.and_eq_established_iff i m

/-! ## 有居民海岛开发。调查评估、施工顺序与事后拆除各自判断。 -/

/-- 资源状况的调查评估对象。 -/
@[legal_model, legal_non_action] inductive Resource where
  | land | water | energy
  deriving DecidableEq

@[legal_model] def resources : LegalModel (List Resource) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", 24, "1"⟩,
        "有居民海岛的开发、建设应当对海岛土地资源、水资源及能源状况进行调查评估"⟩
     methods := [.literal]
     conclusion := "调查评估逐项覆盖土地资源、水资源和能源状况。"
     scopeNote := "仅列调查评估对象。" }, [.land, .water, .energy]⟩

@[legal_model] def resourceTerms : LegalModel.EnumerationMapping resources :=
  { entries := [("土地资源", [.land]), ("水资源", [.water]), ("能源状况", [.energy])] }

@[legal_model] def assessment :
    LegalModel ((Resource → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", 24, "1"⟩,
        "有居民海岛的开发、建设应当对海岛土地资源、水资源及能源状况进行调查评估，依法进行环境影响评价。海岛的开发、建设不得超出海岛的环境容量。"⟩
     methods := [.literal]
     conclusion := "完成各项调查评估、依法环评且未超环境容量才能同时满足这三项要求。"
     scopeNote := "限有居民海岛开发建设，未核项目总量控制指标。"
     externalFacts := ["各项调查评估完成情况、依法环评情况及是否超出环境容量。"] },
   fun surveyed eia exceeds =>
     (FactStatus.all (resources.expected.map surveyed)).and (eia.and exceeds.not)⟩

theorem assessment_iff (s : Resource → FactStatus) (e x : FactStatus) :
    assessment.expected s e x = .established ↔
      (s .land = .established ∧ s .water = .established ∧ s .energy = .established) ∧
      e = .established ∧ x = .negated := by
  change (FactStatus.all [s .land, s .water, s .energy]).and (e.and x.not) = .established ↔ _
  have hx : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true, hx]

theorem capacity_pending (s : Resource → FactStatus) (h : ∀ r, s r = .established) :
    assessment.expected s .established .undetermined = .undetermined := by
  rw [show s = fun _ => .established from funext h]
  decide

/-- 两种设施建设安排可以任选，均不能替代先行规划。 -/
@[legal_model] def sequenceCheck : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", 25, "1"⟩,
        "在有居民海岛进行工程建设，应当坚持先规划后建设、生态保护设施优先建设或者与工程项目同步建设的原则。"⟩
     methods := [.literal]
     conclusion := "先规划后建设与设施建设安排并列，生态保护设施优先或同步建设均符合后者。"
     scopeNote := "限有居民海岛工程，只核顺序原则。"
     externalFacts := ["规划先行、生态保护设施优先建设、同步建设。"] },
   fun planned priority concurrent => planned.and (priority.or concurrent)⟩

theorem sequence_iff (p a b : FactStatus) :
    sequenceCheck.expected p a b = .established ↔
      p = .established ∧ (a = .established ∨ b = .established) := by
  cases p <;> cases a <;> cases b <;> decide

theorem simultaneous_still_needs_plan (p : FactStatus) :
    sequenceCheck.expected p .negated .established = p := by cases p <;> rfl

@[legal_model] def demolition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", 26, "1"⟩,
        "未经依法批准在有居民海岛沙滩建造的建筑物或者设施，对海岛及其周边海域生态系统造成严重破坏的，应当依法拆除。"⟩
     methods := [.literal]
     conclusion := "有居民海岛沙滩上的建造须同时欠缺依法批准且造成严重生态破坏，才触发本句拆除义务。"
     scopeNote := "限所查建筑物或设施。不推断其他拆除依据或行政处罚。"
     externalFacts := ["是否建于有居民海岛沙滩、是否依法获批、是否造成法定严重破坏。"] },
   fun beach approved severe => beach.and (approved.not.and severe)⟩

theorem demolition_iff (b a s : FactStatus) :
    demolition.expected b a s = .established ↔
      b = .established ∧ a = .negated ∧ s = .established := by
  cases b <;> cases a <;> cases s <;> decide

example : demolition.expected .established .undetermined .established = .undetermined := by decide

/-! ## 同一岸线工程可能同时触及严格限制与保护区禁令。 -/

@[legal_model] def reserveBan : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", 16, "2"⟩,
        "禁止改变自然保护区内海岛的海岸线。"⟩
     methods := [.literal]
     conclusion := "以海岛位于自然保护区内和改变其海岸线为共同条件，不以有无居民分流。"
     scopeNote := "仅核本句禁止范围。"
     externalFacts := ["海岛是否位于自然保护区内、是否改变海岸线。"] },
   fun reserve alters => reserve.and alters⟩

theorem reserve_ban_iff (r a : FactStatus) :
    reserveBan.expected r a = .established ↔ r = .established ∧ a = .established :=
  FactStatus.and_eq_established_iff r a

@[legal_model] def strictRestriction : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", 27, "1"⟩,
        "严格限制填海、围海等改变有居民海岛海岸线的行为，严格限制填海连岛工程建设"⟩
     methods := [.literal]
     conclusion := "改变岸线不限于填海、围海，填海连岛工程也单列受限。"
     scopeNote := "只核有居民海岛上的严格限制范围，不推定绝对禁止。"
     externalFacts := ["改变岸线、填海连岛工程。"] },
   fun alters link => alters.or link⟩

/-- 第一项为明文报批路径的触发，第二项为触发且申请文件、批准均已落实。 -/
@[legal_model] def reclamation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", 27, "1"⟩,
        "严格限制填海、围海等改变有居民海岛海岸线的行为，严格限制填海连岛工程建设；确需填海、围海改变海岛海岸线，或者填海连岛的，项目申请人应当提交项目论证报告、经批准的环境影响评价报告等申请文件，依照《中华人民共和国海域使用管理法》的规定报经批准。"⟩
     methods := [.literal]
     conclusion := "确需填海或围海改变海岸线，或者确需填海连岛，均查论证报告、经批准的环评报告、其他应交文件及用海批准。"
     scopeNote := "限有居民海岛的项目申请人。未命中明示报批条件不解除其他改变岸线行为的严格限制。"
     externalFacts := ["确需、填海或围海、改变岸线、填海连岛、提交两份报告、其他应交文件齐备、依法报经批准。"] },
   fun need fillOrEnclose alters link report approvedEia rest approval =>
     let trigger := need.and ((fillOrEnclose.and alters).or link)
     (trigger, trigger.and (FactStatus.all [report, approvedEia, rest, approval]))⟩

theorem application_iff (n f a l d e o g : FactStatus) :
    (reclamation.expected n f a l d e o g).1 = .established ↔
      n = .established ∧ ((f = .established ∧ a = .established) ∨ l = .established) := by
  change n.and ((f.and a).or l) = .established ↔ _
  cases n <;> cases f <;> cases a <;> cases l <;> decide

theorem other_coast_change (n d e o g : FactStatus) :
    strictRestriction.expected .established .negated = .established ∧
    (reclamation.expected n .negated .established .negated d e o g).1 = .negated := by
  cases n <;> exact ⟨rfl, rfl⟩

theorem paperwork_iff (n f a l d e o g : FactStatus) :
    (reclamation.expected n f a l d e o g).2 = .established ↔
      (reclamation.expected n f a l d e o g).1 = .established ∧
      d = .established ∧ e = .established ∧ o = .established ∧ g = .established := by
  simp only [reclamation, FactStatus.and_eq_established_iff, FactStatus.all, and_true]

/-- 即使记录显示报批手续齐全，也不能从手续推导自然保护区禁令消失。 -/
theorem approval_does_not_displace_ban (r : FactStatus) :
    (reclamation.expected .established .established .established .negated
      .established .established .established .established).2 = .established ∧
    reserveBan.expected r .established = r := by
  cases r <;> decide

/-! ## 领海基点。划界备案不充当工程同意。 -/

@[legal_model] def delineation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", 37, "1"⟩,
        "领海基点所在的海岛，应当由海岛所在省、自治区、直辖市人民政府划定保护范围，报国务院海洋主管部门备案。"⟩
     methods := [.literal]
     conclusion := "海岛所在省级政府划定范围，并向国务院海洋主管部门备案，两项分别核实。"
     scopeNote := "限领海基点所在海岛。不从手续反推具体位置是否在保护范围内。"
     externalFacts := ["所在省、自治区、直辖市人民政府划定及向指定部门备案的记录。"] },
   fun drawn filed => drawn.and filed⟩

theorem delineation_iff (d f : FactStatus) :
    delineation.expected d f = .established ↔ d = .established ∧ f = .established :=
  FactStatus.and_eq_established_iff d f

/-- 对同一活动先核一般禁令的覆盖范围，尚未扣除保护工程例外。 -/
@[legal_model] def zoneScope : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", 37, "2"⟩,
        "禁止在领海基点保护范围内进行工程建设以及其他可能改变该区域地形、地貌的活动。"⟩
     methods := [.literal]
     conclusion := "范围内工程无须另证地形地貌风险，非工程活动须查可能改变地形、地貌的风险。"
     scopeNote := "只核第一句，保护工程另查第二句。"
     externalFacts := ["位于保护范围内、属于工程建设、可能改变区域地形地貌。"] },
   fun inside works risk => inside.and (works.or risk)⟩

theorem zone_scope_iff (i w r : FactStatus) :
    zoneScope.expected i w r = .established ↔
      i = .established ∧ (w = .established ∨ r = .established) := by
  cases i <;> cases w <;> cases r <;> decide

/-- 同一工程的科学论证、主管部门同意及依法办理审批的证据。
最后一项核对同意后依法办理审批的记录。若记录肯定此项却否定同意，工程判断待核。 -/
@[legal_model] structure ProtectionWork where
  necessary : FactStatus
  protectivePurpose : FactStatus
  scientificReview : FactStatus
  consent : FactStatus
  lawfulProcedureAfterConsent : FactStatus

/-- 输出保护工程例外条件是否齐备及综合两句后是否仍落入禁止范围。 -/
@[legal_model] def zoneDecision :
    LegalModel (FactStatus → FactStatus → FactStatus → ProtectionWork → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", 37, "2"⟩,
        "禁止在领海基点保护范围内进行工程建设以及其他可能改变该区域地形、地貌的活动。确需进行以保护领海基点为目的的工程建设的，应当经过科学论证，报国务院海洋主管部门同意后依法办理审批手续。"⟩
     methods := [.literal, .systematic]
     conclusion := "例外仅及确需的保护基点工程，须经科学论证、国务院海洋主管部门同意并在同意后依法办理审批。"
     scopeNote := "首项核工程自身的例外条件，次项再核地域和活动。不能据此推断其他法定许可。"
     externalFacts := ["地点、工程性质、地形地貌风险、必要性、目的、论证、同意及后续手续。"] },
   fun inside works risk p =>
     let exception := FactStatus.all [works, p.necessary, p.protectivePurpose,
       p.scientificReview, p.consent, p.lawfulProcedureAfterConsent]
     let result := (exception, (zoneScope.expected inside works risk).and exception.not)
     match works, p.consent, p.lawfulProcedureAfterConsent with
     | .established, .negated, .established => (.undetermined, .undetermined)
     | _, _, _ => result⟩

theorem exception_iff (i w r : FactStatus) (p : ProtectionWork) :
    (zoneDecision.expected i w r p).1 = .established ↔
      w = .established ∧ p.necessary = .established ∧ p.protectivePurpose = .established ∧
      p.scientificReview = .established ∧ p.consent = .established ∧
      p.lawfulProcedureAfterConsent = .established := by
  obtain ⟨n, purpose, review, consent, later⟩ := p
  cases w <;> cases consent <;> cases later <;>
    simp [zoneDecision, FactStatus.all, FactStatus.and_eq_established_iff]

theorem inconsistent_consent (i r n purpose review : FactStatus) :
    zoneDecision.expected i .established r ⟨n, purpose, review, .negated, .established⟩ =
      (.undetermined, .undetermined) := by rfl

theorem nonwork_risk (i r : FactStatus) (p : ProtectionWork) :
    (zoneDecision.expected i .negated r p).2 = i.and r := by
  cases i <;> cases r <;> rfl

/-- 工程已获主管部门同意，若其他前提成立，后续手续的状态决定禁令是否仍适用。 -/
theorem consent_alone_insufficient (r later : FactStatus) :
    (zoneDecision.expected .established .established r
      ⟨.established, .established, .established, .established, later⟩).2 = later.not := by
  cases later <;> rfl

theorem filing_cannot_replace_consent (r : FactStatus) :
    delineation.expected .established .established = .established ∧
    (zoneDecision.expected .established .established r
      ⟨.established, .established, .established, .undetermined, .undetermined⟩).2 =
        .undetermined := by
  exact ⟨rfl, rfl⟩

example : (zoneDecision.expected .established .established .negated
    ⟨.established, .negated, .established, .established, .established⟩).2 = .established := by
  decide

-- 防止相邻条号错移、将备案挂到报批机关或遗失机关引用。
example :
    let positions := fun (r : Interpretation.Reading LawSource.SourceText) =>
      (r.source :: r.supporting.map (·.source)).map fun s =>
        (s.provision.article, s.provision.paragraph)
    [nationalRecipient.reading, provincialRecipients.reading, national.reading,
      provincial.reading, municipal.reading, resources.reading, assessment.reading,
      sequenceCheck.reading, demolition.reading, reserveBan.reading, strictRestriction.reading,
      reclamation.reading, delineation.reading, zoneScope.reading, zoneDecision.reading].map positions =
      [[(9, "1")], [(10, "1")], [(9, "1")], [(10, "1")], [(10, "2"), (10, "3")],
       [(24, "1")], [(24, "1")], [(25, "1")], [(26, "1")], [(16, "2")], [(27, "1")],
       [(27, "1")], [(37, "1")], [(37, "2")], [(37, "2")]] := by decide

example : nationalRefs.referent .council = some (.organization stateCouncilOrgId) ∧
    provincialRefs.referent .province = some (.organizationType localGovernmentType) ∧
    provincialRefs.referent .council = some (.organization stateCouncilOrgId) := by decide

end CnLaw.Semantics.IslandProtection.PlanningAndWorks

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国防震减灾法》监测保护、临震应急与灾后分工
2008 年修订，2009-05-01 施行。第24、48、49、51、59、60、61、66条节选。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201606/t20160602_780690.html
配套《地震预报管理条例》第15、23条（1998-12-17），只比较市县紧急发布路径。
https://xzfg.moj.gov.cn/front/law/detail?LawID=513

按同一工程、同一预报或同一灾害分别核定。否定限于所问条件，未核或冲突的
同一事实记未定。预报时域与实际发布分开，灾害等级不由震级推算。
-/
namespace CnLaw.Semantics.EarthquakeEmergency.Response
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans

/-! ## 第24条　一般避害与国家重点工程的补救顺序 -/

/-- 工程类别，分别为新建、扩建、改建。 -/
@[legal_model, legal_non_action] inductive Project where
  | newBuild | expansion | alteration
  deriving DecidableEq

@[legal_model] def projects : LegalModel (List Project) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ 24 "1"
       "新建、扩建、改建建设工程，应当避免对地震监测设施和地震观测环境造成危害。"
     methods := [.literal]
     conclusion := "三类工程均须避免危害，两个保护对象分别核查。"
     scopeNote := "仅列一般义务的工程类别，不推定国家重点工程资格。" },
   [.newBuild, .expansion, .alteration]⟩

@[legal_model] def projectTerms : LegalModel.EnumerationMapping projects :=
  { entries := [("新建", [.newBuild]), ("扩建", [.expansion]), ("改建", [.alteration])] }

/-- 两个输入分别指已避免危害监测设施、已避免危害观测环境。 -/
@[legal_model] def avoidance : LegalModel (Option Project → FactStatus → FactStatus → FactStatus) :=
  ⟨{ projects.reading with
     conclusion := "工程属于明列范围时，两方面均避免危害才满足一般避害要求。"
     scopeNote := "类别未核或无法归类时未定，不据此判断补救、开工许可或处罚。" },
   fun kind facility environment => match kind with
   | none => .undetermined
   | some k => if k ∈ projects.expected then facility.and environment else .undetermined⟩

theorem avoidance_iff (k : Option Project) (f e : FactStatus) :
    avoidance.expected k f e = .established ↔
      k ≠ none ∧ f = .established ∧ e = .established := by
  cases k with
  | none => simp [avoidance]
  | some p => cases p <;> simp [avoidance, projects, FactStatus.and_eq_established_iff]

theorem unknown_project (f e : FactStatus) :
    avoidance.expected none f e = .undetermined := rfl

/-- 建设单位的两条义务路径。首项为按法定部门或机构要求增建，次项为新建监测设施。 -/
@[legal_model] def remedy : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := projects.reading.source.atPosition 24 "1"
       "建设国家重点工程，确实无法避免对地震监测设施和地震观测环境造成危害的，建设单位应当按照县级以上地方人民政府负责管理地震工作的部门或者机构的要求，增建抗干扰设施；不能增建抗干扰设施的，应当新建地震监测设施。"
     methods := [.literal]
     conclusion := "国家重点工程且危害确实无法避免时，能增建则按要求增建，不能增建才转为新建。"
     scopeNote := "判断措施选择，未增建不证明不能增建。单一对象受影响能否满足复合事实另核。"
     externalFacts := ["国家重点工程资格、法定危害确实无法避免、增建可行性。"] },
   fun key unavoidable feasible =>
     let trigger := key.and unavoidable
     (trigger.and feasible, trigger.and feasible.not)⟩

theorem remedy_routes (k u f : FactStatus) :
    ((remedy.expected k u f).1 = .established ↔
      (k = .established ∧ u = .established) ∧ f = .established) ∧
    ((remedy.expected k u f).2 = .established ↔
      (k = .established ∧ u = .established) ∧ f = .negated) := by
  cases f <;> simp [remedy, FactStatus.and_eq_established_iff, FactStatus.not]

example : remedy.expected .established .established .undetermined =
    (.undetermined, .undetermined) := rfl

/-! ## 配套条例第15、23条与本法第48条　发布、宣布分别核验 -/

/-- 当地市、县人民政府拟发布的临震预报。时域为精确整秒，不取整，
无法精确表示或尚未核定时用 none。 -/
@[legal_model] structure Bulletin where
  shortPublished : FactStatus
  obviousAnomaly : FactStatus
  urgent : FactStatus
  seconds : Option Nat

@[legal_model] def emergencyTerms : LegalModel (Bulletin → FactStatus) :=
  ⟨{ source := .inEdition ⟨"513", "1998-12-17"⟩ 15 "1"
       "已经发布地震短期预报的地区，如果发现明显临震异常，在紧急情况下，当地市、县人民政府可以发布48小时之内的临震预报，并同时向省、自治区、直辖市人民政府及其负责管理地震工作的机构和国务院地震工作主管部门报告。"
     methods := [.literal]
     conclusion := "已发布短期预报、发现明显临震异常、情况紧急须同时成立。之内包含48小时。"
     scopeNote := "仅查市县发布的明文条件，另须同时报告。零时长未能表明未来预报时域，时间项未定。"
     assumptions := ["每小时3600秒。"]
     externalFacts := ["本地区已发布短期预报、异常、紧急性和拟预报时域。"] },
   fun b => ((b.shortPublished.and b.obviousAnomaly).and b.urgent).and
     (match b.seconds with
      | none | some 0 => .undetermined
      | some s => .ofBool (decide (s ≤ 48 * 3600)))⟩

theorem window_edges (a b c : FactStatus) :
    let facts := (a.and b).and c
    emergencyTerms.expected ⟨a,b,c,some 172799⟩ = facts ∧
    emergencyTerms.expected ⟨a,b,c,some 172800⟩ = facts ∧
    emergencyTerms.expected ⟨a,b,c,some 172801⟩ = .negated ∧
    emergencyTerms.expected ⟨a,b,c,none⟩ = facts.and .undetermined ∧
    emergencyTerms.expected ⟨a,b,c,some 0⟩ = facts.and .undetermined := by
  cases a <;> cases b <;> cases c <;> decide

theorem emergency_iff (a b c : FactStatus) (t : Option Nat) :
    emergencyTerms.expected ⟨a,b,c,t⟩ = .established ↔
      ((a = .established ∧ b = .established) ∧ c = .established) ∧
        ∃ s, t = some s ∧ 0 < s ∧ s ≤ 172800 := by
  cases t with
  | none => simp [emergencyTerms, FactStatus.and_eq_established_iff]
  | some s =>
    cases s with
    | zero => simp [emergencyTerms, FactStatus.and_eq_established_iff]
    | succ n =>
      by_cases h : n ≤ 172799 <;>
        simp [emergencyTerms, FactStatus.and_eq_established_iff, FactStatus.ofBool, h]

/-- 首项表示是否属北京。对已核地域比较两个待核假设。仅检验第15条路径，不判定北京程序实际履行。 -/
@[legal_model] def beijingReadings :
    LegalModel (Interpretation.Candidate (FactStatus × Bulletin) × Interpretation.Candidate (FactStatus × Bulletin)) :=
  ⟨{ source := emergencyTerms.reading.source.atPosition 23 "1"
       "北京市的地震短期预报和临震预报，由国务院地震工作主管部门和北京市人民政府负责管理地震工作的机构，组织召开地震震情会商会，提出地震预报意见，经国务院地震工作主管部门组织评审后，报国务院批准，由北京市人民政府发布。"
     methods := [.literal, .systematic]
     conclusion := "第23条专列北京程序，第15条未明写地域排除。并列紧急例外仍可用与北京专条排除此路径两种假设。"
     scopeNote := "仅考察已核定为当地市县政府的条件假设，不认定存在具备相应身份的现实机关，不采定任一解释。"
     supporting := [⟨emergencyTerms.reading.source, .relatedProvision, "同条例紧急发布条件。"⟩] },
   let general : Interpretation.Candidate (FactStatus × Bulletin) :=
     { id := "emergency", provisionId := "513/15+23", methods := [.literal]
       basis := { kind := .adminRegulation, sourceTitle := "地震预报管理条例第十五条、第二十三条" }
       status := .unverified
       applies := fun x => x.1 ≠ .undetermined
       holds := fun x => emergencyTerms.expected x.2 = .established }
   (general, { general with
       id := "special", methods := [.systematic]
       holds := fun x => x.1 = .negated ∧ emergencyTerms.expected x.2 = .established })⟩

theorem beijing_difference :
    ∃ b : FactStatus × Bulletin, b.1 = .established ∧ beijingReadings.expected.1.applies b ∧ beijingReadings.expected.2.applies b ∧
      beijingReadings.expected.1.holds b ∧ ¬ beijingReadings.expected.2.holds b ∧
      beijingReadings.expected.1.isCurrent = false ∧ beijingReadings.expected.2.isCurrent = false :=
  ⟨⟨.established, ⟨.established, .established, .established, some 172800⟩⟩, rfl,
   fun h => FactStatus.noConfusion h, fun h => FactStatus.noConfusion h, rfl,
   fun h => FactStatus.noConfusion h.1, rfl, rfl⟩

theorem outside_beijing (b : Bulletin) :
    (beijingReadings.expected.1.holds (.negated, b) ∧
     beijingReadings.expected.2.holds (.negated, b)) ↔
      emergencyTerms.expected b = .established := by
  exact ⟨fun h => h.1, fun h => ⟨h, rfl, h⟩⟩

/-- 只问有关省级政府对有关区域宣布临震应急期的依据。 -/
@[legal_model] def declaration : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := projects.reading.source.atPosition 48 "1"
       "地震预报意见发布后，有关省、自治区、直辖市人民政府根据预报的震情可以宣布有关区域进入临震应急期；"
     methods := [.literal]
     conclusion := "已发布预报意见且根据预报震情，才有本句宣布依据。可以宣布不等于已经宣布。"
     scopeNote := "主体或地域不匹配时不作权限结论。发布是否合法及地方准备义务另核。"
     externalFacts := ["有关省级政府与区域是否匹配、预报意见是否已经发布、是否根据预报震情。"] },
   fun competent published based =>
     if competent = .established then published.and based else .undetermined⟩

theorem declaration_iff (g p b : FactStatus) :
    declaration.expected g p b = .established ↔
      g = .established ∧ p = .established ∧ b = .established := by
  cases g <;> simp [declaration, FactStatus.and_eq_established_iff]

/-! ## 第49、51条　启动预案和成立现场指挥机构 -/

@[legal_model, legal_non_action] inductive Grade where
  | ordinary | relativelyMajor | major | exceptional
  deriving DecidableEq

@[legal_model] def grades : LegalModel (List Grade) :=
  ⟨{ source := projects.reading.source.atPosition 49 "1"
       "按照社会危害程度、影响范围等因素，地震灾害分为一般、较大、重大和特别重大四级。"
     methods := [.literal]
     conclusion := "灾害分四级，较大与重大分列。"
     scopeNote := "按国务院规定外部定级，不等同于应急响应级别。" },
   [.ordinary, .relativelyMajor, .major, .exceptional]⟩

@[legal_model] def gradeTerms : LegalModel.EnumerationMapping grades :=
  { entries := [("一般", [.ordinary]), ("较大", [.relativelyMajor]),
                ("重大", [.major]), ("特别重大", [.exceptional])] }

/-- 发生地市县政府、发生地省级政府、国务院。 -/
@[legal_model, legal_non_action] inductive Organizer where
  | cityCounty | provincial | council
  deriving DecidableEq

@[legal_model] def assignments : LegalModel (List (Grade × Organizer)) :=
  ⟨{ source := projects.reading.source.atPosition 49 "2"
       "一般或者较大地震灾害发生后，地震发生地的市、县人民政府负责组织有关部门启动地震应急预案；重大地震灾害发生后，地震发生地的省、自治区、直辖市人民政府负责组织有关部门启动地震应急预案；特别重大地震灾害发生后，国务院负责组织有关部门启动地震应急预案。"
     methods := [.literal, .systematic]
     conclusion := "一般和较大共用市县层级，重大上移至省级，特别重大由国务院组织启动。"
     scopeNote := "限组织有关部门启动预案，不细分市县内部职责。"
     supporting := [⟨grades.reading.source, .relatedProvision, "同条第一款的灾害分级。"⟩] },
   [(.ordinary, .cityCounty), (.relativelyMajor, .cityCounty),
    (.major, .provincial), (.exceptional, .council)]⟩

@[legal_model] def assignmentTerms : LegalModel.EnumerationMapping assignments :=
  { entries := [
      ("一般或者较大地震灾害发生后，地震发生地的市、县人民政府",
        [(.ordinary, .cityCounty), (.relativelyMajor, .cityCounty)]),
      ("重大地震灾害发生后，地震发生地的省、自治区、直辖市人民政府",
        [(.major, .provincial)]),
      ("特别重大地震灾害发生后，国务院", [(.exceptional, .council)])] }

@[legal_model, legal_organization_use] def assignmentRefs : OrganizationReferences assignmentTerms :=
  ⟨fun pair => match pair.2 with
    | .council => some (.organization stateCouncilOrgId)
    | .cityCounty | .provincial => some (.organizationType localGovernmentType)⟩

@[legal_model] def activate : LegalModel (Option Grade → Option Organizer) :=
  ⟨{ assignments.reading with
     conclusion := "按已核定的灾害等级查找负责组织启动的层级。"
     externalFacts := ["已发生灾害的等级，未知或记录矛盾用 none。"] },
   fun g => g.bind fun k => assignments.expected.lookup k⟩

theorem activation_routes (g : Option Grade) :
    (activate.expected g = some .cityCounty ↔ g = some .ordinary ∨ g = some .relativelyMajor) ∧
    (activate.expected g = some .provincial ↔ g = some .major) ∧
    (activate.expected g = some .council ↔ g = some .exceptional) ∧
    (activate.expected g = none ↔ g = none) := by
  cases g with
  | none => decide
  | some k => cases k <;> decide

/-- 国务院抗震救灾指挥机构在灾区成立现场指挥机构、按需设工作组。 -/
@[legal_model] def fieldCommand : LegalModel (Option Grade → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := projects.reading.source.atPosition 51 "1"
       "特别重大地震灾害发生后，国务院抗震救灾指挥机构在地震灾区成立现场指挥机构，并根据需要设立相应的工作组，统一组织领导、指挥和协调抗震救灾工作。"
     methods := [.literal]
     conclusion := "特别重大时成立现场指挥机构，工作组另取决于需要。"
     scopeNote := "只判本款两项要求，不排除其他等级有其他指挥安排。"
     externalFacts := ["灾害等级和工作组需要。"] },
   fun g need =>
     let field := match g with
       | none => FactStatus.undetermined
       | some k => .ofBool (decide (k = .exceptional))
     (field, field.and need)⟩

theorem command_and_activation (g : Option Grade) (n : FactStatus) :
    ((fieldCommand.expected g n).1 = .established ↔ activate.expected g = some .council) ∧
    ((fieldCommand.expected g n).2 = .established ↔
      activate.expected g = some .council ∧ n = .established) := by
  cases g with
  | none => cases n <;> decide
  | some k => cases k <;> cases n <;> decide

/-! ## 第59至61条　安置安全、选址与交还 -/

/-- 问是否有安置需要并满足安全前提，不以安全尚未落实否定安置需要。 -/
@[legal_model] def placement : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := projects.reading.source.atPosition 59 "1"
       "地震灾区受灾群众需要过渡性安置的，应当根据地震灾区的实际情况，在确保安全的前提下，采取灵活多样的方式进行安置。"
     methods := [.literal]
     conclusion := "受灾群众需要安置时，采取灵活方式仍以确保安全为前提。"
     scopeNote := "只核需要与安全两项，不判安置方式是否符合当地实际。"
     externalFacts := ["安置需要、方案能否确保安全。"] },
   FactStatus.and⟩

@[legal_model] structure Site where
  accessible : FactStatus
  facilitatesRecovery : FactStatus
  onActiveFault : FactStatus
  seriousSecondaryRisk : FactStatus

@[legal_model] def siting : LegalModel (Site → FactStatus) :=
  ⟨{ source := projects.reading.source.atPosition 60 "1"
       "过渡性安置点应当设置在交通条件便利、方便受灾群众恢复生产和生活的区域，并避开地震活动断层和可能发生严重次生灾害的区域。"
     methods := [.literal]
     conclusion := "交通便利、方便恢复生产生活并同时避开两类危险区域，才满足选址条件。"
     scopeNote := "不从选址合格推定整体安全、规模及配套合格。"
     externalFacts := ["便利程度、恢复生产生活条件、是否位于活动断层或可能发生严重次生灾害的区域。"] },
   fun s => (s.accessible.and s.facilitatesRecovery).and
     (s.onActiveFault.not.and s.seriousSecondaryRisk.not)⟩

theorem safe_placement_iff (need safe : FactStatus) (s : Site) :
    (placement.expected need safe = .established ∧ siting.expected s = .established) ↔
    (need = .established ∧ safe = .established) ∧
    (s.accessible = .established ∧ s.facilitatesRecovery = .established) ∧
    s.onActiveFault = .negated ∧ s.seriousSecondaryRisk = .negated := by
  have neg (a : FactStatus) : a.not = .established ↔ a = .negated := by cases a <;> decide
  simp only [placement, siting, FactStatus.and_eq_established_iff, neg]

/-- 选址条件全满足也不能填补方案安全证据。 -/
theorem safety_independent (s : Site) (h : siting.expected s = .established) :
    (placement.expected .established .undetermined).and (siting.expected s) = .undetermined := by
  rw [h]
  rfl

theorem fault_veto (a r hazard : FactStatus) :
    siting.expected ⟨a,r,.established,hazard⟩ = .negated := by
  cases a <;> cases r <;> cases hazard <;> decide

/-- 到期时是否触发复垦后交还，以及是否同时具备触发事实与履行顺序。 -/
@[legal_model] def handback :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := projects.reading.source.atPosition 61 "2"
       "到期未转为永久性用地的，应当复垦后交还原土地使用者。"
     methods := [.literal]
     conclusion := "到期未转永久用地才触发本句，须交还原土地使用者且在交还前已复垦。"
     scopeNote := "限过渡性安置用地，不判断先行使用手续或具体到期日。"
     externalFacts := ["是否到期、届时是否已转永久、是否交还原使用者、是否先复垦。交还对象与先后次序分别核对，未交还时顺序记未定。"] },
   fun expired permanent returned prior =>
     let due := expired.and permanent.not
     (due, due.and (returned.and prior))⟩

theorem handback_order (e p r before : FactStatus) :
    ((handback.expected e p r before).1 = .established ↔ e = .established ∧ p = .negated) ∧
    ((handback.expected e p r before).2 = .established ↔
      (e = .established ∧ p = .negated) ∧ r = .established ∧ before = .established) := by
  cases p <;> simp [handback, FactStatus.and_eq_established_iff, FactStatus.not]

/-! ## 第66条　重建规划的编制与报批 -/

/-- 共同编制、该路径下已满足批准前提、灾区省级政府按需编制。 -/
@[legal_model] structure Planning where
  joint : FactStatus
  approvalGate : FactStatus
  provincial : FactStatus
  deriving DecidableEq

@[legal_model] def planning : LegalModel (Option Grade → FactStatus → FactStatus → Planning) :=
  ⟨{ source := projects.reading.source.atPosition 66 "1"
       "特别重大地震灾害发生后，国务院经济综合宏观调控部门会同国务院有关部门与地震灾区的省、自治区、直辖市人民政府共同组织编制地震灾后恢复重建规划，报国务院批准后组织实施；重大、较大、一般地震灾害发生后，由地震灾区的省、自治区、直辖市人民政府根据实际需要组织编制地震灾后恢复重建规划。"
     methods := [.literal]
     conclusion := "特别重大由国务院经济综合宏观调控部门会同国务院有关部门与灾区省级政府共同组织编制，报国务院批准后组织实施。其余三级由灾区省级政府按实际需要组织编制。"
     scopeNote := "批准项只查共同编制路径的批准前提，不证明已编制或已经实施。"
     externalFacts := ["等级、实际编制需要、实施前国务院批准事实。"] },
   fun g need approved => match g with
   | none => ⟨.undetermined, .undetermined, .undetermined⟩
   | some .exceptional => ⟨.established, approved, .negated⟩
   | some .ordinary | some .relativelyMajor | some .major => ⟨.negated, .negated, need⟩⟩

theorem planning_routes (g : Grade) (n a : FactStatus) :
    planning.expected (some g) n a =
      if activate.expected (some g) = some .council then ⟨.established, a, .negated⟩
      else ⟨.negated, .negated, n⟩ := by
  cases g <;> rfl

theorem unknown_grade (n a : FactStatus) :
    activate.expected none = none ∧
    fieldCommand.expected none n = (.undetermined, FactStatus.undetermined.and n) ∧
    planning.expected none n a = ⟨.undetermined, .undetermined, .undetermined⟩ :=
  ⟨rfl, rfl, rfl⟩

-- 同法相邻条文不能互换，另核对配套条例的条号及启动主体的机关投影。
example :
    [projects.reading.source, remedy.reading.source, emergencyTerms.reading.source,
     beijingReadings.reading.source, declaration.reading.source, grades.reading.source,
     assignments.reading.source, fieldCommand.reading.source, placement.reading.source,
     siting.reading.source, handback.reading.source, planning.reading.source].map
       (fun s => s.provision.article) = [24,24,15,23,48,49,49,51,59,60,61,66] := rfl

example : assignments.expected.map assignmentRefs.referent =
    [some (.organizationType localGovernmentType), some (.organizationType localGovernmentType),
     some (.organizationType localGovernmentType), some (.organization stateCouncilOrgId)] := rfl

end CnLaw.Semantics.EarthquakeEmergency.Response

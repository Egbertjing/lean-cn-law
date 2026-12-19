import CnLaw.Semantics.Constitutional.EthnicUnity.Editions
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《中华人民共和国民族团结进步促进法》社区、跨区域服务和教育保障
2026-03-12 通过，2026-07-01 施行。第22、23条比较地方职责，第24、25条比较
地域与人员条件，第26条第3款核学校措施，第50条第1款核规划、计划与预算。
仅判断所引分句。履行事实均由外部逐项核定，未核定保留未决，不作处罚判断。
-/
namespace CnLaw.Semantics.Constitutional.EthnicUnity.CommunityServices
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.OrganizationAuthority (stateCouncilOrgId)
open Editions (ethnicUnityFamily)

/-- 地方政府用实核层级，未知填 none。中央人民政府不填地方层级。
主体不明、主体不符或中央机关带有地方层级时，均不据此判断履行情况。 -/
@[legal_model] structure Authority where
  actor : OrgRef
  localLevel : Option Level

/-- “县级以上”按通常文义含县级。这里判断主体范围，低于县级只否定该层级条件。 -/
@[legal_model] def countyScope (g : Authority) : FactStatus :=
  if g.actor = .organizationType localGovernmentType then
    match g.localLevel with
    | some .belowCounty => .negated
    | some .county | some .aboveCounty => .established
    | none => .undetermined
  else if g.actor = .organization stateCouncilOrgId ∧ g.localLevel = none then
    .established
  else .undetermined

/-- 仅在适用范围确定时评价本分句履行。 -/
@[legal_model] def assess (scope performance : FactStatus) : FactStatus :=
  if scope = .established then performance else .undetermined

/-- 统筹同时涉及规划和配置，两项均须纳入统筹。 -/
@[legal_model, legal_non_action] inductive Resource where
  | planning -- 经济社会发展规划
  | allocation -- 公共资源配置
  deriving DecidableEq

@[legal_model] def coordination : LegalModel (List Resource) :=
  ⟨{ source := ethnicUnityFamily.source .enacted2026 22 "1"
       "县级以上人民政府应当统筹经济社会发展规划和公共资源配置"
     methods := [.literal]
     conclusion := "统筹同时涉及规划和配置，两项均须纳入统筹。"
     scopeNote := "只核互嵌式社区建设的统筹环节，不以此认定社会条件已经完善。"
     externalFacts := ["政府身份、层级及两项是否纳入同一统筹安排。"] },
   [.planning, .allocation]⟩

@[legal_model] def coordinationMapping : LegalModel.EnumerationMapping coordination :=
  { entries := [("经济社会发展规划", [.planning]),
                ("公共资源配置", [.allocation])] }

@[legal_model] def coordinated : LegalModel (Authority → (Resource → FactStatus) → FactStatus) :=
  ⟨coordination.reading, fun g f => assess (countyScope g) (.all (coordination.expected.map f))⟩

theorem coordination_iff (g : Authority) (f : Resource → FactStatus) :
    coordinated.expected g f = .established ↔ countyScope g = .established ∧
      f .planning = .established ∧ f .allocation = .established := by
  by_cases h : countyScope g = .established <;>
    simp [coordinated, assess, h, coordination, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第23条第3款没有把共同参与限于县级以上。 -/
@[legal_model] def communityActor : LegalModel (List OrgType) :=
  ⟨{ source := ethnicUnityFamily.source .enacted2026 23 "3" "地方各级人民政府"
     methods := [.literal]
     conclusion := "地方政府各层级均列入本款。"
     scopeNote := "只识别主体类别，不判断实际机关是否存在。" }, [localGovernmentType]⟩

@[legal_model] def communityActorMapping : LegalModel.EnumerationMapping communityActor :=
  { entries := [("地方各级人民政府", [localGovernmentType])] }

@[legal_model, legal_organization_use] def communityRefs :
    OrganizationReferences communityActorMapping := ⟨fun t => some (.organizationType t)⟩

/-- 各领域都要组织和引导共同参与。 -/
@[legal_model, legal_non_action] inductive Participation where
  | construction -- 社区建设
  | governance -- 社区治理
  | activities -- 社区活动
  deriving DecidableEq

@[legal_model] def fields : LegalModel (List Participation) :=
  ⟨{ source := ethnicUnityFamily.source .enacted2026 23 "3"
       "地方各级人民政府应当组织和引导各族群众共同参与社区建设、社区治理、社区活动"
     methods := [.literal]
     conclusion := "各领域都要组织和引导共同参与。"
     scopeNote := "只核共同参与，不推断社会服务支持情况。"
     externalFacts := ["地方政府身份，各领域分别有无组织、有无引导。"] },
   [.construction, .governance, .activities]⟩

@[legal_model] def fieldsMapping : LegalModel.EnumerationMapping fields :=
  { entries := [("社区建设", [.construction]),
                ("社区治理", [.governance]),
                ("社区活动", [.activities])] }

@[legal_model] def participation :
    LegalModel (Authority → (Participation → FactStatus) → (Participation → FactStatus) → FactStatus) :=
  ⟨fields.reading, fun g organize guide =>
    if (communityActor.expected.map OrgRef.organizationType).contains g.actor then
      .all (fields.expected.map fun p => (organize p).and (guide p))
    else .undetermined⟩

theorem participation_iff (l : Option Level) (o d : Participation → FactStatus) :
    participation.expected ⟨.organizationType localGovernmentType, l⟩ o d = .established ↔
      ∀ p, o p = .established ∧ d p = .established := by
  change FactStatus.all (fields.expected.map fun p => (o p).and (d p)) = .established ↔ _
  rw [FactStatus.all_eq_established_iff]
  constructor
  · intro h p
    apply (FactStatus.and_eq_established_iff _ _).mp
    apply h
    exact List.mem_map.mpr ⟨p, by cases p <;> decide, rfl⟩
  · intro h x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact (FactStatus.and_eq_established_iff _ _).mpr (h p)

/-- 同一地方政府即使层级不详或低于县级，仍可评价社区参与，不能评价第22条统筹履行。 -/
theorem local_boundary (l : Option Level) (h : l = none ∨ l = some .belowCounty)
    (f : Resource → FactStatus) (o d : Participation → FactStatus) :
    coordinated.expected ⟨.organizationType localGovernmentType, l⟩ f = .undetermined ∧
    participation.expected ⟨.organizationType localGovernmentType, l⟩ o d =
      participation.expected ⟨.organizationType localGovernmentType, some .county⟩ o d := by
  rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-! ## 第24、25条：人口流动服务与就业创业权益 -/

@[legal_model] def routes24 : LegalModel (List (FactStatus × FactStatus)) :=
  ⟨{ source := ethnicUnityFamily.source .enacted2026 24 "1" "民族地区之间、民族地区与其他地区之间"
     methods := [.literal]
     conclusion := "两端均为民族地区或仅一端为民族地区，后者不分方向。"
     scopeNote := "只列两端属性，跨区域另核。" },
   [(.established, .established), (.established, .negated), (.negated, .established)]⟩

@[legal_model] def mapping24 : LegalModel.EnumerationMapping routes24 :=
  { entries := [("民族地区之间", [(.established, .established)]),
                ("民族地区与其他地区之间", [(.established, .negated), (.negated, .established)])] }

@[legal_model] def routes25 : LegalModel (List (FactStatus × FactStatus)) :=
  ⟨{ source := ethnicUnityFamily.source .enacted2026 25 "1" "民族地区之间、民族地区与其他地区之间"
     methods := [.literal]
     conclusion := "两端均为民族地区或仅一端为民族地区，后者不分方向。"
     scopeNote := "只列两端属性，跨区域另核。" },
   [(.established, .established), (.established, .negated), (.negated, .established)]⟩

@[legal_model] def mapping25 : LegalModel.EnumerationMapping routes25 :=
  { entries := [("民族地区之间", [(.established, .established)]),
                ("民族地区与其他地区之间", [(.established, .negated), (.negated, .established)])] }

/-- 按同一时点、同一地域划分核定是否跨区域，起点、终点是否民族地区。区域属性不取决于公民民族身份。 -/
@[legal_model] structure Journey where
  crossing : FactStatus
  origin : FactStatus
  destination : FactStatus

/-- 两端属性已知时，先查同一地区的资料是否矛盾，再查表。跨区域且一端确属民族地区即可。 -/
@[legal_model] def Journey.covered (j : Journey) (pairs : List (FactStatus × FactStatus)) : FactStatus :=
  if j.origin = .undetermined ∨ j.destination = .undetermined then
    j.crossing.and (j.origin.or j.destination)
  else if j.crossing = .negated ∧ j.origin ≠ j.destination then
    .undetermined
  else j.crossing.and (.ofBool (pairs.contains (j.origin, j.destination)))

/-- 第一项是地域条件，第二项是本次平台共建和信息共享两方面的履行。 -/
@[legal_model] def mobility :
    LegalModel (Authority → Journey → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ethnicUnityFamily.source .enacted2026 24 "1"
       "县级以上人民政府应当加强民族地区之间、民族地区与其他地区之间人口流动服务平台的共建和信息的共享"
     methods := [.literal]
     conclusion := "符合地域条件时，加强平台共建和信息共享须同时核实，不要求流动人员已经就业。"
     scopeNote := "仅核这两项措施，不认定政务服务便利化成效。"
     externalFacts := ["政府身份、层级、跨区域与两端属性、是否加强共建及共享。"] },
   fun g j platform sharing =>
     let area := j.covered routes24.expected
     (area, assess ((countyScope g).and area) (platform.and sharing))⟩

/-- 第一项独立判定公民是否落入本句保障对象，第二项判定该政府的保障义务是否触发。 -/
@[legal_model] def protection :
    LegalModel (Authority → Journey → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ethnicUnityFamily.source .enacted2026 25 "1"
       "县级以上人民政府应当依法保障民族地区之间、民族地区与其他地区之间跨区域就业创业公民的合法权益"
     methods := [.literal]
     conclusion := "就业、创业任一即可，另须具备公民身份并符合跨区域及地区组合。"
     scopeNote := "只核权益保障对象与义务触发，不判权益内容、培训或职业服务。"
     externalFacts := ["政府身份、层级、跨区域与两端属性、公民身份、该次就业及创业事实。"] },
   fun g j citizen job venture =>
     let target := (j.covered routes25.expected).and (citizen.and (job.or venture))
     (target, assess (countyScope g) target)⟩

theorem area_iff (g : Authority) (j : Journey) (p s : FactStatus) :
    (mobility.expected g j p s).1 = .established ↔ j.crossing = .established ∧
      (j.origin = .established ∨ j.destination = .established) := by
  change j.covered routes24.expected = .established ↔ _
  obtain ⟨x, a, b⟩ := j
  cases x <;> cases a <;> cases b <;> decide

theorem mobility_iff (g : Authority) (j : Journey) (p s : FactStatus) :
    (mobility.expected g j p s).2 = .established ↔
      (countyScope g = .established ∧ (mobility.expected g j p s).1 = .established) ∧
      p = .established ∧ s = .established := by
  simp only [mobility, assess, FactStatus.and_eq_established_iff]
  split <;> simp_all [FactStatus.and_eq_established_iff]

theorem protection_iff (g : Authority) (j : Journey) (c w v : FactStatus) :
    (protection.expected g j c w v).2 = .established ↔ countyScope g = .established ∧
      (mobility.expected g j .undetermined .undetermined).1 = .established ∧
      c = .established ∧ (w = .established ∨ v = .established) := by
  have hor : w.or v = .established ↔ w = .established ∨ v = .established := by
    cases w <;> cases v <;> decide
  by_cases h : countyScope g = .established <;>
    simp [protection, mobility, assess, h, FactStatus.and_eq_established_iff, hor, routes24, routes25]

/-- 即使不就业也不创业，流动服务仍可满足两项要求。 -/
theorem mobility_without_work (g : Authority) (h : countyScope g = .established)
    (b : FactStatus) :
    (mobility.expected g ⟨.established, .established, b⟩ .established .established).2 = .established ∧
    (protection.expected g ⟨.established, .established, b⟩ .established .negated .negated).2 = .negated := by
  cases b <;> simp only [mobility, protection, h] <;> exact ⟨rfl, rfl⟩

/-- 同一地域在同一口径下不能兼有相反属性。即使就业属实，也不能由冲突资料作结论。 -/
theorem inconsistent_area (g : Authority) (p s v : FactStatus) :
    let j : Journey := ⟨.negated, .established, .negated⟩
    mobility.expected g j p s = (.undetermined, .undetermined) ∧
    protection.expected g j .established .established v = (.undetermined, .undetermined) := by
  simp only [mobility, protection]
  cases countyScope g <;> cases v <;> exact ⟨rfl, rfl⟩

example : (mobility.expected ⟨.unidentified, none⟩ ⟨.negated, .negated, .established⟩
    .undetermined .undetermined).1 = .undetermined := rfl

theorem unknown_destination (g : Authority) (p s : FactStatus) :
    (mobility.expected g ⟨.established, .negated, .undetermined⟩ p s) =
      (.undetermined, .undetermined) := by
  unfold mobility
  dsimp only
  cases countyScope g <;> rfl

/-- 学校与学生特点均须考虑，三方面均核促进措施。 -/
@[legal_model, legal_non_action] inductive StudentGoal where
  | learning -- 共同学习
  | living -- 共同生活
  | growth -- 共同成长进步
  deriving DecidableEq

@[legal_model] def goals : LegalModel (List StudentGoal) :=
  ⟨{ source := ethnicUnityFamily.source .enacted2026 26 "3"
       "各级各类学校及其他教育机构应当结合学校和学生的特点，促进各族学生共同学习、共同生活、共同成长进步"
     methods := [.literal]
     conclusion := "学校与学生特点均须考虑，三方面均核促进措施。"
     scopeNote := "不以学生已经达到特定结果为条件。"
     externalFacts := ["是否为学校或其他教育机构，是否结合双方特点，各目标的促进措施。"] },
   [.learning, .living, .growth]⟩

@[legal_model] def goalsMapping : LegalModel.EnumerationMapping goals :=
  { entries := [("共同学习", [.learning]),
                ("共同生活", [.living]),
                ("共同成长进步", [.growth])] }

@[legal_model] def school :
    LegalModel (FactStatus → FactStatus → FactStatus → (StudentGoal → FactStatus) → FactStatus) :=
  ⟨goals.reading, fun institution campus students f =>
     assess institution ((campus.and students).and (.all (goals.expected.map f)))⟩

theorem school_iff (i a b : FactStatus) (f : StudentGoal → FactStatus) :
    school.expected i a b f = .established ↔ i = .established ∧
      (a = .established ∧ b = .established) ∧ f .learning = .established ∧
      f .living = .established ∧ f .growth = .established := by
  cases i <;> simp [school, assess, goals, FactStatus.all, FactStatus.and_eq_established_iff]

example : school.expected .established .established .undetermined (fun _ => .established) =
    .undetermined := rfl

/-- 规划和年度计划纳入两项工作，预算列入相关经费。 -/
@[legal_model, legal_non_action] inductive Instrument where
  | plan -- 国民经济和社会发展规划
  | annual -- 年度计划
  | budget -- 预算
  deriving DecidableEq

@[legal_model] def instruments : LegalModel (List Instrument) :=
  ⟨{ source := ethnicUnityFamily.source .enacted2026 50 "1"
       "县级以上人民政府应当将铸牢中华民族共同体意识、促进民族团结进步工作纳入国民经济和社会发展规划及年度计划，将相关工作经费列入预算"
     methods := [.literal]
     conclusion := "规划和年度计划纳入两项工作，预算列入相关经费。"
     scopeNote := "仅核政府安排，不代替财政部门指导监督。"
     externalFacts := ["政府身份、层级、两份计划文件是否各纳入全部所述工作、经费列支情况。"] },
   [.plan, .annual, .budget]⟩

@[legal_model] def instrumentsMapping : LegalModel.EnumerationMapping instruments :=
  { entries := [("国民经济和社会发展规划", [.plan]),
                ("年度计划", [.annual]),
                ("预算", [.budget])] }

@[legal_model] def provision : LegalModel (Authority → (Instrument → FactStatus) → FactStatus) :=
  ⟨instruments.reading, fun g f => assess (countyScope g) (.all (instruments.expected.map f))⟩

theorem provision_iff (g : Authority) (f : Instrument → FactStatus) :
    provision.expected g f = .established ↔ countyScope g = .established ∧
      f .plan = .established ∧ f .annual = .established ∧ f .budget = .established := by
  by_cases h : countyScope g = .established <;>
    simp [provision, assess, h, instruments, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 已纳入规划及年度计划时，经费未列入或待查均不能由两份文件补足。 -/
theorem budget_independent (b : FactStatus) (l : Level) (h : l ≠ .belowCounty) :
    provision.expected ⟨.organizationType localGovernmentType, some l⟩
      (fun | .budget => b | _ => .established) = b := by
  cases l <;> cases b <;> first | rfl | exact absurd rfl h

theorem missing_level (f : Instrument → FactStatus) (j : Journey) (p s c w v : FactStatus) :
    let g : Authority := ⟨.organizationType localGovernmentType, none⟩
    provision.expected g f = .undetermined ∧
    (mobility.expected g j p s).2 = .undetermined ∧
    (protection.expected g j c w v).2 = .undetermined := by
  cases j
  simp only [provision, mobility, protection]
  generalize Journey.covered _ routes24.expected = a
  cases a <;> exact ⟨rfl, rfl, rfl⟩

/-- 中央人民政府不具地方层级。输入矛盾或机关未识别时不能确认统筹履行。 -/
theorem authority_boundary (l : Level) (f : Resource → FactStatus) :
    coordinated.expected ⟨.organization stateCouncilOrgId, some l⟩ f = .undetermined ∧
    coordinated.expected ⟨.unidentified, none⟩ f = .undetermined ∧
    coordinated.expected ⟨.organization stateCouncilOrgId, none⟩ f =
      coordinated.expected ⟨.organizationType localGovernmentType, some .county⟩ f := by
  exact ⟨rfl, rfl, rfl⟩

example : communityRefs.referent localGovernmentType = some (.organizationType localGovernmentType) := rfl

-- 两条地域表文字完全相同，核对各分句的条号，防止误挂到相邻条文。
example :
    coordination.reading.source.provision.article = 22 ∧
    communityActor.reading.source.provision.article = 23 ∧
    fields.reading.source.provision.article = 23 ∧
    routes24.reading.source.provision.article = 24 ∧
    mobility.reading.source.provision.article = 24 ∧
    routes25.reading.source.provision.article = 25 ∧
    protection.reading.source.provision.article = 25 ∧
    goals.reading.source.provision.article = 26 ∧
    instruments.reading.source.provision.article = 50 := by decide

end CnLaw.Semantics.Constitutional.EthnicUnity.CommunityServices

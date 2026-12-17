import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国无障碍环境建设法》设施建设、信息提供与投诉处理
2023-06-28 通过，2023-09-01 施行。全国人大常委会公报 2023 年第 5 号。
https://wb.flk.npc.gov.cn/flfg/PDF/c845735d7d86448e9849051acbcb4aba.pdf

第12、18、22、24条先查设施，第29、37条查信息，第62条另查接件后的义务。
每次核对同一事项。事实有争议填未定。否定只针对所问要件，不作免责或处罚判断。
-/

namespace CnLaw.Semantics.Social.AccessibilityConstruction.FacilitiesAndInformation
open CnLaw CnLaw.Organization FactStatus

@[legal_auxiliary "三值析取确证条件，用来展开选择要件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定的确证条件"]
private theorem absent (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

/-- 工程类别分别核定，任一类别均可触发标准要求。 -/
@[legal_model, legal_non_action] inductive ProjectKind where
  | newBuild | alteration | extension
  deriving DecidableEq, Repr

@[legal_model] def kinds : LegalModel (List ProjectKind) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 12, "1"⟩,
        "新建、改建、扩建"⟩
     methods := [.literal]
     conclusion := "工程类别分别核定，任一类别均可触发标准要求。"
     scopeNote := "仅列本款明示词项，具体事实另核。" },
   [.newBuild, .alteration, .extension]⟩

@[legal_model] def kindsMapping : LegalModel.EnumerationMapping kinds :=
  { entries := [("新建", [.newBuild]),
                ("改建", [.alteration]),
                ("扩建", [.extension])] }

/-- 六类对象明确列名，等字涵盖的其他对象另核。 -/
@[legal_model, legal_non_action] inductive Site where
  | housing | neighbourhood | publicBuilding | publicPlace | transport | road
  deriving DecidableEq, Repr

@[legal_model] def sites : LegalModel (List Site) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 12, "1"⟩,
        "居住建筑、居住区、公共建筑、公共场所、交通运输设施、城乡道路"⟩
     methods := [.literal]
     conclusion := "六类对象明确列名，等字涵盖的其他对象另核。"
     scopeNote := "仅列本款明示词项，具体事实另核。" },
   [.housing, .neighbourhood, .publicBuilding, .publicPlace, .transport, .road]⟩

@[legal_model] def sitesMapping : LegalModel.EnumerationMapping sites :=
  { entries := [("居住建筑", [.housing]),
                ("居住区", [.neighbourhood]),
                ("公共建筑", [.publicBuilding]),
                ("公共场所", [.publicPlace]),
                ("交通运输设施", [.transport]),
                ("城乡道路", [.road])] }

/-- 以五个工程环节为索引，逐项记录与主体工程的同步情况。 -/
@[legal_model, legal_non_action] inductive Stage where
  | planning | design | construction | acceptance | delivery
  deriving DecidableEq, Repr

@[legal_model] def stages : LegalModel (List Stage) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 12, "2"⟩,
        "同步规划、同步设计、同步施工、同步验收、同步交付使用"⟩
     methods := [.literal]
     conclusion := "以五个工程环节为索引，逐项记录与主体工程的同步情况。"
     scopeNote := "仅列本款明示词项，具体事实另核。" },
   [.planning, .design, .construction, .acceptance, .delivery]⟩

@[legal_model] def stagesMapping : LegalModel.EnumerationMapping stages :=
  { entries := [("同步规划", [.planning]),
                ("同步设计", [.design]),
                ("同步施工", [.construction]),
                ("同步验收", [.acceptance]),
                ("同步交付使用", [.delivery])] }

@[legal_model] def standardDue :
    LegalModel ((ProjectKind → FactStatus) → (Site → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 12, "1"⟩,
        "新建、改建、扩建的居住建筑、居住区、公共建筑、公共场所、交通运输设施、城乡道路等，应当符合无障碍设施工程建设标准。"⟩
     methods := [.literal]
     conclusion := "工程类别与对象范围同时满足才触发本款标准要求。"
     scopeNote := "其他对象须有归入本款的依据，不能仅凭未列名排除。"
     externalFacts := ["各类工程和对象的归属，等字所及其他对象的认定。"] },
   fun kind site other =>
     ((kinds.expected.map kind).foldr FactStatus.or .negated).and
       ((sites.expected.map site).foldr FactStatus.or other)⟩

theorem standard_iff (k : ProjectKind → FactStatus) (s : Site → FactStatus) (o : FactStatus) :
    standardDue.expected k s o = .established ↔
      (k .newBuild = .established ∨ k .alteration = .established ∨ k .extension = .established) ∧
      (s .housing = .established ∨ s .neighbourhood = .established ∨
       s .publicBuilding = .established ∨ s .publicPlace = .established ∨
       s .transport = .established ∨ s .road = .established ∨ o = .established) := by
  simp [standardDue, kinds, sites, and_eq_established_iff, either]

@[legal_model] def coordinated :
    LegalModel ((Stage → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 12, "2"⟩,
        "无障碍设施应当与主体工程同步规划、同步设计、同步施工、同步验收、同步交付使用，并与周边的无障碍设施有效衔接、实现贯通。"⟩
     methods := [.literal]
     conclusion := "各环节均须同步，另须与周边有效衔接并贯通。"
     scopeNote := "单查无障碍设施与主体工程及周边设施的关系，不以达标推定同步。"
     externalFacts := ["每个环节是否同步、周边衔接和贯通情况。"] },
   fun sync connected through => (FactStatus.all (stages.expected.map sync)).and
     (connected.and through)⟩

theorem coordination_iff (s : Stage → FactStatus) (c t : FactStatus) :
    coordinated.expected s c t = .established ↔
      (∀ i, s i = .established) ∧ c = .established ∧ t = .established := by
  simp only [coordinated, and_eq_established_iff, all_eq_established_iff]
  have mem (i : Stage) : i ∈ stages.expected := by cases i <;> decide
  exact and_congr_left' ⟨fun h i => h _ (List.mem_map.mpr ⟨i, mem i, rfl⟩),
    fun h x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact h i⟩

example : coordinated.expected (fun | .delivery => .negated | _ => .established)
    .established .established = .negated := by decide

@[legal_model] def existingSites : LegalModel (List Site) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 18, "1"⟩,
        "居住建筑、居住区、公共建筑、公共场所、交通运输设施、城乡道路"⟩
     methods := [.literal]
     conclusion := "六类对象明确列名，等字涵盖的其他对象另核。"
     scopeNote := "仅列本款明示词项，具体事实另核。" },
   [.housing, .neighbourhood, .publicBuilding, .publicPlace, .transport, .road]⟩

@[legal_model] def existingSitesMapping : LegalModel.EnumerationMapping existingSites :=
  { entries := [("居住建筑", [.housing]),
                ("居住区", [.neighbourhood]),
                ("公共建筑", [.publicBuilding]),
                ("公共场所", [.publicPlace]),
                ("交通运输设施", [.transport]),
                ("城乡道路", [.road])] }

/-- 先看是否属于改造计划对象，再查县级以上人民政府的两项工作。 -/
@[legal_model] def plan :
    LegalModel ((Site → FactStatus) → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 18, "1"⟩,
        "对既有的不符合无障碍设施工程建设标准的居住建筑、居住区、公共建筑、公共场所、交通运输设施、城乡道路等，县级以上人民政府应当根据实际情况，制定有针对性的无障碍设施改造计划并组织实施。"⟩
     methods := [.literal]
     conclusion := "既有且不符合标准的对象进入计划范围，制定针对性计划与组织实施均须核实。"
     scopeNote := "范围判定独立于机关资格，未确认适用时不评价履职。"
     externalFacts := ["对象及其他归类、既有状态、是否符合标准、政府层级、因地制宜制定计划及组织实施情况。"] },
   fun site other existing conforms authority targeted organized =>
     let scope := existing.and (conforms.not.and
       ((existingSites.expected.map site).foldr FactStatus.or other))
     (scope, match authority, scope with
       | .established, .established => targeted.and organized
       | _, _ => .undetermined)⟩

theorem plan_scope (s : Site → FactStatus) (o e c a t i : FactStatus) :
    (plan.expected s o e c a t i).1 = .established ↔
      e = .established ∧ c = .negated ∧
      (s .housing = .established ∨ s .neighbourhood = .established ∨
       s .publicBuilding = .established ∨ s .publicPlace = .established ∨
       s .transport = .established ∨ s .road = .established ∨ o = .established) := by
  simp only [plan, existingSites, List.map, List.foldr, and_eq_established_iff, absent, either]

example : plan.expected (fun | .road => .established | _ => .negated) .negated
    .established .negated .established .established .negated =
    (.established, .negated) := by decide

/-- 区分改造约定涉及的三种身份，同一人可兼具多种身份。 -/
@[legal_model, legal_non_action] inductive Party where
  | owner | manager | user
  deriving DecidableEq, Repr

@[legal_model] def parties : LegalModel (List Party) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 18, "2"⟩,
        "所有权人、管理人和使用人"⟩
     methods := [.literal]
     conclusion := "区分改造约定涉及的三种身份，同一人可兼具多种身份。"
     scopeNote := "仅列本款明示词项，具体事实另核。" },
   [.owner, .manager, .user]⟩

@[legal_model] def partiesMapping : LegalModel.EnumerationMapping parties :=
  { entries := [("所有权人", [.owner]),
                ("管理人", [.manager]),
                ("使用人", [.user])] }

/-- 按同一项改造责任核对。another 表示另有所有权人或管理人。
named 仅在有约定时指向此人，无约定却确认指定属于矛盾输入。 -/
@[legal_model] structure Assignment where
  role : Party → FactStatus
  another : FactStatus
  agreed : FactStatus
  named : FactStatus

@[legal_model] def allocation : LegalModel (Assignment → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 18, "2"⟩,
        "无障碍设施改造由所有权人或者管理人负责。所有权人、管理人和使用人之间约定改造责任的，由约定的责任人负责。"⟩
     methods := [.literal]
     conclusion := "第一项是默认范围。第二项有约定从约定，无约定且默认主体唯一时可确定此人。"
     scopeNote := "不设所有权人与管理人顺位。多人并存不凭身份单独归责，约定证据冲突保留未决。"
     externalFacts := ["各身份、其他默认主体、改造责任约定及指定情况。"] },
   fun x =>
     let base := (x.role .owner).or (x.role .manager)
     (base, match x.agreed, x.named with
       | .established, n =>
         match base.or (x.role .user) with
         | .established => n
         | _ => .undetermined
       | .negated, .established => .undetermined
       | .negated, _ =>
         match base, x.another with
         | .established, .negated => .established
         | _, _ => .undetermined
       | _, _ => .undetermined)⟩

theorem default_scope (x : Assignment) :
    (allocation.expected x).1 = .established ↔
      x.role .owner = .established ∨ x.role .manager = .established := by
  simp only [allocation, either]

theorem no_agreement (r : Party → FactStatus) (other : FactStatus) :
    (allocation.expected ⟨r, other, .negated, .negated⟩).2 = .established ↔
      (r .owner = .established ∨ r .manager = .established) ∧ other = .negated := by
  rw [← either]
  cases h : (r .owner).or (r .manager) <;> cases other <;> simp [allocation, h]

example (r : Party → FactStatus) (o : FactStatus) :
    (allocation.expected ⟨r, o, .negated, .established⟩).2 = .undetermined := rfl

@[legal_model] def alternative :
    LegalModel (Assignment → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 18, "3"⟩,
        "不具备无障碍设施改造条件的，责任人应当采取必要的替代性措施。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨allocation.reading.source, .relatedProvision, "由前款识别改造责任人。"⟩]
     conclusion := "不能改造时仍须采取必要替代措施。分别输出触发条件和此人承担该义务的依据。"
     scopeNote := "已进入设施改造场景。未能确定此人负责时不作免责判断。"
     externalFacts := ["改造可行性、前款身份与约定。"] },
   fun x feasible =>
     (feasible.not, match (allocation.expected x).2 with
       | .established => feasible.not
       | _ => .undetermined)⟩

theorem substitute_trigger (x : Assignment) (f : FactStatus) :
    (alternative.expected x f).1 = .established ↔ f = .negated := by
  simp only [alternative, absent]

theorem designated_user (f o : FactStatus) :
    alternative.expected ⟨(fun | .user => .established | _ => .negated),
      o, .established, .established⟩ f = (f.not, f.not) := by rfl

example (r : Party → FactStatus) :
    alternative.expected ⟨r, .established, .negated, .negated⟩ .negated =
      (.established, .undetermined) := by
  cases h : (r .owner).or (r .manager) <;> simp [alternative, allocation, h] <;> rfl

/-- 加装对象包括电梯和其他无障碍设施。 -/
@[legal_model, legal_non_action] inductive Addition where
  | lift | otherFacility
  deriving DecidableEq, Repr

@[legal_model] def additions : LegalModel (List Addition) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 22, "1"⟩,
        "电梯或者其他无障碍设施"⟩
     methods := [.literal]
     conclusion := "加装对象包括电梯和其他无障碍设施。"
     scopeNote := "仅列本款明示词项，具体事实另核。" },
   [.lift, .otherFacility]⟩

@[legal_model] def additionsMapping : LegalModel.EnumerationMapping additions :=
  { entries := [("电梯", [.lift]),
                ("其他无障碍设施", [.otherFacility])] }

@[legal_model] def retrofitSupport :
    LegalModel (FactStatus → FactStatus → (Addition → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 22, "1"⟩,
        "国家支持城镇老旧小区既有多层住宅加装电梯或者其他无障碍设施，为残疾人、老年人提供便利。"⟩
     methods := [.literal]
     conclusion := "在城镇老旧小区，既有多层住宅加装任一类设施均在支持范围。"
     scopeNote := "只判断支持范围，不产生特定给付请求权。"
     externalFacts := ["城镇老旧小区、既有多层住宅、拟加装的设施类别。"] },
   fun old existing add => old.and (existing.and ((add .lift).or (add .otherFacility)))⟩

@[legal_model] def ownerCooperation :
    LegalModel (FactStatus → FactStatus → (Addition → FactStatus) → FactStatus → FactStatus →
      FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 22, "3"⟩,
        "房屋所有权人应当弘扬中华民族与邻为善、守望相助等传统美德，加强沟通协商，依法配合既有多层住宅加装电梯或者其他无障碍设施。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨retrofitSupport.reading.source, .relatedProvision, "比较第一款的地域限定。"⟩]
     conclusion := "第三款就既有多层住宅要求沟通协商、依法配合，未重复第一款的小区限定。"
     scopeNote := "核对这两项行为，不推定必须同意具体方案或已完成业主表决。"
     externalFacts := ["房屋所有权人身份、住宅和加装类别、沟通协商及依法配合事实。"] },
   fun owner existing add consulted cooperated =>
     match owner, existing, (add .lift).or (add .otherFacility) with
     | .established, .established, .established => consulted.and cooperated
     | _, _, _ => .undetermined⟩

theorem support_iff (old existing : FactStatus) (a : Addition → FactStatus) :
    retrofitSupport.expected old existing a = .established ↔
      old = .established ∧ existing = .established ∧
      (a .lift = .established ∨ a .otherFacility = .established) := by
  simp only [retrofitSupport, and_eq_established_iff, either]

theorem lift_cooperation (c p : FactStatus) :
    let liftOnly : Addition → FactStatus := fun | .lift => .established | _ => .negated
    retrofitSupport.expected .negated .established liftOnly = .negated ∧
    (ownerCooperation.expected .established .established liftOnly c p = .established ↔
      c = .established ∧ p = .established) := by
  exact ⟨rfl, and_eq_established_iff c p⟩

/-- 同一机动车上驾驶人和乘客的肢体残疾情况分别查明。
返回车辆优先资格和实际优先使用时未履行证明义务的事实。 -/
@[legal_model] def priority :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 24, "2"⟩,
        "无障碍停车位优先供肢体残疾人驾驶或者乘坐的机动车使用。优先使用无障碍停车位的，应当在显著位置放置残疾人车辆专用标志或者提供残疾人证。"⟩
     methods := [.literal]
     conclusion := "驾驶或乘坐均可。显著位置的专用标志与提供残疾人证择一，证明不替代人车关系。"
     scopeNote := "按实际优先使用核对证明，未履行不据此取消资格。"
     externalFacts := ["肢体残疾人驾驶、乘坐、实际优先使用、显著放置专用标志、提供残疾人证。"] },
   fun drives rides uses sign card =>
     (drives.or rides, uses.and (sign.or card).not)⟩

theorem priority_iff (d r u s c : FactStatus) :
    (priority.expected d r u s c).1 = .established ↔
      d = .established ∨ r = .established := by exact either d r

theorem missing_proof_iff (d r u s c : FactStatus) :
    (priority.expected d r u s c).2 = .established ↔
      u = .established ∧ s = .negated ∧ c = .negated := by
  simp only [priority, and_eq_established_iff, absent, or_eq_negated_iff]

theorem passenger_with_card (s : FactStatus) :
    priority.expected .negated .established .established s .established =
      (.established, .negated) ∧
    priority.expected .negated .negated .established s .established =
      (.negated, .negated) := by cases s <;> decide

/-- 列名群体还须按其他行动不便者核实，等字所及对象另查。 -/
@[legal_model, legal_non_action] inductive Group where
  | disabled | older | pregnant | infant
  deriving DecidableEq, Repr

@[legal_model] def groups : LegalModel (List Group) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 24, "3"⟩,
        "残疾人、老年人、孕妇、婴幼儿"⟩
     methods := [.literal]
     conclusion := "列名群体还须按其他行动不便者核实，等字所及对象另查。"
     scopeNote := "仅列本款明示词项，具体事实另核。" },
   [.disabled, .older, .pregnant, .infant]⟩

@[legal_model] def groupsMapping : LegalModel.EnumerationMapping groups :=
  { entries := [("残疾人", [.disabled]),
                ("老年人", [.older]),
                ("孕妇", [.pregnant]),
                ("婴幼儿", [.infant])] }

@[legal_model] def additionalUse :
    LegalModel (FactStatus → (Group → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 24, "3"⟩,
        "在无障碍停车位充足的情况下，其他行动不便的残疾人、老年人、孕妇、婴幼儿等驾驶或者乘坐的机动车也可以使用。"⟩
     methods := [.literal]
     conclusion := "车位充足且有其他行动不便者驾驶或乘坐，才可援用本款。"
     scopeNote := "未获本款许可不推定禁止，不影响第二款优先。"
     externalFacts := ["车位是否充足，各组及其他适格人员中是否有人行动不便并驾驶或乘坐该车。"] },
   fun enough occupants other =>
     enough.and ((groups.expected.map occupants).foldr FactStatus.or other)⟩

theorem additional_iff (e : FactStatus) (g : Group → FactStatus) (o : FactStatus) :
    additionalUse.expected e g o = .established ↔
      e = .established ∧ (g .disabled = .established ∨ g .older = .established ∨
        g .pregnant = .established ∨ g .infant = .established ∨ o = .established) := by
  simp only [additionalUse, groups, List.map, List.foldr, and_eq_established_iff, either]

theorem other_occupant (e : FactStatus) :
    additionalUse.expected e (fun _ => .negated) .established = e := by
  cases e <;> rfl

/-- 列出四类突发事件，其他突发事件可另行认定。 -/
@[legal_model, legal_non_action] inductive Emergency where
  | natural | accident | health | security
  deriving DecidableEq, Repr

@[legal_model] def events : LegalModel (List Emergency) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 29, "1"⟩,
        "自然灾害、事故灾难、公共卫生事件、社会安全事件"⟩
     methods := [.literal]
     conclusion := "列出四类突发事件，其他突发事件可另行认定。"
     scopeNote := "仅列本款明示词项，具体事实另核。" },
   [.natural, .accident, .health, .security]⟩

@[legal_model] def eventsMapping : LegalModel.EnumerationMapping events :=
  { entries := [("自然灾害", [.natural]),
                ("事故灾难", [.accident]),
                ("公共卫生事件", [.health]),
                ("社会安全事件", [.security])] }

/-- 列举应急信息交流方式，未要求四种并用。 -/
@[legal_model, legal_non_action] inductive Channel where
  | audio | largePrint | braille | signLanguage
  deriving DecidableEq, Repr

@[legal_model] def channels : LegalModel (List Channel) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 29, "1"⟩,
        "语音、大字、盲文、手语"⟩
     methods := [.literal]
     conclusion := "列举应急信息交流方式，未要求四种并用。"
     scopeNote := "仅列本款明示词项，具体事实另核。" },
   [.audio, .largePrint, .braille, .signLanguage]⟩

@[legal_model] def channelsMapping : LegalModel.EnumerationMapping channels :=
  { entries := [("语音", [.audio]),
                ("大字", [.largePrint]),
                ("盲文", [.braille]),
                ("手语", [.signLanguage])] }

/-- 分别核对公共信息便利是否提供，以及同步措施义务是否触发。 -/
@[legal_model] def publicInfo :
    LegalModel (FactStatus → FactStatus → (Emergency → FactStatus) → FactStatus →
      FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 29, "1"⟩,
        "各级人民政府及其有关部门应当为残疾人、老年人获取公共信息提供便利；发布涉及自然灾害、事故灾难、公共卫生事件、社会安全事件等突发事件信息时，条件具备的同步采取语音、大字、盲文、手语等无障碍信息交流方式。"⟩
     methods := [.literal]
     conclusion := "一般便利不以突发事件为限。发布突发事件信息且条件具备时须同步采取无障碍方式。"
     scopeNote := "限各级人民政府及其有关部门。第二项不判断具体方式是否充分。"
     externalFacts := ["主体、为残疾人和老年人获取公共信息提供便利的事实、各类及其他突发事件信息发布、条件是否具备。"] },
   fun authority access releases other ready =>
     match authority with
     | .established => (access, ((events.expected.map releases).foldr FactStatus.or other).and ready)
     | _ => (.undetermined, .undetermined)⟩

theorem emergency_iff (a : FactStatus) (r : Emergency → FactStatus) (o c : FactStatus) :
    (publicInfo.expected .established a r o c).2 = .established ↔
      (r .natural = .established ∨ r .accident = .established ∨ r .health = .established ∨
        r .security = .established ∨ o = .established) ∧ c = .established := by
  simp only [publicInfo, events, List.map, List.foldr, and_eq_established_iff, either]

theorem readiness_unknown (a o : FactStatus) :
    publicInfo.expected .established a (fun | .natural => .established | _ => .negated)
      o .undetermined = (a, .undetermined) := rfl

/-- 药品无障碍格式包括电子版，保留其他格式，不推定每种均须提供。 -/
@[legal_model, legal_non_action] inductive Format where
  | audio | largePrint | braille | electronic
  deriving DecidableEq, Repr

@[legal_model] def formats : LegalModel (List Format) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 37, "1"⟩,
        "语音、大字、盲文、电子"⟩
     methods := [.literal]
     conclusion := "药品无障碍格式包括电子版，保留其他格式，不推定每种均须提供。"
     scopeNote := "仅列本款明示词项，具体事实另核。" },
   [.audio, .largePrint, .braille, .electronic]⟩

@[legal_model] def formatsMapping : LegalModel.EnumerationMapping formats :=
  { entries := [("语音", [.audio]),
                ("大字", [.largePrint]),
                ("盲文", [.braille]),
                ("电子", [.electronic])] }

/-- 标签与说明书均在管理范围内。 -/
@[legal_model, legal_non_action] inductive Document where
  | label | leaflet
  deriving DecidableEq, Repr

@[legal_model] def documents : LegalModel (List Document) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 37, "1"⟩,
        "药品标签、说明书的管理规范"⟩
     methods := [.literal]
     conclusion := "标签与说明书均在管理范围内。"
     scopeNote := "仅列本款明示词项，具体事实另核。" },
   [.label, .leaflet]⟩

@[legal_model] def documentsMapping : LegalModel.EnumerationMapping documents :=
  { entries := [("标签", [.label]),
                ("说明书", [.leaflet])] }

/-- 输入分别记录管理规范是否完善，是否要求生产经营者提供无障碍版本。 -/
@[legal_model] def medicine :
    LegalModel (FactStatus → (Document → FactStatus) → (Document → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 37, "1"⟩,
        "国务院有关部门应当完善药品标签、说明书的管理规范，要求药品生产经营者提供语音、大字、盲文、电子等无障碍格式版本的标签、说明书。"⟩
     methods := [.literal]
     conclusion := "国务院有关部门须完善两类文件的管理规范，并要求药品生产经营者提供两类文件的无障碍版本。"
     scopeNote := "核对部门履职，不裁断具体药品是否合规或选用哪种格式。"
     externalFacts := ["部门身份、两类规范完善情况及对生产经营者提出要求的情况。"] },
   fun department rules requires =>
     match department with
     | .established => FactStatus.all (documents.expected.map fun d => (rules d).and (requires d))
     | _ => .undetermined⟩

theorem medicine_iff (r q : Document → FactStatus) :
    medicine.expected .established r q = .established ↔
      (r .label = .established ∧ q .label = .established) ∧
      (r .leaflet = .established ∧ q .leaflet = .established) := by
  simp [medicine, documents, FactStatus.all, and_eq_established_iff]

theorem leaflet_required (x : FactStatus) :
    medicine.expected .established (fun _ => .established)
      (fun | .label => .established | .leaflet => x) = x := by cases x <;> rfl

/-- 区分投诉与举报两类来件。 -/
@[legal_model, legal_non_action] inductive Submission where
  | complaint | report
  deriving DecidableEq, Repr

@[legal_model] def submissions : LegalModel (List Submission) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 62, "1"⟩,
        "投诉和举报"⟩
     methods := [.literal]
     conclusion := "区分投诉与举报两类来件。"
     scopeNote := "仅列本款明示词项，具体事实另核。" },
   [.complaint, .report]⟩

@[legal_model] def submissionsMapping : LegalModel.EnumerationMapping submissions :=
  { entries := [("投诉", [.complaint]),
                ("举报", [.report])] }

/-- 接到一件涉及无障碍环境建设的投诉或举报。先查接件，再查及时处理与答复。 -/
@[legal_model] def response :
    LegalModel (FactStatus → (Submission → FactStatus) → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-09-01", 62, "1"⟩,
        "县级以上人民政府有关主管部门接到涉及无障碍环境建设的投诉和举报，应当及时处理并予以答复。"⟩
     methods := [.literal]
     conclusion := "投诉和举报是并列的接件类别。对任一类，及时处理与答复都要核查。"
     scopeNote := "第二项仅对县级以上人民政府有关主管部门已接件的情况核对，不增设天数或要求先证实违法。"
     externalFacts := ["主管部门及层级、收到相关投诉、收到相关举报、及时处理、答复。"] },
   fun competent arrives timely replied =>
     let received := (arrives .complaint).or (arrives .report)
     (received, match competent, received with
       | .established, .established => timely.and replied
       | _, _ => .undetermined)⟩

theorem response_iff (a t p : FactStatus) (r : Submission → FactStatus) :
    (response.expected a r t p).2 = .established ↔
      a = .established ∧ (r .complaint = .established ∨ r .report = .established) ∧
      t = .established ∧ p = .established := by
  rw [← either, ← and_eq_established_iff]
  cases a <;> cases h : (r .complaint).or (r .report) <;> simp [response, h]

theorem report_only (p : FactStatus) :
    response.expected .established (fun | .complaint => .negated | .report => .established)
      .established p =
      (.established, p) := by cases p <;> rfl

-- 按公报条款顺序校验法源位置，防止相邻条号误引。
example :
    [kinds.reading, sites.reading, standardDue.reading, stages.reading, coordinated.reading,
     existingSites.reading, plan.reading, parties.reading, allocation.reading, alternative.reading,
     additions.reading, retrofitSupport.reading, ownerCooperation.reading, priority.reading,
     groups.reading, additionalUse.reading, events.reading, channels.reading, publicInfo.reading,
     formats.reading, documents.reading, medicine.reading, submissions.reading, response.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(12, "1"), (12, "1"), (12, "1"), (12, "2"), (12, "2"),
     (18, "1"), (18, "1"), (18, "2"), (18, "2"), (18, "3"),
     (22, "1"), (22, "1"), (22, "3"), (24, "2"), (24, "3"), (24, "3"),
     (29, "1"), (29, "1"), (29, "1"), (37, "1"), (37, "1"), (37, "1"),
     (62, "1"), (62, "1")] := by decide

end CnLaw.Semantics.Social.AccessibilityConstruction.FacilitiesAndInformation

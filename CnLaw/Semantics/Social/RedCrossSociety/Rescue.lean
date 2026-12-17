import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国红十字会法》组织监督、救援与标志保护
2017-02-24 修订，2017-05-08 施行。第8、11至16、27条选段。
https://wjw.wuxi.gov.cn/doc/2023/02/03/3874847.shtml

先核两会对会员代表大会的责任，再区分救助对象、优先通行和履职保护。
最后核标志所指对象、使用限制与责任条件。每次针对同一事件和行为，
同一事实的证据缺失或冲突记为未定。否定仅针对所问要件。
-/

namespace CnLaw.Semantics.Social.RedCrossSociety.Rescue
open CnLaw CnLaw.Organization
open FactStatus (and_eq_established_iff established_and)

@[legal_auxiliary "三值析取成立的充要条件，供不同条款的选择要件复用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 各级红十字会中均须设立的两个机构。 -/
@[legal_model, legal_non_action] inductive Board where
  | council
  | supervisors
  deriving DecidableEq

@[legal_model] def boards : LegalModel (List Board) :=
  ⟨{ source := ⟨⟨.registered "cn_06_009", "2017-05-08", 8, "1"⟩,
        "各级红十字会设立理事会、监事会。"⟩
     methods := [.literal]
     conclusion := "理事会、监事会均须设立。"
     scopeNote := "仅列本款两会，不把执行委员会列作第三个由大会选举的机构。" },
   [.council, .supervisors]⟩

@[legal_model] def boardTerms : LegalModel.EnumerationMapping boards :=
  { entries := [("理事会", [.council]), ("监事会", [.supervisors])] }

/-- 每一机构分别核实，四项关系的相对方都是会员代表大会。 -/
@[legal_model] structure BoardRecord where
  electedByCongress : FactStatus
  accountableToCongress : FactStatus
  reportedToCongress : FactStatus
  supervisedByCongress : FactStatus

@[legal_model] def governance : LegalModel ((Board → BoardRecord) → FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 8 "1"
        "理事会、监事会由会员代表大会选举产生，向会员代表大会负责并报告工作，接受其监督。"
     methods := [.literal]
     supporting := [⟨boards.reading.source, .relatedProvision, "须分别核对的两会。"⟩]
     conclusion := "两会各自满足大会选举、负责、报告和接受监督要求，方为全部符合。"
     scopeNote := "只核第一款第二句，不推算任期。"
     externalFacts := ["同一级两会的选举记录、负责关系、报告和接受监督情况。"] },
   fun records => FactStatus.all (boards.expected.map fun b =>
     let r := records b
     r.electedByCongress.and (r.accountableToCongress.and
       (r.reportedToCongress.and r.supervisedByCongress)))⟩

theorem governance_iff (f : Board → BoardRecord) :
    governance.expected f = .established ↔ ∀ b,
      (f b).electedByCongress = .established ∧ (f b).accountableToCongress = .established ∧
      (f b).reportedToCongress = .established ∧ (f b).supervisedByCongress = .established := by
  simp only [governance, FactStatus.all_eq_established_iff, List.forall_mem_map,
    and_eq_established_iff]
  constructor
  · intro h b
    exact h b (by cases b <;> decide)
  · exact fun h b _ => h b

/-- 理事会已报告不能补足监事会的报告。 -/
theorem supervisors_report (s : FactStatus) :
    governance.expected (fun b => ⟨.established, .established,
      if b = .supervisors then s else .established, .established⟩) = s := by
  cases s <;> rfl

/-- 两条共用的事件事实。“其他”只收经核实属于开放范围的突发事件。 -/
@[legal_model] structure Incident where
  war : FactStatus
  armedConflict : FactStatus
  naturalDisaster : FactStatus
  accidentDisaster : FactStatus
  publicHealth : FactStatus
  otherEmergency : FactStatus

@[legal_model] def emergency : LegalModel (Incident → FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 11 "1.1"
        "在战争、武装冲突和自然灾害、事故灾难、公共卫生事件等突发事件中"
     methods := [.literal]
     conclusion := "任一列举情形或其他符合条件的突发事件均可触发。"
     scopeNote := "不要求多种灾情同时出现，不自行认定其他事件的性质。"
     externalFacts := ["战争、武装冲突、各类灾情及其他突发事件的认定。"] },
   fun e => (e.war.or e.armedConflict).or (e.naturalDisaster.or
     (e.accidentDisaster.or (e.publicHealth.or e.otherEmergency)))⟩

@[legal_model] def aid : LegalModel (Incident → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 11 "1.1"
        "在战争、武装冲突和自然灾害、事故灾难、公共卫生事件等突发事件中，对伤病人员和其他受害者提供紧急救援和人道救助；"
     methods := [.literal]
     conclusion := "事件范围内，伤病人员和其他受害者均属红十字会紧急救援和人道救助对象。"
     scopeNote := "仅核该项第二句，不判断救助是否充分。"
     externalFacts := ["事件性质和待救助人的伤病、其他受害情况。"] },
   fun e injured otherVictim => (emergency.expected e).and (injured.or otherVictim)⟩

theorem aid_iff (e : Incident) (i v : FactStatus) :
    aid.expected e i v = .established ↔
      ((e.war = .established ∨ e.armedConflict = .established) ∨
       e.naturalDisaster = .established ∨ e.accidentDisaster = .established ∨
       e.publicHealth = .established ∨ e.otherEmergency = .established) ∧
      (i = .established ∨ v = .established) := by
  simp only [aid, emergency, and_eq_established_iff, either]

/-- 通行对象的类别可重叠，各项均针对同一对象。 -/
@[legal_model] structure Passage where
  person : FactStatus
  supplies : FactStatus
  transport : FactStatus
  rescueMission : FactStatus
  reliefMission : FactStatus
  marked : FactStatus

@[legal_model] def priority : LegalModel (Incident → Passage → FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 12 "1"
        "在战争、武装冲突和自然灾害、事故灾难、公共卫生事件等突发事件中，执行救援、救助任务并标有红十字标志的人员、物资和交通工具有优先通行的权利。"
     methods := [.literal, .systematic]
     supporting := [⟨emergency.reading.source, .relatedProvision, "与第十一条相同的事件范围。"⟩]
     conclusion := "三类对象中任一类须在相应事件中执行救援或救助任务，且标有红十字标志。"
     scopeNote := "仅核本条明示条件，不从标有标志推定使用合法或任务真实。"
     externalFacts := ["事件、对象类别、实际任务及标志事实。"] },
   fun e p => (emergency.expected e).and ((p.person.or (p.supplies.or p.transport)).and
     ((p.rescueMission.or p.reliefMission).and p.marked))⟩

theorem priority_iff (e : Incident) (p : Passage) :
    priority.expected e p = .established ↔ emergency.expected e = .established ∧
      (p.person = .established ∨ p.supplies = .established ∨ p.transport = .established) ∧
      (p.rescueMission = .established ∨ p.reliefMission = .established) ∧
      p.marked = .established := by
  simp only [priority, and_eq_established_iff, either]

theorem other_emergency (o : FactStatus) :
    let e : Incident := ⟨.negated, .negated, .negated, .negated, .negated, o⟩
    aid.expected e .negated .established = o ∧
    priority.expected e ⟨.negated, .established, .negated, .negated, .established, .established⟩ = o := by
  cases o <;> exact ⟨rfl, rfl⟩

/-- 同一被阻碍者的身份、履职合法性、职责类别和实际阻碍。 -/
@[legal_model] structure Interference where
  staff : FactStatus
  lawful : FactStatus
  rescue : FactStatus
  relief : FactStatus
  firstAid : FactStatus
  obstructed : FactStatus

@[legal_model] def obstruction : LegalModel (Interference → FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 13 "1"
        "任何组织和个人不得阻碍红十字会工作人员依法履行救援、救助、救护职责。"
     methods := [.literal]
     conclusion := "任何组织或个人阻碍红十字会工作人员依法履行三类职责之一即触及禁令。"
     scopeNote := "不要求有优先通行权，不推定拒绝让行必定构成阻碍。"
     externalFacts := ["工作人员身份、依法履职、职责类别与阻碍事实。"] },
   fun f => f.staff.and (f.lawful.and ((f.rescue.or (f.relief.or f.firstAid)).and f.obstructed))⟩

theorem obstruction_iff (f : Interference) :
    obstruction.expected f = .established ↔ f.staff = .established ∧ f.lawful = .established ∧
      (f.rescue = .established ∨ f.relief = .established ∨ f.firstAid = .established) ∧
      f.obstructed = .established := by
  simp only [obstruction, and_eq_established_iff, either]

/-- 即使未标示而不能据第十二条优先通行，阻碍依法救援仍受禁止。 -/
theorem unmarked_rescuer (e : Incident) :
    priority.expected e ⟨.established, .negated, .negated, .established, .negated, .negated⟩ =
      .negated ∧ obstruction.expected
        ⟨.established, .established, .established, .negated, .negated, .established⟩ =
      .established := by
  change (emergency.expected e).and .negated = .negated ∧ _
  cases emergency.expected e <;> exact ⟨rfl, rfl⟩

/-- 对象在战争或武装冲突中应受尊重和保护的地位，区别于实际佩戴时间。 -/
@[legal_model] def protectiveObject :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 14 "3"
        "红十字标志的保护使用，是标示在战争、武装冲突中必须受到尊重和保护的人员和设备、设施。"
     methods := [.literal]
     conclusion := "人员、设备或设施还须具备在战争或武装冲突中必须受到尊重和保护的地位。"
     scopeNote := "只核保护使用的标示对象，不据此判定和平时期能否使用标志。"
     externalFacts := ["人员、设备、设施类别和战时或武装冲突中的受保护地位。"] },
   fun person equipment facility protectedStatus =>
     (person.or (equipment.or facility)).and protectedStatus⟩

@[legal_model] def indicativeObject : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 14 "4"
        "红十字标志的标明使用，是标示与红十字活动有关的人或者物。"
     methods := [.literal]
     conclusion := "无论人或物，均须核实与红十字活动有关。"
     scopeNote := "仅核标明对象，不能据此取得使用许可。"
     externalFacts := ["是否为人或物以及与红十字活动的关联。"] },
   fun person thing related => (person.or thing).and related⟩

theorem protective_iff (p e f s : FactStatus) :
    protectiveObject.expected p e f s = .established ↔
      (p = .established ∨ e = .established ∨ f = .established) ∧ s = .established := by
  simp only [protectiveObject, and_eq_established_iff, either]

theorem indicative_iff (p t r : FactStatus) :
    indicativeObject.expected p t r = .established ↔
      (p = .established ∨ t = .established) ∧ r = .established := by
  simp only [indicativeObject, and_eq_established_iff, either]

theorem related_equipment (s : FactStatus) :
    indicativeObject.expected .negated .established .established = .established ∧
    protectiveObject.expected .negated .established .negated s = s :=
  ⟨rfl, established_and s⟩

/-- 分列本条义务的触发与不符合要求的情形。主体未确认时不评价其使用。 -/
@[legal_model] def militaryUse : LegalModel (FactStatus → FactStatus → FactStatus →
    FactStatus × FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 15 "1"
        "国家武装力量的医疗卫生机构使用红十字标志，应当符合日内瓦公约及其附加议定书的有关规定。"
     methods := [.literal]
     conclusion := "特定机构使用时触发遵约要求，确认不符合才认定该项违反。"
     scopeNote := "首项只核主体与使用，第二项在主体不符或未明时未定。不代判条约。"
     externalFacts := ["国家武装力量医疗卫生机构身份、使用事实、有关公约及附加议定书的符合性。"] },
   fun institution used compliant => (institution.and used,
     if institution = .established then used.and compliant.not else .undetermined)⟩

theorem military_breach_iff (i u c : FactStatus) :
    (militaryUse.expected i u c).2 = .established ↔
      i = .established ∧ u = .established ∧ c = .negated := by
  cases i <;> cases u <;> cases c <;> decide

theorem military_scope (i u c : FactStatus) (h : i ≠ .established) :
    (militaryUse.expected i u c).2 = .undetermined := by
  simp only [militaryUse, ite_eq_right h]

example : militaryUse.expected .established .established .undetermined =
    (.established, .undetermined) := rfl

/-- 每一行为均就红十字标志或名称核实，牟利指利用该对象牟利。 -/
@[legal_model] structure Conduct where
  impersonation : FactStatus
  abuse : FactStatus
  alteration : FactStatus
  profiteering : FactStatus

@[legal_model] def prohibited : LegalModel (Conduct → FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 16 "1"
        "禁止利用红十字标志和名称牟利，禁止以任何形式冒用、滥用、篡改红十字标志和名称。"
     methods := [.literal]
     conclusion := "标志和名称均受保护。利用其牟利与冒用、滥用、篡改各自足以触及禁令。"
     scopeNote := "按具体行为认定，不要求同时涉及标志与名称，不从优先通行条件缺失反推滥用。"
     externalFacts := ["对红十字标志或名称的冒用、滥用、篡改及利用其牟利。"] },
   fun c => (c.impersonation.or (c.abuse.or c.alteration)).or c.profiteering⟩

theorem prohibited_iff (c : Conduct) :
    prohibited.expected c = .established ↔
      (c.impersonation = .established ∨ c.abuse = .established ∨
       c.alteration = .established) ∨ c.profiteering = .established := by
  simp only [prohibited, either]

theorem no_profit_needed (profit : FactStatus) :
    prohibited.expected ⟨.negated, .negated, .established, profit⟩ = .established := rfl

/-- 只问第一款第一、二、五项是否至少命中一项，保留未核的其他行为。 -/
@[legal_model] def listed : LegalModel (Conduct → Interference → FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 27 "1.5"
        "（五）阻碍红十字会工作人员依法履行救援、救助、救护职责的；"
     methods := [.systematic, .literal]
     supporting := [
       ⟨boards.reading.source.atPosition 27 "1.1"
         "（一）冒用、滥用、篡改红十字标志和名称的；", .relatedProvision, "标志或名称受侵害。"⟩,
       ⟨boards.reading.source.atPosition 27 "1.2"
         "（二）利用红十字标志和名称牟利的；", .relatedProvision, "利用其牟利。"⟩,
       ⟨prohibited.reading.source, .relatedProvision, "第一、二项对应的禁令。"⟩,
       ⟨obstruction.reading.source, .relatedProvision, "第五项对应的禁令。"⟩]
     conclusion := "前两项与第五项分别承接第十六条和第十三条，任一成立即命中所选范围。"
     scopeNote := "未核第三、四、六项。"
     externalFacts := ["同一行为人涉及标志或名称和阻碍履职的事实。"] },
   fun c f => (prohibited.expected c).or (obstruction.expected f)⟩

/-- 三种后果的附加条件按同一行为分别核实，不由损害推断违法犯罪。 -/
@[legal_model] structure Consequences where
  civil : FactStatus
  publicOrder : FactStatus
  criminal : FactStatus

@[legal_model] def grounds : LegalModel (FactStatus → Conduct → Interference →
    FactStatus → FactStatus → FactStatus → Consequences) :=
  ⟨{ source := boards.reading.source.atPosition 27 "1"
        "自然人、法人或者其他组织有下列情形之一，造成损害的，依法承担民事责任；构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任："
     methods := [.literal, .systematic]
     supporting := [⟨listed.reading.source, .relatedProvision, "与前两项择一的阻碍行为。"⟩]
     conclusion := "主体确属本款范围时，所选行为须分别结合造成损害、构成违反治安管理行为、构成犯罪判断。"
     scopeNote := "主体不明或不符时三项均未定。只筛查所选项的条件，不裁断竞合、处罚或最终赔偿。"
     externalFacts := ["自然人、法人或其他组织身份，所选行为造成损害、构成治安违法和犯罪的认定。"] },
   fun actor c f harm violation crime =>
     if actor = .established then
       let hit := listed.expected c f
       ⟨hit.and harm, hit.and violation, hit.and crime⟩
     else ⟨.undetermined, .undetermined, .undetermined⟩⟩

theorem outside_actor (a : FactStatus) (c : Conduct) (f : Interference)
    (d v k : FactStatus) (h : a ≠ .established) :
    grounds.expected a c f d v k = ⟨.undetermined, .undetermined, .undetermined⟩ := by
  simp only [grounds, ite_eq_right h]

theorem civil_iff (a : FactStatus) (c : Conduct) (f : Interference) (d v k : FactStatus) :
    (grounds.expected a c f d v k).civil = .established ↔ a = .established ∧
      (prohibited.expected c = .established ∨ obstruction.expected f = .established) ∧
      d = .established := by
  cases a <;> simp [grounds, listed, and_eq_established_iff, either]

theorem separate_grounds (c : Conduct) (f : Interference) (h : listed.expected c f = .established)
    (d v k : FactStatus) :
    grounds.expected .established c f d v k = ⟨d, v, k⟩ := by
  simp [grounds, h, established_and]

/-- 单独核第二款的处罚转致，不从转致推定已构成治安违法或犯罪。 -/
@[legal_model] def referral : LegalModel (FactStatus → Conduct → FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 27 "2"
        "红十字会及其工作人员有前款第一项、第二项所列行为的，按照前款规定处罚。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨boards.reading.source.atPosition 27 "1.1"
         "（一）冒用、滥用、篡改红十字标志和名称的；", .relatedProvision, "转致第一项。"⟩,
       ⟨boards.reading.source.atPosition 27 "1.2"
         "（二）利用红十字标志和名称牟利的；", .relatedProvision, "转致第二项。"⟩,
       ⟨prohibited.reading.source, .relatedProvision, "对应的两组禁令。"⟩]
     conclusion := "对红十字会及其工作人员，第二款转致只取前两项，未及第五项。"
     scopeNote := "第一参数核实是否为红十字会或其工作人员。不属该主体或身份未明时不作本款评价。"
     externalFacts := ["行为人身份，标志或名称相关行为。"] },
   fun insider c => if insider = .established then prohibited.expected c else .undetermined⟩

theorem referral_iff (a : FactStatus) (c : Conduct) :
    referral.expected a c = .established ↔ a = .established ∧
      ((c.impersonation = .established ∨ c.abuse = .established ∨
        c.alteration = .established) ∨ c.profiteering = .established) := by
  cases a <;> simp [referral, prohibited_iff]

/-- 仅有阻碍行为时，第一款可命中，第二款转致不适用。 -/
theorem obstruction_alone (f : Interference) (h : obstruction.expected f = .established) :
    let c : Conduct := ⟨.negated, .negated, .negated, .negated⟩
    listed.expected c f = .established ∧ referral.expected .established c = .negated := by
  simp [listed, h]
  exact ⟨rfl, rfl⟩

example : referral.expected .undetermined ⟨.negated, .negated, .negated, .established⟩ =
    .undetermined := rfl

-- 相邻条款的计算可能相同。独立核对主引位置及第二十七条两处转引，防止错引。
example :
    let position := fun s : LawSource.SourceText => (s.provision.article, s.provision.paragraph)
    [boards.reading, governance.reading, emergency.reading, aid.reading, priority.reading,
     obstruction.reading, protectiveObject.reading, indicativeObject.reading, militaryUse.reading,
     prohibited.reading, listed.reading, grounds.reading, referral.reading].map
        (fun r => position r.source) =
      [(8, "1"), (8, "1"), (11, "1.1"), (11, "1.1"), (12, "1"), (13, "1"),
       (14, "3"), (14, "4"), (15, "1"), (16, "1"), (27, "1.5"), (27, "1"), (27, "2")] ∧
    [listed.reading, referral.reading].map
        (fun r => (r.supporting.take 2).map (fun s => position s.source)) =
      [[(27, "1.1"), (27, "1.2")], [(27, "1.1"), (27, "1.2")]] := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.Social.RedCrossSociety.Rescue

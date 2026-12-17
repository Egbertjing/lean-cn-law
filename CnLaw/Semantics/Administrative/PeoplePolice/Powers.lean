import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国人民警察法》履职权限与纪律措施
2012年修正，2013-01-01施行。依次核第9、13、19、32、33、48条选段。
公安督察的执行程序及日数另据《公安机关督察条例》第12条。
每次核同一事件。未查明或证据抵触的事实填未定。否定只涉及所问条件。
-/

namespace CnLaw.Semantics.PeoplePolice.Powers
open CnLaw CnLaw.Organization FactStatus

@[legal_auxiliary "对三值析取的肯定结果作逻辑展开"]
private theorem either (a b : FactStatus) :
    a.or b = established ↔ a = established ∨ b = established := by
  cases a <;> cases b <;> decide

/-- 第9条第1款四项独立根据，可同时存在。 -/
@[legal_model, legal_non_action] inductive Ground where
  | accused -- 被指控犯罪
  | scene -- 现场作案嫌疑
  | unidentifiedSuspect -- 作案嫌疑且身份不明
  | goods -- 可能携赃
  deriving DecidableEq

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_04_023", "2013-01-01", 9, "1"⟩, "有下列情形之一的"⟩
     methods := [.literal]
     conclusion := "逐项核对，任一项即可满足列举条件。"
     scopeNote := "仅带至公安机关的列举事由。"
     supporting := [
       ⟨⟨⟨.registered "cn_04_023", "2013-01-01", 9, "1.1"⟩, "（一）被指控有犯罪行为的；"⟩,
         .relatedProvision, "第一项"⟩,
       ⟨⟨⟨.registered "cn_04_023", "2013-01-01", 9, "1.2"⟩, "（二）有现场作案嫌疑的；"⟩,
         .relatedProvision, "第二项"⟩,
       ⟨⟨⟨.registered "cn_04_023", "2013-01-01", 9, "1.3"⟩, "（三）有作案嫌疑身份不明的；"⟩,
         .relatedProvision, "第三项"⟩,
       ⟨⟨⟨.registered "cn_04_023", "2013-01-01", 9, "1.4"⟩, "（四）携带的物品有可能是赃物的。"⟩,
         .relatedProvision, "第四项"⟩] },
   [.accused, .scene, .unidentifiedSuspect, .goods]⟩

@[legal_model] def groundTerms : LegalModel.EnumerationMapping grounds :=
  { entries := [("被指控有犯罪行为的", [.accused]), ("有现场作案嫌疑的", [.scene]),
      ("有作案嫌疑身份不明的", [.unidentifiedSuspect]), ("携带的物品有可能是赃物的", [.goods])] }

/-- 当场核查和带至后的事实按时间分开，第三项的身份不明须有积极证据。 -/
@[legal_model] structure Inquiry where
  officer : FactStatus -- 公安机关人民警察
  publicOrder : FactStatus
  initialSuspicion : FactStatus
  credentials : FactStatus
  checked : FactStatus -- 已当场盘问、检查
  accused : FactStatus
  scene : FactStatus
  suspected : FactStatus -- 除现场作案嫌疑外的其他作案嫌疑
  unknownIdentity : FactStatus
  possibleStolenGoods : FactStatus
  brought : FactStatus -- 经当场盘查后带至
  approval : FactStatus -- 带至后该机关批准继续盘问，否定指明确不批准

@[legal_model] def basis (c : Inquiry) : Ground → FactStatus
  | .accused => c.accused
  | .scene => c.scene
  | .unidentifiedSuspect => (c.scene.or c.suspected).and c.unknownIdentity
  | .goods => c.possibleStolenGoods

/-- 依次输出当场盘查、带至、继续盘问的法定条件。 -/
@[legal_model] def inquiry : LegalModel (Inquiry → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := grounds.reading.source.atPosition 9 "1"
        "为维护社会治安秩序，公安机关的人民警察对有违法犯罪嫌疑的人员，经出示相应证件，可以当场盘问、检查；经盘问、检查，有下列情形之一的，可以将其带至公安机关，经该公安机关批准，对其继续盘问："
     methods := [.literal]
     conclusion := "带至须经当场盘查并具一项事由，继续盘问另须带至并获该机关批准。"
     scopeNote := "只核本款。主体不符或先后事实矛盾时不作授权结论。"
     supporting := grounds.reading.supporting
     externalFacts := ["身份、目的、嫌疑、出示证件、先后经过、四项事实及该机关审批。"] },
   fun c =>
     if c.officer = established ∧ ¬(c.checked = negated ∧ (c.brought = established ∨ c.approval ≠ undetermined)) ∧
         ¬(c.brought = negated ∧ c.approval ≠ undetermined) then
       let spot := c.publicOrder.and (c.initialSuspicion.and c.credentials)
       let listed := grounds.expected.foldr (fun g rest => (basis c g).or rest) negated
       let bring := spot.and (c.checked.and listed)
       (spot, bring, bring.and (c.brought.and c.approval))
     else (undetermined, undetermined, undetermined)⟩

theorem continuation_iff (c : Inquiry) :
    (inquiry.expected c).2.2 = established ↔
      c.officer = established ∧ c.publicOrder = established ∧ c.initialSuspicion = established ∧
      c.credentials = established ∧ c.checked = established ∧
      (c.accused = established ∨ c.scene = established ∨
       (c.suspected = established ∧ c.unknownIdentity = established) ∨ c.possibleStolenGoods = established) ∧
      c.brought = established ∧ c.approval = established := by
  simp only [inquiry, grounds, List.foldr, basis]
  split <;> simp only [and_eq_established_iff, either] <;> grind

theorem inconsistent_sequence (c : Inquiry)
    (h : c.checked = negated ∧ (c.brought = established ∨ c.approval ≠ undetermined) ∨
         c.brought = negated ∧ c.approval ≠ undetermined) :
    inquiry.expected c = (undetermined, undetermined, undetermined) := by
  simp only [inquiry]
  split <;> grind

-- 只有第三项可能成立。身份事实待查、确认身份不明及未批准分别改变结果。
example :
    let c : Inquiry := ⟨established, established, established, established, established,
      negated, negated, established, undetermined, negated, established, established⟩
    let known := { c with unknownIdentity := established }
    inquiry.expected c = (established, undetermined, undetermined) ∧
    inquiry.expected known = (established, established, established) ∧
    inquiry.expected { known with approval := negated } = (established, established, negated) ∧
    inquiry.expected { known with officer := negated } = (undetermined, undetermined, undetermined) := by
  decide

/-- 已带至后分别核立即通知家属或单位、立即释放的触发根据。 -/
@[legal_model] def response : LegalModel (FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := grounds.reading.source.atPosition 9 "2"
        "对于批准继续盘问的，应当立即通知其家属或者其所在单位。对于不批准继续盘问的，应当立即释放被盘问人。"
     methods := [.literal]
     conclusion := "批准和明确不批准分别触发两项义务，审批不明不推定拒绝。"
     scopeNote := "限被带至的被盘问人，不评价通知履行或其他释放原因。"
     externalFacts := ["该公安机关的审批结果。"] },
   fun approved => (approved, approved.not)⟩

theorem approval_branches (a : FactStatus) :
    (response.expected a = (established, negated) ↔ a = established) ∧
    (response.expected a = (negated, established) ↔ a = negated) ∧
    (response.expected a = (undetermined, undetermined) ↔ a = undetermined) := by
  cases a <;> decide

@[legal_model, legal_non_action] inductive Recipient where
  | family -- 其家属
  | unit -- 其所在单位
  deriving DecidableEq

@[legal_model] def recipients : LegalModel (List Recipient) :=
  ⟨{ source := grounds.reading.source.atPosition 9 "2" "其家属或者其所在单位"
     methods := [.literal]
     conclusion := "立即通知其一即可。"
     scopeNote := "限本款列举范围。" },
   [.family, .unit]⟩

@[legal_model] def recipientsTerms : LegalModel.EnumerationMapping recipients :=
  { entries := [("其家属", [.family]),
      ("其所在单位", [.unit])] }

/-- 批准后核对是否已立即通知至少一方。 -/
@[legal_model] def notified : LegalModel ((Recipient → FactStatus) → FactStatus) :=
  ⟨{ source := response.reading.source.atPosition 9 "2"
        "对于批准继续盘问的，应当立即通知其家属或者其所在单位。"
     methods := [.literal]
     conclusion := "通知对象择一，迟延不计立即通知。"
     scopeNote := "只核批准后的通知要求。"
     externalFacts := ["各对象是否已获立即通知。"] },
   fun sent => recipients.expected.foldr (fun r rest => (sent r).or rest) negated⟩

theorem notice_iff (sent : Recipient → FactStatus) :
    notified.expected sent = established ↔ sent .family = established ∨ sent .unit = established := by
  simp [notified, recipients, either]

/-- 自带至时起准确经过的秒数。仅问是否未超过法律总上限。 -/
@[legal_model] def withinLimit : LegalModel (FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := grounds.reading.source.atPosition 9 "2"
        "对被盘问人的留置时间自带至公安机关之时起不超过二十四小时，在特殊情况下，经县级以上公安机关批准，可以延长至四十八小时"
     methods := [.literal]
     conclusion := "不超过及延长至均含本数，延长后的总长仍从带至时起算。"
     scopeNote := "限第9条留置。不审核记录、配套规章的更短时限或其他程序。"
     assumptions := ["一小时3600秒，不向下取整。"]
     externalFacts := ["特殊情况、县级以上公安机关批准延长、准确时长。"] },
   fun special approved elapsed =>
     match elapsed with
     | none => undetermined
     | some s => if s ≤ 24 * 3600 then established
                 else if s ≤ 48 * 3600 then special.and approved else negated⟩

theorem ceiling_iff (x a : FactStatus) (s : Nat) :
    withinLimit.expected x a (some s) = established ↔
      s ≤ 86400 ∨ (s ≤ 172800 ∧ x = established ∧ a = established) := by
  simp only [withinLimit]
  grind [and_eq_established_iff]

theorem clock_edges (x a : FactStatus) :
    [none, some 0, some 86399, some 86400, some 86401, some 172799, some 172800, some 172801].map
      (withinLimit.expected x a) =
    [undetermined, established, established, established, x.and a, x.and a, x.and a, negated] := by
  rfl

/-- 已经继续盘问，分别查限期决定、期限内不能决定时立即释放。 -/
@[legal_model] def disposition :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := grounds.reading.source.atPosition 9 "3"
        "经继续盘问，公安机关认为对被盘问人需要依法采取拘留或者其他强制措施的，应当在前款规定的期间作出决定；在前款规定的期间不能作出上述决定的，应当立即释放被盘问人。"
     methods := [.literal]
     supporting := [⟨withinLimit.reading.source, .relatedProvision, "前款期间。"⟩]
     conclusion := "认为需要拘留或其他强制措施即应限期决定，不能在期内决定独立触发释放。"
     scopeNote := "只核两项义务的触发，不由时钟单独推断不能决定。"
     externalFacts := ["公安机关认为需要拘留、需要其他强制措施、期内不能决定。"] },
   fun detention other unable => (detention.or other, unable)⟩

theorem decision_and_release (d o u : FactStatus) :
    disposition.expected d o u = (established, established) ↔
      (d = established ∨ o = established) ∧ u = established := by
  simp only [disposition, Prod.mk.injEq, either]

/-- 乘车与通行共用紧急履职、出示证件条件，通行还要遇阻。 -/
@[legal_model] def priority :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := grounds.reading.source.atPosition 13 "1"
        "公安机关的人民警察因履行职责的紧急需要，经出示相应证件，可以优先乘坐公共交通工具，遇交通阻碍时，优先通行。"
     methods := [.literal]
     conclusion := "遇阻限定通行，并未要求已经乘坐公共交通工具。"
     scopeNote := "仅公安机关人民警察。"
     externalFacts := ["主体、紧急履职需要、证件出示、交通阻碍。"] },
   fun officer urgent shown blocked =>
     if officer = established then
       let ride := urgent.and shown
       (ride, ride.and blocked)
     else (undetermined, undetermined)⟩

example : priority.expected established established established negated = (established, negated) := by
  decide

theorem passage_iff (p u s b : FactStatus) :
    (priority.expected p u s b).2 = established ↔
      p = established ∧ u = established ∧ s = established ∧ b = established := by
  simp only [priority]
  split <;> simp_all [and_eq_established_iff, and_assoc]

@[legal_model, legal_non_action] inductive Holder where
  | organ -- 机关
  | group -- 团体
  | organization -- 企业事业组织
  | person -- 个人
  deriving DecidableEq

@[legal_model] def holders : LegalModel (List Holder) :=
  ⟨{ source := grounds.reading.source.atPosition 13 "2" "机关、团体、企业事业组织和个人"
     methods := [.literal]
     conclusion := "权利人须属列举之一，不另限定机关或团体的性质。"
     scopeNote := "限本款列举范围。" },
   [.organ, .group, .organization, .person]⟩

@[legal_model] def holdersTerms : LegalModel.EnumerationMapping holders :=
  { entries := [("机关", [.organ]),
      ("团体", [.group]),
      ("企业事业组织", [.organization]),
      ("个人", [.person])] }

@[legal_model, legal_non_action] inductive Resource where
  | transport -- 交通工具
  | communication -- 通信工具
  | site -- 场地
  | building -- 建筑物
  deriving DecidableEq

@[legal_model] def resources : LegalModel (List Resource) :=
  ⟨{ source := grounds.reading.source.atPosition 13 "2" "交通工具、通信工具、场地和建筑物"
     methods := [.literal]
     conclusion := "对每件物分别核对其类别。"
     scopeNote := "限本款列举范围。" },
   [.transport, .communication, .site, .building]⟩

@[legal_model] def resourcesTerms : LegalModel.EnumerationMapping resources :=
  { entries := [("交通工具", [.transport]),
      ("通信工具", [.communication]),
      ("场地", [.site]),
      ("建筑物", [.building])] }

/-- 第13条第2款按一次使用分别核对权限、用后及时归还并付适当费用、损失赔偿。
后两项按实际使用独立核查，不能据权限条件欠缺倒推免除。 -/
@[legal_model] structure Use where
  agency : FactStatus -- 公安机关
  investigation : FactStatus -- 侦查犯罪需要
  necessary : FactStatus
  compliant : FactStatus -- 按国家有关规定
  holder : Holder → FactStatus -- 权利人类别
  resource : Resource → FactStatus -- 使用对象类别
  used : FactStatus -- 已实际优先使用
  loss : FactStatus -- 因该使用造成损失

@[legal_model] def covered (c : Use) : FactStatus :=
  let owner := holders.expected.foldr (fun h rest => (c.holder h).or rest) negated
  let item := resources.expected.foldr (fun r rest => (c.resource r).or rest) negated
  owner.and item

@[legal_model] def resourceUse : LegalModel (Use → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := grounds.reading.source.atPosition 13 "2"
        "公安机关因侦查犯罪的需要，必要时，按照国家有关规定，可以优先使用机关、团体、企业事业组织和个人的交通工具、通信工具、场地和建筑物，用后应当及时归还，并支付适当费用；造成损失的，应当赔偿。"
     methods := [.literal]
     conclusion := "优先使用有多重限制，付费不以损失为条件，赔偿另查损失。"
     scopeNote := "对象范围从外部核定。超出范围或无使用却报因使用受损时未定。"
     externalFacts := ["主体、权利人和物、侦查需要、必要性、符合国家规定、实际使用及因果损失。"] },
   fun c =>
     if c.agency = established ∧ covered c = established ∧
         ¬(c.used = negated ∧ c.loss = established) then
       (c.investigation.and (c.necessary.and c.compliant), c.used, c.used.and c.loss)
     else (undetermined, undetermined, undetermined)⟩

theorem compensation_iff (c : Use) :
    (resourceUse.expected c).2.2 = established ↔
      c.agency = established ∧ covered c = established ∧ c.used = established ∧ c.loss = established := by
  simp only [resourceUse]
  split <;> grind [and_eq_established_iff]

theorem use_without_loss (c : Use) :
    resourceUse.expected c = (established, established, negated) ↔
      c.agency = established ∧ covered c = established ∧ c.investigation = established ∧
      c.necessary = established ∧ c.compliant = established ∧
      c.used = established ∧ c.loss = negated := by
  simp only [resourceUse]
  split <;> simp only [Prod.mk.injEq, and_eq_established_iff] <;> grind [established_and]

theorem scope_iff (c : Use) :
    covered c = established ↔
      (c.holder .organ = established ∨ c.holder .group = established ∨
       c.holder .organization = established ∨ c.holder .person = established) ∧
      (c.resource .transport = established ∨ c.resource .communication = established ∨
       c.resource .site = established ∨ c.resource .building = established) := by
  simp [covered, holders, resources, and_eq_established_iff, either]

example (c : Use) :
    resourceUse.expected { c with used := negated, loss := established } =
      (undetermined, undetermined, undetermined) := by simp [resourceUse]

/-- 第19条限非工作时间的特别履职义务。 -/
@[legal_model] def offDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := grounds.reading.source.atPosition 19 "1"
        "人民警察在非工作时间，遇有其职责范围内的紧急情况，应当履行职责。"
     methods := [.literal]
     conclusion := "非工作时间、职责范围内、紧急三项须同时成立。"
     scopeNote := "不据此判断工作时间的义务。"
     externalFacts := ["人民警察身份、非工作时间、职责范围、遇有紧急情况。"] },
   fun police off inside urgent =>
     if police = established then off.and (inside.and urgent) else undetermined⟩

theorem emergency_iff (p o i u : FactStatus) :
    offDuty.expected p o i u = established ↔
      p = established ∧ o = established ∧ i = established ∧ u = established := by
  simp only [offDuty]
  split <;> simp_all [and_eq_established_iff]

/-- 第32条的通常规则。输出可按规定提意见、不得中止或改变执行、意见未被采纳时须服从。
第三项只问该重申服从的分句，前款的一般义务不以提过意见为条件。 -/
@[legal_model] def objection : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := grounds.reading.source.atPosition 32 "2"
        "人民警察认为决定和命令有错误的，可以按照规定提出意见，但不得中止或者改变决定和命令的执行；提出的意见不被采纳时，必须服从决定和命令；"
     methods := [.literal]
     supporting := [⟨grounds.reading.source.atPosition 32 "1"
       "人民警察必须执行上级的决定和命令。", .relatedProvision, "通常执行义务。"⟩]
     conclusion := "认为错误即有异议途径，不能据此自行停改。未采纳另有服从要求。"
     scopeNote := "限人民警察对上级决定、命令的错误异议，越权另核。"
     externalFacts := ["认为错误、该错误意见已提出但未获采纳。"] },
   fun mistaken rejected =>
     if mistaken = negated ∧ rejected = established then (undetermined, undetermined, undetermined)
     else (mistaken, mistaken, mistaken.and rejected)⟩

theorem objection_limits (m r : FactStatus) :
    objection.expected m r = (established, established, established) ↔
      m = established ∧ r = established := by
  cases m <;> cases r <;> decide

example : objection.expected negated established = (undetermined, undetermined, undetermined) := by
  decide

/-- 同一上级指令的合并判断。分别返回通常执行要求、拒绝权、拒绝时同时报告要求。
客观越权与主观认为错误可并存。 -/
@[legal_model] def order :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := grounds.reading.source.atPosition 33 "1"
        "人民警察对超越法律、法规规定的人民警察职责范围的指令，有权拒绝执行，并同时向上级机关报告。"
     methods := [.literal, .systematic]
     supporting := [⟨objection.reading.source, .relatedProvision, "仅认为错误不得自行停改。"⟩,
       ⟨grounds.reading.source.atPosition 32 "1" "人民警察必须执行上级的决定和命令。",
        .relatedProvision, "上级决定和命令的执行原则。"⟩]
     conclusion := "越权拒绝权限制一般执行要求。报告与行使拒绝权同时，不把拒绝解释成义务。"
     scopeNote := "合看两条的交集。只查上级决定或命令，不判断其他指令或明显违法的责任。"
     externalFacts := ["人民警察收到上级决定或命令、超越法律法规规定的职责、实际拒绝。"] },
   fun applicable excess refused =>
     if applicable = established then (excess.not, excess, excess.and refused)
     else (undetermined, undetermined, undetermined)⟩

theorem refusal_report_iff (p x r : FactStatus) :
    (order.expected p x r).2.2 = established ↔
      p = established ∧ x = established ∧ r = established := by
  simp only [order]
  split <;> simp_all [and_eq_established_iff]

/-- 保持认为错误这一事实，改变是否客观越权。 -/
theorem mistake_vs_excess (r : FactStatus) :
    objection.expected established r = (established, established, r) ∧
    order.expected established negated established = (established, negated, negated) ∧
    order.expected established established established = (negated, established, established) ∧
    order.expected established undetermined established = (undetermined, undetermined, undetermined) := by
  cases r <;> decide

/-- 第48条第3款的措施种类，区别于行政处分的种类。 -/
@[legal_model, legal_non_action] inductive Measure where
  | suspension -- 停止执行职务
  | confinement -- 禁闭
  deriving DecidableEq

@[legal_model] def measures : LegalModel (List Measure) :=
  ⟨{ source := grounds.reading.source.atPosition 48 "3" "停止执行职务、禁闭"
     methods := [.literal]
     conclusion := "按拟采取的具体措施分别审查必要性。"
     scopeNote := "不判断两者能否并用。" },
   [.suspension, .confinement]⟩

@[legal_model] def measureTerms : LegalModel.EnumerationMapping measures :=
  { entries := [("停止执行职务", [.suspension]), ("禁闭", [.confinement])] }

@[legal_model] def discipline : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := grounds.reading.source.atPosition 48 "3"
        "对违反纪律的人民警察，必要时可以对其采取停止执行职务、禁闭的措施。"
     methods := [.literal]
     conclusion := "对该项措施须兼有违反纪律和必要性，具备条件仍有裁量。"
     scopeNote := "只核本法上的许可条件，不直接决定执行。"
     externalFacts := ["人民警察身份、违纪、该项措施的必要性。"] },
   fun police violation necessary =>
     if police = established then violation.and necessary else undetermined⟩

theorem measure_iff (p v n : FactStatus) :
    discipline.expected p v n = established ↔
      p = established ∧ v = established ∧ n = established := by
  simp only [discipline]
  split <;> simp_all [and_eq_established_iff]

/-- 公安督察另查决定与批准先后。对同一项措施核定督察机构的判断。 -/
@[legal_model] def inspection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "moj-483" "公安机关督察条例", "2011-10-01", 12, "1"⟩,
        "督察机构认为公安机关人民警察违反纪律需要采取停止执行职务、禁闭措施的，由督察机构作出决定，报本级公安机关督察长批准后执行。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨discipline.reading.source, .relatedProvision, "违纪与必要性。"⟩]
     conclusion := "督察机构决定后还须报本级公安机关督察长批准，批准在执行之前。"
     scopeNote := "仅公安督察程序。决定被否定却称该决定获批时未定。"
     externalFacts := ["公安机关人民警察身份、督察机构认定违纪及必要性、决定、决定后执行前获本级批准。"] },
   fun police v n decision approval =>
     if police = established ∧ ¬(decision = negated ∧ approval = established) then
       (discipline.expected police v n).and (decision.and approval)
     else undetermined⟩

theorem inspection_iff (p v n d a : FactStatus) :
    inspection.expected p v n d a = established ↔
      p = established ∧ v = established ∧ n = established ∧ d = established ∧ a = established := by
  simp only [inspection]
  split <;> grind [and_eq_established_iff, measure_iff]

example (v n : FactStatus) :
    inspection.expected established v n negated established = undetermined := by rfl

/-- 只核公安督察中拟定的整日数，不从期限合格推出程序合格。 -/
@[legal_model] def duration : LegalModel (Measure → Option Nat → FactStatus) :=
  ⟨{ source := inspection.reading.source.atPosition 12 "2"
        "停止执行职务的期限为10日以上60日以下；禁闭的期限为1日以上7日以下。"
     methods := [.literal]
     conclusion := "以上、以下含本数，停止执行职务与禁闭分别适用不同闭区间。"
     scopeNote := "限公安机关督察条例第12条，不推及全部警种。"
     externalFacts := ["已选措施、拟定日数。"] },
   fun m days =>
     match days with
     | none => undetermined
     | some d => match m with
       | .suspension => ofBool (decide (10 ≤ d ∧ d ≤ 60))
       | .confinement => ofBool (decide (1 ≤ d ∧ d ≤ 7))⟩

theorem duration_iff (d : Nat) :
    (duration.expected .suspension (some d) = established ↔ 9 < d ∧ d < 61) ∧
    (duration.expected .confinement (some d) = established ↔ 0 < d ∧ d < 8) := by
  simp [duration, ofBool]
  grind

theorem duration_edges (m : Measure) :
    duration.expected m none = undetermined ∧
    [0, 1, 2, 6, 7, 8, 9, 10, 11, 59, 60, 61].map (fun d => duration.expected m (some d)) =
      match m with
      | .suspension => [negated, negated, negated, negated, negated, negated,
                        negated, established, established, established, established, negated]
      | .confinement => [negated, established, established, established, established, negated,
                         negated, negated, negated, negated, negated, negated] := by
  cases m <;> decide

-- 交叉核对同一法内各判断的条款定位，尤其防止将督察条例期限挂回第48条。
example :
    [grounds.reading.source, inquiry.reading.source, response.reading.source,
     recipients.reading.source, notified.reading.source, withinLimit.reading.source,
     disposition.reading.source, priority.reading.source, holders.reading.source,
     resources.reading.source, resourceUse.reading.source, offDuty.reading.source,
     objection.reading.source, order.reading.source, measures.reading.source,
     discipline.reading.source, inspection.reading.source, duration.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(9,"1"), (9,"1"), (9,"2"), (9,"2"), (9,"2"), (9,"2"), (9,"3"),
     (13,"1"), (13,"2"), (13,"2"), (13,"2"), (19,"1"), (32,"2"), (33,"1"),
     (48,"3"), (48,"3"), (12,"1"), (12,"2")] := by rfl

example :
    (grounds.reading.supporting ++ objection.reading.supporting ++ order.reading.supporting).map
      (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
    [(9,"1.1"), (9,"1.2"), (9,"1.3"), (9,"1.4"), (32,"1"), (32,"2"), (32,"1")] := by rfl

end CnLaw.Semantics.PeoplePolice.Powers

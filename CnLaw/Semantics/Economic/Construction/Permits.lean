import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国建筑法》施工许可与施工责任
2019-04-23 第二次修正并施行。第7、9至11条分查领证和开工报告两条路径，
第34、35条核监理关系与赔偿，第45、75条核现场安全分工与保修违约处置。
每次只核同一工程同一事件。适用范围含主体身份，证据冲突记未定。
日期按公历对应日、缺日取月末计算，未判断假期顺延。缺日期不代表没发生。
-/
namespace CnLaw.Semantics.Construction.Permits
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_model] def inScope (subject result : FactStatus) : FactStatus :=
  if subject = .established then result else .undetermined

@[legal_auxiliary "展开内核三值析取的确证条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 第7条。建设单位是否负有开工前申领义务。 -/
@[legal_model] def permit : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 7 "1"
       "建筑工程开工前，建设单位应当按照国家有关规定向工程所在地县级以上人民政府建设行政主管部门申请领取施工许可证；但是，国务院建设行政主管部门确定的限额以下的小型工程除外。"
     supporting := [⟨.inEdition ⟨"cn_05_029", "2019-04-23"⟩ 7 "2"
       "按照国务院规定的权限和程序批准开工报告的建筑工程，不再领取施工许可证。", .relatedProvision, "获批开工报告的独立路径。"⟩]
     methods := [.literal, .systematic]
     conclusion := "任一例外成立即排除本条申领义务。"
     scopeNote := "只判断是否须申领，不评发证条件或能否施工。"
     externalFacts := ["本法适用的建设单位、主管部门确定的限额以下小型工程、依规定权限程序获批的开工报告。"] },
   fun owner small approved => inScope owner (small.or approved).not⟩

theorem permit_iff (o s a : FactStatus) :
    permit.expected o s a = .established ↔
    o = .established ∧ s = .negated ∧ a = .negated := by
  cases o <;> cases s <;> cases a <;> decide

theorem exceptions (x : FactStatus) :
    permit.expected .established x .established = .negated ∧
    permit.expected .established .established x = .negated ∧
    permit.expected .established .negated x = x.not := by
  cases x <;> decide

/-- 事件日相对公历对应日的有符号日差。负值表示还没到对应日。 -/
@[legal_auxiliary "通用公历月位移与日序相减，拒绝缺失、非法和逆序日期"]
def offset (months : Nat) (start event : Option Ymd) : Option Int := do
  let s ← start
  let e ← event
  guard (s.valid && e.valid && s.le e)
  let last ← s.addMonthsClamped? months
  return (e.toOrdinal : Int) - last.toOrdinal

/-- 第9条。核领证后首次开工日期是否在原期内。 -/
@[legal_model] def timelyStart : LegalModel (Option Ymd → Option Ymd → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 9 "1"
       "建设单位应当自领取施工许可证之日起三个月内开工。因故不能按期开工的，应当向发证机关申请延期；延期以两次为限，每次不超过三个月。既不开工又不申请延期或者超过延期时限的，施工许可证自行废止。"
     methods := [.literal]
     conclusion := "三个月内含对应日。因故不能按期开工须向发证机关申请延期，次数和单次上限分别核对。"
     assumptions := ["以公历对应日为界，无对应日取月末。"]
     scopeNote := "限持证建设单位。初始期限、单次延期上限、废止事由分别判断。"
     externalFacts := ["领证和开工日、已用延期次数、当次延期起止、因故不能按期开工、原期届满时的开工和申请情况及是否超过延期时限。"] },
   fun receipt start => match offset 3 receipt start with
   | some d => .ofBool (decide (d ≤ 0))
   | none => .undetermined⟩

/-- 因故不能按期开工时，是否欠缺向发证机关提出延期申请这一步。 -/
@[legal_model] def missingRequest : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨timelyStart.reading, fun unable applied => unable.and applied.not⟩

/-- 已用次数从零起计。只核拟议的下一次是否在双重上限内，不推定已获延期。 -/
@[legal_model] def extension :
    LegalModel (Option Nat → Option Ymd → Option Ymd → FactStatus) :=
  ⟨timelyStart.reading, fun used first last =>
    match used, offset 3 first last with
    | some n, some d => .ofBool (decide (n < 2 ∧ d ≤ 0))
    | _, _ => .undetermined⟩

/-- 原期届满后核自行废止。超过延期时限指延期后仍逾期未开工。
若同时声称超过延期时限及原期已开工或未申请，证据矛盾。 -/
@[legal_model] def lapse : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨timelyStart.reading, fun started applied exceeded =>
    if started = .established ∨ applied = .negated then
      if exceeded = .established then .undetermined else started.not.and applied.not
    else (started.not.and applied.not).or exceeded⟩

theorem lapse_cases (a e : FactStatus) :
    missingRequest.expected .established a = a.not ∧
    lapse.expected .negated .negated .negated = .established ∧
    lapse.expected .negated .undetermined .negated = .undetermined ∧
    lapse.expected .negated .established e = e ∧
    lapse.expected .established a .established = .undetermined ∧
    lapse.expected a .negated .established = .undetermined := by
  cases a <;> cases e <;> decide

theorem three_month_limits (s e : Option Ymd) (n : Nat) (d : Int)
    (h : offset 3 s e = some d) :
    (timelyStart.expected s e = .established ↔ d ≤ 0) ∧
    (extension.expected (some n) s e = .established ↔ n ≤ 1 ∧ d ≤ 0) ∧
    extension.expected (some (n + 2)) s e = .negated := by
  by_cases hd : d ≤ 0 <;> by_cases hn : n ≤ 1 <;>
    simp [timelyStart, extension, h, FactStatus.ofBool, show n < 2 ↔ n ≤ 1 by omega,
      show ¬ n + 2 < 2 by omega, hd, hn]

theorem missing_window (s e : Option Ymd) (n : Option Nat) :
    extension.expected none s e = .undetermined ∧
    (offset 3 s e = none → timelyStart.expected s e = .undetermined ∧
      extension.expected n s e = .undetermined) := by
  constructor
  · rfl
  · intro h
    cases n <;> simp [timelyStart, extension, h]

/-- 第10条第1款。核向发证机关报告中止的时间，不评价维护管理。 -/
@[legal_model] def timelyNotice : LegalModel (Option Ymd → Option Ymd → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 10 "1"
       "在建的建筑工程因故中止施工的，建设单位应当自中止施工之日起一个月内，向发证机关报告，并按照规定做好建筑工程的维护管理工作。"
     methods := [.literal]
     conclusion := "从因故中止施工之日算一个月，含对应日，缺日取月末。"
     scopeNote := "限持证在建工程的建设单位报告。"
     externalFacts := ["中止日、向发证机关报告日。"] },
   fun stop notice => match offset 1 stop notice with
   | some d => .ofBool (decide (d ≤ 0))
   | none => .undetermined⟩

/-- 恢复时报告与恢复前报核验。即使中止时长未知，已确认恢复仍须报告。 -/
@[legal_model] def resumption :
    LegalModel (FactStatus → Option Ymd → Option Ymd → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 10 "2"
       "建筑工程恢复施工时，应当向发证机关报告；中止施工满一年的工程恢复施工前，建设单位应当报发证机关核验施工许可证。"
     methods := [.literal]
     conclusion := "恢复时报告不以满一年为限。到十二个月对应日即满一年，另须事前报核验。"
     scopeNote := "限持证工程中止后恢复。两项均指义务，不判断履行。"
     externalFacts := ["是否确认建设单位恢复施工、中止及恢复日期。"] },
   fun resumed stop restart =>
     (inScope resumed .established, inScope resumed (match offset 12 stop restart with
       | some d => .ofBool (decide (0 ≤ d))
       | none => .undetermined))⟩

theorem notice_limit (s e : Option Ymd) (d : Int) (h : offset 1 s e = some d) :
    timelyNotice.expected s e = .established ↔ d ≤ 0 := by
  by_cases hd : d ≤ 0 <;> simp [timelyNotice, h, FactStatus.ofBool, hd]

theorem year_limit (s e : Option Ymd) (d : Int) (h : offset 12 s e = some d) :
    resumption.expected .established s e =
      (.established, if d < 0 then .negated else .established) := by
  by_cases hd : d < 0 <;> simp [resumption, inScope, h, hd, FactStatus.ofBool,
    show 0 ≤ d ↔ ¬ d < 0 by omega]

theorem unknown_duration (s e : Option Ymd) :
    (offset 1 s e = none → timelyNotice.expected s e = .undetermined) ∧
    (offset 12 s e = none → resumption.expected .established s e =
      (.established, .undetermined)) := by
  constructor <;> intro h <;> simp [timelyNotice, resumption, inScope, h]

/-- 第11条。分别判定及时报告、重办批准手续。日期只衡量不能按期开工的持续时间。 -/
@[legal_model] def approvedReport :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Ymd → Option Ymd →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 11 "1"
       "按照国务院有关规定批准开工报告的建筑工程，因故不能按期开工或者中止施工的，应当及时向批准机关报告情况。因故不能按期开工超过六个月的，应当重新办理开工报告的批准手续。"
     methods := [.literal]
     conclusion := "不能按期开工和中止均触发及时报告。仅前者超过六个月才触发重办。"
     scopeNote := "限按规定批准开工报告的工程。及时没有换算为一个月。"
     externalFacts := ["批准情况、因故不能按期开工、中止施工、迟延起点和核对日。"] },
   fun approved delayed stopped first check =>
     (inScope approved (delayed.or stopped), inScope approved (delayed.and
       (match offset 6 first check with
        | some d => .ofBool (decide (0 < d))
        | none => .undetermined)))⟩

theorem renewal_limit (s e : Option Ymd) (d : Int) (h : offset 6 s e = some d)
    (stopped : FactStatus) :
    approvedReport.expected .established .established stopped s e =
      (.established, if d ≤ 0 then .negated else .established) := by
  by_cases hd : d ≤ 0 <;> simp [approvedReport, inScope, h, hd, FactStatus.ofBool,
    show 0 < d ↔ ¬ d ≤ 0 by omega, FactStatus.or, FactStatus.and]

theorem suspension_only (s e : Option Ymd) :
    approvedReport.expected .established .negated .established s e = (.established, .negated) ∧
    (offset 6 s e = none → approvedReport.expected .established .established .negated s e =
      (.established, .undetermined)) := by
  exact ⟨rfl, fun h => by simp [approvedReport, h]; exact ⟨rfl, rfl⟩⟩

example :
    timelyStart.expected (some ⟨2023,11,30⟩) (some ⟨2024,2,29⟩) = .established ∧
    extension.expected (some 1) (some ⟨2023,11,30⟩) (some ⟨2024,3,1⟩) = .negated ∧
    extension.expected (some 2) (some ⟨2023,11,30⟩) (some ⟨2024,2,28⟩) = .negated ∧
    timelyNotice.expected (some ⟨2024,1,31⟩) (some ⟨2024,2,30⟩) = .undetermined ∧
    resumption.expected .established (some ⟨2024,2,29⟩) (some ⟨2025,2,28⟩) =
      (.established, .established) ∧
    approvedReport.expected .established .established .negated
      (some ⟨2024,8,31⟩) (some ⟨2025,2,28⟩) = (.established, .negated) := by decide

/-- 第34条第3款。被监理工程的承包单位及三种供应单位。 -/
@[legal_model, legal_non_action] inductive Counterparty where
  | contractor | materialSupplier | componentSupplier | equipmentSupplier
  deriving DecidableEq

@[legal_model] def parties : LegalModel (List Counterparty) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 34 "3"
       "工程监理单位与被监理工程的承包单位以及建筑材料、建筑构配件和设备供应单位不得有隶属关系或者其他利害关系。"
     methods := [.literal]
     conclusion := "供应单位涵盖三类。与任一相对方有隶属或其他利害关系即触及禁令。"
     scopeNote := "每次核同一被监理工程的一对单位。"
     externalFacts := ["工程监理单位身份、相对方类别、隶属及其他利害关系。"] },
   [.contractor, .materialSupplier, .componentSupplier, .equipmentSupplier]⟩

@[legal_model] def partyTerms : LegalModel.EnumerationMapping parties where
  entries := [("承包单位", [.contractor]), ("建筑材料", [.materialSupplier]),
    ("建筑构配件", [.componentSupplier]), ("设备供应单位", [.equipmentSupplier])]

@[legal_model] def conflict :
    LegalModel (FactStatus → Option Counterparty → FactStatus → FactStatus → FactStatus) :=
  ⟨parties.reading, fun supervisor party affiliation interest =>
    match party with
    | some p => if p ∈ parties.expected then inScope supervisor (affiliation.or interest)
                else .undetermined
    | none => .undetermined⟩

theorem independence (p : Counterparty) (a i : FactStatus) :
    conflict.expected .established (some p) a i = .established ↔
      a = .established ∨ i = .established := by
  cases p <;> exact either a i

theorem unidentified_party (s a i : FactStatus) (p : Option Counterparty) :
    conflict.expected s none a i = .undetermined ∧
    (s ≠ .established → conflict.expected s p a i = .undetermined) := by
  refine ⟨rfl, fun h => ?_⟩
  cases p <;> simp [conflict, inScope, h]

/-- 第35条第1款。检查对象须为应检项目，损失须有因果联系。 -/
@[legal_model] def compensation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 35 "1"
       "工程监理单位不按照委托监理合同的约定履行监理义务，对应当监督检查的项目不检查或者不按照规定检查，给建设单位造成损失的，应当承担相应的赔偿责任。"
     methods := [.literal]
     conclusion := "合同履职违反、应检项目漏检或检查不合规、致损共同成立才触发相应赔偿。"
     scopeNote := "只核相应赔偿事由，不计算份额。"
     externalFacts := ["受托监理单位、违反约定、应检项目漏检、应检项目不按规定检查、由此造成的建设单位损失。"] },
   fun supervisor breach omitted improper loss =>
     inScope supervisor (breach.and ((omitted.or improper).and loss))⟩

/-- 第35条第2款。与承包单位的连带赔偿独立检验。 -/
@[legal_model] def joint :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 35 "2"
       "工程监理单位与承包单位串通，为承包单位谋取非法利益，给建设单位造成损失的，应当与承包单位承担连带赔偿责任。"
     methods := [.literal]
     conclusion := "仅有利害关系不足以认定串通、谋取非法利益及致损。"
     scopeNote := "只核本款连带赔偿，不推断其他责任。"
     externalFacts := ["监理单位身份、与承包单位串通、为其谋取非法利益、由此造成的建设单位损失。"] },
   fun supervisor collusion gain loss => inScope supervisor (collusion.and (gain.and loss))⟩

theorem inspection_loss (b o i l : FactStatus) :
    compensation.expected .established b o i l = .established ↔
    b = .established ∧ (o = .established ∨ i = .established) ∧ l = .established := by
  simp [compensation, inScope, FactStatus.and_eq_established_iff, either]

theorem joint_loss (c g l : FactStatus) :
    joint.expected .established c g l = .established ↔
    c = .established ∧ g = .established ∧ l = .established := by
  simp [joint, inScope, FactStatus.and_eq_established_iff]

theorem affiliation_insufficient (i g : FactStatus) :
    conflict.expected .established (some .contractor) .established i = .established ∧
    joint.expected .established .negated g .established = .negated ∧
    joint.expected .established .undetermined .established .established = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第45条。分查总包现场安全负责和分包服从总包管理两项要求。
第二个事实仅指该总包下有分包，不能与未实行总包同时成立。 -/
@[legal_model] def safety : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 45 "1"
       "施工现场安全由建筑施工企业负责。实行施工总承包的，由总承包单位负责。分包单位向总承包单位负责，服从总承包单位对施工现场的安全生产管理。"
     methods := [.literal]
     conclusion := "总包负责不以存在分包为条件。分包另须向总包负责并服从管理。"
     scopeNote := "只查总包特别分工。未实行总包时仍有施工企业一般责任。"
     externalFacts := ["是否实行施工总承包、是否有该总包下的分包单位。"] },
   fun general sub =>
     if general = .negated ∧ sub = .established then (.undetermined, .undetermined)
     else (general, general.and sub)⟩

theorem safety_split (s : FactStatus) :
    safety.expected .established s = (.established, s) ∧
    safety.expected .negated .established = (.undetermined, .undetermined) ∧
    safety.expected .negated .negated = (.negated, .negated) := by
  cases s <;> decide

/-- 第75条前段。只核责令改正和可处罚款的共同触发条件。 -/
@[legal_model] def warranty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 75 "1"
       "建筑施工企业违反本法规定，不履行保修义务或者拖延履行保修义务的，责令改正，可以处以罚款，并对在保修期内因屋顶、墙面渗漏、开裂等质量缺陷造成的损失，承担赔偿责任。"
     methods := [.literal]
     conclusion := "违反本法的保修不履行和拖延履行择一即触发责令改正，并可处罚款。"
     scopeNote := "不决定是否行使罚款裁量，不评价损失赔偿。"
     externalFacts := ["负本法保修义务的建筑施工企业、违法不履行、违法拖延履行。"] },
   fun enterprise failure delay => inScope enterprise (failure.or delay)⟩

theorem warranty_trigger (s f d : FactStatus) :
    warranty.expected s f d = .established ↔
    s = .established ∧ (f = .established ∨ d = .established) := by
  cases s <;> simp [warranty, inScope, either]

theorem outside_scope (s a b c : FactStatus) (h : s ≠ .established) :
    joint.expected s a b c = .undetermined ∧
    warranty.expected s a b = .undetermined ∧
    permit.expected s a b = .undetermined ∧
    approvedReport.expected s a b none none = (.undetermined, .undetermined) := by
  simp [joint, warranty, permit, approvedReport, inScope, h]

/-- 日期无效或先后倒置时，不能认定开工或中止报告及时性。 -/
theorem invalid_dates (s e : Ymd)
    (h : s.valid = false ∨ e.valid = false ∨ s.le e = false) :
    timelyStart.expected (some s) (some e) = .undetermined ∧
    timelyNotice.expected (some s) (some e) = .undetermined := by
  have bad : (s.valid && e.valid && s.le e) = false := by
    rcases h with h | h | h <;> simp [h]
  have missing (n : Nat) : offset n (some s) (some e) = none := by
    simp only [offset, Option.bind_eq_bind, Option.bind_some, bad]
    rfl
  simp [timelyStart, timelyNotice, missing]

-- 对照登记的条号和分款，尤其注意同条中不同的证据。
example :
    (permit.reading.supporting.map fun x => (x.source.provision.article,
      x.source.provision.paragraph)) = [(7, "2")] ∧
    ([permit.reading, timelyStart.reading, timelyNotice.reading, resumption.reading,
      approvedReport.reading, parties.reading, compensation.reading, joint.reading,
      safety.reading, warranty.reading].map fun x =>
        (x.source.provision.article, x.source.provision.paragraph)) =
      [(7, "1"), (9, "1"), (10, "1"), (10, "2"), (11, "1"), (34, "3"),
       (35, "1"), (35, "2"), (45, "1"), (75, "1")] := by decide

end CnLaw.Semantics.Construction.Permits

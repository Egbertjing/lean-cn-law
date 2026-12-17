import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国安全生产法》隐患报告、紧急撤离与停电程序
2021 年修正内容自 2021-09-01 施行。2026-11-06 修改决定未涉及下列条款。
https://www.mem.gov.cn/fw/flfgbz/fg/202107/t20210716_416558.shtml

第46、55、59、61、65、70条。每次核对同一事件、同一主体关系及相应阶段。
事实冲突未能核实时填未定。否定只针对所查条件，不判免责、处罚或其他权源。
-/

namespace CnLaw.Semantics.WorkplaceSafety.HazardResponse
open CnLaw CnLaw.Organization

/-- 检查中发现问题后，核对不能处理时的内部报告义务。 -/
@[legal_model] def internalReport : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 46 "1"
        "生产经营单位的安全生产管理人员应当根据本单位的生产经营特点，对安全生产状况进行经常性检查；对检查中发现的安全问题，应当立即处理；不能处理的，应当及时报告本单位有关负责人，有关负责人应当及时处理。检查及处理情况应当如实记录在案。"
     methods := [.literal]
     conclusion := "本单位安全生产管理人员在检查中发现安全问题且不能处理时，应及时报告本单位有关负责人。"
     scopeNote := "仅查此项报告义务，不判记录义务或实际处理是否及时。"
     externalFacts := ["主体与检查发现事实、能否处理该问题。"] },
   fun manager found canHandle =>
     if manager = .established then found.and canHandle.not else .undetermined⟩

/-- 已依前款报告作为独立程序事实，不能从负有报告义务推知。 -/
@[legal_model] def escalation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 46 "2"
        "生产经营单位的安全生产管理人员在检查中发现重大事故隐患，依照前款规定向本单位有关负责人报告，有关负责人不及时处理的，安全生产管理人员可以向主管的负有安全生产监督管理职责的部门报告，接到报告的部门应当依法及时处理。"
     methods := [.literal, .systematic]
     supporting := [⟨internalReport.reading.source, .relatedProvision, "前款指定内部受报人及报告时机。"⟩]
     conclusion := "管理人员检查发现重大事故隐患，已依前款报告而有关负责人不及时处理，方命中本款向主管监管部门报告的许可。"
     scopeNote := "不判断一般举报权。主体不符或不明时不作个案判断。"
     externalFacts := ["管理人员身份、检查发现重大隐患、依前款报告、负责人是否及时处理。"] },
   fun manager major reported timely =>
     if manager = .established then (major.and reported).and timely.not else .undetermined⟩

theorem escalation_iff (m h r t : FactStatus) :
    escalation.expected m h r t = .established ↔
      m = .established ∧ h = .established ∧ r = .established ∧ t = .negated := by
  cases m <;> cases t <;> simp [escalation, FactStatus.and_eq_established_iff,
    FactStatus.not]

theorem internal_trigger (m f c : FactStatus) :
    internalReport.expected m f c = .established ↔
      m = .established ∧ f = .established ∧ c = .negated := by
  cases m <;> cases f <;> cases c <;> decide

theorem duty_without_report (t : FactStatus) :
    internalReport.expected .established .established .negated = .established ∧
    escalation.expected .established .established .negated t = .negated := by
  cases t <;> decide

/-- 输出依次为停止作业权、采取可能的应急措施后撤离的权利。 -/
@[legal_model] def escape :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 55 "1"
        "从业人员发现直接危及人身安全的紧急情况时，有权停止作业或者在采取可能的应急措施后撤离作业场所。"
     methods := [.literal]
     conclusion := "发现直接危及人身安全的紧急情况即可停工。撤离另核此前采取可能的应急措施这一要求。"
     scopeNote := "不要求先停工才可撤离。无措施可行时如何评价由外部核定。"
     externalFacts := ["从业人员身份、发现法定紧急情况、撤离前措施要求是否满足。"] },
   fun worker danger prior =>
     if worker = .established then (danger, danger.and prior) else (.undetermined, .undetermined)⟩

theorem stop_and_leave (d p : FactStatus) :
    (escape.expected .established d p).1 = d ∧
    ((escape.expected .established d p).2 = .established ↔
      d = .established ∧ p = .established) :=
  ⟨rfl, FactStatus.and_eq_established_iff d p⟩

/-- 因果分别核定。减待遇包括工资、福利和其他待遇，解除限与该单位订立的劳动合同。 -/
@[legal_model] structure Reprisal where
  stopped : FactStatus
  evacuated : FactStatus
  cutBecause : FactStatus
  dismissedBecause : FactStatus

@[legal_model] def protection :
    LegalModel (FactStatus → FactStatus → Reprisal → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 55 "2"
        "生产经营单位不得因从业人员在前款紧急情况下停止作业或者采取紧急撤离措施而降低其工资、福利等待遇或者解除与其订立的劳动合同。"
     methods := [.literal, .systematic]
     supporting := [⟨escape.reading.source, .relatedProvision, "前款限定紧急情形，第二款另述受保护行为。"⟩]
     conclusion := "在前款紧急情况下停工或采取紧急撤离措施，分别核查单位是否因此降低待遇或解除合同。"
     scopeNote := "只核第二款禁止行为。紧急撤离性质须另核，不从第一款程序证据不足推定失去保护。"
     externalFacts := ["单位与从业人员关系、前款紧急情况、实际行为及两种不利处理与该行为的因果关系。"] },
   fun relation danger r =>
     let acted := r.stopped.or r.evacuated
     if relation = .established ∧ acted = .established then
       (danger.and r.cutBecause, danger.and r.dismissedBecause)
     else (.undetermined, .undetermined)⟩

theorem evacuation_protection (cut dismissal : FactStatus) :
    protection.expected .established .established ⟨.negated, .established, cut, dismissal⟩ =
      (cut, dismissal) := by
  cases cut <;> cases dismissal <;> decide

theorem stop_protection (d c f : FactStatus) :
    protection.expected .established d ⟨.established, .undetermined, c, f⟩ =
      (d.and c, d.and f) := by rfl

theorem inconsistent_cause (d : FactStatus) :
    protection.expected .established d ⟨.negated, .negated, .established, .established⟩ =
      (.undetermined, .undetermined) := by rfl

/-- 分开核对报告义务与已触发并履行的情形。两个去向各自包含立即性。 -/
@[legal_model] def workerReport :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 59 "1"
        "从业人员发现事故隐患或者其他不安全因素，应当立即向现场安全生产管理人员或者本单位负责人报告；接到报告的人员应当及时予以处理。"
     methods := [.literal]
     conclusion := "发现事故隐患或其他不安全因素即须立即报告。立即向现场管理人员或本单位负责人任一方报告即可。"
     scopeNote := "现场管理人员限现场安全生产管理人员。接报后的处理另核。"
     externalFacts := ["从业人员身份、两类发现事实、各去向是否立即报告。"] },
   fun worker hazard other site head =>
     let duty := hazard.or other
     if worker = .established then (duty, duty.and (site.or head))
     else (.undetermined, .undetermined)⟩

theorem immediate_routes (h o s b : FactStatus) :
    (workerReport.expected .established h o s b).2 = .established ↔
      (h = .established ∨ o = .established) ∧ (s = .established ∨ b = .established) := by
  cases h <;> cases o <;> cases s <;> cases b <;> decide

/-- 同一派遣用工关系下分别适用停工权与报告义务。 -/
@[legal_model] def dispatch :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 61 "1"
        "生产经营单位使用被派遣劳动者的，被派遣劳动者享有本法规定的从业人员的权利，并应当履行本法规定的从业人员的义务。"
     methods := [.literal, .systematic]
     supporting := [⟨escape.reading.source, .relatedProvision, "停工权的独立触发条件。"⟩,
       ⟨workerReport.reading.source, .relatedProvision, "报告义务的独立触发条件。"⟩]
     conclusion := "生产经营单位使用被派遣劳动者时，同时适用从业人员权利和义务。各自仍须满足相应条款。"
     scopeNote := "只查派遣路径。未确认该关系时不排除其他从业人员身份。"
     externalFacts := ["实际派遣用工关系、紧急情况及两类不安全事实的发现。"] },
   fun used danger hazard other =>
     ((escape.expected used danger .undetermined).1,
      (workerReport.expected used hazard other .undetermined .undetermined).1)⟩

theorem dispatched_duties (h o : FactStatus) :
    dispatch.expected .established .established h o = (.established, h.or o) ∧
    dispatch.expected .negated .established h o = (.undetermined, .undetermined) ∧
    dispatch.expected .undetermined .established h o = (.undetermined, .undetermined) := by
  exact ⟨rfl, rfl, rfl⟩

/-- 同一重大隐患的两个阶段分开核定，避免把排除前的危险当作排除后的审查。 -/
@[legal_model] def orders :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 65 "1.3"
        "重大事故隐患排除前或者排除过程中无法保证安全的，应当责令从危险区域内撤出作业人员，责令暂时停产停业或者停止使用相关设施、设备；"
     methods := [.literal]
     conclusion := "检查发现重大事故隐患，排除前或排除过程中无法保证安全，须责令撤出危险区域作业人员并责令暂时停产停业或停止使用相关设施、设备。"
     scopeNote := "只查组合命令的触发，不选定具体停用对象，不推定命令已经作出。"
     externalFacts := ["依法检查的监管主体、检查发现重大隐患、上述阶段是否可保证安全。"] },
   fun competent major safe =>
     if competent = .established then major.and safe.not else .undetermined⟩

@[legal_model] def resumption : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 65 "1.3"
        "重大事故隐患排除后，经审查同意，方可恢复生产经营和使用；"
     methods := [.literal]
     conclusion := "针对已因重大隐患暂停的生产经营或使用，须排除隐患并经审查同意。"
     scopeNote := "仅核本项恢复的必要条件。尚未排除却称已获排除后同意，留待核实。"
     externalFacts := ["本项暂停情形、隐患排除、排除后的审查同意。"] },
   fun covered removed approved =>
     if covered = .established then
       if removed = .negated ∧ approved = .established then .undetermined
       else removed.and approved
     else .undetermined⟩

theorem unsafe_major (m s : FactStatus) :
    orders.expected .established m s = .established ↔
      m = .established ∧ s = .negated := by
  cases m <;> cases s <;> decide

theorem recovery_review (r a : FactStatus) :
    (resumption.expected .established r a = .established ↔
      r = .established ∧ a = .established) ∧
    resumption.expected .established .established a = a ∧
    resumption.expected .established .negated .established = .undetermined := by
  cases r <;> cases a <;> decide

/-- 对同一重大隐患，决定限依法作出的停产停业、停止施工或停止使用相关设施或设备决定。 -/
@[legal_model] structure Enforcement where
  competent : FactStatus
  lawfulOrder : FactStatus
  refused : FactStatus
  realRisk : FactStatus
  safe : FactStatus
  chiefApproval : FactStatus
  writtenToSupplier : FactStatus

/-- 第一项检查可否采取通知停电措施，第二项加查给有关供电单位的书面通知。 -/
@[legal_model] def power :
    LegalModel (Enforcement → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 70 "1"
        "负有安全生产监督管理职责的部门依法对存在重大事故隐患的生产经营单位作出停产停业、停止施工、停止使用相关设施或者设备的决定，生产经营单位应当依法执行，及时消除事故隐患。生产经营单位拒不执行，有发生生产安全事故的现实危险的，在保证安全的前提下，经本部门主要负责人批准，负有安全生产监督管理职责的部门可以采取通知有关单位停止供电、停止供应民用爆炸物品等措施，强制生产经营单位履行决定。通知应当采用书面形式，有关单位应当予以配合。"
     methods := [.literal]
     conclusion := "法定决定被拒不执行且有事故现实危险，还须保证安全并经本部门主要负责人批准。通知有关单位停止供电须用书面形式。"
     scopeNote := "仅查停电路径。主体或决定基础未确认时不据拒不执行作判断。未发书面通知不反推无权启动。"
     externalFacts := ["主管资格、重大隐患及法定决定、拒不执行、现实危险、安全保障、批准及书面通知。"] },
   fun e =>
     if e.competent = .established ∧ e.lawfulOrder = .established then
       let allowed := (e.refused.and e.realRisk).and (e.safe.and e.chiefApproval)
       (allowed, allowed.and e.writtenToSupplier)
     else (.undetermined, .undetermined)⟩

theorem power_iff (e : Enforcement) :
    (power.expected e).1 = .established ↔
      (e.competent = .established ∧ e.lawfulOrder = .established) ∧
      (e.refused = .established ∧ e.realRisk = .established) ∧
      e.safe = .established ∧ e.chiefApproval = .established := by
  by_cases h : e.competent = .established ∧ e.lawfulOrder = .established
  · simp [power, h, FactStatus.and_eq_established_iff]
  · simp [power, h]

/-- 只核给生产经营单位的提前量。some 为停电前已通知的完整小时数，
已证实未提前通知的提前量也记为零。none 表示提前量不明。 -/
@[legal_model] def advance :
    LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 70 "2"
        "负有安全生产监督管理职责的部门依照前款规定采取停止供电措施，除有危及生产安全的紧急情形外，应当提前二十四小时通知生产经营单位。生产经营单位依法履行行政决定、采取相应措施消除事故隐患的，负有安全生产监督管理职责的部门应当及时解除前款规定的措施。"
     methods := [.literal]
     conclusion := "危及生产安全的紧急情形免除本句提前量要求。通常须至少提前二十四小时通知生产经营单位。"
     scopeNote := "只核提前量是否满足或豁免，不推定现实危险就是紧急情形。"
     assumptions := ["按通知至停电的实际时长取完整小时，满二十四小时即达标。"]
     externalFacts := ["危及生产安全的紧急情形、通知生产经营单位的提前量。"] },
   fun urgent hours => urgent.or (match hours with
     | none => .undetermined
     | some n => .ofBool (decide (24 ≤ n)))⟩

theorem advance_iff (u : FactStatus) (n : Nat) :
    advance.expected u (some n) = .established ↔ u = .established ∨ 24 ≤ n := by
  by_cases h : 24 ≤ n <;> cases u <;> simp [advance, h] <;> decide

theorem notice_boundary (u : FactStatus) :
    advance.expected u (some 0) = u ∧ advance.expected u (some 23) = u ∧
    advance.expected u (some 24) = .established ∧
    advance.expected u (some 25) = .established ∧
    advance.expected u none = (if u = .established then .established else .undetermined) := by
  cases u <;> decide

@[legal_model] def cutoff :
    LegalModel (Enforcement → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := advance.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨power.reading.source, .relatedProvision, "前款决定、批准和书面通知条件仍须核验。"⟩]
     conclusion := "停电须兼具前款权限、向供电单位书面通知和本款对生产经营单位的提前量或例外。"
     scopeNote := "仅核本条所列停电条件。主体或决定未核定时不作整体判断。不判断解除措施。"
     externalFacts := ["同一停电行为的前款事实、紧急情形及提前量。"] },
   fun e u hours =>
     if e.competent = .established ∧ e.lawfulOrder = .established then
       (power.expected e).2.and (advance.expected u hours)
     else .undetermined⟩

theorem cutoff_iff (e : Enforcement) (u : FactStatus) (n : Nat) :
    cutoff.expected e u (some n) = .established ↔
      ((power.expected e).1 = .established ∧ e.writtenToSupplier = .established) ∧
      (u = .established ∨ 24 ≤ n) := by
  by_cases h : e.competent = .established ∧ e.lawfulOrder = .established
  · simp only [cutoff, power, ite_eq_left h, FactStatus.and_eq_established_iff, advance_iff]
  · simp only [cutoff, power, ite_eq_right h, reduceCtorEq, false_and]

theorem urgent_limit (e : Enforcement) (hours : Option Nat) :
    cutoff.expected e .established hours = (power.expected e).2 := by
  have ha : advance.expected .established hours = .established := by
    cases hours <;> rfl
  by_cases h : e.competent = .established ∧ e.lawfulOrder = .established
  · simp only [cutoff, ite_eq_left h, ha, FactStatus.and_established]
  · simp only [cutoff, power, ite_eq_right h]

theorem missing_lead (e : Enforcement) (u : FactStatus)
    (ready : (power.expected e).2 = .established) :
    cutoff.expected e u none = (if u = .established then .established else .undetermined) := by
  by_cases h : e.competent = .established ∧ e.lawfulOrder = .established
  · simp only [cutoff, ite_eq_left h, ready, FactStatus.established_and]
    cases u <;> decide
  · simp [power, h] at ready

theorem outside_order (e : Enforcement) (u : FactStatus) (hours : Option Nat)
    (h : ¬ (e.competent = .established ∧ e.lawfulOrder = .established)) :
    cutoff.expected e u hours = .undetermined := by
  simp [cutoff, h]

example : let e : Enforcement :=
            ⟨.established, .established, .established, .established,
             .established, .established, .established⟩
          cutoff.expected e .negated (some 23) = .negated ∧
          cutoff.expected e .negated (some 24) = .established ∧
          cutoff.expected e .negated none = .undetermined ∧
          cutoff.expected {e with writtenToSupplier := .negated} .established none = .negated ∧
          cutoff.expected {e with chiefApproval := .negated} .established none = .negated := by
  decide

-- 规则计算不读取条号，另以审查清单核对引文定位，防止绑定到相邻条款。
example :
    [internalReport.reading.source, escalation.reading.source, escape.reading.source,
     protection.reading.source, workerReport.reading.source, dispatch.reading.source,
     orders.reading.source, resumption.reading.source, power.reading.source,
     advance.reading.source, cutoff.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(46, "1"), (46, "2"), (55, "1"), (55, "2"), (59, "1"), (61, "1"),
     (65, "1.3"), (65, "1.3"), (70, "1"), (70, "2"), (70, "2")] := by rfl

end CnLaw.Semantics.WorkplaceSafety.HazardResponse

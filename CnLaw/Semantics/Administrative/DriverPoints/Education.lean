import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
《道路交通安全违法行为记分管理办法》公安部令第163号，2022-04-01施行。
https://www.gov.cn/gongbao/content/2022/content_5679697.htm
第25至27条。一次教育的达标事实与该路径的单位分值分列，后者不是入账记录。
-/
namespace CnLaw.Semantics.DriverPoints
open CnLaw CnLaw.Organization

@[legal_auxiliary "将可缺失的测量值与下限比较，缺测保留待核"]
private def reaches (value : Option Nat) (floor : Nat) : FactStatus :=
  match value with
  | none => .undetermined
  | some n => .ofBool (decide (floor ≤ n))

@[legal_auxiliary "三值下限比较的正向判据"]
private theorem reaches_iff (v : Option Nat) (k : Nat) :
    reaches v k = .established ↔ ∃ n, v = some n ∧ k ≤ n := by
  cases v <;> simp [reaches, FactStatus.ofBool] <;> split <;> simp_all

@[legal_model] def online :
    LegalModel (FactStatus → Option Nat → FactStatus → FactStatus × Nat) :=
  ⟨{ source := ⟨⟨.pending "mps-163" "道路交通安全违法行为记分管理办法", "2021-12-17", .ordinary 27, "1"⟩,
       "参加公安机关交通管理部门组织的道路交通安全法律、法规和相关知识网上学习三日内累计满三十分钟且考试合格的，一次扣减1分。"⟩
     methods := [.literal]
     conclusion := "网上学习在经核定的三日窗口内累计满三十分钟且考试合格，一次标准为1分。"
     scopeNote := "只评已划分的一次，不将超时自动拆次。"
     externalFacts := ["本人参加交管部门组织的该款活动、三日内累计分钟数及考试合格情况。"] },
   fun attended minutes exam =>
     (attended.and ((reaches minutes 30).and exam), 1)⟩

theorem online_iff (a e : FactStatus) (m : Option Nat) :
    (online.expected a m e).1 = .established ↔
      a = .established ∧ (∃ n, m = some n ∧ 30 ≤ n) ∧ e = .established := by
  simp [online, FactStatus.and_eq_established_iff, reaches_iff]

theorem online_unit (a e : FactStatus) (m : Option Nat) :
    (online.expected a m e).2 = 1 := rfl

@[legal_model] def onsite :
    LegalModel (FactStatus → Option Nat → FactStatus → FactStatus × Nat) :=
  ⟨{ source := ⟨⟨.pending "mps-163" "道路交通安全违法行为记分管理办法", "2021-12-17", .ordinary 27, "2"⟩,
       "参加公安机关交通管理部门组织的道路交通安全法律、法规和相关知识现场学习满一小时且考试合格的，一次扣减2分。"⟩
     methods := [.literal]
     conclusion := "现场学习满一小时且考试合格，一次标准为2分。"
     scopeNote := "只评已划分的一次，不将超时自动拆次。"
     externalFacts := ["本人参加交管部门组织的该款活动、该次分钟数及考试合格情况。"] },
   fun attended minutes exam =>
     (attended.and ((reaches minutes 60).and exam), 2)⟩

theorem onsite_iff (a e : FactStatus) (m : Option Nat) :
    (onsite.expected a m e).1 = .established ↔
      a = .established ∧ (∃ n, m = some n ∧ 60 ≤ n) ∧ e = .established := by
  simp [onsite, FactStatus.and_eq_established_iff, reaches_iff]

theorem onsite_unit (a e : FactStatus) (m : Option Nat) :
    (onsite.expected a m e).2 = 2 := rfl

@[legal_model] def service :
    LegalModel (FactStatus → Option Nat → FactStatus × Nat) :=
  ⟨{ source := ⟨⟨.pending "mps-163" "道路交通安全违法行为记分管理办法", "2021-12-17", .ordinary 27, "3"⟩,
       "参加公安机关交通管理部门组织的交通安全公益活动的，满一小时为一次，一次扣减1分。"⟩
     methods := [.literal]
     conclusion := "交通安全公益活动满一小时，一次标准为1分。"
     scopeNote := "只评已划分的一次，不将超时自动拆次。"
     externalFacts := ["本人参加交管部门组织的该款活动、该次分钟数。"] },
   fun attended minutes =>
     (attended.and (reaches minutes 60), 1)⟩

theorem service_iff (a : FactStatus) (m : Option Nat) :
    (service.expected a m).1 = .established ↔
      a = .established ∧ (∃ n, m = some n ∧ 60 ≤ n) := by
  simp [service, FactStatus.and_eq_established_iff, reaches_iff]

theorem service_unit (a : FactStatus) (m : Option Nat) :
    (service.expected a m).2 = 1 := rfl

/-- 第25条申请从已有记分扣减，与第26条申请参加教育分开。 -/
@[legal_model] def mayApply :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "mps-163" "道路交通安全违法行为记分管理办法", "2021-12-17", .ordinary 25, "1"⟩,
       "机动车驾驶人处理完交通违法行为记录后累积记分未满12分，参加公安机关交通管理部门组织的交通安全教育并达到规定要求的，可以申请在机动车驾驶人现有累积记分分值中扣减记分。在一个记分周期内累计最高扣减6分。"⟩
     methods := [.literal]
     conclusion := "按第25条文字，检查驾驶人处理完毕后是否未满十二分且教育达标。"
     scopeNote := "只评本条列出的申请条件。零记分也小于十二分，可扣上界为零。实际办理资格另核。"
     externalFacts := ["本人驾驶人身份、处理情况、处理后的分值和本人教育达标事实。"] },
   fun driver cleared points qualified =>
     driver.and (cleared.and ((reaches points 12).not.and qualified))⟩

theorem application_iff (d c q : FactStatus) (p : Option Nat) :
    mayApply.expected d c p q = .established ↔
      d = .established ∧ c = .established ∧ (∃ n, p = some n ∧ n < 12) ∧ q = .established := by
  have below (v : Option Nat) : (reaches v 12).not = .established ↔ ∃ n, v = some n ∧ n < 12 := by
    cases v with
    | none => simp [reaches, FactStatus.not]
    | some n => by_cases h : 12 ≤ n <;> simp [reaches, FactStatus.ofBool, FactStatus.not, h] <;> omega
  simp [mayApply, FactStatus.and_eq_established_iff, below]

@[legal_model] structure Screening where
  driver : FactStatus
  applied : FactStatus
  currentFullEducation : Option Nat
  previousFullEducation : Option Nat
  listedPenaltyLastThree : FactStatus
  licenceIssue : FactStatus
  vehicleIssue : FactStatus
  educationFraudLastThree : FactStatus

/-- 仅对已确认的驾驶人申请回答「应受理」；否定表示命中不予受理事由。 -/
@[legal_model] def acceptance : LegalModel (Screening → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "mps-163" "道路交通安全违法行为记分管理办法", "2021-12-17", .ordinary 26, "1"⟩,
       "机动车驾驶人申请接受交通安全教育扣减交通违法行为记分的，公安机关交通管理部门应当受理。但有以下情形之一的，不予受理："⟩
     supporting := [
       ⟨⟨⟨.pending "mps-163" "道路交通安全违法行为记分管理办法", "2021-12-17", .ordinary 26, "1.1"⟩,
       "（一）在本记分周期内或者上一个记分周期内，机动车驾驶人有二次以上参加满分教育记录的；"⟩, .relatedProvision, "满分教育次数。"⟩,
       ⟨⟨⟨.pending "mps-163" "道路交通安全违法行为记分管理办法", "2021-12-17", .ordinary 26, "1.2"⟩,
       "（二）在最近三个记分周期内，机动车驾驶人因造成交通事故后逃逸，或者饮酒后驾驶机动车，或者使用伪造、变造的机动车号牌、行驶证、驾驶证、校车标牌，或者使用其他机动车号牌、行驶证，或者买分卖分受到过处罚的；"⟩, .relatedProvision, "列明处罚。"⟩,
       ⟨⟨⟨.pending "mps-163" "道路交通安全违法行为记分管理办法", "2021-12-17", .ordinary 26, "1.3"⟩,
       "（三）机动车驾驶证在实习期内，或者机动车驾驶证逾期未审验，或者机动车驾驶证被扣留、暂扣期间的；"⟩, .relatedProvision, "驾驶证状态。"⟩,
       ⟨⟨⟨.pending "mps-163" "道路交通安全违法行为记分管理办法", "2021-12-17", .ordinary 26, "1.4"⟩,
       "（四）机动车驾驶人名下有安全技术检验超过有效期或者未按规定办理注销登记的机动车的；"⟩, .relatedProvision, "名下车辆状态。"⟩,
       ⟨⟨⟨.pending "mps-163" "道路交通安全违法行为记分管理办法", "2021-12-17", .ordinary 26, "1.5"⟩,
       "（五）在最近三个记分周期内，机动车驾驶人参加接受交通安全教育扣减交通违法行为记分或者机动车驾驶人满分教育、审验教育时，有弄虚作假、冒名顶替记录的。"⟩, .relatedProvision, "教育失信记录。"⟩]
     methods := [.literal]
     conclusion := "在申请范围内，任一排除事由成立即不予受理，全部排除才应受理。"
     scopeNote := "第一项按各周期分别判断；第二至五项按各项完整列举核实。"
     externalFacts := ["驾驶人申请、两期满分教育次数、近三周期列明处罚及教育失信记录、证件及名下车辆状态。"] },
   fun s =>
     if s.driver = .established ∧ s.applied = .established then
       ((reaches s.currentFullEducation 2).or ((reaches s.previousFullEducation 2).or
         (s.listedPenaltyLastThree.or (s.licenceIssue.or
           (s.vehicleIssue.or s.educationFraudLastThree))))).not
     else .undetermined⟩

@[legal_auxiliary "三值析取的任一肯定即成立"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem refusal_iff (s : Screening) :
    acceptance.expected s = .negated ↔
    (s.driver = .established ∧ s.applied = .established) ∧
    ((∃ n, s.currentFullEducation = some n ∧ 2 ≤ n) ∨
     (∃ n, s.previousFullEducation = some n ∧ 2 ≤ n) ∨
     s.listedPenaltyLastThree = .established ∨ s.licenceIssue = .established ∨
     s.vehicleIssue = .established ∨ s.educationFraudLastThree = .established) := by
  have neg (a : FactStatus) : a.not = .negated ↔ a = .established := by cases a <;> decide
  simp only [acceptance]
  split <;> simp_all [either, reaches_iff]

theorem acceptance_iff (s : Screening) :
    acceptance.expected s = .established ↔
    (s.driver = .established ∧ s.applied = .established) ∧
    (∃ n, s.currentFullEducation = some n ∧ n < 2) ∧
    (∃ n, s.previousFullEducation = some n ∧ n < 2) ∧
    s.listedPenaltyLastThree = .negated ∧ s.licenceIssue = .negated ∧
    s.vehicleIssue = .negated ∧ s.educationFraudLastThree = .negated := by
  have pos (a : FactStatus) : a.not = .established ↔ a = .negated := by cases a <;> decide
  have low (v : Option Nat) : reaches v 2 = .negated ↔ ∃ n, v = some n ∧ n < 2 := by
    cases v <;> simp [reaches, FactStatus.ofBool] <;> split <;> simp_all
  simp only [acceptance]
  split <;> simp_all [FactStatus.or_eq_negated_iff]

/-- 每条表示一个独立的已核实扣减结果。周期标识由外部核定，不用自然年替代。 -/
@[legal_model] structure Posting where
  driverId : Nat
  cycleId : Nat
  points : Nat

@[legal_model] def used : LegalModel (Nat → Nat → List Posting → Nat) :=
  ⟨{ source := ⟨⟨.pending "mps-163" "道路交通安全违法行为记分管理办法", "2021-12-17", .ordinary 25, "1"⟩,
       "机动车驾驶人处理完交通违法行为记录后累积记分未满12分，参加公安机关交通管理部门组织的交通安全教育并达到规定要求的，可以申请在机动车驾驶人现有累积记分分值中扣减记分。在一个记分周期内累计最高扣减6分。"⟩
     methods := [.literal]
     conclusion := "仅累计同人同周期已扣分数，跨教育方式共用上限。"
     scopeNote := "保留超限记录以供核查。"
     externalFacts := ["已核实、按实际扣减记录去重的完整清单，含驾驶人和周期标识。"] },
   fun d c rows => ((rows.filter fun r => r.driverId == d && r.cycleId == c).map Posting.points).sum⟩

theorem posting_step (d c : Nat) (r : Posting) (rs : List Posting) :
    used.expected d c (r :: rs) = used.expected d c rs +
      if r.driverId = d ∧ r.cycleId = c then r.points else 0 := by
  simp [used, List.filter_cons]
  split <;> simp_all [Nat.add_comm]

/-- 已核实的各次扣减必须逐次累加，不能按最后一笔重置。 -/
theorem combine (d c : Nat) (xs ys : List Posting) :
    used.expected d c (xs ++ ys) = used.expected d c xs + used.expected d c ys := by
  simp [used, List.filter_append, List.sum_append]

/-- 各批次仅列新增实扣。some [] 表示已查明无新增，none 表示资料不足，
包括不能确认两次申请是否对应同一笔扣减。按完整历史复核，不能把缺报当零。 -/
@[legal_model] def historyTotal :
    LegalModel (Nat → Nat → List (Option (List Posting)) → Option Nat) :=
  ⟨{ source := used.reading.source
     methods := [.literal]
     conclusion := "重复申请不按申请次数计分，各次新增实扣合并计算。"
     scopeNote := "历史欠缺时不确认总额；不判断重复申请能否受理。"
     externalFacts := ["各批次新增实扣、凭证对应关系、本人和周期标识。"] },
   fun d c batches => batches.foldr (fun batch total =>
     match batch with
     | none => none
     | some rs => total.map (used.expected d c rs + ·)) (some 0)⟩

theorem repeated_request (d c : Nat) (bs : List (Option (List Posting))) :
    historyTotal.expected d c (some [] :: bs) = historyTotal.expected d c bs := by
  change Option.map (0 + ·) (historyTotal.expected d c bs) = _
  cases historyTotal.expected d c bs <;> simp

theorem missing_batch_iff (d c : Nat) (bs : List (Option (List Posting))) :
    historyTotal.expected d c bs = none ↔ none ∈ bs := by
  induction bs with
  | nil => simp [historyTotal]
  | cons b bs ih =>
    cases b with
    | none => simp [historyTotal]
    | some rs =>
      change Option.map (used.expected d c rs + ·) (historyTotal.expected d c bs) = none ↔ _
      simp [ih]

theorem complete_history (d c : Nat) (bs : List (List Posting)) :
    historyTotal.expected d c (bs.map some) = some (used.expected d c bs.flatten) := by
  induction bs with
  | nil => rfl
  | cons rs bs ih =>
    change Option.map (used.expected d c rs + ·) (historyTotal.expected d c (bs.map some)) =
      some (used.expected d c (rs ++ bs.flatten))
    rw [ih, combine]
    rfl

example :
    historyTotal.expected 1 4 [some [⟨1, 4, 2⟩], some [], some [⟨1, 4, 2⟩]] = some 4 ∧
    historyTotal.expected 1 4 [some [⟨1, 4, 2⟩], none] = none := by decide

/-- 仅测算一次的数值上界。输入依次为现有分、同周期已扣、该次标准。
缺少任一数值则不输出估值，超限历史由 used 原样显示。 -/
@[legal_model] def ceiling : LegalModel (Option Nat → Option Nat → Option Nat → Option Nat) :=
  ⟨{ source := ⟨⟨.pending "mps-163" "道路交通安全违法行为记分管理办法", "2021-12-17", .ordinary 25, "1"⟩,
       "机动车驾驶人处理完交通违法行为记录后累积记分未满12分，参加公安机关交通管理部门组织的交通安全教育并达到规定要求的，可以申请在机动车驾驶人现有累积记分分值中扣减记分。在一个记分周期内累计最高扣减6分。"⟩
     supporting := [⟨online.reading.source, .relatedProvision, "网上一次标准。"⟩,
       ⟨onsite.reading.source, .relatedProvision, "现场一次标准。"⟩,
       ⟨service.reading.source, .relatedProvision, "公益一次标准。"⟩]
     methods := [.literal]
     conclusion := "一次上界同时受现有分值、周期余量及按次标准约束。"
     scopeNote := "不推定不足整次时部分扣减、拒绝受理或结转。"
     externalFacts := ["当前分值、同人同周期实扣总和、经核实的一次标准。"] },
   fun balance prior unit => do
     let b ← balance
     let p ← prior
     let u ← unit
     return min u (min b (6 - p))⟩

theorem missing_iff (b p u : Option Nat) :
    ceiling.expected b p u = none ↔ b = none ∨ p = none ∨ u = none := by
  cases b <;> cases p <;> cases u <;> simp [ceiling]

theorem within_iff (b p u x : Nat) (valid : p ≤ 6) :
    x ≤ (ceiling.expected (some b) (some p) (some u)).getD 0 ↔
    x ≤ u ∧ x ≤ b ∧ p + x ≤ 6 := by
  change x ≤ min u (min b (6 - p)) ↔ _
  omega

theorem exhausted (b p u : Nat) (h : 6 ≤ p) :
    ceiling.expected (some b) (some p) (some u) = some 0 := by
  change some (min u (min b (6 - p))) = some 0
  congr 1
  omega

/-- 第25条的分值门槛和可扣数量分开核算。零记分时，即使其余列明条件
均已核实、按次标准和既往实扣均已知，可扣上界仍是零。 -/
theorem zero_balance (prior unit : Nat) :
    mayApply.expected .established .established (some 0) .established = .established ∧
    ceiling.expected (some 0) (some prior) (some unit) = some 0 := by
  constructor
  · exact (application_iff _ _ _ _).mpr ⟨rfl, rfl, ⟨0, rfl, by decide⟩, rfl⟩
  · change some (min unit (min 0 (6 - prior))) = some 0
    congr 1
    omega

theorem full_unit_overruns (b p u : Nat) (cross : 6 < p + u) (positive : 0 < u) :
    (ceiling.expected (some b) (some p) (some u)).getD 0 < u := by
  change min u (min b (6 - p)) < u
  omega

/-- 对一笔已核实的实扣记录复算三个数值限制。若实扣未知，不由标准反推。
历史已超限时即使本笔为零也不能证明周期合规。 -/
@[legal_model] def numericCheck :
    LegalModel (Option Nat → Option Nat → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := ceiling.reading.source
     supporting := ceiling.reading.supporting
     methods := [.literal]
     conclusion := "实扣须同时不超按次标准、现有分值和周期累计上限。"
     scopeNote := "只在四项数字齐备时复核，不能由未超数值上界推定依法完成扣减。"
     externalFacts := ["同一驾驶人在本次前的余额、同周期已扣总数、本次标准及经核实的实扣数。"] },
   fun balance prior unit actual =>
     match balance, prior, unit, actual with
     | some b, some p, some u, some x => .ofBool (decide (x ≤ b ∧ p + x ≤ 6 ∧ x ≤ u))
     | _, _, _, _ => .undetermined⟩

theorem check_iff (b p u x : Nat) :
    numericCheck.expected (some b) (some p) (some u) (some x) = .established ↔
      p ≤ 6 ∧ x ≤ (ceiling.expected (some b) (some p) (some u)).getD 0 := by
  change FactStatus.ofBool (decide (x ≤ b ∧ p + x ≤ 6 ∧ x ≤ u)) = .established ↔
    p ≤ 6 ∧ x ≤ min u (min b (6 - p))
  simp [FactStatus.ofBool]
  split <;> simp_all <;> omega

theorem check_unknown (b p u x : Option Nat) :
    numericCheck.expected b p u x = .undetermined ↔
      b = none ∨ p = none ∨ u = none ∨ x = none := by
  cases b <;> cases p <;> cases u <;> cases x <;> simp [numericCheck, FactStatus.ofBool]
  split <;> simp_all

/-- 实扣未核时，历史合计和一次标准不能代替本次结果。 -/
theorem unconfirmed_not_posted (d c : Nat) (rs : List Posting) (b u : Option Nat) :
    numericCheck.expected b (some (used.expected d c rs)) u none = .undetermined := by
  simp [check_unknown]

/-- 已扣五分时，即使现场学习达标且有至少两分余额，全扣两分也超限。 -/
theorem onsite_crossing (d c b : Nat) (rs : List Posting) (m : Nat)
    (history : used.expected d c rs = 5) (duration : 60 ≤ m) (balance : 2 ≤ b) :
    let result := onsite.expected .established (some m) .established
    result.1 = .established ∧ result.2 ≤ b ∧
    ceiling.expected (some b) (some (used.expected d c rs)) (some result.2) = some 1 ∧
    numericCheck.expected (some b) (some (used.expected d c rs)) (some result.2)
      (some result.2) = .negated := by
  dsimp only
  rw [onsite_iff, onsite_unit, history]
  refine ⟨⟨rfl, ⟨m, rfl, duration⟩, rfl⟩, balance, ?_, ?_⟩
  · change some (min 2 (min b 1)) = some 1
    congr 1
    omega
  · simp [numericCheck, FactStatus.ofBool]

example : (online.expected .established (some 29) .established).1 = .negated ∧
    online.expected .established (some 30) .established = (.established, 1) ∧
    (online.expected .established (some 31) .negated).1 = .negated ∧
    (online.expected .established none .established).1 = .undetermined := by decide

example : (onsite.expected .established (some 59) .established).1 = .negated ∧
    onsite.expected .established (some 60) .established = (.established, 2) ∧
    (onsite.expected .established (some 61) .undetermined).1 = .undetermined ∧
    (service.expected .established (some 59)).1 = .negated ∧
    service.expected .established (some 60) = (.established, 1) ∧
    service.expected .established (some 120) = (.established, 1) := by decide

example : mayApply.expected .established .established (some 0) .established = .established ∧
    ceiling.expected (some 0) (some 5) (some 2) = some 0 ∧
    mayApply.expected .established .established (some 11) .established = .established ∧
    mayApply.expected .established .established (some 12) .established = .negated ∧
    mayApply.expected .undetermined .established (some 11) .established = .undetermined ∧
    mayApply.expected .established .negated (some 11) .established = .negated := by decide

example :
    let s : Screening := ⟨.established, .established, some 1, some 1,
      .negated, .negated, .negated, .negated⟩
    acceptance.expected s = .established ∧
    acceptance.expected { s with previousFullEducation := some 2 } = .negated ∧
    acceptance.expected { s with vehicleIssue := .undetermined } = .undetermined ∧
    acceptance.expected { s with currentFullEducation := none, licenceIssue := .established } =
      .negated ∧ acceptance.expected { s with driver := .negated } = .undetermined := by decide

example : used.expected 7 3 [⟨7, 3, 2⟩, ⟨7, 3, 2⟩, ⟨7, 3, 1⟩, ⟨8, 3, 1⟩, ⟨7, 2, 1⟩] = 5 ∧
    numericCheck.expected (some 3) (some 5) (some 1) (some 1) = .established ∧
    numericCheck.expected (some 3) (some 6) (some 1) (some 1) = .negated ∧
    numericCheck.expected (some 3) (some 7) (some 1) (some 0) = .negated ∧
    numericCheck.expected (some 0) (some 0) (some 1) (some 1) = .negated ∧
    numericCheck.expected (some 5) (some 0) (some 1) (some 2) = .negated := by decide

@[legal_auxiliary "已确知至少一项不成立才否定三值合取"]
private theorem either_false (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "缺少读数不能推出读数低于门槛"]
private theorem below_iff (v : Option Nat) (k : Nat) :
    reaches v k = .negated ↔ ∃ n, v = some n ∧ n < k := by
  cases v with
  | none => simp [reaches]
  | some n => by_cases h : k ≤ n <;> simp [reaches, FactStatus.ofBool, h] <;> omega

theorem online_negated_iff (a e : FactStatus) (m : Option Nat) :
    (online.expected a m e).1 = .negated ↔
      a = .negated ∨ (∃ n, m = some n ∧ n < 30) ∨ e = .negated := by
  simp [online, either_false, below_iff]

theorem onsite_negated_iff (a e : FactStatus) (m : Option Nat) :
    (onsite.expected a m e).1 = .negated ↔
      a = .negated ∨ (∃ n, m = some n ∧ n < 60) ∨ e = .negated := by
  simp [onsite, either_false, below_iff]

theorem service_negated_iff (a : FactStatus) (m : Option Nat) :
    (service.expected a m).1 = .negated ↔
      a = .negated ∨ (∃ n, m = some n ∧ n < 60) := by
  simp [service, either_false, below_iff]

theorem application_negated_iff (d c q : FactStatus) (p : Option Nat) :
    mayApply.expected d c p q = .negated ↔
      d = .negated ∨ c = .negated ∨ (∃ n, p = some n ∧ 12 ≤ n) ∨ q = .negated := by
  have neg (a : FactStatus) : a.not = .negated ↔ a = .established := by cases a <;> decide
  simp [mayApply, either_false, neg, reaches_iff]

example : online.expected .established (some 30) .undetermined = (.undetermined, 1) ∧
    online.expected .established (some 30) .negated = (.negated, 1) ∧
    online.expected .established (some 29) .undetermined = (.negated, 1) ∧
    onsite.expected .established none .established = (.undetermined, 2) ∧
    service.expected .undetermined (some 59) = (.negated, 1) ∧
    mayApply.expected .undetermined .established (some 12) .undetermined = .negated ∧
    mayApply.expected .established .established none .established = .undetermined := by decide

end CnLaw.Semantics.DriverPoints

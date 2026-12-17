import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国仲裁法》协议存在、涉外仲裁与裁决审查
2025-09-12 修订，2026-03-01 施行。第27条区分书面约定与视为存在，
第72条算撤销申请的自然月末日，第81至84条查仲裁地、特别选择与司法审查。
同一纠纷、同一裁决，各事实由相应程序核定。未核实或证据冲突记未定。
-/

namespace CnLaw.Semantics.Arbitration.ForeignReview
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值析取的成立条件"]
private theorem either_pos (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 合同条款及其他书面协议分别查证，后者不以争议已经发生为必要。 -/
@[legal_model] def written : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_004", "2026-03-01", 27, "1"⟩,
       "仲裁协议包括合同中订立的仲裁条款和以其他书面方式在纠纷发生前或者纠纷发生后达成的请求仲裁的协议。"⟩
     methods := [.literal]
     conclusion := "合同仲裁条款、争议前或争议后达成的其他书面仲裁协议，任一即可满足形式。"
     scopeNote := "只核书面路径，不推定协议有效。"
     externalFacts := ["合同中的仲裁条款、纠纷前和纠纷后其他书面请求仲裁的合意。"] },
   fun clause before after => clause.or (before.or after)⟩

/-- 不予否认按整个开庭前期间核实，尚不能查清是否否认时输入未定。 -/
@[legal_model] def deemed :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := written.reading.source.atPosition 27 "3" "一方当事人在申请仲裁时主张有仲裁协议，另一方当事人在首次开庭前不予否认的，经仲裁庭提示并记录，视为当事人之间存在仲裁协议。"
     methods := [.literal]
     conclusion := "申请时主张、首次开庭前不予否认、仲裁庭提示和记录均不可少。"
     scopeNote := "仅判断视为存在的根据，不替代书面约定的证明。"
     externalFacts := ["申请时的主张、开庭前不予否认、仲裁庭提示及记录。"] },
   fun asserted unopposed prompted recorded =>
     (asserted.and unopposed).and (prompted.and recorded)⟩

theorem deemed_iff (a u p r : FactStatus) :
    deemed.expected a u p r = .established ↔
      (a = .established ∧ u = .established) ∧ (p = .established ∧ r = .established) := by
  simp only [deemed, FactStatus.and_eq_established_iff]

/-- 即使没有查到书面路径，也能单独检验第三款。 -/
theorem distinct_bases (c b a : FactStatus) :
    (written.expected c b a = .established ↔
      c = .established ∨ b = .established ∨ a = .established) ∧
    deemed.expected .established .established .established .undetermined = .undetermined ∧
    deemed.expected .established .established .negated .established = .negated := by
  exact ⟨by simp only [written, either_pos], rfl, rfl⟩

/-- 收到裁决书后推三个公历月，目标月没有对应日时取月末。 -/
@[legal_model] def applicationEnd : LegalModel (Option Ymd → Option Ymd) :=
  ⟨{ source := written.reading.source.atPosition 72 "1" "当事人申请撤销裁决的，应当自收到裁决书之日起三个月内提出。"
     methods := [.literal]
     conclusion := "收到裁决书触发三个月申请期，以对应日为原始末日。"
     assumptions := ["始日不计，无对应日取月末。"]
     scopeNote := "不计节假日顺延、在途或其他期限调整，不判断收件当天申请的效力。"
     externalFacts := ["当事人实际收到裁决书的日期。"] },
   fun receipt => receipt.bind (fun d => d.addMonthsClamped? 3)⟩

theorem missing_end (r : Option Ymd) :
    applicationEnd.expected r = none ↔ r = none ∨ ∃ d, r = some d ∧ d.valid = false := by
  cases r with
  | none => simp [applicationEnd]
  | some d => cases h : d.valid <;> simp [applicationEnd, Ymd.addMonthsClamped?, h]

/-- 比较原始末日。倒序或同日不从期间规则推断可否受理。 -/
@[legal_model] def withinPeriod : LegalModel (Option Ymd → Option Ymd → FactStatus) :=
  ⟨{ source := applicationEnd.reading.source
     methods := [.literal]
     conclusion := "在三个月内包括原始末日。"
     scopeNote := "只比较收件次日起至未经调整的末日。"
     externalFacts := ["收件日和提出申请日。"] },
   fun receipt filed =>
     match receipt, filed, applicationEnd.expected receipt with
     | some r, some f, some d =>
       if f.valid && decide (r.toOrdinal < f.toOrdinal) then
         .ofBool (decide (f.toOrdinal ≤ d.toOrdinal))
       else .undetermined
     | _, _, _ => .undetermined⟩

theorem period_unknown (r f : Option Ymd)
    (h : applicationEnd.expected r = none ∨ f = none ∨ ∃ a, f = some a ∧ a.valid = false) :
    withinPeriod.expected r f = .undetermined := by
  cases r <;> cases f <;> simp only [withinPeriod] <;> try rfl
  rename_i d a
  simp at h
  rcases h with h | h
  · rw [h]
  · cases applicationEnd.expected (some d) <;> simp [h]

theorem period_order (r f : Ymd) (h : f.toOrdinal ≤ r.toOrdinal) :
    withinPeriod.expected (some r) (some f) = .undetermined := by
  cases he : applicationEnd.expected (some r) <;> simp [withinPeriod, he, Nat.not_lt.mpr h]

theorem period_edges (r d f : Ymd) (hd : applicationEnd.expected (some r) = some d)
    (hf : f.valid = true) (later : r.toOrdinal < f.toOrdinal) :
    (f.toOrdinal + 1 = d.toOrdinal → withinPeriod.expected (some r) (some f) = .established) ∧
    withinPeriod.expected (some r) (some d) = .established ∧
    (f.toOrdinal = d.toOrdinal + 1 → withinPeriod.expected (some r) (some f) = .negated) := by
  have he : r.addMonthsClamped? 3 = some d := hd
  have hv := (addMonthsClamped?_valid he).2
  have hl := addMonthsClamped?_strict_gt (by decide) he
  simp only [withinPeriod, hd, hv, hf, later, hl, decide_true, Bool.and_self, ↓reduceIte]
  constructor
  · intro h
    simp [show f.toOrdinal ≤ d.toOrdinal by omega, FactStatus.ofBool]
  · constructor
    · simp [FactStatus.ofBool]
    · intro h
      simp [show ¬ f.toOrdinal ≤ d.toOrdinal by omega, FactStatus.ofBool]

/-- 两个方向均可能偏离固定日数。 -/
example : applicationEnd.expected (some ⟨2026, 11, 30⟩) = some ⟨2027, 2, 28⟩ ∧
    applicationEnd.expected (some ⟨2026, 5, 1⟩) = some ⟨2026, 8, 1⟩ ∧
    applicationEnd.expected (some ⟨2027, 2, 1⟩) = some ⟨2027, 5, 1⟩ ∧
    applicationEnd.expected (some ⟨2026, 2, 29⟩) = none := by decide

/-- 两个输出分别表示应依约定规则查找、应由仲裁庭确定。 -/
@[legal_model] def seatFallback : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := written.reading.source.atPosition 81 "2" "当事人对仲裁地没有约定或者约定不明确的，根据当事人约定的仲裁规则确定仲裁地；仲裁规则没有规定的，由仲裁庭根据案件情况，按照便利争议解决的原则确定仲裁地。"
     methods := [.literal]
     conclusion := "缺少明确约定时先查约定规则，规则无规定才由仲裁庭依案情和便利原则确定。"
     scopeNote := "仅查涉外仲裁的确定顺序，不推断具体地点。"
     externalFacts := ["无约定或约定不明确、约定规则有无仲裁地规定。"] },
   fun deficient provided => (deficient, deficient.and provided.not)⟩

theorem tribunal_last (d p : FactStatus) :
    (seatFallback.expected d p).2 = .established ↔ d = .established ∧ p = .negated := by
  cases d <;> cases p <;> decide

theorem seat_priority (p : FactStatus) :
    seatFallback.expected .negated p = (.negated, .negated) ∧
    seatFallback.expected .established .undetermined = (.established, .undetermined) := by
  cases p <;> decide

/-- 每方企业分别核对设立登记地。“其他区域”须有国家规定。 -/
@[legal_model, legal_non_action] inductive Zone where
  | pilot | hainan | otherDesignated
  deriving DecidableEq

@[legal_model] def zones : LegalModel (List Zone) :=
  ⟨{ source := written.reading.source.atPosition 82 "1"
       "经国务院批准设立的自由贸易试验区、海南自由贸易港以及国家规定的其他区域"
     methods := [.literal]
     conclusion := "列明两类区域及须有国家规定的其他区域。"
     scopeNote := "不由地址名称推断批准或登记事实。" },
   [.pilot, .hainan, .otherDesignated]⟩

@[legal_model] def zoneTerms : LegalModel.EnumerationMapping zones where
  entries := [("经国务院批准设立的自由贸易试验区", [.pilot]), ("海南自由贸易港", [.hainan]),
              ("国家规定的其他区域", [.otherDesignated])]

/-- 对给定一方，逐区输入该方是否为在该类区域内设立登记的企业。 -/
@[legal_model] def registeredEnterprise (e : Zone → FactStatus) : FactStatus :=
  zones.expected.foldr (fun z rest => (e z).or rest) .negated

/-- 两项输出依次查第82条机构选择、特别组庭路径的条件。 -/
@[legal_model] structure Choice where
  foreignElement : FactStatus
  maritime : FactStatus
  first : Zone → FactStatus
  second : Zone → FactStatus
  clause : FactStatus
  preDispute : FactStatus
  postDispute : FactStatus
  chinaSeat : FactStatus
  qualifiedPanel : FactStatus
  followsAgreedRules : FactStatus

@[legal_model] def options : LegalModel (Choice → FactStatus × FactStatus) :=
  ⟨{ source := written.reading.source.atPosition 82 "1"
       "涉外海事纠纷或者在经国务院批准设立的自由贸易试验区、海南自由贸易港以及国家规定的其他区域内设立登记的企业之间发生的涉外纠纷，当事人书面约定仲裁的，可以选择由仲裁机构进行；也可以选择以中华人民共和国为仲裁地，由符合本法规定条件的人员组成仲裁庭按照约定的仲裁规则进行"
     methods := [.literal, .systematic]
     supporting := [⟨written.reading.source, .relatedProvision, "单独核对书面约定。"⟩]
     conclusion := "涉外海事不要求企业登记。另一支须双方均为符合区域条件的企业。特别路径另查中国仲裁地、人员资格与依约定规则进行。"
     scopeNote := "限双方争议，逐方查区域，不从本条推断其他机构仲裁途径被禁止。"
     externalFacts := ["涉外性、海事性质、双方登记、书面仲裁约定、仲裁地、组庭资格与约定规则的遵循。"] },
   fun c =>
     let businesses := (registeredEnterprise c.first).and (registeredEnterprise c.second)
     let common := (c.foreignElement.and (c.maritime.or businesses)).and
       (written.expected c.clause c.preDispute c.postDispute)
     (common, common.and (c.chinaSeat.and (c.qualifiedPanel.and c.followsAgreedRules)))⟩

theorem enterprise_iff (e : Zone → FactStatus) :
    registeredEnterprise e = .established ↔
      e .pilot = .established ∨ e .hainan = .established ∨ e .otherDesignated = .established := by
  simp [registeredEnterprise, zones, either_pos]

theorem special_iff (c : Choice) :
    (options.expected c).2 = .established ↔
      ((c.foreignElement = .established ∧ (c.maritime = .established ∨
        registeredEnterprise c.first = .established ∧ registeredEnterprise c.second = .established)) ∧
        written.expected c.clause c.preDispute c.postDispute = .established) ∧
      c.chinaSeat = .established ∧ c.qualifiedPanel = .established ∧
        c.followsAgreedRules = .established := by
  simp only [options, FactStatus.and_eq_established_iff, either_pos]

/-- 不予否认并经提示记录，仍不能由此补足第82条的书面证据。 -/
theorem deemed_without_writing (c : Choice) :
    deemed.expected .established .established .established .established = .established ∧
    options.expected { c with
      clause := .negated
      preDispute := .negated
      postDispute := .negated } = (.negated, .negated) := by
  have h (a : FactStatus) : a.and .negated = .negated := by cases a <;> rfl
  simp only [options, show written.expected .negated .negated .negated = .negated from rfl, h]
  exact ⟨rfl, rfl⟩

-- 一方不属区域企业。改为涉外海事后，登记地不再阻断特别选择。
example :
    let c : Choice := ⟨.established, .negated, fun _ => .negated, fun _ => .undetermined,
      .established, .undetermined, .undetermined, .established, .established, .established⟩
    options.expected c = (.negated, .negated) ∧
    options.expected { c with maritime := .established } = (.established, .established) ∧
    options.expected { c with maritime := .established, chinaSeat := .negated } =
      (.established, .negated) := by decide

@[legal_model, legal_non_action] inductive Particular where
  | names | seat | composition | rules
  deriving DecidableEq

@[legal_model] def particulars : LegalModel (List Particular) :=
  ⟨{ source := written.reading.source.atPosition 82 "1" "当事人名称、仲裁地、仲裁庭的组成情况、仲裁规则"
     methods := [.literal]
     conclusion := "四项材料均须备案。"
     scopeNote := "仅限本款特别组庭的备案。" },
   [.names, .seat, .composition, .rules]⟩

@[legal_model] def filingTerms : LegalModel.EnumerationMapping particulars where
  entries := [("当事人名称", [.names]), ("仲裁地", [.seat]),
              ("仲裁庭的组成情况", [.composition]), ("仲裁规则", [.rules])]

/-- 已确认按本款组成的仲裁庭。工作日历由外部提供，非工作日不计数。 -/
@[legal_model] def filingEnd : LegalModel (Ymd → DaySchedule → TimeOutcome Ymd) :=
  ⟨{ source := written.reading.source.atPosition 82 "1"
       "该仲裁庭应当在组庭后三个工作日内将当事人名称、仲裁地、仲裁庭的组成情况、仲裁规则向仲裁协会备案。"
     methods := [.literal]
     conclusion := "从组庭次日起找第三个工作日。"
     scopeNote := "仅计算备案期限，不判断备案瑕疵后果。"
     externalFacts := ["组庭日及含调休的工作日历。"] },
   fun start cal => computePeriodEnd start (.workingDays 3) .excludeStartDay .noRollover cal⟩

@[legal_model] def filing : LegalModel
    (Ymd → DaySchedule → Ymd → FactStatus → (Particular → FactStatus) → FactStatus) :=
  ⟨{ source := filingEnd.reading.source
     methods := [.literal]
     conclusion := "组庭后至第三个工作日末，向仲裁协会备案且四项齐备。"
     scopeNote := "对本款仲裁庭的一次备案查验，日期倒序或同日待核。"
     externalFacts := ["组庭日、日历、备案日、接收方是否仲裁协会、各项是否提交。"] },
   fun start cal day association sent =>
     match filingEnd.expected start cal with
     | .unknown _ => .undetermined
     | .determined d =>
       if day.valid && decide (start.toOrdinal < day.toOrdinal) then
         (FactStatus.ofBool (decide (day.toOrdinal ≤ d.toOrdinal))).and
           (association.and (FactStatus.all (particulars.expected.map sent)))
       else .undetermined⟩

theorem filing_iff (s d f : Ymd) (cal : DaySchedule) (a : FactStatus) (p : Particular → FactStatus)
    (h : filingEnd.expected s cal = .determined d) :
    filing.expected s cal f a p = .established ↔
      (f.valid = true ∧ s.toOrdinal < f.toOrdinal) ∧ f.toOrdinal ≤ d.toOrdinal ∧
      a = .established ∧ p .names = .established ∧ p .seat = .established ∧
      p .composition = .established ∧ p .rules = .established := by
  simp only [filing, h, Bool.and_eq_true, decide_eq_true_eq, particulars, List.map,
    FactStatus.all]
  split
  · rename_i ht
    by_cases le : f.toOrdinal ≤ d.toOrdinal <;> simp [ht, le, FactStatus.ofBool, FactStatus.and_eq_established_iff]
  · rename_i ht
    simp [ht]

theorem filing_unknown (s f : Ymd) (cal : DaySchedule) (a : FactStatus) (p : Particular → FactStatus)
    (r : TimeUnknownReason) (h : filingEnd.expected s cal = .unknown r) :
    filing.expected s cal f a p = .undetermined := by simp only [filing, h]

/-- 其余条件齐备时，末日前一日、当日和次日按日序号比较。 -/
theorem filing_edges (s d f : Ymd) (cal : DaySchedule)
    (h : filingEnd.expected s cal = .determined d)
    (hf : f.valid = true) (later : s.toOrdinal < f.toOrdinal) :
    let result := filing.expected s cal f .established (fun _ => .established)
    ((f.toOrdinal + 1 = d.toOrdinal ∨ f.toOrdinal = d.toOrdinal) → result = .established) ∧
    (f.toOrdinal = d.toOrdinal + 1 → result = .negated) := by
  constructor
  · intro edge
    exact (filing_iff _ _ _ _ _ _ h).mpr
      ⟨⟨hf, later⟩, by omega, rfl, rfl, rfl, rfl, rfl⟩
  · intro edge
    have late : ¬ f.toOrdinal ≤ d.toOrdinal := by omega
    simp [filing, h, hf, later, late, FactStatus.ofBool]
    rfl

example :
    let s : Ymd := ⟨2026, 3, 5⟩
    let cal : DaySchedule := fun d => if d.day = 7 ∨ d.day = 8 then .statutoryHoliday else .workday
    filingEnd.expected s cal = .determined ⟨2026, 3, 10⟩ := by decide

/-- 对同一涉外裁决逐项记录。每格均指相应主体就该具体事由举证证明且
法院合议庭就同一事由核实，不允许拿甲项举证和乙项核实拼接。 -/
@[legal_model] structure Findings where
  noAgreement : FactStatus
  noAppointmentNotice : FactStatus
  noProcedureNotice : FactStatus
  unableToPresent : FactStatus
  otherCauseNotAttributable : FactStatus
  compositionAgainstRules : FactStatus
  procedureAgainstRules : FactStatus
  beyondAgreement : FactStatus
  institutionLacksPower : FactStatus

@[legal_model] def grounds : LegalModel (Findings → FactStatus) :=
  ⟨{ source := written.reading.source.atPosition 83 "1" "当事人提出证据证明涉外仲裁裁决有下列情形之一的，经人民法院组成合议庭审查核实，裁定撤销："
     methods := [.literal]
     supporting := [⟨written.reading.source.atPosition 83 "1.1" "（一）没有仲裁协议；", .relatedProvision, "无协议。"⟩,
       ⟨written.reading.source.atPosition 83 "1.2" "（二）被申请人没有得到指定仲裁员或者进行仲裁程序的通知，或者由于其他不属于被申请人负责的原因未能陈述意见；", .relatedProvision, "通知欠缺或其他不可归责原因致无法陈述。"⟩,
       ⟨written.reading.source.atPosition 83 "1.3" "（三）仲裁庭的组成或者仲裁的程序与仲裁规则不符；", .relatedProvision, "组成或程序不符规则。"⟩,
       ⟨written.reading.source.atPosition 83 "1.4" "（四）裁决的事项不属于仲裁协议的范围或者仲裁机构无权仲裁。", .relatedProvision, "范围或权限欠缺。"⟩]
     conclusion := "任一项足够。第二项的其他原因分支须证明无法陈述及其不可归责原因。"
     scopeNote := "仅涉外裁决，通知与陈述均针对被申请人。"
     externalFacts := ["逐事由核对同一程序中的举证和合议庭审查。"] },
   fun g => g.noAgreement.or
     ((g.noAppointmentNotice.or (g.noProcedureNotice.or
       (g.unableToPresent.and g.otherCauseNotAttributable))).or
     ((g.compositionAgainstRules.or g.procedureAgainstRules).or
      (g.beyondAgreement.or g.institutionLacksPower)))⟩

theorem grounds_iff (g : Findings) :
    grounds.expected g = .established ↔
      g.noAgreement = .established ∨
      (g.noAppointmentNotice = .established ∨ g.noProcedureNotice = .established ∨
        g.unableToPresent = .established ∧ g.otherCauseNotAttributable = .established) ∨
      (g.compositionAgainstRules = .established ∨ g.procedureAgainstRules = .established) ∨
      g.beyondAgreement = .established ∨ g.institutionLacksPower = .established := by
  simp only [grounds, either_pos, FactStatus.and_eq_established_iff]

/-- 未核主体不能据其举证作否定结论。公共利益另由法院认定。 -/
@[legal_model] def relief (proper : FactStatus) (g : Findings) (publicInterest : FactStatus) :
    FactStatus :=
  publicInterest.or (if proper = .established then grounds.expected g else .undetermined)

@[legal_model] def annul : LegalModel (FactStatus → Findings → FactStatus → FactStatus) :=
  ⟨{ source := written.reading.source.atPosition 83 "2" "人民法院认定该裁决违背公共利益的，应当裁定撤销。"
     methods := [.systematic]
     supporting := [⟨grounds.reading.source, .relatedProvision, "当事人举证路径。"⟩]
     conclusion := "当事人的举证路径与裁决本身违背公共利益各自足以触发撤销。"
     scopeNote := "只查涉外裁决撤销根据，不决定程序是否受理。"
     externalFacts := ["举证人是否当事人、逐项核实情况、法院认定裁决违背公共利益与否。"] },
   relief⟩

@[legal_model] def refuse : LegalModel (FactStatus → Findings → FactStatus → FactStatus) :=
  ⟨{ source := written.reading.source.atPosition 84 "1" "被申请人提出证据证明涉外仲裁裁决有本法第八十三条第一款规定的情形之一的，经人民法院组成合议庭审查核实，裁定不予执行。"
     methods := [.systematic]
     supporting := [⟨grounds.reading.source, .relatedProvision, "转引四项事由。"⟩,
       ⟨written.reading.source.atPosition 84 "2" "人民法院认定执行该裁决违背公共利益的，应当裁定不予执行。",
        .relatedProvision, "另查执行行为与公共利益。"⟩]
     conclusion := "由被申请人举证，或法院认定执行该裁决违背公共利益，触发不予执行。"
     scopeNote := "限涉外裁决，不从缺乏本条根据推断必须执行。"
     externalFacts := ["举证人是否被申请人、本程序逐项核实情况、法院对执行的公共利益判断。"] },
   fun respondent g enforcementHarm => relief respondent g enforcementHarm⟩

theorem annul_iff (party harm : FactStatus) (g : Findings) :
    annul.expected party g harm = .established ↔
      harm = .established ∨ party = .established ∧ grounds.expected g = .established := by
  cases party <;> simp [annul, relief, either_pos]

theorem refusal_iff (respondent harm : FactStatus) (g : Findings) :
    refuse.expected respondent g harm = .established ↔
      harm = .established ∨ respondent = .established ∧ grounds.expected g = .established := by
  cases respondent <;> simp [refuse, relief, either_pos]

/-- 同一欠缺通知事实，更换举证身份不能把撤销结论直接搬到执行程序。 -/
theorem different_roles (g : Findings) :
    let x := { g with noProcedureNotice := .established }
    annul.expected .established x .negated = .established ∧
    refuse.expected .negated x .negated = .undetermined ∧
    refuse.expected .negated x .established = .established := by
  exact ⟨(annul_iff _ _ _).mpr (.inr ⟨rfl, (grounds_iff _).mpr (.inr (.inl (.inr (.inl rfl))))⟩),
    rfl, rfl⟩

-- 计算结果相同也可能误引相邻条款。逐项固定主引用和转引的条款位置。
example :
    let loc := fun s : LawSource.SourceText => (s.provision.article, s.provision.paragraph)
    [written.reading.source, deemed.reading.source, applicationEnd.reading.source,
     seatFallback.reading.source, zones.reading.source, options.reading.source,
     particulars.reading.source, filingEnd.reading.source, grounds.reading.source,
     annul.reading.source, refuse.reading.source].map loc =
      [(27,"1"), (27,"3"), (72,"1"), (81,"2"), (82,"1"), (82,"1"),
       (82,"1"), (82,"1"), (83,"1"), (83,"2"), (84,"1")] ∧
    grounds.reading.supporting.map (fun s => loc s.source) =
      [(83,"1.1"), (83,"1.2"), (83,"1.3"), (83,"1.4")] ∧
    refuse.reading.supporting.map (fun s => loc s.source) = [(83,"1"), (84,"2")] := by decide

end CnLaw.Semantics.Arbitration.ForeignReview

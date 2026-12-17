import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Procedural.CivilProcedure.CivilAppearance

/-!
# 《中华人民共和国民事诉讼法》国内一审普通程序的管辖与期限
2023年修正，2024-01-01施行。https://ipc.court.gov.cn/zh-cn/news/view-6231.html
第35、130条核同一受诉法院。第103、104条区分诉中与诉前申请。
第126、128、130、152条分别核立案、答辩、异议和审限。
每次只查法定主体在相应阶段的单项条件。否定只排除该依据，不决定案件最终处理。
-/

namespace CnLaw.Semantics.CivilProcedure.OrdinaryTrial
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值析取成立的逻辑消去规则"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的逻辑消去规则"]
private theorem negative (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 依次为被告住所、履行、签订、原告住所和标的物所在地点。 -/
@[legal_model, legal_non_action] inductive Place where
  | defendant | performance | signing | plaintiff | subjectMatter
  deriving DecidableEq, Repr

@[legal_model] def places : LegalModel (List Place) :=
  ⟨{ source := ⟨⟨.registered "cn_09_003", "2024-01-01", 35, "1"⟩,
       "被告住所地、合同履行地、合同签订地、原告住所地、标的物所在地"⟩
     methods := [.literal]
     conclusion := "列出五种示例地点，等字后的实际联系标准另核。"
     scopeNote := "仅作明列地点索引，不封闭可选地点。" },
   [.defendant, .performance, .signing, .plaintiff, .subjectMatter]⟩

@[legal_model] def placeTerms : LegalModel.EnumerationMapping places :=
  { entries := [("被告住所地", [.defendant]), ("合同履行地", [.performance]),
                ("合同签订地", [.signing]), ("原告住所地", [.plaintiff]),
                ("标的物所在地", [.subjectMatter])] }

/-- 两项均为正向合规事实。即使没有适用的专属管辖规定，也须核实后才填符合。 -/
@[legal_model] structure Limits where
  levelOK : FactStatus
  exclusiveOK : FactStatus

@[legal_model] def agreement : LegalModel
    (Limits → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_003", "2024-01-01", 35, "1"⟩,
       "合同或者其他财产权益纠纷的当事人可以书面协议选择被告住所地、合同履行地、合同签订地、原告住所地、标的物所在地等与争议有实际联系的地点的人民法院管辖，但不得违反本法对级别管辖和专属管辖的规定。"⟩
     methods := [.literal]
     conclusion := "合同或其他财产权益纠纷须有当事人书面选择和实际联系，两项管辖限制均须满足。"
     scopeNote := "仅检验本条要件。列举之外也可核实联系，不推定格式条款有效。"
     externalFacts := ["纠纷性质、书面协议选择该院、地点与争议的实际联系及两项管辖合规性。"] },
   fun l contract property written connected =>
     ((contract.or property).and (written.and connected)).and (l.levelOK.and l.exclusiveOK)⟩

theorem agreement_iff (l : Limits) (c p w x : FactStatus) :
    agreement.expected l c p w x = .established ↔
      ((c = .established ∨ p = .established) ∧ w = .established ∧ x = .established) ∧
      l.levelOK = .established ∧ l.exclusiveOK = .established := by
  simp only [agreement, FactStatus.and_eq_established_iff, either]

/-- 以第85条的开始时、日不计为起点。输入为外部已核算的计入单位数，
已处理适用的顺延、在途和交邮规则。缺记录或时间倒置均传 none。 -/
@[legal_model] def withinLimit (limit : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => if n ≤ limit then .established else .negated

@[legal_source] def counting : LawSource.SourceText where
  provision := ⟨.registered "cn_09_003", "2024-01-01", 85, "2"⟩
  quotation := "期间以时、日、月、年计算。期间开始的时和日，不计算在期间内。"

/-- 输出依次为本款48小时义务触发、该义务适用且裁定按时、立即开始执行义务触发。
仅核已接受申请的裁定，裁定结果独立于用时。 -/
@[legal_model] def pendingCase :
    LegalModel (FactStatus → Option Nat → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_003", "2024-01-01", 103, "3"⟩,
       "人民法院接受申请后，对情况紧急的，必须在四十八小时内作出裁定；裁定采取保全措施的，应当立即开始执行。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨counting, .relatedProvision, "从接受申请后计时。"⟩]
     conclusion := "紧急限定裁定时限，立即开始执行取决于裁定采取措施。"
     scopeNote := "诉中依申请保全，不推断非紧急申请的其他期限。"
     externalFacts := ["紧急性、从接受到裁定的计入小时数、是否裁定采取措施。"] },
   fun urgent hours granted => (urgent, urgent.and (withinLimit 48 hours), granted)⟩

@[legal_model] def beforeCase :
    LegalModel (Option Nat → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_003", "2024-01-01", 104, "2"⟩,
       "人民法院接受申请后，必须在四十八小时内作出裁定；裁定采取保全措施的，应当立即开始执行。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨counting, .relatedProvision, "从接受申请后计时。"⟩]
     conclusion := "诉前申请一经接受即核裁定时限，另按裁定内容核立即开始执行义务。"
     scopeNote := "限已接受的诉前保全申请，不重审申请条件或推算措施采取日。"
     externalFacts := ["从接受到裁定的计入小时数、是否裁定采取措施。"] },
   fun hours granted => (withinLimit 48 hours, granted)⟩

theorem urgent_timely (u g : FactStatus) (h : Option Nat) :
    (pendingCase.expected u h g).2.1 = .established ↔
      u = .established ∧ ∃ n, h = some n ∧ n ≤ 48 := by
  cases h <;> simp [pendingCase, FactStatus.and_eq_established_iff, withinLimit]

theorem pretrial_clock (n : Nat) (g : FactStatus) :
    beforeCase.expected (some n) g = (if n ≤ 48 then .established else .negated, g) ∧
    (pendingCase.expected .negated (some n) g).2 = (.negated, g) := by
  simp [beforeCase, pendingCase, withinLimit, FactStatus.and]

theorem ruling_edges (g : FactStatus) :
    beforeCase.expected (some 47) g = (.established, g) ∧
    beforeCase.expected (some 48) g = (.established, g) ∧
    beforeCase.expected (some 49) g = (.negated, g) ∧
    beforeCase.expected none g = (.undetermined, g) ∧
    pendingCase.expected .established none g = (.established, .undetermined, g) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 只对照本应采取的处理与实际完成时间。两项分别表示按期立案、按期作出不予受理裁定书。
时间为相应行为的计入日数。未核定起诉条件时不能由所用天数倒推分流。 -/
@[legal_model] def filing :
    LegalModel (FactStatus → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_003", "2024-01-01", 126, "1"⟩,
       "符合起诉条件的，应当在七日内立案，并通知当事人；不符合起诉条件的，应当在七日内作出裁定书，不予受理；"⟩
     methods := [.literal, .systematic]
     supporting := [⟨counting, .relatedProvision, "核准起算事件后按日计。"⟩]
     conclusion := "两种处理各有七日上限，起诉条件是否具备决定适用哪一种。"
     scopeNote := "只核对应分支及时性，不核通知、补正起算和上诉。"
     externalFacts := ["法定起诉条件、起算事件和对应处理的计入日数。"] },
   fun qualified days =>
     let timely := withinLimit 7 days
     (qualified.and timely, qualified.not.and timely)⟩

theorem filing_routes (q : FactStatus) (t : Option Nat) :
    ((filing.expected q t).1 = .established ↔
      q = .established ∧ ∃ n, t = some n ∧ n ≤ 7) ∧
    ((filing.expected q t).2 = .established ↔
      q = .negated ∧ ∃ n, t = some n ∧ n ≤ 7) := by
  cases t <;> simp [filing, FactStatus.and_eq_established_iff, negative, withinLimit]

theorem filing_edges (q : FactStatus) :
    filing.expected q (some 6) = (q, q.not) ∧
    filing.expected q (some 7) = (q, q.not) ∧
    filing.expected q (some 8) = (.negated, .negated) ∧
    filing.expected q none = (q.and .undetermined, q.not.and .undetermined) := by
  cases q <;> decide

/-- 两段独立用时，发送不代表收到。 -/
@[legal_model] def defence :
    LegalModel (Option Nat → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_003", "2024-01-01", 128, "1"⟩,
       "人民法院应当在立案之日起五日内将起诉状副本发送被告，被告应当在收到之日起十五日内提出答辩状。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨counting, .relatedProvision, "立案和收到副本分别起算。"⟩]
     conclusion := "法院发送副本与被告提交答辩状各有独立期限。"
     scopeNote := "限适用通常答辩期的被告，不核答辩状内容或向原告发送副本。"
     externalFacts := ["立案至发送、收到副本至提交的计入日数。"] },
   fun sent submitted => (withinLimit 5 sent, withinLimit 15 submitted)⟩

theorem separate_periods (s d : Option Nat) :
    ((defence.expected s d).1 = .established ↔ ∃ n, s = some n ∧ n ≤ 5) ∧
    ((defence.expected s d).2 = .established ↔ ∃ n, d = some n ∧ n ≤ 15) := by
  cases s <;> cases d <;> simp [defence, withinLimit]

theorem dispatch_edges (d : Option Nat) :
    (defence.expected (some 4) d).1 = .established ∧
    (defence.expected (some 5) d).1 = .established ∧
    (defence.expected (some 6) d).1 = .negated ∧
    (defence.expected none d).1 = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 对已受理案件，被告提出管辖异议的时间套用同一答辩期间。
后两项仅就已经审查的异议给出移送和驳回分流，未获审查结论时输入未定。 -/
@[legal_model] def objection :
    LegalModel (Option Nat → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_003", "2024-01-01", 130, "1"⟩,
       "人民法院受理案件后，当事人对管辖权有异议的，应当在提交答辩状期间提出。人民法院对当事人提出的异议，应当审查。异议成立的，裁定将案件移送有管辖权的人民法院；异议不成立的，裁定驳回。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨defence.reading.source, .relatedProvision, "借用通常答辩期间的起点和长度。"⟩]
     conclusion := "异议应在答辩期间提出。经审查成立则裁定移送有管辖权的法院，否则裁定驳回。"
     scopeNote := "不从超期推断异议不成立或已经放弃，不判断逾期异议是否进入审查。"
     externalFacts := ["收到副本至提出异议的计入日数、法院审查认定异议是否成立。"] },
   fun days sustained => ((defence.expected none days).2, sustained, sustained.not)⟩

theorem objection_edges (v : FactStatus) :
    objection.expected (some 14) v = (.established, v, v.not) ∧
    objection.expected (some 15) v = (.established, v, v.not) ∧
    objection.expected (some 16) v = (.negated, v, v.not) ∧
    objection.expected none v = (.undetermined, v, v.not) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 异议在通常期间内且审查成立才同时得到及时与应移送两个肯定结论。 -/
theorem timely_transfer (days : Option Nat) (v : FactStatus) :
    ((objection.expected days v).1 = .established ∧
     (objection.expected days v).2.1 = .established) ↔
      (∃ n, days = some n ∧ n ≤ 15) ∧ v = .established := by
  cases days <;> simp [objection, defence, withinLimit]

theorem ruling_exclusive (days : Option Nat) (v : FactStatus) :
    (objection.expected days v).2.1 = .established →
      (objection.expected days v).2.2 = .negated := by
  cases v <;> simp [objection, FactStatus.not]

/-- 复用原专题的已核实记录。只有此处的布尔值均已查清，才将其转成合规事实。
无异议时，原模型的 none 表示确无异议。记录缺证时不生成该记录。 -/
@[legal_model] def jointVenue : LegalModel (CivilAppearance.Record → FactStatus →
    FactStatus → FactStatus → FactStatus → FactStatus × CivilAppearance.Result) :=
  ⟨{ source := ⟨⟨.registered "cn_09_003", "2024-01-01", 130, "2"⟩,
       "当事人未提出管辖异议，并应诉答辩或者提出反诉的，视为受诉人民法院有管辖权，但违反级别管辖和专属管辖规定的除外。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨agreement.reading.source, .relatedProvision, "同一法院的两项限制须一致。"⟩,
       ⟨objection.reading.source, .relatedProvision, "沿用已有异议审查分流。"⟩]
     conclusion := "同一法院违反级别或专属管辖时，书面协议和无异议应诉均不能补足该项限制。"
     scopeNote := "限答辩期届满后核实的同一被告记录。迟提的程序效果沿用未决分支。"
     externalFacts := ["答辩期末日和首次异议按期间首日为零的偏移记录，实体应诉认定、反诉和管辖事实均已核清。"] },
   fun r a b w x =>
     (agreement.expected ⟨.ofBool (!r.wrongLevel), .ofBool (!r.exclusiveViolation)⟩ a b w x,
      CivilAppearance.assess r)⟩

theorem common_bar (r : CivilAppearance.Record) (a b w x : FactStatus)
    (h : r.wrongLevel = true ∨ r.exclusiveViolation = true)
    (o : r.firstObjection = none) :
    jointVenue.expected r a b w x = (.negated, .mandatoryBar) := by
  apply Prod.ext
  · have stop (s : FactStatus) : s.and .negated = .negated := by cases s <;> rfl
    cases hl : r.wrongLevel <;> cases he : r.exclusiveViolation <;>
      simp [hl, he, jointVenue, agreement] at h ⊢ <;> apply stop
  · exact (CivilAppearance.mandatory_bar_iff r).mpr ⟨o, h⟩

/-- 没有书面选择仍可能由反诉补足地域管辖。 -/
theorem counterclaim_without_writing (r : CivilAppearance.Record) (a b x : FactStatus)
    (hl : r.wrongLevel = false) (he : r.exclusiveViolation = false) (hv : r.wrongVenue = true) :
    jointVenue.expected { r with firstObjection := none, counterclaim := true } a b .negated x =
      (.negated, .deemed true) := by
  apply Prod.ext
  · change agreement.expected _ a b .negated x = .negated
    cases ha : a.or b <;> simp [agreement, ha, FactStatus.and]
  · exact CivilAppearance.counterclaim_cures_venue r hl he hv

/-- 一段六个月的日历基准。第一段从立案起，获准延长时从核实的原届满日起另算。
不在此函数内加计扣除期间或休假顺延。 -/
@[legal_model] def sixMonths : LegalModel (Ymd → Option Ymd) :=
  ⟨{ source := ⟨⟨.registered "cn_09_003", "2024-01-01", 152, "1"⟩,
       "人民法院适用普通程序审理的案件，应当在立案之日起六个月内审结。有特殊情况需要延长的，经本院院长批准，可以延长六个月；还需要延长的，报请上级人民法院批准。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨counting, .relatedProvision, "以公历月计，不计开始日。"⟩]
     conclusion := "通常审限与首次获准延长的长度均按六个公历月计算。"
     assumptions := ["以对应日为基准，无对应日取月末。"]
     scopeNote := "只算单段基准日，不确定是否批准、实际扣除期间或再次延长的长度。"
     externalFacts := ["立案日或经核准的延长起算基准日。"] },
   fun start => start.addMonthsClamped? 6⟩

theorem invalid_start (start : Ymd) :
    sixMonths.expected start = none ↔ start.valid = false := by
  simp [sixMonths, Ymd.addMonthsClamped?]

/-- 即使目标月没有对应日，年、月合计仍精确前进六个月。 -/
theorem six_calendar_months (s last : Ymd) (h : sixMonths.expected s = some last) :
    (last.year - 1) * 12 + last.month = (s.year - 1) * 12 + s.month + 6 ∧
    last.day = min s.day (daysInMonth last.year last.month) := by
  have valid : s.valid = true := by
    cases v : s.valid with
    | true => rfl
    | false => simp [(invalid_start s).mpr v] at h
  simp [sixMonths, Ymd.addMonthsClamped?, valid] at h
  subst last
  simp [Ymd.valid] at valid
  constructor
  · simp only [Nat.add_sub_cancel]
    omega
  · rfl

example : sixMonths.expected ⟨2024, 8, 31⟩ = some ⟨2025, 2, 28⟩ := by decide
example : sixMonths.expected ⟨2025, 2, 29⟩ = none := by decide

/-- 在有效日期和已核实加计日数下检查单段上限。比较序日前拒绝逆序。
extra 为经核定的不计入期间及适用顺延合计，不重复累计重叠天数。 -/
@[legal_model] def segment : LegalModel (Ymd → Option Nat → Ymd → FactStatus) :=
  ⟨{ source := sixMonths.reading.source
     methods := [.literal, .systematic]
     conclusion := "比较审结日与六个月基准加计后的末日，末日仍在期内。"
     scopeNote := "只核本段时间，不由第一段超期推出最终逾期。"
     externalFacts := ["本段基准日、核准加计日数、审结日。"] },
   fun start extra closed =>
     match sixMonths.expected start, extra with
     | some last, some n =>
       if closed.valid && decide (start.toOrdinal ≤ closed.toOrdinal) then
         if closed.toOrdinal ≤ last.toOrdinal + n then .established else .negated
       else .undetermined
     | _, _ => .undetermined⟩

theorem segment_unknown (s c : Ymd) (e : Option Nat) :
    segment.expected s e c = .undetermined ↔
      s.valid = false ∨ e = none ∨ c.valid = false ∨ c.toOrdinal < s.toOrdinal := by
  rw [← invalid_start s]
  cases h : sixMonths.expected s <;> cases e <;> simp [segment, h]
  cases v : c.valid <;> simp
  split <;> simp

theorem month_edges (s last c : Ymd) (n : Nat) (h : sixMonths.expected s = some last)
    (v : c.valid = true) (ord : s.toOrdinal ≤ c.toOrdinal) :
    (c.toOrdinal + 1 = last.toOrdinal + n → segment.expected s (some n) c = .established) ∧
    (c.toOrdinal = last.toOrdinal + n → segment.expected s (some n) c = .established) ∧
    (c.toOrdinal = last.toOrdinal + n + 1 → segment.expected s (some n) c = .negated) := by
  simp [segment, h, v, ord] <;> omega

/-- 首次延长的许可条件与首次延长后再延所需的上级批准分别核验。 -/
@[legal_model] def extensions : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := sixMonths.reading.source
     methods := [.literal]
     conclusion := "特殊情况需要延长且本院院长批准才可首次延长，再延还需继续延长的必要和上级法院批准。"
     scopeNote := "核审批条件链，不推定已使用许可或再延仍为六个月。"
     externalFacts := ["特殊情况需要延长、本院院长批准、仍需延长、上级法院批准。"] },
   fun special president further higher =>
     let first := special.and president
     (first, first.and (further.and higher))⟩

theorem further_iff (s p f h : FactStatus) :
    (extensions.expected s p f h).2 = .established ↔
      (s = .established ∧ p = .established) ∧ f = .established ∧ h = .established := by
  simp only [extensions, FactStatus.and_eq_established_iff]

theorem president_alone (h : FactStatus) :
    extensions.expected .established .established .established h = (.established, h) := by
  cases h <;> rfl

-- 按本版条款顺序核对，防止相似的保全或管辖条文串款、沿用旧条号。
example :
    [places.reading.source, agreement.reading.source, counting, pendingCase.reading.source,
     beforeCase.reading.source, filing.reading.source, defence.reading.source,
     objection.reading.source, jointVenue.reading.source, sixMonths.reading.source].map
      (fun src => (src.provision.article, src.provision.paragraph)) =
    [(35, "1"), (35, "1"), (85, "2"), (103, "3"), (104, "2"), (126, "1"),
     (128, "1"), (130, "1"), (130, "2"), (152, "1")] := rfl

end CnLaw.Semantics.CivilProcedure.OrdinaryTrial

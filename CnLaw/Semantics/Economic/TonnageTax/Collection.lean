import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国船舶吨税法》2018-10-26 修正版
https://gss.mof.gov.cn/gszhs/falvlagui/202012/t20201231_3638669.htm

第1、3、4、8条查入港、税率类别与申领，第10、14条分开查延期和继续有效，
第12、17条查缴清、补追征及海关发现多征后的通知。限同一船舶、同一笔税款。
第1条只识别征税范围。免税与实际应付余额另核，以下各程序以相应法定主体为限。
-/

namespace CnLaw.Semantics.Economic.TonnageTax.Collection
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_model] def taxable : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 1, "1"⟩,
        "自中华人民共和国境外港口进入境内港口的船舶（以下称应税船舶），应当依照本法缴纳船舶吨税（以下简称吨税）。"⟩
     methods := [.literal]
     conclusion := "同一航次必须兼具境外港口来源和境内港口进入事实。"
     scopeNote := "只判应税船舶身份，不排除免税。"
     externalFacts := ["起运港在境外、进入境内港口。"] },
   fun abroad entered => abroad.and entered⟩

theorem voyage_iff (a e : FactStatus) :
    taxable.expected a e = .established ↔ a = .established ∧ e = .established :=
  FactStatus.and_eq_established_iff a e

@[legal_model, legal_non_action] inductive Rate where
  | preferential
  | ordinary
  deriving DecidableEq

@[legal_model] def rates : LegalModel (List Rate) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 3, "1"⟩,
        "吨税设置优惠税率和普通税率。"⟩
     methods := [.literal]
     conclusion := "两类税率分别对应后两款。"
     scopeNote := "不计算具体税额。" },
   [.preferential, .ordinary]⟩

@[legal_model] def rateTerms : LegalModel.EnumerationMapping rates :=
  { entries := [("优惠税率", [.preferential]), ("普通税率", [.ordinary])] }

/-- 签约及互惠条款须对应同一船籍国（地区）的同一文件。 -/
@[legal_model] def rate : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option Rate) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 3, "2"⟩,
        "中华人民共和国籍的应税船舶，船籍国（地区）与中华人民共和国签订含有相互给予船舶税费最惠国待遇条款的条约或者协定的应税船舶，适用优惠税率。"⟩
     supporting := [⟨⟨⟨.registered "cn_05_051", "2018-10-26", 3, "3"⟩,
        "其他应税船舶，适用普通税率。"⟩, .relatedProvision, "普通税率只覆盖其余应税船舶。"⟩]
     methods := [.literal, .systematic]
     conclusion := "中国籍独立满足优惠条件。另一途径须签有条约或协定且其中含相互给予船舶税费最惠国待遇条款。"
     scopeNote := "身份未确认为应税或优惠条件未定时不选税率。"
     externalFacts := ["应税身份、中国籍、船籍国（地区）与中国签约及相应条款，按全部有关文件核实。"] },
   fun subject chinese signed clause =>
     if subject = .established then
       match chinese.or (signed.and clause) with
       | .established => some .preferential
       | .negated => some .ordinary
       | .undetermined => none
     else none⟩

theorem rate_routes (s c t m : FactStatus) :
    (rate.expected s c t m = some .preferential ↔
      s = .established ∧ (c = .established ∨ (t = .established ∧ m = .established))) ∧
    (rate.expected s c t m = some .ordinary ↔
      s = .established ∧ c = .negated ∧ (t = .negated ∨ m = .negated)) := by
  cases s <;> cases c <;> cases t <;> cases m <;> decide

theorem rate_pending (s c t m : FactStatus) :
    rate.expected s c t m = none ↔
      s ≠ .established ∨ c.or (t.and m) = .undetermined := by
  cases s <;> cases c <;> cases t <;> cases m <;> decide

/-- 每次申报独立检查。每个不同的拟选期限对应一项是否符合附表的核定结果。 -/
@[legal_model] def choice : LegalModel (FactStatus → Option (List FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 4, "2"⟩,
        "应税船舶负责人在每次申报纳税时，可以按照《吨税税目税率表》选择申领一种期限的吨税执照。"⟩
     methods := [.literal]
     conclusion := "负责人每次可选一种表内期限。空选或同时选多种均不构成一次合格选择。"
     scopeNote := "只核选择是否符合授权，不从未选择推定违法。"
     externalFacts := ["本次是否为应税船舶负责人申报、完整去重选择及逐项附表核对结果。"] },
   fun actor terms =>
     if actor = .established then
       match terms with
       | none => .undetermined
       | some [listed] => listed
       | _ => .negated
     else .undetermined⟩

theorem one_only (a b : FactStatus) (xs : List FactStatus) :
    choice.expected .established (some [a]) = a ∧
    choice.expected .established (some (a :: b :: xs)) = .negated ∧
    choice.expected a none = .undetermined := by
  cases a <;> exact ⟨rfl, rfl, rfl⟩

theorem choice_subject (a : FactStatus) (terms : Option (List FactStatus))
    (h : a ≠ .established) : choice.expected a terms = .undetermined := by
  simp [choice, h]

example : choice.expected .established (some []) = .negated := rfl

@[legal_model] def accrual : LegalModel (FactStatus → FactStatus → Ymd → Option Ymd) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 8, "1"⟩,
        "吨税纳税义务发生时间为应税船舶进入港口的当日。"⟩
     supporting := [⟨taxable.reading.source, .relatedProvision, "进入港口的应税船舶。"⟩]
     methods := [.systematic]
     conclusion := "应税身份已确认时取实际入港当日。"
     scopeNote := "不据此确定缴款凭证填发日或免税后的税额。"
     externalFacts := ["航次起讫事实和入港日期。"] },
   fun a e d => if taxable.expected a e = .established ∧ d.valid then some d else none⟩

theorem entry_day (a e : FactStatus) (d : Ymd) :
    (accrual.expected a e d = some d ↔ a = .established ∧ e = .established ∧ d.valid) ∧
    (accrual.expected a e d = none ↔ a ≠ .established ∨ e ≠ .established ∨ d.valid = false) := by
  simp [accrual, voyage_iff, and_assoc]
  cases a <;> cases e <;> simp

example : accrual.expected .established .established ⟨2025, 2, 29⟩ = none := by decide

/-- 第10条第1项的四种事由，允许同一天并存。 -/
@[legal_model, legal_non_action] inductive Cause where
  | refuge
  | quarantine
  | repair
  | alteration
  deriving DecidableEq

@[legal_model] def causes : LegalModel (List Cause) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 10, "1.1"⟩,
        "（一）避难、防疫隔离、修理、改造，并不上下客货；"⟩
     methods := [.literal]
     conclusion := "四种情形共用不上下客货条件。"
     scopeNote := "仅第1项，不处理征用。" },
   [.refuge, .quarantine, .repair, .alteration]⟩

@[legal_model] def causeTerms : LegalModel.EnumerationMapping causes :=
  { entries := [("避难", [.refuge]), ("防疫隔离", [.quarantine]),
                ("修理", [.repair]), ("改造", [.alteration])] }

/-- 逐日判断该日是否计入海关批注延长的实际天数。 -/
@[legal_model] def extensionDay :
    LegalModel (FactStatus → (Cause → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 10, "1"⟩,
        "在吨税执照期限内，应税船舶发生下列情形之一的，海关按照实际发生的天数批注延长吨税执照期限："⟩
     supporting := [⟨causes.reading.source, .relatedProvision, "第1项事由和客货限制。"⟩]
     methods := [.systematic]
     conclusion := "在执照期限内，当日具备任一列明事由且既不上下客也不上下货，按本项计一天。"
     scopeNote := "仅应税船舶第1项路径。证明材料另核，同一天不按事由重复累计。"
     externalFacts := ["当日处于执照期内、各事由、是否上下客、是否上下货。"] },
   fun active facts passengers cargo =>
     let reason := (causes.expected.map facts).foldr FactStatus.or .negated
     active.and (reason.and (passengers.not.and cargo.not))⟩

theorem repair_day (a p c : FactStatus) :
    extensionDay.expected a (fun r => if r = .repair then .established else .undetermined) p c =
      .established ↔ a = .established ∧ p = .negated ∧ c = .negated := by
  cases a <;> cases p <;> cases c <;> decide

@[legal_model] def continuation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 14, "1"⟩,
        "应税船舶在吨税执照期限内，因修理、改造导致净吨位变化的，吨税执照继续有效。应税船舶办理出入境手续时，应当提供船舶经过修理、改造的证明文件。"⟩
     methods := [.literal]
     conclusion := "期内因修理或改造导致净吨位变化，执照继续有效。该情形办理出入境手续还应提供证明。"
     scopeNote := "仅判断本条所述情形，不触发不等于执照失效。"
     externalFacts := ["是否期内、净吨位变化是否由修理或改造导致、是否办理出入境手续。"] },
   fun active caused clearance =>
     let continues := active.and caused
     (continues, continues.and clearance)⟩

theorem proof_at_clearance (a n c : FactStatus) :
    (continuation.expected a n c).2 = .established ↔
      (a = .established ∧ n = .established) ∧ c = .established := by
  cases a <;> cases n <;> cases c <;> decide

/-- 即使修理改变净吨位，当日上下货也不计入第10条第1项延长天数。 -/
theorem valid_without_extension (f : Cause → FactStatus) (p c : FactStatus) :
    continuation.expected .established .established c = (.established, c) ∧
    extensionDay.expected .established f p .established = .negated := by
  constructor
  · cases c <;> rfl
  · change FactStatus.and .established
      (((causes.expected.map f).foldr FactStatus.or .negated).and (p.not.and .negated)) = _
    cases (causes.expected.map f).foldr FactStatus.or .negated <;> cases p <;> rfl

/-- 精确保存分的万分之一，避免预先取整。 -/
@[legal_auxiliary "将固定本金、万分率分子和计息天数相乘，不作舍入。"]
def scaledCharge (fen numerator days : Nat) := fen * numerator * days

/-- 以凭证填发起依法计入的日数核验一次缴清。第二项为滞纳金（万分之一分）。 -/
@[legal_model] def payment : LegalModel (Option Nat → Nat → Option (Bool × Nat)) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 12, "1"⟩,
        "应税船舶负责人应当自海关填发吨税缴款凭证之日起十五日内缴清税款。未按期缴清税款的，自滞纳税款之日起至缴清税款之日止，按日加收滞纳税款万分之五的税款滞纳金。"⟩
     methods := [.literal]
     conclusion := "十五日内含末日。逾期从首个滞纳日计至缴清当日，每日计滞纳税款万分之五。"
     scopeNote := "应税船舶负责人一次缴清，滞纳本金不变。未决日数不推定为零。"
     assumptions := ["经核定的计日序号在末日为15，之后按实际滞纳日连续增加。"]
     externalFacts := ["海关填发凭证至缴清的计日结果（含起算与顺延核定）、本金（分）。"] },
   fun elapsed fen => elapsed.map fun d =>
     (decide (d ≤ 15), scaledCharge fen 5 (d - 15))⟩

theorem payment_limits (fen : Nat) :
    payment.expected none fen = none ∧
    payment.expected (some 14) fen = some (true, 0) ∧
    payment.expected (some 15) fen = some (true, 0) ∧
    payment.expected (some 16) fen = some (false, fen * 5) := by
  simp [payment, scaledCharge]

theorem timely_iff (fen d : Nat) :
    payment.expected (some d) fen = some (true, 0) ↔ d ≤ 15 := by
  by_cases h : d ≤ 15
  · simp [payment, h, Nat.sub_eq_zero_of_le h, scaledCharge]
  · simp [payment, h]

theorem late_amount (fen k : Nat) :
    payment.expected (some (16 + k)) fen = some (false, fen * 5 * (k + 1)) := by
  have h : ¬16 + k ≤ 15 := by omega
  simp [payment, scaledCharge, h, show 16 + k - 15 = k + 1 by omega]

example : payment.expected (some 17) 10000 = some (false, 100000) := by decide

/-- 从已确定的起点到拟实施日以自然日差表示。日差为零即起点当天。 -/
@[legal_auxiliary "比较起点加非负日差与日历计算结果，保留计算失败。"]
def byEnd (start : Ymd) (elapsed : Nat) (limit : TimeOutcome Ymd) : FactStatus :=
  match limit with
  | .unknown _ => .undetermined
  | .determined last => .ofBool (decide (start.toOrdinal + elapsed ≤ last.toOrdinal))

/-- 先核实海关发现少征或漏征，再按应税船舶违规与短征之间的因果关系分流。
依次输出期内应补征、期内可追征。逾期仅否定相应期间条件。 -/
@[legal_model] def recovery :
    LegalModel (FactStatus → FactStatus → Ymd → Nat → StartRule → HolidayPolicy →
      DaySchedule → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 17, "1"⟩,
        "海关发现少征或者漏征税款的，应当自应税船舶应当缴纳税款之日起一年内，补征税款。但因应税船舶违反规定造成少征或者漏征税款的，海关可以自应当缴纳税款之日起三年内追征税款，并自应当缴纳税款之日起按日加征少征或者漏征税款万分之五的税款滞纳金。"⟩
     methods := [.literal]
     conclusion := "一般补征义务限一年，违规造成短征则适用三年追征权限。两者均从应缴日算至实施日，含末日。"
     scopeNote := "仅核海关已发现的短征。事实未确认不判断权限，不以发现日重启期间。"
     assumptions := ["由外部核定起算日是否计入及节假日政策。按公历年计算。"]
     externalFacts := ["海关是否已发现少征或漏征、是否因应税船舶违规造成、应缴日、实施时日差、日历。"] },
   fun found violation due elapsed rule policy cal =>
     let withinYears := fun n => byEnd due elapsed (computePeriodEnd due (.years n) rule policy cal)
     if found = .established then
       (violation.not.and (withinYears 1), violation.and (withinYears 3))
     else (.undetermined, .undetermined)⟩

theorem recovery_pending (v : FactStatus) (d : Ymd) (k : Nat) (r : StartRule)
    (p : HolidayPolicy) (s : DaySchedule) :
    recovery.expected .undetermined v d k r p s = (.undetermined, .undetermined) ∧
    (d.valid = false → recovery.expected .established v d k r p s =
      (v.not.and .undetermined, v.and .undetermined)) := by
  refine ⟨rfl, fun h => ?_⟩
  simp [recovery, computePeriodEnd, computeRawPeriodEnd, h, byEnd]


/-- 对两条路径同时验证末日前、当日、次日。n 为从应缴日至末日前一天的日差。 -/
theorem recovery_edges (d last : Ymd) (n : Nat) (r : StartRule) (p : HolidayPolicy)
    (s : DaySchedule) (v : Bool)
    (h : computePeriodEnd d (.years (if v then 3 else 1)) r p s = .determined last)
    (days : last.toOrdinal = d.toOrdinal + n + 1) :
    let test := fun k => recovery.expected .established (.ofBool v) d k r p s
    let inside : FactStatus × FactStatus :=
      if v then (.negated, .established) else (.established, .negated)
    test n = inside ∧ test (n + 1) = inside ∧ test (n + 2) = (.negated, .negated) := by
  have a : d.toOrdinal + n ≤ last.toOrdinal := by omega
  have b : d.toOrdinal + (n + 1) ≤ last.toOrdinal := by omega
  have c : ¬d.toOrdinal + (n + 2) ≤ last.toOrdinal := by omega
  cases v <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
    simp [recovery, h, byEnd, a, b, c, FactStatus.ofBool] <;> repeat' constructor

-- 跨闰日，同一日差下普通补征已过期，违规追征仍在期内。
example :
    let test := fun v => recovery.expected .established v ⟨2023, 3, 1⟩ 367
      .excludeStartDay .noRollover (fun _ => .unknown)
    test .negated = (.negated, .negated) ∧ test .established = (.negated, .established) ∧
    test .undetermined = (.negated, .undetermined) := by decide

/-- 仅对已依法实施的违规追征计算，自应缴日起的计征天数独立核定。 -/
@[legal_model] def recoveryCharge : LegalModel (FactStatus → Nat → Nat → Option Nat) :=
  ⟨{ source := recovery.reading.source
     methods := [.literal]
     conclusion := "违规追征按少征漏征税款每日万分之五加征，不再扣十五日。"
     scopeNote := "只算已核准的追征，未确认不输出金额。单位为万分之一分。"
     externalFacts := ["是否依法实施违规追征、少征漏征本金（分）、自应缴日起计征天数。"] },
   fun pursued fen days =>
     if pursued = .established then some (scaledCharge fen 5 days) else none⟩

theorem distinct_clocks (fen days : Nat) (v : FactStatus) :
    recoveryCharge.expected .established fen days = some (fen * 5 * days) ∧
    (recoveryCharge.expected v fen days = none ↔ v ≠ .established) ∧
    payment.expected (some 15) fen = some (true, 0) := by
  cases v <;> simp [recoveryCharge, scaledCharge, payment]

/-- 海关发现多征后，先核通知时限，再核及时通知和加算利息是否同时满足。 -/
@[legal_model] def refund : LegalModel (Option Nat → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 17, "2"⟩,
        "海关发现多征税款的，应当在二十四小时内通知应税船舶办理退还手续，并加算银行同期活期存款利息。"⟩
     methods := [.literal]
     conclusion := "海关发现多征至通知办理退还手续不超过二十四小时，另须加算银行同期活期存款利息。"
     scopeNote := "只查海关主动发现路径，通知合时不证明已加息或已退款。"
     externalFacts := ["发现至通知的秒数（不明为未定）、法定利息是否已加算。"] },
   fun seconds interest =>
     let timely := match seconds with
       | none => FactStatus.undetermined
       | some t => .ofBool (decide (t ≤ 24 * 60 * 60))
     (timely, timely.and interest)⟩

theorem refund_edges (i : FactStatus) :
    refund.expected (some 86399) i = (.established, i) ∧
    refund.expected (some 86400) i = (.established, i) ∧
    refund.expected (some 86401) i = (.negated, .negated) ∧
    (refund.expected none i).1 = .undetermined := by
  cases i <;> decide

-- 法源定位回归。仅扰动条号不会改变计算结果，须另查主引、辅引及项号。
example :
    ([taxable.reading.source, rates.reading.source, rate.reading.source,
      choice.reading.source, accrual.reading.source, causes.reading.source,
      extensionDay.reading.source, continuation.reading.source, payment.reading.source,
      recovery.reading.source, recoveryCharge.reading.source, refund.reading.source] ++
      rate.reading.supporting.map (·.source)).map
        (fun x => (x.provision.article, x.provision.paragraph)) =
      [(1, "1"), (3, "1"), (3, "2"), (4, "2"), (8, "1"), (10, "1.1"),
       (10, "1"), (14, "1"), (12, "1"), (17, "1"), (17, "1"), (17, "2"), (3, "3")] := by
  decide

end CnLaw.Semantics.Economic.TonnageTax.Collection

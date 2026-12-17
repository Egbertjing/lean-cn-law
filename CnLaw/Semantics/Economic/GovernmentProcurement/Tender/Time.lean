-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender.Call

namespace RuleGauge.Tender

/-- One flag per date, starting on the nominal last day (true means statutory
    holiday). Do not fabricate the first non-holiday beyond the evidence. -/
@[legal_model] def roll (day : Nat) : List Bool → Option Nat
  | [] => none
  | false :: _ => some day
  | true :: rest => roll (day + 1) rest

@[legal_model] def expiry (start duration : Nat) (holidaysFromLast : List Bool) :=
  roll (start + duration) holidaysFromLast

theorem neverShortened (days : List Bool) (start last : Nat) (h : roll start days = some last) :
    start ≤ last := by
  induction days generalizing start with
  | nil => simp [roll] at h
  | cons a tail ih =>
    cases a with
    | true => exact Nat.le_trans (Nat.le_succ _) (ih _ h)
    | false => simp [roll] at h
               omega

theorem missingCalendar (k base : Nat) :
    roll base (List.replicate k true) = none := by
  induction k generalizing base with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, roll, ih]

/-- Every day from the nominal last day up to (excluding) the rolled day is flagged a
    holiday, and the rolled day is flagged a non-holiday. -/
theorem roll_between (days : List Bool) (start last : Nat) (h : roll start days = some last) :
    start ≤ last ∧ days[last - start]? = some false ∧
      ∀ j, start ≤ j → j < last → days[j - start]? = some true := by
  induction days generalizing start with
  | nil => simp [roll] at h
  | cons a tail ih =>
    cases a with
    | false =>
      simp [roll] at h
      subst h
      exact ⟨Nat.le_refl _, by simp, fun j a b => by omega⟩
    | true =>
      obtain ⟨le, fin, mid⟩ := ih (start + 1) h
      refine ⟨by omega, ?_, ?_⟩
      · have : last - start = (last - (start + 1)) + 1 := by omega
        simpa [this] using fin
      · intro j hj hl
        by_cases e : j = start
        · subst e; simp
        · have : j - start = (j - (start + 1)) + 1 := by omega
          simpa [this] using mid j (by omega) hl

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Document where | bid | prequalification
  deriving DecidableEq, Repr

@[legal_model] def lead : Document → Nat
  | .bid => 15
  | .prequalification => 3

/-- A lower bound, before art. 85 final-day review. The general 20-day
    tender duration (GPL 35) is checked on the same day axis. -/
@[legal_model] def earliest (kind : Document) (issued lastNotice : Nat) : Nat :=
  match kind with
  | .bid => max (issued + 20) (lastNotice + lead .bid)
  | .prequalification => lastNotice + lead .prequalification

@[legal_model] def qualifiesChange (changedSubject changedEligibility originalMedia affects allWritten : Bool)
    (kind : Document) (issued lastNotice closing : Nat) :=
  !(changedSubject || changedEligibility) && originalMedia &&
    issued ≤ lastNotice && lastNotice ≤ closing &&
    (kind != .bid || issued + 20 ≤ closing) &&
    (!affects || (allWritten && earliest kind issued lastNotice ≤ closing))

theorem unchangedStillNeedsTwenty (i : Nat) :
    qualifiesChange false false true false false .bid i (i+1) (i+2) = false := by
  simp [qualifiesChange]

theorem jointBound (issued written close : Nat) :
    earliest .bid issued written ≤ close ↔ issued + 20 ≤ close ∧ written + 15 ≤ close := by
  simp [earliest, lead]
  omega

theorem earlierNoticeBound (first last issued close : Nat) (h : first ≤ last)
    (k : Document) (ok : earliest k issued last ≤ close) :
    earliest k issued first ≤ close := by
  cases k <;> simp [earliest, lead] at * <;> omega

theorem extensionCannotChangeObject (a b c d : Bool) (k : Document) (i n t : Nat) :
    qualifiesChange true a b c d k i n t = false := rfl

/-- Counterexample to checking only the original deadline, for every notice
    date strictly after issue + 5 and strictly before the original deadline. -/
theorem lateNoticeWindow (i n : Nat) (delayed : i + 5 < n) (before : n < i + 20) :
    i + 20 < earliest .bid i n ∧ earliest .prequalification i n < earliest .bid i n ∧
    n < earliest .bid i n := by
  simp [earliest, lead]
  omega

@[legal_model] def samples (exceptional listed testing reportSpecs winner sealedForAcceptance
    returned consent : Bool) :=
  exceptional && listed && (!testing || reportSpecs) &&
    (if winner then sealedForAcceptance else returned || consent)

@[legal_model] def validity (asked promised : Nat) : Bool := decide (asked ≤ promised)

@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive DeadlineDayReading where
  /-- 截止当天不计入有效期（MOF87-023"从截止之日起算"+ MOF87-085"开始当天不计入"），
      不退保证金没有依据，应退。 -/
  | refund
  /-- 交人工核。 -/
  | pending
  deriving DecidableEq, Repr

/-- MOF87-023 with MOF87-034, MOF87-038 and MOF87-085. Day-granular coordinates.
- Withdrawal before the deadline day: a lawful withdrawal (art. 34), the bond must be
  refunded within 5 working days (art. 38 para. 1), so never retained.
- Withdrawal on the deadline day itself: the day axis cannot tell whether the closing
  time had passed. `closedAtWithdrawal = some false` (before the closing time) is the
  art. 34/38 case, so `some false`. Unknown time or after the closing time: art. 23 counts
  validity "from the deadline day", art. 85 does not count that day, and art. 34 only
  covers withdrawals before the closing time, so there is no direct rule; `reading` decides
  (default `.refund`: `some false`; `.pending`: `none`).
- Withdrawal after the deadline day: inside validity iff not later than its last day,
  `deadline + duration` rolled past statutory holidays (art. 85). `holidaysFromLast` flags
  each date from that nominal last day and must be supplied; a withdrawal that falls past
  the nominal last day while the flags run out gives `none`, never a guess. -/
-- 建议口径（律师清单第20条，待律师确认）：截止当天、截止时刻之后撤回投标，不在投标有效期内，不得扣保证金；另一读法：`reading := .pending`
@[legal_model] def mayRetain (deadline withdrawal duration : Nat) (holidaysFromLast : List Bool)
    (closedAtWithdrawal : Option Bool := none)
    (reading : DeadlineDayReading := .refund) : Option Bool :=
  if withdrawal < deadline then some false
  else if withdrawal = deadline then
    match closedAtWithdrawal, reading with
    | some false, _ => some false
    | _, .refund => some false
    | _, .pending => none
  else if withdrawal ≤ deadline + duration then some true
  else (expiry deadline duration holidaysFromLast).map (fun last => decide (withdrawal ≤ last))

@[legal_model] def sale (costRecovery profit amountBased : Bool) := costRecovery && !(profit || amountBased)

@[legal_model] def restartForFile (conflict impact : Bool) := conflict && impact

@[legal_model] def siteVisit (supplyEnds actual : Nat) (listed inWritingToAllAfterwards : Bool) :=
  supplyEnds < actual && (listed || inWritingToAllAfterwards)

@[legal_model] def disclosureRisk (reveal close : Nat) (names count otherSensitive : Bool) :=
  reveal < close && (names || count || otherSensitive)

@[legal_model] def cancellation (majorWithdrawal originalAnnouncement writtenAll reported
    feeCollected bondCollected feeReturned principalReturned interestReturned : Bool)
    (elapsedWorkDays : Nat) :=
  majorWithdrawal && originalAnnouncement && writtenAll && reported &&
    (!feeCollected || (elapsedWorkDays ≤ 5 && feeReturned)) &&
    (!bondCollected || (elapsedWorkDays ≤ 5 && principalReturned && interestReturned))

theorem feeOnly :
    cancellation true true true true true false true false false 5 = true ∧
    cancellation true true true true true false true false false 6 = false := by decide +kernel

theorem terminationNotPrincipalOnly (a b c d : Bool) (days : Nat) :
    cancellation a b c d true true true true false days = false := by simp [cancellation]

theorem noEarlyRetention (cut withdraw duration : Nat) (hs : List Bool) (t : Option Bool)
    (h : withdraw < cut) : mayRetain cut withdraw duration hs t = some false := by
  simp [mayRetain, h]

/-- Deadline day, before the closing time: lawful withdrawal, refund owed (arts. 34, 38).
    Before this fix the day-only test returned "may retain" for every deadline-day withdrawal. -/
theorem deadlineDayBeforeClose (cut duration : Nat) (hs : List Bool) :
    mayRetain cut cut duration hs (some false) = some false := by
  simp [mayRetain]

/-- Deadline day with unknown or post-closing time: no conclusion under the `.pending`
    reading; under the default `.refund` reading (律师清单第20条) the bond may not be kept. -/
theorem deadlineDayUndecided (cut duration : Nat) (hs : List Bool) :
    mayRetain cut cut duration hs none .pending = none ∧
      mayRetain cut cut duration hs (some true) .pending = none ∧
      mayRetain cut cut duration hs none = some false ∧
      mayRetain cut cut duration hs (some true) = some false := by
  simp [mayRetain]

/-- Retention is only ever allowed strictly after the deadline day and not after the
    rolled last day of validity. -/
theorem retainWindow (cut w duration : Nat) (hs : List Bool) (t : Option Bool)
    (h : mayRetain cut w duration hs t = some true) :
    cut < w ∧ (w ≤ cut + duration ∨ ∃ last, expiry cut duration hs = some last ∧ w ≤ last) := by
  unfold mayRetain at h
  by_cases a : w < cut
  · simp [a] at h
  by_cases b : w = cut
  · subst b
    cases t with
    | none => simp at h
    | some x => cases x <;> simp at h
  refine ⟨by omega, ?_⟩
  by_cases c : w ≤ cut + duration
  · exact Or.inl c
  · right
    simp only [a, b, c, ite_false] at h
    cases e : expiry cut duration hs with
    | none => simp [e] at h
    | some l => exact ⟨l, rfl, by simpa [e] using h⟩

/-- Withdrawing on the last day of validity still lets the bond be kept. -/
theorem lastDayRetained (cut duration : Nat) (hs : List Bool) (t : Option Bool)
    (pos : 0 < duration) : mayRetain cut (cut + duration) duration hs t = some true := by
  have : ¬ cut + duration < cut := by omega
  have : ¬ cut + duration = cut := by omega
  simp only [mayRetain, *, ite_false, Nat.le_refl, ite_true]

/-- A holiday last day extends the retention window by the rolled days. -/
theorem holidayExtends (cut duration : Nat) (t : Option Bool) :
    mayRetain cut (cut + duration + 1) duration [true, false] t = some true := by
  have : ¬ cut + duration + 1 < cut := by omega
  have : ¬ cut + duration + 1 = cut := by omega
  simp [mayRetain, expiry, roll, *]

/-- Without a calendar, a withdrawal after the nominal last day is not decided.
    (The former default `[false]` silently assumed a non-holiday last day and answered
    "may not retain".) -/
theorem missingCalendarUndecided (cut duration : Nat) (t : Option Bool) :
    mayRetain cut (cut + duration + 1) duration [] t = none := by
  have : ¬ cut + duration + 1 < cut := by omega
  have : ¬ cut + duration + 1 = cut := by omega
  simp [mayRetain, expiry, roll, *]

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Refund where
  | withdrawn | unsuccessful | awarded | converted
  deriving DecidableEq, Repr

@[legal_model] structure BondEvents where
  withdrawalLetter : Option Nat
  resultLetter : Option Nat
  signed : Option Nat
  deriving Repr

/-- Coordinates are the cumulative number of working days up to each date.
    Missing trigger is not equivalent to day zero. -/
@[legal_model] def trigger (e : BondEvents) : Refund → Option Nat
  | .withdrawn => e.withdrawalLetter
  | .unsuccessful => e.resultLetter
  | .awarded | .converted => e.signed

@[legal_model] def returnDeadline (e : BondEvents) (r : Refund) : Option Nat :=
  (trigger e r).map (· + 5)

@[legal_model] def owesUsageFee (e : BondEvents) (r : Refund) (actual : Nat) (bidderCaused : Bool) :
    Option Bool := do
  let due ← returnDeadline e r
  if actual + 5 < due then none else some (actual > due && !bidderCaused)

theorem awardClockIndependent (x y : BondEvents) (h : x.signed = y.signed) :
    returnDeadline x .awarded = returnDeadline y .converted := by
  simp [returnDeadline, trigger, h]

theorem distinctClocks (w r s : Nat) (h : r < s) :
    let e : BondEvents := ⟨some w, some r, some s⟩
    owesUsageFee e .unsuccessful (s+5) false = some true ∧
    owesUsageFee e .awarded (s+5) false = some false := by
  simp [owesUsageFee, returnDeadline, trigger, h]
  omega

/-- 末日顺延时哪些日子算"休息日"（MOF87-085"国家法定节假日"、MOF94-042"节假日"、
    民法典第203条"法定休假日"）。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive RestReading where
  /-- 含周休日（调休上班日除外）和国务院公布的放假日，与民法典第203条"法定休假日"的通常理解一致。 -/
  | civilCode
  /-- 只算国务院公布的放假日，普通周末不顺延（87号令第85条"国家法定节假日"的字面读法）。 -/
  | holidaysOnly
  deriving DecidableEq, Repr

-- 建议口径（律师清单第21条，待律师确认）：读法选择——末日顺延的休息日含普通周末（调休上班日不算），87号令各期限在本模块内用同一张日历（`restFlags` → `expiry` / `mayRetainOn`）；87号令第85条字面"国家法定节假日"可读作只含放假日，这是另一读法：`restDay … .holidaysOnly`。注意：默认读法使投标有效期末日落在普通周末时有效期延长，对投标人不利（`weekendValidityDiverges`）
/-- 一天是否作为 `roll` / `expiry` 的顺延标记。`weekend`：周六周日；`publicHoliday`：国务院
    当年放假安排中的放假日；`makeupWorkday`：调休上班的周末。
    修正（review3 r2 第6条）：原注释以"民法典第204条，87号令是规章不是法律，所以上位法优先"为
    理由。第204条是民事期间计算方法的规定，87号令第85条与它不在同一事项上冲突，不能用上下位法
    得出普通周末必然顺延；默认是读法选择，不是上位法的要求。 -/
@[legal_model] def restDay (weekend publicHoliday makeupWorkday : Bool) (r : RestReading := .civilCode) : Bool :=
  match r with
  | .civilCode => publicHoliday || (weekend && !makeupWorkday)
  | .holidaysOnly => publicHoliday

/-- 自名义最后一日起逐日的 (周末, 放假日, 调休上班) 事实，转成 `roll` 要的标记。 -/
@[legal_model] def restFlags (days : List (Bool × Bool × Bool)) (r : RestReading := .civilCode) : List Bool :=
  days.map fun d => restDay d.1 d.2.1 d.2.2 r

/-- MOF87-085 on calendar facts: the rolled last day of a period from day facts, with the
    chosen reading. This is the one calendar the Order 87 periods in this module use. -/
@[legal_model] def expiryOn (start duration : Nat) (days : List (Bool × Bool × Bool))
    (r : RestReading := .civilCode) : Option Nat :=
  expiry start duration (restFlags days r)

/-- `mayRetain` on calendar facts (律师清单第20、21条): `days` are the (周末, 放假日, 调休上班) facts
    of each date from the nominal last day of validity. -/
@[legal_model] def mayRetainOn (deadline withdrawal duration : Nat) (days : List (Bool × Bool × Bool))
    (closedAtWithdrawal : Option Bool := none) (reading : DeadlineDayReading := .refund)
    (r : RestReading := .civilCode) : Option Bool :=
  mayRetain deadline withdrawal duration (restFlags days r) closedAtWithdrawal reading

/-- review3 r2 第6条反例：投标有效期名义末日是普通周六（非放假日），周一撤销投标。默认读法顺延到
    周一，周一撤销仍在有效期内，可以扣保证金；第85条字面读法周六即末日，周一已过有效期，不得扣。
    所以默认读法在这里对投标人不利，选它是读法选择。 -/
theorem weekendValidityDiverges (cut dur : Nat) :
    let sat := (true, false, false)
    let sun := (true, false, false)
    let mon := (false, false, false)
    mayRetainOn cut (cut + dur + 2) dur [sat, sun, mon] = some true ∧
    mayRetainOn cut (cut + dur + 2) dur [sat, sun, mon] none .refund .holidaysOnly = some false := by
  have a : ¬ cut + dur + 2 < cut := by omega
  have b : ¬ cut + dur + 2 = cut := by omega
  have c : ¬ cut + dur + 2 ≤ cut + dur := by omega
  simp [mayRetainOn, mayRetain, expiry, restFlags, restDay, roll, a, b, c]

/-- The default calendar never ends a period earlier than the literal reading. -/
theorem expiryOnDefaultLater (s n : Nat) (days : List (Bool × Bool × Bool)) (l l' : Nat)
    (h1 : expiryOn s n days .holidaysOnly = some l) (h2 : expiryOn s n days = some l') :
    l ≤ l' := by
  unfold expiryOn expiry at *
  generalize s + n = st at *
  induction days generalizing st with
  | nil => simp [restFlags, roll] at h1
  | cons d rest ih =>
    obtain ⟨w, p, m⟩ := d
    cases p <;> cases w <;> cases m <;>
      simp [restFlags, restDay, roll] at h1 h2 <;>
      first
        | omega
        | exact ih _ h1 h2
        | (subst h1; exact neverShortened _ _ _ h2)
        | (have := neverShortened _ _ _ h2; omega)

end RuleGauge.Tender

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Tender.Time

@[legal_model] def ruleMOF87085 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 85, "条文"⟩,
      "本办法规定按日计算期间的，开始当天不计入，从次日开始计算。期限的最后一日是国家法定节假日的，顺延到节假日后的次日为期限的最后一日。"⟩
    methods := [.literal, .systematic]
    conclusion := "开始日不计末日法定假日顺延"
    scopeNote := "仅剩判断：无；逐年法定节假日与工作日日历外部给出，日历不足返回待定；普通周末是否属\"国家法定节假日\"原文未定，默认含周末（读法选择，律师清单第21条，restDay 可切只算放假日）" }
  (
    @RuleGauge.Tender.roll,
    @RuleGauge.Tender.expiry,
    @RuleGauge.Tender.restDay,
    @RuleGauge.Tender.restFlags,
    @RuleGauge.Tender.expiryOn)

@[legal_model] def ruleMOF87027 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 27, "条文"⟩,
      "采购人或者采购代理机构可以对已发出的招标文件、资格预审文件、投标邀请书进行必要的澄清或者修改，但不得改变采购标的和资格条件。澄清或者修改应当在原公告发布媒体上发布澄清公告。澄清或者修改的内容为招标文件、资格预审文件、投标邀请书的组成部分。澄清或者修改的内容可能影响投标文件编制的，采购人或者采购代理机构应当在投标截止时间至少15日前，以书面形式通知所有获取招标文件的潜在投标人；不足15日的，采购人或者采购代理机构应当顺延提交投标文件的截止时间。澄清或者修改的内容可能影响资格预审申请文件编制的，采购人或者采购代理机构应当在提交资格预审申请文件截止时间至少3日前，以书面形式通知所有获取资格预审文件的潜在投标人；不足3日的，采购人或者采购代理机构应当顺延提交资格预审申请文件的截止时间。"⟩
    methods := [.literal, .systematic]
    conclusion := "变更禁区及20/15/3日联合下界"
    scopeNote := "仅剩判断：澄清或修改是否\"必要\"、内容是否\"可能影响\"投标文件或资格预审申请文件编制" }
  (
    @RuleGauge.Tender.lead,
    @RuleGauge.Tender.earliest,
    @RuleGauge.Tender.qualifiesChange)

@[legal_model] def ruleMOF87022 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 22, "条文"⟩,
      "采购人、采购代理机构一般不得要求投标人提供样品，仅凭书面方式不能准确描述采购需求或者需要对样品进行主观判断以确认是否满足采购需求等特殊情况除外。要求投标人提供样品的，应当在招标文件中明确规定样品制作的标准和要求、是否需要随样品提交相关检测报告、样品的评审方法以及评审标准。需要随样品提交检测报告的，还应当规定检测机构的要求、检测内容等。采购活动结束后，对于未中标人提供的样品，应当及时退还或者经未中标人同意后自行处理；对于中标人提供的样品，应当按照招标文件的规定进行保管、封存，并作为履约验收的参考。"⟩
    methods := [.literal, .systematic]
    conclusion := "无例外不得要求样品；要求样品须载明制作标准、是否需检测报告、评审方法、评审标准四项，需检测报告的再加检测机构要求和检测内容；未中标人样品退还或经同意自行处理，中标人样品保管封存作验收参考"
    scopeNote := "仅剩判断：\"仅凭书面方式不能准确描述采购需求\"或\"需要对样品进行主观判断\"的特殊情况、未中标人样品退还是否\"及时\"" }
  @RuleGauge.Tender.samples

@[legal_model] def ruleMOF87023 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 23, "条文"⟩,
      "投标有效期从提交投标文件的截止之日起算。投标文件中承诺的投标有效期应当不少于招标文件中载明的投标有效期。投标有效期内投标人撤销投标文件的，采购人或者采购代理机构可以不退还投标保证金。"⟩
    methods := [.literal, .systematic]
    conclusion := "期限不得缩短；截止日前撤回不得扣（34、38条）、截止日后至顺延末日撤销可扣；截止当日给出截止时刻前撤回即判不得扣"
    scopeNote := "仅剩判断：无；截止当日截止时刻之后撤销无直接依据（23条从截止之日起算、85条首日不计、34条只管截止前），默认判不得扣（律师清单第20条建议口径，reading := .pending 返回待核），属条文空档非判断；日历外部给出，不足时待核" }
  (
    @RuleGauge.Tender.validity,
    @RuleGauge.Tender.mayRetain,
    @RuleGauge.Tender.mayRetainOn)

@[legal_model] def ruleMOF87024 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 24, "条文"⟩,
      "招标文件售价应当按照弥补制作、邮寄成本的原则确定，不得以营利为目的，不得以招标采购金额作为确定招标文件售价的依据。"⟩
    methods := [.literal, .systematic]
    conclusion := "售价不超过制作加邮寄成本（超出即营利）；定价规则不得随采购金额变化，即使不超成本，按金额比例定价也违反"
    scopeNote := "仅剩判断：售价以外是否另有\"营利目的\"；制作、邮寄成本数额为外部输入" }
  @RuleGauge.Tender.sale

@[legal_model] def ruleMOF87025 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 25, "条文"⟩,
      "招标文件、资格预审文件的内容不得违反法律、行政法规、强制性标准、政府采购政策，或者违反公开透明、公平竞争、公正和诚实信用原则。有前款规定情形，影响潜在投标人投标或者资格预审结果的，采购人或者采购代理机构应当修改招标文件或者资格预审文件后重新招标。"⟩
    methods := [.literal, .systematic]
    conclusion := "文件违法违规且影响投标或资格预审结果的，先修改文件后重新招标；违规但无影响仍是缺陷但本条不要求重招；无违规时影响无意义；与第65条衔接：评标中发现违反国家有关强制性规定的（比本条第1款窄），经采购人或代理机构确认后修改重来，不看影响；只违反政府采购政策或四项原则的仍按本条要有影响"
    scopeNote := "仅剩判断：是否违反法律、行政法规、强制性标准、政府采购政策或四项原则，是否\"影响\"潜在投标人投标或资格预审结果" }
  @RuleGauge.Tender.restartForFile

@[legal_model] def ruleMOF87026 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 26, "条文"⟩,
      "采购人或者采购代理机构可以在招标文件提供期限截止后，组织已获取招标文件的潜在投标人现场考察或者召开开标前答疑会。组织现场考察或者召开答疑会的，应当在招标文件中载明，或者在招标文件提供期限截止后以书面形式通知所有获取招标文件的潜在投标人。"⟩
    methods := [.literal, .systematic]
    conclusion := "现场考察或答疑会须在招标文件提供期限截止后举行；招标文件载明，或截止后书面通知全部获取文件者，漏通知一家即违反；只组织已获取文件者参加"
    scopeNote := "仅剩判断：无；按日计时提供期限最后一日当天无法定先后，返回待定；书面通知送达为事实输入" }
  @RuleGauge.Tender.siteVisit

@[legal_model] def ruleMOF87028 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 28, "条文"⟩,
      "投标截止时间前，采购人、采购代理机构和有关人员不得向他人透露已获取招标文件的潜在投标人的名称、数量以及可能影响公平竞争的有关招标投标的其他情况。"⟩
    methods := [.literal, .systematic]
    conclusion := "投标截止前透露已获取文件者名称或数量任一即违反；其他情况须可能影响公平竞争；截止后不在本条；与第18条衔接：顺延公告本身即表明获取者不足3家"
    scopeNote := "仅剩判断：\"有关人员\"的范围、其他情况是否\"可能影响公平竞争\"；第18条顺延公告与本条的关系原文未处理，只记录（extensionImpliesFewerThanThree）" }
  @RuleGauge.Tender.disclosureRisk

@[legal_model] def ruleMOF87029 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 29, "条文"⟩,
      "采购人、采购代理机构在发布招标公告、资格预审公告或者发出投标邀请书后，除因重大变故采购任务取消情况外，不得擅自终止招标活动。终止招标的，采购人或者采购代理机构应当及时在原公告发布媒体上发布终止公告，以书面形式通知已经获取招标文件、资格预审文件或者被邀请的潜在投标人，并将项目实施情况和采购任务取消原因报告本级财政部门。已经收取招标文件费用或者投标保证金的，采购人或者采购代理机构应当在终止采购活动后5个工作日内，退还所收取的招标文件费用和所收取的投标保证金及其在银行产生的孳息。"⟩
    methods := [.literal, .systematic]
    conclusion := "终止须因重大变故取消任务；原媒体公告、书面通知全部获取文件或被邀请者、报告财政部门；文件费和保证金分别看是否收取、各自在终止后5个工作日内退还，孳息只随保证金退"
    scopeNote := "仅剩判断：是否属\"重大变故\"导致采购任务取消、终止公告是否\"及时\"；孳息数额为外部输入" }
  @RuleGauge.Tender.cancellation

@[legal_model] def ruleMOF87038 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 38, "条文"⟩,
      "投标人在投标截止时间前撤回已提交的投标文件的，采购人或者采购代理机构应当自收到投标人书面撤回通知之日起５个工作日内，退还已收取的投标保证金，但因投标人自身原因导致无法及时退还的除外。采购人或者采购代理机构应当自中标通知书发出之日起5个工作日内退还未中标人的投标保证金，自采购合同签订之日起5个工作日内退还中标人的投标保证金或者转为中标人的履约保证金。采购人或者采购代理机构逾期退还投标保证金的，除应当退还投标保证金本金外，还应当按中国人民银行同期贷款基准利率上浮20％后的利率支付超期资金占用费，但因投标人自身原因导致无法及时退还的除外。"⟩
    methods := [.literal, .systematic]
    conclusion := "三种起算点和逾期费触发"
    scopeNote := "仅剩判断：是否\"因投标人自身原因\"导致无法及时退还；同期贷款基准利率数值与计息年天数为外部输入" }
  (
    @RuleGauge.Tender.trigger,
    @RuleGauge.Tender.returnDeadline,
    @RuleGauge.Tender.owesUsageFee)

end RuleGauge.Sources.Tender.Time

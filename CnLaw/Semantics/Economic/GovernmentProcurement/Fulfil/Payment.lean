-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.Procedure

/-! 《保障中小企业款项支付条例》: 国务院令第802号 (2025-06-01 施行) and the
    earlier 国务院令第728号 (2020-09-01 施行), selected by `PayLaw`.
    A date is a verified ordinal on the stated axis. The 30-day and 60-day payment
    terms are CALENDAR days (自然日): counting starts the day after the start
    date (民法典第201条), and a last day falling on a 法定休假日 moves to the day
    after the rest period ends (民法典第203条, `rollover`); a contract that agrees
    its own counting method (第204条) goes to review. Special payment rules
    require external review. Public bodies and large purchasers are NEVER mapped
    to the same cap. The other day windows in this file (`confirmReceivable`,
    `complaintDays`) are raw ordinal comparisons without the 203 rollover. -/
namespace RuleGauge.Fulfil

/-- Which version of the regulation governs, keyed by the contract signing
    date (see `paymentVersion` in Settlement). `before`: signed before
    2020-09-01, outside both versions. -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive PayLaw where
  | before | ord728 | ord802
  deriving Repr, BEq, DecidableEq

@[legal_model] def PayLaw.inForce : PayLaw → Bool
  | .before => false
  | _ => true

@[legal_model] def PayLaw.is802 : PayLaw → Bool
  | .ord802 => true
  | _ => false

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Payer where
  | agency | institution | fiscalAssociation | privateLarge | stateLarge | military | other
  deriving Repr, BEq, DecidableEq

@[legal_model] def publicClock : Payer → Bool
  | .agency | .institution | .fiscalAssociation => true
  | _ => false

@[legal_model] def largePayer : Payer → Bool
  | .stateLarge | .privateLarge => true
  | _ => false

/-- 802号第2、3条 / 728号第2、3条 (team bodies: 802号第36条, 728号第28条).
    Size is the size when the contract was signed in both versions. -/
@[legal_model] def paymentApplies (payer : Payer) (smeAtSigning : Bool) (law : PayLaw) :=
  law.inForce && smeAtSigning && (publicClock payer || largePayer payer)

@[legal_model] def approvedFunds (approved : Bool) (budget spending : Nat)
    (governmentInvestment financed contractorAdvance : Bool) :=
  approved && decide (spending ≤ budget) &&
  (!governmentInvestment || (financed && !contractorAdvance))

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Start where
  | delivery (day : Nat)
  | settlement (confirmed : Option Nat)
  | inspection (delivered deadline : Nat) (passed : Option Nat) (buyerDelay : Bool)
  | overlapping
  deriving Repr, DecidableEq

/-- Missing confirmation, conflicting chronology and mixed bases need investigation.
    buyerDelay means attributable delay past the agreed deadline, already established. -/
@[legal_model] def paymentStart : Start → Option Nat
  | .delivery day => some day
  | .settlement confirmed => confirmed
  | .overlapping => none
  | .inspection delivery deadline passed buyerDelay =>
    if deadline < delivery then none
    else if buyerDelay then
      if passed.any (· ≤ deadline) then none else some deadline
    else match passed with
      | some d => if d < delivery then none else some d
      | none => none

theorem buyer_delay_no_extension (delivered deadline passed : Nat)
    (h : delivered ≤ deadline) (late : deadline < passed) :
    paymentStart (.inspection delivered deadline (some passed) true) = some deadline ∧
    paymentStart (.inspection delivered deadline none true) = some deadline := by
  simp [paymentStart, Nat.not_lt.mpr h, Nat.not_le.mpr late]

theorem no_fictitious_start :
    paymentStart (.settlement none) = none ∧
    paymentStart (.inspection 0 8 none false) = none ∧ paymentStart .overlapping = none := by
  decide

/-- `ownCounting`: the contract agrees its own way of counting the period
    (民法典第204条 "当事人另有约定"), which this model does not compute. -/
@[legal_model] structure Terms where
  days : Option Nat
  reasonable : Bool
  dependsThirdParty : Bool
  proportionalToThirdParty : Bool
  specialRule : Bool
  ownCounting : Bool
  deriving Repr, DecidableEq

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Deadline where
  | date (day : Nat) | outside | special | invalidTerms | unresolved
  deriving BEq, Repr, DecidableEq

@[legal_model] def publicTerm (d : Option Nat) := d.getD 30

/-- 802号第9条第1、2款 (public 30/≤60; large: reasonable, no third-party condition). -/
@[legal_model] def lengthAllowed (p : Payer) (c : Terms) : Bool :=
  if publicClock p then decide (publicTerm c.days ≤ 60)
  else largePayer p && (!c.days.isSome || c.reasonable) &&
    !c.dependsThirdParty && !c.proportionalToThirdParty

/-- 民法典第203条第1款: a last day on a 法定休假日 becomes the day after the rest
    period ends. `rest` lists the 法定休假日 (weekends and public holidays as
    officially arranged) as ordinals on the same calendar axis; the caller
    supplies it. Fuel `rest.length` covers any run of rest days in the list
    (`rollover_skips_rest`). -/
@[legal_model] def rollover (rest : List Nat) (d : Nat) : Nat :=
  go rest.length d
where
  go : Nat → Nat → Nat
    | 0, d => d
    | n+1, d => if rest.contains d then go n (d+1) else d

attribute [legal_model] rollover.go

theorem rollover_go_ge (rest : List Nat) (n d : Nat) : d ≤ rollover.go rest n d := by
  induction n generalizing d with
  | zero => simp [rollover.go]
  | succ n ih =>
    simp only [rollover.go]
    split
    · exact Nat.le_trans (Nat.le_succ d) (ih (d+1))
    · exact Nat.le_refl d

/-- Rolling over never shortens the period. -/
theorem rollover_ge (rest : List Nat) (d : Nat) : d ≤ rollover rest d :=
  rollover_go_ge rest rest.length d

/-- A working last day is unchanged. -/
theorem rollover_working (rest : List Nat) (d : Nat) (h : rest.contains d = false) :
    rollover rest d = d := by
  have h' : d ∉ rest := by simpa using h
  unfold rollover
  cases rest.length <;> simp [rollover.go, h']

theorem rollover_go_skips (rest : List Nat) : ∀ (k n d : Nat), k ≤ n →
    (∀ i, i < k → rest.contains (d+i) = true) → rest.contains (d+k) = false →
    rollover.go rest n d = d+k
  | 0, n, d, _, _, hk => by
    cases n <;> simp [rollover.go] at hk ⊢ <;> simp [hk]
  | k+1, n+1, d, hn, hs, hk => by
    have h0 : rest.contains d = true := by simpa using hs 0 (Nat.succ_pos k)
    simp only [rollover.go, h0, ite_true]
    have := rollover_go_skips rest k n (d+1) (by omega)
      (fun i hi => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hs (i+1) (by omega))
      (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hk)
    rw [this]; omega

/-- 民法典第203条: if the last day and the following k-1 days are rest days and
    day k is not, the period ends on day k (given the rest list has at least k
    entries, as it must). -/
theorem rollover_skips_rest (rest : List Nat) (d k : Nat) (hk : k ≤ rest.length)
    (hs : ∀ i, i < k → rest.contains (d+i) = true) (hw : rest.contains (d+k) = false) :
    rollover rest d = d+k :=
  rollover_go_skips rest k rest.length d hk hs hw

/-- Term length in calendar days, or the reason there is none.
    Public payers: 802号第9条第1款 = 728号第8条第1款 (30, agreed ≤ 60).
    Large payers under 802: 第9条第2款 (agreed, otherwise 60; no third-party condition).
    Large payers under 728: 第8条第2款 only says "合理约定"; there is no default
    term and no third-party ban, so those cases are unresolved. -/
@[legal_model] def termDays (law : PayLaw) (p : Payer) (c : Terms) : Except Deadline Nat :=
  if publicClock p then
    if publicTerm c.days ≤ 60 then .ok (publicTerm c.days) else .error .invalidTerms
  else if law.is802 then
    if lengthAllowed p c then .ok (c.days.getD 60) else .error .invalidTerms
  else match c.days with
    | none => .error .unresolved
    | some n =>
      if !c.reasonable then .error .invalidTerms
      else if c.dependsThirdParty || c.proportionalToThirdParty then .error .unresolved
      else .ok n

/-- Due date = last day of the term counted from the start (民法典第201条: the
    start day is not counted), moved past rest days (第203条, `rollover`).
    Payment on the due date is on time; interest runs from the day after. -/
@[legal_model] def paymentDue (p : Payer) (smeAtSigning : Bool) (law : PayLaw) (rest : List Nat)
    (c : Terms) (start : Start) : Deadline :=
  if !paymentApplies p smeAtSigning law then .outside
  else if c.specialRule || c.ownCounting then .special
  else match termDays law p c with
    | .error r => r
    | .ok n => match paymentStart start with
      | none => .unresolved
      | some d => .date (rollover rest (d + n))

@[legal_model] def ordinary (days : Option Nat := none) : Terms :=
  ⟨days, true, false, false, false, false⟩

/-- The due date with rest days: never earlier than the plain count, and equal
    to `rollover` of it. -/
theorem agency_due_rolls (law : PayLaw) (inScope : law ≠ .before) (rest : List Nat)
    (days : Option Nat) (d : Nat) (h : publicTerm days ≤ 60) :
    paymentDue .agency true law rest (ordinary days) (.delivery d) =
      .date (rollover rest (d + publicTerm days)) ∧
    d + publicTerm days ≤ rollover rest (d + publicTerm days) := by
  have hl : law.inForce = true := by cases law <;> simp_all [PayLaw.inForce]
  refine ⟨?_, rollover_ge _ _⟩
  simp [paymentDue, paymentApplies, hl, ordinary, publicClock, termDays, paymentStart, h]

theorem agency_cap (law : PayLaw) (inScope : law ≠ .before) (days : Option Nat) (d due : Nat)
    (h : paymentDue .agency true law [] (ordinary days) (.delivery d) = .date due) :
    due = d + publicTerm days ∧ due ≤ d+60 := by
  have hl : law.inForce = true := by cases law <;> simp_all [PayLaw.inForce]
  by_cases ht : publicTerm days ≤ 60
  · rw [(agency_due_rolls law inScope [] days d ht).1, rollover_working [] _ rfl] at h
    injection h with h
    omega
  · have : paymentDue .agency true law [] (ordinary days) (.delivery d) = .invalidTerms := by
      simp [paymentDue, paymentApplies, hl, ordinary, publicClock, termDays, ht]
    rw [this] at h
    contradiction

/-- 第30日 falls on a three-day holiday (days 30–32): paying on day 33, the day
    after the holiday, is on time and bears no interest. The unrolled count
    (due = 30) would have charged three days of interest. -/
theorem holiday_last_day_rolls :
    paymentDue .agency true .ord802 [30,31,32] (ordinary none) (.delivery 0) = .date 33 ∧
    paymentDue .agency true .ord728 [30,31,32] (ordinary none) (.delivery 0) = .date 33 ∧
    paymentDue .agency true .ord802 [6,7,30,31,32] (ordinary none) (.delivery 0) = .date 33 ∧
    paymentDue .agency true .ord802 [6,7] (ordinary none) (.delivery 0) = .date 30 := by decide

theorem own_counting_reviewed (law : PayLaw) (inScope : law ≠ .before) (rest : List Nat)
    (days : Option Nat) (s : Start) :
    paymentDue .agency true law rest {ordinary days with ownCounting := true} s = .special := by
  have hl : law.inForce = true := by cases law <;> simp_all [PayLaw.inForce]
  simp [paymentDue, paymentApplies, hl, ordinary, publicClock]

theorem invalid_not_rounded (law : PayLaw) (inScope : law ≠ .before) (rest : List Nat)
    (d n : Nat) (over : 60 < n) :
    paymentDue .institution true law rest (ordinary (some n)) (.delivery d) = .invalidTerms := by
  have hl : law.inForce = true := by cases law <;> simp_all [PayLaw.inForce]
  simp [paymentDue, paymentApplies, hl, ordinary, publicClock, termDays, publicTerm,
    Nat.not_le.mpr over]

theorem delay_due (delivery deadline passed : Nat) (h : delivery ≤ deadline) (late : deadline < passed) :
    paymentDue .agency true .ord802 [] (ordinary none)
      (.inspection delivery deadline (some passed) true) = .date (deadline + 30) := by
  rw [paymentDue, (buyer_delay_no_extension delivery deadline passed h late).1]
  rfl

theorem distinct_payment_clocks :
    paymentDue .agency true .ord802 [] (ordinary none) (.delivery 0) = .date 30 ∧
    paymentDue .privateLarge true .ord802 [] (ordinary none) (.delivery 0) = .date 60 ∧
    paymentDue .agency true .ord802 [] (ordinary (some 75)) (.delivery 0) = .invalidTerms ∧
    paymentDue .privateLarge true .ord802 [] (ordinary (some 75)) (.delivery 0) = .date 75 := by
  decide

/-- 728号 (contracts signed 2020-09-01 … 2025-05-31): public bodies are on the
    same 30/≤60 clock as under 802, for every term, calendar and start; they are
    no longer "outside the regulation". Only signing before 2020-09-01 is. -/
theorem public_clock_same_728_802 (p : Payer) (pub : publicClock p = true) (sme : Bool)
    (rest : List Nat) (c : Terms) (s : Start) :
    paymentDue p sme .ord728 rest c s = paymentDue p sme .ord802 rest c s := by
  simp [paymentDue, paymentApplies, termDays, pub, PayLaw.inForce]

theorem before_728_outside (p : Payer) (sme : Bool) (rest : List Nat) (c : Terms) (s : Start) :
    paymentDue p sme .before rest c s = .outside := by
  simp [paymentDue, paymentApplies, PayLaw.inForce]

/-- 728号第8条第2款 gives large payers no default term: no agreed term is
    unresolved (802 would give 60), and a third-party condition, not banned
    in 728, is not declared invalid. -/
theorem large_728_no_default (rest : List Nat) (s : Start) :
    paymentDue .privateLarge true .ord728 rest (ordinary none) s = .unresolved ∧
    paymentDue .stateLarge true .ord728 [] {ordinary (some 45) with dependsThirdParty := true}
      (.delivery 0) = .unresolved ∧
    paymentDue .stateLarge true .ord802 [] {ordinary (some 45) with dependsThirdParty := true}
      (.delivery 0) = .invalidTerms ∧
    paymentDue .privateLarge true .ord728 [] (ordinary (some 45)) (.delivery 0) = .date 45 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  simp [paymentDue, paymentApplies, largePayer, publicClock, termDays, ordinary,
    PayLaw.inForce, PayLaw.is802]

theorem cannot_set_back_to_back (p : Payer) (c : Terms) (large : largePayer p = true)
    (bad : c.dependsThirdParty = true ∨ c.proportionalToThirdParty = true) :
    lengthAllowed p c = false := by
  cases p <;> simp [largePayer] at large <;>
    rcases bad with h | h <;> simp [lengthAllowed, publicClock, h]

/-- `pastPrinciple`: paid more than 10 working days after the invoice. 243号第五项 says
"原则上应当自收到发票后10个工作日内", not a hard deadline: this is a deviation to be
explained, not by itself a late payment (第三轮更正：上一版叫 `late`，r3 第8节). -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive MoneyStep where
  | notDue | awaitingInvoice | reviewSequence | expedited | ordinaryWindow | pastPrinciple
  deriving Repr, DecidableEq

/-- 财办库〔2023〕243号第五项："对于满足合同约定支付条件的，采购人原则上应当自收到发票后10个
工作日内将资金支付到合同约定的供应商账户，鼓励…1个工作日内". Working-day ordinals
(`conditionWD`: conditions met; `invoiceWD`: invoice received). It only speeds up payment of
money already due under the contract; it never resets or postpones `paymentDue` (natural
days from delivery or acceptance), which is checked on its own. 243号 applies from 2023-12-08
(`effective243`); this function takes no date. -/
@[legal_model] def invoiceWindow (conditionWD invoiceWD : Option Nat) (paidWD : Nat) : MoneyStep :=
  match conditionWD, invoiceWD with
  | none, _ => .notDue
  | some _, none => .awaitingInvoice
  | some c, some i =>
    if i < c || paidWD < i then .reviewSequence
    else if paidWD ≤ i+1 then .expedited
    else if paidWD ≤ i+10 then .ordinaryWindow else .pastPrinciple

theorem invoice_is_not_statutory :
    invoiceWindow (some 4) (some 20) 25 = .ordinaryWindow ∧
    paymentDue .agency true .ord802 [] (ordinary none) (.delivery 0) = .date 30 ∧
    onTime 0 35 30 = false := by decide

/-- Paying on the 11th working day after the invoice is outside the "原则上" window, not
`late`; the 10th is inside. -/
theorem principle_not_deadline :
    invoiceWindow (some 0) (some 0) 11 = .pastPrinciple ∧
    invoiceWindow (some 0) (some 0) 10 = .ordinaryWindow := by decide

@[legal_model] def paymentClausesOK (method date conditions liability : Bool) :=
  method && date && conditions && liability

@[legal_model] def prepaymentTarget (hasAdvance : Bool) (amount advance : Nat) : Option Bool :=
  if hasAdvance && amount > 0 && advance ≤ amount then some (decide (30*amount ≤ 100*advance)) else none

@[legal_model] def noncashPaymentOK (used clearReasonable forced extended : Bool) :=
  !used || (clearReasonable && !forced && !extended)

/-- 802号第12条: only a law or administrative regulation can make an exception. -/
@[legal_model] def forcedAuditForbidden (p : Payer) (forced legalException : Bool) :=
  (publicClock p || p == .stateLarge) && forced && !legalException

/-- Version-aware form. 728号第11条 also excepted "合同另有约定"; 802号第12条
    dropped that exception. -/
@[legal_model] def forcedAuditForbiddenAt (law : PayLaw) (p : Payer) (forced legalException agreed : Bool) :=
  law.inForce && forcedAuditForbidden p forced legalException &&
    (law.is802 || !agreed)

theorem audit_clause_only_728 :
    forcedAuditForbiddenAt .ord728 .agency true false true = false ∧
    forcedAuditForbiddenAt .ord802 .agency true false true = true ∧
    forcedAuditForbiddenAt .ord728 .agency true false false = true := by decide

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Guarantee where
  | bid | performance | constructionQuality | wage | other
  deriving BEq, Repr, DecidableEq

@[legal_model] def guaranteeOK (construction : Bool) (kind : Guarantee)
    (lawful cashOnly letterOffered letterAccepted due settled : Bool) :=
  (!construction || kind != .other) && lawful && !cashOnly &&
    (!letterOffered || letterAccepted) && (!due || settled)

theorem cash_only_fails (c : Bool) (k : Guarantee) (l offered accepted due settled : Bool) :
    guaranteeOK c k l true offered accepted due settled = false := by simp [guaranteeOK]

@[legal_model] def prohibitedDelay (changedHead internalApproval awaitingFilingOrAudit expresslyAgreed : Bool) :=
  changedHead || internalApproval || (awaitingFilingOrAudit && !expresslyAgreed)

/-- Only the independently performable part is covered by article 15. -/
@[legal_model] def uncontested (amount disputed : Nat) (separable : Bool) : Option Nat :=
  if disputed > amount then none
  else if disputed == 0 || separable then some (amount - disputed) else none

theorem principal_split (a d : Nat) (h : d ≤ a) :
    uncontested a d true = some (a-d) ∧ (a-d)+d = a := by
  simp [uncontested, Nat.not_lt.mpr h, Nat.sub_add_cancel h]

@[legal_model] def confirmReceivable (requested confirmed : Nat) := onTime requested confirmed 30

/-- Rates for comparison must both be annual, scaled by the same positive unit.
    For no agreed rate, return the exact numerator over 10000, without rounding. -/
@[legal_model] def validAnnualRate (lpr : Nat) (agreed : Option Nat) : Bool :=
  match agreed with
  | none => true
  | some rate => decide (lpr ≤ rate)

/-- 802号第17条 = 728号第15条: no agreed rate → 万分之五 per day. `due` is the
    due date AFTER the 民法典第203条 rollover (`paymentDue`), so interest runs from
    the day after the rolled-over last day. Result is over 10000. -/
@[legal_model] def dailyInterestNumerator (principal due paid : Nat) :=
  principal * (paid - due) * 5

theorem no_default_interest_on_time (p d t : Nat) (h : t ≤ d) :
    dailyInterestNumerator p d t = 0 := by simp [dailyInterestNumerator, Nat.sub_eq_zero_of_le h]

theorem daily_increment (p d t : Nat) (h : d ≤ t) :
    dailyInterestNumerator p d (t+1) = dailyInterestNumerator p d t + p*5 := by
  unfold dailyInterestNumerator
  rw [show t+1-d = (t-d)+1 by omega, Nat.mul_add, Nat.mul_one, Nat.add_mul]

theorem cannot_round_daily :
    30 * (1000 * 5 / 10000) = 0 ∧ dailyInterestNumerator 1000 30 60 / 10000 = 15 := by decide

/-- 802号第18条 (public bodies, incl. 第36条 fiscal associations: by 31 March,
    publicly accessible; large firms: in the annual report on the national
    credit publicity system). Payers without this duty (military, other) get
    `none`: no duty, not "non-compliant". -/
@[legal_model] def publicArrearsOK (p : Payer) (beforeMarch31 accessible websiteAnnual truthful : Bool) :
    Option Bool :=
  if publicClock p then some (truthful && beforeMarch31 && accessible)
  else if largePayer p then some (truthful && websiteAnnual)
  else none

theorem no_duty_not_violation (p : Payer) (h : publicClock p = false ∧ largePayer p = false)
    (a b c d : Bool) : publicArrearsOK p a b c d = none := by
  simp [publicArrearsOK, h.1, h.2]

theorem military_not_judged :
    publicArrearsOK .military false false false false = none ∧
    publicArrearsOK .agency false true true true = some false := by decide

@[legal_model] def annualReportingOK (localDepartment institutionOrStateLarge toGovernment toSupervisor : Bool) :=
  (!localDepartment || toGovernment) && (!institutionOrStateLarge || toSupervisor)

@[legal_model] def enterpriseControls (included monitored : Bool) := included && monitored

@[legal_model] structure Complaint where
  contractRelation : Bool
  honest : Bool
  acceptedWD : Nat
  transferredWD : Nat
  received : Nat
  resolved : Nat
  complexOrSpecial : Bool
  approved : Bool
  writtenToComplainant : Bool
  feedbackToAcceptor : Bool
  deriving Repr

@[legal_model] def complaintDays (x : Complaint) := if x.complexOrSpecial && x.approved then 90 else 30

@[legal_model] def paymentComplaintOK (x : Complaint) :=
  x.contractRelation && x.honest && onTime x.acceptedWD x.transferredWD 10 &&
    onTime x.received x.resolved (complaintDays x) && x.writtenToComplainant && x.feedbackToAcceptor

theorem complaint_ceiling (x : Complaint) (h : paymentComplaintOK x = true) :
    x.resolved ≤ x.received + 90 := by
  simp only [paymentComplaintOK, Bool.and_eq_true, onTime_iff, complaintDays] at h
  split at h <;> omega

@[legal_model] def creditAction (debt recognised serious adverse : Bool) : Nat :=
  if !(debt && recognised) then 0 else if serious || adverse then 2 else 1

@[legal_model] def requiresCorrection (pastDue delayInspection forcedNote illegalAudit irregularBond
    improperDelay undisclosed : Bool) :=
  pastDue || delayInspection || forcedNote || illegalAudit || irregularBond ||
    improperDelay || undisclosed

theorem default_not_automatic_blacklist (s a : Bool) :
    creditAction true false s a = 0 := by simp [creditAction]

end RuleGauge.Fulfil

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Fulfil.Payment

@[legal_model] def rulePA037 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 37, "条文"⟩,
      "本条例自2025年6月1日起施行。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第37条为依据，核对款项支付中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  (
    @RuleGauge.Fulfil.PayLaw.inForce,
    @RuleGauge.Fulfil.PayLaw.is802)

@[legal_model] def rulePA009 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 9, "条文"⟩,
      "机关、事业单位从中小企业采购货物、工程、服务，应当自货物、工程、服务交付之日起30日内支付款项；合同另有约定的，从其约定，但付款期限最长不得超过60日。大型企业从中小企业采购货物、工程、服务，应当自货物、工程、服务交付之日起60日内支付款项；合同另有约定的，从其约定，但应当按照行业规范、交易习惯合理约定付款期限并及时支付款项，不得约定以收到第三方付款作为向中小企业支付款项的条件或者按照第三方付款进度比例支付中小企业款项。法律、行政法规或者国家有关规定对本条第一款、第二款付款期限另有规定的，从其规定。合同约定采取履行进度结算、定期结算等结算方式的，付款期限应当自双方确认结算金额之日起算。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第9条为依据，核对款项支付中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。"
    supporting := [
      ⟨⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 10, "条文"⟩,
      "机关、事业单位和大型企业与中小企业约定以货物、工程、服务交付后经检验或者验收合格作为支付中小企业款项条件的，付款期限应当自检验或者验收合格之日起算。合同双方应当在合同中约定明确、合理的检验或者验收期限，并在该期限内完成检验或者验收，法律、行政法规或者国家有关规定对检验或者验收期限另有规定的，从其规定。机关、事业单位和大型企业拖延检验或者验收的，付款期限自约定的检验或者验收期限届满之日起算。"⟩, .relatedProvision, "按付款人、合同、验收与时间轴选择适用分支，旧版与特别规定须另核。"⟩] }
  (
    @RuleGauge.Fulfil.publicClock,
    @RuleGauge.Fulfil.largePayer,
    @RuleGauge.Fulfil.paymentStart,
    @RuleGauge.Fulfil.publicTerm,
    @RuleGauge.Fulfil.lengthAllowed,
    @RuleGauge.Fulfil.rollover,
    @RuleGauge.Fulfil.termDays,
    @RuleGauge.Fulfil.paymentDue,
    @RuleGauge.Fulfil.ordinary,
    @RuleGauge.Fulfil.invoiceWindow,
    @RuleGauge.Fulfil.paymentClausesOK,
    @RuleGauge.Fulfil.prepaymentTarget)

@[legal_model] def rulePA002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 2, "条文"⟩,
      "机关、事业单位和大型企业采购货物、工程、服务支付中小企业款项，应当遵守本条例。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第2条为依据，核对款项支付中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。"
    supporting := [
      ⟨⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 3, "条文"⟩,
      "本条例所称中小企业，是指在中华人民共和国境内依法设立，依据国务院批准的中小企业划分标准确定的中型企业、小型企业和微型企业；所称大型企业，是指中小企业以外的企业。中小企业、大型企业依合同订立时的企业规模类型确定。中小企业与机关、事业单位、大型企业订立合同时，应当主动告知其属于中小企业。"⟩, .relatedProvision, "按付款人、合同、验收与时间轴选择适用分支，旧版与特别规定须另核。"⟩,
      ⟨⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 36, "条文"⟩,
      "部分或者全部使用财政资金的团体组织采购货物、工程、服务支付中小企业款项，参照本条例对机关、事业单位的有关规定执行。军队采购货物、工程、服务支付中小企业款项，按照军队的有关规定执行。"⟩, .relatedProvision, "按付款人、合同、验收与时间轴选择适用分支，旧版与特别规定须另核。"⟩] }
  @RuleGauge.Fulfil.paymentApplies

@[legal_model] def rulePA008 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 8, "条文"⟩,
      "机关、事业单位使用财政资金从中小企业采购货物、工程、服务，应当严格按照批准的预算执行，不得无预算、超预算开展采购。政府投资项目所需资金应当按照国家有关规定确保落实到位，不得由施工单位垫资建设。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第8条为依据，核对款项支付中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  @RuleGauge.Fulfil.approvedFunds

@[legal_model] def rulePA011 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 11, "条文"⟩,
      "机关、事业单位和大型企业使用商业汇票、应收账款电子凭证等非现金支付方式支付中小企业款项的，应当在合同中作出明确、合理约定，不得强制中小企业接受商业汇票、应收账款电子凭证等非现金支付方式，不得利用商业汇票、应收账款电子凭证等非现金支付方式变相延长付款期限。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第11条为依据，核对款项支付中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  @RuleGauge.Fulfil.noncashPaymentOK

@[legal_model] def rulePA012 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 12, "条文"⟩,
      "机关、事业单位和国有大型企业不得强制要求以审计机关的审计结果作为结算依据，法律、行政法规另有规定的除外。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第12条为依据，核对款项支付中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  (
    @RuleGauge.Fulfil.forcedAuditForbidden,
    @RuleGauge.Fulfil.forcedAuditForbiddenAt)

@[legal_model] def rulePA013 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 13, "条文"⟩,
      "除依法设立的投标保证金、履约保证金、工程质量保证金、农民工工资保证金外，工程建设中不得以任何形式收取其他保证金。保证金的收取比例、方式应当符合法律、行政法规和国家有关规定。机关、事业单位和大型企业不得将保证金限定为现金。中小企业以金融机构出具的保函等提供保证的，机关、事业单位和大型企业应当接受。机关、事业单位和大型企业应当依法或者按照合同约定，在保证期限届满后及时与中小企业对收取的保证金进行核算并退还。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第13条为依据，核对款项支付中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  @RuleGauge.Fulfil.guaranteeOK

@[legal_model] def rulePA014 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 14, "条文"⟩,
      "机关、事业单位和大型企业不得以法定代表人或者主要负责人变更，履行内部付款流程，或者在合同未作约定的情况下以等待竣工验收备案、决算审计等为由，拒绝或者迟延支付中小企业款项。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第14条为依据，核对款项支付中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  @RuleGauge.Fulfil.prohibitedDelay

@[legal_model] def rulePA015 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 15, "条文"⟩,
      "机关、事业单位和大型企业与中小企业的交易，部分存在争议但不影响其他部分履行的，对于无争议部分应当履行及时付款义务。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第15条为依据，核对款项支付中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  @RuleGauge.Fulfil.uncontested

@[legal_model] def rulePA016 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 16, "条文"⟩,
      "鼓励、引导、支持商业银行等金融机构增加对中小企业的信贷投放，降低中小企业综合融资成本，为中小企业以应收账款、知识产权、政府采购合同、存货、机器设备等为担保品的融资提供便利。中小企业以应收账款融资的，机关、事业单位和大型企业应当自中小企业提出确权请求之日起30日内确认债权债务关系，支持中小企业融资。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第16条为依据，核对款项支付中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  @RuleGauge.Fulfil.confirmReceivable

@[legal_model] def rulePA017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 17, "条文"⟩,
      "机关、事业单位和大型企业迟延支付中小企业款项的，应当支付逾期利息。双方对逾期利息的利率有约定的，约定利率不得低于合同订立时1年期贷款市场报价利率；未作约定的，按照每日利率万分之五支付逾期利息。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第17条为依据，核对款项支付中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  (
    @RuleGauge.Fulfil.validAnnualRate,
    @RuleGauge.Fulfil.dailyInterestNumerator)

@[legal_model] def rulePA018 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 18, "条文"⟩,
      "机关、事业单位应当于每年3月31日前将上一年度逾期尚未支付中小企业款项的合同数量、金额等信息通过网站、报刊等便于公众知晓的方式公开。大型企业应当将逾期尚未支付中小企业款项的合同数量、金额等信息纳入企业年度报告，依法通过国家企业信用信息公示系统向社会公示。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第18条为依据，核对款项支付中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  (
    @RuleGauge.Fulfil.publicArrearsOK,
    @RuleGauge.Fulfil.annualReportingOK)

@[legal_model] def rulePA019 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 19, "条文"⟩,
      "大型企业应当将保障中小企业款项支付工作情况，纳入企业风险控制与合规管理体系，并督促其全资或者控股子公司及时支付中小企业款项。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第19条为依据，核对款项支付中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  @RuleGauge.Fulfil.enterpriseControls

@[legal_model] def rulePA025 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 25, "条文"⟩,
      "受理投诉部门应当按照“属地管理、分级负责，谁主管谁负责、谁监管谁负责”的原则，自正式受理之日起10个工作日内，按程序将投诉转交有关部门或者地方人民政府指定的部门（以下统称处理投诉部门）处理。处理投诉部门应当自收到投诉材料之日起30日内形成处理结果，以书面形式反馈投诉人，并反馈受理投诉部门。情况复杂或者有其他特殊原因的，经部门负责人批准，可适当延长，但处理期限最长不得超过90日。被投诉人应当配合处理投诉部门工作。处理投诉部门应当督促被投诉人及时反馈情况。被投诉人未及时反馈或者未按规定反馈的，处理投诉部门应当向其发出督办书；收到督办书仍拒不配合的，处理投诉部门可以约谈、通报被投诉人，并责令整改。投诉人应当与被投诉人存在合同关系，不得虚假、恶意投诉。受理投诉部门和处理投诉部门的工作人员，对在履行职责中获悉的国家秘密、商业秘密和个人信息负有保密义务。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第25条为依据，核对款项支付中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  (
    @RuleGauge.Fulfil.complaintDays,
    @RuleGauge.Fulfil.paymentComplaintOK)

@[legal_model] def rulePA026 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 26, "条文"⟩,
      "机关、事业单位和大型企业拖欠中小企业款项依法依规被认定为失信的，受理投诉部门和有关部门按程序将有关失信情况记入相关主体信用记录。情节严重或者造成严重不良社会影响的，将相关信息纳入全国信用信息共享平台和国家企业信用信息公示系统，向社会公示；对机关、事业单位在公务消费、办公用房、经费安排等方面采取必要的限制措施，对大型企业在财政资金支持、投资项目审批、融资获取、市场准入、资质评定、评优评先等方面依法依规予以限制。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第26条为依据，核对款项支付中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  @RuleGauge.Fulfil.creditAction

@[legal_model] def rulePA031 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 31, "条文"⟩,
      "机关、事业单位违反本条例，有下列情形之一的，由其上级机关、主管部门责令改正；拒不改正的，对负有责任的领导人员和直接责任人员依法给予处分：（一）未在规定的期限内支付中小企业货物、工程、服务款项；（二）拖延检验、验收；（三）强制中小企业接受商业汇票、应收账款电子凭证等非现金支付方式，或者利用商业汇票、应收账款电子凭证等非现金支付方式变相延长付款期限；（四）没有法律、行政法规依据，要求以审计机关的审计结果作为结算依据；（五）违法收取保证金，拒绝接受中小企业以金融机构出具的保函等提供保证，或者不及时与中小企业对保证金进行核算并退还；（六）以法定代表人或者主要负责人变更，履行内部付款流程，或者在合同未作约定的情况下以等待竣工验收备案、决算审计等为由，拒绝或者迟延支付中小企业款项；（七）未按照规定公开逾期尚未支付中小企业款项信息。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第31条为依据，核对款项支付中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。"
    supporting := [
      ⟨⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 32, "条文"⟩,
      "机关、事业单位有下列情形之一的，依法追究责任：（一）使用财政资金从中小企业采购货物、工程、服务，未按照批准的预算执行；（二）要求施工单位对政府投资项目垫资建设。"⟩, .relatedProvision, "按付款人、合同、验收与时间轴选择适用分支，旧版与特别规定须另核。"⟩] }
  @RuleGauge.Fulfil.requiresCorrection

end RuleGauge.Sources.Fulfil.Payment

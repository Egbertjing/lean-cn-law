-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.Payment
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.SME

/-! 国务院令第802号 (and 第728号 before 2025-06-01) + 财办库〔2023〕243号.
    The audit date is the end of a calendar day. An `Allocation` is the PRINCIPAL
    part of a payment against this undisputed principal, already matched to this
    tranche. A raw payment must first go to costs, then accrued interest, then
    principal (民法典第561条, unless the parties agreed otherwise); `settle561`
    does that split from raw payments. Avoid mixing disputed sums, other tranches
    and advances. -/
namespace RuleGauge.Fulfil

/-- Version of the payment regulation by CONTRACT SIGNING date: 728号 from
    2020-09-01, 802号 from 2025-06-01. 802号 has no transitional clause; signing
    date is used because both versions fix the SME status at signing (第3条).
    For public payers the choice does not matter (`public_clock_same_728_802`);
    for large payers signed earlier, no agreed term stays unresolved.
    The same choice decides 728号 itself (r3 第13节): a contract signed before 2020-09-01 is
    `.before` (outside the regulation) even if delivery or the payment term falls after;
    728号 has no transitional clause either. This is the 律师清单第39条 question for 728号,
    outside the numbered register. This version uses no switch. -/
@[legal_model] def paymentVersion (dateKey : Nat) : PayLaw :=
  if dateKey < 20200901 then .before
  else if dateKey < 20250601 then .ord728 else .ord802

theorem version_boundaries :
    paymentVersion 20200831 = .before ∧ paymentVersion 20200901 = .ord728 ∧
    paymentVersion 20250531 = .ord728 ∧ paymentVersion 20250601 = .ord802 := by decide

/-- Reverse check of the old `inForce=false → outside`: an agency contract signed
    in 2023 is on the 728号 30-day clock with 万分之五 interest. -/
theorem contract_2023_in_scope :
    paymentDue .agency true (paymentVersion 20230301) [] (ordinary none) (.delivery 0) =
      .date 30 := by decide

@[legal_model] def paymentSME (domestic : Bool) (signedSize : Size) := domestic && signedSize != .large

@[legal_model] def transactionOK (notified fairTerms honest conforming : Bool) :=
  notified && fairTerms && honest && conforming

/-- Government procurement SME benefit exclusions must not be silently
    inserted into the separate definition in the payments regulation. -/
theorem different_size_tests :
    eligibleSize .small true true false = false ∧ paymentSME true .small = true ∧
    paymentApplies .agency (paymentSME true .small) (paymentVersion 20250601) = true := by decide +kernel

@[legal_model] def inspectionOK (clearReasonable special conformsSpecial completedInTime : Bool) :=
  if special then conformsSpecial else clearReasonable && completedInTime

@[legal_model] structure Allocation where
  day : Nat
  amount : Nat
  deriving Repr, DecidableEq

@[legal_model] def allocated (xs : List Allocation) := (xs.map Allocation.amount).sum

@[legal_model] def delayUnits (due : Nat) (xs : List Allocation) :=
  (xs.map (fun x => x.amount * (x.day - due))).sum

@[legal_model] def unitDays (principal due now : Nat) (xs : List Allocation) :=
  delayUnits due xs + (principal - allocated xs) * (now - due)

@[legal_model] def validAllocations (principal now : Nat) (xs : List Allocation) :=
  decide (allocated xs ≤ principal) && xs.all (fun x => decide (0 < x.amount ∧ x.day ≤ now))

/-- Audit the sum of exact principal-day products. No intermediate rounding,
    compounding, agreed interest calculation or effective-day adjudication. -/
@[legal_model] def interestNumerator (principal due now : Nat) (xs : List Allocation) :=
  5 * unitDays principal due now xs

theorem allocation_order (p d n : Nat) {xs ys : List Allocation} (h : xs.Perm ys) :
    interestNumerator p d n xs = interestNumerator p d n ys := by
  simp only [interestNumerator, unitDays, allocated, delayUnits,
    (h.map Allocation.amount).sum_nat, (h.map (fun x => x.amount * (x.day - d))).sum_nat]

theorem same_day_split (p d n t a b : Nat) (xs : List Allocation) :
    interestNumerator p d n (⟨t,a⟩ :: ⟨t,b⟩ :: xs) =
      interestNumerator p d n (⟨t,a+b⟩ :: xs) := by
  simp [interestNumerator, unitDays, allocated, delayUnits, Nat.add_assoc, Nat.add_mul]

theorem unpaid_increment (p d n : Nat) (xs : List Allocation) (hn : d ≤ n) :
    interestNumerator p d (n+1) xs =
      interestNumerator p d n xs + 5 * (p - allocated xs) := by
  unfold interestNumerator unitDays
  rw [show n+1-d = (n-d)+1 by omega, Nat.mul_add (p - allocated xs), Nat.mul_one, ← Nat.add_assoc, Nat.mul_add 5]

theorem single_matches (p d n : Nat) :
    interestNumerator p d n [⟨n,p⟩] = dailyInterestNumerator p d n := by
  simp [interestNumerator, unitDays, delayUnits, allocated, dailyInterestNumerator, Nat.mul_comm]

theorem zero_before_due (p d n : Nat) (xs : List Allocation) (hn : n ≤ d)
    (valid : validAllocations p n xs = true) : interestNumerator p d n xs = 0 := by
  have h : delayUnits d xs = 0 := by
    have dates : ∀ x ∈ xs, x.day ≤ n := by
      simp [validAllocations] at valid
      exact fun x hx => (valid.2 x hx).2
    clear valid
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have h0 := Nat.sub_eq_zero_of_le (Nat.le_trans (dates x (by simp)) hn)
      have hs := ih (fun a ha => dates a (List.mem_cons_of_mem _ ha))
      simp [delayUnits] at hs
      simp [delayUnits, h0, hs]
  simp [interestNumerator, unitDays, h, Nat.sub_eq_zero_of_le hn]

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive AuditDebt where
  | checkDeadline (reason : Deadline)
  | checkDispute | inconsistent
  | exact (undisputed balance overduePrincipal unitDays : Nat)
  deriving Repr, DecidableEq

@[legal_model] def debtAudit (deadline : Deadline) (total disputed : Nat) (separable : Bool)
    (now : Nat) (xs : List Allocation) : AuditDebt :=
  match deadline with
  | .date d =>
    match uncontested total disputed separable with
    | none => if disputed > total then .inconsistent else .checkDispute
    | some p =>
      if !validAllocations p now xs then .inconsistent
      else
        let openAmount := p - allocated xs
        .exact p openAmount (if d < now then openAmount else 0) (unitDays p d now xs)
  | reason => .checkDeadline reason

theorem resolved_balance (d total disputed n p b late days : Nat) (xs : List Allocation)
    (ok : debtAudit (.date d) total disputed true n xs = .exact p b late days) :
    disputed + p = total ∧ allocated xs + b = p ∧ (d < n → late = b) ∧
      (n ≤ d → late = 0) := by
  by_cases hb : total < disputed
  · simp [debtAudit, uncontested, hb] at ok
  · simp [debtAudit, uncontested, hb] at ok
    split at ok
    · contradiction
    · rename_i valid
      simp [validAllocations] at valid
      simp at ok
      split at ok <;> omega

/-- Running state for 民法典第561条: unpaid costs (currency units), accrued
    unpaid interest (numerator over 10000), outstanding principal, and the day up
    to which interest has been accrued. -/
@[legal_model] structure Ledger where
  costs : Nat
  interest : Nat
  principal : Nat
  accrued : Nat
  deriving Repr, DecidableEq

/-- One raw payment, split costs → interest → principal (第561条). Interest
    accrues at 万分之五 per day on outstanding principal from the day after the
    due date (`accrued` starts at the due date). Returns the new state and the
    principal part. `none` (review) when payments are out of order, when the
    payment exceeds what is owed, or when it clears a non-integer interest
    amount (the rounding of interest is a matter of agreement or practice). -/
@[legal_model] def step561 (s : Ledger) (x : Allocation) : Option (Ledger × Nat) :=
  if x.day < s.accrued then none
  else
    let i := s.interest + 5 * s.principal * (x.day - s.accrued)
    let s1 : Ledger := ⟨s.costs, i, s.principal, x.day⟩
    if x.amount ≤ s.costs then some ({s1 with costs := s.costs - x.amount}, 0)
    else
      let a := x.amount - s.costs
      if a * 10000 ≤ i then some ({s1 with costs := 0, interest := i - a * 10000}, 0)
      else if i % 10000 ≠ 0 then none
      else
        let q := a - i / 10000
        if s.principal < q then none
        else some (⟨0, 0, s.principal - q, x.day⟩, q)

/-- Interest comes before principal: a payment with a principal part has
    cleared all costs and all accrued interest, and the parts add up exactly. -/
theorem principal_only_after_interest (s s' : Ledger) (x : Allocation) (q : Nat)
    (h : step561 s x = some (s', q)) (pos : 0 < q) :
    s'.costs = 0 ∧ s'.interest = 0 ∧
    (s.costs + (s.interest + 5 * s.principal * (x.day - s.accrued)) / 10000 + q = x.amount) := by
  unfold step561 at h
  split at h; · contradiction
  simp only at h
  split at h
  · simp at h; omega
  split at h
  · simp at h; omega
  split at h; · contradiction
  split at h; · contradiction
  rename_i h1 h2 h3 h4
  simp at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, rfl, ?_⟩
  omega

/-- Principal allocations from raw payments (in day order). The result feeds
    `debtAudit`/`interestNumerator`; the final ledger keeps unpaid interest. -/
@[legal_model] def settle561 (s : Ledger) : List Allocation → Option (Ledger × List Allocation)
  | [] => some (s, [])
  | x :: xs => match step561 s x with
    | none => none
    | some (s', q) => match settle561 s' xs with
      | none => none
      | some (t, ys) => some (t, if q = 0 then ys else ⟨x.day, q⟩ :: ys)

/-- Payments on or before the due date accrue no interest, so with no costs they
    go to principal unchanged. -/
theorem on_time_all_principal (p d : Nat) (x : Allocation) (hx : x.day = d)
    (pos : 0 < x.amount) (le : x.amount ≤ p) :
    step561 ⟨0, 0, p, d⟩ x = some (⟨0, 0, p - x.amount, d⟩, x.amount) := by
  have nz : ¬ x.amount ≤ 0 := by omega
  have nlt : ¬ p < x.amount := by omega
  have hz : ¬ x.amount * 10000 = 0 := by omega
  simp [step561, hx, nz, nlt, hz]

/-- 4000 on the due day, 6000 on day 50. Under 第561条 the second payment first
    pays the 60 of interest accrued on 6000 over 20 days, so only 5940 reduces
    principal: 60 of principal stays open and keeps bearing interest. Feeding
    the raw 6000 as principal (the old reading) wrongly showed a zero balance. -/
theorem balance_zero_not_timely :
    settle561 ⟨0, 0, 10000, 30⟩ [⟨30,4000⟩,⟨50,6000⟩] =
      some (⟨0, 0, 60, 50⟩, [⟨30,4000⟩,⟨50,5940⟩]) ∧
    debtAudit (.date 30) 12000 2000 true 50 [⟨30,4000⟩,⟨50,5940⟩] =
      .exact 10000 60 60 120000 ∧
    debtAudit (.date 30) 12000 2000 true 50 [⟨30,4000⟩,⟨50,6000⟩] =
      .exact 10000 0 0 120000 ∧
    interestNumerator 10000 30 51 [⟨30,4000⟩,⟨50,5940⟩] =
      interestNumerator 10000 30 50 [⟨30,4000⟩,⟨50,5940⟩] + 5 * 60 ∧
    debtAudit (.date 30) 12000 2000 false 50 [] = .checkDispute := by decide

/-- 40 paid on day 50 only reduces the 100 of accrued interest (20 days on
    10000) to 60; principal stays 10000. Out-of-order payments and a payment
    clearing a fractional interest amount go to review. -/
theorem partial_interest_payment :
    settle561 ⟨0, 0, 10000, 30⟩ [⟨50,40⟩] = some (⟨0, 600000, 10000, 50⟩, []) ∧
    settle561 ⟨0, 0, 10000, 30⟩ [⟨50,40⟩,⟨40,10⟩] = none ∧
    settle561 ⟨0, 0, 10001, 30⟩ [⟨31,100⟩] = none := by decide

theorem future_and_excess_rejected :
    debtAudit (.date 30) 100 0 true 40 [⟨41,100⟩] = .inconsistent ∧
    debtAudit (.date 30) 100 20 true 40 [⟨30,81⟩] = .inconsistent := by decide

/-- Completeness of argument for the ordinary payment clock: an invalid public
    term never silently becomes day 60, and has no fabricated late balance. -/
theorem invalid_debt (law : PayLaw) (inScope : law ≠ .before) (rest : List Nat)
    (t d : Nat) (over : 60 < t) (a b now : Nat) (s : Bool) (xs : List Allocation) :
    debtAudit (paymentDue .institution true law rest (ordinary (some t)) (.delivery d))
      a b s now xs = .checkDeadline .invalidTerms := by
  rw [invalid_not_rounded law inScope rest d t over]
  rfl

theorem cannot_restart_clock (d e a : Nat) (onset : d ≤ e) (delayed : e < a) :
    debtAudit (paymentDue .agency true .ord802 [] (ordinary none) (.inspection d e (some a) true))
      100 40 true (a+30) [] = .exact 60 60 60 (60 * (a-e)) := by
  rw [delay_due d e a onset delayed]
  have hl : e+30 < a+30 := by omega
  simp [debtAudit, uncontested, validAllocations, allocated, hl, unitDays, delayUnits]

/-- 民法典第203条 end to end: day 30 falls in a holiday (30–32); full payment on
    day 33 is on time with no overdue principal or interest. The unrolled due
    date 30 (old model) charged 3 days on 1000. -/
theorem holiday_payment_no_interest :
    debtAudit (paymentDue .agency true .ord802 [30,31,32] (ordinary none) (.delivery 0))
      1000 0 true 33 [⟨33,1000⟩] = .exact 1000 0 0 0 ∧
    debtAudit (.date 30) 1000 0 true 33 [⟨33,1000⟩] = .exact 1000 0 0 3000 := by decide

@[legal_model] def noRetaliation (requestOrComplaint threat reprisal : Bool) :=
  !requestOrComplaint || !(threat || reprisal)

@[legal_model] def oversightAction (weakImplementation seriousArrears : Bool) :=
  (weakImplementation, seriousArrears)

@[legal_model] def complaintsPlatform (accessible national shared : Bool) := accessible && national && shared

@[legal_model] def reminder (feedbackTimelyAndProper receivedLetter stillUncooperative : Bool) :=
  (!feedbackTimelyAndProper, !feedbackTimelyAndProper && receivedLetter && stillUncooperative)

@[legal_model] def auditScope (p : Payer) := publicClock p || p == .stateLarge

@[legal_model] def sizeDispute (disputed applicantLocal countyOrAbove assistanceRequested assisted : Bool) :=
  disputed && applicantLocal && countyOrAbove && (!assistanceRequested || assisted)

@[legal_model] structure PaymentFindings where
  payer : Payer
  correctionGround31 : Bool
  refusal : Bool
  fiscalNoncompliance : Bool
  compelledAdvance : Bool
  arrears : Bool
  adverseImpact : Bool
  unjustifiedAudit : Bool
  annualOmissionOrFalsehood : Bool
  misconduct : Bool
  criminal : Bool
  deriving Repr

@[legal_model] structure Responses where
  correction : Bool
  discipline : Bool
  accountability : Bool
  marketAuthority : Bool
  sanctionReview : Bool
  criminalReferral : Bool
  deriving Repr, DecidableEq

/-- Already in scope, facts attributed to the actor at issue. Routes accumulate.
    Article 31's enumerated trigger set is supplied via requiresCorrection. -/
@[legal_model] def responses (x : PaymentFindings) : Responses :=
  let pub := publicClock x.payer
  let state := x.payer == .stateLarge
  let correction := (pub && x.correctionGround31) || (state && x.unjustifiedAudit)
  ⟨correction, (correction && x.refusal) || (state && x.arrears && x.adverseImpact),
   pub && (x.fiscalNoncompliance || x.compelledAdvance),
   largePayer x.payer && x.annualOmissionOrFalsehood,
   x.misconduct, x.misconduct && x.criminal⟩

theorem discipline_requires_refusal (x : PaymentFindings) (pub : publicClock x.payer = true)
    (disc : (responses x).discipline = true) : x.correctionGround31 = true ∧ x.refusal = true := by
  have ns : (x.payer == .stateLarge) = false := by
    cases hp : x.payer <;> simp [hp, publicClock] at pub <;> rfl
  simpa [responses, pub, ns] using disc

theorem routes_accumulate :
    responses ⟨.stateLarge,false,false,false,false,true,true,true,true,true,false⟩ =
      ⟨true,true,false,true,true,false⟩ := by decide

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive OnlineStage where
  | intent | notice | documents | submissions | guarantees | signing | invoice | payment
  deriving Repr, BEq, DecidableEq

@[legal_model] def digitization (capable secret : Bool) (stages : List OnlineStage) :=
  !capable || secret || [OnlineStage.intent,.notice,.documents,.submissions,.guarantees,
    .signing,.invoice,.payment].all stages.contains

@[legal_model] def financePromotion (sharing support application approval drawdown : Bool) :=
  sharing && support && application && approval && drawdown

end RuleGauge.Fulfil

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Fulfil.Settlement

@[legal_model] def rulePA003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 3, "条文"⟩,
      "本条例所称中小企业，是指在中华人民共和国境内依法设立，依据国务院批准的中小企业划分标准确定的中型企业、小型企业和微型企业；所称大型企业，是指中小企业以外的企业。中小企业、大型企业依合同订立时的企业规模类型确定。中小企业与机关、事业单位、大型企业订立合同时，应当主动告知其属于中小企业。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第3条为依据，核对结算与监督中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。"
    supporting := [
      ⟨⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 37, "条文"⟩,
      "本条例自2025年6月1日起施行。"⟩, .relatedProvision, "按已核定的债权、结算事实与适用版本核对付款、利息及后续监督。"⟩] }
  (
    @RuleGauge.Fulfil.paymentVersion,
    @RuleGauge.Fulfil.paymentSME)

@[legal_model] def rulePA002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 2, "条文"⟩,
      "机关、事业单位和大型企业采购货物、工程、服务支付中小企业款项，应当遵守本条例。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第2条为依据，核对结算与监督中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。"
    supporting := [
      ⟨⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 3, "条文"⟩,
      "本条例所称中小企业，是指在中华人民共和国境内依法设立，依据国务院批准的中小企业划分标准确定的中型企业、小型企业和微型企业；所称大型企业，是指中小企业以外的企业。中小企业、大型企业依合同订立时的企业规模类型确定。中小企业与机关、事业单位、大型企业订立合同时，应当主动告知其属于中小企业。"⟩, .relatedProvision, "按已核定的债权、结算事实与适用版本核对付款、利息及后续监督。"⟩] }
  @RuleGauge.Fulfil.transactionOK

@[legal_model] def rulePA010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 10, "条文"⟩,
      "机关、事业单位和大型企业与中小企业约定以货物、工程、服务交付后经检验或者验收合格作为支付中小企业款项条件的，付款期限应当自检验或者验收合格之日起算。合同双方应当在合同中约定明确、合理的检验或者验收期限，并在该期限内完成检验或者验收，法律、行政法规或者国家有关规定对检验或者验收期限另有规定的，从其规定。机关、事业单位和大型企业拖延检验或者验收的，付款期限自约定的检验或者验收期限届满之日起算。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第10条为依据，核对结算与监督中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  @RuleGauge.Fulfil.inspectionOK

@[legal_model] def rulePA017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 17, "条文"⟩,
      "机关、事业单位和大型企业迟延支付中小企业款项的，应当支付逾期利息。双方对逾期利息的利率有约定的，约定利率不得低于合同订立时1年期贷款市场报价利率；未作约定的，按照每日利率万分之五支付逾期利息。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第17条为依据，核对结算与监督中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  (
    @RuleGauge.Fulfil.allocated,
    @RuleGauge.Fulfil.delayUnits,
    @RuleGauge.Fulfil.unitDays,
    @RuleGauge.Fulfil.validAllocations,
    @RuleGauge.Fulfil.interestNumerator,
    @RuleGauge.Fulfil.debtAudit,
    @RuleGauge.Fulfil.step561,
    @RuleGauge.Fulfil.settle561)

@[legal_model] def rulePA020 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 20, "条文"⟩,
      "机关、事业单位和大型企业及其工作人员不得以任何形式对提出付款请求或者投诉的中小企业及其工作人员进行恐吓、打击报复。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第20条为依据，核对结算与监督中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  @RuleGauge.Fulfil.noRetaliation

@[legal_model] def rulePA021 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 21, "条文"⟩,
      "县级以上人民政府及其有关部门通过监督检查、函询约谈、督办通报、投诉处理等措施，加大对机关、事业单位和大型企业拖欠中小企业款项的清理力度。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第21条为依据，核对结算与监督中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  @RuleGauge.Fulfil.oversightAction

@[legal_model] def rulePA023 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 23, "条文"⟩,
      "省级以上人民政府建立督查制度，对保障中小企业款项支付工作进行监督检查，对政策落实不到位、工作推进不力的部门和地方人民政府主要负责人进行约谈。县级以上人民政府负责中小企业促进工作综合管理的部门对拖欠中小企业款项的机关、事业单位和大型企业，可以进行函询约谈，对情节严重的，予以督办通报，必要时可以会同拖欠单位上级机关、行业主管部门、监管部门联合进行。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第23条为依据，核对结算与监督中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  @RuleGauge.Fulfil.complaintsPlatform

@[legal_model] def rulePA022 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 22, "条文"⟩,
      "县级以上地方人民政府部门应当每年定期将上一年度逾期尚未支付中小企业款项情况按程序报告本级人民政府。事业单位、国有大型企业应当每年定期将上一年度逾期尚未支付中小企业款项情况按程序报其主管部门或者监管部门。县级以上地方人民政府应当每年定期听取本行政区域内保障中小企业款项支付工作汇报，加强督促指导，研究解决突出问题。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第22条为依据，核对结算与监督中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  @RuleGauge.Fulfil.reminder

@[legal_model] def rulePA027 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 27, "条文"⟩,
      "审计机关依法对机关、事业单位和国有大型企业支付中小企业款项情况实施审计监督。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第27条为依据，核对结算与监督中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  @RuleGauge.Fulfil.auditScope

@[legal_model] def rulePA028 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 28, "条文"⟩,
      "国家依法开展中小企业发展环境评估和营商环境评价时，应当将保障中小企业款项支付工作情况纳入评估和评价内容。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第28条为依据，核对结算与监督中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  (
    @RuleGauge.Fulfil.sizeDispute,
    @RuleGauge.Fulfil.responses)

@[legal_model] def rulePA029 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 29, "条文"⟩,
      "国务院负责中小企业促进工作综合管理的部门依据国务院批准的中小企业划分标准，建立企业规模类型测试平台，提供中小企业规模类型自测服务。对中小企业规模类型有争议的，可以向主张为中小企业一方所在地的县级以上地方人民政府负责中小企业促进工作综合管理的部门申请认定。人力资源社会保障、市场监督管理、统计等相关部门应当应认定部门的请求，提供必要的协助。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第29条为依据，核对结算与监督中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  @RuleGauge.Fulfil.digitization

@[legal_model] def rulePA016 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-pa" "保障中小企业款项支付条例", "2025-06-01", 16, "条文"⟩,
      "鼓励、引导、支持商业银行等金融机构增加对中小企业的信贷投放，降低中小企业综合融资成本，为中小企业以应收账款、知识产权、政府采购合同、存货、机器设备等为担保品的融资提供便利。中小企业以应收账款融资的，机关、事业单位和大型企业应当自中小企业提出确权请求之日起30日内确认债权债务关系，支持中小企业融资。"⟩
    methods := [.literal, .systematic]
    conclusion := "以国务院令第802号第16条为依据，核对结算与监督中本组函数列明的条件。"
    scopeNote := "本条定位2025年版。旧版、法定休假日、发票付款及清偿顺序的依据另见函数注释，合同签订日为模型版本选择条件。" }
  @RuleGauge.Fulfil.financePromotion

end RuleGauge.Sources.Fulfil.Settlement

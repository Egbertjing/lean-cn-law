-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.Procedure
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender.Time

namespace RuleGauge.Fulfil

/-! Money is an exact natural number of minor currency units. A zero original
    amount is not in this audit's input domain for a purchase extension. -/

@[legal_model] def bidBondOK (budget bond : Nat) (noncash : Bool) : Bool :=
  noncash && decide (100*bond ≤ 2*budget)

@[legal_model] def performanceBondOK (contract bond : Nat) (noncash : Bool) : Bool :=
  noncash && decide (10*bond ≤ contract)

/-- This checks the quoted procurement document independently of supplier default. -/
@[legal_model] def omittedRequiredBidBond (required submittedAsSpecified : Bool) : Bool :=
  required && !submittedAsSpecified

@[legal_model] def bidRefundOK (won : Bool) (noticeWD signedWD returnedWD : Nat) :=
  onTime (if won then signedWD else noticeWD) returnedWD 5

theorem bid_bond_floor (budget bond : Nat) :
    bidBondOK budget bond true = true ↔ bond ≤ budget / 50 := by
  simp [bidBondOK]
  omega

theorem performance_bond_floor (contract bond : Nat) :
    performanceBondOK contract bond true = true ↔ bond ≤ contract / 10 := by
  simp [performanceBondOK]
  omega

theorem distinct_bond_clocks :
    bidRefundOK true 10 30 35 = true ∧ bidRefundOK false 10 30 35 = false := by decide

/-- A bond of 10 can pass the budget check but exceed the contract cap. -/
theorem bases_not_interchangeable :
    bidBondOK 500 10 true = true ∧ performanceBondOK 99 10 true = false := by decide

@[legal_model] def additionOK (original already extra : Nat) (same unchanged : Bool) : Bool :=
  same && unchanged && decide (0 < original ∧ 0 < extra ∧ 10*(already+extra) ≤ original)

@[legal_model] def supplementOK (original already extra : Nat) (same unchanged during agreed : Bool) : Bool :=
  during && agreed && additionOK original already extra same unchanged

@[legal_model] def remaining (original already : Nat) : Nat := original / 10 - already

theorem addition_capacity (o a x : Nat) (hx : 0 < x) :
    additionOK o a x true true = true ↔ x ≤ remaining o a := by
  simp [additionOK, remaining, hx]
  omega

/-- Commit signed positive additions, refusing to advance the aggregate at a failed gate. -/
@[legal_model] def ledger (original : Nat) : Nat → List Nat → Bool
  | used, [] => decide (10*used ≤ original)
  | used, x :: xs => additionOK original used x true true && ledger original (used+x) xs

theorem ledger_spec (o initial : Nat) (xs : List Nat) :
    ledger o initial xs = true ↔ (∀ x ∈ xs, 0 < x) ∧ 10*(initial+xs.sum) ≤ o := by
  induction xs generalizing initial with
  | nil => simp [ledger]
  | cons x xs ih =>
    simp only [ledger, additionOK, Bool.and_eq_true, decide_eq_true_eq, ih,
      List.forall_mem_cons, List.sum_cons, true_and]
    constructor
    · rintro ⟨⟨_,hx,_⟩,hall,hb⟩
      exact ⟨⟨hx,hall⟩,by omega⟩
    · rintro ⟨⟨hx,hall⟩,hb⟩
      exact ⟨⟨by omega,hx,by omega⟩,hall,by omega⟩

theorem ledger_order (o used : Nat) {xs ys : List Nat} (perm : xs.Perm ys) :
    ledger o used xs = true ↔ ledger o used ys = true := by
  rw [ledger_spec, ledger_spec]
  have hs : xs.sum = ys.sum := by
    induction perm with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap _ _ _ => simp [Nat.add_left_comm]
    | trans _ _ ih jh => exact ih.trans jh
  simp only [hs, perm.mem_iff]

/-- Separate checks can both succeed even when the aggregate request fails. -/
theorem split_attack :
    additionOK 100 0 6 true true = true ∧ additionOK 100 0 5 true true = true ∧
    ledger 100 0 [6,5] = false := by decide

theorem rolling_denominator :
    additionOK 100 10 1 true true = false ∧ additionOK 110 10 1 true true = true := by decide

theorem cap_not_permission :
    additionOK 100 0 10 true true = true ∧ supplementOK 100 0 10 true false true true = false := by
  decide

/-- `forceWindow`: past the thirty-day period but signed within seven days after the
force-majeure cause ended (财办库〔2023〕243号第四项); a lawful, on-time signing.
`pendingDate`: that window would decide the case, but the date of the facts is missing, so
whether 243号 (in force 2023-12-08) applies is unknown — 待人工. -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive SignWindow where
  | timely | forceWindow | late | inconsistent | missingCalendar | pendingDate
  deriving BEq, DecidableEq, Repr

/-- Last day of the 30-day signing period (GPL-046, MOF87-071): the sending day is not
counted, and a holiday last day rolls to the next non-holiday (MOF87-085 "国家法定节假日";
for GPL-046 the Civil Code arts. 201-203 "法定休假日"). `holidaysFromLast` flags each date
from day `sent + 30` in the applicable sense, externally verified. -/
@[legal_model] def signingDeadline (sent : Nat) (holidaysFromLast : List Bool) : Option Nat :=
  Tender.expiry sent 30 holidaysFromLast

/-- 签约末日，按与87号令各期限同一张日历算（律师清单第21条）：`days` 是自第30日起逐日的
(周末, 放假日, 调休上班) 事实，`r` 同 `Tender.restDay`。 -/
@[legal_model] def signingDeadlineOn (sent : Nat) (days : List (Bool × Bool × Bool))
    (r : Tender.RestReading := .civilCode) : Option Nat :=
  Tender.expiryOn sent 30 days r

/-- 日历版与给顺延标记的版本是同一个算法。 -/
theorem signingDeadlineOn_eq (sent : Nat) (days : List (Bool × Bool × Bool)) (r : Tender.RestReading) :
    signingDeadlineOn sent days r = signingDeadline sent (Tender.restFlags days r) := rfl

/-- 例：第30日周六、第31日周日：默认读法签约末日是第32日，只算放假日的读法是第30日。 -/
theorem signingDeadlineOn_weekend :
    signingDeadlineOn 0 [(true, false, false), (true, false, false), (false, false, false)] = some 32 ∧
    signingDeadlineOn 0 [(true, false, false), (true, false, false), (false, false, false)]
      .holidaysOnly = some 30 := by decide

/-- GPL-046 / MOF87-071 alone: the thirty-day period with the MOF87-085 roll. -/
@[legal_model] def signingBase (sent signedDay : Nat) (holidaysFromLast : List Bool) : SignWindow :=
  if signedDay < sent then .inconsistent
  else if signedDay ≤ sent + 30 then .timely
  else match signingDeadline sent holidaysFromLast with
    | some last => if signedDay ≤ last then .timely else .late
    | none => .missingCalendar

/-- GPL-046 / MOF87-071 joined with 财办库〔2023〕243号第四项："采购人因不可抗力原因迟延
签订合同的，应当自不可抗力事由消除之日起7日内完成合同签订事宜"。

`forceEnd`: day the force-majeure cause ended, on the same ordinal axis as `sent`; its
existence and its causing the delay are external findings. `forceEndKey`: the same day as
`yyyymmdd`, deciding whether 243号 applies (the seven-day duty arises when the cause ends;
before 2023-12-08 the window does not exist). `forceHs`: holiday flags from day
`forceEnd + 7` (民法典第203条 roll of a holiday last day); without them a signing after day
`forceEnd + 7` that the window might still cover gives `missingCalendar`, not `late`.

Inside the thirty-day period the result is the plain period's. Past it, signing no later
than the window's last day is `forceWindow` (243号 applies), the plain result (243号 does
not apply), or `pendingDate` (no `forceEndKey`). -/
@[legal_model] def signingWindow243 (forceEndKey : Option Nat) (sent signedDay : Nat)
    (holidaysFromLast : List Bool) (forceEnd : Option Nat) (forceHs : List Bool := []) :
    SignWindow :=
  let base := signingBase sent signedDay holidaysFromLast
  if base = .timely ∨ base = .inconsistent then base
  else match forceEnd with
    | none => base
    | some e =>
      let gate : SignWindow := match forceEndKey with
        | none => .pendingDate
        | some k => if k < effective243 then base else .forceWindow
      if signedDay ≤ e + 7 then gate
      else match Tender.expiry e 7 forceHs with
        | some l => if signedDay ≤ l then gate else base
        | none => if base = .late then
            (match forceEndKey with
              | some k => if k < effective243 then base else .missingCalendar
              | none => .missingCalendar)
          else base

/-- The signing check callers use. No date key is passed, so a force-majeure input that
could decide the case gives `pendingDate` (243号施行日待核); with `forceEnd = none` it is
exactly GPL-046 / MOF87-071 (`signingBase`). Use `signingWindow243` when the date of the
force-majeure end is known.
第三轮更正：上一轮以"法第46条、87号令第71条均无此规定"为由删掉了不可抗力后7日窗口，
理由不成立——出处是财办库〔2023〕243号第四项，已按该项恢复，并只对施行日后适用。 -/
@[legal_model] def signingWindowOn (sent signedDay : Nat) (holidaysFromLast : List Bool)
    (forceEnd : Option Nat) : SignWindow :=
  signingWindow243 none sent signedDay holidaysFromLast forceEnd

/-- The same check with no calendar: within day `sent + 30` it is certainly timely;
beyond that it cannot say late (the 30th day may be a holiday), so `missingCalendar`;
a supplied force-majeure end covering the day gives `pendingDate` as in `signingWindowOn`. -/
@[legal_model] def signingWindow (sent signedDay : Nat) (forceEnd : Option Nat) : SignWindow :=
  if signedDay < sent then .inconsistent
  else if signedDay ≤ sent + 30 then .timely
  else match forceEnd with
    | some e => if signedDay ≤ e + 7 then .pendingDate else .missingCalendar
    | none => .missingCalendar

theorem signingWindow_noCalendar (sent signedDay : Nat) (forceEnd : Option Nat) :
    signingWindow sent signedDay forceEnd = signingWindowOn sent signedDay [] forceEnd := by
  by_cases hr : signedDay < sent
  · cases forceEnd <;> simp [signingWindow, signingWindowOn, signingWindow243, signingBase, hr]
  by_cases h : signedDay ≤ sent + 30
  · cases forceEnd <;> simp [signingWindow, signingWindowOn, signingWindow243, signingBase, hr, h]
  cases forceEnd with
  | none => simp [signingWindow, signingWindowOn, signingWindow243, signingBase, signingDeadline,
      Tender.expiry, Tender.roll, hr, h]
  | some e =>
    by_cases w : signedDay ≤ e + 7 <;>
      simp [signingWindow, signingWindowOn, signingWindow243, signingBase, signingDeadline,
        Tender.expiry, Tender.roll, hr, h, w]

theorem ordinary_signing (sent signedDay : Nat) :
    signingWindow sent signedDay none = .timely ↔ sent ≤ signedDay ∧ signedDay ≤ sent + 30 := by
  by_cases hr : signedDay < sent <;> by_cases h : signedDay ≤ sent + 30 <;>
    simp [signingWindow, hr, h] <;> omega

/-- Without a force-majeure input the check is GPL-046 / MOF87-071 alone. -/
theorem no_force_input (forceEndKey : Option Nat) (sent signedDay : Nat) (hs fhs : List Bool) :
    signingWindow243 forceEndKey sent signedDay hs none fhs = signingBase sent signedDay hs ∧
    signingWindowOn sent signedDay hs none = signingBase sent signedDay hs := by
  simp only [signingWindowOn, signingWindow243]
  constructor <;> (split <;> rfl)

/-- The plain period never calls a signing on or after the sending day inconsistent. -/
theorem signingBase_consistent (sent signedDay : Nat) (hs : List Bool) (h : sent ≤ signedDay) :
    signingBase sent signedDay hs ≠ .inconsistent := by
  have nr : ¬ signedDay < sent := by omega
  unfold signingBase
  by_cases a : signedDay ≤ sent + 30
  · simp [nr, a]
  · cases e : signingDeadline sent hs with
    | none => simp [nr, a]
    | some l => by_cases w : signedDay ≤ l <;> simp [nr, a, w]

/-- With a calendar: timely exactly up to the rolled last day. -/
theorem signing_on_timely (sent signedDay : Nat) (hs : List Bool) :
    signingWindowOn sent signedDay hs none = .timely ↔ sent ≤ signedDay ∧
      (signedDay ≤ sent + 30 ∨ ∃ l, signingDeadline sent hs = some l ∧ signedDay ≤ l) := by
  rw [(no_force_input none sent signedDay hs []).2]
  unfold signingBase
  by_cases hr : signedDay < sent
  · simp [hr]; try omega
  by_cases h : signedDay ≤ sent + 30
  · simp [hr, h]; try omega
  cases e : signingDeadline sent hs with
  | none => simp [hr, h]; try omega
  | some l =>
    by_cases w : signedDay ≤ l
    · simp [hr, h, w]; try omega
    · simp [hr, h, w]; try omega

/-- MOF87-085: a holiday 30th day rolls; signing on the next day is timely, the day
after is late. Before this fix day `sent + 31` was always `.late`. -/
theorem holiday_30th_signing (sent : Nat) :
    signingWindowOn sent (sent + 31) [true, false] none = .timely ∧
    signingWindowOn sent (sent + 32) [true, false] none = .late := by
  have a : ¬ sent + 32 < sent := by omega
  have b : ¬ sent + 1 ≤ sent := by omega
  simp [signingWindowOn, signingWindow243, signingBase, signingDeadline, Tender.expiry,
    Tender.roll, a, b]

theorem signing_needs_calendar (sent : Nat) :
    signingWindowOn sent (sent + 31) [] none = .missingCalendar ∧
    signingWindow sent (sent + 31) none = .missingCalendar := by
  simp [signingWindowOn, signingWindow243, signingBase, signingWindow, signingDeadline,
    Tender.expiry, Tender.roll]

/-- 243号第四项的窗口（施行日后）：凡在不可抗力消除后第7日以内签约、又不早于通知书发出日的，
都不判晚签——无论30日期限是否已过、日历是否给全。 -/
theorem force_window_243 (k sent signedDay e : Nat) (hs fhs : List Bool)
    (hk : effective243 ≤ k) (hsent : sent ≤ signedDay) (hw : signedDay ≤ e + 7) :
    signingWindow243 (some k) sent signedDay hs (some e) fhs = .timely ∨
    signingWindow243 (some k) sent signedDay hs (some e) fhs = .forceWindow := by
  have nk : ¬ k < effective243 := by omega
  have c := signingBase_consistent sent signedDay hs hsent
  cases hb : signingBase sent signedDay hs <;> simp_all [signingWindow243]

/-- 施行日前消除的不可抗力不产生7日窗口：结果与法第46条本身相同。 -/
theorem force_window_not_before_243 (k sent signedDay e : Nat) (hs fhs : List Bool)
    (hk : k < effective243) :
    signingWindow243 (some k) sent signedDay hs (some e) fhs = signingBase sent signedDay hs := by
  cases hb : signingBase sent signedDay hs <;> simp [signingWindow243, hb, hk] <;>
    (try split) <;> (try split) <;> simp_all

/-- 反例（r3 第1节）：通知第0日发出，第30日为工作日，不可抗力第30日消除，第35日签约。
修前 `signingWindowOn 0 35 [false] (some 30) = .late`；按243号（2024年消除）为按时，
2023-12-01消除（施行前）仍为晚签，日期未给为待核。第38日超出7日窗口，仍为晚签。 -/
theorem force_window_cases :
    signingWindow243 (some 20240115) 0 35 [false] (some 30) = .forceWindow ∧
    signingWindow243 (some 20231201) 0 35 [false] (some 30) = .late ∧
    signingWindowOn 0 35 [false] (some 30) = .pendingDate ∧
    signingWindow243 (some 20240115) 0 38 [false] (some 30) [false] = .late ∧
    signingWindow243 (some 20240115) 0 38 [false] (some 30) [true, false] = .forceWindow ∧
    signingWindow243 (some 20240115) 0 38 [false] (some 30) = .missingCalendar ∧
    signingBase 0 35 [false] = .late := by decide

/-- 条例第13条"规定的时间"（委托协议或采购文件约定的签约末日 `stipulated`）与法第46条衔接
（律师清单第50条默认口径）：约定日不晚于第30日的照约定；晚于第30日的，以法定签约末日为准——
第30日，逢节假日按87号令第85条顺延（与 `signingDeadline`、`signingWindowOn` 同一算法）；
约定日在第30日之后而日历未给全的，`none`（待人工）。 -/
@[legal_model] def cap46 (sent stipulated : Nat) (hs : List Bool) : Option Nat :=
  if stipulated ≤ sent + 30 then some stipulated
  else (signingDeadline sent hs).map (min stipulated)

/-- 截后的日期既不晚于约定，也不晚于法定签约末日（含顺延）；且只要约定日在法定末日以内就照约定。 -/
theorem cap46_spec (sent d c : Nat) (hs : List Bool) (h : cap46 sent d hs = some c) :
    c ≤ d ∧ (c ≤ sent + 30 ∨ ∃ l, signingDeadline sent hs = some l ∧ c ≤ l) := by
  unfold cap46 at h
  by_cases a : d ≤ sent + 30
  · simp [a] at h; omega
  · cases e : signingDeadline sent hs with
    | none => simp [a, e] at h
    | some l =>
      simp [a, e] at h
      exact ⟨by omega, .inr ⟨l, rfl, by omega⟩⟩

/-- 截后的日期签约，按 `signingWindowOn` 一定按时：两处用同一个顺延后的末日。 -/
theorem cap46_timely (sent d c : Nat) (hs : List Bool) (h : cap46 sent d hs = some c)
    (hc : sent ≤ c) : signingWindowOn sent c hs none = .timely :=
  (signing_on_timely sent c hs).mpr ⟨hc, (cap46_spec sent d c hs h).2⟩

/-- r7 第6节反例：第30日周六、第31日周日，约定第32日（周一）。顺延后末日是第32日，约定不被截短；
上一版截到第30日，第32日签约被判违反。日历缺时为待人工。 -/
theorem cap46_rolls :
    cap46 0 32 [true, true, false] = some 32 ∧ cap46 0 33 [true, true, false] = some 32 ∧
    cap46 0 31 [false] = some 30 ∧ cap46 0 31 [] = none := by decide

@[legal_model] structure ContractForm where
  equalVoluntary : Bool
  signedViaAgent : Bool
  powerAttached : Bool
  written : Bool
  procurementTermsKept : Bool
  bidTermsKept : Bool
  demandUnreasonable : Bool
  deriving Repr

@[legal_model] def formOK (x : ContractForm) : Bool :=
  x.equalVoluntary && (!x.signedViaAgent || x.powerAttached) && x.written &&
    x.procurementTermsKept && x.bidTermsKept && !x.demandUnreasonable

theorem agent_needs_power (x : ContractForm) (agent : x.signedViaAgent = true)
    (noPower : x.powerAttached = false) : formOK x = false := by
  simp [formOK, agent, noPower]

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Term where
  | partiesAddress | subject | quantity | quality | price | timePlaceManner
  | acceptance | breach | dispute
  deriving BEq, DecidableEq, Repr

@[legal_model] def termsOK (terms : List Term) : Bool :=
  [Term.partiesAddress, .subject, .quantity, .quality, .price, .timePlaceManner,
    .acceptance, .breach, .dispute].all (fun t => terms.contains t)

/-- GPL-044: an unwritten contract never passes the form check. -/
theorem unwritten_fails (x : ContractForm) (h : x.written = false) : formOK x = false := by
  simp [formOK, h]

/-- MOF87-072: missing any one of the nine listed items fails the check. -/
theorem termsOK_missing (terms : List Term) (t : Term)
    (listed : t ∈ [Term.partiesAddress, .subject, .quantity, .quality, .price,
      .timePlaceManner, .acceptance, .breach, .dispute])
    (absent : terms.contains t = false) : termsOK terms = false := by
  simp only [termsOK, List.all_eq_false]
  exact ⟨t, listed, by simp [absent]⟩

@[legal_model] def filingOK (signedWD filedWD : Nat) (supervisor relevant : Bool) : Bool :=
  onTime signedWD filedWD 7 && supervisor && relevant

/-- A confidential clause must not suppress unrelated public clauses. -/
@[legal_model] def postedOK (signedWD postedWD : Nat)
    (designated hasPublicPart allPublicPosted protectedLeaked : Bool) :=
  !protectedLeaked && (!hasPublicPart || (designated && allPublicPosted && onTime signedWD postedWD 2))

@[legal_model] def changePostedOK (changedWD postedWD : Nat) (designated hasPublicPart allPublicPosted
    protectedLeaked originalLink clauseNumbers text dates : Bool) :=
  postedOK changedWD postedWD designated hasPublicPart allPublicPosted protectedLeaked &&
    (!hasPublicPart || (originalLink && clauseNumbers && text && dates))

theorem distinct_filing_clocks :
    filingOK 4 11 true true = true ∧ postedOK 4 11 true true true false = false := by decide

theorem blanket_secrecy_fails (s d : Nat) :
    postedOK s d true true false false = false := by simp [postedOK]

@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive RefusalChoice where
  | nextCandidate | restart | bypass
  deriving Repr, DecidableEq, BEq

@[legal_model] def refusalOK (refused : Bool) (choice : RefusalChoice) (nextAvailable : Bool) :=
  refused && match choice with
    | .nextCandidate => nextAvailable
    | .restart => true
    | .bypass => false

@[legal_model] def subcontractOK (used approved lawful primeFull subScope : Bool) :=
  !used || (approved && lawful && primeFull && subScope)

theorem no_dilution (approved lawful sub : Bool) :
    subcontractOK true approved lawful false sub = false := by simp [subcontractOK]

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Action where
  | continueWork | modify | suspend | terminate
  deriving Repr, BEq, DecidableEq

/-- GPL-050. `danger`: continuing would harm state or public interest (judgment).
`unauthorized`: the change, suspension or termination is "擅自" — an external finding that
it lacks a basis in the 政府采购法 (财办库〔2023〕243号第一项 "依照政府采购法确需变更");
the parties' mutual consent alone does not settle it (see `Deepen.Contract.gpl50`). -/
@[legal_model] def actionOK (danger unauthorized : Bool) (a : Action) :=
  if a == .continueWork then !danger else !unauthorized

@[legal_model] def faultLiability (danger buyerFault supplierFault : Bool) : Bool × Bool :=
  (danger && buyerFault, danger && supplierFault)

theorem unsafe_continuation (unauthorized : Bool) :
    actionOK true unauthorized .continueWork = false := by cases unauthorized <;> decide

@[legal_model] structure Acceptance where
  organized : Bool
  timely : Bool
  large : Bool
  complexProject : Bool
  accreditedInvited : Bool
  signedByAll : Bool
  report : Bool
  checkList : List Nat
  documented : List Nat
  publicService : Bool
  usersInvited : Bool
  userOpinion : Bool
  publicResult : Bool
  thirdPartyParticipated : Bool
  opinionsFiled : Bool
  deriving Repr

@[legal_model] def acceptanceOK (a : Acceptance) : Bool :=
  a.organized && a.timely && (!(a.large || a.complexProject) || a.accreditedInvited) &&
    a.signedByAll && a.report && !a.checkList.isEmpty && a.checkList.all (fun i => a.documented.contains i) &&
    (!a.publicService || (a.usersInvited && a.userOpinion && a.publicResult)) &&
    (!a.thirdPartyParticipated || a.opinionsFiled)

theorem acceptance_items (a : Acceptance) (h : acceptanceOK a = true) :
    ∀ i ∈ a.checkList, i ∈ a.documented := by
  simp only [acceptanceOK, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact h.1.1.2

theorem public_service_gate (a : Acceptance) (pub : a.publicService = true)
    (miss : a.publicResult = false) : acceptanceOK a = false := by
  simp [acceptanceOK, pub, miss]

@[legal_model] def performanceOK (managed performed paid breach timelyResponse accountability : Bool) :=
  managed && performed && paid && (!breach || (timelyResponse && accountability))

@[legal_model] def treasuryOK (contractDue withinTerms nationalRules : Bool) :=
  nationalRules && (!contractDue || withinTerms)

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive FilePart where
  | project | finances | method | methodReason | selection | award | abort | nonTender
  deriving BEq, DecidableEq, Repr

/-- Protected schedule in full calendar years. Expiry does not license destruction. -/
@[legal_model] def archiveOK (years : Nat) (openTender failed nonTender electronic electronicIntact
    authentic complete protectedFiles : Bool) (parts : List FilePart) : Bool :=
  decide (15 ≤ years) && authentic && complete && protectedFiles &&
  (!electronic || electronicIntact) &&
  [FilePart.project, .finances, .method, .selection, .award].all parts.contains &&
  (openTender || parts.contains .methodReason) && (!failed || parts.contains .abort) &&
  (!nonTender || parts.contains .nonTender)

theorem archive_floor (y : Nat) (o f n e i a c p : Bool) (l : List FilePart)
    (h : archiveOK y o f n e i a c p l = true) : 15 ≤ y := by
  simp only [archiveOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1

end RuleGauge.Fulfil

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Fulfil.Contract

@[legal_model] def ruleGPR033 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 33, "条文"⟩,
      "招标文件要求投标人提交投标保证金的，投标保证金不得超过采购项目预算金额的2%。投标保证金应当以支票、汇票、本票或者金融机构、担保机构出具的保函等非现金形式提交。投标人未按照招标文件要求提交投标保证金的，投标无效。采购人或者采购代理机构应当自中标通知书发出之日起5个工作日内退还未中标供应商的投标保证金，自政府采购合同签订之日起5个工作日内退还中标供应商的投标保证金。竞争性谈判或者询价采购中要求参加谈判或者询价的供应商提交保证金的，参照前两款的规定执行。"⟩
    methods := [.literal, .systematic]
    conclusion := "非现金、预算2%、无效触发、分类退还五工作日；逐家退还：未中标者自通知书发出、中标者自合同签订起5个工作日"
    scopeNote := "仅剩判断：提交形式是否属非现金形式（“等”字开放）、谈判询价中“参照”前两款时的对应；是否按招标文件要求提交为事实" }
  (
    @RuleGauge.Fulfil.bidBondOK,
    @RuleGauge.Fulfil.omittedRequiredBidBond,
    @RuleGauge.Fulfil.bidRefundOK)

@[legal_model] def ruleGPR048 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 48, "条文"⟩,
      "采购文件要求中标或者成交供应商提交履约保证金的，供应商应当以支票、汇票、本票或者金融机构、担保机构出具的保函等非现金形式提交。履约保证金的数额不得超过政府采购合同金额的10%。"⟩
    methods := [.literal, .systematic]
    conclusion := "非现金且不超采购合同额10%"
    scopeNote := "限采购文件要求提交时" }
  (
    @RuleGauge.Fulfil.performanceBondOK,
    @RuleGauge.Fulfil.performanceOK)

@[legal_model] def ruleGPL049 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 49, "条文"⟩,
      "政府采购合同履行中，采购人需追加与合同标的相同的货物、工程或者服务的，在不改变合同其他条款的前提下，可以与供应商协商签订补充合同，但所有补充合同的采购金额不得超过原合同采购金额的百分之十。"⟩
    methods := [.literal, .systematic]
    conclusion := "同标的履行期协商且条款不变并累计不超过原额10%"
    scopeNote := "普通路径正金额；应急特例另审" }
  (
    @RuleGauge.Fulfil.additionOK,
    @RuleGauge.Fulfil.supplementOK,
    @RuleGauge.Fulfil.remaining,
    @RuleGauge.Fulfil.ledger)

@[legal_model] def ruleGPL046 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 46, "条文"⟩,
      "采购人与中标、成交供应商应当在中标、成交通知书发出之日起三十日内，按照采购文件确定的事项签订政府采购合同。中标、成交通知书对采购人和中标、成交供应商均具有法律效力。中标、成交通知书发出后，采购人改变中标、成交结果的，或者中标、成交供应商放弃中标、成交项目的，应当依法承担法律责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "通知发出后30日（首日不计、末日法定休假日顺延）及依采购文件签约；与财办库〔2023〕243号第四项衔接：2023-12-08起消除的不可抗力致迟延签约的，消除后7日内签约按时（第7日逢休假日顺延），施行前消除的不适用，消除日期缺时待核；按采购文件确定事项签约；通知发出后改变结果或放弃的一方担责"
    scopeNote := "仅剩判断：合同与采购文件不同处是否实质性、是否确因不可抗力迟延、法律责任的具体内容；法定休假日日历外部给出；243号第四项的适用以不可抗力消除日判断（原文未写以哪个日期为准，解释选择）；本条对改变结果、放弃中标未加“违法”“无正当理由”限定，与87号令第70条宽窄不一（gpl46_vs_mof70）"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 71, "条文"⟩,
      "采购人应当自中标通知书发出之日起30日内，按照招标文件和中标人投标文件的规定，与中标人签订书面合同。所签订的合同不得对招标文件确定的事项和中标人投标文件作实质性修改。采购人不得向中标人提出任何不合理的要求作为签订合同的条件。"⟩, .companionNorm, "书面、通知起30日（末日按85条顺延）、实质不变和无不合理条件；招标文件和投标文件确定的事项逐项照搬或经认定非实质改动；2023-12-08起另有财办库〔2023〕243号第四项不可抗力消除后7日签约窗口"⟩] }
  (
    @RuleGauge.Fulfil.signingDeadline,
    @RuleGauge.Fulfil.signingDeadlineOn,
    @RuleGauge.Fulfil.signingBase,
    @RuleGauge.Fulfil.signingWindow243,
    @RuleGauge.Fulfil.signingWindowOn,
    @RuleGauge.Fulfil.signingWindow,
    @RuleGauge.Fulfil.cap46)

@[legal_model] def ruleGPL043 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 43, "条文"⟩,
      "政府采购合同适用合同法。采购人和供应商之间的权利和义务，应当按照平等、自愿的原则以合同方式约定。采购人可以委托采购代理机构代表其与供应商签订政府采购合同。由采购代理机构以采购人名义签订合同的，应当提交采购人的授权委托书，作为合同附件。"⟩
    methods := [.literal, .systematic]
    conclusion := "平等自愿及代理签约附授权；所引合同法按事实日期分段：2003-01-01前不适用，2020-12-31前合同法（跨2021-01-01的持续事实走民法典时间效力，待人工），2021-01-01起按民法典（gpl43Law，与87号令第73条的mof73Law一致）"
    scopeNote := "仅剩判断：是否平等自愿；跨2021-01-01持续的事实适用哪部法（民法典时间效力规定）返回待人工；旧读法gpl43Referral在2021年后仍返回未解决，默认以gpl43Law为准；代理机构以自己名义签约原文未规定，返回 none"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 44, "条文"⟩,
      "政府采购合同应当采用书面形式。"⟩, .relatedProvision, "合同书面性"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 46, "条文"⟩,
      "采购人与中标、成交供应商应当在中标、成交通知书发出之日起三十日内，按照采购文件确定的事项签订政府采购合同。中标、成交通知书对采购人和中标、成交供应商均具有法律效力。中标、成交通知书发出后，采购人改变中标、成交结果的，或者中标、成交供应商放弃中标、成交项目的，应当依法承担法律责任。"⟩, .relatedProvision, "通知发出后30日（首日不计、末日法定休假日顺延）及依采购文件签约；与财办库〔2023〕243号第四项衔接：2023-12-08起消除的不可抗力致迟延签约的，消除后7日内签约按时（第7日逢休假日顺延），施行前消除的不适用，消除日期缺时待核；按采购文件确定事项签约；通知发出后改变结果或放弃的一方担责"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 71, "条文"⟩,
      "采购人应当自中标通知书发出之日起30日内，按照招标文件和中标人投标文件的规定，与中标人签订书面合同。所签订的合同不得对招标文件确定的事项和中标人投标文件作实质性修改。采购人不得向中标人提出任何不合理的要求作为签订合同的条件。"⟩, .companionNorm, "书面、通知起30日（末日按85条顺延）、实质不变和无不合理条件；招标文件和投标文件确定的事项逐项照搬或经认定非实质改动；2023-12-08起另有财办库〔2023〕243号第四项不可抗力消除后7日签约窗口"⟩] }
  @RuleGauge.Fulfil.formOK

@[legal_model] def ruleMOF87072 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 72, "条文"⟩,
      "政府采购合同应当包括采购人与中标人的名称和住所、标的、数量、质量、价款或者报酬、履行期限及地点和方式、验收要求、违约责任、解决争议的方法等内容。"⟩
    methods := [.literal, .systematic]
    conclusion := "九类主要合同内容齐全"
    scopeNote := "条款质量及需求附加要求另核" }
  @RuleGauge.Fulfil.termsOK

@[legal_model] def ruleGPL047 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 47, "条文"⟩,
      "政府采购项目的采购合同自签订之日起七个工作日内，采购人应当将合同副本报同级政府采购监督管理部门和有关部门备案。"⟩
    methods := [.literal, .systematic]
    conclusion := "签订后七工作日副本双报"
    scopeNote := "主管及有关部门身份外验" }
  @RuleGauge.Fulfil.filingOK

@[legal_model] def ruleGPR050 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 50, "条文"⟩,
      "采购人应当自政府采购合同签订之日起2个工作日内，将政府采购合同在省级以上人民政府财政部门指定的媒体上公告，但政府采购合同中涉及国家秘密、商业秘密的内容除外。"⟩
    methods := [.literal, .systematic]
    conclusion := "分离保密内容后签订两工作日内指定媒体公告"
    scopeNote := "保密定性和可分性外验" }
  (
    @RuleGauge.Fulfil.postedOK,
    @RuleGauge.Fulfil.changePostedOK)

@[legal_model] def ruleGPR049 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 49, "条文"⟩,
      "中标或者成交供应商拒绝与采购人签订合同的，采购人可以按照评审报告推荐的中标或者成交候选人名单排序，确定下一候选人为中标或者成交供应商，也可以重新开展政府采购活动。"⟩
    methods := [.literal, .systematic]
    conclusion := "中标、成交供应商拒签后只能按评审报告排序确定下一候选人（跳过同样拒签者）或重新开展采购"
    scopeNote := "拒签事实与评审报告排序外部给出；下一候选人资格是否仍有效另审" }
  @RuleGauge.Fulfil.refusalOK

@[legal_model] def ruleGPL048 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 48, "条文"⟩,
      "经采购人同意，中标、成交供应商可以依法采取分包方式履行合同。政府采购合同分包履行的，中标、成交供应商就采购项目和分包项目向采购人负责，分包供应商就分包项目承担责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "采购人同意、依法分包及双层责任；中标供应商对全部项目（含分包部分）向采购人负责，分包供应商只对其分包部分负责"
    scopeNote := "仅剩判断：分包是否“依法”（分包范围、资质等）、责任的具体内容" }
  @RuleGauge.Fulfil.subcontractOK

@[legal_model] def ruleGPL050 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 50, "条文"⟩,
      "政府采购合同的双方当事人不得擅自变更、中止或者终止合同。政府采购合同继续履行将损害国家利益和社会公共利益的，双方当事人应当变更、中止或者终止合同。有过错的一方应当承担赔偿责任，双方都有过错的，各自承担相应的责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "禁止擅自处理及公共利益危险、各自过错；有损公共利益时不得继续履行，双方变更中止终止合规；无损害时单方变更违法"
    scopeNote := "仅剩判断：继续履行是否损害国家利益和社会公共利益、过错认定、赔偿数额；两种情形原文未定、返回 none：一方单方变更有损公共利益的合同（介于“不得擅自”与“应当变更”之间，默认口径见gpl50D），双方协商变更中止终止无害合同（是否“擅自”要看有无政府采购法上的依据，如第49条补充合同；财办库〔2023〕243号第一项“依照政府采购法确需变更”）" }
  (
    @RuleGauge.Fulfil.actionOK,
    @RuleGauge.Fulfil.faultLiability)

@[legal_model] def ruleGPL041 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 41, "条文"⟩,
      "采购人或者其委托的采购代理机构应当组织对供应商履约的验收。大型或者复杂的政府采购项目，应当邀请国家认可的质量检测机构参加验收工作。验收方成员应当在验收书上签字，并承担相应的法律责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "组织、质检机构参加、签字和验收书；验收由采购人或代理机构组织、验收方每个成员签字并各自承担责任"
    scopeNote := "仅剩判断：项目是否“大型或者复杂”、质检机构是否“国家认可”、签字人应承担的法律责任内容"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 45, "条文"⟩,
      "采购人或者采购代理机构应当按照政府采购合同规定的技术、服务、安全标准组织对供应商履约情况进行验收，并出具验收书。验收书应当包括每一项技术、服务、安全标准的履约情况。政府向社会公众提供的公共服务项目，验收时应当邀请服务对象参与并出具意见，验收结果应当向社会公告。"⟩, .companionNorm, "逐项验收、公共服务邀请意见及公告；验收书须覆盖每项技术、服务、安全标准；与2号文比，本条不含商务要求；2号文2026-02-01施行，施行前公告、验收的项目只按本条（acceptanceOKOn）"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 74, "条文"⟩,
      "采购人应当及时对采购项目进行验收。采购人可以邀请参加本项目的其他投标人或者第三方机构参与验收。参与验收的投标人或者第三方机构的意见作为验收书的参考资料一并存档。"⟩, .companionNorm, "及时验收及参与投标人或第三方意见存档；受邀投标人须参加本项目且不是中标人，参与者意见全部随验收书存档"⟩] }
  @RuleGauge.Fulfil.acceptanceOK

@[legal_model] def ruleGPR051 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 51, "条文"⟩,
      "采购人应当按照政府采购合同规定，及时向中标或者成交供应商支付采购资金。政府采购项目资金支付程序，按照国家有关财政资金支付管理的规定执行。"⟩
    methods := [.literal, .systematic]
    conclusion := "每个已过的付款日向中标、成交供应商累计付足；付款日取合同约定日与《保障中小企业款项支付条例》法定付款日中较早者（条例不适用时只看合同）；中央一体化试点单位的政府采购预算支出须匹配政府采购合同，收款人一致且单笔不超过合同金额才放款"
    scopeNote := "仅剩判断：财库〔2022〕5号第12条“原则上不允许支付”的例外、“等信息”中收款人与合同金额以外的校验项（含是否按累计已付额校验）、付款条例的特殊规则与当事人另行约定的期间计算方法（Fulfil/Payment 返回待人工）；第二句所称国家规定取：国务院令第802号（2025-06-01施行，此前第728号，已编于Fulfil/Payment，本行用latestDay51接到合同付款日）、财库〔2022〕5号《中央财政预算管理一体化资金支付管理办法（试行）》第2条、第12条第(一)项（2022-01-14印发即施行，未见废止；https://gks.mof.gov.cn/guizhangzhidu/202201/t20220129_3785800.htm ，正文见附件 https://gks.mof.gov.cn/guizhangzhidu/202201/P020220129316605552272.doc ）、财办库〔2023〕243号第5项收票后10个工作日（已编于Fulfil/Payment.invoiceWindow）；5号办法只管中央试点部门及所属单位，地方单位按本级一体化办法，不属本句国家规定，模型返回otherRules；付给登记收款人而非中标供应商的款不计入GPR-051，这只是付款对象按收款人计算的结果，不是5号文与本条之间的空档（released_counts_only_for_registered_payee）；243号第5项10个工作日是“原则上”，超出只标记、不判逾期" }
  @RuleGauge.Fulfil.treasuryOK

@[legal_model] def ruleGPL042 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 42, "条文"⟩,
      "采购人、采购代理机构对政府采购项目每项采购活动的采购文件应当妥善保存，不得伪造、变造、隐匿或者销毁。采购文件的保存期限为从采购结束之日起至少保存十五年。采购文件包括采购活动记录、采购预算、招标文件、投标文件、评标标准、评估报告、定标文件、合同文本、验收证明、质疑答复、投诉处理决定及其他有关文件、资料。采购活动记录至少应当包括下列内容：（一）采购项目类别、名称；（二）采购项目预算、资金构成和合同价格；（三）采购方式，采用公开招标以外的采购方式的，应当载明原因；（四）邀请和选择供应商的条件及原因；（五）评标标准及确定中标人的原因；（六）废标的原因；（七）采用招标以外采购方式的相应记载。"⟩
    methods := [.literal, .systematic]
    conclusion := "采购结束起15年与记录类别、资料完整保护；十五年按日期计算，期满当日及以前销毁即违反；采购文件按实际发生的文件逐项保存"
    scopeNote := "仅剩判断：保存是否“妥善”、有无伪造变造隐匿销毁（事实认定）、“其他有关文件、资料”的范围；十五年按民法典第201、202条算到对应日（无对应日取月末）为解释选择"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 46, "条文"⟩,
      "政府采购法第四十二条规定的采购文件，可以用电子档案方式保存。"⟩, .companionNorm, "允许电子档案且不减保存要求"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 76, "条文"⟩,
      "采购人、采购代理机构应当建立真实完整的招标采购档案，妥善保存每项采购活动的采购文件。"⟩, .companionNorm, "真实完整档案及妥善保存；每项采购活动都有档案，保存期按法第42条十五年计"⟩] }
  @RuleGauge.Fulfil.archiveOK

end RuleGauge.Sources.Fulfil.Contract

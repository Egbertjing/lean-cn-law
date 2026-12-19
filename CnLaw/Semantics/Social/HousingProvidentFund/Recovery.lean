import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Social.HousingProvidentFund.Relief

/-!
本专题依据《住房公积金管理条例》（2026年8月10日第三次修订，2026年9月20日起施行）第20条第2款。
https://nkj.moa.gov.cn/zcjd/202608/t20260821_6486871.htm
延续 Relief 的当期审批口径。仅在已另核授权及适用性时采用中心授权批准分支，
参见建金〔2018〕45号第四项 https://www.beijing.gov.cn/zhengce/zhengcefagui/201905/t20190522_61163.html
-/
namespace CnLaw.Semantics.HousingProvidentRelief.Recovery

open CnLaw CnLaw.Organization

/-- 同一单位分期记录。提高情况按对应降比事项核定，补缴按已归属该期的金额（分）核定。 -/
@[legal_model] structure Entry where
  application : Application
  request : Request
  improved : FactStatus
  raised : FactStatus
  creditedFen : Nat

/-- 原期应缴、缓缴未补余额、好转后尚待提高比例和补缴的状态分别列示。 -/
@[legal_model] structure Result where
  originalDueFen : Nat
  outstandingFen : Nat
  raisePending : FactStatus
  paymentPending : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def assess (e : Entry) : Result :=
  let now := due e.application e.request
  if approved e.application then
    match e.request with
    | .reduce .. => ⟨now, 0, e.improved.and e.raised.not, .negated⟩
    | .defer n _ =>
      ⟨now, n - e.creditedFen, .negated,
       e.improved.and (FactStatus.ofBool (decide (e.creditedFen < n)))⟩
  else ⟨now, 0, .negated, .negated⟩

/-- 先逐笔扣除已归属的补款，再加总。未分配款项和跨期冲抵需另核。 -/
@[legal_model] def balance (xs : List Entry) : Nat :=
  (xs.map fun e => (assess e).outstandingFen).sum

@[legal_model] def recovery : LegalModel ((Entry → Result) × (List Entry → Nat)) :=
  ⟨{ source := ⟨⟨.pending "moj-xzfg-1822" "住房公积金管理条例", "2026-09-20", .ordinary 20, "2"⟩,
       "对缴存住房公积金确有困难的单位，经本单位职工代表大会或者工会讨论通过，并经住房公积金管理中心审核，报住房公积金管理委员会批准后，可以降低缴存比例或者缓缴；待单位经济效益好转后，再提高缴存比例或者补缴缓缴。"⟩
     methods := [.literal, .systematic]
     conclusion := "将好转后的提高比例与补缴分别对应已经实施的降比与缓缴。原期缓缴额扣除已补金额后保留余额，降比差额不自动转成缓缴款。"
     scopeNote := "只核本款恢复事项。余额不表明已经逾期，不确定提高幅度、补缴期限、其他欠缴或多付款处理。"
     assumptions := ["沿用当期模型的全额单项申请，获批即按批复实际执行。分期记录互不重复，金额按分。"]
     externalFacts := ["逐期核实困难、内部通过、审核、批准及授权效力，核定经济效益好转、对应比例提高及补款归属。"] },
   (assess, balance)⟩

theorem unapproved (e : Entry) (h : approved e.application = false) :
    assess e = ⟨ordinaryDue e.request, 0, .negated, .negated⟩ := by
  simp [assess, due, h]

theorem reduction (a : Application) (n d : Nat) (hn : 0 < n) (hd : 0 < d)
    (i r : FactStatus) (c : Nat) (h : approved a = true) :
    assess ⟨a, .reduce n d hn hd, i, r, c⟩ =
      ⟨n, 0, i.and r.not, .negated⟩ := by
  simp [assess, due, h]

theorem raise_pending_iff (a : Application) (n d : Nat) (hn : 0 < n) (hd : 0 < d)
    (i r : FactStatus) (c : Nat) :
    (assess ⟨a, .reduce n d hn hd, i, r, c⟩).raisePending = .established ↔
      approved a = true ∧ i = .established ∧ r = .negated := by
  cases h : approved a <;> cases r <;>
    simp [assess, h, FactStatus.and_eq_established_iff, FactStatus.not]

theorem payment_pending_iff (a : Application) (n : Nat) (hn : 0 < n)
    (i r : FactStatus) (c : Nat) :
    (assess ⟨a, .defer n hn, i, r, c⟩).paymentPending = .established ↔
      approved a = true ∧ i = .established ∧ c < n := by
  cases h : approved a <;> by_cases hc : c < n <;>
    simp [assess, h, hc, FactStatus.and_eq_established_iff, FactStatus.ofBool]

/-- 中心审核并不自动等于批准。将原申请各环节与后续补款余额联立核对。 -/
theorem approval_to_payment (a : Application) (n : Nat) (hn : 0 < n)
    (i r : FactStatus) (c : Nat) :
    (assess ⟨a, .defer n hn, i, r, c⟩).paymentPending = .established ↔
      a.hardship = true ∧ (a.congressPassed = true ∨ a.unionPassed = true) ∧
      a.reviewed = true ∧ (a.decision = .committee ∨ a.decision = .centre true) ∧
      i = .established ∧ c < n := by
  rw [payment_pending_iff, approved_iff]
  simp only [and_assoc]

theorem deferred_conservation (a : Application) (n : Nat) (hn : 0 < n)
    (i r : FactStatus) (c : Nat) (h : approved a = true) :
    let x := assess ⟨a, .defer n hn, i, r, c⟩
    x.originalDueFen = 0 ∧ x.raisePending = .negated ∧
      x.outstandingFen + min c n = n := by
  simp [assess, due, h]
  omega

theorem balance_zero_iff (xs : List Entry) :
    balance xs = 0 ↔ ∀ e ∈ xs, approved e.application = true →
      ∀ n hn, e.request = .defer n hn → n ≤ e.creditedFen := by
  induction xs with
  | nil => simp [balance]
  | cons e xs ih =>
    change (assess e).outstandingFen + balance xs = 0 ↔ _
    rw [Nat.add_eq_zero_iff, ih, List.forall_mem_cons]
    apply and_congr_left
    intro _
    rcases e with ⟨a, q, i, r, c⟩
    cases q <;> cases h : approved a <;> simp [assess, h, Nat.sub_eq_zero_iff_le]
    grind

/-- 尚未核实好转时，仍欠一分的缓缴款保留在账，恢复判断未定。 -/
theorem one_short (a : Application) (n : Nat) (r : FactStatus) (h : approved a = true) :
    let e : Entry := ⟨a, .defer (n + 1) (by omega), .undetermined, r, n⟩
    assess e = ⟨0, 1, .negated, .undetermined⟩ ∧
    (assess {e with improved := .established}).paymentPending = .established ∧
    (assess {e with improved := .negated}).paymentPending = .negated := by
  simp [assess, due, h, FactStatus.ofBool, FactStatus.and]

theorem full_credit (a : Application) (n : Nat) (hn : 0 < n)
    (i r : FactStatus) (c : Nat) (h : approved a = true) (hc : n ≤ c) :
    assess ⟨a, .defer n hn, i, r, c⟩ = ⟨0, 0, .negated, .negated⟩ := by
  cases i <;> simp [assess, due, h, Nat.not_lt.mpr hc, Nat.sub_eq_zero_of_le hc,
    FactStatus.ofBool, FactStatus.and]

-- 同时核对本款版别与条款位置，防止算例正确却指向相邻条文。
example : recovery.reading.source.provision =
    ⟨.pending "moj-xzfg-1822" "住房公积金管理条例", "2026-09-20", .ordinary 20, "2"⟩ := rfl

/-- 分期示例。已提高比例不消除另期缓缴款，另一期多付一分也未自动调账。 -/
example :
    let a : Application := ⟨true, false, true, true, .committee⟩
    let x : Entry := ⟨a, .reduce 80 20 (by decide) (by decide), .established, .established, 0⟩
    let y : Entry := ⟨a, .defer 100 (by decide), .established, .negated, 99⟩
    let z := {y with creditedFen := 101}
    recovery.expected.1 x = ⟨80, 0, .negated, .negated⟩ ∧
    recovery.expected.1 {x with raised := .negated} = ⟨80, 0, .established, .negated⟩ ∧
    recovery.expected.1 {x with raised := .undetermined} = ⟨80, 0, .undetermined, .negated⟩ ∧
    recovery.expected.1 y = ⟨0, 1, .negated, .established⟩ ∧
    recovery.expected.2 [x, y, z] = 1 ∧
    recovery.expected.2 [x, {y with creditedFen := 100}, z] = 0 ∧
    recovery.expected.1 {y with application := {a with decision := .noApproval}} =
      ⟨100, 0, .negated, .negated⟩ := by decide

theorem recovery_exact (e : Entry) (xs : List Entry) :
    recovery.expected.1 e = assess e ∧ recovery.expected.2 xs = balance xs := ⟨rfl, rfl⟩

theorem deferred_exact (a : Application) (n : Nat) (hn : 0 < n)
    (i r : FactStatus) (c : Nat) (h : approved a = true) :
    recovery.expected.1 ⟨a, .defer n hn, i, r, c⟩ =
      ⟨0, n - c, .negated, if c < n then i else .negated⟩ := by
  cases i <;> by_cases hc : c < n <;>
    simp [recovery, assess, due, h, hc, FactStatus.ofBool, FactStatus.and]

theorem balance_exact (xs : List Entry) :
    recovery.expected.2 xs = (xs.map fun e =>
      if approved e.application then
        match e.request with
        | .reduce .. => 0
        | .defer n _ => n - e.creditedFen
      else 0).sum := by
  change balance xs = _
  unfold balance
  congr 2
  funext e
  rcases e with ⟨a, q, i, r, c⟩
  cases q <;> cases h : approved a <;> simp [assess, h]

example :
    let a : Application := ⟨true, false, true, true, .committee⟩
    let x : Entry := ⟨a, .defer 100 (by decide), .undetermined, .negated, 98⟩
    let y : Entry := ⟨a, .defer 100 (by decide), .established, .negated, 103⟩
    let z : Entry := ⟨a, .defer 10 (by decide), .negated, .negated, 7⟩
    recovery.expected.1 x = ⟨0, 2, .negated, .undetermined⟩ ∧
    recovery.expected.2 [x,y] = 2 ∧ recovery.expected.2 [x,y,z] = 5 := by decide

end CnLaw.Semantics.HousingProvidentRelief.Recovery

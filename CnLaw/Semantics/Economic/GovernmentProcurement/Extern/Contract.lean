-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.Contract
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.Settlement

/-!
External texts that two contract-table rows refer to (data/government_procurement/coverage.csv).

GPR-051 第二句 "政府采购项目资金支付程序，按照国家有关财政资金支付管理的规定执行":
* 《保障中小企业款项支付条例》国务院令第802号 (2025-06-01 施行; 第728号 before it): the
  statutory payment term, already modelled in `Fulfil.Payment` (`paymentDue`). Here it is
  joined to the contract schedule of `Formal.Contract.paidPerContract`.
* 财政部 人民银行《中央财政预算管理一体化资金支付管理办法（试行）》财库〔2022〕5号
  (2022-01-14 印发, 第28条 "自印发之日起施行"; no repeal found). Notice:
  https://gks.mof.gov.cn/guizhangzhidu/202201/t20220129_3785800.htm , text of the 办法 in
  its attachment https://gks.mof.gov.cn/guizhangzhidu/202201/P020220129316605552272.doc .
  第2条 scope (中央一体化试点部门及所属试点单位); 第12条第(一)项第二段: a payment request
  for spending under a 政府采购预算 must match the 政府采购合同, the system checks the
  contract's payee and contract amount "等信息", and a failed check is "原则上不允许支付".

MOF87-073 第二句 names 《合同法》, repealed by 《民法典》第1260条 from 2021-01-01. From then
on the reference is read as the Civil Code (合同编 and the general rules it relies on).
Civil Code text: 国家统计局 reprint of the official text,
https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250312_1958939.html (npc.gov.cn page
http://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml now
redirects to the home page). Articles used: 第188、189、201、202、203、510、511、585、586、
587、588、1260条.

Judgments stay outside as inputs: "过分高于造成的损失", "致使不能实现合同目的", "必要的准备
时间", "交易习惯", "有特殊情况", whether another law provides otherwise, suspension and
interruption of limitation (第194、195条), and the treasury's "原则上" exceptions.
Day arguments are ordinals on one axis; `…Key` arguments are `yyyymmdd`.
-/
namespace RuleGauge.Extern.Contract

open RuleGauge.Formal.Contract (Instalment Paid paidBy scheduledBy paidPerContract Duty Side
  Referral mof73Referral)
open RuleGauge.Fulfil (Deadline paymentDue ordinary)
open RuleGauge.Deepen.Contract (yearsLastDay monthDays)

/-! ## GPR-051: contract schedule joined to the statutory payment term -/

/-- One contractual instalment together with the statutory deadline that 国务院令第802号
(第728号 for earlier contracts) sets for the same money, i.e. `Fulfil.paymentDue` computed
with the contract's agreed term and the actual start event (delivery, acceptance …). -/
@[legal_model] structure Due51 where
  inst : Instalment
  statutory : Deadline
  deriving Repr

/-- Latest lawful payment day of one instalment. GPR-051 第一句 binds the payer to the
contract day; 第二句, through the payment regulation, to the statutory date. Both bind, so
the earlier day. Regulation not applicable (`outside`): the contract day alone.
`special`, `invalidTerms` (e.g. a public payer agreeing more than 60 days), `unresolved`:
`none`, 待人工. -/
@[legal_model] def latestDay51 (x : Due51) : Option Nat :=
  match x.statutory with
  | .outside => some x.inst.due
  | .date s => some (min x.inst.due s)
  | _ => none

/-- The schedule GPR-051 as a whole enforces: each instalment at its latest lawful day. -/
@[legal_model] def schedule51 : List Due51 → Option (List Instalment)
  | [] => some []
  | x :: xs =>
    match latestDay51 x, schedule51 xs with
    | some d, some s => some (⟨d, x.inst.amount⟩ :: s)
    | _, _ => none

/-- GPR-051 第一、二句 payment check at `asOf`: cumulative payments to the award supplier
cover every instalment by its latest lawful day. `none`: a statutory date needs review. -/
@[legal_model] def paid51 (supplier : Nat) (xs : List Due51) (pays : List Paid) (asOf : Nat) : Option Bool :=
  (schedule51 xs).map fun s => paidPerContract supplier s pays asOf

theorem latest51_le_contract (x : Due51) (d : Nat) (h : latestDay51 x = some d) :
    d ≤ x.inst.due := by
  unfold latestDay51 at h
  split at h <;> simp at h <;> omega

theorem latest51_le_statutory (x : Due51) (s d : Nat) (hs : x.statutory = .date s)
    (h : latestDay51 x = some d) : d ≤ s := by
  simp [latestDay51, hs] at h
  omega

/-- Where the payment regulation does not apply, GPR-051 is exactly the contract check. -/
theorem schedule51_outside (xs : List Due51) (h : ∀ x ∈ xs, x.statutory = .outside) :
    schedule51 xs = some (xs.map Due51.inst) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : latestDay51 x = some x.inst.due := by simp [latestDay51, h x (by simp)]
    rw [schedule51, hx, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

theorem paid51_outside (s : Nat) (xs : List Due51) (pays : List Paid) (a : Nat)
    (h : ∀ x ∈ xs, x.statutory = .outside) :
    paid51 s xs pays a = some (paidPerContract s (xs.map Due51.inst) pays a) := by
  simp [paid51, schedule51_outside xs h]

/-- Any statutory date needing review makes the whole check `none`, never `true`. -/
theorem review_blocks (x : Due51) (xs : List Due51) (h : latestDay51 x = none) :
    schedule51 (x :: xs) = none := by
  simp [schedule51, h]

theorem paidBy_mono (s : Nat) (pays : List Paid) {d e : Nat} (h : d ≤ e) :
    paidBy s pays d ≤ paidBy s pays e := by
  induction pays with
  | nil => simp [paidBy]
  | cons p ps ih =>
    unfold paidBy at ih ⊢
    rw [List.filter_cons, List.filter_cons]
    by_cases hp : p.payee = s
    · by_cases hd : p.day ≤ d
      · have he : p.day ≤ e := by omega
        simp only [hp, hd, he, beq_self_eq_true, decide_true, Bool.and_self, ite_true,
          List.map_cons, List.sum_cons]
        omega
      · by_cases he : p.day ≤ e
        · simp only [hp, hd, he, beq_self_eq_true, decide_true, decide_false, Bool.and_true,
            Bool.and_false, ite_true, List.map_cons, List.sum_cons]
          simp only [Bool.false_eq_true, ite_false]
          omega
        · simp only [hp, hd, he, beq_self_eq_true, decide_false, Bool.and_false,
            Bool.false_eq_true, ite_false]
          exact ih
    · have : (p.payee == s) = false := by simpa using hp
      simp only [this, Bool.false_and, Bool.false_eq_true, ite_false]
      exact ih

/-- A single instalment that passes GPR-051 also passes the bare contract check. -/
theorem single51_contract (s : Nat) (x : Due51) (pays : List Paid) (asOf : Nat)
    (h : paid51 s [x] pays asOf = some true) : paidPerContract s [x.inst] pays asOf = true := by
  cases hx : latestDay51 x with
  | none => simp [paid51, schedule51, hx] at h
  | some e =>
    have hle := latest51_le_contract x e hx
    simp [paid51, schedule51, hx, paidPerContract, scheduledBy] at h ⊢
    rcases h with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (Nat.le_trans h (paidBy_mono s pays hle))

/-- … and the full amount reached the supplier by the statutory date once that has passed. -/
theorem single51_statutory (s : Nat) (x : Due51) (pays : List Paid) (asOf st : Nat)
    (hs : x.statutory = .date st) (late : st < asOf)
    (h : paid51 s [x] pays asOf = some true) : x.inst.amount ≤ paidBy s pays st := by
  have hx : latestDay51 x = some (min x.inst.due st) := by simp [latestDay51, hs]
  simp [paid51, schedule51, hx, paidPerContract, scheduledBy] at h
  have hm : min x.inst.due st ≤ st := Nat.min_le_right _ _
  rcases h with h | h
  · omega
  · exact Nat.le_trans h (paidBy_mono s pays hm)

/-- A withheld or never-made payment is late once the latest lawful day has passed. -/
theorem unpaid51_late (s : Nat) (x : Due51) (e asOf : Nat) (hx : latestDay51 x = some e)
    (pos : 0 < x.inst.amount) (late : e < asOf) : paid51 s [x] [] asOf = some false := by
  simp [paid51, schedule51, hx, paidPerContract, scheduledBy, paidBy, late]
  omega

/-- Reverse checks. (1) 802号第10条: acceptance due day 10, the buyer delays it to day 50; the
contract says "30 days after acceptance" (day 80). The statutory date is day 40, so paying
on day 75 satisfies the contract but not GPR-051. (2) An agency contract agreeing 70 days
is not certified: the contract check passes, GPR-051 goes to review. -/
theorem statutory_bites :
    paymentDue .agency true .ord802 [] (ordinary none) (.inspection 0 10 (some 50) true) =
      .date 40 ∧
    paidPerContract 1 [⟨80, 100⟩] [⟨1, 75, 100⟩] 81 = true ∧
    paid51 1 [⟨⟨80, 100⟩, .date 40⟩] [⟨1, 75, 100⟩] 81 = some false ∧
    paid51 1 [⟨⟨80, 100⟩, .date 40⟩] [⟨1, 40, 100⟩] 81 = some true ∧
    paymentDue .agency true .ord802 [] (ordinary (some 70)) (.delivery 0) = .invalidTerms ∧
    paidPerContract 1 [⟨70, 100⟩] [⟨1, 70, 100⟩] 71 = true ∧
    paid51 1 [⟨⟨70, 100⟩, .invalidTerms⟩] [⟨1, 70, 100⟩] 71 = none := by decide

/-! ## GPR-051 第二句: 财库〔2022〕5号 treasury check on procurement payments -/

/-- 财库〔2022〕5号第2条: the measure covers central pilot departments and their pilot units;
other budget units follow their own (local) payment rules, not modelled here. -/
@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Unit5 where
  | centralPilot | other
  deriving DecidableEq, Repr

/-- The 政府采购合同 the payment request is matched with in the system. -/
@[legal_model] structure Registered where
  payee : Nat
  amount : Nat
  deriving DecidableEq, Repr

@[legal_model] structure Request where
  payee : Nat
  amount : Nat
  day : Nat
  deriving DecidableEq, Repr

@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Gate where
  | release | withheld | otherRules
  deriving DecidableEq, Repr

/-- 财库〔2022〕5号第12条第(一)项第二段. Spending under a 政府采购预算 must match a contract
(`none` = no contract matched → withheld); the payee must equal the contract's payee and the
request may not exceed the contract amount; `otherInfoOK` covers the further items of
"等信息" (including any running-balance check, which the text does not spell out).
`withheld` is "原则上不允许支付": exceptions are external. Spending outside a 政府采购预算,
or a unit outside 第2条: `otherRules`. -/
@[legal_model] def gate5 (u : Unit5) (procurementBudget : Bool) (c : Option Registered) (r : Request)
    (otherInfoOK : Bool) : Gate :=
  match u with
  | .other => .otherRules
  | .centralPilot =>
    if !procurementBudget then .otherRules
    else match c with
      | none => .withheld
      | some c => if c.payee == r.payee && decide (r.amount ≤ c.amount) && otherInfoOK
          then .release else .withheld

theorem release_matches (u : Unit5) (b : Bool) (c : Option Registered) (r : Request) (o : Bool)
    (h : gate5 u b c r o = .release) :
    ∃ k, c = some k ∧ k.payee = r.payee ∧ r.amount ≤ k.amount := by
  cases u <;> simp [gate5] at h
  cases b <;> simp at h
  cases c with
  | none => simp at h
  | some k =>
    simp at h
    by_cases hk : k.payee = r.payee ∧ r.amount ≤ k.amount ∧ o = true
    · exact ⟨k, rfl, hk.1, hk.2.1⟩
    · simp_all

theorem unmatched_withheld (b : Registered) (r : Request) (o : Bool) :
    gate5 .centralPilot true none r o = .withheld ∧
    (r.amount > b.amount → gate5 .centralPilot true (some b) r o = .withheld) ∧
    (b.payee ≠ r.payee → gate5 .centralPilot true (some b) r o = .withheld) := by
  refine ⟨rfl, fun h => ?_, fun h => ?_⟩
  · simp [gate5, Nat.not_le.mpr h]
  · simp [gate5, h]

/-- 这只是本项目定义的计算结果，不证明原文有空档（r3 第7节）：结论来自 `paidBy` 按收款人
过滤（`Formal.Contract.third_party_ignored`）——付给中标供应商以外的人不算向中标供应商付款，
条例第51条"向中标或者成交供应商支付"本来就这样，与财库〔2022〕5号无关；5号文只核对登记合同、
不改变合同当事人，登记错了是数据错误。律师清单第120条据此撤回。 -/
theorem released_counts_only_for_registered_payee (u : Unit5) (b : Bool) (k : Registered)
    (r : Request) (o : Bool) (supplier : Nat) (pays : List Paid) (d : Nat)
    (h : gate5 u b (some k) r o = .release) (other : k.payee ≠ supplier) :
    paidBy supplier (⟨r.payee, r.day, r.amount⟩ :: pays) d = paidBy supplier pays d := by
  obtain ⟨k', hk', hp, _⟩ := release_matches u b (some k) r o h
  cases hk'
  exact RuleGauge.Formal.Contract.third_party_ignored supplier _ pays d (by simpa [← hp] using other)

theorem gate5_scope (b : Bool) (c : Option Registered) (r : Request) (o : Bool) :
    gate5 .other b c r o = .otherRules ∧ gate5 .centralPilot false c r o = .otherRules := by
  simp [gate5]

/-- Example: supplier 1; contract registered with payee 1 releases, with payee 2 releases to
2 and leaves supplier 1 unpaid under GPR-051. -/
theorem gate5_cases :
    gate5 .centralPilot true (some ⟨1, 100⟩) ⟨1, 100, 30⟩ true = .release ∧
    gate5 .centralPilot true (some ⟨1, 100⟩) ⟨1, 101, 30⟩ true = .withheld ∧
    gate5 .centralPilot true (some ⟨2, 100⟩) ⟨2, 100, 30⟩ true = .release ∧
    paid51 1 [⟨⟨30, 100⟩, .outside⟩] [⟨2, 30, 100⟩] 31 = some false := by decide

/-! ## MOF87-073: the referral after 2021-01-01 -/

@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Law73 where
  | outside | contractLaw | civilCode | transition
  deriving DecidableEq, Repr

/-- MOF87-073 第二句 by the date of the legal fact (`factKey`). Before MOF87 (2017-10-01):
outside. Up to 2020-12-31: 《合同法》, except a fact that continues past 2021-01-01
(`continues`), which goes to the Civil Code's transition rules (`transition`, 待人工). From
2021-01-01 (民法典第1260条): the Civil Code. -/
@[legal_model] def mof73Law (factKey : Nat) (continues : Bool) : Law73 :=
  if factKey < 20171001 then .outside
  else if factKey < 20210101 then (if continues then .transition else .contractLaw)
  else .civilCode

/-- Every fact the old referral left `unresolved` now has the Civil Code as its object. -/
theorem civil_code_replaces_unresolved (k : Nat) (c : Bool) :
    mof73Referral k = .unresolved ↔ mof73Law k c = .civilCode := by
  unfold mof73Referral mof73Law
  by_cases a : k < 20171001 <;> by_cases b : k < 20210101 <;> cases c <;> simp [a, b]

theorem contract_law_window_kept (k : Nat) :
    mof73Law k false = .contractLaw ↔ mof73Referral k = .contractLaw := by
  unfold mof73Referral mof73Law
  by_cases a : k < 20171001 <;> by_cases b : k < 20210101 <;> simp [a, b]

theorem referral_reverse :
    mof73Referral 20230101 = .unresolved ∧ mof73Law 20230101 false = .civilCode ∧
    mof73Law 20201231 true = .transition ∧ mof73Law 20201231 false = .contractLaw := by decide

/-- GPL-043 第一句"政府采购合同适用合同法" by the date of the legal fact, read the same way
as `mof73Law` (律师清单第55条默认口径同样适用于上位法): before GPL (2003-01-01) outside; up to
2020-12-31 the Contract Law (a fact continuing past 2021-01-01: transition rules, 待人工); from
2021-01-01 (民法典第1260条废止合同法) the Civil Code. `Deepen.Contract.gpl43Referral` is the
old reading that stops at `unresolved`. -/
@[legal_model] def gpl43Law (factKey : Nat) (continues : Bool) : Law73 :=
  if factKey < 20030101 then .outside
  else if factKey < 20210101 then (if continues then .transition else .contractLaw)
  else .civilCode

/-- From MOF87's start the law and the order point to the same statute. -/
theorem gpl43_mof73_law_agree (k : Nat) (c : Bool) (h : 20171001 ≤ k) :
    gpl43Law k c = mof73Law k c := by
  have : ¬ k < 20030101 := by omega
  have : ¬ k < 20171001 := by omega
  simp [gpl43Law, mof73Law, *]

/-- r3 第9节反例：2023年的事实，上一版法第43条仍是"未解决"、87号令第73条已按民法典；现两者一致。 -/
theorem gpl43_civil_code :
    RuleGauge.Deepen.Contract.gpl43Referral 20230101 = .unresolved ∧
    gpl43Law 20230101 false = .civilCode ∧ mof73Law 20230101 false = .civilCode ∧
    gpl43Law 20100101 false = .contractLaw ∧ mof73Law 20100101 false = .outside := by decide

/-! ## 民法典第510、511条: unclear terms -/

/-- 第510条 then 第511条: the agreed term; else a supplementary agreement; else the related
clauses or trade custom (a finding, supplied as `termsOrCustom`); only then 第511条's rule. -/
@[legal_model] def fill510 {α : Type} (agreed supplement termsOrCustom : Option α) (rule511 : α) : α :=
  match agreed, supplement, termsOrCustom with
  | some a, _, _ => a
  | none, some b, _ => b
  | none, none, some c => c
  | none, none, none => rule511

theorem rule511_last {α : Type} (a s t : Option α) (r : α) :
    (a = none ∧ s = none ∧ t = none → fill510 a s t r = r) ∧
    (∀ x, a = some x → fill510 a s t r = x) := by
  constructor
  · rintro ⟨rfl, rfl, rfl⟩; rfl
  · rintro x rfl; rfl

/-- 第511条(一): quality standard ladder. -/
@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Standard where
  | mandatoryNational | recommendedNational | industry | usualOrPurpose
  deriving DecidableEq, Repr

@[legal_model] def quality511 (mandatory recommended industry : Bool) : Standard :=
  if mandatory then .mandatoryNational
  else if recommended then .recommendedNational
  else if industry then .industry else .usualOrPurpose

theorem industry_only_without_national (m r i : Bool) (h : quality511 m r i = .industry) :
    m = false ∧ r = false ∧ i = true := by
  cases m <;> cases r <;> cases i <;> simp [quality511] at h ⊢

theorem mandatory_always_first (r i : Bool) : quality511 true r i = .mandatoryNational := rfl

/-- 第511条(二): price. -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive PriceBasis where
  | governmentPricing | marketAtPlaceAtSigning
  deriving DecidableEq, Repr

@[legal_model] def price511 (governmentPricingRequired : Bool) : PriceBasis :=
  if governmentPricingRequired then .governmentPricing else .marketAtPlaceAtSigning

/-- 第511条(三): what is owed decides the place. -/
@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Thing where
  | money | immovable | other
  deriving DecidableEq, Repr

@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Place where
  | party (s : Side) | propertyLocation
  deriving DecidableEq, Repr

@[legal_model] def otherSide : Side → Side
  | .buyer => .supplier
  | .supplier => .buyer

/-- Place of performance when unclear: money at the receiving party's seat, immovables where
they lie, anything else at the performing party's seat. -/
@[legal_model] def place511 (owedBy : Side) : Thing → Place
  | .money => .party (otherSide owedBy)
  | .immovable => .propertyLocation
  | .other => .party owedBy

/-- In a procurement contract with no agreed place, the buyer's payment and the supplier's
goods or services are both performed at the supplier's seat. -/
theorem unclear_place_supplier_seat :
    place511 .buyer .money = .party .supplier ∧ place511 .supplier .other = .party .supplier ∧
    place511 .supplier .immovable = .propertyLocation := by decide

theorem place_never_payer_for_money (s : Side) : place511 s .money ≠ .party s := by
  cases s <;> simp [place511, otherSide]

/-- 第511条(四): no fixed period. The creditor's demand plus the "必要的准备时间" (`prep`,
a finding) gives the due day; without a demand there is none and nothing is late. -/
@[legal_model] def duty511 (id : Nat) (side : Side) (demand : Option Nat) (prep : Nat) (done : Option Nat) :
    Option Duty :=
  demand.map fun d => ⟨id, side, d + prep, done⟩

theorem no_demand_not_late (id : Nat) (s : Side) (prep : Nat) (done : Option Nat) :
    duty511 id s none prep done = none := rfl

theorem demand_late_iff (id : Nat) (s : Side) (d prep asOf : Nat) :
    (∃ x, duty511 id s (some d) prep none = some x ∧ x.lateAt asOf = true) ↔ d + prep < asOf := by
  simp [duty511, Duty.lateAt, Duty.metOnTime]

/-- The debtor "可以随时履行": performance before any demand is never late. -/
theorem early_performance_ok (id : Nat) (s : Side) (d prep t asOf : Nat) (h : t ≤ d) :
    ∀ x, duty511 id s (some d) prep (some t) = some x → x.lateAt asOf = false := by
  intro x hx
  simp [duty511] at hx
  subst hx
  simp [Duty.lateAt, Duty.metOnTime]
  omega

/-- 第511条(六): cost of performance — the performing side bears it, the creditor bears the
part its own conduct added (whether it did is a finding). -/
@[legal_model] def cost511 (total creditorAdded : Nat) : Option (Nat × Nat) :=
  if creditorAdded ≤ total then some (total - creditorAdded, creditorAdded) else none

theorem cost511_split (t c a b : Nat) (h : cost511 t c = some (a, b)) : a + b = t ∧ b = c := by
  unfold cost511 at h
  split at h <;> simp at h
  omega

/-! ## 民法典第585条: liquidated damages -/

@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Adjust where
  | keep | mayIncrease | mayReduce | inconsistent
  deriving DecidableEq, Repr

/-- 第585条第2款: only on a party's request; may be increased when below the loss; may be
reduced when "过分高于造成的损失" (`excessive`, a finding). How far is not computed.
An `excessive` finding with the penalty not above the loss is `inconsistent`. -/
@[legal_model] def adjust585 (agreed loss : Nat) (requested excessive : Bool) : Adjust :=
  if !requested then .keep
  else if agreed < loss then (if excessive then .inconsistent else .mayIncrease)
  else if excessive then (if agreed = loss then .inconsistent else .mayReduce)
  else .keep

theorem no_request_keep (a l : Nat) (e : Bool) : adjust585 a l false e = .keep := rfl

theorem reduce_needs_above_loss (a l : Nat) (r e : Bool) (h : adjust585 a l r e = .mayReduce) :
    l < a ∧ r = true ∧ e = true := by
  by_cases h1 : a < l <;> by_cases h2 : a = l <;> cases r <;> cases e <;>
    simp [adjust585, h1, h2] at h ⊢ <;> omega

theorem increase_iff (a l : Nat) (e : Bool) :
    adjust585 a l true e = .mayIncrease ↔ a < l ∧ e = false := by
  unfold adjust585
  by_cases h1 : a < l <;> cases e <;> simp [h1]
  by_cases h2 : a = l <;> simp [h2]

/-- Above the loss but not "过分": no adjustment either way. -/
theorem modest_excess_kept (a l : Nat) (h : l < a) : adjust585 a l true false = .keep := by
  simp [adjust585, Nat.not_lt.mpr (Nat.le_of_lt h)]

@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive PenaltyKind where
  | delay | other
  deriving DecidableEq, Repr

/-- 第585条第3款: after paying a delay penalty the debtor still owes performance. For other
penalties the article says nothing (`none`). -/
@[legal_model] def stillOwed585 (kind : PenaltyKind) (d : Duty) (_penaltyPaid : Bool) : Option Bool :=
  match kind with
  | .delay => some d.done.isNone
  | .other => none

theorem delay_penalty_no_discharge (d : Duty) (h : d.done = none) (paid : Bool) :
    stillOwed585 .delay d paid = some true ∧ stillOwed585 .other d paid = none := by
  simp [stillOwed585, h]

/-! ## 民法典第586–588条: deposit -/

/-- 第586条, amounts ×5 to stay exact. The deposit contract forms on actual delivery
(`delivered = 0`: none); the delivered amount replaces the agreed one (`agreed` is ignored);
only up to 20% of the principal contract's subject amount is deposit. Returns
(effective deposit ×5, excess ×5). -/
@[legal_model] def deposit586 (principal _agreed delivered : Nat) : Option (Nat × Nat) :=
  if delivered = 0 then none else some (min (5 * delivered) principal, 5 * delivered - principal)

/-- 20% cap: effective ×5 never exceeds the subject amount; effective + excess = delivered. -/
theorem deposit_cap (p a d e x : Nat) (h : deposit586 p a d = some (e, x)) :
    e ≤ p ∧ e + x = 5 * d := by
  unfold deposit586 at h
  split at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨Nat.min_le_right _ _, ?_⟩
  omega

theorem deposit_agreed_irrelevant (p a b d : Nat) : deposit586 p a d = deposit586 p b d := rfl

theorem deposit_under_cap_full (p a d : Nat) (pos : 0 < d) (h : 5 * d ≤ p) :
    deposit586 p a d = some (5 * d, 0) := by
  simp [deposit586, Nat.pos_iff_ne_zero.mp pos, Nat.min_eq_left h]
  omega

/-- 100,000 contract, 30,000 delivered: 20,000 is deposit (×5 = 100,000), 10,000 is not
(×5 = 50,000). Nothing delivered: no deposit contract. -/
theorem deposit_cases :
    deposit586 100000 30000 30000 = some (100000, 50000) ∧
    deposit586 100000 30000 0 = none ∧ deposit586 100000 30000 10000 = some (50000, 0) := by
  decide

@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Outcome587 where
  | performed | giverFrustrating | receiverFrustrating | otherBreach
  deriving DecidableEq, Repr

/-- 第587条, what the giver ends up with in value, ×5, from the effective part `e` and the
non-deposit excess `x`. Performed: credited or returned (e). Giver's breach that defeats the
contract purpose (a finding): the deposit is lost. Receiver's: returned double. The excess
"不产生定金的效力" and is untouched by the deposit penalty in every case; what happens to it
otherwise is not in 第587条. A breach that does not defeat the purpose: not decided here. -/
@[legal_model] def giverValue587 (e x : Nat) : Outcome587 → Option Nat
  | .performed => some (e + x)
  | .giverFrustrating => some x
  | .receiverFrustrating => some (2 * e + x)
  | .otherBreach => none

/-- The deposit penalty, either way, moves exactly the effective deposit, so at most 20% of
the subject amount (`deposit_cap`). -/
theorem penalty_size (e x : Nat) :
    giverValue587 e x .performed = some (e + x) ∧
    (giverValue587 e x .receiverFrustrating).map (· - (e + x)) = some e ∧
    (giverValue587 e x .giverFrustrating).map ((e + x) - ·) = some e := by
  simp [giverValue587]; omega

theorem penalty_capped (p a d e x : Nat) (h : deposit586 p a d = some (e, x)) (o : Outcome587)
    (v : Nat) (hv : giverValue587 e x o = some v) : v ≤ e + x + p ∧ x ≤ v := by
  have := (deposit_cap p a d e x h).1
  cases o <;> simp [giverValue587] at hv <;> omega

@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Remedy where
  | penalty | deposit
  deriving DecidableEq, Repr

/-- 第588条: with both a penalty and a deposit agreed, the non-breaching side applies ONE.
Under the deposit route, loss beyond the deposit amount may also be claimed (第2款). Penalty
route: the penalty (as adjusted under 第585条, outside). -/
@[legal_model] def claim588 (choice : Remedy) (penalty deposit loss : Nat) : Nat :=
  match choice with
  | .penalty => penalty
  | .deposit => deposit + (loss - deposit)

theorem deposit_route_max (p d l : Nat) : claim588 .deposit p d l = max d l := by
  simp [claim588]; omega

/-- No stacking: neither route reaches penalty + deposit when the loss is below that sum. -/
theorem no_stacking (c : Remedy) (p d l : Nat) (pp : 0 < p) (dp : 0 < d) (hl : l < p + d) :
    claim588 c p d l < p + d := by
  cases c <;> simp [claim588] <;> omega

/-! ## 民法典第188、189、201–203条: limitation -/

/-- Next calendar day of a `yyyymmdd` key. -/
@[legal_model] def nextKey (k : Nat) : Nat :=
  let y := k / 10000
  let m := k / 100 % 100
  if k % 100 < monthDays y m then k + 1
  else if m < 12 then y * 10000 + (m + 1) * 100 + 1
  else (y + 1) * 10000 + 101

theorem nextKey_gt (k : Nat) : k < nextKey k := by
  unfold nextKey
  dsimp only
  split
  · omega
  · split <;> omega

/-- 第203条 on `yyyymmdd` keys: a last day in `rest` (法定休假日, from the official calendar)
moves to the day after the rest period. -/
@[legal_model] def roll203 (rest : List Nat) (k : Nat) : Nat :=
  go rest.length k
where
  go : Nat → Nat → Nat
    | 0, k => k
    | n + 1, k => if rest.contains k then go n (nextKey k) else k

attribute [legal_model] roll203.go

theorem roll203_go_ge (rest : List Nat) (n k : Nat) : k ≤ roll203.go rest n k := by
  induction n generalizing k with
  | zero => simp [roll203.go]
  | succ n ih =>
    simp only [roll203.go]
    split
    · exact Nat.le_trans (Nat.le_of_lt (nextKey_gt k)) (ih _)
    · exact Nat.le_refl k

theorem roll203_ge (rest : List Nat) (k : Nat) : k ≤ roll203 rest k := roll203_go_ge _ _ _

/-- 第188条第1款 / 第189条: start of the 3-year period — knowledge of the damage and the
obligor, or for one debt payable in instalments the due day of the last instalment. -/
@[legal_model] def limitStart (knewKey : Nat) (lastInstalmentKey : Option Nat) : Nat :=
  lastInstalmentKey.getD knewKey

/-- Whether a claim filed on `filedKey` is within time: 3 years from the start and 20 years
from the damage (第188条第2款), each ending per 第201、202条 (`yearsLastDay`) and moved by
第203条. `otherLaw` (法律另有规定) and `paused` (suspension/interruption, 第194、195条): `none`.
`courtExtends`: the court's extension of the 20-year period ("有特殊情况", a finding). -/
@[legal_model] def timely188 (rest : List Nat) (knewKey damageKey filedKey : Nat)
    (lastInstalmentKey : Option Nat) (otherLaw paused courtExtends : Bool) : Option Bool :=
  if otherLaw || paused then none
  else some (decide (filedKey ≤ roll203 rest (yearsLastDay (limitStart knewKey lastInstalmentKey) 3)) &&
    (courtExtends || decide (filedKey ≤ roll203 rest (yearsLastDay damageKey 20))))

/-- On an ordinary day of the month the 3-year period ends three calendar years on. -/
theorem three_years_plain (k : Nat) (d : k % 100 ≤ 28) : yearsLastDay k 3 = k + 30000 := by
  have := RuleGauge.Deepen.Contract.monthDays_ge (k / 10000 + 3) (k / 100 % 100)
  simp only [yearsLastDay, Nat.min_eq_left (Nat.le_trans d this)]
  omega

/-- Filing on the last day (after rollover) is in time; a day later, without extension or
pause, the 20-year bar holds even when the 3-year period is still open. -/
theorem twenty_year_bar (rest : List Nat) (knew damage filed : Nat) (li : Option Nat)
    (h : roll203 rest (yearsLastDay damage 20) < filed) :
    timely188 rest knew damage filed li false false false = some false := by
  simp [timely188, Nat.not_le.mpr h]

theorem instalment_starts_last (k l : Nat) : limitStart k (some l) = l := rfl

/-- Reverse checks: 2024-02-29 knowledge ends 2027-02-28; if that is a rest day (with 03-01),
the end moves to 2027-03-02. Instalments: knowledge in 2021, last instalment due 2023-06-30:
a 2025 filing is in time. -/
theorem limitation_cases :
    yearsLastDay 20240229 3 = 20270228 ∧
    roll203 [20270228, 20270301] 20270228 = 20270302 ∧
    timely188 [20270228, 20270301] 20240229 20240229 20270302 none false false false = some true ∧
    timely188 [] 20240229 20240229 20270302 none false false false = some false ∧
    timely188 [] 20210301 20210301 20250701 (some 20230630) false false false = some true ∧
    timely188 [] 20210301 20210301 20250701 none false false false = some false ∧
    timely188 [] 20210301 20210301 20250701 none true false false = none := by decide

end RuleGauge.Extern.Contract

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Extern.Contract

@[legal_model] def ruleGPR051 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 51, "条文"⟩,
      "采购人应当按照政府采购合同规定，及时向中标或者成交供应商支付采购资金。政府采购项目资金支付程序，按照国家有关财政资金支付管理的规定执行。"⟩
    methods := [.literal, .systematic]
    conclusion := "每个已过的付款日向中标、成交供应商累计付足；付款日取合同约定日与《保障中小企业款项支付条例》法定付款日中较早者（条例不适用时只看合同）；中央一体化试点单位的政府采购预算支出须匹配政府采购合同，收款人一致且单笔不超过合同金额才放款"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。" }
  (
    @RuleGauge.Extern.Contract.latestDay51,
    @RuleGauge.Extern.Contract.schedule51,
    @RuleGauge.Extern.Contract.paid51,
    @RuleGauge.Extern.Contract.gate5)

@[legal_model] def ruleMOF87073 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 73, "条文"⟩,
      "采购人与中标人应当根据合同的约定依法履行合同义务。政府采购合同的履行、违约责任和解决争议的方法等适用《中华人民共和国合同法》。"⟩
    methods := [.literal, .systematic]
    conclusion := "双方按约定日期履行；所引合同法只对2017-10-01至2020-12-31的事实有对象，2021-01-01起按民法典：约定不明时的补充顺序、质量标准、价款、履行地点、履行期限与费用（第510、511条），违约金调整方向与迟延违约金不免履行（第585条），定金成立、20%上限与超出部分（第586条），定金罚则（第587条），违约金与定金择一及超出定金的损失（第588条），诉讼时效3年、20年最长保护期、分期履行起算、期间末日与节假日顺延（第188、189、201至203条）"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。" }
  (
    @RuleGauge.Extern.Contract.mof73Law,
    (@RuleGauge.Extern.Contract.fill510 Nat),
    @RuleGauge.Extern.Contract.quality511,
    @RuleGauge.Extern.Contract.price511,
    @RuleGauge.Extern.Contract.place511,
    @RuleGauge.Extern.Contract.duty511,
    @RuleGauge.Extern.Contract.cost511,
    @RuleGauge.Extern.Contract.adjust585,
    @RuleGauge.Extern.Contract.stillOwed585,
    @RuleGauge.Extern.Contract.deposit586,
    @RuleGauge.Extern.Contract.giverValue587,
    @RuleGauge.Extern.Contract.claim588,
    @RuleGauge.Extern.Contract.nextKey,
    @RuleGauge.Extern.Contract.roll203,
    @RuleGauge.Extern.Contract.limitStart,
    @RuleGauge.Extern.Contract.timely188)

@[legal_model] def ruleGPL043 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 43, "条文"⟩,
      "政府采购合同适用合同法。采购人和供应商之间的权利和义务，应当按照平等、自愿的原则以合同方式约定。采购人可以委托采购代理机构代表其与供应商签订政府采购合同。由采购代理机构以采购人名义签订合同的，应当提交采购人的授权委托书，作为合同附件。"⟩
    methods := [.literal, .systematic]
    conclusion := "平等自愿及代理签约附授权；所引合同法按事实日期分段：2003-01-01前不适用，2020-12-31前合同法（跨2021-01-01的持续事实走民法典时间效力，待人工），2021-01-01起按民法典（gpl43Law，与87号令第73条的mof73Law一致）"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。" }
  (
    @RuleGauge.Extern.Contract.gpl43Law,
    @RuleGauge.Extern.Contract.otherSide)

end RuleGauge.Sources.Extern.Contract

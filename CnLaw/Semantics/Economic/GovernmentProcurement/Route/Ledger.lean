-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Choice

namespace RuleGauge.Route

/-- Each entry is a distinct purchase. The caller selects an item or category
    key. Run them separately to avoid counting the same transaction twice. -/
@[legal_model] structure LedgerKey where
  purchaser : Nat
  year : Nat
  budgetProject : Nat
  group : Nat
  byCategory : Bool
  deriving Repr, Inhabited, DecidableEq

@[legal_model] structure Purchase where
  purchaser : Nat
  year : Nat
  budgetProject : Nat
  item : Nat
  category : Nat
  kind : Subject
  method : Method
  amount : Nat
  deriving Repr, Inhabited

@[legal_model] def LedgerKey.matchesPurchase (k : LedgerKey) (p : Purchase) : Bool :=
  k.purchaser == p.purchaser && k.year == p.year && k.budgetProject == p.budgetProject &&
  k.group == (if k.byCategory then p.category else p.item) && p.kind != .works &&
  p.method != .publicTender

@[legal_model] def amounts (k : LedgerKey) (xs : List Purchase) : List Nat :=
  (xs.filter k.matchesPurchase).map Purchase.amount

/-- Adjustment or approval must cover this group of purchases. A mixed record
    with only some approvals must first be partitioned and reviewed. -/
@[legal_model] def splitFlag (limit : Nat) (adjusted approved : Bool) (values : List Nat) : Bool :=
  !adjusted && !approved && 2 ≤ values.length && limit < values.sum

@[legal_model] def annualFlag (k : LedgerKey) (limit : Nat) (adjusted approved : Bool)
    (xs : List Purchase) : Bool :=
  splitFlag limit adjusted approved (amounts k xs)

theorem splitFlag_iff (t : Nat) (a b : Bool) (xs : List Nat) :
    splitFlag t a b xs = true ↔
    a = false ∧ b = false ∧ 2 ≤ xs.length ∧ t < xs.sum := by
  simp [splitFlag, and_assoc]

theorem annual_order {xs ys : List Purchase} (perm : xs.Perm ys) (k : LedgerKey)
    (t : Nat) (a b : Bool) : annualFlag k t a b xs = annualFlag k t a b ys := by
  have p := (perm.filter k.matchesPurchase).map Purchase.amount
  simp only [annualFlag, splitFlag, amounts, p.sum_nat, p.length_eq]
  rfl

theorem unrelated_irrelevant (k : LedgerKey) (t : Nat) (a b : Bool) (xs : List Purchase)
    (p : Purchase) (h : k.matchesPurchase p = false) :
    annualFlag k t a b (p :: xs) = annualFlag k t a b xs := by
  simp [annualFlag, amounts, h]

theorem splitPersists (k : LedgerKey) (t : Nat) (a b : Bool) (xs : List Purchase)
    (p : Purchase) (h : annualFlag k t a b xs = true) :
    annualFlag k t a b (p :: xs) = true := by
  simp only [annualFlag, splitFlag_iff, amounts, List.filter_cons] at h ⊢
  split
  · simp only [List.map_cons, List.length_cons, List.sum_cons]
    grind
  · exact h

/-- No per-invoice threshold screen can imply the cumulative test. For
    any positive n, two purchases n+1 each are below 2*n+1, yet exceed
    it together. -/
theorem two_below (n : Nat) (h : 0 < n) :
    approvalDue .services (n+1) (2*n+1) .negotiation = false ∧
    splitFlag (2*n+1) false false [n+1, n+1] = true := by
  simp [approvalDue, splitFlag] <;> grind

/-- 本项目定义的计算结果：`approvalDue` 把 GPR 23"达到……以上"写成 `threshold ≤ budget`（含本数），
`splitFlag` 把 GPR 28"累计资金数额超过"写成严格大于（不含本数），所以单笔恰好等于标准要审批、
两笔合计恰好等于标准不推定。这只验证了作者的取法，不证明条文本身有什么性质；"以上含本数、超过不含"
的依据是民法典第1259条（律师清单第5条）。 -/
theorem equality_boundary (x y : Nat) :
    approvalDue .goods (x+y) (x+y) .inquiry = true ∧
    splitFlag (x+y) false false [x,y] = false := by
  simp [approvalDue, splitFlag]

/-- A conservative internal alert adds the equality case; it cannot be
    substituted for the statutory strict inequality. -/
@[legal_model] def reserveAlert (t : Nat) (xs : List Nat) : Bool := 2 ≤ xs.length && t ≤ xs.sum

theorem alert_sound_for_detection (t : Nat) (xs : List Nat) (a b : Bool)
    (h : splitFlag t a b xs = true) : reserveAlert t xs = true := by
  simp [reserveAlert]
  have m := (splitFlag_iff t a b xs).mp h
  exact ⟨m.2.2.1, Nat.le_of_lt m.2.2.2⟩

theorem alert_only_extra (t : Nat) (xs : List Nat)
    (h : reserveAlert t xs = true) (f : splitFlag t false false xs = false) :
    t = xs.sum := by
  simp [reserveAlert] at h
  simp [splitFlag] at f
  grind

end RuleGauge.Route

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Route.Ledger

@[legal_model] def ruleGPR028 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 28, "条文"⟩,
      "在一个财政年度内，采购人将一个预算项目下的同一品目或者类别的货物、服务采用公开招标以外的方式多次采购，累计资金数额超过公开招标数额标准的，属于以化整为零方式规避公开招标，但项目预算调整或者经批准采用公开招标以外方式采购除外。"⟩
    methods := [.literal, .systematic]
    conclusion := "同年度同预算项目同品目或类别非公开招标累计超标推定化整为零及两项例外"
    scopeNote := "品目或类别归属外部输入" }
  (
    @RuleGauge.Route.LedgerKey.matchesPurchase,
    @RuleGauge.Route.amounts)

@[legal_model] def ruleGPL028 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 28, "条文"⟩,
      "采购人不得将应当以公开招标方式采购的货物或者服务化整为零或者以其他任何方式规避公开招标采购。"⟩
    methods := [.literal, .systematic]
    conclusion := "化整为零推定与其他规避方式"
    scopeNote := "仅剩判断：以化整为零以外的其他任何方式规避公开招标（事实认定）；化整为零推定见annualFlag"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 28, "条文"⟩,
      "在一个财政年度内，采购人将一个预算项目下的同一品目或者类别的货物、服务采用公开招标以外的方式多次采购，累计资金数额超过公开招标数额标准的，属于以化整为零方式规避公开招标，但项目预算调整或者经批准采用公开招标以外方式采购除外。"⟩, .companionNorm, "同年度同预算项目同品目或类别非公开招标累计超标推定化整为零及两项例外"⟩] }
  (
    @RuleGauge.Route.splitFlag,
    @RuleGauge.Route.annualFlag)

@[legal_model] def ruleCK2046007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 7, "条文"⟩,
      "采购限额标准以上，200万元以下的货物和服务采购项目、400万元以下的工程采购项目，适宜由中小企业提供的，采购人应当专门面向中小企业采购。"⟩
    methods := [.literal, .systematic]
    conclusion := "200万/400万以下适宜项目专门面向中小企业"
    scopeNote := "仅剩判断：项目是否适宜由中小企业提供；采购限额标准数值由集中采购目录及标准另定，作输入" }
  @RuleGauge.Route.reserveAlert

end RuleGauge.Sources.Route.Ledger

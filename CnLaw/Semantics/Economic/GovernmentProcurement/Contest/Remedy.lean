-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Procedure
namespace RuleGauge.Contest

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Phase where
  | beforeAward | named | signed | partialPerformance | performed
  deriving Repr, DecidableEq

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Impact where
  | none | possible | established
  deriving Repr, DecidableEq

/-- `reviewRemainder` is not a GPR-054 measure: `hold` never returns it (`hold_ne_review`).
How the unperformed part is dealt with is decided later, in the complaint decision
(`Outcome.assessRemainder`). -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Hold where
  | none | deferSignature | stopPerformance | reviewRemainder
  deriving Repr, DecidableEq

/-- GPR-054: a challenged matter that may affect the award → the purchaser defers signing;
"已经签订合同的，应当中止履行合同". 已修正：部分履行的合同也已签订，同样中止履行
（原先返回 `reviewRemainder`）。 -/
@[legal_model] def hold (possible : Bool) (p : Phase) : Hold :=
  if !possible then .none else
  match p with
  | .beforeAward | .named => .deferSignature
  | .signed | .partialPerformance => .stopPerformance
  | .performed => .none

theorem hold_signed : hold true .signed = .stopPerformance := rfl

/-- GPR-054 "已经签订合同的，应当中止履行合同": a partly performed contract is signed, so its
performance is suspended (the old definition returned `reviewRemainder` here). -/
theorem hold_partial : hold true .partialPerformance = .stopPerformance := rfl

/-- The challenge-stage hold is one of: nothing, defer signing, suspend performance. -/
theorem hold_ne_review (b : Bool) (p : Phase) : hold b p ≠ .reviewRemainder := by
  cases b <;> cases p <;> simp [hold]

/-- MOF94-032 (二)(三): "合格供应商符合法定数量时，可以从合格的中标或者成交候选人中另行确定".
`qualified`: supplier IDs after any legally required grouping, as found at evaluation.
`unavailable`: suppliers found no longer qualified (e.g. the original winner whose bid
relied on false material); they are neither counted towards the statutory number nor named.
A qualified original winner whose award is void for another reason still counts. -/
@[legal_model] structure Alternatives where
  qualified : List Nat
  threshold : Nat
  original : Nat
  recommended : List Nat
  unavailable : List Nat := []
  deriving Repr

@[legal_model] def Alternatives.pool (a : Alternatives) : List Nat :=
  a.recommended.filter (fun n => decide (n ≠ a.original ∧ n ∈ a.qualified ∧ n ∉ a.unavailable))

/-- Qualified suppliers still counted: `qualified` without duplicates and without
`unavailable`. -/
@[legal_model] def Alternatives.counted (a : Alternatives) : List Nat :=
  a.qualified.eraseDups.filter (fun n => decide (n ∉ a.unavailable))

/-- "合格供应商符合法定数量". Fix of review3 r5 #7: the count used to include suppliers marked
`unavailable` (no longer qualified), so three bidders with one disqualified still met a
threshold of three. -/
@[legal_model] def Alternatives.meets (a : Alternatives) : Bool :=
  decide (0 < a.threshold ∧ a.threshold ≤ a.counted.length)

@[legal_model] def Alternatives.replace (a : Alternatives) : Bool := a.meets && !a.pool.isEmpty

theorem pool_iff (a : Alternatives) (n : Nat) :
    n ∈ a.pool ↔ n ∈ a.recommended ∧ n ≠ a.original ∧ n ∈ a.qualified ∧ n ∉ a.unavailable := by
  simp [Alternatives.pool]

/-- A supplier marked `unavailable` never helps reach the statutory number: the count is
the same as with that supplier removed from `qualified`. -/
theorem unavailable_not_counted (a : Alternatives) (n : Nat) (h : n ∈ a.unavailable) :
    n ∉ a.counted := by
  simp [Alternatives.counted, List.mem_filter, h]

theorem replace_gate (a : Alternatives) (h : a.replace = true) :
    0 < a.threshold ∧ a.threshold ≤ a.counted.length ∧
    ∃ n ∈ a.recommended, n ≠ a.original ∧ n ∈ a.qualified ∧ n ∉ a.unavailable := by
  simp [Alternatives.replace,Alternatives.meets] at h
  obtain ⟨n,hn⟩ := List.exists_mem_of_ne_nil _ h.2
  exact ⟨h.1.1,h.1.2,n,(pool_iff ..).mp hn⟩

@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive Reply where
  | continueProcess | amendContinue | amendRestart | nameAnother | restart
  deriving Repr, DecidableEq

@[legal_model] def answer (s : Subject) (substantiated : Bool) (effect : Impact)
    (canAmend : Bool) (a : Alternatives) : Reply :=
  if !substantiated || decide (effect = .none) then .continueProcess
  else if s = .documents then if canAmend then .amendContinue else .amendRestart
  else if a.replace then .nameAnother else .restart

/-- Record causal change from the reply, including a change in price or
item even if the supplier did not change. -/
@[legal_model] def changeReport (oldId newId : Option Nat) (priceOrItemOrOtherChange : Bool) : Bool :=
  decide (oldId ≠ newId) || priceOrItemOrOtherChange

theorem same_winner_changed_result (n : Nat) :
    changeReport (some n) (some n) true = true := by simp [changeReport]

theorem reply_document (impact : Impact) (h : impact ≠ .none) (b : Bool) (a : Alternatives) :
    answer .documents true impact b a = if b then .amendContinue else .amendRestart := by
  simp [answer,h]

@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive Outcome where
  | continueProcess | restart | invalidateRestart | invalidateReplace
  | rescindRestart | rescindReplace | damagesRoute | performedNoLoss
  | cancelInvalid | assessRemainder
  deriving Repr, DecidableEq

/-- Only the remedy axis. Any liability or reporting duties remain separate. -/
@[legal_model] def outcome (p : Phase) (alternate loss : Bool) : Outcome :=
  match p with
  | .beforeAward => .restart
  | .named => if alternate then .invalidateReplace else .invalidateRestart
  | .signed => if alternate then .rescindReplace else .rescindRestart
  | .partialPerformance => .assessRemainder
  | .performed => if loss then .damagesRoute else .performedNoLoss

@[legal_model] def resolve (s : Subject) (p : Phase) (i : Impact) (a : Alternatives) (loss : Bool) : Outcome :=
  if s = .cancellation then .cancelInvalid
  else if i = .none then .continueProcess
  else outcome p (decide (s ≠ .documents) && a.replace) loss

@[legal_model] def Outcome.replaces : Outcome → Bool
  | .invalidateReplace | .rescindReplace => true
  | _ => false

theorem replace_iff (s : Subject) (p : Phase) (i : Impact) (a : Alternatives) (loss : Bool) :
    (resolve s p i a loss).replaces = true ↔
      (s = .procedure ∨ s = .result) ∧ (p = .named ∨ p = .signed) ∧
      i ≠ .none ∧ a.replace = true := by
  cases s <;> cases p <;> cases i <;> cases loss <;> cases h : a.replace <;>
    simp [resolve,outcome,Outcome.replaces,h]

theorem documents_never_replace (p : Phase) (i : Impact) (a : Alternatives) (loss : Bool) :
    (resolve .documents p i a loss).replaces ≠ true := by
  simp [replace_iff]

theorem award_performed (s : Subject) (h : s ≠ .cancellation) (i : Impact)
    (hi : i ≠ .none) (a : Alternatives) :
    resolve s .performed i a true = .damagesRoute := by
  simp [resolve,h,hi,outcome]

/-- Reverse check (review3 r5 #7): three qualified, threshold three, the original winner 1
disqualified for false material. Before the fix `meets` was true and the result
`invalidateReplace`; now only two count, so the purchase is restarted. -/
theorem disqualified_original_not_counted :
    let a : Alternatives := ⟨[1,2,3], 3, 1, [2,3], [1]⟩
    a.meets = false ∧ resolve .result .named .established a false = .invalidateRestart ∧
    resolve .result .named .established { a with unavailable := [] } false =
      .invalidateReplace := by
  decide

/-- The generic supervisory route has its own triggers and candidate test. -/
@[legal_model] structure Irregularity where
  article71or72 : Bool := false
  otherLawOrRegulation : Bool := false
  order87Art77or78 : Bool := false
  corrected : Bool := false
  remainingImpact : Impact := .none
  invalidBySeparateRule : Bool := false
  deriving Repr

@[legal_model] def Irregularity.triggered (v : Irregularity) : Bool :=
  let affects := decide (v.remainingImpact ≠ .none)
  (v.article71or72 && affects) ||
    (v.otherLawOrRegulation && ((v.corrected && affects) || v.invalidBySeparateRule)) ||
    (v.order87Art77or78 && v.corrected && affects)

@[legal_model] def supervise (v : Irregularity) (p : Phase) (a : Alternatives) (loss : Bool) : Option Outcome :=
  if v.triggered then some (outcome p (!a.pool.isEmpty) loss) else none

theorem order_needs_correction (i : Impact) (p : Phase) (a : Alternatives) (b : Bool) :
    supervise { order87Art77or78 := true, remainingImpact := i } p a b = none := by
  simp [supervise,Irregularity.triggered]

theorem different_routes (a : Alternatives) (n : a.pool ≠ []) (m : a.meets = false) :
    supervise { article71or72 := true, remainingImpact := .possible } .named a false =
      some .invalidateReplace ∧
    resolve .result .named .possible a false = .invalidateRestart := by
  simp [supervise,Irregularity.triggered,outcome,n,resolve,Alternatives.replace,m]

@[legal_model] structure Misconduct where
  invented : Bool := false
  falseMaterial : Bool := false
  illegalSource : Bool := false
  seriousDoubt : Bool := false
  documentedSource : Bool := false
  deriving Repr

@[legal_model] def malicious (m : Misconduct) : Bool :=
  m.invented || m.falseMaterial || m.illegalSource || (m.seriousDoubt && !m.documentedSource)

theorem doubtful_evidence (m : Misconduct) (h : m.seriousDoubt = true)
    (f : m.documentedSource = false) : malicious m = true := by
  simp [malicious,h,f]

@[legal_model] structure Evidence where
  abuse : Misconduct := {}
  withdrawalWritten : Bool := false
  newInadmissibility : Bool := false
  complainantBurden : Bool := false
  supplied : Bool := false
  respondentSubmitted : Bool := true
  findings : Option Bool := none
  deriving Repr

@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive Disposal where
  | awaitInvestigation | terminate | reject | concurrentGrounds | upheld (effect : Outcome)
  deriving Repr, DecidableEq

@[legal_model] def rejectGround (e : Evidence) : Bool :=
  malicious e.abuse || e.newInadmissibility || (e.complainantBurden && !e.supplied) ||
    decide (e.findings = some false)

/-- Enter after acceptance. Do not invent a priority between a written
withdrawal and a simultaneously established mandatory rejection ground. -/
@[legal_model] def dispose (e : Evidence) (s : Subject) (p : Phase) (i : Impact)
    (a : Alternatives) (loss : Bool) : Disposal :=
  if e.withdrawalWritten then if rejectGround e then .concurrentGrounds else .terminate
  else if rejectGround e then .reject
  else if e.findings = some true then .upheld (resolve s p i a loss) else .awaitInvestigation

@[legal_model] def waivedExplanation (e : Evidence) : Bool := !e.respondentSubmitted

theorem no_automatic_success (e : Evidence) (s : Subject) (p : Phase) (i : Impact)
    (a : Alternatives) (loss : Bool) :
    dispose { e with respondentSubmitted := false } s p i a loss =
      dispose { e with respondentSubmitted := true } s p i a loss := rfl

theorem upheld_gate (e : Evidence) (s : Subject) (p : Phase) (i : Impact)
    (a : Alternatives) (loss : Bool) (out : Outcome)
    (h : dispose e s p i a loss = .upheld out) :
    e.withdrawalWritten = false ∧ malicious e.abuse = false ∧
    e.findings = some true ∧ out = resolve s p i a loss := by
  unfold dispose at h
  split at h
  · split at h <;> contradiction
  rename_i nw
  split at h
  · contradiction
  rename_i valid
  split at h
  · rename_i ver
    simp [rejectGround] at valid
    exact ⟨by simpa using nw,valid.1.1.1,ver,(congrArg id (Disposal.upheld.inj h)).symm⟩
  · contradiction

end RuleGauge.Contest

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Contest.Remedy

@[legal_model] def ruleGPR054 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 54, "条文"⟩,
      "询问或者质疑事项可能影响中标、成交结果的，采购人应当暂停签订合同，已经签订合同的，应当中止履行合同。"⟩
    methods := [.literal, .systematic]
    conclusion := "可能影响时暂停签约或中止履行"
    scopeNote := "仅剩判断：询问或质疑事项是否“可能影响”中标、成交结果；采购人依本条暂停随询问、质疑事项的处理而结束，原文不需天数，不构成空档；hold_without_end 只并列它与94号令第28条30日上限" }
  @RuleGauge.Contest.hold

@[legal_model] def ruleGPL073 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 73, "条文"⟩,
      "有前两条违法行为之一影响中标、成交结果或者可能影响中标、成交结果的，按下列情况分别处理：（一）未确定中标、成交供应商的，终止采购活动；（二）中标、成交供应商已经确定但采购合同尚未履行的，撤销合同，从合格的中标、成交候选人中另行确定中标、成交供应商；（三）采购合同已经履行的，给采购人、供应商造成损失的，由责任人承担赔偿责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "影响或可能影响后的三种处理，对照条例第71条"
    scopeNote := "仅剩判断：是否“影响或者可能影响”中标成交结果、损失与责任人；本条第(二)项未规定无合格候选人(条例第71条补为重新采购，law73_no_fallback)；部分履行在本条与条例第71条均无规定（partial73）"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 71, "条文"⟩,
      "有政府采购法第七十一条、第七十二条规定的违法行为之一，影响或者可能影响中标、成交结果的，依照下列规定处理：（一）未确定中标或者成交供应商的，终止本次政府采购活动，重新开展政府采购活动。（二）已确定中标或者成交供应商但尚未签订政府采购合同的，中标或者成交结果无效，从合格的中标或者成交候选人中另行确定中标或者成交供应商；没有合格的中标或者成交候选人的，重新开展政府采购活动。（三）政府采购合同已签订但尚未履行的，撤销合同，从合格的中标或者成交候选人中另行确定中标或者成交供应商；没有合格的中标或者成交候选人的，重新开展政府采购活动。（四）政府采购合同已经履行，给采购人、供应商造成损失的，由责任人承担赔偿责任。政府采购当事人有其他违反政府采购法或者本条例规定的行为，经改正后仍然影响或者可能影响中标、成交结果或者依法被认定为中标、成交无效的，依照前款规定处理。"⟩, .companionNorm, "主违法其他违法改正后及依法无效分流"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 79, "条文"⟩,
      "有本办法第七十七条、第七十八条规定的违法行为之一，经改正后仍然影响或者可能影响中标结果的，依照政府采购法实施条例第七十一条规定处理。"⟩, .companionNorm, "改正后仍有影响才按此条转接"⟩] }
  (
    @RuleGauge.Contest.Alternatives.pool,
    @RuleGauge.Contest.outcome,
    @RuleGauge.Contest.supervise)

@[legal_model] def ruleMOF94032 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 32, "条文"⟩,
      "投诉人对采购过程或者采购结果提起的投诉事项，财政部门经查证属实的，应当认定投诉事项成立。经认定成立的投诉事项不影响采购结果的，继续开展采购活动；影响或者可能影响采购结果的，财政部门按照下列情况处理：（一）未确定中标或者成交供应商的，责令重新开展采购活动。（二）已确定中标或者成交供应商但尚未签订政府采购合同的，认定中标或者成交结果无效。合格供应商符合法定数量时，可以从合格的中标或者成交候选人中另行确定中标或者成交供应商的，应当要求采购人依法另行确定中标、成交供应商；否则责令重新开展采购活动。（三）政府采购合同已经签订但尚未履行的，撤销合同。合格供应商符合法定数量时，可以从合格的中标或者成交候选人中另行确定中标或者成交供应商的，应当要求采购人依法另行确定中标、成交供应商；否则责令重新开展采购活动。（四）政府采购合同已经履行，给他人造成损失的，相关当事人可依法提起诉讼,由责任人承担赔偿责任。投诉人对废标行为提起的投诉事项成立的，财政部门应当认定废标行为无效。"⟩
    methods := [.literal, .systematic]
    conclusion := "过程结果投诉另定门槛及废标特别规则"
    scopeNote := "仅剩判断：投诉事项是否查证属实、是否影响结果、候选人是否合格（不再合格者记入 unavailable，不计入法定数量）；“法定数量”依所适用采购方式外部给出；与实施条例第71条不设数量门槛不同（reg71_no_threshold）" }
  (
    @RuleGauge.Contest.Alternatives.counted,
    @RuleGauge.Contest.Alternatives.meets,
    @RuleGauge.Contest.Alternatives.replace)

@[legal_model] def ruleMOF94016 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 16, "条文"⟩,
      "采购人、采购代理机构认为供应商质疑不成立，或者成立但未对中标、成交结果构成影响的，继续开展采购活动；认为供应商质疑成立且影响或者可能影响中标、成交结果的，按照下列情况处理：（一）对采购文件提出的质疑，依法通过澄清或者修改可以继续开展采购活动的，澄清或者修改采购文件后继续开展采购活动；否则应当修改采购文件后重新开展采购活动。（二）对采购过程、中标或者成交结果提出的质疑，合格供应商符合法定数量时，可以从合格的中标或者成交候选人中另行确定中标、成交供应商的，应当依法另行确定中标、成交供应商；否则应当重新开展采购活动。质疑答复导致中标、成交结果改变的，采购人或者采购代理机构应当将有关情况书面报告本级财政部门。"⟩
    methods := [.literal, .systematic]
    conclusion := "文件变更或重启及候选另定和结果改变报告"
    scopeNote := "仅剩判断：质疑是否成立、是否影响或可能影响结果、能否依法通过澄清或修改继续采购" }
  (
    @RuleGauge.Contest.answer,
    @RuleGauge.Contest.changeReport)

@[legal_model] def ruleMOF94031 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 31, "条文"⟩,
      "投诉人对采购文件提起的投诉事项，财政部门经查证属实的，应当认定投诉事项成立。经认定成立的投诉事项不影响采购结果的，继续开展采购活动；影响或者可能影响采购结果的，财政部门按照下列情况处理：（一）未确定中标或者成交供应商的，责令重新开展采购活动。（二）已确定中标或者成交供应商但尚未签订政府采购合同的，认定中标或者成交结果无效，责令重新开展采购活动。（三）政府采购合同已经签订但尚未履行的，撤销合同，责令重新开展采购活动。（四）政府采购合同已经履行，给他人造成损失的，相关当事人可依法提起诉讼，由责任人承担赔偿责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "文件投诉查实分阶段重启和赔偿途径"
    scopeNote := "仅剩判断：投诉事项是否查证属实、是否影响或可能影响采购结果、是否造成损失；空档：合同部分履行不在（三）（四）任一项（partial_performance_gap）"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 32, "条文"⟩,
      "投诉人对采购过程或者采购结果提起的投诉事项，财政部门经查证属实的，应当认定投诉事项成立。经认定成立的投诉事项不影响采购结果的，继续开展采购活动；影响或者可能影响采购结果的，财政部门按照下列情况处理：（一）未确定中标或者成交供应商的，责令重新开展采购活动。（二）已确定中标或者成交供应商但尚未签订政府采购合同的，认定中标或者成交结果无效。合格供应商符合法定数量时，可以从合格的中标或者成交候选人中另行确定中标或者成交供应商的，应当要求采购人依法另行确定中标、成交供应商；否则责令重新开展采购活动。（三）政府采购合同已经签订但尚未履行的，撤销合同。合格供应商符合法定数量时，可以从合格的中标或者成交候选人中另行确定中标或者成交供应商的，应当要求采购人依法另行确定中标、成交供应商；否则责令重新开展采购活动。（四）政府采购合同已经履行，给他人造成损失的，相关当事人可依法提起诉讼,由责任人承担赔偿责任。投诉人对废标行为提起的投诉事项成立的，财政部门应当认定废标行为无效。"⟩, .relatedProvision, "过程结果投诉另定门槛及废标特别规则"⟩] }
  (
    @RuleGauge.Contest.resolve,
    @RuleGauge.Contest.Outcome.replaces)

@[legal_model] def ruleMOF87079 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 79, "条文"⟩,
      "有本办法第七十七条、第七十八条规定的违法行为之一，经改正后仍然影响或者可能影响中标结果的，依照政府采购法实施条例第七十一条规定处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "改正后仍有影响才按此条转接"
    scopeNote := "仅剩判断：改正后是否仍影响或可能影响中标结果；本条无“依法被认定为中标无效”一支（mof79_no_invalidity_route）" }
  @RuleGauge.Contest.Irregularity.triggered

@[legal_model] def ruleGPR057 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 57, "条文"⟩,
      "投诉人捏造事实、提供虚假材料或者以非法手段取得证明材料进行投诉的，财政部门应当予以驳回。财政部门受理投诉后，投诉人书面申请撤回投诉的，财政部门应当终止投诉处理程序。"⟩
    methods := [.literal, .systematic]
    conclusion := "恶意驳回与受理后书面撤回"
    scopeNote := "仅剩判断：是否捏造事实、提供虚假材料或以非法手段取得证明材料；撤回与驳回事由并存时不擅设先后（overlap_visible）；冲突：94号令第29条（四）来源存疑即视为非法取得的推定超出本条（presumption_only_order94）"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 29, "条文"⟩,
      "投诉处理过程中，有下列情形之一的，财政部门应当驳回投诉：（一）受理后发现投诉不符合法定受理条件；（二）投诉事项缺乏事实依据，投诉事项不成立；（三）投诉人捏造事实或者提供虚假材料；（四）投诉人以非法手段取得证明材料。证据来源的合法性存在明显疑问，投诉人无法证明其取得方式合法的，视为以非法手段取得证明材料。"⟩, .companionNorm, "四种驳回事由及非法来源推定"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 31, "条文"⟩,
      "投诉人对采购文件提起的投诉事项，财政部门经查证属实的，应当认定投诉事项成立。经认定成立的投诉事项不影响采购结果的，继续开展采购活动；影响或者可能影响采购结果的，财政部门按照下列情况处理：（一）未确定中标或者成交供应商的，责令重新开展采购活动。（二）已确定中标或者成交供应商但尚未签订政府采购合同的，认定中标或者成交结果无效，责令重新开展采购活动。（三）政府采购合同已经签订但尚未履行的，撤销合同，责令重新开展采购活动。（四）政府采购合同已经履行，给他人造成损失的，相关当事人可依法提起诉讼，由责任人承担赔偿责任。"⟩, .companionNorm, "文件投诉查实分阶段重启和赔偿途径"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 32, "条文"⟩,
      "投诉人对采购过程或者采购结果提起的投诉事项，财政部门经查证属实的，应当认定投诉事项成立。经认定成立的投诉事项不影响采购结果的，继续开展采购活动；影响或者可能影响采购结果的，财政部门按照下列情况处理：（一）未确定中标或者成交供应商的，责令重新开展采购活动。（二）已确定中标或者成交供应商但尚未签订政府采购合同的，认定中标或者成交结果无效。合格供应商符合法定数量时，可以从合格的中标或者成交候选人中另行确定中标或者成交供应商的，应当要求采购人依法另行确定中标、成交供应商；否则责令重新开展采购活动。（三）政府采购合同已经签订但尚未履行的，撤销合同。合格供应商符合法定数量时，可以从合格的中标或者成交候选人中另行确定中标或者成交供应商的，应当要求采购人依法另行确定中标、成交供应商；否则责令重新开展采购活动。（四）政府采购合同已经履行，给他人造成损失的，相关当事人可依法提起诉讼,由责任人承担赔偿责任。投诉人对废标行为提起的投诉事项成立的，财政部门应当认定废标行为无效。"⟩, .companionNorm, "过程结果投诉另定门槛及废标特别规则"⟩] }
  (
    @RuleGauge.Contest.malicious,
    @RuleGauge.Contest.dispose)

@[legal_model] def ruleMOF94025 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 25, "条文"⟩,
      "应当由投诉人承担举证责任的投诉事项，投诉人未提供相关证据、依据和其他有关材料的，视为该投诉事项不成立；被投诉人未按照投诉答复通知书要求提交相关证据、依据和其他有关材料的，视同其放弃说明权利，依法承担不利后果。"⟩
    methods := [.literal, .systematic]
    conclusion := "未举证与放弃说明不同后果"
    scopeNote := "仅剩判断：哪些投诉事项“应当由投诉人承担举证责任”、“不利后果”的具体内容"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 29, "条文"⟩,
      "投诉处理过程中，有下列情形之一的，财政部门应当驳回投诉：（一）受理后发现投诉不符合法定受理条件；（二）投诉事项缺乏事实依据，投诉事项不成立；（三）投诉人捏造事实或者提供虚假材料；（四）投诉人以非法手段取得证明材料。证据来源的合法性存在明显疑问，投诉人无法证明其取得方式合法的，视为以非法手段取得证明材料。"⟩, .relatedProvision, "四种驳回事由及非法来源推定"⟩] }
  (
    @RuleGauge.Contest.rejectGround,
    @RuleGauge.Contest.waivedExplanation)

end RuleGauge.Sources.Contest.Remedy

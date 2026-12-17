-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Abandon.Ground
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender.Submission

/-!
What follows a stop: GPL 37 (retender, or another method with prior
approval), MOF87 43 (correct and retender, or finance approval), MOF87 65
(stop and record; once the purchaser or agent confirms, amend the documents
and restart), MOF87 29 / GPL 37 (task cancelled: end).
-/
namespace RuleGauge.Abandon

/-- Who approved a change of method. -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Approver where
  /-- 设区的市、自治州以上人民政府采购监督管理部门 (the finance department). -/
  | financeCity
  /-- 设区的市、自治州以上政府有关部门 other than finance (GPL 37 only). -/
  | deptCity
  /-- GPR 78: county under direct provincial finance management, with
      provincial approval to exercise the city-level power. -/
  | county (provinceDirect provincialGrant : Bool)
  | other
  deriving DecidableEq, Repr

/-- GPL 37 with GPR 78. -/
@[legal_model] def Approver.law37 : Approver → Bool
  | .financeCity | .deptCity => true
  | .county d p => d && p
  | .other => false

/-- MOF87 43(2) "报财政部门批准", read with GPR 23 and GPR 78. -/
@[legal_model] def Approver.finance : Approver → Bool
  | .financeCity => true
  | .county d p => d && p
  | _ => false

theorem finance_within_law37 (a : Approver) (h : a.finance = true) : a.law37 = true := by
  cases a <;> simp_all [Approver.finance, Approver.law37]

/-- Choices and findings after the stop. `approvedAt` and `newStart` are
    event ordinals, so "在采购活动开始前" is strict order. -/
@[legal_model] structure Request where
  /-- MOF87 43 applies: the procurement project is at or above the
      public-tender threshold ("公开招标数额标准以上的采购项目"), whether it
      was tendered openly or by invitation. -/
  mof43 : Bool
  /-- MOF87 43(1): unreasonable terms or a non-compliant procedure. -/
  faulty : Bool
  /-- MOF87 65: after the panel stopped and recorded, the purchaser or
      agent confirmed the defect ("采购人或者采购代理机构确认后"). Same input
      as `Tender.ReviewFacts.fileConfirmed`. -/
  fileConfirmed : Bool
  /-- Task cancelled after the stop for a major change (GPL 37 exception). -/
  laterCancelled : Bool
  wantsOther : Bool
  approver : Approver
  approvedAt : Option Nat
  newStart : Nat
  deriving Repr

@[legal_model] def Request.prior (r : Request) : Bool :=
  match r.approvedAt with
  | some t => decide (t < r.newStart)
  | none => false

/-- GPL 37 second clause, and MOF87 43(2) where it applies. -/
@[legal_model] def Request.switchApproved (r : Request) : Bool :=
  r.wantsOther && r.prior && r.approver.law37 && (!r.mof43 || r.approver.finance)

/-- Some head-count shortage (MOF87 41/43/44, GPL 36(1)) is established at
    checkpoint `s`, whatever ground is named primary there. -/
@[legal_model] def shortageAt (x : Facts) (s : Stage) : Bool :=
  priority.any fun g => g.shortage && fires x g s

/-- Duty to correct before restarting, judged on every ground established at
    the halting checkpoint `s`, not only the primary one: MOF87 43(1) when a
    shortage is established there, MOF87 43 applies and the documents or
    procedure are faulty; MOF87 65 when the file defect is established there
    and the purchaser or agent confirmed it. -/
@[legal_model] def mustAmend (x : Facts) (s : Stage) (r : Request) : Bool :=
  shortageAt x s && r.mof43 && r.faulty || fires x .fileDefect s && r.fileConfirmed

/-- MOF87 65 before confirmation: evaluation stopped, the panel communicates
    with the purchaser or agent and records it; nothing is decided yet. -/
@[legal_model] def awaiting (x : Facts) (s : Stage) (r : Request) : Bool :=
  fires x .fileDefect s && !r.fileConfirmed

@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive Destination where
  | proceed
  /-- GPL 37 exception; MOF87 29 termination. -/
  | ended
  /-- GPL 37 first clause. `amendFirst`: MOF87 43(1) or 65 require the
      documents or procedure to be corrected before restarting. -/
  | retender (amendFirst : Bool)
  /-- GPL 37 second clause; MOF87 43(2). -/
  | otherMethod
  /-- MOF87 65 unconfirmed: stop, communicate and record
      (`Tender.Next.stopCommunicateRecord`). -/
  | stopRecord
  deriving DecidableEq, Repr

@[legal_model] def cancelledAny (x : Facts) (r : Request) : Bool := x.cancelledAt.isSome || r.laterCancelled

@[legal_model] def route (x : Facts) (r : Request) : Destination :=
  match halt x with
  | none => .proceed
  | some (s, _) =>
    if cancelledAny x r then .ended
    else if mustAmend x s r then .retender true
    else if awaiting x s r then .stopRecord
    else if r.switchApproved then .otherMethod
    else .retender false

theorem cancel_halts (x : Facts) (h : x.cancelledAt.isSome = true) : (halt x).isSome = true := by
  have := halted_iff x
  rw [← halt_isSome] at this
  simp only [this, Fulfil.mustAbort, Facts.legacy, h, Bool.or_true, Bool.true_or]

/-- The five mutually exclusive and jointly exhaustive branches. -/
@[legal_model] def branches (x : Facts) (r : Request) : List Bool :=
  match halt x with
  | none => [true, false, false, false, false, false]
  | some (s, _) =>
    [false, cancelledAny x r, !cancelledAny x r && mustAmend x s r,
     !cancelledAny x r && !mustAmend x s r && awaiting x s r,
     !cancelledAny x r && !mustAmend x s r && !awaiting x s r && r.switchApproved,
     !cancelledAny x r && !mustAmend x s r && !awaiting x s r && !r.switchApproved]

theorem exactly_one_branch (x : Facts) (r : Request) : (branches x r).count true = 1 := by
  unfold branches
  generalize halt x = p
  cases p with
  | none => rfl
  | some p =>
    obtain ⟨s, _⟩ := p
    simp only
    cases cancelledAny x r <;> cases mustAmend x s r <;> cases awaiting x s r <;>
      cases r.switchApproved <;> decide

theorem route_by_branch (x : Facts) (r : Request) :
    route x r = (match branches x r with
      | [true, _, _, _, _, _] => .proceed
      | [_, true, _, _, _, _] => .ended
      | [_, _, true, _, _, _] => .retender true
      | [_, _, _, true, _, _] => .stopRecord
      | [_, _, _, _, true, _] => .otherMethod
      | _ => .retender false) := by
  unfold route branches
  cases halt x with
  | none => rfl
  | some p =>
    obtain ⟨s, _⟩ := p
    simp only
    cases cancelledAny x r <;> cases mustAmend x s r <;> cases awaiting x s r <;>
      cases r.switchApproved <;> rfl

/-- GPL 37 exception and MOF87 29: ending without retender happens exactly
    on cancellation; no other ground lets the purchaser simply walk away. -/
theorem ended_iff (x : Facts) (r : Request) :
    route x r = .ended ↔ (primary x).isSome = true ∧ cancelledAny x r = true := by
  unfold route primary
  cases halt x with
  | none => simp
  | some p =>
    obtain ⟨s, _⟩ := p
    simp only [Option.map_some, Option.isSome_some, true_and]
    cases cancelledAny x r <;> cases mustAmend x s r <;> cases awaiting x s r <;>
      cases r.switchApproved <;> simp

theorem cancellation_ends (x : Facts) (r : Request) (h : x.cancelledAt.isSome = true) :
    route x r = .ended :=
  (ended_iff x r).mpr ⟨by simpa [primary] using cancel_halts x h, by simp [cancelledAny, h]⟩

/-- GPL 37, MOF87 43(2): no change of method without prior approval by a
    competent body (a finance body where MOF87 43 applies), no cancellation,
    no duty to correct and no pending MOF87 65 confirmation at the halting
    checkpoint. -/
theorem no_switch_without_approval (x : Facts) (r : Request) (h : route x r = .otherMethod) :
    r.wantsOther = true ∧ (∃ t, r.approvedAt = some t ∧ t < r.newStart) ∧
      r.approver.law37 = true ∧ (r.mof43 = true → r.approver.finance = true) ∧
      cancelledAny x r = false ∧
      ∃ s g, halt x = some (s, g) ∧ mustAmend x s r = false ∧ awaiting x s r = false := by
  unfold route at h
  cases hp : halt x with
  | none => simp [hp] at h
  | some p =>
    obtain ⟨s, g⟩ := p
    simp only [hp] at h
    cases hc : cancelledAny x r <;> cases hm : mustAmend x s r <;> cases ha : awaiting x s r <;>
      cases hs : r.switchApproved <;> simp [hc, hm, ha, hs] at h
    simp only [Request.switchApproved, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs
    obtain ⟨⟨⟨w, pr⟩, l⟩, f⟩ := hs
    refine ⟨w, ?_, l, ?_, rfl, s, g, rfl, hm, ha⟩
    · unfold Request.prior at pr
      cases e : r.approvedAt with
      | none => simp [e] at pr
      | some t => exact ⟨t, rfl, by simpa [e] using pr⟩
    · intro m
      rcases f with f | f
      · simp [m] at f
      · exact f

/-- A duty to correct, once established at the halting checkpoint, decides
    the destination whatever approval was obtained. For MOF87 43(1) this is
    the text: "改正后依法重新招标". For MOF87 65 the text says only "修改招标
    文件，重新组织采购活动"; reading it as a retender that excludes a switch
    of method is this model's interpretive choice. -/
theorem amend_forced (x : Facts) (r : Request) (s : Stage) (g : Ground)
    (hp : halt x = some (s, g)) (hm : mustAmend x s r = true) (hc : cancelledAny x r = false) :
    route x r = .retender true := by
  simp [route, hp, hm, hc]

/-- MOF87 43(1) is not lost when another ground is named first: whenever a
    shortage is established at the halting checkpoint of a MOF87 43 project
    with faulty documents or procedure, the destination is correct-and-retender. -/
theorem shortage_faulty_amends (x : Facts) (r : Request) (s : Stage) (g g' : Ground)
    (hp : halt x = some (s, g)) (sh : g'.shortage = true) (f : fires x g' s = true)
    (m : r.mof43 = true) (fa : r.faulty = true) (hc : cancelledAny x r = false) :
    route x r = .retender true := by
  apply amend_forced x r s g hp _ hc
  have : shortageAt x s = true := by
    simp only [shortageAt, List.any_eq_true, Bool.and_eq_true]
    exact ⟨g', by cases g' <;> simp [priority], sh, f⟩
  simp [mustAmend, this, m, fa]

/-- MOF87 65 is not lost behind a shortage named first: a confirmed file
    defect at the halting checkpoint always means correct-and-retender; an
    unconfirmed one means stop and record. -/
theorem file_defect_decides (x : Facts) (r : Request) (s : Stage) (g : Ground)
    (hp : halt x = some (s, g)) (f : fires x .fileDefect s = true)
    (hc : cancelledAny x r = false) :
    route x r = (if r.fileConfirmed then .retender true
      else if shortageAt x s && r.mof43 && r.faulty then .retender true else .stopRecord) := by
  cases hk : r.fileConfirmed <;>
    cases hs : (shortageAt x s && r.mof43 && r.faulty) <;>
    simp_all [route, mustAmend, awaiting]

/-- A file defect at the halting checkpoint never allows a change of method. -/
theorem file_defect_never_switch (x : Facts) (r : Request) (s : Stage) (g : Ground)
    (hp : halt x = some (s, g)) (f : fires x .fileDefect s = true) :
    route x r ≠ .otherMethod := by
  intro h
  obtain ⟨_, _, _, _, _, s', g', e, m, a⟩ := no_switch_without_approval x r h
  rw [hp] at e
  cases e
  cases k : r.fileConfirmed <;> simp_all [mustAmend, awaiting]

/-- Which ground, named primary, can lead to which destination. A ground
    named first can still be followed by correct-and-retender (a shortage
    or confirmed file defect at the same checkpoint) or by stop-and-record
    (a file defect at evaluation); the two counts checked before evaluation
    never meet a file defect. -/
@[legal_model] def compatible : Ground → Destination → Bool
  | _, .proceed => false
  | _, .ended => true
  | .cancelled, _ => false
  | .fileDefect, .retender true => true
  | .fileDefect, .stopRecord => true
  | .fileDefect, _ => false
  | .fewBids, .stopRecord => false
  | .fewQualified, .stopRecord => false
  | _, _ => true

theorem primary_cancelled (x : Facts) (h : primary x = some .cancelled) :
    x.cancelledAt.isSome = true := by
  unfold primary at h
  cases e : halt x with
  | none => simp [e] at h
  | some p =>
    obtain ⟨s, g⟩ := p
    simp [e] at h
    subst h
    have := primary_fires x s .cancelled e
    simp only [fires, beq_iff_eq] at this
    simp [this]

theorem primary_some (x : Facts) (g : Ground) (h : primary x = some g) :
    ∃ s, halt x = some (s, g) := by
  unfold primary at h
  cases e : halt x with
  | none => simp [e] at h
  | some p => obtain ⟨s, g'⟩ := p; simp [e] at h; exact ⟨s, h ▸ rfl⟩

theorem route_compatible (x : Facts) (r : Request) (g : Ground) (hp : primary x = some g) :
    compatible g (route x r) = true := by
  have hc : g = .cancelled → cancelledAny x r = true := by
    rintro rfl; simp [cancelledAny, primary_cancelled x hp]
  obtain ⟨s, hs⟩ := primary_some x g hp
  have fg := primary_fires x s g hs
  simp only [route, hs]
  cases hca : cancelledAny x r
  · have nc : g ≠ .cancelled := fun e => by simp [hc e] at hca
    cases hm : mustAmend x s r
    · cases ha : awaiting x s r
      · have nf : fires x .fileDefect s = false := by
          cases k : r.fileConfirmed <;> simp_all [mustAmend, awaiting]
        cases hw : r.switchApproved <;> cases g <;> simp_all [compatible]
      · have ff : fires x .fileDefect s = true := by simp_all [awaiting]
        cases s <;> simp only [fires] at ff <;> cases g <;> simp_all [compatible, fires]
    · cases g <;> simp_all [compatible]
  · cases g <;> rfl

/-- An established shortage is a `Tender.shortfall`. -/
theorem shortage_short (x : Facts) (g : Ground) (s : Stage) (f : fires x g s = true)
    (sh : g.shortage = true) :
    Tender.shortfall x.filed.length x.qualifiedCount x.effective = true := by
  cases g <;> simp [Ground.shortage] at sh <;> cases s <;>
    simp_all [fires, Tender.shortfall]

/-- Unification with `Tender.routeShortage` on a MOF87 43 shortage without
    a MOF87 65 file defect at the same checkpoint. -/
theorem agrees_routeShortage (x : Facts) (r : Request) (g : Ground)
    (hp : primary x = some g) (sh : g.shortage = true) (m : r.mof43 = true)
    (hc : cancelledAny x r = false) (nf : x.fileStop = false) :
    (route x r = .retender true ↔
      Tender.routeShortage x.filed.length x.qualifiedCount x.effective true false
        r.faulty r.wantsOther = .correctRebid) ∧
    (route x r = .otherMethod →
      Tender.routeShortage x.filed.length x.qualifiedCount x.effective true false
        r.faulty r.wantsOther = .approvalNeeded) := by
  obtain ⟨s, hs⟩ := primary_some x g hp
  have fg := primary_fires x s g hs
  have short := shortage_short x g s fg sh
  have sa : shortageAt x s = true := by
    simp only [shortageAt, List.any_eq_true, Bool.and_eq_true]
    exact ⟨g, by cases g <;> simp [priority], sh, fg⟩
  have nfs : fires x .fileDefect s = false := by cases s <;> simp [fires, nf]
  simp only [route, hs, hc, mustAmend, awaiting, sa, nfs, m, Tender.routeShortage, short,
    Bool.not_true, Bool.false_eq_true, ite_false]
  cases hf : r.faulty <;> cases hw : r.wantsOther <;>
    cases hsw : r.switchApproved <;>
    simp_all [Request.switchApproved]

/-- Unification with `Tender.next` (MOF87 65): where only the file defect
    stops evaluation, the destination is stop-and-record before confirmation
    and correct-and-restart after, exactly as in Tender/Review. -/
theorem agrees_review_next (x : Facts) (r : Request) (rv : Tender.ReviewFacts)
    (hp : halt x = some (.evaluation, .fileDefect)) (hc : cancelledAny x r = false)
    (fb : rv.fileBlock = x.fileStop) (fc : rv.fileConfirmed = r.fileConfirmed) :
    (route x r = .stopRecord ↔ Tender.next rv = .stopCommunicateRecord) ∧
    (route x r = .retender true ↔ Tender.next rv = .amendAndRestart) := by
  have f := primary_fires x _ _ hp
  have hs := halt_spec x _ _ hp
  have ns : shortageAt x .evaluation = false := by
    simp only [priority, List.find?_cons] at hs
    simp only [shortageAt, priority, List.any_cons, List.any_nil, Ground.shortage]
    repeat' split at hs
    all_goals simp_all
  have fs : x.fileStop = true := by simpa [fires] using f
  simp only [route, hp, hc, mustAmend, awaiting, ns, f, Tender.next, fb, fs, fc]
  cases r.fileConfirmed <;> simp

/-- Unification with `Fulfil.afterAbort`: a change of method here is a
    change of method there. -/
theorem primary_statutory_aborts (x : Facts) (g : Ground) (hp : primary x = some g)
    (hs : g.statutory = true) : Fulfil.mustAbort x.legacy = true := by
  obtain ⟨s, h⟩ := primary_some x g hp
  have f := primary_fires x s g h
  rw [← statutory_iff_legacy]
  simp only [statutoryGround, List.any_eq_true]
  refine ⟨s, by cases s <;> simp [stages], g, by cases g <;> simp [priority], by simp [hs, f]⟩

theorem agrees_afterAbort (x : Facts) (r : Request) (h : route x r = .otherMethod) :
    Fulfil.afterAbort x.legacy r.wantsOther true = .changedMethod := by
  obtain ⟨w, _, _, _, hc, s, g, hp, hm, ha⟩ := no_switch_without_approval x r h
  have fg := primary_fires x s g hp
  have nf : fires x .fileDefect s = false := by
    cases k : r.fileConfirmed <;> simp_all [mustAmend, awaiting]
  have hs : g.statutory = true := by
    cases g <;> simp_all [Ground.statutory]
  have ab := primary_statutory_aborts x g (by simp [primary, hp]) hs
  have nc : x.cancelledAt.isSome = false := by
    simp only [cancelledAny, Bool.or_eq_false_iff] at hc; exact hc.1
  unfold Fulfil.afterAbort
  rw [ab]
  simp [Facts.legacy, nc, w]

/-- GPL 36 final sentence: reasons to every bidder whenever a GPL 36 ground
    is established. -/
@[legal_model] def noticeOK (x : Facts) (notified : List Nat) (reasons : Bool) : Bool :=
  !statutoryGround x || (reasons && x.filed.all (fun t => notified.contains t.id))

theorem notice_legacy (x : Facts) (n : List Nat) (rs : Bool) :
    noticeOK x n rs =
      Fulfil.abortNoticeOK x.legacy (rs && x.filed.all (fun t => n.contains t.id)) := by
  simp [noticeOK, Fulfil.abortNoticeOK, statutory_iff_legacy]

end RuleGauge.Abandon

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Abandon.Destination

@[legal_model] def ruleGPL037 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 37, "条文"⟩,
      "废标后，除采购任务取消情形外，应当重新组织招标；需要采取其他方式采购的，应当在采购活动开始前获得设区的市、自治州以上人民政府采购监督管理部门或者政府有关部门批准。"⟩
    methods := [.literal, .systematic]
    conclusion := "废标后任务取消即终结，否则重新招标；改其他方式须在新活动开始前经设区的市级以上监管部门或有关部门批准"
    scopeNote := "批准真实性外部；本条无数额门槛与条例23条及Route/Choice不一致；政府有关部门批准宽于87号令43条财政部门"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 43, "条文"⟩,
      "公开招标数额标准以上的采购项目，投标截止后投标人不足3家或者通过资格审查或符合性审查的投标人不足3家的，除采购任务取消情形外，按照以下方式处理：（一）招标文件存在不合理条款或者招标程序不符合规定的，采购人、采购代理机构改正后依法重新招标；（二）招标文件没有不合理条款、招标程序符合规定，需要采用其他采购方式采购的，采购人应当依法报财政部门批准。"⟩, .companionNorm, "公开招标数额标准以上的采购项目（不论公开招标还是邀请招标）截止、资格审查、符合性审查三种不足3家；任务取消除外；文件或程序有错改正后重招，否则报财政部门批准转方式；改正义务看停止检查点上所有成立的事由，不只看排第一的主事由"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 65, "条文"⟩,
      "评标委员会发现招标文件存在歧义、重大缺陷导致评标工作无法进行，或者招标文件内容违反国家有关强制性规定的，应当停止评标工作，与采购人或者采购代理机构沟通并作书面记录。采购人或者采购代理机构确认后，应当修改招标文件，重新组织采购活动。"⟩, .companionNorm, "评标中发现文件歧义重大缺陷或违反强制性规定即停评、沟通并记录；采购人或代理机构确认后修改文件重新组织采购，与其他同时成立的事由并存时不丢；未确认时停在沟通记录"⟩] }
  (
    @RuleGauge.Abandon.Approver.law37,
    @RuleGauge.Abandon.Approver.finance,
    @RuleGauge.Abandon.Request.prior,
    @RuleGauge.Abandon.Request.switchApproved,
    @RuleGauge.Abandon.cancelledAny,
    @RuleGauge.Abandon.route,
    @RuleGauge.Abandon.branches,
    @RuleGauge.Abandon.compatible)

@[legal_model] def ruleMOF87043 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 43, "条文"⟩,
      "公开招标数额标准以上的采购项目，投标截止后投标人不足3家或者通过资格审查或符合性审查的投标人不足3家的，除采购任务取消情形外，按照以下方式处理：（一）招标文件存在不合理条款或者招标程序不符合规定的，采购人、采购代理机构改正后依法重新招标；（二）招标文件没有不合理条款、招标程序符合规定，需要采用其他采购方式采购的，采购人应当依法报财政部门批准。"⟩
    methods := [.literal, .systematic]
    conclusion := "公开招标数额标准以上的采购项目（不论公开招标还是邀请招标）截止、资格审查、符合性审查三种不足3家；任务取消除外；文件或程序有错改正后重招，否则报财政部门批准转方式；改正义务看停止检查点上所有成立的事由，不只看排第一的主事由"
    scopeNote := "是否达公开招标数额标准、条款是否不合理、程序是否合规为外部认定；综合评分法下同品牌按一家计是否适用本条计数待官方解释"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 65, "条文"⟩,
      "评标委员会发现招标文件存在歧义、重大缺陷导致评标工作无法进行，或者招标文件内容违反国家有关强制性规定的，应当停止评标工作，与采购人或者采购代理机构沟通并作书面记录。采购人或者采购代理机构确认后，应当修改招标文件，重新组织采购活动。"⟩, .relatedProvision, "评标中发现文件歧义重大缺陷或违反强制性规定即停评、沟通并记录；采购人或代理机构确认后修改文件重新组织采购，与其他同时成立的事由并存时不丢；未确认时停在沟通记录"⟩] }
  (
    @RuleGauge.Abandon.shortageAt,
    @RuleGauge.Abandon.mustAmend)

@[legal_model] def ruleMOF87065 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 65, "条文"⟩,
      "评标委员会发现招标文件存在歧义、重大缺陷导致评标工作无法进行，或者招标文件内容违反国家有关强制性规定的，应当停止评标工作，与采购人或者采购代理机构沟通并作书面记录。采购人或者采购代理机构确认后，应当修改招标文件，重新组织采购活动。"⟩
    methods := [.literal, .systematic]
    conclusion := "评标中发现文件歧义重大缺陷或违反强制性规定即停评、沟通并记录；采购人或代理机构确认后修改文件重新组织采购，与其他同时成立的事由并存时不丢；未确认时停在沟通记录"
    scopeNote := "仅剩判断：招标文件是否存在\"歧义、重大缺陷\"并\"导致评标工作无法进行\"、是否违反强制性规定、采购人是否确认；重新组织采购活动是否允许经批准改方式未明，本模型按修改后重招（解释选择）；采购人不予确认时如何继续未规定" }
  @RuleGauge.Abandon.awaiting

@[legal_model] def ruleGPL036 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 36, "条文"⟩,
      "在招标采购中，出现下列情形之一的，应予废标：（一）符合专业条件的供应商或者对招标文件作实质响应的供应商不足三家的；（二）出现影响采购公正的违法、违规行为的；（三）投标人的报价均超过了采购预算，采购人不能支付的；（四）因重大变故，采购任务取消的。废标后，采购人应当将废标理由通知所有投标人。"⟩
    methods := [.literal, .systematic]
    conclusion := "招标采购四类废标事由按截止、开标后、评标三个检查点判定；向全体投标人告知理由"
    scopeNote := "影响公正、重大变故、不能支付为外部认定；第3项在87号令63条下被第1项吸收；第1项按供应商计数而87号令31条按品牌计数" }
  @RuleGauge.Abandon.noticeOK

end RuleGauge.Sources.Abandon.Destination

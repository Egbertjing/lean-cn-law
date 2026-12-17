-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Abandon.Destination
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Choice

/-!
Seams between GPL 36-37, MOF87 29/31/41/43/44/63/65 and the existing
modules. Each theorem states a divergence or a reconciliation.
-/
namespace RuleGauge.Abandon

/-- Three valid bids of three brands, prices 50 under budget 100; a goods lot under
    comprehensive scoring. -/
@[legal_model] def base : Facts :=
  { filed := [⟨1,1,true,true,50⟩, ⟨2,2,true,true,50⟩, ⟨3,3,true,true,50⟩]
    budget := 100, cap := none, brand31 := .comprehensive, merge := true
    cancelledAt := none, illegalAt := none
    cannotPay := false, file := ⟨false, false, false, false⟩ }

@[legal_model] def baseReq : Request :=
  { mof43 := true, faulty := false, fileConfirmed := false, laterCancelled := false
    wantsOther := false
    approver := .financeCity, approvedAt := none, newStart := 10 }

theorem base_proceeds : route base baseReq = .proceed := by decide +kernel

/-- MOF87 41 "不得开标" and MOF87 43's first count are a GPL 36(1) 废标:
    fewer than three tenders already means fewer than three qualified. So
    the GPL 36 duty to notify reasons applies though MOF87 41/43 omit it. -/
theorem bids_short_is_036 (x : Facts) (h : x.filed.length < 3) :
    Fulfil.mustAbort x.legacy = true := by
  have := (shortage_propagates x.byBrand x.top x.filed).1 h
  simp [Fulfil.mustAbort, Facts.legacy, Facts.qualifiedCount, this]

/-- MOF87 31 counts brands where GPL 36(1) counts suppliers: in a goods lot
    under comprehensive scoring, three responsive suppliers of two brands stop
    the tender if counted by brand (`merge`) and not if counted by supplier.
    Under lowest-price evaluation the other same-brand bids are void, so the
    count is by brand whatever `merge` says (`lowestPriceIgnoresMerge`). The
    divergence is real only under comprehensive scoring, where the bids stay
    valid and are "按一家投标人计算"; the text does not say whether GPL 36(1)
    then counts by brand. A services lot is outside art. 31 altogether. -/
theorem brand_merge_gap :
    let x : Facts := { base with
      filed := [⟨1,1,true,true,50⟩, ⟨2,1,true,true,60⟩, ⟨3,2,true,true,50⟩] }
    primary x = some .fewResponsive ∧ primary { x with merge := false } = none ∧
      primary { x with brand31 := Brand31.lowestPrice, merge := false } = some .fewResponsive := by
  decide +kernel

/-- review3 r2 第3条反例（修前 `some fewResponsive`）：服务项目三家合格有效投标，品牌一栏都填 0，
    不适用第31条，按供应商计三家，继续评标。 -/
theorem services_not_merged :
    let x : Facts := { base with
      brand31 := Brand31.notApplicable
      filed := [⟨1,0,true,true,50⟩, ⟨2,0,true,true,50⟩, ⟨3,0,true,true,50⟩] }
    primary x = none := by
  decide +kernel

/-- GPL 36(3) prices above budget are above the MOF87 63(4) ceiling. -/
theorem over_top (x : Facts) (h : x.allOverBudget = true) : ∀ t ∈ x.filed, x.top < t.price := by
  intro t ht
  simp only [Facts.allOverBudget, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have := h.2 t ht
  have := ceiling_le_budget x.budget x.cap
  simp only [Facts.top]
  omega

/-- Whenever GPL 36(3) is established, GPL 36(1) is established with it at
    the same checkpoint (MOF87 63(4) voids every bid above budget), so under
    this model's `priority` order 36(3) is never named the primary ground.
    The substantive consequence is `payability_inert`. -/
theorem overBudget_never_primary (x : Facts) (s : Stage) : halt x ≠ some (s, .overBudget) := by
  intro h
  have hs := halt_spec x s .overBudget h
  have f := primary_fires x s .overBudget h
  cases s <;> simp [fires] at f
  have over := over_top x f.1
  have e0 : x.effective = 0 := all_over_empty x.top x.filed over x.byBrand
  have hfr : fires x .fewResponsive .evaluation = true := by simp [fires, e0]
  simp only [priority, List.find?_cons, hfr] at hs
  repeat' split at hs
  all_goals simp_all

/-- Hence the "采购人不能支付" condition of GPL 36(3) never changes whether
    a tender stops. -/
theorem payability_inert (x : Facts) (c : Bool) :
    halted { x with cannotPay := c } = halted x := by
  rw [halted_iff, halted_iff]
  have k : x.allOverBudget = true → x.effective = 0 :=
    fun f => all_over_empty _ _ (over_top x f) _
  have bb : ({ x with cannotPay := c } : Facts).byBrand = x.byBrand := rfl
  simp only [Fulfil.mustAbort, Facts.legacy, Facts.effective, Facts.allOverBudget,
    Facts.qualifiedCount, Facts.top, Facts.fileStop, bb] at *
  cases hb : (!x.filed.isEmpty && x.filed.all fun t => decide (x.budget < t.price))
  · simp <;> grind
  · simp [k hb]

/-- The existing `Fulfil.mustAbort` accepts counts no tender can produce:
    all bids over budget yet three responsive. -/
theorem legacy_budget_unreachable (x : Facts) (h : x.allOverBudget = true) :
    x.legacy.responsive = 0 := by
  exact all_over_empty _ _ (over_top x h) _

/-- MOF87 65 is a stop outside GPL 36: an ambiguous file that blocks
    evaluation halts the tender, yet no GPL 36 ground exists, so the GPL 36
    notice of reasons is not triggered by the text. -/
theorem file_stop_outside_036 :
    let x : Facts := { base with file := ⟨true, false, true, false⟩ }
    halted x = true ∧ statutoryGround x = false ∧ Fulfil.mustAbort x.legacy = false ∧
      noticeOK x [] false = true ∧ route x baseReq = .stopRecord ∧
      route x { baseReq with fileConfirmed := true } = .retender true := by
  decide +kernel

theorem only_file_stop (x : Facts) (h : statutoryGround x = false) : halted x = x.fileStop := by
  rw [halted_iff, ← statutory_iff_legacy, h]
  rfl

/-- GPL 37 approval has no threshold; `Route.approvalGate` (GPL 27, GPR 23)
    asks for none below the public-tender threshold. After a failed tender
    below the threshold the two modules disagree. -/
theorem threshold_gap (a : Route.Approval) (r : Request) (budget threshold : Nat)
    (lt : budget < threshold) (h : r.approvedAt = none) :
    Route.approvalGate .goods budget threshold .negotiation a = true ∧
      r.switchApproved = false := by
  constructor
  · simp [Route.approvalGate, Route.approvalDue, Nat.not_le.mpr lt]
  · simp [Request.switchApproved, Request.prior, h]

/-- GPL 37 accepts a non-finance department's approval; MOF87 43(2) and
    GPR 23 demand the finance department. -/
theorem dept_gap :
    let r : Request :=
      { baseReq with wantsOther := true, approver := .deptCity, approvedAt := some 1 }
    r.switchApproved = false ∧ { r with mof43 := false }.switchApproved = true := by
  decide

/-- `Fulfil.afterAbort` lets a defective MOF87 43 tender switch method
    once approval exists; MOF87 43(1) forbids it. -/
theorem legacy_switch_gap :
    let x : Facts := { base with filed := [⟨1,1,true,true,50⟩, ⟨2,2,true,true,50⟩] }
    let r : Request := { baseReq with faulty := true, wantsOther := true, approvedAt := some 1 }
    Fulfil.afterAbort x.legacy true true = .changedMethod ∧ route x r = .retender true := by
  decide +kernel

/-- GPL 73(1) / GPR 71(1) "终止...重新开展" for conduct affecting the
    result reads here as GPL 36(2) followed by GPL 37: never a bare end
    unless the task itself is cancelled. -/
theorem illegality_restarts (x : Facts) (r : Request) (hp : primary x = some .illegality)
    (hc : cancelledAny x r = false) :
    route x r ≠ .ended ∧ route x r ≠ .proceed := by
  obtain ⟨s, hs⟩ := primary_some x _ hp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [(ended_iff x r).mp h |>.2] at hc
  · simp only [route, hs] at h
    repeat' split at h
    all_goals cases h

/-- Reverse check for MOF87 43(1): at opening the tender stops for illegality
    (named first) and for fewer than three qualified; the documents are
    faulty and a finance approval to switch exists. Before the fix only the
    primary ground was read and the result was `otherMethod`; now the duty
    to correct wins. -/
theorem amend_not_lost_illegality :
    let x : Facts :=
      { base with
        illegalAt := some .opening
        filed := [⟨1,1,false,true,50⟩, ⟨2,2,true,true,50⟩, ⟨3,3,true,true,50⟩] }
    let r : Request := { baseReq with faulty := true, wantsOther := true, approvedAt := some 1 }
    primary x = some .illegality ∧ route x r = .retender true ∧
      route x { r with faulty := false } = .otherMethod := by
  decide +kernel

/-- Reverse check for MOF87 65: in evaluation fewer than three valid bids
    (named first) and a confirmed file defect, below the threshold so MOF87
    43 does not apply. Before the fix the file defect was dropped and an
    approved switch went through; now the documents are amended first. -/
theorem amend_not_lost_file :
    let x : Facts :=
      { base with
        file := ⟨true, false, true, false⟩
        filed := [⟨1,1,true,false,50⟩, ⟨2,2,true,true,50⟩, ⟨3,3,true,true,50⟩] }
    let r : Request :=
      { baseReq with
        mof43 := false, fileConfirmed := true, wantsOther := true
        approver := .deptCity, approvedAt := some 1 }
    primary x = some .fewResponsive ∧ route x r = .retender true ∧
      route x { r with fileConfirmed := false } = .stopRecord := by
  decide +kernel

/-- Witnesses for every allowed pair of ground and destination. -/
@[legal_model] def wBase : Ground → Facts
  | .cancelled => { base with cancelledAt := some .call }
  | .illegality => { base with illegalAt := some .evaluation }
  | .fewBids => { base with filed := [⟨1,1,true,true,50⟩, ⟨2,2,true,true,50⟩] }
  | .fewQualified =>
    { base with filed := [⟨1,1,false,true,50⟩, ⟨2,2,true,true,50⟩, ⟨3,3,true,true,50⟩] }
  | .fewResponsive =>
    { base with filed := [⟨1,1,true,false,50⟩, ⟨2,2,true,true,50⟩, ⟨3,3,true,true,50⟩] }
  | .overBudget => base
  | .fileDefect => { base with file := ⟨true, false, true, false⟩ }

/-- Adds a file defect where the destination needs one. -/
@[legal_model] def wFacts (g : Ground) (d : Destination) : Facts :=
  if d == .stopRecord || (g == .illegality && d == .retender true) then
    { wBase g with file := ⟨true, false, true, false⟩ }
  else wBase g

@[legal_model] def wReq : Destination → Request
  | .proceed => baseReq
  | .ended => { baseReq with laterCancelled := true }
  | .retender true => { baseReq with faulty := true, fileConfirmed := true }
  | .retender false => baseReq
  | .otherMethod => { baseReq with wantsOther := true, approvedAt := some 1 }
  | .stopRecord => baseReq

/-- The table `compatible` is tight: every allowed pair occurs, except
    GPL 36(3), which `overBudget_never_primary` rules out entirely. -/
theorem compatible_realized (g : Ground) (d : Destination) (hg : g ≠ .overBudget)
    (hc : compatible g d = true) :
    primary (wFacts g d) = some g ∧ route (wFacts g d) (wReq d) = d := by
  cases g <;> cases d <;> (try rename_i b; cases b) <;>
    first
      | exact ⟨by decide +kernel, by decide +kernel⟩
      | exact absurd rfl hg
      | simp [compatible] at hc

end RuleGauge.Abandon

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Abandon.Gap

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
  @RuleGauge.Abandon.base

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
    @RuleGauge.Abandon.baseReq,
    @RuleGauge.Abandon.wFacts,
    @RuleGauge.Abandon.wReq)

@[legal_model] def ruleGPL036 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 36, "条文"⟩,
      "在招标采购中，出现下列情形之一的，应予废标：（一）符合专业条件的供应商或者对招标文件作实质响应的供应商不足三家的；（二）出现影响采购公正的违法、违规行为的；（三）投标人的报价均超过了采购预算，采购人不能支付的；（四）因重大变故，采购任务取消的。废标后，采购人应当将废标理由通知所有投标人。"⟩
    methods := [.literal, .systematic]
    conclusion := "招标采购四类废标事由按截止、开标后、评标三个检查点判定；向全体投标人告知理由"
    scopeNote := "影响公正、重大变故、不能支付为外部认定；第3项在87号令63条下被第1项吸收；第1项按供应商计数而87号令31条按品牌计数"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 31, "条文"⟩,
      "采用最低评标价法的采购项目，提供相同品牌产品的不同投标人参加同一合同项下投标的，以其中通过资格审查、符合性审查且报价最低的参加评标；报价相同的，由采购人或者采购人委托评标委员会按照招标文件规定的方式确定一个参加评标的投标人，招标文件未规定的采取随机抽取方式确定，其他投标无效。使用综合评分法的采购项目，提供相同品牌产品且通过资格审查、符合性审查的不同投标人参加同一合同项下投标的，按一家投标人计算，评审后得分最高的同品牌投标人获得中标人推荐资格；评审得分相同的，由采购人或者采购人委托评标委员会按照招标文件规定的方式确定一个投标人获得中标人推荐资格，招标文件未规定的采取随机抽取方式确定，其他同品牌投标人不作为中标候选人。非单一产品采购项目，采购人应当根据采购项目技术构成、产品价格比重等合理确定核心产品，并在招标文件中载明。多家投标人提供的核心产品品牌相同的，按前两款规定处理。"⟩, .companionNorm, "最低评标价法同品牌取最低价参评；综合评分法同品牌按评审得分选一人获推荐资格，并列待外部决定，未获资格者仍计入基准价"⟩] }
  @RuleGauge.Abandon.wBase

end RuleGauge.Sources.Abandon.Gap

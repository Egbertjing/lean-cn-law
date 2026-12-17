-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Choice

namespace RuleGauge.Route

/- MOF110 + 财库〔2022〕17号. Annual appropriation is for one item or category,
   not the sum of already performed purchases. 'catalogue' includes required accessories. -/
@[legal_model] structure Framework where
  subject : Subject
  repeated : Bool
  uniform : Bool
  catalogue : Bool
  annual : Nat
  one : Nat
  limit : Nat
  assuranceForAdmin : Bool
  aggregableAsOne : Bool
  beneficiariesOutside : Bool
  governmentBuysService : Bool
  choiceByRecipient : Bool
  requiredSuppliers : Nat
  otherMinistryGround : Bool
  deriving Repr, Inhabited

@[legal_model] def Framework.small (p : Framework) : Bool := p.repeated && p.one < p.limit

@[legal_model] def Framework.internalService (p : Framework) : Bool :=
  !p.catalogue && p.subject == .services && p.limit ≤ p.annual &&
  p.assuranceForAdmin && p.small

@[legal_model] def Framework.externalService (p : Framework) : Bool :=
  !p.catalogue && p.subject == .services && p.limit ≤ p.annual &&
  p.beneficiariesOutside && p.governmentBuysService && p.choiceByRecipient &&
  2 ≤ p.requiredSuppliers

@[legal_model] def Framework.eligible (p : Framework) : Bool :=
  p.subject != .works && p.uniform && p.repeated &&
  !(p.internalService && p.aggregableAsOne) &&
  ((p.catalogue && p.small) || p.internalService || p.externalService || p.otherMinistryGround)

theorem annual_and_single (p : Framework) (h : p.internalService = true) :
    p.one < p.limit ∧ p.limit ≤ p.annual ∧ p.one < p.annual := by
  simp [Framework.internalService, Framework.small] at h
  grind

theorem aggregation_veto (p : Framework) (h : p.internalService = true)
    (a : p.aggregableAsOne = true) : p.eligible = false := by
  simp [Framework.eligible, h, a]

theorem framework_equality (n : Nat) :
    let p : Framework := ⟨.services, true, true, false, n+1, n, n+1,
      true, false, false, false, false, 0, false⟩
    p.eligible = true ∧ ({ p with one := n+1 }).eligible = false := by
  simp [Framework.eligible, Framework.small, Framework.internalService,
    Framework.externalService]

@[legal_model] structure OpenBasis where
  policyNoElimination : Bool
  supplyRestricted : Bool
  noElimination : Bool
  available : Nat
  uniformPayment : Bool
  convenienceNeedsAll : Bool
  deriving Repr, Inhabited

@[legal_model] def openAllowed (p : Framework) (b : OpenBasis) : Bool :=
  p.eligible && ((p.catalogue && p.small && (b.policyNoElimination ||
    (b.supplyRestricted && b.available ≤ 3 && b.noElimination))) ||
    (p.externalService && b.uniformPayment && b.convenienceNeedsAll))

theorem limited_open (p : Framework) (b : OpenBasis) (c : p.catalogue = true)
    (h : b.policyNoElimination = false) (ok : openAllowed p b = true) :
    b.supplyRestricted = true ∧ b.available ≤ 3 ∧ b.noElimination = true := by
  simp [openAllowed, Framework.externalService, c, h] at ok
  exact ⟨ok.2.2.1.1, ok.2.2.1.2, ok.2.2.2⟩

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Organizer where
  | center | principal | unit (need authorized : Bool)
  deriving Repr, Inhabited

@[legal_model] def framePlan (catalogue : Bool) (o : Organizer) (reviewed filed : Bool) : Bool :=
  match o with
  | .center => catalogue && reviewed
  | .principal => !catalogue && filed
  | .unit n a => !catalogue && n && a && filed

theorem filing_insufficient : framePlan true .center false true = false ∧
    framePlan false (.unit true false) true true = false := by decide

@[legal_model] def frameTerms (defined pricing autoEntry electronic surveyed unchanged withinStandards
    finestCategory clearSpecifications : Bool) : Bool :=
  defined && pricing && !autoEntry && electronic && surveyed && unchanged &&
    withinStandards && finestCategory && clearSpecifications

theorem no_auto_entry (d p e s u w c a : Bool) :
    frameTerms d p true e s u w c a = false := by simp [frameTerms]

/-- Typical periods and typical sample sizes are review flags only. -/
@[legal_model] def frameTypical (s : Subject) (months buyers suppliers : Nat) : Bool :=
  3 ≤ buyers && 3 ≤ suppliers && match s with
  | .goods => months ≤ 12
  | .services => months ≤ 24
  | .works => false

@[legal_model] def framePolicy (greenRequired greenMet preferenceDue preferenceGiven
    smallBenefitDue smallBenefitGiven imported authorizedAtOrder : Bool) : Bool :=
  (!greenRequired || greenMet) && (!preferenceDue || preferenceGiven) &&
    (!smallBenefitDue || smallBenefitGiven) && (!imported || authorizedAtOrder)

theorem no_early_import_substitute (a b c d e f : Bool) :
    framePolicy a b c d e f true false = false := by simp [framePolicy]

@[legal_model] def frameMerchant (producer uniquelyAuthorized delegates mandate listed consentToChange
    changedAgent : Bool) : Bool :=
  (producer || uniquelyAuthorized) && (!delegates || (mandate && listed)) &&
    (!changedAgent || consentToChange)

@[legal_model] def frameResponse (goods governmentOnly optionsNeeded optionsQuoted includesGoods listed
    conforms : Bool) (productCount : Nat) : Bool :=
  conforms && if goods then
    !governmentOnly && productCount == 1 && (!optionsNeeded || optionsQuoted)
  else !includesGoods || listed

@[legal_model] def qualityAllowed (fixed guided specialInstrument : Bool) : Bool :=
  fixed || guided || specialInstrument

@[legal_model] def frameConsumables (high simultaneous adjusted stipulated : Bool)
    (years quote supplied : Nat) : Bool :=
  !high || (simultaneous && 3 ≤ years && adjusted && stipulated && supplied ≤ quote)

theorem consumable_price (a b c : Bool) (y q s : Nat)
    (h : frameConsumables true a b c y q s = true) :
    3 ≤ y ∧ s ≤ q := by
  simp [frameConsumables] at h
  grind

/-- MOF110 第27条. The proportion uses the eligible pool, a stated modelling
    choice (the article does not name the denominator). 第2款 (quality-first
    purchase of testing/laboratory instruments): "淘汰比例不得低于40%" is
    mandatory, so a shortfall returns `some false`. 第1款: "淘汰比例一般不得低于
    20%" admits exceptions, so a shortfall returns `none` for external review
    instead of a conclusive failure. The hard parts of 第1款 — at least 2
    submitted and 2 qualified, at least one eliminated — and a nonempty
    shortlist (modelling choice) still fail conclusively. Never rounds down. -/
@[legal_model] def elimination (qualityInstrument : Bool) (submitted qualified kept : Nat) : Option Bool :=
  if !(qualified ≤ submitted && 2 ≤ qualified && 0 < kept && kept < qualified) then some false
  else if qualityInstrument then some (decide (5*kept ≤ 3*qualified))
  else if 5*kept ≤ 4*qualified then some true else none

theorem elimination_exact (strict : Bool) (n q k : Nat) :
    elimination strict n q k = some true ↔
      q ≤ n ∧ 2 ≤ q ∧ 0 < k ∧
      k + (if strict then (2*q+4)/5 else (q+4)/5) ≤ q := by
  unfold elimination
  by_cases h1 : q ≤ n <;> by_cases h2 : 2 ≤ q <;> by_cases h3 : 0 < k <;>
    by_cases h4 : k < q <;> by_cases h5 : 5*k ≤ 4*q <;> by_cases h6 : 5*k ≤ 3*q <;>
    cases strict <;> (try simp [h1, h2, h3, h4, h5, h6]) <;> omega

theorem strict_implies_default (n q k : Nat) (h : elimination true n q k = some true) :
    elimination false n q k = some true := by
  rw [elimination_exact] at *
  simp at *
  omega

/-- 第1款 "一般": an ordinary shortlist that eliminates fewer than 20% (but
    at least one) is referred, not failed; before the fix it was failed. -/
theorem ordinary_shortfall_referred (n q k : Nat) (hn : q ≤ n) (hk : 0 < k) (hq : k < q)
    (low : 4*q < 5*k) : elimination false n q k = none := by
  have h2 : 2 ≤ q := by omega
  simp [elimination, hn, hk, hq, h2, Nat.not_le.mpr low]

/-- 第2款 has no "一般": an instrument shortlist below 40% fails outright. -/
theorem instrument_shortfall_fails (n q k : Nat) (low : 3*q < 5*k) :
    elimination true n q k = some false := by
  unfold elimination
  split
  · rfl
  · simp [Nat.not_le.mpr low]

/-- Eliminating nobody, or fewer than two qualified, is never referred. -/
theorem none_eliminated_fails (strict : Bool) (n q : Nat) :
    elimination strict n q q = some false := by simp [elimination]

/-- Rounding the 20% down (keeping q - q/5) overshoots by one when q = 5n+1;
    the overshoot is now referred rather than certified. -/
theorem floor_error_family (n : Nat) (p : 0 < n) :
    let q := 5*n+1
    q - q/5 = 4*n+1 ∧ elimination false q q (4*n+1) = none ∧
    elimination false q q (4*n) = some true := by
  simp only
  refine ⟨by omega, ?_, ?_⟩
  · exact ordinary_shortfall_referred _ _ _ (Nat.le_refl _) (by omega) (by omega) (by omega)
  · rw [elimination_exact]
    simp
    omega

@[legal_model] structure FrameOffer where
  id : Nat
  raw : Nat
  priceKey : Nat
  quality : Nat
  qualified : Bool
  conforms : Bool
  deriving Repr, DecidableEq, Inhabited

@[legal_model] def FrameOffer.accept (cap : Nat) (x : FrameOffer) : Bool :=
  x.qualified && x.conforms && x.raw ≤ cap

@[legal_model] def frameBetterEq (quality : Bool) (x y : FrameOffer) : Bool :=
  if quality then y.quality ≤ x.quality else x.priceKey ≤ y.priceKey

/-- Closed competition: ranking part. priceKey and quality include applicable
    adjustments. Checking the full pool, not just the submitted shortlist,
    prevents truncation. -/
@[legal_model] def closedOrder (cap : Nat) (quality : Bool) (pool kept : List FrameOffer) : Bool :=
  let good := pool.filter (FrameOffer.accept cap)
  decide (pool.map FrameOffer.id).Nodup && decide (kept.map FrameOffer.id).Nodup &&
  kept.all (fun x => decide (x ∈ good) && good.all
    (fun y => decide (y ∈ kept) || frameBetterEq quality x y)) &&
  decide (kept.Pairwise fun x y => frameBetterEq quality x y = true)

/-- Closed competition shortlist. `none` only when the order is right and the
    sole open point is an ordinary elimination share below 20% (第27条第1款
    "一般"); any other defect is `some false`. -/
@[legal_model] def closedList (cap : Nat) (quality instrument : Bool)
    (pool kept : List FrameOffer) : Option Bool :=
  let good := pool.filter (FrameOffer.accept cap)
  if closedOrder cap quality pool kept then
    elimination (quality && instrument) pool.length good.length kept.length
  else some false

theorem closed_needs_order (cap : Nat) (quality instrument : Bool)
    (pool kept : List FrameOffer) (ok : closedList cap quality instrument pool kept ≠ some false) :
    closedOrder cap quality pool kept = true := by
  unfold closedList at ok
  split at ok
  · assumption
  · exact absurd rfl ok

/-- Holds whether the shortlist is certified or referred on the 20% point. -/
theorem closed_no_leapfrog (cap : Nat) (quality instrument : Bool)
    (pool kept : List FrameOffer) (ok : closedList cap quality instrument pool kept ≠ some false)
    (x y : FrameOffer) (hx : x ∈ kept) (hy : y ∈ pool)
    (good : y.accept cap = true) (skipped : y ∉ kept) :
    x.accept cap = true ∧ frameBetterEq quality x y = true := by
  have ok := closed_needs_order cap quality instrument pool kept ok
  simp only [closedOrder, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.mem_filter] at ok
  have step := ok.1.2 x hx
  exact ⟨step.1.2, (step.2 y ⟨hy, good⟩).resolve_left skipped⟩

end RuleGauge.Route

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Route.Framework

@[legal_model] def ruleFR003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 3, "条文"⟩,
      "符合下列情形之一的，可以采用框架协议采购方式采购：（一）集中采购目录以内品目，以及与之配套的必要耗材、配件等，属于小额零星采购的；（二）集中采购目录以外，采购限额标准以上，本部门、本系统行政管理所需的法律、评估、会计、审计等鉴证咨询服务，属于小额零星采购的；（三）集中采购目录以外，采购限额标准以上，为本部门、本系统以外的服务对象提供服务的政府购买服务项目，需要确定2家以上供应商由服务对象自主选择的；（四）国务院财政部门规定的其他情形。前款所称采购限额标准以上，是指同一品目或者同一类别的货物、服务年度采购预算达到采购限额标准以上。属于本条第一款第二项情形，主管预算单位能够归集需求形成单一项目进行采购，通过签订时间、地点、数量不确定的采购合同满足需求的，不得采用框架协议采购方式。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第3条为依据，核对框架协议征集入围中本组函数列明的条件。"
    scopeNote := "框架协议第一阶段检查适用范围、征集条件和入围顺序。" }
  (
    @RuleGauge.Route.Framework.small,
    @RuleGauge.Route.Framework.internalService,
    @RuleGauge.Route.Framework.externalService,
    @RuleGauge.Route.Framework.eligible)

@[legal_model] def ruleFR010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 10, "条文"⟩,
      "开放式框架协议采购是指符合本条第二款规定情形，明确采购需求和付费标准等框架协议条件，愿意接受协议条件的供应商可以随时申请加入的框架协议采购。开放式框架协议的公开征集程序，按照本办法规定执行。符合下列情形之一的，可以采用开放式框架协议采购：（一）本办法第三条第一款第一项规定的情形，因执行政府采购政策不宜淘汰供应商的，或者受基础设施、行政许可、知识产权等限制，供应商数量在3家以下且不宜淘汰供应商的；（二）本办法第三条第一款第三项规定的情形，能够确定统一付费标准，因地域等服务便利性要求，需要接纳所有愿意接受协议条件的供应商加入框架协议，以供服务对象自主选择的。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第10条为依据，核对框架协议征集入围中本组函数列明的条件。"
    scopeNote := "框架协议第一阶段检查适用范围、征集条件和入围顺序。" }
  @RuleGauge.Route.openAllowed

@[legal_model] def ruleFR009 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 9, "条文"⟩,
      "封闭式框架协议采购是指符合本办法第三条规定情形，通过公开竞争订立框架协议后，除经过框架协议约定的补充征集程序外，不得增加协议供应商的框架协议采购。封闭式框架协议的公开征集程序，按照政府采购公开招标的规定执行，本办法另有规定的，从其规定。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第9条为依据，核对框架协议征集入围中本组函数列明的条件。"
    scopeNote := "框架协议第一阶段检查适用范围、征集条件和入围顺序。" }
  @RuleGauge.Route.framePlan

@[legal_model] def ruleFR014 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 14, "条文"⟩,
      "框架协议应当包括以下内容：（一）集中采购机构或者主管预算单位以及入围供应商的名称、地址和联系方式；（二）采购项目名称、编号；（三）采购需求以及最高限制单价；（四）封闭式框架协议第一阶段的入围产品详细技术规格或者服务内容、服务标准，协议价格；（五）入围产品升级换代规则；（六）确定第二阶段成交供应商的方式；（七）适用框架协议的采购人或者服务对象范围，以及履行合同的地域范围；（八）资金支付方式、时间和条件；（九）采购合同文本，包括根据需要约定适用的简式合同或者具有合同性质的凭单、订单；（十）框架协议期限；（十一）入围供应商清退和补充规则；（十二）协议方的权利和义务;（十三）需要约定的其他事项。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第14条为依据，核对框架协议征集入围中本组函数列明的条件。"
    scopeNote := "框架协议第一阶段检查适用范围、征集条件和入围顺序。" }
  @RuleGauge.Route.frameTerms

@[legal_model] def ruleFR015 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 15, "条文"⟩,
      "集中采购机构或者主管预算单位应当根据工作需要和采购标的市场供应及价格变化情况，科学合理确定框架协议期限。货物项目框架协议有效期一般不超过1年，服务项目框架协议有效期一般不超过2年。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第15条为依据，核对框架协议征集入围中本组函数列明的条件。"
    scopeNote := "框架协议第一阶段检查适用范围、征集条件和入围顺序。" }
  @RuleGauge.Route.frameTypical

@[legal_model] def ruleFR016 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 16, "条文"⟩,
      "集中采购机构或者主管预算单位应当根据框架协议约定，组织落实框架协议的履行，并履行下列职责：（一）为第二阶段合同授予提供工作便利；（二）对第二阶段最高限价和需求标准执行情况进行管理；（三）对第二阶段确定成交供应商情况进行管理；（四）根据框架协议约定，在质量不降低、价格不提高的前提下，对入围供应商因产品升级换代、用新产品替代原入围产品的情形进行审核；（五）建立用户反馈和评价机制，接受采购人和服务对象对入围供应商履行框架协议和采购合同情况的反馈与评价，并将用户反馈和评价情况向采购人和服务对象公开，作为第二阶段直接选定成交供应商的参考；（六）公开封闭式框架协议的第二阶段成交结果；（七）办理入围供应商清退和补充相关事宜。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第16条为依据，核对框架协议征集入围中本组函数列明的条件。"
    scopeNote := "框架协议第一阶段检查适用范围、征集条件和入围顺序。" }
  @RuleGauge.Route.framePolicy

@[legal_model] def ruleFR017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 17, "条文"⟩,
      "采购人或者服务对象采购框架协议约定的货物、服务，应当将第二阶段的采购合同授予入围供应商，但是本办法第三十七条另有规定的除外。同一框架协议采购应当使用统一的采购合同文本，采购人、服务对象和供应商不得擅自改变框架协议约定的合同实质性条款。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第17条为依据，核对框架协议征集入围中本组函数列明的条件。"
    scopeNote := "框架协议第一阶段检查适用范围、征集条件和入围顺序。" }
  @RuleGauge.Route.frameMerchant

@[legal_model] def ruleFR024 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 24, "条文"⟩,
      "供应商应当按照征集文件要求编制响应文件，对响应文件的真实性和合法性承担法律责任。供应商响应的货物和服务的技术、商务等条件不得低于采购需求，货物原则上应当是市场上已有销售的规格型号，不得是专供政府采购的产品。对货物项目每个采购包只能用一个产品进行响应，征集文件有要求的，应当同时对产品的选配件、耗材进行报价。服务项目包含货物的，响应文件中应当列明货物清单及质量标准。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第24条为依据，核对框架协议征集入围中本组函数列明的条件。"
    scopeNote := "框架协议第一阶段检查适用范围、征集条件和入围顺序。" }
  (
    @RuleGauge.Route.frameResponse,
    @RuleGauge.Route.FrameOffer.accept)

@[legal_model] def ruleFR025 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 25, "条文"⟩,
      "确定第一阶段入围供应商的评审方法包括价格优先法和质量优先法。价格优先法是指对满足采购需求且响应报价不超过最高限制单价的货物、服务，按照响应报价从低到高排序，根据征集文件规定的淘汰率或者入围供应商数量上限，确定入围供应商的评审方法。质量优先法是指对满足采购需求且响应报价不超过最高限制单价的货物、服务进行质量综合评分，按照质量评分从高到低排序，根据征集文件规定的淘汰率或者入围供应商数量上限，确定入围供应商的评审方法。货物项目质量因素包括采购标的的技术水平、产品配置、售后服务等，服务项目质量因素包括服务内容、服务水平、供应商的履约能力、服务经验等。质量因素中的可量化指标应当划分等次，作为评分项；质量因素中的其他指标可以作为实质性要求，不得作为评分项。有政府定价、政府指导价的项目，以及对质量有特别要求的检测、实验等仪器设备，可以采用质量优先法，其他项目应当采用价格优先法。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第25条为依据，核对框架协议征集入围中本组函数列明的条件。"
    scopeNote := "框架协议第一阶段检查适用范围、征集条件和入围顺序。" }
  (
    @RuleGauge.Route.qualityAllowed,
    @RuleGauge.Route.frameBetterEq,
    @RuleGauge.Route.closedOrder)

@[legal_model] def ruleFR026 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 26, "条文"⟩,
      "对耗材使用量大的复印、打印、实验、医疗等仪器设备进行框架协议采购的，应当要求供应商同时对3年以上约定期限内的专用耗材进行报价。评审时应当考虑约定期限的专用耗材使用成本，修正仪器设备的响应报价或者质量评分。征集人应当在征集文件、框架协议和采购合同中规定，入围供应商在约定期限内，应当以不高于其报价的价格向适用框架协议的采购人供应专用耗材。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第26条为依据，核对框架协议征集入围中本组函数列明的条件。"
    scopeNote := "框架协议第一阶段检查适用范围、征集条件和入围顺序。" }
  @RuleGauge.Route.frameConsumables

@[legal_model] def ruleFR027 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 27, "条文"⟩,
      "确定第一阶段入围供应商时，提交响应文件和符合资格条件、实质性要求的供应商应当均不少于2家，淘汰比例一般不得低于20%，且至少淘汰一家供应商。采用质量优先法的检测、实验等仪器设备采购，淘汰比例不得低于40%，且至少淘汰一家供应商。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第27条为依据，核对框架协议征集入围中本组函数列明的条件。"
    scopeNote := "框架协议第一阶段检查适用范围、征集条件和入围顺序。" }
  (
    @RuleGauge.Route.elimination,
    @RuleGauge.Route.closedList)

end RuleGauge.Sources.Route.Framework

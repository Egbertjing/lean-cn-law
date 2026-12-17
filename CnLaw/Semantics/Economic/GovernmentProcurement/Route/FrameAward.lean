-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Framework

namespace RuleGauge.Route

/- Distinct time axes. A period stated in days excludes the triggering day.
   The caller supplies the first non-holiday at or following the nominal end. -/
@[legal_model] def shiftedDeadline (start days firstOpen : Nat) : Nat := max (start+days) firstOpen

@[legal_model] def elapsedOK (start finish allowance : Nat) : Bool :=
  start ≤ finish && finish ≤ start + allowance

theorem no_reverse_elapsed (s f n : Nat) (h : f < s) : elapsedOK s f n = false := by
  simp [elapsedOK, Nat.not_le.mpr h]

@[legal_model] def frameSigned (notice signedDay firstOpen signedWD filedWD disclosedWD : Nat)
    (unchanged online : Bool) : Bool :=
  notice ≤ signedDay && signedDay ≤ shiftedDeadline notice 30 firstOpen &&
  elapsedOK signedWD filedWD 7 && elapsedOK signedWD disclosedWD 3 && unchanged && online

@[legal_model] def replenish (total remain : Nat) (affects : Bool) : Bool :=
  10*remain < 7*total && affects

theorem replenish_iff (n m : Nat) (h : Bool) :
    replenish n m h = true ↔ h = true ∧ m < (7*n+9)/10 := by
  simp [replenish]
  grind

theorem strict_seventy (n : Nat) (p : 0 < n) :
    replenish (10*n) (7*n) true = false ∧
    replenish (10*n) (7*n-1) true = true ∧
    replenish (10*n) (7*n-1) false = false := by
  simp [replenish]
  omega

@[legal_model] def closedSupplement (total remain : Nat) (affects provided sameConditions sameProcedure
    sameMethod sameRate sameTerm continues previouslyRemoved : Bool) : Bool :=
  replenish total remain affects && provided && sameConditions && sameProcedure &&
    sameMethod && sameRate && sameTerm && continues && !previouslyRemoved

@[legal_model] def upgrade (oldQuality newQuality oldPrice newPrice : Nat) : Bool :=
  oldQuality ≤ newQuality && newPrice ≤ oldPrice

theorem upgrade_chain (a b c x y z : Nat)
    (ab : upgrade a b x y = true) (bc : upgrade b c y z = true) :
    upgrade a c x z = true := by
  simp [upgrade] at *
  exact ⟨Nat.le_trans ab.1 bc.1, Nat.le_trans bc.2 ab.2⟩

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive FrameRemoval where
  | retain | cancel | rescind
  deriving Repr, DecidableEq

@[legal_model] def removal (signed collusive falseSubmission unjustifiedRefusal breach requested stillInBreach
    barred otherGround : Bool) : FrameRemoval :=
  if collusive || falseSubmission || unjustifiedRefusal || (breach && requested && stillInBreach)
    || barred || otherGround then if signed then .rescind else .cancel
  else .retain

theorem breach_after_request (r s : Bool) :
    removal true false false false true r s false false = .rescind ↔
      r = true ∧ s = true := by cases r <;> cases s <;> decide

@[legal_model] def frameExit (isOpen justified : Bool) (received published : Nat) : Bool :=
  if isOpen then elapsedOK received published 2 else justified

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive OrderMode where
  | direct | bid | queue
  deriving Repr, DecidableEq

@[legal_model] def frameOrderMode (isOpen : Bool) (specified : Option OrderMode) : OrderMode :=
  if isOpen then .direct else specified.getD .direct

theorem no_second_bid_open (m : Option OrderMode) : frameOrderMode true m = .direct := rfl

@[legal_model] def orderTerms (standard unchanged fixedPrice byQuantity workload records : Bool)
    (cap agreement paid : Nat) : Bool :=
  standard && unchanged && fixedPrice && (!byQuantity || (workload && records)) &&
    agreement ≤ cap && paid ≤ agreement

theorem order_price_bound (a b c d e f : Bool) (cap ag price : Nat)
    (ok : orderTerms a b c d e f cap ag price = true) : price ≤ cap := by
  simp [orderTerms] at ok
  exact Nat.le_trans ok.2 ok.1.2

@[legal_model] structure CallOff where
  id : Nat
  ceiling : Nat
  fits : Bool
  invited : Bool
  quoted : Option Nat
  deriving Repr, DecidableEq

@[legal_model] def CallOff.available (x : CallOff) (price : Nat) : Bool :=
  x.fits && x.invited && x.quoted == some price && price ≤ x.ceiling

/-- Complete shortlist, one record per supplier. A nonresponse is not a
    licence to omit that supplier from the invitation. -/
@[legal_model] def rebid (pool : List CallOff) (winner : CallOff) (price : Nat)
    (clear timeGiven : Bool) : Bool :=
  clear && timeGiven && decide (pool.map CallOff.id).Nodup &&
  decide (winner ∈ pool) && winner.available price &&
  pool.all (fun y => (!y.fits || y.invited) && match y.quoted with
    | none => true
    | some p => !y.available p || price ≤ p)

theorem rebid_everyone (pool : List CallOff) (x : CallOff) (price : Nat)
    (c t : Bool) (ok : rebid pool x price c t = true) (y : CallOff) (m : y ∈ pool)
    (good : y.fits = true) :
    y.invited = true ∧ ∀ p, y.available p = true → price ≤ p := by
  simp only [rebid, Bool.and_eq_true, List.all_eq_true] at ok
  have h := ok.2 y m
  refine ⟨by simpa [good] using h.1, ?_⟩
  intro p hp
  have e : y.quoted = some p := by
    simp [CallOff.available] at hp
    exact hp.1.2
  simpa [e, hp] using h.2

@[legal_model] def rotation (order already : List Nat) (next : Nat)
    (notified changed removalOrSupplement : Bool) : Bool :=
  notified && (!changed || removalOrSupplement) && decide order.Nodup &&
    decide ((already ++ [next]) <+: order)

theorem rotation_once (order served : List Nat) (next : Nat) (a b c : Bool)
    (ok : rotation order served next a b c = true) : next ∉ served := by
  simp only [rotation, Bool.and_eq_true, decide_eq_true_eq] at ok
  have h := ok.1.2.sublist ok.2.sublist
  simp [List.nodup_append] at h
  exact fun m => h.2 next m rfl

/-- Article 37, read with article 50. An incumbent accepting the same
    price defeats the refusal condition. Compare identical goods only.
    best is the minimum current applicable price; concessions are the
    prices incumbent suppliers agree to after being given the opportunity. -/
@[legal_model] def externalAward (s : Subject) (same proof termsInBoth allAsked : Bool)
    (best outside : Nat) (concessions : List Nat) : Bool :=
  s == .goods && same && proof && termsInBoth && allAsked && outside < best &&
    concessions.all (outside < ·)

theorem match_veto (s : Subject) (a b c d : Bool) (x y : Nat) (ps : List Nat)
    (p : Nat) (m : p ∈ ps) (le : p ≤ y) :
    externalAward s a b c d x y ps = false := by
  have h : ps.all (y < ·) = false := by
    simp [List.all_eq_false]
    exact ⟨p,m,le⟩
  simp [externalAward,h]

theorem equality_not_refusal (p : Nat) :
    externalAward .goods true true true true (p+1) p [p] = false ∧
    externalAward .goods true true true true (p+1) p [p+1] = true := by
  simp [externalAward]

/-- MOF110 第35条 (第三章 封闭式框架协议采购) and 第16条第6项: a closed
    agreement needs the summary notice within 10 workdays after expiry and, for
    second-round bidding or rotation, a per-order notice within 2 workdays.
    Chapter 4 (open agreements, 第38–42条) imposes neither, so an open agreement
    is not tested here. All day arguments are workday ordinals. -/
@[legal_model] def orderNotice (isOpen : Bool) (m : OrderMode) (determined announced expires summary : Nat)
    (designated platform channelKnown : Bool) : Bool :=
  isOpen || (elapsedOK expires summary 10 && (m == .direct ||
    (elapsedOK determined announced 2 && (designated || platform) && channelKnown)))

/-- An open agreement is not failed for lacking a closed-agreement summary
    notice (before the fix a missing summary failed it). -/
theorem open_no_summary (m : OrderMode) (d a e s : Nat) (x y z : Bool) :
    orderNotice true m d a e s x y z = true := by simp [orderNotice]

/-- A closed agreement still needs the summary within 10 workdays of expiry. -/
theorem closed_summary_due (m : OrderMode) (d a e s : Nat) (x y z : Bool)
    (h : orderNotice false m d a e s x y z = true) : e ≤ s ∧ s ≤ e + 10 := by
  simp [orderNotice, elapsedOK] at h
  exact h.1

theorem closed_late_summary : orderNotice false .direct 0 0 5 16 true true true = false ∧
    orderNotice false .direct 0 0 5 15 true true true = true := by decide

@[legal_model] def outsideNotice (decided copied : Nat) (individual evidence contract : Bool) : Bool :=
  elapsedOK decided copied 1 && individual && evidence && contract

@[legal_model] def openRequest (published filed expires reviewed : Nat)
    (accepts excluded written : Bool) : Bool :=
  published ≤ filed && filed < expires && accepts && !excluded &&
    elapsedOK filed reviewed 7 && written

@[legal_model] def openAdmission (reviewed announced : Nat) (passed dynamic continuous : Bool) : Bool :=
  passed && elapsedOK reviewed announced 2 && dynamic && continuous

@[legal_model] def openSigned (waiverDeclared admittedPublished separateSigned : Bool) : Bool :=
  if waiverDeclared then admittedPublished else separateSigned

theorem open_clock (p f e r a : Nat) (x y z u v w : Bool)
    (h : openRequest p f e r x y z = true) (i : openAdmission r a u v w = true) :
    f < e ∧ f ≤ a ∧ a ≤ f + 9 := by
  simp [openRequest, openAdmission, elapsedOK] at *
  grind

theorem open_overlap (f : Nat) :
    openRequest f f (f+1) (f+7) true false true = true ∧
    openAdmission (f+7) (f+9) true true true = true ∧ f+1 < f+9 := by
  simp [openRequest, openAdmission, elapsedOK]
  <;> omega

/-- Extra application guard recommended for ordering, not a new legal deadline. -/
@[legal_model] def orderDuring (start expiry order : Nat) : Bool := start ≤ order && order < expiry

theorem expired_entry_no_order (a e t : Nat) (h : e ≤ a) :
    orderDuring a e t = false := by
  simp [orderDuring]
  omega

end RuleGauge.Route

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Route.FrameAward

@[legal_model] def ruleFR049 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 49, "条文"⟩,
      "本办法规定按日计算期间的，开始当天不计入，从次日开始计算。期限的最后一日是国家法定节假日的，顺延到节假日后的次日为期限的最后一日。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第49条为依据，核对框架协议订立与授予中本组函数列明的条件。"
    scopeNote := "框架协议从入围合同到第二阶段授予，逐项核对方式与时限。" }
  (
    @RuleGauge.Route.shiftedDeadline,
    @RuleGauge.Route.elapsedOK)

@[legal_model] def ruleFR030 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 30, "条文"⟩,
      "征集人应当在框架协议签订后3个工作日内通过电子化采购系统将入围信息告知适用框架协议的所有采购人或者服务对象。入围信息应当包括所有入围供应商的名称、地址、联系方式、入围产品信息和协议价格等内容。入围产品信息应当详细列明技术规格或者服务内容、服务标准等能反映产品质量特点的内容。征集人应当确保征集文件和入围信息在整个框架协议有效期内随时可供公众查阅。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第30条为依据，核对框架协议订立与授予中本组函数列明的条件。"
    scopeNote := "框架协议从入围合同到第二阶段授予，逐项核对方式与时限。" }
  @RuleGauge.Route.frameSigned

@[legal_model] def ruleFR031 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 31, "条文"⟩,
      "除剩余入围供应商不足入围供应商总数70%且影响框架协议执行的情形外，框架协议有效期内，征集人不得补充征集供应商。征集人补充征集供应商的，补充征集规则应当在框架协议中约定，补充征集的条件、程序、评审方法和淘汰比例应当与初次征集相同。补充征集应当遵守原框架协议的有效期。补充征集期间，原框架协议继续履行。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第31条为依据，核对框架协议订立与授予中本组函数列明的条件。"
    scopeNote := "框架协议从入围合同到第二阶段授予，逐项核对方式与时限。" }
  (
    @RuleGauge.Route.replenish,
    @RuleGauge.Route.closedSupplement)

@[legal_model] def ruleFR018 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 18, "条文"⟩,
      "货物项目框架协议的入围供应商应当为入围产品生产厂家或者生产厂家唯一授权供应商。入围供应商可以委托一家或者多家代理商，按照框架协议约定接受采购人合同授予，并履行采购合同。入围供应商应当在框架协议中提供委托协议和委托的代理商名单。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第18条为依据，核对框架协议订立与授予中本组函数列明的条件。"
    scopeNote := "框架协议从入围合同到第二阶段授予，逐项核对方式与时限。" }
  @RuleGauge.Route.upgrade

@[legal_model] def ruleFR019 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 19, "条文"⟩,
      "入围供应商有下列情形之一，尚未签订框架协议的，取消其入围资格；已经签订框架协议的，解除与其签订的框架协议：（一）恶意串通谋取入围或者合同成交的；（二）提供虚假材料谋取入围或者合同成交的；（三）无正当理由拒不接受合同授予的；（四）不履行合同义务或者履行合同义务不符合约定，经采购人请求履行后仍不履行或者仍未按约定履行的；（五）框架协议有效期内，因违法行为被禁止或限制参加政府采购活动的；（六）框架协议约定的其他情形。被取消入围资格或者被解除框架协议的供应商不得参加同一封闭式框架协议补充征集，或者重新申请加入同一开放式框架协议。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第19条为依据，核对框架协议订立与授予中本组函数列明的条件。"
    scopeNote := "框架协议从入围合同到第二阶段授予，逐项核对方式与时限。" }
  @RuleGauge.Route.removal

@[legal_model] def ruleFR020 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 20, "条文"⟩,
      "封闭式框架协议入围供应商无正当理由，不得主动放弃入围资格或者退出框架协议。开放式框架协议入围供应商可以随时申请退出框架协议。集中采购机构或者主管预算单位应当在收到退出申请2个工作日内，发布入围供应商退出公告。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第20条为依据，核对框架协议订立与授予中本组函数列明的条件。"
    scopeNote := "框架协议从入围合同到第二阶段授予，逐项核对方式与时限。" }
  @RuleGauge.Route.frameExit

@[legal_model] def ruleFR032 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 32, "条文"⟩,
      "确定第二阶段成交供应商的方式包括直接选定、二次竞价和顺序轮候。直接选定方式是确定第二阶段成交供应商的主要方式。除征集人根据采购项目特点和提高绩效等要求，在征集文件中载明采用二次竞价或者顺序轮候方式外，确定第二阶段成交供应商应当由采购人或者服务对象依据入围产品价格、质量以及服务便利性、用户评价等因素，从第一阶段入围供应商中直接选定。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第32条为依据，核对框架协议订立与授予中本组函数列明的条件。"
    scopeNote := "框架协议从入围合同到第二阶段授予，逐项核对方式与时限。" }
  (
    @RuleGauge.Route.frameOrderMode,
    @RuleGauge.Route.CallOff.available)

@[legal_model] def ruleFR036 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 36, "条文"⟩,
      "框架协议采购应当订立固定价格合同。根据实际采购数量和协议价格确定合同总价的，合同中应当列明实际采购数量或者计量方式，包括服务项目用于计算合同价的工日数、服务工作量等详细工作量清单。采购人应当要求供应商提供能证明其按照合同约定数量或者工作量清单履约的相关记录或者凭证，作为验收资料一并存档。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第36条为依据，核对框架协议订立与授予中本组函数列明的条件。"
    scopeNote := "框架协议从入围合同到第二阶段授予，逐项核对方式与时限。" }
  @RuleGauge.Route.orderTerms

@[legal_model] def ruleFR033 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 33, "条文"⟩,
      "二次竞价方式是指以框架协议约定的入围产品、采购合同文本等为依据，以协议价格为最高限价，采购人明确第二阶段竞价需求，从入围供应商中选择所有符合竞价需求的供应商参与二次竞价，确定报价最低的为成交供应商的方式。进行二次竞价应当给予供应商必要的响应时间。二次竞价一般适用于采用价格优先法的采购项目。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第33条为依据，核对框架协议订立与授予中本组函数列明的条件。"
    scopeNote := "框架协议从入围合同到第二阶段授予，逐项核对方式与时限。" }
  @RuleGauge.Route.rebid

@[legal_model] def ruleFR034 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 34, "条文"⟩,
      "顺序轮候方式是指根据征集文件中确定的轮候顺序规则，对所有入围供应商依次授予采购合同的方式。每个入围供应商在一个顺序轮候期内，只有一次获得合同授予的机会。合同授予顺序确定后，应当书面告知所有入围供应商。除清退入围供应商和补充征集外，框架协议有效期内不得调整合同授予顺序。顺序轮候一般适用于服务项目。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第34条为依据，核对框架协议订立与授予中本组函数列明的条件。"
    scopeNote := "框架协议从入围合同到第二阶段授予，逐项核对方式与时限。" }
  @RuleGauge.Route.rotation

@[legal_model] def ruleFR037 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 37, "条文"⟩,
      "采购人证明能够以更低价格向非入围供应商采购相同货物，且入围供应商不同意将价格降至非入围供应商以下的，可以将合同授予非入围供应商。采购项目适用前款规定的，征集人应当在征集文件中载明并在框架协议中约定。采购人将合同授予非入围供应商的，应当在确定成交供应商后1个工作日内，将成交结果抄送征集人，由征集人按照单笔公告要求发布成交结果公告。采购人应当将相关证明材料和采购合同一并存档备查。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第37条为依据，核对框架协议订立与授予中本组函数列明的条件。"
    scopeNote := "框架协议从入围合同到第二阶段授予，逐项核对方式与时限。" }
  (
    @RuleGauge.Route.externalAward,
    @RuleGauge.Route.outsideNotice)

@[legal_model] def ruleFR035 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 35, "条文"⟩,
      "以二次竞价或者顺序轮候方式确定成交供应商的，征集人应当在确定成交供应商后2个工作日内逐笔发布成交结果公告。成交结果单笔公告可以在省级以上财政部门指定的媒体上发布，也可以在开展框架协议采购的电子化采购系统发布，发布成交结果公告的渠道应当在征集文件或者框架协议中告知供应商。单笔公告应当包括以下主要内容：（一）采购人的名称、地址和联系方式；（二）框架协议采购项目名称、编号；（三）成交供应商名称、地址和成交金额；（四）成交标的名称、规格型号或者主要服务内容及服务标准、数量、单价；（五）公告期限。征集人应当在框架协议有效期满后10个工作日内发布成交结果汇总公告。汇总公告应当包括前款第一项、第二项内容和所有成交供应商的名称、地址及其成交合同总数和总金额。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第35条为依据，核对框架协议订立与授予中本组函数列明的条件。"
    scopeNote := "框架协议从入围合同到第二阶段授予，逐项核对方式与时限。" }
  @RuleGauge.Route.orderNotice

@[legal_model] def ruleFR039 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 39, "条文"⟩,
      "征集公告发布后至框架协议期满前，供应商可以按照征集公告要求，随时提交加入框架协议的申请。征集人应当在收到供应商申请后7个工作日内完成审核，并将审核结果书面通知申请供应商。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第39条为依据，核对框架协议订立与授予中本组函数列明的条件。"
    scopeNote := "框架协议从入围合同到第二阶段授予，逐项核对方式与时限。" }
  @RuleGauge.Route.openRequest

@[legal_model] def ruleFR040 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 40, "条文"⟩,
      "征集人应当在审核通过后2个工作日内，发布入围结果公告，公告入围供应商名称、地址、联系方式及付费标准，并动态更新入围供应商信息。征集人应当确保征集公告和入围结果公告在整个框架协议有效期内随时可供公众查阅。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第40条为依据，核对框架协议订立与授予中本组函数列明的条件。"
    scopeNote := "框架协议从入围合同到第二阶段授予，逐项核对方式与时限。" }
  @RuleGauge.Route.openAdmission

@[legal_model] def ruleFR041 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 41, "条文"⟩,
      "征集人可以根据采购项目特点，在征集公告中申明是否与供应商另行签订书面框架协议。申明不再签订书面框架协议的，发布入围结果公告，视为签订框架协议。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第41条为依据，核对框架协议订立与授予中本组函数列明的条件。"
    scopeNote := "框架协议从入围合同到第二阶段授予，逐项核对方式与时限。" }
  @RuleGauge.Route.openSigned

@[legal_model] def ruleFR042 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-fr" "政府采购框架协议采购方式管理暂行办法", "2022-03-01", 42, "条文"⟩,
      "第二阶段成交供应商由采购人或者服务对象从第一阶段入围供应商中直接选定。供应商履行合同后，依据框架协议约定的凭单、订单以及结算方式，与采购人进行费用结算。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第110号第42条为依据，核对框架协议订立与授予中本组函数列明的条件。"
    scopeNote := "框架协议从入围合同到第二阶段授予，逐项核对方式与时限。" }
  @RuleGauge.Route.orderDuring

end RuleGauge.Sources.Route.FrameAward

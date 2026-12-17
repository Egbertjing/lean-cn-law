-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Eligibility

namespace RuleGauge.Route

@[legal_model, legal_non_action] inductive Method where
  | publicTender | invitation | negotiation | sole | inquiry | consultation
  deriving Repr, DecidableEq, Inhabited

@[legal_model] def Method.nonTender (m : Method) : Bool := m != .publicTender && m != .invitation

/-- Prior approval at a city/prefecture or higher finance authority, or
    the limited county-level delegation under GPR 78. -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Authority where
  | cityOrHigher | county (provinceDirect need provincialApproval : Bool) | other
  deriving Repr, Inhabited

@[legal_model] def Authority.competent : Authority → Bool
  | .cityOrHigher => true
  | .county direct need approved => direct && need && approved
  | .other => false

theorem county_iff (d n p : Bool) :
    (Authority.county d n p).competent = true ↔ d = true ∧ n = true ∧ p = true := by
  simp [Authority.competent, and_assoc]

@[legal_model] structure Approval where
  office : Authority
  priorFinanceApproval : Bool
  budgetUnitConsentBeforeApplication : Bool
  deriving Repr, Inhabited

@[legal_model] def Approval.prior (a : Approval) (nonTender : Bool) : Bool :=
  a.office.competent && a.priorFinanceApproval &&
    (!nonTender || a.budgetUnitConsentBeforeApplication)

@[legal_model] def approvalDue (subject : Subject) (budget threshold : Nat) (m : Method) : Bool :=
  subject != .works && m != .publicTender && threshold ≤ budget

@[legal_model] def approvalGate (subject : Subject) (budget threshold : Nat) (m : Method) (a : Approval) : Bool :=
  !approvalDue subject budget threshold m || a.prior m.nonTender

theorem threshold_needs_approval {s : Subject} (hs : s ≠ .works) {m : Method}
    (hm : m ≠ .publicTender) (b t : Nat) (h : t ≤ b) (a : Approval) :
    approvalGate s b t m a = a.prior m.nonTender := by
  simp [approvalGate, approvalDue, hs, hm, h]

theorem nonTender_consent (a : Approval) (h : a.prior true = true) :
    a.budgetUnitConsentBeforeApplication = true ∧ a.office.competent = true := by
  simp [Approval.prior] at h
  exact ⟨h.2, h.1.1⟩

/-- Same price cap as article 49 but a different predicate under GPL 31(3).
    originalRequired records both necessity and using the original supplier. -/
@[legal_model] def topUp (original already extra : Nat) (consistent compatible originalRequired : Bool) : Bool :=
  (consistent || compatible) && originalRequired && 0 < extra && 10 * (already + extra) ≤ original

theorem topUp_capacity (o a x : Nat) (c p r : Bool) :
    topUp o a x c p r = true ↔ (c = true ∨ p = true) ∧ r = true ∧
      0 < x ∧ x ≤ o / 10 - a := by
  simp [topUp, and_assoc]
  grind

theorem topUp_no_reset (o a x y : Nat) (c p r : Bool) (hy : 0 < y) :
    topUp o (a + x) y c p r = topUp o a (x + y) c p r := by
  simp [topUp, Nat.add_assoc, hy, Nat.add_pos_right x hy]

@[legal_model] structure Grounds where
  demand : Demand
  specialLimited : Bool
  disproportionateCost : Bool
  noBids : Bool
  noQualifiedObject : Bool
  retenderFailed : Bool
  urgentBeyondTenderTime : Bool
  unforeseeable : Bool
  buyerDelay : Bool
  totalIndeterminate : Bool
  irreplaceableTechnology : Bool
  specialPublicService : Bool
  onlyOne : Bool
  urgent : Bool
  othersUnavailable : Bool
  consistency : Bool
  serviceFit : Bool
  originalSupplierRequired : Bool
  original : Nat
  previous : Nat
  increment : Nat
  uniform : Bool
  ampleStock : Bool
  stablePrice : Bool
  governmentServicePurchase : Bool
  researchLimitedCompetition : Bool
  transferNeedsSupport : Bool
  /-- MOF74 第28条(一): proof the tender notice ran in designated media. -/
  tenderNoticeProof : Bool
  /-- MOF74 第28条(二): statement on challenges to the tender documents and
      process and how they were handled. -/
  tenderChallengeReport : Bool
  /-- MOF74 第28条(三): opinion of the bid committee, or of 3 or more review
      experts, that the tender documents had no unreasonable terms. -/
  tenderTermsOpinion : Bool
  deriving Repr, Inhabited

@[legal_model] def Grounds.invitation (g : Grounds) : Bool := g.specialLimited || g.disproportionateCost

@[legal_model] def Grounds.negotiation (g : Grounds) : Bool :=
  g.noBids || g.noQualifiedObject || g.retenderFailed || g.demand.uncertain ||
  (g.urgentBeyondTenderTime && (g.unforeseeable || !g.buyerDelay)) || g.totalIndeterminate

/-- MOF74 第27条第1款第1项 (GPL 30(1)): the tender failed. -/
@[legal_model] def Grounds.failedTender (g : Grounds) : Bool :=
  g.noBids || g.noQualifiedObject || g.retenderFailed

/-- The other negotiation grounds (MOF74 第27条第1款第2–4项). -/
@[legal_model] def Grounds.otherNegotiation (g : Grounds) : Bool :=
  g.demand.uncertain ||
  (g.urgentBeyondTenderTime && (g.unforeseeable || !g.buyerDelay)) || g.totalIndeterminate

theorem negotiation_split (g : Grounds) :
    g.negotiation = (g.failedTender || g.otherNegotiation) := by
  simp [Grounds.negotiation, Grounds.failedTender, Grounds.otherNegotiation, Bool.or_assoc]

/-- MOF74 第28条: the three extra application materials, judged as
    `Conversion.support` judges them for the 第27条第2款 conversion. -/
@[legal_model] def Grounds.failedTenderSupport (g : Grounds) : Bool :=
  g.tenderNoticeProof && g.tenderChallengeReport && g.tenderTermsOpinion

@[legal_model] def Grounds.uniqueSource (g : Grounds) : Bool :=
  g.onlyOne && (g.irreplaceableTechnology || (g.demand.publicService && g.specialPublicService))

@[legal_model] def Grounds.single (g : Grounds) : Bool :=
  g.uniqueSource || (g.urgent && g.unforeseeable && g.othersUnavailable) ||
  topUp g.original g.previous g.increment g.consistency g.serviceFit g.originalSupplierRequired

@[legal_model] def Grounds.research (g : Grounds) : Bool :=
  g.researchLimitedCompetition || g.transferNeedsSupport

@[legal_model] def Grounds.consult (g : Grounds) (kind : Subject) : Bool :=
  (kind == .services && g.governmentServicePurchase) || g.demand.uncertain ||
    g.totalIndeterminate || g.research

/-- Ordinary reasons only. Policy-specific grounds and conversion from
    a two-bidder tender have separate procedures, not a free pass. -/
@[legal_model] def ordinaryGround (s : Subject) (g : Grounds) (m : Method) : Bool :=
  match m with
  | .publicTender => true
  | .invitation => g.invitation
  | .negotiation => g.negotiation
  | .sole => g.single
  | .inquiry => s == .goods && g.uniform && g.ampleStock && g.stablePrice
  | .consultation => g.consult s

/-- Restricted to non-construction goods/services. A failed check says the
    ordinary route was not established, not that no special route exists.
    Approval (GPL 27, GPR 23, MOF74 第4条 / 214号文第4条): goods or services at
    or above the threshold using a non-tender method need the competent
    finance office's prior approval after the budget unit's consent.
    MOF74 第28条: when that application rests on the failed tender alone
    (第27条第1款第1项, no other negotiation ground), the three extra materials
    must also be filed. Below the threshold no application is made, so
    neither check applies. (The 第28条 conjunct is written first so the
    approval stays the last conjunct for proofs that project it.) -/
@[legal_model] def ordinaryRoute (s : Scope) (k : Construction) (g : Grounds)
    (threshold : Nat) (a : Approval) (m : Method) : Bool :=
  (!(approvalDue k.subject s.funding.amount threshold m && m == .negotiation &&
      g.failedTender && !g.otherNegotiation) || g.failedTenderSupport) &&
  s.covered && !k.linked && ordinaryGround k.subject g m &&
  approvalGate k.subject s.funding.amount threshold m a

theorem ordinary_requires_scope (s : Scope) (k : Construction) (g : Grounds)
    (t : Nat) (a : Approval) (m : Method) (ok : ordinaryRoute s k g t a m = true) :
    s.covered = true ∧ k.linked = false := by
  simp [ordinaryRoute] at ok
  exact ⟨ok.1.1.1.2, ok.1.1.2⟩

theorem invitation_above (s : Scope) (k : Construction) (g : Grounds)
    (t : Nat) (a : Approval) (hs : k.subject ≠ .works)
    (hb : t ≤ s.funding.amount) (ok : ordinaryRoute s k g t a .invitation = true) :
    a.priorFinanceApproval = true ∧ g.invitation = true := by
  simp [ordinaryRoute, ordinaryGround, approvalGate, approvalDue, hs, hb,
    Approval.prior, Method.nonTender] at ok
  exact ⟨ok.2.2, ok.1.2⟩

/-- The same purchase with its construction link removed; subject unchanged. -/
@[legal_model] def Construction.unlinked (k : Construction) : Construction :=
  { k with equipmentOrMaterial := false, neededToCompleteConstruction := false }

/-- GPR 7: goods or services linked to construction that are not tendered are
    bought under the GPL and GPR (tendering them falls under the Bidding Law and
    is not judged here). Open only if the construction project need not be
    tendered by law: `mustTender` is an external finding under the Bidding Law
    and its must-tender rules. Grounds, approval and the MOF74 第28条 materials
    are judged exactly as in `ordinaryRoute`. Works themselves: `worksAllowed`
    (GPR 25). Kept separate so `ordinaryRoute` stays the unlinked case. -/
@[legal_model] def linkedNonTenderRoute (s : Scope) (k : Construction) (g : Grounds)
    (threshold : Nat) (a : Approval) (m : Method) (mustTender : Bool) : Bool :=
  k.linked && k.subject != .works && m.nonTender && !mustTender &&
  ordinaryRoute s k.unlinked g threshold a m

theorem unlinked_free (k : Construction) (h : k.subject ≠ .works) :
    k.unlinked.linked = false ∧ k.unlinked.subject = k.subject := by
  cases hs : k.subject <;> simp_all [Construction.unlinked, Construction.linked]

/-- Entry for linked goods/services: where `ordinaryRoute` refuses them, the
    linked route reaches the same judgment as for an unlinked purchase. -/
theorem linked_route_reaches (s : Scope) (k : Construction) (g : Grounds) (t : Nat)
    (a : Approval) (m : Method) (hl : k.linked = true) (hw : k.subject ≠ .works)
    (hn : m.nonTender = true) :
    ordinaryRoute s k g t a m = false ∧
      linkedNonTenderRoute s k g t a m false = ordinaryRoute s k.unlinked g t a m := by
  constructor
  · simp [ordinaryRoute, hl]
  · simp [linkedNonTenderRoute, hl, hw, hn]

/-- A must-tender construction project, or a tender method, never enters here. -/
theorem linked_route_closed (s : Scope) (k : Construction) (g : Grounds) (t : Nat)
    (a : Approval) (m : Method) :
    linkedNonTenderRoute s k g t a m true = false ∧
      linkedNonTenderRoute s k g t a .publicTender false = false ∧
      linkedNonTenderRoute s k g t a .invitation false = false := by
  simp [linkedNonTenderRoute, Method.nonTender]

/-- MOF74 第28条: an above-threshold negotiation resting only on the failed
    tender needs the three materials (before the fix only the approval was
    checked). -/
theorem failed_tender_needs_materials (s : Scope) (k : Construction) (g : Grounds)
    (t : Nat) (a : Approval) (hw : k.subject ≠ .works) (hb : t ≤ s.funding.amount)
    (hf : g.failedTender = true) (ho : g.otherNegotiation = false)
    (ok : ordinaryRoute s k g t a .negotiation = true) :
    g.tenderNoticeProof = true ∧ g.tenderChallengeReport = true ∧
      g.tenderTermsOpinion = true := by
  simp [ordinaryRoute, approvalDue, hw, hb, hf, ho, Grounds.failedTenderSupport] at ok
  exact ⟨ok.1.1.1.1.1.1, ok.1.1.1.1.1.2, ok.1.1.1.1.2⟩

/-- Below the threshold there is no application, so no materials are needed. -/
theorem failed_tender_below (s : Scope) (k : Construction) (g : Grounds)
    (t : Nat) (a : Approval) (hb : s.funding.amount < t) :
    ordinaryRoute s k g t a .negotiation =
      (s.covered && !k.linked && g.negotiation) := by
  simp [ordinaryRoute, ordinaryGround, approvalGate, approvalDue, Nat.not_le.mpr hb]

/-- Another negotiation ground carries the application without the 第28条
    materials. -/
theorem other_ground_no_materials (s : Scope) (k : Construction) (g : Grounds)
    (t : Nat) (a : Approval) (ho : g.otherNegotiation = true) :
    ordinaryRoute s k g t a .negotiation =
      (s.covered && !k.linked && approvalGate k.subject s.funding.amount t .negotiation a) := by
  have hn : g.negotiation = true := by simp [negotiation_split, ho]
  simp [ordinaryRoute, ordinaryGround, hn, ho]

theorem inquiry_goods (s : Subject) (g : Grounds) :
    ordinaryGround s g .inquiry = true ↔
    s = .goods ∧ g.uniform = true ∧ g.ampleStock = true ∧ g.stablePrice = true := by
  simp [ordinaryGround, and_assoc]

theorem deadline_alone_insufficient (g : Grounds)
    (failed : g.noBids = false ∧ g.noQualifiedObject = false ∧ g.retenderFailed = false)
    (known : g.demand.uncertain = false ∧ g.totalIndeterminate = false)
    (predictable : g.unforeseeable = false) (delay : g.buyerDelay = true) :
    g.negotiation = false := by
  simp [Grounds.negotiation, failed, known, predictable, delay]

/-- GPR 25 enumerates two paths for works. 财库〔2014〕214号 art.3(5)
    separately names consultation. Preserve the source distinction.
    A listed source does not discharge method-specific conditions. -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive WorksBasis where
  | mandatoryTender | regulation | consultationMeasure | unlisted
  deriving Repr, DecidableEq

@[legal_model] def worksBasis (mandatory : Bool) (m : Method) : WorksBasis :=
  if mandatory then .mandatoryTender
  else match m with
       | .negotiation | .sole => .regulation
       | .consultation => .consultationMeasure
       | _ => .unlisted

theorem mandatory_blocks_nonTender (m : Method) :
    worksBasis true m = .mandatoryTender := rfl

theorem regulation_paths (b : Bool) (m : Method) :
    worksBasis b m = .regulation ↔ b = false ∧ (m = .negotiation ∨ m = .sole) := by
  cases b <;> cases m <;> decide

end RuleGauge.Route

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Route.Choice

@[legal_model] def methodTerms : CnLaw.LegalModel (List RuleGauge.Route.Method) :=
  ⟨{ source := ⟨⟨.registered "cn_05_032", "2014-08-31", 26, "条文"⟩,
      "第二十六条政府采购采用以下方式：（一）公开招标；（二）邀请招标；（三）竞争性谈判；（四）单一来源采购；（五）询价；（六）国务院政府采购监督管理部门认定的其他采购方式。公开招标应作为政府采购的主要采购方式。"⟩
     methods := [.literal, .systematic]
     conclusion := "第六项仅取财库〔2014〕214号规定的竞争性磋商作为实例。该项还可涵盖其他依法认定的方式。"
     scopeNote := "GPL-026，仅列举下表所对应的原文术语。" },
   [.publicTender, .invitation, .negotiation, .sole, .inquiry, .consultation]⟩

@[legal_model] def methodTermsMapping : CnLaw.LegalModel.EnumerationMapping methodTerms where
  entries := [
    ("公开招标", [.publicTender]),
    ("邀请招标", [.invitation]),
    ("竞争性谈判", [.negotiation]),
    ("单一来源采购", [.sole]),
    ("询价", [.inquiry]),
    ("其他采购方式", [.consultation])]

@[legal_model] def ruleGPL027 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 27, "条文"⟩,
      "采购人采购货物或者服务应当采用公开招标方式的，其具体数额标准，属于中央预算的政府采购项目，由国务院规定；属于地方预算的政府采购项目，由省、自治区、直辖市人民政府规定；因特殊情况需要采用公开招标以外的采购方式的，应当在采购活动开始前获得设区的市、自治州以上人民政府采购监督管理部门的批准。"⟩
    methods := [.literal, .systematic]
    conclusion := "公开招标数额标准的制定机关与达标后改用其他方式须事前审批"
    scopeNote := "特殊情况由外部认定"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 7, "条文"⟩,
      "政府采购工程以及与工程建设有关的货物、服务，采用招标方式采购的，适用《中华人民共和国招标投标法》及其实施条例；采用其他方式采购的，适用政府采购法及本条例。前款所称工程，是指建设工程，包括建筑物和构筑物的新建、改建、扩建及其相关的装修、拆除、修缮等；所称与工程建设有关的货物，是指构成工程不可分割的组成部分，且为实现工程基本功能所必需的设备、材料等；所称与工程建设有关的服务，是指为完成工程所需的勘察、设计、监理等服务。政府采购工程以及与工程建设有关的货物、服务，应当执行政府采购政策。"⟩, .companionNorm, "工程及与工程有关货物服务的法律适用分流"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 78, "条文"⟩,
      "财政管理实行省直接管理的县级人民政府可以根据需要并报经省级人民政府批准，行使政府采购法和本条例规定的设区的市级人民政府批准变更采购方式的职权。"⟩, .companionNorm, "省直管县经省级批准行使市级批准变更方式职权"⟩] }
  (
    @RuleGauge.Route.Method.nonTender,
    @RuleGauge.Route.Authority.competent,
    @RuleGauge.Route.Approval.prior,
    @RuleGauge.Route.approvalDue,
    @RuleGauge.Route.approvalGate)

@[legal_model] def ruleGPL031 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 31, "条文"⟩,
      "符合下列情形之一的货物或者服务，可以依照本法采用单一来源方式采购：（一）只能从唯一供应商处采购的；（二）发生了不可预见的紧急情况不能从其他供应商处采购的；（三）必须保证原有采购项目一致性或者服务配套的要求，需要继续从原供应商处添购，且添购资金总额不超过原合同采购金额百分之十的。"⟩
    methods := [.literal, .systematic]
    conclusion := "单一来源三种情形与添购累计10%"
    scopeNote := "一致性与服务配套为外部认定；ordinaryGround 本身不看标的，对象限定由 Method.coreDomain（available）和 ordinaryRoute 挡住 linked 项目实现" }
  (
    @RuleGauge.Route.topUp,
    @RuleGauge.Route.Grounds.single)

@[legal_model] def ruleGPL029 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 29, "条文"⟩,
      "符合下列情形之一的货物或者服务，可以依照本法采用邀请招标方式采购：（一）具有特殊性，只能从有限范围的供应商处采购的；（二）采用公开招标方式的费用占政府采购项目总价值的比例过大的。"⟩
    methods := [.literal, .systematic]
    conclusion := "邀请招标两种情形"
    scopeNote := "特殊性与费用比例过大为外部认定；ordinaryGround 本身不看标的，对象限定由 Method.coreDomain（available）和 ordinaryRoute 挡住 linked 项目实现"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 32, "条文"⟩,
      "采购的货物规格、标准统一、现货货源充足且价格变化幅度小的政府采购项目，可以依照本法采用询价方式采购。"⟩, .relatedProvision, "询价仅限货物且三条件同时具备"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 7, "条文"⟩,
      "政府采购工程以及与工程建设有关的货物、服务，采用招标方式采购的，适用《中华人民共和国招标投标法》及其实施条例；采用其他方式采购的，适用政府采购法及本条例。前款所称工程，是指建设工程，包括建筑物和构筑物的新建、改建、扩建及其相关的装修、拆除、修缮等；所称与工程建设有关的货物，是指构成工程不可分割的组成部分，且为实现工程基本功能所必需的设备、材料等；所称与工程建设有关的服务，是指为完成工程所需的勘察、设计、监理等服务。政府采购工程以及与工程建设有关的货物、服务，应当执行政府采购政策。"⟩, .companionNorm, "工程及与工程有关货物服务的法律适用分流"⟩] }
  (
    @RuleGauge.Route.Grounds.invitation,
    @RuleGauge.Route.ordinaryGround,
    @RuleGauge.Route.ordinaryRoute)

@[legal_model] def ruleGPL030 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 30, "条文"⟩,
      "符合下列情形之一的货物或者服务，可以依照本法采用竞争性谈判方式采购：（一）招标后没有供应商投标或者没有合格标的或者重新招标未能成立的；（二）技术复杂或者性质特殊，不能确定详细规格或者具体要求的；（三）采用招标所需时间不能满足用户紧急需要的；（四）不能事先计算出价格总额的。"⟩
    methods := [.literal, .systematic]
    conclusion := "竞争性谈判四种情形"
    scopeNote := "技术复杂与性质特殊为外部认定；ordinaryGround 本身不看标的，对象限定由 Method.coreDomain（available）和 ordinaryRoute 挡住 linked 项目实现"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 26, "条文"⟩,
      "政府采购法第三十条第三项规定的情形，应当是采购人不可预见的或者非因采购人拖延导致的；第四项规定的情形，是指因采购艺术品或者因专利、专有技术或者因服务的时间、数量事先不能确定等导致不能事先计算出价格总额。"⟩, .companionNorm, "紧急须不可预见或非采购人拖延、价格总额不能计算的原因"⟩] }
  (
    @RuleGauge.Route.Grounds.negotiation,
    @RuleGauge.Route.Grounds.failedTender,
    @RuleGauge.Route.Grounds.otherNegotiation,
    @RuleGauge.Route.Grounds.failedTenderSupport)

@[legal_model] def ruleGPR027 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 27, "条文"⟩,
      "政府采购法第三十一条第一项规定的情形，是指因货物或者服务使用不可替代的专利、专有技术，或者公共服务项目具有特殊要求，导致只能从某一特定供应商处采购。"⟩
    methods := [.literal, .systematic]
    conclusion := "唯一供应商须因不可替代专利专有技术或公共服务特殊要求"
    scopeNote := "不可替代性由外部认定" }
  @RuleGauge.Route.Grounds.uniqueSource

@[legal_model] def ruleCO003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-co" "政府采购竞争性磋商采购方式管理暂行办法", "2014-12-31", 3, "条文"⟩,
      "符合下列情形的项目，可以采用竞争性磋商方式开展采购：（一）政府购买服务项目；（二）技术复杂或者性质特殊，不能确定详细规格或者具体要求的；（三）因艺术品采购、专利、专有技术或者服务的时间、数量事先不能确定等原因不能事先计算出价格总额的；（四）市场竞争不充分的科研项目，以及需要扶持的科技成果转化项目；（五）按照招标投标法及其实施条例必须进行招标的工程建设项目以外的工程建设项目。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2014〕214号第3条为依据，核对采购程序中本组函数列明的条件。"
    scopeNote := "本项目的采购方式选择以适用特别规则和外部核定事实为前提。" }
  (
    @RuleGauge.Route.Grounds.research,
    @RuleGauge.Route.Grounds.consult)

@[legal_model] def ruleGPR007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 7, "条文"⟩,
      "政府采购工程以及与工程建设有关的货物、服务，采用招标方式采购的，适用《中华人民共和国招标投标法》及其实施条例；采用其他方式采购的，适用政府采购法及本条例。前款所称工程，是指建设工程，包括建筑物和构筑物的新建、改建、扩建及其相关的装修、拆除、修缮等；所称与工程建设有关的货物，是指构成工程不可分割的组成部分，且为实现工程基本功能所必需的设备、材料等；所称与工程建设有关的服务，是指为完成工程所需的勘察、设计、监理等服务。政府采购工程以及与工程建设有关的货物、服务，应当执行政府采购政策。"⟩
    methods := [.literal, .systematic]
    conclusion := "工程及与工程有关货物服务的法律适用分流"
    scopeNote := "仅剩判断：是否为工程不可分割的组成部分、是否为实现工程基本功能所必需、是否为完成工程所需的服务、装修拆除修缮是否与新建改建扩建相关（事实认定）；与工程有关的货物服务不招标时的方式入口为linkedNonTenderRoute（linked_nontender_no_route所示空档已由它补上）；第2款“前款所称工程”只管第1款招标时是否转招标投标法，不定是否政府采购工程；单独修缮仍是法第2条的工程，只是招标时不转招标投标法（standalone_repair_not_bidding_law_works、worksFor），两者不冲突" }
  (
    @RuleGauge.Route.Construction.unlinked,
    @RuleGauge.Route.linkedNonTenderRoute)

@[legal_model] def ruleGPR025 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 25, "条文"⟩,
      "政府采购工程依法不进行招标的，应当依照政府采购法和本条例规定的竞争性谈判或者单一来源采购方式采购。"⟩
    methods := [.literal, .systematic]
    conclusion := "依法不招标的工程只走竞争性谈判或单一来源，谈判须有财政部令第74号第27条第1款情形（74号令第3条(四)，2014-02-01施行，原文 https://www.gov.cn/zhengce/2013-12/19/content_5717210.htm ）；条例2015-03-01施行前不判；“依法必须招标”按招标投标法第3条、发改委16号令第2–5条（2018-06-01起）与843号文、770号文，此前按国家计委3号令；免招按招标投标法第66条、条例第9条"
    scopeNote := "仅剩判断：项目是否属843号文第二条五类（列举外不得强制，770号一(三)）、3号令时段第2–6条其他范围、哪些单项“可以合并进行”（同类、行业惯例）、国有资金不足50%时是否“占主导地位”（表决权、实际支配）、招标投标法第66条与条例第9条免招情形是否成立、未列举服务及3号令时段省级扩大范围是否另有依据；工程用谈判的情形由74号令第27条第1款补上（不限货物、服务，worksRoute、central_works_band）；工程用单一来源仍无成文情形，默认交人工核（WorksSoleReading 三读）；冲突：财库〔2014〕214号第3条(五)允许不须招标的工程用磋商，与条例第25条“应当依照……竞争性谈判或者单一来源”相抵，按条例判不可（works_consultation_conflict，214号原文 http://www.ccgp.gov.cn/zcfg/mof/201501/t20150121_4942852.htm ）；原文：招标投标法 http://www.npc.gov.cn/zgrdw/npc/xinwen/2018-01/04/content_2036284.htm （2026-06修订草案初审未通过）、条例第9条 http://xzfg.moj.gov.cn/front/law/detail?LawID=339 、16号令 https://www.gov.cn/zhengce/2021-11/30/content_5713255.htm 、843号文 https://zfxxgk.ndrc.gov.cn/upload/images/202210/202210910421726.pdf 、770号文 https://www.gov.cn/zhengce/zhengceku/2020-11/03/content_5556882.htm 、3号令 https://www.gov.cn/gongbao/content/2000/content_60519.htm 、国函〔2018〕56号 https://www.gov.cn/zhengce/zhengceku/2018-03/21/content_5276157.htm" }
  @RuleGauge.Route.worksBasis

end RuleGauge.Sources.Route.Choice

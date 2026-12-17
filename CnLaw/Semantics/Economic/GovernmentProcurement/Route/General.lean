-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Choice

/- 政府采购法总则（第1至13条）、附则（第84至88条），实施条例总则（第1至10条）、
   附则（第78、79条）。Scope/Organization 已有的判定在此补上逐条定理：
   适用范围的失败原因、集中与分散采购的划分、施行日期。 -/
namespace RuleGauge.Route

/-- 适用范围不成立时的第一个原因，按 GPL 2、GPR 2、GPL 85、GPL 86 的顺序。 -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive OutsideReason where
  | abroad          -- GPL 2 款1 境内
  | notPublicBuyer  -- GPL 2 款2 国家机关、事业单位、团体组织
  | notPurchase     -- GPL 2 款4 以合同方式有偿取得
  | noFiscalFunds   -- GPL 2 款2 + GPR 2 财政性资金（含以财政资金还款的借贷）
  | belowLimit      -- GPL 2 款2 目录以外且未达采购限额标准
  | article85       -- GPL 85 不可抗力紧急采购、国家安全和秘密
  | military        -- GPL 86 军事采购另行立法
  deriving Repr, DecidableEq, Inhabited

/-- GPL 2、GPR 2、GPL 85、GPL 86：返回 none 即适用本法。 -/
@[legal_model] def outsideReason (s : Scope) : Option OutsideReason :=
  if !s.domesticActivity then some .abroad
  else if s.buyer == .other then some .notPublicBuyer
  else if !s.paidContract then some .notPurchase
  else if s.funding.amount == 0 then some .noFiscalFunds
  else if s.catalogue == .outside && s.funding.amount < s.limit then some .belowLimit
  else if s.excluded then some .article85
  else if s.military then some .military
  else none

theorem outsideReason_none_iff (s : Scope) : outsideReason s = none ↔ s.covered = true := by
  unfold outsideReason Scope.covered
  cases s.domesticActivity <;> cases hb : (s.buyer == .other) <;> cases s.paidContract <;>
    cases hc : (s.catalogue == .outside) <;> cases s.excluded <;> cases s.military <;>
    simp_all <;> grind

/-- 非三类主体，即使用财政资金也不适用。 -/
theorem other_buyer_outside (s : Scope) (h : s.buyer = .other) : s.covered = false := by
  simp [Scope.covered, h]

/-- 没有任何财政性资金（预算资金与以财政资金还款的借贷都为零）不适用。 -/
theorem no_fiscal_outside (s : Scope) (b : s.funding.budget = 0)
    (d : s.funding.debtRepaidByBudget = 0) : s.covered = false := by
  cases h : s.covered
  · rfl
  · have := ((coverage_iff s).mp h).2.2.2.1
    omega

/-- GPL 2 “目录以内或者限额标准以上”：目录外且低于限额，不适用。 -/
theorem below_limit_outside (s : Scope) (c : s.catalogue = .outside)
    (h : s.funding.amount < s.limit) : s.covered = false := by
  cases hv : s.covered
  · rfl
  · have := ((coverage_iff s).mp hv).2.2.2.2.1
    simp [c] at this
    omega

/-- GPR 2 款3：可分割时只按财政性资金部分计；不可分割时整体适用。 -/
theorem mixed_funding (f : Funding) (h : 0 < f.fiscal) :
    (f.separable = true → f.amount = f.fiscal) ∧
    (f.separable = false → f.amount = f.fiscal + f.nonFiscal) := by
  unfold Funding.amount
  constructor <;> intro e <;> simp [e, Nat.ne_of_gt h]

/-- GPL 7 + GPR 4：集中采购（集中采购机构或部门集中）与分散采购。 -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Organisation where
  | agencyCentral | departmentCentral | decentralized
  deriving Repr, DecidableEq, Inhabited

/-- GPR 3 两类目录项目对应 GPR 4 两种集中采购；目录外、限额以上为分散采购。
    不适用本法的项目不划分。 -/
@[legal_model] def organisation (s : Scope) : Option Organisation :=
  if !s.covered then none
  else match s.catalogue with
    | .general => some .agencyCentral
    | .departmental => some .departmentCentral
    | .outside => some .decentralized

theorem organisation_total (s : Scope) : (organisation s).isSome = s.covered := by
  unfold organisation
  cases s.covered <;> cases s.catalogue <;> rfl

/-- GPL 7 款末：纳入集中采购目录的，应当实行集中采购。 -/
theorem catalogue_is_central (s : Scope) (h : s.covered = true) (c : s.catalogue ≠ .outside) :
    organisation s = some .agencyCentral ∨ organisation s = some .departmentCentral := by
  unfold organisation
  cases e : s.catalogue <;> simp_all

/-- GPR 4 后半：分散采购只发生在目录外且达到采购限额标准的项目。 -/
theorem decentralized_iff (s : Scope) :
    organisation s = some .decentralized ↔ s.covered = true ∧ s.catalogue = .outside := by
  unfold organisation
  cases hc : s.covered <;> cases e : s.catalogue <;> simp

theorem decentralized_above_limit (s : Scope) (h : organisation s = some .decentralized) :
    s.limit ≤ s.funding.amount := by
  obtain ⟨c, o⟩ := (decentralized_iff s).mp h
  have := ((coverage_iff s).mp c).2.2.2.2.1
  simp [o] at this
  exact this

/-- 与 Organization.organized 衔接：集中采购机构采购项目只能交集中采购机构，
    或有特殊要求并经省级以上批准自行采购（GPL 18 的例外）。 -/
theorem agency_central_practice (s : Scope) (u a : Bool) (p : Practice)
    (h : organisation s = some .agencyCentral) (ok : organized s.catalogue u a p = true) :
    p = .center ∨ (p = .self ∧ u = true ∧ a = true) := by
  unfold organisation at h
  cases hc : s.covered <;> cases e : s.catalogue <;> simp_all [organized]
  cases p <;> simp_all

/-- GPR 3：机构集中采购项目须标准统一且普遍使用；部门集中采购项目须本部门
    本系统有特殊要求且可统一采购。目录外项目不满足任何一类。 -/
theorem catalogueBasis_iff (u c sp pl : Bool) :
    (catalogueBasis u c sp pl .general = true ↔ u = true ∧ c = true) ∧
    (catalogueBasis u c sp pl .departmental = true ↔ sp = true ∧ pl = true) ∧
    catalogueBasis u c sp pl .outside = false := by
  simp [catalogueBasis]

/-- GPR 24 后半：服务、工程项目有特殊要求的不实行批量集中采购；没有特殊要求、
    列入目录且适合的，应当批量集中采购。 -/
theorem special_batch_iff (cat : Catalogue) (k : Subject) (hk : k ≠ .goods)
    (s u a r p : Bool) :
    batchDue cat k s u a r p = true ↔ cat ≠ .outside ∧ s = true ∧ p = false := by
  cases k
  · exact absurd rfl hk
  all_goals cases cat <;> cases s <;> cases p <;> simp [batchDue]

/-- GPL 6：按批准的预算执行。 -/
theorem approvedBudget_iff (allocated proposed : Nat) (approved : Bool) :
    approvedBudget allocated proposed approved = true ↔ approved = true ∧ proposed ≤ allocated := by
  simp [approvedBudget]

/-- GPL 4 + GPR 7：工程及与工程有关的货物服务，招标的走招标投标法，其余仍走本法。
    不论走哪条，GPR 7 款末都要求执行政府采购政策。本定理只证“判成不适用当且仅当
    不在适用范围内”；适用范围内落到哪条路径见 `tender_route_iff`、`ordinary_route_iff`。 -/
theorem regime_exhaustive (s : Scope) (k : Construction) (t : Bool) :
    (regime s k t = .outside ↔ s.covered = false) := by
  cases hs : s.covered <;> cases hk : k.linked <;> cases t <;> simp [regime, hs, hk]

/-- GPR 7 款1 后半的空档：与工程建设有关的货物、服务不招标时，`regime` 判适用本法，
    但 `ordinaryRoute` 对一切 linked 项目返回 false，任何方式都判不成立——模型里
    没有判定入口（工程本身另有 `worksAllowed`）。 -/
theorem linked_nontender_no_route (s : Scope) (k : Construction) (g : Grounds) (t : Nat)
    (a : Approval) (m : Method) (hs : s.covered = true) (hk : k.linked = true) :
    regime s k false = .purchase ∧ ordinaryRoute s k g t a m = false := by
  simp [regime, ordinaryRoute, hs, hk]

/-- GPR 7 款2：与工程有关的货物须同时是工程不可分割的组成部分且为基本功能所必需。 -/
theorem goods_linked_iff (k : Construction) (h : k.subject = .goods) :
    k.linked = true ↔ k.equipmentOrMaterial = true ∧ k.inseparable = true ∧ k.essential = true := by
  simp [Construction.linked, h, and_assoc]

/-- GPL 85 前半与 GPL 31(二) 的分界：不可抗力引起的紧急采购整体不适用本法，
    任何方式都谈不上；非不可抗力的不可预见紧急情况留在本法内，走单一来源等。 -/
theorem force_majeure_outside_all (s : Scope) (h1 : s.emergency = true)
    (h2 : s.causedByForceMajeure = true) (k : Construction) (g : Grounds) (t : Nat)
    (a : Approval) (m : Method) : ordinaryRoute s k g t a m = false := by
  cases hr : ordinaryRoute s k g t a m
  · rfl
  · have := (ordinary_requires_scope s k g t a m hr).1
    simp [Scope.covered, Scope.excluded, h1, h2] at this

/-- GPL 85 后半：涉及国家安全和秘密的采购不适用本法。 -/
theorem secret_outside (s : Scope) (h : s.nationalSecurityOrSecret = true) :
    s.covered = false := by
  simp [Scope.covered, Scope.excluded, h]

/-- GPL 86：军事采购由军委另立法规，模型按本法不适用处理。 -/
theorem military_outside (s : Scope) (h : s.military = true) : s.covered = false := by
  simp [Scope.covered, h]

/-- GPL 84：贷款协议另有具体条件时可以适用，只限国际组织和外国政府贷款，
    且条件须确有不同。 -/
theorem loanTerm_iff (l d sh ph : Bool) :
    loanTerm l d sh ph = true ↔ l = true ∧ d = true ∧ sh = false ∧ ph = false := by
  cases l <;> cases d <;> cases sh <;> cases ph <;> decide

/-- 公历日期比较；日期本身是否合法由外部日历核对。 -/
@[legal_model] def onOrAfter (y m d y0 m0 d0 : Nat) : Bool :=
  y0 < y || (y == y0 && (m0 < m || (m == m0 && d0 ≤ d)))

/-- GPL 88：自2003年1月1日起施行。 -/
@[legal_model] def lawInForce (y m d : Nat) : Bool := onOrAfter y m d 2003 1 1

/-- GPR 79：自2015年3月1日起施行。 -/
@[legal_model] def regulationInForce (y m d : Nat) : Bool := onOrAfter y m d 2015 3 1

theorem regulation_implies_law (y m d : Nat) (h : regulationInForce y m d = true) :
    lawInForce y m d = true := by
  simp [regulationInForce, lawInForce, onOrAfter] at *
  omega

/-- 2003-01-01 至 2015-02-28 之间只有法律、没有条例：条例细化（如 GPR 28 的
    化整为零推定）对这段时间的行为不适用。 -/
theorem in_force_boundaries :
    lawInForce 2002 12 31 = false ∧ lawInForce 2003 1 1 = true ∧
    regulationInForce 2015 2 28 = false ∧ regulationInForce 2015 3 1 = true ∧
    (lawInForce 2010 6 1 = true ∧ regulationInForce 2010 6 1 = false) := by decide

end RuleGauge.Route

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Route.General

@[legal_model] def ruleGPL002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 2, "条文"⟩,
      "在中华人民共和国境内进行的政府采购适用本法。本法所称政府采购，是指各级国家机关、事业单位和团体组织，使用财政性资金采购依法制定的集中采购目录以内的或者采购限额标准以上的货物、工程和服务的行为。政府集中采购目录和采购限额标准依照本法规定的权限制定。本法所称采购，是指以合同方式有偿取得货物、工程和服务的行为，包括购买、租赁、委托、雇用等。本法所称货物，是指各种形态和种类的物品，包括原材料、燃料、设备、产品等。本法所称工程，是指建设工程，包括建筑物和构筑物的新建、改建、扩建、装修、拆除、修缮等。本法所称服务，是指除货物和工程以外的其他政府采购对象。"⟩
    methods := [.literal, .systematic]
    conclusion := "境内、三类主体、财政性资金、目录以内或限额以上、有偿合同"
    scopeNote := "仅剩判断：标的是否为物品、是否属建设工程（事实认定）、合同是否有偿（事实认定）、列举外取得方式与工程行为（“等”）；目录与限额数额由有权机关公布，外部输入" }
  @RuleGauge.Route.outsideReason

@[legal_model] def ruleGPL007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 7, "条文"⟩,
      "政府采购实行集中采购和分散采购相结合。集中采购的范围由省级以上人民政府公布的集中采购目录确定。属于中央预算的政府采购项目，其集中采购目录由国务院确定并公布；属于地方预算的政府采购项目，其集中采购目录由省、自治区、直辖市人民政府或者其授权的机构确定并公布。纳入集中采购目录的政府采购项目，应当实行集中采购。"⟩
    methods := [.literal, .systematic]
    conclusion := "集中与分散相结合、目录制定机关、目录内应集中采购"
    scopeNote := "仅剩判断：项目属中央预算还是地方预算、目录是否已公布（事实认定）"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 4, "条文"⟩,
      "政府采购法所称集中采购，是指采购人将列入集中采购目录的项目委托集中采购机构代理采购或者进行部门集中采购的行为；所称分散采购，是指采购人将采购限额标准以上的未列入集中采购目录的项目自行采购或者委托采购代理机构代理采购的行为。"⟩, .companionNorm, "集中采购与分散采购的划分"⟩] }
  @RuleGauge.Route.organisation

@[legal_model] def ruleGPL088 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 88, "条文"⟩,
      "本法自2003年1月1日起施行。"⟩
    methods := [.literal, .systematic]
    conclusion := "2003年1月1日施行"
    scopeNote := "全条。适用范围及事实输入按本模块的前提核定。" }
  (
    @RuleGauge.Route.onOrAfter,
    @RuleGauge.Route.lawInForce)

@[legal_model] def ruleGPR079 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 79, "条文"⟩,
      "本条例自2015年3月1日起施行。"⟩
    methods := [.literal, .systematic]
    conclusion := "2015年3月1日施行"
    scopeNote := "全条。适用范围及事实输入按本模块的前提核定。" }
  @RuleGauge.Route.regulationInForce

end RuleGauge.Sources.Route.General

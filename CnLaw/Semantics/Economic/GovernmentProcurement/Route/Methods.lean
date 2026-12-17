-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Ledger

/- 政府采购法第26至32条、实施条例第23至28条：采购方式的选择。
   本文件把 Choice/Ledger 已有的判定串成逐条可查的入口，并写出
   方式之间的重叠、空档以及条文衔接处的张力。事实认定（“特殊性”
   “费用比例过大”“紧急”等）一律是外部布尔输入。 -/
namespace RuleGauge.Route

/-- GPL 26 款1 (一)至(五) 明列的方式。竞争性磋商不在其中，只能经第(六)项
    “国务院政府采购监督管理部门认定的其他采购方式”进入；认定本身是外部事实。 -/
@[legal_model] def Method.listed : Method → Bool
  | .consultation => false
  | _ => true

theorem listed_iff (m : Method) : m.listed = false ↔ m = .consultation := by
  cases m <;> simp [Method.listed]

/-- 模型中的全部方式（GPL 26 (一)至(五) 加一种第(六)项认定方式）。 -/
@[legal_model] def allMethods : List Method :=
  [.publicTender, .invitation, .negotiation, .sole, .inquiry, .consultation]

theorem allMethods_complete (m : Method) : m ∈ allMethods := by
  cases m <;> simp [allMethods]

/-- GPL 29-32 每条的适用对象原文：邀请、谈判、单一来源写“货物或者服务”，
    询价写“货物”。公开招标在 GPL 26 未限定对象。磋商不在三部核心规范内。 -/
@[legal_model] def Method.coreDomain : Method → Subject → Bool
  | .publicTender, _ => true
  | .invitation, s | .negotiation, s | .sole, s => s != .works
  | .inquiry, s => s == .goods
  | .consultation, _ => false

/-- GPL 29-32 (及磋商) 的实体情形逐一筛过后仍可用的方式，尚未计审批。
    `ordinaryGround` 对邀请、谈判、单一来源不看标的，这里另按 `coreDomain` 限定适用对象
    （GPL 29-31 只写“货物或者服务”）；磋商的对象由财库〔2014〕214号规定，不在此限定。 -/
@[legal_model] def available (s : Subject) (g : Grounds) : List Method :=
  allMethods.filter (fun m => (m == .consultation || m.coreDomain s) && ordinaryGround s g m)

/-- 工程在三部核心规范内只剩公开招标（及磋商，若其情形成立）；修复前邀请、谈判、
    单一来源也会被列出。 -/
theorem available_works (g : Grounds) (m : Method) (h : m ∈ available .works g) :
    m = .publicTender ∨ m = .consultation := by
  simp [available, allMethods] at h
  rcases h with ⟨hm, hd, _⟩
  cases m <;> simp_all [Method.coreDomain]

/-- 主路径 `ordinaryRoute` 已用 `!k.linked` 挡住工程（工程一律 linked），所以它放行的
    核心方式都落在 GPL 29-32 写明的对象内。 -/
theorem ordinary_route_core_domain (sc : Scope) (k : Construction) (g : Grounds) (t : Nat)
    (a : Approval) (m : Method) (ok : ordinaryRoute sc k g t a m = true)
    (hm : m ≠ .consultation) : m.coreDomain k.subject = true := by
  have hk := (ordinary_requires_scope sc k g t a m ok).2
  have hw : k.subject ≠ .works := by
    intro e
    simp [Construction.linked, e] at hk
  simp [ordinaryRoute] at ok
  cases m <;> simp_all [Method.coreDomain, ordinaryGround]

/-- GPL 26 款2 “公开招标应作为主要方式”：无论事实如何，公开招标始终可用。 -/
theorem publicTender_available (s : Subject) (g : Grounds) :
    Method.publicTender ∈ available s g := by
  simp [available, allMethods, ordinaryGround, Method.coreDomain]

/-- 不主张任何法定情形时，只剩公开招标：其他方式都要自证情形。 -/
theorem available_default (s : Subject) : available s default = [.publicTender] := by
  cases s <;> rfl

theorem empty_grounds (s : Subject) (m : Method) :
    ordinaryGround s default m = decide (m = .publicTender) := by
  cases s <;> cases m <;> rfl

/-- GPL 26 款2 与 GPL 27：在适用范围内、非工程的货物服务，公开招标不需
    任何情形也不需审批，因此方式选择永远不会落空。 -/
theorem publicTender_unconditional (s : Scope) (k : Construction) (g : Grounds)
    (t : Nat) (a : Approval) (hs : s.covered = true) (hk : k.linked = false) :
    ordinaryRoute s k g t a .publicTender = true := by
  simp [ordinaryRoute, hs, hk, ordinaryGround, approvalGate, approvalDue]

theorem never_empty (s : Scope) (k : Construction) (g : Grounds) (t : Nat) (a : Approval)
    (hs : s.covered = true) (hk : k.linked = false) :
    ∃ m, ordinaryRoute s k g t a m = true :=
  ⟨.publicTender, publicTender_unconditional s k g t a hs hk⟩

/-- GPL 27 后段：达到公开招标数额标准后改用其他方式，必须有采购活动开始前、
    设区的市级以上（或 GPR 78 省直管县）财政部门的批准。 -/
theorem above_threshold_needs_approval (s : Scope) (k : Construction) (g : Grounds)
    (t : Nat) (a : Approval) (m : Method) (hm : m ≠ .publicTender)
    (hw : k.subject ≠ .works) (hb : t ≤ s.funding.amount)
    (ok : ordinaryRoute s k g t a m = true) :
    a.office.competent = true ∧ a.priorFinanceApproval = true := by
  simp [ordinaryRoute, approvalGate, approvalDue, hm, hw, hb, Approval.prior] at ok
  exact ⟨ok.2.1.1, ok.2.1.2⟩

/-- 未达公开招标数额标准时，审批闸门不起作用，但第29-32条的情形仍须具备。 -/
theorem below_threshold_ground_only (s : Scope) (k : Construction) (g : Grounds)
    (t : Nat) (a : Approval) (m : Method) (hb : s.funding.amount < t) :
    ordinaryRoute s k g t a m =
      (s.covered && !k.linked && ordinaryGround k.subject g m) := by
  simp [ordinaryRoute, approvalGate, approvalDue, Nat.not_le.mpr hb]

/-- GPL 29：邀请招标两种情形。只核情形，不看标的（`ordinaryGround` 如此）；对象限定
    见 `available_works`、`ordinary_route_core_domain`。 -/
theorem invitation_iff (s : Subject) (g : Grounds) :
    ordinaryGround s g .invitation = true ↔
      g.specialLimited = true ∨ g.disproportionateCost = true := by
  simp [ordinaryGround, Grounds.invitation]

/-- GPL 30 四项（第(二)项按 Demand.uncertain：技术复杂或性质特殊且不能确定
    详细规格或具体要求；第(三)项已按 GPR 26 收窄）。 -/
theorem negotiation_iff (s : Subject) (g : Grounds) :
    ordinaryGround s g .negotiation = true ↔
      (g.noBids = true ∨ g.noQualifiedObject = true ∨ g.retenderFailed = true) ∨
      g.demand.uncertain = true ∨
      (g.urgentBeyondTenderTime = true ∧ (g.unforeseeable = true ∨ g.buyerDelay = false)) ∨
      g.totalIndeterminate = true := by
  simp [ordinaryGround, Grounds.negotiation, or_assoc]

/-- GPR 26 第一句：招标时间不能满足紧急需要，只有在不可预见或并非采购人
    拖延所致时才成立。可预见且由采购人拖延造成的紧迫，不构成第(三)项。 -/
theorem urgency_needs_excuse (g : Grounds) (h : g.urgentBeyondTenderTime = true) :
    (g.urgentBeyondTenderTime && (g.unforeseeable || !g.buyerDelay)) = false ↔
      g.unforeseeable = false ∧ g.buyerDelay = true := by
  cases hu : g.unforeseeable <;> cases hd : g.buyerDelay <;> simp [h]

/-- GPR 26 第二句列举的“不能事先计算出价格总额”的原因。 -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive PriceCause where
  | artwork | patent | knowHow | serviceTimeOrQuantity | other
  deriving Repr, DecidableEq, Inhabited

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Finding where
  | established | review | notEstablished
  deriving Repr, DecidableEq, Inhabited

/-- GPL 30(四)+GPR 26 第二句。列举原因直接成立；条文用“等”，列举外原因
    转人工审查，不自动否定。不能计算本身是外部事实。 -/
@[legal_model] def totalPriceGround (cannotCompute : Bool) : PriceCause → Finding
  | .other => if cannotCompute then .review else .notEstablished
  | _ => if cannotCompute then .established else .notEstablished

theorem totalPrice_established (c : Bool) (p : PriceCause) :
    totalPriceGround c p = .established ↔ c = true ∧ p ≠ .other := by
  cases c <;> cases p <;> simp [totalPriceGround]

/-- 仅有“能算出总价”而无列举原因，不成立。 -/
theorem computable_total_fails (p : PriceCause) :
    totalPriceGround false p = .notEstablished := by
  cases p <;> rfl

/-- GPL 31 单一来源三种情形；第(一)项按 GPR 27 细化，第(三)项是累计 10% 上限。 -/
theorem single_three_cases (g : Grounds) :
    g.single = true ↔
      (g.onlyOne = true ∧ (g.irreplaceableTechnology = true ∨
        (g.demand.publicService = true ∧ g.specialPublicService = true))) ∨
      (g.urgent = true ∧ g.unforeseeable = true ∧ g.othersUnavailable = true) ∨
      ((g.consistency = true ∨ g.serviceFit = true) ∧ g.originalSupplierRequired = true ∧
        0 < g.increment ∧ g.increment ≤ g.original / 10 - g.previous) := by
  rw [← topUp_capacity]
  simp [Grounds.single, Grounds.uniqueSource, and_assoc, or_assoc]

/-- GPR 27：只有一家供应商这一事实本身不够，还须是“不可替代的专利、专有
    技术”或“公共服务项目的特殊要求”导致。 -/
theorem onlyOne_needs_cause (g : Grounds) (h1 : g.irreplaceableTechnology = false)
    (h2 : g.specialPublicService = false) : g.uniqueSource = false := by
  simp [Grounds.uniqueSource, h1, h2]

/-- GPR 27 后半：特殊要求必须出自公共服务项目。 -/
theorem special_requirement_public_only (g : Grounds) (h1 : g.irreplaceableTechnology = false)
    (h2 : g.demand.publicService = false) : g.uniqueSource = false := by
  simp [Grounds.uniqueSource, h1, h2]

/-- GPL 32：询价只对货物开放，且三个条件同时具备。 -/
theorem inquiry_not_services_works (g : Grounds) :
    ordinaryGround .services g .inquiry = false ∧ ordinaryGround .works g .inquiry = false := by
  simp [ordinaryGround]

/-- 方式之间没有排他关系：同一组事实可同时满足第29至32条全部情形。
    三部核心规范没有在非招标方式之间排先后，选择交给采购人（达标时交给审批）。 -/
@[legal_model] def overlapWitness : Grounds :=
  { (default : Grounds) with
    specialLimited := true, noBids := true, onlyOne := true,
    irreplaceableTechnology := true, uniform := true, ampleStock := true,
    stablePrice := true, researchLimitedCompetition := true }

theorem grounds_overlap : ∀ m, ordinaryGround .goods overlapWitness m = true := by
  intro m
  cases m <;> rfl

theorem overlap_all_available : available .goods overlapWitness = allMethods := rfl

/-- GPR 23 列举的事由：第29至32条任一情形（不区分拟用方式）。 -/
@[legal_model] def statutoryCircumstance (s : Subject) (g : Grounds) : Bool :=
  ordinaryGround s g .invitation || ordinaryGround s g .negotiation ||
  ordinaryGround s g .sole || ordinaryGround s g .inquiry

/-- GPR 23 本身：达到公开招标数额标准的货物服务，有第29至32条情形或“需要执行
    政府采购政策等特殊情况”(policySpecial，外部认定)，经设区的市级以上财政
    部门批准，可以采用公开招标以外的方式。只核事由与批准；标的、数额、主管预算
    单位同意见 `aboveThresholdRoute`。 -/
@[legal_model] def gpr23Permits (s : Subject) (g : Grounds) (policySpecial : Bool) (a : Approval)
    (m : Method) : Bool :=
  m == .publicTender ||
    ((statutoryCircumstance s g || policySpecial) && a.office.competent && a.priorFinanceApproval)

/-- 达到公开招标数额标准后改用其他方式的判定，审批口径与 `ordinaryRoute` 的
    `approvalGate` 一致：标的须是货物或服务（GPR 23；工程见 `worksAllowed`）；预算
    `budget` 须达到数额标准 `threshold`（未达标不走本路径，返回 false）；拟用方式本身
    要有对应条文的情形（GPL 29-32“可以依照本法采用某方式”）；再叠加 GPR 23 的事由与
    批准；非招标方式还须申请前经主管预算单位同意（财政部令第74号，按 `Approval.prior`）。
    不核适用范围与是否与工程有关（由 `Scope.covered`、`regime` 核），关系见
    `above_threshold_agrees`。 -/
@[legal_model] def aboveThresholdRoute (s : Subject) (budget threshold : Nat) (g : Grounds)
    (policySpecial : Bool) (a : Approval) (m : Method) : Bool :=
  s != .works && decide (threshold ≤ budget) && ordinaryGround s g m &&
    gpr23Permits s g policySpecial a m && (m == .publicTender || a.prior m.nonTender) &&
    -- 74号令第28条：仅以招标失败为由转谈判时须另交三项材料（与 `ordinaryRoute` 一致）
    (!(m == .negotiation && g.failedTender && !g.otherNegotiation) || g.failedTenderSupport)

theorem aboveThreshold_needs_both (s : Subject) (b t : Nat) (g : Grounds) (p : Bool)
    (a : Approval) (m : Method) (hm : m ≠ .publicTender)
    (ok : aboveThresholdRoute s b t g p a m = true) :
    ordinaryGround s g m = true ∧ a.office.competent = true ∧ a.priorFinanceApproval = true := by
  simp [aboveThresholdRoute, gpr23Permits, hm] at ok
  exact ⟨by simp_all, by simp_all, by simp_all⟩

/-- 三道闸（反向检验，修复前都会放行）：工程不走本路径；未达数额标准不走本路径；
    非招标方式没有主管预算单位事先同意不成立。 -/
theorem above_threshold_gates (b t : Nat) (g : Grounds) (p : Bool) (a : Approval)
    (m : Method) (s : Subject) :
    aboveThresholdRoute .works b t g p a m = false ∧
      (b < t → aboveThresholdRoute s b t g p a m = false) ∧
      (m.nonTender = true → a.budgetUnitConsentBeforeApplication = false →
        aboveThresholdRoute s b t g p a m = false) := by
  refine ⟨by simp [aboveThresholdRoute], fun h => ?_, fun hn hc => ?_⟩
  · simp [aboveThresholdRoute, Nat.not_le.mpr h]
  · have hp : m ≠ .publicTender := by
      intro e; simp [e, Method.nonTender] at hn
    simp [aboveThresholdRoute, Approval.prior, hn, hc, hp]

/-- 与 `ordinaryRoute` 的关系：适用范围内、与工程无关、达到数额标准时，本函数成立
    推出 `ordinaryRoute` 成立；除竞争性磋商外两者结论相同（不论 policySpecial）。 -/
theorem above_threshold_agrees (sc : Scope) (k : Construction) (g : Grounds) (t : Nat)
    (p : Bool) (a : Approval) (m : Method) (hs : sc.covered = true) (hk : k.linked = false)
    (hb : t ≤ sc.funding.amount) :
    (aboveThresholdRoute k.subject sc.funding.amount t g p a m = true →
        ordinaryRoute sc k g t a m = true) ∧
      (m ≠ .consultation →
        aboveThresholdRoute k.subject sc.funding.amount t g p a m = ordinaryRoute sc k g t a m) := by
  have hw : k.subject ≠ .works := by
    intro e
    simp [Construction.linked, e] at hk
  constructor
  · intro h
    cases m <;>
      simp_all [aboveThresholdRoute, ordinaryRoute, approvalGate, approvalDue, gpr23Permits,
        Approval.prior, Method.nonTender]
  · intro hm
    cases m <;>
      simp [aboveThresholdRoute, ordinaryRoute, approvalGate, approvalDue, gpr23Permits,
        Approval.prior, Method.nonTender, statutoryCircumstance, ordinaryGround, hs, hk, hw, hb,
        Grounds.failedTenderSupport]
        at hm ⊢ <;> grind

/-- 张力三：竞争性磋商的“政府购买服务”情形（财库〔2014〕214号）不在 GPL 29-32 之内。
    服务项目只有这一情形、又不主张“执行政府采购政策等特殊情况”时，GPR 23 不放行，
    而 `ordinaryRoute` 只核审批就放行（达标与否两边结论都如此）。 -/
theorem consultation_gpr23_gap (sc : Scope) (k : Construction) (g : Grounds) (t : Nat)
    (a : Approval) (hs : sc.covered = true) (hk : k.linked = false)
    (sv : k.subject = .services) (gp : g.governmentServicePurchase = true)
    (none29 : statutoryCircumstance .services g = false) (ha : a.prior true = true) :
    ordinaryRoute sc k g t a .consultation = true ∧
      aboveThresholdRoute k.subject sc.funding.amount t g false a .consultation = false := by
  constructor
  · have nt : Method.consultation.nonTender = true := rfl
    simp [ordinaryRoute, hs, hk, ordinaryGround, Grounds.consult, sv, gp, approvalGate, nt, ha]
  · simp [aboveThresholdRoute, gpr23Permits, sv, none29]

/-- 律师清单第6条的两种读法：财库〔2014〕214号第3条第(一)项"政府购买服务项目"是否属于
    GPR 23"需要执行政府采购政策等特殊情况"。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive ServicePurchaseReading where
  /-- 属于（214号第4条"依法向……财政部门申请批准"即按 GPR 23 批准）。 -/
  | specialCase
  /-- 不自动属于，只看第29至32条情形和外部认定的 `policySpecial`。 -/
  | listedOnly
  deriving DecidableEq, Repr

-- 建议口径（律师清单第6条，待律师确认）：达到数额标准的政府购买服务项目经设区的市级以上财政部门批准后可以用竞争性磋商，批准依据是 GPR 23"执行政府采购政策等特殊情况"；另一读法：`reading := .listedOnly`
/-- `aboveThresholdRoute` 的默认口径版：服务项目以政府购买服务为由拟用竞争性磋商时，
    按 `reading` 决定是否计为 GPR 23 的特殊情况；其余与 `aboveThresholdRoute` 相同。 -/
@[legal_model] def aboveThresholdRouteDefault (s : Subject) (budget threshold : Nat) (g : Grounds)
    (policySpecial : Bool) (a : Approval) (m : Method)
    (reading : ServicePurchaseReading := .specialCase) : Bool :=
  aboveThresholdRoute s budget threshold g
    (policySpecial || (reading == .specialCase && s == .services && m == .consultation &&
      g.governmentServicePurchase)) a m

/-- 张力一：GPR 23 的事由不对应具体方式。具备邀请招标情形，就满足 GPR 23
    的事由，但不因此取得询价资格。 -/
theorem circumstance_not_method_specific :
    statutoryCircumstance .goods { (default : Grounds) with specialLimited := true } = true ∧
    ordinaryGround .goods { (default : Grounds) with specialLimited := true } .inquiry = false := by
  decide

/-- 张力二：仅以“执行政府采购政策等特殊情况”获批时，GPR 23 放行任何方式，
    但第29至32条没有一种方式的情形成立。两种读法必取其一：政策事由要么对
    逐方式条件冗余，要么越过了法律对每种方式“符合下列情形之一”的要求。 -/
theorem policy_case_has_no_method_ground (s : Subject) (a : Approval)
    (hc : a.office.competent = true) (hp : a.priorFinanceApproval = true) (m : Method) :
    gpr23Permits s default true a m = true ∧
      (m ≠ .publicTender → ordinaryGround s default m = false) := by
  refine ⟨by simp [gpr23Permits, hc, hp], fun hm => ?_⟩
  rw [empty_grounds]
  simp [hm]

/-- GPL 28 禁止化整为零“或者以其他任何方式”规避；GPR 28 只给出一种推定形态。 -/
@[legal_model] def evasion (deemedSplit otherEvasion : Bool) : Bool := deemedSplit || otherEvasion

theorem deemed_split_is_evasion (k : LedgerKey) (t : Nat) (adj ok : Bool)
    (xs : List Purchase) (o : Bool) (h : annualFlag k t adj ok xs = true) :
    evasion (annualFlag k t adj ok xs) o = true := by
  simp [evasion, h]

/-- GPR 28 只看同一财政年度、同一预算项目：跨年拆开的两笔不会被推定，
    但仍可凭其他证据认定为 GPL 28 的规避。推定是充分条件，不是必要条件。 -/
@[legal_model] def crossYear : List Purchase :=
  [⟨1, 2025, 7, 3, 3, .goods, .inquiry, 60⟩, ⟨1, 2026, 7, 3, 3, .goods, .inquiry, 60⟩]

theorem cross_year_escapes_presumption :
    annualFlag ⟨1, 2026, 7, 3, false⟩ 100 false false crossYear = false ∧
    evasion (annualFlag ⟨1, 2026, 7, 3, false⟩ 100 false false crossYear) true = true := by
  decide

/-- GPR 28 两项例外分别足以阻断推定。 -/
theorem split_exceptions (t : Nat) (xs : List Nat) (a b : Bool) (h : a = true ∨ b = true) :
    splitFlag t a b xs = false := by
  rcases h with h|h <;> simp [splitFlag, h]

/-- 衔接处：每次添购都符合 GPL 31(三) 的10%上限、单次又低于公开招标数额标准
    （GPL 27 不要求审批），两次合计却超过标准，被 GPR 28 推定为化整为零，
    除非取得批准或调整预算。添购须当作同一品目的非招标采购记入台账。 -/
theorem topUp_meets_split (n o : Nat) (hn : 0 < n) (ho : 20 * (n + 1) ≤ o) :
    topUp o 0 (n+1) true false true = true ∧
    topUp o (n+1) (n+1) true false true = true ∧
    approvalDue .goods (n+1) (2*n+1) .sole = false ∧
    splitFlag (2*n+1) false false [n+1, n+1] = true := by
  simp [topUp, approvalDue, splitFlag] <;> grind

/-- GPL 30/31 两项事由的边界：采购人造成的紧急，谈判第(三)项不成立，
    单一来源第(二)项仍要求“不可预见”且不能从其他供应商处采购。 -/
theorem delay_blocks_both (g : Grounds) (hu : g.unforeseeable = false) (hd : g.buyerDelay = true)
    (o : g.noBids = false ∧ g.noQualifiedObject = false ∧ g.retenderFailed = false ∧
      g.demand.uncertain = false ∧ g.totalIndeterminate = false)
    (s : g.uniqueSource = false)
    (t : topUp g.original g.previous g.increment g.consistency g.serviceFit
      g.originalSupplierRequired = false) :
    g.negotiation = false ∧ g.single = false := by
  obtain ⟨a, b, c, d, e⟩ := o
  simp [Grounds.negotiation, Grounds.single, a, b, c, d, e, hu, hd, s, t]

/-- GPR 25 + GPL 4 + GPR 7：工程的方式清单。依法必须招标的只能招标（适用招标投标法）；
    可以不招标的，或者自愿招标，或者走竞争性谈判、单一来源。只看条例第25条的方式清单，
    不核各方式的适用情形：谈判还须符合财政部令第74号第27条第1款的情形，见 `worksRoute`；
    财库〔2014〕214号的磋商见 worksBasis 与 `works_consultation_conflict`。 -/
@[legal_model] def worksAllowed (mandatoryTender : Bool) (m : Method) : Bool :=
  match m with
  | .publicTender | .invitation => true
  | .negotiation | .sole => !mandatoryTender
  | _ => false

/-- 三部核心规范内的字面情况：GPR 25 把不招标的工程指向竞争性谈判或单一来源，而 GPL 30、31
    的情形只写给货物或服务。这只说明三部核心规范本身没给工程写情形，不是空档：
    谈判的情形由财政部令第74号第27条第1款补上（"符合下列情形之一的采购项目"，不限货物、服务；
    第3条(四)把不须招标的政府采购工程列入谈判、单一来源的适用范围），见 `worksRoute`。
    单一来源对工程仍无成文情形（74号令只在第38条引法第31条第1项，且限货物、服务）。 -/
theorem works_ground_gap (m : Method) (h : worksAllowed false m = true)
    (nt : m.nonTender = true) : m.coreDomain .works = false := by
  cases m <;> simp_all [worksAllowed, Method.nonTender, Method.coreDomain]

/-- 工程走单一来源时情形怎么核（律师清单第109条）。三部核心规范和74号令都没给工程写单一来源的情形。
    `pending` = 交人工核（none）；`noGround` = 条例第25条直接开放、不另核情形；
    `gpl31Analogy` = 条例第25条"依照政府采购法……规定的单一来源采购方式"读作连同法第31条情形一并适用。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive WorksSoleReading where
  | pending | noGround | gpl31Analogy
  deriving DecidableEq, Repr

/-- 实施条例施行日（2015-03-01，条例第79条）。此前条例第25条不适用。 -/
@[legal_model] def gprStart : Nat := 20150301

/-- 政府采购工程（依法不须招标的由 `mandatoryTender = false` 表示）在 `date`（yyyymmdd）能否用方式 `m`。
    * 条例第25条：不须招标的工程用竞争性谈判或单一来源；须招标的只能招标（适用招标投标法）。
    * 财政部令第74号（2014-02-01施行，原文 https://www.gov.cn/zhengce/2013-12/19/content_5717210.htm ，
      2026-12-13 取得）第3条(四)"按照招标投标法及其实施条例必须进行招标的工程建设项目以外的政府采购
      工程"可以用谈判、单一来源；第27条第1款"符合下列情形之一的采购项目，可以采用竞争性谈判方式采购"
      四项情形与法第30条相同，第1款不限货物、服务（只有第2款写"货物、服务"）——工程用谈判也要核
      `Grounds.negotiation`。第28条的三份材料挂在第4条的审批上，第4条只管货物、服务，工程不适用。
    * 单一来源：无成文情形，按 `sole` 读法；默认交人工核。
    * 磋商：财库〔2014〕214号第3条(五)允许，但条例第25条"应当依照……竞争性谈判或者单一来源"，
      条例（行政法规、2015-03-01）上位且在后，默认不允许（`works_consultation_conflict`）。
    条例施行前（date < 20150301）返回 none（74号令时段的工程分流未建模）。 -/
@[legal_model] def worksRoute (date : Nat) (mandatoryTender : Bool) (g : Grounds) (m : Method)
    (sole : WorksSoleReading := .pending) : Option Bool :=
  if date < gprStart then none
  else match m with
    | .publicTender | .invitation => some true
    | .negotiation => some (!mandatoryTender && g.negotiation)
    | .sole =>
      if mandatoryTender then some false
      else match sole with
        | .pending => none
        | .noGround => some true
        | .gpl31Analogy => some g.single
    | _ => some false

/-- 74号令第27条接上后：不须招标的工程，谈判可用当且仅当法第30条（74号令第27条第1款）情形之一成立。 -/
theorem works_negotiation_iff (d : Nat) (hd : gprStart ≤ d) (g : Grounds) (r : WorksSoleReading) :
    worksRoute d false g .negotiation r = some true ↔ g.negotiation = true := by
  have : ¬ d < gprStart := Nat.not_lt.mpr hd
  simp [worksRoute, this]

/-- 修复前 `worksAllowed false .negotiation` 不看情形一律放行；现在 `worksRoute` 只在情形成立时放行，
    凡它放行的，旧判定也放行（只收紧、不放宽）。 -/
theorem works_route_refines (d : Nat) (b : Bool) (g : Grounds) (m : Method) (r : WorksSoleReading)
    (h : worksRoute d b g m r = some true) : worksAllowed b m = true := by
  unfold worksRoute at h
  split at h
  · simp at h
  · cases m <;> cases b <;> cases r <;> simp_all [worksAllowed]

/-- 复核报告反例：2026年中央单位300万元修缮工程（不须招标），没有招标失败、不是技术复杂或性质特殊、
    不紧急、总价能算出。旧判定 `worksAllowed false .negotiation = true`；按74号令第27条判不能谈判。 -/
theorem works_negotiation_needs_ground :
    let g : Grounds := default
    worksAllowed false .negotiation = true ∧ g.negotiation = false ∧
    worksRoute 20260601 false g .negotiation = some false ∧
    worksRoute 20260601 false { g with noBids := true } .negotiation = some true := by
  decide

/-- 单一来源三种读法：默认交人工核；不另核情形则放行；类推法第31条则要情形。须招标的一律不行。 -/
theorem works_sole_readings (d : Nat) (hd : gprStart ≤ d) (g : Grounds) :
    worksRoute d false g .sole = none ∧ worksRoute d false g .sole .noGround = some true ∧
    worksRoute d false g .sole .gpl31Analogy = some g.single ∧
    worksRoute d true g .sole = some false := by
  have : ¬ d < gprStart := Nat.not_lt.mpr hd
  simp [worksRoute, this]

/-- 条例施行前不判。 -/
theorem works_before_gpr (d : Nat) (h : d < gprStart) (b : Bool) (g : Grounds) (m : Method)
    (r : WorksSoleReading) : worksRoute d b g m r = none := by
  simp [worksRoute, h]

/-- 条文冲突（复核报告 r1 第1节）：财库〔2014〕214号第3条(五)"按照招标投标法及其实施条例必须进行招标的
    工程建设项目以外的工程建设项目"可以用竞争性磋商（原文 http://www.ccgp.gov.cn/zcfg/mof/201501/t20150121_4942852.htm ，
    2026-12-13 取得；第38条自发布之日起施行，2014-12-31）；条例第25条"政府采购工程依法不进行招标的，
    应当依照……竞争性谈判或者单一来源采购方式采购"。同一工程，214号给磋商一个来源（`worksBasis` 为
    `consultationMeasure`），条例第25条把方式限定为两种（`worksRoute` 判不可）。条例是行政法规、
    2015-03-01 施行，上位且在后。 -/
theorem works_consultation_conflict (d : Nat) (hd : gprStart ≤ d) (g : Grounds)
    (r : WorksSoleReading) :
    worksBasis false .consultation = .consultationMeasure ∧
    worksRoute d false g .consultation r = some false := by
  have : ¬ d < gprStart := Nat.not_lt.mpr hd
  simp [worksBasis, worksRoute, this]

theorem mandatory_works_tender_only (m : Method) :
    worksAllowed true m = true ↔ m = .publicTender ∨ m = .invitation := by
  cases m <;> simp [worksAllowed]

/-- 询价、磋商在三部核心规范下不能用于工程。 -/
theorem works_no_inquiry (b : Bool) : worksAllowed b .inquiry = false := rfl

/-- GPL 27 + GPR 78：审批机关。省直管县只有在“根据需要”且报省级政府批准时
    才取得设区的市级的批准权；其他机关一律不足。 -/
theorem approval_office_iff (o : Authority) :
    o.competent = true ↔ (o matches .cityOrHigher) ∨
      ∃ d n p, o = .county d n p ∧ d = true ∧ n = true ∧ p = true := by
  cases o with
  | cityOrHigher => simp [Authority.competent]
  | county d n p => simp [Authority.competent, and_assoc]
  | other => simp [Authority.competent]

end RuleGauge.Route

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Route.Methods

@[legal_model] def ruleGPL026 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 26, "条文"⟩,
      "政府采购采用以下方式：（一）公开招标；（二）邀请招标；（三）竞争性谈判；（四）单一来源采购；（五）询价；（六）国务院政府采购监督管理部门认定的其他采购方式。公开招标应作为政府采购的主要采购方式。"⟩
    methods := [.literal, .systematic]
    conclusion := "五种法定方式加认定方式且公开招标为主要方式"
    scopeNote := "仅剩判断：第(六)项方式是否经国务院政府采购监督管理部门认定（事实认定）、公开招标是否为“主要”方式（无数值）；框架协议见Framework"
    supporting := [
      ⟨⟨⟨.pending "procurement-co" "政府采购竞争性磋商采购方式管理暂行办法", "2014-12-31", 3, "条文"⟩,
      "符合下列情形的项目，可以采用竞争性磋商方式开展采购：（一）政府购买服务项目；（二）技术复杂或者性质特殊，不能确定详细规格或者具体要求的；（三）因艺术品采购、专利、专有技术或者服务的时间、数量事先不能确定等原因不能事先计算出价格总额的；（四）市场竞争不充分的科研项目，以及需要扶持的科技成果转化项目；（五）按照招标投标法及其实施条例必须进行招标的工程建设项目以外的工程建设项目。"⟩, .companionNorm, "政府采购竞争性磋商采购方式管理暂行办法"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 29, "条文"⟩,
      "符合下列情形之一的货物或者服务，可以依照本法采用邀请招标方式采购：（一）具有特殊性，只能从有限范围的供应商处采购的；（二）采用公开招标方式的费用占政府采购项目总价值的比例过大的。"⟩, .relatedProvision, "邀请招标两种情形"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 30, "条文"⟩,
      "符合下列情形之一的货物或者服务，可以依照本法采用竞争性谈判方式采购：（一）招标后没有供应商投标或者没有合格标的或者重新招标未能成立的；（二）技术复杂或者性质特殊，不能确定详细规格或者具体要求的；（三）采用招标所需时间不能满足用户紧急需要的；（四）不能事先计算出价格总额的。"⟩, .relatedProvision, "竞争性谈判四种情形"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 31, "条文"⟩,
      "符合下列情形之一的货物或者服务，可以依照本法采用单一来源方式采购：（一）只能从唯一供应商处采购的；（二）发生了不可预见的紧急情况不能从其他供应商处采购的；（三）必须保证原有采购项目一致性或者服务配套的要求，需要继续从原供应商处添购，且添购资金总额不超过原合同采购金额百分之十的。"⟩, .relatedProvision, "单一来源三种情形与添购累计10%"⟩] }
  (
    @RuleGauge.Route.Method.listed,
    @RuleGauge.Route.allMethods,
    @RuleGauge.Route.available,
    @RuleGauge.Route.overlapWitness)

@[legal_model] def ruleGPL029 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 29, "条文"⟩,
      "符合下列情形之一的货物或者服务，可以依照本法采用邀请招标方式采购：（一）具有特殊性，只能从有限范围的供应商处采购的；（二）采用公开招标方式的费用占政府采购项目总价值的比例过大的。"⟩
    methods := [.literal, .systematic]
    conclusion := "邀请招标两种情形"
    scopeNote := "特殊性与费用比例过大为外部认定；ordinaryGround 本身不看标的，对象限定由 Method.coreDomain（available）和 ordinaryRoute 挡住 linked 项目实现"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 30, "条文"⟩,
      "符合下列情形之一的货物或者服务，可以依照本法采用竞争性谈判方式采购：（一）招标后没有供应商投标或者没有合格标的或者重新招标未能成立的；（二）技术复杂或者性质特殊，不能确定详细规格或者具体要求的；（三）采用招标所需时间不能满足用户紧急需要的；（四）不能事先计算出价格总额的。"⟩, .relatedProvision, "竞争性谈判四种情形"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 31, "条文"⟩,
      "符合下列情形之一的货物或者服务，可以依照本法采用单一来源方式采购：（一）只能从唯一供应商处采购的；（二）发生了不可预见的紧急情况不能从其他供应商处采购的；（三）必须保证原有采购项目一致性或者服务配套的要求，需要继续从原供应商处添购，且添购资金总额不超过原合同采购金额百分之十的。"⟩, .relatedProvision, "单一来源三种情形与添购累计10%"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 25, "条文"⟩,
      "政府采购工程依法不进行招标的，应当依照政府采购法和本条例规定的竞争性谈判或者单一来源采购方式采购。"⟩, .companionNorm, "依法不招标的工程只走竞争性谈判或单一来源，谈判须有财政部令第74号第27条第1款情形（74号令第3条(四)，2014-02-01施行，原文 https://www.gov.cn/zhengce/2013-12/19/content_5717210.htm ）；条例2015-03-01施行前不判；“依法必须招标”按招标投标法第3条、发改委16号令第2–5条（2018-06-01起）与843号文、770号文，此前按国家计委3号令；免招按招标投标法第66条、条例第9条"⟩] }
  @RuleGauge.Route.Method.coreDomain

@[legal_model] def ruleGPR026 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 26, "条文"⟩,
      "政府采购法第三十条第三项规定的情形，应当是采购人不可预见的或者非因采购人拖延导致的；第四项规定的情形，是指因采购艺术品或者因专利、专有技术或者因服务的时间、数量事先不能确定等导致不能事先计算出价格总额。"⟩
    methods := [.literal, .systematic]
    conclusion := "紧急须不可预见或非采购人拖延、价格总额不能计算的原因"
    scopeNote := "仅剩判断：是否不可预见、是否因采购人拖延、价格总额能否事先计算（事实认定）、列举外原因是否属“等”（totalPriceGround返回待人工，negotiationFinding传为none）" }
  @RuleGauge.Route.totalPriceGround

@[legal_model] def ruleGPR023 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 23, "条文"⟩,
      "采购人采购公开招标数额标准以上的货物或者服务，符合政府采购法第二十九条、第三十条、第三十一条、第三十二条规定情形或者有需要执行政府采购政策等特殊情况的，经设区的市级以上人民政府财政部门批准，可以依法采用公开招标以外的采购方式。"⟩
    methods := [.literal, .systematic]
    conclusion := "达标货物服务改用非公开招标的事由与市级以上财政审批；aboveThresholdRoute 另核标的、达标与主管预算单位同意（74号令），与 ordinaryRoute 的关系见定理"
    scopeNote := "“执行政府采购政策等特殊情况”外部认定；与第29-32条的关系有两种读法见定理；竞争性磋商的政府购买服务情形不在第29-32条内，ordinaryRoute 放行而本条不放行（consultation_gpr23_gap）；aboveThresholdRouteDefault 默认把政府购买服务计为特殊情况（律师清单第6条建议口径）" }
  (
    @RuleGauge.Route.statutoryCircumstance,
    @RuleGauge.Route.gpr23Permits,
    @RuleGauge.Route.aboveThresholdRoute,
    @RuleGauge.Route.aboveThresholdRouteDefault)

@[legal_model] def ruleGPL028 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 28, "条文"⟩,
      "采购人不得将应当以公开招标方式采购的货物或者服务化整为零或者以其他任何方式规避公开招标采购。"⟩
    methods := [.literal, .systematic]
    conclusion := "化整为零推定与其他规避方式"
    scopeNote := "仅剩判断：以化整为零以外的其他任何方式规避公开招标（事实认定）；化整为零推定见annualFlag" }
  (
    @RuleGauge.Route.evasion,
    @RuleGauge.Route.crossYear)

@[legal_model] def ruleGPR025 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 25, "条文"⟩,
      "政府采购工程依法不进行招标的，应当依照政府采购法和本条例规定的竞争性谈判或者单一来源采购方式采购。"⟩
    methods := [.literal, .systematic]
    conclusion := "依法不招标的工程只走竞争性谈判或单一来源，谈判须有财政部令第74号第27条第1款情形（74号令第3条(四)，2014-02-01施行，原文 https://www.gov.cn/zhengce/2013-12/19/content_5717210.htm ）；条例2015-03-01施行前不判；“依法必须招标”按招标投标法第3条、发改委16号令第2–5条（2018-06-01起）与843号文、770号文，此前按国家计委3号令；免招按招标投标法第66条、条例第9条"
    scopeNote := "仅剩判断：项目是否属843号文第二条五类（列举外不得强制，770号一(三)）、3号令时段第2–6条其他范围、哪些单项“可以合并进行”（同类、行业惯例）、国有资金不足50%时是否“占主导地位”（表决权、实际支配）、招标投标法第66条与条例第9条免招情形是否成立、未列举服务及3号令时段省级扩大范围是否另有依据；工程用谈判的情形由74号令第27条第1款补上（不限货物、服务，worksRoute、central_works_band）；工程用单一来源仍无成文情形，默认交人工核（WorksSoleReading 三读）；冲突：财库〔2014〕214号第3条(五)允许不须招标的工程用磋商，与条例第25条“应当依照……竞争性谈判或者单一来源”相抵，按条例判不可（works_consultation_conflict，214号原文 http://www.ccgp.gov.cn/zcfg/mof/201501/t20150121_4942852.htm ）；原文：招标投标法 http://www.npc.gov.cn/zgrdw/npc/xinwen/2018-01/04/content_2036284.htm （2026-06修订草案初审未通过）、条例第9条 http://xzfg.moj.gov.cn/front/law/detail?LawID=339 、16号令 https://www.gov.cn/zhengce/2021-11/30/content_5713255.htm 、843号文 https://zfxxgk.ndrc.gov.cn/upload/images/202210/202210910421726.pdf 、770号文 https://www.gov.cn/zhengce/zhengceku/2020-11/03/content_5556882.htm 、3号令 https://www.gov.cn/gongbao/content/2000/content_60519.htm 、国函〔2018〕56号 https://www.gov.cn/zhengce/zhengceku/2018-03/21/content_5276157.htm" }
  (
    @RuleGauge.Route.worksAllowed,
    @RuleGauge.Route.gprStart,
    @RuleGauge.Route.worksRoute)

end RuleGauge.Sources.Route.Methods

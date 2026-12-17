-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import Std

/- Domain decisions for one project or one independently purchasable component.
   Amounts use one common exact unit. Currency conversion and the legally
   operative local catalogue are determined before these functions run. -/
namespace RuleGauge.Route

@[legal_model, legal_non_action] inductive Buyer where
  | authority | institution | association | other
  deriving DecidableEq, Repr, Inhabited

@[legal_model, legal_non_action] inductive Subject where
  | goods | services | works
  deriving DecidableEq, Repr, Inhabited

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Catalogue where
  | outside | general | departmental
  deriving DecidableEq, Repr, Inhabited

@[legal_model] structure Funding where
  budget : Nat
  debtRepaidByBudget : Nat
  nonFiscal : Nat
  separable : Bool
  deriving Repr, Inhabited

@[legal_model] def Funding.fiscal (f : Funding) : Nat := f.budget + f.debtRepaidByBudget

/-- GPL 2, GPR 2. Do not drag privately funded components into the threshold
    when independently separable. Zero signals no fiscal source. -/
@[legal_model] def Funding.amount (f : Funding) : Nat :=
  if f.fiscal = 0 then 0
  else if f.separable then f.fiscal else f.fiscal + f.nonFiscal

theorem fiscal_amount_pos (f : Funding) :
    0 < f.amount ↔ 0 < f.budget ∨ 0 < f.debtRepaidByBudget := by
  unfold Funding.amount Funding.fiscal
  grind

theorem funding_bounds (f : Funding) :
    f.fiscal ≤ f.amount ∧ f.amount ≤ f.fiscal + f.nonFiscal := by
  unfold Funding.amount
  grind

theorem inseparable_monotone (f : Funding) :
    ({f with separable := true}).amount ≤ ({f with separable := false}).amount := by
  simp only [Funding.amount, Funding.fiscal]
  grind

@[legal_model] structure Construction where
  subject : Subject
  equipmentOrMaterial : Bool
  inseparable : Bool
  essential : Bool
  neededToCompleteConstruction : Bool
  deriving Repr, Inhabited

@[legal_model] def Construction.linked (k : Construction) : Bool :=
  match k.subject with
  | .works => true
  | .goods => k.equipmentOrMaterial && k.inseparable && k.essential
  | .services => k.neededToCompleteConstruction

@[legal_model] structure Scope where
  domesticActivity : Bool
  buyer : Buyer
  paidContract : Bool
  funding : Funding
  catalogue : Catalogue
  limit : Nat
  emergency : Bool
  causedByForceMajeure : Bool
  nationalSecurityOrSecret : Bool
  military : Bool
  deriving Repr, Inhabited

@[legal_model] def Scope.excluded (s : Scope) : Bool :=
  (s.emergency && s.causedByForceMajeure) || s.nationalSecurityOrSecret

@[legal_model] def Scope.covered (s : Scope) : Bool :=
  s.domesticActivity && s.buyer != .other && s.paidContract &&
  0 < s.funding.amount && (s.catalogue != .outside || s.limit ≤ s.funding.amount) &&
  !s.excluded && !s.military

theorem coverage_iff (s : Scope) :
    s.covered = true ↔
    s.domesticActivity = true ∧ s.buyer ≠ .other ∧ s.paidContract = true ∧
    (0 < s.funding.budget ∨ 0 < s.funding.debtRepaidByBudget) ∧
    (s.catalogue ≠ .outside ∨ s.limit ≤ s.funding.amount) ∧
    (s.emergency = false ∨ s.causedByForceMajeure = false) ∧
    s.nationalSecurityOrSecret = false ∧ s.military = false := by
  simp [Scope.covered, Scope.excluded, fiscal_amount_pos, and_assoc]
  <;> grind

theorem catalogue_independent_limit (s : Scope) (h : s.catalogue ≠ .outside) (n : Nat) :
    ({s with limit := n}).covered = s.covered := by
  apply Bool.eq_iff_iff.mpr
  simp [coverage_iff, h]

theorem lower_limit_preserves (s : Scope) {n : Nat} (le : n ≤ s.limit)
    (ok : s.covered = true) : ({s with limit := n}).covered = true := by
  rw [coverage_iff] at ok ⊢
  exact ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1,
    ok.2.2.2.2.1.imp_right (Nat.le_trans le), ok.2.2.2.2.2⟩

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Regime where
  | outside | worksTender | purchase
  deriving DecidableEq, Repr, Inhabited

/-- A works tender uses the tender law but remains subject to procurement policy. -/
@[legal_model] def regime (s : Scope) (k : Construction) (tender : Bool) : Regime :=
  if !s.covered then .outside else if k.linked && tender then .worksTender else .purchase

theorem tender_route_iff (s : Scope) (k : Construction) (t : Bool) :
    regime s k t = .worksTender ↔ s.covered = true ∧ k.linked = true ∧ t = true := by
  cases hs : s.covered <;> cases hk : k.linked <;> cases t <;> simp [regime, hs, hk]

theorem ordinary_route_iff (s : Scope) (k : Construction) (t : Bool) :
    regime s k t = .purchase ↔ s.covered = true ∧ (k.linked = false ∨ t = false) := by
  cases hs : s.covered <;> cases hk : k.linked <;> cases t <;> simp [regime, hs, hk]

theorem equipment_without_necessity (s : Scope) (k : Construction)
    (ok : s.covered = true) (kind : k.subject = .goods) (h : k.essential = false) :
    regime s k true = .purchase := by
  rw [ordinary_route_iff]
  simp [ok, Construction.linked, kind, h]

/-- Article 84 permits using a specific loan term, not exemption of the project. -/
@[legal_model] def loanTerm (internationalLoan differentTerms harmsState harmsPublic : Bool) : Bool :=
  internationalLoan && differentTerms && !harmsState && !harmsPublic

@[legal_model] def domesticDuty (obtainable reasonable overseasUse specialLaw : Bool) : Bool :=
  obtainable && reasonable && !overseasUse && !specialLaw

theorem loan_protection (l d s p : Bool) (h : s = true ∨ p = true) :
    loanTerm l d s p = false := by
  rcases h with h|h <;> simp [loanTerm, h]

theorem domestic_exceptions (a b c d : Bool) :
    domesticDuty a b c d = false ↔
      a = false ∨ b = false ∨ c = true ∨ d = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end RuleGauge.Route

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Route.Scope

attribute [legal_auxiliary "排除未列入的主体输入。"] RuleGauge.Route.Buyer.other
@[legal_model] def buyerTerms : CnLaw.LegalModel (List RuleGauge.Route.Buyer) :=
  ⟨{ source := ⟨⟨.registered "cn_05_032", "2014-08-31", 2, "条文"⟩,
      "第二条在中华人民共和国境内进行的政府采购适用本法。本法所称政府采购，是指各级国家机关、事业单位和团体组织，使用财政性资金采购依法制定的集中采购目录以内的或者采购限额标准以上的货物、工程和服务的行为。政府集中采购目录和采购限额标准依照本法规定的权限制定。本法所称采购，是指以合同方式有偿取得货物、工程和服务的行为，包括购买、租赁、委托、雇用等。本法所称货物，是指各种形态和种类的物品，包括原材料、燃料、设备、产品等。本法所称工程，是指建设工程，包括建筑物和构筑物的新建、改建、扩建、装修、拆除、修缮等。本法所称服务，是指除货物和工程以外的其他政府采购对象。"⟩
     methods := [.literal, .systematic]
     conclusion := "采购人主体资格还须与资金及目录等条件一并判断。"
     scopeNote := "GPL-002，仅列举下表所对应的原文术语。" },
   [.authority, .institution, .association]⟩

@[legal_model] def buyerTermsMapping : CnLaw.LegalModel.EnumerationMapping buyerTerms where
  entries := [
    ("国家机关", [.authority]),
    ("事业单位", [.institution]),
    ("团体组织", [.association])]

@[legal_model] def subjectTerms : CnLaw.LegalModel (List RuleGauge.Route.Subject) :=
  ⟨{ source := ⟨⟨.registered "cn_05_032", "2014-08-31", 2, "条文"⟩,
      "第二条在中华人民共和国境内进行的政府采购适用本法。本法所称政府采购，是指各级国家机关、事业单位和团体组织，使用财政性资金采购依法制定的集中采购目录以内的或者采购限额标准以上的货物、工程和服务的行为。政府集中采购目录和采购限额标准依照本法规定的权限制定。本法所称采购，是指以合同方式有偿取得货物、工程和服务的行为，包括购买、租赁、委托、雇用等。本法所称货物，是指各种形态和种类的物品，包括原材料、燃料、设备、产品等。本法所称工程，是指建设工程，包括建筑物和构筑物的新建、改建、扩建、装修、拆除、修缮等。本法所称服务，是指除货物和工程以外的其他政府采购对象。"⟩
     methods := [.literal, .systematic]
     conclusion := "按采购标的区分，混合项目的归类由外部核实。"
     scopeNote := "GPL-002，仅列举下表所对应的原文术语。" },
   [.goods, .works, .services]⟩

@[legal_model] def subjectTermsMapping : CnLaw.LegalModel.EnumerationMapping subjectTerms where
  entries := [
    ("货物", [.goods]),
    ("工程", [.works]),
    ("服务", [.services])]

@[legal_model] def ruleGPR002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 2, "条文"⟩,
      "政府采购法第二条所称财政性资金是指纳入预算管理的资金。以财政性资金作为还款来源的借贷资金，视同财政性资金。国家机关、事业单位和团体组织的采购项目既使用财政性资金又使用非财政性资金的，使用财政性资金采购的部分，适用政府采购法及本条例；财政性资金与非财政性资金无法分割采购的，统一适用政府采购法及本条例。政府采购法第二条所称服务，包括政府自身需要的服务和政府向社会公众提供的公共服务。"⟩
    methods := [.literal, .systematic]
    conclusion := "财政性资金、借贷视同、混合资金可分与不可分、服务含公共服务"
    scopeNote := "是否纳入预算管理与能否分割由外部认定" }
  @RuleGauge.Route.Funding.fiscal

@[legal_model] def ruleGPL002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 2, "条文"⟩,
      "在中华人民共和国境内进行的政府采购适用本法。本法所称政府采购，是指各级国家机关、事业单位和团体组织，使用财政性资金采购依法制定的集中采购目录以内的或者采购限额标准以上的货物、工程和服务的行为。政府集中采购目录和采购限额标准依照本法规定的权限制定。本法所称采购，是指以合同方式有偿取得货物、工程和服务的行为，包括购买、租赁、委托、雇用等。本法所称货物，是指各种形态和种类的物品，包括原材料、燃料、设备、产品等。本法所称工程，是指建设工程，包括建筑物和构筑物的新建、改建、扩建、装修、拆除、修缮等。本法所称服务，是指除货物和工程以外的其他政府采购对象。"⟩
    methods := [.literal, .systematic]
    conclusion := "境内、三类主体、财政性资金、目录以内或限额以上、有偿合同"
    scopeNote := "仅剩判断：标的是否为物品、是否属建设工程（事实认定）、合同是否有偿（事实认定）、列举外取得方式与工程行为（“等”）；目录与限额数额由有权机关公布，外部输入"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 2, "条文"⟩,
      "政府采购法第二条所称财政性资金是指纳入预算管理的资金。以财政性资金作为还款来源的借贷资金，视同财政性资金。国家机关、事业单位和团体组织的采购项目既使用财政性资金又使用非财政性资金的，使用财政性资金采购的部分，适用政府采购法及本条例；财政性资金与非财政性资金无法分割采购的，统一适用政府采购法及本条例。政府采购法第二条所称服务，包括政府自身需要的服务和政府向社会公众提供的公共服务。"⟩, .companionNorm, "财政性资金、借贷视同、混合资金可分与不可分、服务含公共服务"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 85, "条文"⟩,
      "对因严重自然灾害和其他不可抗力事件所实施的紧急采购和涉及国家安全和秘密的采购，不适用本法。"⟩, .relatedProvision, "不可抗力紧急采购及国家安全和秘密采购不适用本法"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 86, "条文"⟩,
      "军事采购法规由中央军事委员会另行制定。"⟩, .relatedProvision, "军事采购不走本法"⟩] }
  (
    @RuleGauge.Route.Funding.amount,
    @RuleGauge.Route.Scope.covered)

@[legal_model] def ruleGPR007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 7, "条文"⟩,
      "政府采购工程以及与工程建设有关的货物、服务，采用招标方式采购的，适用《中华人民共和国招标投标法》及其实施条例；采用其他方式采购的，适用政府采购法及本条例。前款所称工程，是指建设工程，包括建筑物和构筑物的新建、改建、扩建及其相关的装修、拆除、修缮等；所称与工程建设有关的货物，是指构成工程不可分割的组成部分，且为实现工程基本功能所必需的设备、材料等；所称与工程建设有关的服务，是指为完成工程所需的勘察、设计、监理等服务。政府采购工程以及与工程建设有关的货物、服务，应当执行政府采购政策。"⟩
    methods := [.literal, .systematic]
    conclusion := "工程及与工程有关货物服务的法律适用分流"
    scopeNote := "仅剩判断：是否为工程不可分割的组成部分、是否为实现工程基本功能所必需、是否为完成工程所需的服务、装修拆除修缮是否与新建改建扩建相关（事实认定）；与工程有关的货物服务不招标时的方式入口为linkedNonTenderRoute（linked_nontender_no_route所示空档已由它补上）；第2款“前款所称工程”只管第1款招标时是否转招标投标法，不定是否政府采购工程；单独修缮仍是法第2条的工程，只是招标时不转招标投标法（standalone_repair_not_bidding_law_works、worksFor），两者不冲突" }
  @RuleGauge.Route.Construction.linked

@[legal_model] def ruleGPL085 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 85, "条文"⟩,
      "对因严重自然灾害和其他不可抗力事件所实施的紧急采购和涉及国家安全和秘密的采购，不适用本法。"⟩
    methods := [.literal, .systematic]
    conclusion := "不可抗力紧急采购及国家安全和秘密采购不适用本法"
    scopeNote := "严重自然灾害与涉密由外部认定" }
  @RuleGauge.Route.Scope.excluded

@[legal_model] def ruleGPL004 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 4, "条文"⟩,
      "政府采购工程进行招标投标的，适用招标投标法。"⟩
    methods := [.literal, .systematic]
    conclusion := "工程招标适用招标投标法；不适用当且仅当不在适用范围内"
    scopeNote := "是否进行招标由调用方输入"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 7, "条文"⟩,
      "政府采购工程以及与工程建设有关的货物、服务，采用招标方式采购的，适用《中华人民共和国招标投标法》及其实施条例；采用其他方式采购的，适用政府采购法及本条例。前款所称工程，是指建设工程，包括建筑物和构筑物的新建、改建、扩建及其相关的装修、拆除、修缮等；所称与工程建设有关的货物，是指构成工程不可分割的组成部分，且为实现工程基本功能所必需的设备、材料等；所称与工程建设有关的服务，是指为完成工程所需的勘察、设计、监理等服务。政府采购工程以及与工程建设有关的货物、服务，应当执行政府采购政策。"⟩, .companionNorm, "工程及与工程有关货物服务的法律适用分流"⟩] }
  @RuleGauge.Route.regime

@[legal_model] def ruleGPL084 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 84, "条文"⟩,
      "使用国际组织和外国政府贷款进行的政府采购，贷款方、资金提供方与中方达成的协议对采购的具体条件另有规定的，可以适用其规定，但不得损害国家利益和社会公共利益。"⟩
    methods := [.literal, .systematic]
    conclusion := "国际组织和外国政府贷款协议另有条件时可适用且不得损害国家和公共利益"
    scopeNote := "条件差异与损害为外部认定" }
  @RuleGauge.Route.loanTerm

@[legal_model] def ruleGPL010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 10, "条文"⟩,
      "政府采购应当采购本国货物、工程和服务。但有下列情形之一的除外：（一）需要采购的货物、工程或者服务在中国境内无法获取或者无法以合理的商业条件获取的；（二）为在中国境外使用而进行采购的；（三）其他法律、行政法规另有规定的。前款所称本国货物、工程和服务的界定，依照国务院有关规定执行。"⟩
    methods := [.literal, .systematic]
    conclusion := "采购本国货物工程服务及三项例外；第2款界定接国办发〔2025〕34号本国产品标准（Formal/Policy.isDomestic），只及货物"
    scopeNote := "仅剩判断：境内是否无法获取或无法以“合理的商业条件”获取、是否为境外使用、其他法律行政法规是否另有规定、产品是否在境内发生“属性改变”（34号第一部分(一)）；第2款界定：国办发〔2025〕34号（2026-01-01起）https://www.mof.gov.cn/zhengwuxinxi/caizhengxinwen/202509/t20250930_3973725.htm 只界定货物，本国工程、本国服务、工程项目中的货物、九类除外货物及2026年前均无国务院界定（nationalStatus返回none，属规定空档，非未编）；分产品成本比例、关键组件工序尚未出台（34号一，施行起5年内另定，作外部输入）；冲突：34号只给20%价格扣除、非本国产品可以胜出，第10条无例外时要求采购本国货物（preference_vs_mandate），二者只能经例外(一)调和" }
  @RuleGauge.Route.domesticDuty

end RuleGauge.Sources.Route.Scope

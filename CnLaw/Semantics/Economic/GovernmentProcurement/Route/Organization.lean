-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Scope

namespace RuleGauge.Route

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Practice where
  | self | center | department | otherAgent
  deriving Repr, Inhabited, DecidableEq

/-- For catalogue items the unit's self-purchase exception is additional.
    This function concerns organization, not selection of a supplier. -/
@[legal_model] def organized (cat : Catalogue) (unitSpecial provinceApproved : Bool) (p : Practice) : Bool :=
  match cat with
  | .outside => p != .department
  | .general => p == .center || (p == .self && unitSpecial && provinceApproved)
  | .departmental => p == .department || (p == .self && unitSpecial && provinceApproved)

theorem in_catalogue_self_iff {cat : Catalogue} (hc : cat ≠ .outside) (u a : Bool) :
    organized cat u a .self = true ↔ u = true ∧ a = true := by
  cases cat <;> simp_all [organized]

theorem outside_other_agent (u a : Bool) :
    organized .outside u a .otherAgent = true := rfl

theorem catalogue_not_free_choice {cat : Catalogue} (hc : cat ≠ .outside) (u a : Bool) :
    organized cat u a .otherAgent = false := by
  cases cat <;> simp_all [organized]

@[legal_model] def batchDue (cat : Catalogue) (kind : Subject) (suitable urgent small sporadic special : Bool) : Bool :=
  cat != .outside && suitable && !(match kind with
    | .goods => urgent && small && sporadic
    | .services | .works => special)

theorem goods_batch_iff (cat : Catalogue) (s u a r p : Bool) :
    batchDue cat .goods s u a r p = true ↔ cat ≠ .outside ∧ s = true ∧
      (u = false ∨ a = false ∨ r = false) := by
  simp [batchDue]
  grind

@[legal_model] def approvedBudget (allocated proposed : Nat) (approved : Bool) : Bool :=
  approved && proposed ≤ allocated

@[legal_model] def delegated (freeChoice signed scopeDefined powerDefined termDefined rightsDuties
    within reDelegates center : Bool) : Bool :=
  freeChoice && signed && scopeDefined && powerDefined && termDefined && rightsDuties &&
    within && !(center && reDelegates)

theorem center_no_redelegation (f s d p t r w : Bool) :
    delegated f s d p t r w true true = false := by simp [delegated]

@[legal_model] structure Demand where
  complexTech : Bool
  specialNature : Bool
  specsIndeterminate : Bool
  requirementsIndeterminate : Bool
  publicService : Bool
  deriving Repr, Inhabited

@[legal_model] def Demand.uncertain (d : Demand) : Bool :=
  (d.complexTech || d.specialNature) && (d.specsIndeterminate || d.requirementsIndeterminate)

@[legal_model] def Demand.prepared (d : Demand) (complete clear publicConsulted : Bool) : Bool :=
  (d.uncertain || (complete && clear)) && (!d.publicService || publicConsulted)

theorem public_consultation (d : Demand) (h : d.publicService = true) (a b : Bool) :
    d.prepared a b false = false := by simp [Demand.prepared, h]

theorem ordinary_demand (d : Demand) (h : d.uncertain = false)
    (a b c : Bool) (ok : d.prepared a b c = true) : a = true ∧ b = true := by
  simp [Demand.prepared, h] at ok
  exact ok.1

/-- The unit of publication is one item of information. A commercial secret
    in some records does not exempt other records. -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Medium where
  | exempt | provinceOrHigher | national
  deriving DecidableEq, Repr

@[legal_model] def mediumDue (budget threshold : Nat) (commercialSecret : Bool) : Medium :=
  if commercialSecret then .exempt
  else if threshold ≤ budget then .national else .provinceOrHigher

theorem national_medium_iff (b t : Nat) (c : Bool) :
    mediumDue b t c = .national ↔ c = false ∧ t ≤ b := by
  cases c <;> simp [mediumDue]

@[legal_model] structure Interest where
  employed3y : Bool
  directorOrSupervisor3y : Bool
  ownerOrController3y : Bool
  spouse : Bool
  lineal : Bool
  collateralDegree : Option Nat
  closeAffinity : Bool
  fairnessConcern : Bool
  deriving Repr, Inhabited

/-- Kinship fields refer only to the vendor's legal representative or head.
    none means no collateral relation, not missing evidence. -/
@[legal_model] def Interest.recuse (i : Interest) : Bool :=
  i.employed3y || i.directorOrSupervisor3y || i.ownerOrController3y ||
  i.spouse || i.lineal || i.collateralDegree.any (· ≤ 3) ||
  i.closeAffinity || i.fairnessConcern

theorem degree_boundary (i : Interest) (n : Nat) (h : n ≤ 3) :
    ({i with collateralDegree := some n}).recuse = true := by
  simp [Interest.recuse, h]

@[legal_model] def panelClear (xs : List Interest) : Bool := xs.all (!·.recuse)

theorem panelClear_iff (xs : List Interest) :
    panelClear xs = true ↔ ∀ x ∈ xs, x.recuse = false := by
  simp [panelClear]


/-- GPL 7,8,27. Delegated local bodies may make the catalogue or entry limit.
    This expressly does not extend to the open-tender threshold. -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Regulator where
  | council | province | provinceAgent | other
  deriving Repr, DecidableEq

@[legal_model] def prescribedBy (central tenderThreshold : Bool) (r : Regulator) : Bool :=
  if central then r == .council
  else r == .province || (!tenderThreshold && r == .provinceAgent)

theorem authority_gap : prescribedBy false false .provinceAgent = true ∧
    prescribedBy false true .provinceAgent = false := by decide

@[legal_model] structure LocalLimits where
  province : Option Nat
  prefecture : Option Nat
  county : Option Nat

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Level where
  | province | prefecture | county

@[legal_model] def localLimit (p : LocalLimits) : Level → Option Nat
  | .province => p.province
  | .prefecture => p.prefecture
  | .county => p.county

theorem no_local_default (p c : Option Nat) : localLimit ⟨p,c,none⟩ .county = none := rfl

@[legal_model] def catalogueBasis (uniform common systemSpecial pooled : Bool) : Catalogue → Bool
  | .general => uniform && common
  | .departmental => systemSpecial && pooled
  | .outside => false

@[legal_model] def centerEstablished (cityOrHigher need nonprofit institutional mandated : Bool) : Bool :=
  cityOrHigher && need && nonprofit && institutional && mandated

@[legal_model] def centerPerformance (price market : Nat) (faster quality service : Bool) : Bool :=
  price < market && faster && quality && service

theorem no_market_equality (p : Nat) (e q s : Bool) :
    centerPerformance p p e q s = false := by simp [centerPerformance]

@[legal_model] def fairAccess (regionBarrier industryBarrier collusion exclusion supplierBribery
    agentBribery illicitMeans : Bool) : Bool :=
  !(regionBarrier || industryBarrier || collusion || exclusion || supplierBribery ||
    agentBribery || illicitMeans)

theorem barriers_block (r i c e s a u : Bool) (h : r = true ∨ i = true) :
    fairAccess r i c e s a u = false := by
  rcases h with h|h <;> simp [fairAccess,h]

@[legal_model] def buyerControl (internal policy economy rational seeks accepts : Bool) : Bool :=
  internal && policy && economy && rational && !seeks && !accepts

@[legal_model] def agentControl (supervision facilities timelyContract acceptance improperBusiness
    colludes hospitality benefit personalExpenses : Bool) : Bool :=
  supervision && facilities && timelyContract && acceptance &&
    !(improperBusiness || colludes || hospitality || benefit || personalExpenses)

@[legal_model] def recusalRequest (written reasons addressed askedPromptly recused : Bool) (i : Interest) : Bool :=
  (!(written && reasons && addressed) || askedPromptly) && (!i.recuse || recused)

theorem recuse_independent (w r a p : Bool) (i : Interest) (h : i.recuse = true) :
    recusalRequest w r a p false i = false := by simp [recusalRequest,h]

@[legal_model] def published (budget threshold : Nat) (secret timely province national : Bool) : Bool :=
  match mediumDue budget threshold secret with
  | .exempt => true
  | .provinceOrHigher => timely && (province || national)
  | .national => timely && national

theorem provincial_insufficient (b t : Nat) (h : t ≤ b) :
    published b t false true true false = false := by simp [published,mediumDue,h]

end RuleGauge.Route

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Route.Organization

@[legal_model] def ruleGPL007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 7, "条文"⟩,
      "政府采购实行集中采购和分散采购相结合。集中采购的范围由省级以上人民政府公布的集中采购目录确定。属于中央预算的政府采购项目，其集中采购目录由国务院确定并公布；属于地方预算的政府采购项目，其集中采购目录由省、自治区、直辖市人民政府或者其授权的机构确定并公布。纳入集中采购目录的政府采购项目，应当实行集中采购。"⟩
    methods := [.literal, .systematic]
    conclusion := "集中与分散相结合、目录制定机关、目录内应集中采购"
    scopeNote := "仅剩判断：项目属中央预算还是地方预算、目录是否已公布（事实认定）"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 18, "条文"⟩,
      "采购人采购纳入集中采购目录的政府采购项目，必须委托集中采购机构代理采购；采购未纳入集中采购目录的政府采购项目，可以自行采购，也可以委托集中采购机构在委托的范围内代理采购。纳入集中采购目录属于通用的政府采购项目的，应当委托集中采购机构代理采购；属于本部门、本系统有特殊要求的项目，应当实行部门集中采购；属于本单位有特殊要求的项目，经省级以上人民政府批准，可以自行采购。"⟩, .relatedProvision, "目录内外组织形式、集中采购机构代理与单位自行采购例外"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 4, "条文"⟩,
      "政府采购法所称集中采购，是指采购人将列入集中采购目录的项目委托集中采购机构代理采购或者进行部门集中采购的行为；所称分散采购，是指采购人将采购限额标准以上的未列入集中采购目录的项目自行采购或者委托采购代理机构代理采购的行为。"⟩, .companionNorm, "集中采购与分散采购的划分"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 8, "条文"⟩,
      "政府采购限额标准，属于中央预算的政府采购项目，由国务院确定并公布；属于地方预算的政府采购项目，由省、自治区、直辖市人民政府或者其授权的机构确定并公布。"⟩, .relatedProvision, "中央由国务院、地方由省级政府或其授权机构定采购限额标准"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 27, "条文"⟩,
      "采购人采购货物或者服务应当采用公开招标方式的，其具体数额标准，属于中央预算的政府采购项目，由国务院规定；属于地方预算的政府采购项目，由省、自治区、直辖市人民政府规定；因特殊情况需要采用公开招标以外的采购方式的，应当在采购活动开始前获得设区的市、自治州以上人民政府采购监督管理部门的批准。"⟩, .relatedProvision, "公开招标数额标准的制定机关与达标后改用其他方式须事前审批"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 5, "条文"⟩,
      "省、自治区、直辖市人民政府或者其授权的机构根据实际情况，可以确定分别适用于本行政区域省级、设区的市级、县级的集中采购目录和采购限额标准。"⟩, .companionNorm, "省级可分省市县三级定目录和限额"⟩] }
  (
    @RuleGauge.Route.organized,
    @RuleGauge.Route.prescribedBy)

@[legal_model] def ruleGPR024 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 24, "条文"⟩,
      "列入集中采购目录的项目，适合实行批量集中采购的，应当实行批量集中采购，但紧急的小额零星货物项目和有特殊要求的服务、工程项目除外。"⟩
    methods := [.literal, .systematic]
    conclusion := "目录内适合批量的应批量集中采购及两类例外"
    scopeNote := "适合与紧急小额零星由外部认定" }
  @RuleGauge.Route.batchDue

@[legal_model] def ruleGPL006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 6, "条文"⟩,
      "政府采购应当严格按照批准的预算执行。"⟩
    methods := [.literal, .systematic]
    conclusion := "采购额不超过批准预算"
    scopeNote := "仅剩判断：预算及其调整是否经批准（事实认定）；预算调整程序属预算法，不在本条" }
  @RuleGauge.Route.approvedBudget

@[legal_model] def ruleGPL018 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 18, "条文"⟩,
      "采购人采购纳入集中采购目录的政府采购项目，必须委托集中采购机构代理采购；采购未纳入集中采购目录的政府采购项目，可以自行采购，也可以委托集中采购机构在委托的范围内代理采购。纳入集中采购目录属于通用的政府采购项目的，应当委托集中采购机构代理采购；属于本部门、本系统有特殊要求的项目，应当实行部门集中采购；属于本单位有特殊要求的项目，经省级以上人民政府批准，可以自行采购。"⟩
    methods := [.literal, .systematic]
    conclusion := "目录内外组织形式、集中采购机构代理与单位自行采购例外"
    scopeNote := "仅剩判断：项目是否属通用项目、本部门本系统或本单位是否有特殊要求（事实与判断）；部门集中采购项目可否再委托代理机构法无明文，现模型取最严读法" }
  @RuleGauge.Route.delegated

@[legal_model] def ruleGPR015 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 15, "条文"⟩,
      "采购人、采购代理机构应当根据政府采购政策、采购预算、采购需求编制采购文件。采购需求应当符合法律法规以及政府采购政策规定的技术、服务、安全等要求。政府向社会公众提供的公共服务项目，应当就确定采购需求征求社会公众的意见。除因技术复杂或者性质特殊，不能确定详细规格或者具体要求外，采购需求应当完整、明确。必要时，应当就确定采购需求征求相关供应商、专家的意见。"⟩
    methods := [.literal, .systematic]
    conclusion := "公共服务征求公众意见与需求完整明确"
    scopeNote := "仅剩判断：采购需求是否符合法律法规及政府采购政策规定的技术、服务、安全等要求、是否属向社会公众提供的公共服务项目、是否因技术复杂或性质特殊不能确定详细规格、“必要时”是否征求供应商专家意见；征求公众意见同日视为在需求确定之前（解释）" }
  (
    @RuleGauge.Route.Demand.uncertain,
    @RuleGauge.Route.Demand.prepared)

@[legal_model] def ruleGPL011 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 11, "条文"⟩,
      "政府采购的信息应当在政府采购监督管理部门指定的媒体上及时向社会公开发布，但涉及商业秘密的除外。"⟩
    methods := [.literal, .systematic]
    conclusion := "指定媒体公开及商业秘密除外"
    scopeNote := "仅剩判断：发布是否“及时”、信息是否涉及商业秘密（事实认定）；与101号第8条叠加的媒体要求见localPublished"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 8, "条文"⟩,
      "政府采购项目信息应当在省级以上人民政府财政部门指定的媒体上发布。采购项目预算金额达到国务院财政部门规定标准的，政府采购项目信息应当在国务院财政部门指定的媒体上发布。"⟩, .companionNorm, "省级以上或国务院财政部门指定媒体；第2款标准数额取财库〔2015〕135号500万元（地方分网推送中央主网），中央单位限额与公开招标数额取国办发〔2019〕55号"⟩] }
  (
    @RuleGauge.Route.mediumDue,
    @RuleGauge.Route.published)

@[legal_model] def ruleGPL012 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 12, "条文"⟩,
      "在政府采购活动中，采购人员及相关人员与供应商有利害关系的，必须回避。供应商认为采购人员及相关人员与其他供应商有利害关系的，可以申请其回避。前款所称相关人员，包括招标采购中评标委员会的组成人员，竞争性谈判采购中谈判小组的组成人员，询价采购中询价小组的组成人员等。"⟩
    methods := [.literal, .systematic]
    conclusion := "利害关系回避与申请回避"
    scopeNote := "仅剩判断：利害关系事实（外部输入）、是否属“其他可能影响公平公正”的关系、列名外人员（如磋商小组）是否属“相关人员”（“等”，mustRecuse返回none）"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 9, "条文"⟩,
      "在政府采购活动中，采购人员及相关人员与供应商有下列利害关系之一的，应当回避：（一）参加采购活动前3年内与供应商存在劳动关系；（二）参加采购活动前3年内担任供应商的董事、监事；（三）参加采购活动前3年内是供应商的控股股东或者实际控制人；（四）与供应商的法定代表人或者负责人有夫妻、直系血亲、三代以内旁系血亲或者近姻亲关系；（五）与供应商有其他可能影响政府采购活动公平、公正进行的关系。供应商认为采购人员及相关人员与其他供应商有利害关系的，可以向采购人或者采购代理机构书面提出回避申请，并说明理由。采购人或者采购代理机构应当及时询问被申请回避人员，有利害关系的被申请回避人员应当回避。"⟩, .companionNorm, "五类利害关系与书面回避申请"⟩] }
  (
    @RuleGauge.Route.Interest.recuse,
    @RuleGauge.Route.panelClear,
    @RuleGauge.Route.recusalRequest)

@[legal_model] def ruleGPR005 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 5, "条文"⟩,
      "省、自治区、直辖市人民政府或者其授权的机构根据实际情况，可以确定分别适用于本行政区域省级、设区的市级、县级的集中采购目录和采购限额标准。"⟩
    methods := [.literal, .systematic]
    conclusion := "省级可分省市县三级定目录和限额"
    scopeNote := "仅剩判断：省级政府“根据实际情况”是否分级确定（裁量）；具体数额外部输入" }
  @RuleGauge.Route.localLimit

@[legal_model] def ruleGPR003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 3, "条文"⟩,
      "集中采购目录包括集中采购机构采购项目和部门集中采购项目。技术、服务等标准统一，采购人普遍使用的项目，列为集中采购机构采购项目；采购人本部门、本系统基于业务需要有特殊要求，可以统一采购的项目，列为部门集中采购项目。"⟩
    methods := [.literal, .systematic]
    conclusion := "两类集中采购目录项目的列入标准"
    scopeNote := "仅剩判断：技术服务等标准是否统一、是否普遍使用、是否有本部门本系统特殊要求、是否可以统一采购；两类标准同时满足时条文不排先后（basis_overlap）" }
  @RuleGauge.Route.catalogueBasis

@[legal_model] def ruleGPL016 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 16, "条文"⟩,
      "集中采购机构为采购代理机构。设区的市、自治州以上人民政府根据本级政府采购项目组织集中采购的需要设立集中采购机构。集中采购机构是非营利事业法人，根据采购人的委托办理采购事宜。"⟩
    methods := [.literal, .systematic]
    conclusion := "设区的市、自治州以上设立，非营利事业法人，凭采购人委托办理"
    scopeNote := "“组织集中采购的需要”为外部认定"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 12, "条文"⟩,
      "政府采购法所称采购代理机构，是指集中采购机构和集中采购机构以外的采购代理机构。集中采购机构是设区的市级以上人民政府依法设立的非营利事业法人，是代理集中采购项目的执行机构。集中采购机构应当根据采购人委托制定集中采购项目的实施方案，明确采购规程，组织政府采购活动，不得将集中采购项目转委托。集中采购机构以外的采购代理机构，是从事采购代理业务的社会中介机构。"⟩, .companionNorm, "代理机构两类定义与集中采购机构不得转委托"⟩] }
  @RuleGauge.Route.centerEstablished

@[legal_model] def ruleGPL017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 17, "条文"⟩,
      "集中采购机构进行政府采购活动，应当符合采购价格低于市场平均价格、采购效率更高、采购质量优良和服务良好的要求。"⟩
    methods := [.literal, .systematic]
    conclusion := "价格低于市场平均且效率质量服务达标"
    scopeNote := "仅剩判断：市场价格样本的取得与代表性（外部输入）、采购效率是否更高、质量是否优良、服务是否良好" }
  @RuleGauge.Route.centerPerformance

@[legal_model] def ruleGPL005 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 5, "条文"⟩,
      "任何单位和个人不得采用任何方式，阻挠和限制供应商自由进入本地区和本行业的政府采购市场。"⟩
    methods := [.literal, .systematic]
    conclusion := "不得阻挠限制本地区本行业市场准入"
    scopeNote := "仅剩判断：是否存在阻挠、限制供应商自由进入本地区、本行业政府采购市场的行为（事实认定）"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 25, "条文"⟩,
      "政府采购当事人不得相互串通损害国家利益、社会公共利益和其他当事人的合法权益；不得以任何手段排斥其他供应商参与竞争。供应商不得以向采购人、采购代理机构、评标委员会的组成人员、竞争性谈判小组的组成人员、询价小组的组成人员行贿或者采取其他不正当手段谋取中标或者成交。采购代理机构不得以向采购人行贿或者采取其他不正当手段谋取非法利益。"⟩, .relatedProvision, "当事人串通、排斥竞争与行贿禁止"⟩] }
  @RuleGauge.Route.fairAccess

@[legal_model] def ruleGPR011 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 11, "条文"⟩,
      "采购人在政府采购活动中应当维护国家利益和社会公共利益，公正廉洁，诚实守信，执行政府采购政策，建立政府采购内部管理制度，厉行节约，科学合理确定采购需求。采购人不得向供应商索要或者接受其给予的赠品、回扣或者与采购无关的其他商品、服务。"⟩
    methods := [.literal, .systematic]
    conclusion := "采购人内部制度与不得索要接受赠品回扣及无关商品服务"
    scopeNote := "仅剩判断：维护公益、公正廉洁、诚实守信、厉行节约等宣示部分、采购需求是否科学合理、商品服务是否“与采购无关”（事实认定）" }
  @RuleGauge.Route.buyerControl

@[legal_model] def ruleGPR013 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 13, "条文"⟩,
      "采购代理机构应当建立完善的政府采购内部监督管理制度，具备开展政府采购业务所需的评审条件和设施。采购代理机构应当提高确定采购需求，编制招标文件、谈判文件、询价通知书，拟订合同文本和优化采购程序的专业化服务水平，根据采购人委托在规定的时间内及时组织采购人与中标或者成交供应商签订政府采购合同，及时协助采购人对采购项目进行验收。"⟩
    methods := [.literal, .systematic]
    conclusion := "受托组织签约在规定时间内及其与GPL46三十日的衔接；内部制度与设施"
    scopeNote := "仅剩判断：内部监督管理制度是否“完善”、评审条件和设施是否具备、专业化服务水平、是否“及时”协助验收（无数值）；“规定的时间”按法定期限读即法第46条的30日（agentSigning46 默认 .statutory；委托协议另定的时间不是第13条的“规定的时间”，.capped46/.asStipulated 作开关）；第30日逢节假日顺延未接日历" }
  @RuleGauge.Route.agentControl

end RuleGauge.Sources.Route.Organization

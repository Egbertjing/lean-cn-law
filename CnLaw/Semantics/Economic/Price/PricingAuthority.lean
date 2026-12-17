import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 价格法的定价目录层级、定价主体与越权定价责任

《中华人民共和国价格法》（1998-05-01 施行，`cn_05_030`）第 19 条、第 20 条、
第 22 条第 1 款、第 44 条、第 45 条、第 47 条第 2 款。

与在审专题互补：第 14、18、23、30、31、39、40、41 条见 `PriceConduct`，
第 34、43 条见 `PriceInspection`，第 42 条见 `FixedFines.Economic`。本模块不重复建模。

分五组：

1. 第 19 条把“制定定价目录”与“审核、审定”分给不同机关：中央目录由国务院价格
   主管部门制定、报国务院批准；地方目录由省级价格主管部门制定，经本级人民政府
   审核同意，再报国务院价格主管部门审定。省级以下各级地方人民政府不得制定定价目录。
2. 第 20 条的定价主体与第 19 条的制定目录主体不同：市、县人民政府不得制定目录，
   却可以经省级人民政府授权、在地方目录范围内定价。条文只列举三类定价主体，
   未把省级人民政府本身列为定价主体，而第 3 款又由它授权市、县。
3. 第 22 条第 1 款的价格、成本调查与听取意见两项程序。
4. 第 45 条对政府越权定价只设责令改正、可以通报批评和对责任人员的行政处分，
   没有罚款、没收或吊销等对机关的财产性后果。
5. 第 44 条的罚款以“逾期不改正”为前提，且本法未规定数额幅度；
   第 47 条第 2 款把利率、汇率、保险费率、证券及期货价格排除出本法。

条文没写到的后果，模型不补；主体是否越权在条文未列举时记为未定。
-/
namespace CnLaw.Semantics.PricingAuthority

open CnLaw CnLaw.Organization

/-! ## 第19条：定价目录 -/

@[legal_source] def art19p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_030", "1998-05-01", 19, "1"⟩
  quotation := "政府指导价、政府定价的定价权限和具体适用范围，以中央的和地方的定价目录为依据。"

@[legal_source] def art19p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_030", "1998-05-01", 19, "2"⟩
  quotation := "中央定价目录由国务院价格主管部门制定、修订，报国务院批准后公布。"

@[legal_source] def art19p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_030", "1998-05-01", 19, "3"⟩
  quotation := "地方定价目录由省、自治区、直辖市人民政府价格主管部门按照中央定价目录规定的定价权限和具体适用范围制定，经本级人民政府审核同意，报国务院价格主管部门审定后公布。"

@[legal_source] def art19p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_030", "1998-05-01", 19, "4"⟩
  quotation := "省、自治区、直辖市人民政府以下各级地方人民政府不得制定定价目录。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive Actor where
  | stateCouncilPriceDept
  | stateCouncilOtherDept
  | provincialGovernment
  | provincialPriceDept
  | provincialOtherDept
  | cityCountyGovernment
  | cityCountyDept
  | townshipGovernment
  deriving DecidableEq, Repr

@[legal_model] def centralCatalogDrafter : LegalModel (Actor → FactStatus) :=
  ⟨{ source := art19p2
     methods := [.literal]
     conclusion := "中央定价目录由国务院价格主管部门制定、修订。"
     scopeNote := "只核验制定、修订主体；国务院的批准是另一道程序，不使国务院成为目录的制定主体。"
     externalFacts := ["制定、修订中央定价目录的机关是否为国务院价格主管部门。"] },
   fun a =>
     match a with
     | .stateCouncilPriceDept => .established
     | _ => .negated⟩

@[legal_model] def localCatalogDrafter : LegalModel (Actor → FactStatus) :=
  ⟨{ source := art19p3
     methods := [.literal]
     conclusion := "地方定价目录由省、自治区、直辖市人民政府价格主管部门制定。"
     scopeNote := "只核验制定主体；省级人民政府审核同意、国务院价格主管部门审定是后续程序，不使审核机关成为制定主体。"
     externalFacts := ["制定地方定价目录的机关是否为省级人民政府价格主管部门。"] },
   fun a =>
     match a with
     | .provincialPriceDept => .established
     | _ => .negated⟩

@[legal_model] def catalogBan : LegalModel (Actor → FactStatus) :=
  ⟨{ source := art19p4
     methods := [.literal]
     conclusion := "省、自治区、直辖市人民政府以下各级地方人民政府不得制定定价目录。"
     scopeNote := "只核验第4款明文禁止的主体是省级以下各级地方人民政府；该款没有提到政府部门，部门是否有权制定目录按第2、3款的授权判断，不把本款扩张为对部门的明文禁止。"
     externalFacts := ["制定定价目录的主体是否为省级以下地方人民政府。"] },
   fun a =>
     match a with
     | .cityCountyGovernment => .established
     | .townshipGovernment => .established
     | _ => .negated⟩

@[legal_auxiliary "合并第19条第2、3款的授权结果，不新增法律判断"]
def mayDraftAnyCatalog (a : Actor) : FactStatus :=
  FactStatus.or (centralCatalogDrafter.expected a) (localCatalogDrafter.expected a)

theorem only_state_council_price_dept_drafts_central (a : Actor) :
    centralCatalogDrafter.expected a = .established ↔ a = .stateCouncilPriceDept := by
  cases a <;> decide

theorem only_provincial_price_dept_drafts_local (a : Actor) :
    localCatalogDrafter.expected a = .established ↔ a = .provincialPriceDept := by
  cases a <;> decide

theorem banned_governments_also_ungranted (a : Actor) :
    catalogBan.expected a = .established → mayDraftAnyCatalog a = .negated := by
  cases a <;> decide

theorem city_dept_ungranted_but_not_expressly_banned :
    mayDraftAnyCatalog .cityCountyDept = .negated ∧
      catalogBan.expected .cityCountyDept = .negated := by
  decide

theorem provincial_government_approves_but_does_not_draft :
    mayDraftAnyCatalog .provincialGovernment = .negated ∧
      catalogBan.expected .provincialGovernment = .negated := by
  decide

@[legal_auxiliary "本专题的程序要件记录，只用于区分核验情形，不自动认定法律含义"]
structure CentralCatalogSteps where
  draftedByStateCouncilPriceDept : Bool
  approvedByStateCouncil : Bool
  published : Bool

@[legal_model] def centralCatalogEffective : LegalModel (CentralCatalogSteps → FactStatus) :=
  ⟨{ source := art19p2
     methods := [.literal]
     conclusion := "中央定价目录须由国务院价格主管部门制定、修订，报国务院批准后公布。"
     scopeNote := "三项程序同时具备才记为完成；不判断目录内容是否适当。"
     externalFacts := ["是否由国务院价格主管部门制定、是否经国务院批准、是否已公布。"] },
   fun s => FactStatus.all
     [.ofBool s.draftedByStateCouncilPriceDept, .ofBool s.approvedByStateCouncil,
      .ofBool s.published]⟩

theorem central_catalog_iff (d a p : Bool) :
    centralCatalogEffective.expected ⟨d, a, p⟩ = .established ↔
      d = true ∧ a = true ∧ p = true := by
  cases d <;> cases a <;> cases p <;> decide

@[legal_auxiliary "本专题的程序要件记录，只用于区分核验情形，不自动认定法律含义"]
structure LocalCatalogSteps where
  draftedByProvincialPriceDept : Bool
  withinCentralCatalog : FactStatus
  approvedByProvincialGovernment : Bool
  reviewedByStateCouncilPriceDept : Bool
  published : Bool

@[legal_model] def localCatalogEffective : LegalModel (LocalCatalogSteps → FactStatus) :=
  ⟨{ source := art19p3
     methods := [.literal]
     conclusion := "地方定价目录须由省级价格主管部门按照中央定价目录的权限和范围制定，经本级人民政府审核同意，报国务院价格主管部门审定后公布。"
     scopeNote := "五项要件同时具备才记为完成；是否符合中央目录的权限和范围由有权机关认定，未核明时记为未定。审定是实质审查，不同于第30条第2款的事后备案。"
     externalFacts := ["制定机关、是否符合中央定价目录、本级人民政府是否审核同意、国务院价格主管部门是否审定、是否已公布。"] },
   fun s => FactStatus.all
     [.ofBool s.draftedByProvincialPriceDept, s.withinCentralCatalog,
      .ofBool s.approvedByProvincialGovernment, .ofBool s.reviewedByStateCouncilPriceDept,
      .ofBool s.published]⟩

theorem local_catalog_iff (d : Bool) (w : FactStatus) (a r p : Bool) :
    localCatalogEffective.expected ⟨d, w, a, r, p⟩ = .established ↔
      d = true ∧ w = .established ∧ a = true ∧ r = true ∧ p = true := by
  cases d <;> cases w <;> cases a <;> cases r <;> cases p <;> decide

theorem provincial_approval_without_central_review_insufficient :
    localCatalogEffective.expected ⟨true, .established, true, false, true⟩ = .negated := by
  decide

theorem unverified_central_scope_left_open :
    localCatalogEffective.expected ⟨true, .undetermined, true, true, true⟩ = .undetermined := by
  decide

/-! ## 第20条：定价主体 -/

@[legal_source] def art20p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_030", "1998-05-01", 20, "1"⟩
  quotation := "国务院价格主管部门和其他有关部门，按照中央定价目录规定的定价权限和具体适用范围制定政府指导价、政府定价；其中重要的商品和服务价格的政府指导价、政府定价，应当按照规定经国务院批准。"

@[legal_source] def art20p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_030", "1998-05-01", 20, "2"⟩
  quotation := "省、自治区、直辖市人民政府价格主管部门和其他有关部门，应当按照地方定价目录规定的定价权限和具体适用范围制定在本地区执行的政府指导价、政府定价。"

@[legal_source] def art20p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_030", "1998-05-01", 20, "3"⟩
  quotation := "市、县人民政府可以根据省、自治区、直辖市人民政府的授权，按照地方定价目录规定的定价权限和具体适用范围制定在本地区执行的政府指导价、政府定价。"

@[legal_auxiliary "本专题的定价行为记录，只用于区分核验情形，不自动认定法律含义"]
structure PricingAct where
  actor : Actor
  withinCatalog : FactStatus
  important : FactStatus
  stateCouncilApproved : Bool
  provincialAuthorization : Bool

@[legal_model] def centralPricing : LegalModel (Actor → FactStatus → FactStatus → Bool → FactStatus) :=
  ⟨{ source := art20p1
     methods := [.literal]
     conclusion := "国务院价格主管部门和其他有关部门按照中央定价目录的权限和范围定价；重要的商品和服务价格还须经国务院批准。"
     scopeNote := "只核验第1款列举的中央部门；是否属于“重要的商品和服务”未核明且未经国务院批准时记为未定，不推定无须批准。"
     externalFacts := ["定价机关、是否符合中央定价目录、是否属于重要的商品和服务、是否经国务院批准。"] },
   fun actor withinCatalog important stateCouncilApproved =>
     match actor with
     | .stateCouncilPriceDept | .stateCouncilOtherDept =>
       FactStatus.and withinCatalog
         (if stateCouncilApproved then .established else FactStatus.not important)
     | _ => .negated⟩

@[legal_model] def provincialPricing : LegalModel (PricingAct → FactStatus) :=
  ⟨{ source := art20p2
     methods := [.literal]
     conclusion := "省级价格主管部门和其他有关部门按照地方定价目录的权限和范围制定在本地区执行的政府价格。"
     scopeNote := "只核验第2款列举的省级部门；本款没有列举省级人民政府本身。"
     externalFacts := ["定价机关、是否符合地方定价目录。"] },
   fun act =>
     match act.actor with
     | .provincialPriceDept | .provincialOtherDept => act.withinCatalog
     | _ => .negated⟩

@[legal_model] def cityCountyPricing : LegalModel (PricingAct → FactStatus) :=
  ⟨{ source := art20p3
     methods := [.literal]
     conclusion := "市、县人民政府根据省级人民政府的授权，按照地方定价目录的权限和范围制定在本地区执行的政府价格。"
     scopeNote := "授权与目录范围两个条件缺一不可；本款的授权对象是市、县人民政府，不直接列举其部门。"
     externalFacts := ["定价机关是否为市、县人民政府，是否取得省级人民政府授权，是否符合地方定价目录。"] },
   fun act =>
     match act.actor with
     | .cityCountyGovernment =>
       FactStatus.and (.ofBool act.provincialAuthorization) act.withinCatalog
     | _ => .negated⟩

@[legal_model] def pricingSubjectListed : LegalModel (PricingAct → FactStatus) :=
  ⟨{ source := art20p1
     methods := [.literal, .systematic]
     conclusion := "第20条三款共列举三类定价主体：中央部门、省级部门和经省级人民政府授权的市、县人民政府，各须在相应定价目录的权限和范围内定价。"
     scopeNote := "只合并三款的明文列举，任一款成立即记为列举主体；三款均不成立记为否定，存在未核明事实时记为未定。不判断未列举主体是否另有授权或委托。"
     externalFacts := ["定价机关、目录范围、重要性、国务院批准与省级授权。"]
     supporting := [⟨art20p2, .relatedProvision, "第20条第2款省级部门定价"⟩,
       ⟨art20p3, .relatedProvision, "第20条第3款市、县人民政府经授权定价"⟩] },
   fun act => FactStatus.or
     (centralPricing.expected act.actor act.withinCatalog act.important act.stateCouncilApproved)
     (FactStatus.or (provincialPricing.expected act) (cityCountyPricing.expected act))⟩

theorem catalog_scope_is_necessary (a : Actor) (i : FactStatus) (ap au : Bool) :
    pricingSubjectListed.expected ⟨a, .negated, i, ap, au⟩ = .negated := by
  cases a <;> cases i <;> cases ap <;> cases au <;> decide

theorem city_county_pricing_iff (w i : FactStatus) (ap au : Bool) :
    pricingSubjectListed.expected ⟨.cityCountyGovernment, w, i, ap, au⟩ = .established ↔
      au = true ∧ w = .established := by
  cases w <;> cases i <;> cases ap <;> cases au <;> decide

theorem city_county_without_authorization_not_listed :
    pricingSubjectListed.expected ⟨.cityCountyGovernment, .established, .negated, false, false⟩ =
      .negated := by
  decide

theorem township_never_listed (w i : FactStatus) (ap au : Bool) :
    pricingSubjectListed.expected ⟨.townshipGovernment, w, i, ap, au⟩ = .negated := by
  cases w <;> cases i <;> cases ap <;> cases au <;> decide

theorem important_central_price_needs_state_council :
    pricingSubjectListed.expected ⟨.stateCouncilPriceDept, .established, .established, false, false⟩ =
      .negated := by
  decide

theorem unclassified_importance_without_approval_left_open :
    pricingSubjectListed.expected ⟨.stateCouncilPriceDept, .established, .undetermined, false, false⟩ =
      .undetermined := by
  decide

theorem state_council_approval_settles_importance (i : FactStatus) :
    pricingSubjectListed.expected ⟨.stateCouncilPriceDept, .established, i, true, false⟩ =
      .established := by
  cases i <;> decide

theorem catalog_power_differs_from_pricing_power :
    mayDraftAnyCatalog .cityCountyGovernment = .negated ∧
      catalogBan.expected .cityCountyGovernment = .established ∧
      pricingSubjectListed.expected ⟨.cityCountyGovernment, .established, .negated, false, true⟩ =
        .established := by
  decide

theorem provincial_government_authorizes_but_is_not_listed :
    pricingSubjectListed.expected ⟨.provincialGovernment, .established, .negated, false, false⟩ =
      .negated ∧
      pricingSubjectListed.expected ⟨.cityCountyGovernment, .established, .negated, false, true⟩ =
        .established := by
  decide

/-! ## 第22条第1款：价格、成本调查与听取意见 -/

@[legal_source] def art22p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_030", "1998-05-01", 22, "1"⟩
  quotation := "政府价格主管部门和其他有关部门制定政府指导价、政府定价，应当开展价格、成本调查，听取消费者、经营者和有关方面的意见。"

@[legal_model] def pricingProcedure : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art22p1
     methods := [.literal]
     conclusion := "制定政府指导价、政府定价应当开展价格、成本调查，并听取消费者、经营者和有关方面的意见。"
     scopeNote := "两项程序同时具备才记为完成；第23条听证会是另一项程序，不以听取意见代替，也不以听证代替成本调查。"
     externalFacts := ["是否开展价格、成本调查，是否听取消费者、经营者和有关方面的意见。"] },
   fun surveyed heard => .ofBool (surveyed && heard)⟩

theorem pricing_procedure_iff (surveyed heard : Bool) :
    pricingProcedure.expected surveyed heard = .established ↔
      surveyed = true ∧ heard = true := by
  cases surveyed <;> cases heard <;> decide

/-! ## 第45条：政府越权定价的责任 -/

@[legal_source] def art45p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_030", "1998-05-01", 45, "1"⟩
  quotation := "地方各级人民政府或者各级人民政府有关部门违反本法规定，超越定价权限和范围擅自制定、调整价格或者不执行法定的价格干预措施、紧急措施的，责令改正，并可以通报批评；对直接负责的主管人员和其他直接责任人员，依法给予行政处分。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive GovMisconduct where
  | exceedsPricingAuthority
  | ignoresIntervention
  | ignoresEmergency
  | other
  deriving DecidableEq, Repr

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive Measure where
  | orderCorrection
  | circulateCriticism
  | personnelSanction
  | fine
  | confiscation
  | licenseRevocation
  deriving DecidableEq, Repr

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive Availability where
  | mandatory
  | discretionary
  | unavailable
  deriving DecidableEq, Repr

@[legal_model] def art45Covers : LegalModel (GovMisconduct → FactStatus) :=
  ⟨{ source := art45p1
     methods := [.literal]
     conclusion := "第45条覆盖超越定价权限和范围擅自制定、调整价格，以及不执行法定的价格干预措施、紧急措施三类行为。"
     scopeNote := "只核验三类明文列举的行为；其他违法行为是否承担责任依其他规定，不在本条。"
     externalFacts := ["机关行为属于哪一类。"] },
   fun m =>
     match m with
     | .other => .negated
     | _ => .established⟩

@[legal_model] def art45Measures : LegalModel (Measure → Availability) :=
  ⟨{ source := art45p1
     methods := [.literal]
     conclusion := "对机关责令改正，并可以通报批评；对直接负责的主管人员和其他直接责任人员依法给予行政处分。"
     scopeNote := "只核验本条列明的后果；本条对机关没有罚款、没收或吊销等后果，模型不补。"
     externalFacts := ["拟采取的处理措施属于哪一类。"] },
   fun m =>
     match m with
     | .orderCorrection => .mandatory
     | .circulateCriticism => .discretionary
     | .personnelSanction => .mandatory
     | _ => .unavailable⟩

@[legal_model] def art45Triggered : LegalModel (PricingAct → FactStatus) :=
  ⟨{ source := art45p1
     methods := [.literal, .systematic]
     conclusion := "定价机关不在第20条列举的主体与条件之内而擅自制定、调整价格，属于第45条的超越定价权限和范围。"
     scopeNote := "省级人民政府本身和市、县人民政府部门未被第20条明文列举，是否越权还要结合授权、委托和机构职能另核，记为未定；第20条结论未定时第45条也不当然成立。"
     externalFacts := ["定价机关、目录范围、重要性、国务院批准与省级授权。"] },
   fun act =>
     match act.actor with
     | .provincialGovernment | .cityCountyDept => .undetermined
     | _ => FactStatus.not (pricingSubjectListed.expected act)⟩

theorem article45_three_conducts (m : GovMisconduct) :
    art45Covers.expected m = .established ↔ m ≠ .other := by
  cases m <;> decide

theorem no_property_sanction_against_government :
    art45Measures.expected .fine = .unavailable ∧
      art45Measures.expected .confiscation = .unavailable ∧
      art45Measures.expected .licenseRevocation = .unavailable := by
  decide

theorem criticism_discretionary_correction_mandatory :
    art45Measures.expected .orderCorrection = .mandatory ∧
      art45Measures.expected .circulateCriticism = .discretionary ∧
      art45Measures.expected .personnelSanction = .mandatory := by
  decide

theorem unauthorized_city_pricing_triggers_45 :
    art45Triggered.expected ⟨.cityCountyGovernment, .established, .negated, false, false⟩ =
      .established := by
  decide

theorem authorized_city_pricing_not_45 :
    art45Triggered.expected ⟨.cityCountyGovernment, .established, .negated, false, true⟩ =
      .negated := by
  decide

theorem township_pricing_triggers_45 (w i : FactStatus) (ap au : Bool) :
    art45Triggered.expected ⟨.townshipGovernment, w, i, ap, au⟩ = .established := by
  cases w <;> cases i <;> cases ap <;> cases au <;> decide

theorem open_pricing_question_no_automatic_45 (a : Actor) (w i : FactStatus) (ap au : Bool) :
    pricingSubjectListed.expected ⟨a, w, i, ap, au⟩ = .undetermined →
      art45Triggered.expected ⟨a, w, i, ap, au⟩ ≠ .established := by
  cases a <;> cases w <;> cases i <;> cases ap <;> cases au <;> decide

theorem unlisted_government_actor_left_open (w i : FactStatus) (ap au : Bool) :
    art45Triggered.expected ⟨.provincialGovernment, w, i, ap, au⟩ = .undetermined ∧
      art45Triggered.expected ⟨.cityCountyDept, w, i, ap, au⟩ = .undetermined := by
  cases w <;> cases i <;> cases ap <;> cases au <;> decide

/-! ## 第44条：拒绝提供或提供虚假资料 -/

@[legal_source] def art44p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_030", "1998-05-01", 44, "1"⟩
  quotation := "拒绝按照规定提供监督检查所需资料或者提供虚假资料的，责令改正，予以警告；逾期不改正的，可以处以罚款。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive Deadline where
  | pending
  | correctedInTime
  | overdue
  deriving DecidableEq, Repr

@[legal_auxiliary "本专题的事实记录，只用于区分核验情形，不自动认定法律含义"]
structure RecordsConduct where
  refusedOrFalse : Bool
  deadline : Deadline

@[legal_model] def art44Warning : LegalModel (RecordsConduct → FactStatus) :=
  ⟨{ source := art44p1
     methods := [.literal]
     conclusion := "拒绝按照规定提供监督检查所需资料或者提供虚假资料的，责令改正，予以警告。"
     scopeNote := "责令改正与警告不以逾期为前提。"
     externalFacts := ["是否拒绝按照规定提供监督检查所需资料或者提供虚假资料。"] },
   fun c => .ofBool c.refusedOrFalse⟩

@[legal_model] def art44FineAvailable : LegalModel (RecordsConduct → FactStatus) :=
  ⟨{ source := art44p1
     methods := [.literal]
     conclusion := "只有逾期不改正的，才可以处以罚款。"
     scopeNote := "只核验罚款的启动条件；“可以”表示裁量，可罚不等于应罚。"
     externalFacts := ["是否存在第44条行为，改正期限是否届满，期限内是否改正。"] },
   fun c =>
     match c.refusedOrFalse, c.deadline with
     | true, .overdue => .established
     | _, _ => .negated⟩

@[legal_model] def art44StatutoryFineRange : LegalModel (Option (Nat × Nat)) :=
  ⟨{ source := art44p1
     methods := [.literal]
     conclusion := "第44条没有规定罚款的数额或者幅度。"
     scopeNote := "只记录本法未设幅度；配套行政法规或规章是否设定幅度另核，模型不填写任何金额。"
     externalFacts := ["配套规定是否对第44条罚款设定了数额幅度。"] },
   none⟩

theorem warning_does_not_wait_for_deadline :
    art44Warning.expected ⟨true, .pending⟩ = .established ∧
      art44FineAvailable.expected ⟨true, .pending⟩ = .negated := by
  decide

theorem corrected_in_time_no_fine :
    art44FineAvailable.expected ⟨true, .correctedInTime⟩ = .negated := by
  decide

theorem article44_fine_iff (r : Bool) (d : Deadline) :
    art44FineAvailable.expected ⟨r, d⟩ = .established ↔ r = true ∧ d = .overdue := by
  cases r <;> cases d <;> decide

theorem article44_sets_no_amount : art44StatutoryFineRange.expected = none := rfl

/-! ## 第47条第2款：适用除外 -/

@[legal_source] def art47p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_030", "1998-05-01", 47, "2"⟩
  quotation := "利率、汇率、保险费率、证券及期货价格，适用有关法律、行政法规的规定，不适用本法。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive PriceObject where
  | interestRate
  | exchangeRate
  | insurancePremiumRate
  | securitiesPrice
  | futuresPrice
  | otherGoodsOrService
  deriving DecidableEq, Repr

@[legal_model] def excludedFromPriceLaw : LegalModel (PriceObject → FactStatus) :=
  ⟨{ source := art47p2
     methods := [.literal]
     conclusion := "利率、汇率、保险费率、证券及期货价格不适用本法。"
     scopeNote := "只核验五类明文除外；其他价格未被本款排除，但是否适用本法仍按第2条判断，不由本款推出。"
     externalFacts := ["价格对象是否属于利率、汇率、保险费率、证券或者期货价格。"] },
   fun o =>
     match o with
     | .otherGoodsOrService => .negated
     | _ => .established⟩

theorem exclusion_iff (o : PriceObject) :
    excludedFromPriceLaw.expected o = .established ↔ o ≠ .otherGoodsOrService := by
  cases o <;> decide

end CnLaw.Semantics.PricingAuthority

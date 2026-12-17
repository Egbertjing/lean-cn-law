import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国煤炭法》建设、生产、供煤与矿区施工
2016-11-07 第四次修正施行。第18、20、21、32、33、43、44、52条的部分规则。
https://www.mee.gov.cn/ywgz/fgbz/fl/200802/t20080202_117973.shtml

依次核对用地、投产、保护性开采、人员职责、供煤和动工前手续。
同一事项逐项取证，缺证或证据相冲突的事实记为未定。主体或场景未确认时，
不对该主体作合规结论。单项障碍消失不能推出全面许可。
-/

namespace CnLaw.Semantics.CoalLaw.ProductionTrade
open CnLaw CnLaw.Organization

/-- 征收时另核两费和安置。安置输入表示该项义务已满足，包括已核实无需迁移。 -/
@[legal_model] structure LandUse where
  constructionUse : FactStatus
  lawfulProcedure : FactStatus
  expropriated : FactStatus
  landPaid : FactStatus
  resettlementPaid : FactStatus
  residentsSettled : FactStatus

@[legal_model] def land : LegalModel (LandUse → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 18 "1"
         "煤矿建设使用土地，应当依照有关法律、行政法规的规定办理。征收土地的，应当依法支付土地补偿费和安置补偿费，做好迁移居民的安置工作。"
     methods := [.literal]
     conclusion := "用地手续始终要核。征收才追加两笔补偿与居民安置，不能互相抵充。"
     scopeNote := "只核煤矿建设用地，不据此签发开工许可。"
     externalFacts := ["建设用途、依法办理、是否征收、两费依法支付和居民安置。"] },
   fun x => match x.constructionUse with
    | .established => x.lawfulProcedure.and (x.expropriated.not.or
        (FactStatus.all [x.landPaid, x.resettlementPaid, x.residentsSettled]))
    | _ => .undetermined⟩

theorem taking_iff (p l r s : FactStatus) :
    land.expected ⟨.established, p, .established, l, r, s⟩ = .established ↔
      p = .established ∧ l = .established ∧ r = .established ∧ s = .established := by
  cases p <;> cases l <;> cases r <;> cases s <;> decide

theorem taking_uncertain (r s : FactStatus) :
    land.expected ⟨.established, .established, .negated, .negated, r, s⟩ = .established ∧
    land.expected ⟨.established, .established, .undetermined, .negated, r, s⟩ = .undetermined := by
  constructor <;> rfl

@[legal_model] def production : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 20 "1"
         "煤矿投入生产前，煤矿企业应当依照有关安全生产的法律、行政法规的规定取得安全生产许可证。未取得安全生产许可证的，不得从事煤炭生产。"
     methods := [.literal]
     conclusion := "分开核对投产前取证义务的履行与所查时点的无证生产禁令。"
     scopeNote := "限煤矿企业。后来取证不能追溯满足投产前要求。"
     externalFacts := ["主体、投产前是否依法取证、所查时点是否依法持证。"] },
   fun mine prior current => match mine with
    | .established => (prior, current.not)
    | _ => (.undetermined, .undetermined)⟩

theorem later_permit (p : FactStatus) :
    production.expected .established p .established = (p, .negated) ∧
    production.expected .established p .negated = (p, .established) ∧
    production.expected .established p .undetermined = (p, .undetermined) := by
  exact ⟨rfl, rfl, rfl⟩

@[legal_model, legal_non_action] inductive CoalKind where
  | special -- 特殊煤种
  | scarce -- 稀缺煤种
  deriving DecidableEq, Repr

@[legal_model] def kinds : LegalModel (List CoalKind) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 21 "1"
         "特殊煤种或者稀缺煤种"
     methods := [.literal]
     conclusion := "两类可重叠，任一类均可进入范围判断。"
     scopeNote := "仅列本分句所指类别，不认定个案归属。"
     externalFacts := ["具体归属另核。"] },
   [.special, .scarce]⟩

@[legal_model] def kindsMapping : LegalModel.EnumerationMapping kinds :=
  { entries := [("特殊煤种", [.special]), ("稀缺煤种", [.scarce])] }

@[legal_model] def protection : LegalModel (FactStatus → (CoalKind → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 21 "1"
         "对国民经济具有重要价值的特殊煤种或者稀缺煤种，国家实行保护性开采。"
     methods := [.literal]
     conclusion := "依次计算重要价值修饰两类、只修饰特殊煤种两种句法读法。"
     scopeNote := "只比较国家保护性开采范围，不推定具体开采办法或认定第二种读法已获采纳。"
     externalFacts := ["对国民经济的重要价值、特殊与稀缺属性分别核实。"] },
   fun important kind =>
     let special := kind .special
     let scarce := kind .scarce
     (important.and (special.or scarce), (important.and special).or scarce)⟩

/-- 在同一事实下检验两种修饰范围，反例为假设输入，不断言现实存在这种煤。 -/
theorem scarce_scope_diverges (special : FactStatus) :
    Interpretation.DisagreeOn (fun v : FactStatus => v = .negated)
      (fun v => (protection.expected v (fun | .special => special | .scarce => .established)).1 = .established)
      (fun v => (protection.expected v (fun | .special => special | .scarce => .established)).2 = .established) := by
  cases special <;> exact ⟨.negated, rfl, Or.inr ⟨rfl, by decide⟩⟩

theorem important_convergence (k : CoalKind → FactStatus) :
    protection.expected .established k =
      ((k .special).or (k .scarce), (k .special).or (k .scarce)) := by
  simp [protection, FactStatus.established_and]

@[legal_model, legal_non_action] inductive Principal where
  | director -- 矿务局长
  | manager -- 矿长
  | other -- 煤矿企业的其他主要负责人
  deriving DecidableEq, Repr

@[legal_model] def principals : LegalModel (List Principal) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 32 "1"
         "矿务局长、矿长及煤矿企业的其他主要负责人"
     methods := [.literal]
     conclusion := "列名职位和其他主要负责人均负本条义务。"
     scopeNote := "仅列本分句所指类别，不认定个案归属。"
     externalFacts := ["具体归属另核。"] },
   [.director, .manager, .other]⟩

@[legal_model] def principalsMapping : LegalModel.EnumerationMapping principals :=
  { entries := [("矿务局长", [.director]), ("矿长", [.manager]), ("煤矿企业的其他主要负责人", [.other])] }

@[legal_model] def management : LegalModel ((Principal → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 32 "1"
         "矿务局长、矿长及煤矿企业的其他主要负责人必须遵守有关矿山安全的法律、法规和煤炭行业安全规章、规程，加强对煤矿安全生产工作的管理，执行安全生产责任制度，采取有效措施，防止伤亡和其他安全生产事故的发生。"
     methods := [.literal]
     conclusion := "同一身份同时归入列名职位与其他类别时待核，否则任一身份核实即检查守法遵规、加强管理、执行责任制度和有效预防措施。"
     scopeNote := "不以事故是否发生替代措施有效性，也不审查任职资格。"
     externalFacts := ["职责身份、遵守所列规范及各项管理事实。"] },
   fun role compliance management system prevention =>
     match (role .director).or (role .manager), role .other with
     | .established, .established => .undetermined
     | .established, _ | _, .established => FactStatus.all [compliance, management, system, prevention]
     | _, _ => .undetermined⟩

theorem manager_duties (role : Principal → FactStatus) (h : role .manager = .established)
    (ho : role .other ≠ .established) (c m s p : FactStatus) :
    management.expected role c m s p = .established ↔
      c = .established ∧ m = .established ∧ s = .established ∧ p = .established := by
  unfold management
  cases hd : role .director <;> cases ht : role .other <;>
    simp_all [FactStatus.or, FactStatus.all, FactStatus.and_eq_established_iff]

theorem conflicting_role (c m s p : FactStatus) :
    management.expected (fun _ => .established) c m s p = .undetermined := by rfl

example (c m s p : FactStatus) :
    management.expected (fun _ => .negated) c m s p = .undetermined := by rfl

@[legal_model] def posting : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 33 "1"
         "煤矿企业应当对职工进行安全生产教育、培训；未经安全生产教育、培训的，不得上岗作业。"
     methods := [.literal]
     conclusion := "安全生产教育与培训均需完成，缺一即可认定本款上岗禁令适用。"
     scopeNote := "限煤矿企业职工，不判断特种作业资格。"
     externalFacts := ["职工身份、安全生产教育及培训经历。"] },
   fun employee education training => match employee with
    | .established => (education.and training).not
    | _ => .undetermined⟩

/-- 企业持证并不能消除职工个人的上岗障碍。 -/
theorem permit_no_substitute (prior education training : FactStatus) :
    (production.expected .established prior .established).2 = .negated ∧
    (posting.expected .established education training = .established ↔
      education = .negated ∨ training = .negated) := by
  constructor
  · rfl
  cases education <;> cases training <;> decide

theorem training_pending (e : FactStatus) (h : e ≠ .negated) :
    posting.expected .established e .undetermined = .undetermined := by
  cases e <;> simp_all [posting, FactStatus.and, FactStatus.not]

@[legal_model, legal_non_action] inductive Supplier where
  | mine -- 煤矿企业
  | trader -- 煤炭经营企业
  deriving DecidableEq, Repr

@[legal_model] def suppliers : LegalModel (List Supplier) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 43 "1"
         "煤矿企业和煤炭经营企业"
     methods := [.literal]
     conclusion := "任一类企业均受供煤质量要求约束。"
     scopeNote := "仅列本分句所指类别，不认定个案归属。"
     externalFacts := ["具体归属另核。"] },
   [.mine, .trader]⟩

@[legal_model] def suppliersMapping : LegalModel.EnumerationMapping suppliers :=
  { entries := [("煤矿企业", [.mine]), ("煤炭经营企业", [.trader])] }

/-- 同一供应者向用户供应的同一批煤。标准输入为适用的国家标准或行业标准的符合性。 -/
@[legal_model] structure Delivery where
  supplier : Supplier → FactStatus
  toUser : FactStatus
  standard : FactStatus
  grade : FactStatus
  price : FactStatus

@[legal_model] def quality : LegalModel (Delivery → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 43 "1"
         "煤矿企业和煤炭经营企业供应用户的煤炭质量应当符合国家标准或者行业标准，质级相符，质价相符。"
     methods := [.literal]
     conclusion := "供煤质量须同时符合适用标准、质级和质价要求。"
     scopeNote := "只核首句。适用标准冲突未解决时，标准符合性记为未定。"
     externalFacts := ["供方身份、向用户供煤、标准符合性和两种相符关系。"] },
   fun d => match ((d.supplier .mine).or (d.supplier .trader)).and d.toUser with
    | .established => FactStatus.all [d.standard, d.grade, d.price]
    | _ => .undetermined⟩

theorem trader_quality (s g p : FactStatus) :
    quality.expected ⟨(fun | .mine => .negated | .trader => .established), .established, s, g, p⟩ =
      .established ↔ s = .established ∧ g = .established ∧ p = .established := by
  change FactStatus.all [s, g, p] = .established ↔ _
  simp [FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model, legal_action] inductive Abuse where
  | mix -- 掺杂
  | adulterate -- 掺假
  | misrepresent -- 以次充好
  deriving DecidableEq, Repr

@[legal_model] def abuses : LegalModel (List Abuse) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 43 "2"
         "掺杂、掺假，以次充好"
     methods := [.literal]
     conclusion := "按并列禁令逐项核实，行为可以并存。"
     scopeNote := "仅列本分句所指类别，不认定个案归属。"
     externalFacts := ["具体归属另核。"] },
   [.mix, .adulterate, .misrepresent]⟩

@[legal_model] def abusesMapping : LegalModel.EnumerationMapping abuses :=
  { entries := [("掺杂", [.mix]), ("掺假", [.adulterate]), ("以次充好", [.misrepresent])] }

@[legal_model] def abuseActions : LegalModel (Abuse → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := abuses.reading.source
     methods := [.literal]
     conclusion := "掺杂和掺假均为实施行为，以次充好另含对质量的表示。"
     scopeNote := "共享动作只记抽象成分，具体禁行仍逐项区分。" },
   fun | .mix | .adulterate => [.conduct]
       | .misrepresent => [.conduct, .represent]⟩

@[legal_model] def restrictedSuppliers : LegalModel (List Supplier) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 43 "2"
         "煤矿企业和煤炭经营企业"
     methods := [.literal]
     conclusion := "任一类企业都受掺杂使假禁令约束。"
     scopeNote := "仅列本分句所指类别，不认定个案归属。"
     externalFacts := ["具体归属另核。"] },
   [.mine, .trader]⟩

@[legal_model] def restrictedSuppliersMapping : LegalModel.EnumerationMapping restrictedSuppliers :=
  { entries := [("煤矿企业", [.mine]), ("煤炭经营企业", [.trader])] }

@[legal_model] def prohibited : LegalModel ((Supplier → FactStatus) → (Abuse → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 43 "2"
         "煤矿企业和煤炭经营企业不得在煤炭中掺杂、掺假，以次充好。"
     methods := [.literal]
     conclusion := "两类企业有任一所列行为即触及禁令，无需先证明用户损失。"
     scopeNote := "不判断赔偿或行政处罚。"
     externalFacts := ["企业身份及三种行为。"] },
   fun role act => match (role .mine).or (role .trader) with
    | .established => (act .mix).or ((act .adulterate).or (act .misrepresent))
    | _ => .undetermined⟩

theorem abuse_clear_iff (role : Supplier → FactStatus) (act : Abuse → FactStatus)
    (h : (role .mine).or (role .trader) = .established) :
    prohibited.expected role act = .negated ↔
      act .mix = .negated ∧ act .adulterate = .negated ∧ act .misrepresent = .negated := by
  simp [prohibited, h, FactStatus.or_eq_negated_iff]

@[legal_model] def liableSuppliers : LegalModel (List Supplier) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 44 "1"
         "煤矿企业和煤炭经营企业"
     methods := [.literal]
     conclusion := "任一类企业均可能承担本条供煤赔偿责任。"
     scopeNote := "仅列本分句所指类别，不认定个案归属。"
     externalFacts := ["具体归属另核。"] },
   [.mine, .trader]⟩

@[legal_model] def liableSuppliersMapping : LegalModel.EnumerationMapping liableSuppliers :=
  { entries := [("煤矿企业", [.mine]), ("煤炭经营企业", [.trader])] }

@[legal_model] def compensation : LegalModel (Delivery → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 44 "1"
         "煤矿企业和煤炭经营企业供应用户的煤炭质量不符合国家标准或者行业标准，或者不符合合同约定，或者质级不符、质价不符，给用户造成损失的，应当依法给予赔偿。"
     methods := [.literal]
     conclusion := "标准、质级、质价任一不符或不符合合同，且该不符造成用户损失，才触发赔偿。"
     scopeNote := "合同不符输入为否含已确认无相关约定。仅核本条赔偿。"
     supporting := [⟨quality.reading.source, .relatedProvision, "复用供应对象与三项质量要求。"⟩]
     externalFacts := ["供煤事实、合同不符、由所查不符造成的用户损失。"] },
   fun d breach causedLoss =>
     match ((d.supplier .mine).or (d.supplier .trader)).and d.toUser with
     | .established =>
       let defect := (quality.expected d).not.or breach
       match defect, causedLoss with
       | .negated, .established => .undetermined
       | _, _ => defect.and causedLoss
     | _ => .undetermined⟩

theorem contract_alone (d : Delivery) (hq : quality.expected d = .established) (loss : FactStatus) :
    compensation.expected d .established loss = loss ∧
    compensation.expected d .negated .established = .undetermined := by
  unfold compensation
  cases h : ((d.supplier .mine).or (d.supplier .trader)).and d.toUser <;>
    simp [quality, h] at hq ⊢ <;> cases loss <;> simp [hq, FactStatus.not, FactStatus.or, FactStatus.and]

theorem supplier_unconfirmed (d : Delivery) (b l : FactStatus)
    (h : (d.supplier .mine).or (d.supplier .trader) ≠ .established) :
    compensation.expected d b l = .undetermined := by
  cases he : (d.supplier .mine).or (d.supplier .trader) <;> cases ht : d.toUser <;>
    simp_all [compensation, FactStatus.and]

@[legal_model] def work : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 52 "1"
         "任何单位或者个人需要在煤矿采区范围内进行可能危及煤矿安全的作业时，应当经煤矿企业同意，报煤炭管理部门批准，并采取安全措施后，方可进行作业。"
     methods := [.literal]
     conclusion := "先判采区与可能危险是否同时成立，再核作业前企业同意、部门批准和安全措施是否齐备。"
     scopeNote := "任何单位或个人拟作业。仅判三项是否均在作业前完成，不判断相互次序或罚则。"
     externalFacts := ["采区、可能危及安全、作业前同意、报煤炭管理部门获批及采取安全措施。"] },
   fun zone risk consent approved secured =>
     let trigger := zone.and risk
     (trigger, match trigger with
      | .established => FactStatus.all [consent, approved, secured]
      | _ => .undetermined)⟩

@[legal_model, legal_non_action] inductive Project where
  | publicWorks -- 公用工程
  | other -- 其他工程
  deriving DecidableEq, Repr

@[legal_model] def projects : LegalModel (List Project) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 52 "2"
         "公用工程或者其他工程"
     methods := [.literal]
     conclusion := "公用与其他工程均需核对施工前手续。"
     scopeNote := "仅列本分句所指类别，不认定个案归属。"
     externalFacts := ["具体归属另核。"] },
   [.publicWorks, .other]⟩

@[legal_model] def projectsMapping : LegalModel.EnumerationMapping projects :=
  { entries := [("公用工程", [.publicWorks]), ("其他工程", [.other])] }

@[legal_model] def construction : LegalModel (FactStatus → FactStatus → (Project → FactStatus) → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 52 "2"
         "在煤矿矿区范围内需要建设公用工程或者其他工程的，有关单位应当事先与煤矿企业协商并达成协议后，方可施工。"
     methods := [.literal]
     conclusion := "有关单位在矿区建设任一类工程，施工前须与煤矿企业协商并达成协议。"
     scopeNote := "分别输出地域和工程条件、有关单位手续是否齐备。两类互斥，同一工程双重肯定时待核。"
     externalFacts := ["有关单位、矿区范围、工程类别、施工前协商与达成协议。"] },
   fun unit area project consulted agreed =>
     let kind := match project .publicWorks, project .other with
       | .established, .established => FactStatus.undetermined
       | a, b => a.or b
     let trigger := area.and kind
     (trigger, match unit.and trigger with
      | .established => consulted.and agreed
      | _ => .undetermined)⟩

/-- 同一矿区工程，采区危险作业手续齐全也不能补足施工协议。 -/
theorem agreement_independent (kind : Project) (a : FactStatus) :
    work.expected .established .established .established .established .established =
      (.established, .established) ∧
    construction.expected .established .established (fun k => .ofBool (decide (k = kind)))
      .established a = (.established, a) := by
  cases kind <;> cases a <;> decide

theorem agreement_no_approval (c s : FactStatus) :
    construction.expected .established .established
      (fun | .publicWorks => .negated | .other => .established) .established .established =
      (.established, .established) ∧
    work.expected .established .established c .negated s = (.established, .negated) := by
  cases c <;> cases s <;> decide

theorem consent_pending (consent : FactStatus) :
    work.expected .established .established consent .established .established =
      (.established, consent) := by
  cases consent <;> rfl

theorem risk_pending (c a s : FactStatus) :
    work.expected .established .undetermined c a s = (.undetermined, .undetermined) ∧
    work.expected .negated .undetermined c a s = (.negated, .undetermined) := by
  exact ⟨rfl, rfl⟩

example (u c a : FactStatus) :
    construction.expected u .established (fun _ => .established) c a =
      (.undetermined, .undetermined) := by cases u <;> rfl

-- 分别遗漏安全措施、事先协商或质价要求都会改变判断。
example : work.expected .established .established .established .established .negated =
    (.established, .negated) := by rfl

example : construction.expected .established .established
    (fun | .publicWorks => .established | .other => .negated) .negated .established =
    (.established, .negated) := by rfl

example : compensation.expected
    ⟨(fun | .mine => .established | .trader => .negated), .established,
     .established, .established, .negated⟩ .negated .established = .established := by rfl

-- 独立核对各引句的条款定位。仅改变条号不会改变规则计算，需单独捕获错引。
example :
    [land.reading.source,
     production.reading.source,
     kinds.reading.source,
     protection.reading.source,
     principals.reading.source,
     management.reading.source,
     posting.reading.source,
     suppliers.reading.source,
     quality.reading.source,
     abuses.reading.source,
     restrictedSuppliers.reading.source,
     prohibited.reading.source,
     liableSuppliers.reading.source,
     compensation.reading.source,
     work.reading.source,
     projects.reading.source,
     construction.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(18, "1"), (20, "1"), (21, "1"), (21, "1"), (32, "1"), (32, "1"), (33, "1"),
     (43, "1"), (43, "1"), (43, "2"), (43, "2"), (43, "2"), (44, "1"), (44, "1"),
     (52, "1"), (52, "2"), (52, "2")] := by decide

end CnLaw.Semantics.CoalLaw.ProductionTrade

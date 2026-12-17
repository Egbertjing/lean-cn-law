-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Organization
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender.Submission

/-! 政府采购当事人：采购人、供应商、采购代理机构（GPL 14–21、25，GPR 11–16）。
组织形式复用 `Route.organized`（GPL 18）；这里补委托链闸门（GPL 19–20、GPR 12、16）
合规闸门（不判民事效力）与当事人行为禁令（GPL 25、GPR 11、14）。是否"指定""串通""不正当"均为外部认定。 -/
namespace RuleGauge.Party

open RuleGauge.Route (Buyer Catalogue Practice organized)

/-- GPL 14：当事人列名三类；`other` 承接条文的"等"。宣示性定义，不单独判定。 -/
@[legal_model, legal_non_action] inductive Role where
  | buyer | supplier | agency | other
  deriving DecidableEq, Repr

/-- GPL 15：采购人 = 国家机关、事业单位、团体组织，且该次采购属依法进行的政府采购
（范围由 `Route.Scope.covered` 判定后作为 `covered` 输入）。 -/
@[legal_model] def isPurchaser (b : Buyer) (covered : Bool) : Bool := b != .other && covered

theorem purchaser_iff (b : Buyer) (c : Bool) :
    isPurchaser b c = true ↔ b ≠ .other ∧ c = true := by
  cases b <;> simp [isPurchaser]

/-- GPL 21：供应商 = 向采购人提供货物、工程或服务的法人、其他组织或自然人。
联合体不在三类之列，靠 GPL 24"以一个供应商的身份"进入（见 `Party.Joint`）。 -/
@[legal_model] def isSupplier (p : Tender.Person) (provides : Bool) : Bool := p != .outside && provides

theorem supplier_forms (p : Tender.Person) :
    isSupplier p true = true ↔ p = .legalEntity ∨ p = .otherOrganization ∨ p = .natural := by
  cases p <;> simp [isSupplier]

/-- GPL 16、GPR 12：集中采购机构与集中采购机构以外的（社会）代理机构。 -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Agent where
  | center | social
  deriving DecidableEq, Repr

@[legal_model] def Agent.practice : Agent → Practice
  | .center => .center
  | .social => .otherAgent

/-- GPL 19–20、GPR 16：委托代理协议。`imposed` = 有单位或个人为采购人指定代理机构
（GPL 19 第2句，外部事实）；`term = some (start, stop)` 表示 [start, stop)。 -/
@[legal_model] structure Mandate where
  agent : Agent
  signed : Bool
  imposed : Bool
  scope : List Nat
  powers : List Nat
  term : Option (Nat × Nat)
  deriving Repr

/-- GPR 16 第1句：协议须明确范围、权限和期限；GPL 20：须签订。 -/
@[legal_model] def Mandate.specified (m : Mandate) : Bool :=
  m.signed && !m.scope.isEmpty && !m.powers.isEmpty && m.term.isSome

/-- 代理机构的一次代理行为。`redelegated` = 将该事项转委托他人。 -/
@[legal_model] structure AgentAct where
  task : Nat
  power : Nat
  day : Nat
  redelegated : Bool
  deriving Repr

/-- GPR 16 第2句：代理机构不得超越代理权限（范围、权限、期限三维）。 -/
@[legal_model] def Mandate.covers (m : Mandate) (a : AgentAct) : Bool :=
  m.scope.contains a.task && m.powers.contains a.power &&
    m.term.any (fun t => decide (t.1 ≤ a.day ∧ a.day < t.2))

/-- GPL 18–20、GPR 12、16 合规闸门：一次代理行为是否符合这些条文的义务性要求。
组织形式按 `Route.organized`；集中采购机构代理目录内项目时不得转委托（GPR 12 第2款末句）；
有单位或个人指定代理机构即违反 GPL 19；协议未签订或未明确范围、权限、期限即不符合
GPL 20、GPR 16 第1句。结论只是"合规与否"，条文没有规定代理行为或委托因此无效，
不是民事效力结论。社会代理机构的转委托不在 GPR 12 射程内，只受协议范围约束。 -/
@[legal_model] def actCompliant (cat : Catalogue) (unitSpecial approved : Bool) (m : Mandate) (a : AgentAct) : Bool :=
  organized cat unitSpecial approved m.agent.practice && !m.imposed &&
    m.specified && m.covers a &&
    !(m.agent == .center && cat != .outside && a.redelegated)

/-- GPL 18 + GPR 12：通用目录项目只能落到集中采购机构，且该机构不能再转出去。
因此目录内通用项目既不能直接、也不能经转委托到达社会代理机构。 -/
theorem general_center_only (u ap : Bool) (m : Mandate) (a : AgentAct)
    (h : actCompliant .general u ap m a = true) : m.agent = .center ∧ a.redelegated = false := by
  cases hm : m.agent <;> simp_all [actCompliant, organized, Agent.practice]

/-- 现有 `Route.organized` 对部门集中采购目录项目不允许任何代理机构。GPL 18 只说
"应当实行部门集中采购"，未规定部门可否再委托代理机构执行：此处是法条空白，
现模型取了最严读法。 -/
theorem departmental_no_agent (u ap : Bool) (x : Agent) :
    organized .departmental u ap x.practice = false := by
  cases x <;> simp [organized, Agent.practice]

/-- GPL 19 第2句：被指定的委托不合规（不是"无效"）。 -/
theorem imposed_noncompliant (c : Catalogue) (u ap : Bool) (m : Mandate) (a : AgentAct)
    (h : m.imposed = true) : actCompliant c u ap m a = false := by
  simp [actCompliant, h]

theorem outside_scope (c : Catalogue) (u ap : Bool) (m : Mandate) (a : AgentAct)
    (h : a.task ∉ m.scope) : actCompliant c u ap m a = false := by
  simp [actCompliant, Mandate.covers, h]

theorem after_term (c : Catalogue) (u ap : Bool) (m : Mandate) (a : AgentAct) (s e : Nat)
    (ht : m.term = some (s, e)) (h : e ≤ a.day) : actCompliant c u ap m a = false := by
  simp [actCompliant, Mandate.covers, ht]
  omega

/-- GPR 16 第1句：协议未明确期限的不合规（不是"无效"）。 -/
theorem no_term_noncompliant (c : Catalogue) (u ap : Bool) (m : Mandate) (a : AgentAct)
    (h : m.term = none) : actCompliant c u ap m a = false := by
  simp [actCompliant, Mandate.specified, h]

/-- 扩大委托范围不会让原本合规的行为变得不合规（范围单调）。 -/
theorem scope_extension (c : Catalogue) (u ap : Bool) (m : Mandate) (a : AgentAct)
    (xs : List Nat) (h : actCompliant c u ap m a = true) :
    actCompliant c u ap {m with scope := xs ++ m.scope} a = true := by
  simp [actCompliant, Mandate.specified, Mandate.covers] at h ⊢
  grind

/-- GPR 11 第2句的利益类型。`purchaseRelated` = 与本次采购有关（即采购标的本身）。 -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Benefit where
  | gift | kickback | goodsOrService (purchaseRelated : Bool)
  deriving DecidableEq, Repr

/-- GPR 11 第2句：采购人向供应商索要或接受。索要、接受各自独立成立；赠品、回扣
不问是否与采购有关，其他商品服务以"与采购无关"为限。 -/
@[legal_model] def buyerTakes (solicited accepted : Bool) : Benefit → Bool
  | .goodsOrService related => (solicited || accepted) && !related
  | _ => solicited || accepted

theorem solicitation_suffices (b : Benefit) (h : ∀ r, b ≠ .goodsOrService r) :
    buyerTakes true false b = true := by
  cases b with
  | goodsOrService r => exact absurd rfl (h r)
  | gift => rfl
  | kickback => rfl

theorem subject_matter_not_benefit (s a : Bool) :
    buyerTakes s a (.goodsOrService true) = false := by
  simp [buyerTakes]

/-- GPR 14：代理机构及其工作人员的禁止行为。宴请、旅游、娱乐与费用报销限于
采购人或供应商一方；礼品、现金、有价证券条文未限来源。 -/
@[legal_model] structure AgencyConduct where
  improperAcquisition : Bool
  maliciousCollusion : Bool
  hostedBy : List Role
  giftsFrom : List Role
  personalCostsBilledTo : List Role
  deriving Repr

@[legal_model] def counterpart (r : Role) : Bool := r == .buyer || r == .supplier

@[legal_model] def AgencyConduct.clean (c : AgencyConduct) : Bool :=
  !c.improperAcquisition && !c.maliciousCollusion && !c.hostedBy.any counterpart &&
    c.giftsFrom.isEmpty && !c.personalCostsBilledTo.any counterpart

theorem gift_any_source (c : AgencyConduct) (r : Role) (h : r ∈ c.giftsFrom) :
    c.clean = false := by
  cases hg : c.giftsFrom with
  | nil => simp [hg] at h
  | cons _ _ => simp [AgencyConduct.clean, hg]

/-- 字面空档：第三方（非采购人、供应商）组织的宴请不在 GPR 14 第2句列举内。 -/
theorem third_party_hosting (c : AgencyConduct) :
    ({c with hostedBy := [.other]}).clean = ({c with hostedBy := []}).clean := by
  have o : counterpart .other = false := by decide
  simp [AgencyConduct.clean, o]

/-- GPL 25 第2句点名的受贿对象。竞争性磋商小组不在列名之中。 -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Target where
  | buyer | agency | tenderPanel | negotiationPanel | inquiryPanel | consultationPanel | other
  deriving DecidableEq, Repr

@[legal_model] def Target.named : Target → Bool
  | .consultationPanel | .other => false
  | _ => true

/-- GPL 25 第2句：供应商以行贿或其他不正当手段谋取中标、成交。
`otherImproper` 为"其他不正当手段"的外部定性。 -/
@[legal_model] def supplierImproper (bribed : List Target) (otherImproper : Bool) : Bool :=
  bribed.any Target.named || otherImproper

/-- 向磋商小组成员行贿只能经"其他不正当手段"兜底条款进入，需要外部定性。 -/
theorem consultation_needs_characterization :
    supplierImproper [.consultationPanel] false = false ∧
      supplierImproper [.consultationPanel] true = true := by decide

theorem named_bribe_suffices (xs : List Target) (t : Target) (m : t ∈ xs)
    (h : t.named = true) (o : Bool) : supplierImproper xs o = true := by
  simp only [supplierImproper, Bool.or_eq_true, List.any_eq_true]
  exact Or.inl ⟨t, m, h⟩

end RuleGauge.Party

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Party.Actors

attribute [legal_auxiliary "承接未被列举的角色，避免将开放条款闭合。"] RuleGauge.Party.Role.other
@[legal_model] def roleTerms : CnLaw.LegalModel (List RuleGauge.Party.Role) :=
  ⟨{ source := ⟨⟨.registered "cn_05_032", "2014-08-31", 14, "条文"⟩,
      "第十四条政府采购当事人是指在政府采购活动中享有权利和承担义务的各类主体，包括采购人、供应商和采购代理机构等。"⟩
     methods := [.literal, .systematic]
     conclusion := "当事人条文用“等”字，其他角色须独立核实。"
     scopeNote := "GPL-014，仅列举下表所对应的原文术语。" },
   [.buyer, .supplier, .agency]⟩

@[legal_model] def roleTermsMapping : CnLaw.LegalModel.EnumerationMapping roleTerms where
  entries := [
    ("采购人", [.buyer]),
    ("供应商", [.supplier]),
    ("采购代理机构", [.agency])]

@[legal_model] def ruleGPL015 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 15, "条文"⟩,
      "采购人是指依法进行政府采购的国家机关、事业单位、团体组织。"⟩
    methods := [.literal, .systematic]
    conclusion := "采购人限国家机关、事业单位、团体组织且属依法进行的政府采购"
    scopeNote := "仅剩判断：主体是否属国家机关、事业单位、团体组织（事实认定）；是否依法进行政府采购由Route.Scope判定后输入" }
  @RuleGauge.Party.isPurchaser

@[legal_model] def ruleGPL021 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 21, "条文"⟩,
      "供应商是指向采购人提供货物、工程或者服务的法人、其他组织或者自然人。"⟩
    methods := [.literal, .systematic]
    conclusion := "法人、其他组织、自然人三类供应商"
    scopeNote := "仅剩判断：是否向采购人提供货物、工程或服务、主体属何种组织形式（事实认定）；联合体经GPL-024进入" }
  @RuleGauge.Party.isSupplier

@[legal_model] def ruleGPL018 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 18, "条文"⟩,
      "采购人采购纳入集中采购目录的政府采购项目，必须委托集中采购机构代理采购；采购未纳入集中采购目录的政府采购项目，可以自行采购，也可以委托集中采购机构在委托的范围内代理采购。纳入集中采购目录属于通用的政府采购项目的，应当委托集中采购机构代理采购；属于本部门、本系统有特殊要求的项目，应当实行部门集中采购；属于本单位有特殊要求的项目，经省级以上人民政府批准，可以自行采购。"⟩
    methods := [.literal, .systematic]
    conclusion := "目录内外组织形式、集中采购机构代理与单位自行采购例外"
    scopeNote := "仅剩判断：项目是否属通用项目、本部门本系统或本单位是否有特殊要求（事实与判断）；部门集中采购项目可否再委托代理机构法无明文，现模型取最严读法"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 19, "条文"⟩,
      "采购人可以委托集中采购机构以外的采购代理机构，在委托的范围内办理政府采购事宜。采购人有权自行选择采购代理机构，任何单位和个人不得以任何方式为采购人指定采购代理机构。"⟩, .relatedProvision, "在委托范围内代理及任何单位个人不得指定代理机构"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 12, "条文"⟩,
      "政府采购法所称采购代理机构，是指集中采购机构和集中采购机构以外的采购代理机构。集中采购机构是设区的市级以上人民政府依法设立的非营利事业法人，是代理集中采购项目的执行机构。集中采购机构应当根据采购人委托制定集中采购项目的实施方案，明确采购规程，组织政府采购活动，不得将集中采购项目转委托。集中采购机构以外的采购代理机构，是从事采购代理业务的社会中介机构。"⟩, .companionNorm, "代理机构两类定义与集中采购机构不得转委托"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 16, "条文"⟩,
      "政府采购法第二十条规定的委托代理协议，应当明确代理采购的范围、权限和期限等具体事项。采购人和采购代理机构应当按照委托代理协议履行各自义务，采购代理机构不得超越代理权限。"⟩, .companionNorm, "协议明确范围权限期限且代理机构不得越权"⟩] }
  (
    @RuleGauge.Party.Agent.practice,
    @RuleGauge.Party.actCompliant)

@[legal_model] def ruleGPL020 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 20, "条文"⟩,
      "采购人依法委托采购代理机构办理采购事宜的，应当由采购人与采购代理机构签订委托代理协议，依法确定委托代理的事项，约定双方的权利义务。"⟩
    methods := [.literal, .systematic]
    conclusion := "委托代理协议须签订并确定事项"
    scopeNote := "仅剩判断：双方权利义务的约定是否充分；只判是否合规，不判委托效力"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 16, "条文"⟩,
      "政府采购法第二十条规定的委托代理协议，应当明确代理采购的范围、权限和期限等具体事项。采购人和采购代理机构应当按照委托代理协议履行各自义务，采购代理机构不得超越代理权限。"⟩, .companionNorm, "协议明确范围权限期限且代理机构不得越权"⟩] }
  @RuleGauge.Party.Mandate.specified

@[legal_model] def ruleGPR016 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 16, "条文"⟩,
      "政府采购法第二十条规定的委托代理协议，应当明确代理采购的范围、权限和期限等具体事项。采购人和采购代理机构应当按照委托代理协议履行各自义务，采购代理机构不得超越代理权限。"⟩
    methods := [.literal, .systematic]
    conclusion := "协议明确范围权限期限且代理机构不得越权"
    scopeNote := "仅剩判断：采购人与代理机构是否按协议履行各自义务（事实认定）；只判是否合规，条文未规定协议缺项或越权行为的民事效力" }
  @RuleGauge.Party.Mandate.covers

@[legal_model] def ruleGPR011 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 11, "条文"⟩,
      "采购人在政府采购活动中应当维护国家利益和社会公共利益，公正廉洁，诚实守信，执行政府采购政策，建立政府采购内部管理制度，厉行节约，科学合理确定采购需求。采购人不得向供应商索要或者接受其给予的赠品、回扣或者与采购无关的其他商品、服务。"⟩
    methods := [.literal, .systematic]
    conclusion := "采购人内部制度与不得索要接受赠品回扣及无关商品服务"
    scopeNote := "仅剩判断：维护公益、公正廉洁、诚实守信、厉行节约等宣示部分、采购需求是否科学合理、商品服务是否“与采购无关”（事实认定）" }
  @RuleGauge.Party.buyerTakes

@[legal_model] def ruleGPL025 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 25, "条文"⟩,
      "政府采购当事人不得相互串通损害国家利益、社会公共利益和其他当事人的合法权益；不得以任何手段排斥其他供应商参与竞争。供应商不得以向采购人、采购代理机构、评标委员会的组成人员、竞争性谈判小组的组成人员、询价小组的组成人员行贿或者采取其他不正当手段谋取中标或者成交。采购代理机构不得以向采购人行贿或者采取其他不正当手段谋取非法利益。"⟩
    methods := [.literal, .systematic]
    conclusion := "当事人串通、排斥竞争与行贿禁止"
    scopeNote := "仅剩判断：是否相互串通并损害国家利益、社会公共利益或其他当事人合法权益、是否排斥其他供应商、是否属“其他不正当手段”（事实定性）；代理机构向评审小组行贿、供应商向磋商小组行贿不在列名内，只能经兜底条款（agency_panel_gap）；供应商向磋商小组的评审专家行贿的处罚默认无明文不罚，向小组中的采购人代表行贿属GPL-077(四)向采购人行贿、照罚（supplierBriberyPunishable 的 buyerRep，律师清单第14条）" }
  (
    @RuleGauge.Party.counterpart,
    @RuleGauge.Party.Target.named,
    @RuleGauge.Party.supplierImproper)

@[legal_model] def ruleGPR014 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 14, "条文"⟩,
      "采购代理机构不得以不正当手段获取政府采购代理业务，不得与采购人、供应商恶意串通操纵政府采购活动。采购代理机构工作人员不得接受采购人或者供应商组织的宴请、旅游、娱乐，不得收受礼品、现金、有价证券等，不得向采购人或者供应商报销应当由个人承担的费用。"⟩
    methods := [.literal, .systematic]
    conclusion := "代理机构及工作人员禁止行为清单"
    scopeNote := "仅剩判断：是否以不正当手段获取代理业务、是否与采购人供应商恶意串通（事实定性）；第三方组织的宴请字面未覆盖（third_party_hosting）" }
  @RuleGauge.Party.AgencyConduct.clean

end RuleGauge.Sources.Party.Actors

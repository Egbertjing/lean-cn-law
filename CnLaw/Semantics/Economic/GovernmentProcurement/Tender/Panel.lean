-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender.Call
namespace RuleGauge.Tender

/-- Amount is in yuan. For prices carrying cents compare in the original unit
    before conversion. The trigger depends on budget, not on the lowest bid. -/
@[legal_model] structure Risk where
  budgetYuan : Nat
  complex : Bool
  majorImpact : Bool
  deriving Repr

@[legal_model] def panelMin (r : Risk) : Nat :=
  if r.budgetYuan ≥ 10000000 || r.complex || r.majorImpact then 7 else 5

@[legal_model] def expertMin (total : Nat) := (2 * total + 2) / 3

@[legal_model] def panelArithmetic (r : Risk) (total experts : Nat) : Bool :=
  total ≥ panelMin r && total % 2 == 1 && experts ≤ total && 3 * experts ≥ 2 * total

theorem exactRounding (n k : Nat) : expertMin n ≤ k ↔ 2*n ≤ 3*k := by
  unfold expertMin
  omega

theorem feasiblePanel (r : Risk) (n : Nat)
    (h : panelMin r ≤ n) (odd : n % 2 = 1) :
    panelArithmetic r n (expertMin n) = true ∧
    ∀ k, panelArithmetic r n k = true → expertMin n ≤ k := by
  constructor
  · simp [panelArithmetic, expertMin, h, odd] <;> grind
  · intro k hk
    simp [panelArithmetic] at hk
    exact (exactRounding n k).mpr hk.2

theorem largeRequiresFive (r : Risk) (n e : Nat) (large : 10000000 ≤ r.budgetYuan)
    (valid : panelArithmetic r n e = true) : 7 ≤ n ∧ 5 ≤ e := by
  simp [panelArithmetic, panelMin, large] at valid
  omega

/-- The common implementation floor(2n/3) is insufficient exactly at
    nonmultiples of 3. This is an unbounded family of faulty implementations. -/
theorem truncationGap (r : Risk) (n : Nat) (size : panelMin r ≤ n) (odd : n % 2 = 1) :
    panelArithmetic r n (2*n/3) = false ↔ n % 3 ≠ 0 := by
  simp [panelArithmetic, size, odd]
  omega

theorem amountEdge :
    panelArithmetic ⟨9999999,false,false⟩ 5 4 = true ∧
    panelArithmetic ⟨10000000,false,false⟩ 5 4 = false ∧
    panelArithmetic ⟨10000000,false,false⟩ 7 4 = false ∧
    panelArithmetic ⟨10000000,false,false⟩ 7 5 = true := by decide +kernel

@[legal_model] structure Appointment where
  specialist : Bool
  randomImpractical : Bool
  approvedByBudgetUnit : Bool
  correctField : Bool
  deriving Repr

@[legal_model] def exception48 (r : Risk) (a : Appointment) :=
  r.complex && a.specialist && a.randomImpractical && a.approvedByBudgetUnit && a.correctField

/-- Only buyer representatives and experts occur here. agencyStaff means
    employees of the agency acting on this very project. -/
@[legal_model] structure Member where
  ident : Nat
  expert : Bool
  localUnit : Bool
  agencyStaff : Bool
  randomFiscalPool : Bool
  selection : Option Appointment
  deriving Repr

@[legal_model] def memberOK (r : Risk) (m : Member) : Bool :=
  !m.agencyStaff && (!m.expert ||
    match m.selection with
    | some a => exception48 r a
    | none => !m.localUnit && m.randomFiscalPool)

@[legal_model] def panel (r : Risk) (ms : List Member) (chair : Nat) : Bool :=
  decide (ms.map Member.ident).Nodup && ms.all (memberOK r) &&
  ms.any (fun m => !m.expert) && ms.any (fun m => m.ident == chair && m.expert) &&
  panelArithmetic r ms.length (ms.filter Member.expert).length

theorem noAgency (r : Risk) (ms : List Member) (chair : Nat) (m : Member)
    (ok : panel r ms chair = true) (mem : m ∈ ms) : m.agencyStaff = false := by
  simp only [panel, Bool.and_eq_true, List.all_eq_true] at ok
  have h := ok.1.1.1.2 m mem
  simp [memberOK] at h
  exact h.1

theorem ownUnitNeedsException (r : Risk) (m : Member)
    (h : memberOK r m = true) (expert : m.expert = true) (staff : m.localUnit = true) :
    ∃ a, m.selection = some a ∧ exception48 r a = true := by
  cases e : m.selection <;> simp [memberOK, e, expert, staff] at h ⊢
  exact h.2

@[legal_model] def organiser (duties : List Nat) (chairBuyer backgroundGiven limitedNeutralWritten
    reviewRefused refusalReported : Bool) :=
  hasFields (fieldsThrough 10) duties && !chairBuyer && (!backgroundGiven || limitedNeutralWritten)
    && (!reviewRefused || refusalReported)

@[legal_model] def panelDuties (duties : List Nat) (independent directAward delegatedByBuyer : Bool) :=
  independent && hasFields (fieldsThrough 5) duties && (!directAward || delegatedByBuyer)

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive PanelAction where
  | continueEvaluation | replaceAndRecord | stopSealAndRebuild
  deriving DecidableEq, Repr

@[legal_model] def interruption (deficient canRestore : Bool) : PanelAction :=
  if !deficient then .continueEvaluation
  else if canRestore then .replaceAndRecord else .stopSealAndRebuild

@[legal_model] def retainOldOpinion (a : PanelAction) (replaced : Bool) : Bool :=
  match a with
  | .continueEvaluation => true
  | .replaceAndRecord => !replaced
  | .stopSealAndRebuild => false

theorem noCarryForward (replaced : Bool) :
    retainOldOpinion (interruption true false) replaced = false := rfl

@[legal_model] def report (signedRecords : Bool) (items : List Nat) := signedRecords && hasFields (fieldsThrough 6) items

theorem organiserNotBuyerChair (duties : List Nat) (g n r f : Bool) :
    organiser duties true g n r f = false := by simp [organiser]

theorem noDirectAwardWithoutMandate (duties : List Nat) (independent : Bool) :
    panelDuties duties independent true false = false := by simp [panelDuties]

theorem reportComplete (items : List Nat) :
    report true items = true ↔ ∀ i ∈ fieldsThrough 6, i ∈ items := by
  simp [report, fieldsComplete]

/-- Disagreement on a joint question and signatures on the resulting report
    are different records. No imputation of a missing vote. -/
@[legal_model] def majority (yes no total : Nat) : Option Bool :=
  if yes + no != total || yes == no then none else some (yes > no)

@[legal_model] def assentsToReport (disagrees signed reason : Bool) := !(disagrees && signed && reason)

theorem completeOddVote (yes no : Nat) (odd : (yes+no) % 2 = 1) :
    majority yes no (yes+no) = some true ↔ no < yes := by
  have ne : yes ≠ no := by omega
  simp [majority, ne]

@[legal_model] def confidentiality (listPremature irrelevantStaff recordsLeaked : Bool) :=
  !(listPremature || irrelevantStaff || recordsLeaked)

end RuleGauge.Tender

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Tender.Panel

@[legal_model] def ruleMOF87047 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 47, "条文"⟩,
      "评标委员会由采购人代表和评审专家组成，成员人数应当为5人以上单数，其中评审专家不得少于成员总数的三分之二。采购项目符合下列情形之一的，评标委员会成员人数应当为7人以上单数：（一）采购预算金额在1000万元以上；（二）技术复杂；（三）社会影响较大。评审专家对本单位的采购项目只能作为采购人代表参与评标，本办法第四十八条第二款规定情形除外。采购代理机构工作人员不得参加由本机构代理的政府采购项目的评标。评标委员会成员名单在评标结果公告前应当保密。"⟩
    methods := [.literal, .systematic]
    conclusion := "金额人数比例角色名单与保密"
    scopeNote := "仅剩判断：项目是否\"技术复杂\"、\"社会影响较大\""
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 86, "条文"⟩,
      "本办法所称的“以上”、“以下”、“内”、“以内”，包括本数；所称的“不足”，不包括本数。"⟩, .relatedProvision, "含本数与不足边界实例"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 66, "条文"⟩,
      "采购人、采购代理机构应当采取必要措施，保证评标在严格保密的情况下进行。除采购人代表、评标现场组织人员外，采购人的其他工作人员以及与评标工作无关的人员不得进入评标现场。有关人员对评标情况以及在评标过程中获悉的国家秘密、商业秘密负有保密责任。"⟩, .relatedProvision, "评标现场准入：评委、采购人代表、现场组织人员可进；采购人其他工作人员一律不得进入，与评标无关人员不得进入；有一人不得进入即违反"⟩] }
  (
    @RuleGauge.Tender.panelMin,
    @RuleGauge.Tender.expertMin,
    @RuleGauge.Tender.panelArithmetic,
    @RuleGauge.Tender.panel,
    @RuleGauge.Tender.confidentiality)

@[legal_model] def ruleMOF87048 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 48, "条文"⟩,
      "采购人或者采购代理机构应当从省级以上财政部门设立的政府采购评审专家库中，通过随机方式抽取评审专家。对技术复杂、专业性强的采购项目，通过随机方式难以确定合适评审专家的，经主管预算单位同意，采购人可以自行选定相应专业领域的评审专家。"⟩
    methods := [.literal, .systematic]
    conclusion := "抽取与专业例外边界"
    scopeNote := "仅剩判断：项目是否\"技术复杂、专业性强\"、随机方式是否\"难以确定合适\"专家；抽取是否随机为事实输入" }
  (
    @RuleGauge.Tender.exception48,
    @RuleGauge.Tender.memberOK)

@[legal_model] def ruleMOF87045 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 45, "条文"⟩,
      "采购人或者采购代理机构负责组织评标工作，并履行下列职责：（一）核对评审专家身份和采购人代表授权函，对评审专家在政府采购活动中的职责履行情况予以记录，并及时将有关违法违规行为向财政部门报告；（二）宣布评标纪律；（三）公布投标人名单，告知评审专家应当回避的情形；（四）组织评标委员会推选评标组长，采购人代表不得担任组长；（五）在评标期间采取必要的通讯管理措施，保证评标活动不受外界干扰；（六）根据评标委员会的要求介绍政府采购相关政策法规、招标文件；（七）维护评标秩序，监督评标委员会依照招标文件规定的评标程序、方法和标准进行独立评审，及时制止和纠正采购人代表、评审专家的倾向性言论或者违法违规行为；（八）核对评标结果，有本办法第六十四条规定情形的，要求评标委员会复核或者书面说明理由，评标委员会拒绝的，应予记录并向本级财政部门报告；（九）评审工作完成后，按照规定向评审专家支付劳务报酬和异地评审差旅费，不得向评审专家以外的其他人员支付评审劳务报酬；（十）处理与评标有关的其他事项。采购人可以在评标前说明项目背景和采购需求，说明内容不得含有歧视性、倾向性意见，不得超出招标文件所述范围。说明应当提交书面材料，并随采购文件一并存档。"⟩
    methods := [.literal, .systematic]
    conclusion := "十项职责与组长说明等"
    scopeNote := "仅剩判断：通讯管理措施是否\"必要\"、违法行为报告与制止是否\"及时\"、背景说明是否含\"歧视性、倾向性\"意见或超出招标文件范围" }
  @RuleGauge.Tender.organiser

@[legal_model] def ruleMOF87046 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 46, "条文"⟩,
      "评标委员会负责具体评标事务，并独立履行下列职责：（一）审查、评价投标文件是否符合招标文件的商务、技术等实质性要求；（二）要求投标人对投标文件有关事项作出澄清或者说明；（三）对投标文件进行比较和评价；（四）确定中标候选人名单，以及根据采购人委托直接确定中标人；（五）向采购人、采购代理机构或者有关部门报告评标中发现的违法行为。"⟩
    methods := [.literal, .systematic]
    conclusion := "独立履职及直接定标授权"
    scopeNote := "仅剩判断：评标委员会是否\"独立\"履职、审查评价的实质质量" }
  @RuleGauge.Tender.panelDuties

@[legal_model] def ruleMOF87049 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 49, "条文"⟩,
      "评标中因评标委员会成员缺席、回避或者健康等特殊原因导致评标委员会组成不符合本办法规定的，采购人或者采购代理机构应当依法补足后继续评标。被更换的评标委员会成员所作出的评标意见无效。无法及时补足评标委员会成员的，采购人或者采购代理机构应当停止评标活动，封存所有投标文件和开标、评标资料，依法重新组建评标委员会进行评标。原评标委员会所作出的评标意见无效。采购人或者采购代理机构应当将变更、重新组建评标委员会的情况予以记录，并随采购文件一并存档。"⟩
    methods := [.literal, .systematic]
    conclusion := "及时补足与封存重组旧意见失效"
    scopeNote := "仅剩判断：\"等\"字之外的原因是否属\"特殊原因\"、能否\"及时\"补足" }
  (
    @RuleGauge.Tender.interruption,
    @RuleGauge.Tender.retainOldOpinion)

@[legal_model] def ruleMOF87058 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 58, "条文"⟩,
      "评标委员会根据全体评标成员签字的原始评标记录和评标结果编写评标报告。评标报告应当包括以下内容：（一）招标公告刊登的媒体名称、开标日期和地点；（二）投标人名单和评标委员会成员名单；（三）评标方法和标准；（四）开标记录和评标情况及说明，包括无效投标人名单及原因；（五）评标结果，确定的中标候选人名单或者经采购人委托直接确定的中标人；（六）其他需要说明的情况，包括评标过程中投标人根据评标委员会要求进行的澄清、说明或者补正，评标委员会成员的更换等。"⟩
    methods := [.literal, .systematic]
    conclusion := "签名及六类信息完整性"
    scopeNote := "仅剩判断：第6项\"其他需要说明的情况\"的范围；原始记录为事实输入" }
  @RuleGauge.Tender.report

@[legal_model] def ruleMOF87061 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 61, "条文"⟩,
      "评标委员会成员对需要共同认定的事项存在争议的，应当按照少数服从多数的原则作出结论。持不同意见的评标委员会成员应当在评标报告上签署不同意见及理由，否则视为同意评标报告。"⟩
    methods := [.literal, .systematic]
    conclusion := "多数结论与异议签字分离"
    scopeNote := "仅剩判断：无；弃权或缺票怎么计原文未写，默认按表达意见的赞成、反对票比较（相等待定，问法正反结论一致），律师清单第87条，reading 可切全体过半数或待定" }
  (
    @RuleGauge.Tender.majority,
    @RuleGauge.Tender.assentsToReport)

end RuleGauge.Sources.Tender.Panel

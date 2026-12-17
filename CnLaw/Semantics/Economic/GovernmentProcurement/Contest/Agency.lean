-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Experts

/-! 财库〔2018〕2号。名录、从业条件与项目委托是相互独立的检查。 -/
namespace RuleGauge.Contest

@[legal_model] def agencyRulesFrom (ymd : Nat) := decide (20180301 ≤ ymd)
@[legal_model] def socialAgency (central intermediary commissioned : Bool) :=
  !central && intermediary && commissioned

theorem centre_excluded (i c : Bool) : socialAgency true i c = false := rfl

@[legal_model] structure AgencyFile where
  registrationProvince : Nat
  filingProvince : Nat
  agencyInformation : Bool
  personnelProof : Bool
  internalRules : Bool
  usesOwnVenue : Bool
  venueAndEquipmentFiled : Bool
  localDocuments : Bool
  accuracyUndertaken : Bool
  deriving Repr

@[legal_model] def AgencyFile.complete (f : AgencyFile) : Bool :=
  f.agencyInformation && f.personnelProof && f.internalRules &&
  (!f.usesOwnVenue || f.venueAndEquipmentFiled) && f.localDocuments && f.accuracyUndertaken

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Registration where
  | wrongProvince | completeMaterials | checkLegibility | grantAccess
  deriving Repr, DecidableEq

@[legal_model] def registerAgency (f : AgencyFile) (clear : Bool) : Registration :=
  if f.filingProvince ≠ f.registrationProvince then .wrongProvince
  else if !f.complete then .completeMaterials
  else if !clear then .checkLegibility else .grantAccess

theorem registration_gate (f : AgencyFile) (c : Bool) :
    registerAgency f c = .grantAccess ↔
      f.filingProvince = f.registrationProvince ∧ f.complete = true ∧ c = true := by
  unfold registerAgency
  split <;> simp_all
  split <;> simp_all

@[legal_model] def updateRecord (cal : Calendar) (changed updated : Nat) := onWorkTime cal changed updated 10

@[legal_model] def localAccess (registrationProvince operatingProvince : Nat)
    (accessApplied resubmitRequired branchRequired : Bool) :=
  if registrationProvince = operatingProvince then none
  else some (accessApplied && !resubmitRequired && !branchRequired)

theorem local_branch_forbidden (home away : Nat) (h : home ≠ away) (a r : Bool) :
    localAccess home away a r true = some false := by simp [localAccess,h]

@[legal_model] def agencyClose (archivesHandedOver promptRegistryExit : Bool) :=
  archivesHandedOver && promptRegistryExit

@[legal_model] structure Practitioner where
  ident : Nat
  fullTime : Bool
  legalKnowledge : Bool
  canDraft : Bool
  canOrganise : Bool
  deriving Repr

@[legal_model] def Practitioner.competent (p : Practitioner) :=
  p.fullTime && p.legalKnowledge && p.canDraft && p.canOrganise

@[legal_model] def staffCount (staff : List Practitioner) (competence : Bool) :=
  ((staff.filter (fun p => if competence then p.competent else p.fullTime)).map
    Practitioner.ident).eraseDups.length

@[legal_model] structure AgencyPractice where
  civilCapacity : Bool
  controls : Bool
  staff : List Practitioner
  separateOffice : Bool
  officeFacilities : Bool
  ownVenue : Bool
  venueAndRecording : Bool
  provincialStandard : Bool
  deriving Repr

@[legal_model] def mayPractice (p : AgencyPractice) :=
  p.civilCapacity && p.controls && p.separateOffice && p.officeFacilities &&
  (!p.ownVenue || (p.venueAndRecording && p.provincialStandard)) &&
  decide (5 ≤ staffCount p.staff true)

theorem competent_five (p : AgencyPractice) (h : mayPractice p = true) :
    5 ≤ staffCount p.staff true := by
  simp [mayPractice] at h
  exact h.2

@[legal_model] def selectAgency (listed projectFit expertise creditConsidered externalInterference : Bool) :=
  listed && projectFit && expertise && creditConsidered && !externalInterference

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive MandateTerm where
  | scope | power | term | files | feeMethod | feeRate | exit | breach | rightsAndDuties
  deriving DecidableEq, Repr

@[legal_model] def terms : List MandateTerm :=
  [.scope,.power,.term,.files,.feeMethod,.feeRate,.exit,.breach,.rightsAndDuties]

@[legal_model] def writtenMandate (signed : Bool) (provided : List MandateTerm) :=
  signed && terms.all (fun i => decide (i ∈ provided))

theorem mandate_iff (s : Bool) (p : List MandateTerm) :
    writtenMandate s p = true ↔ s = true ∧ ∀ i ∈ terms, i ∈ p := by
  simp [writtenMandate,List.all_eq_true]

@[legal_model] def agencyExecution (withinMandate fullSound fullVideo clear archived : Bool) :=
  withinMandate && fullSound && fullVideo && clear && archived

@[legal_model] structure FeeFacts where
  agencyFee : Nat
  localThreshold : Nat
  paidBySuccessfulSupplier : Bool
  includedInOffer : Bool
  methodDisclosed : Bool
  rateDisclosed : Bool
  resultRatePublic : Bool
  resultAmountPublic : Bool
  deriving Repr

/-- Independent outputs: mandatory disclosure / offer rule, and a
presumptive payer departure. A policy preference does not invalidate a bid. -/
@[legal_model] def feeChecks (f : FeeFacts) : Bool × Bool :=
  ((!f.paidBySuccessfulSupplier || f.includedInOffer) && f.methodDisclosed &&
   f.rateDisclosed && f.resultRatePublic && f.resultAmountPublic,
   decide (f.localThreshold < f.agencyFee) && !f.paidBySuccessfulSupplier)

theorem no_payer_presumption_at_limit (n : Nat) :
    feeChecks ⟨n,n,false,false,true,true,true,true⟩ = (true,false) ∧
    feeChecks ⟨n+1,n,false,false,true,true,true,true⟩ = (true,true) := by
  simp [feeChecks]

@[legal_model] def archiveDuty (assigned : Bool) (completeYears : Nat)
    (intact electronic compliantElectronic : Bool) : Option Bool :=
  if !assigned then none else
  some (decide (15 ≤ completeYears) && intact && (!electronic || compliantElectronic))

theorem agency_archive_gate (a : Bool) (n : Nat) (i e c : Bool)
    (h : archiveDuty a n i e c = some true) :
    a = true ∧ 15 ≤ n ∧ i = true ∧ (e = true → c = true) := by
  cases a <;> cases e <;> simp [archiveDuty,and_assoc] at h ⊢
  all_goals exact h

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Rater where
  | buyer | expert | supplier
  deriving Repr, DecidableEq

@[legal_model] def agencyRating (cal : Calendar) (who : Rater) (procurementEnd reviewEnd logged : Nat) :=
  (decide (who ≠ .supplier),
   onWorkTime cal (if who = .expert then reviewEnd else procurementEnd) logged 5)

theorem supplier_rating_optional (cal : Calendar) (a b d : Nat) :
    (agencyRating cal .supplier a b d).1 = false ∧
    (agencyRating cal .supplier a b d).2 = (agencyRating cal .buyer a b d).2 := by
  simp [agencyRating]

@[legal_model] def spotCheck (lead targeted randomAgency randomInspectors : Bool) :=
  if lead then targeted else randomAgency && randomInspectors

@[legal_model] def resultsPublic (designatedMedia published : Bool) := designatedMedia && published

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive AgencyWork where
  | noBar | stop | terminate | windDown
  deriving Repr, DecidableEq

@[legal_model] def onAgencyBar (barred signed started objectivelyImpossible : Bool) : AgencyWork :=
  if !barred then .noBar
  else if !signed then .stop
  else if started && objectivelyImpossible then .windDown else .terminate

theorem wind_down_iff (b s w i : Bool) :
    onAgencyBar b s w i = .windDown ↔ b = true ∧ s = true ∧ w = true ∧ i = true := by
  cases b <;> cases s <;> cases w <;> cases i <;> decide

theorem agency_bar_discretion (v : Bool) (s w i : Bool) :
    onAgencyBar false s w i = .noBar ∧
    optionalAgencyBar .agency v = if v then some exclusionYears else none := by
  simp [onAgencyBar,optionalAgencyBar]

end RuleGauge.Contest

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Contest.Agency

@[legal_model] def ruleCK2027 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 27, "条文"⟩,
      "本办法自2018年3月1日施行。"⟩
    methods := [.literal, .systematic]
    conclusion := "2018年3月1日施行；与27号文按日期并行适用"
    scopeNote := "仅剩判断：无；财库〔2024〕27号通知正文（2024-11-21印发，https://gks.mof.gov.cn/ztztz/zhengfucaigouguanli/202412/t20241202_3948728.htm ）只印发监督检查暂行办法，附件第37条只规定施行日，均未废止或调整本办法；2025-01-01起两文并行（ck2_survives_ck27）" }
  @RuleGauge.Contest.agencyRulesFrom

@[legal_model] def ruleCK2002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 2, "条文"⟩,
      "本办法所称政府采购代理机构（以下简称代理机构）是指集中采购机构以外、受采购人委托从事政府采购代理业务的社会中介机构。"⟩
    methods := [.literal, .systematic]
    conclusion := "受托社会中介排除集中机构"
    scopeNote := "仅剩判断：是否属于社会中介机构、是否受采购人委托；27号文第2条不要求\"受采购人委托\"，两文对象口径差别不影响计算"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 3, "条文"⟩,
      "代理机构的名录登记、从业管理、信用评价及监督检查适用本办法。"⟩, .relatedProvision, "名录从业信用检查的主体入口"⟩] }
  @RuleGauge.Contest.socialAgency

@[legal_model] def ruleCK2007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 7, "条文"⟩,
      "代理机构应当通过工商登记注册地（以下简称注册地）省级分网填报以下信息申请进入名录，并承诺对信息真实性负责：（一）代理机构名称、统一社会信用代码、办公场所地址、联系电话等机构信息；（二）法定代表人及专职从业人员有效身份证明等个人信息；（三）内部监督管理制度；（四）在自有场所组织评审工作的，应当提供评审场所地址、监控设备设施情况；（五）省级财政部门要求提供的其他材料。登记信息发生变更的，代理机构应当在信息变更之日起10个工作日内自行更新。"⟩
    methods := [.literal, .systematic]
    conclusion := "注册地填报材料及变化后十工作日更新"
    scopeNote := "仅剩判断：登记信息是否真实；第（五）项省级财政部门要求的其他材料由地方文件确定，作外部输入" }
  (
    @RuleGauge.Contest.AgencyFile.complete,
    @RuleGauge.Contest.updateRecord)

@[legal_model] def ruleCK2006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 6, "条文"⟩,
      "代理机构实行名录登记管理。省级财政部门依托中国政府采购网省级分网（以下简称省级分网）建立政府采购代理机构名录（以下简称名录）。名录信息全国共享并向社会公开。"⟩
    methods := [.literal, .systematic]
    conclusion := "申请名录登记"
    scopeNote := "仅剩判断：名录是否实际全国共享并向社会公开（系统运行事实）"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 7, "条文"⟩,
      "代理机构应当通过工商登记注册地（以下简称注册地）省级分网填报以下信息申请进入名录，并承诺对信息真实性负责：（一）代理机构名称、统一社会信用代码、办公场所地址、联系电话等机构信息；（二）法定代表人及专职从业人员有效身份证明等个人信息；（三）内部监督管理制度；（四）在自有场所组织评审工作的，应当提供评审场所地址、监控设备设施情况；（五）省级财政部门要求提供的其他材料。登记信息发生变更的，代理机构应当在信息变更之日起10个工作日内自行更新。"⟩, .relatedProvision, "注册地填报材料及变化后十工作日更新"⟩,
      ⟨⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 8, "条文"⟩,
      "代理机构登记信息不完整的，财政部门应当及时告知其完善登记资料;代理机构登记信息完整清晰的，财政部门应当及时为其开通相关政府采购管理交易系统信息发布、专家抽取等操作权限。"⟩, .relatedProvision, "资料不完整完善和完整清晰开通"⟩] }
  @RuleGauge.Contest.registerAgency

@[legal_model] def ruleCK2009 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 9, "条文"⟩,
      "代理机构在其注册地省级行政区划以外从业的，应当向从业地财政部门申请开通政府采购管理交易系统相关操作权限，从业地财政部门不得要求其重复提交登记材料，不得强制要求其在从业地设立分支机构。"⟩
    methods := [.literal, .systematic]
    conclusion := "跨省申请开通不得要求重复材料或设分支"
    scopeNote := "仅剩判断：从业地的要求是否构成\"重复提交\"\"强制要求设立分支\"；原 localAccess 把\"机构未申请\"与\"财政部门违规\"合成一个 false，新函数分开归责" }
  @RuleGauge.Contest.localAccess

@[legal_model] def ruleCK2010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 10, "条文"⟩,
      "代理机构注销时，应当向相关采购人移交档案，并及时向注册地所在省级财政部门办理名录注销手续。"⟩
    methods := [.literal, .systematic]
    conclusion := "向每个相关采购人移交档案并在注册地省级财政注销名录"
    scopeNote := "仅剩判断：移交与注销是否\"及时\"、哪些采购人持有其档案（事实）" }
  @RuleGauge.Contest.agencyClose

@[legal_model] def ruleCK2011 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 11, "条文"⟩,
      "代理机构代理政府采购业务应当具备以下条件：（一）具有独立承担民事责任的能力；（二）建立完善的政府采购内部监督管理制度；（三）拥有不少于5名熟悉政府采购法律法规、具备编制采购文件和组织采购活动等相应能力的专职从业人员；（四）具备独立办公场所和代理政府采购业务所必需的办公条件；（五）在自有场所组织评审工作的，应当具备必要的评审场地和录音录像等监控设备设施并符合省级人民政府规定的标准。"⟩
    methods := [.literal, .systematic]
    conclusion := "独立民责内控办公自有场所及至少五名合能力专职人员"
    scopeNote := "仅剩判断：独立承担民事责任的能力、内控制度是否\"完善\"、人员是否\"熟悉\"法规并\"具备相应能力\"、办公条件和评审场地是否\"必要\"；第（五）项省级人民政府标准作外部输入" }
  (
    @RuleGauge.Contest.Practitioner.competent,
    @RuleGauge.Contest.staffCount,
    @RuleGauge.Contest.mayPractice)

@[legal_model] def ruleCK2012 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 12, "条文"⟩,
      "采购人应当根据项目特点、代理机构专业领域和综合信用评价结果，从名录中自主择优选择代理机构。任何单位和个人不得以摇号、抽签、遴选等方式干预采购人自行选择代理机构。"⟩
    methods := [.literal, .systematic]
    conclusion := "只能从名录中选且不得被摇号抽签遴选等外部干预"
    scopeNote := "仅剩判断：\"择优\"的权衡（项目特点、专业领域、信用评价）、采购人自行摇号是否属第二款的\"干预\"（原文未明）"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 32, "条文"⟩,
      "财政部门应加强代理机构专业评价，将处理处罚结果作为评价的参考依据，强化评价结果运用，引导采购人自主择优选择代理机构。"⟩, .companionNorm, "评价参与自主择优"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 19, "条文"⟩,
      "采购人可以委托集中采购机构以外的采购代理机构，在委托的范围内办理政府采购事宜。采购人有权自行选择采购代理机构，任何单位和个人不得以任何方式为采购人指定采购代理机构。"⟩, .companionNorm, "在委托范围内代理及任何单位个人不得指定代理机构"⟩] }
  @RuleGauge.Contest.selectAgency

@[legal_model] def ruleCK2013 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 13, "条文"⟩,
      "代理机构受采购人委托办理采购事宜，应当与采购人签订委托代理协议，明确采购代理范围、权限、期限、档案保存、代理费用收取方式及标准、协议解除及终止、违约责任等具体事项，约定双方权利义务。"⟩
    methods := [.literal, .systematic]
    conclusion := "书面签订及列举委托约定"
    scopeNote := "仅剩判断：约定是否\"明确\"、列举之外的\"等具体事项\"还应约定什么"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 20, "条文"⟩,
      "采购人依法委托采购代理机构办理采购事宜的，应当由采购人与采购代理机构签订委托代理协议，依法确定委托代理的事项，约定双方的权利义务。"⟩, .companionNorm, "委托代理协议须签订并确定事项"⟩] }
  (
    @RuleGauge.Contest.terms,
    @RuleGauge.Contest.writtenMandate)

@[legal_model] def ruleCK2014 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 14, "条文"⟩,
      "代理机构应当严格按照委托代理协议的约定依法依规开展政府采购代理业务，相关开标及评审活动应当全程录音录像，录音录像应当清晰可辨，音像资料作为采购文件一并存档。"⟩
    methods := [.literal, .systematic]
    conclusion := "开标评审各时段逐时间单位均有录像覆盖并存档"
    scopeNote := "仅剩判断：录音录像是否\"清晰可辨\"、是否\"严格按照\"协议依法依规开展" }
  @RuleGauge.Contest.agencyExecution

@[legal_model] def ruleCK2015 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 15, "条文"⟩,
      "代理费用可以由中标、成交供应商支付，也可由采购人支付。由中标、成交供应商支付的，供应商报价应当包含代理费用。代理费用超过分散采购限额标准的，原则上由中标、成交供应商支付。代理机构应当在采购文件中明示代理费用收取方式及标准，随中标、成交结果一并公开本项目收费情况，包括具体收费标准及收费金额等。"⟩
    methods := [.literal, .systematic]
    conclusion := "报价内含披露与超过限额的原则支付人分离"
    scopeNote := "仅剩判断：超过限额仍由采购人支付是否有正当理由（\"原则上\"，只标偏离不判违法）；分散采购限额标准按地方规定作外部输入" }
  @RuleGauge.Contest.feeChecks

@[legal_model] def ruleCK2016 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 16, "条文"⟩,
      "采购人和代理机构在委托代理协议中约定由代理机构负责保存采购文件的，代理机构应当妥善保存采购文件，不得伪造、变造、隐匿或者销毁采购文件。采购文件的保存期限为从采购结束之日起至少十五年。采购文件可以采用电子档案方式保存。采用电子档案方式保存采购文件的，相关电子档案应当符合《中华人民共和国档案法》《中华人民共和国电子签名法》等法律法规的要求。"⟩
    methods := [.literal, .systematic]
    conclusion := "约定保管至少十五年和电子档合规"
    scopeNote := "仅剩判断：保存是否\"妥善\"、有无伪造变造隐匿销毁（事实）、电子档案是否符合档案法和电子签名法；十五年按民法典第201、202条算到期日" }
  @RuleGauge.Contest.archiveDuty

@[legal_model] def ruleCK2017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 17, "条文"⟩,
      "财政部门负责组织开展代理机构综合信用评价工作。采购人、供应商和评审专家根据代理机构的从业情况对代理机构的代理活动进行综合信用评价。综合信用评价结果应当全国共享。"⟩
    methods := [.literal, .systematic]
    conclusion := "三类评价主体"
    scopeNote := "仅剩判断：评价是否\"根据从业情况\"作出、评价结果是否实际全国共享"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 18, "条文"⟩,
      "采购人、评审专家应当在采购活动或评审活动结束后5个工作日内，在政府采购信用评价系统中记录代理机构的职责履行情况。供应商可以在采购活动结束后5个工作日内，在政府采购信用评价系统中记录代理机构的职责履行情况。代理机构可以在政府采购信用评价系统中查询本机构的职责履行情况，并就有关情况作出说明。"⟩, .relatedProvision, "五工作日不同起点和供应商可评价"⟩] }
  @RuleGauge.Contest.agencyRating

@[legal_model] def ruleCK2019 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 19, "条文"⟩,
      "财政部门应当建立健全定向抽查和不定向抽查相结合的随机抽查机制。对存在违法违规线索的政府采购项目开展定向检查；对日常监管事项，通过随机抽取检查对象、随机选派执法检查人员等方式开展不定向检查。财政部门可以根据综合信用评价结果合理优化对代理机构的监督检查频次。"⟩
    methods := [.literal, .systematic]
    conclusion := "有线索定向检查，日常事项对象与人员双随机"
    scopeNote := "仅剩判断：是否存在违法违规线索、按信用评价\"合理优化\"检查频次"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 5, "条文"⟩,
      "代理机构监督检查应落实“双随机、一公开”要求，随机抽取检查对象，随机选派执法检查人员，及时公开抽查情况和查处结果。"⟩, .companionNorm, "双随机一公开；第9条重点对象免随机抽取但人员仍随机"⟩] }
  @RuleGauge.Contest.spotCheck

@[legal_model] def ruleCK2021 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 21, "条文"⟩,
      "对代理机构的监督检查结果应当在省级以上财政部门指定的政府采购信息发布媒体向社会公开。"⟩
    methods := [.literal, .systematic]
    conclusion := "须在省级以上财政部门指定媒体公开"
    scopeNote := "仅剩判断：哪些属于\"监督检查结果\"、媒体是否经省级以上财政部门指定（事实）"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 28, "条文"⟩,
      "依法应予公开的处理处罚信息应当在省级以上财政部门指定的媒体上发布。"⟩, .companionNorm, "应公开的处理处罚信息须在省级以上财政部门指定媒体发布"⟩] }
  @RuleGauge.Contest.resultsPublic

@[legal_model] def ruleCK2022 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 22, "条文"⟩,
      "受到财政部门禁止代理政府采购业务处罚的代理机构，应当及时停止代理业务，已经签订委托代理协议的项目，按下列情况分别处理：（一）尚未开始执行的项目，应当及时终止委托代理协议；（二）已经开始执行的项目，可以终止的应当及时终止，确因客观原因无法终止的应当妥善做好善后工作。"⟩
    methods := [.literal, .systematic]
    conclusion := "禁业处罚后停办终止或善后"
    scopeNote := "仅剩判断：停止与终止是否\"及时\"、是否\"确因客观原因无法终止\"、善后是否\"妥善\"；禁业期起算日（处罚生效日）外部输入" }
  @RuleGauge.Contest.onAgencyBar

end RuleGauge.Sources.Contest.Agency

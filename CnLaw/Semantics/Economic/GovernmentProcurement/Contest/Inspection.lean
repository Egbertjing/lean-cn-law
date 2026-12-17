-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Agency

/-! 财库〔2024〕27号，财政部正式通知附件第1至37条，2025-01-01起。
核查的是年度检查，不替代个案投诉。 -/
namespace RuleGauge.Contest

@[legal_model] def inspectionRulesFrom (ymd : Nat) := decide (20250101 ≤ ymd)

@[legal_model] def annualScope (centre intermediary countyOrHigher annual : Bool) :=
  !centre && intermediary && countyOrHigher && annual

@[legal_model] def inspectionLevel (workLevel inspectorLevel : Nat) := decide (workLevel = inspectorLevel)

@[legal_model] def registrationStats (registeredProvince collectorProvince : Nat)
    (independent nationwide : Bool) :=
  decide (registeredProvince = collectorProvince) && independent && nationwide

@[legal_model] structure AwardRecord where
  project : Nat
  budgetUnit : Nat
  centralOrProvince : Bool
  resultInPeriod : Bool
  deriving Repr

/-- The same project may have several lots or successive attempts.
Amounts below are verified award totals, not a sum of repeated notices. -/
@[legal_model] def projectIds (xs : List AwardRecord) (highLevels : Bool) :=
  ((xs.filter (fun x => x.resultInPeriod && (!highLevels || x.centralOrProvince))).map
    AwardRecord.project).eraseDups

theorem no_result_excluded (x : AwardRecord) (h : x.resultInPeriod = false)
    (xs : List AwardRecord) (levels : Bool) :
    projectIds (x::xs) levels = projectIds xs levels := by
  simp [projectIds,h]

@[legal_model] structure Portfolio where
  independent : Bool
  centralProvincialClients : Nat
  centralProvincialProjects : Nat
  totalYuan : Nat
  fullTimeAtYearEnd : Nat
  deriving Repr

@[legal_model] def compilePortfolio (independent : Bool) (customers : List Nat)
    (xs : List AwardRecord) (amount : Nat) (registeredStaff : List Nat) : Portfolio :=
  ⟨independent,customers.eraseDups.length,(projectIds xs true).length,amount,
    registeredStaff.eraseDups.length⟩

@[legal_model] def annualTest (p : Portfolio) :=
  p.independent && decide (50 ≤ p.centralProvincialClients ∨
    150 ≤ p.centralProvincialProjects ∨ 1500000000 ≤ p.totalYuan ∨ 50 ≤ p.fullTimeAtYearEnd)

@[legal_model] def middle (lo value hi : Nat) := decide (lo ≤ value ∧ value < hi)

@[legal_model] def triennialTest (p : Portfolio) :=
  p.independent && (middle 20 p.centralProvincialClients 50 ||
    middle 50 p.centralProvincialProjects 150 || middle 600000000 p.totalYuan 1500000000 ||
    middle 30 p.fullTimeAtYearEnd 50)

theorem middle_half_open (l n h : Nat) : middle l n h = true ↔ l ≤ n ∧ n < h := by
  simp [middle]

theorem mixed_frequency (clients projects : Nat) (c : 50 ≤ clients) (lo : 50 ≤ projects)
    (hi : projects < 150) (amount staff : Nat) :
    let p : Portfolio := ⟨true,clients,projects,amount,staff⟩
    annualTest p = true ∧ triennialTest p = true := by
  simp [annualTest,triennialTest,middle,c,lo,hi]

theorem lot_inflation :
    let x : AwardRecord := ⟨10,7,true,true⟩
    let data := List.replicate 150 x
    let p := compilePortfolio true [7] data 20000 [1,2,3,4,5]
    data.length = 150 ∧ p.centralProvincialProjects = 1 ∧ annualTest p = false := by
  decide +kernel

@[legal_model] structure PriorityEvidence where
  workedUnregistered : Bool
  substantiatedLastYear : List Nat
  penaltiesLastThreeYears : List Nat
  seriousLead : Bool
  deriving Repr

@[legal_model] def priorityTest (f : PriorityEvidence) :=
  f.workedUnregistered || decide (3 ≤ f.substantiatedLastYear.eraseDups.length) ||
  decide (2 ≤ f.penaltiesLastThreeYears.eraseDups.length) || f.seriousLead

/-- The archive contains the first two years from the first act as a
precomputed anniversary range. No fictitious 365-day conversion. -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive FirstBusiness where
  | established | registeredOnly | firstTwoYears | later
  deriving Repr, DecidableEq

/-- `checkStart`：27号文第10条的新登记机构尚未首次代理业务，两年窗口未起算；是否改按第11条每五年
一次原文未明（读法开关见 `Deepen.Inspection.ck27DueByR`）。 -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Frequency where
  | checkStart | atLeastOnceInTwo | fiveYears | threeYears | oneYear | concurrent | priorityOnly
  deriving Repr, DecidableEq

@[legal_model] def frequency (p : Portfolio) (f : PriorityEvidence) (start : FirstBusiness) : Frequency :=
  if annualTest p then (if triennialTest p then .concurrent else .oneYear)
  else if triennialTest p then .threeYears
  else if priorityTest f then .priorityOnly
  else match start with
  | .registeredOnly => .checkStart
  | .firstTwoYears => .atLeastOnceInTwo
  | _ => .fiveYears

@[legal_model] def regionalDiscretion (annualCount threeYearCount : Nat) :=
  decide (10 < annualCount ∨ 30 < threeYearCount)

@[legal_model] structure InspectionPlan where
  period : Frequency
  priorityThisYear : Bool
  noRepeatByHomeProvince : Bool
  localFlexibility : Bool
  deriving Repr, DecidableEq

@[legal_model] def planInspection (p : Portfolio) (f : PriorityEvidence) (start : FirstBusiness)
    (ministryAlreadyChecked : Bool) (n7 n8 : Nat) : InspectionPlan :=
  ⟨frequency p f start,priorityTest f,annualTest p && ministryAlreadyChecked,
    regionalDiscretion n7 n8⟩

theorem plan_preserves_overlap (p : Portfolio) (f : PriorityEvidence) (s : FirstBusiness)
    (ministry : Bool) (n m : Nat) :
    (planInspection p f s ministry n m).period = .concurrent ↔
      annualTest p = true ∧ triennialTest p = true := by
  cases s <;> cases a : annualTest p <;> cases b : triennialTest p <;>
    cases c : priorityTest f <;> simp [planInspection,frequency,a,b,c]

theorem focus_no_duplicate (p : Portfolio) (f : PriorityEvidence) (s : FirstBusiness)
    (n m : Nat) (annual : annualTest p = true) (focus : priorityTest f = true) :
    (planInspection p f s true n m).priorityThisYear = true ∧
    (planInspection p f s true n m).noRepeatByHomeProvince = true := by
  simp [planInspection,annual,focus]

theorem discretion_edge : regionalDiscretion 10 30 = false ∧
    regionalDiscretion 11 30 = true ∧ regionalDiscretion 10 31 = true := by decide +kernel

@[legal_model] def registryAlert (p : AgencyPractice) (truthful : Bool) :=
  !truthful || (p.ownVenue && !p.venueAndRecording) || decide (staffCount p.staff false < 5)

theorem headcount_gap :
    let staff := ([1,2,3,4] : List Nat).map (fun i => Practitioner.mk i true true true true)
    let p : AgencyPractice := ⟨true,true,⟨5,true,true,true,false⟩::staff,true,true,false,false,false⟩
    registryAlert p true = false ∧ mayPractice p = false := by decide +kernel

/-- `scope`…`outcome`: 财库〔2024〕27号 arts. 13 and 15-18. `agency2018`: 财库〔2018〕2号
art. 20, the eight items of routine supervision of agencies
(http://www.ccgp.gov.cn/zcfg/mof/201801/t20180111_9468265.htm). -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive InspectionPart where
  | scope | documents | process | panel | outcome | agency2018
  deriving Repr, DecidableEq

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive CheckPoint where
  | registry | agreement | mode | preparation | evaluation | publication | fees
  | challenges | contracts | archiving | targeted | regionalBarrier | smallBusinessBarrier
  | foreignBarrier | policyFailure | mandatoryViolation | illegalMethod | centralOutsourcing
  | chargeOrDeposit | notice | illegalPanel | dependentReview | bias | devices
  | recording | disclosure | changedOrTerminated | refusedContract | inconsistentTerms
  | transferOrSplit | falseMaterials | concert
  | expertDrawAndRating | depositHandling | awardNotice | acceptanceAssist | otherPractice
  deriving Repr, DecidableEq

@[legal_model] def inspectionItems : InspectionPart → List CheckPoint
  | .scope => [.registry,.agreement,.mode,.preparation,.evaluation,.publication,.fees,
      .challenges,.contracts,.archiving]
  | .documents => [.targeted,.regionalBarrier,.smallBusinessBarrier,.foreignBarrier,
      .policyFailure,.mandatoryViolation]
  | .process => [.illegalMethod,.centralOutsourcing,.chargeOrDeposit,.notice]
  | .panel => [.illegalPanel,.dependentReview,.bias,.devices,.recording,.disclosure]
  | .outcome => [.changedOrTerminated,.refusedContract,.inconsistentTerms,.transferOrSplit,
      .falseMaterials,.concert]
  -- 2号文第20条 (一)名录信息真实性 (二)委托代理协议签订和执行 (三)采购文件编制与发售、
  -- 评审组织、信息公告发布、评审专家抽取及评价 (四)保证金收取及退还、中标或者成交
  -- 供应商的通知 (五)受托签订合同、协助采购人组织验收 (六)答复质疑、配合投诉处理
  -- (七)档案管理 (八)其他从业情况. Compound items are split so each named part is checked.
  | .agency2018 => [.registry,.agreement,.preparation,.evaluation,.publication,
      .expertDrawAndRating,.depositHandling,.awardNotice,.contracts,.acceptanceAssist,
      .challenges,.archiving,.otherPractice]

@[legal_model] def missedInspection (part : InspectionPart) (checked : List CheckPoint) :=
  (inspectionItems part).filter (fun i => decide (i ∉ checked))

theorem missed_iff (p : InspectionPart) (xs : List CheckPoint) (i : CheckPoint) :
    i ∈ missedInspection p xs ↔ i ∈ inspectionItems p ∧ i ∉ xs := by
  simp [missedInspection]

/-- A full 2号文 art. 20 check is not reported as missing the 27号文-only categories
(procurement mode, fees). -/
theorem agency2018_own_list :
    missedInspection .agency2018 (inspectionItems .agency2018) = [] ∧
    CheckPoint.mode ∉ inspectionItems .agency2018 ∧ CheckPoint.fees ∉ inspectionItems .agency2018 ∧
    CheckPoint.awardNotice ∈ inspectionItems .agency2018 ∧
    CheckPoint.acceptanceAssist ∈ inspectionItems .agency2018 ∧
    CheckPoint.expertDrawAndRating ∈ inspectionItems .agency2018 := by decide

/-- Reverse check: the 27号文 list (formerly also used for 2号文) would flag mode and fees
on a complete 2号文 check, and does not ask for award notices or acceptance assistance. -/
theorem scope_list_differs :
    missedInspection .scope (inspectionItems .agency2018) = [.mode,.fees] ∧
    CheckPoint.awardNotice ∉ inspectionItems .scope := by decide

@[legal_model] structure Officer where
  ident : Nat
  finance : Bool
  enforcement : Bool
  helper : Bool
  interested : Bool
  deriving Repr

@[legal_model] def validTeam (xs : List Officer) :=
  decide (xs.map Officer.ident).Nodup &&
  xs.all (fun p => !p.interested && (p.helper || p.finance)) &&
  decide (2 ≤ (xs.filter (fun p => !p.helper && p.finance && p.enforcement)).length)

theorem staffing_gate (xs : List Officer) (ok : validTeam xs = true) :
    (xs.map Officer.ident).Nodup ∧
    (∀ p ∈ xs, p.interested = false) ∧
    2 ≤ (xs.filter (fun p => !p.helper && p.finance && p.enforcement)).length := by
  simp only [validTeam,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  exact ⟨ok.1.1,fun p h => by simpa using (ok.1.2 p h).1,ok.2⟩

theorem helper_cannot_fill :
    validTeam [⟨1,true,true,false,false⟩,⟨2,true,true,true,false⟩] = false := by decide +kernel

@[legal_model] def inspectionTraining (business discipline priorities standards requirements : Bool) :=
  business && discipline && priorities && standards && requirements

@[legal_model] structure InspectionTimeline where
  firstNotice : Nat
  projectList : Nat
  secondNotice : Nat
  reportAndFiles : Nat
  enforcementFinished : Nat
  provincialReport : Nat
  deriving Repr

@[legal_model] def inspectionClocks (cal : Calendar) (x : InspectionTimeline) :=
  (onWorkTime cal x.firstNotice x.projectList 5,
    onWorkTime cal x.secondNotice x.reportAndFiles 10,
    onWorkTime cal x.enforcementFinished x.provincialReport 15)

theorem second_clock_independent (cal : Calendar) (x : InspectionTimeline) (d : Nat) :
    (inspectionClocks cal {x with firstNotice := d}).2.1 = (inspectionClocks cal x).2.1 := rfl

@[legal_model] def sampledNotice (random written selfCheckAllRecords : Bool) :=
  random && written && selfCheckAllRecords

@[legal_model] def workingPapers (deskReview recorded attachments onsite inspected discussed confirmed : Bool) :=
  deskReview && recorded && attachments && onsite && inspected && discussed && confirmed

@[legal_model] def cooperation (needsExtension extended truthful complete timely
    obstructed evidenceInterference : Bool) :=
  (!extended || needsExtension) && truthful && complete && timely && !obstructed &&
  !evidenceInterference

@[legal_model] def inspectionReferrals (suspectedOfficial suspectedCrime : Bool) :=
  (suspectedOfficial,suspectedCrime)

@[legal_model] def inspectionPrivacy (d : Disclosure) (unrelatedUse : Bool) :=
  releasable d && !unrelatedUse

theorem cannot_repurpose (d : Disclosure) : inspectionPrivacy d true = false := by
  simp [inspectionPrivacy]

end RuleGauge.Contest

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Contest.Inspection

@[legal_model] def ruleCK27037 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 37, "条文"⟩,
      "本办法自2025年1月1日起施行。"⟩
    methods := [.literal, .systematic]
    conclusion := "2025年1月1日施行；与2号文按日期并行适用"
    scopeNote := "仅剩判断：无；通知正文（2024-11-21印发，https://gks.mof.gov.cn/ztztz/zhengfucaigouguanli/202412/t20241202_3948728.htm ）与附件第37条均无废止或修改财库〔2018〕2号的表述；2025-01-01起两文并行（ck2_survives_ck27）" }
  @RuleGauge.Contest.inspectionRulesFrom

@[legal_model] def ruleCK27002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 2, "条文"⟩,
      "本办法所称代理机构是指集中采购机构以外的从事政府采购代理业务的社会中介机构。县级以上人民政府财政部门开展年度代理机构监督检查工作适用本办法。"⟩
    methods := [.literal, .systematic]
    conclusion := "县级以上财政部门对集中采购机构以外的社会中介年度检查"
    scopeNote := "仅剩判断：是否属社会中介机构、是否属\"年度\"检查" }
  @RuleGauge.Contest.annualScope

@[legal_model] def ruleCK27003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 3, "条文"⟩,
      "财政部负责组织、指导、统筹全国代理机构监督检查工作，建立健全部门协同、央地联动、社会参与的代理机构监督检查工作机制，并对开展中央政府采购业务的代理机构实施检查。省级财政部门按照统一部署，统筹负责本地区的代理机构监督检查工作，省级、市级、县级财政部门分别对开展本级政府采购业务的代理机构实施检查。"⟩
    methods := [.literal, .systematic]
    conclusion := "各级财政部门只查本级业务，多层级业务由各级分别检查"
    scopeNote := "仅剩判断：业务属于哪一级（事实）、省级\"统筹\"的具体分工；空档：财政部检查后只免注册地省级，外省和注册地市县是否仍各查本级业务原文未说（ck27_ministry_check_leaves_others）"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 13, "条文"⟩,
      "财政部门对代理机构开展的本级政府采购业务实施检查。检查范围包括名录登记信息、委托代理协议、采购方式适用、采购文件编制、评审组织、信息发布、收费及保证金收退、质疑投诉、合同签订及履行、档案管理等内容。"⟩, .relatedProvision, "本级业务及十项检查类别"⟩] }
  @RuleGauge.Contest.inspectionLevel

@[legal_model] def ruleCK27006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 6, "条文"⟩,
      "省级财政部门对在本省（区、市）进行工商登记注册且具有独立法人资格的代理机构，归口统计其在全国范围内的执业数据信息。"⟩
    methods := [.literal, .systematic]
    conclusion := "独立法人由注册地省级财政唯一归口统计全国数据"
    scopeNote := "仅剩判断：是否具有独立法人资格、执业数据是否真实" }
  @RuleGauge.Contest.registrationStats

@[legal_model] def ruleCK27035 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 35, "条文"⟩,
      "本办法第七条、第八条所称政府采购项目为检查当期内已产生中标成交结果的项目。政府采购项目有分包或多次采购过程（废标、中止、重新采购）的，按一个项目计算。"⟩
    methods := [.literal, .systematic]
    conclusion := "仅第7和8条已产生结果项目按项目去重"
    scopeNote := "仅剩判断：哪些记录属于同一项目（分包、废标后重新采购的归并）；第35条只限定第7、8条的\"项目\"，不限预算单位家数和第22条清单" }
  (
    @RuleGauge.Contest.projectIds,
    @RuleGauge.Contest.compilePortfolio)

@[legal_model] def ruleCK27007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 7, "条文"⟩,
      "对符合下列条件之一的具有独立法人资格的代理机构，原则上每年检查一次，由财政部或工商登记注册所在地的省级财政部门统筹实施。财政部检查的代理机构，其工商登记注册所在地的省级财政部门当年不再检查。（一）上年度为50家以上中央及省级预算单位开展政府采购业务的代理机构；（二）上年度代理150个以上中央及省级政府采购项目的代理机构；（三）上年度代理政府采购项目中标成交金额累计在15亿元以上的代理机构；（四）上年末登记备案政府采购专职从业人员数量为50人以上的代理机构。"⟩
    methods := [.literal, .systematic]
    conclusion := "四项年度标准及财政部已检后注册地当年不重复"
    scopeNote := "仅剩判断：\"原则上\"每年一次的偏离是否正当、记录归属哪个项目和包、采购人是否中央或省级预算单位；第35条\"检查当期\"按第7条\"上年度\"理解" }
  (
    @RuleGauge.Contest.annualTest,
    @RuleGauge.Contest.planInspection)

@[legal_model] def ruleCK27008 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 8, "条文"⟩,
      "对符合下列条件之一的具有独立法人资格的代理机构，原则上每三年检查一次，由工商登记注册所在地的省级财政部门统筹实施。（一）上年度为20家以上、50家以下中央及省级预算单位开展政府采购业务的代理机构；（二）上年度代理50个以上、150个以下中央及省级政府采购项目的代理机构；（三）上年度代理政府采购项目中标成交金额累计在6亿元以上、15亿元以下的代理机构；（四）上年末登记备案政府采购专职从业人员数量为30人以上、50人以下的代理机构。"⟩
    methods := [.literal, .systematic]
    conclusion := "四项三年档及开闭区间"
    scopeNote := "仅剩判断：\"原则上\"每三年一次的偏离是否正当、记录归属哪个项目和包、采购人是否中央或省级预算单位；与第7条重合时按年度检查即同时满足（ck27_concurrent_satisfies_both）"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 36, "条文"⟩,
      "本办法所称的“以上”、“内”，包括本数；所称的“以下”、“超过”，不包括本数。"⟩, .relatedProvision, "第7至12条以上含本数以下和超过不含本数"⟩] }
  (
    @RuleGauge.Contest.middle,
    @RuleGauge.Contest.triennialTest)

@[legal_model] def ruleCK27009 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 9, "条文"⟩,
      "财政部门应当将存在下列情形的代理机构列为当年重点检查对象。（一）已开展政府采购业务，未按照要求进行名录登记的；（二）检查前一年开展的政府采购业务被投诉举报且查证属实达到三次以上的；（三）检查前三年因政府采购执业行为受到两次以上行政处罚的；（四）存在重大违法违规线索的。"⟩
    methods := [.literal, .systematic]
    conclusion := "无登记经营及查实次数处罚次数重大线索"
    scopeNote := "仅剩判断：投诉举报是否\"查证属实\"、处罚是否\"因政府采购执业行为\"、线索是否\"重大\"、\"检查前一年/前三年\"按日历年度还是滚动期间（代码取日历年度）、先开展业务后补登记是否也算\"未按照要求登记\"" }
  @RuleGauge.Contest.priorityTest

@[legal_model] def ruleCK27010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 10, "条文"⟩,
      "对新登记的代理机构，自首次代理政府采购业务起，原则上前两年内至少检查一次，此后每五年检查一次，如符合本办法第七条、第八条、第九条规定的，按照前述规定执行。"⟩
    methods := [.literal, .systematic]
    conclusion := "新登记从首次业务起前两年及后续"
    scopeNote := "仅剩判断：首次代理业务日期（事实）、\"新登记\"是否限于本办法施行后登记、\"原则上\"的偏离；已登记尚未首次代理业务的机构适用第10条（未起算）还是第11条五年兜底，原文未明：默认待人工，`.art11Fallback` 按五年"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 11, "条文"⟩,
      "对本办法第七条、第八条、第九条、第十条规定情形之外的代理机构，原则上每五年检查一次。"⟩, .relatedProvision, "未落入其他规则的五年档"⟩] }
  @RuleGauge.Contest.frequency

@[legal_model] def ruleCK27012 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 12, "条文"⟩,
      "对于符合本办法第七条规定的代理机构数量超过10家，或者符合第八条规定的代理机构数量超过30家的，省级财政部门可结合工作实际、检查力量等情况，统筹确定检查频次和检查数量。"⟩
    methods := [.literal, .systematic]
    conclusion := "严格超过10或30家有统筹空间"
    scopeNote := "仅剩判断：结合\"工作实际、检查力量\"确定的频次和数量"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 36, "条文"⟩,
      "本办法所称的“以上”、“内”，包括本数；所称的“以下”、“超过”，不包括本数。"⟩, .relatedProvision, "第7至12条以上含本数以下和超过不含本数"⟩] }
  @RuleGauge.Contest.regionalDiscretion

@[legal_model] def ruleCK27014 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 14, "条文"⟩,
      "对代理机构名录登记信息应当重点检查是否存在下列违法违规行为：（一）登记的机构、人员信息不真实；（二）在自有场所组织评审工作的，不具备必要的评审场地和录音录像等监控设备设施；（三）专职从业人员不足5人。"⟩
    methods := [.literal, .systematic]
    conclusion := "登记真实场所设备与专职人数"
    scopeNote := "仅剩判断：登记信息是否真实、评审场地和监控设备是否\"必要\"；人数不足5人已可算" }
  @RuleGauge.Contest.registryAlert

@[legal_model] def ruleCK2020 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 20, "条文"⟩,
      "财政部门应当依法加强对代理机构的监督检查，监督检查包括以下内容：（一）代理机构名录信息的真实性；（二）委托代理协议的签订和执行情况；（三）采购文件编制与发售、评审组织、信息公告发布、评审专家抽取及评价情况；（四）保证金收取及退还情况，中标或者成交供应商的通知情况；（五）受托签订政府采购合同、协助采购人组织验收情况；（六）答复供应商质疑、配合财政部门处理投诉情况；（七）档案管理情况；（八）其他政府采购从业情况。"⟩
    methods := [.literal, .systematic]
    conclusion := "第20条八项单列清单（合并项拆开逐项核）"
    scopeNote := "仅剩判断：第（八）项\"其他政府采购从业情况\"的范围、各项检查的实质结论"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 13, "条文"⟩,
      "财政部门对代理机构开展的本级政府采购业务实施检查。检查范围包括名录登记信息、委托代理协议、采购方式适用、采购文件编制、评审组织、信息发布、收费及保证金收退、质疑投诉、合同签订及履行、档案管理等内容。"⟩, .companionNorm, "本级业务及十项检查类别"⟩,
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 15, "条文"⟩,
      "对采购文件应当重点检查是否存在下列违法违规行为：（一）采购需求指向、限定或指定特定供应商、特定产品等；（二）以限定供应商注册地、要求供应商在当地设立分支机构等方式阻碍外地供应商进入本地市场；（三）以供应商注册资本、资产总额、营业收入、经营年限、从业人员等不合理条件对中小企业实行差别歧视待遇；（四）以供应商所有制形式、组织形式、股权结构、投资者国别等不合理条件对外资企业实行差别歧视待遇；（五）未落实和执行绿色发展、中小企业、科技创新、乡村振兴等政府采购政策；（六）违反法律、行政法规和国家有关规定中的强制性规定。"⟩, .companionNorm, "采购文件六项检查"⟩,
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 16, "条文"⟩,
      "对采购方式与程序应当重点检查是否存在下列违法违规行为：（一）未按照法定采购方式及程序实施采购活动；（二）违规委托或代理集中采购目录内的货物、工程和服务；（三）违规收取费用，逾期退还保证金；（四）未按规定发布信息公告。"⟩, .companionNorm, "方式程序四项检查"⟩,
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 17, "条文"⟩,
      "对评审活动应当重点检查是否存在下列违法违规行为：（一）未按规定组建评审委员会；（二）未按照采购文件规定的评审程序、评审方法和评审标准进行独立评审；（三）在评审活动中发表倾向性言论，影响政府采购公平公正；（四）评审现场管理不规范，未采取必要的通讯设备管理措施；（五）未按规定对评审活动进行录音录像；（六）泄露评审文件、评审情况。"⟩, .companionNorm, "评审六项检查"⟩,
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 18, "条文"⟩,
      "对采购结果应当重点检查是否存在下列违法违规行为：（一）违规改变采购结果，或者擅自终止采购活动；（二）中标成交后无正当理由拒不签订政府采购合同；（三）未按照采购文件约定的事项签订政府采购合同；（四）将政府采购合同转包或者违法分包；（五）提供虚假材料谋取中标；（六）供应商、采购人、代理机构恶意串通。"⟩, .companionNorm, "结果六项检查"⟩] }
  (
    @RuleGauge.Contest.inspectionItems,
    @RuleGauge.Contest.missedInspection)

@[legal_model] def ruleCK27020 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 20, "条文"⟩,
      "财政部门应当成立检查组，检查人员由财政部门工作人员组成。根据需要，财政部门可以聘请专门机构或具有专门知识的人员协助检查人员开展检查工作。每组检查人员中，行政执法人员不得少于2人。检查组人员与被检查单位有利害关系的，应当回避。"⟩
    methods := [.literal, .systematic]
    conclusion := "执法人员至少两名并排除辅助人员及利害关系人"
    scopeNote := "仅剩判断：利害关系认定、执法资格与证件真伪、是否\"根据需要\"聘请协助人员" }
  @RuleGauge.Contest.validTeam

@[legal_model] def ruleCK27021 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 21, "条文"⟩,
      "检查实施前，财政部门对检查组人员开展集中业务培训和工作纪律培训，明确检查重点、检查标准及工作要求等。"⟩
    methods := [.literal, .systematic]
    conclusion := "业务与纪律两类培训均须先于检查开始"
    scopeNote := "仅剩判断：培训是否\"集中\"开展、是否明确了检查重点、检查标准及工作要求" }
  @RuleGauge.Contest.inspectionTraining

@[legal_model] def ruleCK27022 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 22, "条文"⟩,
      "财政部门按照本办法的规定确定被检查的代理机构名单，向代理机构送达检查通知书。代理机构自收到检查通知书之日起5个工作日内，按要求报送其在检查当期内代理的所有政府采购项目清单。"⟩
    methods := [.literal, .systematic]
    conclusion := "首次通知收到后五工作日项目清单"
    scopeNote := "仅剩判断：收到通知书的日期（事实）、报送是否符合通知书的\"要求\"、检查当期代理了哪些项目（事实）"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 23, "条文"⟩,
      "财政部门随机选取一定数量的检查项目，书面通知代理机构。代理机构自收到通知之日起10个工作日内，按要求整理被检查项目的相关文件、数据和资料，形成自查报告，一并报送财政部门。"⟩, .relatedProvision, "随机选项目书面通知及收到后十工作日自查"⟩,
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 30, "条文"⟩,
      "省级财政部门在处理处罚结束后的15个工作日内，汇总本地区检查情况及处理处罚信息，撰写检查工作报告报送财政部。财政部汇总各地区检查情况及处理处罚信息，形成全国检查工作报告。"⟩, .relatedProvision, "处理处罚结束后十五工作日省级报告"⟩] }
  @RuleGauge.Contest.inspectionClocks

@[legal_model] def ruleCK27023 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 23, "条文"⟩,
      "财政部门随机选取一定数量的检查项目，书面通知代理机构。代理机构自收到通知之日起10个工作日内，按要求整理被检查项目的相关文件、数据和资料，形成自查报告，一并报送财政部门。"⟩
    methods := [.literal, .systematic]
    conclusion := "随机选项目书面通知及收到后十工作日自查"
    scopeNote := "仅剩判断：选取是否随机、\"一定数量\"是多少、自查报告及材料是否真实完整" }
  @RuleGauge.Contest.sampledNotice

@[legal_model] def ruleCK27024 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 24, "条文"⟩,
      "检查组对代理机构提供的文件、数据和资料进行书面审查，如实记录和编制工作底稿，并将相关证明材料作为工作底稿附件。"⟩
    methods := [.literal, .systematic]
    conclusion := "书面审查底稿每项问题均附证明材料"
    scopeNote := "仅剩判断：是否\"如实\"记录、证明材料是否真实" }
  @RuleGauge.Contest.workingPapers

@[legal_model] def ruleCK27026 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 26, "条文"⟩,
      "财政部门在实施检查过程中，有权要求代理机构说明情况，调阅项目资料，必要时可延伸检查项目涉及的采购人、评审专家、供应商，向相关单位和个人调查、核实有关情况。前款规定的单位和个人应当积极配合监督检查，如实提供相关资料，不得拒绝、拖延、阻挠、逃避检查，不得转移、隐匿、销毁相关证据材料。"⟩
    methods := [.literal, .systematic]
    conclusion := "延伸检查限于项目涉及的采购人专家供应商；必要时另可向相关单位和个人调查核实；被延伸检查和被调查核实的单位、个人均负配合义务"
    scopeNote := "仅剩判断：“必要时”、是否“相关”、配合是否“积极”“如实”、有无拒绝拖延阻挠逃避检查或转移隐匿销毁证据（事实）；评审专家及其他相关单位、个人拒绝检查不在第27条第三款之列，候选依据为财政部令第69号第25条（一），69号令是否覆盖政府采购监督检查待律师核（refusalLaw 未核定时返回待核）" }
  @RuleGauge.Contest.cooperation

@[legal_model] def ruleCK27027 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 27, "条文"⟩,
      "检查中发现代理机构存在违法违规行为的，由财政部门按照《中华人民共和国政府采购法》及其实施条例等有关规定作出处理处罚。同时，延伸检查中发现采购人、评审专家、供应商存在违法违规行为的，由财政部门依法作出处理处罚。检查中发现国家公职人员涉嫌违法违规的，移送纪检监察机关处理。检查中发现涉嫌犯罪的，依法移送有关机关处理。采购人、代理机构、供应商拒绝监督检查的，由财政部门按照《中华人民共和国政府采购法》有关规定作出处理处罚。"⟩
    methods := [.literal, .systematic]
    conclusion := "财政处罚、纪检监察、司法移送并存及拒检处罚依据"
    scopeNote := "仅剩判断：是否构成\"拒绝\"检查、是否涉嫌违法犯罪、罚款在法第71条（条例第66条10万元以下）或法第77条档内的具体数额；评审专家等拒绝检查：69号令第25条（一）是否适用未核定时交人工，核定适用后进财政部门处罚（责令限期改正、警告）" }
  @RuleGauge.Contest.inspectionReferrals

@[legal_model] def ruleCK27033 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 33, "条文"⟩,
      "检查组人员应当遵守国家有关保密规定，不得泄露检查中知悉的国家秘密、商业秘密及个人隐私，不得将检查中取得的资料、获取的信息用于与检查工作无关的事项。"⟩
    methods := [.literal, .systematic]
    conclusion := "保密与禁止无关使用"
    scopeNote := "仅剩判断：是否属国家秘密、商业秘密、个人隐私，用途是否与检查\"无关\"" }
  @RuleGauge.Contest.inspectionPrivacy

end RuleGauge.Sources.Contest.Inspection

-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Route
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender
import CnLaw.Semantics.Economic.GovernmentProcurement.Pipeline
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest

/- Cross-instrument checks. A return value permits only the modeled step. -/
namespace RuleGauge.System

@[legal_model] def subject : Route.Subject → Tender.Object
  | .goods => .goods
  | .services => .services
  | .works => .works

/-- A verified 2026 baseline and national ordinary public tender.
    Special regimes and fixed-price projects require a different branch.
    The review window and authority documents are supplied separately. -/
@[legal_model] structure Project where
  scope : Route.Scope
  construction : Route.Construction
  dateYMD : Nat
  specialProcedure : Bool
  standardised : Bool
  fixedPrice : Bool
  budgetYuan : Nat
  technicalComplexity : Bool
  socialImpact : Bool
  members : List Tender.Member
  chair : Nat
  issued : Nat
  materialNotice : Option Nat
  supplyDays : Nat
  closing : Nat
  allWritten : Bool
  review : Fulfil.Review
  file : Audit.File
  deriving Repr

@[legal_model] def ordinary (p : Project) :=
  Route.regime p.scope p.construction true == .purchase &&
  Tender.applies p.scope.domesticActivity p.scope.covered (subject p.construction.subject)
    .publicCall p.dateYMD &&
  !p.scope.emergency && !p.specialProcedure &&
  (p.file.config.goods == (p.construction.subject == .goods))

@[legal_model] def times (p : Project) :=
  Fulfil.tenderTiming p.issued p.closing p.supplyDays p.materialNotice p.allWritten

@[legal_model] def committee (p : Project) :=
  Tender.panel ⟨p.budgetYuan,p.technicalComplexity,p.socialImpact⟩ p.members p.chair

/-- This adapter assumes amounts in yuan throughout, including budget and
    price limits. No automatic conversion between fen and yuan. -/
@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive Stage where
  | otherLaw | checkWindow | otherMethod | inconsistentBudget | insufficientTime
  | bidStage (s : Audit.Stage) | checkPanel | checkReview | eligibleForAward
  deriving DecidableEq, Repr

@[legal_model] def screen (p : Project) : Stage :=
  if !ordinary p then .otherLaw
  else if p.dateYMD < 20260201 || p.dateYMD > 20261213 then .checkWindow
  else if p.standardised || p.fixedPrice then .otherMethod
  else if p.budgetYuan != p.file.rules.budget then .inconsistentBudget
  else if !times p then .insufficientTime
  else
    let s := (Audit.assess p.file).stage
    if s == .noOpen || s == .noEvaluate || s == .invalidInput then .bidStage s
    else if !committee p then .checkPanel
    else if !Fulfil.mayContinue p.review then .checkReview
    else if s ≠ .ranked then .bidStage s
    else .eligibleForAward

theorem cannotDivertWorks (p : Project) (h : p.construction.linked = true) :
    screen p = .otherLaw := by
  have no : ordinary p = false := by
    unfold ordinary
    cases c : p.scope.covered <;> simp [Route.regime, h, c]
  simp [screen, no]

theorem screenGate (p : Project) (h : screen p = .eligibleForAward) :
    ordinary p = true ∧ times p = true ∧ committee p = true ∧
    Fulfil.mayContinue p.review = true ∧ (Audit.assess p.file).stage = .ranked := by
  unfold screen at h
  dsimp only at h
  repeat' first | contradiction | split at h
  simp_all

theorem eligibleEvidence (p : Project) (h : screen p = .eligibleForAward) :
    p.file.idsFor .pending = [] ∧ 3 ≤ groupCount p.file.config p.file.admitted ∧
    check p.file.config p.file.admitted = .ok () := by
  have g := Audit.ranked_gate _ (screenGate p h).2.2.2.2
  exact ⟨g.2.1,g.2.2.1,g.2.2.2.1⟩

@[legal_model] def leaders (rs : List Rank) (basis : Tender.PriceBasis) : List Nat :=
  (rs.filter (fun r => (if basis == .original then r.byOriginal else r.byAdjusted) == 1)).map Rank.id

@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive Decision where
  | halted (atStage : Stage)
  | priceBasisMatters (original adjusted : List Nat)
  | outcome (value : Fulfil.Outcome)
  deriving DecidableEq, Repr

@[legal_model] def decideAward (p : Project) (choice : Nat) (specified usedSpecified random : Bool) : Decision :=
  let s := screen p
  if s ≠ .eligibleForAward then .halted s
  else
    let rs := (Audit.assess p.file).ranks
    let a := leaders rs .original
    let b := leaders rs .discounted
    if a ≠ b then .priceBasisMatters a b
    else .outcome (Fulfil.choose a choice specified usedSpecified random)

theorem decisionNotBypass (p : Project) (winner : Nat) (a b c : Bool) (r : Fulfil.Outcome)
    (h : decideAward p winner a b c = .outcome r) :
    screen p = .eligibleForAward ∧
    leaders (Audit.assess p.file).ranks .original = leaders (Audit.assess p.file).ranks .discounted := by
  unfold decideAward at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · contradiction
  simp_all

theorem clocksAgree (i t : Nat) : Tender.earliest .bid i t = Fulfil.earliestClose i (some t) := rfl

theorem timingBridge (i t c w : Nat) (written : Bool) :
    Fulfil.tenderTiming i c w (some t) written = true ↔
      5 ≤ w ∧ Tender.qualifiesChange false false true true written .bid i t c = true := by
  rw [Fulfil.material_timing]
  simp only [Tender.qualifiesChange,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    Tender.jointBound]
  cases written <;> simp <;> omega

theorem dissentCoherent (d s r : Bool) :
    Tender.assentsToReport d s r = !Fulfil.dissentRecorded d s r := rfl

/-- Keep the trigger facts separate. Assistance under Order 94 art. 14
    alone does not count as re-evaluation. A completed art. 67 reconstitution
    and a result change caused by the reply each add a duty. -/
@[legal_model] structure Events where
  original : Tender.Recheck
  actuallyReassessed : Bool
  evaluationChanged : Bool
  newPanelEvaluated : Bool
  assistedReply : Bool
  reply : Bool
  before : Option Nat
  after : Option Nat
  termsChangedByReply : Bool
  deriving Repr

@[legal_model] def mustReport (e : Events) :=
  Tender.reportAfter e.original e.actuallyReassessed e.evaluationChanged ||
    e.newPanelEvaluated || (e.reply && Contest.changeReport e.before e.after e.termsChangedByReply)

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Reporting where
  | inconsistentEvents | checkAuthority | required | noListedTrigger
  deriving DecidableEq, Repr

/-- Report absence is never used to validate an unauthorised reassessment.
    Changes in terms are facts causally attributed to a reply, not permission. -/
@[legal_model] def reporting (e : Events) : Reporting :=
  if (e.termsChangedByReply && !e.reply) ||
      (e.evaluationChanged && !(e.actuallyReassessed || e.newPanelEvaluated))
    then .inconsistentEvents
  else if e.actuallyReassessed && !Tender.organised e.original true then .checkAuthority
  else if mustReport e then .required else .noListedTrigger

theorem lockedReassessment (n : Nat) :
    reporting ⟨.locked,true,false,false,false,false,some n,some n,false⟩ =
      .checkAuthority := rfl

theorem assistedOnly (n : Nat) :
    reporting ⟨.locked,false,false,false,true,true,some n,some n,false⟩ =
      .noListedTrigger := by simp [reporting, mustReport, Tender.combinedReport,
        Tender.organised, Contest.changeReport]

theorem reportingBridge (e : Events) (r : Fulfil.Review)
    (ok : Fulfil.reviewOK r = true) (link : r.reReviewed = Tender.organised e.original e.actuallyReassessed)
    (held : r.reReviewed = true) : mustReport e = true ∧ r.writtenReport = true := by
  refine ⟨?_, (Fulfil.rereview_report r ok held).2⟩
  simp [mustReport, Tender.combinedReport, ← link, held]

theorem sameWinnerCanRequireReport (n : Nat) :
    mustReport ⟨.locked,false,false,false,true,true,some n,some n,false⟩ = false ∧
    mustReport ⟨.locked,false,false,false,true,true,some n,some n,true⟩ = true ∧
    mustReport ⟨.requireOriginal,true,false,false,false,false,some n,some n,false⟩ = true := by
  simp [mustReport, Tender.combinedReport, Tender.organised, Contest.changeReport]

end RuleGauge.System

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.System

@[legal_model] def ruleGPL002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 2, "条文"⟩,
      "在中华人民共和国境内进行的政府采购适用本法。本法所称政府采购，是指各级国家机关、事业单位和团体组织，使用财政性资金采购依法制定的集中采购目录以内的或者采购限额标准以上的货物、工程和服务的行为。政府集中采购目录和采购限额标准依照本法规定的权限制定。本法所称采购，是指以合同方式有偿取得货物、工程和服务的行为，包括购买、租赁、委托、雇用等。本法所称货物，是指各种形态和种类的物品，包括原材料、燃料、设备、产品等。本法所称工程，是指建设工程，包括建筑物和构筑物的新建、改建、扩建、装修、拆除、修缮等。本法所称服务，是指除货物和工程以外的其他政府采购对象。"⟩
    methods := [.literal, .systematic]
    conclusion := "境内、三类主体、财政性资金、目录以内或限额以上、有偿合同"
    scopeNote := "仅剩判断：标的是否为物品、是否属建设工程（事实认定）、合同是否有偿（事实认定）、列举外取得方式与工程行为（“等”）；目录与限额数额由有权机关公布，外部输入"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 7, "条文"⟩,
      "政府采购工程以及与工程建设有关的货物、服务，采用招标方式采购的，适用《中华人民共和国招标投标法》及其实施条例；采用其他方式采购的，适用政府采购法及本条例。前款所称工程，是指建设工程，包括建筑物和构筑物的新建、改建、扩建及其相关的装修、拆除、修缮等；所称与工程建设有关的货物，是指构成工程不可分割的组成部分，且为实现工程基本功能所必需的设备、材料等；所称与工程建设有关的服务，是指为完成工程所需的勘察、设计、监理等服务。政府采购工程以及与工程建设有关的货物、服务，应当执行政府采购政策。"⟩, .companionNorm, "工程及与工程有关货物服务的法律适用分流"⟩] }
  (
    @RuleGauge.System.subject,
    @RuleGauge.System.ordinary)

@[legal_model] def ruleGPL035 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 35, "条文"⟩,
      "货物和服务项目实行招标方式采购的，自招标文件开始发出之日起至投标人提交投标文件截止之日止，不得少于二十日。"⟩
    methods := [.literal, .systematic]
    conclusion := "发出至截止至少20日并叠加重大修改"
    scopeNote := "日轴须预先校准"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 27, "条文"⟩,
      "采购人或者采购代理机构可以对已发出的招标文件、资格预审文件、投标邀请书进行必要的澄清或者修改，但不得改变采购标的和资格条件。澄清或者修改应当在原公告发布媒体上发布澄清公告。澄清或者修改的内容为招标文件、资格预审文件、投标邀请书的组成部分。澄清或者修改的内容可能影响投标文件编制的，采购人或者采购代理机构应当在投标截止时间至少15日前，以书面形式通知所有获取招标文件的潜在投标人；不足15日的，采购人或者采购代理机构应当顺延提交投标文件的截止时间。澄清或者修改的内容可能影响资格预审申请文件编制的，采购人或者采购代理机构应当在提交资格预审申请文件截止时间至少3日前，以书面形式通知所有获取资格预审文件的潜在投标人；不足3日的，采购人或者采购代理机构应当顺延提交资格预审申请文件的截止时间。"⟩, .companionNorm, "变更禁区及20/15/3日联合下界"⟩] }
  @RuleGauge.System.times

@[legal_model] def ruleMOF87047 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 47, "条文"⟩,
      "评标委员会由采购人代表和评审专家组成，成员人数应当为5人以上单数，其中评审专家不得少于成员总数的三分之二。采购项目符合下列情形之一的，评标委员会成员人数应当为7人以上单数：（一）采购预算金额在1000万元以上；（二）技术复杂；（三）社会影响较大。评审专家对本单位的采购项目只能作为采购人代表参与评标，本办法第四十八条第二款规定情形除外。采购代理机构工作人员不得参加由本机构代理的政府采购项目的评标。评标委员会成员名单在评标结果公告前应当保密。"⟩
    methods := [.literal, .systematic]
    conclusion := "金额人数比例角色名单与保密"
    scopeNote := "仅剩判断：项目是否\"技术复杂\"、\"社会影响较大\"" }
  @RuleGauge.System.committee

@[legal_model] def ruleCK26002019 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 3, "施行日期"⟩,
      "本通知自2026年2月1日起施行。"⟩
    methods := [.literal, .systematic]
    conclusion := "自2026年2月1日起施行；公告日与评审日在同一侧时可判，跨施行日返回待定；System.screen对施行前日期一律转人工窗口检查"
    scopeNote := "仅剩判断：以公告日还是评审日判断是否适用（原文未明，跨施行日返回待定）" }
  @RuleGauge.System.screen

@[legal_model] def ruleMOF87031 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 31, "条文"⟩,
      "采用最低评标价法的采购项目，提供相同品牌产品的不同投标人参加同一合同项下投标的，以其中通过资格审查、符合性审查且报价最低的参加评标；报价相同的，由采购人或者采购人委托评标委员会按照招标文件规定的方式确定一个参加评标的投标人，招标文件未规定的采取随机抽取方式确定，其他投标无效。使用综合评分法的采购项目，提供相同品牌产品且通过资格审查、符合性审查的不同投标人参加同一合同项下投标的，按一家投标人计算，评审后得分最高的同品牌投标人获得中标人推荐资格；评审得分相同的，由采购人或者采购人委托评标委员会按照招标文件规定的方式确定一个投标人获得中标人推荐资格，招标文件未规定的采取随机抽取方式确定，其他同品牌投标人不作为中标候选人。非单一产品采购项目，采购人应当根据采购项目技术构成、产品价格比重等合理确定核心产品，并在招标文件中载明。多家投标人提供的核心产品品牌相同的，按前两款规定处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "最低评标价法同品牌取最低价参评；综合评分法同品牌按评审得分选一人获推荐资格，并列待外部决定，未获资格者仍计入基准价"
    scopeNote := "仅剩判断：核心产品是否按技术构成、价格比重\"合理确定\"，品牌是否相同（事实认定）；招标文件规定的确定方式及随机抽取结果外置；按一家投标人计算能否延伸到财库〔2026〕2号低价审查的均值和次低价原文未明，待律师判断" }
  @RuleGauge.System.leaders

@[legal_model] def ruleMOF87068 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 68, "条文"⟩,
      "采购代理机构应当在评标结束后2个工作日内将评标报告送采购人。采购人应当自收到评标报告之日起５个工作日内，在评标报告确定的中标候选人名单中按顺序确定中标人。中标候选人并列的，由采购人或者采购人委托评标委员会按照招标文件规定的方式确定中标人；招标文件未规定的，采取随机抽取的方式确定。采购人自行组织招标的，应当在评标结束后5个工作日内确定中标人。采购人在收到评标报告5个工作日内未按评标报告推荐的中标候选人顺序确定中标人，又不能说明合法理由的，视同按评标报告推荐的顺序确定排名第一的中标候选人为中标人。"⟩
    methods := [.literal, .systematic]
    conclusion := "自办及委托分轨、并列、逾期无理由视同首名；按排名取最高名次者，并列按文件方式或随机"
    scopeNote := "仅剩判断：未按顺序定标能否说明合法理由；自行组织招标时视同规则的起算点原文未明（原文以收到评标报告起算），转人工" }
  @RuleGauge.System.decideAward

@[legal_model] def ruleMOF87069 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 69, "条文"⟩,
      "采购人或者采购代理机构应当自中标人确定之日起2个工作日内，在省级以上财政部门指定的媒体上公告中标结果，招标文件应当随中标结果同时公告。中标结果公告内容应当包括采购人及其委托的采购代理机构的名称、地址、联系方式，项目名称和项目编号，中标人名称、地址和中标金额，主要中标标的的名称、规格型号、数量、单价、服务要求，中标公告期限以及评审专家名单。中标公告期限为1个工作日。邀请招标采购人采用书面推荐方式产生符合资格条件的潜在投标人的，还应当将所有被推荐供应商名单和推荐理由随中标结果同时公告。在公告中标结果的同时，采购人或者采购代理机构应当向中标人发出中标通知书；对未通过资格审查的投标人，应当告知其未通过的原因；采用综合评分法评审的，还应当告知未中标人本人的评审得分与排序。"⟩
    methods := [.literal, .systematic]
    conclusion := "两工作日内公告、期限一天、同时发书和个别告知；公告与通知书同日、未通过资格审查者告知原因、综合评分法逐个告知未中标人本人得分排序；与财办库〔2023〕243号第二项衔接：2023-12-08起发布的结果公告，最低评标价法须载价格扣除后的评审报价，综合评分法须载中标人评审总得分，施行前发布的只按本条"
    scopeNote := "无（公告各项内容与发布日为事实输入；发布日缺且公告未载评审报价/总得分时返回待核）" }
  (
    @RuleGauge.System.mustReport,
    @RuleGauge.System.reporting)

end RuleGauge.Sources.System

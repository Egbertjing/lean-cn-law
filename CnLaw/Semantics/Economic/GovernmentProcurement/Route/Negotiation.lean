-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Choice

namespace RuleGauge.Route

/-- Only competitive panels under MOF74 or 财库214. An ordinary panel has
    at least one buyer representative; the remaining members are experts. -/
@[legal_model] def panelSize (raised : Bool) (n e : Nat) : Bool :=
  (if raised then 5 else 3) ≤ n && n % 2 == 1 && e < n && 2*n ≤ 3*e

theorem minimumExperts (raised : Bool) (n e : Nat) :
    panelSize raised n e = true ↔ (if raised then 5 else 3) ≤ n ∧
      n % 2 = 1 ∧ e < n ∧ (2*n + 2) / 3 ≤ e := by
  simp [panelSize, and_assoc]
  omega

@[legal_model] def panel74 (negotiation complexProfessional random hardToDraw consent lawyer
    raised : Bool) (members experts : Nat) : Bool :=
  panelSize raised members experts &&
  (random || (negotiation && complexProfessional && hardToDraw && consent)) &&
  (!(negotiation && complexProfessional) || lawyer)

theorem inquiry_random (c r h a l b : Bool) (n e : Nat) :
    panel74 false c r h a l b n e = true ↔ panelSize b n e = true ∧ r = true := by
  simp [panel74]

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Invite where
  | notice | database (province random : Bool)
  | recommendation (bothWritten : Bool) (buyer : Nat)
  deriving Repr, Inhabited

/-- Supply distinct, qualified invitee identities. The count is not a count of
    effective quotes. A special two-firm conversion bypasses this stage. -/
@[legal_model] def invitations (mode : Invite) (ids : List Nat) : Bool :=
  let n := ids.eraseDups.length
  3 ≤ n && match mode with
  | .notice => true
  | .database p r => p && r
  | .recommendation w b => w && 2*b ≤ n

theorem recommendationCap (ids : List Nat) (w : Bool) (b : Nat)
    (ok : invitations (.recommendation w b) ids = true) :
    b ≤ ids.eraseDups.length / 2 := by
  simp [invitations] at ok
  omega

@[legal_model] def depositOK (budget amount : Nat) (nonCash inTime : Bool) : Bool :=
  amount == 0 || (nonCash && inTime && 50*amount ≤ budget)

theorem deposit_cap (b a : Nat) (n t : Bool) (ok : depositOK b a n t = true) :
    a ≤ b / 50 := by
  simp [depositOK] at ok
  grind

@[legal_model] def responseWindow (issued deadline minimum changeMinimum : Nat)
    (material : Option Nat) (allInWriting : Bool) : Bool :=
  issued + minimum ≤ deadline &&
  match material with
  | none => true
  | some day => allInWriting && issued ≤ day && day + changeMinimum ≤ deadline

/-- MOF74 第29条 (negotiation) and 第45条 (inquiry): at least 3 workdays from
    issue to the first-response deadline; a material clarification at least 3
    workdays before it. All arguments are workday ordinals, not calendar days. -/
@[legal_model] def response74 (issued deadline : Nat) (material : Option Nat) (allInWriting : Bool) : Bool :=
  responseWindow issued deadline 3 3 material allInWriting

theorem shift74 (i d c : Nat) (w : Bool) :
    response74 i d (some c) w = true ↔ w = true ∧ i ≤ c ∧ c + 3 ≤ d := by
  simp [response74, responseWindow]
  grind

@[legal_model] structure Conversion where
  subject : Subject
  openTender : Bool
  submitted : List Nat
  responsive : List Nat
  approval : Approval
  localFinance : Bool
  carriesDemand : Bool
  confirmed : Bool
  noticeProof : Bool
  challengeReport : Bool
  committeeOpinion : Bool
  expertOpinions : List Nat
  deriving Repr, Inhabited

/-- MOF74 art. 27(2). If only two submitted, both are carried over.
    Otherwise the legally relevant pair is the two responsive suppliers.
    Do not infer later qualification or successful negotiation from this. -/
@[legal_model] def Conversion.pair (c : Conversion) : List Nat :=
  if c.submitted.eraseDups.length == 2 then c.submitted.eraseDups else c.responsive.eraseDups

@[legal_model] def Conversion.support (c : Conversion) : Bool :=
  c.noticeProof && c.challengeReport && (c.committeeOpinion || 3 ≤ c.expertOpinions.eraseDups.length)

@[legal_model] def Conversion.ready (c : Conversion) : Bool :=
  c.subject != .works && c.openTender && c.responsive.all c.submitted.contains &&
  c.pair.length == 2 && c.localFinance && c.approval.prior true &&
  c.carriesDemand && c.confirmed && c.support

theorem conversion_needs_two (c : Conversion) (h : c.ready = true) :
    c.submitted.eraseDups.length = 2 ∨ c.responsive.eraseDups.length = 2 := by
  simp [Conversion.ready, Conversion.pair] at h
  split at h <;> grind

theorem conversion_no_works (c : Conversion) (h : c.subject = .works) :
    c.ready = false := by simp [Conversion.ready, h]

@[legal_model] structure FinalOffer where
  id : Nat
  raw : Nat
  evaluated : Nat
  responsive : Bool
  quality : Bool
  service : Bool
  deriving Repr, DecidableEq, Inhabited

@[legal_model] def FinalOffer.accepted (budget : Nat) (x : FinalOffer) : Bool :=
  x.responsive && x.quality && x.service && x.raw ≤ budget

/-- A report lists a top segment, possibly all acceptable offers. Equal
    evaluated prices do not imply an automatic tie-break. -/
@[legal_model] def report74 (budget minimum : Nat) (pool report : List FinalOffer) : Bool :=
  decide (pool.map FinalOffer.id).Nodup && decide (report.map FinalOffer.id).Nodup &&
  minimum ≤ report.length &&
  report.all (fun x => decide (x ∈ pool) && x.accepted budget) &&
  decide (report.Pairwise (fun x y => x.evaluated ≤ y.evaluated)) &&
  pool.all (fun y => !y.accepted budget || decide (y ∈ report) ||
    report.all (fun x => x.evaluated ≤ y.evaluated))

theorem reported_lowest {b n : Nat} {pool rest : List FinalOffer} {x : FinalOffer}
    (h : report74 b n pool (x :: rest) = true) :
    x ∈ pool ∧ x.accepted b = true ∧
      ∀ y ∈ pool, y.accepted b = true → x.evaluated ≤ y.evaluated := by
  simp only [report74, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', List.pairwise_cons] at h
  have hx := h.1.1.2 x (by simp)
  refine ⟨hx.1, hx.2, ?_⟩
  intro y hy ok
  rcases h.2 y hy with (bad|ins)|omitted
  · simp [ok] at bad
  · rcases List.mem_cons.mp ins with rfl|m
    · exact Nat.le_refl _
    · exact h.1.2.1 y m
  · exact omitted x (by simp)

@[legal_model] def convertedReport (c : Conversion) (budget : Nat) (pool report : List FinalOffer) : Bool :=
  c.ready && pool.all (fun x => c.pair.contains x.id) && report74 budget 2 pool report

theorem converted_not_one (c : Conversion) (b : Nat) (xs : List FinalOffer) (x : FinalOffer) :
    convertedReport c b xs [x] = false := by simp [convertedReport, report74]

@[legal_model] def stop74 (minimum qualifying withinBudget : Nat) (lostGround fairnessViolation : Bool) : Bool :=
  lostGround || fairnessViolation || qualifying < minimum || withinBudget < minimum

theorem stop_ordinary (n m : Nat) :
    stop74 3 n m false false = false ↔ 3 ≤ n ∧ 3 ≤ m := by
  simp [stop74]

@[legal_model] def negotiationChange (techServiceOrDraft buyerConfirmed writtenAll simultaneously : Bool) : Bool :=
  techServiceOrDraft && buyerConfirmed && writtenAll && simultaneously

@[legal_model] def inquiryFixed (technical service procedure selection contract priceChanged : Bool)
    (quotes : Nat) : Bool :=
  !(technical || service || procedure || selection || contract || priceChanged) && quotes == 1

theorem inquiry_single (a b c d e f : Bool) (n : Nat)
    (h : inquiryFixed a b c d e f n = true) : n = 1 ∧ f = false := by
  simp [inquiryFixed] at h
  grind

@[legal_model] def soleNoticeDue (s : Subject) (g : Grounds) (budget threshold : Nat) : Bool :=
  s != .works && g.uniqueSource && threshold ≤ budget

/-- MOF74 第38条: the publicity period is at least 5 workdays (`workdays`
    counts workdays, not calendar days). -/
@[legal_model] def soleNotice (due designated complete beforeApproval submitted : Bool) (workdays : Nat) : Bool :=
  !due || (designated && complete && beforeApproval && submitted && 5 ≤ workdays)

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive ObjectionResult where
  | overdueOrInconsistent | switchMethod | fileWithFinance
  deriving Repr, DecidableEq

/-- One timely written objection. The five-workday clock starts at expiry
    of the notice, not at first receipt of an objection. -/
@[legal_model] def soleObjection (expiry review : Nat) (upheld : Bool) : ObjectionResult :=
  if review < expiry || expiry + 5 < review then .overdueOrInconsistent
  else if upheld then .switchMethod else .fileWithFinance

theorem objection_switch (d t : Nat) (h : d ≤ t) (m : t ≤ d + 5) :
    soleObjection d t true = .switchMethod := by
  simp [soleObjection, Nat.not_lt.mpr h, Nat.not_lt.mpr m]

@[legal_model] def singleStop (lost unfair : Bool) (quote budget : Nat) : Bool :=
  lost || unfair || budget < quote

theorem single_equal_price (b : Nat) : singleStop false false b b = false := by
  simp [singleStop]

end RuleGauge.Route

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Route.Negotiation

@[legal_model] def ruleMOF74007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof74" "政府采购非招标采购方式管理办法", "2014-02-01", 7, "条文"⟩,
      "竞争性谈判小组或者询价小组由采购人代表和评审专家共3人以上单数组成，其中评审专家人数不得少于竞争性谈判小组或者询价小组成员总数的2/3。采购人不得以评审专家身份参加本部门或本单位采购项目的评审。采购代理机构人员不得参加本机构代理的采购项目的评审。达到公开招标数额标准的货物或者服务采购项目，或者达到招标规模标准的政府采购工程，竞争性谈判小组或者询价小组应当由5人以上单数组成。采用竞争性谈判、询价方式采购的政府采购项目，评审专家应当从政府采购评审专家库内相关专业的专家名单中随机抽取。技术复杂、专业性强的竞争性谈判采购项目，通过随机方式难以确定合适的评审专家的，经主管预算单位同意，可以自行选定评审专家。技术复杂、专业性强的竞争性谈判采购项目，评审专家中应当包含1名法律专家。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第74号第7条为依据，核对非招标采购中本组函数列明的条件。"
    scopeNote := "非招标项目的邀请、保证金、响应、评审与终止按程序阶段核验。" }
  (
    @RuleGauge.Route.panelSize,
    @RuleGauge.Route.panel74)

@[legal_model] def ruleMOF74012 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof74" "政府采购非招标采购方式管理办法", "2014-02-01", 12, "条文"⟩,
      "采购人、采购代理机构应当通过发布公告、从省级以上财政部门建立的供应商库中随机抽取或者采购人和评审专家分别书面推荐的方式邀请不少于3家符合相应资格条件的供应商参与竞争性谈判或者询价采购活动。符合政府采购法第二十二条第一款规定条件的供应商可以在采购活动开始前加入供应商库。财政部门不得对供应商申请入库收取任何费用，不得利用供应商库进行地区和行业封锁。采取采购人和评审专家书面推荐方式选择供应商的，采购人和评审专家应当各自出具书面推荐意见。采购人推荐供应商的比例不得高于推荐供应商总数的50%。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第74号第12条为依据，核对非招标采购中本组函数列明的条件。"
    scopeNote := "非招标项目的邀请、保证金、响应、评审与终止按程序阶段核验。" }
  @RuleGauge.Route.invitations

@[legal_model] def ruleMOF74014 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof74" "政府采购非招标采购方式管理办法", "2014-02-01", 14, "条文"⟩,
      "采购人、采购代理机构可以要求供应商在提交响应文件截止时间之前交纳保证金。保证金应当采用支票、汇票、本票、网上银行支付或者金融机构、担保机构出具的保函等非现金形式交纳。保证金数额应当不超过采购项目预算的2%。供应商为联合体的，可以由联合体中的一方或者多方共同交纳保证金，其交纳的保证金对联合体各方均具有约束力。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第74号第14条为依据，核对非招标采购中本组函数列明的条件。"
    scopeNote := "非招标项目的邀请、保证金、响应、评审与终止按程序阶段核验。" }
  @RuleGauge.Route.depositOK

@[legal_model] def ruleMOF74029 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof74" "政府采购非招标采购方式管理办法", "2014-02-01", 29, "条文"⟩,
      "从谈判文件发出之日起至供应商提交首次响应文件截止之日止不得少于3个工作日。提交首次响应文件截止之日前，采购人、采购代理机构或者谈判小组可以对已发出的谈判文件进行必要的澄清或者修改，澄清或者修改的内容作为谈判文件的组成部分。澄清或者修改的内容可能影响响应文件编制的，采购人、采购代理机构或者谈判小组应当在提交首次响应文件截止之日3个工作日前，以书面形式通知所有接收谈判文件的供应商，不足3个工作日的，应当顺延提交首次响应文件截止之日。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第74号第29条为依据，核对非招标采购中本组函数列明的条件。"
    scopeNote := "非招标项目的邀请、保证金、响应、评审与终止按程序阶段核验。"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof74" "政府采购非招标采购方式管理办法", "2014-02-01", 45, "条文"⟩,
      "从询价通知书发出之日起至供应商提交响应文件截止之日止不得少于3个工作日。提交响应文件截止之日前，采购人、采购代理机构或者询价小组可以对已发出的询价通知书进行必要的澄清或者修改，澄清或者修改的内容作为询价通知书的组成部分。澄清或者修改的内容可能影响响应文件编制的，采购人、采购代理机构或者询价小组应当在提交响应文件截止之日3个工作日前，以书面形式通知所有接收询价通知书的供应商，不足3个工作日的，应当顺延提交响应文件截止之日。"⟩, .relatedProvision, "非招标项目的邀请、保证金、响应、评审与终止按程序阶段核验。"⟩] }
  @RuleGauge.Route.responseWindow

@[legal_model] def ruleMOF74015 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof74" "政府采购非招标采购方式管理办法", "2014-02-01", 15, "条文"⟩,
      "供应商应当在谈判文件、询价通知书要求的截止时间前，将响应文件密封送达指定地点。在截止时间后送达的响应文件为无效文件，采购人、采购代理机构或者谈判小组、询价小组应当拒收。供应商在提交询价响应文件截止时间前，可以对所提交的响应文件进行补充、修改或者撤回，并书面通知采购人、采购代理机构。补充、修改的内容作为响应文件的组成部分。补充、修改的内容与响应文件不一致的，以补充、修改的内容为准。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第74号第15条为依据，核对非招标采购中本组函数列明的条件。"
    scopeNote := "非招标项目的邀请、保证金、响应、评审与终止按程序阶段核验。" }
  @RuleGauge.Route.response74

@[legal_model] def ruleMOF74027 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof74" "政府采购非招标采购方式管理办法", "2014-02-01", 27, "条文"⟩,
      "符合下列情形之一的采购项目，可以采用竞争性谈判方式采购：（一）招标后没有供应商投标或者没有合格标的，或者重新招标未能成立的；（二）技术复杂或者性质特殊，不能确定详细规格或者具体要求的；（三）非采购人所能预见的原因或者非采购人拖延造成采用招标所需时间不能满足用户紧急需要的；（四）因艺术品采购、专利、专有技术或者服务的时间、数量事先不能确定等原因不能事先计算出价格总额的。公开招标的货物、服务采购项目，招标过程中提交投标文件或者经评审实质性响应招标文件要求的供应商只有两家时，采购人、采购代理机构按照本办法第四条经本级财政部门批准后可以与该两家供应商进行竞争性谈判采购，采购人、采购代理机构应当根据招标文件中的采购需求编制谈判文件，成立谈判小组，由谈判小组对谈判文件进行确认。符合本款情形的，本办法第三十三条、第三十五条中规定的供应商最低数量可以为两家。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第74号第27条为依据，核对非招标采购中本组函数列明的条件。"
    scopeNote := "非招标项目的邀请、保证金、响应、评审与终止按程序阶段核验。"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof74" "政府采购非招标采购方式管理办法", "2014-02-01", 28, "条文"⟩,
      "符合本办法第二十七条第一款第一项情形和第二款情形，申请采用竞争性谈判采购方式时，除提交本办法第五条第一至三项规定的材料外，还应当提交下列申请材料：（一）在省级以上财政部门指定的媒体上发布招标公告的证明材料；（二）采购人、采购代理机构出具的对招标文件和招标过程是否有供应商质疑及质疑处理情况的说明；（三）评标委员会或者3名以上评审专家出具的招标文件没有不合理条款的论证意见。"⟩, .relatedProvision, "非招标项目的邀请、保证金、响应、评审与终止按程序阶段核验。"⟩] }
  (
    @RuleGauge.Route.Conversion.pair,
    @RuleGauge.Route.Conversion.ready)

@[legal_model] def ruleMOF74028 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof74" "政府采购非招标采购方式管理办法", "2014-02-01", 28, "条文"⟩,
      "符合本办法第二十七条第一款第一项情形和第二款情形，申请采用竞争性谈判采购方式时，除提交本办法第五条第一至三项规定的材料外，还应当提交下列申请材料：（一）在省级以上财政部门指定的媒体上发布招标公告的证明材料；（二）采购人、采购代理机构出具的对招标文件和招标过程是否有供应商质疑及质疑处理情况的说明；（三）评标委员会或者3名以上评审专家出具的招标文件没有不合理条款的论证意见。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第74号第28条为依据，核对非招标采购中本组函数列明的条件。"
    scopeNote := "非招标项目的邀请、保证金、响应、评审与终止按程序阶段核验。" }
  @RuleGauge.Route.Conversion.support

@[legal_model] def ruleMOF74033 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof74" "政府采购非招标采购方式管理办法", "2014-02-01", 33, "条文"⟩,
      "谈判文件能够详细列明采购标的的技术、服务要求的，谈判结束后，谈判小组应当要求所有继续参加谈判的供应商在规定时间内提交最后报价，提交最后报价的供应商不得少于3家。谈判文件不能详细列明采购标的的技术、服务要求，需经谈判由供应商提供最终设计方案或解决方案的，谈判结束后，谈判小组应当按照少数服从多数的原则投票推荐3家以上供应商的设计方案或者解决方案，并要求其在规定时间内提交最后报价。最后报价是供应商响应文件的有效组成部分。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第74号第33条为依据，核对非招标采购中本组函数列明的条件。"
    scopeNote := "非招标项目的邀请、保证金、响应、评审与终止按程序阶段核验。" }
  @RuleGauge.Route.FinalOffer.accepted

@[legal_model] def ruleMOF74017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof74" "政府采购非招标采购方式管理办法", "2014-02-01", 17, "条文"⟩,
      "谈判小组、询价小组应当根据评审记录和评审结果编写评审报告，其主要内容包括：（一）邀请供应商参加采购活动的具体方式和相关情况，以及参加采购活动的供应商名单；（二）评审日期和地点，谈判小组、询价小组成员名单；（三）评审情况记录和说明，包括对供应商的资格审查情况、供应商响应文件评审情况、谈判情况、报价情况等；（四）提出的成交候选人的名单及理由。评审报告应当由谈判小组、询价小组全体人员签字认可。谈判小组、询价小组成员对评审报告有异议的，谈判小组、询价小组按照少数服从多数的原则推荐成交候选人，采购程序继续进行。对评审报告有异议的谈判小组、询价小组成员，应当在报告上签署不同意见并说明理由，由谈判小组、询价小组书面记录相关情况。谈判小组、询价小组成员拒绝在报告上签字又不书面说明其不同意见和理由的，视为同意评审报告。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第74号第17条为依据，核对非招标采购中本组函数列明的条件。"
    scopeNote := "非招标项目的邀请、保证金、响应、评审与终止按程序阶段核验。"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof74" "政府采购非招标采购方式管理办法", "2014-02-01", 27, "条文"⟩,
      "符合下列情形之一的采购项目，可以采用竞争性谈判方式采购：（一）招标后没有供应商投标或者没有合格标的，或者重新招标未能成立的；（二）技术复杂或者性质特殊，不能确定详细规格或者具体要求的；（三）非采购人所能预见的原因或者非采购人拖延造成采用招标所需时间不能满足用户紧急需要的；（四）因艺术品采购、专利、专有技术或者服务的时间、数量事先不能确定等原因不能事先计算出价格总额的。公开招标的货物、服务采购项目，招标过程中提交投标文件或者经评审实质性响应招标文件要求的供应商只有两家时，采购人、采购代理机构按照本办法第四条经本级财政部门批准后可以与该两家供应商进行竞争性谈判采购，采购人、采购代理机构应当根据招标文件中的采购需求编制谈判文件，成立谈判小组，由谈判小组对谈判文件进行确认。符合本款情形的，本办法第三十三条、第三十五条中规定的供应商最低数量可以为两家。"⟩, .relatedProvision, "非招标项目的邀请、保证金、响应、评审与终止按程序阶段核验。"⟩] }
  (
    @RuleGauge.Route.report74,
    @RuleGauge.Route.convertedReport)

@[legal_model] def ruleMOF74037 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof74" "政府采购非招标采购方式管理办法", "2014-02-01", 37, "条文"⟩,
      "出现下列情形之一的，采购人或者采购代理机构应当终止竞争性谈判采购活动，发布项目终止公告并说明原因，重新开展采购活动：（一）因情况变化，不再符合规定的竞争性谈判采购方式适用情形的；（二）出现影响采购公正的违法、违规行为的；（三）在采购过程中符合竞争要求的供应商或者报价未超过采购预算的供应商不足3家的，但本办法第二十七条第二款规定的情形除外。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第74号第37条为依据，核对非招标采购中本组函数列明的条件。"
    scopeNote := "非招标项目的邀请、保证金、响应、评审与终止按程序阶段核验。"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof74" "政府采购非招标采购方式管理办法", "2014-02-01", 50, "条文"⟩,
      "出现下列情形之一的，采购人或者采购代理机构应当终止询价采购活动，发布项目终止公告并说明原因，重新开展采购活动：（一）因情况变化，不再符合规定的询价采购方式适用情形的；（二）出现影响采购公正的违法、违规行为的；（三）在采购过程中符合竞争要求的供应商或者报价未超过采购预算的供应商不足3家的。"⟩, .relatedProvision, "非招标项目的邀请、保证金、响应、评审与终止按程序阶段核验。"⟩] }
  @RuleGauge.Route.stop74

@[legal_model] def ruleMOF74032 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof74" "政府采购非招标采购方式管理办法", "2014-02-01", 32, "条文"⟩,
      "在谈判过程中，谈判小组可以根据谈判文件和谈判情况实质性变动采购需求中的技术、服务要求以及合同草案条款，但不得变动谈判文件中的其他内容。实质性变动的内容，须经采购人代表确认。对谈判文件作出的实质性变动是谈判文件的有效组成部分，谈判小组应当及时以书面形式同时通知所有参加谈判的供应商。供应商应当按照谈判文件的变动情况和谈判小组的要求重新提交响应文件，并由其法定代表人或授权代表签字或者加盖公章。由授权代表签字的，应当附法定代表人授权书。供应商为自然人的，应当由本人签字并附身份证明。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第74号第32条为依据，核对非招标采购中本组函数列明的条件。"
    scopeNote := "非招标项目的邀请、保证金、响应、评审与终止按程序阶段核验。" }
  @RuleGauge.Route.negotiationChange

@[legal_model] def ruleMOF74046 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof74" "政府采购非招标采购方式管理办法", "2014-02-01", 46, "条文"⟩,
      "询价小组在询价过程中，不得改变询价通知书所确定的技术和服务等要求、评审程序、评定成交的标准和合同文本等事项。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第74号第46条为依据，核对非招标采购中本组函数列明的条件。"
    scopeNote := "非招标项目的邀请、保证金、响应、评审与终止按程序阶段核验。" }
  @RuleGauge.Route.inquiryFixed

@[legal_model] def ruleMOF74038 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof74" "政府采购非招标采购方式管理办法", "2014-02-01", 38, "条文"⟩,
      "属于政府采购法第三十一条第一项情形，且达到公开招标数额的货物、服务项目，拟采用单一来源采购方式的，采购人、采购代理机构在按照本办法第四条报财政部门批准之前，应当在省级以上财政部门指定媒体上公示，并将公示情况一并报财政部门。公示期不得少于5个工作日，公示内容应当包括：（一）采购人、采购项目名称和内容；（二）拟采购的货物或者服务的说明；（三）采用单一来源采购方式的原因及相关说明；（四）拟定的唯一供应商名称、地址；（五）专业人员对相关供应商因专利、专有技术等原因具有唯一性的具体论证意见，以及专业人员的姓名、工作单位和职称；（六）公示的期限；（七）采购人、采购代理机构、财政部门的联系地址、联系人和联系电话。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第74号第38条为依据，核对非招标采购中本组函数列明的条件。"
    scopeNote := "非招标项目的邀请、保证金、响应、评审与终止按程序阶段核验。" }
  (
    @RuleGauge.Route.soleNoticeDue,
    @RuleGauge.Route.soleNotice)

@[legal_model] def ruleMOF74039 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof74" "政府采购非招标采购方式管理办法", "2014-02-01", 39, "条文"⟩,
      "任何供应商、单位或者个人对采用单一来源采购方式公示有异议的，可以在公示期内将书面意见反馈给采购人、采购代理机构，并同时抄送相关财政部门。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第74号第39条为依据，核对非招标采购中本组函数列明的条件。"
    scopeNote := "非招标项目的邀请、保证金、响应、评审与终止按程序阶段核验。"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof74" "政府采购非招标采购方式管理办法", "2014-02-01", 40, "条文"⟩,
      "采购人、采购代理机构收到对采用单一来源采购方式公示的异议后，应当在公示期满后5个工作日内，组织补充论证，论证后认为异议成立的，应当依法采取其他采购方式；论证后认为异议不成立的，应当将异议意见、论证意见与公示情况一并报相关财政部门。采购人、采购代理机构应当将补充论证的结论告知提出异议的供应商、单位或者个人。"⟩, .relatedProvision, "非招标项目的邀请、保证金、响应、评审与终止按程序阶段核验。"⟩] }
  @RuleGauge.Route.soleObjection

@[legal_model] def ruleMOF74043 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof74" "政府采购非招标采购方式管理办法", "2014-02-01", 43, "条文"⟩,
      "出现下列情形之一的，采购人或者采购代理机构应当终止采购活动，发布项目终止公告并说明原因，重新开展采购活动：（一）因情况变化，不再符合规定的单一来源采购方式适用情形的；（二）出现影响采购公正的违法、违规行为的；（三）报价超过采购预算的。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财政部令第74号第43条为依据，核对非招标采购中本组函数列明的条件。"
    scopeNote := "非招标项目的邀请、保证金、响应、评审与终止按程序阶段核验。" }
  @RuleGauge.Route.singleStop

end RuleGauge.Sources.Route.Negotiation

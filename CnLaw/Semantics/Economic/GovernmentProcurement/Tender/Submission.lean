-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender.Call
namespace RuleGauge.Tender

@[legal_model, legal_non_action] inductive Person where | legalEntity | otherOrganization | natural | outside
  deriving DecidableEq, Repr

@[legal_model] def bidder (role : Person) (responds competes : Bool) :=
  role != .outside && responds && competes

@[legal_model] def responsive (asSpecified clear : Bool) := asSpecified && clear

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Receipt where | refuse | checkBoundary | checkLocation | register
  deriving DecidableEq, Repr

/-- The timer may record only minutes. Equality is routed to evidence review. -/
@[legal_model] def receipt (arrival closing : Nat) (sealed atVenue : Bool) : Receipt :=
  if !sealed || closing < arrival then .refuse
  else if closing == arrival then .checkBoundary
  else if !atVenue then .checkLocation
  else .register

@[legal_model] def custody (timeRecorded sealRecorded signed kept slip unopened : Bool) :=
  timeRecorded && sealRecorded && signed && kept && slip && unopened

@[legal_model] def changeBid (sent closing : Nat) (written withdrawal signed stamped sealed : Bool) :=
  sent < closing && written && (withdrawal || (signed && stamped && sealed))

@[legal_model] def subcontract (allowed nonMain nonKey identified qualified repeats : Bool) :=
  allowed && nonMain && nonKey && identified && qualified && !repeats

theorem acceptedBefore (arrival closing : Nat) (sealed place : Bool) :
    receipt arrival closing sealed place = .register ↔
      arrival < closing ∧ sealed = true ∧ place = true := by
  by_cases early : arrival < closing
  · cases sealed <;> cases place <;>
      simp [receipt, early, Nat.ne_of_gt early, Nat.not_lt.mpr (Nat.le_of_lt early)]
  · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt early) with h | h
    · cases sealed <;> simp [receipt, h]
    · simp [receipt, h, early]

theorem withdrawalDoesNotAmend (sent closing : Nat) (h : sent < closing) :
    changeBid sent closing true true false false false = true ∧
    changeBid sent closing true false false false false = false := by simp [changeBid, h]

theorem noSecondSubcontract (a b c d e : Bool) :
    subcontract a b c d e true = false := by simp [subcontract]

/-- A pair from one lot. Each input is an established fact, not a score or
    inference from similar firm names, addresses or device fingerprints. -/
@[legal_model] structure PairFacts where
  left : Nat
  right : Nat
  sameAuthor : Bool
  sameAgent : Bool
  sharedManagerOrContact : Bool
  abnormallyAlike : Bool
  patternedQuotes : Bool
  mixedFiles : Bool
  sameBondAccount : Bool
  deriving Repr

@[legal_model] def grounds (x : PairFacts) : List Bool :=
  [x.sameAuthor, x.sameAgent, x.sharedManagerOrContact, x.abnormallyAlike || x.patternedQuotes,
   x.mixedFiles, x.sameBondAccount]

@[legal_model] def deemed (x : PairFacts) : Bool := x.left != x.right && (grounds x).any id

@[legal_model] def tainted (supplier : Nat) (pairs : List PairFacts) :=
  pairs.any fun p => (supplier == p.left || supplier == p.right) && deemed p

@[legal_model] def reportInvalid (malicious obstruct harms : Bool) := malicious || obstruct || harms

theorem accountSuffices (x : PairFacts) (diff : x.left ≠ x.right) (bank : x.sameBondAccount = true) :
    deemed x = true := by simp [deemed, grounds, diff, bank]

theorem bothAffected (x : PairFacts) (xs : List PairFacts) (m : x ∈ xs) (h : deemed x = true) :
    tainted x.left xs = true ∧ tainted x.right xs = true := by
  constructor <;> apply List.any_eq_true.mpr <;> exact ⟨x, m, by simp [h]⟩

theorem noGuiltByAssociation (id : Nat) (xs : List PairFacts)
    (h : ∀ p ∈ xs, p.left ≠ id ∧ p.right ≠ id) : tainted id xs = false := by
  cases e : tainted id xs with
  | false => rfl
  | true =>
    obtain ⟨p, hp, hit⟩ := List.any_eq_true.mp e
    have := h p hp
    simp [Ne.symm this.1, Ne.symm this.2] at hit

@[legal_model] def opening (close now bids : Nat) (venue media archived host invited panelPresent inspected
    publicRead : Bool) : Bool :=
  close == now && bids >= 3 && venue && media && archived && host && invited &&
  !panelPresent && inspected && publicRead

@[legal_model] def minutes (recorded signed archived questioned handled : Bool) :=
  recorded && signed && archived && (!questioned || handled)

@[legal_model] def deemedOpeningAcceptance (attended : Bool) := !attended

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Shortage where
  | proceed | cancelled | outsideThreshold | correctRebid | approvalNeeded | noAutomaticSwitch
  deriving DecidableEq, Repr

@[legal_model] def shortfall (filed qualified conforming : Nat) : Bool :=
  filed < 3 || qualified < 3 || conforming < 3

@[legal_model] def routeShortage (filed qualified conforming : Nat) (atThreshold cancelled faulty switch : Bool) :
    Shortage :=
  if !shortfall filed qualified conforming then .proceed
  else if cancelled then .cancelled
  else if !atThreshold then .outsideThreshold
  else if faulty then .correctRebid
  else if switch then .approvalNeeded
  else .noAutomaticSwitch

@[legal_model] def qualifyAfterOpening (completed purchaserOrAgent : Bool) (count : Nat) :=
  completed && purchaserOrAgent && count >= 3

theorem noAutomaticEscape (n q c : Nat) (h : shortfall n q c = true) (switch : Bool) :
    routeShortage n q c true false true switch = .correctRebid := by
  simp [routeShortage, h]

theorem openingNotQualification (n q : Nat) (h : n ≥ 3) (l : q < 3) :
    opening 7 7 n true true true true true false true true = true ∧
    qualifyAfterOpening true true q = false := by
  simp [opening, qualifyAfterOpening, h]
  omega

@[legal_model] def conformity (qualified satisfies : Bool) := qualified && satisfies

@[legal_model] def assess (passed commercial technical perFile : Bool) :=
  passed && commercial && technical && perFile

@[legal_model] structure Disqualifiers where
  missingBond : Bool
  badSignature : Bool
  ineligible : Bool
  price : Nat
  budget : Nat
  cap : Option Nat
  addedTerms : Bool
  other : Bool
  deriving Repr

@[legal_model] def invalid (d : Disqualifiers) : Bool :=
  d.missingBond || d.badSignature || d.ineligible || d.price > d.budget ||
    d.cap.any (fun n => d.price > n) || d.addedTerms || d.other

theorem capStrict (p b c : Nat) (h : c ≤ b) :
    invalid ⟨false,false,false,p,b,some c,false,false⟩ = true ↔ c < p := by
  simp [invalid]
  omega

end RuleGauge.Tender

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Tender.Submission

attribute [legal_auxiliary "对照输入，主体不在三类之中。"] RuleGauge.Tender.Person.outside
@[legal_model] def personTerms : CnLaw.LegalModel (List RuleGauge.Tender.Person) :=
  ⟨{ source := ⟨⟨.registered "cn_05_032", "2014-08-31", 21, "条文"⟩,
      "第二十一条供应商是指向采购人提供货物、工程或者服务的法人、其他组织或者自然人。"⟩
     methods := [.literal, .systematic]
     conclusion := "身份类别与具体项目的资格、符合性审查分别判断。"
     scopeNote := "GPL-021，仅列举下表所对应的原文术语。" },
   [.legalEntity, .otherOrganization, .natural]⟩

@[legal_model] def personTermsMapping : CnLaw.LegalModel.EnumerationMapping personTerms where
  entries := [
    ("法人", [.legalEntity]),
    ("其他组织", [.otherOrganization]),
    ("自然人", [.natural])]

@[legal_model] def ruleMOF87030 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 30, "条文"⟩,
      "投标人，是指响应招标、参加投标竞争的法人、其他组织或者自然人。"⟩
    methods := [.literal, .systematic]
    conclusion := "投标人限于法人、其他组织、自然人三类且须已投标；只获取招标文件的是潜在投标人"
    scopeNote := "仅剩判断：无；主体类别与是否递交投标文件为事实输入" }
  @RuleGauge.Tender.bidder

@[legal_model] def ruleMOF87032 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 32, "条文"⟩,
      "投标人应当按照招标文件的要求编制投标文件。投标文件应当对招标文件提出的要求和条件作出明确响应。"⟩
    methods := [.literal, .systematic]
    conclusion := "招标文件每一项要求和条件都须有响应，漏一项即不合格；多响应不影响"
    scopeNote := "仅剩判断：每项响应是否\"明确\"、是否按招标文件要求编制" }
  @RuleGauge.Tender.responsive

@[legal_model] def ruleMOF87033 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 33, "条文"⟩,
      "投标人应当在招标文件要求提交投标文件的截止时间前，将投标文件密封送达投标地点。采购人或者采购代理机构收到投标文件后，应当如实记载投标文件的送达时间和密封情况，签收保存，并向投标人出具签收回执。任何单位和个人不得在开标前开启投标文件。逾期送达或者未按照招标文件要求密封的投标文件，采购人、采购代理机构应当拒收。"⟩
    methods := [.literal, .systematic]
    conclusion := "逾期密封地点收件与保管"
    scopeNote := "仅剩判断：无；送达时刻与截止时刻同一时钟刻度时转证据复核（计时粒度问题，非判断）；记载是否如实为事实输入" }
  (
    @RuleGauge.Tender.receipt,
    @RuleGauge.Tender.custody)

@[legal_model] def ruleMOF87034 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 34, "条文"⟩,
      "投标人在投标截止时间前，可以对所递交的投标文件进行补充、修改或者撤回，并书面通知采购人或者采购代理机构。补充、修改的内容应当按照招标文件要求签署、盖章、密封后，作为投标文件的组成部分。"⟩
    methods := [.literal, .systematic]
    conclusion := "截止前书面撤回及更改签章封装"
    scopeNote := "仅剩判断：无；送达时刻、签署盖章密封为事实输入；未书面通知或不合形式的补充修改按不生效处理（解释选择）" }
  @RuleGauge.Tender.changeBid

@[legal_model] def ruleMOF87035 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 35, "条文"⟩,
      "投标人根据招标文件的规定和采购项目的实际情况，拟在中标后将中标项目的非主体、非关键性工作分包的，应当在投标文件中载明分包承担主体，分包承担主体应当具备相应资质条件且不得再次分包。"⟩
    methods := [.literal, .systematic]
    conclusion := "非主体非关键资质与再分包限制"
    scopeNote := "仅剩判断：分包工作是否\"非主体、非关键性\"、分包承担主体是否具备\"相应资质条件\"" }
  @RuleGauge.Tender.subcontract

@[legal_model] def ruleMOF87037 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 37, "条文"⟩,
      "有下列情形之一的，视为投标人串通投标，其投标无效：（一）不同投标人的投标文件由同一单位或者个人编制；（二）不同投标人委托同一单位或者个人办理投标事宜；（三）不同投标人的投标文件载明的项目管理成员或者联系人员为同一人；（四）不同投标人的投标文件异常一致或者投标报价呈规律性差异；（五）不同投标人的投标文件相互混装；（六）不同投标人的投标保证金从同一单位或者个人的账户转出。"⟩
    methods := [.literal, .systematic]
    conclusion := "六项（第四项两支）客观事实对不同投标人视为串通、投标无效且不需证明意思联络、只及于同处事实的投标人、仅适用招标、与不足三家衔接"
    scopeNote := "六项事实及“异常”“规律性”为外部认定，不得用相似度替代；仅因本条投标无效的中标人其中标结果效力三部规范未直接规定" }
  (
    @RuleGauge.Tender.grounds,
    @RuleGauge.Tender.deemed,
    @RuleGauge.Tender.tainted)

@[legal_model] def ruleMOF87036 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 36, "条文"⟩,
      "投标人应当遵循公平竞争的原则，不得恶意串通，不得妨碍其他投标人的竞争行为，不得损害采购人或者其他投标人的合法权益。在评标过程中发现投标人有上述情形的，评标委员会应当认定其投标无效，并书面报告本级财政部门。"⟩
    methods := [.literal, .systematic]
    conclusion := "恶意串通（按GPR-074认定）、妨碍竞争、损害合法权益三类事由：招标中投了标且在评标过程中发现的，评标委员会认定投标无效并书面报告财政部门；评标以外发现的不适用本条，转外部认定，处罚不受影响"
    scopeNote := "仅剩判断：是否恶意串通、是否\"妨碍\"其他投标人竞争、是否\"损害\"合法权益；评标以外发现时投标效力由谁认定本条未写，模型转外部认定；发现时点已按供应商分别判断" }
  @RuleGauge.Tender.reportInvalid

@[legal_model] def ruleMOF87039 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 39, "条文"⟩,
      "开标应当在招标文件确定的提交投标文件截止时间的同一时间进行。开标地点应当为招标文件中预先确定的地点。采购人或者采购代理机构应当对开标、评标现场活动进行全程录音录像。录音录像应当清晰可辨，音像资料作为采购文件一并存档。"⟩
    methods := [.literal, .systematic]
    conclusion := "开标同刻场地与录音录像存档"
    scopeNote := "仅剩判断：录音录像是否\"清晰可辨\""
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 40, "条文"⟩,
      "开标由采购人或者采购代理机构主持，邀请投标人参加。评标委员会成员不得参加开标活动。"⟩, .relatedProvision, "主持邀请和评委不得参与"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 41, "条文"⟩,
      "开标时，应当由投标人或者其推选的代表检查投标文件的密封情况；经确认无误后，由采购人或者采购代理机构工作人员当众拆封，宣布投标人名称、投标价格和招标文件规定的需要宣布的其他内容。投标人不足3家的，不得开标。"⟩, .relatedProvision, "不足三家不得开标与开封宣读"⟩] }
  @RuleGauge.Tender.opening

@[legal_model] def ruleMOF87042 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 42, "条文"⟩,
      "开标过程应当由采购人或者采购代理机构负责记录，由参加开标的各投标人代表和相关工作人员签字确认后随采购文件一并存档。投标人代表对开标过程和开标记录有疑义，以及认为采购人、采购代理机构相关工作人员有需要回避的情形的，应当场提出询问或者回避申请。采购人、采购代理机构对投标人代表提出的询问或者回避申请应当及时处理。投标人未参加开标的，视同认可开标结果。"⟩
    methods := [.literal, .systematic]
    conclusion := "采购人或代理机构记录，到场投标人代表和工作人员全部签字后存档；开标期间当场提出的询问或回避申请须处理，开标结束后提出的不属本条；只有投了标而未到场者视同认可开标结果"
    scopeNote := "仅剩判断：询问或回避申请处理是否\"及时\"、回避理由是否成立；到场代表拒签如何处理本条未写" }
  (
    @RuleGauge.Tender.minutes,
    @RuleGauge.Tender.deemedOpeningAcceptance)

@[legal_model] def ruleMOF87043 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 43, "条文"⟩,
      "公开招标数额标准以上的采购项目，投标截止后投标人不足3家或者通过资格审查或符合性审查的投标人不足3家的，除采购任务取消情形外，按照以下方式处理：（一）招标文件存在不合理条款或者招标程序不符合规定的，采购人、采购代理机构改正后依法重新招标；（二）招标文件没有不合理条款、招标程序符合规定，需要采用其他采购方式采购的，采购人应当依法报财政部门批准。"⟩
    methods := [.literal, .systematic]
    conclusion := "公开招标数额标准以上的采购项目（不论公开招标还是邀请招标）截止、资格审查、符合性审查三种不足3家；任务取消除外；文件或程序有错改正后重招，否则报财政部门批准转方式；改正义务看停止检查点上所有成立的事由，不只看排第一的主事由"
    scopeNote := "是否达公开招标数额标准、条款是否不合理、程序是否合规为外部认定；综合评分法下同品牌按一家计是否适用本条计数待官方解释" }
  (
    @RuleGauge.Tender.shortfall,
    @RuleGauge.Tender.routeShortage)

@[legal_model] def ruleMOF87044 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 44, "条文"⟩,
      "公开招标采购项目开标结束后，采购人或者采购代理机构应当依法对投标人的资格进行审查。合格投标人不足3家的，不得评标。"⟩
    methods := [.literal, .systematic]
    conclusion := "开标后资格审查与评标门槛；邀请招标本条未写，但法第36条（一）对一切招标采购要求合格供应商不少于三家，合格不足3家同样不得评标（与 Abandon 一致）"
    scopeNote := "仅剩判断：各投标人资格审查结论为外部输入；邀请招标开标后由谁审查资格本条未写（不影响门槛结论）" }
  @RuleGauge.Tender.qualifyAfterOpening

@[legal_model] def ruleMOF87050 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 50, "条文"⟩,
      "评标委员会应当对符合资格的投标人的投标文件进行符合性审查，以确定其是否满足招标文件的实质性要求。"⟩
    methods := [.literal, .systematic]
    conclusion := "只对资格审查合格者做符合性审查（不合格者不审）；须满足招标文件全部实质性要求，一项不满足即不能进入商务技术评估"
    scopeNote := "仅剩判断：哪些要求属\"实质性要求\"、投标文件是否满足" }
  @RuleGauge.Tender.conformity

@[legal_model] def ruleMOF87052 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 52, "条文"⟩,
      "评标委员会应当按照招标文件中规定的评标方法和标准，对符合性审查合格的投标文件进行商务和技术评估，综合比较与评价。"⟩
    methods := [.literal, .systematic]
    conclusion := "只评估符合性审查合格的投标；评标方法须与招标文件一致，招标文件的标准全部适用且不得用文件未规定的标准（与实施条例第34条末句衔接）"
    scopeNote := "仅剩判断：商务和技术评估的具体评价（专家评分）" }
  @RuleGauge.Tender.assess

@[legal_model] def ruleMOF87063 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 63, "条文"⟩,
      "投标人存在下列情况之一的，投标无效:（一）未按照招标文件的规定提交投标保证金的；（二）投标文件未按招标文件要求签署、盖章的；（三）不具备招标文件中规定的资格要求的；（四）报价超过招标文件中规定的预算金额或者最高限价的；（五）投标文件含有采购人不能接受的附加条件的;（六）法律、法规和招标文件规定的其他无效情形。"⟩
    methods := [.literal, .systematic]
    conclusion := "六类无效条件及上限严格超出"
    scopeNote := "仅剩判断：附加条件是否为采购人\"不能接受\"；第6项其他无效情形由法律法规和招标文件外部给出" }
  @RuleGauge.Tender.invalid

end RuleGauge.Sources.Tender.Submission

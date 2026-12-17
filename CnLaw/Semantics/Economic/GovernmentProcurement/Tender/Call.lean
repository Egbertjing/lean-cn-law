-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import Std

/- Order 87. The predicates check individual obligations, never the validity of
   the purchase as a whole. Dates are verified day ordinals unless specified. -/
namespace RuleGauge.Tender

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Object where
  | goods | services | works
  deriving DecidableEq, Repr

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Channel where
  | publicCall | invitation | other
  deriving DecidableEq, Repr

@[legal_model] def applies (domestic gov : Bool) (obj : Object) (c : Channel) (dateYMD : Nat) : Bool :=
  domestic && gov && obj != .works && c != .other && dateYMD >= 20171001

@[legal_model] def specialReview (electronic importedElectromechanical : Bool) : Bool :=
  electronic || importedElectromechanical

@[legal_model] def budgetUnit (eligibleOrganization compiles filesWithOwnFinance : Bool) : Bool :=
  eligibleOrganization && compiles && filesWithOwnFinance

theorem noWorks (d g : Bool) (c : Channel) (date : Nat) :
    applies d g .works c date = false := by simp [applies]

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Tier where | province | city | county
  deriving DecidableEq, Repr

@[legal_model] structure Thresholds where
  province : Option Nat
  city : Option Nat
  county : Option Nat
  deriving Repr

@[legal_model] def localAmount (a : Thresholds) : Tier → Option Nat
  | .province => a.province
  | .city => a.city
  | .county => a.county

@[legal_model] def classification (catalogue fallback : Option Object) (reasoned : Bool) : Option Object :=
  match catalogue with
  | some o => some o
  | none => if reasoned then fallback else none

@[legal_model] def internalControl (controls : List Bool) (requestsGift receivesGift : Bool) : Bool :=
  controls.length == 7 && controls.all id && !(requestsGift || receivesGift)

@[legal_model] def policies (energy green regional sme otherApplicable : Bool) : Bool :=
  energy && green && regional && sme && otherApplicable

@[legal_model] def delegated (insideMandate bids represents advises : Bool) : Bool :=
  insideMandate && !(bids || represents || advises)

@[legal_model] def selfOrganised (canDraft canOrganise professionals : Bool) : Bool :=
  canDraft && canOrganise && professionals

@[legal_model] def survey (technology supply marketPrices assetStandards demand estimate : Bool) : Bool :=
  technology && supply && marketPrices && assetStandards && demand && estimate

theorem cataloguePrevails (obj : Object) (alt : Option Object) (b : Bool) :
    classification (some obj) alt b = some obj := rfl

theorem actingForBidderForbidden (x y z : Bool) :
    delegated x y true z = false := by simp [delegated]

/-- Field numbers are article-local. Duplicates never mask missing fields.
    Extra content is not prohibited merely because it is not listed. -/
@[legal_model] def hasFields (required fields : List Nat) : Bool :=
  required.all (fun n => fields.contains n)

@[legal_model] def fieldsThrough (n : Nat) := List.range' 1 n

theorem fieldsComplete (need given : List Nat) :
    hasFields need given = true ↔ ∀ i ∈ need, i ∈ given := by
  simp [hasFields]

@[legal_model] def demandSpec (present : List Nat) (clear : Bool) :=
  clear && hasFields (fieldsThrough 7) present

@[legal_model] def priceLimits (budget : Nat) (ceiling floor : Option Nat) : Bool :=
  floor.isNone && match ceiling with
  | none => true
  | some v => decide (v ≤ budget)

@[legal_model] def publicNotice (fields : List Nat) (cap published : Option Nat) (openToAll : Bool) :=
  openToAll && hasFields (fieldsThrough 8) fields && cap == published

@[legal_model] def preNotice (common : List Nat) (cap published : Option Nat) (access submission : Bool) :=
  hasFields [1,2,3,4,6,8] common && cap == published && access && submission

@[legal_model] def tenderFile (fields : List Nat) (cap published : Option Nat) (marked : Bool) :=
  hasFields (fieldsThrough 16) fields && cap == published && marked

@[legal_model] def preFile (fields : List Nat) (fee : Nat) :=
  hasFields (fieldsThrough 8) fields && fee == 0

theorem priceFloorRejected (b f : Nat) (c : Option Nat) :
    priceLimits b c (some f) = false := rfl

theorem disclosureAgrees (b : Nat) (f t : List Nat) (c a d : Option Nat) (m o : Bool)
    (ha : publicNotice f c a o = true) (hd : tenderFile t c d m = true)
    (hb : priceLimits b c none = true) :
    a = d ∧ ∀ n, a = some n → n ≤ b := by
  simp [publicNotice] at ha
  simp [tenderFile] at hd
  have ca := ha.2
  have cd := hd.1.2
  subst a
  subst d
  refine ⟨rfl, ?_⟩
  intro n hn
  rw [hn] at hb
  simpa [priceLimits] using hb

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Pool where
  | advertised | fiscalLibrary | writtenRecommendation
  deriving DecidableEq, Repr

@[legal_model] structure Draw where
  pool : Pool
  candidates : List Nat
  drawn : List Nat
  allEligible : Bool
  pretestAsPublished : Bool
  provincialOrHigher : Bool
  equalChances : Bool
  supervisors : Nat
  recordedArchived : Bool
  simultaneousLetters : Bool
  deriving Repr

@[legal_model] def poolOK (source : Pool) (size drawn : Nat) (standards level : Bool) : Bool :=
  match source with
  | .advertised => standards
  | .fiscalLibrary => level && decide (2 * drawn ≤ size)
  | .writtenRecommendation => decide (2 * drawn ≤ size)

@[legal_model] def invitation (x : Draw) : Bool :=
  decide x.candidates.Nodup && decide x.drawn.Nodup &&
  hasFields x.drawn x.candidates && x.allEligible && 3 ≤ x.drawn.length &&
  poolOK x.pool x.candidates.length x.drawn.length x.pretestAsPublished x.provincialOrHigher &&
  x.equalChances && 2 ≤ x.supervisors && x.recordedArchived && x.simultaneousLetters

theorem inviteBound (x : Draw) (h : invitation x = true) (mode : x.pool ≠ .advertised) :
    6 ≤ x.candidates.length ∧ x.drawn.Nodup ∧ ∀ n ∈ x.drawn, n ∈ x.candidates := by
  simp only [invitation, Bool.and_eq_true, decide_eq_true_eq, fieldsComplete] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,nd⟩,sub⟩,_⟩,lo⟩,ok⟩,_⟩,_⟩,_⟩,_⟩ := h
  refine ⟨?_, nd, sub⟩
  cases e : x.pool <;> simp [e, poolOK] at ok mode
  · have := ok.2
    omega
  · omega

@[legal_model] def firstPublication (official : List Nat) : Option Nat := official.min?

@[legal_model] def noticeDays (official : List Nat) (start duration : Nat) :=
  firstPublication official == some start && duration == 5

@[legal_model] def biased (scaleQualification scaleScoring manufacturerAsQualification imported : Bool) :=
  scaleQualification || scaleScoring || (manufacturerAsQualification && !imported)

@[legal_model] def supply (workingDays obtained : Nat) (asAnnounced extended announced allPassedServed : Bool) :=
  asAnnounced && workingDays >= 5 &&
    (!extended || (obtained < 3 && announced)) && allPassedServed

@[legal_model] def mayRefuseConsortium (stated : Option Bool) := stated == some false

theorem silenceProtects : mayRefuseConsortium none = false := rfl

theorem cannotExtendOnThree (days obtained : Nat) (a b c : Bool) (h : 3 ≤ obtained) :
    supply days obtained a true b c = false := by
  simp [supply, show ¬ obtained < 3 by omega]

theorem sizeNeverImportedException (b c : Bool) : biased true b c true = true := rfl

theorem fiveDaysDistinct :
    (noticeDays [3,1,2] 1 6, supply 6 3 true false false true) = (false, true) := by
  decide +kernel

end RuleGauge.Tender

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Tender.Call

@[legal_model] def ruleMOF87002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 2, "条文"⟩,
      "本办法适用于在中华人民共和国境内开展政府采购货物和服务（以下简称货物服务）招标投标活动。"⟩
    methods := [.literal, .systematic]
    conclusion := "境内货物服务招投标入口"
    scopeNote := "仅剩判断：无；采购主体与资金是否属政府采购按政府采购法第2条、货物服务属性按第7条外部认定（不属本条判断）"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 88, "条文"⟩,
      "本办法自2017年10月1日起施行。财政部2004年8月11日发布的《政府采购货物和服务招标投标管理办法》（财政部令第18号）同时废止。"⟩, .relatedProvision, "新办法施行日入口"⟩] }
  @RuleGauge.Tender.applies

@[legal_model] def ruleMOF87083 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 83, "条文"⟩,
      "政府采购货物服务电子招标投标、政府采购货物中的进口机电产品招标投标有关特殊事宜，由财政部另行规定。"⟩
    methods := [.literal, .systematic]
    conclusion := "电子招标投标及进口机电产品招标特殊事宜"
    scopeNote := "无可计算内容：只写“由财政部另行规定”，本办法未给任何标准" }
  @RuleGauge.Tender.specialReview

@[legal_model] def ruleMOF87084 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 84, "条文"⟩,
      "本办法所称主管预算单位是指负有编制部门预算职责，向本级财政部门申报预算的国家机关、事业单位和团体组织。"⟩
    methods := [.literal, .systematic]
    conclusion := "主管预算单位须是国家机关、事业单位或团体组织，负有编制部门预算职责，并向本级财政部门申报预算；与第48条衔接：自行选定评审专家须经这样的单位同意"
    scopeNote := "仅剩判断：无；组织类别、是否编制部门预算、申报层级为事实输入；第48条\"技术复杂、专业性强\"归MOF87-048" }
  @RuleGauge.Tender.budgetUnit

@[legal_model] def ruleMOF87004 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 4, "条文"⟩,
      "属于地方预算的政府采购项目,省、自治区、直辖市人民政府根据实际情况，可以确定分别适用于本行政区域省级、设区的市级、县级公开招标数额标准。"⟩
    methods := [.literal, .systematic]
    conclusion := "与政府采购法第27条衔接：中央预算取国务院数额，地方预算取本省数额；省可定统一数或省市县分级数，分级未填的层级不借用他级、不当作0；达到数额即应公开招标（与Route.approvalDue同一含本数口径）"
    scopeNote := "仅剩判断：无；各省是否分级及具体数额为省级政府外部输入，不代填；\"数额标准以上\"按第86条含本数" }
  @RuleGauge.Tender.localAmount

@[legal_model] def ruleMOF87007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 7, "条文"⟩,
      "采购人应当按照财政部制定的《政府采购品目分类目录》确定采购项目属性。按照《政府采购品目分类目录》无法确定的，按照有利于采购项目实施的原则确定。"⟩
    methods := [.literal, .systematic]
    conclusion := "品目优先与有理由的补位"
    scopeNote := "仅剩判断：目录无法确定时何种属性\"有利于采购项目实施\"" }
  @RuleGauge.Tender.classification

@[legal_model] def ruleMOF87006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 6, "条文"⟩,
      "采购人应当按照行政事业单位内部控制规范要求，建立健全本单位政府采购内部控制制度，在编制政府采购预算和实施计划、确定采购需求、组织采购活动、履约验收、答复询问质疑、配合投诉处理及监督检查等重点环节加强内部控制管理。采购人不得向供应商索要或者接受其给予的赠品、回扣或者与采购无关的其他商品、服务。"⟩
    methods := [.literal, .systematic]
    conclusion := "第2句：采购人向供应商索要或接受赠品、回扣、与采购无关的商品服务，任一索要或任一接受即违反，不需要两者兼有，后续行为不能补救，非供应商给予不在本条；合同标的本身不算"
    scopeNote := "仅剩判断：内控制度是否\"建立健全\"、七个重点环节是否\"加强\"内部控制管理" }
  @RuleGauge.Tender.internalControl

@[legal_model] def ruleMOF87005 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 5, "条文"⟩,
      "采购人应当在货物服务招标投标活动中落实节约能源、保护环境、扶持不发达地区和少数民族地区、促进中小企业发展等政府采购政策。"⟩
    methods := [.literal, .systematic]
    conclusion := "落实节能环保、扶持不发达和少数民族地区、促进中小企业等政策"
    scopeNote := "无可计算内容：只规定采购人“应当落实”各项政策，扣除比例、产品目录等标准在其他文件（见06_policy_preferences）" }
  @RuleGauge.Tender.policies

@[legal_model] def ruleMOF87008 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 8, "条文"⟩,
      "采购人委托采购代理机构代理招标的，采购代理机构应当在采购人委托的范围内依法开展采购活动。采购代理机构及其分支机构不得在所代理的采购项目中投标或者代理投标，不得为所代理的采购项目的投标人参加本项目提供投标咨询。"⟩
    methods := [.literal, .systematic]
    conclusion := "委托越权和代理兼任"
    scopeNote := "仅剩判断：代理行为是否\"依法\"开展（由其他条文判断）、所提供服务是否属于\"投标咨询\""
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 9, "条文"⟩,
      "未纳入集中采购目录的政府采购项目，采购人可以自行招标，也可以委托采购代理机构在委托的范围内代理招标。采购人自行组织开展招标活动的，应当符合下列条件：（一）有编制招标文件、组织招标的能力和条件；（二）有与采购项目专业性相适应的专业人员。"⟩, .relatedProvision, "未纳入集中采购目录才适用本条（目录内转政府采购法第18条，返回待定）；自行招标须两项条件同时具备；委托代理时代理机构每一项行为都须在委托范围内，一项越界即违反"⟩] }
  @RuleGauge.Tender.delegated

@[legal_model] def ruleMOF87009 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 9, "条文"⟩,
      "未纳入集中采购目录的政府采购项目，采购人可以自行招标，也可以委托采购代理机构在委托的范围内代理招标。采购人自行组织开展招标活动的，应当符合下列条件：（一）有编制招标文件、组织招标的能力和条件；（二）有与采购项目专业性相适应的专业人员。"⟩
    methods := [.literal, .systematic]
    conclusion := "未纳入集中采购目录才适用本条（目录内转政府采购法第18条，返回待定）；自行招标须两项条件同时具备；委托代理时代理机构每一项行为都须在委托范围内，一项越界即违反"
    scopeNote := "仅剩判断：是否有编制招标文件、组织招标的\"能力和条件\"，专业人员是否与项目专业性\"相适应\"；委托范围取自委托合同（事实输入）" }
  @RuleGauge.Tender.selfOrganised

@[legal_model] def ruleMOF87010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 10, "条文"⟩,
      "采购人应当对采购标的的市场技术或者服务水平、供应、价格等情况进行市场调查，根据调查情况、资产配置标准等科学、合理地确定采购需求，进行价格测算。"⟩
    methods := [.literal, .systematic]
    conclusion := "市场调查须覆盖技术或服务水平、供应、价格三项（“等”允许更多）；采购需求和价格测算都“根据调查情况”作出，日期不得早于调查完成日"
    scopeNote := "仅剩判断：市场调查是否充分、采购需求是否\"科学、合理\"、是否依据资产配置标准；需求确定与价格测算二者先后原文未定，未编" }
  @RuleGauge.Tender.survey

@[legal_model] def ruleMOF87011 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 11, "条文"⟩,
      "采购需求应当完整、明确，包括以下内容：（一）采购标的需实现的功能或者目标，以及为落实政府采购政策需满足的要求；（二）采购标的需执行的国家相关标准、行业标准、地方标准或者其他标准、规范；（三）采购标的需满足的质量、安全、技术规格、物理特性等要求；（四）采购标的的数量、采购项目交付或者实施的时间和地点；（五）采购标的需满足的服务标准、期限、效率等要求；（六）采购标的的验收标准；（七）采购标的的其他技术、服务等要求。"⟩
    methods := [.literal, .systematic]
    conclusion := "需求七要素逐项完整性"
    scopeNote := "仅剩判断：采购需求各项内容是否\"完整、明确\""
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 15, "条文"⟩,
      "资格预审公告应当包括以下主要内容：（一）本办法第十三条第一至四项、第六项和第八项内容；（二）获取资格预审文件的时间期限、地点、方式；（三）提交资格预审申请文件的截止时间、地点及资格预审日期。"⟩, .relatedProvision, "引用字段与预审专属字段"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 20, "条文"⟩,
      "采购人或者采购代理机构应当根据采购项目的特点和采购需求编制招标文件。招标文件应当包括以下主要内容：（一）投标邀请；（二）投标人须知（包括投标文件的密封、签署、盖章要求等）；（三）投标人应当提交的资格、资信证明文件；（四）为落实政府采购政策，采购标的需满足的要求，以及投标人须提供的证明材料；（五）投标文件编制要求、投标报价要求和投标保证金交纳、退还方式以及不予退还投标保证金的情形；（六）采购项目预算金额，设定最高限价的，还应当公开最高限价；（七）采购项目的技术规格、数量、服务标准、验收等要求，包括附件、图纸等；（八）拟签订的合同文本；（九）货物、服务提供的时间、地点、方式；（十）采购资金的支付方式、时间、条件；（十一）评标方法、评标标准和投标无效情形；（十二）投标有效期；（十三）投标截止时间、开标时间及地点；（十四）采购代理机构代理费用的收取标准和方式；（十五）投标人信用信息查询渠道及截止时点、信用信息查询记录和证据留存的具体方式、信用信息的使用规则等；（十六）省级以上财政部门规定的其他事项。对于不允许偏离的实质性要求和条件，采购人或者采购代理机构应当在招标文件中规定，并以醒目的方式标明。"⟩, .relatedProvision, "十六项及不可偏离条件标明"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 21, "条文"⟩,
      "采购人或者采购代理机构应当根据采购项目的特点和采购需求编制资格预审文件。资格预审文件应当包括以下主要内容：（一）资格预审邀请；（二）申请人须知；（三）申请人的资格要求；（四）资格审核标准和方法；（五）申请人应当提供的资格预审申请文件的内容和格式；（六）提交资格预审申请文件的方式、截止时间、地点及资格审核日期；（七）申请人信用信息查询渠道及截止时点、信用信息查询记录和证据留存的具体方式、信用信息的使用规则等内容；（八）省级以上财政部门规定的其他事项。资格预审文件应当免费提供。"⟩, .relatedProvision, "八项及免费"⟩] }
  (
    @RuleGauge.Tender.hasFields,
    @RuleGauge.Tender.demandSpec)

@[legal_model] def ruleMOF87013 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 13, "条文"⟩,
      "公开招标公告应当包括以下主要内容：（一）采购人及其委托的采购代理机构的名称、地址和联系方法；（二）采购项目的名称、预算金额，设定最高限价的，还应当公开最高限价；（三）采购人的采购需求；（四）投标人的资格要求；（五）获取招标文件的时间期限、地点、方式及招标文件售价；（六）公告期限；（七）投标截止时间、开标时间及地点；（八）采购项目联系人姓名和电话。"⟩
    methods := [.literal, .systematic]
    conclusion := "公告八项与最高限价一致"
    scopeNote := "仅剩判断：无；各项内容是否属实为事实输入；\"主要内容\"之外另加内容不禁止" }
  @RuleGauge.Tender.fieldsThrough

@[legal_model] def ruleMOF87012 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 12, "条文"⟩,
      "采购人根据价格测算情况，可以在采购预算额度内合理设定最高限价，但不得设定最低限价。"⟩
    methods := [.literal, .systematic]
    conclusion := "上限不超预算且无最低限价"
    scopeNote := "仅剩判断：最高限价数额是否\"合理\"" }
  @RuleGauge.Tender.priceLimits

@[legal_model] def ruleMOF87003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 3, "条文"⟩,
      "货物服务招标分为公开招标和邀请招标。公开招标，是指采购人依法以招标公告的方式邀请非特定的供应商参加投标的采购方式。邀请招标，是指采购人依法从符合相应资格条件的供应商中随机抽取3家以上供应商，并以投标邀请书的方式邀请其参加投标的采购方式。"⟩
    methods := [.literal, .systematic]
    conclusion := "公开不特定与随机邀请"
    scopeNote := "仅剩判断：无；供应商是否符合资格条件为事实输入，抽取方式是否保证\"机会均等\"归第14条"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 13, "条文"⟩,
      "公开招标公告应当包括以下主要内容：（一）采购人及其委托的采购代理机构的名称、地址和联系方法；（二）采购项目的名称、预算金额，设定最高限价的，还应当公开最高限价；（三）采购人的采购需求；（四）投标人的资格要求；（五）获取招标文件的时间期限、地点、方式及招标文件售价；（六）公告期限；（七）投标截止时间、开标时间及地点；（八）采购项目联系人姓名和电话。"⟩, .relatedProvision, "公告八项与最高限价一致"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 14, "条文"⟩,
      "采用邀请招标方式的，采购人或者采购代理机构应当通过以下方式产生符合资格条件的供应商名单，并从中随机抽取3家以上供应商向其发出投标邀请书：（一）发布资格预审公告征集；（二）从省级以上人民政府财政部门（以下简称财政部门）建立的供应商库中选取；（三）采购人书面推荐。采用前款第一项方式产生符合资格条件供应商名单的，采购人或者采购代理机构应当按照资格预审文件载明的标准和方法，对潜在投标人进行资格预审。采用第一款第二项或者第三项方式产生符合资格条件供应商名单的，备选的符合资格条件供应商总数不得少于拟随机抽取供应商总数的两倍。随机抽取是指通过抽签等能够保证所有符合资格条件供应商机会均等的方式选定供应商。随机抽取供应商时，应当有不少于两名采购人工作人员在场监督，并形成书面记录，随采购文件一并存档。投标邀请书应当同时向所有受邀请的供应商发出。"⟩, .relatedProvision, "三种来源与抽取人数双倍池和去重等"⟩] }
  (
    @RuleGauge.Tender.publicNotice,
    @RuleGauge.Tender.invitation)

@[legal_model] def ruleMOF87015 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 15, "条文"⟩,
      "资格预审公告应当包括以下主要内容：（一）本办法第十三条第一至四项、第六项和第八项内容；（二）获取资格预审文件的时间期限、地点、方式；（三）提交资格预审申请文件的截止时间、地点及资格预审日期。"⟩
    methods := [.literal, .systematic]
    conclusion := "引用字段与预审专属字段"
    scopeNote := "仅剩判断：无；各项内容是否属实为事实输入" }
  @RuleGauge.Tender.preNotice

@[legal_model] def ruleMOF87020 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 20, "条文"⟩,
      "采购人或者采购代理机构应当根据采购项目的特点和采购需求编制招标文件。招标文件应当包括以下主要内容：（一）投标邀请；（二）投标人须知（包括投标文件的密封、签署、盖章要求等）；（三）投标人应当提交的资格、资信证明文件；（四）为落实政府采购政策，采购标的需满足的要求，以及投标人须提供的证明材料；（五）投标文件编制要求、投标报价要求和投标保证金交纳、退还方式以及不予退还投标保证金的情形；（六）采购项目预算金额，设定最高限价的，还应当公开最高限价；（七）采购项目的技术规格、数量、服务标准、验收等要求，包括附件、图纸等；（八）拟签订的合同文本；（九）货物、服务提供的时间、地点、方式；（十）采购资金的支付方式、时间、条件；（十一）评标方法、评标标准和投标无效情形；（十二）投标有效期；（十三）投标截止时间、开标时间及地点；（十四）采购代理机构代理费用的收取标准和方式；（十五）投标人信用信息查询渠道及截止时点、信用信息查询记录和证据留存的具体方式、信用信息的使用规则等；（十六）省级以上财政部门规定的其他事项。对于不允许偏离的实质性要求和条件，采购人或者采购代理机构应当在招标文件中规定，并以醒目的方式标明。"⟩
    methods := [.literal, .systematic]
    conclusion := "十六项及不可偏离条件标明"
    scopeNote := "仅剩判断：是否\"根据项目特点和采购需求\"编制、标示是否\"醒目\"；第16项省级财政部门规定的其他事项为外部输入" }
  @RuleGauge.Tender.tenderFile

@[legal_model] def ruleMOF87021 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 21, "条文"⟩,
      "采购人或者采购代理机构应当根据采购项目的特点和采购需求编制资格预审文件。资格预审文件应当包括以下主要内容：（一）资格预审邀请；（二）申请人须知；（三）申请人的资格要求；（四）资格审核标准和方法；（五）申请人应当提供的资格预审申请文件的内容和格式；（六）提交资格预审申请文件的方式、截止时间、地点及资格审核日期；（七）申请人信用信息查询渠道及截止时点、信用信息查询记录和证据留存的具体方式、信用信息的使用规则等内容；（八）省级以上财政部门规定的其他事项。资格预审文件应当免费提供。"⟩
    methods := [.literal, .systematic]
    conclusion := "八项及免费"
    scopeNote := "仅剩判断：是否\"根据项目特点和采购需求\"编制；第8项省级财政部门规定的其他事项为外部输入" }
  @RuleGauge.Tender.preFile

@[legal_model] def ruleMOF87014 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 14, "条文"⟩,
      "采用邀请招标方式的，采购人或者采购代理机构应当通过以下方式产生符合资格条件的供应商名单，并从中随机抽取3家以上供应商向其发出投标邀请书：（一）发布资格预审公告征集；（二）从省级以上人民政府财政部门（以下简称财政部门）建立的供应商库中选取；（三）采购人书面推荐。采用前款第一项方式产生符合资格条件供应商名单的，采购人或者采购代理机构应当按照资格预审文件载明的标准和方法，对潜在投标人进行资格预审。采用第一款第二项或者第三项方式产生符合资格条件供应商名单的，备选的符合资格条件供应商总数不得少于拟随机抽取供应商总数的两倍。随机抽取是指通过抽签等能够保证所有符合资格条件供应商机会均等的方式选定供应商。随机抽取供应商时，应当有不少于两名采购人工作人员在场监督，并形成书面记录，随采购文件一并存档。投标邀请书应当同时向所有受邀请的供应商发出。"⟩
    methods := [.literal, .systematic]
    conclusion := "三种来源与抽取人数双倍池和去重等"
    scopeNote := "仅剩判断：抽签等方式是否保证所有供应商\"机会均等\"；资格预审按资格预审文件标准的结论为外部输入" }
  @RuleGauge.Tender.poolOK

@[legal_model] def ruleMOF87016 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 16, "条文"⟩,
      "招标公告、资格预审公告的公告期限为5个工作日。公告内容应当以省级以上财政部门指定媒体发布的公告为准。公告期限自省级以上财政部门指定媒体最先发布公告之日起算。"⟩
    methods := [.literal, .systematic]
    conclusion := "指定媒体最早日与五工作日；公告内容以指定媒体的公告为准，非指定媒体的不同内容不起作用"
    scopeNote := "仅剩判断：媒体是否为省级以上财政部门指定（外部输入）；工作日日历外部给出，日历不足返回待定；多家指定媒体内容互相不一致时以哪份为准原文未写，返回待定" }
  (
    @RuleGauge.Tender.firstPublication,
    @RuleGauge.Tender.noticeDays)

@[legal_model] def ruleMOF87017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 17, "条文"⟩,
      "采购人、采购代理机构不得将投标人的注册资本、资产总额、营业收入、从业人员、利润、纳税额等规模条件作为资格要求或者评审因素，也不得通过将除进口货物以外的生产厂家授权、承诺、证明、背书等作为资格要求，对投标人实行差别待遇或者歧视待遇。"⟩
    methods := [.literal, .systematic]
    conclusion := "规模条件及生产厂家证明"
    scopeNote := "仅剩判断：\"等\"字未列明的条件是否属规模条件或厂家授权类、是否构成\"差别待遇或歧视待遇\"；空档：厂家授权作评审因素本条未禁止（manufacturerScoringNotReached）" }
  @RuleGauge.Tender.biased

@[legal_model] def ruleMOF87018 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 18, "条文"⟩,
      "采购人或者采购代理机构应当按照招标公告、资格预审公告或者投标邀请书规定的时间、地点提供招标文件或者资格预审文件，提供期限自招标公告、资格预审公告发布之日起计算不得少于5个工作日。提供期限届满后，获取招标文件或者资格预审文件的潜在投标人不足3家的，可以顺延提供期限，并予公告。公开招标进行资格预审的，招标公告和资格预审公告可以合并发布，招标文件应当向所有通过资格预审的供应商提供。"⟩
    methods := [.literal, .systematic]
    conclusion := "工作日下限与不足三家延长公告"
    scopeNote := "仅剩判断：无；工作日日历外部给出；顺延多久原文未定，模型只要求不足3家且已公告；合并公告为可选" }
  @RuleGauge.Tender.supply

@[legal_model] def ruleMOF87019 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 19, "条文"⟩,
      "采购人或者采购代理机构应当根据采购项目的实施要求，在招标公告、资格预审公告或者投标邀请书中载明是否接受联合体投标。如未载明，不得拒绝联合体投标。"⟩
    methods := [.literal, .systematic]
    conclusion := "未载明不可拒绝"
    scopeNote := "仅剩判断：是否接受联合体是否\"根据采购项目的实施要求\"" }
  @RuleGauge.Tender.mayRefuseConsortium

end RuleGauge.Sources.Tender.Call

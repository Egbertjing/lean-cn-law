-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import Std

/-! Ordinary national gates. Inputs are established facts, not document parsing.
    A date argument is an ordinal on the axis named by its field. -/
namespace RuleGauge.Fulfil

/-- Elapsed counts on one already normalised calendar or working-day axis. -/
@[legal_model] def onTime (start event allowance : Nat) : Bool :=
  decide (start ≤ event ∧ event ≤ start + allowance)

theorem onTime_iff (s e n : Nat) : onTime s e n = true ↔ s ≤ e ∧ e ≤ s+n := by
  simp [onTime]

theorem no_reversed_dates (s e n : Nat) (h : e < s) : onTime s e n = false := by
  simp [onTime, Nat.not_le.mpr h]

@[legal_model] structure Plan where
  listedNextYear : Bool
  fundsListed : Bool
  sentForConsolidation : Bool
  catalogueChecked : Bool
  thresholdChecked : Bool
  approvedBudget : Bool
  planFiledLocally : Bool
  budgetInDocuments : Bool
  deriving Repr

@[legal_model] def annualOK (p : Plan) : Bool :=
  p.listedNextYear && p.fundsListed && p.sentForConsolidation

@[legal_model] def implementationOK (p : Plan) : Bool :=
  p.catalogueChecked && p.thresholdChecked && p.approvedBudget && p.planFiledLocally

@[legal_model] def planningOK (p : Plan) := annualOK p && implementationOK p && p.budgetInDocuments

/-- GPL 34. Input ids identify already eligible invitees. Count distinct persons. -/
@[legal_model] def invitedOK (ids : List Nat) (random written : Bool) : Bool :=
  random && written && decide (3 ≤ ids.eraseDups.length)

theorem duplicate_invitation : invitedOK [8,8,9] true true = false := by decide

/-- GPL 35 and GPR 31. A material notice may move the earliest closing day. -/
@[legal_model] def earliestClose (issued : Nat) (materialNotice : Option Nat) : Nat :=
  match materialNotice with
  | none => issued + 20
  | some n => max (issued + 20) (n + 15)

@[legal_model] def tenderTiming (issued close supplyWorkDays : Nat) (notice : Option Nat)
    (writtenToAll : Bool) : Bool :=
  decide (5 ≤ supplyWorkDays ∧ earliestClose issued notice ≤ close) &&
  match notice with
  | none => true
  | some n => writtenToAll && decide (issued ≤ n)

theorem material_timing (a n c w : Nat) (all : Bool) :
    tenderTiming a c w (some n) all = true ↔
      5 ≤ w ∧ a+20 ≤ c ∧ n+15 ≤ c ∧ all = true ∧ a ≤ n := by
  simp [tenderTiming, earliestClose, Nat.max_le, and_assoc] <;> grind

theorem late_amendment : tenderTiming 0 20 5 (some 6) true = false ∧
    tenderTiming 0 21 5 (some 6) true = true := by decide

@[legal_model, legal_non_action] inductive TenderItem where
  | business | demand | qualifications | quoting | method | criteria | draft
  deriving DecidableEq, Repr

/-- 实施条例第三十二条列明的七类招标文件内容。其他必备内容另查财政部令第 87 号第二十条。 -/
@[legal_model] def tenderItems : CnLaw.LegalModel (List TenderItem) :=
  ⟨{ source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 32, "2"⟩,
       "招标文件应当包括采购项目的商务条件、采购需求、投标人的资格条件、投标报价要求、评标方法、评标标准以及拟签订的合同文本等。"⟩
     methods := [.literal]
     conclusion := "七类内容构成明列的最低要求。"
     scopeNote := "只核对是否列入，文本的合法性及其他项目必要内容另查。" },
   [.business, .demand, .qualifications, .quoting, .method, .criteria, .draft]⟩

@[legal_model] def tenderItemMapping : CnLaw.LegalModel.EnumerationMapping tenderItems where
  entries := [("商务条件", [.business]), ("采购需求", [.demand]), ("资格条件", [.qualifications]),
    ("投标报价要求", [.quoting]), ("评标方法", [.method]), ("评标标准", [.criteria]),
    ("拟签订的合同文本", [.draft])]

/-- 要求一律使用标准文本。没有国务院财政部门标准文本时不应判不合格，
判定请用 `Formal.Contract.tenderDocOK`（关系见 `tenderDoc_legacy`）。本定义保留供对比。 -/
@[legal_model] def tenderContent (standardForm : Bool) (items : List TenderItem) : Bool :=
  standardForm && tenderItems.expected.all items.contains

@[legal_model] structure FailureFacts where
  professionallyEligible : Nat
  responsive : Nat
  unfairIllegality : Bool
  allOverBudget : Bool
  cannotPay : Bool
  cancelled : Bool
  deriving Repr

@[legal_model] def mustAbort (x : FailureFacts) : Bool :=
  decide (x.professionallyEligible < 3 ∨ x.responsive < 3) || x.unfairIllegality ||
    (x.allOverBudget && x.cannotPay) || x.cancelled

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Retry where
  | unaffected | ended | retender | changedMethod
  deriving DecidableEq, Repr

@[legal_model] def afterAbort (x : FailureFacts) (changeRequested priorApproval : Bool) : Retry :=
  if !mustAbort x then .unaffected
  else if x.cancelled then .ended
  else if changeRequested && priorApproval then .changedMethod
  else .retender

@[legal_model] def abortNoticeOK (x : FailureFacts) (reasonsToAll : Bool) :=
  !mustAbort x || reasonsToAll

theorem change_requires_approval (x : FailureFacts) (r a : Bool)
    (h : afterAbort x r a = .changedMethod) : mustAbort x = true ∧ x.cancelled = false ∧
      r = true ∧ a = true := by
  cases hm : mustAbort x <;> cases hc : x.cancelled <;> cases r <;> cases a <;>
    simp_all [afterAbort]

theorem budget_ground_conjunctive (over cannotPay : Bool) :
    mustAbort ⟨3,3,false,over,cannotPay,false⟩ = (over && cannotPay) := by
  cases over <;> cases cannotPay <;> decide

/-- Price and quality comparisons concern only already admissible candidates. -/
@[legal_model] structure Quote where
  id : Nat
  evaluatedPrice : Nat
  meetsDemand : Bool
  qualityPass : Bool
  servicePass : Bool
  deriving Repr, DecidableEq

@[legal_model] def comparable (x : Quote) : Bool := x.meetsDemand && x.qualityPass && x.servicePass

@[legal_model] def lowestEligible (pool : List Quote) (x : Quote) : Bool :=
  decide (x ∈ pool) && comparable x &&
    pool.all (fun y => !comparable y || decide (x.evaluatedPrice ≤ y.evaluatedPrice))

theorem lowestEligible_iff (pool : List Quote) (x : Quote) :
    lowestEligible pool x = true ↔ x ∈ pool ∧ comparable x = true ∧
      ∀ y ∈ pool, comparable y = true → x.evaluatedPrice ≤ y.evaluatedPrice := by
  simp only [lowestEligible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    refine ⟨a,b,fun y hy pass => ?_⟩
    exact (h y hy).resolve_left (by simp [pass])
  · rintro ⟨a,b,h⟩
    refine ⟨⟨a,b⟩,fun y hy => ?_⟩
    cases hp : comparable y
    · exact Or.inl rfl
    · exact Or.inr (h y hy hp)

/-- GPL 38,40 general panel. Special rules may raise the minimum to five. -/
@[legal_model] def panelOK (members experts : Nat) : Bool :=
  decide (3 ≤ members ∧ members % 2 = 1 ∧ experts < members ∧ 2*members ≤ 3*experts)

theorem panel_threshold (n e : Nat) (hm : 3 ≤ n) (ho : n % 2 = 1) (hp : e < n) :
    panelOK n e = true ↔ (2*n+2)/3 ≤ e := by
  simp only [panelOK, decide_eq_true_eq]
  omega

theorem panel_rounding : panelOK 5 3 = false ∧ panelOK 5 4 = true := by decide

@[legal_model] structure Competition where
  members : Nat
  experts : Nat
  invited : List Nat
  eligibleAndNotified : Bool
  documentsComplete : Bool
  finalQuotesRequested : Bool
  unsuccessfulNotified : Bool
  deriving Repr

/-- General ≥3 comparable final quotes. A legally authorised two-supplier
    case is routed separately. Invitation count never substitutes for quotes. -/
@[legal_model] def quotePoolOK (pool : List Quote) : Bool :=
  decide (pool.map Quote.id).Nodup && decide (3 ≤ (pool.filter comparable).length)

theorem valid_quote_floor (pool : List Quote) (h : quotePoolOK pool = true) :
    (pool.map Quote.id).Nodup ∧ 3 ≤ (pool.filter comparable).length := by
  simpa [quotePoolOK] using h

theorem single_quote_not_enough (q : Quote) : quotePoolOK [q] = false := by
  cases h : comparable q <;> simp [quotePoolOK, h]

@[legal_model] def competitiveOK (c : Competition) (pool : List Quote) (x : Quote) : Bool :=
  panelOK c.members c.experts && decide (3 ≤ c.invited.eraseDups.length) &&
  c.eligibleAndNotified && c.documentsComplete && c.finalQuotesRequested &&
  c.unsuccessfulNotified && pool.all (fun q => c.invited.contains q.id) &&
  quotePoolOK pool && lowestEligible pool x

@[legal_model] def negotiationOK (allMembers separate confidential changed writtenToAll : Bool) :=
  allMembers && separate && confidential && (!changed || writtenToAll)

@[legal_model] def proposalOK (needed majority : Bool) (recommended : List Nat) (finalRequested : Bool) :=
  !needed || (majority && decide (3 ≤ recommended.eraseDups.length) && finalRequested)

@[legal_model] def inquiryOK (termsFromNeeds unchanged : Bool) (counts : List Nat) : Bool :=
  termsFromNeeds && unchanged && !counts.isEmpty && counts.all (fun n => n == 1)

/-- GPR-036: changing the contract terms during inquiry always fails. -/
theorem inquiry_changed_fails (t : Bool) (counts : List Nat) :
    inquiryOK t false counts = false := by
  simp [inquiryOK]

@[legal_model] def singleSourceOK (principles quality agreedReasonablePrice : Bool) :=
  principles && quality && agreedReasonablePrice

@[legal_model] def solePublicityOK (atThreshold uniqueSource complete designated : Bool)
    (workDays : Nat) : Bool :=
  !(atThreshold && uniqueSource) || (complete && designated && decide (5 ≤ workDays))

theorem sole_publicity_floor (days : Nat) :
    solePublicityOK true true true true days = true ↔ 5 ≤ days := by
  simp [solePublicityOK]

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Method where
  | price | comprehensive
  deriving DecidableEq, Repr

@[legal_model] def methodOK (standardized published linked : Bool) (method : Method) : Bool :=
  published && match method with
  | .price => true
  | .comprehensive => !standardized && linked

theorem standardized_excludes_scoring (pub linked : Bool) :
    methodOK true pub linked .comprehensive = false := by simp [methodOK]

@[legal_model] structure Review where
  exemptRandom : Bool
  randomFromRoster : Bool
  confidential : Bool
  vendorOffence : Bool
  reportedFinance : Bool
  interference : Bool
  reportedInterference : Bool
  independent : Bool
  prohibitedText : Bool
  stoppedAndExplained : Bool
  signed : Bool
  biased : Bool
  reReviewed : Bool
  exceptionGranted : Bool
  writtenReport : Bool
  inspectionOverrule : Bool
  deriving Repr

@[legal_model] def reviewOK (x : Review) : Bool :=
  (x.exemptRandom || x.randomFromRoster) && x.confidential &&
  (!x.vendorOffence || x.reportedFinance) && (!x.interference || x.reportedInterference) &&
  x.independent && (!x.prohibitedText || x.stoppedAndExplained) && x.signed && !x.biased &&
  (!x.reReviewed || (x.exceptionGranted && x.writtenReport)) && !x.inspectionOverrule

theorem rereview_report (x : Review) (h : reviewOK x = true) (r : x.reReviewed = true) :
    x.exceptionGranted = true ∧ x.writtenReport = true := by
  simp [reviewOK, r] at h
  exact h.1.2

/-- A compliant stop is not a licence to proceed. -/
@[legal_model] def mayContinue (x : Review) := reviewOK x && !x.prohibitedText

theorem mandatory_stop (x : Review) (h : x.prohibitedText = true) :
    mayContinue x = false := by simp [mayContinue, h]

@[legal_model] def dissentRecorded (disagrees writtenSigned reasoned : Bool) : Bool :=
  disagrees && writtenSigned && reasoned

theorem unexplained_dissent (w : Bool) : dissentRecorded true w false = false := by
  simp [dissentRecorded]

/-- 财办库〔2023〕243号 施行日。原文末句"本通知自印发之日起施行"，落款"财政部办公厅
2023年12月8日"。官方原文：财政部官网《财政部文告》页
https://www.mof.gov.cn/gkml/caizhengwengao/wg2023/wg202312/202402/t20240208_3928617.htm ；
另与上海市发改委转载件、https://www.waizi.org.cn/doc/210146.html 全文核对一致。日期为 `yyyymmdd`。
用于第二项（中标公告，`tenderNotice243`）、第四项（不可抗力签约窗口，`signingWindow243`）。 -/
@[legal_model] abbrev effective243 : Nat := 20231208

end RuleGauge.Fulfil

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Fulfil.Procedure

@[legal_model] def ruleGPR029 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 29, "条文"⟩,
      "采购人应当根据集中采购目录、采购限额标准和已批复的部门预算编制政府采购实施计划，报本级人民政府财政部门备案。"⟩
    methods := [.literal, .systematic]
    conclusion := "实施计划逐项对应已批复预算行且同一行合计不超批复额、目录内项目集中采购、报同级财政部门备案；实施计划须覆盖按法第2条属于政府采购的全部项目且如实标注是否目录内"
    scopeNote := "仅剩判断：项目是否属集中采购目录品目、是否使用财政性资金（目录与限额标准外部给出）" }
  (
    @RuleGauge.Fulfil.onTime,
    @RuleGauge.Fulfil.implementationOK,
    @RuleGauge.Fulfil.planningOK)

@[legal_model] def ruleGPL033 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 33, "条文"⟩,
      "负有编制部门预算职责的部门在编制下一财政年度部门预算时，应当将该财政年度政府采购的项目及资金预算列出，报本级财政部门汇总。部门预算的审批，按预算管理权限和程序进行。"⟩
    methods := [.literal, .systematic]
    conclusion := "负有编制部门预算职责的部门在编下一财政年度部门预算时列出该年度采购项目及资金预算并报同级财政部门汇总；须列出的项目按第2条确定：财政性资金且在集中采购目录内或达到限额标准（含本数）"
    scopeNote := "仅剩判断：采购是否使用财政性资金、是否属集中采购目录品目（目录与限额标准外部给出）、编制主体是否负有部门预算职责；第二句部门预算审批转致预算法，本项目未收录" }
  @RuleGauge.Fulfil.annualOK

@[legal_model] def ruleGPL034 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 34, "条文"⟩,
      "货物或者服务项目采取邀请招标方式采购的，采购人应当从符合相应资格条件的供应商中，通过随机方式选择三家以上的供应商，并向其发出投标邀请书。"⟩
    methods := [.literal, .systematic]
    conclusion := "书面随机邀请至少三家且身份去重"
    scopeNote := "限已确认符合资格的名单" }
  @RuleGauge.Fulfil.invitedOK

@[legal_model] def ruleGPL035 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 35, "条文"⟩,
      "货物和服务项目实行招标方式采购的，自招标文件开始发出之日起至投标人提交投标文件截止之日止，不得少于二十日。"⟩
    methods := [.literal, .systematic]
    conclusion := "发出至截止至少20日并叠加重大修改"
    scopeNote := "日轴须预先校准"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 31, "条文"⟩,
      "招标文件的提供期限自招标文件开始发出之日起不得少于5个工作日。采购人或者采购代理机构可以对已发出的招标文件进行必要的澄清或者修改。澄清或者修改的内容可能影响投标文件编制的，采购人或者采购代理机构应当在投标截止时间至少15日前，以书面形式通知所有获取招标文件的潜在投标人；不足15日的，采购人或者采购代理机构应当顺延提交投标文件的截止时间。"⟩, .companionNorm, "提供至少五工作日且影响投标的修改书面通知全体并留15日"⟩] }
  (
    @RuleGauge.Fulfil.earliestClose,
    @RuleGauge.Fulfil.tenderTiming)

@[legal_model] def ruleGPR032 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 32, "条文"⟩,
      "采购人或者采购代理机构应当按照国务院财政部门制定的招标文件标准文本编制招标文件。招标文件应当包括采购项目的商务条件、采购需求、投标人的资格条件、投标报价要求、评标方法、评标标准以及拟签订的合同文本等。"⟩
    methods := [.literal, .systematic]
    conclusion := "本函数只核对已有标准文本的情形，未提供标准文本时须改用 tenderDocOK。"
    scopeNote := "全国标准文本是否已发布及文本内容比对外部；“等”外的其他必备内容见MOF87-020" }
  @RuleGauge.Fulfil.tenderContent

@[legal_model] def ruleGPL036 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 36, "条文"⟩,
      "在招标采购中，出现下列情形之一的，应予废标：（一）符合专业条件的供应商或者对招标文件作实质响应的供应商不足三家的；（二）出现影响采购公正的违法、违规行为的；（三）投标人的报价均超过了采购预算，采购人不能支付的；（四）因重大变故，采购任务取消的。废标后，采购人应当将废标理由通知所有投标人。"⟩
    methods := [.literal, .systematic]
    conclusion := "招标采购四类废标事由按截止、开标后、评标三个检查点判定；向全体投标人告知理由"
    scopeNote := "影响公正、重大变故、不能支付为外部认定；第3项在87号令63条下被第1项吸收；第1项按供应商计数而87号令31条按品牌计数"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 37, "条文"⟩,
      "废标后，除采购任务取消情形外，应当重新组织招标；需要采取其他方式采购的，应当在采购活动开始前获得设区的市、自治州以上人民政府采购监督管理部门或者政府有关部门批准。"⟩, .relatedProvision, "废标后任务取消即终结，否则重新招标；改其他方式须在新活动开始前经设区的市级以上监管部门或有关部门批准"⟩] }
  (
    @RuleGauge.Fulfil.mustAbort,
    @RuleGauge.Fulfil.afterAbort,
    @RuleGauge.Fulfil.abortNoticeOK)

@[legal_model] def ruleGPR037 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 37, "条文"⟩,
      "政府采购法第三十八条第五项、第四十条第四项所称质量和服务相等，是指供应商提供的产品质量和服务均能满足采购文件规定的实质性要求。"⟩
    methods := [.literal, .systematic]
    conclusion := "质量服务满足实质要求后比较最低价"
    scopeNote := "使用已排除原报价超预算的候选池" }
  (
    @RuleGauge.Fulfil.comparable,
    @RuleGauge.Fulfil.lowestEligible)

@[legal_model] def ruleGPL038 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 38, "条文"⟩,
      "采用竞争性谈判方式采购的，应当遵循下列程序：（一）成立谈判小组。谈判小组由采购人的代表和有关专家共三人以上的单数组成，其中专家的人数不得少于成员总数的三分之二。（二）制定谈判文件。谈判文件应当明确谈判程序、谈判内容、合同草案的条款以及评定成交的标准等事项。（三）确定邀请参加谈判的供应商名单。谈判小组从符合相应资格条件的供应商名单中确定不少于三家的供应商参加谈判，并向其提供谈判文件。（四）谈判。谈判小组所有成员集中与单一供应商分别进行谈判。在谈判中，谈判的任何一方不得透露与谈判有关的其他供应商的技术资料、价格和其他信息。谈判文件有实质性变动的，谈判小组应当以书面形式通知所有参加谈判的供应商。（五）确定成交供应商。谈判结束后，谈判小组应当要求所有参加谈判的供应商在规定时间内进行最后报价，采购人从谈判小组提出的成交候选人中根据符合采购需求、质量和服务相等且报价最低的原则确定成交供应商，并将结果通知所有参加谈判的未成交的供应商。"⟩
    methods := [.literal, .systematic]
    conclusion := "普通谈判组成、邀请、保密与合格最低价；谈判文件四项内容、从合格名单邀请不少于三家并提供文件、实质变动书面通知全部参加者、成交须在候选人中报价最低、未成交者全部通知"
    scopeNote := "仅剩判断：供应商是否符合相应资格条件、成交候选人是否“符合采购需求、质量和服务相等”、谈判中是否透露他人信息、谈判文件变动是否“实质性”；提高人数及转谈判两家见Route；原价预算须先筛"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 40, "条文"⟩,
      "采取询价方式采购的，应当遵循下列程序：（一）成立询价小组。询价小组由采购人的代表和有关专家共三人以上的单数组成，其中专家的人数不得少于成员总数的三分之二。询价小组应当对采购项目的价格构成和评定成交的标准等事项作出规定。（二）确定被询价的供应商名单。询价小组根据采购需求，从符合相应资格条件的供应商名单中确定不少于三家的供应商，并向其发出询价通知书让其报价。（三）询价。询价小组要求被询价的供应商一次报出不得更改的价格。（四）确定成交供应商。采购人根据符合采购需求、质量和服务相等且报价最低的原则确定成交供应商，并将结果通知所有被询价的未成交的供应商。"⟩, .relatedProvision, "普通询价组成、邀请、一次报价及最低价；询价小组规定价格构成和成交标准、报价只来自已发通知的被询价人且每家至多一次、被询价未成交者全部通知（含未报价者）"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 39, "条文"⟩,
      "除国务院财政部门规定的情形外，采购人或者采购代理机构应当从政府采购评审专家库中随机抽取评审专家。"⟩, .companionNorm, "每名评审专家须从专家库随机抽取，或适用国务院财政部门规定且条件满足的例外；与小组人数和专家比例合判"⟩] }
  (
    @RuleGauge.Fulfil.panelOK,
    @RuleGauge.Fulfil.quotePoolOK,
    @RuleGauge.Fulfil.competitiveOK,
    @RuleGauge.Fulfil.negotiationOK)

@[legal_model] def ruleGPR035 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 35, "条文"⟩,
      "谈判文件不能完整、明确列明采购需求，需要由供应商提供最终设计方案或者解决方案的，在谈判结束后，谈判小组应当按照少数服从多数的原则投票推荐3家以上供应商的设计方案或者解决方案，并要求其在规定时间内提交最后报价。"⟩
    methods := [.literal, .systematic]
    conclusion := "需供应商提供最终方案时，谈判结束后按过半数投票推荐至少三家参加谈判的供应商，只向被推荐者要最后报价，逾期报价不计"
    scopeNote := "“不能完整、明确列明采购需求”外部认定；本条只向被推荐者要最后报价，窄于GPL-038(五)“所有参加谈判的供应商”" }
  @RuleGauge.Fulfil.proposalOK

@[legal_model] def ruleGPL040 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 40, "条文"⟩,
      "采取询价方式采购的，应当遵循下列程序：（一）成立询价小组。询价小组由采购人的代表和有关专家共三人以上的单数组成，其中专家的人数不得少于成员总数的三分之二。询价小组应当对采购项目的价格构成和评定成交的标准等事项作出规定。（二）确定被询价的供应商名单。询价小组根据采购需求，从符合相应资格条件的供应商名单中确定不少于三家的供应商，并向其发出询价通知书让其报价。（三）询价。询价小组要求被询价的供应商一次报出不得更改的价格。（四）确定成交供应商。采购人根据符合采购需求、质量和服务相等且报价最低的原则确定成交供应商，并将结果通知所有被询价的未成交的供应商。"⟩
    methods := [.literal, .systematic]
    conclusion := "普通询价组成、邀请、一次报价及最低价；询价小组规定价格构成和成交标准、报价只来自已发通知的被询价人且每家至多一次、被询价未成交者全部通知（含未报价者）"
    scopeNote := "仅剩判断：供应商是否符合相应资格条件、是否“符合采购需求、质量和服务相等”、价格构成和评定成交标准的具体内容；预算须先筛"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 36, "条文"⟩,
      "询价通知书应当根据采购需求确定政府采购合同条款。在询价过程中，询价小组不得改变询价通知书所确定的政府采购合同条款。"⟩, .companionNorm, "询价条款据采购需求且不得变更"⟩] }
  @RuleGauge.Fulfil.inquiryOK

@[legal_model] def ruleGPL039 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 39, "条文"⟩,
      "采取单一来源方式采购的，采购人与供应商应当遵循本法规定的原则，在保证采购项目质量和双方商定合理价格的基础上进行采购。"⟩
    methods := [.literal, .systematic]
    conclusion := "单一来源采购双方遵循本法原则、保证质量并商定合理价格"
    scopeNote := "无可计算内容：“遵循本法规定的原则”“保证采购项目质量”“商定合理价格”均为裁量；适用情形及添购10%上限见GPL-031" }
  @RuleGauge.Fulfil.singleSourceOK

@[legal_model] def ruleGPR038 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 38, "条文"⟩,
      "达到公开招标数额标准，符合政府采购法第三十一条第一项规定情形，只能从唯一供应商处采购的，采购人应当将采购项目信息和唯一供应商名称在省级以上人民政府财政部门指定的媒体上公示，公示期不得少于5个工作日。"⟩
    methods := [.literal, .systematic]
    conclusion := "达公开招标标准且唯一来源时指定媒体至少五工作日；达到公开招标数额标准（含本数）时，在省级以上财政部门指定媒体公示项目信息和供应商名称不少于5个工作日"
    scopeNote := "仅剩判断：是否属政府采购法第31条第1项“只能从唯一供应商处采购”；公示内容是否真实" }
  @RuleGauge.Fulfil.solePublicityOK

@[legal_model] def ruleGPR034 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 34, "条文"⟩,
      "政府采购招标评标方法分为最低评标价法和综合评分法。最低评标价法，是指投标文件满足招标文件全部实质性要求且投标报价最低的供应商为中标候选人的评标方法。综合评分法，是指投标文件满足招标文件全部实质性要求且按照评审因素的量化指标评审得分最高的供应商为中标候选人的评标方法。技术、服务等标准统一的货物和服务项目，应当采用最低评标价法。采用综合评分法的，评审标准中的分值设置应当与评审因素的量化指标相对应。招标文件中没有规定的评标标准不得作为评审的依据。"⟩
    methods := [.literal, .systematic]
    conclusion := "标准统一适用最低价及公布、量化对应；两种方法的中标候选人定义、招标文件未规定的评标标准不得使用"
    scopeNote := "仅剩判断：技术、服务等标准是否“统一”、分值设置是否与量化指标“相对应”、投标是否满足全部实质性要求；排序和同分见Tender" }
  @RuleGauge.Fulfil.methodOK

@[legal_model] def ruleGPR041 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 41, "条文"⟩,
      "评标委员会、竞争性谈判小组或者询价小组成员应当按照客观、公正、审慎的原则，根据采购文件规定的评审程序、评审方法和评审标准进行独立评审。采购文件内容违反国家有关强制性规定的，评标委员会、竞争性谈判小组或者询价小组应当停止评审并向采购人或者采购代理机构说明情况。评标委员会、竞争性谈判小组或者询价小组成员应当在评审报告上签字，对自己的评审意见承担法律责任。对评审报告有异议的，应当在评审报告上签署不同意见，并说明理由，否则视为同意评审报告。"⟩
    methods := [.literal, .systematic]
    conclusion := "独立、强制停止、签字及理由；不同意见未说明理由视为同意、全体签字、停止评审须向采购人或代理机构说明"
    scopeNote := "仅剩判断：是否客观公正审慎独立评审、采购文件是否违反国家强制性规定、法律责任内容"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 42, "条文"⟩,
      "采购人、采购代理机构不得向评标委员会、竞争性谈判小组或者询价小组的评审专家作倾向性、误导性的解释或者说明。"⟩, .relatedProvision, "采购人、采购代理机构不得向评审专家作倾向性、误导性解释或说明"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 44, "条文"⟩,
      "除国务院财政部门规定的情形外，采购人、采购代理机构不得以任何理由组织重新评审。采购人、采购代理机构按照国务院财政部门的规定组织重新评审的，应当书面报告本级人民政府财政部门。采购人或者采购代理机构不得通过对样品进行检测、对供应商进行考察等方式改变评审结果。"⟩, .relatedProvision, "例外重评须书面报告和禁止借考察改判；只在财政部规定的情形重评、向本级财政部门书面报告、不得以检测考察改变结果"⟩] }
  (
    @RuleGauge.Fulfil.reviewOK,
    @RuleGauge.Fulfil.mayContinue,
    @RuleGauge.Fulfil.dissentRecorded)

@[legal_model] def ruleGPL046 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 46, "条文"⟩,
      "采购人与中标、成交供应商应当在中标、成交通知书发出之日起三十日内，按照采购文件确定的事项签订政府采购合同。中标、成交通知书对采购人和中标、成交供应商均具有法律效力。中标、成交通知书发出后，采购人改变中标、成交结果的，或者中标、成交供应商放弃中标、成交项目的，应当依法承担法律责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "通知发出后30日（首日不计、末日法定休假日顺延）及依采购文件签约；与财办库〔2023〕243号第四项衔接：2023-12-08起消除的不可抗力致迟延签约的，消除后7日内签约按时（第7日逢休假日顺延），施行前消除的不适用，消除日期缺时待核；按采购文件确定事项签约；通知发出后改变结果或放弃的一方担责"
    scopeNote := "仅剩判断：合同与采购文件不同处是否实质性、是否确因不可抗力迟延、法律责任的具体内容；法定休假日日历外部给出；243号第四项的适用以不可抗力消除日判断（原文未写以哪个日期为准，解释选择）；本条对改变结果、放弃中标未加“违法”“无正当理由”限定，与87号令第70条宽窄不一（gpl46_vs_mof70）"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 69, "条文"⟩,
      "采购人或者采购代理机构应当自中标人确定之日起2个工作日内，在省级以上财政部门指定的媒体上公告中标结果，招标文件应当随中标结果同时公告。中标结果公告内容应当包括采购人及其委托的采购代理机构的名称、地址、联系方式，项目名称和项目编号，中标人名称、地址和中标金额，主要中标标的的名称、规格型号、数量、单价、服务要求，中标公告期限以及评审专家名单。中标公告期限为1个工作日。邀请招标采购人采用书面推荐方式产生符合资格条件的潜在投标人的，还应当将所有被推荐供应商名单和推荐理由随中标结果同时公告。在公告中标结果的同时，采购人或者采购代理机构应当向中标人发出中标通知书；对未通过资格审查的投标人，应当告知其未通过的原因；采用综合评分法评审的，还应当告知未中标人本人的评审得分与排序。"⟩, .companionNorm, "两工作日内公告、期限一天、同时发书和个别告知；公告与通知书同日、未通过资格审查者告知原因、综合评分法逐个告知未中标人本人得分排序；与财办库〔2023〕243号第二项衔接：2023-12-08起发布的结果公告，最低评标价法须载价格扣除后的评审报价，综合评分法须载中标人评审总得分，施行前发布的只按本条"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 71, "条文"⟩,
      "采购人应当自中标通知书发出之日起30日内，按照招标文件和中标人投标文件的规定，与中标人签订书面合同。所签订的合同不得对招标文件确定的事项和中标人投标文件作实质性修改。采购人不得向中标人提出任何不合理的要求作为签订合同的条件。"⟩, .companionNorm, "书面、通知起30日（末日按85条顺延）、实质不变和无不合理条件；招标文件和投标文件确定的事项逐项照搬或经认定非实质改动；2023-12-08起另有财办库〔2023〕243号第四项不可抗力消除后7日签约窗口"⟩] }
  @RuleGauge.Fulfil.effective243

end RuleGauge.Sources.Fulfil.Procedure

-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Oversight
namespace RuleGauge.Contest

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Origin where
  | domestic | foreign (explained notary diplomatic treaty : Bool)
  | specificRegion (formalities : Bool)
  deriving Repr

@[legal_model] def documentary (origin : Origin) (foreignLanguage translated signedOrStamped : Bool) : Bool :=
  (!foreignLanguage || (translated && signedOrStamped)) &&
    match origin with
    | .domestic => true
    | .foreign source notary consular treaty => source && ((notary && consular) || treaty)
    | .specificRegion proof => proof

theorem treaty_path (language translated endorsement : Bool) :
    documentary (.foreign true false false true) language translated endorsement =
      documentary (.foreign true true true false) language translated endorsement := rfl

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive CostBearer where
  | noCharge | supplierAdvance | claimant | respondent | apportioned | unresolved
  deriving Repr, DecidableEq

@[legal_model] def cost (thirdParty requestedBySupplier allocated claimantFault respondentFault : Bool) :
    CostBearer :=
  if !thirdParty then .noCharge
  else if !allocated then (if requestedBySupplier then .supplierAdvance else .unresolved)
  else if claimantFault then (if respondentFault then .apportioned else .claimant)
  else if respondentFault then .respondent else .unresolved

theorem no_processing_charge (q a c r : Bool) : cost false q a c r = .noCharge := rfl

@[legal_model] structure Disclosure where
  national : Bool := false
  trade : Bool := false
  privacy : Bool := false
  barred : Bool := false
  deriving Repr

@[legal_model] def releasable (d : Disclosure) := !(d.national || d.trade || d.privacy || d.barred)

theorem trade_confidential (d : Disclosure) (h : d.trade = true) : releasable d = false := by
  simp [releasable,h]

@[legal_model] def replyReady (recorded : List Control) (d : Disclosure) (written servedAll : Bool) :=
  written && servedAll && (findings .replyLetter recorded).isEmpty && releasable d

@[legal_model] def originalPanelMayAssist (s : Subject) (evaluationStage : Bool) :=
  decide (s = .result ∨ (s = .procedure ∧ evaluationStage = true))

theorem assistance_scope (s : Subject) (stage : Bool) :
    originalPanelMayAssist s stage = true ↔
      s = .result ∨ (s = .procedure ∧ stage = true) := by simp [originalPanelMayAssist]

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Investigation where
  | written | obtainEvidence | hearing | verifyNeed | missingRecord
  deriving Repr, DecidableEq

@[legal_model] def method (necessary gather hearing : Bool) (recorded : List Control) : Investigation :=
  if !necessary && (gather || hearing) then .verifyNeed
  else if hearing then
    if (findings .hearing recorded).isEmpty then .hearing else .missingRecord
  else if gather then .obtainEvidence else .written

theorem hearing_requirements (n g : Bool) (r : List Control)
    (h : method n g true r = .hearing) :
    n = true ∧ ∀ i ∈ required .hearing, i ∈ r := by
  simp [method] at h
  cases n <;> simp_all [← complete_iff]

@[legal_model] def publishable (fullRecord publicRecord : List Control) (redacted : Disclosure) : Bool :=
  (findings .decisionLetter fullRecord).isEmpty && (findings .publication publicRecord).isEmpty &&
  releasable redacted

theorem publication_privacy (f p : List Control) (d : Disclosure)
    (h : publishable f p d = true) : d.privacy = false := by
  simp [publishable,releasable] at h
  exact h.2.1.2

/-- For instructions sent after intake, compute deadlines separately.
Decline/redirect here uses review completion as the trigger, recorded
as an interpretation rather than a claim that receipt can never govern. -/
@[legal_model] structure Notices where
  inspectBy : Option Nat
  supplementBy : Option Nat
  declineBy : Option Nat
  forwardBy : Option Nat
  defenceBy : Option Nat
  decideBy : Option Nat
  deriving Repr

@[legal_model] def notices (cal : Calendar) (receipt reviewComplete : Nat)
    (notified : Option Nat) (sp : List Interval) : Notices :=
  ⟨due cal receipt .inspect,due cal receipt .supplement,due cal reviewComplete .decline,
   due cal receipt .forward,notified.bind (fun d => due cal d .defence),
   due cal receipt .decision sp⟩

theorem no_defence_before_notice (cal : Calendar) (received examined : Nat) (sp : List Interval) :
    (notices cal received examined none sp).defenceBy = none := rfl

@[legal_model] def needsDelayNotice (sp : List Interval) := sp.any (fun i => decide (i.kind ≠ .supplement))

theorem delay_notice_iff (sp : List Interval) :
    needsDelayNotice sp = true ↔ ∃ i ∈ sp, i.kind ≠ .supplement := by
  simp [needsDelayNotice,List.any_eq_true]

@[legal_model] def order94InForce (dateYMD : Nat) := decide (20180301 ≤ dateYMD)

theorem order94_transition : order94InForce 20180228 = false ∧ order94InForce 20180301 = true :=
  by decide +kernel

end RuleGauge.Contest

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Contest.Records

@[legal_model] def ruleMOF94040 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 40, "条文"⟩,
      "相关当事人提供外文书证或者外国语视听资料的，应当附有中文译本，由翻译机构盖章或者翻译人员签名。相关当事人向财政部门提供的在中华人民共和国领域外形成的证据，应当说明来源，经所在国公证机关证明，并经中华人民共和国驻该国使领馆认证，或者履行中华人民共和国与证据所在国订立的有关条约中规定的证明手续。相关当事人提供的在香港特别行政区、澳门特别行政区和台湾地区内形成的证据，应当履行相关的证明手续。"⟩
    methods := [.literal, .systematic]
    conclusion := "翻译及境内外四类手续"
    scopeNote := "仅剩判断：是否存在可适用的条约及其证明手续、港澳台“相关的证明手续”的具体内容（原文未列）、来源说明是否充分" }
  @RuleGauge.Contest.documentary

@[legal_model] def ruleMOF94041 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 41, "条文"⟩,
      "财政部门处理投诉不得向投诉人和被投诉人收取任何费用。但因处理投诉发生的第三方检验、检测、鉴定等费用，由提出申请的供应商先行垫付。投诉处理决定明确双方责任后，按照“谁过错谁负担”的原则由承担责任的一方负担；双方都有责任的，由双方合理分担。"⟩
    methods := [.literal, .systematic]
    conclusion := "无处理费垫付与责任分担"
    scopeNote := "仅剩判断：过错归属、双方都有责任时的“合理分担”比例；空档：财政部门自行委托检验时谁垫付、双方均无过错时谁负担（cost_gaps）" }
  @RuleGauge.Contest.cost

@[legal_model] def ruleMOF94043 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 43, "条文"⟩,
      "对在质疑答复和投诉处理过程中知悉的国家秘密、商业秘密、个人隐私和依法不予公开的信息，财政部门、采购人、采购代理机构等相关知情人应当保密。"⟩
    methods := [.literal, .systematic]
    conclusion := "国家秘密商业秘密隐私及其他禁止公开"
    scopeNote := "仅剩判断：信息是否属于国家秘密、商业秘密、个人隐私或依法不予公开的信息，“相关知情人”的范围" }
  @RuleGauge.Contest.releasable

@[legal_model] def ruleGPL053 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 53, "条文"⟩,
      "采购人应当在收到供应商的书面质疑后七个工作日内作出答复，并以书面形式通知质疑供应商和其他有关供应商，但答复的内容不得涉及商业秘密。"⟩
    methods := [.literal, .systematic]
    conclusion := "七个工作日内书面答复并通知质疑供应商和其他有关供应商，不得涉商业秘密"
    scopeNote := "仅剩判断：哪些供应商属“其他有关供应商”、答复内容是否涉及商业秘密"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 13, "条文"⟩,
      "采购人、采购代理机构不得拒收质疑供应商在法定质疑期内发出的质疑函，应当在收到质疑函后7个工作日内作出答复，并以书面形式通知质疑供应商和其他有关供应商。"⟩, .companionNorm, "书面通知供应商及保密"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 15, "条文"⟩,
      "质疑答复应当包括下列内容：（一）质疑供应商的姓名或者名称；（二）收到质疑函的日期、质疑项目名称及编号；（三）质疑事项、质疑答复的具体内容、事实依据和法律依据；（四）告知质疑供应商依法投诉的权利；（五）质疑答复人名称；（六）答复质疑的日期。质疑答复的内容不得涉及商业秘密。"⟩, .companionNorm, "逐字段答复检查及保密"⟩] }
  @RuleGauge.Contest.replyReady

@[legal_model] def ruleMOF94014 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 14, "条文"⟩,
      "供应商对评审过程、中标或者成交结果提出质疑的，采购人、采购代理机构可以组织原评标委员会、竞争性谈判小组、询价小组或者竞争性磋商小组协助答复质疑。"⟩
    methods := [.literal, .systematic]
    conclusion := "原评审组织可协助范围"
    scopeNote := "仅剩判断：质疑是否针对评审过程或中标成交结果；是否组织原评审组织协助属采购人裁量（“可以”），不产生改评权限" }
  @RuleGauge.Contest.originalPanelMayAssist

@[legal_model] def ruleGPR056 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 56, "条文"⟩,
      "财政部门处理投诉事项采用书面审查的方式，必要时可以进行调查取证或者组织质证。对财政部门依法进行的调查取证，投诉人和与投诉事项有关的当事人应当如实反映情况，并提供相关材料。"⟩
    methods := [.literal, .systematic]
    conclusion := "书面审查调查或质证"
    scopeNote := "仅剩判断：调查取证或质证是否“必要”、当事人是否如实反映情况、“相关材料”的范围"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 23, "条文"⟩,
      "财政部门处理投诉事项原则上采用书面审查的方式。财政部门认为有必要时，可以进行调查取证或者组织质证。财政部门可以根据法律、法规规定或者职责权限，委托相关单位或者第三方开展调查取证、检验、检测、鉴定。质证应当通知相关当事人到场，并制作质证笔录。质证笔录应当由当事人签字确认。"⟩, .companionNorm, "质证通知笔录确认及必要性"⟩] }
  @RuleGauge.Contest.method

@[legal_model] def ruleGPL056 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 56, "条文"⟩,
      "政府采购监督管理部门应当在收到投诉后三十个工作日内，对投诉事项作出处理决定，并以书面形式通知投诉人和与投诉事项有关的当事人。"⟩
    methods := [.literal, .systematic]
    conclusion := "三十个工作日内作出决定(扣除条例第58条时间)并书面通知投诉人和有关当事人"
    scopeNote := "仅剩判断：哪些当事人“与投诉事项有关”；送达方式见94号令，不在本条"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 34, "条文"⟩,
      "财政部门应当将投诉处理决定书送达投诉人和与投诉事项有关的当事人，并及时将投诉处理结果在省级以上财政部门指定的政府采购信息发布媒体上公告。投诉处理决定书的送达，参照《中华人民共和国民事诉讼法》关于送达的规定执行。"⟩, .companionNorm, "处理决定送达和结果公告"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 22, "条文"⟩,
      "被投诉人和其他与投诉事项有关的当事人应当在收到投诉答复通知书及投诉书副本之日起5个工作日内，以书面形式向财政部门作出说明，并提交相关证据、依据和其他有关材料。"⟩, .companionNorm, "收到通知及副本后五工作日"⟩] }
  (
    @RuleGauge.Contest.publishable,
    @RuleGauge.Contest.notices)

@[legal_model] def ruleMOF94027 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 27, "条文"⟩,
      "财政部门处理投诉事项，需要检验、检测、鉴定、专家评审以及需要投诉人补正材料的，所需时间不计算在投诉处理期限内。前款所称所需时间，是指财政部门向相关单位、第三方、投诉人发出相关文书、补正通知之日至收到相关反馈文书或材料之日。财政部门向相关单位、第三方开展检验、检测、鉴定、专家评审的，应当将所需时间告知投诉人。"⟩
    methods := [.literal, .systematic]
    conclusion := "五类时段去重及发文日敏感性"
    scopeNote := "仅剩判断：是否“需要”检验、检测、鉴定、专家评审或补正；“发出之日至收到之日”端点是否计入原文未定，两种口径并列（Interval.covers）" }
  @RuleGauge.Contest.needsDelayNotice

@[legal_model] def ruleMOF94002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 2, "条文"⟩,
      "本办法适用于政府采购质疑的提出和答复、投诉的提起和处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "本办法管质疑提出答复和投诉提起处理，询问不在内；2018-03-01起施行"
    scopeNote := "仅剩判断：采购行为是否属于政府采购法第2条所称政府采购（Route/Scope 外部输入，衔接见 order94Applies_iff）"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 45, "条文"⟩,
      "本办法自2018年3月1日起施行。"⟩, .relatedProvision, "2018年3月1日切换"⟩] }
  @RuleGauge.Contest.order94InForce

end RuleGauge.Sources.Contest.Records

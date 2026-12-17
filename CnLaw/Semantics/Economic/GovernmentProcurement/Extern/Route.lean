-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.Basics
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.Tender
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.Contract
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.Policy

/-! 外部原文补编：公告格式、媒体层级的标准数额、工程"依法不进行招标"、本国货物的界定。
官方原文均于 2026-12-13 取得：

* 财办库〔2020〕50号《政府采购公告和公示信息格式规范（2020年版）》（2020-07-01 起执行）
  通知 https://www.gov.cn/zhengce/zhengceku/2020-03/26/content_5495661.htm ，
  附件 https://www.gov.cn/zhengce/zhengceku/2020-03/26/5495661/files/678b8abc7e25464992950b36a858c867.docx
  （另见 http://gks.mof.gov.cn/guizhangzhidu/202003/t20200324_3487586.htm ）。未检索到替代版本。
* 财政部令第101号第3、7、8条 https://www.gov.cn/zhengce/2019-11/27/content_5717201.htm
* 财库〔2015〕135号《财政部关于做好政府采购信息公开工作的通知》二(三)、二(四)
  https://www.gov.cn/gongbao/content/2015/content_2975896.htm
  （不在财政部令第103号第十三批废止失效目录中；其后批次未核）。
* 国办发〔2019〕55号《中央预算单位政府集中采购目录及标准（2020年版）》三、四
  https://www.gov.cn/zhengce/content/2020-01/07/content_5467214.htm （2020-01-01 起；未检索到更新的中央版本）。
* 招标投标法（2017修正）第3、66条 http://www.npc.gov.cn/zgrdw/npc/xinwen/2018-01/04/content_2036284.htm
  （修订草案 2026-06-23 初审，未见通过，按 2017 修正本）。
* 招标投标法实施条例（2019修订）第9条 http://xzfg.moj.gov.cn/front/law/detail?LawID=339
* 国家发展改革委令第16号《必须招标的工程项目规定》（2018-06-01 起）第2–5条
  https://www.gov.cn/zhengce/2021-11/30/content_5713255.htm
* 发改法规规〔2018〕843号《必须招标的基础设施和公用事业项目范围规定》第2条
  https://zfxxgk.ndrc.gov.cn/upload/images/202210/202210910421726.pdf
* 发改办法规〔2020〕770号 一(一)至(五) https://www.gov.cn/zhengce/zhengceku/2020-11/03/content_5556882.htm
* 国办发〔2025〕34号（2026-01-01 起）一、二、三 https://www.mof.gov.cn/zhengwuxinxi/caizhengxinwen/202509/t20250930_3973725.htm

金额一律以元计。"以上"含本数（与民法典第1259条同一读法）。事实认定与"合理""适宜合并""主导地位"
等判断是外部布尔输入。 -/
namespace RuleGauge.Extern.Route

/-! ## 一、101号第7条 + 50号：13种公告格式与各自的必备项 -/

/-- 50号附件目录的13种格式。`nonTender` = 竞争性谈判（竞争性磋商、询价）公告；
`acceptance` = 公共服务项目验收结果公告。 -/
@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Form where
  | intent | prequal | tender | nonTender | result | correction | termination | contract
  | acceptance | soleSource | complaintResult | inspectionResult | centerAssessment
  deriving DecidableEq, Repr

@[legal_model] def allForms : List Form :=
  [.intent, .prequal, .tender, .nonTender, .result, .correction, .termination, .contract,
   .acceptance, .soleSource, .complaintResult, .inspectionResult, .centerAssessment]

theorem allForms_complete (f : Form) : f ∈ allForms := by cases f <;> simp [allForms]

theorem thirteen_forms : allForms.length = 13 := rfl

/-- 格式里的栏目。同一栏目在不同格式里用同一名字；"其他补充事宜"是自由栏，不计。
`qualification` = 资格要求三项（政府采购法第22条、政策要求、特定资格）；`docAccess` = 获取（领取）
文件的时间、地点、方式；`submission` = 提交截止时间（及地点）；`opening` = 开标（开启）时间地点；
`contractInfo` = 合同主要信息一栏；`caseParties` = 投诉、监督检查的相关当事人。 -/
@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Item where
  | unitName | expectedMonth | projectNo | projectName | method | budget | ceiling | requirement
  | performancePeriod | consortium | qualification | docAccess | docPrice | submission | opening
  | prequalDocs | prequalStandard | inviteCount | prequalDate | noticePeriod
  | buyerInfo | agentInfo | projectContact
  | supplier | awardAmount | mainSubject | experts | agencyFee
  | procurementDocs | recommendedList | smeDeclaration | welfareDeclaration | povertyProof
  | firstNoticeDate | correction | terminationReason
  | contractNo | contractName | parties | contractInfo | signDate | publishDate | contractText
  | acceptanceDate | acceptancePanel | acceptanceOpinion
  | soleReason | proposedSupplier | publicityPeriod | financeContact | expertOpinion
  | caseParties | facts | basisAndResult | authority | issueDate
  | assessor | assessee | assessContent | assessMethod | achievements | assessResult
  deriving DecidableEq, Repr

/-- 每种格式不附条件的栏目（50号附件逐格式照录）。 -/
@[legal_model] def base : Form → List Item
  | .intent => [.unitName, .projectName, .requirement, .budget, .expectedMonth]
  | .prequal => [.projectName, .method, .budget, .requirement, .performancePeriod, .consortium,
      .qualification, .docAccess, .prequalDocs, .prequalStandard, .inviteCount, .submission,
      .prequalDate, .noticePeriod, .buyerInfo, .projectContact]
  | .tender => [.projectName, .budget, .requirement, .performancePeriod, .consortium,
      .qualification, .docAccess, .docPrice, .submission, .opening, .noticePeriod,
      .buyerInfo, .projectContact]
  | .nonTender => [.projectName, .method, .budget, .requirement, .performancePeriod,
      .consortium, .qualification, .docAccess, .docPrice, .submission, .noticePeriod,
      .buyerInfo, .projectContact]
  | .result => [.projectName, .supplier, .awardAmount, .mainSubject, .experts, .noticePeriod,
      .buyerInfo, .projectContact]
  | .correction => [.projectName, .firstNoticeDate, .correction, .buyerInfo, .projectContact]
  | .termination => [.projectName, .terminationReason, .buyerInfo, .projectContact]
  | .contract => [.contractNo, .contractName, .projectName, .parties, .contractInfo, .method,
      .signDate, .publishDate, .contractText]
  | .acceptance => [.contractNo, .contractName, .projectName, .parties, .contractInfo,
      .acceptanceDate, .acceptancePanel, .acceptanceOpinion]
  | .soleSource => [.buyerInfo, .projectName, .requirement, .budget, .soleReason,
      .proposedSupplier, .publicityPeriod, .financeContact, .expertOpinion]
  | .complaintResult | .inspectionResult =>
      [.projectName, .caseParties, .facts, .basisAndResult, .authority, .issueDate]
  | .centerAssessment => [.assessor, .assessee, .assessContent, .assessMethod, .achievements,
      .assessResult, .issueDate]

/-- 触发附条件栏目的事实（外部输入）。`numbered`：项目有编号（"如有"）；`ceiling`：设最高限价；
`agent`：委托了代理机构；`consultation`：非招标公告用的是竞争性磋商（"开启"栏"竞争性磋商方式必须填写"）；
`docsPublished`：采购文件此前已公告；`recommended`：书面推荐产生供应商；`smeWinner` 等：中标、成交
供应商身份；`winnerChanged`：更正公告更正了中标、成交供应商。 -/
@[legal_model] structure Facts where
  numbered : Bool := false
  ceiling : Bool := false
  agent : Bool := false
  consultation : Bool := false
  docsPublished : Bool := false
  recommended : Bool := false
  smeWinner : Bool := false
  welfareWinner : Bool := false
  povertyProperty : Bool := false
  winnerChanged : Bool := false
  deriving DecidableEq, Repr

@[legal_model] def opt (b : Bool) (xs : List Item) : List Item := if b then xs else []

/-- 结果公告附件3–5、更正公告附件1–3：按中标、成交供应商身份附的证明。 -/
@[legal_model] def winnerPapers (x : Facts) : List Item :=
  opt x.smeWinner [.smeDeclaration] ++ opt x.welfareWinner [.welfareDeclaration] ++
    opt x.povertyProperty [.povertyProof]

/-- 有"采购人信息/采购代理机构信息（如有）/项目联系方式"联系块的格式。 -/
@[legal_model] def contactForm : Form → Bool
  | .prequal | .tender | .nonTender | .result | .correction | .termination => true
  | _ => false

/-- 有"项目编号（……如有）"栏的格式。 -/
@[legal_model] def numberedForm : Form → Bool
  | .intent | .soleSource | .centerAssessment => false
  | _ => true

/-- 附条件栏目。代理服务收费栏只在有代理机构时计（无代理机构时无可填）。 -/
@[legal_model] def extra (f : Form) (x : Facts) : List Item :=
  opt (numberedForm f && x.numbered) [.projectNo] ++
  opt ((contactForm f || f == .soleSource) && x.agent) [.agentInfo] ++
  (match f with
   | .prequal | .tender => opt x.ceiling [.ceiling]
   | .nonTender => opt x.ceiling [.ceiling] ++ opt x.consultation [.opening]
   | .result => opt x.agent [.agencyFee] ++ opt (!x.docsPublished) [.procurementDocs] ++
       opt x.recommended [.recommendedList] ++ winnerPapers x
   | .correction => opt x.winnerChanged (.supplier :: winnerPapers x)
   | _ => [])

@[legal_model] def required (f : Form) (x : Facts) : List Item := base f ++ extra f x

/-- 101号第7条"按照财政部规定的格式编制"在50号下的判定：必备栏目一个不缺。多出的栏目不禁止。 -/
@[legal_model] def complete (f : Form) (x : Facts) (items : List Item) : Bool :=
  (required f x).all (items.contains ·)

theorem complete_iff (f : Form) (x : Facts) (items : List Item) :
    complete f x items = true ↔ ∀ i ∈ required f x, i ∈ items := by
  simp [complete]

/-- 缺任何一个必备栏目即不合格（反向检验的一般形式）。 -/
theorem missing_fails (f : Form) (x : Facts) (items : List Item) (i : Item)
    (hr : i ∈ required f x) (hm : i ∉ items) : complete f x items = false := by
  cases h : complete f x items
  · rfl
  · exact absurd ((complete_iff f x items).mp h i hr) hm

/-- 附条件栏目只会增加要求：满足了某组事实下的格式，必然满足不附条件的那部分。 -/
theorem base_needed (f : Form) (x : Facts) (items : List Item) (h : complete f x items = true)
    (i : Item) (hi : i ∈ base f) : i ∈ items :=
  (complete_iff f x items).mp h i (by simp [required, hi])

theorem mem_opt (i : Item) (b : Bool) (xs : List Item) : i ∈ opt b xs ↔ b = true ∧ i ∈ xs := by
  cases b <;> simp [opt]

/-- 联系块：代理机构信息栏必填当且仅当委托了代理机构。 -/
theorem agent_iff (f : Form) (hf : contactForm f = true) (x : Facts) :
    Item.agentInfo ∈ required f x ↔ x.agent = true := by
  cases f <;> simp [contactForm] at hf <;>
    simp [required, base, extra, mem_opt, winnerPapers, contactForm, numberedForm]

/-- 招标公告总有开标栏；非招标公告只有磋商要填"开启"。 -/
theorem opening_rule (x : Facts) :
    Item.opening ∈ required .tender x ∧
    (Item.opening ∈ required .nonTender x ↔ x.consultation = true) := by
  simp [required, base, extra, mem_opt]

/-- 结果公告附采购文件，"已公告的可不重复公告"（与135号二(四)5一致）。 -/
theorem docs_once (x : Facts) :
    Item.procurementDocs ∈ required .result x ↔ x.docsPublished = false := by
  simp [required, base, extra, mem_opt, winnerPapers]

/-! ### 与已有发布规则的衔接 -/

/-- 50号招标公告栏目 → 87号令第13条八项（`Tender.publicNotice` 用的编号）。一项内有几个要素的，
要素齐才计该项：(一) 采购人（及委托的代理机构）；(二) 名称、预算金额（设最高限价的连同限价）；
(五) 获取文件的时间地点方式及售价；(七) 投标截止与开标。 -/
@[legal_model] def art13Fields (x : Facts) (items : List Item) : List Nat :=
  (if items.contains .buyerInfo && (!x.agent || items.contains .agentInfo) then [1] else []) ++
  (if items.contains .projectName && items.contains .budget &&
      (!x.ceiling || items.contains .ceiling) then [2] else []) ++
  (if items.contains .requirement then [3] else []) ++
  (if items.contains .qualification then [4] else []) ++
  (if items.contains .docAccess && items.contains .docPrice then [5] else []) ++
  (if items.contains .noticePeriod then [6] else []) ++
  (if items.contains .submission && items.contains .opening then [7] else []) ++
  (if items.contains .projectContact then [8] else [])

/-- 衔接：按50号格式填齐的招标公告，必然含87号令第13条全部八项。 -/
theorem tender_format_meets_art13 (x : Facts) (items : List Item)
    (h : complete .tender x items = true) :
    Tender.hasFields (Tender.fieldsThrough 8) (art13Fields x items) = true := by
  have c := (complete_iff _ _ _).mp h
  have m : ∀ i, i ∈ required .tender x → items.contains i = true := fun i hi => by
    simpa using c i hi
  have b1 := m .buyerInfo (by simp [required, base])
  have b2 := m .projectName (by simp [required, base])
  have b3 := m .budget (by simp [required, base])
  have b4 := m .requirement (by simp [required, base])
  have b5 := m .qualification (by simp [required, base])
  have b6 := m .docAccess (by simp [required, base])
  have b7 := m .docPrice (by simp [required, base])
  have b8 := m .noticePeriod (by simp [required, base])
  have b9 := m .submission (by simp [required, base])
  have b10 := m .opening (by simp [required, base])
  have b11 := m .projectContact (by simp [required, base])
  have ag : (!x.agent || items.contains .agentInfo) = true := by
    cases hx : x.agent
    · rfl
    · simpa using c .agentInfo (by simp [required, extra, opt, contactForm, hx])
  have ce : (!x.ceiling || items.contains .ceiling) = true := by
    cases hx : x.ceiling
    · rfl
    · simpa using c .ceiling (by simp [required, extra, opt, hx])
  simp only [art13Fields, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, ag, ce,
    Bool.and_true, ite_true]
  decide

/-- 反向检验：缺"售价"栏的招标公告，既不满足50号格式，也缺87号令第13条第(五)项。 -/
theorem no_price_fails :
    let items : List Item := [.projectName, .budget, .requirement, .performancePeriod,
      .consortium, .qualification, .docAccess, .submission, .opening, .noticePeriod,
      .buyerInfo, .projectContact]
    complete .tender {} items = false ∧
    Tender.hasFields (Tender.fieldsThrough 8) (art13Fields {} items) = false := by decide

/-- 衔接：资格预审公告格式含条例第21条要求的五项（采购人、项目名称、采购需求、资格要求、
提交申请文件的时间地点）。 -/
theorem prequal_format_meets_gpr21 (x : Facts) (items : List Item)
    (h : complete .prequal x items = true) :
    Item.buyerInfo ∈ items ∧ Item.projectName ∈ items ∧ Item.requirement ∈ items ∧
      Item.qualification ∈ items ∧ Item.submission ∈ items := by
  have b := base_needed .prequal x items h
  exact ⟨b _ (by simp [base]), b _ (by simp [base]), b _ (by simp [base]),
    b _ (by simp [base]), b _ (by simp [base])⟩

/-- 各格式写明的公告期限（工作日）；单一来源是下限（"不得少于5个工作日"）；`none`：格式未写。
与135号二(四)1、2、4、8的数值相同。 -/
@[legal_model] def statedPeriod : Form → Option Nat
  | .prequal | .tender | .soleSource => some 5
  | .nonTender => some 3
  | .result => some 1
  | _ => none

/-- 衔接：格式写的期限与已有模型一致——招标公告期限与87号令第13、16条（`noticeTermsOK`
只认5个工作日），结果公告与87号令第69条（`tenderNotice69` 只认1个工作日），单一来源公示下限与
条例第38条（`gpr38OK`）。 -/
theorem periods_agree (f m l : Nat) :
    (Deepen.Tender.noticeTermsOK ((statedPeriod .tender).getD 0) f m l = true ↔ f ≤ m + l) ∧
    (statedPeriod .result).getD 0 = 1 ∧
    Deepen.Contract.gpr38OK 1 1 true
      (some ⟨true, true, true, .provincial, (statedPeriod .soleSource).getD 0⟩) = true := by
  refine ⟨?_, rfl, by decide⟩
  simp [statedPeriod, Deepen.Tender.noticeTermsOK, Formal.Tender.salePriceOK]

/-- 反向检验：公示4个工作日，低于格式下限，也被条例第38条判不合格。 -/
theorem sole_four_days_fails :
    4 < (statedPeriod .soleSource).getD 0 ∧
    Deepen.Contract.gpr38OK 1 1 true (some ⟨true, true, true, .provincial, 4⟩) = false := by
  decide

/-- 101号第3条列名的信息 → 50号格式。"等"字外的（`other`）没有对应格式。 -/
@[legal_model] def formFor : Deepen.Basics.Info → Option Form
  | .tenderNotice => some .tender
  | .prequalNotice => some .prequal
  | .soleSourceNotice => some .soleSource
  | .resultNotice => some .result
  | .contractNotice => some .contract
  | .complaintResult => some .complaintResult
  | .inspectionResult => some .inspectionResult
  | .centerAssessment => some .centerAssessment
  | .other => none

/-- 格式所属的信息类别（第3条：项目信息 / 监管信息）。 -/
@[legal_model] def Form.kind : Form → Publication.Kind
  | .complaintResult | .inspectionResult | .centerAssessment => .oversight
  | _ => .project

/-- 衔接：第3条列名的八种信息都有格式，且格式的类别与第3条的分类一致。 -/
theorem named_info_has_form (i : Deepen.Basics.Info) (k : Publication.Kind)
    (h : i.category = some k) : ∃ f, formFor i = some f ∧ f.kind = k := by
  cases i <;> simp [Deepen.Basics.Info.category] at h <;> subst h <;> simp [formFor, Form.kind]

/-- 50号另有五种格式（意向、非招标公告、更正、终止、验收结果）不对应第3条列名的任何信息，
只能经第3条的"等"进入；格式把它们都写成项目信息。 -/
theorem forms_beyond_art3 (i : Deepen.Basics.Info) (f : Form) (h : formFor i = some f) :
    f ≠ .intent ∧ f ≠ .nonTender ∧ f ≠ .correction ∧ f ≠ .termination ∧ f ≠ .acceptance := by
  cases i <;> simp [formFor] at h <;> subst h <;> decide

theorem extra_forms_project :
    [Form.intent, .nonTender, .correction, .termination, .acceptance].all
      (·.kind == .project) = true := by decide

/-- 50号："自2020年7月1日起按照本格式规范编制发布"。 -/
@[legal_model] def formatInForce (d : Nat) : Bool := 20200701 ≤ d

/-- 101号第7条的格式判定。2020-07-01 前财政部规定的格式原文未取得：`none`。 -/
@[legal_model] def formatOK (d : Nat) (f : Form) (x : Facts) (items : List Item) : Option Bool :=
  if formatInForce d then some (complete f x items) else none

/-- 空档：2020-03-01 至 06-30，101号令已施行（第7条要求按财政部格式），50号格式尚未执行。 -/
theorem format_gap_window (d : Nat) (h1 : 20200301 ≤ d) (h2 : d < 20200701)
    (f : Form) (x : Facts) (items : List Item) :
    Publication.regular d false = true ∧ formatOK d f x items = none := by
  constructor
  · simp [Publication.regular]; omega
  · simp [formatOK, formatInForce]; omega

/-- 101号第7条接到 `Publication.prepared` 的 format 参数：格式缺栏即编制不合格。 -/
theorem missing_item_unprepared (d : Nat) (f : Form) (x : Facts) (items : List Item)
    (hd : formatInForce d = true) (i : Item) (hr : i ∈ required f x) (hm : i ∉ items)
    (a b c e g : Bool) :
    (formatOK d f x items).map (fun ok => Publication.prepared ok a b c e g) = some false := by
  simp [formatOK, hd, missing_fails f x items i hr hm, Publication.prepared]

/-- 证明材料 → 结果公告附件栏。50号（2020）只列中小企业、残疾人福利性单位两种声明函；
本国产品《声明函》（34号，2026）与监狱企业证明没有栏目。 -/
@[legal_model] def paperItem : Formal.Policy.Paper → Option Item
  | .smeDeclaration => some .smeDeclaration
  | .welfareDeclaration => some .welfareDeclaration
  | .domesticDeclaration | .prisonCertificate => none

/-- 空档：34号第四部分(二)要求本国产品《声明函》"随中标、成交结果同时公告"，50号结果公告格式
没有对应附件栏；中小企业、残疾人福利性单位两种声明函则两边一致。 -/
theorem domestic_declaration_gap :
    Formal.Policy.pubTime .domesticDeclaration false = .withResult ∧
    paperItem .domesticDeclaration = none ∧
    Formal.Policy.pubTime .smeDeclaration false = .withResult ∧
    Item.smeDeclaration ∈ required .result { smeWinner := true } ∧
    Formal.Policy.pubTime .welfareDeclaration false = .withResult ∧
    Item.welfareDeclaration ∈ required .result { welfareWinner := true } := by
  decide

/-! ## 二、条例第8条第2款：国务院财政部门规定的标准（135号：500万元） -/

/-- 135号二(三)："预算金额在500万元以上的地方采购项目信息，中国政府采购网各地方分网应当通过
数据接口同时推送至中央主网发布"。这是现行可查的、财政部为第8条第2款定的数额（元）。 -/
@[legal_model] def nationalStandard : Nat := 5000000

/-- 第8条两层媒体，数额取135号。 -/
@[legal_model] def mediumDue8 (budget : Nat) (secret : Bool) : RuleGauge.Route.Medium :=
  RuleGauge.Route.mediumDue budget nationalStandard secret

theorem standard_boundary :
    mediumDue8 5000000 false = .national ∧
    mediumDue8 4999999 false = .provinceOrHigher ∧
    mediumDue8 9000000 true = .exempt := by decide

/-- 中央预算单位按101号第8条在中国政府采购网发布，第8条第2款自动满足，与数额无关。 -/
theorem central_meets_gpr8 (x : Publication.Copies) (h : Publication.properChannel .central x = true)
    (b t : Nat) (p : Bool) :
    RuleGauge.Route.published b t false true p x.national.isSome = true := by
  simp [Publication.properChannel] at h
  simp [RuleGauge.Route.published, h]
  split <;> simp

/-- 地方项目达到500万元：省级分网之外还须有中央主网一份。135号二（三）：财政部指定的媒体"包括中国政府
采购网"，地方分网是省级财政部门指定的本地区媒体，所以分网不算国务院财政部门指定的媒体。 -/
theorem local_needs_push (x : Publication.Copies) (b : Nat) (h : nationalStandard ≤ b) :
    Deepen.Basics.localPublished false x b nationalStandard = true ↔
      x.regional.isSome = true ∧ x.national.isSome = true :=
  Deepen.Basics.local_large_needs_both x b nationalStandard h

@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Poster where | buyer | subsite
  deriving DecidableEq, Repr

/-- 谁把信息放上国务院财政部门指定媒体（中央主网）：中央单位是发布主体自己（101号第8条）；
地方项目达到500万元的是地方分网推送（135号二(三)）；不到500万元无此义务。 -/
@[legal_model] def nationalPoster (o : Publication.Owner) (budget : Nat) : Option Poster :=
  match o with
  | .central => some .buyer
  | .local => if nationalStandard ≤ budget then some .subsite else none

/-- 主体分工：地方采购人只在本省分网发布，101号第8条已履行，但500万元以上项目要等分网推送后
条例第8条第2款才满足——缺口归分网，不归采购人。 -/
theorem local_buyer_done_subsite_owes (s : Publication.Stamp) (b : Nat) (h : nationalStandard ≤ b) :
    Publication.properChannel .local ⟨none, some s, []⟩ = true ∧
    Deepen.Basics.localPublished false ⟨none, some s, []⟩ b nationalStandard = false ∧
    nationalPoster .local b = some .subsite := by
  refine ⟨rfl, ?_, by simp [nationalPoster, h]⟩
  simp [Deepen.Basics.localPublished, Publication.properChannel, RuleGauge.Route.published,
    RuleGauge.Route.mediumDue, h]

theorem below_standard_no_poster (b : Nat) (h : b < nationalStandard) :
    nationalPoster .local b = none := by
  simp [nationalPoster]; omega

/-- 国办发〔2019〕55号三：中央预算单位分散采购限额标准（元）。 -/
@[legal_model] def centralLimit : RuleGauge.Route.Subject → Nat
  | .goods | .services => 1000000
  | .works => 1200000

/-- 55号四：货物、服务公开招标数额标准200万元；工程及与工程建设有关的货物、服务"按照国务院
有关规定执行"，55号本身不给数：`none`。 -/
@[legal_model] def centralTenderThreshold : RuleGauge.Route.Subject → Option Nat
  | .goods | .services => some 2000000
  | .works => none

/-- 55号自2020-01-01实施；之前的2017—2018年版未取。 -/
@[legal_model] def centralCatalogueInForce (d : Nat) : Bool := 20200101 ≤ d

/-- 中央货物、服务三档依次递增：限额100万 < 公开招标200万 < 中央主网500万。 -/
theorem central_tiers (s : RuleGauge.Route.Subject) (hs : s ≠ .works) :
    ∃ t, centralTenderThreshold s = some t ∧ centralLimit s < t ∧ t < nationalStandard := by
  cases s <;> simp_all [centralTenderThreshold, centralLimit, nationalStandard]

/-- 中央单位目录外项目不到限额不属政府采购，条例第8条无从适用（接 `Scope.covered`）。 -/
theorem below_central_limit_uncovered (sc : RuleGauge.Route.Scope) (k : RuleGauge.Route.Subject)
    (hc : sc.catalogue = .outside) (hl : sc.limit = centralLimit k)
    (hb : sc.funding.amount < centralLimit k) : sc.covered = false := by
  cases h : sc.covered
  · rfl
  · have := (RuleGauge.Route.coverage_iff sc).mp h
    rcases this.2.2.2.2.1 with e | e
    · exact absurd hc e
    · omega

/-! ## 三、条例第25条："依法不进行招标"的工程 -/

/-- 16号令第5条第1款(三)"勘察、设计、监理等服务"；770号一(三)：未明确列举的服务不得强制招标。 -/
@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Svc where | survey | design | supervision | unlisted
  deriving DecidableEq, Repr

/-- 16号令第5条第1款的单项采购类别。 -/
@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Lot where
  | construction | equipment | service (k : Svc)
  deriving DecidableEq, Repr

/-- 16号令第5条第1款：施工400万元、重要设备材料200万元、勘察设计监理等服务100万元（以上）。
未列举的服务 `none`：16号令不强制。 -/
@[legal_model] def lotThreshold : Lot → Option Nat
  | .construction => some 4000000
  | .equipment => some 2000000
  | .service .unlisted => none
  | .service _ => some 1000000

@[legal_model] def lotMust (l : Lot) (estimate : Nat) : Bool :=
  match lotThreshold l with
  | some t => decide (t ≤ estimate)
  | none => false

/-- 16号令第5条第2款 + 770号一(四)：同一项目中可以合并进行的同类采购，合同估算价合计达标即须
招标。哪些单项"可以合并进行"（行业惯例、科学性经济性可操作性）是外部判断，`combinable` 为其估算价。 -/
@[legal_model] def classMust (l : Lot) (combinable : List Nat) : Bool :=
  match lotThreshold l with
  | some t => decide (t ≤ combinable.sum)
  | none => false

/-- 项目范围（招标投标法第3条第1款，16号令第2–4条，843号文第2条）。
`budgetFunds`：预算资金（770号一(一)：一般公共、政府性基金、国有资本经营、社会保险基金预算资金）；
`stateFunds`：项目资金来源中全部国有资金之和（770号一(一)）；`stateLed`：国有资金不足一半时，是否
仍以表决权或实际支配"占主导地位"（判断）；`foreignLoan`：第3条；`infrastructure`：属843号文第2条
所列五类之一（事实认定；列举外不得强制，770号一(三)）。 -/
@[legal_model] structure Project where
  budgetFunds : Nat
  stateFunds : Nat
  investment : Nat
  stateLed : Bool := false
  foreignLoan : Bool := false
  infrastructure : Bool := false
  deriving DecidableEq, Repr

/-- 16号令第2条(一)：预算资金200万元以上，且占投资额10%以上。 -/
@[legal_model] def Project.budgetGround (p : Project) : Bool :=
  decide (2000000 ≤ p.budgetFunds) && decide (p.investment ≤ 10 * p.budgetFunds)

/-- 16号令第2条(二) + 770号一(一)：国有资金占50%以上即控股；不足的看 `stateLed`。 -/
@[legal_model] def Project.stateGround (p : Project) : Bool :=
  decide (0 < p.stateFunds) && (decide (p.investment ≤ 2 * p.stateFunds) || p.stateLed)

@[legal_model] def Project.inScope (p : Project) : Bool :=
  p.budgetGround || p.stateGround || p.foreignLoan || p.infrastructure

/-- 招标投标法实施条例第9条第1款(一)至(五)。 -/
@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Reg9 where | patent | selfSupply | concessionaire | originalWinner | otherState
  deriving DecidableEq, Repr

/-- 可以不招标：招标投标法第66条（国家安全、国家秘密、抢险救灾、以工代赈需用农民工等不适宜招标，
判断）或条例第9条任一情形（事实认定；弄虚作假属规避招标，见条例第9条第2款）。 -/
@[legal_model] structure Exemption where
  art66 : Bool := false
  reg9 : List Reg9 := []
  deriving DecidableEq, Repr

@[legal_model] def Exemption.any (x : Exemption) : Bool := x.art66 || !x.reg9.isEmpty

/-- 依法必须招标：项目在范围内、单项或可合并同类合计达标、无免招情形。 -/
@[legal_model] def mustTender (p : Project) (l : Lot) (estimate : Nat) (combinable : List Nat)
    (x : Exemption) : Bool :=
  p.inScope && (lotMust l estimate || classMust l combinable) && !x.any

/-- 16号令自2018-06-01施行；此前的国家计委3号令时段见 `mustTender3At`。 -/
@[legal_model] def mustTenderAt (d : Nat) (p : Project) (l : Lot) (e : Nat) (c : List Nat) (x : Exemption) :
    Option Bool :=
  if 20180601 ≤ d then some (mustTender p l e c x) else none

/-- 770号一(五)：总承包发包，施工、货物、服务任一部分估算价达到相应标准，整个总承包须招标。 -/
@[legal_model] structure EPC where
  construction : Nat
  goods : Nat
  services : Nat
  deriving DecidableEq, Repr

@[legal_model] def EPC.must (e : EPC) : Bool :=
  lotMust .construction e.construction || lotMust .equipment e.goods ||
    lotMust (.service .survey) e.services

theorem threshold_boundaries :
    lotMust .construction 4000000 = true ∧ lotMust .construction 3999999 = false ∧
    lotMust .equipment 2000000 = true ∧ lotMust .equipment 1999999 = false ∧
    lotMust (.service .design) 1000000 = true ∧ lotMust (.service .supervision) 999999 = false ∧
    ∀ e, lotMust (.service .unlisted) e = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ => rfl⟩

/-- 拆分规避不了：两份可合并的同类单项，合计达标即须招标，与一份合同同样处理。 -/
theorem split_no_escape (l : Lot) (a b : Nat) : classMust l [a, b] = lotMust l (a + b) := by
  cases l with
  | construction => simp [classMust, lotMust, lotThreshold] <;> rfl
  | equipment => simp [classMust, lotMust, lotThreshold] <;> rfl
  | service k => cases k <;> simp [classMust, lotMust, lotThreshold] <;> rfl

@[legal_auxiliary "列表、计数或整数比较的推导，命题本身不作个案判断。"]
theorem sum_append' (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons a t ih => simp [ih]; omega

/-- 可合并的单项越多越容易达标（单调）。 -/
theorem class_mono (l : Lot) (xs ys : List Nat) (h : classMust l xs = true) :
    classMust l (xs ++ ys) = true := by
  unfold classMust at *
  split at h <;> simp_all
  omega

/-- 总承包：任一部分达标即须招标；各部分不跨类相加（施工399.9999万、货物199.9999万、服务99.9999万，
合计远超400万，仍不须招标）。 -/
theorem epc_parts_not_summed :
    EPC.must ⟨3999999, 1999999, 999999⟩ = false ∧
    EPC.must ⟨0, 2000000, 0⟩ = true ∧ EPC.must ⟨4000000, 0, 0⟩ = true := by decide

/-- 第2条(一)两道门槛：预算资金199.9999万元，或不到投资额10%，都不进范围。 -/
theorem budget_gates :
    (Project.budgetGround ⟨1999999, 0, 1999999, false, false, false⟩) = false ∧
    (Project.budgetGround ⟨2000000, 0, 20000000, false, false, false⟩) = true ∧
    (Project.budgetGround ⟨2000000, 0, 20000001, false, false, false⟩) = false := by decide

/-- 国有资金正好一半即控股（"百分之五十以上"含本数）；不足一半须另有主导地位。 -/
theorem state_half :
    (Project.stateGround ⟨0, 50, 100, false, false, false⟩) = true ∧
    (Project.stateGround ⟨0, 49, 100, false, false, false⟩) = false ∧
    (Project.stateGround ⟨0, 49, 100, true, false, false⟩) = true := by decide

/-- 不在范围内的项目，合同再大也不是依法必须招标。 -/
theorem out_of_scope_free (p : Project) (h : p.inScope = false) (l : Lot) (e : Nat)
    (c : List Nat) (x : Exemption) : mustTender p l e c x = false := by
  simp [mustTender, h]

theorem exemption_frees (p : Project) (l : Lot) (e : Nat) (c : List Nat) (x : Exemption)
    (h : x.any = true) : mustTender p l e c x = false := by
  simp [mustTender, h]

/-- 衔接条例第25条的方式清单（`Route.worksAllowed`）：不须招标的工程，谈判、单一来源都在清单内；须招标的
只能招标。清单之外，谈判还要核财政部令第74号第27条第1款的情形（`Route.worksRoute`）。 -/
theorem gpr25_route (p : Project) (l : Lot) (e : Nat) (c : List Nat) (x : Exemption) :
    (mustTender p l e c x = false →
      RuleGauge.Route.worksAllowed (mustTender p l e c x) .negotiation = true ∧
      RuleGauge.Route.worksAllowed (mustTender p l e c x) .sole = true) ∧
    (mustTender p l e c x = true →
      RuleGauge.Route.worksAllowed (mustTender p l e c x) .negotiation = false) := by
  constructor <;> intro h <;> simp [h, RuleGauge.Route.worksAllowed]

/-- 中央单位工程的一段：估算价在 120万（55号限额）至 400万（16号令）之间、无可合并的同类采购，
属政府采购却不必招标；条例第25条只给谈判或单一来源。政府采购法第30、31条的情形只写给货物、服务，
但谈判的情形由财政部令第74号第27条第1款补上（不限货物、服务），这一段工程用谈判须有该款情形之一；
单一来源对工程仍无成文情形（`Route.works_sole_readings`）。
（修正：旧注释称这一段工程"在三部核心规范内没有可核的法定情形"，漏看了项目在别处已用的74号令。） -/
theorem central_works_band (p : Project) (e : Nat) (x : Exemption)
    (_lo : centralLimit .works ≤ e) (hi : e < 4000000) :
    mustTender p .construction e [] x = false ∧
    (∀ (d : Nat) (g : RuleGauge.Route.Grounds), RuleGauge.Route.gprStart ≤ d →
      (RuleGauge.Route.worksRoute d (mustTender p .construction e [] x) g .negotiation = some true ↔
        g.negotiation = true)) ∧
    RuleGauge.Route.Method.coreDomain .negotiation .works = false ∧
    RuleGauge.Route.Method.coreDomain .sole .works = false := by
  have h1 : lotMust .construction e = false := by
    simp [lotMust, lotThreshold]; omega
  have h2 : classMust .construction [] = false := by decide
  have hm : mustTender p .construction e [] x = false := by simp [mustTender, h1, h2]
  refine ⟨hm, fun d g hd => ?_, rfl, rfl⟩
  rw [hm]
  exact RuleGauge.Route.works_negotiation_iff d hd g .pending

/-- 反向检验：同一中央工程的施工合同达到400万元、项目在范围内、无免招情形，谈判即不可用。 -/
theorem central_works_tender (p : Project) (hp : p.inScope = true) :
    mustTender p .construction 4000000 [] {} = true ∧
    RuleGauge.Route.worksAllowed (mustTender p .construction 4000000 [] {}) .negotiation = false := by
  have : mustTender p .construction 4000000 [] {} = true := by
    simp [mustTender, hp, lotMust, lotThreshold, Exemption.any]
  exact ⟨this, by simp [this, RuleGauge.Route.worksAllowed]⟩

theorem before_16_none (d : Nat) (h : d < 20180601) (p : Project) (l : Lot) (e : Nat)
    (c : List Nat) (x : Exemption) : mustTenderAt d p l e c x = none := by
  simp [mustTenderAt]; omega

/-! ### 16号令之前：国家计委令第3号（2000-05-01 至 2018-05-31）

《工程建设项目招标范围和规模标准规定》https://www.gov.cn/gongbao/content/2000/content_60519.htm ；
国函〔2018〕56号 https://www.gov.cn/zhengce/zhengceku/2018-03/21/content_5276157.htm ：16号令施行之日
3号令同时废止。条例（2015-03-01 起）第25条在 2015-03-01 至 2018-05-31 间按3号令判断。 -/

/-- 3号令第7条(一)至(三)：施工200万元、重要设备材料100万元、勘察设计监理等服务50万元（以上）。 -/
@[legal_model] def lotThreshold3 : Lot → Option Nat
  | .construction => some 2000000
  | .equipment => some 1000000
  | .service .unlisted => none
  | .service _ => some 500000

/-- 3号令的项目范围。第4条(一)"使用各级财政预算资金的项目"不设数额与比例；其余各项（第2、3条
十二类基础设施公用事业、第4条(二)(三)、第5、6条）作外部认定 `otherGround`。 -/
@[legal_model] structure Project3 where
  budgetFunds : Nat
  totalInvestment : Nat
  otherGround : Bool := false
  deriving DecidableEq, Repr

@[legal_model] def Project3.inScope (p : Project3) : Bool := decide (0 < p.budgetFunds) || p.otherGround

/-- 3号令第7条：单项达标，或(四)单项低于标准但项目总投资3000万元以上。第10条：省级政府可扩大
范围（`provincialExtra`，外部输入），不得缩小。 -/
@[legal_model] def mustTender3 (p : Project3) (l : Lot) (estimate : Nat) (x : Exemption) (provincialExtra : Bool) :
    Bool :=
  ((p.inScope && ((match lotThreshold3 l with
      | some t => decide (t ≤ estimate)
      | none => false) || decide (30000000 ≤ p.totalInvestment))) || provincialExtra) && !x.any

@[legal_model] def mustTender3At (d : Nat) (p : Project3) (l : Lot) (e : Nat) (x : Exemption) (pe : Bool) :
    Option Bool :=
  if 20000501 ≤ d && d < 20180601 then some (mustTender3 p l e x pe) else none

/-- 16号令把三类单项标准都提高为3号令的两倍。 -/
theorem thresholds_doubled (l : Lot) (t : Nat) (h : lotThreshold3 l = some t) :
    lotThreshold l = some (2 * t) := by
  cases l with
  | construction => simp [lotThreshold3] at h; subst h; rfl
  | equipment => simp [lotThreshold3] at h; subst h; rfl
  | service k => cases k <;> simp [lotThreshold3] at h <;> subst h <;> rfl

/-- 两段时间首尾相接、不重叠：2000-05-01 起每一天恰有一个规模标准可用。 -/
theorem regimes_partition (d : Nat) (h : 20000501 ≤ d) (p : Project) (q : Project3) (l : Lot)
    (e : Nat) (c : List Nat) (x : Exemption) (pe : Bool) :
    (mustTenderAt d p l e c x).isSome = !(mustTender3At d q l e x pe).isSome := by
  by_cases hd : 20180601 ≤ d
  · have : ¬ d < 20180601 := by omega
    simp [mustTenderAt, mustTender3At, hd, this]
  · have : d < 20180601 := by omega
    simp [mustTenderAt, mustTender3At, hd, this, h]

/-- 换规之差（反向检验）：总投资3000万元、预算资金100万元的项目里一份100万元的施工合同，3号令下
须招标（总投资一项即够），16号令下不须（预算资金不足200万元，且单项不足400万元）。 -/
theorem regime_change :
    mustTender3At 20180531 ⟨1000000, 30000000, false⟩ .construction 1000000 {} false = some true ∧
    mustTenderAt 20180601 ⟨1000000, 1000000, 30000000, false, false, false⟩
      .construction 1000000 [] {} = some false := by decide

/-! ## 四、政府采购法第10条第2款：本国货物、工程、服务的界定 -/

/-- 所采购的标的。货物带项目类别、品目大类与产品事实（接 `Formal.Policy`）。 -/
@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Purchase where
  | goods (k : Formal.Policy.ProjectKind) (c : Formal.Policy.GoodsClass) (p : Formal.Policy.ProductFacts)
  | service
  | works

/-- 34号自2026-01-01施行。此前未见国务院对第10条的界定。 -/
@[legal_model] def standardInForce (d : Nat) : Bool := 20260101 ≤ d

/-- 第10条第2款"依照国务院有关规定"：现行规定只有34号，且只界定货物（第二部分：货物项目、服务
项目中的货物，九类除外）。界定得出的用 `Formal.Policy.isDomestic`；工程、服务、工程项目中的货物、
九类货物、34号施行前：`none`（国务院未界定）。 -/
@[legal_model] def nationalStatus (d : Nat) : Purchase → Option Bool
  | .goods k c p =>
    if standardInForce d && Formal.Policy.standardApplies k c == some true
    then some (Formal.Policy.isDomestic p) else none
  | .service | .works => none

/-- 第10条第1款加第2款：有三项例外之一（外部判断）则不受本国采购义务约束；否则看界定结果。 -/
@[legal_model] def art10 (d : Nat) (obtainable reasonable overseasUse specialLaw : Bool) (x : Purchase) :
    Option Bool :=
  if !RuleGauge.Route.domesticDuty obtainable reasonable overseasUse specialLaw then some true
  else nationalStatus d x

theorem exception_discharges (d : Nat) (a b c e : Bool) (x : Purchase)
    (h : a = false ∨ b = false ∨ c = true ∨ e = true) : art10 d a b c e x = some true := by
  have : RuleGauge.Route.domesticDuty a b c e = false :=
    (RuleGauge.Route.domestic_exceptions a b c e).mpr h
  simp [art10, this]

/-- 第10条直接接到34号的本国产品定义：义务存在、34号施行、货物在适用范围内时，合不合第10条就是
`isDomestic`，也就是价格扣除模块里 `toProduct` 算出的那个本国产品属性。 -/
theorem goods_follow_34 (d : Nat) (hd : standardInForce d = true)
    (k : Formal.Policy.ProjectKind) (c : Formal.Policy.GoodsClass) (p : Formal.Policy.ProductFacts)
    (hs : Formal.Policy.standardApplies k c = some true) :
    art10 d true true false false (.goods k c p) = some (Formal.Policy.isDomestic p) ∧
    (Formal.Policy.toProduct k c p).inScope = true ∧
    (Formal.Policy.toProduct k c p).domestic = Formal.Policy.isDomestic p := by
  refine ⟨?_, by simp [Formal.Policy.toProduct, hs], rfl⟩
  simp [art10, RuleGauge.Route.domesticDuty, nationalStatus, hd, hs]

/-- 国务院未界定的几种情形：义务存在时返回 none。 -/
theorem undefined_cases (d : Nat) (p : Formal.Policy.ProductFacts) (c : Formal.Policy.GoodsClass) :
    art10 d true true false false .service = none ∧
    art10 d true true false false .works = none ∧
    art10 d true true false false (.goods .works c p) = none ∧
    art10 d true true false false (.goods .goods .foodBeverageTobacco p) = none ∧
    art10 20251231 true true false false (.goods .goods .otherGoods p) = none := by
  simp [art10, RuleGauge.Route.domesticDuty, nationalStatus, standardInForce,
    Formal.Policy.standardApplies, Formal.Policy.GoodsClass.excluded]

/-- 分产品比例出台前，属性改变即"视同本国产品"（34号第一部分(二)第二段）。 -/
theorem transition_deems (d : Nat) (hd : standardInForce d = true) (p : Formal.Policy.ProductFacts)
    (h : p.required = none) :
    art10 d true true false false (.goods .goods .otherGoods p) = some p.transformed := by
  simp [art10, RuleGauge.Route.domesticDuty, nationalStatus, hd, Formal.Policy.standardApplies,
    Formal.Policy.GoodsClass.excluded, Formal.Policy.isDomestic, h]

/-- 反向检验：规定比例60%时境内组件成本59%的产品不是本国产品，无例外即不合第10条。 -/
theorem ratio_reverse :
    art10 20260101 true true false false
      (.goods .goods .otherGoods ⟨true, [⟨59, true⟩, ⟨41, false⟩], 100, some 60, none⟩) =
      some false ∧
    art10 20260101 true true false false
      (.goods .goods .otherGoods ⟨true, [⟨60, true⟩, ⟨40, false⟩], 100, some 60, none⟩) =
      some true := by decide

/-- 34号第三部分的价格扣除：扣除后的评审价（单位：报价 × 万分之）。 -/
@[legal_model] def afterDeduction (price : Nat) (r : RuleGauge.Policy.DomResult) : Option Nat :=
  (RuleGauge.Policy.domesticBp r).map (fun bp => price * (10000 - bp))

/-- 冲突：34号让本国产品与非本国产品"参与竞争"、只给20%扣除；非本国产品报价79、本国产品100时，
扣除后 79万 < 80万，非本国产品胜出。而第10条在没有例外时要求采购本国货物，该产品判不合第10条。
二者只能经第10条例外（一）"无法以合理的商业条件获取"（判断）调和。 -/
theorem preference_vs_mandate :
    let dom : Formal.Policy.ProductFacts := { transformed := true }
    let fgn : Formal.Policy.ProductFacts := { transformed := false }
    let d : RuleGauge.Policy.DomOffer :=
      { products := [Formal.Policy.toProduct .goods .otherGoods dom], declared := true }
    let f : RuleGauge.Policy.DomOffer :=
      { products := [Formal.Policy.toProduct .goods .otherGoods fgn], declared := false }
    let c := RuleGauge.Policy.competing [d, f]
    c = true ∧
    afterDeduction 100 (RuleGauge.Policy.domesticTreatment c d) = some 800000 ∧
    afterDeduction 79 (RuleGauge.Policy.domesticTreatment c f) = some 790000 ∧
    art10 20260101 true true false false (.goods .goods .otherGoods fgn) = some false ∧
    art10 20260101 true false false false (.goods .goods .otherGoods fgn) = some true := by
  decide

/-- 34号价格扣除与第10条"合理的商业条件"如何衔接。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive Reading110 where
  /-- 按34号让本国与非本国产品竞争、给本国产品20%扣除后，非本国产品仍胜出的，视为本国产品
      "无法以合理的商业条件获取"（第10条第1款(一)）。 -/
  | deductionMarksReasonable
  /-- 是否"合理的商业条件"另行判断（外部输入），与竞争结果无关（即 `art10` 原样）。 -/
  | judgeSeparately (reasonable : Bool)
  deriving DecidableEq, Repr

-- 建议口径（律师清单第110条，待律师确认）：按34号竞争、扣除20%后仍由非本国产品胜出的，即属第10条例外（一），不判违反第10条；另一读法：`r := .judgeSeparately b`
/-- 第10条接34号的竞争结果。`foreignWonCompetition`：本项目按34号第三部分评审，非本国产品在本国
    产品扣除20%后仍胜出（评审事实）。 -/
@[legal_model] def art10Competed (d : Nat) (obtainable overseasUse specialLaw foreignWonCompetition : Bool)
    (x : Purchase) (r : Reading110 := .deductionMarksReasonable) : Option Bool :=
  match r with
  | .deductionMarksReasonable => art10 d obtainable (!foreignWonCompetition) overseasUse specialLaw x
  | .judgeSeparately b => art10 d obtainable b overseasUse specialLaw x

/-- 默认口径下，经34号竞争胜出的非本国产品一律不违反第10条。 -/
theorem competed_winner_lawful (d : Nat) (a c e : Bool) (x : Purchase) :
    art10Competed d a c e true x = some true :=
  exception_discharges d a false c e x (Or.inr (Or.inl rfl))

end RuleGauge.Extern.Route

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Extern.Route

@[legal_model] def ruleMOF101007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof101" "政府采购信息发布管理办法", "2020-03-01", 7, "条文"⟩,
      "政府采购信息应当按照财政部规定的格式编制。"⟩
    methods := [.literal, .systematic]
    conclusion := "财办库〔2020〕50号13种公告格式的必备栏目与附条件栏目（项目编号、最高限价、代理机构、磋商开启、采购文件已公告、书面推荐、中标供应商身份、更正中标供应商）；与87号令第13条八项、条例第21条、第38条、87号令第69条公告期限、101号第3条信息分类衔接"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。" }
  (
    @RuleGauge.Extern.Route.allForms,
    @RuleGauge.Extern.Route.base,
    @RuleGauge.Extern.Route.opt,
    @RuleGauge.Extern.Route.winnerPapers,
    @RuleGauge.Extern.Route.contactForm,
    @RuleGauge.Extern.Route.numberedForm,
    @RuleGauge.Extern.Route.extra,
    @RuleGauge.Extern.Route.required,
    @RuleGauge.Extern.Route.complete,
    @RuleGauge.Extern.Route.art13Fields,
    @RuleGauge.Extern.Route.statedPeriod,
    @RuleGauge.Extern.Route.formFor,
    @RuleGauge.Extern.Route.Form.kind,
    @RuleGauge.Extern.Route.formatInForce,
    @RuleGauge.Extern.Route.formatOK,
    @RuleGauge.Extern.Route.paperItem)

@[legal_model] def ruleGPR008 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 8, "条文"⟩,
      "政府采购项目信息应当在省级以上人民政府财政部门指定的媒体上发布。采购项目预算金额达到国务院财政部门规定标准的，政府采购项目信息应当在国务院财政部门指定的媒体上发布。"⟩
    methods := [.literal, .systematic]
    conclusion := "省级以上或国务院财政部门指定媒体；第2款标准数额取财库〔2015〕135号500万元（地方分网推送中央主网），中央单位限额与公开招标数额取国办发〔2019〕55号"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。" }
  (
    @RuleGauge.Extern.Route.nationalStandard,
    @RuleGauge.Extern.Route.mediumDue8,
    @RuleGauge.Extern.Route.nationalPoster,
    @RuleGauge.Extern.Route.centralLimit,
    @RuleGauge.Extern.Route.centralTenderThreshold)

@[legal_model] def ruleGPL007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 7, "条文"⟩,
      "政府采购实行集中采购和分散采购相结合。集中采购的范围由省级以上人民政府公布的集中采购目录确定。属于中央预算的政府采购项目，其集中采购目录由国务院确定并公布；属于地方预算的政府采购项目，其集中采购目录由省、自治区、直辖市人民政府或者其授权的机构确定并公布。纳入集中采购目录的政府采购项目，应当实行集中采购。"⟩
    methods := [.literal, .systematic]
    conclusion := "集中与分散相结合、目录制定机关、目录内应集中采购"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。" }
  @RuleGauge.Extern.Route.centralCatalogueInForce

@[legal_model] def ruleGPR025 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 25, "条文"⟩,
      "政府采购工程依法不进行招标的，应当依照政府采购法和本条例规定的竞争性谈判或者单一来源采购方式采购。"⟩
    methods := [.literal, .systematic]
    conclusion := "依法不招标的工程只走竞争性谈判或单一来源，谈判须有财政部令第74号第27条第1款情形（74号令第3条(四)，2014-02-01施行，原文 https://www.gov.cn/zhengce/2013-12/19/content_5717210.htm ）；条例2015-03-01施行前不判；“依法必须招标”按招标投标法第3条、发改委16号令第2–5条（2018-06-01起）与843号文、770号文，此前按国家计委3号令；免招按招标投标法第66条、条例第9条"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。" }
  (
    @RuleGauge.Extern.Route.lotThreshold,
    @RuleGauge.Extern.Route.lotMust,
    @RuleGauge.Extern.Route.classMust,
    @RuleGauge.Extern.Route.Project.budgetGround,
    @RuleGauge.Extern.Route.Project.stateGround,
    @RuleGauge.Extern.Route.Project.inScope,
    @RuleGauge.Extern.Route.Exemption.any,
    @RuleGauge.Extern.Route.mustTender,
    @RuleGauge.Extern.Route.mustTenderAt,
    @RuleGauge.Extern.Route.EPC.must,
    @RuleGauge.Extern.Route.lotThreshold3,
    @RuleGauge.Extern.Route.mustTender3,
    @RuleGauge.Extern.Route.mustTender3At)

@[legal_model] def ruleGPL004 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 4, "条文"⟩,
      "政府采购工程进行招标投标的，适用招标投标法。"⟩
    methods := [.literal, .systematic]
    conclusion := "工程招标适用招标投标法；不适用当且仅当不在适用范围内"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。" }
  @RuleGauge.Extern.Route.Project3.inScope

@[legal_model] def ruleGPL010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 10, "条文"⟩,
      "政府采购应当采购本国货物、工程和服务。但有下列情形之一的除外：（一）需要采购的货物、工程或者服务在中国境内无法获取或者无法以合理的商业条件获取的；（二）为在中国境外使用而进行采购的；（三）其他法律、行政法规另有规定的。前款所称本国货物、工程和服务的界定，依照国务院有关规定执行。"⟩
    methods := [.literal, .systematic]
    conclusion := "采购本国货物工程服务及三项例外；第2款界定接国办发〔2025〕34号本国产品标准（Formal/Policy.isDomestic），只及货物"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。"
    supporting := [
      ⟨⟨⟨.pending "procurement-gb2534" "国务院办公厅关于在政府采购中实施本国产品标准及相关政策的通知", "2026-01-01", 3, "第三部分"⟩,
      "三、对本国产品的支持政策政府采购活动中既有本国产品又有非本国产品参与竞争的，依法对本国产品给予价格评审优惠，对本国产品的报价给予20%的价格扣除，用扣除后的价格参与评审。当采购项目或者采购包中含有多种产品，供应商为该采购项目或者采购包提供的符合本国产品标准的产品成本之和占该供应商提供的全部产品成本之和的比例达到80%以上时，依法对该供应商提供的全部产品给予价格评审优惠，即对该供应商提供的全部产品的总报价给予20%的价格扣除，用扣除后的价格参与评审。"⟩, .companionNorm, "混合竞争时对本国产品报价扣20%、无本国产品不扣、多产品成本80%以上对全部产品总报价扣、服务项目只扣其中本国货物部分、与小微叠加按原始报价相加"⟩] }
  (
    @RuleGauge.Extern.Route.standardInForce,
    @RuleGauge.Extern.Route.nationalStatus,
    @RuleGauge.Extern.Route.art10,
    @RuleGauge.Extern.Route.afterDeduction,
    @RuleGauge.Extern.Route.art10Competed)

end RuleGauge.Sources.Extern.Route

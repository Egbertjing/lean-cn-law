-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.Award
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.Demand
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.Settlement

/-! Composition of gates for ordinary national procurement. A stopped procedure
    cannot piggy-back on the documents, date or rates for the next run.
    Sources, by definition:
    - `reservePlanning`: 财库〔2020〕46号第6条 (assess, coordinate, reserve, list in budget).
    - `smeDocuments`: 46号第12条第1–7项.
    - `policyPerformance`: 46号第17条.
    - `falseDeclaration`: 46号第20条 (false 声明函; tender works under 招标投标法).
    - `failureToImplement`: 46号第19条 (no reservation / no price deduction).
    - `officerMisconduct`: 46号第21条.
    - `support`: 46号第8、9、10、11、22条 with 财库〔2022〕19号第二项 rates
      (`benefitRange`, no end date; only a pre-2021 date or a local rule goes to review).
    - `applyRate`: 46号第9条 (price deduction vs works price points).
    - `tenderPublication`: 实施条例第43条 (5 + 2 working days), 87号令第69条
      (award notice and notice letter issued together).
    - `contractTimeline`: 政府采购法第46、47条 (30 days to sign, 7 working days
      to file), 实施条例第50条 (2 working days to publish the contract). -/
namespace RuleGauge.Fulfil

@[legal_model] def reservePlanning (assessed coordinated allocated budgetListed : Bool) :=
  assessed && coordinated && allocated && budgetListed

@[legal_model] def smeDocuments (reserved dedicated targetsAmount jointOrSub shareQualification
    publishedRate downwardRestriction preferentialPossible preferenceTerms industry other : Bool) :=
  (if reserved then dedicated && targetsAmount else publishedRate) &&
  (!jointOrSub || shareQualification) && downwardRestriction &&
  (!preferentialPossible || preferenceTerms) && industry && other

@[legal_model] def policyPerformance (goals measures monitored used : Bool) :=
  goals && measures && monitored && used

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive FalseStatement where
  | none | procurement | worksTender
  deriving Repr, DecidableEq

@[legal_model] def falseDeclaration (filed truthful tenderWorks : Bool) : FalseStatement :=
  if !filed || truthful then .none
  else if tenderWorks then .worksTender else .procurement

@[legal_model] def failureToImplement (reserveRequired reserveMet priceRequired priceApplied : Bool) :=
  (reserveRequired && !reserveMet) || (priceRequired && !priceApplied)

@[legal_model] def officerMisconduct (offence suspectedCrime : Bool) :=
  (offence, offence && suspectedCrime)

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive SupportForm where
  | direct (supplies : List Supply)
  | jointOrSub (total qualifying : Nat) (permitted largeOrMedium smallOrMicroEligible
      agreement independent : Bool)
  deriving Repr

@[legal_model] def formEligible (s : Sector) : SupportForm → Bool
  | .direct supplies => supplies.all (fun t => decide (t.sector = s)) && eligibleBundle supplies true
  | .jointOrSub t q p l e a i => p && l && e && partnershipShare t q a i

@[legal_model] def partnership : SupportForm → Bool
  | .direct _ => false
  | .jointOrSub .. => true

@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive SupportDecision where
  | checkLocalOrDate | excluded | stopAndReissue | reservedProcedure | checkProof
  | apply (t : Treatment)
  deriving Repr, DecidableEq

@[legal_model] structure PolicyRun where
  sector : Sector
  noticeDate : Nat
  localOverride : Bool
  foreignAid : Bool
  specialQualification : Bool
  reserved : Bool
  publiclyInvited : Bool
  qualifiedSMEs : List Nat
  declared : Bool
  truthful : Bool
  extraProofDemanded : Bool
  worksScoreOnly : Bool
  form : SupportForm
  deriving Repr

/-- Run only after reservation and quota decisions. A stop applies to this
    procurement procedure, not an automatic discount inside the same run.
    Eligibility for the reserved procedure itself is a separate question. -/
@[legal_model] def support (x : PolicyRun) : SupportDecision :=
  if x.localOverride || x.noticeDate < 20210101 then .checkLocalOrDate
  else if !policyApplies x.foreignAid x.specialQualification x.noticeDate then .excluded
  else if restartRequired x.reserved x.publiclyInvited x.qualifiedSMEs then .stopAndReissue
  else if x.reserved then .reservedProcedure
  else if !declarationOK x.declared x.truthful x.extraProofDemanded then .checkProof
  else .apply (benefitRange x.sector x.noticeDate false (formEligible x.sector x.form)
    (partnership x.form) x.worksScoreOnly)

theorem no_same_run_discount (x : PolicyRun) (t : Treatment) (ok : support x = .apply t) :
    x.reserved = false ∧ x.declared = true ∧ x.truthful = true ∧ x.extraProofDemanded = false := by
  unfold support at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp_all [declarationOK]

@[legal_model] def microGoods : Supply := ⟨.goods,.micro,true,true,false,false⟩

@[legal_model] def reservedRun : PolicyRun :=
  ⟨.goods,20220630,false,false,false,true,true,[1,2,1],true,true,false,false,.direct [microGoods]⟩

theorem reissue_moves_rate :
    support reservedRun = .stopAndReissue ∧
    support {reservedRun with reserved := false, noticeDate := 20220701} =
      .apply (.priceDeduction 10 20) := by decide +kernel

/-- 46号 and 19号 have no end date: a 2027 notice still gets the 10%–20% range
    (the old model sent every notice after 2026 to review). -/
theorem support_after_2026 :
    support {reservedRun with reserved := false, noticeDate := 20270115} =
      .apply (.priceDeduction 10 20) ∧
    support {reservedRun with reserved := false, noticeDate := 20201231} =
      .checkLocalOrDate := by decide +kernel

theorem mixed_goods_denied :
    formEligible .goods (.direct [microGoods,{microGoods with size := .large}]) = false ∧
    formEligible .goods (.direct [microGoods]) = true := by decide

/-- Input rates in basis points, output numerator over 10000. Deduction
    and score increase operate on different quantities; never total points. -/
@[legal_model] def applyRate (t : Treatment) (bp price pricePoints : Nat) : Option (Nat × Nat) :=
  match t with
  | .priceDeduction lo hi =>
    if 100*lo ≤ bp ∧ bp ≤ 100*hi ∧ bp ≤ 10000 then
      some (price * (10000-bp), pricePoints*10000) else none
  | .pricePoints lo hi =>
    if 100*lo ≤ bp ∧ bp ≤ 100*hi then
      some (price*10000, pricePoints * (10000+bp)) else none
  | _ => none

theorem deduction_keeps_points (lo hi r p q a b : Nat)
    (h : applyRate (.priceDeduction lo hi) r p q = some (a,b)) :
    a ≤ p*10000 ∧ b = q*10000 := by
  simp [applyRate] at h
  rw [← h.2.1, ← h.2.2]
  exact ⟨Nat.mul_le_mul_left p (Nat.sub_le 10000 r), rfl⟩

theorem score_only_keeps_quote (lo hi r p q a b : Nat)
    (h : applyRate (.pricePoints lo hi) r p q = some (a,b)) :
    a = p*10000 ∧ b = q*10000 + q*r := by
  unfold applyRate at h
  split at h <;> simp_all [Nat.mul_add]

theorem price_channel_confusion :
    applyRate (.pricePoints 3 5) 500 100 20 = some (1000000,210000) ∧
    applyRate (.priceDeduction 3 5) 500 100 20 = some (950000,200000) ∧
    applyRate (.priceDeduction 10 20) 999 100 20 = none := by decide

/-- Same day is necessary, but not sufficient, for a simultaneous issue. The notice check is
MOF87-069 by itself; from 2023-12-08 财办库〔2023〕243号第二项 also requires the evaluated price
or total score in the notice (`tenderNotice243`, which needs the publication date). -/
@[legal_model] def tenderPublication (m : Method) (a : Announcement) (source : Source)
    (decision posted issued : Nat) :=
  ordinaryTimeline source decision posted issued && posted == issued && tenderNotice m a

theorem cannot_split_publication (m : Method) (a : Announcement) (s : Source)
    (d p i : Nat) (ne : p ≠ i) :
    tenderPublication m a s d p i = false := by simp [tenderPublication, ne]

theorem separate_clocks_pass_alone :
    ordinaryTimeline (.own 0) 5 6 7 = true := by decide

theorem bounded_transit (f s r a p i bound : Nat) (transit : r ≤ s + bound)
    (ok : ordinaryTimeline (.viaAgency f s r) a p i = true) :
    p ≤ f + 9 + bound ∧ i ≤ f + 9 + bound := by
  simp only [ordinaryTimeline, reportOK, awardOnTime, decisionAnchor, Bool.and_eq_true,
    onTime_iff, decide_eq_true_eq] at ok
  omega

/-- An audit event on both normalised axes. Use only paired coordinates
    derived from the same timestamp. Dates with the same workday ordinal
    can be distinct calendar dates. -/
@[legal_model] structure EventDay where
  calendar : Nat
  working : Nat
  deriving Repr

@[legal_model] def chronologyOK (a b : EventDay) :=
  decide (a.calendar ≤ b.calendar ∧ a.working ≤ b.working ∧
    b.working - a.working ≤ b.calendar - a.calendar)

/-- `holidaysFromLast`: holiday flags from the nominal 30th day (MOF87 85 rolls a
holiday last day). Empty means no calendar: signing after day 30 is not timely. No
force-majeure input here: a delay under 财办库〔2023〕243号第四项 is checked with
`signingWindow243` (it needs the date the cause ended). -/
@[legal_model] def contractTimeline (notice signedDay filed posted : EventDay)
    (supervisor relevant designated allPublic protectedLeaked : Bool)
    (holidaysFromLast : List Bool := []) :=
  chronologyOK notice signedDay && chronologyOK signedDay filed && chronologyOK signedDay posted &&
  decide (signingWindowOn notice.calendar signedDay.calendar holidaysFromLast none = .timely) &&
  filingOK signedDay.working filed.working supervisor relevant &&
  postedOK signedDay.working posted.working designated true allPublic protectedLeaked

theorem contract_chain_bound (n s f p : EventDay) (a b c d e : Bool)
    (h : contractTimeline n s f p a b c d e = true) :
    s.calendar ≤ n.calendar + 30 ∧ f.working ≤ n.working + 37 ∧ p.working ≤ n.working + 32 := by
  simp only [contractTimeline, ← signingWindow_noCalendar] at h
  simp [chronologyOK, ordinary_signing, filingOK, postedOK, onTime] at h
  omega

/-- Calendar-day publication lags cannot be bounded using workday gates alone
    without calendar constraints. This is a statement about the abstraction. -/
theorem no_calendar_bound_from_workdays (n : Nat) :
    contractTimeline ⟨0,0⟩ ⟨0,0⟩ ⟨n+7,7⟩ ⟨n+2,2⟩ true true true true false = true := by
  simp only [contractTimeline, ← signingWindow_noCalendar]
  simp [chronologyOK, signingWindow, filingOK, postedOK, onTime]

/-- Signing the day after a holiday 30th day is on time once the calendar is given. -/
theorem contract_holiday_rolls :
    contractTimeline ⟨0,0⟩ ⟨31,22⟩ ⟨32,23⟩ ⟨32,23⟩ true true true true false [true, false] = true ∧
    contractTimeline ⟨0,0⟩ ⟨31,22⟩ ⟨32,23⟩ ⟨32,23⟩ true true true true false = false := by
  decide

end RuleGauge.Fulfil

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Fulfil.Compliance

@[legal_model] def ruleCK2046006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 6, "条文"⟩,
      "主管预算单位应当组织评估本部门及所属单位政府采购项目，统筹制定面向中小企业预留采购份额的具体方案，对适宜由中小企业提供的采购项目和采购包，预留采购份额专门面向中小企业采购，并在政府采购预算中单独列示。符合下列情形之一的，可不专门面向中小企业预留采购份额：（一）法律法规和国家有关政策明确规定优先或者应当面向事业单位、社会组织等非企业主体采购的；（二）因确需使用不可替代的专利、专有技术，基础设施限制，或者提供特定公共服务等原因，只能从中小企业之外的供应商处采购的；（三）按照本办法规定预留采购份额无法确保充分供应、充分竞争，或者存在可能影响政府采购目标实现的情形；（四）框架协议采购项目；（五）省级以上人民政府财政部门规定的其他情形。除上述情形外，其他均为适宜由中小企业提供的情形。"⟩
    methods := [.literal, .systematic]
    conclusion := "五种可不预留情形与“适宜由中小企业提供”互补且穷尽；达限项目有任一情形即不预留，无情形则必入预留或待核"
    scopeNote := "仅剩判断：第二款（一）至（四）项事实（政策明定面向非企业主体、确需不可替代专利专有技术等、预留无法确保充分供应充分竞争、框架协议）、省级以上财政部门规定的其他情形的内容、项目是否适宜由中小企业提供；主管预算单位统筹方案的具体安排属裁量；（五）项须省级以上财政部门规定，市县规定不构成例外(city_rule_not_exception)" }
  @RuleGauge.Fulfil.reservePlanning

@[legal_model] def ruleCK2046012 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 12, "条文"⟩,
      "采购项目涉及中小企业采购的，采购文件应当明确以下内容：（一）预留份额的采购项目或者采购包，明确该项目或相关采购包专门面向中小企业采购，以及相关标的及预算金额；（二）要求以联合体形式参加或者合同分包的，明确联合协议或者分包意向协议中中小企业合同金额应当达到的比例，并作为供应商资格条件；（三）非预留份额的采购项目或者采购包，明确有关价格扣除比例或者价格分加分比例；（四）规定依据本办法规定享受扶持政策获得政府采购合同的，小微企业不得将合同分包给大中型企业，中型企业不得将合同分包给大型企业；（五）采购人认为具备相关条件的，明确对中小企业在资金支付期限、预付款比例等方面的优惠措施；（六）明确采购标的对应的中小企业划分标准所属行业；（七）法律法规和省级以上人民政府财政部门规定的其他事项。"⟩
    methods := [.literal, .systematic]
    conclusion := "文件须写明预留、份额比例、扣除比例、禁止向上分包与所属行业"
    scopeNote := "仅剩判断：第五项采购人是否认为具备在资金支付期限、预付款比例等方面给予优惠的条件；第七项为法律法规和省级以上财政部门规定的其他事项，内容不在本文" }
  @RuleGauge.Fulfil.smeDocuments

@[legal_model] def ruleCK2046017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 17, "条文"⟩,
      "各地区、各部门应当对涉及中小企业采购的预算项目实施全过程绩效管理，合理设置绩效目标和指标，落实扶持中小企业有关政策要求，定期开展绩效监控和评价，强化绩效评价结果应用。"⟩
    methods := [.literal, .systematic]
    conclusion := "绩效管理要求"
    scopeNote := "无可计算内容：绩效管理要求（“合理设置绩效目标和指标”）未给任何指标" }
  @RuleGauge.Fulfil.policyPerformance

@[legal_model] def ruleCK2046020 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 20, "条文"⟩,
      "供应商按照本办法规定提供声明函内容不实的，属于提供虚假材料谋取中标、成交，依照《中华人民共和国政府采购法》等国家有关规定追究相应责任。适用招标投标法的政府采购工程建设项目，投标人按照本办法规定提供声明函内容不实的，属于弄虚作假骗取中标，依照《中华人民共和国招标投标法》等国家有关规定追究相应责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "声明函不实即按GPL77(一)：5‰-10‰罚款、列入不良记录、1-3年禁入、中标成交无效；招投标工程转招标投标法；141号、34号同有明文，68号证明文件无"
    scopeNote := "仅剩判断：声明是否不实、罚款具体数额、违法所得、情节是否严重、是否构成犯罪、项目是否依法必须招标、是否给招标人造成损失；招标投标法第五十四条按1999年文本（2017年修正未改该条），同一不实声明走招标投标法较政府采购法轻(tender_route_lighter)；prison_only_without_clause 只是复述手写的 expressLiability 表，不是原文机器比对；68号无专门条款时不实证明仍按政府采购法第77条第一款（一）处理" }
  @RuleGauge.Fulfil.falseDeclaration

@[legal_model] def ruleCK2046019 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 19, "条文"⟩,
      "采购人未按本办法规定为中小企业预留采购份额，采购人、采购代理机构未按照本办法规定要求实施价格扣除或者价格分加分的，属于未按照规定执行政府采购政策，依照《中华人民共和国政府采购法》等国家有关规定追究法律责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "未按规定预留(专门面向或份额不达标)与价格扣除比例不符(少扣多扣)属未执行政府采购政策，接GPR68(三)→GPL71(10万元以下罚款)；预留一项只点名采购人"
    scopeNote := "仅剩判断：采购人实际是否按预留执行、实际扣除或加分比例（事实输入）、情节是否严重、是否涉嫌犯罪；责任人员处分与通报已含在 officeEffect 的 disciplineAndNotify" }
  @RuleGauge.Fulfil.failureToImplement

@[legal_model] def ruleCK2046021 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 21, "条文"⟩,
      "财政部门、中小企业主管部门及其工作人员在履行职责中违反本办法规定及存在其他滥用职权、玩忽职守、徇私舞弊等违法违纪行为的，依照《中华人民共和国政府采购法》、《中华人民共和国公务员法》、《中华人民共和国监察法》、《中华人民共和国政府采购法实施条例》等国家有关规定追究相应责任；涉嫌犯罪的，依法移送有关国家机关处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "财政与中小企业主管部门人员违法责任"
    scopeNote := "无可计算内容：只列追责依据（“滥用职权、玩忽职守、徇私舞弊”，依公务员法、监察法等），未设具体后果" }
  @RuleGauge.Fulfil.officerMisconduct

@[legal_model] def ruleCK2046004 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 4, "条文"⟩,
      "在政府采购活动中，供应商提供的货物、工程或者服务符合下列情形的，享受本办法规定的中小企业扶持政策：（一）在货物采购项目中，货物由中小企业制造，即货物由中小企业生产且使用该中小企业商号或者注册商标；（二）在工程采购项目中，工程由中小企业承建，即工程施工单位为中小企业；（三）在服务采购项目中，服务由中小企业承接，即提供服务的人员为中小企业依照《中华人民共和国劳动合同法》订立劳动合同的从业人员。在货物采购项目中，供应商提供的货物既有中小企业制造货物，也有大型企业制造货物的，不享受本办法规定的中小企业扶持政策。以联合体形式参加政府采购活动，联合体各方均为中小企业的，联合体视同中小企业。其中，联合体各方均为小微企业的，联合体视同小微企业。"⟩
    methods := [.literal, .systematic]
    conclusion := "货物看制造工程看施工服务看劳动合同人员；混供不享受；全小微联合体视同小微"
    scopeNote := "仅剩判断：货物是否由该企业生产并使用其商号或注册商标、工程施工单位是否为该企业、服务人员是否为其依劳动合同法订立劳动合同的从业人员；第二款字面（混供不享受）与第9条第二款在大企业+小微企业货物联合体上的张力已由财政部2021-02-20政策问答按第9条解决，模型按第9条处理，literalGoodsBar 只记字面读法(goods_joint_tension)；附1声明函列明“含联合体中的中小企业、签订分包意向协议的中小企业”，由小微成员就自己那一份签，不挡联合档(partner_ignores_form_wording)；formDeclarable 是本项目对“全部”的整份报价读法，只用于预留包准入" }
  (
    @RuleGauge.Fulfil.formEligible,
    @RuleGauge.Fulfil.microGoods)

@[legal_model] def ruleCK2046009 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 9, "条文"⟩,
      "对于经主管预算单位统筹后未预留份额专门面向中小企业采购的采购项目，以及预留份额项目中的非预留部分采购包，采购人、采购代理机构应当对符合本办法规定的小微企业报价给予6%—10%（工程项目为3%—5%）的扣除，用扣除后的价格参加评审。适用招标投标法的政府采购工程建设项目，采用综合评估法但未采用低价优先法计算价格分的，评标时应当在采用原报价进行评分的基础上增加其价格得分的3%—5%作为其价格分。接受大中型企业与小微企业组成联合体或者允许大中型企业向一家或者多家小微企业分包的采购项目，对于联合协议或者分包意向协议约定小微企业的合同份额占到合同总金额30%以上的，采购人、采购代理机构应当对联合体或者大中型企业的报价给予2%-3%（工程项目为1%—2%）的扣除，用扣除后的价格参加评审。适用招标投标法的政府采购工程建设项目，采用综合评估法但未采用低价优先法计算价格分的，评标时应当在采用原报价进行评分的基础上增加其价格得分的1%—2%作为其价格分。组成联合体或者接受分包的小微企业与联合体内其他企业、分包企业之间存在直接控股、管理关系的，不享受价格扣除优惠政策。价格扣除比例或者价格分加分比例对小型企业和微型企业同等对待，不作区分。具体采购项目的价格扣除比例或者价格分加分比例，由采购人根据采购标的相关行业平均利润率、市场竞争状况等，在本办法规定的幅度内确定。"⟩
    methods := [.literal, .systematic]
    conclusion := "非预留价格扣除两档、联合档须有大中型企业一方（联合体有大中型成员；分包须由大中型企业作为投标人向小微企业分包，小微企业向上分包或全小微成员联合体不得联合档）、联合体分包30%份额门槛、控股管理排除、小型微型同等(第三款)、采购人在幅度内定比例、扣后价只用于评审；2021-01-01施行日前公告的不适用"
    scopeNote := "仅剩判断：成员是否属“大中型企业”（境外设立或落入第2条但书的企业模型一并按非小微处理，未单列）、分包报价中谁是投标人（模型约定 parts 第一项为投标人）；具体比例依行业平均利润率、市场竞争状况在幅度内确定（裁量）；工程价格分加分后可超过价格分满分，原文未设上限(points_can_exceed_full)" }
  (
    @RuleGauge.Fulfil.partnership,
    @RuleGauge.Fulfil.applyRate)

@[legal_model] def ruleCK2046008 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 8, "条文"⟩,
      "超过200万元的货物和服务采购项目、超过400万元的工程采购项目中适宜由中小企业提供的，预留该部分采购项目预算总额的30%以上专门面向中小企业采购，其中预留给小微企业的比例不低于60%。预留份额通过下列措施进行：（一）将采购项目整体或者设置采购包专门面向中小企业采购；（二）要求供应商以联合体形式参加采购活动，且联合体中中小企业承担的部分达到一定比例；（三）要求获得采购合同的供应商将采购项目中的一定比例分包给一家或者多家中小企业。组成联合体或者接受分包合同的中小企业与联合体内其他企业、分包企业之间不得存在直接控股、管理关系。"⟩
    methods := [.literal, .systematic]
    conclusion := "预留30%以上且小微不低于60%及三种预留方式和控股管理排除"
    scopeNote := "仅剩判断：项目是否适宜由中小企业提供、中小企业与联合体内其他企业或分包企业是否存在直接控股管理关系；预留方式与比例的选择属采购人裁量；（二）（三）项“一定比例”无下限(measure_ratio_no_floor)"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 9, "条文"⟩,
      "对于经主管预算单位统筹后未预留份额专门面向中小企业采购的采购项目，以及预留份额项目中的非预留部分采购包，采购人、采购代理机构应当对符合本办法规定的小微企业报价给予6%—10%（工程项目为3%—5%）的扣除，用扣除后的价格参加评审。适用招标投标法的政府采购工程建设项目，采用综合评估法但未采用低价优先法计算价格分的，评标时应当在采用原报价进行评分的基础上增加其价格得分的3%—5%作为其价格分。接受大中型企业与小微企业组成联合体或者允许大中型企业向一家或者多家小微企业分包的采购项目，对于联合协议或者分包意向协议约定小微企业的合同份额占到合同总金额30%以上的，采购人、采购代理机构应当对联合体或者大中型企业的报价给予2%-3%（工程项目为1%—2%）的扣除，用扣除后的价格参加评审。适用招标投标法的政府采购工程建设项目，采用综合评估法但未采用低价优先法计算价格分的，评标时应当在采用原报价进行评分的基础上增加其价格得分的1%—2%作为其价格分。组成联合体或者接受分包的小微企业与联合体内其他企业、分包企业之间存在直接控股、管理关系的，不享受价格扣除优惠政策。价格扣除比例或者价格分加分比例对小型企业和微型企业同等对待，不作区分。具体采购项目的价格扣除比例或者价格分加分比例，由采购人根据采购标的相关行业平均利润率、市场竞争状况等，在本办法规定的幅度内确定。"⟩, .relatedProvision, "非预留价格扣除两档、联合档须有大中型企业一方（联合体有大中型成员；分包须由大中型企业作为投标人向小微企业分包，小微企业向上分包或全小微成员联合体不得联合档）、联合体分包30%份额门槛、控股管理排除、小型微型同等(第三款)、采购人在幅度内定比例、扣后价只用于评审；2021-01-01施行日前公告的不适用"⟩,
      ⟨⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 10, "条文"⟩,
      "采购人应当严格按照本办法规定和主管预算单位制定的预留采购份额具体方案开展采购活动。预留份额的采购项目或者采购包，通过发布公告方式邀请供应商后，符合资格条件的中小企业数量不足3家的，应当中止采购活动，视同未预留份额的采购项目或者采购包，按照本办法第九条有关规定重新组织采购活动。"⟩, .relatedProvision, "预留包符合条件中小企业不足3家中止并按非预留重组"⟩,
      ⟨⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 11, "条文"⟩,
      "中小企业参加政府采购活动，应当出具本办法规定的《中小企业声明函》（附1），否则不得享受相关中小企业扶持政策。任何单位和个人不得要求供应商提供《中小企业声明函》之外的中小企业身份证明文件。"⟩, .relatedProvision, "未出具声明函不得享受且不得另要身份证明"⟩,
      ⟨⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 22, "条文"⟩,
      "对外援助项目、国家相关资格或者资质管理制度另有规定的项目，不适用本办法。"⟩, .relatedProvision, "对外援助及另有资格资质规定的项目既不预留也无价格扣除；施行日闸门与benefitRange一致"⟩] }
  (
    @RuleGauge.Fulfil.support,
    @RuleGauge.Fulfil.reservedRun)

@[legal_model] def ruleGPR043 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 43, "条文"⟩,
      "采购代理机构应当自评审结束之日起2个工作日内将评审报告送交采购人。采购人应当自收到评审报告之日起5个工作日内在评审报告推荐的中标或者成交候选人中按顺序确定中标或者成交供应商。采购人或者采购代理机构应当自中标、成交供应商确定之日起2个工作日内，发出中标、成交通知书，并在省级以上人民政府财政部门指定的媒体上公告中标、成交结果，招标文件、竞争性谈判文件、询价通知书随中标、成交结果同时公告。中标、成交结果公告内容应当包括采购人和采购代理机构的名称、地址、联系方式，项目名称和项目编号，中标或者成交供应商名称、地址和中标或者成交金额，主要中标或者成交标的的名称、规格型号、数量、单价、服务要求以及评审专家名单。"⟩
    methods := [.literal, .systematic]
    conclusion := "报告发出与收到分离、依序确定、通知和公告内容；按顺序即取报告排序第一位；随结果公告的文件按采购方式对应"
    scopeNote := "仅剩判断：“送交”指发出还是送达（原文未明，模型分开记录）"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 69, "条文"⟩,
      "采购人或者采购代理机构应当自中标人确定之日起2个工作日内，在省级以上财政部门指定的媒体上公告中标结果，招标文件应当随中标结果同时公告。中标结果公告内容应当包括采购人及其委托的采购代理机构的名称、地址、联系方式，项目名称和项目编号，中标人名称、地址和中标金额，主要中标标的的名称、规格型号、数量、单价、服务要求，中标公告期限以及评审专家名单。中标公告期限为1个工作日。邀请招标采购人采用书面推荐方式产生符合资格条件的潜在投标人的，还应当将所有被推荐供应商名单和推荐理由随中标结果同时公告。在公告中标结果的同时，采购人或者采购代理机构应当向中标人发出中标通知书；对未通过资格审查的投标人，应当告知其未通过的原因；采用综合评分法评审的，还应当告知未中标人本人的评审得分与排序。"⟩, .companionNorm, "两工作日内公告、期限一天、同时发书和个别告知；公告与通知书同日、未通过资格审查者告知原因、综合评分法逐个告知未中标人本人得分排序；与财办库〔2023〕243号第二项衔接：2023-12-08起发布的结果公告，最低评标价法须载价格扣除后的评审报价，综合评分法须载中标人评审总得分，施行前发布的只按本条"⟩] }
  (
    @RuleGauge.Fulfil.tenderPublication,
    @RuleGauge.Fulfil.chronologyOK)

@[legal_model] def ruleGPL046 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 46, "条文"⟩,
      "采购人与中标、成交供应商应当在中标、成交通知书发出之日起三十日内，按照采购文件确定的事项签订政府采购合同。中标、成交通知书对采购人和中标、成交供应商均具有法律效力。中标、成交通知书发出后，采购人改变中标、成交结果的，或者中标、成交供应商放弃中标、成交项目的，应当依法承担法律责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "通知发出后30日（首日不计、末日法定休假日顺延）及依采购文件签约；与财办库〔2023〕243号第四项衔接：2023-12-08起消除的不可抗力致迟延签约的，消除后7日内签约按时（第7日逢休假日顺延），施行前消除的不适用，消除日期缺时待核；按采购文件确定事项签约；通知发出后改变结果或放弃的一方担责"
    scopeNote := "仅剩判断：合同与采购文件不同处是否实质性、是否确因不可抗力迟延、法律责任的具体内容；法定休假日日历外部给出；243号第四项的适用以不可抗力消除日判断（原文未写以哪个日期为准，解释选择）；本条对改变结果、放弃中标未加“违法”“无正当理由”限定，与87号令第70条宽窄不一（gpl46_vs_mof70）"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 47, "条文"⟩,
      "政府采购项目的采购合同自签订之日起七个工作日内，采购人应当将合同副本报同级政府采购监督管理部门和有关部门备案。"⟩, .relatedProvision, "签订后七工作日副本双报"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 50, "条文"⟩,
      "采购人应当自政府采购合同签订之日起2个工作日内，将政府采购合同在省级以上人民政府财政部门指定的媒体上公告，但政府采购合同中涉及国家秘密、商业秘密的内容除外。"⟩, .companionNorm, "分离保密内容后签订两工作日内指定媒体公告"⟩] }
  @RuleGauge.Fulfil.contractTimeline

end RuleGauge.Sources.Fulfil.Compliance

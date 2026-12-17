-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Records

/-! 财库〔2016〕198号。按评审日期调用。外部已经核准的放宽适用条件、回避事实、
工作日和证据真实性均须另行提供。征求意见稿不参与计算。 -/
namespace RuleGauge.Contest

@[legal_model] def expertRulesFrom (ymd : Nat) := decide (20170101 ≤ ymd)

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive ExpertRoute where
  | direct | byReference | specialSelection | outside
  deriving Repr, DecidableEq

@[legal_model] def expertRoute (inProvincialOrNationalPool independent representative
    lawfullyChosen specialRule : Bool) : ExpertRoute :=
  if specialRule then .specialSelection
  else if representative || lawfullyChosen then .byReference
  else if inProvincialOrNationalPool && independent then .direct else .outside

@[legal_model] structure ExpertApplication where
  integrity : Bool
  intermediate : Bool
  years : Nat
  senior : Bool
  knowsRules : Bool
  citizenUndertaking : Bool
  age : Nat
  healthyAndAble : Bool
  cleanPriorThreeYears : Bool
  scarceField : Bool
  acceptedQualificationException : Bool
  acceptedAgeHealthException : Bool
  deriving Repr

@[legal_model] def ExpertApplication.professional (a : ExpertApplication) :=
  a.senior || (a.intermediate && decide (8 ≤ a.years))

@[legal_model] def appointable (a : ExpertApplication) : Bool :=
  a.integrity && a.knowsRules && a.citizenUndertaking && a.cleanPriorThreeYears &&
  (a.professional || (a.scarceField && a.acceptedQualificationException)) &&
  ((decide (a.age < 70) && a.healthyAndAble) ||
    (a.scarceField && a.acceptedAgeHealthException))

theorem exceptions_limited (a : ExpertApplication) (h : appointable a = true) :
    a.integrity = true ∧ a.knowsRules = true ∧ a.citizenUndertaking = true ∧
    a.cleanPriorThreeYears = true := by
  simp only [appointable, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2⟩

theorem ordinary_age (a : ExpertApplication) (ordinary : a.scarceField = false)
    (h : appointable a = true) : a.age < 70 ∧ a.professional = true := by
  simp [appointable,ordinary] at h
  exact ⟨h.2.1,h.1.2⟩

@[legal_model] structure ExpertFile where
  voluntary : Bool
  resume : Bool
  signedApplication : Bool
  undertaking : Bool
  academicAndProfessionalProof : Bool
  identity : Bool
  recusalsDisclosed : Bool
  provincialMaterials : Bool
  relevantSpecialty : Bool
  documentsChecked : Bool
  fieldChecked : Bool
  creditChecked : Bool
  deriving Repr

@[legal_model] def enroll (a : ExpertApplication) (f : ExpertFile) :=
  appointable a && (f.voluntary && f.resume && f.signedApplication && f.undertaking &&
  f.academicAndProfessionalProof && f.identity && f.recusalsDisclosed &&
  f.provincialMaterials && f.relevantSpecialty && f.documentsChecked && f.fieldChecked &&
  f.creditChecked)

theorem enrollment_gate (a : ExpertApplication) (f : ExpertFile) (h : enroll a f = true) :
    appointable a = true ∧ f.creditChecked = true := by
  simp only [enroll,Bool.and_eq_true] at h
  exact ⟨h.1,h.2.2⟩

@[legal_model] def changeOfDetails (changed timelyApplication : Bool) := !changed || timelyApplication

@[legal_model] structure ExpertRecord where
  review : ExpertFacts := {}
  falseApplication : Bool := false
  refusedAssistance : Bool := false
  impairedTrust : Bool := false
  deriving Repr

@[legal_model] def adverseRecord (r : ExpertRecord) : Bool :=
  (expert r.review).invalidOpinion || r.falseApplication || r.refusedAssistance || r.impairedTrust

/-- 198号第11条四种解聘情形（无日期版）。`adverseRecord r` 只应报**仍计入第11条（三）**的第29条记录：
按本项目默认读法（律师清单第80条，`Deepen.Experts.dismissalGroundD`），申请时已满三年的旧记录不计入，
调用方须先按日期筛掉；按字面读法（`.anyRecord`）才把全部记录报进来。两版对同一旧记录的结论由此一致
（`Deepen.Experts.old_record_two_readings`）。 -/
@[legal_model] def dismissExpert (a : ExpertApplication) (r : ExpertRecord) (quit criminalPenalty : Bool) :=
  !appointable a || quit || adverseRecord r || criminalPenalty

theorem adverse_dismissal (a : ExpertApplication) (r : ExpertRecord)
    (q c : Bool) (h : adverseRecord r = true) : dismissExpert a r q c = true := by
  simp [dismissExpert,h]

theorem refusal_distinction :
    adverseRecord {refusedAssistance := true} = true ∧
    (expert (ExpertRecord.mk {} false true false).review).invalidOpinion = false := by
  decide +kernel

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Draw where
  | roster (random eligiblePool : Bool)
  | recommended (shortage approvedAndEnrolled random : Bool)
  | personal (complex specialist impractical budgetApproval relevant : Bool)
  deriving Repr

@[legal_model] def selfSelection : Draw → Bool
  | .personal c s i b r => c && s && i && b && r
  | _ => false

@[legal_model] def properDraw : Draw → Bool
  | .roster r p => r && p
  | .recommended shortage enrolled random => shortage && enrolled && random
  | d => selfSelection d

theorem recommend_no_bypass (s e r : Bool) :
    properDraw (.recommended s e r) = true ↔ s = true ∧ e = true ∧ r = true := by
  simp [properDraw,and_assoc]

/-- Workdays strictly after start, through finish. Unknown horizon stays unknown. -/
@[legal_model] def elapsedWork (cal : Calendar) (start finish : Nat) : Option Nat :=
  if start ≤ finish ∧ finish < cal.length then
    some (((cal.take (finish+1)).drop (start+1)).count true)
  else none

/-- "N 个工作日内"：期限末日是起算日后第 N 个工作日。已数满 N 个工作日时，只有当天本身是
工作日（即恰为第 N 个工作日）才按时；第 N 个工作日之后的休息日不再算在期限内。
（修正前只比较工作日个数 `n ≤ limit`，把第 N 个工作日之后的周末判为按时。） -/
@[legal_model] def withinWorkDays (cal : Calendar) (finish limit n : Nat) : Bool :=
  decide (n < limit) || (n == limit && cal[finish]?.getD false)

@[legal_model] def onWorkTime (cal : Calendar) (start finish limit : Nat) :=
  (elapsedWork cal start finish).map (withinWorkDays cal finish limit)

theorem worktime_domain (cal : Calendar) (s f n : Nat) (ok : onWorkTime cal s f n = some true) :
    s ≤ f ∧ f < cal.length := by
  by_cases h : s ≤ f ∧ f < cal.length
  · exact h
  simp [onWorkTime,elapsedWork,h] at ok

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive DrawTime where
  | unknown | exempt | ordinary | checkEarly
  deriving Repr, DecidableEq

/-- 198号第14条锚点：评审日之前（不含当日）的倒数第2个工作日，即"评审活动开始前2个工作日"
那一天。评审日本身是否为工作日不影响锚点。日历内不足2个工作日时为 `none`。 -/
@[legal_model] def drawAnchor (cal : Calendar) (review : Nat) : Option Nat :=
  ((List.range review).filter fun d => cal[d]?.getD false).reverse[1]?

/-- 198号第14条：除竞争性谈判、竞争性磋商、异地评审外，抽取开始日原则上不早于评审活动
开始前2个工作日（`drawAnchor`）。"原则上"之外的正当例外留待人工核。
已修正：原先数 (抽取日, 评审日] 内工作日个数，评审日为非工作日时多放一天
（周三抽取、周六评审被判正常）；现按第14条以评审日前第2个工作日为锚点。 -/
@[legal_model] def drawTime (cal : Calendar) (draw review : Nat) (negotiation consultation offsite : Bool) :
    DrawTime :=
  if review < draw ∨ cal.length ≤ review then .unknown
  else if negotiation || consultation || offsite then .exempt
  else match drawAnchor cal review with
  | some a => if a ≤ draw then .ordinary else .checkEarly
  | none => .unknown

theorem early_draw_example :
    drawTime [true,true,false,false,true,true] 1 5 false false false = .ordinary ∧
    drawTime [true,true,false,false,true,true] 0 5 false false false = .checkEarly ∧
    drawTime [true,true,false,false,true,true] 0 5 false false true = .exempt := by
  decide +kernel

/-- 评审日为周六（日历 周三、周四、周五、周六）：评审前第2个工作日是周四，周四抽取正常，
周三抽取提前。反向检验：修正前数 (周三, 周六] 内只有2个工作日，把周三抽取判为正常。 -/
theorem weekend_review_anchor :
    drawTime [true,true,true,false] 1 3 false false false = .ordinary ∧
    drawTime [true,true,true,false] 0 3 false false false = .checkEarly ∧
    elapsedWork [true,true,true,false] 0 3 = some 2 := by
  decide +kernel

/-- 锚点处或之后抽取一律正常，之前一律提前（三种例外之外、日历可算时）。 -/
theorem drawTime_anchor_iff (cal : Calendar) (d r a : Nat) (le : d ≤ r) (hr : r < cal.length)
    (ha : drawAnchor cal r = some a) :
    drawTime cal d r false false false = .ordinary ↔ a ≤ d := by
  have h1 : ¬ (r < d ∨ cal.length ≤ r) := by omega
  simp only [drawTime, ite_eq_right h1, ha, Bool.or_false, Bool.false_eq_true, ite_false]
  by_cases h : a ≤ d <;> simp [h]

@[legal_model] structure Relationship where
  employeeLastThreeYears : Bool := false
  boardOrSupervisorLastThreeYears : Bool := false
  controllerLastThreeYears : Bool := false
  spouseOrLineal : Bool := false
  collateralDegree : Option Nat := none
  closeInLaw : Bool := false
  otherThreat : Bool := false
  deriving Repr

@[legal_model] def recusalRequired (x : Relationship) :=
  x.employeeLastThreeYears || x.boardOrSupervisorLastThreeYears || x.controllerLastThreeYears ||
  x.spouseOrLineal || x.collateralDegree.any (fun n => decide (n ≤ 3)) ||
  x.closeInLaw || x.otherThreat

@[legal_model] def asExpert (draw : Draw) (ownUnit fiscalSupervisor : Bool) (x : Relationship) : Bool :=
  properDraw draw && (!ownUnit || selfSelection draw) && !fiscalSupervisor &&
  !recusalRequired x

theorem special_draw_still_recuses (d : Draw) (own fiscal : Bool) (x : Relationship)
    (h : recusalRequired x = true) : asExpert d own fiscal x = false := by
  simp [asExpert,h]

theorem selection_limits (d : Draw) (supervisor : Bool) (x : Relationship)
    (h : asExpert d true supervisor x = true) :
    selfSelection d = true ∧ supervisor = false := by
  simp [asExpert] at h
  exact ⟨h.1.1.2,h.1.2⟩

@[legal_model] def expertAssessment (x : Relationship) (f : ExpertFacts) :=
  expert {f with conflict := f.conflict || recusalRequired x}

theorem recusal_penalty (x : Relationship) (f : ExpertFacts) (h : recusalRequired x = true)
    (miss : f.recused = false) :
    (expertAssessment x f).prohibitReview = true ∧
    (expertAssessment x f).invalidOpinion = true := by
  simp [expertAssessment,expert,h,miss]

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Fill where
  | sufficient | supplementaryDraw | selectedWithConsent | stopPreserveRebuild
  deriving Repr, DecidableEq

@[legal_model] def fillVacancy (short timelyRandom timelyChoice approved : Bool) : Fill :=
  if !short then .sufficient
  else if timelyRandom then .supplementaryDraw
  else if timelyChoice && approved then .selectedWithConsent else .stopPreserveRebuild

theorem vacancy_stop (s r c a : Bool) :
    fillVacancy s r c a = .stopPreserveRebuild ↔ s = true ∧ r = false ∧
      (c = false ∨ a = false) := by
  cases s <;> cases r <;> cases c <;> cases a <;> decide

@[legal_model] def disciplineRecorded (announcedBefore written archived : Bool) :=
  announcedBefore && written && archived

@[legal_model] def expertMustStop (mandatory ambiguity major blocked : Bool) :=
  mandatory || ((ambiguity || major) && blocked)

@[legal_model] def expertReports (illegalSupplier interference observedExpertViolation
    toldFinance reportedInterference toldBuyerLevelFinance : Bool) :=
  (!illegalSupplier || toldFinance) && (!interference || reportedInterference) &&
  (!observedExpertViolation || toldBuyerLevelFinance)

@[legal_model] def assents (disagrees signedWithDissent reason : Bool) :=
  !(disagrees && signedWithDissent && reason)

@[legal_model] def expertDisclosure (beforeResult nameReleased selfSelected marked personalLeaked : Bool) :=
  !personalLeaked && (if beforeResult then !nameReleased
    else nameReleased && (!selfSelected || marked))

theorem no_early_names (s m p : Bool) : expertDisclosure true true s m p = false := by
  simp [expertDisclosure]

/-- 198号第21、22条"评审活动结束后5个工作日内"：期限末日为结束日之后的第5个工作日，
在其当日或之前记录为按时，其后（含紧随的非工作日）逾期。早于结束日为 `none`；日历内不足
5个工作日而记录日在日历内的，必在期限内；否则 `none`。 -/
@[legal_model] def recordWithinFive (cal : Calendar) (reviewEnd at_ : Nat) : Option Bool :=
  if at_ < reviewEnd then none
  else match ((List.range cal.length).filter
      fun d => decide (reviewEnd < d) && cal[d]?.getD false)[4]? with
  | some d => some (decide (at_ ≤ d))
  | none => if at_ < cal.length then some true else none

/-- 198号第21条（采购人或代理机构记录专家）、第22条（专家记录采购人或代理机构）。
已修正：原先经 `onWorkTime` 只数工作日个数，第5个工作日之后的周末也判按时；
现按第21、22条以结束后第5个工作日为期限末日（`recordWithinFive`）。 -/
@[legal_model] def mutualRecord (cal : Calendar) (reviewEnd buyerOrAgency expertDay : Nat) :=
  (recordWithinFive cal reviewEnd buyerOrAgency, recordWithinFive cal reviewEnd expertDay)

/-- 周五（第0日）结束评审：下周五（第7日，第5个工作日）记录按时，其后的周六逾期。
反向检验：数到周六仍只有5个工作日（修正前的 `onWorkTime` 据此把周六判为按时）；
现在 `onWorkTime` 同样判周六逾期。 -/
theorem record_deadline_weekend :
    mutualRecord [true,false,false,true,true,true,true,true,false,false,true] 0 7 8 =
      (some true, some false) ∧
    elapsedWork [true,false,false,true,true,true,true,true,false,false,true] 0 8 = some 5 ∧
    onWorkTime [true,false,false,true,true,true,true,true,false,false,true] 0 8 5 = some false ∧
    onWorkTime [true,false,false,true,true,true,true,true,false,false,true] 0 7 5 = some true := by
  decide +kernel

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Payer where
  | centre | buyer
  deriving Repr, DecidableEq

@[legal_model] def expertPayer (catalogue : Bool) : Payer := if catalogue then .centre else .buyer
@[legal_model] def centralRate (locationOfBuyer locationOfReview : Bool) := locationOfBuyer || locationOfReview

@[legal_model] structure ServiceFacts where
  isExpert : Bool
  offsite : Bool
  expensesDocumented : Bool
  leftWithoutLeaveBeforeEnd : Bool
  otherReviewViolation : Bool
  committeeActs : List CommitteeAct
  facts : ExpertFacts
  deriving Repr

/-- Only negative eligibility and expense documentation checks, not a payment order. -/
@[legal_model] def remuneration (s : ServiceFacts) :=
  s.isExpert && !s.leftWithoutLeaveBeforeEnd && !s.otherReviewViolation &&
  !s.committeeActs.any committeeBreach && (expert s.facts).mayCollectFee

@[legal_model] def travelClaim (s : ServiceFacts) := remuneration s && s.offsite && s.expensesDocumented

theorem no_pay_after_violation (s : ServiceFacts)
    (violation : s.committeeActs.any committeeBreach = true) :
    remuneration s = false ∧ travelClaim s = false := by
  simp [travelClaim,remuneration,violation]

theorem copied_no_pay :
    let s : ServiceFacts := ⟨true,true,true,false,false,[.copiedOrRemoved],{}⟩
    opinionVoid62 .copiedOrRemoved = false ∧ (expert s.facts).invalidOpinion = false ∧
    remuneration s = false ∧ travelClaim s = false := by decide +kernel

@[legal_model] def expertLiabilities (f : ExpertFacts) (gain : Nat) (loss caused : Bool) :=
  ((expert f).invalidOpinion && decide (gain > 0), civil (expert f).invalidOpinion loss caused)

theorem expert_recovery (f : ExpertFacts) (g : Nat) (l c : Bool)
    (h : (expertLiabilities f g l c).1 = true) : (expert f).invalidOpinion = true ∧ 0 < g := by
  simp [expertLiabilities] at h
  exact h

end RuleGauge.Contest

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Contest.Experts

@[legal_model] def ruleCK198036 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 36, "条文"⟩,
      "本办法自２０１７年１月１日起施行。"⟩
    methods := [.literal, .systematic]
    conclusion := "2017年1月1日起适用并同日废止119号"
    scopeNote := "仅剩判断：以哪个日期（评审日或采购启动日）取 ymd，原文无过渡条款，由调用方确定；2026-10 修订稿未定稿，不设终止日" }
  @RuleGauge.Contest.expertRulesFrom

@[legal_model] def ruleCK198002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 2, "条文"⟩,
      "本办法所称评审专家，是指经省级以上人民政府财政部门选聘，以独立身份参加政府采购评审，纳入评审专家库管理的人员。评审专家选聘、解聘、抽取、使用、监督管理适用本办法。"⟩
    methods := [.literal, .systematic]
    conclusion := "省级以上财政选聘、第5条来源、第9条审核入库并以独立身份评审；与分流函数衔接"
    scopeNote := "仅剩判断：是否以独立身份参加评审、是否已经审核纳入评审专家库（事实认定）"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 32, "条文"⟩,
      "参加评审活动的采购人代表、采购人依法自行选定的评审专家管理参照本办法执行。"⟩, .relatedProvision, "采购人代表和依法自选专家参照执行，与是否在库无关"⟩,
      ⟨⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 33, "条文"⟩,
      "国家对评审专家抽取、选定另有规定的，从其规定。"⟩, .relatedProvision, "另有规定时优先于本办法的分流"⟩] }
  @RuleGauge.Contest.expertRoute

@[legal_model] def ruleCK198006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 6, "条文"⟩,
      "评审专家应当具备以下条件：（一）具有良好的职业道德，廉洁自律，遵纪守法，无行贿、受贿、欺诈等不良信用记录；（二）具有中级专业技术职称或同等专业水平且从事相关领域工作满８年，或者具有高级专业技术职称或同等专业水平；（三）熟悉政府采购相关政策法规；（四）承诺以独立身份参加评审工作，依法履行评审专家工作职责并承担相应法律责任的中国公民；（五）不满７０周岁，身体健康，能够承担评审工作；（六）申请成为评审专家前三年内，无本办法第二十九条规定的不良行为记录。对评审专家数量较少的专业，前款第（二）项、第（五）项所列条件可以适当放宽。"⟩
    methods := [.literal, .systematic]
    conclusion := "资历年数年龄信用及仅二五项可放宽；按出生日、从业起始日、申请日和不良记录日期算出是否满8年、不满70周岁、前三年内无记录"
    scopeNote := "仅剩判断：是否具有“同等专业水平”、是否“相关领域”、职业道德与廉洁、熟悉政策法规、身体健康能承担工作、“数量较少的专业”及“适当放宽”的核定；生日或周年当天是否已满、恰满三年当天的记录是否在“三年内”原文未定：默认按民法典第201、202条给确定结论（当天未满、仍在“三年内”，律师清单第103条待确认），`onDay := .pending` 时返回待人工" }
  (
    @RuleGauge.Contest.ExpertApplication.professional,
    @RuleGauge.Contest.appointable)

@[legal_model] def ruleCK198007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 7, "条文"⟩,
      "符合本办法第六条规定条件，自愿申请成为评审专家的人员（以下简称申请人），应当提供以下申请材料：（一）个人简历、本人签署的申请书和承诺书；（二）学历学位证书、专业技术职称证书或者具有同等专业水平的证明材料；（三）证明本人身份的有效证件；（四）本人认为需要申请回避的信息；（五）省级以上人民政府财政部门规定的其他材料。"⟩
    methods := [.literal, .systematic]
    conclusion := "自愿申请及证明材料"
    scopeNote := "仅剩判断：申请材料真实性、同等专业水平证明材料是否充分、省级以上财政部门规定的其他材料内容（各省规定未导入）"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 8, "条文"⟩,
      "申请人应当根据本人专业或专长申报评审专业。"⟩, .relatedProvision, "申报专业与专长一致"⟩,
      ⟨⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 9, "条文"⟩,
      "省级以上人民政府财政部门对申请人提交的申请材料、申报的评审专业和信用信息进行审核，符合条件的选聘为评审专家，纳入评审专家库管理。"⟩, .relatedProvision, "材料专业信用审核后选聘；信用审核按第6条（六）三年窗口计算"⟩] }
  @RuleGauge.Contest.enroll

@[legal_model] def ruleCK198010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 10, "条文"⟩,
      "评审专家工作单位、联系方式、专业技术职称、需要回避的信息等发生变化的，应当及时向相关省级以上人民政府财政部门申请变更相关信息。"⟩
    methods := [.literal, .systematic]
    conclusion := "列名事项变化须向省级以上财政部门申请变更"
    scopeNote := "仅剩判断：是否“及时”申请、“等”字之外的其他事项是否须变更、“相关”财政部门在专家入多个库时指哪一个"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 29, "条文"⟩,
      "申请人或评审专家有下列情形的，列入不良行为记录：（一）未按照采购文件规定的评审程序、评审方法和评审标准进行独立评审；（二）泄露评审文件、评审情况；（三）与供应商存在利害关系未回避；（四）收受采购人、采购代理机构、供应商贿赂或者获取其他不正当利益；（五）提供虚假申请材料；（六）拒不履行配合答复供应商询问、质疑、投诉等法定义务；（七）以评审专家身份从事有损政府采购公信力的活动。"⟩, .relatedProvision, "七项不良行为与解聘联动；提供虚假申请材料的记录三年内阻却再次申请"⟩] }
  (
    @RuleGauge.Contest.changeOfDetails,
    @RuleGauge.Contest.withinWorkDays)

@[legal_model] def ruleCK198018 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 18, "条文"⟩,
      "评审专家应当严格遵守评审工作纪律，按照客观、公正、审慎的原则，根据采购文件规定的评审程序、评审方法和评审标准进行独立评审。评审专家发现采购文件内容违反国家有关强制性规定或者采购文件存在歧义、重大缺陷导致评审工作无法进行时，应当停止评审并向采购人或者采购代理机构书面说明情况。评审专家应当配合答复供应商的询问、质疑和投诉等事项，不得泄露评审文件、评审情况和在评审过程中获悉的商业秘密。评审专家发现供应商具有行贿、提供虚假材料或者串通等违法行为的，应当及时向财政部门报告。评审专家在评审过程中受到非法干预的，应当及时向财政、监察等部门举报。"⟩
    methods := [.literal, .systematic]
    conclusion := "停止报告与拒绝配合的影响；停止须向采购人或代理机构书面说明，供应商违法向财政部门（不限层级）报告，非法干预向财政、监察等部门举报"
    scopeNote := "仅剩判断：是否客观、公正、审慎独立评审，采购文件是否违反强制性规定或存在歧义、重大缺陷并导致无法进行，供应商违法与非法干预的事实，是否“及时”；“等”部门以外的举报对象返回待人工"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 29, "条文"⟩,
      "申请人或评审专家有下列情形的，列入不良行为记录：（一）未按照采购文件规定的评审程序、评审方法和评审标准进行独立评审；（二）泄露评审文件、评审情况；（三）与供应商存在利害关系未回避；（四）收受采购人、采购代理机构、供应商贿赂或者获取其他不正当利益；（五）提供虚假申请材料；（六）拒不履行配合答复供应商询问、质疑、投诉等法定义务；（七）以评审专家身份从事有损政府采购公信力的活动。"⟩, .relatedProvision, "七项不良行为与解聘联动；提供虚假申请材料的记录三年内阻却再次申请"⟩] }
  (
    @RuleGauge.Contest.adverseRecord,
    @RuleGauge.Contest.expertMustStop,
    @RuleGauge.Contest.expertReports)

@[legal_model] def ruleCK198011 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 11, "条文"⟩,
      "评审专家存在以下情形之一的，省级以上人民政府财政部门应当将其解聘：（一）不符合本办法第六条规定条件；（二）本人申请不再担任评审专家；（三）存在本办法第二十九条规定的不良行为记录；（四）受到刑事处罚。"⟩
    methods := [.literal, .systematic]
    conclusion := "资格消失申请退出不良记录刑罚；须由省级以上财政部门解聘；年满70周岁（非稀缺专业）即出现解聘情形"
    scopeNote := "仅剩判断：各解聘情形的事实认定（如是否仍身体健康、是否受到刑事处罚）；没有第11条情形而解聘的，第11条未写是否穷尽，返回待人工；与第6条（六）的衔接问题见 old_record_appoint_then_dismiss：只对不属第6条（一）“不良信用记录”的旧记录成立；申请时已满三年的旧记录默认不计入第11条（三）（律师清单第80条待确认），但第29条（四）（五）类旧记录是否构成第6条（一）不设期限的“不良信用记录”由律师认定，代码返回待核（dismissalGroundK）；无日期的 dismissExpert 只接收仍计入的记录" }
  @RuleGauge.Contest.dismissExpert

@[legal_model] def ruleCK198013 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 13, "条文"⟩,
      "技术复杂、专业性强的采购项目，通过随机方式难以确定合适评审专家的，经主管预算单位同意，采购人可以自行选定相应专业领域的评审专家。自行选定评审专家的，应当优先选择本单位以外的评审专家。"⟩
    methods := [.literal, .systematic]
    conclusion := "复杂专业难抽审批和领域；只有采购人可自行选定，须主管预算单位同意，有合适外单位人选时不得选本单位人员"
    scopeNote := "仅剩判断：是否技术复杂、专业性强，随机方式是否难以确定合适专家，本单位以外是否有合适人选" }
  @RuleGauge.Contest.selfSelection

@[legal_model] def ruleCK198003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 3, "条文"⟩,
      "评审专家实行统一标准、管用分离、随机抽取的管理原则。"⟩
    methods := [.literal, .systematic]
    conclusion := "随机抽取与例外分支；管用分离由选聘解聘（财政）与抽取选定（采购人、代理机构）的主体分配体现"
    scopeNote := "仅剩判断：统一标准的具体内容（由财政部另定，未导入）、抽取是否真正随机"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 12, "条文"⟩,
      "采购人或者采购代理机构应当从省级以上人民政府财政部门设立的评审专家库中随机抽取评审专家。评审专家库中相关专家数量不能保证随机抽取需要的，采购人或者采购代理机构可以推荐符合条件的人员，经审核选聘入库后再随机抽取使用。"⟩, .relatedProvision, "库内随机与不足时先审核入库再抽取；抽取主体、库的层级、入库先于抽取；库内人数少于需要人数必属不足"⟩] }
  @RuleGauge.Contest.properDraw

@[legal_model] def ruleCK198014 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 14, "条文"⟩,
      "除采用竞争性谈判、竞争性磋商方式采购，以及异地评审的项目外，采购人或者采购代理机构抽取评审专家的开始时间原则上不得早于评审活动开始前２个工作日。"⟩
    methods := [.literal, .systematic]
    conclusion := "通常提前不超两工作日及三例外；锚点为评审日前第2个工作日，越晚抽取越不会提前"
    scopeNote := "仅剩判断：“原则上”之外的正当例外、是否属异地评审；同日内先后按日不分（时刻另核）"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 21, "条文"⟩,
      "采购人或者采购代理机构应当于评审活动结束后５个工作日内，在政府采购信用评价系统中记录评审专家的职责履行情况。评审专家可以在政府采购信用评价系统中查询本人职责履行情况记录，并就有关情况作出说明。省级以上人民政府财政部门可根据评审专家履职情况等因素设置阶梯抽取概率。"⟩, .relatedProvision, "五工作日履职记录；期限末日为结束后第5个工作日"⟩,
      ⟨⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 22, "条文"⟩,
      "评审专家应当于评审活动结束后５个工作日内，在政府采购信用评价系统中记录采购人或者采购代理机构的职责履行情况。"⟩, .relatedProvision, "专家对采购人或代理的记录；期限末日为结束后第5个工作日，义务主体与第21条相反"⟩] }
  (
    @RuleGauge.Contest.elapsedWork,
    @RuleGauge.Contest.drawAnchor,
    @RuleGauge.Contest.drawTime)

@[legal_model] def ruleCK198021 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 21, "条文"⟩,
      "采购人或者采购代理机构应当于评审活动结束后５个工作日内，在政府采购信用评价系统中记录评审专家的职责履行情况。评审专家可以在政府采购信用评价系统中查询本人职责履行情况记录，并就有关情况作出说明。省级以上人民政府财政部门可根据评审专家履职情况等因素设置阶梯抽取概率。"⟩
    methods := [.literal, .systematic]
    conclusion := "五工作日履职记录；期限末日为结束后第5个工作日"
    scopeNote := "仅剩判断：履职记录内容是否真实客观；阶梯抽取概率是否设置、如何设置属省级财政“可以”裁量"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 22, "条文"⟩,
      "评审专家应当于评审活动结束后５个工作日内，在政府采购信用评价系统中记录采购人或者采购代理机构的职责履行情况。"⟩, .relatedProvision, "专家对采购人或代理的记录；期限末日为结束后第5个工作日，义务主体与第21条相反"⟩] }
  (
    @RuleGauge.Contest.onWorkTime,
    @RuleGauge.Contest.recordWithinFive,
    @RuleGauge.Contest.mutualRecord)

@[legal_model] def ruleCK198016 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 16, "条文"⟩,
      "评审专家与参加采购活动的供应商存在下列利害关系之一的，应当回避：（一）参加采购活动前三年内，与供应商存在劳动关系，或者担任过供应商的董事、监事，或者是供应商的控股股东或实际控制人；（二）与供应商的法定代表人或者负责人有夫妻、直系血亲、三代以内旁系血亲或者近姻亲关系；（三）与供应商有其他可能影响政府采购活动公平、公正进行的关系。评审专家发现本人与参加采购活动的供应商有利害关系的，应当主动提出回避。采购人或者采购代理机构发现评审专家与参加采购活动的供应商有利害关系的，应当要求其回避。除本办法第十三条规定的情形外，评审专家对本单位的政府采购项目只能作为采购人代表参与评审活动。各级财政部门政府采购监督管理工作人员，不得作为评审专家参与政府采购项目的评审活动。"⟩
    methods := [.literal, .systematic]
    conclusion := "回避本单位例外与财政监督人员限制；（一）项三年窗口按关系结束日与参加日计算；专家与采购人、代理机构的回避义务分别判定"
    scopeNote := "仅剩判断：（三）项“其他可能影响公平、公正的关系”、近姻亲范围、专家或采购人是否“发现”利害关系；关系恰满三年当日原文未定：默认按民法典第201、202条仍在“前三年内”须回避（律师清单第103条待确认），`onDay := .pending` 时返回待人工"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 27, "条文"⟩,
      "评审专家未按照采购文件规定的评审程序、评审方法和评审标准进行独立评审或者泄露评审文件、评审情况的，由财政部门给予警告，并处２０００元以上２万元以下的罚款；影响中标、成交结果的，处２万元以上５万元以下的罚款，禁止其参加政府采购评审活动。评审专家与供应商存在利害关系未回避的，处２万元以上５万元以下的罚款，禁止其参加政府采购评审活动。评审专家收受采购人、采购代理机构、供应商贿赂或者获取其他不正当利益，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，处２万元以上５万元以下的罚款，禁止其参加政府采购评审活动。评审专家有上述违法行为的，其评审意见无效；有违法所得的，没收违法所得；给他人造成损失的，依法承担民事责任。"⟩, .relatedProvision, "衔接条例75意见无效没收与致损；警告、罚款档次与禁止评审联动，罚款须在法定幅度内"⟩] }
  (
    @RuleGauge.Contest.recusalRequired,
    @RuleGauge.Contest.asExpert,
    @RuleGauge.Contest.expertAssessment)

@[legal_model] def ruleCK198017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 17, "条文"⟩,
      "出现评审专家缺席、回避等情形导致评审现场专家数量不符合规定的，采购人或者采购代理机构应当及时补抽评审专家，或者经采购人主管预算单位同意自行选定补足评审专家。无法及时补足评审专家的，采购人或者采购代理机构应当立即停止评审工作，妥善保存采购文件，依法重新组建评标委员会、谈判小组、询价小组、磋商小组进行评审。"⟩
    methods := [.literal, .systematic]
    conclusion := "不足时补抽或获批选定及停止保存重组；补足选定不需第13条条件、代理机构也可；按采购方式确定重组的小组"
    scopeNote := "仅剩判断：能否“及时”补抽或补足、是否“妥善”保存；两种补足方式同时可行时原文无先后（已有 fillVacancy 只展示补抽）" }
  @RuleGauge.Contest.fillVacancy

@[legal_model] def ruleCK198015 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 15, "条文"⟩,
      "采购人或者采购代理机构应当在评审活动开始前宣布评审工作纪律，并将记载评审工作纪律的书面文件作为采购文件一并存档。"⟩
    methods := [.literal, .systematic]
    conclusion := "评审开始前宣布纪律（严格先于开始时点）及书面存档；纪律文件作为采购文件适用法第42条15年保存、期内销毁落入法第76条"
    scopeNote := "仅剩判断：书面文件是否完整记载评审工作纪律、宣布与存档的事实" }
  @RuleGauge.Contest.disciplineRecorded

@[legal_model] def ruleCK198019 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 19, "条文"⟩,
      "评审专家应当在评审报告上签字，对自己的评审意见承担法律责任。对需要共同认定的事项存在争议的，按照少数服从多数的原则做出结论。对评审报告有异议的，应当在评审报告上签署不同意见并说明理由，否则视为同意评审报告。"⟩
    methods := [.literal, .systematic]
    conclusion := "全员签字、少数服从多数、签署不同意见并说明理由否则视为同意"
    scopeNote := "仅剩判断：哪些属“需要共同认定的事项”；平票时原文无结论（条文空档，返回待人工）" }
  @RuleGauge.Contest.assents

@[legal_model] def ruleCK198020 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 20, "条文"⟩,
      "评审专家名单在评审结果公告前应当保密。评审活动完成后，采购人或者采购代理机构应当随中标、成交结果一并公告评审专家名单，并对自行选定的评审专家做出标注。各级财政部门、采购人和采购代理机构有关工作人员不得泄露评审专家的个人情况。"⟩
    methods := [.literal, .systematic]
    conclusion := "公告前保密及自选标注；名单须与结果同一时点公告，先公开或事后补发都不合规"
    scopeNote := "仅剩判断：哪些属专家“个人情况”、是否泄露的事实" }
  @RuleGauge.Contest.expertDisclosure

@[legal_model] def ruleCK198023 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 23, "条文"⟩,
      "集中采购目录内的项目，由集中采购机构支付评审专家劳务报酬；集中采购目录外的项目，由采购人支付评审专家劳务报酬。"⟩
    methods := [.literal, .systematic]
    conclusion := "目录内集中采购机构、目录外采购人支付，其他主体不得支付"
    scopeNote := "仅剩判断：项目是否属集中采购目录（品目归属认定）" }
  @RuleGauge.Contest.expertPayer

@[legal_model] def ruleCK198024 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 24, "条文"⟩,
      "省级人民政府财政部门应当根据实际情况，制定本地区评审专家劳务报酬标准。中央预算单位参照本单位所在地或评审活动所在地标准支付评审专家劳务报酬。"⟩
    methods := [.literal, .systematic]
    conclusion := "中央预算单位参照本单位所在地或评审所在地标准：实付额落在两地之一标准允许的范围内（定额、上限、区间由外部表给出）为合规"
    scopeNote := "仅剩判断：各省标准的形式与数额（定额/上限/区间，未导入）及是否“根据实际情况”制定、按评审时长等计算的实际应付额；“参照”是否允许超出两地标准范围原文未明，本项目读作不允许；地方预算单位适用哪地标准原文未明（条文空档，返回待人工）" }
  @RuleGauge.Contest.centralRate

@[legal_model] def ruleCK198026 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 26, "条文"⟩,
      "评审专家未完成评审工作擅自离开评审现场，或者在评审活动中有违法违规行为的，不得获取劳务报酬和报销异地评审差旅费。评审专家以外的其他人员不得获取评审劳务报酬。"⟩
    methods := [.literal, .systematic]
    conclusion := "擅离违法违规及非专家报酬限制"
    scopeNote := "仅剩判断：是否“擅自”离开、是否“未完成评审工作”、评审活动中是否有违法违规行为；评审专家以外人员的差旅本办法未规定" }
  @RuleGauge.Contest.remuneration

@[legal_model] def ruleCK198025 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 25, "条文"⟩,
      "评审专家参加异地评审的，其往返的城市间交通费、住宿费等实际发生的费用，可参照采购人执行的差旅费管理办法相应标准向采购人或集中采购机构凭据报销。"⟩
    methods := [.literal, .systematic]
    conclusion := "异地凭据与消极要件；报销额为有凭据各项在采购人差旅标准内的实际额之和，向采购人或集中采购机构报销"
    scopeNote := "仅剩判断：费用是否“实际发生”、“等”字之外的其他费用可否报销、采购人差旅标准数额（外部表）"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 26, "条文"⟩,
      "评审专家未完成评审工作擅自离开评审现场，或者在评审活动中有违法违规行为的，不得获取劳务报酬和报销异地评审差旅费。评审专家以外的其他人员不得获取评审劳务报酬。"⟩, .relatedProvision, "擅离违法违规及非专家报酬限制"⟩] }
  @RuleGauge.Contest.travelClaim

@[legal_model] def ruleCK198027 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 27, "条文"⟩,
      "评审专家未按照采购文件规定的评审程序、评审方法和评审标准进行独立评审或者泄露评审文件、评审情况的，由财政部门给予警告，并处２０００元以上２万元以下的罚款；影响中标、成交结果的，处２万元以上５万元以下的罚款，禁止其参加政府采购评审活动。评审专家与供应商存在利害关系未回避的，处２万元以上５万元以下的罚款，禁止其参加政府采购评审活动。评审专家收受采购人、采购代理机构、供应商贿赂或者获取其他不正当利益，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，处２万元以上５万元以下的罚款，禁止其参加政府采购评审活动。评审专家有上述违法行为的，其评审意见无效；有违法所得的，没收违法所得；给他人造成损失的，依法承担民事责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "衔接条例75意见无效没收与致损；警告、罚款档次与禁止评审联动，罚款须在法定幅度内"
    scopeNote := "仅剩判断：是否未独立评审或泄露、是否“影响中标、成交结果”、是否构成犯罪、幅度内的具体罚款数额；影响结果时是否并处警告原文未明（返回待人工）；多款竞合是否分别处罚原文未写，沿用已有模型只取较高一档" }
  @RuleGauge.Contest.expertLiabilities

end RuleGauge.Sources.Contest.Experts

-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Liability
namespace RuleGauge.Contest

/-- Each checklist applies only after the responsible actor and the duty
have been identified. The facts below are individual documentary checks. -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Control where
  | law | scope | method | procedure | competence | performance | ethics
  | price | savings | quality | reputation | misconduct | policy | drafting | answers
  | internal | provincialExtras | budget | assets | technology | service
  | decisions | execution | mutualCheck | roleClarity | training | appointment | skills
  | periodicReports | auditAccess | investigationTruth | filesProvided
  | dynamicRoster | recordService | reportService | creditEntry | recordMisconduct
  | publishStandard | publishResult | properMedia | annualReview
  | contact | channel | address | phone | archive | sealed | facts | lawGrounds
  | date | parties | remedy | reconsideration | court | jurisdiction | deadline
  | receipt | project | issues | complainRight | respondent | response | serviceProof
  | witnessNotice | transcript | confirmation | copies | independent | governmentDuty
  deriving Repr, DecidableEq

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Checklist where
  | supervision | centreAssessment | qualification | separation | standards
  | procurement | investigation | roster | rosterFeedback | credit | results
  | objectionChannel | complaintChannel | replyLetter | hearing | decisionLetter
  | publication | retention | audit
  deriving Repr, DecidableEq

/-- Documentary checklists. `.supervision` is GPL-059 para. 2 (一)–(三): laws and rules;
scope, method, procedure; 职业素质 (`.competence`) and 专业技能 (`.skills`). 已修正：原清单缺
（三）"专业技能"，且多出第62条的考核项（工作实绩 `.performance`、职业道德 `.ethics`）。 -/
@[legal_model] def required : Checklist → List Control
  | .supervision => [.law,.scope,.method,.procedure,.competence,.skills]
  | .centreAssessment => [.price,.savings,.quality,.reputation,.misconduct,.policy,.drafting,
      .method,.procedure,.answers,.internal,.provincialExtras,.periodicReports]
  | .qualification => [.competence,.skills,.appointment,.training,.performance,.ethics]
  | .separation => [.internal,.decisions,.execution,.mutualCheck,.roleClarity]
  | .standards => [.budget,.assets,.technology,.service]
  | .procurement => [.method,.procedure]
  | .investigation => [.investigationTruth,.filesProvided]
  | .roster => [.dynamicRoster]
  | .rosterFeedback => [.recordService,.reportService]
  | .credit => [.recordMisconduct,.creditEntry]
  | .results => [.publishStandard,.publishResult]
  | .objectionChannel => [.channel,.contact,.phone,.address]
  | .complaintChannel => [.channel,.contact,.phone,.address,.properMedia]
  | .replyLetter => [.parties,.receipt,.project,.issues,.response,.facts,.lawGrounds,
      .complainRight,.respondent,.date]
  | .hearing => [.witnessNotice,.transcript,.confirmation]
  | .decisionLetter => [.sealed,.parties,.facts,.remedy,.lawGrounds,.reconsideration,
      .jurisdiction,.deadline,.court,.date]
  | .publication => [.serviceProof,.properMedia,.publishResult]
  | .retention => [.archive,.auditAccess]
  | .audit => [.auditAccess]

@[legal_model] def findings (k : Checklist) (recorded : List Control) : List Control :=
  (required k).filter fun item => decide (item ∉ recorded)

theorem missing_iff (k : Checklist) (rs : List Control) (item : Control) :
    item ∈ findings k rs ↔ item ∈ required k ∧ item ∉ rs := by
  simp [findings]

theorem adding_evidence (k : Checklist) (rs extra : List Control) (i : Control)
    (h : i ∈ findings k (rs ++ extra)) : i ∈ findings k rs := by
  simp [missing_iff] at *
  exact ⟨h.1,h.2.1⟩

theorem complete_iff (k : Checklist) (rs : List Control) :
    findings k rs = [] ↔ ∀ item ∈ required k, item ∈ rs := by
  simp [findings,List.filter_eq_nil_iff]

@[legal_model] def separated (handlers examiners acceptors : List Nat) : Bool :=
  handlers.all (fun n => decide (n ∉ examiners ∧ n ∉ acceptors))

theorem handlers_separate (hs es as : List Nat) :
    separated hs es as = true ↔ ∀ n ∈ hs, n ∉ es ∧ n ∉ as := by
  simp [separated]

@[legal_model] def institutionalConflict (createdCenter joinedProcurement subordinate interested : Bool) :=
  createdCenter || joinedProcurement || subordinate || interested

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Report where
  | none | requireCorrection | proposeCorrection | notifyFinance | notifyPurchaserFinance
  deriving Repr, DecidableEq

@[legal_model] def escalate (buyerObserved observed refusal : Bool) : Report :=
  if !observed then .none
  else if buyerObserved then (if refusal then .notifyFinance else .requireCorrection)
  else (if refusal then .notifyPurchaserFinance else .proposeCorrection)

theorem reciprocal_escalation (observer : Bool) :
    escalate observer true true = if observer then .notifyFinance else .notifyPurchaserFinance := by
  simp [escalate]

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Inspector where
  | finance | audit | oversight | other
  deriving Repr, DecidableEq

@[legal_model] structure Powers where
  inspect : Bool
  copyUnderReg64 : Bool
  notifyFinance : Bool
  deriving Repr, DecidableEq

@[legal_model] def powers (who : Inspector) (mandate found : Bool) : Powers :=
  ⟨mandate,mandate && decide (who = .finance),mandate && found && decide (who ≠ .finance)⟩

theorem copy_gate (who : Inspector) (m f : Bool) :
    (powers who m f).copyUnderReg64 = true ↔ m = true ∧ who = .finance := by
  simp [powers]

/-- No supplier-status prerequisite on the separate reporting route. -/
@[legal_model] def reportDestination (withinDuty : Bool) : String :=
  if withinDuty then "handlePromptly" else "identifyResponsibleAuthority"

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive CommitteeAct where
  | privateContact | incompatibleClarification (article51 : Bool) | bias
  | jointSubjectiveScoring | absence (disrupted : Bool)
  | copiedOrRemoved | otherBreach
  deriving Repr

@[legal_model] def committeeBreach : CommitteeAct → Bool
  | .incompatibleClarification except51 => !except51
  | .absence disrupted => disrupted
  | _ => true

@[legal_model] def opinionVoid62 (act : CommitteeAct) : Bool :=
  match act with
  | .copiedOrRemoved | .otherBreach => false
  | x => committeeBreach x

@[legal_model] structure Discipline where
  correction : Bool
  warning : Bool
  record : Bool
  deriving Repr, DecidableEq

@[legal_model] def committee (a : CommitteeAct) (serious : Bool) : Discipline :=
  let b := committeeBreach a
  ⟨b,b && serious,b && serious⟩

theorem opinion_requires_breach (a : CommitteeAct) (h : opinionVoid62 a = true) :
    committeeBreach a = true := by
  cases a <;> simp_all [opinionVoid62,committeeBreach]

theorem copied_distinction :
    (committee .copiedOrRemoved true).record = true ∧ opinionVoid62 .copiedOrRemoved = false := by
  decide +kernel

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive PublicFailure where
  | centralRequired (delegated : Bool) | missingPublication (standard result : Bool)
  | marketBarrier | designatedSupplier | falseAssessment | noPeriodicAssessment
  | centerMisreport | failureOfDuty | improperSupervision | unansweredComplaint
  | purchasingConflict (recused : Bool)
  deriving Repr

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Action where
  | noTrigger | correct | correctAndDiscipline | haltFundingAndDiscipline
  | correctNotifyDiscipline | staffDiscipline | staffAndCriminalProcedure
  | warnFine (amount : Band) | fineNotify (amount : Band) (revoke : Bool)
  | prohibited | judicialReferral
  deriving DecidableEq, Repr

/-- 注意：`.missingPublication` 一支不看采购是否已完成，采购结果在完成前就算未公布；
GPL-063、075 只要求完成后公布结果。判定请用 `Formal.ContestCore.breach75`
（差异见 `existing75_ignores_completion`）。本定义保留供其他条文与对比定理使用。 -/
@[legal_model] def publicAction (act : PublicFailure) (refused serious crime : Bool) : Action :=
  match act with
  | .centralRequired delegated =>
    if delegated then .noTrigger else if refused then .haltFundingAndDiscipline else .correct
  | .missingPublication s r => if s && r then .noTrigger else .correctAndDiscipline
  | .designatedSupplier => .prohibited
  | .marketBarrier => if refused then .correctAndDiscipline else .correct
  | .falseAssessment | .noPeriodicAssessment => .correctNotifyDiscipline
  | .centerMisreport => .fineNotify ⟨20000,200000⟩ serious
  | .failureOfDuty | .improperSupervision =>
    if crime then .staffAndCriminalProcedure else .staffDiscipline
  | .unansweredComplaint => .staffDiscipline
  | .purchasingConflict recused => if recused then .noTrigger else .warnFine ⟨2000,20000⟩

theorem funding_gate (d r s c : Bool) :
    publicAction (.centralRequired d) r s c = .haltFundingAndDiscipline ↔
      d = false ∧ r = true := by
  cases d <;> cases r <;> simp [publicAction]

-- 可能的问题：超过30个工作日才作出的决定返回 none，法第81条"逾期未作处理"可能也应涵盖；另一读法见 Deepen.ContestLaw.overdue81（late_decision81），待律师确认
@[legal_model] def lateComplaintAction (cal : Calendar) (received today : Nat) (sp : List Interval)
    (decision : Option Nat) : Option Action :=
  if furtherReview cal received today sp decision false = .reliefAvailable then
    some (publicAction .unansweredComplaint false false false)
  else none

theorem overdue_action (cal : Calendar) (received today d : Nat) (sp : List Interval)
    (h : due cal received .decision sp = some d) (late : d < today) :
    lateComplaintAction cal received today sp none = some .staffDiscipline := by
  simp [lateComplaintAction,overdue_relief cal received today d sp h late,publicAction]

/-- Separate subject-specific triggers. Consequences are not accumulated
as several fines when one event has several legal descriptions. -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Conduct where
  | noPlan | evadedOpen | outsideList | contractMismatch | excessAddition (base extra : Nat)
  | changedContract | noContractAnnouncement | noFiling
  | wrongMethod | noInfo | ignoredPolicy | unclearNeed (acceptanceBlocked loss : Bool)
  | improperExpert | interference | pointsMismatch | lateReply | changedScores | noAcceptance
  | noSeparation | delegatedCentral | forProfit
  | defectiveDemand | benefit | lateAward | unreasonableSigning
  | unauthorizedAgency | minimumPrice | wrongQualification | filePrice | noRecording
  | stop | opening | deposit | reassessment | leakedBidders | lostRecords | other87
  | refusedLetter (inTime : Bool) | noReply | dishonestReply (canExplain : Bool) | noCooperation
  deriving Repr, DecidableEq

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Source where
  | noTrigger | reg67 | reg68 | reg69 | tender77 | tender78 | complaint36
  deriving Repr, DecidableEq

/-- 两处读法选择：`.noReply` 指不予答复且未作出合理说明，进 MOF94-036（律师清单第27条建议
口径：第36条第（二）项限定语同时管"不予答复"，能合理说明的不答复不用 `.noReply` 表示，见
`Formal.ContestCore.trigger36`、`existing36_ignores_explanation`）；`.improperExpert` 只对应条例第68条
第（五）项"未依法抽取专家"，198号第30条其他情形用 `Formal.ContestSpecial.art30Basis`。 -/
@[legal_model] def source : Conduct → Source
  | .noPlan | .evadedOpen | .outsideList | .contractMismatch | .changedContract
  | .noContractAnnouncement | .noFiling => .reg67
  | .excessAddition b n => if b < 10*n then .reg67 else .noTrigger
  | .unclearNeed blocked loss => if blocked || loss then .reg68 else .noTrigger
  | .wrongMethod | .noInfo | .ignoredPolicy | .improperExpert | .interference | .pointsMismatch
  | .lateReply | .changedScores | .noAcceptance => .reg68
  | .noSeparation | .delegatedCentral | .forProfit => .reg69
  | .defectiveDemand | .benefit | .lateAward | .unreasonableSigning => .tender77
  | .unauthorizedAgency | .minimumPrice | .wrongQualification | .filePrice | .noRecording
  | .stop | .opening | .deposit | .reassessment | .leakedBidders | .lostRecords | .other87 => .tender78
  | .refusedLetter t => if t then .complaint36 else .noTrigger
  | .dishonestReply explanation => if explanation then .noTrigger else .complaint36
  | .noReply | .noCooperation => .complaint36

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Office where
  | buyer | agent | center
  deriving Repr, DecidableEq

@[legal_model] structure OfficeEffect where
  correct : Bool
  warn : Bool
  disciplineAndNotify : Bool
  confiscate : Bool
  fine : Fine
  referral : Bool
  deriving Repr, DecidableEq

@[legal_model] def officeEffect (role : Office) (act : Conduct) (gain : Nat) (serious suspected : Bool) :
    Option OfficeEffect :=
  let buyer := decide (role = .buyer)
  match source act with
  | .noTrigger => none
  | .reg67 => if buyer then some ⟨true,true,true,false,.none,false⟩ else none
  | .reg68 => some ⟨true,true,true,false,.optionalCap 100000,false⟩
  | .reg69 => if role = .center then some ⟨true,true,true,gain > 0,.none,false⟩ else none
  | .tender77 =>
    if buyer then some ⟨true,serious,serious,false,.none,suspected⟩ else none
  | .tender78 => some ⟨true,serious,serious,!buyer && gain > 0,
      if buyer then .none else .optionalCap (agencyCap gain),false⟩
  | .complaint36 => some ⟨true,serious,serious,false,.none,false⟩

theorem addition_threshold (b extra : Nat) :
    source (.excessAddition b extra) = .reg67 ↔ b < 10*extra := by
  simp [source]

theorem agency_only (g : Nat) (s c : Bool) :
    (officeEffect .buyer .minimumPrice g s c).map OfficeEffect.fine = some .none ∧
    (officeEffect .agent .minimumPrice g s c).map OfficeEffect.fine =
      some (.optionalCap (agencyCap g)) := by
  simp [officeEffect,source]

@[legal_model] def oversightReferral (misconduct suspected : Bool) : Bool := misconduct && suspected

theorem suspicion_needed (m s : Bool) :
    oversightReferral m s = true ↔ m = true ∧ s = true := by simp [oversightReferral]

end RuleGauge.Contest

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Contest.Oversight

@[legal_model] def ruleCK198004 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 4, "条文"⟩,
      "财政部负责制定全国统一的评审专家专业分类标准和评审专家库建设标准，建设管理国家评审专家库。省级人民政府财政部门负责建设本地区评审专家库并实行动态管理，与国家评审专家库互联互通、资源共享。各级人民政府财政部门依法履行对评审专家的监督管理职责。"⟩
    methods := [.literal, .systematic]
    conclusion := "动态管理检查项；国家库由财政部、地方库由省级财政建，只有省级以上所建库可供第12条抽取"
    scopeNote := "仅剩判断：动态管理是否到位、与国家库是否互联互通资源共享、各级财政部门是否依法履行监督职责"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 59, "条文"⟩,
      "政府采购监督管理部门应当加强对政府采购活动及集中采购机构的监督检查。监督检查的主要内容是：（一）有关政府采购的法律、行政法规和规章的执行情况；（二）采购范围、采购方式和采购程序的执行情况；（三）政府采购人员的职业素质和专业技能。"⟩, .companionNorm, "监督检查对象(采购活动及集中采购机构)与三项主要内容"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 61, "条文"⟩,
      "集中采购机构应当建立健全内部监督管理制度。采购活动的决策和执行程序应当明确，并相互监督、相互制约。经办采购的人员与负责采购合同审核、验收人员的职责权限应当明确，并相互分离。"⟩, .companionNorm, "经办与审核验收岗位分离；未分离转条例第69条(一)(仅集中采购机构，警告无情节门槛)"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 62, "条文"⟩,
      "集中采购机构的采购人员应当具有相关职业素质和专业技能，符合政府采购监督管理部门规定的专业岗位任职要求。集中采购机构对其工作人员应当加强教育和培训；对采购人员的专业水平、工作实绩和职业道德状况定期进行考核。采购人员经考核不合格的，不得继续任职。"⟩, .companionNorm, "考核三项(专业水平、工作实绩、职业道德)；考核不合格后不得继续任职"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 63, "条文"⟩,
      "政府采购项目的采购标准应当公开。采用本法规定的采购方式的，采购人在采购活动完成后，应当将采购结果予以公布。"⟩, .companionNorm, "标准公开；结果在采购活动完成后公布，与条例第43条两个工作日公告衔接"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 64, "条文"⟩,
      "采购人必须按照本法规定的采购方式和采购程序进行采购。任何单位和个人不得违反本法规定，要求采购人或者采购工作人员向其指定的供应商进行采购。"⟩, .companionNorm, "采购方式程序违法经条例第68条(一)转法第71条；指定供应商禁令；行政机关或授权组织滥用行政权力指定的，按反垄断法（2022）第39、61条由上级机关责令改正、处分责任人员"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 65, "条文"⟩,
      "政府采购监督管理部门应当对政府采购项目的采购活动进行检查，政府采购当事人应当如实反映情况，提供有关材料。"⟩, .companionNorm, "检查配合义务；采购人代理机构拒绝→第71条、虚假→第72条，供应商两者均→第77条"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 66, "条文"⟩,
      "政府采购监督管理部门应当对集中采购机构的采购价格、节约资金效果、服务质量、信誉状况、有无违法行为等事项进行考核，并定期如实公布考核结果。"⟩, .companionNorm, "五项考核事项及定期如实公布；未做转第82条第1款"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 68, "条文"⟩,
      "审计机关应当对政府采购进行审计监督。政府采购监督管理部门、政府采购各当事人有关政府采购活动，应当接受审计机关的审计监督。"⟩, .companionNorm, "审计对象(监管部门与各当事人)；发现违法通报财政"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 59, "条文"⟩,
      "政府采购法第六十三条所称政府采购项目的采购标准，是指项目采购所依据的经费预算标准、资产配置标准和技术、服务标准等。"⟩, .companionNorm, "采购标准构成"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 60, "条文"⟩,
      "除政府采购法第六十六条规定的考核事项外，财政部门对集中采购机构的考核事项还包括：（一）政府采购政策的执行情况；（二）采购文件编制水平；（三）采购方式和采购程序的执行情况；（四）询问、质疑答复情况；（五）内部监督管理制度建设及执行情况；（六）省级以上人民政府财政部门规定的其他事项。财政部门应当制定考核计划，定期对集中采购机构进行考核，考核结果有重要情况的，应当向本级人民政府报告。"⟩, .companionNorm, "附加考核项"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 62, "条文"⟩,
      "省级以上人民政府财政部门应当对政府采购评审专家库实行动态管理，具体管理办法由国务院财政部门制定。采购人或者采购代理机构应当对评审专家在政府采购活动中的职责履行情况予以记录，并及时向财政部门报告。"⟩, .companionNorm, "动态库及履职记录反馈"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 63, "条文"⟩,
      "各级人民政府财政部门和其他有关部门应当加强对参加政府采购活动的供应商、采购代理机构、评审专家的监督管理，对其不良行为予以记录，并纳入统一的信用信息平台。"⟩, .companionNorm, "不良行为记录及信用平台"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 7, "条文"⟩,
      "采购人、采购代理机构应当在采购文件中载明接收质疑函的方式、联系部门、联系电话和通讯地址等信息。县级以上财政部门应当在省级以上财政部门指定的政府采购信息发布媒体公布受理投诉的方式、联系部门、联系电话和通讯地址等信息。"⟩, .companionNorm, "收件方式联系部门电话地址与媒体"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 24, "条文"⟩,
      "财政部门依法进行调查取证时，投诉人、被投诉人以及与投诉事项有关的单位及人员应当如实反映情况，并提供财政部门所需要的相关材料。"⟩, .companionNorm, "如实反映和提交材料"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 33, "条文"⟩,
      "财政部门作出处理决定，应当制作投诉处理决定书，并加盖公章。投诉处理决定书应当包括下列内容：（一）投诉人和被投诉人的姓名或者名称、通讯地址等；（二）处理决定查明的事实和相关依据，具体处理决定和法律依据；（三）告知相关当事人申请行政复议的权利、行政复议机关和行政复议申请期限，以及提起行政诉讼的权利和起诉期限；（四）作出处理决定的日期。"⟩, .companionNorm, "公章当事人事实结论和救济告知"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 35, "条文"⟩,
      "财政部门应当建立投诉处理档案管理制度，并配合有关部门依法进行的监督检查。"⟩, .companionNorm, "档案及配合检查"⟩] }
  @RuleGauge.Contest.required

@[legal_model] def ruleGPL059 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 59, "条文"⟩,
      "政府采购监督管理部门应当加强对政府采购活动及集中采购机构的监督检查。监督检查的主要内容是：（一）有关政府采购的法律、行政法规和规章的执行情况；（二）采购范围、采购方式和采购程序的执行情况；（三）政府采购人员的职业素质和专业技能。"⟩
    methods := [.literal, .systematic]
    conclusion := "监督检查对象(采购活动及集中采购机构)与三项主要内容"
    scopeNote := "仅剩判断：各项执行情况是否合规、检查是否“加强”"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 62, "条文"⟩,
      "集中采购机构的采购人员应当具有相关职业素质和专业技能，符合政府采购监督管理部门规定的专业岗位任职要求。集中采购机构对其工作人员应当加强教育和培训；对采购人员的专业水平、工作实绩和职业道德状况定期进行考核。采购人员经考核不合格的，不得继续任职。"⟩, .relatedProvision, "考核三项(专业水平、工作实绩、职业道德)；考核不合格后不得继续任职"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 66, "条文"⟩,
      "政府采购监督管理部门应当对集中采购机构的采购价格、节约资金效果、服务质量、信誉状况、有无违法行为等事项进行考核，并定期如实公布考核结果。"⟩, .relatedProvision, "五项考核事项及定期如实公布；未做转第82条第1款"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 7, "条文"⟩,
      "采购人、采购代理机构应当在采购文件中载明接收质疑函的方式、联系部门、联系电话和通讯地址等信息。县级以上财政部门应当在省级以上财政部门指定的政府采购信息发布媒体公布受理投诉的方式、联系部门、联系电话和通讯地址等信息。"⟩, .companionNorm, "收件方式联系部门电话地址与媒体"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 24, "条文"⟩,
      "财政部门依法进行调查取证时，投诉人、被投诉人以及与投诉事项有关的单位及人员应当如实反映情况，并提供财政部门所需要的相关材料。"⟩, .companionNorm, "如实反映和提交材料"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 33, "条文"⟩,
      "财政部门作出处理决定，应当制作投诉处理决定书，并加盖公章。投诉处理决定书应当包括下列内容：（一）投诉人和被投诉人的姓名或者名称、通讯地址等；（二）处理决定查明的事实和相关依据，具体处理决定和法律依据；（三）告知相关当事人申请行政复议的权利、行政复议机关和行政复议申请期限，以及提起行政诉讼的权利和起诉期限；（四）作出处理决定的日期。"⟩, .companionNorm, "公章当事人事实结论和救济告知"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 35, "条文"⟩,
      "财政部门应当建立投诉处理档案管理制度，并配合有关部门依法进行的监督检查。"⟩, .companionNorm, "档案及配合检查"⟩] }
  @RuleGauge.Contest.findings

@[legal_model] def ruleGPL061 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 61, "条文"⟩,
      "集中采购机构应当建立健全内部监督管理制度。采购活动的决策和执行程序应当明确，并相互监督、相互制约。经办采购的人员与负责采购合同审核、验收人员的职责权限应当明确，并相互分离。"⟩
    methods := [.literal, .systematic]
    conclusion := "经办与审核验收岗位分离；未分离转条例第69条(一)(仅集中采购机构，警告无情节门槛)"
    scopeNote := "仅剩判断：内部监督管理制度是否健全、决策与执行程序是否明确并相互制约、职责权限是否明确"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 69, "条文"⟩,
      "集中采购机构有下列情形之一的，由财政部门责令限期改正，给予警告，有违法所得的，并处没收违法所得，对直接负责的主管人员和其他直接责任人员依法给予处分，并予以通报：（一）内部监督管理制度不健全，对依法应当分设、分离的岗位、人员未分设、分离；（二）将集中采购项目委托其他采购代理机构采购；（三）从事营利活动。"⟩, .companionNorm, "岗位未分离转委托营利及所得"⟩] }
  @RuleGauge.Contest.separated

@[legal_model] def ruleGPL060 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 60, "条文"⟩,
      "政府采购监督管理部门不得设置集中采购机构，不得参与政府采购项目的采购活动。采购代理机构与行政机关不得存在隶属关系或者其他利益关系。"⟩
    methods := [.literal, .systematic]
    conclusion := "监管部门不设集中采购机构不参与采购；代理机构不隶属行政机关；与实施条例第12条设立主体(设区的市级以上政府)衔接"
    scopeNote := "仅剩判断：代理机构与行政机关是否存在“其他利益关系”、监管部门的行为是否属“参与采购活动”；县级政府设立中心不触本条但违实施条例第12条(定理county_centre_only_reg12)" }
  @RuleGauge.Contest.institutionalConflict

@[legal_model] def ruleGPR061 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 61, "条文"⟩,
      "采购人发现采购代理机构有违法行为的，应当要求其改正。采购代理机构拒不改正的，采购人应当向本级人民政府财政部门报告，财政部门应当依法处理。采购代理机构发现采购人的采购需求存在以不合理条件对供应商实行差别待遇、歧视待遇或者其他不符合法律、法规和政府采购政策规定内容，或者发现采购人有其他违法行为的，应当建议其改正。采购人拒不改正的，采购代理机构应当向采购人的本级人民政府财政部门报告，财政部门应当依法处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "相互发现拒改后的报告路径"
    scopeNote := "仅剩判断：对方是否有违法行为、采购需求是否以不合理条件差别或歧视对待、是否“拒不改正”；财政部门如何“依法处理”见各罚则" }
  @RuleGauge.Contest.escalate

@[legal_model] def ruleCK2004 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 4, "条文"⟩,
      "各级人民政府财政部门（以下简称财政部门）依法对代理机构从事政府采购代理业务进行监督管理。"⟩
    methods := [.literal, .systematic]
    conclusion := "财政有权监督检查"
    scopeNote := "仅剩判断：监督管理是否\"依法\"、所涉业务是否属政府采购代理业务；2号文不设层级下限，27号文年度检查限县级以上（ck2_vs_ck27_level_floor）"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 65, "条文"⟩,
      "政府采购监督管理部门应当对政府采购项目的采购活动进行检查，政府采购当事人应当如实反映情况，提供有关材料。"⟩, .companionNorm, "检查配合义务；采购人代理机构拒绝→第71条、虚假→第72条，供应商两者均→第77条"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 67, "条文"⟩,
      "依照法律、行政法规的规定对政府采购负有行政监督职责的政府有关部门，应当按照其职责分工，加强对政府采购活动的监督。"⟩, .companionNorm, "有职责的行政监督与财政职权分开；发现违法通报财政(条例第65条)；国办发〔2000〕34号三按行业和项目类别分配违法活动的监督执法（2000年部门名称）及一、二、五的指导协调、核准招标方式、暂停项目或资金、重大项目稽察"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 68, "条文"⟩,
      "审计机关应当对政府采购进行审计监督。政府采购监督管理部门、政府采购各当事人有关政府采购活动，应当接受审计机关的审计监督。"⟩, .companionNorm, "审计对象(监管部门与各当事人)；发现违法通报财政"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 69, "条文"⟩,
      "监察机关应当加强对参与政府采购活动的国家机关、国家公务员和国家行政机关任命的其他人员实施监察。"⟩, .companionNorm, "监察对象(国家机关、公务员、行政机关任命人员)；发现违法通报财政"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 64, "条文"⟩,
      "各级人民政府财政部门对政府采购活动进行监督检查，有权查阅、复制有关文件、资料，相关单位和人员应当予以配合。"⟩, .companionNorm, "财政治理部门复制权限边界"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 65, "条文"⟩,
      "审计机关、监察机关以及其他有关部门依法对政府采购活动实施监督，发现采购当事人有违法行为的，应当及时通报财政部门。"⟩, .companionNorm, "其他监督机关发现违法应通报"⟩] }
  @RuleGauge.Contest.powers

@[legal_model] def ruleGPL070 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 70, "条文"⟩,
      "任何单位和个人对政府采购活动中的违法行为，有权控告和检举，有关部门、机关应当依照各自职责及时处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "任何单位个人可控告检举；对比质疑须供应商主张自身受损、投诉须先质疑"
    scopeNote := "仅剩判断：“及时处理”（法未定期限）、各部门职责划分（外部输入）" }
  @RuleGauge.Contest.reportDestination

@[legal_model] def ruleMOF87081 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 81, "条文"⟩,
      "评标委员会成员有本办法第六十二条所列行为之一的，由财政部门责令限期改正；情节严重的，给予警告，并对其不良行为予以记录。"⟩
    methods := [.literal, .systematic]
    conclusion := "第62条七种行为与前五项意见无效分开"
    scopeNote := "仅剩判断：第62条各项行为事实、情节严重；责令改正期限未规定；第(四)项协商评分若读作“未独立评审”另触条例第75条无条件警告和罚款（scoring_two_rules81）" }
  (
    @RuleGauge.Contest.committeeBreach,
    @RuleGauge.Contest.opinionVoid62,
    @RuleGauge.Contest.committee)

@[legal_model] def ruleGPL063 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 63, "条文"⟩,
      "政府采购项目的采购标准应当公开。采用本法规定的采购方式的，采购人在采购活动完成后，应当将采购结果予以公布。"⟩
    methods := [.literal, .systematic]
    conclusion := "标准公开；结果在采购活动完成后公布，与条例第43条两个工作日公告衔接"
    scopeNote := "仅剩判断：采购活动何时算“完成”（法未定义）、采购标准的范围、是否属第85条不适用本法的采购；条例第43条2个工作日公告期可早于“完成”（result43_before_completion），同一未公布行为另触条例第68条(二)→法第71条（result_two_sanctions63）"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 64, "条文"⟩,
      "采购人必须按照本法规定的采购方式和采购程序进行采购。任何单位和个人不得违反本法规定，要求采购人或者采购工作人员向其指定的供应商进行采购。"⟩, .relatedProvision, "采购方式程序违法经条例第68条(一)转法第71条；指定供应商禁令；行政机关或授权组织滥用行政权力指定的，按反垄断法（2022）第39、61条由上级机关责令改正、处分责任人员"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 74, "条文"⟩,
      "采购人对应当实行集中采购的政府采购项目，不委托集中采购机构实行集中采购的，由政府采购监督管理部门责令改正；拒不改正的，停止按预算向其支付资金，由其上级行政主管部门或者有关机关依法给予其直接负责的主管人员和其他直接责任人员处分。"⟩, .relatedProvision, "通用目录项目不委托集中采购机构→责令改正，拒不改正停拨资金和处分"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 75, "条文"⟩,
      "采购人未依法公布政府采购项目的采购标准和采购结果的，责令改正，对直接负责的主管人员依法给予处分。"⟩, .relatedProvision, "采购标准始终须公开；结果在采购活动完成后公布(第63条)；后果仅改正和主管人员处分"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 80, "条文"⟩,
      "政府采购监督管理部门的工作人员在实施监督检查中违反本法规定滥用职权，玩忽职守，徇私舞弊的，依法给予行政处分；构成犯罪的，依法追究刑事责任。"⟩, .relatedProvision, "监管部门工作人员在监督检查中违法→行政处分，犯罪另加刑责；不罚款；范围窄于实施条例第77条"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 82, "条文"⟩,
      "政府采购监督管理部门对集中采购机构业绩的考核，有虚假陈述，隐瞒真实情况的，或者不作定期考核和公布考核结果的，应当及时纠正，由其上级机关或者监察机关对其负责人进行通报，并对直接负责的人员依法给予行政处分。集中采购机构在政府采购监督管理部门考核中，虚报业绩，隐瞒真实情况的，处以二万元以上二十万元以下的罚款，并予以通报；情节严重的，取消其代理采购的资格。"⟩, .relatedProvision, "考核机关不实或不定期考核公布→纠正、通报负责人、处分；中心虚报→2万至20万元罚款和通报，严重取消资格"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 83, "条文"⟩,
      "任何单位或者个人阻挠和限制供应商进入本地区或者本行业政府采购市场的，责令限期改正；拒不改正的，由该单位、个人的上级行政主管部门或者有关机关给予单位责任人或者个人处分。"⟩, .relatedProvision, "任何单位个人阻挠市场准入(第5条)→限期改正；期满未改且认定拒不改正才处分"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 70, "条文"⟩,
      "采购人员与供应商有利害关系而不依法回避的，由财政部门给予警告，并处2000元以上2万元以下的罚款。"⟩, .companionNorm, "第9条前四项利害关系(3年窗口、三代旁系)且未回避→警告并处2000至2万元(必罚)"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 77, "条文"⟩,
      "财政部门在履行政府采购监督管理职责中违反政府采购法和本条例规定，滥用职权、玩忽职守、徇私舞弊的，对直接负责的主管人员和其他直接责任人员依法给予处分；直接负责的主管人员和其他直接责任人员构成犯罪的，依法追究刑事责任。"⟩, .companionNorm, "财政部门履行任何监管职责中违法→主管及直接责任人员处分，犯罪另加刑责；含投诉逾期(法第81条)"⟩] }
  @RuleGauge.Contest.publicAction

@[legal_model] def ruleGPL081 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 81, "条文"⟩,
      "政府采购监督管理部门对供应商的投诉逾期未作处理的，给予直接负责的主管人员和其他直接责任人员行政处分。"⟩
    methods := [.literal, .systematic]
    conclusion := "三十个工作日期满未作决定(含期满后才作出)→主管人员和直接责任人员处分"
    scopeNote := "仅剩判断：处分种类与幅度（由任免机关依公务员法等裁量）；期满后才作出的决定也算逾期，现有lateComplaintAction只看未作决定（late_decision81）" }
  @RuleGauge.Contest.lateComplaintAction

@[legal_model] def ruleGPR067 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 67, "条文"⟩,
      "采购人有下列情形之一的，由财政部门责令限期改正，给予警告，对直接负责的主管人员和其他直接责任人员依法给予处分，并予以通报：（一）未按照规定编制政府采购实施计划或者未按照规定将政府采购实施计划报本级人民政府财政部门备案；（二）将应当进行公开招标的项目化整为零或者以其他任何方式规避公开招标；（三）未按照规定在评标委员会、竞争性谈判小组或者询价小组推荐的中标或者成交候选人中确定中标或者成交供应商；（四）未按照采购文件确定的事项签订政府采购合同；（五）政府采购合同履行中追加与合同标的相同的货物、工程或者服务的采购金额超过原合同采购金额10%；（六）擅自变更、中止或者终止政府采购合同；（七）未按照规定公告政府采购合同；（八）未按照规定时间将政府采购合同副本报本级人民政府财政部门和有关部门备案。"⟩
    methods := [.literal, .systematic]
    conclusion := "八类采购人行为及追加超额计算"
    scopeNote := "仅剩判断：是否“未按照规定”编制或备案、是否以其他方式“规避”公开招标、变更中止终止是否“擅自”等事实定性；（五）追加恰为10%不触发（addition_exact_ten）"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 68, "条文"⟩,
      "采购人、采购代理机构有下列情形之一的，依照政府采购法第七十一条、第七十八条的规定追究法律责任：（一）未依照政府采购法和本条例规定的方式实施采购；（二）未依法在指定的媒体上发布政府采购项目信息；（三）未按照规定执行政府采购政策；（四）违反本条例第十五条的规定导致无法组织对供应商履约情况进行验收或者国家财产遭受损失；（五）未依法从政府采购评审专家库中抽取评审专家；（六）非法干预采购评审活动；（七）采用综合评分法时评审标准中的分值设置未与评审因素的量化指标相对应；（八）对供应商的询问、质疑逾期未作处理；（九）通过对样品进行检测、对供应商进行考察等方式改变评审结果；（十）未按照规定组织对供应商履约情况进行验收。"⟩, .relatedProvision, "十项转第71、78条；第(八)项询问3个工作日(第52条)、质疑7个工作日(法第53条)按日历算逾期；禁业仅代理机构"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 69, "条文"⟩,
      "集中采购机构有下列情形之一的，由财政部门责令限期改正，给予警告，有违法所得的，并处没收违法所得，对直接负责的主管人员和其他直接责任人员依法给予处分，并予以通报：（一）内部监督管理制度不健全，对依法应当分设、分离的岗位、人员未分设、分离；（二）将集中采购项目委托其他采购代理机构采购；（三）从事营利活动。"⟩, .relatedProvision, "岗位未分离转委托营利及所得"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 77, "条文"⟩,
      "采购人有下列情形之一的，由财政部门责令限期改正；情节严重的，给予警告，对直接负责的主管人员和其他直接责任人员由其行政主管部门或者有关机关依法给予处分，并予以通报；涉嫌犯罪的，移送司法机关处理：（一）未按照本办法的规定编制采购需求的；（二）违反本办法第六条第二款规定的；（三）未在规定时间内确定中标人的；（四）向中标人提出不合理要求作为签订合同条件的。"⟩, .companionNorm, "四项仅对采购人；第(三)项按第68条5个工作日算；警告处分通报以情节严重为门槛，涉嫌犯罪移送"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 78, "条文"⟩,
      "采购人、采购代理机构有下列情形之一的，由财政部门责令限期改正，情节严重的，给予警告，对直接负责的主管人员和其他直接责任人员，由其行政主管部门或者有关机关给予处分，并予通报；采购代理机构有违法所得的，没收违法所得，并可以处以不超过违法所得3倍、最高不超过3万元的罚款，没有违法所得的，可以处以1万元以下的罚款：（一）违反本办法第八条第二款规定的；（二）设定最低限价的；（三）未按照规定进行资格预审或者资格审查的；（四）违反本办法规定确定招标文件售价的；（五）未按规定对开标、评标活动进行全程录音录像的；（六）擅自终止招标活动的；（七）未按照规定进行开标和组织评标的；（八）未按照规定退还投标保证金的；（九）违反本办法规定进行重新评审或者重新组建评标委员会进行评标的；（十）开标前泄露已获取招标文件的潜在投标人的名称、数量或者其他可能影响公平竞争的有关招标投标情况的；（十一）未妥善保存采购文件的；（十二）其他违反本办法规定的情形。"⟩, .companionNorm, "十二项行为；第(一)项代理机构及分支机构投标代理咨询、第(八)项保证金5个工作日退还、第(十)项开标前泄露；仅代理机构罚款上限"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 36, "条文"⟩,
      "采购人、采购代理机构有下列情形之一的，由财政部门责令限期改正；情节严重的，给予警告，对直接负责的主管人员和其他直接责任人员，由其行政主管部门或者有关机关给予处分，并予通报：（一）拒收质疑供应商在法定质疑期内发出的质疑函；（二）对质疑不予答复或者答复与事实明显不符，并不能作出合理说明；（三）拒绝配合财政部门处理投诉事宜。"⟩, .companionNorm, "拒收期内(含期满前交邮)质疑函、7个工作日未答复或答复明显不符、拒不配合→改正，严重才警告处分通报"⟩] }
  (
    @RuleGauge.Contest.source,
    @RuleGauge.Contest.officeEffect)

@[legal_model] def ruleCK198031 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 31, "条文"⟩,
      "财政部门工作人员在评审专家管理工作中存在滥用职权、玩忽职守、徇私舞弊等违法违纪行为的，依照《政府采购法》《公务员法》《行政监察法》《政府采购法实施条例》等国家有关规定追究相应责任；涉嫌犯罪的，移送司法机关处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "财政失职涉嫌犯罪移送"
    scopeNote := "仅剩判断：是否滥用职权、玩忽职守、徇私舞弊，是否涉嫌犯罪；具体责任依其他法律（所列《行政监察法》已于2018年被《监察法》取代）"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 24, "条文"⟩,
      "财政部门工作人员在代理机构管理中存在滥用职权、玩忽职守、徇私舞弊等违法违纪行为的，依照《中华人民共和国政府采购法》《中华人民共和国公务员法》《中华人民共和国行政监察法》《中华人民共和国政府采购法实施条例》等国家有关规定追究相关责任；涉嫌犯罪的，依法移送司法机关处理。"⟩, .companionNorm, "财政失职涉嫌犯罪移送"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 82, "条文"⟩,
      "财政部门应当依法履行政府采购监督管理职责。财政部门及其工作人员在履行监督管理职责中存在懒政怠政、滥用职权、玩忽职守、徇私舞弊等违法违纪行为的，依照政府采购法、《中华人民共和国公务员法》、《中华人民共和国行政监察法》、政府采购法实施条例等国家有关规定追究相应责任；涉嫌犯罪的，移送司法机关处理。"⟩, .companionNorm, "财政失职(含懒政怠政)追责与涉嫌犯罪移送；对照条例第77条"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 38, "条文"⟩,
      "财政部门及其工作人员在履行投诉处理职责中违反本办法规定及存在其他滥用职权、玩忽职守、徇私舞弊等违法违纪行为的，依照《中华人民共和国政府采购法》《中华人民共和国公务员法》《中华人民共和国行政监察法》《中华人民共和国政府采购法实施条例》等国家有关规定追究相应责任；涉嫌犯罪的，依法移送司法机关处理。"⟩, .companionNorm, "涉嫌犯罪另行移送"⟩] }
  @RuleGauge.Contest.oversightReferral

end RuleGauge.Sources.Contest.Oversight

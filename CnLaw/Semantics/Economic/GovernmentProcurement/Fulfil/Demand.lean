-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.SME

/-! 财库〔2021〕22号. National ordinary track, 2021-07-01 onward.
Each item ID identifies a specific version of a substantive requirement.
Legal characterisations and calendar anniversary checks are external evidence. -/
namespace RuleGauge.Fulfil

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive DemandRoute where
  | outside | secret | otherRules | emergencyReview | localReview | ordinary
  deriving Repr, DecidableEq

@[legal_model] def demandRoute (dateKey : Nat) (government secret centralBatchOrFramework
    unforeseeableEmergency localRule : Bool) : DemandRoute :=
  if !government || dateKey < 20210701 then .outside
  else if secret then .secret
  else if centralBatchOrFramework then .otherRules
  else if unforeseeableEmergency then .emergencyReview
  else if localRule then .localReview
  else .ordinary

@[legal_model] structure DemandProject where
  sector : Sector
  projectFen : Nat
  publicInterestHighProfile : Bool
  publicService : Bool
  complexProfessional : Bool
  customIT : Bool
  imported : Bool
  ordered : Bool
  deriving Repr, DecidableEq

@[legal_model] def surveyFloor : Sector → Nat
  | .works => 3000000000
  | _ => 1000000000

@[legal_model] def art11 (x : DemandProject) : Bool :=
  decide (surveyFloor x.sector ≤ x.projectFen) || x.publicInterestHighProfile ||
    x.publicService || x.complexProfessional || x.customIT || x.imported || x.ordered

theorem amount_trigger (x : DemandProject) (h : surveyFloor x.sector ≤ x.projectFen) :
    art11 x = true := by simp [art11, h]

theorem works_boundary :
    art11 ⟨.works,2999999999,false,false,false,false,false,false⟩ = false ∧
    art11 ⟨.works,3000000000,false,false,false,false,false,false⟩ = true ∧
    art11 ⟨.goods,1,false,false,false,false,true,false⟩ = true := by decide +kernel

@[legal_model] def covers (required recorded : List Nat) := required.all recorded.contains

theorem covers_iff (a b : List Nat) : covers a b = true ↔ ∀ i ∈ a, i ∈ b := by
  simp [covers]

theorem covers_trans {a b c : List Nat} (ab : covers a b = true) (bc : covers b c = true) :
    covers a c = true := (covers_iff ..).mpr fun i hi =>
  (covers_iff ..).mp bc i ((covers_iff ..).mp ab i hi)

@[legal_model] structure Survey where
  topics : List Nat
  recentMatching : Bool
  qualifyingPreStudy : Bool
  preStudy : List Nat
  current : List Nat
  deriving Repr, DecidableEq

/-- recentMatching denotes a full matching investigation during the preceding
    year. A feasibility study counts only on the topics it actually covered. -/
@[legal_model] def investigationOK (x : DemandProject) (s : Survey) :=
  !art11 x || s.recentMatching || (!s.topics.isEmpty &&
    covers s.topics ((if s.qualifyingPreStudy then s.preStudy else []) ++ s.current))

theorem omitted_topics (x : DemandProject) (s : Survey) (need : art11 x = true)
    (new : s.recentMatching = false) (ok : investigationOK x s = true)
    (i : Nat) (required : i ∈ s.topics) (missing : i ∉ s.preStudy) : i ∈ s.current := by
  simp [investigationOK, need, new, covers_iff] at ok
  have h := ok.2 i required
  cases hs : s.qualifyingPreStudy <;> simp_all

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive StandardCheck where
  | pass | justify | fail
  deriving Repr, DecidableEq

@[legal_model] def marketSurvey (market representative : Bool) (parties : List Nat) : StandardCheck :=
  if !market then .pass
  else if !representative then .fail
  else if parties.eraseDups.length < 3 then .justify else .pass

@[legal_model] def needsOK (subject technical commercial complete budget rules mandatoryStandards
    relevant risksAndPrices clear objective levels intervals needsDesign designBrief : Bool) :=
  subject && technical && commercial && complete && budget && rules && mandatoryStandards &&
  relevant && risksAndPrices && clear && objective && levels && intervals && (!needsDesign || designBrief)

@[legal_model] def experienceCheck (necessary linked supportedInnovation performanceRequirement
    scopeDefined : Bool) (contractCount : Nat) : StandardCheck :=
  if !necessary || !linked || (supportedInnovation && (performanceRequirement || contractCount > 0)) ||
      (contractCount > 0 && !scopeDefined) then .fail
  else if 2 < contractCount then .justify else .pass

theorem innovation_no_history (n l d : Bool) (k : Nat) :
    experienceCheck n l true true d k = .fail := by simp [experienceCheck]

theorem exceptions_not_bans :
    experienceCheck true true false true true 3 = .justify ∧
    marketSurvey true true [1,1,2] = .justify ∧
    marketSurvey true false [1,2,3] = .fail := by decide

@[legal_model] structure Lot where
  id : Nat
  route : Bool
  competition : Bool
  evaluation : Bool
  contractType : Bool
  text : Bool
  pricing : Bool
  deriving Repr

@[legal_model] def lotComplete (l : Lot) :=
  l.route && l.competition && l.evaluation && l.contractType && l.text && l.pricing

@[legal_model] def lotsOK (intended : List Nat) (actual : List Lot) :=
  !intended.isEmpty && decide (actual.map Lot.id).Nodup &&
    covers intended (actual.map Lot.id) && covers (actual.map Lot.id) intended && actual.all lotComplete

theorem every_lot (intended : List Nat) (actual : List Lot)
    (ok : lotsOK intended actual = true) (id : Nat) (hi : id ∈ intended) :
    ∃ l ∈ actual, l.id = id ∧ lotComplete l = true := by
  simp only [lotsOK, Bool.and_eq_true, covers_iff, List.all_eq_true] at ok
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp (ok.1.1.2 id hi)
  exact ⟨l,hl,eq,ok.2 l hl⟩

@[legal_model] def planned (basedOnDemand contractFormation administration schedule policy
    reasons legalMethod costBasis thresholdExit approved : Bool) :=
  basedOnDemand && contractFormation && administration && schedule && policy &&
    reasons && legalMethod && costBasis && (!thresholdExit || approved)

@[legal_model] def centrallyOrganised (listed delegatedToCentre : Bool) := !listed || delegatedToCentre
@[legal_model] def openInvitation (specialGround publicCall : Bool) : StandardCheck :=
  if specialGround || publicCall then .pass else .justify

/-- For fully objective, clear demand. Each identifier represents a nonprice
    indicator. Membership, quantification and points are audited independently. -/
@[legal_model] structure Metric where
  id : Nat
  quantifiable : Bool
  mandatory : Bool
  scored : Bool
  levelCount : Nat
  points : List Nat
  deriving Repr

@[legal_model] def metricOK (m : Metric) :=
  if !m.quantifiable then m.mandatory && !m.scored
  else !m.scored || (decide (0 < m.levelCount) && m.points.length == m.levelCount &&
    decide m.points.Nodup)

@[legal_model] def criteriaOK (intended : List Nat) (metrics : List Metric)
    (priceLawful futurePurchase compatibility : Bool) :=
  priceLawful && (!futurePurchase || compatibility) && decide (metrics.map Metric.id).Nodup &&
    covers intended (metrics.map Metric.id) && covers (metrics.map Metric.id) intended &&
    metrics.all metricOK

theorem no_subjective_points (m : Metric) (h : m.quantifiable = false) :
    metricOK m = true ↔ m.mandatory = true ∧ m.scored = false := by
  simp [metricOK, h]

theorem no_collapsed_scale (m : Metric) (ok : metricOK m = true) (scored : m.scored = true) :
    m.quantifiable = true ∧ m.points.length = m.levelCount ∧ m.points.Nodup := by
  cases h : m.quantifiable <;> simp [metricOK, scored, h] at ok
  exact ⟨rfl,ok.1.2,ok.2⟩

@[legal_model] def templateAuthority (finance jointCompetent : Bool) := finance && jointCompetent

@[legal_model] def textOK (typicalAndSuitable essentialsAndDemand alignedRights concernsIP ipTerms
    longTerm compensationRisk standardExists standardUsed : Bool) :=
  typicalAndSuitable && essentialsAndDemand && alignedRights && (!concernsIP || ipTerms) &&
    (!longTerm || compensationRisk) && (!standardExists || standardUsed)

/-- The scope trigger is independent of any exemption from repeating a survey. -/
@[legal_model] structure SpecialChecks where
  lawyer : Bool
  riskStageProbabilityImpactOwner : Bool
  responseAndAlternative : Bool
  focus : Bool
  deriving Repr

@[legal_model] def art11Checks (x : DemandProject) (c : SpecialChecks) :=
  !art11 x || (c.lawyer && c.riskStageProbabilityImpactOwner && c.responseAndAlternative && c.focus)

theorem reuse_preserves_duties (x : DemandProject) (s : Survey) (c : SpecialChecks)
    (trigger : art11 x = true) (reuse : s.recentMatching = true) :
    investigationOK x s = true ∧ (art11Checks x c = true ↔ c.lawyer = true ∧
      c.riskStageProbabilityImpactOwner = true ∧ c.responseAndAlternative = true ∧ c.focus = true) := by
  simp [investigationOK, art11Checks, trigger, reuse, and_assoc]

theorem reuse_attack (x : DemandProject) (trigger : art11 x = true) :
    investigationOK x ⟨[1],true,false,[],[]⟩ = true ∧
    art11Checks x ⟨true,true,true,false⟩ = false := by
  simp [investigationOK, art11Checks, trigger]

/-- All sets use the same versioned identifiers. Replacing a requirement by
    a weaker revision therefore cannot silently satisfy its predecessor. -/
@[legal_model] structure DeliveryTrace where
  approvedDemand : List Nat
  procurementDocs : List Nat
  contract : List Nat
  acceptancePlan : List Nat
  actual : Acceptance
  deriving Repr

@[legal_model] def chainOK (t : DeliveryTrace) :=
  !t.approvedDemand.isEmpty && covers t.approvedDemand t.procurementDocs &&
    covers t.procurementDocs t.contract && covers t.contract t.acceptancePlan &&
    covers t.acceptancePlan t.actual.checkList && acceptanceOK t.actual

theorem end_to_end (t : DeliveryTrace) (ok : chainOK t = true) :
    ∀ i ∈ t.approvedDemand, i ∈ t.actual.documented := by
  simp only [chainOK, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨_,ab⟩,bc⟩,cd⟩,de⟩,he⟩ := ok
  exact (covers_iff ..).mp (covers_trans ab (covers_trans bc (covers_trans cd
    (covers_trans de ((covers_iff ..).mpr (acceptance_items t.actual he))))))

@[legal_model] def sampleAcceptance : Acceptance :=
  ⟨true,true,false,false,false,true,true,[1],[1],false,false,false,false,false,false⟩

theorem checklist_laundering :
    acceptanceOK sampleAcceptance = true ∧
    chainOK ⟨[1,2],[1,2],[1,2],[1],sampleAcceptance⟩ = false ∧
    chainOK ⟨[1],[1],[1],[1],sampleAcceptance⟩ = true := by decide

@[legal_model] def acceptancePlanOK (partiesTimeMethodProcedure contentsStandards agreed
    staged stageCriteria works industry : Bool) :=
  partiesTimeMethodProcedure && contentsStandards && agreed &&
    (!staged || stageCriteria) && (!works || industry)

@[legal_model] def generalReview (budgetAssetsFinance reasons approvalPlan complete : Bool) :=
  budgetAssetsFinance && reasons && approvalPlan && complete

@[legal_model] def focusReview (general impartial competition policy risk otherOrdered : Bool) :=
  general && impartial && competition && policy && risk && otherOrdered

@[legal_model] def independentReview (procurement finance business oversight : Bool)
    (outsideAuthors outsideReviewers : List Nat) :=
  procurement && finance && business && oversight &&
    outsideAuthors.all (fun a => !outsideReviewers.contains a)

theorem separation (p f b o : Bool) (authors reviewers : List Nat)
    (ok : independentReview p f b o authors reviewers = true) :
    ∀ a ∈ authors, a ∉ reviewers := by
  simp [independentReview] at ok
  exact ok.2

/-- Approval must be for the actual final edition. Revision ids are ordered by
    substantive change; dates alone cannot discharge the re-review requirement. -/
@[legal_model] structure Revision where
  edition : Nat
  day : Nat
  passed : Bool
  deriving Repr

@[legal_model] def revisionsOK (start edition : Nat) : List Revision → Bool
  | [] => false
  | [r] => r.passed && r.edition == edition && decide (r.day < start)
  | r :: s :: rest => !r.passed && decide (r.edition < s.edition ∧ r.day ≤ s.day) &&
      revisionsOK start edition (s :: rest)

theorem approval_exists (start edition : Nat) (rs : List Revision)
    (h : revisionsOK start edition rs = true) :
    ∃ r ∈ rs, r.passed = true ∧ r.edition = edition ∧ r.day < start := by
  induction rs with
  | nil => simp [revisionsOK] at h
  | cons r rs ih =>
    cases rs with
    | nil =>
      simp [revisionsOK] at h
      exact ⟨r,by simp,h.1.1,h.1.2,h.2⟩
    | cons s rest =>
      rw [revisionsOK] at h
      obtain ⟨a,ha,hp⟩ := ih (Bool.and_eq_true_iff.mp h).2
      exact ⟨a,List.mem_cons_of_mem _ ha,hp⟩

theorem stale_revision :
    revisionsOK 5 1 [⟨1,2,false⟩,⟨1,3,true⟩] = false ∧
    revisionsOK 5 2 [⟨1,2,false⟩,⟨2,3,true⟩] = true ∧
    revisionsOK 5 3 [⟨1,2,false⟩,⟨2,3,true⟩] = false := by decide

@[legal_model] def recordDemand (written filed matchesDemand matchesPlan : Bool) :=
  written && filed && matchesDemand && matchesPlan

@[legal_model] def internalControls (regime process riskControl : Bool) := regime && process && riskControl
@[legal_model] def oversight (checked truthful evidence : Bool) := checked && truthful && evidence

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Rectification where
  | noListedIssue | correctAndInform | escalate
  deriving Repr, DecidableEq

@[legal_model] def rectify (controlsMissing surveyMissing reviewMissing serious refusal : Bool) : Rectification :=
  if !(controlsMissing || surveyMissing || reviewMissing) then .noListedIssue
  else if serious || refusal then .escalate else .correctAndInform

@[legal_model] def furtherReview (restriction policy budgetViolation excessive waste planViolation : Bool) :=
  (restriction || policy, budgetViolation || excessive || waste || planViolation)

@[legal_model] def budgetSupervisor (publicBody preparesBudget filesToFinance : Bool) :=
  publicBody && preparesBudget && filesToFinance

end RuleGauge.Fulfil

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Fulfil.Demand

@[legal_model] def ruleNE002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 2, "条文"⟩,
      "政府采购货物、工程和服务项目的需求管理适用本办法。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第2条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  @RuleGauge.Fulfil.demandRoute

@[legal_model] def ruleNE010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 10, "条文"⟩,
      "采购人可以在确定采购需求前，通过咨询、论证、问卷调查等方式开展需求调查，了解相关产业发展、市场供给、同类采购项目历史成交信息，可能涉及的运行维护、升级更新、备品备件、耗材等后续采购，以及其他相关情况。面向市场主体开展需求调查时，选择的调查对象一般不少于3个，并应当具有代表性。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第10条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。"
    supporting := [
      ⟨⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 11, "条文"⟩,
      "对于下列采购项目，应当开展需求调查：（一）1000万元以上的货物、服务采购项目，3000万元以上的工程采购项目；（二）涉及公共利益、社会关注度较高的采购项目，包括政府向社会公众提供的公共服务项目等；（三）技术复杂、专业性较强的项目，包括需定制开发的信息化建设项目、采购进口产品的项目等；（四）主管预算单位或者采购人认为需要开展需求调查的其他采购项目。编制采购需求前一年内，采购人已就相关采购标的开展过需求调查的可以不再重复开展。按照法律法规的规定，对采购项目开展可行性研究等前期工作，已包含本办法规定的需求调查内容的，可以不再重复调查；对在可行性研究等前期工作中未涉及的部分，应当按照本办法的规定开展需求调查。"⟩, .relatedProvision, "分别核对需求、调查、采购实施计划、履约验收与审查责任。"⟩] }
  (
    @RuleGauge.Fulfil.surveyFloor,
    @RuleGauge.Fulfil.marketSurvey)

@[legal_model] def ruleNE011 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 11, "条文"⟩,
      "对于下列采购项目，应当开展需求调查：（一）1000万元以上的货物、服务采购项目，3000万元以上的工程采购项目；（二）涉及公共利益、社会关注度较高的采购项目，包括政府向社会公众提供的公共服务项目等；（三）技术复杂、专业性较强的项目，包括需定制开发的信息化建设项目、采购进口产品的项目等；（四）主管预算单位或者采购人认为需要开展需求调查的其他采购项目。编制采购需求前一年内，采购人已就相关采购标的开展过需求调查的可以不再重复开展。按照法律法规的规定，对采购项目开展可行性研究等前期工作，已包含本办法规定的需求调查内容的，可以不再重复调查；对在可行性研究等前期工作中未涉及的部分，应当按照本办法的规定开展需求调查。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第11条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  (
    @RuleGauge.Fulfil.art11,
    @RuleGauge.Fulfil.covers,
    @RuleGauge.Fulfil.investigationOK)

@[legal_model] def ruleNE006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 6, "条文"⟩,
      "本办法所称采购需求，是指采购人为实现项目目标，拟采购的标的及其需要满足的技术、商务要求。技术要求是指对采购标的的功能和质量要求，包括性能、材料、结构、外观、安全，或者服务内容和标准等。商务要求是指取得采购标的的时间、地点、财务和服务要求，包括交付（实施）的时间（期限）和地点（范围），付款条件（进度和方式），包装和运输，售后服务，保险等。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第6条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。"
    supporting := [
      ⟨⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 7, "条文"⟩,
      "采购需求应当符合法律法规、政府采购政策和国家有关规定，符合国家强制性标准，遵循预算、资产和财务等相关管理制度规定，符合采购项目特点和实际需要。采购需求应当依据部门预算（工程项目概预算）确定。"⟩, .relatedProvision, "分别核对需求、调查、采购实施计划、履约验收与审查责任。"⟩,
      ⟨⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 8, "条文"⟩,
      "确定采购需求应当明确实现项目目标的所有技术、商务要求，功能和质量指标的设置要充分考虑可能影响供应商报价和项目实施风险的因素。"⟩, .relatedProvision, "分别核对需求、调查、采购实施计划、履约验收与审查责任。"⟩,
      ⟨⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 9, "条文"⟩,
      "采购需求应当清楚明了、表述规范、含义准确。技术要求和商务要求应当客观，量化指标应当明确相应等次，有连续区间的按照区间划分等次。需由供应商提供设计方案、解决方案或者组织方案的采购项目，应当说明采购标的的功能、应用场景、目标等基本要求，并尽可能明确其中的客观、量化指标。采购需求可以直接引用相关国家标准、行业标准、地方标准等标准、规范，也可以根据项目目标提出更高的技术要求。"⟩, .relatedProvision, "分别核对需求、调查、采购实施计划、履约验收与审查责任。"⟩] }
  @RuleGauge.Fulfil.needsOK

@[legal_model] def ruleNE018 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 18, "条文"⟩,
      "根据采购需求特点提出的供应商资格条件，要与采购标的的功能、质量和供应商履约能力直接相关，且属于履行合同必需的条件，包括特定的专业资格或者技术资格、设备设施、业绩情况、专业人才及其管理能力等。业绩情况作为资格条件时，要求供应商提供的同类业务合同一般不超过2个，并明确同类业务的具体范围。涉及政府采购政策支持的创新产品采购的，不得提出同类业务合同、生产台数、使用时长等业绩要求。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第18条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  @RuleGauge.Fulfil.experienceCheck

@[legal_model] def ruleNE013 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 13, "条文"⟩,
      "采购实施计划主要包括以下内容：（一）合同订立安排，包括采购项目预（概）算、最高限价，开展采购活动的时间安排，采购组织形式和委托代理安排，采购包划分与合同分包，供应商资格条件，采购方式、竞争范围和评审规则等。（二）合同管理安排，包括合同类型、定价方式、合同文本的主要条款、履约验收方案、风险管控措施等。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第13条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  (
    @RuleGauge.Fulfil.lotComplete,
    @RuleGauge.Fulfil.planned)

@[legal_model] def ruleNE017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 17, "条文"⟩,
      "采购人要按照有利于采购项目实施的原则，明确采购包或者合同分包要求。采购项目划分采购包的，要分别确定每个采购包的采购方式、竞争范围、评审规则和合同类型、合同文本、定价方式等相关合同订立、管理安排。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第17条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  @RuleGauge.Fulfil.lotsOK

@[legal_model] def ruleNE016 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 16, "条文"⟩,
      "采购人采购纳入政府集中采购目录的项目，必须委托集中采购机构采购。政府集中采购目录以外的项目可以自行采购，也可以自主选择委托集中采购机构，或者集中采购机构以外的采购代理机构采购。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第16条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  @RuleGauge.Fulfil.centrallyOrganised

@[legal_model] def ruleNE020 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 20, "条文"⟩,
      "除法律法规规定可以在有限范围内竞争或者只能从唯一供应商处采购的情形外，一般采用公开方式邀请供应商参与政府采购活动。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第20条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  @RuleGauge.Fulfil.openInvitation

@[legal_model] def ruleNE021 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 21, "条文"⟩,
      "采用综合性评审方法的，评审因素应当按照采购需求和与实现项目目标相关的其他因素确定。采购需求客观、明确的采购项目，采购需求中客观但不可量化的指标应当作为实质性要求，不得作为评分项；参与评分的指标应当是采购需求中的量化指标，评分项应当按照量化指标的等次，设置对应的不同分值。不能完全确定客观指标，需由供应商提供设计方案、解决方案或者组织方案的采购项目，可以结合需求调查的情况，尽可能明确不同技术路线、组织形式及相关指标的重要性和优先级，设定客观、量化的评审因素、分值和权重。价格因素应当按照相关规定确定分值和权重。采购项目涉及后续采购的，如大型装备等，要考虑兼容性要求。可以要求供应商报出后续供应的价格，以及后续采购的可替代性、相关产品和估价，作为评审时考虑的因素。需由供应商提供设计方案、解决方案或者组织方案，且供应商经验和能力对履约有直接影响的，如订购、设计等采购项目，可以在评审因素中适当考虑供应商的履约能力要求，并合理设置分值和权重。需由供应商提供设计方案、解决方案或者组织方案，采购人认为有必要考虑全生命周期成本的，可以明确使用年限，要求供应商报出安装调试费用、使用期间能源管理、废弃处置等全生命周期成本，作为评审时考虑的因素。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第21条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  (
    @RuleGauge.Fulfil.metricOK,
    @RuleGauge.Fulfil.criteriaOK)

@[legal_model] def ruleNE022 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 22, "条文"⟩,
      "合同类型按照民法典规定的典型合同类别，结合采购标的的实际情况确定。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第22条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  @RuleGauge.Fulfil.templateAuthority

@[legal_model] def ruleNE023 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 23, "条文"⟩,
      "合同文本应当包含法定必备条款和采购需求的所有内容，包括但不限于标的名称，采购标的质量、数量（规模），履行时间（期限）、地点和方式，包装方式，价款或者报酬、付款进度安排、资金支付方式，验收、交付标准和方法，质量保修范围和保修期，违约责任与解决争议的方法等。采购项目涉及采购标的的知识产权归属、处理的，如订购、设计、定制开发的信息化建设项目等，应当约定知识产权的归属和处理方式。采购人可以根据项目特点划分合同履行阶段，明确分期考核要求和对应的付款进度安排。对于长期运行的项目，要充分考虑成本、收益以及可能出现的重大市场风险，在合同中约定成本补偿、风险分担等事项。合同权利义务要围绕采购需求和合同履行设置。国务院有关部门依法制定了政府采购合同标准文本的，应当使用标准文本。属于本办法第十一条规定范围的采购项目，合同文本应当经过采购人聘请的法律顾问审定。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第23条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  @RuleGauge.Fulfil.textOK

@[legal_model] def ruleNE025 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 25, "条文"⟩,
      "对于本办法第十一条规定的采购项目，要研究采购过程和合同履行过程中的风险，判断风险发生的环节、可能性、影响程度和管控责任，提出有针对性的处置措施和替代方案。采购过程和合同履行过程中的风险包括国家政策变化、实施环境变化、重大技术变化、预算项目调整、因质疑投诉影响采购进度、采购失败、不按规定签订或者履行合同、出现损害国家利益和社会公共利益情形等。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第25条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  (
    @RuleGauge.Fulfil.art11Checks,
    @RuleGauge.Fulfil.chainOK)

@[legal_model] def ruleNE024 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 24, "条文"⟩,
      "履约验收方案要明确履约验收的主体、时间、方式、程序、内容和验收标准等事项。采购人、采购代理机构可以邀请参加本项目的其他供应商或者第三方专业机构及专家参与验收，相关验收意见作为验收的参考资料。政府向社会公众提供的公共服务项目，验收时应当邀请服务对象参与并出具意见，验收结果应当向社会公告。验收内容要包括每一项技术和商务要求的履约情况，验收标准要包括所有客观、量化指标。不能明确客观标准、涉及主观判断的，可以通过在采购人、使用人中开展问卷调查等方式，转化为客观、量化的验收标准。分期实施的采购项目，应当结合分期考核的情况，明确分期验收要求。货物类项目可以根据需要设置出厂检验、到货检验、安装调试检验、配套服务检验等多重验收环节。工程类项目的验收方案应当符合行业管理部门规定的标准、方法和内容。履约验收方案应当在合同中约定。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第24条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  (
    @RuleGauge.Fulfil.sampleAcceptance,
    @RuleGauge.Fulfil.acceptancePlanOK)

@[legal_model] def ruleNE030 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 30, "条文"⟩,
      "一般性审查主要审查是否按照本办法规定的程序和内容确定采购需求、编制采购实施计划。审查内容包括，采购需求是否符合预算、资产、财务等管理制度规定；对采购方式、评审规则、合同类型、定价方式的选择是否说明适用理由；属于按规定需要报相关监管部门批准、核准的事项，是否作出相关安排；采购实施计划是否完整。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第30条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  @RuleGauge.Fulfil.generalReview

@[legal_model] def ruleNE031 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 31, "条文"⟩,
      "重点审查是在一般性审查的基础上，进行以下审查：（一）非歧视性审查。主要审查是否指向特定供应商或者特定产品，包括资格条件设置是否合理，要求供应商提供超过2个同类业务合同的，是否具有合理性；技术要求是否指向特定的专利、商标、品牌、技术路线等；评审因素设置是否具有倾向性，将有关履约能力作为评审因素是否适当。（二）竞争性审查。主要审查是否确保充分竞争，包括应当以公开方式邀请供应商的，是否依法采用公开竞争方式；采用单一来源采购方式的，是否符合法定情形；采购需求的内容是否完整、明确，是否考虑后续采购竞争性；评审方法、评审因素、价格权重等评审规则是否适当。（三）采购政策审查。主要审查进口产品的采购是否必要，是否落实支持创新、绿色发展、中小企业发展等政府采购政策要求。（四）履约风险审查。主要审查合同文本是否按规定由法律顾问审定，合同文本运用是否适当，是否围绕采购需求和合同履行设置权利义务，是否明确知识产权等方面的要求，履约验收方案是否完整、标准是否明确，风险处置措施和替代方案是否可行。（五）采购人或者主管预算单位认为应当审查的其他内容。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第31条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  @RuleGauge.Fulfil.focusReview

@[legal_model] def ruleNE032 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 32, "条文"⟩,
      "审查工作机制成员应当包括本部门、本单位的采购、财务、业务、监督等内部机构。采购人可以根据本单位实际情况，建立相关专家和第三方机构参与审查的工作机制。参与确定采购需求和编制采购实施计划的专家和第三方机构不得参与审查。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第32条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  @RuleGauge.Fulfil.independentReview

@[legal_model] def ruleNE033 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 33, "条文"⟩,
      "一般性审查和重点审查的具体采购项目范围，由采购人根据实际情况确定。主管预算单位可以根据本部门实际情况，确定由主管预算单位统一组织重点审查的项目类别或者金额范围。属于本办法第十一条规定范围的采购项目，应当开展重点审查。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第33条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  @RuleGauge.Fulfil.revisionsOK

@[legal_model] def ruleNE034 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 34, "条文"⟩,
      "采购需求和采购实施计划的调查、确定、编制、审查等工作应当形成书面记录并存档。采购文件应当按照审核通过的采购需求和采购实施计划编制。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第34条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  @RuleGauge.Fulfil.recordDemand

@[legal_model] def ruleNE027 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 27, "条文"⟩,
      "采购人应当将采购需求管理作为政府采购内控管理的重要内容，建立健全采购需求管理制度，加强对采购需求的形成和实现过程的内部控制和风险管理。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第27条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  @RuleGauge.Fulfil.internalControls

@[legal_model] def ruleNE035 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 35, "条文"⟩,
      "财政部门应当依法加强对政府采购需求管理的监督检查，将采购人需求管理作为政府采购活动监督检查的重要内容，不定期开展监督检查工作，采购人应当如实反映情况，提供有关材料。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第35条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  @RuleGauge.Fulfil.oversight

@[legal_model] def ruleNE036 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 36, "条文"⟩,
      "在政府采购项目投诉、举报处理和监督检查过程中，发现采购人未按本办法规定建立采购需求管理内控制度、开展采购需求调查和审查工作的，由财政部门采取约谈、书面关注等方式责令采购人整改，并告知其主管预算单位。对情节严重或者拒不改正的，将有关线索移交纪检监察、审计部门处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第36条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  @RuleGauge.Fulfil.rectify

@[legal_model] def ruleNE037 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 37, "条文"⟩,
      "在政府采购项目投诉、举报处理和监督检查过程中，发现采购方式、评审规则、供应商资格条件等存在歧视性、限制性、不符合政府采购政策等问题的，依照《中华人民共和国政府采购法》等国家有关规定处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第37条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  @RuleGauge.Fulfil.furtherReview

@[legal_model] def ruleNE038 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ne" "政府采购需求管理办法", "2021-07-01", 38, "条文"⟩,
      "在政府采购项目投诉、举报处理和监督检查过程中，发现采购人存在无预算或者超预算采购、超标准采购、铺张浪费、未按规定编制政府采购实施计划等问题的，依照《中华人民共和国政府采购法》、《中华人民共和国预算法》、《财政违法行为处罚处分条例》、《党政机关厉行节约反对浪费条例》等国家有关规定处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2021〕22号第38条为依据，核对采购需求管理中本组函数列明的条件。"
    scopeNote := "分别核对需求、调查、采购实施计划、履约验收与审查责任。" }
  @RuleGauge.Fulfil.budgetSupervisor

end RuleGauge.Sources.Fulfil.Demand

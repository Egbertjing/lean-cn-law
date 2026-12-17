-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Choice

namespace RuleGauge.Route

/- 财库〔2026〕12号. Day/month/year are checked by an external calendar.
   The activation date is separate from the date the instrument was issued. -/
@[legal_model] def emergencyInForce (year month : Nat) : Bool :=
  2026 < year || (year == 2026 && 10 ≤ month)

@[legal_model] structure Emergency where
  eventOccurred : Bool
  sudden : Bool
  statutoryEventClass : Bool
  seriousSocialHarmPossible : Bool
  responseNeeded : Bool
  reserveShort : Bool
  transferOrSupportTried : Bool
  stillShort : Bool
  internalDecision : Bool
  outwardAid : Bool
  classified : Bool
  deriving Repr, Inhabited

@[legal_model] def Emergency.crisis (e : Emergency) : Bool :=
  e.sudden && e.statutoryEventClass && e.seriousSocialHarmPossible && e.responseNeeded

/-- One domestic budget-funded purchase. A qualifying sudden event need not
    be separately classified by the caller as "other force majeure". -/
@[legal_model] def emergencyScope (s : Scope) (e : Emergency) : Bool :=
  s.buyer != .other && 0 < s.funding.budget && s.paidContract &&
  (s.catalogue != .outside || s.limit ≤ s.funding.amount) && !e.outwardAid &&
  s.emergency && e.eventOccurred && (e.crisis || s.causedByForceMajeure) &&
  e.reserveShort && e.transferOrSupportTried && e.stillShort

/-- `emergencyClassified`: a valid emergency purchase involving state secrets.
    财库〔2026〕12号第27条 keeps it under this measure; only agency mandate,
    supplier qualifications, competition range and information release "等"
    follow the classified-procurement rules (see `itemRule`). -/
@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive Track where
  | ordinary | emergency | emergencyClassified | consultInternally | classifiedReview
  | outsideOrReview
  deriving DecidableEq, Repr

@[legal_model] def Track.validEmergency (r : Track) : Bool :=
  r == .emergency || r == .emergencyClassified

/-- Unknown special status, aid, military and residual art.85 exclusions
    are not converted into ordinary approvals. A secret emergency purchase
    (`e.classified`) that meets the measure's own conditions stays in it
    (第27条). A national-security or secrecy flag on the scope without the
    emergency's own secret marker is not resolved here and goes to review. -/
@[legal_model] def track (year month : Nat) (s : Scope) (e : Emergency) : Track :=
  if !s.domesticActivity || s.military || e.outwardAid then .outsideOrReview
  else if emergencyInForce year month && emergencyScope s e then
    if !e.internalDecision then .consultInternally
    else if e.classified then .emergencyClassified
    else if s.nationalSecurityOrSecret then .classifiedReview
    else .emergency
  else if e.classified || s.nationalSecurityOrSecret then .classifiedReview
  else if s.covered then .ordinary else .outsideOrReview

theorem emergency_launch (yr mo : Nat) (s : Scope) (e : Emergency)
    (h : track yr mo s e = .emergency ∨ track yr mo s e = .emergencyClassified) :
    emergencyInForce yr mo = true ∧ emergencyScope s e = true ∧ e.internalDecision = true := by
  unfold track at h
  by_cases h1 : (!s.domesticActivity || s.military || e.outwardAid) = true
  · rw [ite_eq_left h1] at h
    simp at h
  rw [ite_eq_right h1] at h
  by_cases h2 : (emergencyInForce yr mo && emergencyScope s e) = true
  · rw [ite_eq_left h2] at h
    rw [Bool.and_eq_true] at h2
    refine ⟨h2.1, h2.2, ?_⟩
    cases hi : e.internalDecision <;> simp_all
  · rw [ite_eq_right h2] at h
    revert h
    split <;> (try split) <;> simp

/-- 第27条: a secret emergency purchase that meets the measure's conditions is
    not pushed out of the measure (before the fix it always fell to review). -/
theorem secret_stays_emergency (yr mo : Nat) (s : Scope) (e : Emergency)
    (hd : s.domesticActivity = true) (hm : s.military = false) (ha : e.outwardAid = false)
    (hf : emergencyInForce yr mo = true) (hs : emergencyScope s e = true)
    (hi : e.internalDecision = true) (hc : e.classified = true) :
    track yr mo s e = .emergencyClassified := by
  simp [track, hd, hm, ha, hf, hs, hi, hc]

/-- Without the conditions of the measure a secret purchase is not an
    emergency purchase at all; it is left to review. -/
theorem secret_without_scope (yr mo : Nat) (s : Scope) (e : Emergency)
    (hd : s.domesticActivity = true) (hm : s.military = false) (ha : e.outwardAid = false)
    (hs : emergencyScope s e = false) (hc : e.classified = true) :
    track yr mo s e = .classifiedReview := by
  simp [track, hd, hm, ha, hs, hc]

/-- Matters a secret emergency purchase hands to the classified-procurement
    rules under 第27条. The article ends the list with "等"; anything outside the
    four named items is treated as still governed by this measure, which is the
    reading taken for the approval waiver (第10条第3款) and import filing (第12条). -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive EmergencyItem where
  | agencyMandate | supplierQualification | competitionRange | informationRelease | other
  deriving DecidableEq, Repr

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive ItemRule where
  | thisMeasure | classifiedRules
  deriving DecidableEq, Repr

@[legal_model] def itemRule (r : Track) (i : EmergencyItem) : ItemRule :=
  if r == .emergencyClassified && i != .other then .classifiedRules else .thisMeasure

theorem four_items_only (i : EmergencyItem) :
    itemRule .emergencyClassified i = .classifiedRules ↔ i ≠ .other := by
  cases i <;> decide

theorem ordinary_emergency_own_rules (i : EmergencyItem) :
    itemRule .emergency i = .thisMeasure := by cases i <;> decide

theorem no_reserve_shortcut (s : Scope) (e : Emergency) (yr mo : Nat)
    (h : e.reserveShort = false ∨ e.transferOrSupportTried = false ∨ e.stillShort = false) :
    track yr mo s e ≠ .emergency ∧ track yr mo s e ≠ .emergencyClassified := by
  constructor <;> intro ht
  · have hs := (emergency_launch yr mo s e (Or.inl ht)).2.1
    simp [emergencyScope] at hs
    grind
  · have hs := (emergency_launch yr mo s e (Or.inr ht)).2.1
    simp [emergencyScope] at hs
    grind

theorem no_advance_stockpile (s : Scope) (e : Emergency) (yr mo : Nat)
    (h : s.emergency = false) :
    track yr mo s e ≠ .emergency ∧ track yr mo s e ≠ .emergencyClassified := by
  constructor <;> intro ht
  · have hs := (emergency_launch yr mo s e (Or.inl ht)).2.1
    simp [emergencyScope, h] at hs
  · have hs := (emergency_launch yr mo s e (Or.inr ht)).2.1
    simp [emergencyScope, h] at hs

/-- For ordinary goods/services or a valid emergency only (第10条第3款 waiver,
    also for a secret emergency purchase under 第27条). Other domains return
    none so that an unresolved applicability issue cannot grant a waiver. -/
@[legal_model] def financeGate (r : Track) (k : Subject) (budget threshold : Nat)
    (m : Method) (a : Approval) : Option Bool :=
  match r with
  | .ordinary => some (approvalGate k budget threshold m a)
  | .emergency | .emergencyClassified => some true
  | _ => none

theorem no_approval_override (k : Subject) (b t : Nat) (m : Method) (a : Approval)
    (h : approvalGate k b t m a = false) (r : Track) :
    financeGate r k b t m a = some true ↔ r.validEmergency = true := by
  cases r <;> simp [financeGate, Track.validEmergency, h]

@[legal_model] def emergencyDirect (r : Track) (competitionCannotMeet quality experienced costs analogues
    reasonablePrice terms : Bool) : Bool :=
  r.validEmergency && competitionCannotMeet && quality && experienced &&
    costs && analogues && reasonablePrice && terms

/-- The one/two-supplier exception is applied at a single observed stage. -/
@[legal_model] def emergencyFew (r : Track) (count : Nat) (unreasonableClause : Bool) : Bool :=
  r.validEmergency && (count == 1 || count == 2) && !unreasonableClause

theorem few_exact (r : Track) (n : Nat) (u : Bool) :
    emergencyFew r n u = true ↔ r.validEmergency = true ∧ 1 ≤ n ∧ n ≤ 2 ∧ u = false := by
  simp [emergencyFew]
  grind

@[legal_model] def emergencyEvidence (allowCommitment written financial tax insurance : Bool) : Bool :=
  (allowCommitment && written) || (financial && tax && insurance)

@[legal_model] def emergencyPolicy (competitive domesticPreferenceApplied imported necessary filed : Bool) : Bool :=
  (!competitive || domesticPreferenceApplied) && (!imported || (necessary && filed))

theorem emergency_competitive_preference (a i n f : Bool)
    (h : emergencyPolicy true a i n f = true) : a = true := by
  simp [emergencyPolicy] at h
  exact h.1

/-- Inputs are workday ordinals. For `.emergencyClassified` information
    release follows the classified rules instead (`itemRule`). On actual inability to publish promptly
    the alternative upper bound runs from end of emergency. -/
@[legal_model] def emergencyPost (determined posted : Nat) (canPublish : Bool) (ended : Nat)
    (designated : Bool) : Bool :=
  designated && determined ≤ posted &&
  posted ≤ (if canPublish then determined + 10 else ended + 5)

theorem no_extension_by_choice (d p e : Nat) (h : d + 10 < p) (m : Bool) :
    emergencyPost d p true e m = false := by simp [emergencyPost, Nat.not_le.mpr h]

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive AddReview where
  | outside | withinPrinciple | exceptionReview
  deriving DecidableEq, Repr

/-- Article 15 uses 原则上. An excess triggers review rather than a conclusive
    assertion of illegality. The prior contract must predate the emergency. -/
@[legal_model] def emergencyAdd (r : Track) (lawfulPrior insufficient originalSupplier same : Bool)
    (o a x : Nat) : AddReview :=
  if r.validEmergency && lawfulPrior && insufficient && originalSupplier && same &&
      0 < o && 0 < x then
    if 10 * (a + x) ≤ 3 * o then .withinPrinciple else .exceptionReview
  else .outside

theorem emergency_margin (o a x : Nat) (h : 0 < x)
    (ten : topUp o a x true false true = true) :
    emergencyAdd .emergency true true true true o a x = .withinPrinciple := by
  simp [topUp] at ten
  have hp : 0 < o := by omega
  have m : 10 * (a+x) ≤ 3 * o := by omega
  simp [emergencyAdd, Track.validEmergency, hp, h, m]

theorem separate_caps :
    topUp 100 6 5 true false true = false ∧
    emergencyAdd .emergency true true true true 100 6 5 = .withinPrinciple ∧
    emergencyAdd .emergency true true true true 100 6 25 = .exceptionReview := by decide

/-- 律师清单第7条的两种读法：财库〔2026〕12号第10条第3款（免批准）、第15条（添购原则上
    不超过30%）对非不可抗力类突发事件是否有效。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive EmergencyCapReading where
  /-- GPL-085 只排除"严重自然灾害和其他不可抗力"引起的紧急采购（及涉密采购）；其他突发
      事件仍适用政府采购法：GPL-031(三) 的10%、GPL-027 的批准不被部门文件放宽。 -/
  | statuteUnlessForceMajeure
  /-- 12号文对一切有效的紧急采购都适用（即 `emergencyAdd`、`financeGate`）。 -/
  | measureForAll
  deriving DecidableEq, Repr

@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive EmergencyAddVerdict where
  | outside | allowed | overStatuteCap | exceptionReview
  deriving DecidableEq, Repr

/-- 该口径下仍受政府采购法约束：非不可抗力引起、非涉密的有效紧急采购。 -/
@[legal_model] def statuteBinds (reading : EmergencyCapReading) (forceMajeure : Bool) (r : Track) : Bool :=
  reading == .statuteUnlessForceMajeure && !forceMajeure && r == .emergency

-- 建议口径（律师清单第7条，待律师确认）：非不可抗力引起的紧急采购，添购仍以原合同金额10%为上限（GPL-031(三)），超过即不得按单一来源添购；另一读法：`reading := .measureForAll`
/-- 12号文第15条添购的默认口径版。`forceMajeure`：事件属严重自然灾害或其他不可抗力
    （外部认定，同 `Scope.causedByForceMajeure`）。 -/
@[legal_model] def emergencyAddDefault (forceMajeure : Bool) (r : Track)
    (lawfulPrior insufficient originalSupplier same : Bool) (o a x : Nat)
    (reading : EmergencyCapReading := .statuteUnlessForceMajeure) : EmergencyAddVerdict :=
  match emergencyAdd r lawfulPrior insufficient originalSupplier same o a x with
  | .outside => .outside
  | .withinPrinciple =>
    if statuteBinds reading forceMajeure r && !topUp o a x true false true then .overStatuteCap
    else .allowed
  | .exceptionReview =>
    if statuteBinds reading forceMajeure r then .overStatuteCap else .exceptionReview

-- 建议口径（律师清单第7条，待律师确认）：非不可抗力引起的紧急采购，达到数额标准改用其他方式仍须 GPL-027 的批准；另一读法：`reading := .measureForAll`
@[legal_model] def financeGateDefault (forceMajeure : Bool) (r : Track) (k : Subject) (budget threshold : Nat)
    (m : Method) (a : Approval)
    (reading : EmergencyCapReading := .statuteUnlessForceMajeure) : Option Bool :=
  if statuteBinds reading forceMajeure r then some (approvalGate k budget threshold m a)
  else financeGate r k budget threshold m a

/-- Diagnostic for the encouraged percentage, never an invalidation test. -/
@[legal_model] def prepayTarget (hasPrepayment : Bool) (contract paid : Nat) : Option Bool :=
  if hasPrepayment && 0 < contract && paid ≤ contract then some (decide (2*contract ≤ 5*paid))
  else none


/-- Proposed emergency direct purchase. Recompute the track on this record,
    so the caller cannot enter the approval waiver just by choosing a label. -/
@[legal_model] def directFromRecord (yr mo : Nat) (s : Scope) (e : Emergency)
    (blocked quality experienced costs comparables reasonable terms : Bool) : Bool :=
  emergencyDirect (track yr mo s e) blocked quality experienced costs comparables reasonable terms

theorem direct_chain (yr mo : Nat) (s : Scope) (e : Emergency)
    (b q x c p r t : Bool) (h : directFromRecord yr mo s e b q x c p r t = true) :
    emergencyInForce yr mo = true ∧ e.internalDecision = true ∧ e.stillShort = true ∧
      b = true ∧ q = true ∧ r = true := by
  simp [directFromRecord, emergencyDirect, Track.validEmergency] at h
  obtain ⟨date, scope, internal⟩ := emergency_launch yr mo s e h.1.1.1.1.1.1.1
  simp [emergencyScope] at scope
  grind

/-- 第27条 does not list the method among the matters handed to the classified
    rules, so direct purchase (第10条第2款) remains open to a secret emergency
    purchase on the same conditions. -/
theorem secret_direct (b q x c p r t : Bool) :
    emergencyDirect .emergencyClassified b q x c p r t =
      emergencyDirect .emergency b q x c p r t := rfl

@[legal_model] def emergencyDemand (clear quantity quality delivery safeguards alternativePlan
    delegated within : Bool) : Bool :=
  clear && quantity && quality && delivery && safeguards && alternativePlan &&
    (!delegated || within)

@[legal_model] def emergencyContract (written short shortAgreed parties item quantity quality
    acceptance price payment liability : Bool) : Bool :=
  written && (!short || (shortAgreed && parties && item && quantity && quality &&
    acceptance && price && payment && liability))

theorem short_not_oral (a b c d e f g h i : Bool) :
    emergencyContract false true a b c d e f g h i = false := rfl

@[legal_model] def emergencyPerformance (accordingToTerms item quantity quality budget specialPayment
    specialObeyed paidAsAgreed : Bool) : Bool :=
  accordingToTerms && item && quantity && quality && budget &&
    (if specialPayment then specialObeyed else paidAsAgreed)

@[legal_model] def emergencyArchive (years : Nat) (complete reason project budget price method simplification
    direct negotiationLog imported importReason awardBasis panel : Bool) : Bool :=
  15 ≤ years && complete && reason && project && budget && price && method && simplification &&
    (!direct || negotiationLog) && (!imported || importReason) && awardBasis && panel

theorem direct_log_required (n : Nat) (a b c d e f g h i j k : Bool) :
    emergencyArchive n a b c d e f g true false h i j k = false := by
  simp [emergencyArchive]

@[legal_model] def emergencyOversight (annual sameLevel truthful documents : Bool) : Bool :=
  annual && sameLevel && truthful && documents

/-- 第21条 "违反本办法规定启动紧急采购、规避政府采购程序的": the two
    behaviours are joined by a 顿号 and read as alternatives; either one is
    referred for liability under the GPL and related rules. -/
@[legal_model] def emergencyAbuse (unlawfulLaunch evasion : Bool) : Bool := unlawfulLaunch || evasion

theorem abuse_either (a b : Bool) :
    emergencyAbuse a b = true ↔ a = true ∨ b = true := by simp [emergencyAbuse]

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive EmergencyRole where
  | buyer | agent | vendor | panel
  deriving Repr, DecidableEq

@[legal_model] def emergencyTransfer (role : EmergencyRole) (suspected collusion bribery falseClaims
    exclusion obstruction : Bool) : Bool :=
  suspected && (collusion || bribery ||
    (role == .vendor && (falseClaims || exclusion || obstruction)))

theorem no_automatic_crime (role : EmergencyRole) (a b c d e : Bool) :
    emergencyTransfer role false a b c d e = false := rfl

@[legal_model] def emergencyTerm (loan grant different stateHarm publicHarm : Bool) : Bool :=
  loanTerm (loan || grant) different stateHarm publicHarm

theorem grant_differs : emergencyTerm false true true false false = true ∧
    loanTerm false true false false = false := by decide

theorem start_boundary : emergencyInForce 2026 9 = false ∧
    emergencyInForce 2026 10 = true := by decide

end RuleGauge.Route

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Route.Emergency

@[legal_model] def ruleEM029 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 29, "条文"⟩,
      "本办法自2026年10月1日起施行。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2026〕12号第29条为依据，核对紧急采购中本组函数列明的条件。"
    scopeNote := "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。" }
  @RuleGauge.Route.emergencyInForce

@[legal_model] def ruleEM002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 2, "条文"⟩,
      "本办法所称紧急采购，是指各级国家机关、事业单位和团体组织（以下简称采购人）为有效应对严重自然灾害等突发事件，以及紧急国防、外交等其他不可抗力事件，在现有应急储备不足，经紧急调拨或者支援后仍无法满足应急需要的紧急情况下，使用预算资金采购依法制定的集中采购目录以内的或者采购限额标准以上的货物、工程和服务的行为。本办法所称突发事件，是指突然发生，造成或者可能造成严重社会危害，需要采取应急处置措施予以应对的自然灾害、事故灾难、公共卫生事件和社会安全事件，具体范围依照《中华人民共和国突发事件应对法》、《国家突发事件总体应急预案》等法律、行政法规和国家有关规定确定。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2026〕12号第2条为依据，核对紧急采购中本组函数列明的条件。"
    scopeNote := "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。"
    supporting := [
      ⟨⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 3, "条文"⟩,
      "采购人开展紧急采购活动，适用本办法。采购人在非紧急情况下，根据国家应急物资储备管理要求、本单位应急预案或者为应对不可抗力事件事先开展的货物、工程和服务采购，不属于本办法所称的紧急采购，适用《中华人民共和国政府采购法》有关规定。其中，政府采购工程进行招标投标的，适用《中华人民共和国招标投标法》有关规定。紧急采购项目以采购人自行组织实施为主，需要委托采购代理机构的，采购代理机构应当在委托的范围内依法开展采购活动。"⟩, .relatedProvision, "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。"⟩] }
  (
    @RuleGauge.Route.Emergency.crisis,
    @RuleGauge.Route.emergencyScope)

@[legal_model] def ruleEM003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 3, "条文"⟩,
      "采购人开展紧急采购活动，适用本办法。采购人在非紧急情况下，根据国家应急物资储备管理要求、本单位应急预案或者为应对不可抗力事件事先开展的货物、工程和服务采购，不属于本办法所称的紧急采购，适用《中华人民共和国政府采购法》有关规定。其中，政府采购工程进行招标投标的，适用《中华人民共和国招标投标法》有关规定。紧急采购项目以采购人自行组织实施为主，需要委托采购代理机构的，采购代理机构应当在委托的范围内依法开展采购活动。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2026〕12号第3条为依据，核对紧急采购中本组函数列明的条件。"
    scopeNote := "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。"
    supporting := [
      ⟨⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 7, "条文"⟩,
      "突发事件或者其他不可抗力事件发生后，采购人应当结合事件的紧急程度、发展势态和可能造成的危害程度，按照政府间事权划分和“分级负责、属地管理”原则，利用现有物资储备和资源开展应急处置和救援工作。在现有物资储备和资源不足，经紧急调拨或支援后仍无法满足现场应急处置和援救需要的，采购人经内部会商决策，启动紧急采购。应急处置和救援中的紧急调拨按照《中华人民共和国突发事件应对法》等法律、行政法规和国家有关规定执行。"⟩, .relatedProvision, "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。"⟩] }
  (
    @RuleGauge.Route.Track.validEmergency,
    @RuleGauge.Route.track)

@[legal_model] def ruleEM008 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 8, "条文"⟩,
      "采购人应当根据及时应对突发事件或其他不可抗力事件的实际需要，综合考虑历史成交信息、市场供给情况等，确定紧急采购标的的品种、数量、质量标准和交付时间等技术要求和商务要求，确保需求清楚明确，便于执行。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2026〕12号第8条为依据，核对紧急采购中本组函数列明的条件。"
    scopeNote := "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。" }
  (
    @RuleGauge.Route.itemRule,
    @RuleGauge.Route.emergencyDemand)

@[legal_model] def ruleEM010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 10, "条文"⟩,
      "采购人应当结合突发事件严重程度、可能造成的影响范围、时间紧迫程度、市场供给情况和供应商响应能力等因素，确定紧急采购的方式,原则上以竞争性谈判、竞争性磋商、询价等竞争性采购方式为主，通过竞争择优选择供应商。因时间极为紧迫、市场供给渠道受限等原因，采用竞争性采购方式不能满足需要的，采购人可以向供应商直接采购，在保证采购项目质量的基础上，组织具有相关经验的专业人员根据采购标的成本和同类项目合同价格与供应商协商确定合理价格，明确合同条件。公开招标数额标准以上的项目，拟采用其他采购方式的，由采购人自行确定，无须获得设区的市、自治州以上人民政府财政部门的批准。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2026〕12号第10条为依据，核对紧急采购中本组函数列明的条件。"
    scopeNote := "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。" }
  (
    @RuleGauge.Route.financeGate,
    @RuleGauge.Route.emergencyDirect,
    @RuleGauge.Route.financeGateDefault,
    @RuleGauge.Route.directFromRecord)

@[legal_model] def ruleEM011 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 11, "条文"⟩,
      "紧急采购采用竞争性采购方式的，可以根据实际情况简化采购程序。采购人可以发出邀请书直接邀请供应商参与紧急采购。提交投标、响应文件或者通过资格审查、符合性审查的供应商只有两家或者一家，采购文件没有不合理条款的，可以继续开展采购活动。采购人可以根据事件的紧急程度缩短供应商的投标、响应时间。采购人可以自行确定评审委员会中的采购人代表和评审专家数量。需要评审专家参与评审的，采购人可以自行选定相应专业领域的评审专家。具体人员组成比例、评审专家选取办法等按照采购人内部控制管理制度确定。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2026〕12号第11条为依据，核对紧急采购中本组函数列明的条件。"
    scopeNote := "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。" }
  (
    @RuleGauge.Route.emergencyFew,
    @RuleGauge.Route.emergencyEvidence)

@[legal_model] def ruleEM012 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 12, "条文"⟩,
      "紧急采购原则上应当采购本国货物、工程和服务。采用竞争性采购方式的，在采购活动中按照国务院有关规定对本国产品给予价格评审优惠。确需采购进口产品的，采购人自行确定并组织实施后，报主管预算单位备案，无须获得设区的市、自治州以上人民政府财政部门的批准。在保证采购需求和时效性的前提下，鼓励采购人优先采购有利于落实促进中小企业发展、支持科技创新、保护环境、促进绿色低碳循环发展、扶持不发达地区和少数民族地区等政策目标的货物、工程和服务。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2026〕12号第12条为依据，核对紧急采购中本组函数列明的条件。"
    scopeNote := "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。" }
  @RuleGauge.Route.emergencyPolicy

@[legal_model] def ruleEM013 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 13, "条文"⟩,
      "采购人应当自中标、成交供应商确定之日起十个工作日内，在省级以上人民政府财政部门指定的媒体上发布采购结果公告。不具备及时发布条件的，最晚应当在紧急情况结束后五个工作日内发布。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2026〕12号第13条为依据，核对紧急采购中本组函数列明的条件。"
    scopeNote := "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。" }
  @RuleGauge.Route.emergencyPost

@[legal_model] def ruleEM015 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 15, "条文"⟩,
      "紧急情况下，紧急情况出现前依法采购的货物、工程或者服务不能满足应急处置和援救需要的，采购人可以从原供应商处添购或者追加与合同标的相同的货物、工程或者服务，添购或者追加的采购总额原则上不得超过原合同采购金额的百分之三十。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2026〕12号第15条为依据，核对紧急采购中本组函数列明的条件。"
    scopeNote := "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。" }
  (
    @RuleGauge.Route.emergencyAdd,
    @RuleGauge.Route.statuteBinds,
    @RuleGauge.Route.emergencyAddDefault)

@[legal_model] def ruleEM017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 17, "条文"⟩,
      "采购人开展紧急采购，应当执行预算管理有关规定。采购人应当按照合同约定的资金支付方式、时间和条件，及时向供应商支付合同资金。对于有预付安排的合同，鼓励采购人将合同预付款比例提高到百分之四十以上，保障紧急采购活动有序开展。法律、行政法规和国家有关规定对应急物资费用支付有规定的，从其规定。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2026〕12号第17条为依据，核对紧急采购中本组函数列明的条件。"
    scopeNote := "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。" }
  @RuleGauge.Route.prepayTarget

@[legal_model] def ruleEM014 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 14, "条文"⟩,
      "紧急采购合同采用书面形式订立。采购文件约定适用简式合同的，简式合同应当包括当事人名称或姓名，采购标的名称、质量、数量，履约验收标准，合同价款及支付，违约责任等基本内容。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2026〕12号第14条为依据，核对紧急采购中本组函数列明的条件。"
    scopeNote := "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。" }
  @RuleGauge.Route.emergencyContract

@[legal_model] def ruleEM016 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 16, "条文"⟩,
      "采购人应当严格按照合同确定的履约验收标准，组织对供应商履约情况进行验收，确认采购品种和数量准确无误、质量合格，确保紧急采购质效。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2026〕12号第16条为依据，核对紧急采购中本组函数列明的条件。"
    scopeNote := "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。" }
  @RuleGauge.Route.emergencyPerformance

@[legal_model] def ruleEM018 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 18, "条文"⟩,
      "采购人、采购代理机构应当妥善完整保管每项紧急采购活动的文件资料。文件资料自采购结束之日起至少保存十五年。文件资料包括采购活动记录，采购文件，投标、响应文件，评审报告，采购合同，验收证明以及其他有关文件、资料。采购活动记录至少应当包括下列内容：（一）启动紧急采购的情况说明；（二）采购项目类别、名称；（三）采购项目预算、资金构成和合同价格；（四）采用的采购方式及简化程序。采用直接采购方式的，直接采购的协商情况记录；（五）采购进口产品的理由；（六）评审标准及确定中标、成交供应商的理由；（七）评审委员会成员名单及评审专家选取方式。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2026〕12号第18条为依据，核对紧急采购中本组函数列明的条件。"
    scopeNote := "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。" }
  @RuleGauge.Route.emergencyArchive

@[legal_model] def ruleEM019 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 19, "条文"⟩,
      "主管预算单位按照政府采购信息统计工作要求，按年度向同级财政部门报送本部门紧急采购项目情况。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2026〕12号第19条为依据，核对紧急采购中本组函数列明的条件。"
    scopeNote := "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。"
    supporting := [
      ⟨⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 20, "条文"⟩,
      "财政部门会同应急管理部门对紧急采购项目实施情况进行监督检查。紧急采购当事人应当如实反映情况，提供有关材料。"⟩, .relatedProvision, "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。"⟩] }
  @RuleGauge.Route.emergencyOversight

@[legal_model] def ruleEM021 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 21, "条文"⟩,
      "采购人违反本办法规定启动紧急采购、规避政府采购程序的，依照政府采购法等有关法律、行政法规追究法律责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2026〕12号第21条为依据，核对紧急采购中本组函数列明的条件。"
    scopeNote := "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。"
    supporting := [
      ⟨⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 22, "条文"⟩,
      "采购人存在与供应商、采购代理机构或者评审委员会成员恶意串通，在紧急采购活动中收受贿赂或者获取其他不正当利益等行为的，对负有责任的领导人员和直接责任人员，按照《中华人民共和国监察法》、《中华人民共和国公务员法》等法律、行政法规追究相应责任；涉嫌犯罪的，依法移送有关机关处理。"⟩, .relatedProvision, "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。"⟩,
      ⟨⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 23, "条文"⟩,
      "供应商存在提供虚假材料谋取中标、成交，采取不正当手段诋毁、排挤其他供应商，与采购人、其他供应商、采购代理机构或者评审委员会成员恶意串通，向采购人、采购代理机构或者评审委员会成员行贿或者提供其他不正当利益，拒不配合有关部门监督检查或者提供虚假情况等行为，涉嫌犯罪的，依法移送有关机关处理。"⟩, .relatedProvision, "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。"⟩,
      ⟨⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 24, "条文"⟩,
      "采购代理机构及其工作人员存在与供应商、采购人或者评审委员会成员恶意串通，在紧急采购活动中收受贿赂或者获取其他不正当利益等行为，评审委员会成员存在与采购人、供应商或者采购代理机构恶意串通，在紧急采购活动中收受贿赂或者获取其他不正当利益等行为，涉嫌犯罪的，依法移送有关机关处理。"⟩, .relatedProvision, "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。"⟩] }
  @RuleGauge.Route.emergencyAbuse

@[legal_model] def ruleEM023 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 23, "条文"⟩,
      "供应商存在提供虚假材料谋取中标、成交，采取不正当手段诋毁、排挤其他供应商，与采购人、其他供应商、采购代理机构或者评审委员会成员恶意串通，向采购人、采购代理机构或者评审委员会成员行贿或者提供其他不正当利益，拒不配合有关部门监督检查或者提供虚假情况等行为，涉嫌犯罪的，依法移送有关机关处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2026〕12号第23条为依据，核对紧急采购中本组函数列明的条件。"
    scopeNote := "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。" }
  @RuleGauge.Route.emergencyTransfer

@[legal_model] def ruleEM025 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-em" "紧急采购管理暂行办法", "2026-10-01", 25, "条文"⟩,
      "使用国际组织和外国政府贷款、赠款进行的紧急采购，贷款方、资金提供方与中方达成的协议对采购的具体条件另有规定的，可以适用其规定，但不得损害国家利益和社会公共利益。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2026〕12号第25条为依据，核对紧急采购中本组函数列明的条件。"
    scopeNote := "紧急情形、准入、简化程序与合同履行分别判断，原则性限制保留审查分支。" }
  @RuleGauge.Route.emergencyTerm

end RuleGauge.Sources.Route.Emergency

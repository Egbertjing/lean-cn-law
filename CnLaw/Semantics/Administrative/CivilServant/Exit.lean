import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公务员法》退出公职与人事处理期限
2018 年修订，2019-06-01 施行。第85–90、93、96条。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_6af2e9cf52224593b4dc15258bb34860.html

先看辞去公职与辞去领导职务，再看辞退事由、保护、通知和提前退休，最后核办理期限。
日数和整年数由外部核算。事实未查明用 undetermined，数值未查明用 none。
各条件核对与机关实际决定分开。所有输入限同一人、同一次程序。
-/

namespace CnLaw.Semantics.CivilServant.Exit
open CnLaw CnLaw.Organization

@[legal_auxiliary "通用三值存在量词，空表无见证"]
private def anyOf {α : Type} (xs : List α) (p : α → FactStatus) : FactStatus :=
  xs.foldr (fun x acc => (p x).or acc) .negated

@[legal_auxiliary "只在适用域已核实时报告结果"]
private def inScope (domain result : FactStatus) : FactStatus :=
  if domain = .established then result else .undetermined

@[legal_auxiliary "将可选自然数上的布尔检验提升到三值逻辑"]
private def testCount (n : Option Nat) (p : Nat → Bool) : FactStatus :=
  match n with
  | none => .undetermined
  | some x => .ofBool (p x)

/-- 第一项是截至观察时点是否仍在期限内，第二项是批复是否同意。 -/
@[legal_model] def resignation : LegalModel
    (FactStatus → FactStatus → Option Nat → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 85, "1"⟩,
        "公务员辞去公职，应当向任免机关提出书面申请。任免机关应当自接到申请之日起三十日内予以审批，其中对领导成员辞去公职的申请，应当自接到申请之日起九十日内予以审批。"⟩
     methods := [.literal]
     conclusion := "内含届满日。领导成员身份不明时仅在两种期限结论一致时确定。时间不能代替批复。"
     scopeNote := "任免机关接到公务员书面申请后。未获答复且批复不明时不推定同意或拒绝。"
     externalFacts := ["书面申请是否已送达相应机关、领导成员身份、已计日数、批复是否同意。"] },
   fun received leader days consent =>
     let timely := testCount days (· ≤ 30)
     let longer := testCount days (· ≤ 90)
     (inScope received (timely.or (leader.and longer)), inScope received consent)⟩

theorem resignation_windows (d : Nat) (l : FactStatus) :
    resignation.expected .established l (some d) .undetermined =
      (if d ≤ 30 then .established else if 90 < d then .negated else l, .undetermined) := by
  by_cases h : d ≤ 30
  · have k : d ≤ 90 := by omega
    cases l <;> simp [resignation, inScope, testCount, h, k] <;> rfl
  by_cases k : d ≤ 90
  · cases l <;> simp [resignation, inScope, testCount, h, k, Nat.not_lt.mpr k] <;> rfl
  cases l <;> simp [resignation, inScope, testCount, h, k, Nat.lt_of_not_ge k] <;> rfl

theorem unverified_receipt_or_clock (l c : FactStatus) (d : Option Nat) :
    resignation.expected .undetermined l d c = (.undetermined, .undetermined) ∧
    resignation.expected .established l none c = (.undetermined, c) := by
  cases l <;> exact ⟨rfl, rfl⟩

@[legal_model, legal_non_action] inductive Bar where
  | minimum -- 未满国家规定的最低服务年限的
  | sensitive -- 在涉及国家秘密等特殊职位任职或者离开上述职位不满国家规定的脱密期限的
  | unfinished -- 重要公务尚未处理完毕，且须由本人继续处理的
  | scrutiny -- 正在接受审计、纪律审查、监察调查，或者涉嫌犯罪，司法程序尚未终结的
  | other -- 法律、行政法规规定的其他不得辞去公职的情形
  deriving DecidableEq, Repr

@[legal_model] def bars : LegalModel (List Bar) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 86, "1"⟩,
        "公务员有下列情形之一的，不得辞去公职："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_045", "2019-06-01", 86, "1.1"⟩,
        "（一）未满国家规定的最低服务年限的；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨⟨.registered "cn_04_045", "2019-06-01", 86, "1.2"⟩,
        "（二）在涉及国家秘密等特殊职位任职或者离开上述职位不满国家规定的脱密期限的；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨⟨.registered "cn_04_045", "2019-06-01", 86, "1.3"⟩,
        "（三）重要公务尚未处理完毕，且须由本人继续处理的；"⟩, .relatedProvision, "第3项。"⟩,
       ⟨⟨⟨.registered "cn_04_045", "2019-06-01", 86, "1.4"⟩,
        "（四）正在接受审计、纪律审查、监察调查，或者涉嫌犯罪，司法程序尚未终结的；"⟩, .relatedProvision, "第4项。"⟩,
       ⟨⟨⟨.registered "cn_04_045", "2019-06-01", 86, "1.5"⟩,
        "（五）法律、行政法规规定的其他不得辞去公职的情形。"⟩, .relatedProvision, "第5项。"⟩]
     conclusion := "各项择一，项内条件按各自规定判断。"
     scopeNote := "仅列第86条的法定分支，个案事实及其他规范依据另核。" },
   [.minimum, .sensitive, .unfinished, .scrutiny, .other]⟩

@[legal_model] def barsTerms : LegalModel.EnumerationMapping bars :=
  { entries := [("未满国家规定的最低服务年限的", [.minimum]),
                ("在涉及国家秘密等特殊职位任职或者离开上述职位不满国家规定的脱密期限的", [.sensitive]),
                ("重要公务尚未处理完毕，且须由本人继续处理的", [.unfinished]),
                ("正在接受审计、纪律审查、监察调查，或者涉嫌犯罪，司法程序尚未终结的", [.scrutiny]),
                ("法律、行政法规规定的其他不得辞去公职的情形", [.other])] }

@[legal_model] structure ResignationFacts where
  belowMinimum : FactStatus
  servingOrStillRestricted : FactStatus
  importantUnfinished : FactStatus
  personalContinuation : FactStatus
  auditOrReviewOrInvestigation : FactStatus
  suspectedCrime : FactStatus
  judicialPending : FactStatus
  otherStatutoryBar : FactStatus

@[legal_model] def barred : LegalModel (ResignationFacts → FactStatus) :=
  ⟨{ source := bars.reading.source
     supporting := bars.reading.supporting
     methods := [.literal]
     conclusion := "重要公务未结还须本人继续处理。涉嫌犯罪须司法程序未结，审计、纪律审查或监察调查独立成立。"
     scopeNote := "仅核公务员不得辞去公职的条件。特殊职位在任或离任未满脱密期合为一项。"
     externalFacts := ["最低年限、特殊职位及脱密期、未结公务、审查状态和法律或行政法规规定的其他禁止情形。"] },
   fun f => anyOf bars.expected fun
     | .minimum => f.belowMinimum
     | .sensitive => f.servingOrStillRestricted
     | .unfinished => f.importantUnfinished.and f.personalContinuation
     | .scrutiny => f.auditOrReviewOrInvestigation.or (f.suspectedCrime.and f.judicialPending)
     | .other => f.otherStatutoryBar⟩

theorem unfinished_or_pending (u p s j : FactStatus) :
    barred.expected ⟨.negated, .negated, u, p, .negated, s, j, .negated⟩ = .established ↔
      (u = .established ∧ p = .established) ∨ (s = .established ∧ j = .established) := by
  cases u <;> cases p <;> cases s <;> cases j <;> decide

/-- 第三款先核引咎义务，第四款再核责令辞职。 -/
@[legal_model] def leadership : LegalModel (FactStatus → FactStatus → FactStatus →
    FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 87, "4"⟩,
        "领导成员因其他原因不再适合担任现任领导职务的，或者应当引咎辞职本人不提出辞职的，应当责令其辞去领导职务。"⟩
     supporting := [⟨⟨⟨.registered "cn_04_045", "2019-06-01", 87, "3"⟩,
        "领导成员因工作严重失误、失职造成重大损失或者恶劣社会影响的，或者对重大事故负有领导责任的，应当引咎辞去领导职务。"⟩, .relatedProvision, "引咎辞职义务。"⟩]
     methods := [.systematic]
     conclusion := "引咎而未提出与其他不适任是独立的责令事由。仅辞去领导职务不能推出已辞去公职。"
     scopeNote := "只核领导成员。重大损失或恶劣社会影响须由所指失误或失职造成。"
     externalFacts := ["领导成员、严重失误或失职、因果及后果、重大事故领导责任、其他不适任、本人提出辞职。"] },
   fun member fault impact accident unfit offered =>
     let duty := (fault.and impact).or accident
     (inScope member duty, inScope member (unfit.or (duty.and offered.not)))⟩

theorem order_to_resign (a u o : FactStatus) :
    (leadership.expected .established .negated .negated a u o).2 = .established ↔
      u = .established ∨ (a = .established ∧ o = .negated) := by
  cases a <;> cases u <;> cases o <;> decide

example (f i a u o : FactStatus) :
    leadership.expected .negated f i a u o = (.undetermined, .undetermined) := rfl

@[legal_model, legal_non_action] inductive Ground where
  | assessments -- 在年度考核中，连续两年被确定为不称职的
  | incapable -- 不胜任现职工作，又不接受其他安排的
  | restructuring -- 因所在机关调整、撤销、合并或者缩减编制员额需要调整工作，本人拒绝合理安排的
  | misconduct -- 不履行公务员义务，不遵守法律和公务员纪律，经教育仍无转变，不适合继续在机关工作，又不宜给予开除处分的
  | absence -- 旷工或者因公外出、请假期满无正当理由逾期不归连续超过十五天，或者一年内累计超过三十天的
  deriving DecidableEq, Repr

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 88, "1"⟩,
        "公务员有下列情形之一的，予以辞退："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_045", "2019-06-01", 88, "1.1"⟩,
        "（一）在年度考核中，连续两年被确定为不称职的；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨⟨.registered "cn_04_045", "2019-06-01", 88, "1.2"⟩,
        "（二）不胜任现职工作，又不接受其他安排的；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨⟨.registered "cn_04_045", "2019-06-01", 88, "1.3"⟩,
        "（三）因所在机关调整、撤销、合并或者缩减编制员额需要调整工作，本人拒绝合理安排的；"⟩, .relatedProvision, "第3项。"⟩,
       ⟨⟨⟨.registered "cn_04_045", "2019-06-01", 88, "1.4"⟩,
        "（四）不履行公务员义务，不遵守法律和公务员纪律，经教育仍无转变，不适合继续在机关工作，又不宜给予开除处分的；"⟩, .relatedProvision, "第4项。"⟩,
       ⟨⟨⟨.registered "cn_04_045", "2019-06-01", 88, "1.5"⟩,
        "（五）旷工或者因公外出、请假期满无正当理由逾期不归连续超过十五天，或者一年内累计超过三十天的。"⟩, .relatedProvision, "第5项。"⟩]
     conclusion := "各项择一，项内条件按各自规定判断。"
     scopeNote := "仅列第88条的法定分支，个案事实及其他规范依据另核。" },
   [.assessments, .incapable, .restructuring, .misconduct, .absence]⟩

@[legal_model] def groundsTerms : LegalModel.EnumerationMapping grounds :=
  { entries := [("连续两年被确定为不称职", [.assessments]),
                ("不胜任现职工作", [.incapable]),
                ("本人拒绝合理安排", [.restructuring]),
                ("经教育仍无转变", [.misconduct]),
                ("旷工", [.absence])] }

/-- 连续段与累计数在同一年度观察窗核对。跨窗的连续段可独立送检。 -/
@[legal_model] def absence : LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 88, "1.5"⟩,
        "（五）旷工或者因公外出、请假期满无正当理由逾期不归连续超过十五天，或者一年内累计超过三十天的。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.pending "civil-servant-dismissal-2020" "公务员辞退规定",
        "2020-12-28", 6, "1.5"⟩,
        "（五）旷工或者因公外出、请假期满无正当理由逾期不归连续超过15个工作日，或者1年内累计超过30个工作日的。"⟩,
        .companionNorm, "适用该规定时按工作日计。"⟩]
     conclusion := "超过不含本数，两条路径择一。同窗连续数大于累计数时数据矛盾，暂不判断。"
     scopeNote := "只计旷工或法定无正当理由逾期不归。两个数字同时提供时要求累计涵盖连续段。"
     externalFacts := ["性质、连续性、一年窗口和应计工作日另核。"] },
   fun run total =>
     match run, total with
     | some r, some t =>
       if r > t then .undetermined else .ofBool (decide (15 < r ∨ 30 < t))
     | _, _ => (testCount run (15 < ·)).or (testCount total (30 < ·))⟩

theorem absence_limits (r t : Nat) :
    absence.expected (some r) (some t) =
      if t < r then .undetermined else
      if r ≥ 16 ∨ t ≥ 31 then .established else .negated := by
  by_cases h : 15 < r <;> by_cases k : 30 < t <;>
    simp [absence, h, k, show 16 ≤ r ↔ 15 < r by omega, show 31 ≤ t ↔ 30 < t by omega,
      FactStatus.ofBool]

theorem partial_counts (n : Nat) :
    absence.expected (some n) none = (if 16 ≤ n then .established else .undetermined) ∧
    absence.expected none (some n) = (if 31 ≤ n then .established else .undetermined) ∧
    absence.expected none none = .undetermined := by
  by_cases h : 15 < n <;> by_cases k : 30 < n <;>
    simp [absence, testCount, h, k, show 16 ≤ n ↔ 15 < n by omega,
      show 31 ≤ n ↔ 30 < n by omega] <;> decide

@[legal_model] structure WorkRecord where
  -- 依次为相邻两次年度考核不称职。
  previousUnfit : FactStatus
  currentUnfit : FactStatus
  incapable : FactStatus
  rejectsAlternative : FactStatus
  reorganizationRequiresChange : FactStatus
  rejectsReasonableArrangement : FactStatus
  neglectsDuties : FactStatus
  violatesLawAndDiscipline : FactStatus
  unchangedAfterEducation : FactStatus
  unsuitable : FactStatus
  expulsionInappropriate : FactStatus
  consecutive : Option Nat
  annual : Option Nat

@[legal_model] def cause : LegalModel (WorkRecord → FactStatus) :=
  ⟨{ source := grounds.reading.source
     supporting := grounds.reading.supporting
     methods := [.literal]
     conclusion := "连续两年须相邻年度均不称职。第二至四项各自合取，第五项另核。"
     scopeNote := "仅核辞退事由，仍须检查第89条。"
     externalFacts := ["考核、胜任情况、组织调整导致调岗的必要性、安排及拒绝、教育及处分评价、缺勤。"] },
   fun f => anyOf grounds.expected fun
     | .assessments => f.previousUnfit.and f.currentUnfit
     | .incapable => f.incapable.and f.rejectsAlternative
     | .restructuring => f.reorganizationRequiresChange.and f.rejectsReasonableArrangement
     | .misconduct => .all [f.neglectsDuties, f.violatesLawAndDiscipline,
         f.unchangedAfterEducation, f.unsuitable, f.expulsionInappropriate]
     | .absence => absence.expected f.consecutive f.annual⟩

theorem adjacent_assessments (p c : FactStatus) :
    cause.expected ⟨p, c, .negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated, some 0, some 0⟩ = .established ↔
        p = .established ∧ c = .established := by
  cases p <;> cases c <;> decide

@[legal_model, legal_non_action] inductive Protection where
  | disability -- 因公致残，被确认丧失或者部分丧失工作能力的
  | treatment -- 患病或者负伤，在规定的医疗期内的
  | maternity -- 女性公务员在孕期、产假、哺乳期内的
  | other -- 法律、行政法规规定的其他不得辞退的情形
  deriving DecidableEq, Repr

@[legal_model] def protections : LegalModel (List Protection) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 89, "1"⟩,
        "对有下列情形之一的公务员，不得辞退："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_045", "2019-06-01", 89, "1.1"⟩,
        "（一）因公致残，被确认丧失或者部分丧失工作能力的；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨⟨.registered "cn_04_045", "2019-06-01", 89, "1.2"⟩,
        "（二）患病或者负伤，在规定的医疗期内的；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨⟨.registered "cn_04_045", "2019-06-01", 89, "1.3"⟩,
        "（三）女性公务员在孕期、产假、哺乳期内的；"⟩, .relatedProvision, "第3项。"⟩,
       ⟨⟨⟨.registered "cn_04_045", "2019-06-01", 89, "1.4"⟩,
        "（四）法律、行政法规规定的其他不得辞退的情形。"⟩, .relatedProvision, "第4项。"⟩]
     conclusion := "各项择一，项内条件按各自规定判断。"
     scopeNote := "仅列第89条的法定分支，个案事实及其他规范依据另核。" },
   [.disability, .treatment, .maternity, .other]⟩

@[legal_model] def protectionsTerms : LegalModel.EnumerationMapping protections :=
  { entries := [("因公致残，被确认丧失或者部分丧失工作能力的", [.disability]),
                ("患病或者负伤，在规定的医疗期内的", [.treatment]),
                ("女性公务员在孕期、产假、哺乳期内的", [.maternity]),
                ("法律、行政法规规定的其他不得辞退的情形", [.other])] }

@[legal_model] structure Safeguards where
  disabledOnDuty : FactStatus
  confirmedFullOrPartialLoss : FactStatus
  sickOrInjured : FactStatus
  withinMedicalPeriod : FactStatus
  femaleInProtectedPeriod : FactStatus
  otherStatutoryProtection : FactStatus

/-- 同时保留辞退事由、禁止及两条合读后的辞退条件。 -/
@[legal_model] def dismissal : LegalModel
    (FactStatus → WorkRecord → Safeguards → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := protections.reading.source
     supporting := protections.reading.supporting ++
       [⟨cause.reading.source, .relatedProvision, "一般事由。"⟩]
     methods := [.literal, .systematic]
     conclusion := "不得辞退明确限制一般辞退事由。保护未排除时不能肯定辞退。"
     scopeNote := "前两项只列客观条件，第三项仅对已核实的公务员及相容记录判断。不代替决定或通知。"
     externalFacts := ["公务员身份、因公致残及能力丧失确认、病伤医疗期、女性三期、其他法定保护。"] },
   fun civil f s =>
     let bar := anyOf protections.expected fun
       | .disability => s.disabledOnDuty.and s.confirmedFullOrPartialLoss
       | .treatment => s.sickOrInjured.and s.withinMedicalPeriod
       | .maternity => s.femaleInProtectedPeriod
       | .other => s.otherStatutoryProtection
     let ground := cause.expected f
     let result := inScope civil (ground.and bar.not)
     (ground, bar, match f.consecutive, f.annual with
       | some r, some t => if r > t then .undetermined else result
       | _, _ => result)⟩

/-- 任意超过连续门槛的同窗记录，即使其他事由不明，病伤医疗期仍阻却辞退。 -/
theorem overlap (f : WorkRecord) (s : Safeguards) (r t : Nat) (h : 16 ≤ r) (k : r ≤ t) :
    dismissal.expected .established { f with consecutive := some r, annual := some t }
      { s with sickOrInjured := .established, withinMedicalPeriod := .established } =
      (.established, .established, .negated) := by
  have ha : absence.expected (some r) (some t) = .established := by
    simp [absence_limits, Nat.not_lt.mpr k, h]
  have absorb (x : FactStatus) : x.or .established = .established := by cases x <;> rfl
  have positive (x : FactStatus) : FactStatus.established.or x = .established := by cases x <;> rfl
  simp [positive, dismissal, cause, anyOf, grounds, protections, ha, absorb, Nat.not_lt.mpr k,
    inScope, FactStatus.not, FactStatus.established_and]
  <;> rfl

/-- 累计超限，其他保护已排除时，仅改变医疗期事实即可使结果翻转或待定。 -/
theorem medical_switch (m : FactStatus) (n : Nat) :
    (dismissal.expected .established
      ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated,
       .negated, .negated, .negated, some 15, some (31+n)⟩
      ⟨.negated, .negated, .established, m, .negated, .negated⟩).2.2 = m.not := by
  have ha : absence.expected (some 15) (some (31+n)) = .established := by
    rw [absence_limits]
    split <;> first | omega | split <;> first | rfl | omega
  cases m <;> simp [dismissal, cause, anyOf, grounds, protections, ha,
    show ¬ 31+n < 15 by omega] <;> rfl

theorem inconsistent_or_outside (f : WorkRecord) (s : Safeguards) (r t : Nat) (h : t < r) :
    (dismissal.expected .established { f with consecutive := some r, annual := some t } s).2.2 =
      .undetermined ∧ (dismissal.expected .negated f s).2.2 = .undetermined := by
  constructor
  · simp [dismissal, h]
  · simp [dismissal, inScope]
    split <;> simp

/-- 第90条第一款的程序核对，与实体事由分开。 -/
@[legal_model] def notice : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 90, "1"⟩,
        "辞退公务员，按照管理权限决定。辞退决定应当以书面形式通知被辞退的公务员，并应当告知辞退依据和理由。"⟩
     methods := [.literal]
     conclusion := "按权限决定、书面通知本人、告知依据和理由缺一不可。"
     scopeNote := "仅核已作出的公务员辞退决定的程序要件，不判断效力或待遇。"
     externalFacts := ["管理权限、书面通知本人、告知依据、告知理由。"] },
   fun competent written basis reasons => .all [competent, written, basis, reasons]⟩

theorem notice_complete (a w b r : FactStatus) :
    notice.expected a w b r = .established ↔
      a = .established ∧ w = .established ∧ b = .established ∧ r = .established := by
  simp [notice, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model, legal_non_action] inductive Route where
  | longService -- 工作年限满三十年的
  | nearAge -- 距国家规定的退休年龄不足五年，且工作年限满二十年的
  | other -- 符合国家规定的可以提前退休的其他情形的
  deriving DecidableEq, Repr

@[legal_model] def routes : LegalModel (List Route) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 93, "1"⟩,
        "公务员符合下列条件之一的，本人自愿提出申请，经任免机关批准，可以提前退休："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_045", "2019-06-01", 93, "1.1"⟩,
        "（一）工作年限满三十年的；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨⟨.registered "cn_04_045", "2019-06-01", 93, "1.2"⟩,
        "（二）距国家规定的退休年龄不足五年，且工作年限满二十年的；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨⟨.registered "cn_04_045", "2019-06-01", 93, "1.3"⟩,
        "（三）符合国家规定的可以提前退休的其他情形的。"⟩, .relatedProvision, "第3项。"⟩]
     conclusion := "各项择一，项内条件按各自规定判断。"
     scopeNote := "仅列第93条的法定分支，个案事实及其他规范依据另核。" },
   [.longService, .nearAge, .other]⟩

@[legal_model] def routesTerms : LegalModel.EnumerationMapping routes :=
  { entries := [("工作年限满三十年的", [.longService]),
                ("距国家规定的退休年龄不足五年，且工作年限满二十年的", [.nearAge]),
                ("符合国家规定的可以提前退休的其他情形的", [.other])] }

/-- 年限均指已满的整年。未到退休年龄且距其不足一年时剩余整年数为零。 -/
@[legal_model] def retirement : LegalModel (Option Nat → Option Nat → FactStatus →
    FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := routes.reading.source
     supporting := routes.reading.supporting
     methods := [.literal]
     conclusion := "满含本数，不足不含本数。分别核资格及资格加本人自愿申请和任免机关批准。"
     scopeNote := "否认申请却确认该申请获批时综合判断未决。只核公务员提前退休，已到龄等应当退休情形另按第92条核定。"
     externalFacts := ["工作年限、距国家规定退休年龄年数、国家规定的其他情形、本人申请及相应批准。"] },
   fun service remaining other applied approved =>
     let eligible := anyOf routes.expected fun
       | .longService => testCount service (30 ≤ ·)
       | .nearAge => (testCount remaining (· < 5)).and (testCount service (20 ≤ ·))
       | .other => other
     (eligible, match applied, approved with
       | .negated, .established => .undetermined
       | _, _ => eligible.and (applied.and approved))⟩

theorem retirement_thresholds (y r : Nat) (o a b : FactStatus) :
    (retirement.expected (some y) (some r) o a b).2 = .established ↔
      (30 ≤ y ∨ (r ≤ 4 ∧ 20 ≤ y) ∨ o = .established) ∧ a = .established ∧ b = .established := by
  have either (x z : FactStatus) : x.or z = .established ↔
      x = .established ∨ z = .established := by cases x <;> cases z <;> decide
  have yes (v : Bool) : FactStatus.ofBool v = .established ↔ v = true := by cases v <;> decide
  cases a <;> cases b <;> simp [retirement, routes, anyOf, testCount,
    FactStatus.and_eq_established_iff, either, yes, show r < 5 ↔ r ≤ 4 by omega]

theorem contradictory_approval (y r : Option Nat) (o : FactStatus) :
    (retirement.expected y r o .negated .established).2 = .undetermined := rfl

theorem missing_years (y r : Nat) :
    (retirement.expected none (some r) .negated .established .established).2 = .undetermined ∧
    (retirement.expected (some y) none .negated .established .established).2 =
      (if 30 ≤ y then .established else if 20 ≤ y then .undetermined else .negated) ∧
    (retirement.expected none none .established .established .established).2 = .established := by
  by_cases h : 30 ≤ y <;> by_cases k : 20 ≤ y <;> by_cases j : r < 5 <;>
    simp [retirement, routes, anyOf, testCount, h, k, j] <;> decide

/-- 原处理机关的决定时限与书面告知分列。 -/
@[legal_model] def review : LegalModel (Option Nat → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 96, "1"⟩,
        "原处理机关应当自接到复核申请书后的三十日内作出复核决定，并以书面形式告知申请人。受理公务员申诉的机关应当自受理之日起六十日内作出处理决定；案情复杂的，可以适当延长，但是延长时间不得超过三十日。"⟩
     methods := [.literal]
     conclusion := "接到复核申请书后计至作决定，三十日含本数。另核书面告知。"
     scopeNote := "仅核已作复核决定的原处理机关，不给告知另设日期。"
     externalFacts := ["决定时已计日数、是否书面告知申请人。"] },
   fun days written => (testCount days (· ≤ 30), written)⟩

theorem review_limit (d : Nat) (w : FactStatus) :
    review.expected (some d) w = (if 31 ≤ d then .negated else .established, w) ∧
    review.expected none w = (.undetermined, w) := by
  by_cases h : d ≤ 30 <;> simp [review, testCount, show 31 ≤ d ↔ ¬ d ≤ 30 by omega, h] <;>
    rfl

/-- 先核延长条件，再核决定时限。延长条件未满足或未明时，仍保留基本期限和绝对上限。 -/
@[legal_model] def appeal : LegalModel
    (FactStatus → FactStatus → Option Nat → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := review.reading.source
     methods := [.literal]
     conclusion := "受理至决定六十日内，复杂且适当才可延长，最多另加三十日。零表示未延长。"
     scopeNote := "第一项核延长期安排，第二项核能否据此认定按时。无合规延长不能把第61日至90日算作按时。"
     externalFacts := ["案情复杂性、延长是否适当、实际延长日数、受理机关决定时已计日数。"] },
   fun complex proper extra days =>
     let valid := match extra with
       | some 0 => FactStatus.established
       | some n => (complex.and proper).and (.ofBool (n ≤ 30))
       | none => .undetermined
     let timely := match days with
       | none => FactStatus.undetermined
       | some d =>
         if d ≤ 60 then .established
         else if 90 < d then .negated
         else (complex.and proper).and (valid.and (testCount extra (fun n => d ≤ 60 + n)))
     (valid, timely)⟩

theorem appeal_limits (n d : Nat) :
    appeal.expected .established .established (some n) (some d) =
      (if 31 ≤ n then .negated else .established,
       if d ≤ 60 ∨ (n ≤ 30 ∧ d ≤ 60 + n) then .established else .negated) := by
  have combine (x y : Bool) :
      (FactStatus.ofBool x).and (.ofBool y) = .ofBool (x && y) := by
    cases x <;> cases y <;> rfl
  cases n <;> simp [appeal, testCount, FactStatus.established_and, combine] <;>
    simp [FactStatus.ofBool] <;> grind

theorem extension_requires_both (n : Nat) (c p : FactStatus) :
    (appeal.expected c p (some (n+1)) none).1 = .established ↔
      c = .established ∧ p = .established ∧ n < 30 := by
  simp [appeal, FactStatus.and_eq_established_iff, and_assoc, FactStatus.ofBool]
  <;> grind

theorem unknown_extension (c p : FactStatus) (d : Nat) (n : Option Nat) :
    (appeal.expected c p n none).2 = .undetermined ∧
    appeal.expected c p none (some d) =
      (.undetermined, if d ≤ 60 then .established else if d ≥ 91 then .negated
                      else (c.and p).and .undetermined) := by
  simp [appeal, testCount, show 91 ≤ d ↔ 90 < d by omega]
  <;> rfl

-- 防止成组挪动模型时错配主条、款项，尤其区分辞去公职与辞去领导职务。
example :
    [resignation.reading.source, barred.reading.source, leadership.reading.source,
     cause.reading.source, absence.reading.source, dismissal.reading.source,
     notice.reading.source, retirement.reading.source, review.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(85, "1"), (86, "1"), (87, "4"), (88, "1"), (88, "1.5"),
     (89, "1"), (90, "1"), (93, "1"), (96, "1")] := by decide

end CnLaw.Semantics.CivilServant.Exit

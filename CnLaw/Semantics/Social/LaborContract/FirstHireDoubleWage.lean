import CnLaw.Semantics.Social.LaborContract.Basic

/-! Labor Contract Law Arts. 10(2), 14(3), 82(1), Implementing Regulation
Arts. 6(2), 7, and Labor Dispute Interpretation (II) Arts. 6, 7, 9. -/

namespace CnLaw.Semantics.FirstHireDoubleWage

/-- Gregorian day ordinals. The calendar provider certifies the first day
after the initial month, the first day at the one-year threshold, and the
boundaries of all complete calculation months inside that window. Month
boundaries are not inferred by adding 30 or 365 days. The source of the
applicable month partition is external to this model. -/
@[legal_auxiliary "外部核定的公历日序与完整计算月边界容器，不作法律判断"]
structure Calendar where
  hired : Nat
  firstChargeable : Nat
  anniversary : Nat
  firstFullMonth : Nat
  fullMonthEnds : List Nat -- exclusive ends of consecutive complete months

/-- Check the shape of the calendar, not the external legal certification. -/
@[legal_auxiliary "日历输入的形状检查，不核定法定月份划分"]
def Calendar.Valid (c : Calendar) : Prop :=
  0 < c.hired ∧ c.hired < c.firstChargeable ∧ c.firstChargeable < c.anniversary ∧
  c.firstChargeable ≤ c.firstFullMonth ∧ c.firstFullMonth ≤ c.anniversary ∧
  c.fullMonthEnds.length ≤ 11 ∧
  (c.firstFullMonth :: c.fullMonthEnds).Pairwise (· < ·) ∧
  (∀ d ∈ c.fullMonthEnds, d ≤ c.anniversary)

instance (c : Calendar) : Decidable c.Valid := by unfold Calendar.Valid; infer_instance

@[legal_model, legal_non_action] inductive Art7Ground where
  | forceMajeure
  | workerIntentOrGrossNegligence
  | otherUnderLawOrAdministrativeRegulation
  deriving Repr, DecidableEq

/-- Evidence classification for the entire candidate period. The employer
must prove that the ground caused the failure to conclude a written
contract. Use pending if the defense remains unresolved or affects only
part of the interval. -/
@[legal_auxiliary "举证结果的三分类输入；法定免责事由见 Art7Ground"]
inductive Art7Evidence where
  | noExceptionEstablished
  | employerProved (ground : Art7Ground)
  | pending
  deriving Repr, DecidableEq

@[legal_auxiliary "外部核定事实的输入容器"]
structure Facts where
  calendar : Calendar
  /-- Confirmed first and continuous employment with the same employer up
  to the relevant boundary, and that Interpretation (II) applies. -/
  scopeConfirmed : Bool
  /-- Some day certifies when the first valid written contract was actually
  concluded, not a retroactive effective date. A signing date after one year
  alone does not establish whether the document satisfies Article 9. None certifies no written
  contract through verifiedThrough. Unknown signing status is outside the
  confirmed scope. -/
  signedOn : Option Nat
  verifiedThrough : Nat
  art7 : Art7Evidence
  /-- Some list certifies the complete set of actual workdays in the
  partial-month portions. It may also contain workdays outside them.
  None means not yet verified, unlike some empty list. -/
  actualWorkdays : Option (List Nat)

@[legal_model] def Facts.Valid (f : Facts) : Prop :=
  f.scopeConfirmed = true ∧ f.calendar.Valid ∧
  match f.signedOn with
  | some d => f.calendar.hired ≤ d ∧ d ≤ f.verifiedThrough
  | none => f.calendar.anniversary ≤ f.verifiedThrough

instance (f : Facts) : Decidable f.Valid := by
  unfold Facts.Valid
  split <;> infer_instance

/-- Exclusive stop. For a nonempty interval, subtract one ordinal day to
obtain its last included date. -/
@[legal_model] def Facts.stop (f : Facts) : Nat :=
  min (f.signedOn.getD f.calendar.anniversary) f.calendar.anniversary

@[legal_model] def Facts.InPeriod (f : Facts) (day : Nat) : Prop :=
  f.calendar.firstChargeable ≤ day ∧ day < f.stop

/-- Only complete calculation months ending by the exclusive stop. -/
@[legal_model] def Calendar.completedEnds (c : Calendar) (stop : Nat) : List Nat :=
  c.fullMonthEnds.filter (fun d => decide (d ≤ stop))

@[legal_model] def Calendar.fullStop (c : Calendar) (stop : Nat) : Nat :=
  (c.completedEnds stop).getLastD c.firstFullMonth

/-- Because full months are consecutive, only the leading and trailing
remainders can contribute individual workdays. -/
@[legal_model] def Facts.InPartialMonth (f : Facts) (day : Nat) : Prop :=
  f.InPeriod day ∧ (day < f.calendar.firstFullMonth ∨ f.calendar.fullStop f.stop ≤ day)

instance (f : Facts) (day : Nat) : Decidable (f.InPartialMonth day) := by
  unfold Facts.InPartialMonth Facts.InPeriod
  infer_instance

@[legal_model] def Facts.partialWorkdays (f : Facts) (days : List Nat) : List Nat :=
  (days.filter (fun d => decide (f.InPartialMonth d))).eraseDups

@[legal_model] def Facts.HasPartialMonth (f : Facts) : Prop :=
  f.calendar.firstChargeable < min f.calendar.firstFullMonth f.stop ∨
    f.calendar.fullStop f.stop < f.stop

instance (f : Facts) : Decidable f.HasPartialMonth := by
  unfold Facts.HasPartialMonth
  infer_instance

@[legal_auxiliary "完整月数与部分月工作日的计数容器"]
structure Units where
  fullMonths : Nat
  partialWorkdays : List Nat
  deriving Repr, DecidableEq

@[legal_auxiliary "二倍工资评估结果标签；法律判断在 assess 及其绑定中"]
inductive WageResult where
  | noPeriod
  | exempt (ground : Art7Ground)
  | pendingArt7
  | pendingWorkdays (fullMonths : Nat)
  | payable (units : Units)
  deriving Repr, DecidableEq

@[legal_auxiliary "补订书面合同请求结果标签；法律判断在 assess 及其绑定中"]
inductive WrittenSupplement where
  | requestSupported
  | laterWritingEffectUnverified
  deriving Repr, DecidableEq

@[legal_auxiliary "满一年节点结果标签；法律判断在 assess 及其绑定中"]
inductive YearResult where
  | signedBeforeAnniversary
  /-- Same-day signing does not extend the wage period. Day-level evidence
  alone does not determine whether deeming preceded the signature. -/
  | signedOnAnniversary
  | deemedOpenEnded (since : Nat) (writtenSupplement : WrittenSupplement)
      (doubleWageForNonSupplementSupported : Bool)
  deriving Repr, DecidableEq

@[legal_model] private def assessWages (f : Facts) : WageResult :=
  if f.stop ≤ f.calendar.firstChargeable then .noPeriod
  else
    match f.art7 with
    | .employerProved ground => .exempt ground
    | .pending => .pendingArt7
    | .noExceptionEstablished =>
      let full := (f.calendar.completedEnds f.stop).length
      if f.HasPartialMonth then
        match f.actualWorkdays with
        | none => .pendingWorkdays full
        | some days => .payable ⟨full, f.partialWorkdays days⟩
      else .payable ⟨full, []⟩

@[legal_model] private def assessYear (f : Facts) : YearResult :=
  let year := f.calendar.anniversary
  match f.signedOn with
  | none => .deemedOpenEnded year .requestSupported false
  | some d =>
    if d < year then .signedBeforeAnniversary
    else if d = year then .signedOnAnniversary
    else .deemedOpenEnded year .laterWritingEffectUnverified false

@[legal_auxiliary "评估输出容器"]
structure Assessment where
  firstChargeable : Nat
  stopExclusive : Nat
  wages : WageResult
  year : YearResult
  deriving Repr, DecidableEq

/-- The statutory date window, wage liability, and Art. 9 consequences are
separate. Invalid or out-of-scope input has no assessment. -/
@[legal_model] def assess (f : Facts) : Option Assessment :=
  if f.Valid then some ⟨f.calendar.firstChargeable, f.stop, assessWages f, assessYear f⟩
  else none

theorem assess_none_iff (f : Facts) : assess f = none ↔ ¬ f.Valid := by
  by_cases h : f.Valid <;> simp [assess, h]

private theorem assessed_eq (f : Facts) (a : Assessment) (h : assess f = some a) :
    a = ⟨f.calendar.firstChargeable, f.stop, assessWages f, assessYear f⟩ := by
  by_cases v : f.Valid
  · simpa [assess, v] using h.symm
  · simp [assess, v] at h

theorem assessed_window (f : Facts) (a : Assessment) (h : assess f = some a) :
    a.firstChargeable = f.calendar.firstChargeable ∧
    a.stopExclusive = min (f.signedOn.getD f.calendar.anniversary) f.calendar.anniversary := by
  rw [assessed_eq f a h]
  exact ⟨rfl, rfl⟩

theorem signed_inclusive_bounds (f : Facts) (signed day : Nat) (h : f.signedOn = some signed)
    (v : f.Valid) :
    f.InPeriod day ↔ f.calendar.firstChargeable ≤ day ∧
      day ≤ min (signed - 1) (f.calendar.anniversary - 1) := by
  obtain ⟨pos, grace, year, _⟩ := v.2.1
  have dates := v.2.2
  rw [h] at dates
  have hired : f.calendar.hired ≤ signed := dates.1
  simp only [Facts.InPeriod, Facts.stop, h, Option.getD_some, Nat.lt_min, Nat.le_min]
  omega

theorem unsigned_inclusive_bounds (f : Facts) (day : Nat) (h : f.signedOn = none)
    (v : f.Valid) :
    f.InPeriod day ↔ f.calendar.firstChargeable ≤ day ∧ day ≤ f.calendar.anniversary - 1 := by
  obtain ⟨pos, grace, year, _⟩ := v.2.1
  simp only [Facts.InPeriod, Facts.stop, h, Option.getD_none, Nat.min_self]
  omega

theorem no_wages_on_or_after_anniversary (f : Facts) (day : Nat)
    (h : f.calendar.anniversary ≤ day) : ¬ f.InPeriod day := by
  simp only [Facts.InPeriod, Facts.stop, Nat.lt_min]
  omega

theorem no_period_at_or_before_first_chargeable (f : Facts) (a : Assessment)
    (h : assess f = some a) (early : f.stop ≤ f.calendar.firstChargeable) :
    a.wages = .noPeriod := by
  rw [assessed_eq f a h]
  simp [assessWages, early]

theorem art7_proved (f : Facts) (a : Assessment) (g : Art7Ground)
    (h : assess f = some a) (nonempty : f.calendar.firstChargeable < f.stop)
    (e : f.art7 = .employerProved g) : a.wages = .exempt g := by
  rw [assessed_eq f a h]
  simp [assessWages, Nat.not_le.mpr nonempty, e]

theorem art7_pending (f : Facts) (a : Assessment) (h : assess f = some a)
    (nonempty : f.calendar.firstChargeable < f.stop) (e : f.art7 = .pending) :
    a.wages = .pendingArt7 := by
  rw [assessed_eq f a h]
  simp [assessWages, Nat.not_le.mpr nonempty, e]

theorem completed_month_iff (f : Facts) (monthEnd : Nat) :
    monthEnd ∈ f.calendar.completedEnds f.stop ↔
      monthEnd ∈ f.calendar.fullMonthEnds ∧ monthEnd ≤ f.stop := by
  simp [Calendar.completedEnds]

theorem full_month_cap (f : Facts) (v : f.Valid) :
    (f.calendar.completedEnds f.stop).length ≤ 11 := by
  obtain ⟨_, _, _, _, _, cap, _, _⟩ := v.2.1
  exact Nat.le_trans (List.length_filter_le _ _) cap

theorem partial_workday_iff (f : Facts) (days : List Nat) (day : Nat) :
    day ∈ f.partialWorkdays days ↔ day ∈ days ∧ f.calendar.firstChargeable ≤ day ∧
      day < f.stop ∧ (day < f.calendar.firstFullMonth ∨ f.calendar.fullStop f.stop ≤ day) := by
  simp [Facts.partialWorkdays, List.mem_eraseDups, Facts.InPartialMonth, Facts.InPeriod, and_assoc]

theorem has_partial_month_iff (f : Facts) (nonempty : f.calendar.firstChargeable < f.stop) :
    f.HasPartialMonth ↔ ∃ day, f.InPartialMonth day := by
  unfold Facts.HasPartialMonth Facts.InPartialMonth Facts.InPeriod
  constructor
  · intro h
    rcases h with leading | trailing
    · exact ⟨f.calendar.firstChargeable, ⟨Nat.le_refl _, by omega⟩, .inl (by omega)⟩
    · exact ⟨max f.calendar.firstChargeable (f.calendar.fullStop f.stop),
        ⟨by omega, by omega⟩, .inr (by omega)⟩
  · rintro ⟨day, ⟨lower, upper⟩, leading | trailing⟩ <;> omega

theorem whole_months_only (f : Facts) (a : Assessment) (h : assess f = some a)
    (nonempty : f.calendar.firstChargeable < f.stop) (e : f.art7 = .noExceptionEstablished)
    (whole : ¬ f.HasPartialMonth) :
    a.wages = .payable ⟨(f.calendar.completedEnds f.stop).length, []⟩ := by
  rw [assessed_eq f a h]
  simp [assessWages, Nat.not_le.mpr nonempty, e, whole]

theorem partial_workdays_pending (f : Facts) (a : Assessment) (h : assess f = some a)
    (nonempty : f.calendar.firstChargeable < f.stop) (e : f.art7 = .noExceptionEstablished)
    (hasPartial : f.HasPartialMonth) (missing : f.actualWorkdays = none) :
    a.wages = .pendingWorkdays (f.calendar.completedEnds f.stop).length := by
  rw [assessed_eq f a h]
  simp [assessWages, Nat.not_le.mpr nonempty, e, hasPartial, missing]

theorem certified_partial_workdays (f : Facts) (a : Assessment) (days : List Nat)
    (h : assess f = some a) (nonempty : f.calendar.firstChargeable < f.stop)
    (e : f.art7 = .noExceptionEstablished) (hasPartial : f.HasPartialMonth)
    (certified : f.actualWorkdays = some days) :
    a.wages = .payable ⟨(f.calendar.completedEnds f.stop).length, f.partialWorkdays days⟩ := by
  rw [assessed_eq f a h]
  simp [assessWages, Nat.not_le.mpr nonempty, e, hasPartial, certified]

theorem unsigned_at_year (f : Facts) (a : Assessment) (h : assess f = some a)
    (unsigned : f.signedOn = none) :
    a.stopExclusive = f.calendar.anniversary ∧
    a.year = .deemedOpenEnded f.calendar.anniversary .requestSupported false := by
  rw [assessed_eq f a h]
  simp [Facts.stop, assessYear, unsigned]

theorem signed_on_year (f : Facts) (a : Assessment) (h : assess f = some a)
    (signed : f.signedOn = some f.calendar.anniversary) :
    a.stopExclusive = f.calendar.anniversary ∧ a.year = .signedOnAnniversary := by
  rw [assessed_eq f a h]
  simp [Facts.stop, assessYear, signed]

theorem signed_after_year (f : Facts) (a : Assessment) (d : Nat) (h : assess f = some a)
    (signed : f.signedOn = some d) (late : f.calendar.anniversary < d) :
    a.stopExclusive = f.calendar.anniversary ∧
    a.year = .deemedOpenEnded f.calendar.anniversary .laterWritingEffectUnverified false := by
  rw [assessed_eq f a h]
  simp [Facts.stop, assessYear, signed, Nat.min_eq_right (Nat.le_of_lt late),
    Nat.not_lt.mpr (Nat.le_of_lt late), Nat.ne_of_gt late]

/-- On an aligned month grid, `now` is the cutoff after `before.length + 2`
whole months without writing: the initial grace month, then `before` and
the month ending at `now`. The rank comes from the certified calendar,
not from the assessor's count. The same theorem covers saturation at the
anniversary: any surplus whole months are immaterial after the cap. -/
theorem legacy_aligned_cutoff (f : Facts) (v : f.Valid) (before after : List Nat)
    (now extra : Nat) (shape : f.calendar.fullMonthEnds = before ++ now :: after)
    (cut : f.stop = now) (aligned : f.calendar.firstFullMonth = f.calendar.firstChargeable)
    (e : f.art7 = .noExceptionEstablished)
    (surplus : extra = 0 ∨ before.length + 1 = 11) :
    (assess f).map Assessment.wages = some (.payable
      ⟨LaborContract.doubleWagePenaltyMonths (before.length + 2 + extra), []⟩) := by
  obtain ⟨_, _, _, _, _, cap, order, _⟩ := v.2.1
  have splitOrder := List.pairwise_append.mp (shape ▸ order.tail)
  have earlier : ∀ d ∈ before, decide (d ≤ now) = true := by
    intro d hd
    exact decide_eq_true (Nat.le_of_lt (splitOrder.2.2 _ hd _ (by simp)))
  have later : ∀ d ∈ after, ¬ decide (d ≤ now) = true := by
    intro d hd
    simpa using List.rel_of_pairwise_cons splitOrder.2.1 hd
  have complete : f.calendar.completedEnds f.stop = before ++ [now] := by
    simp [Calendar.completedEnds, shape, cut, List.filter_append, List.filter_eq_self.mpr earlier,
      List.filter_eq_nil_iff.mpr later]
  have noPartial : ¬ f.HasPartialMonth := by
    unfold Facts.HasPartialMonth Calendar.fullStop
    rw [complete, List.getLastD_concat, cut, aligned]
    omega
  have late : f.calendar.firstChargeable < f.stop := by
    rw [cut, ← aligned]
    exact List.rel_of_pairwise_cons order (by simp [shape])
  have count : LaborContract.doubleWagePenaltyMonths (before.length + 2 + extra) =
      before.length + 1 := by
    rw [shape] at cap
    simp only [List.length_append, List.length_cons] at cap
    unfold LaborContract.doubleWagePenaltyMonths
    rcases surplus with h | h <;> split <;> omega
  simp [assess, v, assessWages, Nat.not_le.mpr late, e, complete, noPartial, count]

theorem legacy_aligned_grace (f : Facts) (v : f.Valid) (m : Nat) (h : m ≤ 1)
    (early : f.stop ≤ f.calendar.firstChargeable) :
    (assess f).map Assessment.wages = some .noPeriod ∧
      LaborContract.doubleWagePenaltyMonths m = 0 := by
  simp [assess, v, assessWages, early, LaborContract.doubleWagePenaltyMonths, h]

@[legal_auxiliary "合成回归夹具，不是法律规则"]
private def exampleCalendar : Calendar :=
  ⟨739768, 739798, 740133, 739798, -- 2026-06-01, 2026-07-01, 2027-06-01
    [739829, 739860, 739890, 739921, 739951, 739982, 740013, 740041, 740072, 740102, 740133]⟩

/-- August 1–2 were not worked. August 3–4 were worked. -/
theorem august_fifth_example :
    assess ⟨exampleCalendar, true, some 739833, 739833, .noExceptionEstablished,
      some [739831, 739832]⟩ =
      some ⟨739798, 739833, .payable ⟨1, [739831, 739832]⟩, .signedBeforeAnniversary⟩ := by
  decide

theorem anniversary_example :
    assess ⟨exampleCalendar, true, none, 740133, .noExceptionEstablished, none⟩ =
      some ⟨739798, 740133, .payable ⟨11, []⟩,
        .deemedOpenEnded 740133 .requestSupported false⟩ := by
  decide

/-- Under externally certified calendar-month buckets, both the leading
and trailing partial months are possible. Attendance on the signing day,
inside a complete month, or before the window does not contribute, and
duplicate entries count once. -/
theorem leading_and_trailing_example :
    let calendar := { exampleCalendar with
      hired := 739782
      firstChargeable := 739812
      anniversary := 740147
      firstFullMonth := 739829
      fullMonthEnds := exampleCalendar.fullMonthEnds.drop 1 }
    assess ⟨calendar, true, some 739864, 739864, .noExceptionEstablished,
      some [739811, 739812, 739828, 739829, 739860, 739860, 739863, 739864]⟩ =
      some ⟨739812, 739864, .payable ⟨1, [739812, 739828, 739860, 739863]⟩,
        .signedBeforeAnniversary⟩ := by decide

/-! ## 法源绑定（试点迁移：只增加绑定，不改上方定义） -/

@[legal_model] def art7GroundsRule : LegalModel (List Art7Ground) :=
  ⟨{ source := { provision := ⟨.registered "labor_dispute_interp2", "2025-07-31", 7, "1"⟩
                 quotation := "劳动者以用人单位未订立书面劳动合同为由，请求用人单位支付二倍工资的，人民法院依法予以支持，但用人单位举证证明存在下列情形之一的除外：（一）因不可抗力导致未订立的；（二）因劳动者本人故意或者重大过失未订立的；（三）法律、行政法规规定的其他情形。" }
     methods := [.literal]
     conclusion := "用人单位举证可排除二倍工资的情形限于本条三项。"
     scopeNote := "只列举事由，不判断事由与未订立之间的因果关系是否已经证明。"
     externalFacts := ["用人单位是否举证证明存在所列情形，且该情形导致未订立书面劳动合同。"] },
   [.forceMajeure, .workerIntentOrGrossNegligence, .otherUnderLawOrAdministrativeRegulation]⟩

@[legal_model] def art7GroundsMapping : LegalModel.EnumerationMapping art7GroundsRule :=
  { entries := [
      ("不可抗力", [.forceMajeure]),
      ("劳动者本人故意或者重大过失", [.workerIntentOrGrossNegligence]),
      ("法律、行政法规规定的其他情形", [.otherUnderLawOrAdministrativeRegulation]) ] }

@[legal_model] def firstHireRule : LegalModel (Facts → Option Assessment) :=
  ⟨{ source := { provision := ⟨.registered "cn_06_018", "2012-12-28", 82, "1"⟩
                 quotation := "用人单位自用工之日起超过一个月不满一年未与劳动者订立书面劳动合同的，应当向劳动者每月支付二倍的工资。" }
     methods := [.literal, .systematic]
     conclusion := "首次连续用工未签书面合同时，二倍工资期间自满一个月次日起，至实际补订前一日或满一年前一日止；满一年仍未签视为订立无固定期限合同，仅以未及时补订书面劳动合同为由请求该期间二倍工资的，不予支持。"
     scopeNote := "限现行法下同一用人单位首次连续用工。不处理续签、提前终止、工资基数、仲裁时效，也不处理2008年1月1日前已建立劳动关系的过渡适用。"
     supporting := [
       ⟨{ provision := ⟨.registered "cn_06_018", "2012-12-28", 10, "2"⟩
          quotation := "已建立劳动关系，未同时订立书面劳动合同的，应当自用工之日起一个月内订立书面劳动合同。" }, .relatedProvision, "订立书面合同的一个月宽限。"⟩,
       ⟨{ provision := ⟨.registered "cn_06_018", "2012-12-28", 14, "3"⟩
          quotation := "用人单位自用工之日起满一年不与劳动者订立书面劳动合同的，视为用人单位与劳动者已订立无固定期限劳动合同。" }, .relatedProvision, "满一年仍未签的法律拟制。"⟩,
       ⟨{ provision := ⟨.registered "labor_contract_law_impl", "2008-09-18", 6, "2"⟩
          quotation := "前款规定的用人单位向劳动者每月支付两倍工资的起算时间为用工之日起满一个月的次日，截止时间为补订书面劳动合同的前一日。" }, .companionNorm, "已补订时的起止日。"⟩,
       ⟨{ provision := ⟨.registered "labor_contract_law_impl", "2008-09-18", 7, "1"⟩
          quotation := "用人单位自用工之日起满一年未与劳动者订立书面劳动合同的，自用工之日起满一个月的次日至满一年的前一日应当依照劳动合同法第八十二条的规定向劳动者每月支付两倍的工资，并视为自用工之日起满一年的当日已经与劳动者订立无固定期限劳动合同，应当立即与劳动者补订书面劳动合同。" }, .companionNorm, "满一年未签时的起止日与拟制当日。"⟩,
       ⟨{ provision := ⟨.registered "labor_dispute_interp2", "2025-07-31", 6, "1"⟩
          quotation := "用人单位未依法与劳动者订立书面劳动合同，应当支付劳动者的二倍工资按月计算；不满一个月的，按该月实际工作日计算。" }, .authoritativeInterpretation, "按月计算，不满一个月按实际工作日。"⟩,
       ⟨art7GroundsRule.reading.source, .authoritativeInterpretation, "用人单位举证免责事由。"⟩,
       ⟨{ provision := ⟨.registered "labor_dispute_interp2", "2025-07-31", 9, "1"⟩
          quotation := "有证据证明存在劳动合同法第十四条第三款规定的“视为用人单位与劳动者已订立无固定期限劳动合同”情形，劳动者请求与用人单位订立书面劳动合同的，人民法院依法予以支持；劳动者以用人单位未及时补订书面劳动合同为由，请求用人单位支付视为已与劳动者订立无固定期限劳动合同期间二倍工资的，人民法院不予支持。" }, .authoritativeInterpretation, "支持请求补订；不支持仅以未及时补订为由请求视为已订立期间的二倍工资。"⟩ ]
     assumptions := ["日序及完整计算月边界由外部日历核定；同日签署不推定先后。"]
     externalFacts := ["首次连续用工、实际签署日、核查截止日、第7条举证结果、部分月实际工作日。"] },
   assess⟩

end CnLaw.Semantics.FirstHireDoubleWage

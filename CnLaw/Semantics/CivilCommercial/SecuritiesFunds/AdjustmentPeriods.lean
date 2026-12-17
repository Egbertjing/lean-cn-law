import CnLaw.Kernel.LegalModel.Attributes

/-!
# 公募基金建仓期与被动超限调整

《公开募集证券投资基金运作管理办法》（证监会令第 104 号，2014 年 7 月 7 日公布，
2014 年 8 月 8 日施行）第 34 条、第 35 条。
官方来源：中国证监会规章库 https://www.csrc.gov.cn/csrc/c106256/c1653978/content.shtml

第 34 条：基金管理人应当自基金合同生效之日起六个月内使基金的投资组合比例
符合基金合同的有关约定。期间，基金的投资范围、投资策略应当符合基金合同的约定。
第 35 条：因证券市场波动、上市公司合并、基金规模变动等基金管理人之外的因素
致使基金投资不符合本办法第 32 条规定的比例或者基金合同约定的投资比例的，
基金管理人应当在十个交易日内进行调整，但中国证监会规定的特殊情形除外。
日期用日序表示，交易日由调用方给出的交易日历判断；六个月界点由调用方按日历给出。
-/
namespace CnLaw.Semantics.SecuritiesFunds.AdjustmentPeriods

open CnLaw

/-! ## 法源 -/

@[legal_source] def measuresArt34 : LawSource.SourceText where
  provision := ⟨.pending "public_fund_operation_measures" "公开募集证券投资基金运作管理办法",
    "2014-08-08", ArticleId.ordinary 34, "1"⟩
  quotation := "基金管理人应当自基金合同生效之日起六个月内使基金的投资组合比例符合基金合同的有关约定。期间，基金的投资范围、投资策略应当符合基金合同的约定。"

@[legal_source] def measuresArt35 : LawSource.SourceText where
  provision := ⟨.pending "public_fund_operation_measures" "公开募集证券投资基金运作管理办法",
    "2014-08-08", ArticleId.ordinary 35, "1"⟩
  quotation := "因证券市场波动、上市公司合并、基金规模变动等基金管理人之外的因素致使基金投资不符合本办法第三十二条规定的比例或者基金合同约定的投资比例的，基金管理人应当在十个交易日内进行调整，但中国证监会规定的特殊情形除外。"

/-! ## 第 34 条：六个月建仓期 -/

/-- 第 34 条的阶段。`withinBuildUp` 表示仍在合同生效之日起六个月内。 -/
@[legal_auxiliary "对第 34 条建仓期阶段的技术二分表示，用于区分合同生效起六个月内与届满后。"]
inductive BuildUpPhase where
  | withinBuildUp
  | afterBuildUp
  deriving DecidableEq

/-- 以日序比较：评价日不晚于六个月界点的，处于建仓期。界点当日按仍在
六个月内处理；直接调用时须满足 `effectiveDay ≤ day` 且
`effectiveDay ≤ sixMonthBoundary`（可配合 `buildUpPhaseChecked` 做前置校验）。
如需另作解释，由调用方调整界点。 -/
@[legal_model] def buildUpPhase (sixMonthBoundary day : Nat) : BuildUpPhase :=
  if day ≤ sixMonthBoundary then .withinBuildUp else .afterBuildUp

/-- 带基金合同生效日防呆校验的建仓期阶段判定：要求 `effectiveDay ≤ day` 且
`effectiveDay ≤ sixMonthBoundary`，否则 fail-closed 返回 `none`。 -/
@[legal_model] def buildUpPhaseChecked (effectiveDay sixMonthBoundary day : Nat) : Option BuildUpPhase :=
  if effectiveDay ≤ day ∧ effectiveDay ≤ sixMonthBoundary then
    some (buildUpPhase sixMonthBoundary day)
  else
    none

/-- 建仓期内的一组数据。 -/
@[legal_model] structure BuildUpFacts where
  /-- 投资范围符合基金合同约定 -/
  scopeOk : Bool
  /-- 投资策略符合基金合同约定 -/
  strategyOk : Bool
  /-- 投资组合比例符合基金合同约定 -/
  ratioOk : Bool
  deriving DecidableEq

@[legal_auxiliary "对第 34 条建仓期合规核验结果的技术状态分类，不是法条明文列举类型。"]
inductive BuildUpStatus where
  /-- 范围、策略、比例均符合约定 -/
  | compliant
  /-- 建仓期内比例尚未符合约定，但范围、策略符合约定 -/
  | ratioPendingInBuildUp
  /-- 范围或策略不符合约定，或者建仓期届满后比例仍不符合约定 -/
  | noncompliant
  deriving DecidableEq

/-- 第 34 条：建仓期内只要求范围、策略符合约定；届满后比例也须符合约定。 -/
@[legal_model] def buildUpStatus (p : BuildUpPhase) (f : BuildUpFacts) : BuildUpStatus :=
  if !f.scopeOk || !f.strategyOk then .noncompliant
  else if f.ratioOk then .compliant
  else match p with
    | .withinBuildUp => .ratioPendingInBuildUp
    | .afterBuildUp => .noncompliant

/-- 组合基金合同生效日防呆校验与建仓期合规核验的入口；日序倒挂时 fail-closed 返回 `none`。 -/
@[legal_model] def buildUpStatusChecked (effectiveDay sixMonthBoundary day : Nat)
    (f : BuildUpFacts) : Option BuildUpStatus :=
  (buildUpPhaseChecked effectiveDay sixMonthBoundary day).map fun p => buildUpStatus p f

@[legal_model] def buildUpBinding :
    LegalModel ((Nat → Nat → BuildUpPhase) × (BuildUpPhase → BuildUpFacts → BuildUpStatus)) :=
  LegalModel.mk
    { source := measuresArt34
      methods := [.literal]
      conclusion := "建仓期内（评价日不晚于六个月界点）投资范围与投资策略须全程符合基金合同约定，投资组合比例尚未达标的输出待建仓完成状态；建仓期届满后投资组合比例亦须符合约定。"
      scopeNote := "仅核验第 34 条建仓期内外的范围、策略与比例状态切换，不自行计算六个月公历界点或处理合同特别延期条款。"
      assumptions := ["六个月界点当日按仍在六个月内处理（`day ≤ sixMonthBoundary`）；直接调用 `buildUpPhase` 须满足前置条件 `effectiveDay ≤ day` 且 `effectiveDay ≤ sixMonthBoundary`（或使用 `buildUpPhaseChecked` / `buildUpStatusChecked` 进行前置校验）。"]
      externalFacts := ["基金合同生效日起六个月的公历界点、评价日、投资范围/投资策略/投资组合比例是否符合基金合同约定。"] }
    (buildUpPhase, buildUpStatus)

@[legal_model] def buildUpCheckedBinding :
    LegalModel ((Nat → Nat → Nat → Option BuildUpPhase) ×
      (Nat → Nat → Nat → BuildUpFacts → Option BuildUpStatus)) :=
  LegalModel.mk
    { source := measuresArt34
      methods := [.literal]
      conclusion := "在显式校验基金合同生效日与六个月界点日序不倒挂（`effectiveDay ≤ day` 且 `effectiveDay ≤ sixMonthBoundary`）的前提下判定建仓期阶段与合规状态，不满足前置日序时 fail-closed 返回 `none`。"
      scopeNote := "为第 34 条建仓期阶段与合规核验提供合同生效日前置防呆校验，不自行计算六个月公历界点。"
      assumptions := ["合同生效日与六个月界点按自然日序输入，且 `effectiveDay ≤ sixMonthBoundary`。"]
      externalFacts := ["基金合同生效日、六个月公历界点、评价日、投资范围/投资策略/投资组合比例是否符合基金合同约定。"] }
    (buildUpPhaseChecked, buildUpStatusChecked)

theorem buildUp_scope_or_strategy (p f) (h : f.scopeOk = false ∨ f.strategyOk = false) :
    buildUpStatus p f = .noncompliant := by
  rcases h with h | h <;> simp [buildUpStatus, h]

theorem buildUp_ratio_pending_iff (f) (hs : f.scopeOk = true) (ht : f.strategyOk = true) :
    buildUpStatus .withinBuildUp f = .ratioPendingInBuildUp ↔ f.ratioOk = false := by
  cases hr : f.ratioOk <;> simp [buildUpStatus, hs, ht, hr]

theorem buildUp_after_iff (f) (hs : f.scopeOk = true) (ht : f.strategyOk = true) :
    buildUpStatus .afterBuildUp f = .compliant ↔ f.ratioOk = true := by
  cases hr : f.ratioOk <;> simp [buildUpStatus, hs, ht, hr]

theorem buildUp_after_ratio_fails (f) (hr : f.ratioOk = false) :
    buildUpStatus .afterBuildUp f = .noncompliant := by
  simp [buildUpStatus, hr]

/-- 建仓期届满后，原本允许的比例偏离变为不符合。 -/
theorem buildUp_boundary_changes (b : Nat) (f : BuildUpFacts)
    (hs : f.scopeOk = true) (ht : f.strategyOk = true) (hr : f.ratioOk = false) :
    buildUpStatus (buildUpPhase b b) f = .ratioPendingInBuildUp ∧
    buildUpStatus (buildUpPhase b (b + 1)) f = .noncompliant := by
  have h2 : ¬ (b + 1 ≤ b) := by omega
  simp [buildUpPhase, buildUpStatus, hs, ht, hr, h2]

theorem buildUpPhaseChecked_none_iff (effectiveDay sixMonthBoundary day : Nat) :
    buildUpPhaseChecked effectiveDay sixMonthBoundary day = none ↔
      day < effectiveDay ∨ sixMonthBoundary < effectiveDay := by
  unfold buildUpPhaseChecked
  by_cases h1 : effectiveDay ≤ day <;> by_cases h2 : effectiveDay ≤ sixMonthBoundary <;>
    simp [h1, h2] <;> omega

theorem buildUpPhaseChecked_none_before_effective (effectiveDay sixMonthBoundary day : Nat)
    (h : day < effectiveDay) :
    buildUpPhaseChecked effectiveDay sixMonthBoundary day = none := by
  rw [buildUpPhaseChecked_none_iff]
  exact Or.inl h

theorem buildUpPhaseChecked_within_iff (effectiveDay sixMonthBoundary day : Nat) :
    buildUpPhaseChecked effectiveDay sixMonthBoundary day = some .withinBuildUp ↔
      effectiveDay ≤ day ∧ day ≤ sixMonthBoundary := by
  unfold buildUpPhaseChecked buildUpPhase
  by_cases h1 : effectiveDay ≤ day <;> by_cases h2 : effectiveDay ≤ sixMonthBoundary <;>
    by_cases h3 : day ≤ sixMonthBoundary <;> simp [h1, h2, h3] <;> omega

theorem buildUpPhaseChecked_after_iff (effectiveDay sixMonthBoundary day : Nat) :
    buildUpPhaseChecked effectiveDay sixMonthBoundary day = some .afterBuildUp ↔
      effectiveDay ≤ sixMonthBoundary ∧ sixMonthBoundary < day := by
  unfold buildUpPhaseChecked buildUpPhase
  by_cases h1 : effectiveDay ≤ day <;> by_cases h2 : effectiveDay ≤ sixMonthBoundary <;>
    by_cases h3 : day ≤ sixMonthBoundary <;> simp [h1, h2, h3] <;> omega

theorem buildUpStatusChecked_none_iff (effectiveDay sixMonthBoundary day : Nat) (f : BuildUpFacts) :
    buildUpStatusChecked effectiveDay sixMonthBoundary day f = none ↔
      day < effectiveDay ∨ sixMonthBoundary < effectiveDay := by
  unfold buildUpStatusChecked
  rw [Option.map_eq_none_iff, buildUpPhaseChecked_none_iff]

theorem buildUpStatusChecked_ratio_pending_iff (effectiveDay sixMonthBoundary day : Nat)
    (f : BuildUpFacts) (hs : f.scopeOk = true) (ht : f.strategyOk = true) :
    buildUpStatusChecked effectiveDay sixMonthBoundary day f = some .ratioPendingInBuildUp ↔
      effectiveDay ≤ day ∧ day ≤ sixMonthBoundary ∧ f.ratioOk = false := by
  unfold buildUpStatusChecked
  cases hp : buildUpPhaseChecked effectiveDay sixMonthBoundary day with
  | none =>
    simp only [Option.map_none, reduceCtorEq, false_iff]
    intro ⟨h1, h2, _⟩
    have hw : buildUpPhaseChecked effectiveDay sixMonthBoundary day = some .withinBuildUp :=
      (buildUpPhaseChecked_within_iff effectiveDay sixMonthBoundary day).2 ⟨h1, h2⟩
    rw [hp] at hw
    cases hw
  | some p =>
    cases p
    · rw [buildUpPhaseChecked_within_iff] at hp
      simp [Option.map_some, buildUpStatus, hs, ht]
      cases hr : f.ratioOk <;> simp [hp]
    · rw [buildUpPhaseChecked_after_iff] at hp
      simp [Option.map_some, buildUpStatus, hs, ht]
      cases hr : f.ratioOk <;> simp <;> omega

theorem buildUpStatusChecked_after_ratio_fails_iff (effectiveDay sixMonthBoundary day : Nat)
    (f : BuildUpFacts) (hs : f.scopeOk = true) (ht : f.strategyOk = true) (hr : f.ratioOk = false) :
    buildUpStatusChecked effectiveDay sixMonthBoundary day f = some .noncompliant ↔
      effectiveDay ≤ sixMonthBoundary ∧ sixMonthBoundary < day := by
  unfold buildUpStatusChecked
  cases hp : buildUpPhaseChecked effectiveDay sixMonthBoundary day with
  | none =>
    simp only [Option.map_none, reduceCtorEq, false_iff]
    intro ⟨h1, h2⟩
    have ha : buildUpPhaseChecked effectiveDay sixMonthBoundary day = some .afterBuildUp :=
      (buildUpPhaseChecked_after_iff effectiveDay sixMonthBoundary day).2 ⟨h1, h2⟩
    rw [hp] at ha
    cases ha
  | some p =>
    cases p
    · rw [buildUpPhaseChecked_within_iff] at hp
      simp [Option.map_some, buildUpStatus, hs, ht, hr]
      omega
    · rw [buildUpPhaseChecked_after_iff] at hp
      simp [Option.map_some, buildUpStatus, hs, ht, hr, hp]

theorem buildUpStatusChecked_boundary_changes (effectiveDay b : Nat) (heff : effectiveDay ≤ b)
    (f : BuildUpFacts) (hs : f.scopeOk = true) (ht : f.strategyOk = true) (hr : f.ratioOk = false) :
    buildUpStatusChecked effectiveDay b b f = some .ratioPendingInBuildUp ∧
    buildUpStatusChecked effectiveDay b (b + 1) f = some .noncompliant := by
  refine ⟨?_, ?_⟩
  · rw [buildUpStatusChecked_ratio_pending_iff _ _ _ _ hs ht]; exact ⟨heff, Nat.le_refl b, hr⟩
  · rw [buildUpStatusChecked_after_ratio_fails_iff _ _ _ _ hs ht hr]; exact ⟨heff, by omega⟩

/-! ## 第 35 条：被动超限十个交易日调整期 -/

/-- 超限的原因。 -/
@[legal_auxiliary "对第 35 条超限原因的技术输入分类，用于区分基金管理人之外的因素、管理人自身投资行为与原因尚未查明。"]
inductive BreachCause where
  /-- 证券市场波动、上市公司合并、基金规模变动等管理人之外的因素 -/
  | external
  /-- 管理人自身的投资行为 -/
  | managerAction
  /-- 原因尚未查明 -/
  | unknown
  deriving DecidableEq

@[legal_auxiliary "对第 35 条被动超限调整期核验结果的技术状态分类，不是法条明文列举类型。"]
inductive AdjustStatus where
  /-- 当前未超限 -/
  | compliant
  /-- 被动超限，仍在十个交易日内 -/
  | withinAdjustmentWindow
  /-- 被动超限，已超过十个交易日仍未调整 -/
  | adjustmentOverdue
  /-- 管理人自身行为造成的超限，第 35 条的调整期不适用 -/
  | activeBreach
  /-- 原因不明或属于证监会规定的特殊情形，待复核 -/
  | review
  deriving DecidableEq

/-- 统计自超限发生日之后、截至评价日（含）的交易日数。 -/
@[legal_auxiliary "按外部给定交易日历统计超限日之后的交易日数，属于纯日历计数辅助函数。"]
def tradingDaysSince (isTradingDay : Nat → Bool) (breachDay day : Nat) : Nat :=
  ((List.range (day + 1)).filter fun d => breachDay < d && isTradingDay d).length

/-- 第 35 条。`specialCase` 表示属于证监会规定的特殊情形（仅附属于管理人之外因素导致的被动超限但书，不豁免管理人自身行为超限）。 -/
@[legal_model] def adjustStatus (cause : BreachCause) (specialCase : Bool) (inBreach : Bool)
    (elapsedTradingDays : Nat) : AdjustStatus :=
  if !inBreach then .compliant
  else match cause with
    | .managerAction => .activeBreach
    | .unknown => .review
    | .external =>
      if specialCase then .review
      else if elapsedTradingDays ≤ 10 then .withinAdjustmentWindow else .adjustmentOverdue

/-- 将交易日历计数 `tradingDaysSince` 与第 35 条调整期状态判定 `adjustStatus` 组合的入口；
当评价日早于超限发生日（`day < breachDay`）时，属于时间倒挂矛盾输入，fail-closed 返回 `none`。 -/
@[legal_model] def adjustStatusByCalendar (isTradingDay : Nat → Bool) (cause : BreachCause)
    (specialCase : Bool) (inBreach : Bool) (breachDay day : Nat) : Option AdjustStatus :=
  if day < breachDay then none
  else some (adjustStatus cause specialCase inBreach (tradingDaysSince isTradingDay breachDay day))

@[legal_model] def adjustBinding :
    LegalModel (BreachCause → Bool → Bool → Nat → AdjustStatus) :=
  LegalModel.mk
    { source := measuresArt35
      methods := [.literal]
      conclusion := "因基金管理人之外的因素导致投资比例不符合第 32 条或基金合同约定的，在十个交易日内（含第 10 个交易日）处于调整期，第 11 个交易日起逾期；但属于中国证监会规定特殊情形的留待复核；管理人自身行为造成的超限不适用第 35 条被动调整期与特殊情形但书，直接判定为主动违规；原因不明的留待复核。"
      scopeNote := "仅核验第 35 条十个交易日调整期与原因分流，不处理第 56 条第（九）项处罚或具体交易日历休市认定。"
      assumptions := ["“十个交易日内”含第 10 个交易日；超限日之后起算已过交易日数。"]
      externalFacts := ["是否处于超限状态、超限原因归属、是否属于中国证监会规定的特殊情形、交易所实际交易日历及已过交易日数。"] }
    adjustStatus

@[legal_model] def adjustByCalendarBinding :
    LegalModel ((Nat → Bool) → BreachCause → Bool → Bool → Nat → Nat → Option AdjustStatus) :=
  LegalModel.mk
    { source := measuresArt35
      methods := [.literal]
      conclusion := "按外部交易日历统计超限发生日之后的已过交易日数，并依据第 35 条十个交易日调整期与原因分流规则输出合规、调整期内、逾期、主动违规或待复核状态；评价日早于超限日时 fail-closed 返回 none。"
      scopeNote := "仅将 `tradingDaysSince` 接入 `adjustStatus`，交易日历认定与特殊情形认定仍为外部输入。"
      assumptions := ["超限发生日当日不计入十个交易日，自次日起按交易日历累加；`day < breachDay` 为非法时间倒挂输入。"]
      externalFacts := ["交易所实际交易日历、超限发生日、评价日、超限原因归属及证监会特殊情形认定。"] }
    adjustStatusByCalendar

theorem adjust_compliant_iff (c s b e) :
    adjustStatus c s b e = .compliant ↔ b = false := by
  cases b <;> cases c <;> cases s <;> simp [adjustStatus] <;> split <;> simp_all

theorem adjust_external_window_iff (e) :
    adjustStatus .external false true e = .withinAdjustmentWindow ↔ e ≤ 10 := by
  simp [adjustStatus]

theorem adjust_external_overdue_iff (e) :
    adjustStatus .external false true e = .adjustmentOverdue ↔ 10 < e := by
  simp [adjustStatus]

/-- 第十个交易日仍在调整期内，第十一个交易日转为逾期。 -/
theorem adjust_ten_day_boundary :
    adjustStatus .external false true 10 = .withinAdjustmentWindow ∧
    adjustStatus .external false true 11 = .adjustmentOverdue := by decide

theorem adjust_manager_action (s e) :
    adjustStatus .managerAction s true e = .activeBreach := by
  simp [adjustStatus]

/-- 管理人自身行为造成的超限，即使 `specialCase = true` 也不适用第 35 条但书豁免。 -/
theorem adjust_manager_action_ignores_specialCase (e : Nat) :
    adjustStatus .managerAction true true e = .activeBreach := by
  simp [adjustStatus]

theorem adjust_external_specialCase (e : Nat) :
    adjustStatus .external true true e = .review := by
  simp [adjustStatus]

theorem adjust_unknown_cause (s e) :
    adjustStatus .unknown s true e = .review := by
  simp [adjustStatus]

/-- 评价日不晚于超限发生日时，超限日之后经过的交易日数为 0。 -/
@[legal_auxiliary "纯日历交易日计数辅助函数的零值边界定理，不含法律判断。"]
theorem tradingDaysSince_eq_zero_of_le (isTradingDay : Nat → Bool) (breachDay day : Nat)
    (hle : day ≤ breachDay) :
    tradingDaysSince isTradingDay breachDay day = 0 := by
  unfold tradingDaysSince
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro d hd
  rw [List.mem_range] at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro hlt
  omega

/-- 评价日顺延一日时，交易日计数至多增加 1（仅在次日为交易日且晚于超限日时加 1）。 -/
@[legal_auxiliary "纯日历交易日计数辅助函数的单步递推定理，不含法律判断。"]
theorem tradingDaysSince_succ (isTradingDay : Nat → Bool) (breachDay day : Nat) :
    tradingDaysSince isTradingDay breachDay (day + 1) =
      tradingDaysSince isTradingDay breachDay day +
        if breachDay < day + 1 && isTradingDay (day + 1) then 1 else 0 := by
  unfold tradingDaysSince
  rw [List.range_succ, List.filter_append, List.length_append]
  simp only [List.filter_cons, List.filter_nil]
  cases (breachDay < day + 1 && isTradingDay (day + 1)) <;> simp

/-- 交易日计数随评价日单调不减。 -/
@[legal_auxiliary "纯日历交易日计数辅助函数的单调性定理，不含法律判断。"]
theorem tradingDaysSince_mono_day (isTradingDay : Nat → Bool) (breachDay : Nat)
    {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) :
    tradingDaysSince isTradingDay breachDay d₁ ≤
      tradingDaysSince isTradingDay breachDay d₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : tradingDaysSince isTradingDay breachDay (d₁ + k) ≤
        tradingDaysSince isTradingDay breachDay (d₁ + k + 1) := by
      rw [tradingDaysSince_succ]
      omega
    exact Nat.le_trans ih h1

theorem adjustStatusByCalendar_none_iff (isTradingDay : Nat → Bool) (cause : BreachCause)
    (specialCase inBreach : Bool) (breachDay day : Nat) :
    adjustStatusByCalendar isTradingDay cause specialCase inBreach breachDay day = none ↔
      day < breachDay := by
  by_cases hlt : day < breachDay <;> simp [adjustStatusByCalendar, hlt]

theorem adjustStatusByCalendar_within_on_breachDay
    (isTradingDay : Nat → Bool) (breachDay : Nat) :
    adjustStatusByCalendar isTradingDay .external false true breachDay breachDay =
      some .withinAdjustmentWindow := by
  have hlt : ¬ breachDay < breachDay := by omega
  simp [adjustStatusByCalendar, hlt, tradingDaysSince_eq_zero_of_le, adjustStatus]

theorem adjustStatusByCalendar_external_window_iff
    (isTradingDay : Nat → Bool) (breachDay day : Nat) :
    adjustStatusByCalendar isTradingDay .external false true breachDay day =
      some .withinAdjustmentWindow ↔
      breachDay ≤ day ∧ tradingDaysSince isTradingDay breachDay day ≤ 10 := by
  by_cases hlt : day < breachDay <;> simp [adjustStatusByCalendar, hlt, adjustStatus] <;> omega

theorem adjustStatusByCalendar_external_overdue_iff
    (isTradingDay : Nat → Bool) (breachDay day : Nat) :
    adjustStatusByCalendar isTradingDay .external false true breachDay day =
      some .adjustmentOverdue ↔
      breachDay ≤ day ∧ 10 < tradingDaysSince isTradingDay breachDay day := by
  by_cases hlt : day < breachDay <;> simp [adjustStatusByCalendar, hlt, adjustStatus] <;> omega

theorem adjustStatusByCalendar_manager_action
    (isTradingDay : Nat → Bool) (specialCase : Bool) (breachDay day : Nat)
    (hle : breachDay ≤ day) :
    adjustStatusByCalendar isTradingDay .managerAction specialCase true breachDay day =
      some .activeBreach := by
  have hlt : ¬ day < breachDay := by omega
  simp [adjustStatusByCalendar, hlt, adjustStatus]

theorem adjustStatusByCalendar_ten_day_boundary :
    adjustStatusByCalendar (fun _ => true) .external false true 0 10 = some .withinAdjustmentWindow ∧
    adjustStatusByCalendar (fun _ => true) .external false true 0 11 = some .adjustmentOverdue := by
  decide

/-- 交易日计数：只计超限日之后的交易日，非交易日不计。 -/
@[legal_auxiliary "纯日历交易日计数工具函数的算例验证，不含法律判断。"]
theorem tradingDaysSince_weekdays :
    tradingDaysSince (fun d => d % 7 < 5) 4 18 = 10 := by decide

example : buildUpStatus .withinBuildUp ⟨true, true, false⟩ = .ratioPendingInBuildUp := by decide
example : buildUpStatus .withinBuildUp ⟨false, true, true⟩ = .noncompliant := by decide
example : buildUpStatus .afterBuildUp ⟨true, true, false⟩ = .noncompliant := by decide
example : buildUpPhaseChecked 10 100 5 = none := by decide
example : buildUpPhaseChecked 200 100 250 = none := by decide
example : buildUpStatusChecked 10 100 100 ⟨true, true, false⟩ = some .ratioPendingInBuildUp := by decide
example : buildUpStatusChecked 10 100 101 ⟨true, true, false⟩ = some .noncompliant := by decide
example : adjustStatus .external false true 10 = .withinAdjustmentWindow := by decide
example : adjustStatus .external true true 30 = .review := by decide
example : adjustStatus .managerAction false true 1 = .activeBreach := by decide
example : adjustStatus .managerAction true true 1 = .activeBreach := by decide
example : adjustStatusByCalendar (fun _ => true) .external false true 20 5 = none := by decide
example : adjustStatusByCalendar (fun d => d % 7 < 5) .external false true 4 18 =
    some .withinAdjustmentWindow := by decide
example : adjustStatusByCalendar (fun d => d % 7 < 5) .external false true 4 21 =
    some .adjustmentOverdue := by decide

end CnLaw.Semantics.SecuritiesFunds.AdjustmentPeriods

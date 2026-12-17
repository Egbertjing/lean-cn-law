-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.Tender
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.Contract

/-!
《关于推动解决政府采购异常低价问题的通知》（财库〔2026〕2号）第二部分第（一）项第 2 目。
Further checks on the notice (rows CK26002-002 … -019 of
data/government_procurement/coverage.csv). Text: https://gks.mof.gov.cn/guizhangzhidu/202601/t20260121_3982332.htm
(财政部 2026-01-14, in force 2026-02-01; re-read 2026-12-13).

Only what the notice fixes is computed here: which number is the ceiling, which ratios may
be used, who must be asked for an explanation, the two grounds of invalidity, what is
archived, what the finance department corrects, and how acceptance is staged. Findings the
notice leaves to judgment ("合理", "科学", "专业判断", "正当理由", "可以分期实施") stay
Bool / Option inputs.
-/
namespace RuleGauge.Deepen.LowPrice

open RuleGauge.Audit (Standards Submission Facts Flags Verdict)

/-! ## CK26002-002 / -008: which number is the ceiling -/

/-- CK26002-002 一第1段末句 "未设定最高限价的采购项目，以采购项目预算金额作为最高限价".
`limit = none` means the file is verified to set no ceiling. -/
@[legal_model] def effectiveCeiling (budget : Nat) (limit : Option Nat) : Nat := limit.getD budget

/-- MOF87-012 "在采购预算额度内…设定最高限价": a set ceiling never exceeds the budget. -/
@[legal_model] def limitLawful (budget : Nat) (limit : Option Nat) : Bool := limit.all (· ≤ budget)

/-- MOF87-063(四): a bid is invalid when it exceeds the budget or the ceiling set in the file. -/
@[legal_model] def overBudgetOrLimit (budget : Nat) (limit : Option Nat) (price : Nat) : Bool :=
  decide (budget < price) || limit.any (· < price)

theorem ceiling_cases (b l : Nat) :
    effectiveCeiling b none = b ∧ effectiveCeiling b (some l) = l := ⟨rfl, rfl⟩

/-- A lawful ceiling never lies above the budget. -/
theorem ceiling_le_budget (b : Nat) (l : Option Nat) (h : limitLawful b l = true) :
    effectiveCeiling b l ≤ b := by
  cases l <;> simp_all [effectiveCeiling, limitLawful]

/-- The legacy encoding `Standards.ceiling` (`limit = 0` = unset) is this rule. -/
theorem legacy_ceiling_agrees (r : Standards) :
    r.ceiling = effectiveCeiling r.budget (if r.limit = 0 then none else some r.limit) := by
  unfold Standards.ceiling effectiveCeiling
  split <;> simp

/-- 2号 with MOF87-063(四): under a lawful ceiling, "over the budget or the ceiling" is
exactly "over the 2号 ceiling", so the two articles use one number. -/
theorem over_iff_over_effective (b : Nat) (l : Option Nat) (p : Nat) (h : limitLawful b l = true) :
    overBudgetOrLimit b l p = true ↔ effectiveCeiling b l < p := by
  cases l with
  | none => simp [overBudgetOrLimit, effectiveCeiling]
  | some c =>
    simp [limitLawful] at h
    simp [overBudgetOrLimit, effectiveCeiling]
    omega

/-- Reverse test: a ceiling above the budget (breaking MOF87-012) splits the two numbers:
price 110 is invalid under MOF87-063 yet under the 2号 ceiling of 120. -/
theorem unlawful_limit_splits :
    overBudgetOrLimit 100 (some 120) 110 = true ∧ ¬ effectiveCeiling 100 (some 120) < 110 := by
  decide

/-- CK26002-008: item 3 is monotone in the ceiling. -/
@[legal_auxiliary "列表、计数或整数比较的推导，命题本身不作个案判断。"]
theorem item3_monotone (k p c c' : Nat) (h : c ≤ c') (t : 100 * p < k * c) : 100 * p < k * c' :=
  Nat.lt_of_lt_of_le t (Nat.mul_le_mul_left k h)

/-- Setting a lawful ceiling can only remove item-3 triggers compared with using the budget. -/
theorem setting_limit_narrows_item3 (k p b l : Nat) (h : limitLawful b (some l) = true)
    (t : 100 * p < k * effectiveCeiling b (some l)) : 100 * p < k * effectiveCeiling b none :=
  item3_monotone k p _ _ (ceiling_le_budget b _ h) t

/-! ## CK26002-005 / -010: ratios stated in the file -/

@[legal_model] structure Ratios where
  mean : Nat
  second : Nat
  cap : Nat
  deriving DecidableEq, Repr

@[legal_model] def ratiosOf (r : Standards) : Ratios := ⟨r.meanPct, r.secondPct, r.capPct⟩

/-- CK26002-010: items 1-3 may each be raised from 50 / 50 / 45, never above 65. -/
@[legal_model] def ratiosLawful (q : Ratios) : Bool :=
  decide (50 ≤ q.mean ∧ q.mean ≤ 65 ∧ 50 ≤ q.second ∧ q.second ≤ 65 ∧ 45 ≤ q.cap ∧ q.cap ≤ 65)

/-- CK26002-005 序句 "采购人应当在采购文件中明确" with -010: the file states the ratios and
they are lawful. -/
@[legal_model] def fileStatesTriggers (stated : Option Ratios) : Bool := stated.any ratiosLawful

/-- The ratios the panel applied must be those stated in the file (not changed at review).
A file silent on them: the notice does not say whether the panel then uses the defaults,
so the answer is `none`. -/
@[legal_model] def ratiosApplied (stated : Option Ratios) (used : Ratios) : Option Bool :=
  stated.map (· == used)

theorem legalWindow_ratios (r : Standards) (h : r.legalWindow = true) :
    ratiosLawful (ratiosOf r) = true := by
  simp [Standards.legalWindow, ratiosLawful, ratiosOf] at h ⊢
  grind

/-- Reverse test: changing the stated ratio at review is caught; a silent file is not decided. -/
theorem changed_at_review :
    ratiosApplied (some ⟨55, 50, 45⟩) ⟨50, 50, 45⟩ = some false ∧
    ratiosApplied (some ⟨55, 50, 45⟩) ⟨55, 50, 45⟩ = some true ∧
    ratiosApplied none ⟨50, 50, 45⟩ = none := by decide

theorem above_65_unlawful (q : Ratios) (h : 65 < q.mean ∨ 65 < q.second ∨ 65 < q.cap) :
    ratiosLawful q = false := by
  simp [ratiosLawful]; omega

theorem below_default_unlawful (q : Ratios) (h : q.mean < 50 ∨ q.second < 50 ∨ q.cap < 45) :
    ratiosLawful q = false := by
  simp [ratiosLawful]; omega

/-- Any lawful ratios trigger at least every bid the defaults trigger (same ceiling, same pool). -/
theorem lawful_covers_defaults (r : Standards) (u : Facts) (x : Submission)
    (h : ratiosLawful (ratiosOf r) = true)
    (t : (Audit.flags { r with meanPct := 50, secondPct := 50, capPct := 45 } u x).code ≠ 0) :
    (Audit.flags r u x).code ≠ 0 := by
  simp [ratiosLawful, ratiosOf] at h
  exact Audit.trigger_monotone { r with meanPct := 50, secondPct := 50, capPct := 45 } r u x
    (by show 50 ≤ r.meanPct; grind) (by show 50 ≤ r.secondPct; grind)
    (by show 45 ≤ r.capPct; grind) rfl t

/-- CK26002-005 price basis: the notice says only "投标（响应）报价". With a 10% small-firm
deduction (prices in tenths: 460 → 414) the pre-deduction price triggers nothing and the
post-deduction price triggers item 2, so the two readings give different results. This is
one direction only; `price_basis_both_ways` shows the other. -/
theorem price_basis_diverges :
    let r : Standards := { budget := 1000, limit := 0 }
    (Audit.flags r (Audit.facts r [460, 900, 900]) { bid := ⟨1, 1, 460, 0, true⟩ }).code = 0 ∧
    (Audit.flags r (Audit.facts r [414, 900, 900]) { bid := ⟨1, 1, 414, 0, true⟩ }).code ≠ 0 := by
  decide

/-- Neither price basis triggers fewer reviews in general (r3 第4节): a large firm bidding 46
against two small firms at 100 (deducted 20% to 80) is flagged on the pre-deduction prices
and not on the post-deduction prices — the opposite direction to `price_basis_diverges`.
So "扣除前口径触发的审查更少" is not a valid reason for either reading. -/
theorem price_basis_both_ways :
    let r : Standards := { budget := 100, limit := 0 }
    let x : Submission := { bid := ⟨1, 1, 46, 0, false⟩ }
    (Audit.flags r (Audit.facts r [46, 100, 100]) x).code ≠ 0 ∧
    (Audit.flags r (Audit.facts r [46, 80, 80]) x).code = 0 ∧
    (Audit.flags { budget := 1000, limit := 0 } (Audit.facts { budget := 1000, limit := 0 }
      [460, 900, 900]) { bid := ⟨1, 1, 460, 0, true⟩ }).code = 0 ∧
    (Audit.flags { budget := 1000, limit := 0 } (Audit.facts { budget := 1000, limit := 0 }
      [414, 900, 900]) { bid := ⟨1, 1, 414, 0, true⟩ }).code ≠ 0 := by
  decide

/-! ## CK26002-006: the mean includes the reviewed bid -/

/-- "全部通过符合性审查供应商" includes the reviewed supplier. With the ratio at most 100 that
makes item 1 harder to meet than comparing with the other suppliers' mean only. -/
theorem self_inclusion_harder (r : Standards) (x : Submission) (rest : List Nat)
    (pct : r.meanPct ≤ 100)
    (h : (Audit.flags r (Audit.facts r (x.bid.price :: rest)) x).mean = true) :
    100 * x.bid.price * rest.length < r.meanPct * rest.sum := by
  rw [Audit.mean_entry_iff] at h
  have := Nat.mul_le_mul_right x.bid.price pct
  omega

/-- Reverse test: price 10 against one other bid of 30 triggers on the others-only mean
(10 < 15) but not on the notice's mean (10 is not below 50% of 20). -/
theorem self_inclusion_differs :
    let r : Standards := { budget := 1000, limit := 0 }
    let x : Submission := { bid := ⟨1, 1, 10, 0, false⟩ }
    100 * 10 * [30].length < r.meanPct * [30].sum ∧
    (Audit.flags r (Audit.facts r [10, 30]) x).mean = false := by decide

/-! ## CK26002-007: item 2 can only reach the unique lowest bid -/

/-- Counting suppliers (the default), only a bid that is the single lowest can meet item 2. -/
theorem second_only_unique_lowest (r : Standards) (ps : List Nat) (x : Submission)
    (mode : r.distinct = false) (pct : r.secondPct ≤ 100) (mem : x.bid.price ∈ ps)
    (h : (Audit.flags r (Audit.facts r ps) x).next = true) :
    x.bid.price = Audit.minimum ps ∧ ps.count (Audit.minimum ps) = 1 := by
  have hn : ps ≠ [] := List.ne_nil_of_mem mem
  obtain ⟨minMem, minLe⟩ := Audit.minimum_spec hn
  have c1 : 0 < ps.count (Audit.minimum ps) := List.count_pos_iff.mpr minMem
  have c2 : ps.count (Audit.minimum ps) ≤ 1 := by
    apply Nat.le_of_not_lt
    intro hc
    have := Audit.tied_min_cannot_trigger_second r ps x mode pct mem (by omega)
    rw [this] at h
    cases h
  refine ⟨?_, by omega⟩
  apply Classical.byContradiction
  intro hne
  have lt : Audit.minimum ps < x.bid.price := Nat.lt_of_le_of_ne (minLe _ mem) (Ne.symm hne)
  have hh : x.bid.price ∈ Audit.higher ps := List.mem_filter.mpr ⟨mem, decide_eq_true lt⟩
  obtain ⟨_, _, least⟩ := Audit.distinct_spec (List.ne_nil_of_mem hh)
  have le := least _ mem lt
  rw [← Audit.second_unique c2] at le
  simp only [Audit.flags, Audit.facts, mode, decide_eq_true_eq] at h
  have := Nat.mul_le_mul pct le
  omega

/-- 次低报价是否去重会改变第 2 目触发结果。四份报价为 46、46、99、100，
按投标人计次时无一命中该项，按不同价格计次时两个 46 都低于 49.5。仅比较本项。 -/
theorem tie_readings_diverge :
    let r : Standards := { budget := 100, limit := 0 }
    let x : Submission := { bid := ⟨1, 1, 46, 0, false⟩ }
    (Audit.flags r (Audit.facts r [46, 46, 99, 100]) x).next = false ∧
    (Audit.flags { r with distinct := true }
      (Audit.facts { r with distinct := true } [46, 46, 99, 100]) x).next = true := by decide

/-! ## CK26002-009: item 4 stands alone -/

theorem expert_alone_triggers (r : Standards) (u : Facts) (x : Submission) (e : x.expert = true) :
    (Audit.flags r u x).code ≠ 0 := by
  rw [Audit.flag_encoding]; simp [Audit.flags, e]

/-- Items 1-3 all failing does not decide item 4: the same price is cleared or triggered
according to the panel's judgment alone. -/
theorem numeric_silence_open :
    let r : Standards := { budget := 100, limit := 0 }
    let u := Audit.facts r [90, 95, 100]
    (Audit.flags r u { bid := ⟨1, 1, 90, 0, false⟩ }).code = 0 ∧
    (Audit.flags r u { bid := ⟨1, 1, 90, 0, false⟩, expert := true }).code ≠ 0 := by decide

/-! ## CK26002-012: explanation on site -/

/-- "给予…的合理时间一般不少于30分钟": 30 minutes or more always meets the default; a shorter
time needs the external finding that this case is an exception (`shorterJustified`). -/
@[legal_model] def timeGivenOK (minutes : Nat) (shorterJustified : Bool) : Bool :=
  decide (30 ≤ minutes) || shorterJustified

/-- The item-3 exemption "属于第3项情形…已随投标文件一并提交…可不再重复提交". `wide`: any
supplier whose triggers include item 3; narrow: item 3 is its only trigger. -/
@[legal_model] def exempt (fl : Flags) (preSubmitted wide : Bool) : Bool :=
  fl.ceiling && preSubmitted && (wide || !(fl.mean || fl.next || fl.expert))

/-- A triggered supplier must hand in written explanation and proof on site unless exempt. -/
@[legal_model] def onsiteNeeded (fl : Flags) (preSubmitted wide : Bool) : Bool :=
  fl.code != 0 && !exempt fl preSubmitted wide

/-- Every triggered supplier is asked to explain ("应当要求相关供应商…作出解释"); the
exemption spares only resubmission of materials, not the explanation. -/
@[legal_model] def requestsOK (r : Standards) (u : Facts) (subs : List Submission) (asked : List Nat) : Bool :=
  subs.all fun x => (Audit.flags r u x).code == 0 || asked.contains x.bid.id

theorem thirty_minutes_enough (m : Nat) (j : Bool) (h : 30 ≤ m) : timeGivenOK m j = true := by
  simp [timeGivenOK, h]

theorem short_time_needs_reason (m : Nat) (h : m < 30) : timeGivenOK m false = false := by
  simp [timeGivenOK]; omega

theorem narrow_within_wide (fl : Flags) (p : Bool) (h : exempt fl p false = true) :
    exempt fl p true = true := by
  cases fl; cases p <;> simp_all [exempt]

/-- The exemption is for item 3 only: an item-1-only supplier must submit even if it filed
materials with its bid. -/
theorem exemption_only_item3 (p w : Bool) :
    onsiteNeeded ⟨true, false, false, false⟩ p w = true := by
  cases p <;> cases w <;> decide

/-- Readings split when items 1 and 3 both fire on a supplier that pre-submitted. -/
theorem exemption_readings_split :
    onsiteNeeded ⟨true, false, true, false⟩ true true = false ∧
    onsiteNeeded ⟨true, false, true, false⟩ true false = true := by decide

theorem untriggered_never_onsite (fl : Flags) (p w : Bool) (h : fl.code = 0) :
    onsiteNeeded fl p w = false := by simp [onsiteNeeded, h]

theorem unasked_triggered_fails (r : Standards) (u : Facts) (subs : List Submission) (asked : List Nat)
    (x : Submission) (hx : x ∈ subs) (t : (Audit.flags r u x).code ≠ 0) (no : x.bid.id ∉ asked) :
    requestsOK r u subs asked = false := by
  cases e : requestsOK r u subs asked with
  | false => rfl
  | true =>
    simp only [requestsOK, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at e
    rcases e x hx with h | h
    · exact absurd h t
    · exact absurd h no

/-! ## CK26002-013: the two grounds of invalidity -/

/-- `provided`: `none` while the explanation time is running, `some false` if the supplier
could not provide written explanation and proof, `some true` if it did. `proves`: the
panel's finding on reasonableness (judgment), `none` while undecided. -/
@[legal_model] def outcome (provided : Option Bool) (proves : Option Bool) : Verdict :=
  match provided, proves with
  | none, _ => .pending
  | some false, _ => .excluded
  | some true, some true => .cleared
  | some true, some false => .excluded
  | some true, none => .pending

/-- The `review` code used by `Audit.classify`. -/
@[legal_model] def reviewCode : Verdict → Nat
  | .pending => 0
  | .cleared => 1
  | .excluded => 2

/-- Exactly the two grounds of 二(二)第2段 exclude. -/
theorem excluded_grounds (a b : Option Bool) :
    outcome a b = .excluded ↔ a = some false ∨ (a = some true ∧ b = some false) := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp [outcome]

theorem no_exclusion_while_time_runs (b : Option Bool) : outcome none b = .pending := rfl

/-- The outcome fed to the pipeline is what `classify` returns for a triggered supplier. -/
theorem outcome_feeds_classify (r : Standards) (u : Facts) (x : Submission)
    (t : (Audit.flags r u x).code ≠ 0) (a b : Option Bool) (e : x.review = reviewCode (outcome a b)) :
    Audit.classify r u x = outcome a b := by
  unfold Audit.classify
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp_all [outcome, reviewCode]

/-! ## CK26002-015: materials archived -/

/-- 二(二)第4段 "随供应商提供的相关书面说明及证明材料…一并归档": proofs too, not only
explanations. -/
@[legal_model] def reviewArchiveOK (r : Standards) (u : Facts) (subs : List Submission)
    (f : Formal.Tender.ReviewFile) (proofsProvided proofsArchived : List Nat) : Bool :=
  Formal.Tender.reviewFileOK r u subs f && proofsProvided.all proofsArchived.contains

theorem unarchived_proof_fails (r : Standards) (u : Facts) (subs : List Submission)
    (f : Formal.Tender.ReviewFile) (pp pa : List Nat) (p : Nat) (hp : p ∈ pp) (no : p ∉ pa) :
    reviewArchiveOK r u subs f pp pa = false := by
  cases e : reviewArchiveOK r u subs f pp pa with
  | false => rfl
  | true =>
    simp only [reviewArchiveOK, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at e
    exact absurd (e.2 p hp) no

theorem archive_extends_record (r : Standards) (u : Facts) (subs : List Submission)
    (f : Formal.Tender.ReviewFile) (pp pa : List Nat) (h : reviewArchiveOK r u subs f pp pa = true) :
    Formal.Tender.reviewFileOK r u subs f = true := by
  simp only [reviewArchiveOK, Bool.and_eq_true] at h; exact h.1

/-! ## CK26002-016: reviews not done "按规定" -/

/-- Record-visible departures from 二(一)(二):
(a) a trigger fired but review was not started or no explanation sought (`reviewMissed`);
(b) the supplier was excluded as abnormally low although no trigger fired;
(c) excluded while its explanation time was still running;
(d) cleared although it provided no explanation or proof. -/
@[legal_model] def reviewIrregular (r : Standards) (u : Facts) (x : Submission) (started sought : Bool)
    (provided : Option Bool) (recorded : Verdict) : Bool :=
  Formal.Tender.reviewMissed r u x started sought ||
  ((Audit.flags r u x).code == 0 && recorded == .excluded) ||
  ((Audit.flags r u x).code != 0 && provided.isNone && recorded == .excluded) ||
  ((Audit.flags r u x).code != 0 && provided == some false && recorded == .cleared)

theorem missed_is_irregular (r : Standards) (u : Facts) (x : Submission) (s q : Bool)
    (p : Option Bool) (v : Verdict) (h : Formal.Tender.reviewMissed r u x s q = true) :
    reviewIrregular r u x s q p v = true := by simp [reviewIrregular, h]

theorem cleared_without_materials (r : Standards) (u : Facts) (x : Submission)
    (t : (Audit.flags r u x).code ≠ 0) :
    reviewIrregular r u x true true (some false) .cleared = true := by
  simp [reviewIrregular, t]

theorem untriggered_exclusion (r : Standards) (u : Facts) (x : Submission) (s q : Bool)
    (p : Option Bool) (t : (Audit.flags r u x).code = 0) :
    reviewIrregular r u x s q p .excluded = true := by simp [reviewIrregular, t]

/-- A review that follows 二(二) (started, explanation sought, outcome as `outcome`) is regular. -/
theorem lawful_review_regular (r : Standards) (u : Facts) (x : Submission)
    (t : (Audit.flags r u x).code ≠ 0) (a b : Option Bool) :
    reviewIrregular r u x true true a (outcome a b) = false := by
  simp only [reviewIrregular, Formal.Tender.reviewMissed]
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp [outcome, t]

/-- Correction needs both the irregularity and a finding in complaint handling or inspection. -/
theorem correction_iff (found : Bool) (r : Standards) (u : Facts) (x : Submission) (s q : Bool)
    (p : Option Bool) (v : Verdict) :
    Formal.Tender.correctionDue found (reviewIrregular r u x s q p v) = true ↔
      found = true ∧ reviewIrregular r u x s q p v = true := by
  simp [Formal.Tender.correctionDue]

/-! ## CK26002-017: acceptance, staged performance, refusals and failures -/

@[legal_model] structure PhaseRec where
  assessed : Bool
  accepted : Bool
  paid : Bool
  deriving DecidableEq, Repr

/-- No later phase is paid while an earlier accepted phase is still unpaid: payment follows
the phases one by one rather than being made in one sum at the end. -/
@[legal_model] def paidPhaseByPhase : List PhaseRec → Bool
  | [] => true
  | p :: ps => (!p.accepted || p.paid || ps.all (fun q => !q.paid)) && paidPhaseByPhase ps

/-- "分期考核、分期验收、分期支付": at least two phases, each assessed, a paid phase accepted,
and payment made phase by phase (`paidPhaseByPhase`: an accepted phase left unpaid while a
later one is paid is a lump-sum payment, not 分期支付). Whether the project "可以分期实施" is
external; so is whether a payment's amount belongs to its own phase (amounts are not modelled).
第三轮更正（r3 第10节）：上一版不查各期是否单独支付。 -/
@[legal_model] def phasedFullOK (phaseable : Bool) (ps : List PhaseRec) : Bool :=
  !phaseable || (decide (2 ≤ ps.length) &&
    ps.all (fun p => p.assessed && (!p.paid || p.accepted)) && paidPhaseByPhase ps)

@[legal_model] def toPhase (p : PhaseRec) : Formal.Tender.Phase := ⟨p.accepted, p.paid⟩

theorem full_implies_old (b : Bool) (ps : List PhaseRec) (h : phasedFullOK b ps = true) :
    Formal.Tender.phasedOK b (ps.map toPhase) = true := by
  cases b
  · rfl
  · simp only [phasedFullOK, Formal.Tender.phasedOK, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_map,
      List.mem_map] at h ⊢
    refine ⟨h.1.1, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (h.1.2 p hp).2

/-- Reverse test: a phase never assessed passes the old check but not this one. -/
theorem unassessed_phase :
    Formal.Tender.phasedOK true ([⟨false, true, true⟩, ⟨true, true, true⟩].map toPhase) = true ∧
    phasedFullOK true [⟨false, true, true⟩, ⟨true, true, true⟩] = false := by decide

/-- r3 第10节反例：两期都已考核验收，第1期未付、第2期付清（一次性支付）：修前通过，现不通过；
每期各自付款、或第1期验收未过而未付时通过。 -/
theorem lump_sum_fails :
    phasedFullOK true [⟨true, true, false⟩, ⟨true, true, true⟩] = false ∧
    phasedFullOK true [⟨true, true, true⟩, ⟨true, true, true⟩] = true ∧
    phasedFullOK true [⟨true, false, false⟩, ⟨true, true, true⟩] = true ∧
    phasedFullOK true [⟨true, true, true⟩, ⟨true, true, false⟩] = true := by decide

/-- 一般形式：只要有一期已验收而未付，其后任何一期已付，就不算分期支付。 -/
theorem accepted_unpaid_before_paid (p q : PhaseRec) (pre mid post : List PhaseRec)
    (hp : p.accepted = true) (np : p.paid = false) (hq : q.paid = true) :
    phasedFullOK true (pre ++ p :: (mid ++ q :: post)) = false := by
  have key : ∀ pre : List PhaseRec, paidPhaseByPhase (pre ++ p :: (mid ++ q :: post)) = false := by
    intro pre
    induction pre with
    | nil => simp [paidPhaseByPhase, hp, np, hq]
    | cons x xs ih => simp [paidPhaseByPhase, ih]
  simp [phasedFullOK, key]

/-- "无正当理由拒不签订…的，依法予以处理": a refusal is handled unless justified (external). -/
@[legal_model] def refusalHandledOK (refused justified handled : Bool) : Bool := !refused || justified || handled

/-- "不履行合同或者未按合同约定履行合同导致验收不合格的，采购人应当依法追究其违约责任". -/
@[legal_model] def failureLiabilityOK (failed causedBySupplier pursued : Bool) : Bool :=
  !(failed && causedBySupplier) || pursued

/-- The refusal that needs handling is exactly the MOF87-070 risk once the award notice is out. -/
theorem refusal_is_binding_risk (handled : Bool) :
    refusalHandledOK true false handled = handled ∧ Fulfil.bindingRisk true false true false = true := by
  cases handled <;> decide

theorem unpursued_failure (j : Bool) : failureLiabilityOK true true false = false ∧
    failureLiabilityOK true false j = true := by cases j <;> decide

/-! ## CK26002-003: life-cycle quotes in documents and contract -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive LifecycleItem where
  | operation | maintenance | upgrade | consumables | disposal
  deriving DecidableEq, Repr

@[legal_model] structure LifecycleClause where
  item : LifecycleItem
  start : Nat
  finish : Nat
  cap : Nat
  deriving DecidableEq, Repr

/-- 一第2段: every life-cycle item the file asked to be quoted is quoted, is an evaluation
factor ("作为评审因素"), and the contract states the period and a price not above the quote
("在采购合同中明确…以不高于其报价的价格"). Introducing life-cycle costing is optional ("可以"):
nothing requested, no duty. -/
@[legal_model] def lifecycleDocsOK (requested : List LifecycleItem) (quotes : List (LifecycleItem × Nat))
    (factors : List LifecycleItem) (clauses : List LifecycleClause) : Bool :=
  requested.all fun i =>
    factors.contains i &&
    quotes.any fun q => q.1 == i && clauses.any fun c => c.item == i && decide (c.cap ≤ q.2)

theorem nothing_requested (q : List (LifecycleItem × Nat)) (f : List LifecycleItem)
    (c : List LifecycleClause) : lifecycleDocsOK [] q f c = true := rfl

/-- Reverse tests: a contract cap above the quote, a missing clause, or an item left out of
the evaluation factors fails. -/
theorem lifecycle_rejections :
    lifecycleDocsOK [.consumables] [(.consumables, 10)] [.consumables] [⟨.consumables, 1, 9, 11⟩] = false ∧
    lifecycleDocsOK [.consumables] [(.consumables, 10)] [.consumables] [] = false ∧
    lifecycleDocsOK [.consumables] [(.consumables, 10)] [] [⟨.consumables, 1, 9, 10⟩] = false ∧
    lifecycleDocsOK [.consumables] [(.consumables, 10)] [.consumables] [⟨.consumables, 1, 9, 10⟩] = true := by
  decide

/-- A charge within the contract cap is within the quote: the contract clause carries the
2号 bound through to `lifecycleChargeOK`. -/
theorem clause_keeps_quote (c : LifecycleClause) (quote day charged : Nat) (hc : c.cap ≤ quote)
    (h : Formal.Tender.lifecycleChargeOK (some ⟨c.start, c.finish, c.cap⟩) day charged = true) :
    Formal.Tender.lifecycleChargeOK (some ⟨c.start, c.finish, quote⟩) day charged = true := by
  simp only [Formal.Tender.lifecycleChargeOK, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at h ⊢
  omega

/-- "按照相关规定…确定价格…分值和权重": MOF87-055 floors (goods 30%, services 10%) and
weights summing to 100. Public tender under MOF87 only, without the fixed-price exception;
the full check is `weightsPerRulesFor`. -/
@[legal_model] def weightsPerRules (goods : Bool) (price : Nat) (others : List Nat) : Bool :=
  decide ((if goods then 30 else 10) ≤ price ∧ price + others.sum = 100)

theorem weights_floor_is_scoring_floor (c : Config) (others : List Nat) :
    weightsPerRules c.goods c.weight others = true ↔
      floorWeight c ≤ c.weight ∧ c.weight + others.sum = 100 := by
  simp [weightsPerRules, floorWeight]

theorem goods_29_fails : weightsPerRules true 29 [71] = false := by decide

/-- Which "相关规定" fix the price weight. `tender87`: 87号令第55条 (goods ≥ 30, services ≥ 10).
`consultation214`: 财库〔2014〕214号第24条 (goods 30–60, services 10–30; "有特殊情况需要在上述
规定范围外设定价格分权重的，应当经本级人民政府财政部门审核同意" → `approvedOutside`).
`priceNotScored`: 87号令第55条"执行国家统一定价标准和采用固定价格采购的项目，其价格不列为评审
因素"; 214号第24条"符合本办法第三条第三项的规定和执行统一价格标准的项目，其价格不列为评分因素"
(whether a project is such is external). Text of 214号 read from the 上海市发改委 reprint
(https://fgw.sh.gov.cn/cmsres/19/19bac1f5534f4ad58ff908166f6889d6/a981554ff603668ab542f1489893fabe.pdf),
财政部官网原件未见. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive WeightRule where
  | tender87 | consultation214 (approvedOutside : Bool) | priceNotScored
  deriving DecidableEq, Repr

/-- The computable part of "按照相关规定…确定…分值和权重" (r3 第11节). -/
@[legal_model] def weightsPerRulesFor (rule : WeightRule) (goods : Bool) (price : Nat) (others : List Nat) :
    Bool :=
  decide (price + others.sum = 100) && match rule with
  | .tender87 => decide ((if goods then 30 else 10) ≤ price)
  | .consultation214 approved =>
      approved || decide ((if goods then 30 else 10) ≤ price ∧ price ≤ (if goods then 60 else 30))
  | .priceNotScored => decide (price = 0)

theorem tender87_is_old (g : Bool) (p : Nat) (o : List Nat) :
    weightsPerRulesFor .tender87 g p o = weightsPerRules g p o := by
  cases g <;> simp [weightsPerRulesFor, weightsPerRules, Bool.and_comm]

/-- Price not scored: only weight 0 passes. -/
theorem not_scored_zero (g : Bool) (p : Nat) (o : List Nat)
    (h : weightsPerRulesFor .priceNotScored g p o = true) : p = 0 := by
  simp [weightsPerRulesFor] at h; exact h.2

/-- r3 第11节反例：固定价格货物项目价格权重0，上一版判不合规，现合规；磋商货物价格权重70，
上一版判合规，现不合规（经财政部门同意的例外除外）；60含本数。 -/
theorem weight_rule_cases :
    weightsPerRules true 0 [100] = false ∧ weightsPerRulesFor .priceNotScored true 0 [100] = true ∧
    weightsPerRulesFor .priceNotScored true 30 [70] = false ∧
    weightsPerRules true 70 [30] = true ∧
    weightsPerRulesFor (.consultation214 false) true 70 [30] = false ∧
    weightsPerRulesFor (.consultation214 true) true 70 [30] = true ∧
    weightsPerRulesFor (.consultation214 false) true 60 [40] = true ∧
    weightsPerRulesFor (.consultation214 false) false 31 [69] = false := by decide

/-! ## CK26002-004: information projects -/

/-- A charge with its payer: the sentence covers charges "向相关服务对象收取". -/
@[legal_model] structure UserCharge where
  base : Formal.Tender.Charge
  toServiceObject : Bool
  deriving Repr

@[legal_model] def userChargeOK (c : UserCharge) : Bool := !c.toServiceObject || Formal.Tender.chargeOK c.base

/-- 一第3段 for an information project: the file requires the openness / compatibility
standards (document fact; their content is external), the supplier performs its contract
duties ("按合同约定提供服务", Formal.Contract.performedAt on supplier duties) and no
charge to service users lacks a state-rule or contract basis. -/
@[legal_model] def infoProjectOK (informatisation requiresStandards : Bool) (duties : List Formal.Contract.Duty)
    (asOf : Nat) (cs : List UserCharge) : Bool :=
  !informatisation || (requiresStandards &&
    !Formal.Contract.inBreach duties asOf .supplier && cs.all userChargeOK)

/-- The old check reads every charge as one to service users; a charge to someone else
without basis falls outside this sentence. -/
theorem payer_matters :
    let b : Formal.Tender.Charge := ⟨1, true, false, false⟩
    Formal.Tender.infoChargesOK true [b] = false ∧ userChargeOK ⟨b, false⟩ = true ∧
    userChargeOK ⟨b, true⟩ = false := by decide

theorem late_service_fails (cs : List UserCharge) :
    infoProjectOK true true [⟨1, .supplier, 5, none⟩] 6 cs = false := by
  simp [infoProjectOK, Formal.Contract.inBreach, Formal.Contract.Duty.lateAt,
    Formal.Contract.Duty.metOnTime]

theorem standards_required (d : List Formal.Contract.Duty) (a : Nat) (cs : List UserCharge) :
    infoProjectOK true false d a cs = false := by simp [infoProjectOK]

end RuleGauge.Deepen.LowPrice

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Deepen.LowPrice

@[legal_model] def ruleCK26002002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 1, "一第1段"⟩,
      "采购人应当根据实际工作需要，综合考虑同类项目中标（成交）信息，以及市场供给和产业发展状况，材料、人工等市场价格，行业费用标准等市场调查情况，形成科学、完整、清晰的采购需求，合理设定最高限价，为供应商竞争报价提供基础。未设定最高限价的采购项目，以采购项目预算金额作为最高限价。"⟩
    methods := [.literal, .systematic]
    conclusion := "未设最高限价的以预算金额为最高限价；limit=0 表示已核实未设；限价合法须在预算内（87号令第12条），合法时“超预算或超限价”（第63条第4项）与“超2号限价”是同一个数"
    scopeNote := "仅剩判断：采购需求是否科学、完整、清晰，最高限价是否合理设定（同类项目中标信息、市场调查等）；是否设了限价是外部事实，未核实时不得当作未设"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(一)3"⟩,
      "3.投标（响应）报价低于采购项目最高限价45%的，即投标（响应）报价<采购项目最高限价×45%；"⟩, .relatedProvision, "最高限价×比例，严格小于，未设限价用预算；设了合法限价只会减少第3项触发"⟩] }
  (
    @RuleGauge.Deepen.LowPrice.effectiveCeiling,
    @RuleGauge.Deepen.LowPrice.limitLawful,
    @RuleGauge.Deepen.LowPrice.overBudgetOrLimit)

@[legal_model] def ruleCK26002010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(一)比例上调段"⟩,
      "采购人可以结合具体项目实际情况，提高上述第1项至第3项中启动异常低价投标（响应）审查的数值标准，但是最高不得超过65%。"⟩
    methods := [.literal, .systematic]
    conclusion := "前三项比例只能上调且最高65%；上调只会增加触发；前三项比例各自只能从50/50/45上调且不超过65；合法比例触发的至少包括默认比例触发的；评审时改比例被判出"
    scopeNote := "仅剩判断：是否“结合具体项目实际情况”提高数值标准及提高多少" }
  (
    @RuleGauge.Deepen.LowPrice.ratiosOf,
    @RuleGauge.Deepen.LowPrice.ratiosLawful)

@[legal_model] def ruleCK26002005 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(一)序句"⟩,
      "（一）采购人应当在采购文件中明确，政府采购评审中出现下列情形之一的，评审委员会应当启动异常低价投标（响应）审查程序："⟩
    methods := [.literal, .systematic]
    conclusion := "四项任一命中即启动审查；待审时不出基准价和排名；采购文件须载明启动比例，评审时所用比例须与文件一致"
    scopeNote := "仅剩判断：报价按政策扣除前还是扣除后比较（原文只写“投标（响应）报价”，两种读法结论不同且两个方向都有——扣除前不触发而扣除后触发、扣除前触发而扣除后不触发（price_basis_diverges、price_basis_both_ways），哪种口径触发更少无一般结论，待律师判断）；采购文件未载明启动条件时评审委员会是否仍按默认比例审查原文未写，返回 none"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(一)比例上调段"⟩,
      "采购人可以结合具体项目实际情况，提高上述第1项至第3项中启动异常低价投标（响应）审查的数值标准，但是最高不得超过65%。"⟩, .relatedProvision, "前三项比例只能上调且最高65%；上调只会增加触发；前三项比例各自只能从50/50/45上调且不超过65；合法比例触发的至少包括默认比例触发的；评审时改比例被判出"⟩] }
  (
    @RuleGauge.Deepen.LowPrice.fileStatesTriggers,
    @RuleGauge.Deepen.LowPrice.ratiosApplied)

@[legal_model] def ruleCK26002012 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(二)第1段"⟩,
      "（二）评审委员会启动异常低价投标（响应）审查后，属于前述第1项至第4项情形的，应当要求相关供应商在评审现场合理的时间内对投标（响应）价格作出解释，提供项目具体成本测算等与报价合理性相关的书面说明及必要的证明材料，包括但不限于原材料成本、人工成本、制造费用等，给予相关供应商的合理时间一般不少于30分钟。其中，属于第3项情形，供应商已随投标（响应）文件一并提交相关书面说明及必要的证明材料的，在评审现场可不再重复提交。"⟩
    methods := [.literal, .systematic]
    conclusion := "触发后先给说明机会；未审结不认定无效、不出排名；每个触发者都须被要求说明；30分钟及以上必合规，少于30分钟须有例外认定；免重复提交只适用第3项"
    scopeNote := "仅剩判断：给予时间是否“合理”（少于30分钟时是否属“一般”之外的例外）、随投标文件提交的材料是否“相关”“必要”；同时命中第3项和别项时免重复提交按宽窄两读法并列（exemption_readings_split），原文未定" }
  (
    @RuleGauge.Deepen.LowPrice.timeGivenOK,
    @RuleGauge.Deepen.LowPrice.exempt,
    @RuleGauge.Deepen.LowPrice.onsiteNeeded,
    @RuleGauge.Deepen.LowPrice.requestsOK)

@[legal_model] def ruleCK26002013 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(二)第2段"⟩,
      "评审委员会依据专业经验，参考同类项目中标（成交）价格、类似产品市场价格水平、行业人工费用标准、国家有关部门指导行业协会发布的行业平均成本等情况，对报价合理性进行判断。投标（响应）供应商不能提供书面说明、证明材料，或者提供的书面说明、证明材料不能证明其报价合理性的，评审委员会应当将其作为无效投标（响应）处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "不能提供说明或不能证明合理的作无效投标，剔出有效名单后再算基准价；恰好两种情形作无效：不能提供说明材料，或提供了但不能证明合理；说明期限未到不得作无效"
    scopeNote := "仅剩判断：书面说明和证明材料能否证明报价合理（参考同类中标价、市场价、人工费用标准、行业平均成本）；剔除后是否用剩余名单再判触发原文未写，模型不循环重算" }
  (
    @RuleGauge.Deepen.LowPrice.outcome,
    @RuleGauge.Deepen.LowPrice.reviewCode)

@[legal_model] def ruleCK26002015 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(二)第4段"⟩,
      "异常低价投标（响应）审查的启动原因、审查意见和审查结果应当在评审报告中记录，并随供应商提供的相关书面说明及证明材料，以及评审委员会有关互联网浏览、查询历史一并归档。"⟩
    methods := [.literal, .systematic]
    conclusion := "每个触发审查的供应商在评审报告中有记录，记录的启动原因须与实际触发的项目一致，并有审查意见和审结结果；供应商提供的书面说明全部归档；用过互联网查询的须归档浏览查询历史；证明材料也须归档"
    scopeNote := "仅剩判断：记录内容是否真实、互联网浏览查询历史是否完整；启动原因要求与触发项完全一致为解释选择" }
  @RuleGauge.Deepen.LowPrice.reviewArchiveOK

@[legal_model] def ruleCK26002016 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(三)"⟩,
      "（三）各级财政部门应当加强对评审专家的指导和监管，进一步压实评审专家的责任。财政部门在投诉处理、监督检查中发现评审委员会未按规定对异常低价开展审查的，依法予以纠正并追究评审专家的法律责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "有任一启动情形而评审委员会未启动审查或未要求书面说明，即属未按规定审查；须在投诉处理或监督检查中发现，财政部门才纠正并追究评审专家责任；未按规定审查另含：未触发却按异常低价作无效、说明期限未到即作无效、未提供材料却认定合理"
    scopeNote := "仅剩判断：合理性结论本身是否正确、给予时间是否合理；追究评审专家法律责任的具体内容在实施条例等处，本行不接入" }
  @RuleGauge.Deepen.LowPrice.reviewIrregular

@[legal_model] def ruleCK26002017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 3, "三第1段"⟩,
      "采购人应当落实履约验收责任，依法组织履约验收工作，验收内容要包括每一项技术和商务要求的履约情况。对报价触发异常低价投标（响应）审查程序后仍中标（成交）的供应商，采购人要重点关注其履约承诺、实际履约情况等。对可以分期实施的采购项目，实行分期考核、分期验收、分期支付，及时掌握供应商履约进展。如供应商中标（成交）后无正当理由拒不签订政府采购合同的，依法予以处理；如供应商不履行合同或者未按合同约定履行合同导致验收不合格的，采购人应当依法追究其违约责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "验收须逐项覆盖全部技术和商务要求；触发审查后仍中标的供应商列入重点关注名单；可分期实施的项目至少分两期，每期付款须有该期验收，且逐期支付（已验收的前一期未付而后一期已付即为一次性支付，不合规）；每期须考核；无正当理由拒签须处理；供应商原因验收不合格须追责"
    scopeNote := "仅剩判断：是否“可以分期实施”、拒签有无正当理由、验收不合格是否因供应商不履行或未按约履行、重点关注的方式；每期先验后付的时间先后原文未写；某笔付款的金额是否属于本期（金额未建模）" }
  (
    @RuleGauge.Deepen.LowPrice.paidPhaseByPhase,
    @RuleGauge.Deepen.LowPrice.phasedFullOK,
    @RuleGauge.Deepen.LowPrice.toPhase,
    @RuleGauge.Deepen.LowPrice.refusalHandledOK,
    @RuleGauge.Deepen.LowPrice.failureLiabilityOK)

@[legal_model] def ruleCK26002003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 1, "一第2段"⟩,
      "采购人要综合考虑技术、成本效益、促进竞争等因素，按照专业类型和专业领域，合理设置采购包。采购人可以引入全生命周期成本理念，在采购文件中要求供应商对约定期限内的运营、维护、升级，专用耗材，处置报废等费用进行报价，作为评审因素，并在采购合同中明确，供应商应当在约定期限内以不高于其报价的价格向采购人提供专用耗材或者相关服务。采购项目采用综合评分法的，应当按照相关规定科学合理确定价格、技术、商务等因素的分值和权重。"⟩
    methods := [.literal, .systematic]
    conclusion := "采购文件要求全生命周期报价的，约定期限内（含首末日）供应商提供专用耗材或相关服务的价格不得高于其报价；期限外不受本句约束；未约定的不产生本句义务；要求报价的每个全生命周期费用项都已报价、列为评审因素，合同写明期限和不高于报价的价格；分值权重合计100，且按适用的规定：公开招标按87号令第55条下限（货物30、服务10），竞争性磋商按财库〔2014〕214号第24条区间（货物30–60、服务10–30，经本级财政部门同意的例外除外），执行统一定价或固定价格的项目价格不列为评审因素（权重须为0）"
    scopeNote := "仅剩判断：采购包是否按专业类型和领域合理设置、是否引入全生命周期成本（“可以”）、项目是否属固定价格/统一定价或214号第三条第三项情形、价格技术商务分值权重在上述区间内是否科学合理；约定期限含首末日为解释选择；214号原文取自上海市发改委转载件" }
  (
    @RuleGauge.Deepen.LowPrice.lifecycleDocsOK,
    @RuleGauge.Deepen.LowPrice.weightsPerRules,
    @RuleGauge.Deepen.LowPrice.weightsPerRulesFor)

@[legal_model] def ruleCK26002004 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 1, "一第3段"⟩,
      "采购人应当重点加强对信息化建设项目和耗材使用量大的复印、打印、实验、医疗等仪器设备采购项目的管理。对于信息化建设项目，采购人应当要求供应商严格落实相关开放性、兼容性标准和规范要求，按合同约定提供服务；在系统运行过程中，供应商不得在国家规定和合同约定之外以任何名义向相关服务对象收取费用。"⟩
    methods := [.literal, .systematic]
    conclusion := "信息化项目系统运行中，供应商收费须有国家规定或合同约定依据，换个名目不改变结论，无依据一项即违反；信息化项目：采购文件要求开放性兼容性标准、供应商按合同约定履约（接 performedAt 的供应商义务）、向服务对象收费须有依据"
    scopeNote := "仅剩判断：是否属信息化建设项目或耗材使用量大的仪器设备项目、“重点加强管理”的内容、开放性兼容性标准是否落实（标准内容外部）、收费对象是否属“相关服务对象”；旧 infoChargesOK 把所有收费都当作向服务对象收取，userChargeOK 区分付费人" }
  (
    @RuleGauge.Deepen.LowPrice.userChargeOK,
    @RuleGauge.Deepen.LowPrice.infoProjectOK)

end RuleGauge.Sources.Deepen.LowPrice

-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.ContestCore
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Scope

/-! Second-layer deepening of the challenge / complaint rows of 实施条例 (GPR-052 … 077)
and 财政部令第94号《政府采购质疑和投诉办法》 (MOF94-xxx).

Sources: GPR from `data/government_procurement/articles.csv` (hash-checked). Order 94 from
https://www.mof.gov.cn/gp/xxgkml/tfs/201801/t20180102_2791702.htm (re-read 2026-12-13).

Only computable content is added here (dates, counts, levels, who owes what to whom,
exclusive routes, links between articles). Findings ("可能影响", "必要", "情节严重",
"合理说明", truth of facts) stay Boolean inputs of the existing definitions. -/
namespace RuleGauge.Deepen.ContestRules
open RuleGauge.Contest
open RuleGauge.Formal.ContestCore (GovLevel Step94 under94 Query overdue)

/-! ## Calendar order: later start, extra stops and longer tasks never end earlier -/

/-- Index monotonicity for filters of a strictly increasing list: when every element kept
by `q` is kept by `p`, the `k`-th element kept by `p` is no later than the `j`-th element
kept by `q` for `k ≤ j`. -/
@[legal_auxiliary "列表、计数或整数比较的推导，命题本身不作个案判断。"]
theorem filter_idx_mono : ∀ (l : List Nat), l.Pairwise (· < ·) → ∀ (p q : Nat → Bool),
    (∀ x, q x = true → p x = true) → ∀ (k j a b : Nat), k ≤ j →
    (l.filter p)[k]? = some a → (l.filter q)[j]? = some b → a ≤ b
  | [], _, _, _, _, _, _, _, _, _, ha, _ => by simp at ha
  | x :: t, hl, p, q, hpq, k, j, a, b, hkj, ha, hb => by
    rw [List.pairwise_cons] at hl
    have ih := filter_idx_mono t hl.2 p q hpq
    have above : ∀ {c : Nat → Bool} {i y : Nat}, (t.filter c)[i]? = some y → x < y :=
      fun h => hl.1 _ (List.mem_filter.mp (List.mem_of_getElem? h)).1
    by_cases hq : q x = true
    · have hp := hpq x hq
      simp only [List.filter_cons, hp, hq, ite_true] at ha hb
      cases k with
      | zero =>
        simp at ha
        cases j with
        | zero => simp at hb; omega
        | succ j => simp at hb; have := above hb; omega
      | succ k =>
        cases j with
        | zero => omega
        | succ j => simp at ha hb; exact ih k j a b (by omega) ha hb
    · have hq' : q x = false := by simpa using hq
      by_cases hp : p x = true
      · simp only [List.filter_cons, hp, hq', ite_true] at ha hb
        simp at hb
        cases k with
        | zero => simp at ha; have := above hb; omega
        | succ k => simp at ha; exact ih k j a b (by omega) ha hb
      · have hp' : p x = false := by simpa using hp
        simp only [List.filter_cons, hp', hq'] at ha hb
        simp at ha hb
        exact ih k j a b hkj ha hb

/-- Without stops, `due` is the `(days-1)`-th working day after the start. -/
theorem due_nil (cal : Calendar) (s : Nat) (t : Task) (inc : Bool) :
    due cal s t [] inc = (available cal s [] inc)[t.days - 1]? := by
  simp [due]

/-- GPR-053 (一) / MOF94-011: of the two 应知 nodes for a document challenge (receipt of the
file, end of the notice period), the later one never gives an earlier last day; neither
does any later start for any task (GPL-052 7 days, MOF94-017 15 days). -/
theorem due_later_start (cal : Calendar) (s s' : Nat) (t : Task) (inc : Bool) (a b : Nat)
    (le : s ≤ s') (ha : due cal s t [] inc = some a) (hb : due cal s' t [] inc = some b) :
    a ≤ b := by
  rw [due_nil] at ha hb
  simp only [available] at ha hb
  refine filter_idx_mono _ List.pairwise_lt_range _ _ ?_ _ _ a b (Nat.le_refl _) ha hb
  intro d h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨⟨by omega, h.1.2⟩, h.2⟩

/-- GPR-058 / MOF94-027: excluded intervals (testing, inspection, appraisal, expert review,
supplement) never bring the decision deadline forward. -/
theorem stops_never_shorten (cal : Calendar) (s : Nat) (sp : List Interval) (inc : Bool)
    (a b : Nat) (ha : due cal s .decision [] inc = some a)
    (hb : due cal s .decision sp inc = some b) : a ≤ b := by
  simp only [due, ite_true] at ha hb
  split at hb
  · contradiction
  simp at ha
  simp only [available] at ha hb
  refine filter_idx_mono _ List.pairwise_lt_range _ _ ?_ _ _ a b (Nat.le_refl _) ha hb
  intro d h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  simp [h.1.1, h.1.2]

/-- From one start and with no stops, a task with fewer days ends strictly earlier. -/
theorem shorter_task_first (cal : Calendar) (s : Nat) (t u : Task) (inc : Bool) (a b : Nat)
    (lt : t.days < u.days) (ha : due cal s t [] inc = some a)
    (hb : due cal s u [] inc = some b) : a < b := by
  rw [due_nil] at ha hb
  have pw : (available cal s [] inc).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  obtain ⟨i, ea⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨j, eb⟩ := List.getElem?_eq_some_iff.mp hb
  have pos : 0 < t.days := by cases t <;> simp [Task.days]
  have := List.pairwise_iff_getElem.mp pw (t.days - 1) (u.days - 1) i j (by omega)
  rw [ea, eb] at this
  exact this

/-! ## GPR-052: inquiry answer and the mandate of an agency -/

/-- GPR-052 sent. 1 against GPL-053 / MOF94-013: the 3-working-day inquiry answer always
falls before the 7-working-day challenge answer counted from the same receipt. -/
theorem inquiry_before_reply (cal : Calendar) (r a b : Nat)
    (ha : due cal r .inquiry = some a) (hb : due cal r .reply = some b) : a < b :=
  shorter_task_first cal r .inquiry .reply false a b (by decide) ha hb

/-- GPR-052 sent. 3: who must help answer what. Experts owe cooperation to the purchaser
or agency in answering inquiries and challenges; complaint handling by the finance
department is not named (expert review there is a commissioned step under MOF94-027). -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Proceeding where
  | inquiry | challenge | complaint
  deriving DecidableEq, Repr

@[legal_model] def expertCooperates : Proceeding → Bool
  | .inquiry | .challenge => true
  | .complaint => false

/-- Expert help with a challenge answer never stops the 7-working-day reply clock, while
expert review in complaint handling does stop the decision clock (MOF94-027). -/
theorem expert_help_no_pause (cal : Calendar) (s : Nat) (sp : List Interval) (inc : Bool) :
    expertCooperates .challenge = true ∧ expertCooperates .complaint = false ∧
    due cal s .reply sp inc = due cal s .reply [] inc :=
  ⟨rfl, rfl, decision_only cal s .reply sp inc (by decide)⟩

/-- MOF94-005 / GPR-052 sent. 2: exact characterisation of the answering party. -/
theorem responder_iff (toAgent delegated inScope : Bool) :
    (responder toAgent delegated inScope = .buyer ↔ toAgent = false) ∧
    (responder toAgent delegated inScope = .delegatedAgent ↔
      toAgent = true ∧ delegated = true ∧ inScope = true) ∧
    (responder toAgent delegated inScope = .referToBuyer ↔
      toAgent = true ∧ (delegated = false ∨ inScope = false)) := by
  cases toAgent <;> cases delegated <;> cases inScope <;> simp [responder]

/-! ## GPR-053: the 应知 node per subject -/

/-- GPR-053 (一)–(三): documents start from receipt of the file or end of its notice period,
the process from the end of a stage, the result from the end of the result notice. -/
theorem event_node_iff (e : Event) :
    (e.subject = .documents ↔ (∃ d, e = .fileReceived d) ∨ ∃ d, e = .fileNoticeEnd d) ∧
    (e.subject = .procedure ↔ ∃ d, e = .stageEnd d) ∧
    (e.subject = .result ↔ ∃ d, e = .resultNoticeEnd d) := by
  cases e <;> simp [Event.subject]

/-! ## GPR-054: holding the contract -/

/-- GPR-054: a possible effect on the award → the purchaser defers signing; once signed,
it suspends performance ("已经签订合同的，应当中止履行合同"). A partly performed contract is
signed, so its performance is suspended too. A fully performed one has nothing left. -/
@[legal_model] def hold54 (possible : Bool) : Phase → Hold
  | .beforeAward | .named => if possible then .deferSignature else .none
  | .signed | .partialPerformance => if possible then .stopPerformance else .none
  | .performed => .none

theorem hold54_signed_iff (possible : Bool) (p : Phase) :
    hold54 possible p = .stopPerformance ↔
      possible = true ∧ (p = .signed ∨ p = .partialPerformance) := by
  cases possible <;> cases p <;> simp [hold54]

/-- 旧版已修正，现与 `hold54` 一致: `Contest.hold` used to send a partly performed contract
to `.reviewRemainder`; it now suspends performance, as GPR-054 requires. -/
theorem hold_partial_differs :
    hold true .partialPerformance = hold54 true .partialPerformance ∧
    hold true .partialPerformance = .stopPerformance := ⟨rfl, rfl⟩

/-- 旧版已修正，现与 `hold54` 在全部输入上一致。 -/
theorem hold54_agrees (b : Bool) (p : Phase) : hold54 b p = hold b p := by
  cases b <;> cases p <;> simp [hold54, hold]

/-- 本项目定义的计算结果，不证明原文有空档（review3 r5 #8）：GPR-054 的暂停签约、中止履行
随"询问或者质疑事项"的处理而结束（它以该事项"可能影响中标、成交结果"为前提），所以不需要
天数；MOF94-028 的30日上限只管财政部门在投诉处理中书面通知的暂停。本定理只并列两者：
`hold54` 没有日期参数，`suspended` 在第31日（无节假日）结束。 -/
theorem hold_without_end (r : Nat) (hs : List Bool) :
    hold54 true .named = .deferSignature ∧
    suspended ⟨r, 30, none, false :: hs⟩ (r + 31) = some false := by
  simp [hold54, suspended, Pause.nominalEnd, Pause.lastDay, Tender.roll]

/-! ## GPR-055 against MOF94-020: scope of complaint issues -/

/-- GPR-055 sent. 2 literally: every complaint issue was a challenged issue. -/
@[legal_model] def scope55 (prior issues : List Nat) : Bool := withinScope prior [] issues

theorem scope55_within20 (prior derived issues : List Nat) (h : scope55 prior issues = true) :
    withinScope prior derived issues = true := by
  simp only [scope55, scope_iff] at *
  intro i m
  exact .inl ((h i m).elim id (fun x => by simp at x))

/-- 冲突: an issue based only on the challenge answer passes MOF94-020 but not the literal
GPR-055 ("不得超出已质疑事项的范围", no exception). -/
theorem reg55_vs_order20 :
    withinScope [1] [2] [2] = true ∧ scope55 [1] [2] = false := by decide

/-! ## GPR-056 / MOF94-023: written review by default -/

theorem written_default (n : Bool) (r : List Control) : method n false false r = .written := by
  cases n <;> simp [method]

/-- Investigation or a hearing without a finding of necessity is never carried out as such. -/
theorem investigation_needs_necessity (g h : Bool) (r : List Control) (any : (g || h) = true) :
    method false g h r = .verifyNeed := by
  simp [method, any]

/-! ## GPR-057 / MOF94-029 / MOF94-030 / MOF94-025: rejection, termination, burden -/

/-- GPR-057 sent. 1 / GPR-073: the three listed grounds, without the MOF94-029(四) /
MOF94-037(三) presumption for doubtful sources. -/
@[legal_model] def reject57 (m : Misconduct) : Bool := m.invented || m.falseMaterial || m.illegalSource

theorem reject57_malicious (m : Misconduct) (h : reject57 m = true) : malicious m = true := by
  simp only [reject57, malicious, Bool.or_eq_true] at *
  rcases h with (h | h) | h <;> simp [h]

/-- 冲突: MOF94-029(四) and MOF94-037 para. 2 (三) treat a doubtful, unproven source as an
illegal one; GPR-057 and GPR-073 do not. The order alone then grounds rejection and a
1–3 year exclusion. -/
theorem presumption_only_order94 :
    reject57 { seriousDoubt := true } = false ∧ malicious { seriousDoubt := true } = true ∧
    (complaintDiscipline 0 0 [] { seriousDoubt := true }).2 = some exclusionYears := by
  decide

/-- 不良记录、禁入是否用94号令的"视为非法取得"推定：`reg73` 不用（只认证实的三种情形），`order94` 用。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive ExclusionReading where
  | reg73 | order94
  deriving DecidableEq, Repr

-- 建议口径（律师清单第75条，待律师确认）：驳回投诉仍按94号令第29条（四）的推定（受理程序归94号令），但列入不良记录并禁入1–3年只认条例第73条写明的捏造、虚假、非法取得三种已证实情形，不用推定（处罚从严，规章不扩张条例的处罚情形）；另一读法：`reading := .order94`（即 `complaintDiscipline`）
/-- 带默认口径的投诉人惩戒：（列入不良行为记录名单，禁入年限）。 -/
@[legal_model] def complaintDisciplineD (start today : Nat) (records : List History) (m : Misconduct)
    (reading : ExclusionReading := .reg73) : Bool × Option Band :=
  match reading with
  | .reg73 => (decide (3 ≤ unsupportedCount start today records) || reject57 m,
      if reject57 m then some exclusionYears else none)
  | .order94 => complaintDiscipline start today records m

/-- MOF94-029: without a written withdrawal, any one ground leads to rejection. -/
theorem reject_iff (e : Evidence) (s : Subject) (p : Phase) (i : Impact) (a : Alternatives)
    (l : Bool) (nw : e.withdrawalWritten = false) :
    dispose e s p i a l = .reject ↔ rejectGround e = true := by
  unfold dispose
  simp only [nw]
  split <;> simp_all
  split <;> simp

/-- GPR-057 sent. 2 / MOF94-030: termination needs a written withdrawal and no concurrent
mandatory rejection ground; an oral withdrawal never terminates. -/
theorem terminate_iff (e : Evidence) (s : Subject) (p : Phase) (i : Impact) (a : Alternatives)
    (l : Bool) :
    dispose e s p i a l = .terminate ↔ e.withdrawalWritten = true ∧ rejectGround e = false := by
  unfold dispose
  split
  · split <;> simp_all
  · split <;> simp_all
    split <;> simp

/-- MOF94-025: an issue on which the complainant bears the burden and supplied nothing is
never upheld. -/
theorem unproven_not_upheld (e : Evidence) (s : Subject) (p : Phase) (i : Impact)
    (a : Alternatives) (l : Bool) (out : Outcome) (b : e.complainantBurden = true)
    (n : e.supplied = false) : dispose e s p i a l ≠ .upheld out := by
  intro h
  have := upheld_gate e s p i a l out h
  unfold dispose at h
  simp [this.1, rejectGround, b, n] at h

/-! ## Levels named by "省级以上" / "县级以上" (MOF94-042 para. 2: 以上 includes the level) -/

@[legal_model] def provincialOrAbove : GovLevel → Bool
  | .province | .central => true
  | _ => false

/-- GPR-058 / MOF94-034 media, MOF94-007 para. 2 media, GPR-062 expert roster, GPR-060 (六)
extra assessment items: a province counts ("以上" 含本数), a city or county does not. -/
theorem provincial_iff (l : GovLevel) :
    provincialOrAbove l = true ↔ l = .province ∨ l = .central := by
  cases l <;> simp [provincialOrAbove]

/-! ## GPR-060 with GPL-066: assessment items -/

/-- GPL-066: price, savings, service quality, reputation, unlawful acts. -/
@[legal_model] def items66 : List Control := [.price, .savings, .quality, .reputation, .misconduct]

/-- GPR-060 (一)–(六): policy, drafting, method and procedure, inquiry/challenge answers,
internal control, provincial extras. -/
@[legal_model] def items60 : List Control :=
  [.policy, .drafting, .method, .procedure, .answers, .internal, .provincialExtras]

theorem assessment_union (c : Control) :
    c ∈ required .centreAssessment ↔ c ∈ items66 ∨ c ∈ items60 ∨ c = .periodicReports := by
  cases c <;> simp [required, items66, items60]

theorem items_disjoint (c : Control) (h : c ∈ items66) : c ∉ items60 := by
  cases c <;> simp_all [items66, items60]

/-! ## GPR-061: report only after refusal -/

theorem report_needs_refusal (b o r : Bool)
    (h : escalate b o r = .notifyFinance ∨ escalate b o r = .notifyPurchaserFinance) :
    o = true ∧ r = true := by
  cases b <;> cases o <;> cases r <;> simp_all [escalate]

/-- The agency reports to the purchaser's finance department, never its own. -/
theorem destination_by_observer (o r : Bool) (h : escalate false o r ≠ .none)
    (hr : r = true) : escalate false o r = .notifyPurchaserFinance := by
  cases o <;> simp_all [escalate]

/-! ## GPR-063: whose misconduct is recorded -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Party63 where
  | supplier | agency | expert | purchaser
  deriving DecidableEq, Repr

/-- GPR-063: suppliers, agencies and experts are supervised and their bad conduct is entered
into the unified credit platform. Purchasers are not named. -/
@[legal_model] def creditRecorded : Party63 → Bool
  | .purchaser => false
  | _ => true

theorem credit_iff (p : Party63) : creditRecorded p = true ↔ p ≠ .purchaser := by
  cases p <;> simp [creditRecorded]

/-! ## GPR-067 / GPR-069: purchaser and centre lists -/

@[legal_model] def reg67Items : List Conduct :=
  [.noPlan, .evadedOpen, .outsideList, .contractMismatch, .changedContract,
   .noContractAnnouncement, .noFiling]

/-- GPR-067: items (一)–(四), (六)–(八) always reach the purchaser with correction, warning,
discipline and 通报; never an agency; never a fine. -/
theorem reg67_items_effect (c : Conduct) (h : c ∈ reg67Items) (g : Nat) (s k : Bool) :
    officeEffect .buyer c g s k = some ⟨true, true, true, false, .none, false⟩ ∧
    officeEffect .agent c g s k = none ∧ officeEffect .center c g s k = none := by
  simp only [reg67Items, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h <;> subst h <;> simp [officeEffect, source]

/-- GPR-067 (五): an addition of exactly 10% of the original amount is not "超过10%". -/
theorem addition_exact_ten (n : Nat) : source (.excessAddition (10 * n) n) = .noTrigger := by
  simp [source]

@[legal_model] def reg69Items : List Conduct := [.noSeparation, .delegatedCentral, .forProfit]

/-- GPR-069: only a centralised procurement agency; confiscation iff there is unlawful gain. -/
theorem reg69_effect (c : Conduct) (h : c ∈ reg69Items) (r : Office) (g : Nat) (s k : Bool) :
    ((officeEffect r c g s k).isSome = true ↔ r = .center) ∧
    ((officeEffect .center c g s k).map OfficeEffect.confiscate = some true ↔ 0 < g) := by
  simp only [reg69Items, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h <;> subst h <;> cases r <;> simp [officeEffect, source]

/-! ## GPR-071 against MOF94-031/032: phases and thresholds -/

/-- 空档: neither GPR-071 (三)/(四) nor MOF94-031/032 (三)/(四) ("已签订但尚未履行" /
"已经履行") covers a partly performed contract; the model leaves it to assessment. -/
theorem partial_performance_gap (s : Subject) (hs : s ≠ .cancellation) (i : Impact)
    (hi : i ≠ .none) (a : Alternatives) (l : Bool) (v : Irregularity) (hv : v.triggered = true) :
    resolve s .partialPerformance i a l = .assessRemainder ∧
    supervise v .partialPerformance a l = some .assessRemainder := by
  simp [resolve, hs, hi, outcome, supervise, hv]

/-- 部分履行合同的读法：`split` 未履行部分按"已签订尚未履行"、已履行部分按"已经履行"，
`assess` 保留原来的待评估。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive PartialReading where
  | split | assess
  deriving DecidableEq, Repr

-- 建议口径（律师清单第69条，待律师确认）：部分履行的合同拆开处理——未履行部分撤销并另定或重来（条例第71条（三）文义：该部分"已签订但尚未履行"，与条例第54条把部分履行当已签订一致），已履行部分有损失的赔偿（第71条（四））；另一读法：`reading := .assess`
/-- 部分履行合同的处理结果（未履行部分，已履行部分）。 -/
@[legal_model] def outcomePartialD (alternate loss : Bool) (reading : PartialReading := .split) :
    List Outcome :=
  match reading with
  | .split => [outcome .signed alternate loss, outcome .performed alternate loss]
  | .assess => [outcome .partialPerformance alternate loss]

/-- GPR-071 (二): another winner is named whenever a qualified candidate remains, with no
count of qualified suppliers (MOF94-032 requires "符合法定数量"). -/
theorem reg71_no_threshold (v : Irregularity) (hv : v.triggered = true) (a : Alternatives)
    (n : a.pool ≠ []) (l : Bool) :
    supervise v .named a l = some .invalidateReplace := by
  have : a.pool.isEmpty = false := by cases h : a.pool <;> simp_all
  simp [supervise, hv, outcome, this]

/-- 87号令违法行为、中标依法被认定无效时：`reg71` 补用条例第71条第2款，`order87Only` 只看87号令第79条。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive InvalidRoute where
  | reg71 | order87Only
  deriving DecidableEq, Repr

/-- 另行确定中标人是否要求合格供应商达法定数量：`lawfulNumber` 要求，`noThreshold` 按条例第71条字面。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive CountReading where
  | lawfulNumber | noThreshold
  deriving DecidableEq, Repr

-- 建议口径（律师清单第73条，待律师确认）：87号令违法行为致中标依法被认定无效的，补用条例第71条第2款按第1款处理（87号令执行法和条例，上位的条例不因规章未写而不适用）；另一读法：`inv := .order87Only`
-- 建议口径（律师清单第76条，待律师确认）：另行确定中标人须合格供应商达法定数量（法第36条（一）合格供应商不足三家应予废标，94号令第32条同）；另一读法：`count := .noThreshold`
/-- 带默认口径的条例第71条监督处理。两个开关都取另一读法时与 `supervise` 相同。 -/
@[legal_model] def superviseD (v : Irregularity) (p : Phase) (a : Alternatives) (loss : Bool)
    (inv : InvalidRoute := .reg71) (count : CountReading := .lawfulNumber) : Option Outcome :=
  let filled := v.triggered ||
    (decide (inv = .reg71) && v.order87Art77or78 && v.invalidBySeparateRule)
  let alt := match count with
    | .lawfulNumber => a.replace
    | .noThreshold => !a.pool.isEmpty
  if filled then some (outcome p alt loss) else none

/-! ## GPR-072: the six supplier items -/

@[legal_model] def reg72Items : List SupplierAct :=
  [.bribePanel, .refuseContract false, .inconsistentContract, .transferContract, .counterfeit,
   .unilateralChange]

/-- GPR-072 para. 1 → GPL-077 para. 1: each item alone gives the 5‰–10‰ fine, listing and a
1–3 year exclusion; para. 2: only item (一) makes the award void. -/
theorem reg72_items_effect (x : SupplierAct) (h : x ∈ reg72Items) (g : Nat) (s k : Bool) :
    (supplier [x] {} g s k).fine = .fiveToTen ∧ (supplier [x] {} g s k).listed = true ∧
    (supplier [x] {} g s k).exclusion = some exclusionYears ∧
    ((supplier [x] {} g s k).invalid = true ↔ x = .bribePanel) := by
  simp only [reg72Items, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;> subst h <;>
    simp [supplier, attractsBand, directInvalid, failedNotice]

/-! ## GPR-073 / MOF94-037: years and the 12-month count -/

theorem exclusion_years_iff (y : Nat) : exclusionYears.permits y = true ↔ 1 ≤ y ∧ y ≤ 3 := by
  simp [exclusionYears, Band.permits] <;> grind

/-- MOF94-037 para. 1: "12个月内", dates as yyyymmdd. `inclStart`: whether the day exactly
twelve months back is inside (MOF94-042 says the starting day is not counted, but which end
of a backward window is its start is not written). -/
@[legal_model] def windowStart (todayYMD : Nat) (inclStart : Bool) : Nat :=
  if inclStart then todayYMD - 10000 else todayYMD - 10000 + 1

@[legal_model] def listed37 (todayYMD : Nat) (inclStart : Bool) (records : List History) : Bool :=
  decide (3 ≤ unsupportedCount (windowStart todayYMD inclStart) todayYMD records)

/-- A complaint more than twelve months back never counts, under either convention. -/
theorem old_record_ignored (t : Nat) (b : Bool) (r : History) (rs : List History)
    (old : r.day + 10000 < t) :
    unsupportedCount (windowStart t b) t (r :: rs) = unsupportedCount (windowStart t b) t rs := by
  have : ¬ windowStart t b ≤ r.day := by unfold windowStart; split <;> omega
  simp [unsupportedCount, this]

/-- "三次以上" includes three (MOF94-042 para. 2); two is not enough; the conventions differ
only on the day exactly twelve months back. -/
theorem listed37_examples :
    listed37 20251231 true [⟨1, 20250101, true⟩, ⟨2, 20250601, true⟩, ⟨3, 20251201, true⟩] = true ∧
    listed37 20251231 true [⟨1, 20250101, true⟩, ⟨2, 20250601, true⟩, ⟨2, 20251201, true⟩] = false ∧
    listed37 20251231 true [⟨1, 20241231, true⟩, ⟨2, 20250601, true⟩, ⟨3, 20251201, true⟩] = true ∧
    listed37 20251231 false [⟨1, 20241231, true⟩, ⟨2, 20250601, true⟩, ⟨3, 20251201, true⟩] = false := by
  decide

/-! ## GPR-075: warning, confiscation and civil liability of experts -/

@[legal_model] structure ExpertExtra where
  warn : Bool
  confiscate : Bool
  civil : Bool
  deriving DecidableEq, Repr

/-- GPR-075: the warning is attached to the first sentence (departure from independent review
or disclosure) only; conflict of interest and benefits carry fines and prohibition without a
warning. Para. 4: confiscation when there is unlawful gain, civil liability when a loss was
caused, for any of the listed breaches. -/
@[legal_model] def expertExtra (x : ExpertFacts) (gain : Nat) (loss : Bool) : ExpertExtra :=
  let departure := x.departedFromIndependentReview || x.disclosure
  let improper := (expert x).invalidOpinion
  ⟨departure, improper && decide (0 < gain), improper && loss⟩

theorem warn_needs_departure (x : ExpertFacts) (g : Nat) (l : Bool) :
    (expertExtra x g l).warn = true ↔
      x.departedFromIndependentReview = true ∨ x.disclosure = true := by
  simp [expertExtra]

theorem conflict_no_warning (g : Nat) (l : Bool) :
    (expertExtra { conflict := true } g l).warn = false ∧
    (expert { conflict := true }).upperBand = true := by
  simp [expertExtra, expert]

/-- Every consequence of para. 4 needs a listed breach (an invalid opinion). -/
theorem extra_needs_breach (x : ExpertFacts) (g : Nat) (l : Bool)
    (h : (expertExtra x g l).confiscate = true ∨ (expertExtra x g l).civil = true) :
    (expert x).invalidOpinion = true := by
  simp only [expertExtra, Bool.and_eq_true] at h
  rcases h with h | h <;> exact h.1

/-! ## MOF94-002: the order applies only inside GPL-002 -/

/-- MOF94-002 with GPL-002 (`Route.Scope.covered`): challenge / complaint steps of a
government procurement, on or after 2018-03-01. -/
@[legal_model] def order94Applies (s : Step94) (dateYMD : Nat) (sc : RuleGauge.Route.Scope) : Bool :=
  under94 s dateYMD && sc.covered

theorem order94Applies_iff (s : Step94) (d : Nat) (sc : RuleGauge.Route.Scope) :
    order94Applies s d sc = true ↔ s ≠ .inquiry ∧ 20180301 ≤ d ∧ sc.covered = true := by
  simp [order94Applies, under94, order94InForce, and_assoc]

/-! ## MOF94-006: the highest budget level -/

@[legal_auxiliary "列表、计数或整数比较的推导，命题本身不作个案判断。"]
theorem foldl_max_ge (l : List (Nat × Nat)) (init : Nat) :
    init ≤ l.foldl (fun n x => max n x.1) init ∧
    ∀ x ∈ l, x.1 ≤ l.foldl (fun n x => max n x.1) init := by
  induction l generalizing init with
  | nil => simp
  | cons y t ih =>
    obtain ⟨a, b⟩ := ih (max init y.1)
    refine ⟨by simp only [List.foldl_cons]; omega, ?_⟩
    intro x m
    simp only [List.mem_cons] at m
    rcases m with rfl | m
    · simp only [List.foldl_cons]; omega
    · exact b x m

@[legal_auxiliary "列表、计数或整数比较的推导，命题本身不作个案判断。"]
theorem foldl_max_le (l : List (Nat × Nat)) (init m : Nat) (hi : init ≤ m)
    (hl : ∀ x ∈ l, x.1 ≤ m) : l.foldl (fun n x => max n x.1) init ≤ m := by
  induction l generalizing init with
  | nil => simpa
  | cons y t ih =>
    simp only [List.foldl_cons]
    exact ih _ (by have := hl y (by simp); omega) (fun x m' => hl x (by simp [m']))

/-- MOF94-006 para. 2 sent. 2: with purchasers of different levels, a single office at the
strictly highest level handles the complaint. -/
theorem authority_unique_top (first : Nat × Nat) (rest : List (Nat × Nat))
    (top : ∀ x ∈ rest, x.1 < first.1) :
    authority (.jointDifferent first rest) = some first.2 := by
  have hmax : (first :: rest).foldl (fun n x => max n x.1) 0 = first.1 := by
    apply Nat.le_antisymm
    · exact foldl_max_le _ _ _ (Nat.zero_le _) (by
        intro x m; simp only [List.mem_cons] at m
        rcases m with rfl | m
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (top x m))
    · exact (foldl_max_ge _ 0).2 first (by simp)
  have hf : rest.filter (fun x => x.1 == first.1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x m
    have := top x m
    simp; omega
  simp only [authority, hmax, List.filter_cons, beq_self_eq_true, ite_true, hf, List.map_cons,
    List.map_nil]
  simp [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]

/-- MOF94-006 第2款第2句只说"由预算级次最高的财政部门负责"；最高级次有两个以上财政部门时
条文没有规则（第2款前半句只管同级）。本项目的 `authority` 对此返回 `none`（待定）。下式对
任意两个不同的同级部门成立；它只证明本项目定义在并列时不下结论，空档本身来自上面这句条文。 -/
theorem authority_top_tie (l a b : Nat) (ne : a ≠ b) :
    authority (.jointDifferent (l, a) [(l, b)]) = none := by
  have hb : (b == a) = false := by simp [Ne.symm ne]
  simp [authority, List.eraseDups_cons, List.filter, hb]

/-- 最高级次并列时的读法：`sameLevelRule` 在并列的最高级财政部门间套用第6条第2款前半句，
`undecided` 保留原来的待定。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive TieReading where
  | sameLevelRule | undecided
  deriving DecidableEq, Repr

-- 建议口径（律师清单第78条，待律师确认）：最高预算级次有两个以上财政部门时，在它们之间按94号令第6条第2款"事先约定的，否则最先收到投诉的"确定（同级规则是条文对同级并列的现成答案；对救济从宽，不让投诉无人受理）；另一读法：`reading := .undecided`
/-- 带默认口径的受理部门。`agreed`：采购文件约定的部门；`firstTop`：并列最高级中最先收到投诉的部门
（两者由调用方在并列的最高级部门中取）。未并列时同 `authority`。 -/
@[legal_model] def authorityD (r : Region) (agreed : Option Nat) (firstTop : Nat)
    (reading : TieReading := .sameLevelRule) : Option Nat :=
  match authority r, reading with
  | some o, _ => some o
  | none, .sameLevelRule => some (agreed.getD firstTop)
  | none, .undecided => none

/-! ## MOF94-007 / MOF94-019: channels -/

theorem complaint_channel_media :
    Control.properMedia ∈ required .complaintChannel ∧
    Control.properMedia ∉ required .objectionChannel := by decide

/-- MOF94-019 para. 1 with MOF94-007 para. 2: a complaint not filed through the published
channel is never accepted. -/
theorem improper_channel_not_accepted (z : Complaint) (c : Cure)
    (h : z.properChannel = false) : examine z c ≠ .accept := by
  intro e
  have := (accepted_paper e).2.1
  simp [Complaint.conditions, h] at this

/-! ## MOF94-008 / MOF94-012 / MOF94-018: who signs -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Signer where
  | self | legalRep | principal | authorisedRep | other
  deriving DecidableEq, Repr

/-- MOF94-008 para. 1: the power of attorney of a natural person is signed by that person;
of an entity, by its legal representative or principal (签字或者盖章) plus the official seal.
An authorised representative is not listed. -/
@[legal_model] def poaSigned (natural : Bool) (s : Signer) (stamp : Bool) : Bool :=
  if natural then decide (s = .self)
  else decide (s = .legalRep ∨ s = .principal) && stamp

/-- MOF94-012 para. 2 / MOF94-018 para. 2: letters may also be signed by an authorised
representative of an entity, again with the official seal. -/
@[legal_model] def letterSigned (natural : Bool) (s : Signer) (stamp : Bool) : Bool :=
  if natural then decide (s = .self)
  else decide (s = .legalRep ∨ s = .principal ∨ s = .authorisedRep) && stamp

theorem poa_stricter (n : Bool) (s : Signer) (c : Bool) (h : poaSigned n s c = true) :
    letterSigned n s c = true := by
  cases n <;> cases s <;> simp_all [poaSigned, letterSigned]

theorem rep_signs_letter_not_poa :
    letterSigned false .authorisedRep true = true ∧ poaSigned false .authorisedRep true = false := by
  decide

theorem entity_needs_seal (s : Signer) :
    letterSigned false s false = false ∧ poaSigned false s false = false := by
  simp [letterSigned, poaSigned]

/-! ## MOF94-013 / MOF94-015: dates in the answer -/

/-- MOF94-015 (二)(六) with MOF94-013: the answer states the actual receipt day and is dated
within 7 working days of receipt. `none`: calendar too short. -/
@[legal_model] def replyDated (cal : Calendar) (received statedReceipt replied : Nat) : Option Bool :=
  (due cal received .reply).map fun d =>
    decide (statedReceipt = received ∧ received ≤ replied ∧ replied ≤ d)

theorem reply_late_undated (cal : Calendar) (r s x d : Nat) (h : due cal r .reply = some d)
    (late : d < x) : replyDated cal r s x = some false := by
  have : ¬ x ≤ d := by omega
  simp [replyDated, h, this]

theorem reply_misdated (cal : Calendar) (r s x d : Nat) (h : due cal r .reply = some d)
    (ne : s ≠ r) : replyDated cal r s x = some false := by
  simp [replyDated, h, ne]

/-! ## MOF94-016: a new winner is always reported -/

/-- MOF94-016 (二) with para. 2: when the answer names another winner, a qualified candidate
other than the original exists, and choosing any such candidate triggers the written report
to the finance department. -/
theorem named_another_reports (s : Subject) (i : Impact) (c : Bool) (a : Alternatives)
    (h : answer s true i c a = .nameAnother) :
    a.pool ≠ [] ∧ ∀ n ∈ a.pool, ∀ x, changeReport (some a.original) (some n) x = true := by
  refine ⟨?_, fun n m x => ?_⟩
  · intro e
    have r : a.replace = false := by simp [Alternatives.replace, e]
    unfold answer at h
    repeat' split at h
    all_goals simp_all
  · have := ((pool_iff a n).mp m).2.1
    simp [changeReport, Ne.symm this]

theorem documents_never_name_another (i : Impact) (c : Bool) (a : Alternatives) (b : Bool) :
    answer .documents b i c a ≠ .nameAnother := by
  unfold answer; split <;> simp; split <;> simp

/-! ## MOF94-018: copies -/

theorem paper_copies (z : Complaint) (h : z.paper = true) :
    0 < z.respondents ∧ z.respondents + z.otherSuppliers ≤ z.copies := by
  simp [Complaint.paper] at h
  exact ⟨by omega, by omega⟩

/-! ## MOF94-021: order of the intake steps -/

/-- MOF94-021 (一)/(四): the 5-working-day review ends before the 8-working-day notice. -/
theorem review_before_forward (cal : Calendar) (r a b : Nat)
    (ha : due cal r .inspect = some a) (hb : due cal r .forward = some b) : a < b :=
  shorter_task_first cal r .inspect .forward false a b (by decide) ha hb

/-- MOF94-021 (四) "自收到投诉书之日起即为受理": the 30-working-day decision clock runs from
receipt, whenever review was completed. -/
theorem decision_from_receipt (cal : Calendar) (r rc rc' : Nat) (n : Option Nat)
    (sp : List Interval) :
    (notices cal r rc n sp).decideBy = (notices cal r rc' n sp).decideBy ∧
    (notices cal r rc n sp).decideBy = due cal r .decision sp := ⟨rfl, rfl⟩

/-! ## MOF94-022 / MOF94-025: late explanation -/

/-- MOF94-022: the respondent's explanation is due within 5 working days of receiving the
notice and copy. `some true`: submitted late (MOF94-025: not "按照通知书要求"). -/
@[legal_model] def defenceLate (cal : Calendar) (notified submitted : Nat) : Option Bool :=
  (due cal notified .defence).map fun d => decide (d < submitted)

theorem defence_last_day (cal : Calendar) (n d : Nat) (h : due cal n .defence = some d) :
    defenceLate cal n d = some false := by simp [defenceLate, h]

theorem defence_after (cal : Calendar) (n d x : Nat) (h : due cal n .defence = some d)
    (late : d < x) : defenceLate cal n x = some true := by simp [defenceLate, h, late]

/-! ## MOF94-028: an order beyond 30 days is capped -/

/-- MOF94-028: whatever the notice says, the pause ends after day `min days 30` counted from
the day after receipt (ordinary last day). -/
theorem pause_ends_after_cap (r n : Nat) (hs : List Bool) :
    suspended ⟨r, n, none, false :: hs⟩ (r + min n 30 + 1) = some false := by
  have : ¬ (r + min n 30 + 1 ≤ r + min n 30) := by omega
  simp [suspended, Pause.nominalEnd, Pause.lastDay, Tender.roll, this]

theorem excess_notice_capped (r n : Nat) (hn : 30 ≤ n) (hs : List Bool) :
    suspended ⟨r, n, none, false :: hs⟩ (r + 31) = some false := by
  have := pause_ends_after_cap r n hs
  rwa [Nat.min_eq_right hn] at this

/-! ## MOF94-041: costs not allocated by the text -/

/-- 本项目定义的计算结果（`cost` 在这两种输入上返回 `unresolved`），不单独证明原文有空档。
空档的依据是 MOF94-041 的文字：第1款只就"供应商申请"的检测写了谁垫付，第2款只按过错转移
费用；财政部门自行委托的检测谁垫付、双方都无过错时谁承担，条文没写（律师清单第79条）。 -/
theorem cost_gaps (c r : Bool) (q : Bool) :
    cost true false false c r = .unresolved ∧ cost true q true false false = .unresolved := by
  cases q <;> simp [cost]

/-- 第41条未分配的费用：`noShift` 不向投诉人、被投诉人另加负担，`unresolved` 保留原来的待定。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive CostReading where
  | noShift | unresolved
  deriving DecidableEq, Repr

-- 建议口径（律师清单第79条，待律师确认）：财政部门自行委托的检测不向双方收费（94号令第41条第1款"不得向投诉人和被投诉人收取任何费用"，垫付例外只针对提出申请的供应商）；双方都无过错时不转移，谁垫付谁承担（第2款只按过错转移费用，无过错无转移依据）；另一读法：`reading := .unresolved`
/-- 带默认口径的检测费用承担。 -/
@[legal_model] def costD (thirdParty requestedBySupplier allocated claimantFault respondentFault : Bool)
    (reading : CostReading := .noShift) : CostBearer :=
  match cost thirdParty requestedBySupplier allocated claimantFault respondentFault, reading with
  | .unresolved, .noShift => if requestedBySupplier then .supplierAdvance else .noCharge
  | c, _ => c

end RuleGauge.Deepen.ContestRules

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Deepen.ContestRules

@[legal_model] def ruleGPR052 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 52, "条文"⟩,
      "采购人或者采购代理机构应当在3个工作日内对供应商依法提出的询问作出答复。供应商提出的询问或者质疑超出采购人对采购代理机构委托授权范围的，采购代理机构应当告知供应商向采购人提出。政府采购评审专家应当配合采购人或者采购代理机构答复供应商的询问和质疑。"⟩
    methods := [.literal, .systematic]
    conclusion := "超授权转向与询问答复主体"
    scopeNote := "仅剩判断：询问是否“依法提出”、询问或质疑是否超出委托授权范围；专家配合义务只及询问和质疑答复且不停答复期（expert_help_no_pause），3个工作日询问答复先于7个工作日质疑答复（inquiry_before_reply）" }
  @RuleGauge.Deepen.ContestRules.expertCooperates

@[legal_model] def ruleGPR054 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 54, "条文"⟩,
      "询问或者质疑事项可能影响中标、成交结果的，采购人应当暂停签订合同，已经签订合同的，应当中止履行合同。"⟩
    methods := [.literal, .systematic]
    conclusion := "可能影响时暂停签约或中止履行"
    scopeNote := "仅剩判断：询问或质疑事项是否“可能影响”中标、成交结果；采购人依本条暂停随询问、质疑事项的处理而结束，原文不需天数，不构成空档；hold_without_end 只并列它与94号令第28条30日上限" }
  @RuleGauge.Deepen.ContestRules.hold54

@[legal_model] def ruleGPR055 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 55, "条文"⟩,
      "供应商质疑、投诉应当有明确的请求和必要的证明材料。供应商投诉的事项不得超出已质疑事项的范围。"⟩
    methods := [.literal, .systematic]
    conclusion := "请求证据和议题范围"
    scopeNote := "仅剩判断：请求是否“明确”、证明材料是否“必要”；冲突：94号令第20条允许基于答复内容的新投诉事项，超出本条“不得超出已质疑事项的范围”（reg55_vs_order20）"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 20, "条文"⟩,
      "供应商投诉的事项不得超出已质疑事项的范围，但基于质疑答复内容提出的投诉事项除外。"⟩, .companionNorm, "答复内容衍生的新事项"⟩] }
  @RuleGauge.Deepen.ContestRules.scope55

@[legal_model] def ruleGPR057 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 57, "条文"⟩,
      "投诉人捏造事实、提供虚假材料或者以非法手段取得证明材料进行投诉的，财政部门应当予以驳回。财政部门受理投诉后，投诉人书面申请撤回投诉的，财政部门应当终止投诉处理程序。"⟩
    methods := [.literal, .systematic]
    conclusion := "恶意驳回与受理后书面撤回"
    scopeNote := "仅剩判断：是否捏造事实、提供虚假材料或以非法手段取得证明材料；撤回与驳回事由并存时不擅设先后（overlap_visible）；冲突：94号令第29条（四）来源存疑即视为非法取得的推定超出本条（presumption_only_order94）"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 73, "条文"⟩,
      "供应商捏造事实、提供虚假材料或者以非法手段取得证明材料进行投诉的，由财政部门列入不良行为记录名单，禁止其1至3年内参加政府采购活动。"⟩, .relatedProvision, "虚假恶意投诉列名及禁入"⟩] }
  @RuleGauge.Deepen.ContestRules.reject57

@[legal_model] def ruleMOF94037 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 37, "条文"⟩,
      "投诉人在全国范围12个月内三次以上投诉查无实据的，由财政部门列入不良行为记录名单。投诉人有下列行为之一的，属于虚假、恶意投诉，由财政部门列入不良行为记录名单，禁止其1至3年内参加政府采购活动：（一）捏造事实;（二）提供虚假材料;（三）以非法手段取得证明材料。证据来源的合法性存在明显疑问，投诉人无法证明其取得方式合法的，视为以非法手段取得证明材料。"⟩
    methods := [.literal, .systematic]
    conclusion := "全国十二个月去重计数和恶意禁入"
    scopeNote := "仅剩判断：每次投诉是否“查无实据”、是否捏造事实或提供虚假材料或非法取得、禁入年限取值；“12个月”回溯窗口首日是否计入原文未定，两种口径并列（windowStart）" }
  (
    @RuleGauge.Deepen.ContestRules.complaintDisciplineD,
    @RuleGauge.Deepen.ContestRules.windowStart,
    @RuleGauge.Deepen.ContestRules.listed37)

@[legal_model] def ruleGPR058 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 58, "条文"⟩,
      "财政部门处理投诉事项，需要检验、检测、鉴定、专家评审以及需要投诉人补正材料的，所需时间不计算在投诉处理期限内。财政部门对投诉事项作出的处理决定，应当在省级以上人民政府财政部门指定的媒体上公告。"⟩
    methods := [.literal, .systematic]
    conclusion := "五类法定扣除合并"
    scopeNote := "仅剩判断：是否“需要”检验、检测、鉴定、专家评审或补正；扣除时段发文日是否计入原文未定，两种口径并列（Interval.covers）；省级以上含省级（provincial_iff）"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 60, "条文"⟩,
      "除政府采购法第六十六条规定的考核事项外，财政部门对集中采购机构的考核事项还包括：（一）政府采购政策的执行情况；（二）采购文件编制水平；（三）采购方式和采购程序的执行情况；（四）询问、质疑答复情况；（五）内部监督管理制度建设及执行情况；（六）省级以上人民政府财政部门规定的其他事项。财政部门应当制定考核计划，定期对集中采购机构进行考核，考核结果有重要情况的，应当向本级人民政府报告。"⟩, .relatedProvision, "附加考核项"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 62, "条文"⟩,
      "省级以上人民政府财政部门应当对政府采购评审专家库实行动态管理，具体管理办法由国务院财政部门制定。采购人或者采购代理机构应当对评审专家在政府采购活动中的职责履行情况予以记录，并及时向财政部门报告。"⟩, .relatedProvision, "动态库及履职记录反馈"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 7, "条文"⟩,
      "采购人、采购代理机构应当在采购文件中载明接收质疑函的方式、联系部门、联系电话和通讯地址等信息。县级以上财政部门应当在省级以上财政部门指定的政府采购信息发布媒体公布受理投诉的方式、联系部门、联系电话和通讯地址等信息。"⟩, .companionNorm, "收件方式联系部门电话地址与媒体"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 34, "条文"⟩,
      "财政部门应当将投诉处理决定书送达投诉人和与投诉事项有关的当事人，并及时将投诉处理结果在省级以上财政部门指定的政府采购信息发布媒体上公告。投诉处理决定书的送达，参照《中华人民共和国民事诉讼法》关于送达的规定执行。"⟩, .companionNorm, "处理决定送达和结果公告"⟩] }
  @RuleGauge.Deepen.ContestRules.provincialOrAbove

@[legal_model] def ruleGPR060 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 60, "条文"⟩,
      "除政府采购法第六十六条规定的考核事项外，财政部门对集中采购机构的考核事项还包括：（一）政府采购政策的执行情况；（二）采购文件编制水平；（三）采购方式和采购程序的执行情况；（四）询问、质疑答复情况；（五）内部监督管理制度建设及执行情况；（六）省级以上人民政府财政部门规定的其他事项。财政部门应当制定考核计划，定期对集中采购机构进行考核，考核结果有重要情况的，应当向本级人民政府报告。"⟩
    methods := [.literal, .systematic]
    conclusion := "附加考核项"
    scopeNote := "仅剩判断：考核结果是否“有重要情况”、考核计划与“定期”的具体频次（原文未定）、（六）省级以上财政部门规定的其他事项（外部给定）" }
  (
    @RuleGauge.Deepen.ContestRules.items66,
    @RuleGauge.Deepen.ContestRules.items60)

@[legal_model] def ruleGPR063 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 63, "条文"⟩,
      "各级人民政府财政部门和其他有关部门应当加强对参加政府采购活动的供应商、采购代理机构、评审专家的监督管理，对其不良行为予以记录，并纳入统一的信用信息平台。"⟩
    methods := [.literal, .systematic]
    conclusion := "不良行为记录及信用平台"
    scopeNote := "仅剩判断：何为“不良行为”；记录对象限供应商、采购代理机构、评审专家，采购人不在列（credit_iff）" }
  @RuleGauge.Deepen.ContestRules.creditRecorded

@[legal_model] def ruleGPR067 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 67, "条文"⟩,
      "第六十七条采购人有下列情形之一的，由财政部门责令限期改正，给予警告，对直接负责的主管人员和其他直接责任人员依法给予处分，并予以通报：（一）未按照规定编制政府采购实施计划或者未按照规定将政府采购实施计划报本级人民政府财政部门备案；（二）将应当进行公开招标的项目化整为零或者以其他任何方式规避公开招标；（三）未按照规定在评标委员会、竞争性谈判小组或者询价小组推荐的中标或者成交候选人中确定中标或者成交供应商；（四）未按照采购文件确定的事项签订政府采购合同；（五）政府采购合同履行中追加与合同标的相同的货物、工程或者服务的采购金额超过原合同采购金额10%；（六）擅自变更、中止或者终止政府采购合同；（七）未按照规定公告政府采购合同；（八）未按照规定时间将政府采购合同副本报本级人民政府财政部门和有关部门备案。"⟩
    methods := [.literal, .systematic]
    conclusion := "列出第一至四项和第六至八项。第五项追加超额另由金额判断处理。"
    scopeNote := "仅剩判断：是否“未按照规定”编制或备案、是否以其他方式“规避”公开招标、变更中止终止是否“擅自”等事实定性；（五）追加恰为10%不触发（addition_exact_ten）" }
  @RuleGauge.Deepen.ContestRules.reg67Items

@[legal_model] def termsGPR067 : CnLaw.LegalModel.EnumerationMapping ruleGPR067 where
  entries := [
    ("编制政府采购实施计划", [.noPlan]),
    ("规避公开招标", [.evadedOpen]),
    ("未按照规定在评标委员会", [.outsideList]),
    ("未按照采购文件确定的事项", [.contractMismatch]),
    ("擅自变更", [.changedContract]),
    ("未按照规定公告", [.noContractAnnouncement]),
    ("政府采购合同副本", [.noFiling])]

@[legal_model] def ruleGPR069 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 69, "条文"⟩,
      "第六十九条集中采购机构有下列情形之一的，由财政部门责令限期改正，给予警告，有违法所得的，并处没收违法所得，对直接负责的主管人员和其他直接责任人员依法给予处分，并予以通报：（一）内部监督管理制度不健全，对依法应当分设、分离的岗位、人员未分设、分离；（二）将集中采购项目委托其他采购代理机构采购；（三）从事营利活动。"⟩
    methods := [.literal, .systematic]
    conclusion := "岗位未分离转委托营利及所得"
    scopeNote := "仅剩判断：内部监督管理制度是否健全、哪些岗位“依法应当分设、分离”、是否“从事营利活动”" }
  @RuleGauge.Deepen.ContestRules.reg69Items

@[legal_model] def termsGPR069 : CnLaw.LegalModel.EnumerationMapping ruleGPR069 where
  entries := [
    ("内部监督管理制度不健全", [.noSeparation]),
    ("委托其他采购代理机构", [.delegatedCentral]),
    ("从事营利活动", [.forProfit])]

@[legal_model] def ruleMOF94031 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 31, "条文"⟩,
      "投诉人对采购文件提起的投诉事项，财政部门经查证属实的，应当认定投诉事项成立。经认定成立的投诉事项不影响采购结果的，继续开展采购活动；影响或者可能影响采购结果的，财政部门按照下列情况处理：（一）未确定中标或者成交供应商的，责令重新开展采购活动。（二）已确定中标或者成交供应商但尚未签订政府采购合同的，认定中标或者成交结果无效，责令重新开展采购活动。（三）政府采购合同已经签订但尚未履行的，撤销合同，责令重新开展采购活动。（四）政府采购合同已经履行，给他人造成损失的，相关当事人可依法提起诉讼，由责任人承担赔偿责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "文件投诉查实分阶段重启和赔偿途径"
    scopeNote := "仅剩判断：投诉事项是否查证属实、是否影响或可能影响采购结果、是否造成损失；空档：合同部分履行不在（三）（四）任一项（partial_performance_gap）"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 32, "条文"⟩,
      "投诉人对采购过程或者采购结果提起的投诉事项，财政部门经查证属实的，应当认定投诉事项成立。经认定成立的投诉事项不影响采购结果的，继续开展采购活动；影响或者可能影响采购结果的，财政部门按照下列情况处理：（一）未确定中标或者成交供应商的，责令重新开展采购活动。（二）已确定中标或者成交供应商但尚未签订政府采购合同的，认定中标或者成交结果无效。合格供应商符合法定数量时，可以从合格的中标或者成交候选人中另行确定中标或者成交供应商的，应当要求采购人依法另行确定中标、成交供应商；否则责令重新开展采购活动。（三）政府采购合同已经签订但尚未履行的，撤销合同。合格供应商符合法定数量时，可以从合格的中标或者成交候选人中另行确定中标或者成交供应商的，应当要求采购人依法另行确定中标、成交供应商；否则责令重新开展采购活动。（四）政府采购合同已经履行，给他人造成损失的，相关当事人可依法提起诉讼,由责任人承担赔偿责任。投诉人对废标行为提起的投诉事项成立的，财政部门应当认定废标行为无效。"⟩, .relatedProvision, "过程结果投诉另定门槛及废标特别规则"⟩] }
  @RuleGauge.Deepen.ContestRules.outcomePartialD

@[legal_model] def ruleMOF94005 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 5, "条文"⟩,
      "采购人负责供应商质疑答复。采购人委托采购代理机构采购的，采购代理机构在委托授权范围内作出答复。县级以上各级人民政府财政部门（以下简称财政部门）负责依法处理供应商投诉。"⟩
    methods := [.literal, .systematic]
    conclusion := "答复主体与财政部门管辖"
    scopeNote := "仅剩判断：质疑事项是否在委托授权范围内；投诉管辖层级见第6条" }
  (
    @RuleGauge.Deepen.ContestRules.superviseD,
    @RuleGauge.Deepen.ContestRules.authorityD)

@[legal_model] def ruleGPR072 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 72, "条文"⟩,
      "第七十二条供应商有下列情形之一的，依照政府采购法第七十七条第一款的规定追究法律责任：（一）向评标委员会、竞争性谈判小组或者询价小组成员行贿或者提供其他不正当利益；（二）中标或者成交后无正当理由拒不与采购人签订政府采购合同；（三）未按照采购文件确定的事项签订政府采购合同；（四）将政府采购合同转包；（五）提供假冒伪劣产品；（六）擅自变更、中止或者终止政府采购合同。供应商有前款第一项规定情形的，中标、成交无效。评审阶段资格发生变化，供应商未依照本条例第二十一条的规定通知采购人和采购代理机构的，处以采购金额5‰的罚款，列入不良行为记录名单，中标、成交无效。"⟩
    methods := [.literal, .systematic]
    conclusion := "六项准用与预审资格变化漏告独立后果"
    scopeNote := "仅剩判断：拒签是否有“正当理由”、是否假冒伪劣、变更中止终止是否“擅自”、同一事实触及多项时的处罚竞合（Rate.competing 交人工）；无代理机构时只需通知采购人" }
  @RuleGauge.Deepen.ContestRules.reg72Items

@[legal_model] def termsGPR072 : CnLaw.LegalModel.EnumerationMapping ruleGPR072 where
  entries := [
    ("提供其他不正当利益", [.bribePanel]),
    ("无正当理由拒不", [.refuseContract false]),
    ("未按照采购文件确定的事项", [.inconsistentContract]),
    ("转包", [.transferContract]),
    ("假冒伪劣产品", [.counterfeit]),
    ("擅自变更", [.unilateralChange])]

@[legal_model] def ruleGPR075 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 75, "条文"⟩,
      "政府采购评审专家未按照采购文件规定的评审程序、评审方法和评审标准进行独立评审或者泄露评审文件、评审情况的，由财政部门给予警告，并处2000元以上2万元以下的罚款；影响中标、成交结果的，处2万元以上5万元以下的罚款，禁止其参加政府采购评审活动。政府采购评审专家与供应商存在利害关系未回避的，处2万元以上5万元以下的罚款，禁止其参加政府采购评审活动。政府采购评审专家收受采购人、采购代理机构、供应商贿赂或者获取其他不正当利益，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，处2万元以上5万元以下的罚款，禁止其参加政府采购评审活动。政府采购评审专家有上述违法行为的，其评审意见无效，不得获取评审费；有违法所得的，没收违法所得；给他人造成损失的，依法承担民事责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "评审偏离泄密回避利益分流"
    scopeNote := "仅剩判断：是否偏离独立评审或泄露、是否存在利害关系、是否收受贿赂或不正当利益及是否构成犯罪、是否影响结果、违法所得与损失；警告只挂第一句（解释选择）" }
  @RuleGauge.Deepen.ContestRules.expertExtra

@[legal_model] def ruleMOF94002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 2, "条文"⟩,
      "本办法适用于政府采购质疑的提出和答复、投诉的提起和处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "本办法管质疑提出答复和投诉提起处理，询问不在内；2018-03-01起施行"
    scopeNote := "仅剩判断：采购行为是否属于政府采购法第2条所称政府采购（Route/Scope 外部输入，衔接见 order94Applies_iff）" }
  @RuleGauge.Deepen.ContestRules.order94Applies

@[legal_model] def ruleMOF94008 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 8, "条文"⟩,
      "供应商可以委托代理人进行质疑和投诉。其授权委托书应当载明代理人的姓名或者名称、代理事项、具体权限、期限和相关事项。供应商为自然人的，应当由本人签字；供应商为法人或者其他组织的，应当由法定代表人、主要负责人签字或者盖章，并加盖公章。代理人提出质疑和投诉，应当提交供应商签署的授权委托书。"⟩
    methods := [.literal, .systematic]
    conclusion := "授权委托材料及签章"
    scopeNote := "仅剩判断：授权委托书是否真实、“相关事项”的范围；授权代表可签质疑函、投诉书，但授权委托书只能由法定代表人或主要负责人签章（rep_signs_letter_not_poa）"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 12, "条文"⟩,
      "供应商提出质疑应当提交质疑函和必要的证明材料。质疑函应当包括下列内容：（一）供应商的姓名或者名称、地址、邮编、联系人及联系电话；（二）质疑项目的名称、编号；（三）具体、明确的质疑事项和与质疑事项相关的请求；（四）事实依据；（五）必要的法律依据；（六）提出质疑的日期。供应商为自然人的，应当由本人签字；供应商为法人或者其他组织的，应当由法定代表人、主要负责人，或者其授权代表签字或者盖章，并加盖公章。"⟩, .relatedProvision, "质疑函字段项目及签字或盖章；缺项只作待核"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 18, "条文"⟩,
      "投诉人投诉时,应当提交投诉书和必要的证明材料，并按照被投诉采购人、采购代理机构（以下简称被投诉人）和与投诉事项有关的供应商数量提供投诉书的副本。投诉书应当包括下列内容：（一）投诉人和被投诉人的姓名或者名称、通讯地址、邮编、联系人及联系电话；（二）质疑和质疑答复情况说明及相关证明材料；（三）具体、明确的投诉事项和与投诉事项相关的投诉请求；（四）事实依据；（五）法律依据；（六）提起投诉的日期。投诉人为自然人的，应当由本人签字；投诉人为法人或者其他组织的，应当由法定代表人、主要负责人，或者其授权代表签字或者盖章，并加盖公章。"⟩, .relatedProvision, "投诉书副本字段与签章"⟩] }
  (
    @RuleGauge.Deepen.ContestRules.poaSigned,
    @RuleGauge.Deepen.ContestRules.letterSigned)

@[legal_model] def ruleMOF94015 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 15, "条文"⟩,
      "质疑答复应当包括下列内容：（一）质疑供应商的姓名或者名称；（二）收到质疑函的日期、质疑项目名称及编号；（三）质疑事项、质疑答复的具体内容、事实依据和法律依据；（四）告知质疑供应商依法投诉的权利；（五）质疑答复人名称；（六）答复质疑的日期。质疑答复的内容不得涉及商业秘密。"⟩
    methods := [.literal, .systematic]
    conclusion := "逐字段答复检查及保密"
    scopeNote := "仅剩判断：答复内容是否具体、事实和法律依据是否成立、是否涉及商业秘密" }
  @RuleGauge.Deepen.ContestRules.replyDated

@[legal_model] def ruleMOF94022 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 22, "条文"⟩,
      "被投诉人和其他与投诉事项有关的当事人应当在收到投诉答复通知书及投诉书副本之日起5个工作日内，以书面形式向财政部门作出说明，并提交相关证据、依据和其他有关材料。"⟩
    methods := [.literal, .systematic]
    conclusion := "收到通知及副本后五工作日"
    scopeNote := "仅剩判断：“与投诉事项有关的当事人”的范围、收到通知书的送达事实与证据真实性" }
  @RuleGauge.Deepen.ContestRules.defenceLate

@[legal_model] def ruleMOF94041 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 41, "条文"⟩,
      "财政部门处理投诉不得向投诉人和被投诉人收取任何费用。但因处理投诉发生的第三方检验、检测、鉴定等费用，由提出申请的供应商先行垫付。投诉处理决定明确双方责任后，按照“谁过错谁负担”的原则由承担责任的一方负担；双方都有责任的，由双方合理分担。"⟩
    methods := [.literal, .systematic]
    conclusion := "无处理费垫付与责任分担"
    scopeNote := "仅剩判断：过错归属、双方都有责任时的“合理分担”比例；空档：财政部门自行委托检验时谁垫付、双方均无过错时谁负担（cost_gaps）" }
  @RuleGauge.Deepen.ContestRules.costD

end RuleGauge.Sources.Deepen.ContestRules

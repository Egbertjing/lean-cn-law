-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.System

/-!
Order 87 and 财库〔2026〕2号 clauses that were kept only as checklists or not modelled.

Only what the text fixes is computed: dates and their order, sets of persons or
requirements, who owes what to whom, and the consequence that follows. Findings the text
leaves to judgment ("合理", "及时", "影响", "健全", "可以分期实施") stay Bool inputs.
A missing fact gives `none`, never a guessed default.

财库〔2026〕2号: https://gks.mof.gov.cn/guizhangzhidu/202601/t20260121_3982332.htm
(signed 2026-01-14, effective 2026-02-01; text read 2026-12-13).
-/
namespace RuleGauge.Formal.Tender

open RuleGauge.Tender (hasFields fieldsComplete)

/-- Three-valued conjunction: a definite `false` decides even when the other fact is missing. -/
@[legal_model] def both : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

theorem both_false_left (b : Option Bool) : both (some false) b = some false := by
  rcases b with _ | ⟨_ | _⟩ <;> rfl

theorem both_false_right (a : Option Bool) : both a (some false) = some false := by
  rcases a with _ | ⟨_ | _⟩ <;> rfl

theorem both_true_iff (a b : Option Bool) :
    both a b = some true ↔ a = some true ∧ b = some true := by
  rcases a with _ | ⟨_ | _⟩ <;> rcases b with _ | ⟨_ | _⟩ <;> simp [both]

/-- `before` exists and is not later than `after`; a missing step fails. -/
@[legal_model] def basedOn (before after : Option Nat) : Bool :=
  match before, after with
  | some s, some d => decide (s ≤ d)
  | _, _ => false

theorem basedOn_iff (a b : Option Nat) :
    basedOn a b = true ↔ ∃ s d, a = some s ∧ b = some d ∧ s ≤ d := by
  rcases a with _ | s <;> rcases b with _ | d <;> simp [basedOn]

/-! ## MOF87-004 with GPL-027: which public-tender amount applies -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive BudgetLevel where
  | centralBudget | localBudget
  deriving DecidableEq, Repr

/-- MOF87-004: a province may fix one amount, or separate amounts for its provincial,
    city and county levels (`Tender.Thresholds`, each tier optional). -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive ProvincialStandard where
  | uniform (amount : Nat)
  | tiered (t : RuleGauge.Tender.Thresholds)
  deriving Repr

/-- GPL-027 sentence 1 and MOF87-004. Central-budget projects take the State Council amount;
    local-budget projects take the province's amount for the project's tier. A tier the
    province left empty is `none`: never borrowed from another tier and never zero. -/
@[legal_model] def tenderStandard (level : BudgetLevel) (stateCouncil : Option Nat)
    (province : Option ProvincialStandard) (tier : RuleGauge.Tender.Tier) : Option Nat :=
  match level, province with
  | .centralBudget, _ => stateCouncil
  | .localBudget, none => none
  | .localBudget, some (.uniform n) => some n
  | .localBudget, some (.tiered t) => RuleGauge.Tender.localAmount t tier

/-- Public tender is due once the amount reaches the standard, the same `threshold ≤ budget`
    convention as `Route.approvalDue`. Unknown standard: `none`. -/
@[legal_model] def publicTenderDue (standard : Option Nat) (amount : Nat) : Option Bool :=
  standard.map (fun s => decide (s ≤ amount))

/-- Who sets the amount follows the budget, never the other authority's figure. -/
theorem standardFollowsBudget (c d : Option Nat) (p q : Option ProvincialStandard)
    (s t : RuleGauge.Tender.Tier) :
    tenderStandard .centralBudget c p s = tenderStandard .centralBudget c q t ∧
    tenderStandard .localBudget c p t = tenderStandard .localBudget d p t := by
  refine ⟨rfl, ?_⟩
  rcases p with _ | ⟨_ | _⟩ <;> rfl

/-- A tiered province with no county amount leaves county projects undetermined,
    whatever its provincial or city amounts are. -/
theorem tieredNoBorrow (c : Option Nat) (t : RuleGauge.Tender.Thresholds)
    (h : t.county = none) :
    tenderStandard .localBudget c (some (.tiered t)) .county = none := by
  simp [tenderStandard, RuleGauge.Tender.localAmount, h]

theorem dueMonotone (s : Option Nat) (a b : Nat) (h : a ≤ b)
    (due : publicTenderDue s a = some true) : publicTenderDue s b = some true := by
  rcases s with _ | s <;> simp [publicTenderDue] at due ⊢
  omega

theorem dueAgreesWithRoute (s : RuleGauge.Route.Subject) (hs : s ≠ .works)
    (m : RuleGauge.Route.Method) (hm : m ≠ .publicTender) (budget t : Nat) :
    publicTenderDue (some t) budget = some (RuleGauge.Route.approvalDue s budget t m) := by
  simp [publicTenderDue, RuleGauge.Route.approvalDue, hs, hm]

/-- Reverse check: defaulting a missing local standard to 0 would make every amount due;
    the model answers `none` instead. -/
theorem zeroDefaultWrong (c : Option Nat) (tier : RuleGauge.Tender.Tier) (a : Nat) :
    publicTenderDue (some 0) a = some true ∧
    publicTenderDue (tenderStandard .localBudget c none tier) a = none := by
  simp [publicTenderDue, tenderStandard]

/-! ## MOF87-006 sentence 2: purchaser may not ask for or accept benefits from suppliers -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Benefit where
  | gift | kickback | unrelatedGoodsOrService | procurementRelated
  deriving DecidableEq, Repr

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Approach where
  | asks | accepts
  deriving DecidableEq, Repr

/-- One act of the purchaser towards a counterparty. `procurementRelated` is what the
    contract itself supplies, outside "与采购无关的其他商品、服务". -/
@[legal_model] structure BenefitAct where
  counterpartyIsSupplier : Bool
  approach : Approach
  benefit : Benefit
  deriving DecidableEq, Repr

/-- MOF87-006 sentence 2: asking or accepting either one is enough. -/
@[legal_model] def forbiddenAct (a : BenefitAct) : Bool :=
  a.counterpartyIsSupplier && a.benefit != .procurementRelated

@[legal_model] def giftBanBreached (acts : List BenefitAct) : Bool := acts.any forbiddenAct

/-- Asking alone breaches, even if nothing is received. -/
theorem askingAloneBreaches (b : Benefit) (h : b ≠ .procurementRelated) :
    giftBanBreached [⟨true, .asks, b⟩] = true := by
  simp [giftBanBreached, forbiddenAct, h]

theorem approachIrrelevant (a : BenefitAct) (c : Approach) :
    forbiddenAct { a with approach := c } = forbiddenAct a := rfl

/-- Later acts cannot cure an earlier breach. -/
theorem breachPersists (xs ys : List BenefitAct) (h : giftBanBreached xs = true) :
    giftBanBreached (xs ++ ys) = true := by
  simp only [giftBanBreached] at h ⊢
  rw [List.any_append, h, Bool.true_or]

theorem nonSupplierOutside (acts : List BenefitAct)
    (h : ∀ a ∈ acts, a.counterpartyIsSupplier = false) : giftBanBreached acts = false := by
  cases e : giftBanBreached acts with
  | false => rfl
  | true =>
    obtain ⟨a, m, f⟩ := List.any_eq_true.mp e
    simp [forbiddenAct, h a m] at f

/-- The older checklist `Tender.internalControl` fails on any forbidden act. -/
theorem checklistAgrees (controls : List Bool) (acts : List BenefitAct)
    (h : giftBanBreached acts = true) :
    RuleGauge.Tender.internalControl controls
      (acts.any fun a => forbiddenAct a && a.approach == .asks)
      (acts.any fun a => forbiddenAct a && a.approach == .accepts) = false := by
  obtain ⟨a, m, f⟩ := List.any_eq_true.mp h
  have : (acts.any fun a => forbiddenAct a && a.approach == .asks) = true ∨
      (acts.any fun a => forbiddenAct a && a.approach == .accepts) = true := by
    cases hc : a.approach
    · exact .inl (List.any_eq_true.mpr ⟨a, m, by simp [f, hc]⟩)
    · exact .inr (List.any_eq_true.mpr ⟨a, m, by simp [f, hc]⟩)
  rcases this with e | e <;> simp [RuleGauge.Tender.internalControl, e]

/-! ## MOF87-009 with GPL-018: who may organise the tender -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Organiser where
  | self
  | agency (mandate : List Nat)
  deriving Repr

/-- MOF87-009. Catalogue projects are outside art. 9 (GPL-018 requires the centralised
    agency, with its own exceptions): `none`. Self-organising needs both listed conditions
    (external findings). An agency's acts must all lie inside its mandate. -/
@[legal_model] def organiserOK (inCatalogue : Bool) (o : Organiser) (canDraftAndOrganise professionals : Bool)
    (agencyActs : List Nat) : Option Bool :=
  if inCatalogue then none else
  match o with
  | .self => some (canDraftAndOrganise && professionals)
  | .agency mandate => some (agencyActs.all (mandate.contains ·))

theorem catalogueOutsideArt9 (o : Organiser) (c p : Bool) (acts : List Nat) :
    organiserOK true o c p acts = none := rfl

theorem selfNeedsBoth (c p : Bool) (acts : List Nat) :
    organiserOK false .self c p acts = some true ↔ c = true ∧ p = true := by
  simp [organiserOK]

theorem agencyInsideMandate (m acts : List Nat) (c p : Bool) :
    organiserOK false (.agency m) c p acts = some true ↔ ∀ x ∈ acts, x ∈ m := by
  simp [organiserOK]

/-- Reverse check: one act outside the mandate is enough. -/
theorem oneActOutside (m acts : List Nat) (c p : Bool) (x : Nat) (hx : x ∈ acts) (hm : x ∉ m) :
    organiserOK false (.agency m) c p acts = some false := by
  simp only [organiserOK, Bool.false_eq_true, ite_false, Option.some.injEq]
  cases e : acts.all (m.contains ·) with
  | false => rfl
  | true => simp [List.all_eq_true] at e; exact absurd (e x hx) hm

theorem widerMandateKeeps (m m' acts : List Nat) (c p : Bool) (sub : ∀ x ∈ m, x ∈ m')
    (h : organiserOK false (.agency m) c p acts = some true) :
    organiserOK false (.agency m') c p acts = some true := by
  rw [agencyInsideMandate] at h ⊢
  exact fun x hx => sub x (h x hx)

/-! ## MOF87-010: survey first, then demand and price estimate -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive SurveyTopic where
  | techOrServiceLevel | supply | price | other (n : Nat)
  deriving DecidableEq, Repr

/-- Days on which each step was completed; `none` means not done. -/
@[legal_model] structure DemandWork where
  surveyDone : Option Nat
  topics : List SurveyTopic
  demandFixed : Option Nat
  estimated : Option Nat
  deriving Repr

@[legal_model] def namedTopics : List SurveyTopic := [.techOrServiceLevel, .supply, .price]

/-- MOF87-010: the survey covers the three named topics ("等" allows more), and both the
    demand and the price estimate are made "根据调查情况", so not before the survey. -/
@[legal_model] def demandWorkOK (w : DemandWork) : Bool :=
  namedTopics.all (w.topics.contains ·) &&
  basedOn w.surveyDone w.demandFixed && basedOn w.surveyDone w.estimated

theorem demandWork_iff (w : DemandWork) :
    demandWorkOK w = true ↔ (∀ t ∈ namedTopics, t ∈ w.topics) ∧
      basedOn w.surveyDone w.demandFixed = true ∧ basedOn w.surveyDone w.estimated = true := by
  simp [demandWorkOK, and_assoc]

/-- Reverse check: demand fixed before the survey fails, whatever else holds. -/
theorem demandBeforeSurveyFails (w : DemandWork) (s d : Nat) (hs : w.surveyDone = some s)
    (hd : w.demandFixed = some d) (early : d < s) : demandWorkOK w = false := by
  cases e : demandWorkOK w with
  | false => rfl
  | true =>
    have := ((demandWork_iff w).mp e).2.1
    rw [hs, hd, basedOn_iff] at this
    obtain ⟨a, b, ha, hb, le⟩ := this
    cases ha; cases hb; omega

theorem noPriceSurveyFails (w : DemandWork) (h : SurveyTopic.price ∉ w.topics) :
    demandWorkOK w = false := by
  cases e : demandWorkOK w with
  | false => rfl
  | true => exact absurd (((demandWork_iff w).mp e).1 .price (by simp [namedTopics])) h

theorem extraTopicsHarmless (w : DemandWork) (more : List SurveyTopic) (h : demandWorkOK w = true) :
    demandWorkOK { w with topics := w.topics ++ more } = true := by
  rw [demandWork_iff] at h ⊢
  exact ⟨fun t ht => List.mem_append_left _ (h.1 t ht), h.2⟩

/-! ## MOF87-022: samples -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive SampleTerm where
  | makingStandard | reportNeeded | method | criteria | labRequirement | testContent
  deriving DecidableEq, Repr

/-- MOF87-022 sentence 2-3: four terms always, two more when a test report must come
    with the sample. -/
@[legal_model] def sampleTerms (withReport : Bool) : List SampleTerm :=
  [.makingStandard, .reportNeeded, .method, .criteria] ++
    (if withReport then [.labRequirement, .testContent] else [])

/-- MOF87-022 sentences 1-3. `exceptional` is the external finding that writing cannot
    describe the need or a subjective judgment of the sample is required. -/
@[legal_model] def sampleRequestOK (exceptional withReport : Bool) (file : List SampleTerm) : Bool :=
  exceptional && (sampleTerms withReport).all (file.contains ·)

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive SampleEnd where
  | returned | disposedWithConsent | disposedWithoutConsent | keptSealed | other
  deriving DecidableEq, Repr

/-- MOF87-022 sentence 4: losers' samples returned or, with their consent, disposed of;
    the winner's sample kept and sealed as the acceptance reference. Timeliness is outside. -/
@[legal_model] def sampleEndOK (winner : Bool) (e : SampleEnd) : Bool :=
  if winner then e == .keptSealed else (e == .returned || e == .disposedWithConsent)

theorem noExceptionNoSamples (r : Bool) (f : List SampleTerm) :
    sampleRequestOK false r f = false := rfl

theorem reportNeedsLabTerms (e : Bool) (f : List SampleTerm) (h : sampleRequestOK e true f = true) :
    SampleTerm.labRequirement ∈ f ∧ SampleTerm.testContent ∈ f ∧ sampleRequestOK e false f = true := by
  simp [sampleRequestOK, sampleTerms] at h ⊢
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- Reverse check: terms that suffice without a report do not suffice with one. -/
theorem fourTermsNotEnoughWithReport :
    sampleRequestOK true false [.makingStandard, .reportNeeded, .method, .criteria] = true ∧
    sampleRequestOK true true [.makingStandard, .reportNeeded, .method, .criteria] = false := by
  decide

theorem winnerSampleKept (e : SampleEnd) : sampleEndOK true e = true ↔ e = .keptSealed := by
  cases e <;> simp [sampleEndOK]

theorem loserDisposalNeedsConsent (e : SampleEnd) :
    sampleEndOK false e = true ↔ e = .returned ∨ e = .disposedWithConsent := by
  cases e <;> simp [sampleEndOK]

/-! ## MOF87-024: price of the tender file -/

/-- A pricing rule takes the making-plus-mailing cost and the procurement amount. -/
@[legal_model] def AmountBlind (rule : Nat → Nat → Nat) : Prop := ∀ cost a b, rule cost a = rule cost b

@[legal_model] def CostCapped (rule : Nat → Nat → Nat) : Prop := ∀ cost a, rule cost a ≤ cost

/-- MOF87-024: recover cost only (above cost is profit), and never use the amount as basis. -/
@[legal_model] def SaleRule (rule : Nat → Nat → Nat) : Prop := AmountBlind rule ∧ CostCapped rule

@[legal_model] def salePriceOK (making mailing price : Nat) : Bool := decide (price ≤ making + mailing)

theorem costRecoveryRule : SaleRule (fun c _ => c) :=
  ⟨fun _ _ _ => rfl, fun _ _ => Nat.le_refl _⟩

/-- Reverse check: a price that never exceeds cost still breaches if it follows the amount. -/
theorem amountBasedFails : ¬ SaleRule (fun c a => min c (a / 1000)) := by
  intro h
  exact absurd (h.1 1 0 1000) (by decide)

theorem markupFails (k : Nat) (hk : 0 < k) : ¬ SaleRule (fun c _ => c + k) := by
  intro h
  have := h.2 0 0
  simp at this
  omega

theorem salePriceBoundary (m l : Nat) :
    salePriceOK m l (m + l) = true ∧ salePriceOK m l (m + l + 1) = false := by
  simp [salePriceOK]

/-! ## MOF87-025: defective file -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive FileOutcome where
  | clean | defectOnly | amendThenRetender
  deriving DecidableEq, Repr

/-- MOF87-025. `violates` = para. 1 breach, `affects` = it affected bids or prequalification
    results (both external). Para. 2 duty arises only with both. -/
@[legal_model] def fileOutcome (violates affects : Bool) : FileOutcome :=
  if !violates then .clean else if affects then .amendThenRetender else .defectOnly

/-- "修改…后重新招标": amendment exists and is not later than the new tender. -/
@[legal_model] def retenderOrderOK (amendedAt retenderedAt : Option Nat) : Bool := basedOn amendedAt retenderedAt

theorem retender_iff (v a : Bool) : fileOutcome v a = .amendThenRetender ↔ v = true ∧ a = true := by
  cases v <;> cases a <;> simp [fileOutcome]

theorem violationNeverClean (a : Bool) : fileOutcome true a ≠ .clean := by
  cases a <;> simp [fileOutcome]

theorem impactWithoutViolation : fileOutcome false true = .clean := rfl

theorem retenderWithoutAmendFails (t : Nat) : retenderOrderOK none (some t) = false := rfl

/-- How MOF87-065 and MOF87-025 meet for a file breaching a mandatory rule (律师核对清单第56条).
`art65Special` = found by the panel during evaluation: art. 65 governs a breach of "国家有关
强制性规定" without any effect condition, but the restart only follows the purchaser's or
agency's confirmation; everything else (and every finding outside evaluation): art. 25
(restart only with an effect). `impactGate` = art. 25's effect condition governs in both cases. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Defect65 where
  | art65Special | impactGate
  deriving DecidableEq, Repr

/-- Whether the file must now be amended and the procurement restarted (MOF87-065 sentence 2,
MOF87-025 para. 2). Inputs, all external findings:
- `inEvaluation`: the panel found the defect while evaluating;
- `mandatory`: the file breaches "国家有关强制性规定" (art. 65), a narrower class than art. 25
  para. 1 (which also covers 政府采购政策 and the four principles); a mandatory breach is
  always an art. 25 breach;
- `violates`: an art. 25 para. 1 breach of any kind; `affects`: it affected bids or
  prequalification results (art. 25 para. 2);
- `confirmed`: the purchaser or agency confirmed the panel's finding (art. 65 sentence 2).
Under art. 65 alone and without confirmation the answer is `false`: evaluation stops and the
communication is recorded (`Tender.next` gives `.stopCommunicateRecord`), but no restart yet.
修正（review3 r2 第1条）：此前 `.art65Special` 在评标中把第25条第1款的任何违规都当作第65条的
"违反强制性规定"，且不看采购人是否确认，就答"必须修改文件重新采购"。 -/
-- 建议口径（律师清单第56条，待律师确认）：评标中发现招标文件违反国家有关强制性规定的，按第65条停止评标、沟通记录，采购人或代理机构确认后修改文件重新组织采购，不问是否影响投标（特别规定优于一般规定，第65条文义没有影响条件）；只违反第25条其他事项（政府采购政策、四项原则）或评标外发现的，仍按第25条要有影响才重新招标；另一读法：`reading := .impactGate`
@[legal_model] def defectRestart (inEvaluation mandatory violates affects confirmed : Bool)
    (reading : Defect65 := .art65Special) : Bool :=
  let art25 := fileOutcome (violates || mandatory) affects == .amendThenRetender
  match reading with
  | .art65Special => (inEvaluation && mandatory && confirmed) || art25
  | .impactGate => art25

/-- The project's art. 65 rule, in full: under the default a restart is owed exactly when
    the panel found a mandatory breach during evaluation and it was confirmed, or art. 25's
    breach-plus-effect holds. -/
theorem defectRestart_iff (i m v a c : Bool) :
    defectRestart i m v a c = true ↔
      (i = true ∧ m = true ∧ c = true) ∨ ((v = true ∨ m = true) ∧ a = true) := by
  cases i <;> cases m <;> cases v <;> cases a <;> cases c <;> decide

/-- Art. 65 never orders a restart before the purchaser or agency confirms: without an art. 25
    effect and without confirmation, no restart, whatever was found and wherever. -/
theorem noRestartBeforeConfirmation (i m v : Bool) (r : Defect65) :
    defectRestart i m v false false r = false := by
  cases r <;> cases i <;> cases m <;> cases v <;> decide

/-- review3 r2 第1条反例（修前 `true`）：评标中发现文件只违反"公平竞争原则"（第25条第1款），
    不是强制性规定、不影响投标、采购人未确认：不要求修改文件重新采购。 -/
theorem principleBreachNotArt65 : defectRestart true false true false false = false := by decide

/-- Agreement with `Tender.next` (Tender/Review): for a confirmed or unconfirmed mandatory
    breach found in evaluation without an art. 25 effect, "restart" here is exactly
    `.amendAndRestart` there; unconfirmed it is `.stopCommunicateRecord` there and `false` here. -/
theorem defectRestartAgreesNext (v : Bool) (x : RuleGauge.Tender.ReviewFacts)
    (h : x.fileBlock = RuleGauge.Tender.stopForFile false false false true) :
    defectRestart true true v false x.fileConfirmed = true ↔
      RuleGauge.Tender.next x = .amendAndRestart := by
  have hb : x.fileBlock = true := by simpa [RuleGauge.Tender.stopForFile] using h
  cases hc : x.fileConfirmed <;> cases v <;>
    simp [defectRestart, fileOutcome, RuleGauge.Tender.next, hb, hc]

/-- 律师核对清单第56条引用的定理。注意：这只是本项目定义 `defectRestart`、`fileOutcome` 的计算
    结果，不证明原文有冲突；两条的差别（第65条在评标中对"强制性规定"不设影响条件、但要确认后才重来，
    第25条要求有影响）来自条文文义。对任何违规类型 `v`：评标中发现强制性规定违规并经确认即重来，
    没有影响时第25条本身只记缺陷。 -/
theorem art65WithoutImpact (v : Bool) :
    defectRestart true true v false true = true ∧
    fileOutcome (v || true) false = .defectOnly := by
  cases v <;> decide

/-! ## MOF87-026: site visit and pre-bid meeting -/

/-- Day granular: on the last supply day itself it is unknown whether supply has closed. -/
@[legal_model] def afterSupply (supplyEnd t : Nat) : Option Bool :=
  if t < supplyEnd then some false else if t = supplyEnd then none else some true

@[legal_model] structure SiteVisit where
  supplyEnd : Nat
  held : Nat
  listedInFile : Bool
  noticeDay : Option Nat
  obtained : List Nat
  notified : List Nat
  attendees : List Nat
  deriving Repr

/-- MOF87-026 sentence 2: listed in the file, or written notice after supply ends to all
    who obtained the file. -/
@[legal_model] def visitNoticeOK (v : SiteVisit) : Option Bool :=
  if v.listedInFile then some true else
  match v.noticeDay with
  | none => some false
  | some d => both (afterSupply v.supplyEnd d) (some (hasFields v.obtained v.notified))

/-- MOF87-026: held after supply ends, properly announced, only for those who obtained the file. -/
@[legal_model] def siteVisitOK (v : SiteVisit) : Option Bool :=
  both (afterSupply v.supplyEnd v.held) (both (visitNoticeOK v) (some (hasFields v.attendees v.obtained)))

theorem siteVisit_iff (v : SiteVisit) :
    siteVisitOK v = some true ↔ v.supplyEnd < v.held ∧ visitNoticeOK v = some true ∧
      ∀ x ∈ v.attendees, x ∈ v.obtained := by
  simp only [siteVisitOK, both_true_iff, afterSupply, Option.some.injEq, fieldsComplete]
  constructor
  · rintro ⟨h, n, a⟩
    refine ⟨?_, n, by simpa using a⟩
    by_cases l : v.held < v.supplyEnd
    · simp [l] at h
    by_cases e : v.held = v.supplyEnd
    · simp [e] at h
    · omega
  · rintro ⟨h, n, a⟩
    refine ⟨?_, n, by simpa using a⟩
    simp [Nat.not_lt.mpr (Nat.le_of_lt h), Nat.ne_of_gt h]

theorem visitBeforeSupplyEnds (v : SiteVisit) (h : v.held < v.supplyEnd) :
    siteVisitOK v = some false := by
  simp [siteVisitOK, afterSupply, h, both]

/-- Reverse check: one obtainer left out of the written notice fails the visit. -/
theorem omittedObtainerFails (v : SiteVisit) (d x : Nat) (nl : v.listedInFile = false)
    (nd : v.noticeDay = some d) (hx : x ∈ v.obtained) (hn : x ∉ v.notified) :
    siteVisitOK v = some false := by
  have : hasFields v.obtained v.notified = false := by
    cases e : hasFields v.obtained v.notified with
    | false => rfl
    | true => exact absurd ((fieldsComplete _ _).mp e x hx) hn
  simp only [siteVisitOK, visitNoticeOK, nl, nd, this, Bool.false_eq_true, ite_false, both_false_right,
    both_false_left]

theorem outsiderAttendeeFails (v : SiteVisit) (x : Nat) (hx : x ∈ v.attendees) (ho : x ∉ v.obtained) :
    siteVisitOK v = some false := by
  have : hasFields v.attendees v.obtained = false := by
    cases e : hasFields v.attendees v.obtained with
    | false => rfl
    | true => exact absurd ((fieldsComplete _ _).mp e x hx) ho
  simp only [siteVisitOK, this, both_false_right]

theorem lastSupplyDayNeverCleared (v : SiteVisit) (h : v.held = v.supplyEnd) :
    siteVisitOK v ≠ some true := by
  rw [Ne, siteVisit_iff]
  omega

/-! ## MOF87-028: no disclosure before the bid deadline -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Leak where
  | names | count | other (affectsFairness : Bool)
  deriving DecidableEq, Repr

/-- MOF87-028. Names and number of those who obtained the file are barred outright;
    other information only if it may affect fair competition (external). -/
@[legal_model] def disclosureBreach (deadline moment : Nat) (leak : Leak) : Bool :=
  decide (moment < deadline) && match leak with
    | .names | .count => true
    | .other a => a

theorem countAloneBreaches (d t : Nat) (h : t < d) : disclosureBreach d t .count = true := by
  simp [disclosureBreach, h]

theorem afterDeadlineOutside (d t : Nat) (l : Leak) (h : d ≤ t) : disclosureBreach d t l = false := by
  simp [disclosureBreach, Nat.not_lt.mpr h]

theorem otherNeedsEffect (d t : Nat) (h : t < d) (a : Bool) :
    disclosureBreach d t (.other a) = a := by
  simp [disclosureBreach, h]

/-- Interface with MOF87-018: in this project's `Tender.supply`, an extension is only lawful
    when fewer than three obtained the file. 注意：这只是把本项目 `supply` 的定义拆开，不证明
    第18条与第28条有冲突；顺延公告是否构成"透露"是条文解释问题（律师清单第57条，默认不算，
    见 `extensionNoticeBreach`）。 -/
theorem extensionImpliesFewerThanThree (days n : Nat) (a b c : Bool)
    (h : RuleGauge.Tender.supply days n a true b c = true) : n < 3 := by
  simp [RuleGauge.Tender.supply] at h
  exact h.1.2.1

/-- Whether the art. 18 extension announcement counts as an art. 28 disclosure of the count
(律师核对清单第57条). `mandatedNotice` = no; `impliedCount` = yes, as a `.count` leak. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Notice18 where
  | mandatedNotice | impliedCount
  deriving DecidableEq, Repr

-- 建议口径（律师清单第57条，待律师确认）：依第18条发布的顺延公告不算第28条的"透露"（公告是第18条明文要求的，公告本身不写获取人数；处罚不扩张）；另一读法：`reading := .impliedCount`
@[legal_model] def extensionNoticeBreach (deadline moment : Nat) (reading : Notice18 := .mandatedNotice) : Bool :=
  match reading with
  | .mandatedNotice => false
  | .impliedCount => disclosureBreach deadline moment .count

/-! ## MOF87-030: who is a bidder -/

@[legal_model] structure Entrant where
  kind : RuleGauge.Tender.Person
  obtainedFile : Bool
  submitted : Bool
  deriving Repr

/-- MOF87-030: a legal person, other organisation or natural person that responded by
    submitting a bid. Obtaining the file alone makes only a potential bidder (MOF87-028). -/
@[legal_model] def isBidder (e : Entrant) : Bool := e.kind != .outside && e.submitted

theorem potentialNotBidder (e : Entrant) (h : e.submitted = false) : isBidder e = false := by
  simp [isBidder, h]

theorem bidderKinds (e : Entrant) (h : isBidder e = true) :
    e.kind = .legalEntity ∨ e.kind = .otherOrganization ∨ e.kind = .natural := by
  cases k : e.kind <;> simp_all [isBidder]

theorem bidderAgreesChecklist (e : Entrant) :
    isBidder e = RuleGauge.Tender.bidder e.kind e.submitted e.submitted := by
  rcases e with ⟨k, o, s⟩
  cases s <;> simp [isBidder, RuleGauge.Tender.bidder]

/-! ## MOF87-032: respond to every requirement -/

/-- MOF87-032: each requirement and condition of the file gets a response; whether the
    response is "明确" is an external finding per requirement. -/
@[legal_model] def respondsToAll (requirements responses : List Nat) (explicit : Nat → Bool) : Bool :=
  requirements.all fun r => responses.contains r && explicit r

theorem respondsToAll_iff (req res : List Nat) (ex : Nat → Bool) :
    respondsToAll req res ex = true ↔ ∀ r ∈ req, r ∈ res ∧ ex r = true := by
  simp [respondsToAll]

/-- Reverse check: silence on a single requirement fails. -/
theorem silentOnOneFails (req res : List Nat) (ex : Nat → Bool) (r : Nat) (hr : r ∈ req)
    (hs : r ∉ res) : respondsToAll req res ex = false := by
  cases e : respondsToAll req res ex with
  | false => rfl
  | true => exact absurd (((respondsToAll_iff _ _ _).mp e r hr).1) hs

theorem extraResponsesHarmless (req res more : List Nat) (ex : Nat → Bool)
    (h : respondsToAll req res ex = true) : respondsToAll req (res ++ more) ex = true := by
  rw [respondsToAll_iff] at h ⊢
  exact fun r hr => ⟨List.mem_append_left _ (h r hr).1, (h r hr).2⟩

/-! ## MOF87-042: opening record, on-the-spot queries, absent bidders -/

@[legal_model] structure Opening where
  recordedByPurchaserOrAgent : Bool
  bidders : List Nat
  attendees : List Nat
  signers : List Nat
  staffSigned : Bool
  archivedWithFile : Bool
  start : Nat
  finish : Nat
  /-- (query id, moment raised) -/
  queries : List (Nat × Nat)
  handled : List Nat
  deriving Repr

@[legal_model] def onSpot (o : Opening) (moment : Nat) : Bool := decide (o.start ≤ moment ∧ moment ≤ o.finish)

/-- MOF87-042 sentences 1-3: record kept by the purchaser or agent, signed by every attending
    bidder representative and staff, archived; every query raised on the spot is handled
    (timeliness external). -/
@[legal_model] def openingRecordOK (o : Opening) : Bool :=
  o.recordedByPurchaserOrAgent && hasFields o.attendees o.signers && o.staffSigned &&
  o.archivedWithFile && (o.queries.filter (fun q => onSpot o q.2)).all (fun q => o.handled.contains q.1)

/-- MOF87-042 sentence 4: only a bidder who did not attend is deemed to accept. -/
@[legal_model] def deemedAccepts (o : Opening) (b : Nat) : Bool := o.bidders.contains b && !o.attendees.contains b

theorem deemedOnlyAbsent (o : Opening) (b : Nat) :
    deemedAccepts o b = true ↔ b ∈ o.bidders ∧ b ∉ o.attendees := by
  simp [deemedAccepts]

/-- Reverse check: an attending representative who did not sign fails the record. -/
theorem unsignedAttendeeFails (o : Opening) (b : Nat) (ha : b ∈ o.attendees) (hs : b ∉ o.signers) :
    openingRecordOK o = false := by
  have : hasFields o.attendees o.signers = false := by
    cases e : hasFields o.attendees o.signers with
    | false => rfl
    | true => exact absurd ((fieldsComplete _ _).mp e b ha) hs
  simp [openingRecordOK, this]

theorem unhandledOnSpotFails (o : Opening) (q m : Nat) (hq : (q, m) ∈ o.queries)
    (spot : onSpot o m = true) (hh : q ∉ o.handled) : openingRecordOK o = false := by
  cases e : openingRecordOK o with
  | false => rfl
  | true =>
    simp only [openingRecordOK, Bool.and_eq_true, List.all_eq_true] at e
    have := e.2 (q, m) (List.mem_filter.mpr ⟨hq, spot⟩)
    simp [hh] at this

/-- A query raised after the opening is not an art. 42 on-the-spot query: adding it
    leaves the record check unchanged. -/
theorem lateQueryOutside (o : Opening) (q m : Nat) (late : o.finish < m) :
    openingRecordOK { o with queries := o.queries ++ [(q, m)] } = openingRecordOK o := by
  have h : onSpot { o with queries := o.queries ++ [(q, m)] } m = false := by
    simp only [onSpot, decide_eq_false_iff_not]; omega
  simp only [openingRecordOK, List.filter_append, List.filter_cons, h, List.filter_nil,
    List.append_nil, Bool.false_eq_true, ite_false]
  rfl

/-! ## MOF87-050 and MOF87-052 with GPR-034: conformity, then assessment by the file -/

@[legal_model] structure Tenderer where
  id : Nat
  qualified : Bool
  meets : List Nat
  deriving Repr

/-- MOF87-050: only qualified bidders are reviewed (`none` = not reviewed); conformity
    means every substantive requirement of the file is met (each one an external finding). -/
@[legal_model] def conformityReview (substantive : List Nat) (t : Tenderer) : Option Bool :=
  if t.qualified then some (hasFields substantive t.meets) else none

/-- MOF87-052: only bids that passed conformity are assessed. -/
@[legal_model] def assessable (substantive : List Nat) (ts : List Tenderer) : List Tenderer :=
  ts.filter fun t => conformityReview substantive t == some true

/-- MOF87-052 with GPR-034 last sentence: the file's method, all of the file's criteria,
    and nothing the file does not list. -/
@[legal_model] def assessmentFollowsFile (fileMethod usedMethod : Nat) (fileCriteria usedCriteria : List Nat) : Bool :=
  fileMethod == usedMethod && hasFields usedCriteria fileCriteria && hasFields fileCriteria usedCriteria

theorem unqualifiedNotReviewed (s : List Nat) (t : Tenderer) (h : t.qualified = false) :
    conformityReview s t = none := by simp [conformityReview, h]

theorem assessable_iff (s : List Nat) (ts : List Tenderer) (t : Tenderer) :
    t ∈ assessable s ts ↔ t ∈ ts ∧ t.qualified = true ∧ ∀ r ∈ s, r ∈ t.meets := by
  unfold assessable conformityReview
  cases h : t.qualified <;> simp [h, fieldsComplete]

/-- Reverse check: one unmet substantive requirement keeps a qualified bid out of assessment. -/
theorem oneUnmetExcluded (s : List Nat) (ts : List Tenderer) (t : Tenderer) (r : Nat)
    (hr : r ∈ s) (hm : r ∉ t.meets) : t ∉ assessable s ts := by
  rw [assessable_iff]
  exact fun h => hm (h.2.2 r hr)

theorem assessment_iff (fm um : Nat) (fc uc : List Nat) :
    assessmentFollowsFile fm um fc uc = true ↔
      fm = um ∧ (∀ c ∈ uc, c ∈ fc) ∧ ∀ c ∈ fc, c ∈ uc := by
  simp [assessmentFollowsFile, fieldsComplete, and_assoc]

theorem unlistedCriterionFails (fm : Nat) (fc uc : List Nat) (c : Nat) (hu : c ∈ uc) (hf : c ∉ fc) :
    assessmentFollowsFile fm fm fc uc = false := by
  cases e : assessmentFollowsFile fm fm fc uc with
  | false => rfl
  | true => exact absurd (((assessment_iff _ _ _ _).mp e).2.1 c hu) hf

theorem skippedCriterionFails (fm : Nat) (fc uc : List Nat) (c : Nat) (hf : c ∈ fc) (hu : c ∉ uc) :
    assessmentFollowsFile fm fm fc uc = false := by
  cases e : assessmentFollowsFile fm fm fc uc with
  | false => rfl
  | true => exact absurd (((assessment_iff _ _ _ _).mp e).2.2 c hf) hu

theorem otherMethodFails (fm um : Nat) (fc uc : List Nat) (h : fm ≠ um) :
    assessmentFollowsFile fm um fc uc = false := by
  simp [assessmentFollowsFile, h]

/-! ## MOF87-066: who may be in the evaluation room -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Present where
  | panelMember | purchaserRep | siteOrganiser | purchaserOtherStaff | unrelated | otherRelated
  deriving DecidableEq, Repr

/-- MOF87-066 sentence 2. The purchaser's other staff are barred whatever their link to the
    work. Persons related to the work but not named (e.g. supervisors) are not decided by
    the text: `none`. -/
@[legal_model] def mayEnter : Present → Option Bool
  | .panelMember | .purchaserRep | .siteOrganiser => some true
  | .purchaserOtherStaff | .unrelated => some false
  | .otherRelated => none

@[legal_model] def roomOK : List Present → Option Bool
  | [] => some true
  | p :: ps => both (mayEnter p) (roomOK ps)

theorem roomCleared_iff (ps : List Present) :
    roomOK ps = some true ↔ ∀ p ∈ ps, mayEnter p = some true := by
  induction ps with
  | nil => simp [roomOK]
  | cons p ps ih => simp [roomOK, both_true_iff, ih]

/-- Reverse check: one barred person makes the room non-compliant, even if others are
    undetermined. -/
theorem barredPersonFails (ps : List Present) (p : Present) (hp : p ∈ ps)
    (h : mayEnter p = some false) : roomOK ps = some false := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    simp only [roomOK]
    rcases List.mem_cons.mp hp with e | e
    · subst e; rw [h]; exact both_false_left _
    · rw [ih e]; exact both_false_right _

/-! ## MOF87-084 with MOF87-048: competent budget unit -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive OrgKind where
  | stateOrgan | institution | association | enterprise | other
  deriving DecidableEq, Repr

@[legal_model] structure BudgetUnitFacts where
  kind : OrgKind
  compilesDepartmentBudget : Bool
  ownLevel : Nat
  filesBudgetWithLevel : Nat
  deriving Repr

/-- MOF87-084: a state organ, public institution or association that compiles a department
    budget and files it with the finance department of its own level. -/
@[legal_model] def isBudgetUnit (u : BudgetUnitFacts) : Bool :=
  (u.kind == .stateOrgan || u.kind == .institution || u.kind == .association) &&
  u.compilesDepartmentBudget && u.ownLevel == u.filesBudgetWithLevel

/-- MOF87-048 sentence 2: purchaser-chosen experts need a technically complex project where
    random drawing fails (external) and consent of the purchaser's own budget unit. -/
@[legal_model] def selfChosenExpertsOK (complexAndRandomFails purchasersOwn : Bool)
    (consentBy : Option BudgetUnitFacts) : Bool :=
  complexAndRandomFails && purchasersOwn && (consentBy.map isBudgetUnit).getD false

theorem budgetUnit_iff (u : BudgetUnitFacts) :
    isBudgetUnit u = true ↔ (u.kind = .stateOrgan ∨ u.kind = .institution ∨ u.kind = .association) ∧
      u.compilesDepartmentBudget = true ∧ u.ownLevel = u.filesBudgetWithLevel := by
  simp [isBudgetUnit, and_assoc, or_assoc]

theorem enterpriseNeverBudgetUnit (u : BudgetUnitFacts) (h : u.kind = .enterprise) :
    isBudgetUnit u = false := by simp [isBudgetUnit, h]

/-- Reverse check: a unit filing its budget with another level's finance department cannot
    give the art. 48 consent. -/
theorem otherLevelConsentFails (a b : Bool) (u : BudgetUnitFacts)
    (h : u.ownLevel ≠ u.filesBudgetWithLevel) : selfChosenExpertsOK a b (some u) = false := by
  simp [selfChosenExpertsOK, isBudgetUnit, h]

theorem noConsentFails (a b : Bool) : selfChosenExpertsOK a b none = false := by
  simp [selfChosenExpertsOK]

/-! ## 财库〔2026〕2号 一第2段: life-cycle quotes -/

@[legal_model] structure LifecycleTerm where
  start : Nat
  finish : Nat
  quoted : Nat
  deriving Repr

/-- CK26002-003: where the file asked for life-cycle quotes, within the agreed period the
    supplier provides at no more than its quote. No agreed term: no duty from this sentence. -/
@[legal_model] def lifecycleChargeOK (term : Option LifecycleTerm) (day charged : Nat) : Bool :=
  match term with
  | none => true
  | some q => !(decide (q.start ≤ day ∧ day ≤ q.finish)) || decide (charged ≤ q.quoted)

theorem overchargeInPeriodFails (q : LifecycleTerm) (day c : Nat) (s : q.start ≤ day)
    (f : day ≤ q.finish) (over : q.quoted < c) : lifecycleChargeOK (some q) day c = false := by
  simp [lifecycleChargeOK, s, f, Nat.not_le.mpr over]

theorem afterPeriodUnbound (q : LifecycleTerm) (day c : Nat) (late : q.finish < day) :
    lifecycleChargeOK (some q) day c = true := by
  simp [lifecycleChargeOK]; omega

theorem lastDayBound (q : LifecycleTerm) (c : Nat) (s : q.start ≤ q.finish) :
    lifecycleChargeOK (some q) q.finish c = decide (c ≤ q.quoted) := by
  simp [lifecycleChargeOK, s]

/-! ## 财库〔2026〕2号 一第3段: no extra charges in information projects -/

@[legal_model] structure Charge where
  label : Nat
  duringOperation : Bool
  byStateRule : Bool
  byContract : Bool
  deriving Repr

/-- CK26002-004: during operation, a charge to service users needs a state rule or the
    contract; the name it goes under does not matter ("以任何名义"). -/
@[legal_model] def chargeOK (c : Charge) : Bool := !c.duringOperation || c.byStateRule || c.byContract

@[legal_model] def infoChargesOK (informatisation : Bool) (cs : List Charge) : Bool :=
  !informatisation || cs.all chargeOK

theorem relabelNoCure (c : Charge) (l : Nat) : chargeOK { c with label := l } = chargeOK c := rfl

theorem unauthorisedChargeFails (cs : List Charge) (c : Charge) (hc : c ∈ cs)
    (op : c.duringOperation = true) (s : c.byStateRule = false) (k : c.byContract = false) :
    infoChargesOK true cs = false := by
  cases e : infoChargesOK true cs with
  | false => rfl
  | true =>
    simp [infoChargesOK, List.all_eq_true] at e
    have := e c hc
    simp [chargeOK, op, s, k] at this

theorem nonInformatisationOutside (cs : List Charge) : infoChargesOK false cs = true := rfl

/-! ## 财库〔2026〕2号 二(一)末句: other price rules prevail -/

/-- CK26002-011: where another law or regulation rules on the price, its outcome replaces
    the 2号 review result (`special`, external); otherwise the 2号 classification applies. -/
@[legal_model] def governingVerdict (special : Option RuleGauge.Audit.Verdict) (r : RuleGauge.Audit.Standards)
    (u : RuleGauge.Audit.Facts) (x : RuleGauge.Audit.Submission) : RuleGauge.Audit.Verdict :=
  special.getD (RuleGauge.Audit.classify r u x)

theorem specialPrevails (v : RuleGauge.Audit.Verdict) (r r' : RuleGauge.Audit.Standards)
    (u u' : RuleGauge.Audit.Facts) (x x' : RuleGauge.Audit.Submission) :
    governingVerdict (some v) r u x = governingVerdict (some v) r' u' x' := rfl

theorem noSpecialRuleKeeps2 (r : RuleGauge.Audit.Standards) (u : RuleGauge.Audit.Facts)
    (x : RuleGauge.Audit.Submission) :
    governingVerdict none r u x = RuleGauge.Audit.classify r u x := rfl

/-- A bid under 45% of the ceiling stays pending under 2号 alone but is cleared when a
    special price rule says so. -/
theorem specialClearsTriggered :
    let r : RuleGauge.Audit.Standards := { budget := 100, limit := 0 }
    let u : RuleGauge.Audit.Facts := ⟨1, 1, 1⟩
    let x : RuleGauge.Audit.Submission := { bid := ⟨0, 0, 1, 0, false⟩ }
    RuleGauge.Audit.classify r u x = .pending ∧ governingVerdict (some .cleared) r u x = .cleared := by
  decide

/-! ## 财库〔2026〕2号 二(二)第4段: record and archive -/

@[legal_model] structure ReviewEntry where
  supplier : Nat
  reasons : RuleGauge.Audit.Flags
  opinion : Bool
  result : Option RuleGauge.Audit.Verdict
  deriving Repr

@[legal_model] structure ReviewFile where
  entries : List ReviewEntry
  explanationsProvided : List Nat
  explanationsArchived : List Nat
  usedInternet : Bool
  historyArchived : Bool
  deriving Repr

/-- An entry for this supplier whose recorded reasons are exactly the triggers that fired,
    with an opinion and a final result. -/
@[legal_model] def entryMatches (r : RuleGauge.Audit.Standards) (u : RuleGauge.Audit.Facts)
    (x : RuleGauge.Audit.Submission) (e : ReviewEntry) : Bool :=
  e.supplier == x.bid.id && e.reasons == RuleGauge.Audit.flags r u x && e.opinion &&
  (e.result == some .cleared || e.result == some .excluded)

/-- CK26002-015: every triggered supplier has a matching entry in the report; every written
    explanation supplied is archived; browsing history is archived if the panel used the
    internet. -/
@[legal_model] def reviewFileOK (r : RuleGauge.Audit.Standards) (u : RuleGauge.Audit.Facts)
    (subs : List RuleGauge.Audit.Submission) (f : ReviewFile) : Bool :=
  subs.all (fun x => (RuleGauge.Audit.flags r u x).code == 0 || f.entries.any (entryMatches r u x)) &&
  hasFields f.explanationsProvided f.explanationsArchived && (!f.usedInternet || f.historyArchived)

/-- Reverse check: a triggered supplier whose recorded reasons differ from the triggers that
    fired (or who has no entry) fails the record. -/
theorem misrecordedTriggerFails (r : RuleGauge.Audit.Standards) (u : RuleGauge.Audit.Facts)
    (subs : List RuleGauge.Audit.Submission) (f : ReviewFile) (x : RuleGauge.Audit.Submission)
    (hx : x ∈ subs) (t : (RuleGauge.Audit.flags r u x).code ≠ 0)
    (bad : ∀ e ∈ f.entries, e.reasons ≠ RuleGauge.Audit.flags r u x) :
    reviewFileOK r u subs f = false := by
  cases e : reviewFileOK r u subs f with
  | false => rfl
  | true =>
    simp only [reviewFileOK, Bool.and_eq_true, List.all_eq_true] at e
    have := e.1.1 x hx
    simp only [Bool.or_eq_true, beq_iff_eq, t, false_or, List.any_eq_true] at this
    obtain ⟨g, hg, m⟩ := this
    simp [entryMatches] at m
    exact (bad g hg m.1.1.2).elim

theorem untriggeredNeedsNoEntry (r : RuleGauge.Audit.Standards) (u : RuleGauge.Audit.Facts)
    (subs : List RuleGauge.Audit.Submission) (f : ReviewFile)
    (h : ∀ x ∈ subs, (RuleGauge.Audit.flags r u x).code = 0) :
    reviewFileOK r u subs f = (hasFields f.explanationsProvided f.explanationsArchived &&
      (!f.usedInternet || f.historyArchived)) := by
  have : subs.all (fun x => (RuleGauge.Audit.flags r u x).code == 0 ||
      f.entries.any (entryMatches r u x)) = true := by
    simp only [List.all_eq_true]; intro x hx; simp [h x hx]
  simp [reviewFileOK, this]

theorem historyOnlyIfInternet (r : RuleGauge.Audit.Standards) (u : RuleGauge.Audit.Facts)
    (subs : List RuleGauge.Audit.Submission) (f : ReviewFile) (h : f.usedInternet = false) :
    reviewFileOK r u subs f = reviewFileOK r u subs { f with historyArchived := false } := by
  simp [reviewFileOK, h]

/-! ## 财库〔2026〕2号 二(三): finance department correction -/

/-- CK26002-016: a trigger fired (any of items 1-4) and the panel did not both start the
    review and ask for the written explanation required by 二(二). -/
@[legal_model] def reviewMissed (r : RuleGauge.Audit.Standards) (u : RuleGauge.Audit.Facts)
    (x : RuleGauge.Audit.Submission) (started explanationSought : Bool) : Bool :=
  (RuleGauge.Audit.flags r u x).code != 0 && !(started && explanationSought)

/-- Correction and expert liability follow when found in complaint handling or inspection. -/
@[legal_model] def correctionDue (foundInComplaintOrInspection missed : Bool) : Bool :=
  foundInComplaintOrInspection && missed

theorem noTriggerNoMiss (r : RuleGauge.Audit.Standards) (u : RuleGauge.Audit.Facts)
    (x : RuleGauge.Audit.Submission) (s e : Bool) (h : (RuleGauge.Audit.flags r u x).code = 0) :
    reviewMissed r u x s e = false := by simp [reviewMissed, h]

/-- Reverse check: a price below the ceiling share with no review started is a miss, and
    found in a complaint it requires correction. -/
theorem ceilingTriggerUnreviewed (r : RuleGauge.Audit.Standards) (u : RuleGauge.Audit.Facts)
    (x : RuleGauge.Audit.Submission) (e : Bool)
    (low : 100 * x.bid.price < r.capPct * r.ceiling) :
    correctionDue true (reviewMissed r u x false e) = true := by
  have : (RuleGauge.Audit.flags r u x).code ≠ 0 := by
    rw [RuleGauge.Audit.flag_encoding]
    simp [RuleGauge.Audit.flags, low]
  simp [correctionDue, reviewMissed, this]

theorem correctionNeedsFinding (m : Bool) : correctionDue false m = false := rfl

/-! ## 财库〔2026〕2号 三第1段: acceptance -/

/-- CK26002-017: acceptance checks every technical and every commercial requirement. -/
@[legal_model] def acceptanceCovers (technical commercial checked : List Nat) : Bool :=
  hasFields (technical ++ commercial) checked

/-- Winners whose price triggered the review: the purchaser's focus list. -/
@[legal_model] def focusSuppliers (r : RuleGauge.Audit.Standards) (u : RuleGauge.Audit.Facts)
    (winners : List RuleGauge.Audit.Submission) : List Nat :=
  (winners.filter fun x => (RuleGauge.Audit.flags r u x).code != 0).map (·.bid.id)

@[legal_model] structure Phase where
  accepted : Bool
  paid : Bool
  deriving Repr

/-- Phaseable projects (external finding) run at least two phases, and a paid phase has its
    own acceptance. -/
@[legal_model] def phasedOK (phaseable : Bool) (ps : List Phase) : Bool :=
  !phaseable || (decide (2 ≤ ps.length) && ps.all fun p => !p.paid || p.accepted)

theorem uncheckedCommercialFails (t c k : List Nat) (x : Nat) (hx : x ∈ c) (hk : x ∉ k) :
    acceptanceCovers t c k = false := by
  cases e : acceptanceCovers t c k with
  | false => rfl
  | true => exact absurd ((fieldsComplete _ _).mp e x (List.mem_append_right _ hx)) hk

theorem focus_iff (r : RuleGauge.Audit.Standards) (u : RuleGauge.Audit.Facts)
    (ws : List RuleGauge.Audit.Submission) (n : Nat) :
    n ∈ focusSuppliers r u ws ↔
      ∃ x ∈ ws, (RuleGauge.Audit.flags r u x).code ≠ 0 ∧ x.bid.id = n := by
  simp [focusSuppliers, and_assoc]

theorem paidUnacceptedFails (ps : List Phase) (p : Phase) (hp : p ∈ ps) (paid : p.paid = true)
    (no : p.accepted = false) : phasedOK true ps = false := by
  cases e : phasedOK true ps with
  | false => rfl
  | true =>
    simp [phasedOK, List.all_eq_true] at e
    have := e.2 p hp
    simp [paid, no] at this

theorem singlePhaseFails (p : Phase) : phasedOK true [p] = false := by simp [phasedOK]

/-! ## 财库〔2026〕2号 施行日期 -/

/-- CK26002-019: in force from 2026-02-01 (dates as YYYYMMDD). -/
@[legal_model] def effectiveOn (ymd : Nat) : Bool := decide (20260201 ≤ ymd)

/-- The notice does not say whether the announcement date or the review date decides.
    Both on the same side: that side; straddling the date: `none`. -/
@[legal_model] def noticeApplies (announced reviewed : Nat) : Option Bool :=
  if effectiveOn announced = effectiveOn reviewed then some (effectiveOn announced) else none

theorem straddleUndecided (a r : Nat) (ha : a < 20260201) (hr : 20260201 ≤ r) :
    noticeApplies a r = none := by
  simp [noticeApplies, effectiveOn, Nat.not_le.mpr ha, hr]

theorem sameSideDecided (a r : Nat) (ha : 20260201 ≤ a) (hr : 20260201 ≤ r) :
    noticeApplies a r = some true := by
  simp [noticeApplies, effectiveOn, ha, hr]

/-- `System.screen` sends an ordinary project dated before 2026-02-01 to the window check. -/
theorem screenBeforeEffective (p : RuleGauge.System.Project) (o : RuleGauge.System.ordinary p = true)
    (d : p.dateYMD < 20260201) : RuleGauge.System.screen p = .checkWindow := by
  simp [RuleGauge.System.screen, o, d]

/-- Anything `System.screen` passes beyond the window check is dated on or after 2026-02-01. -/
theorem screenPassedIsEffective (p : RuleGauge.System.Project)
    (h : RuleGauge.System.screen p ≠ .otherLaw) (w : RuleGauge.System.screen p ≠ .checkWindow) :
    effectiveOn p.dateYMD = true := by
  simp only [effectiveOn, decide_eq_true_eq]
  cases o : RuleGauge.System.ordinary p
  · exact absurd (by simp [RuleGauge.System.screen, o]) h
  · by_cases c : 20260201 ≤ p.dateYMD
    · exact c
    · exact absurd (screenBeforeEffective p o (by omega)) w

end RuleGauge.Formal.Tender

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Formal.Tender

@[legal_model] def ruleMOF87024 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 24, "条文"⟩,
      "招标文件售价应当按照弥补制作、邮寄成本的原则确定，不得以营利为目的，不得以招标采购金额作为确定招标文件售价的依据。"⟩
    methods := [.literal, .systematic]
    conclusion := "售价不超过制作加邮寄成本（超出即营利）；定价规则不得随采购金额变化，即使不超成本，按金额比例定价也违反"
    scopeNote := "仅剩判断：售价以外是否另有\"营利目的\"；制作、邮寄成本数额为外部输入" }
  (
    @RuleGauge.Formal.Tender.both,
    @RuleGauge.Formal.Tender.AmountBlind,
    @RuleGauge.Formal.Tender.CostCapped,
    @RuleGauge.Formal.Tender.SaleRule,
    @RuleGauge.Formal.Tender.salePriceOK)

@[legal_model] def ruleMOF87010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 10, "条文"⟩,
      "采购人应当对采购标的的市场技术或者服务水平、供应、价格等情况进行市场调查，根据调查情况、资产配置标准等科学、合理地确定采购需求，进行价格测算。"⟩
    methods := [.literal, .systematic]
    conclusion := "市场调查须覆盖技术或服务水平、供应、价格三项（“等”允许更多）；采购需求和价格测算都“根据调查情况”作出，日期不得早于调查完成日"
    scopeNote := "仅剩判断：市场调查是否充分、采购需求是否\"科学、合理\"、是否依据资产配置标准；需求确定与价格测算二者先后原文未定，未编" }
  (
    @RuleGauge.Formal.Tender.basedOn,
    @RuleGauge.Formal.Tender.namedTopics,
    @RuleGauge.Formal.Tender.demandWorkOK)

@[legal_model] def ruleMOF87004 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 4, "条文"⟩,
      "属于地方预算的政府采购项目,省、自治区、直辖市人民政府根据实际情况，可以确定分别适用于本行政区域省级、设区的市级、县级公开招标数额标准。"⟩
    methods := [.literal, .systematic]
    conclusion := "与政府采购法第27条衔接：中央预算取国务院数额，地方预算取本省数额；省可定统一数或省市县分级数，分级未填的层级不借用他级、不当作0；达到数额即应公开招标（与Route.approvalDue同一含本数口径）"
    scopeNote := "仅剩判断：无；各省是否分级及具体数额为省级政府外部输入，不代填；\"数额标准以上\"按第86条含本数" }
  (
    @RuleGauge.Formal.Tender.tenderStandard,
    @RuleGauge.Formal.Tender.publicTenderDue)

@[legal_model] def ruleMOF87006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 6, "条文"⟩,
      "采购人应当按照行政事业单位内部控制规范要求，建立健全本单位政府采购内部控制制度，在编制政府采购预算和实施计划、确定采购需求、组织采购活动、履约验收、答复询问质疑、配合投诉处理及监督检查等重点环节加强内部控制管理。采购人不得向供应商索要或者接受其给予的赠品、回扣或者与采购无关的其他商品、服务。"⟩
    methods := [.literal, .systematic]
    conclusion := "第2句：采购人向供应商索要或接受赠品、回扣、与采购无关的商品服务，任一索要或任一接受即违反，不需要两者兼有，后续行为不能补救，非供应商给予不在本条；合同标的本身不算"
    scopeNote := "仅剩判断：内控制度是否\"建立健全\"、七个重点环节是否\"加强\"内部控制管理" }
  (
    @RuleGauge.Formal.Tender.forbiddenAct,
    @RuleGauge.Formal.Tender.giftBanBreached)

@[legal_model] def ruleMOF87009 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 9, "条文"⟩,
      "未纳入集中采购目录的政府采购项目，采购人可以自行招标，也可以委托采购代理机构在委托的范围内代理招标。采购人自行组织开展招标活动的，应当符合下列条件：（一）有编制招标文件、组织招标的能力和条件；（二）有与采购项目专业性相适应的专业人员。"⟩
    methods := [.literal, .systematic]
    conclusion := "未纳入集中采购目录才适用本条（目录内转政府采购法第18条，返回待定）；自行招标须两项条件同时具备；委托代理时代理机构每一项行为都须在委托范围内，一项越界即违反"
    scopeNote := "仅剩判断：是否有编制招标文件、组织招标的\"能力和条件\"，专业人员是否与项目专业性\"相适应\"；委托范围取自委托合同（事实输入）" }
  @RuleGauge.Formal.Tender.organiserOK

@[legal_model] def ruleMOF87022 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 22, "条文"⟩,
      "采购人、采购代理机构一般不得要求投标人提供样品，仅凭书面方式不能准确描述采购需求或者需要对样品进行主观判断以确认是否满足采购需求等特殊情况除外。要求投标人提供样品的，应当在招标文件中明确规定样品制作的标准和要求、是否需要随样品提交相关检测报告、样品的评审方法以及评审标准。需要随样品提交检测报告的，还应当规定检测机构的要求、检测内容等。采购活动结束后，对于未中标人提供的样品，应当及时退还或者经未中标人同意后自行处理；对于中标人提供的样品，应当按照招标文件的规定进行保管、封存，并作为履约验收的参考。"⟩
    methods := [.literal, .systematic]
    conclusion := "无例外不得要求样品；要求样品须载明制作标准、是否需检测报告、评审方法、评审标准四项，需检测报告的再加检测机构要求和检测内容；未中标人样品退还或经同意自行处理，中标人样品保管封存作验收参考"
    scopeNote := "仅剩判断：\"仅凭书面方式不能准确描述采购需求\"或\"需要对样品进行主观判断\"的特殊情况、未中标人样品退还是否\"及时\"" }
  (
    @RuleGauge.Formal.Tender.sampleTerms,
    @RuleGauge.Formal.Tender.sampleRequestOK,
    @RuleGauge.Formal.Tender.sampleEndOK)

@[legal_model] def ruleMOF87025 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 25, "条文"⟩,
      "招标文件、资格预审文件的内容不得违反法律、行政法规、强制性标准、政府采购政策，或者违反公开透明、公平竞争、公正和诚实信用原则。有前款规定情形，影响潜在投标人投标或者资格预审结果的，采购人或者采购代理机构应当修改招标文件或者资格预审文件后重新招标。"⟩
    methods := [.literal, .systematic]
    conclusion := "文件违法违规且影响投标或资格预审结果的，先修改文件后重新招标；违规但无影响仍是缺陷但本条不要求重招；无违规时影响无意义；与第65条衔接：评标中发现违反国家有关强制性规定的（比本条第1款窄），经采购人或代理机构确认后修改重来，不看影响；只违反政府采购政策或四项原则的仍按本条要有影响"
    scopeNote := "仅剩判断：是否违反法律、行政法规、强制性标准、政府采购政策或四项原则，是否\"影响\"潜在投标人投标或资格预审结果"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 65, "条文"⟩,
      "评标委员会发现招标文件存在歧义、重大缺陷导致评标工作无法进行，或者招标文件内容违反国家有关强制性规定的，应当停止评标工作，与采购人或者采购代理机构沟通并作书面记录。采购人或者采购代理机构确认后，应当修改招标文件，重新组织采购活动。"⟩, .relatedProvision, "评标中发现文件歧义重大缺陷或违反强制性规定即停评、沟通并记录；采购人或代理机构确认后修改文件重新组织采购，与其他同时成立的事由并存时不丢；未确认时停在沟通记录"⟩] }
  (
    @RuleGauge.Formal.Tender.fileOutcome,
    @RuleGauge.Formal.Tender.retenderOrderOK,
    @RuleGauge.Formal.Tender.defectRestart)

@[legal_model] def ruleMOF87026 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 26, "条文"⟩,
      "采购人或者采购代理机构可以在招标文件提供期限截止后，组织已获取招标文件的潜在投标人现场考察或者召开开标前答疑会。组织现场考察或者召开答疑会的，应当在招标文件中载明，或者在招标文件提供期限截止后以书面形式通知所有获取招标文件的潜在投标人。"⟩
    methods := [.literal, .systematic]
    conclusion := "现场考察或答疑会须在招标文件提供期限截止后举行；招标文件载明，或截止后书面通知全部获取文件者，漏通知一家即违反；只组织已获取文件者参加"
    scopeNote := "仅剩判断：无；按日计时提供期限最后一日当天无法定先后，返回待定；书面通知送达为事实输入" }
  (
    @RuleGauge.Formal.Tender.afterSupply,
    @RuleGauge.Formal.Tender.visitNoticeOK,
    @RuleGauge.Formal.Tender.siteVisitOK)

@[legal_model] def ruleMOF87028 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 28, "条文"⟩,
      "投标截止时间前，采购人、采购代理机构和有关人员不得向他人透露已获取招标文件的潜在投标人的名称、数量以及可能影响公平竞争的有关招标投标的其他情况。"⟩
    methods := [.literal, .systematic]
    conclusion := "投标截止前透露已获取文件者名称或数量任一即违反；其他情况须可能影响公平竞争；截止后不在本条；与第18条衔接：顺延公告本身即表明获取者不足3家"
    scopeNote := "仅剩判断：\"有关人员\"的范围、其他情况是否\"可能影响公平竞争\"；第18条顺延公告与本条的关系原文未处理，只记录（extensionImpliesFewerThanThree）" }
  @RuleGauge.Formal.Tender.disclosureBreach

@[legal_model] def ruleMOF87018 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 18, "条文"⟩,
      "采购人或者采购代理机构应当按照招标公告、资格预审公告或者投标邀请书规定的时间、地点提供招标文件或者资格预审文件，提供期限自招标公告、资格预审公告发布之日起计算不得少于5个工作日。提供期限届满后，获取招标文件或者资格预审文件的潜在投标人不足3家的，可以顺延提供期限，并予公告。公开招标进行资格预审的，招标公告和资格预审公告可以合并发布，招标文件应当向所有通过资格预审的供应商提供。"⟩
    methods := [.literal, .systematic]
    conclusion := "工作日下限与不足三家延长公告"
    scopeNote := "仅剩判断：无；工作日日历外部给出；顺延多久原文未定，模型只要求不足3家且已公告；合并公告为可选" }
  @RuleGauge.Formal.Tender.extensionNoticeBreach

@[legal_model] def ruleMOF87030 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 30, "条文"⟩,
      "投标人，是指响应招标、参加投标竞争的法人、其他组织或者自然人。"⟩
    methods := [.literal, .systematic]
    conclusion := "投标人限于法人、其他组织、自然人三类且须已投标；只获取招标文件的是潜在投标人"
    scopeNote := "仅剩判断：无；主体类别与是否递交投标文件为事实输入" }
  @RuleGauge.Formal.Tender.isBidder

@[legal_model] def ruleMOF87032 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 32, "条文"⟩,
      "投标人应当按照招标文件的要求编制投标文件。投标文件应当对招标文件提出的要求和条件作出明确响应。"⟩
    methods := [.literal, .systematic]
    conclusion := "招标文件每一项要求和条件都须有响应，漏一项即不合格；多响应不影响"
    scopeNote := "仅剩判断：每项响应是否\"明确\"、是否按招标文件要求编制" }
  @RuleGauge.Formal.Tender.respondsToAll

@[legal_model] def ruleMOF87042 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 42, "条文"⟩,
      "开标过程应当由采购人或者采购代理机构负责记录，由参加开标的各投标人代表和相关工作人员签字确认后随采购文件一并存档。投标人代表对开标过程和开标记录有疑义，以及认为采购人、采购代理机构相关工作人员有需要回避的情形的，应当场提出询问或者回避申请。采购人、采购代理机构对投标人代表提出的询问或者回避申请应当及时处理。投标人未参加开标的，视同认可开标结果。"⟩
    methods := [.literal, .systematic]
    conclusion := "采购人或代理机构记录，到场投标人代表和工作人员全部签字后存档；开标期间当场提出的询问或回避申请须处理，开标结束后提出的不属本条；只有投了标而未到场者视同认可开标结果"
    scopeNote := "仅剩判断：询问或回避申请处理是否\"及时\"、回避理由是否成立；到场代表拒签如何处理本条未写" }
  (
    @RuleGauge.Formal.Tender.onSpot,
    @RuleGauge.Formal.Tender.openingRecordOK,
    @RuleGauge.Formal.Tender.deemedAccepts)

@[legal_model] def ruleMOF87050 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 50, "条文"⟩,
      "评标委员会应当对符合资格的投标人的投标文件进行符合性审查，以确定其是否满足招标文件的实质性要求。"⟩
    methods := [.literal, .systematic]
    conclusion := "只对资格审查合格者做符合性审查（不合格者不审）；须满足招标文件全部实质性要求，一项不满足即不能进入商务技术评估"
    scopeNote := "仅剩判断：哪些要求属\"实质性要求\"、投标文件是否满足"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 52, "条文"⟩,
      "评标委员会应当按照招标文件中规定的评标方法和标准，对符合性审查合格的投标文件进行商务和技术评估，综合比较与评价。"⟩, .relatedProvision, "只评估符合性审查合格的投标；评标方法须与招标文件一致，招标文件的标准全部适用且不得用文件未规定的标准（与实施条例第34条末句衔接）"⟩] }
  (
    @RuleGauge.Formal.Tender.conformityReview,
    @RuleGauge.Formal.Tender.assessable)

@[legal_model] def ruleMOF87052 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 52, "条文"⟩,
      "评标委员会应当按照招标文件中规定的评标方法和标准，对符合性审查合格的投标文件进行商务和技术评估，综合比较与评价。"⟩
    methods := [.literal, .systematic]
    conclusion := "只评估符合性审查合格的投标；评标方法须与招标文件一致，招标文件的标准全部适用且不得用文件未规定的标准（与实施条例第34条末句衔接）"
    scopeNote := "仅剩判断：商务和技术评估的具体评价（专家评分）" }
  @RuleGauge.Formal.Tender.assessmentFollowsFile

@[legal_model] def ruleMOF87066 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 66, "条文"⟩,
      "采购人、采购代理机构应当采取必要措施，保证评标在严格保密的情况下进行。除采购人代表、评标现场组织人员外，采购人的其他工作人员以及与评标工作无关的人员不得进入评标现场。有关人员对评标情况以及在评标过程中获悉的国家秘密、商业秘密负有保密责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "评标现场准入：评委、采购人代表、现场组织人员可进；采购人其他工作人员一律不得进入，与评标无关人员不得进入；有一人不得进入即违反"
    scopeNote := "仅剩判断：保密\"必要措施\"是否到位、保密范围；与评标相关但本条未点名的人员（如监督人员）可否进入原文未定，返回待定" }
  (
    @RuleGauge.Formal.Tender.mayEnter,
    @RuleGauge.Formal.Tender.roomOK)

@[legal_model] def ruleMOF87084 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 84, "条文"⟩,
      "本办法所称主管预算单位是指负有编制部门预算职责，向本级财政部门申报预算的国家机关、事业单位和团体组织。"⟩
    methods := [.literal, .systematic]
    conclusion := "主管预算单位须是国家机关、事业单位或团体组织，负有编制部门预算职责，并向本级财政部门申报预算；与第48条衔接：自行选定评审专家须经这样的单位同意"
    scopeNote := "仅剩判断：无；组织类别、是否编制部门预算、申报层级为事实输入；第48条\"技术复杂、专业性强\"归MOF87-048" }
  (
    @RuleGauge.Formal.Tender.isBudgetUnit,
    @RuleGauge.Formal.Tender.selfChosenExpertsOK)

@[legal_model] def ruleCK26002003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 1, "一第2段"⟩,
      "采购人要综合考虑技术、成本效益、促进竞争等因素，按照专业类型和专业领域，合理设置采购包。采购人可以引入全生命周期成本理念，在采购文件中要求供应商对约定期限内的运营、维护、升级，专用耗材，处置报废等费用进行报价，作为评审因素，并在采购合同中明确，供应商应当在约定期限内以不高于其报价的价格向采购人提供专用耗材或者相关服务。采购项目采用综合评分法的，应当按照相关规定科学合理确定价格、技术、商务等因素的分值和权重。"⟩
    methods := [.literal, .systematic]
    conclusion := "采购文件要求全生命周期报价的，约定期限内（含首末日）供应商提供专用耗材或相关服务的价格不得高于其报价；期限外不受本句约束；未约定的不产生本句义务；要求报价的每个全生命周期费用项都已报价、列为评审因素，合同写明期限和不高于报价的价格；分值权重合计100，且按适用的规定：公开招标按87号令第55条下限（货物30、服务10），竞争性磋商按财库〔2014〕214号第24条区间（货物30–60、服务10–30，经本级财政部门同意的例外除外），执行统一定价或固定价格的项目价格不列为评审因素（权重须为0）"
    scopeNote := "仅剩判断：采购包是否按专业类型和领域合理设置、是否引入全生命周期成本（“可以”）、项目是否属固定价格/统一定价或214号第三条第三项情形、价格技术商务分值权重在上述区间内是否科学合理；约定期限含首末日为解释选择；214号原文取自上海市发改委转载件" }
  @RuleGauge.Formal.Tender.lifecycleChargeOK

@[legal_model] def ruleCK26002004 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 1, "一第3段"⟩,
      "采购人应当重点加强对信息化建设项目和耗材使用量大的复印、打印、实验、医疗等仪器设备采购项目的管理。对于信息化建设项目，采购人应当要求供应商严格落实相关开放性、兼容性标准和规范要求，按合同约定提供服务；在系统运行过程中，供应商不得在国家规定和合同约定之外以任何名义向相关服务对象收取费用。"⟩
    methods := [.literal, .systematic]
    conclusion := "信息化项目系统运行中，供应商收费须有国家规定或合同约定依据，换个名目不改变结论，无依据一项即违反；信息化项目：采购文件要求开放性兼容性标准、供应商按合同约定履约（接 performedAt 的供应商义务）、向服务对象收费须有依据"
    scopeNote := "仅剩判断：是否属信息化建设项目或耗材使用量大的仪器设备项目、“重点加强管理”的内容、开放性兼容性标准是否落实（标准内容外部）、收费对象是否属“相关服务对象”；旧 infoChargesOK 把所有收费都当作向服务对象收取，userChargeOK 区分付费人" }
  (
    @RuleGauge.Formal.Tender.chargeOK,
    @RuleGauge.Formal.Tender.infoChargesOK)

@[legal_model] def ruleCK26002011 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(一)末句"⟩,
      "相关法律法规对供应商报价有规定的，从其规定。"⟩
    methods := [.literal, .systematic]
    conclusion := "相关法律法规对报价另有规定时，其结论取代2号的审查结果；没有时沿用2号分类"
    scopeNote := "仅剩判断：哪些法律法规对供应商报价另有规定、按其规定得出的结论" }
  @RuleGauge.Formal.Tender.governingVerdict

@[legal_model] def ruleCK26002015 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(二)第4段"⟩,
      "异常低价投标（响应）审查的启动原因、审查意见和审查结果应当在评审报告中记录，并随供应商提供的相关书面说明及证明材料，以及评审委员会有关互联网浏览、查询历史一并归档。"⟩
    methods := [.literal, .systematic]
    conclusion := "每个触发审查的供应商在评审报告中有记录，记录的启动原因须与实际触发的项目一致，并有审查意见和审结结果；供应商提供的书面说明全部归档；用过互联网查询的须归档浏览查询历史；证明材料也须归档"
    scopeNote := "仅剩判断：记录内容是否真实、互联网浏览查询历史是否完整；启动原因要求与触发项完全一致为解释选择" }
  (
    @RuleGauge.Formal.Tender.entryMatches,
    @RuleGauge.Formal.Tender.reviewFileOK)

@[legal_model] def ruleCK26002016 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(三)"⟩,
      "（三）各级财政部门应当加强对评审专家的指导和监管，进一步压实评审专家的责任。财政部门在投诉处理、监督检查中发现评审委员会未按规定对异常低价开展审查的，依法予以纠正并追究评审专家的法律责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "有任一启动情形而评审委员会未启动审查或未要求书面说明，即属未按规定审查；须在投诉处理或监督检查中发现，财政部门才纠正并追究评审专家责任；未按规定审查另含：未触发却按异常低价作无效、说明期限未到即作无效、未提供材料却认定合理"
    scopeNote := "仅剩判断：合理性结论本身是否正确、给予时间是否合理；追究评审专家法律责任的具体内容在实施条例等处，本行不接入" }
  (
    @RuleGauge.Formal.Tender.reviewMissed,
    @RuleGauge.Formal.Tender.correctionDue)

@[legal_model] def ruleCK26002017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 3, "三第1段"⟩,
      "采购人应当落实履约验收责任，依法组织履约验收工作，验收内容要包括每一项技术和商务要求的履约情况。对报价触发异常低价投标（响应）审查程序后仍中标（成交）的供应商，采购人要重点关注其履约承诺、实际履约情况等。对可以分期实施的采购项目，实行分期考核、分期验收、分期支付，及时掌握供应商履约进展。如供应商中标（成交）后无正当理由拒不签订政府采购合同的，依法予以处理；如供应商不履行合同或者未按合同约定履行合同导致验收不合格的，采购人应当依法追究其违约责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "验收须逐项覆盖全部技术和商务要求；触发审查后仍中标的供应商列入重点关注名单；可分期实施的项目至少分两期，每期付款须有该期验收，且逐期支付（已验收的前一期未付而后一期已付即为一次性支付，不合规）；每期须考核；无正当理由拒签须处理；供应商原因验收不合格须追责"
    scopeNote := "仅剩判断：是否“可以分期实施”、拒签有无正当理由、验收不合格是否因供应商不履行或未按约履行、重点关注的方式；每期先验后付的时间先后原文未写；某笔付款的金额是否属于本期（金额未建模）" }
  (
    @RuleGauge.Formal.Tender.acceptanceCovers,
    @RuleGauge.Formal.Tender.focusSuppliers,
    @RuleGauge.Formal.Tender.phasedOK)

@[legal_model] def ruleCK26002019 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 3, "施行日期"⟩,
      "本通知自2026年2月1日起施行。"⟩
    methods := [.literal, .systematic]
    conclusion := "自2026年2月1日起施行；公告日与评审日在同一侧时可判，跨施行日返回待定；System.screen对施行前日期一律转人工窗口检查"
    scopeNote := "仅剩判断：以公告日还是评审日判断是否适用（原文未明，跨施行日返回待定）" }
  (
    @RuleGauge.Formal.Tender.effectiveOn,
    @RuleGauge.Formal.Tender.noticeApplies)

end RuleGauge.Sources.Formal.Tender

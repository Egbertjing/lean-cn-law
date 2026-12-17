-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.Contract

/-! Third-tier rows of the contract table (data/government_procurement/coverage.csv) that were
only tick lists. Each definition below carries the countable part of its article:
issuers, recipients, amounts, days, orderings and the article's links to its
neighbours. Discretionary findings ("及时", "合理", "倾向性") stay external Boolean inputs.
Day arguments are ordinals on one already normalised axis; `dateKey` is `yyyymmdd`. -/
namespace RuleGauge.Formal.Contract

open RuleGauge.Fulfil (panelOK tenderContent TenderItem)

/-! ## Who issues a rule (GPL-045, GPR-032, GPR-039, GPR-047) -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Level where
  | national | provincial | lower
  deriving DecidableEq, Repr

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Body where
  | finance | other
  deriving DecidableEq, Repr

/-- Issuer of a rule, standard text or exception: government level, lead body, and
whether it was made jointly with State Council departments ("会同国务院有关部门").
Whether a real document has these properties is external evidence. -/
@[legal_model] structure Issuer where
  level : Level
  lead : Body
  jointWithStateCouncilDepts : Bool
  deriving DecidableEq, Repr

/-- "国务院财政部门" alone suffices: GPR-032 (tender standard text) and GPR-039
(exceptions to random expert draw). -/
@[legal_model] def byNationalFinance (i : Issuer) : Bool := decide (i.level = .national ∧ i.lead = .finance)

/-- GPL-045 (mandatory contract clauses) and GPR-047 (contract standard text): the State
Council finance department acting jointly with State Council departments. -/
@[legal_model] def jointNationalFinance (i : Issuer) : Bool := byNationalFinance i && i.jointWithStateCouncilDepts

theorem joint_is_national (i : Issuer) (h : jointNationalFinance i = true) :
    byNationalFinance i = true := by
  simp only [jointNationalFinance, Bool.and_eq_true] at h
  exact h.1

/-- A provincial or lower body never satisfies either issuer test. -/
theorem local_issuer_never (i : Issuer) (h : i.level ≠ .national) :
    byNationalFinance i = false ∧ jointNationalFinance i = false := by
  simp [jointNationalFinance, byNationalFinance, h]

/-- GPR-032 versus GPR-047: the finance ministry alone may set the tender standard text
but not the contract standard text (nor GPL-045 mandatory clauses). 这只是本项目两个定义
（`byNationalFinance`、`jointNationalFinance`）的计算结果，不涉及任何真实文件，不证明87号令
第72条或其他文件与法第45条有冲突（r3 第12节）；某份文件是否"会同国务院有关部门"制定是外部事实。 -/
theorem tender_vs_contract_issuer :
    byNationalFinance ⟨.national, .finance, false⟩ = true ∧
    jointNationalFinance ⟨.national, .finance, false⟩ = false ∧
    jointNationalFinance ⟨.national, .finance, true⟩ = true := by decide

/-! ## GPL-045 mandatory contract clauses -/

/-- GPL-045: clauses a contract must contain are those prescribed by a rule issued by the
State Council finance department jointly with State Council departments. `rule` is a
claimed rule (issuer, clause ids). With no rule, or a rule from a wrong issuer, the article
yields no clause list: `none` (待人工), never a pass. -/
@[legal_model] def mandatoryClausesCheck (rule : Option (Issuer × List Nat)) (contract : List Nat) :
    Option Bool :=
  match rule with
  | none => none
  | some (i, req) => if jointNationalFinance i then some (req.all contract.contains) else none

theorem mandatory_iff (i : Issuer) (req contract : List Nat) (hi : jointNationalFinance i = true) :
    mandatoryClausesCheck (some (i, req)) contract = some true ↔ ∀ c ∈ req, c ∈ contract := by
  simp [mandatoryClausesCheck, hi]

/-- Reverse test: one prescribed clause missing fails. -/
theorem mandatory_missing (i : Issuer) (req contract : List Nat) (c : Nat)
    (hi : jointNationalFinance i = true) (hc : c ∈ req) (hm : c ∉ contract) :
    mandatoryClausesCheck (some (i, req)) contract = some false := by
  simp only [mandatoryClausesCheck, hi, ite_true, Option.some.injEq, List.all_eq_false]
  exact ⟨c, hc, by simp [hm]⟩

/-- A clause list issued by the finance ministry alone is not a GPL-045 rule. -/
theorem finance_alone_no_mandate (req contract : List Nat) :
    mandatoryClausesCheck (some (⟨.national, .finance, false⟩, req)) contract = none := by
  simp [mandatoryClausesCheck, jointNationalFinance, byNationalFinance]

/-- Adding clauses never breaks compliance. -/
theorem mandatory_monotone (r : Option (Issuer × List Nat)) (a b : List Nat)
    (sub : ∀ c ∈ a, c ∈ b) (h : mandatoryClausesCheck r a = some true) :
    mandatoryClausesCheck r b = some true := by
  match r with
  | none => simp [mandatoryClausesCheck] at h
  | some (i, req) =>
    cases hi : jointNationalFinance i
    · simp [mandatoryClausesCheck, hi] at h
    · rw [mandatory_iff i req a hi] at h
      exact (mandatory_iff i req b hi).mpr fun c hc => sub c (h c hc)

/-- How a clause list issued by the finance ministry alone (e.g. MOF87-072) stands under
GPL-045 (律师核对清单第53条). `ownRuleOnly` = it binds only as a rule of its own (checked under
its own article) and is no GPL-045 list, so GPL-045 adds no duty; `countsAs45` = treat it as the
GPL-045 list; `pending` = the old `none` (待人工). -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive NonJoint45 where
  | ownRuleOnly | countsAs45 | pending
  deriving DecidableEq, Repr

/-- GPL-045 check with a reading for a rule issued by the finance ministry alone. Joint rules,
missing rules and local rules behave as in `mandatoryClausesCheck`. -/
-- 建议口径（律师清单第53条，待律师确认）：财政部单独制定的条款清单（87号令第72条）不是法第45条要求的"会同"清单，按法第45条不产生额外义务，第72条只按87号令本身的效力约束招标项目合同（文义：第45条明写"会同国务院有关部门"）；另一读法：`reading := .countsAs45` 或 `.pending`
@[legal_model] def clauses45 (rule : Option (Issuer × List Nat)) (contract : List Nat)
    (reading : NonJoint45 := .ownRuleOnly) : Option Bool :=
  match rule with
  | some (i, req) =>
    if byNationalFinance i && !i.jointWithStateCouncilDepts then
      match reading with
      | .ownRuleOnly => some true
      | .countsAs45 => some (req.all contract.contains)
      | .pending => none
    else mandatoryClausesCheck rule contract
  | none => mandatoryClausesCheck rule contract

/-! ## GPR-047 contract standard text -/

/-- GPR-047: a contract standard text counts as one only if made by the State Council
finance department jointly with State Council departments. When one exists the contract
text must use it (the use duty itself is `Fulfil.textOK`'s `standardExists`). -/
@[legal_model] def contractTextUse (standard : Option Issuer) (used : Bool) : Bool :=
  !(standard.any jointNationalFinance) || used

theorem contract_standard_binds (i : Issuer) (hi : jointNationalFinance i = true) :
    contractTextUse (some i) false = false := by
  simp [contractTextUse, hi]

/-- A text from the finance ministry alone, or from a province, does not trigger the
GPR-047 use duty (it may still bind under other rules, outside this article). -/
theorem nonjoint_text_no_duty :
    contractTextUse (some ⟨.national, .finance, false⟩) false = true ∧
    contractTextUse (some ⟨.provincial, .finance, true⟩) false = true := by decide

/-! ## GPR-032 tender documents -/

@[legal_model] def listedTenderItems : List TenderItem :=
  RuleGauge.Fulfil.tenderItems.expected

/-- GPR-032: a tender standard text made by the State Council finance department must be
used when it exists; the tender document must contain the seven listed items
(商务条件、采购需求、资格条件、报价要求、评标方法、评标标准、拟签订的合同文本). "等" makes
the list a floor: extra items never hurt. -/
@[legal_model] def tenderDocOK (standard : Option Issuer) (usedStandard : Bool) (items : List TenderItem) :
    Bool :=
  (!(standard.any byNationalFinance) || usedStandard) && listedTenderItems.all items.contains

/-- With a national finance standard that is used, this is the older `tenderContent`. -/
theorem tenderDoc_legacy (i : Issuer) (hi : byNationalFinance i = true) (items : List TenderItem) :
    tenderDocOK (some i) true items = tenderContent true items := by
  simp [tenderDocOK, tenderContent, listedTenderItems, hi]

/-- Reverse test for the old reading (review_rest_07_08 存疑 3): with no national standard
text, `tenderContent false` failed every document; `tenderDocOK` judges only the items. -/
theorem no_standard_no_duty (items : List TenderItem) :
    tenderDocOK none false items = tenderContent true items ∧ tenderContent false items = false := by
  simp [tenderDocOK, tenderContent, listedTenderItems]

theorem tender_item_missing (s : Option Issuer) (u : Bool) (items : List TenderItem)
    (t : TenderItem) (listed : t ∈ listedTenderItems) (absent : t ∉ items) :
    tenderDocOK s u items = false := by
  simp only [tenderDocOK, Bool.and_eq_false_iff]
  right
  simp only [List.all_eq_false]
  exact ⟨t, listed, by simpa using absent⟩

theorem tender_items_monotone (s : Option Issuer) (u : Bool) (a b : List TenderItem)
    (sub : ∀ t ∈ a, t ∈ b) (h : tenderDocOK s u a = true) : tenderDocOK s u b = true := by
  simp only [tenderDocOK, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨h.1, fun t ht => by simpa using sub t (by simpa using h.2 t ht)⟩

/-- A provincial template does not create the GPR-032 duty. -/
theorem local_template_no_duty (items : List TenderItem) :
    tenderDocOK (some ⟨.provincial, .finance, false⟩) false items = tenderDocOK none false items := by
  simp [tenderDocOK, byNationalFinance]

/-! ## GPL-033, GPR-029, GPR-030 budget chain -/

@[legal_model] structure BudgetLine where
  project : Nat
  year : Nat
  funds : Option Nat
  deriving DecidableEq, Repr

/-- GPL-033 submission. `dutyHolder`: the unit bears the duty to compile a department
budget (MOF87-084 主管预算单位), external. Levels are government-tier ids. -/
@[legal_model] structure BudgetSubmission where
  dutyHolder : Bool
  compiledInYear : Nat
  budgetYear : Nat
  unitLevel : Nat
  recipientLevel : Nat
  recipientIsFinance : Bool
  lines : List BudgetLine
  deriving Repr

/-- GPL-033 第一句: when compiling next fiscal year's department budget, list that year's
procurement projects with their fund budgets, and send them to the finance department of
the same level. `planned` are the unit's procurement projects for `budgetYear` (external).
The approval sentence refers to budget-law powers and is not modelled. -/
@[legal_model] def procurementListed (s : BudgetSubmission) (planned : List Nat) : Bool :=
  s.dutyHolder && decide (s.budgetYear = s.compiledInYear + 1) && s.recipientIsFinance &&
    decide (s.recipientLevel = s.unitLevel) &&
    planned.all (fun p => s.lines.any fun l => l.project == p && l.funds.isSome) &&
    s.lines.all (fun l => l.year == s.budgetYear)

theorem listed_project_has_funds (s : BudgetSubmission) (planned : List Nat)
    (h : procurementListed s planned = true) (p : Nat) (hp : p ∈ planned) :
    ∃ l ∈ s.lines, l.project = p ∧ l.funds.isSome = true := by
  simp only [procurementListed, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    beq_iff_eq] at h
  obtain ⟨l, hl, e, f⟩ := h.1.2 p hp
  exact ⟨l, hl, e, f⟩

/-- Reverse test: a procurement project left out of the budget fails. -/
theorem omitted_project_fails (s : BudgetSubmission) (planned : List Nat) (p : Nat)
    (hp : p ∈ planned) (miss : ∀ l ∈ s.lines, l.project ≠ p) :
    procurementListed s planned = false := by
  cases h : procurementListed s planned
  · rfl
  · obtain ⟨l, hl, e, _⟩ := listed_project_has_funds s planned h p hp
    exact absurd e (miss l hl)

/-- Sending to another level's finance department, or compiling for the current year,
fails. -/
theorem wrong_level_or_year (s : BudgetSubmission) (planned : List Nat)
    (h : s.recipientLevel ≠ s.unitLevel ∨ s.budgetYear ≠ s.compiledInYear + 1) :
    procurementListed s planned = false := by
  rcases h with h | h <;> simp [procurementListed, h]

/-- Fewer planned projects is never harder. -/
theorem listed_antitone (s : BudgetSubmission) (a b : List Nat) (sub : ∀ p ∈ a, p ∈ b)
    (h : procurementListed s b = true) : procurementListed s a = true := by
  simp only [procurementListed, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨⟨h.1.1, fun p hp => h.1.2 p (sub p hp)⟩, h.2⟩

/-- One procurement project in the implementation plan. `line` names the approved
department-budget line it draws on; `inCatalogue` is the central-catalogue finding. -/
@[legal_model] structure PlanEntry where
  id : Nat
  line : Nat
  amount : Nat
  inCatalogue : Bool
  centralised : Bool
  deriving DecidableEq, Repr

@[legal_model] def lineTotal (entries : List PlanEntry) (line : Nat) : Nat :=
  ((entries.filter (fun e => e.line == line)).map PlanEntry.amount).sum

@[legal_model] def approvedFor (approved : List (Nat × Nat)) (line : Nat) : Option Nat :=
  (approved.find? (fun a => a.1 == line)).map Prod.snd

/-- GPR-029 "根据已批复的部门预算编制" read with GPL-006: every entry draws on an approved
line, and all entries on one line together stay within it. -/
@[legal_model] def withinApproved (approved : List (Nat × Nat)) (entries : List PlanEntry) : Bool :=
  entries.all fun e => match approvedFor approved e.line with
    | none => false
    | some a => decide (lineTotal entries e.line ≤ a)

/-- GPR-029: plan within the approved budget, catalogue items organised centrally
(GPL-007 "纳入集中采购目录的…应当实行集中采购"), filed with the same-level finance
department. Threshold classification and the catalogue contents are external. -/
@[legal_model] def implementationPlanOK (approved : List (Nat × Nat)) (entries : List PlanEntry)
    (unitLevel filedLevel : Nat) (filedWithFinance : Bool) : Bool :=
  withinApproved approved entries && entries.all (fun e => !e.inCatalogue || e.centralised) &&
    filedWithFinance && decide (filedLevel = unitLevel)

theorem amount_le_lineTotal (entries : List PlanEntry) (e : PlanEntry) (h : e ∈ entries) :
    e.amount ≤ lineTotal entries e.line := by
  induction entries with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [lineTotal]
    · have := ih h
      by_cases hx : (x.line == e.line) = true
      · simp only [lineTotal] at this ⊢
        simp [hx]
        omega
      · simp only [lineTotal] at this ⊢
        simp [hx]
        exact this

theorem entry_within (approved : List (Nat × Nat)) (entries : List PlanEntry)
    (h : withinApproved approved entries = true) (e : PlanEntry) (he : e ∈ entries) :
    ∃ a, approvedFor approved e.line = some a ∧ lineTotal entries e.line ≤ a ∧ e.amount ≤ a := by
  simp only [withinApproved, List.all_eq_true] at h
  have := h e he
  cases hx : approvedFor approved e.line with
  | none => simp [hx] at this
  | some a =>
    simp [hx] at this
    exact ⟨a, rfl, this, Nat.le_trans (amount_le_lineTotal entries e he) this⟩

/-- Reverse test (split attack): two entries each under the approved 100 but 120 in
total fail; one entry not on any approved line fails. -/
theorem plan_split_fails :
    withinApproved [(1, 100)] [⟨1,1,60,false,false⟩, ⟨2,1,60,false,false⟩] = false ∧
    withinApproved [(1, 100)] [⟨1,1,60,false,false⟩, ⟨2,1,40,false,false⟩] = true ∧
    withinApproved [(1, 100)] [⟨1,2,1,false,false⟩] = false := by decide

theorem catalogue_needs_central (approved : List (Nat × Nat)) (entries : List PlanEntry)
    (u f : Nat) (w : Bool) (e : PlanEntry) (he : e ∈ entries) (cat : e.inCatalogue = true)
    (dec : e.centralised = false) : implementationPlanOK approved entries u f w = false := by
  cases h : implementationPlanOK approved entries u f w
  · rfl
  · simp only [implementationPlanOK, Bool.and_eq_true, List.all_eq_true] at h
    have := h.1.1.2 e he
    simp [cat, dec] at this

theorem plan_filed_same_level (approved : List (Nat × Nat)) (entries : List PlanEntry)
    (u f : Nat) (w : Bool) (h : implementationPlanOK approved entries u f w = true) :
    w = true ∧ f = u := by
  simp only [implementationPlanOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.2, h.2⟩

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive DocKind where
  | tender | negotiation | inquiry | soleSource | other
  deriving DecidableEq, Repr

/-- GPR-030 names exactly three documents: 招标文件、谈判文件、询价通知书. -/
@[legal_model] def budgetDisclosureRequired : DocKind → Bool
  | .tender | .negotiation | .inquiry => true
  | _ => false

/-- GPR-030: the document states the project's budget amount (the plan entry's amount). -/
@[legal_model] def budgetDisclosed (k : DocKind) (disclosed : Option Nat) (projectBudget : Nat) : Bool :=
  !budgetDisclosureRequired k || disclosed == some projectBudget

theorem disclosed_iff (k : DocKind) (hk : budgetDisclosureRequired k = true) (d : Option Nat)
    (b : Nat) : budgetDisclosed k d b = true ↔ d = some b := by
  simp [budgetDisclosed, hk]

/-- Reverse test: omitted or misstated amounts fail; single-source documents are outside
this article. -/
theorem disclosure_cases :
    budgetDisclosed .tender none 100 = false ∧ budgetDisclosed .inquiry (some 90) 100 = false ∧
    budgetDisclosed .negotiation (some 100) 100 = true ∧
    budgetDisclosed .soleSource none 100 = true := by decide

/-- GPR-029 → GPR-030 → GPL-006: a disclosed budget of a plan entry never exceeds the
approved budget line it draws on. -/
theorem disclosed_within_approved (approved : List (Nat × Nat)) (entries : List PlanEntry)
    (plan : withinApproved approved entries = true) (e : PlanEntry) (he : e ∈ entries)
    (k : DocKind) (hk : budgetDisclosureRequired k = true) (d : Option Nat)
    (doc : budgetDisclosed k d e.amount = true) :
    ∃ x a, d = some x ∧ approvedFor approved e.line = some a ∧ x ≤ a := by
  obtain ⟨a, ha, -, hle⟩ := entry_within approved entries plan e he
  exact ⟨e.amount, a, (disclosed_iff k hk d e.amount).mp doc, ha, hle⟩

/-! ## GPR-035 design or solution by majority vote -/

/-- `tally` pairs a supplier with the panel's yes votes for recommending its design. -/
@[legal_model] structure DesignRound where
  members : Nat
  participants : List Nat
  negotiationEnd : Nat
  voteDay : Nat
  tally : List (Nat × Nat)
  asked : List Nat
  deriving Repr

/-- "少数服从多数": more than half of the panel. -/
@[legal_model] def majority (members yes : Nat) : Bool := decide (members < 2 * yes)

@[legal_model] def recommended (r : DesignRound) : List Nat :=
  ((r.tally.filter fun p => majority r.members p.2).map Prod.fst).eraseDups

/-- GPR-035: when final designs are needed (`needed`, external), after negotiation ends the
panel recommends by majority at least three suppliers among those negotiated, and asks
exactly them for final quotes. -/
@[legal_model] def designRoundOK (needed : Bool) (r : DesignRound) : Bool :=
  !needed || (decide (r.negotiationEnd ≤ r.voteDay) && decide (r.tally.map Prod.fst).Nodup &&
    r.tally.all (fun p => r.participants.contains p.1 && decide (p.2 ≤ r.members)) &&
    decide (3 ≤ (recommended r).length) &&
    r.asked.all (recommended r).contains && (recommended r).all r.asked.contains)

/-- Final quotes counted: from asked suppliers, by the set time. -/
@[legal_model] def finalQuotes (deadline : Nat) (asked : List Nat) (quotes : List (Nat × Nat)) :
    List (Nat × Nat) :=
  quotes.filter fun q => asked.contains q.1 && decide (q.2 ≤ deadline)

/-- With an odd panel (GPL-038), every vote is decided: exactly one side has a majority. -/
theorem odd_no_tie (n y : Nat) (odd : n % 2 = 1) (hy : y ≤ n) :
    majority n y = true ↔ majority n (n - y) = false := by
  simp [majority]
  omega

theorem majority_mono (n y z : Nat) (h : y ≤ z) (m : majority n y = true) :
    majority n z = true := by
  simp [majority] at *
  omega

/-- Exactly half is not a majority. -/
theorem half_not_majority (y : Nat) : majority (2 * y) y = false := by simp [majority]

theorem design_floor (r : DesignRound) (h : designRoundOK true r = true) :
    r.negotiationEnd ≤ r.voteDay ∧ 3 ≤ (recommended r).length ∧
      ∀ x ∈ r.asked, x ∈ recommended r := by
  simp only [designRoundOK, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at h
  exact ⟨h.1.1.1.1.1, h.1.1.2, h.1.2⟩

/-- Reverse tests: only two suppliers reach a majority; a vote before negotiation ends. -/
theorem design_rejections :
    designRoundOK true ⟨5, [1,2,3], 0, 1, [(1,3),(2,3),(3,2)], [1,2]⟩ = false ∧
    designRoundOK true ⟨5, [1,2,3], 2, 1, [(1,3),(2,3),(3,3)], [1,2,3]⟩ = false ∧
    designRoundOK true ⟨5, [1,2,3], 0, 1, [(1,3),(2,3),(3,3)], [1,2,3]⟩ = true := by decide

/-- GPR-035 versus GPL-038(五): on this path a negotiated supplier who was not
recommended is not asked for a final quote, while GPL-038(五) asks "所有参加谈判的供应商". -/
theorem narrower_than_gpl38 :
    let r : DesignRound := ⟨5, [1,2,3,4], 0, 1, [(1,3),(2,3),(3,4),(4,1)], [1,2,3]⟩
    designRoundOK true r = true ∧ 4 ∈ r.participants ∧ 4 ∉ r.asked := by decide

/-- Who must be asked for a final quote on the GPR-035 path (律师核对清单第54条).
`allParticipants` = GPL-038(五) "所有参加谈判的供应商"; `recommendedOnly` = GPR-035 as in
`designRoundOK`. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive FinalQuote38 where
  | allParticipants | recommendedOnly
  deriving DecidableEq, Repr

/-- GPR-035 round judged with a reading of who is asked for final quotes. Under
`allParticipants` the vote conditions of GPR-035 stay, but the asked list must be exactly the
negotiated suppliers. -/
-- 建议口径（律师清单第54条，待律师确认）：设计方案投票推荐之后，仍要请所有参加谈判的供应商最后报价（法第38条（五）是上位法，条例第35条不能把范围收窄到被推荐的3家）；另一读法：`reading := .recommendedOnly`（即 `designRoundOK`）
@[legal_model] def designRound38 (needed : Bool) (r : DesignRound)
    (reading : FinalQuote38 := .allParticipants) : Bool :=
  match reading with
  | .recommendedOnly => designRoundOK needed r
  | .allParticipants =>
    !needed || (decide (r.negotiationEnd ≤ r.voteDay) && decide (r.tally.map Prod.fst).Nodup &&
      r.tally.all (fun p => r.participants.contains p.1 && decide (p.2 ≤ r.members)) &&
      decide (3 ≤ (recommended r).length) &&
      r.asked.all r.participants.contains && r.participants.all r.asked.contains)

theorem late_quote_dropped (deadline : Nat) (asked : List Nat) (quotes : List (Nat × Nat))
    (q : Nat × Nat) (late : deadline < q.2) : q ∉ finalQuotes deadline asked quotes := by
  simp [finalQuotes]
  intro _ _
  omega

/-! ## GPR-039 expert draw -/

/-- One expert seat. A non-random pick must invoke an exception made by the State Council
finance department whose conditions are met (`exceptionMet`, external; e.g. MOF87-048
第二款 needs the competent budget unit's consent). -/
@[legal_model] structure ExpertPick where
  id : Nat
  fromRoster : Bool
  random : Bool
  exception : Option Issuer
  exceptionMet : Bool
  deriving Repr

@[legal_model] def pickOK (p : ExpertPick) : Bool :=
  (p.fromRoster && p.random) || (p.exception.any byNationalFinance && p.exceptionMet)

/-- GPR-039 with the general panel of GPL-038/040: the experts counted are distinct and
each one was properly drawn. -/
@[legal_model] def expertsDrawnOK (members : Nat) (picks : List ExpertPick) : Bool :=
  panelOK members picks.length && decide (picks.map ExpertPick.id).Nodup && picks.all pickOK

theorem drawn_each (m : Nat) (picks : List ExpertPick) (h : expertsDrawnOK m picks = true) :
    ∀ p ∈ picks, pickOK p = true := by
  simp only [expertsDrawnOK, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2

/-- An exception made by a province does not license a hand-picked expert. -/
theorem local_exception_fails (i : Nat) (lvl : Level) (hl : lvl ≠ .national) (met : Bool) :
    pickOK ⟨i, true, false, some ⟨lvl, .finance, false⟩, met⟩ = false := by
  cases lvl <;> simp_all [pickOK, byNationalFinance]

/-- Reverse test: a 3-member panel with 2 experts passes the head count, but one
hand-picked expert without a valid exception fails the draw. -/
theorem handpicked_breaks_panel :
    panelOK 3 2 = true ∧
    expertsDrawnOK 3 [⟨1,true,true,none,false⟩, ⟨2,true,true,none,false⟩] = true ∧
    expertsDrawnOK 3 [⟨1,true,true,none,false⟩, ⟨2,false,false,none,false⟩] = false ∧
    expertsDrawnOK 3 [⟨1,true,true,none,false⟩,
      ⟨2,false,false,some ⟨.national,.finance,false⟩,true⟩] = true := by decide

/-! ## GPR-040 confidentiality and reports -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive PanelKind where
  | tenderCommittee | negotiation | inquiry | other
  deriving DecidableEq, Repr

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Recipient where
  | finance | supervision | otherAuthority | buyer | agent
  deriving DecidableEq, Repr

/-- GPR-040 第二句 names 评标委员会、竞争性谈判小组、询价小组 only. -/
@[legal_model] def gpr40Panel : PanelKind → Bool
  | .other => false
  | _ => true

/-- GPR-040 第二句: an offence found in review (行贿、虚假材料、串通等) goes to the finance
department. `timely` is the external "及时" finding. -/
@[legal_model] def offenceReportOK (k : PanelKind) (found : Bool) (to : List Recipient) (timely : Bool) : Bool :=
  !gpr40Panel k || !found || (to.contains .finance && timely)

/-- GPR-040 第三句: illegal interference goes to 财政、监察等部门. -/
@[legal_model] def interferenceReportOK (interfered : Bool) (to : List Recipient) (timely : Bool) : Bool :=
  !interfered ||
    (to.any (fun r => r == .finance || r == .supervision || r == .otherAuthority) && timely)

/-- GPR-040 第一句: no leak of review documents, review state or business secrets. -/
@[legal_model] def confidentialityOK (leakedDocs leakedState leakedSecrets : Bool) : Bool :=
  !(leakedDocs || leakedState || leakedSecrets)

@[legal_model] def gpr40OK (k : PanelKind) (leakedDocs leakedState leakedSecrets found : Bool)
    (offenceTo : List Recipient) (offenceTimely interfered : Bool)
    (interferenceTo : List Recipient) (interferenceTimely : Bool) : Bool :=
  confidentialityOK leakedDocs leakedState leakedSecrets &&
    offenceReportOK k found offenceTo offenceTimely &&
    interferenceReportOK interfered interferenceTo interferenceTimely

/-- MOF87-046(五): the tender committee reports to the buyer, the agent or relevant
departments (any one). -/
@[legal_model] def mof87ReportOK (found : Bool) (to : List Recipient) : Bool :=
  !found || !to.isEmpty

/-- The two report duties overlap in one direction only: a report to the buyer alone
satisfies MOF87-046(五) but not GPR-040. -/
theorem report_conflict :
    mof87ReportOK true [.buyer] = true ∧
    offenceReportOK .tenderCommittee true [.buyer] true = false := by decide

theorem gpr40_implies_mof87 (to : List Recipient) (t : Bool)
    (h : offenceReportOK .tenderCommittee true to t = true) : mof87ReportOK true to = true := by
  cases to with
  | nil => simp [offenceReportOK, gpr40Panel] at h
  | cons _ _ => rfl

/-- Recipients differ between the two duties: supervision alone suffices for interference
but not for an offence. -/
theorem recipients_differ :
    interferenceReportOK true [.supervision] true = true ∧
    offenceReportOK .negotiation true [.supervision] true = false := by decide

theorem offence_needs_finance (k : PanelKind) (hk : gpr40Panel k = true) (to : List Recipient)
    (t : Bool) (h : offenceReportOK k true to t = true) : Recipient.finance ∈ to ∧ t = true := by
  simpa [offenceReportOK, hk] using h

theorem any_leak_fails (a b c : Bool) (h : a = true ∨ b = true ∨ c = true) :
    confidentialityOK a b c = false := by
  rcases h with h | h | h <;> simp [confidentialityOK, h]

/-! ## GPR-049 refusal to sign -/

/-- The candidates ranked after `w` in the review report. -/
@[legal_model] def after (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = w then xs else after w xs

/-- The next candidate after the refusing supplier, skipping candidates who also refused. -/
@[legal_model] def nextCandidate (ranking refused : List Nat) (w : Nat) : Option Nat :=
  (after w ranking).find? (fun c => !refused.contains c)

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive AfterRefusal where
  | appoint (c : Nat) | restart
  deriving DecidableEq, Repr

/-- GPR-049: once the award winner `w` refuses to sign, the buyer may appoint the next
candidate in the report's order or restart procurement; nothing else. -/
@[legal_model] def refusalRouteOK (ranking refused : List Nat) (w : Nat) : AfterRefusal → Bool
  | .appoint c => refused.contains w && nextCandidate ranking refused w == some c
  | .restart => refused.contains w

theorem after_sub (w : Nat) (l : List Nat) (c : Nat) (h : c ∈ after w l) : c ∈ l := by
  induction l with
  | nil => simp [after] at h
  | cons x xs ih =>
    by_cases hx : x = w
    · simp [after, hx] at h
      exact List.mem_cons_of_mem _ h
    · simp [after, hx] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- The appointee is on the ranking, has not refused, and every candidate between the
refusing winner and the appointee has refused (no skipping). -/
theorem appoint_in_order (ranking refused : List Nat) (w c : Nat)
    (h : refusalRouteOK ranking refused w (.appoint c) = true) :
    w ∈ refused ∧ c ∈ ranking ∧ c ∉ refused ∧
      ∃ as bs, after w ranking = as ++ c :: bs ∧ ∀ a ∈ as, a ∈ refused := by
  simp only [refusalRouteOK, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq,
    nextCandidate] at h
  obtain ⟨hw, hf⟩ := h
  have hc := List.mem_of_find?_eq_some hf
  obtain ⟨p, as, bs, e, hs⟩ := List.find?_eq_some_iff_append.mp hf
  refine ⟨hw, after_sub w ranking c hc, by simpa using p, as, bs, e, fun a ha => ?_⟩
  simpa using hs a ha

/-- When everyone after the winner has refused, only a restart remains. -/
theorem exhausted_only_restart (ranking refused : List Nat) (w : Nat)
    (all : ∀ c ∈ after w ranking, c ∈ refused) (c : Nat) :
    refusalRouteOK ranking refused w (.appoint c) = false := by
  have : nextCandidate ranking refused w = none := by
    simp only [nextCandidate, List.find?_eq_none]
    intro x hx
    simp [all x hx]
  simp [refusalRouteOK, this]

theorem no_refusal_no_route (ranking refused : List Nat) (w : Nat) (h : w ∉ refused)
    (a : AfterRefusal) : refusalRouteOK ranking refused w a = false := by
  cases a <;> simp [refusalRouteOK, h]

/-- Reverse tests: skipping the second-ranked, or picking someone off the list, fails. -/
theorem refusal_cases :
    refusalRouteOK [1,2,3] [1] 1 (.appoint 2) = true ∧
    refusalRouteOK [1,2,3] [1] 1 (.appoint 3) = false ∧
    refusalRouteOK [1,2,3] [1] 1 (.appoint 9) = false ∧
    refusalRouteOK [1,2,3] [1,2] 1 (.appoint 3) = true ∧
    refusalRouteOK [1,2,3] [1] 1 .restart = true := by decide

/-! ## MOF87-073 performance, MOF87-075 and GPR-051 payment and breach handling -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Side where
  | buyer | supplier
  deriving DecidableEq, Repr

/-- A contract obligation of either side with its agreed due day and the day it was done. -/
@[legal_model] structure Duty where
  id : Nat
  side : Side
  due : Nat
  done : Option Nat
  deriving DecidableEq, Repr

@[legal_model] def Duty.metOnTime (d : Duty) : Bool := d.done.any (· ≤ d.due)

/-- The due day has passed without performance by it. -/
@[legal_model] def Duty.lateAt (d : Duty) (asOf : Nat) : Bool := decide (d.due < asOf) && !d.metOnTime

/-- MOF87-073 第一句: both the buyer and the winner perform as agreed. -/
@[legal_model] def performedAt (duties : List Duty) (asOf : Nat) : Bool := duties.all fun d => !d.lateAt asOf

@[legal_model] def inBreach (duties : List Duty) (asOf : Nat) (s : Side) : Bool :=
  duties.any fun d => d.side == s && d.lateAt asOf

theorem late_persists (d : Duty) (a b : Nat) (hab : a ≤ b) (h : d.lateAt a = true) :
    d.lateAt b = true := by
  simp only [Duty.lateAt, Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨by omega, h.2⟩

theorem on_time_never_late (d : Duty) (h : d.metOnTime = true) (a : Nat) : d.lateAt a = false := by
  simp [Duty.lateAt, h]

/-- Both sides are bound: performance holds iff neither side is in breach. -/
theorem performed_iff (duties : List Duty) (a : Nat) :
    performedAt duties a = true ↔ inBreach duties a .buyer = false ∧
      inBreach duties a .supplier = false := by
  simp only [performedAt, inBreach, List.all_eq_true, Bool.not_eq_true',
    List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
  constructor
  · intro h
    exact ⟨fun d hd _ => by simp [h d hd], fun d hd _ => by simp [h d hd]⟩
  · rintro ⟨hb, hs⟩ d hd
    cases hside : d.side
    · cases hl : d.lateAt a
      · rfl
      · exact absurd hl (hb d hd hside)
    · cases hl : d.lateAt a
      · rfl
      · exact absurd hl (hs d hd hside)

/-- Which statute MOF87-073 第二句 points to, by the date of the facts. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Referral where
  | outside | contractLaw | unresolved
  deriving DecidableEq, Repr

/-- MOF87-073 第二句 names 《合同法》. MOF87-088: the order applies from 2017-10-01.
《民法典》第1260条 (in force 2021-01-01, repealing the Contract Law; URL recorded in
the contract notes) leaves the reference without an object from then on: the
result is `unresolved` (Civil Code and its transition rules, 待人工), never a guess. -/
@[legal_model] def mof73Referral (dateKey : Nat) : Referral :=
  if dateKey < 20171001 then .outside
  else if dateKey < 20210101 then .contractLaw else .unresolved

theorem referral_window (k : Nat) :
    mof73Referral k = .contractLaw ↔ 20171001 ≤ k ∧ k < 20210101 := by
  unfold mof73Referral
  by_cases a : k < 20171001 <;> by_cases b : k < 20210101 <;> simp [a, b] <;> omega

theorem referral_dead_after_2021 (k : Nat) (h : 20210101 ≤ k) : mof73Referral k = .unresolved := by
  have : ¬ k < 20171001 := by omega
  have : ¬ k < 20210101 := by omega
  simp [mof73Referral, *]

@[legal_model] structure Instalment where
  due : Nat
  amount : Nat
  deriving DecidableEq, Repr

@[legal_model] structure Paid where
  payee : Nat
  day : Nat
  amount : Nat
  deriving DecidableEq, Repr

@[legal_model] def scheduledBy (sched : List Instalment) (d : Nat) : Nat :=
  ((sched.filter fun i => decide (i.due ≤ d)).map Instalment.amount).sum

@[legal_model] def paidBy (supplier : Nat) (pays : List Paid) (d : Nat) : Nat :=
  ((pays.filter fun p => p.payee == supplier && decide (p.day ≤ d)).map Paid.amount).sum

/-- GPR-051 第一句 and MOF87-075: by each contractual due day that has passed, the
cumulative amount paid to the award supplier covers the cumulative amount due. The
treasury payment procedure (GPR-051 第二句) is external. -/
@[legal_model] def paidPerContract (supplier : Nat) (sched : List Instalment) (pays : List Paid) (asOf : Nat) :
    Bool :=
  sched.all fun i => !decide (i.due < asOf) || decide (scheduledBy sched i.due ≤ paidBy supplier pays i.due)

theorem third_party_ignored (s : Nat) (p : Paid) (pays : List Paid) (d : Nat) (h : p.payee ≠ s) :
    paidBy s (p :: pays) d = paidBy s pays d := by
  simp [paidBy, h]

theorem paidBy_cons_ge (s : Nat) (p : Paid) (pays : List Paid) (d : Nat) :
    paidBy s pays d ≤ paidBy s (p :: pays) d := by
  unfold paidBy
  rw [List.filter_cons]
  split <;> simp

/-- An extra payment never breaks compliance. -/
theorem extra_payment_keeps (s : Nat) (sched : List Instalment) (pays : List Paid) (p : Paid)
    (a : Nat) (h : paidPerContract s sched pays a = true) : paidPerContract s sched (p :: pays) a = true := by
  simp only [paidPerContract, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at h ⊢
  intro i hi
  rcases h i hi with h | h
  · exact Or.inl h
  · exact Or.inr (Nat.le_trans h (paidBy_cons_ge s p pays i.due))

/-- A check that passes at a later day also passed at every earlier day. -/
theorem paid_earlier (s : Nat) (sched : List Instalment) (pays : List Paid) (a b : Nat)
    (hab : a ≤ b) (h : paidPerContract s sched pays b = true) : paidPerContract s sched pays a = true := by
  simp only [paidPerContract, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at h ⊢
  intro i hi
  rcases h i hi with h | h
  · exact Or.inl (by omega)
  · exact Or.inr h

/-- Reverse tests: paying a day late, paying short, or paying someone else fails. -/
theorem payment_cases :
    paidPerContract 1 [⟨10,100⟩] [⟨1,10,100⟩] 11 = true ∧
    paidPerContract 1 [⟨10,100⟩] [⟨1,11,100⟩] 11 = false ∧
    paidPerContract 1 [⟨10,100⟩] [⟨1,10,99⟩] 11 = false ∧
    paidPerContract 1 [⟨10,100⟩] [⟨2,10,100⟩] 11 = false ∧
    paidPerContract 1 [⟨10,60⟩, ⟨20,40⟩] [⟨1,10,60⟩] 15 = true ∧
    paidPerContract 1 [⟨10,60⟩, ⟨20,40⟩] [⟨1,10,60⟩] 21 = false := by decide

/-- One handling record for a supplier breach; "及时" and "依法追究" are external. -/
@[legal_model] structure Response where
  duty : Nat
  timely : Bool
  liabilityPursued : Bool
  deriving DecidableEq, Repr

/-- MOF87-075 第二句: every supplier breach is handled in time and liability pursued. -/
@[legal_model] def breachHandledAt (duties : List Duty) (responses : List Response) (asOf : Nat) : Bool :=
  duties.all fun d => !(d.side == .supplier && d.lateAt asOf) ||
    responses.any fun r => r.duty == d.id && r.timely && r.liabilityPursued

/-- MOF87-075 as a whole (履约管理 itself is discretionary and not modelled). -/
@[legal_model] def mof75OK (supplier : Nat) (sched : List Instalment) (pays : List Paid) (duties : List Duty)
    (responses : List Response) (asOf : Nat) : Bool :=
  paidPerContract supplier sched pays asOf && breachHandledAt duties responses asOf

theorem unhandled_breach_fails (duties : List Duty) (responses : List Response) (a : Nat)
    (d : Duty) (hd : d ∈ duties) (sup : d.side = .supplier) (late : d.lateAt a = true)
    (none : ∀ r ∈ responses, r.duty ≠ d.id) : breachHandledAt duties responses a = false := by
  cases h : breachHandledAt duties responses a
  · rfl
  · simp only [breachHandledAt, List.all_eq_true] at h
    have := h d hd
    simp [sup, late] at this
    obtain ⟨r, hr, e, _⟩ := this
    exact absurd e.1 (none r hr)

/-- The handling duty runs one way: a late buyer duty breaks MOF87-073 performance but
asks nothing of MOF87-075 breach handling. -/
theorem handling_one_way :
    let ds : List Duty := [⟨1, .buyer, 5, none⟩]
    breachHandledAt ds [] 6 = true ∧ performedAt ds 6 = false ∧ inBreach ds 6 .buyer = true := by
  decide

end RuleGauge.Formal.Contract

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Formal.Contract

@[legal_model] def ruleGPL045 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 45, "条文"⟩,
      "国务院政府采购监督管理部门应当会同国务院有关部门，规定政府采购合同必须具备的条款。"⟩
    methods := [.literal, .systematic]
    conclusion := "合同必备条款须由国务院财政部门会同国务院有关部门规定；规定存在时逐项包含；无合格规定返回待人工"
    scopeNote := "具体文件是否由财政部会同国务院有关部门发布外部认定；87号令第72条九项内容若为财政部单独规定则不是本条所称规定"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 32, "条文"⟩,
      "采购人或者采购代理机构应当按照国务院财政部门制定的招标文件标准文本编制招标文件。招标文件应当包括采购项目的商务条件、采购需求、投标人的资格条件、投标报价要求、评标方法、评标标准以及拟签订的合同文本等。"⟩, .companionNorm, "有国务院财政部门标准文本时必须使用；七类内容为下限，“等”外内容不扣"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 47, "条文"⟩,
      "国务院财政部门应当会同国务院有关部门制定政府采购合同标准文本。"⟩, .companionNorm, "合同标准文本须由国务院财政部门会同国务院有关部门制定，此类文本存在时合同文本须使用"⟩] }
  (
    @RuleGauge.Formal.Contract.byNationalFinance,
    @RuleGauge.Formal.Contract.jointNationalFinance,
    @RuleGauge.Formal.Contract.mandatoryClausesCheck,
    @RuleGauge.Formal.Contract.clauses45)

@[legal_model] def ruleGPR047 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 47, "条文"⟩,
      "国务院财政部门应当会同国务院有关部门制定政府采购合同标准文本。"⟩
    methods := [.literal, .systematic]
    conclusion := "合同标准文本须由国务院财政部门会同国务院有关部门制定，此类文本存在时合同文本须使用"
    scopeNote := "标准文本是否已发布及发布主体外部认定；使用义务的出处见Fulfil/Demand的textOK" }
  @RuleGauge.Formal.Contract.contractTextUse

@[legal_model] def ruleGPR032 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 32, "条文"⟩,
      "采购人或者采购代理机构应当按照国务院财政部门制定的招标文件标准文本编制招标文件。招标文件应当包括采购项目的商务条件、采购需求、投标人的资格条件、投标报价要求、评标方法、评标标准以及拟签订的合同文本等。"⟩
    methods := [.literal, .systematic]
    conclusion := "有国务院财政部门标准文本时必须使用；七类内容为下限，“等”外内容不扣"
    scopeNote := "全国标准文本是否已发布及文本内容比对外部；“等”外的其他必备内容见MOF87-020" }
  (
    @RuleGauge.Formal.Contract.listedTenderItems,
    @RuleGauge.Formal.Contract.tenderDocOK)

@[legal_model] def ruleGPL033 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 33, "条文"⟩,
      "负有编制部门预算职责的部门在编制下一财政年度部门预算时，应当将该财政年度政府采购的项目及资金预算列出，报本级财政部门汇总。部门预算的审批，按预算管理权限和程序进行。"⟩
    methods := [.literal, .systematic]
    conclusion := "负有编制部门预算职责的部门在编下一财政年度部门预算时列出该年度采购项目及资金预算并报同级财政部门汇总；须列出的项目按第2条确定：财政性资金且在集中采购目录内或达到限额标准（含本数）"
    scopeNote := "仅剩判断：采购是否使用财政性资金、是否属集中采购目录品目（目录与限额标准外部给出）、编制主体是否负有部门预算职责；第二句部门预算审批转致预算法，本项目未收录" }
  @RuleGauge.Formal.Contract.procurementListed

@[legal_model] def ruleGPR029 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 29, "条文"⟩,
      "采购人应当根据集中采购目录、采购限额标准和已批复的部门预算编制政府采购实施计划，报本级人民政府财政部门备案。"⟩
    methods := [.literal, .systematic]
    conclusion := "实施计划逐项对应已批复预算行且同一行合计不超批复额、目录内项目集中采购、报同级财政部门备案；实施计划须覆盖按法第2条属于政府采购的全部项目且如实标注是否目录内"
    scopeNote := "仅剩判断：项目是否属集中采购目录品目、是否使用财政性资金（目录与限额标准外部给出）"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 30, "条文"⟩,
      "采购人或者采购代理机构应当在招标文件、谈判文件、询价通知书中公开采购项目预算金额。"⟩, .relatedProvision, "招标文件、谈判文件、询价通知书公开的预算金额须等于该采购项目预算并因此不超批复预算行"⟩] }
  (
    @RuleGauge.Formal.Contract.lineTotal,
    @RuleGauge.Formal.Contract.approvedFor,
    @RuleGauge.Formal.Contract.withinApproved,
    @RuleGauge.Formal.Contract.implementationPlanOK)

@[legal_model] def ruleGPR030 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 30, "条文"⟩,
      "采购人或者采购代理机构应当在招标文件、谈判文件、询价通知书中公开采购项目预算金额。"⟩
    methods := [.literal, .systematic]
    conclusion := "招标文件、谈判文件、询价通知书公开的预算金额须等于该采购项目预算并因此不超批复预算行"
    scopeNote := "本条只列三种文件，单一来源等其他文件不在本条；项目预算取自实施计划条目" }
  (
    @RuleGauge.Formal.Contract.budgetDisclosureRequired,
    @RuleGauge.Formal.Contract.budgetDisclosed)

@[legal_model] def ruleGPR035 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 35, "条文"⟩,
      "谈判文件不能完整、明确列明采购需求，需要由供应商提供最终设计方案或者解决方案的，在谈判结束后，谈判小组应当按照少数服从多数的原则投票推荐3家以上供应商的设计方案或者解决方案，并要求其在规定时间内提交最后报价。"⟩
    methods := [.literal, .systematic]
    conclusion := "需供应商提供最终方案时，谈判结束后按过半数投票推荐至少三家参加谈判的供应商，只向被推荐者要最后报价，逾期报价不计"
    scopeNote := "“不能完整、明确列明采购需求”外部认定；本条只向被推荐者要最后报价，窄于GPL-038(五)“所有参加谈判的供应商”" }
  (
    @RuleGauge.Formal.Contract.majority,
    @RuleGauge.Formal.Contract.recommended,
    @RuleGauge.Formal.Contract.designRoundOK,
    @RuleGauge.Formal.Contract.finalQuotes,
    @RuleGauge.Formal.Contract.designRound38)

@[legal_model] def ruleGPR039 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 39, "条文"⟩,
      "除国务院财政部门规定的情形外，采购人或者采购代理机构应当从政府采购评审专家库中随机抽取评审专家。"⟩
    methods := [.literal, .systematic]
    conclusion := "每名评审专家须从专家库随机抽取，或适用国务院财政部门规定且条件满足的例外；与小组人数和专家比例合判"
    scopeNote := "抽取随机性证据及例外条件（如MOF87-048第二款主管预算单位同意）外部认定；专家库设立层级见MOF87-048" }
  (
    @RuleGauge.Formal.Contract.pickOK,
    @RuleGauge.Formal.Contract.expertsDrawnOK)

@[legal_model] def ruleGPR040 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 40, "条文"⟩,
      "政府采购评审专家应当遵守评审工作纪律，不得泄露评审文件、评审情况和评审中获悉的商业秘密。评标委员会、竞争性谈判小组或者询价小组在评审过程中发现供应商有行贿、提供虚假材料或者串通等违法行为的，应当及时向财政部门报告。政府采购评审专家在评审过程中受到非法干预的，应当及时向财政、监察等部门举报。"⟩
    methods := [.literal, .systematic]
    conclusion := "专家不泄露评审文件、情况和商业秘密；评标委员会、谈判小组、询价小组发现违法行为须报财政部门；受非法干预须向财政、监察等部门举报"
    scopeNote := "“及时”及泄密、违法、干预事实外部认定；本条只点名三类小组；只报采购人符合MOF87-046(五)而不符合本条" }
  (
    @RuleGauge.Formal.Contract.gpr40Panel,
    @RuleGauge.Formal.Contract.offenceReportOK,
    @RuleGauge.Formal.Contract.interferenceReportOK,
    @RuleGauge.Formal.Contract.confidentialityOK,
    @RuleGauge.Formal.Contract.gpr40OK,
    @RuleGauge.Formal.Contract.mof87ReportOK)

@[legal_model] def ruleGPR049 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 49, "条文"⟩,
      "中标或者成交供应商拒绝与采购人签订合同的，采购人可以按照评审报告推荐的中标或者成交候选人名单排序，确定下一候选人为中标或者成交供应商，也可以重新开展政府采购活动。"⟩
    methods := [.literal, .systematic]
    conclusion := "中标、成交供应商拒签后只能按评审报告排序确定下一候选人（跳过同样拒签者）或重新开展采购"
    scopeNote := "拒签事实与评审报告排序外部给出；下一候选人资格是否仍有效另审" }
  (
    @RuleGauge.Formal.Contract.after,
    @RuleGauge.Formal.Contract.nextCandidate,
    @RuleGauge.Formal.Contract.refusalRouteOK)

@[legal_model] def ruleMOF87073 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 73, "条文"⟩,
      "采购人与中标人应当根据合同的约定依法履行合同义务。政府采购合同的履行、违约责任和解决争议的方法等适用《中华人民共和国合同法》。"⟩
    methods := [.literal, .systematic]
    conclusion := "双方按约定日期履行；所引合同法只对2017-10-01至2020-12-31的事实有对象，2021-01-01起按民法典：约定不明时的补充顺序、质量标准、价款、履行地点、履行期限与费用（第510、511条），违约金调整方向与迟延违约金不免履行（第585条），定金成立、20%上限与超出部分（第586条），定金罚则（第587条），违约金与定金择一及超出定金的损失（第588条），诉讼时效3年、20年最长保护期、分期履行起算、期间末日与节假日顺延（第188、189、201至203条）"
    scopeNote := "仅剩判断：违约金是否“过分高于造成的损失”及增减幅度、违约是否“致使不能实现合同目的”、“必要的准备时间”、相关条款或交易习惯能否确定内容、是否须执行政府定价或指导价、债权人是否增加了履行费用、是否“法律另有规定”、二十年期间“有特殊情况”的延长、诉讼时效中止与中断（第194、195条）、跨2021-01-01持续的事实适用哪部法（mof73Law返回transition）；引用衔接：原Formal/Contract.mof73Referral对2021-01-01起的事实返回待人工，现由Extern/Contract.mof73Law改指民法典（civil_code_replaces_unresolved）；民法典原文取国家统计局转载的官方文本 https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250312_1958939.html （全国人大网原页 http://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml 现跳转首页），第1260条2021-01-01施行并废止合同法；只编与履行、违约责任、争议解决直接相关的可计算规则，合同编其余条文（解除、抵销、不可抗力等）不在本行范围"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 75, "条文"⟩,
      "采购人应当加强对中标人的履约管理，并按照采购合同约定，及时向中标人支付采购资金。对于中标人违反采购合同约定的行为，采购人应当及时处理，依法追究其违约责任。"⟩, .relatedProvision, "按合同付款日向中标人足额付款；中标人每项违约都须有及时处理并追责的记录，采购人自身违约不在此义务内"⟩] }
  (
    @RuleGauge.Formal.Contract.Duty.metOnTime,
    @RuleGauge.Formal.Contract.Duty.lateAt,
    @RuleGauge.Formal.Contract.performedAt,
    @RuleGauge.Formal.Contract.inBreach,
    @RuleGauge.Formal.Contract.mof73Referral)

@[legal_model] def ruleGPR051 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 51, "条文"⟩,
      "采购人应当按照政府采购合同规定，及时向中标或者成交供应商支付采购资金。政府采购项目资金支付程序，按照国家有关财政资金支付管理的规定执行。"⟩
    methods := [.literal, .systematic]
    conclusion := "每个已过的付款日向中标、成交供应商累计付足；付款日取合同约定日与《保障中小企业款项支付条例》法定付款日中较早者（条例不适用时只看合同）；中央一体化试点单位的政府采购预算支出须匹配政府采购合同，收款人一致且单笔不超过合同金额才放款"
    scopeNote := "仅剩判断：财库〔2022〕5号第12条“原则上不允许支付”的例外、“等信息”中收款人与合同金额以外的校验项（含是否按累计已付额校验）、付款条例的特殊规则与当事人另行约定的期间计算方法（Fulfil/Payment 返回待人工）；第二句所称国家规定取：国务院令第802号（2025-06-01施行，此前第728号，已编于Fulfil/Payment，本行用latestDay51接到合同付款日）、财库〔2022〕5号《中央财政预算管理一体化资金支付管理办法（试行）》第2条、第12条第(一)项（2022-01-14印发即施行，未见废止；https://gks.mof.gov.cn/guizhangzhidu/202201/t20220129_3785800.htm ，正文见附件 https://gks.mof.gov.cn/guizhangzhidu/202201/P020220129316605552272.doc ）、财办库〔2023〕243号第5项收票后10个工作日（已编于Fulfil/Payment.invoiceWindow）；5号办法只管中央试点部门及所属单位，地方单位按本级一体化办法，不属本句国家规定，模型返回otherRules；付给登记收款人而非中标供应商的款不计入GPR-051，这只是付款对象按收款人计算的结果，不是5号文与本条之间的空档（released_counts_only_for_registered_payee）；243号第5项10个工作日是“原则上”，超出只标记、不判逾期"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 75, "条文"⟩,
      "采购人应当加强对中标人的履约管理，并按照采购合同约定，及时向中标人支付采购资金。对于中标人违反采购合同约定的行为，采购人应当及时处理，依法追究其违约责任。"⟩, .companionNorm, "按合同付款日向中标人足额付款；中标人每项违约都须有及时处理并追责的记录，采购人自身违约不在此义务内"⟩] }
  (
    @RuleGauge.Formal.Contract.scheduledBy,
    @RuleGauge.Formal.Contract.paidBy,
    @RuleGauge.Formal.Contract.paidPerContract)

@[legal_model] def ruleMOF87075 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 75, "条文"⟩,
      "采购人应当加强对中标人的履约管理，并按照采购合同约定，及时向中标人支付采购资金。对于中标人违反采购合同约定的行为，采购人应当及时处理，依法追究其违约责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "按合同付款日向中标人足额付款；中标人每项违约都须有及时处理并追责的记录，采购人自身违约不在此义务内"
    scopeNote := "仅剩判断：“加强履约管理”的方式、违约处理是否“及时”、追责是否“依法”" }
  (
    @RuleGauge.Formal.Contract.breachHandledAt,
    @RuleGauge.Formal.Contract.mof75OK)

end RuleGauge.Sources.Formal.Contract

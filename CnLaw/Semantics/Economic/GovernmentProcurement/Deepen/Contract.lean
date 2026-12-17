-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.Contract
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.Tender
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.Award

/-!
Second-layer deepening of the contract table (data/government_procurement/coverage.csv, partial
rows). Texts: data/government_procurement/articles.csv (GPL, GPR, MOF87).

What is computed: who is covered (GPL-002 scope), counts and sets of persons (invitees,
signers, notified losers), dates (retention period, signing period, rank order), the
consequence each article attaches, and where two articles part ways. Findings the text
leaves to judgment ("合理", "大型或者复杂", "实质性", "正当理由", "损害…公共利益",
"及时", "妥善") stay Bool or `Option` inputs; `none` means the text does not decide.
Dates as `yyyymmdd`; working days as ordinals on one normalised axis.
-/
namespace RuleGauge.Deepen.Contract

open RuleGauge.Formal.Contract (BudgetSubmission PlanEntry Referral Level Recipient)

/-- Every listed id appears in `provided`. -/
@[legal_model] def allIn (need provided : List Nat) : Bool := need.all provided.contains

theorem allIn_iff (need provided : List Nat) : allIn need provided = true ↔ ∀ i ∈ need, i ∈ provided := by
  simp [allIn]

/-! ## GPL-033 / GPR-029: which purchases must be listed (GPL-002) -/

@[legal_model] structure Purchase where
  id : Nat
  fiscalFunds : Bool
  inCatalogue : Bool
  amount : Nat
  deriving DecidableEq, Repr

/-- GPL-002: fiscal funds, and inside the centralised catalogue or at or above the
procurement threshold ("以上" includes the figure, 民法典第1259条). -/
@[legal_model] def isGovProcurement (threshold : Nat) (p : Purchase) : Bool :=
  p.fiscalFunds && (p.inCatalogue || decide (threshold ≤ p.amount))

@[legal_model] def mustList (threshold : Nat) (ps : List Purchase) : List Nat :=
  (ps.filter (isGovProcurement threshold)).map Purchase.id

/-- GPL-033 with GPL-002: the department budget lists every next-year purchase that is
government procurement. -/
@[legal_model] def budgetCovers (s : BudgetSubmission) (threshold : Nat) (ps : List Purchase) : Bool :=
  Formal.Contract.procurementListed s (mustList threshold ps)

theorem mustList_iff (t : Nat) (ps : List Purchase) (i : Nat) :
    i ∈ mustList t ps ↔ ∃ p ∈ ps, p.fiscalFunds = true ∧
      (p.inCatalogue = true ∨ t ≤ p.amount) ∧ p.id = i := by
  simp [mustList, isGovProcurement, and_assoc]

/-- Reverse test: an above-threshold purchase left out of the budget fails. -/
theorem above_threshold_omitted (s : BudgetSubmission) (t : Nat) (ps : List Purchase)
    (p : Purchase) (hp : p ∈ ps) (f : p.fiscalFunds = true) (a : t ≤ p.amount)
    (miss : ∀ l ∈ s.lines, l.project ≠ p.id) : budgetCovers s t ps = false :=
  Formal.Contract.omitted_project_fails s _ p.id ((mustList_iff t ps p.id).mpr ⟨p, hp, f, .inr a, rfl⟩) miss

/-- The threshold itself is "以上". -/
theorem threshold_inclusive (t : Nat) : isGovProcurement t ⟨1, true, false, t⟩ = true ∧
    isGovProcurement (t + 1) ⟨1, true, false, t⟩ = false := by
  simp [isGovProcurement]

/-- A catalogue item is covered at any amount; non-fiscal money is outside. -/
theorem catalogue_any_amount (t a : Nat) : isGovProcurement t ⟨1, true, true, a⟩ = true ∧
    isGovProcurement t ⟨1, false, true, a⟩ = false := by simp [isGovProcurement]

/-- Raising the threshold never makes the budget duty harder. -/
theorem higher_threshold_easier (s : BudgetSubmission) (t t' : Nat) (ps : List Purchase)
    (le : t ≤ t') (h : budgetCovers s t ps = true) : budgetCovers s t' ps = true := by
  apply Formal.Contract.listed_antitone s _ _ _ h
  intro i hi
  obtain ⟨p, hp, f, c, e⟩ := (mustList_iff t' ps i).mp hi
  exact (mustList_iff t ps i).mpr ⟨p, hp, f, c.imp id (Nat.le_trans le), e⟩

/-- GPR-029 "根据集中采购目录、采购限额标准…编制": every government-procurement purchase has
a plan entry, and the entry carries the purchase's true catalogue status. -/
@[legal_model] def planCovers (threshold : Nat) (ps : List Purchase) (entries : List PlanEntry) : Bool :=
  ps.all fun p => !isGovProcurement threshold p ||
    entries.any fun e => e.id == p.id && e.inCatalogue == p.inCatalogue

@[legal_model] def planFullOK (approved : List (Nat × Nat)) (entries : List PlanEntry) (unitLevel filedLevel : Nat)
    (filedWithFinance : Bool) (threshold : Nat) (ps : List Purchase) : Bool :=
  Formal.Contract.implementationPlanOK approved entries unitLevel filedLevel filedWithFinance &&
    planCovers threshold ps entries

/-- Reverse test: marking a catalogue purchase as non-catalogue in the plan (which would
escape `catalogue_needs_central`) fails coverage; so does leaving it out. -/
theorem mislabel_fails :
    planCovers 100 [⟨1, true, true, 5⟩] [⟨1, 1, 5, false, false⟩] = false ∧
    planCovers 100 [⟨1, true, true, 5⟩] [] = false ∧
    planCovers 100 [⟨1, true, true, 5⟩] [⟨1, 1, 5, true, true⟩] = true := by decide

/-- With coverage, a catalogue purchase must be organised centrally. -/
theorem covered_catalogue_central (ap : List (Nat × Nat)) (es : List PlanEntry) (u f : Nat)
    (w : Bool) (t : Nat) (ps : List Purchase) (h : planFullOK ap es u f w t ps = true)
    (p : Purchase) (hp : p ∈ ps) (fis : p.fiscalFunds = true) (cat : p.inCatalogue = true) :
    ∃ e ∈ es, e.id = p.id ∧ e.centralised = true := by
  simp only [planFullOK, Formal.Contract.implementationPlanOK, planCovers, Bool.and_eq_true,
    List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at h
  have hc := h.2 p hp
  simp [isGovProcurement, fis, cat] at hc
  obtain ⟨e, he, i, c⟩ := hc
  have := h.1.1.1.2 e he
  simp [c] at this
  exact ⟨e, he, i, this⟩

/-! ## GPL-038: competitive negotiation -/

@[legal_model, legal_non_action] inductive NegItem where
  | procedure | content | draftTerms | awardCriteria
  deriving DecidableEq, Repr

/-- (二): the negotiation document states procedure, content, draft contract terms and
award criteria. -/
@[legal_model] def negDocOK (items : List NegItem) : Bool :=
  [NegItem.procedure, .content, .draftTerms, .awardCriteria].all items.contains

/-- (三): at least three distinct suppliers from the qualified list, each given the document. -/
@[legal_model] def invitedFromList (qualified invited provided : List Nat) : Bool :=
  decide (3 ≤ invited.eraseDups.length) && allIn invited qualified && allIn invited provided

/-- (四) 第三句: a material change is notified in writing to every participant. -/
@[legal_model] def changeNoticeOK (changed : Bool) (participants writtenTo : List Nat) : Bool :=
  !changed || allIn participants writtenTo

/-- (五) / GPL-040(四): every participant other than the winner is told the result. -/
@[legal_model] def losersNotified (participants : List Nat) (winner : Nat) (notified : List Nat) : Bool :=
  participants.all fun p => p == winner || notified.contains p

/-- (五): the buyer picks from the panel's candidates the lowest of their comparable final
quotes. -/
@[legal_model] def negAwardOK (candidates : List Nat) (finals : List Fulfil.Quote) (w : Fulfil.Quote) : Bool :=
  candidates.contains w.id && Fulfil.lowestEligible (finals.filter fun q => candidates.contains q.id) w

theorem losersNotified_iff (ps : List Nat) (w : Nat) (n : List Nat) :
    losersNotified ps w n = true ↔ ∀ p ∈ ps, p ≠ w → p ∈ n := by
  simp only [losersNotified, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem]
  exact ⟨fun h p hp ne => (h p hp).resolve_left ne,
    fun h p hp => (Classical.em (p = w)).imp id (h p hp)⟩

theorem negotiation_rejections :
    negDocOK [.procedure, .content, .awardCriteria] = false ∧
    invitedFromList [1, 2, 3] [1, 1, 2] [1, 2] = false ∧
    invitedFromList [1, 2] [1, 2, 3] [1, 2, 3] = false ∧
    changeNoticeOK true [1, 2, 3] [1, 2] = false ∧
    losersNotified [1, 2, 3] 1 [2] = false ∧ losersNotified [1, 2, 3] 1 [2, 3] = true := by decide

/-- Reverse test: the cheapest comparable quote is not a candidate, so picking it fails;
picking the cheapest candidate passes. -/
theorem award_from_candidates :
    let a : Fulfil.Quote := ⟨1, 80, true, true, true⟩
    let b : Fulfil.Quote := ⟨2, 90, true, true, true⟩
    negAwardOK [2] [a, b] a = false ∧ negAwardOK [2] [a, b] b = true := by decide

/-! ## GPL-040: inquiry -/

@[legal_model, legal_non_action] inductive InqItem where
  | priceComposition | awardCriteria
  deriving DecidableEq, Repr

/-- (一): the panel fixes the price composition and award criteria. -/
@[legal_model] def inqRulesOK (items : List InqItem) : Bool :=
  items.contains .priceComposition && items.contains .awardCriteria

/-- (二)(三): every quote comes from an invitee that received the notice, and no invitee
quotes twice ("一次报出不得更改的价格"). `quotes` lists the quoting supplier of each quote. -/
@[legal_model] def oneQuoteEach (invited noticed quotes : List Nat) : Bool :=
  allIn invited noticed && allIn quotes invited && invited.all fun i => decide (quotes.count i ≤ 1)

theorem second_quote_fails (inv n q : List Nat) (i : Nat) (hi : i ∈ inv) (h : 2 ≤ q.count i) :
    oneQuoteEach inv n q = false := by
  cases e : oneQuoteEach inv n q with
  | false => rfl
  | true =>
    simp only [oneQuoteEach, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at e
    have := e.2 i hi
    omega

theorem inquiry_rejections :
    oneQuoteEach [1, 2, 3] [1, 2, 3] [1, 2, 4] = false ∧
    oneQuoteEach [1, 2, 3] [1, 2] [1, 2, 3] = false ∧
    oneQuoteEach [1, 2, 3] [1, 2, 3] [1, 2, 3] = true ∧ inqRulesOK [.awardCriteria] = false := by decide

/-- GPL-040(四) tells "所有被询价的未成交的供应商", GPL-038(五) "所有参加谈判的未成交的供应商":
an invitee who never quoted must be told under inquiry. -/
theorem inquiry_notifies_silent_invitee :
    losersNotified [1, 2, 3] 1 [2] = false ∧ losersNotified [1, 2] 1 [2] = true := by decide

/-! ## GPL-041: acceptance by the organiser, signed by every member -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Organizer where
  | buyer | agent | other
  deriving DecidableEq, Repr

@[legal_model] structure AcceptanceRec where
  organizer : Organizer
  largeOrComplex : Bool
  inspectorInvited : Bool
  members : List Nat
  signers : List Nat
  deriving Repr

/-- GPL-041: organised by the buyer or its agent; a large or complex project (judgment)
invites a state-recognised testing body; every member of the accepting side signs. -/
@[legal_model] def gpl41OK (a : AcceptanceRec) : Bool :=
  a.organizer != .other && (!a.largeOrComplex || a.inspectorInvited) &&
    !a.members.isEmpty && allIn a.members a.signers

/-- Those bearing liability for the acceptance: signing members ("签字，并承担相应的法律责任"). -/
@[legal_model] def liableMembers (a : AcceptanceRec) : List Nat := a.members.filter a.signers.contains

theorem every_member_liable (a : AcceptanceRec) (h : gpl41OK a = true) (m : Nat) (hm : m ∈ a.members) :
    m ∈ liableMembers a := by
  simp only [gpl41OK, Bool.and_eq_true, allIn_iff] at h
  simp [liableMembers, hm, h.2 m hm]

theorem unsigned_member_fails (a : AcceptanceRec) (m : Nat) (hm : m ∈ a.members) (no : m ∉ a.signers) :
    gpl41OK a = false := by
  cases e : gpl41OK a with
  | false => rfl
  | true =>
    simp only [gpl41OK, Bool.and_eq_true, allIn_iff] at e
    exact absurd (e.2 m hm) no

theorem acceptance_rejections :
    gpl41OK ⟨.other, false, false, [1], [1]⟩ = false ∧
    gpl41OK ⟨.agent, true, false, [1], [1]⟩ = false ∧
    gpl41OK ⟨.agent, true, true, [1], [1]⟩ = true := by decide

/-! ## GPL-042 / MOF87-076: archive and retention -/

@[legal_model] def leap (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

@[legal_model] def monthDays (y m : Nat) : Nat :=
  if m == 2 then (if leap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

/-- Last day of a period of `n` years running from event day `k` (yyyymmdd), 民法典第201、202条:
the corresponding day of the expiry month, or that month's last day if it has none. -/
@[legal_model] def yearsLastDay (k n : Nat) : Nat :=
  let y := k / 10000 + n
  let m := k / 100 % 100
  y * 10000 + m * 100 + min (k % 100) (monthDays y m)

/-- GPL-042 "从采购结束之日起至少保存十五年": a file may be destroyed only after the last day
of the 15-year period. `destroyed = none`: still kept. -/
@[legal_model] def retentionOK (ended : Nat) (destroyed : Option Nat) : Bool :=
  destroyed.all fun d => decide (yearsLastDay ended 15 < d)

theorem monthDays_ge (y m : Nat) : 28 ≤ monthDays y m := by
  unfold monthDays; split
  · split <;> omega
  · split <;> omega

/-- On an ordinary day (day of month ≤ 28) the period ends fifteen calendar years on. -/
theorem fifteen_years_plain (k : Nat) (d : k % 100 ≤ 28) : yearsLastDay k 15 = k + 150000 := by
  have := monthDays_ge (k / 10000 + 15) (k / 100 % 100)
  simp only [yearsLastDay, Nat.min_eq_left (Nat.le_trans d this)]
  omega

/-- A 29 February end has no corresponding day fifteen years on: the period ends on
28 February 2039. -/
theorem leap_end :
    yearsLastDay 20240229 15 = 20390228 ∧ retentionOK 20240229 (some 20390228) = false ∧
    retentionOK 20240229 (some 20390301) = true := by decide

theorem destroy_on_last_day_fails (k : Nat) : retentionOK k (some (yearsLastDay k 15)) = false := by
  simp [retentionOK]

theorem later_destruction_keeps (k a b : Nat) (h : a ≤ b) (ok : retentionOK k (some a) = true) :
    retentionOK k (some b) = true := by
  simp [retentionOK] at ok ⊢; omega

@[legal_model, legal_non_action] inductive DocPart where
  | record | budget | tenderDoc | bids | criteria | evalReport | awardDoc | contract
  | acceptanceProof | challengeReply | complaintDecision
  deriving DecidableEq, Repr

/-- GPL-042 第三句: the documents the procurement file includes, as far as they arose:
tender documents and bids only in a tender, a challenge reply only after a challenge, a
complaint decision only after a complaint. -/
@[legal_model] def docsRequired (tender challenged complained : Bool) : List DocPart :=
  [DocPart.record, .budget, .criteria, .evalReport, .awardDoc, .contract, .acceptanceProof] ++
  (if tender then [.tenderDoc, .bids] else []) ++ (if challenged then [.challengeReply] else []) ++
  (if complained then [.complaintDecision] else [])

/-- GPL-042 as a whole: the files that arose are kept, the activity record has its listed
items (`Fulfil.archiveOK`'s part list), nothing forged, altered, hidden or destroyed
(facts), and retention runs at least fifteen years. -/
@[legal_model] def gpl42OK (tender challenged complained tampered : Bool) (kept : List DocPart)
    (ended : Nat) (destroyed : Option Nat) : Bool :=
  (docsRequired tender challenged complained).all kept.contains && !tampered &&
    retentionOK ended destroyed

theorem challenge_reply_kept (k : List DocPart) (e : Nat) (d : Option Nat) (t c : Bool)
    (no : DocPart.challengeReply ∉ k) : gpl42OK t true c false k e d = false := by
  cases h : gpl42OK t true c false k e d with
  | false => rfl
  | true =>
    simp only [gpl42OK, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
    exact absurd (h.1.1 _ (by simp [docsRequired])) no

/-- MOF87-076 "妥善保存每项采购活动的采购文件": every activity has an archive. -/
@[legal_model] def everyActivityArchived (activities archived : List Nat) : Bool := allIn activities archived

theorem unarchived_activity_fails (acts arch : List Nat) (a : Nat) (ha : a ∈ acts) (no : a ∉ arch) :
    everyActivityArchived acts arch = false := by
  cases e : everyActivityArchived acts arch with
  | false => rfl
  | true => exact absurd ((allIn_iff _ _).mp e a ha) no

/-! ## GPL-043: the contract law reference and agent signing -/

/-- GPL-043 第一句 names 《合同法》: GPL in force 2003-01-01; the Contract Law repealed by
民法典第1260条 from 2021-01-01, after which this old reading gives `unresolved`. The default
reading (Civil Code from 2021-01-01, as for MOF87-073) is `Extern.Contract.gpl43Law`. -/
@[legal_model] def gpl43Referral (k : Nat) : Referral :=
  if k < 20030101 then .outside else if k < 20210101 then .contractLaw else .unresolved

/-- From MOF87's start the two old references point the same way (both `unresolved` from
2021; the Civil Code reading of both is `Extern.Contract.gpl43_mof73_law_agree`). -/
theorem gpl43_mof73_agree (k : Nat) (h : 20171001 ≤ k) :
    gpl43Referral k = Formal.Contract.mof73Referral k := by
  unfold gpl43Referral Formal.Contract.mof73Referral
  have : ¬ k < 20030101 := by omega
  have : ¬ k < 20171001 := by omega
  simp [*]

/-- Before MOF87 only GPL-043 refers to the Contract Law. -/
theorem gpl43_before_mof87 :
    gpl43Referral 20100101 = .contractLaw ∧ Formal.Contract.mof73Referral 20100101 = .outside := by
  decide

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Signer where
  | buyer | agentInBuyerName | agentOwnName
  deriving DecidableEq, Repr

/-- GPL-043 第三、四句: an agent signing in the buyer's name annexes the power of attorney.
An agent signing in its own name is not addressed (`none`). -/
@[legal_model] def signingOK (s : Signer) (powerAnnexed : Bool) : Option Bool :=
  match s with
  | .buyer => some true
  | .agentInBuyerName => some powerAnnexed
  | .agentOwnName => none

theorem agent_without_power : signingOK .agentInBuyerName false = some false := rfl

/-! ## GPL-046 / MOF87-070 / MOF87-071: signing and the award notice -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Signing where
  | timely | late | inconsistent | missingCalendar
  deriving DecidableEq, Repr

/-- GPL-046 / MOF87-071 by themselves: within thirty days of sending the notice (first day
not counted; last day rolled past a holiday, MOF87-085). The seven-day window after a
force-majeure cause ends comes from 财办库〔2023〕243号第四项, not from these articles; it is
in `Fulfil.signingWindow243` (from 2023-12-08 only). -/
@[legal_model] def signingOn (sent signed : Nat) (hs : List Bool) : Signing :=
  if signed < sent then .inconsistent
  else if signed ≤ sent + 30 then .timely
  else match Fulfil.signingDeadline sent hs with
    | some l => if signed ≤ l then .timely else .late
    | none => .missingCalendar

@[legal_model] def toOld : Signing → Fulfil.SignWindow
  | .timely => .timely
  | .late => .late
  | .inconsistent => .inconsistent
  | .missingCalendar => .missingCalendar

/-- Without a force-majeure input `Fulfil.signingWindowOn` is exactly this definition. -/
theorem agrees_without_force (sent signed : Nat) (hs : List Bool) :
    Fulfil.signingWindowOn sent signed hs none = toOld (signingOn sent signed hs) := by
  rw [(Fulfil.no_force_input none sent signed hs []).2]
  unfold Fulfil.signingBase signingOn
  by_cases a : signed < sent
  · simp [a, toOld]
  by_cases b : signed ≤ sent + 30
  · simp [a, b, toOld]
  cases e : Fulfil.signingDeadline sent hs with
  | none => simp [a, b, toOld]
  | some l => by_cases c : signed ≤ l <;> simp [a, b, c, toOld]

/-- 第三轮更正（原名 `force_window_unsourced`，曾断言不可抗力7日窗口"无出处"——不成立）：
窗口出自财办库〔2023〕243号第四项。法第46条、87号令第71条本身只有30日（`signingOn` 判第35日
晚签）；2023-12-08起消除的不可抗力，消除后7日内签约按243号按时；施行前消除的仍按法第46条。 -/
theorem force_window_from_243 :
    signingOn 0 35 [false] = .late ∧
    Fulfil.signingWindow243 (some 20240115) 0 35 [false] (some 30) = .forceWindow ∧
    Fulfil.signingWindow243 (some 20231130) 0 35 [false] (some 30) = .late ∧
    Fulfil.signingWindow243 (some 20240115) 0 47 [false] (some 30) [false] = .late := by
  decide

/-- "按照采购文件确定的事项" / "不得…作实质性修改": every term the file or bid fixes is either
copied unchanged or differs in a way judged immaterial (`material`, external). -/
@[legal_model] def termsKept (fixed contract : List (Nat × Nat)) (material : Nat → Bool) : Bool :=
  fixed.all fun t => contract.contains t || !material t.1

theorem identical_copy_passes (fixed : List (Nat × Nat)) (m : Nat → Bool) :
    termsKept fixed fixed m = true := by
  simp only [termsKept, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem]
  exact fun t ht => .inl ht

theorem material_change_fails (fixed contract : List (Nat × Nat)) (m : Nat → Bool) (t : Nat × Nat)
    (ht : t ∈ fixed) (no : t ∉ contract) (mat : m t.1 = true) : termsKept fixed contract m = false := by
  cases e : termsKept fixed contract m with
  | false => rfl
  | true =>
    simp only [termsKept, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem,
      Bool.not_eq_true'] at e
    rcases e t ht with h | h
    · exact absurd h no
    · rw [mat] at h; cases h

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Party where
  | buyer | supplier
  deriving DecidableEq, Repr

/-- GPL-046 第三句: after the notice is sent, the buyer who changes the result and the
supplier who abandons it bear liability. The article has no "违法" / "无正当理由" qualifier. -/
@[legal_model] def gpl46Liable (sent changed abandoned : Bool) : List Party :=
  if !sent then [] else (if changed then [.buyer] else []) ++ (if abandoned then [.supplier] else [])

/-- Conflict (narrowing): a supplier abandoning with a justified reason, or a buyer making a
lawful change, is listed by GPL-046's text but carries no MOF87-070 risk. -/
theorem gpl46_vs_mof70 :
    gpl46Liable true false true = [.supplier] ∧ Fulfil.bindingRisk true false true true = false ∧
    gpl46Liable true true false = [.buyer] := by decide

theorem nothing_before_notice (c a : Bool) : gpl46Liable false c a = [] := rfl

/-- 法第46条第三句的读法：`order70` 只追究违法改变、无正当理由放弃，`gpl46` 按字面不加限定。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive Liable46Reading where
  | order70 | gpl46
  deriving DecidableEq, Repr

-- 建议口径（律师清单第89条，待律师确认）：只有违法改变中标结果、无正当理由放弃中标才承担责任（法第46条写的是"应当依法承担法律责任"，责任以有违法为前提，与87号令第70条一致；不利后果不扩张）；另一读法：`reading := .gpl46`
/-- 带默认口径的第46条责任主体。`unlawful`：改变属违法；`justified`：放弃有正当理由。 -/
@[legal_model] def liable46D (sent changed abandoned unlawful justified : Bool)
    (reading : Liable46Reading := .order70) : List Party :=
  match reading with
  | .order70 => gpl46Liable sent (changed && unlawful) (abandoned && !justified)
  | .gpl46 => gpl46Liable sent changed abandoned

/-! ## GPL-048: subcontracting and who answers -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Answerer where
  | prime | sub
  deriving DecidableEq, Repr

/-- `parts`: the subcontracted parts; `approved` (buyer consent) and `lawful` (依法) facts. -/
@[legal_model] structure Subcontract where
  approved : Bool
  lawful : Bool
  parts : List Nat
  deriving Repr

@[legal_model] def subcontractUseOK (sc : Option Subcontract) : Bool := sc.all fun s => s.approved && s.lawful

/-- GPL-048 第二句: the prime answers to the buyer for the whole project including the
subcontracted parts; the subcontractor answers for its parts only. -/
@[legal_model] def answerable (sc : Option Subcontract) (part : Nat) : List Answerer :=
  match sc with
  | none => [.prime]
  | some s => if s.parts.contains part then [.prime, .sub] else [.prime]

theorem prime_always (sc : Option Subcontract) (p : Nat) : Answerer.prime ∈ answerable sc p := by
  cases sc with
  | none => simp [answerable]
  | some s => by_cases h : p ∈ s.parts <;> simp [answerable, h]

theorem sub_only_its_part (s : Subcontract) (p : Nat) :
    Answerer.sub ∈ answerable (some s) p ↔ p ∈ s.parts := by
  by_cases h : s.parts.contains p <;> simp_all [answerable]

theorem unapproved_fails (l : Bool) (ps : List Nat) :
    subcontractUseOK (some ⟨false, l, ps⟩) = false := by simp [subcontractUseOK]

/-! ## GPL-050: change, suspension, termination -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Act where
  | keep | modify | suspend | terminate
  deriving DecidableEq, Repr

/-- GPL-050: `agreed` = both parties consent; `harmful` = continuing would harm state or
public interest (judgment). Keeping a harmful contract fails; changing a harmful contract by
agreement is the 第二句 duty ("双方当事人应当变更…"), fine; an unagreed change of a harmless
contract fails. Two cases the text does not settle give `none`: a unilateral change of a
harmful contract (between "不得擅自" and "应当变更…"), and an agreed change of a harmless
contract — consent alone is not shown to make it not "擅自": 财办库〔2023〕243号第一项 reads
"不得擅自变更合同，依照政府采购法确需变更…的", i.e. a change needs a basis in the 政府采购法
(e.g. 第49条补充合同, 第50条第二句), and GPR-067(六) punishes "擅自变更、中止或者终止".
第三轮更正：上一版把"双方同意"一律判合法（r3 第3节）。 -/
@[legal_model] def gpl50 (harmful agreed : Bool) : Act → Option Bool
  | .keep => some !harmful
  | _ => if harmful then (if agreed then some true else none)
      else if agreed then none else some false

theorem harmful_must_act (a : Bool) : gpl50 true a .keep = some false := rfl

theorem unilateral_harmless (a : Act) (h : a ≠ .keep) : gpl50 false false a = some false := by
  cases a <;> simp_all [gpl50]

theorem unilateral_harmful_open :
    gpl50 true false .terminate = none ∧ gpl50 true true .terminate = some true := by decide

/-- 双方协商一致变更、中止、终止一份继续履行无害的合同：原文未定是否"擅自"，待人工（是否有
政府采购法上的依据，如第49条补充合同，外部认定）。反向检验：上一版判 `some true`。 -/
theorem agreed_harmless_open (a : Act) (h : a ≠ .keep) : gpl50 false true a = none := by
  cases a <;> simp_all [gpl50]

/-- 有损公共利益时单方变更、中止、终止的读法：`mandatoryDuty` 视为履行第二句的法定义务，
`undecided` 保留原来的待定。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive Change50Reading where
  | mandatoryDuty | undecided
  deriving DecidableEq, Repr

-- 建议口径（律师清单第92条，待律师确认）：继续履行会损害国家利益、社会公共利益时，一方单方变更、中止、终止合同不算"擅自"（第50条第二句是针对这种情形的特别规定，"应当"给了依据；"擅自"指无依据）；另一读法：`reading := .undecided`
/-- 带默认口径的第50条判断。默认口径只回答清单第92条（有损公共利益时一方单方变更、中止、终止）；
双方协商处理无害合同仍是待人工（`agreed_harmless_open`）。 -/
@[legal_model] def gpl50D (harmful agreed : Bool) (act : Act) (reading : Change50Reading := .mandatoryDuty) :
    Option Bool :=
  match reading with
  | .undecided => gpl50 harmful agreed act
  | .mandatoryDuty => if harmful && act != .keep then some true else gpl50 harmful agreed act

/-! ## GPR-033: bond refunds per supplier -/

/-- GPR-033 第二款: the losers' clock starts at the award notice, the winner's at contract
signing; `signed = none`: no contract yet, no clock. A refund is due by start + 5 working days. -/
@[legal_model] def refundDue (winner : Nat) (noticeWD : Nat) (signed : Option Nat) (id : Nat) : Option Nat :=
  if id == winner then signed.map (· + 5) else some (noticeWD + 5)

/-- At working day `asOf`, every bond whose deadline has passed was returned by it. -/
@[legal_model] def refundsOK (winner noticeWD : Nat) (signed : Option Nat) (asOf : Nat)
    (bonds : List (Nat × Option Nat)) : Bool :=
  bonds.all fun b => match refundDue winner noticeWD signed b.1 with
    | none => true
    | some d => !decide (d < asOf) || b.2.any (· ≤ d)

theorem winner_waits_for_signing (w n a : Nat) (r : Option Nat) :
    refundsOK w n none a [(w, r)] = true := by simp [refundsOK, refundDue]

/-- Reverse test: a loser refunded on day 6 after the notice fails; on day 5 passes. -/
theorem loser_day_six :
    refundsOK 1 0 none 9 [(2, some 6)] = false ∧ refundsOK 1 0 none 9 [(2, some 5)] = true ∧
    refundsOK 1 0 none 9 [(2, none)] = false := by decide

/-- The per-supplier check agrees with the single-bond `Fulfil.bidRefundOK`. -/
theorem refund_agrees (n s r : Nat) (hn : n ≤ r) (hs : s ≤ r) (win : Bool) :
    Fulfil.bidRefundOK win n s r = true ↔
      r ≤ (refundDue 1 n (some s) (if win then 1 else 2)).getD 0 := by
  cases win <;> simp [Fulfil.bidRefundOK, Fulfil.onTime, refundDue] <;> omega

/-! ## GPR-034: methods, candidates and criteria -/

@[legal_model] structure Tenderer where
  id : Nat
  responsive : Bool
  price : Nat
  score : Nat
  deriving DecidableEq, Repr

/-- 最低评标价法: meets every substantive requirement and has the lowest price. -/
@[legal_model] def lowestPriceCandidate (pool : List Tenderer) (x : Tenderer) : Bool :=
  decide (x ∈ pool) && x.responsive && pool.all fun y => !y.responsive || decide (x.price ≤ y.price)

/-- 综合评分法: meets every substantive requirement and has the highest score. -/
@[legal_model] def topScoreCandidate (pool : List Tenderer) (x : Tenderer) : Bool :=
  decide (x ∈ pool) && x.responsive && pool.all fun y => !y.responsive || decide (y.score ≤ x.score)

/-- "招标文件中没有规定的评标标准不得作为评审的依据". -/
@[legal_model] def criteriaUsedOK (inFile used : List Nat) : Bool := allIn used inFile

theorem unlisted_criterion_fails (f u : List Nat) (c : Nat) (hc : c ∈ u) (no : c ∉ f) :
    criteriaUsedOK f u = false := by
  cases e : criteriaUsedOK f u with
  | false => rfl
  | true => exact absurd ((allIn_iff _ _).mp e c hc) no

theorem nonresponsive_never (pool : List Tenderer) (x : Tenderer) (h : x.responsive = false) :
    lowestPriceCandidate pool x = false ∧ topScoreCandidate pool x = false := by
  simp [lowestPriceCandidate, topScoreCandidate, h]

/-- The two methods can pick different candidates from the same pool. -/
theorem methods_differ :
    let a : Tenderer := ⟨1, true, 80, 70⟩
    let b : Tenderer := ⟨2, true, 90, 85⟩
    lowestPriceCandidate [a, b] a = true ∧ topScoreCandidate [a, b] a = false ∧
    topScoreCandidate [a, b] b = true := by decide

/-! ## GPR-038: single-source publicity -/

@[legal_model] structure SolePublicity where
  projectInfo : Bool
  supplierName : Bool
  designated : Bool
  mediaLevel : Level
  workDays : Nat
  deriving Repr

/-- GPR-038: at or above the public-tender threshold and GPL-031(一) (only one supplier,
external): project information and the supplier's name in media designated by a finance
department at provincial level or above, for at least five working days. -/
@[legal_model] def gpr38OK (amount threshold : Nat) (onlyOne : Bool) (p : Option SolePublicity) : Bool :=
  !(decide (threshold ≤ amount) && onlyOne) || match p with
    | none => false
    | some p => p.projectInfo && p.supplierName && p.designated && p.mediaLevel != .lower &&
        decide (5 ≤ p.workDays)

theorem below_threshold_no_duty (a t : Nat) (h : a < t) (o : Bool) (p : Option SolePublicity) :
    gpr38OK a t o p = true := by
  simp [gpr38OK]; omega

theorem sole_rejections :
    gpr38OK 100 100 true none = false ∧
    gpr38OK 100 100 true (some ⟨true, true, true, .lower, 5⟩) = false ∧
    gpr38OK 100 100 true (some ⟨true, true, true, .provincial, 4⟩) = false ∧
    gpr38OK 100 100 true (some ⟨true, true, true, .provincial, 5⟩) = true := by decide

/-! ## GPR-041: signatures and deemed consent -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Stance where
  | agree | dissent
  deriving DecidableEq, Repr

/-- "对评审报告有异议的，应当…签署不同意见，并说明理由，否则视为同意": a dissent counts only
if written on the report with reasons. Unsigned: `none` (the signature duty is broken). -/
@[legal_model] def stance (signed dissentWritten reasons : Bool) : Option Stance :=
  if !signed then none else if dissentWritten && reasons then some .dissent else some .agree

/-- Every member signs the report. -/
@[legal_model] def allSigned (members signers : List Nat) : Bool := allIn members signers

/-- 第二句: a file breaking a mandatory rule stops the review and the panel explains to the
buyer or the agent. -/
@[legal_model] def stopOK (violates stopped : Bool) (explainedTo : List Recipient) : Bool :=
  !violates || (stopped && (explainedTo.contains .buyer || explainedTo.contains .agent))

theorem unreasoned_dissent_is_consent : stance true true false = some .agree := rfl

theorem stance_none_iff (s d r : Bool) : stance s d r = none ↔ s = false := by
  cases s <;> cases d <;> cases r <;> simp [stance]

theorem stop_rejections :
    stopOK true false [.buyer] = false ∧ stopOK true true [.finance] = false ∧
    stopOK true true [.agent] = true ∧ allSigned [1, 2, 3] [1, 2] = false := by decide

/-! ## GPR-043 / MOF87-068: in order -/

/-- GPR-043 "按顺序确定": the first candidate in the report's order. -/
@[legal_model] def inOrder (ranking : List Nat) (chosen : Nat) : Bool := ranking.head? == some chosen

/-- The document published with the result depends on the method (GPR-043 第三句). -/
@[legal_model] def docWithResult : Formal.Contract.DocKind → Option Formal.Contract.DocKind
  | .tender => some .tender
  | .negotiation => some .negotiation
  | .inquiry => some .inquiry
  | _ => none

theorem skip_first_fails : inOrder [3, 5] 5 = false ∧ inOrder [3, 5] 3 = true := by decide

/-- MOF87-068 with ranks: the candidates holding the best rank. `ranks` pairs id and rank
(1 = first). -/
@[legal_model] def topRanked (ranks : List (Nat × Nat)) : List Nat :=
  let best := (ranks.map Prod.snd).min?.getD 0
  (ranks.filter fun r => r.2 == best).map Prod.fst

@[legal_model] def mof68Choice (ranks : List (Nat × Nat)) (chosen : Nat) (specified usedSpecified random : Bool) :
    Fulfil.Outcome :=
  Fulfil.choose (topRanked ranks) chosen specified usedSpecified random

/-- Reverse test: choosing the second-ranked is a bad choice; a tie needs the file's method
or a random draw. -/
theorem lower_rank_bad :
    mof68Choice [(1, 1), (2, 2)] 2 false false true = .badChoice ∧
    mof68Choice [(1, 1), (2, 2)] 1 false false false = .selected 1 ∧
    mof68Choice [(1, 1), (2, 1)] 2 false false false = .pendingTie := by decide

/-! ## GPR-044 with MOF87-064: re-review -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Ground where
  | sumError | outOfRange | objectiveMismatch | extremeScores | other
  deriving DecidableEq, Repr

/-- GPR-044: re-review only in the cases the finance ministry lists (MOF87-064 (一)-(四)),
reported in writing to the same-level finance department; no result changed by sample
testing or supplier inspection. -/
@[legal_model] def gpr44OK (g : Ground) (reported : Bool) (reportLevel unitLevel : Nat) (changedByInspection : Bool) :
    Bool :=
  g != .other && reported && decide (reportLevel = unitLevel) && !changedByInspection

/-- MOF87-064 asks for the written report only when the re-review changed the result. -/
@[legal_model] def mof64ReportDue (changed : Bool) : Bool := changed

/-- Conflict: an unchanged re-review must be reported under GPR-044 but not under MOF87-064. -/
theorem report_duty_differs :
    gpr44OK .sumError false 1 1 false = false ∧ mof64ReportDue false = false := by decide

/-- 重新评审书面报告的读法：`gpr44` 凡重新评审都报告，`mof64` 只在结果改变时报告。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive ReportReading where
  | gpr44 | mof64
  deriving DecidableEq, Repr

-- 建议口径（律师清单第90条，待律师确认）：凡组织重新评审都要书面报告本级财政部门，不论结果是否改变（条例第44条是上位法，87号令第64条只写了结果改变一种，不能免掉条例的报告义务）；另一读法：`reading := .mof64`
/-- 带默认口径的重新评审报告义务。 -/
@[legal_model] def reportDue44D (changed : Bool) (reading : ReportReading := .gpr44) : Bool :=
  match reading with
  | .gpr44 => true
  | .mof64 => mof64ReportDue changed

theorem rereview_rejections :
    gpr44OK .other true 1 1 false = false ∧ gpr44OK .sumError true 2 1 false = false ∧
    gpr44OK .sumError true 1 1 true = false ∧ gpr44OK .sumError true 1 1 false = true := by decide

/-! ## GPR-045 / MOF87-074: what acceptance covers and who takes part -/

/-- GPR-045: the acceptance report states performance on every technical, service and
safety standard in the contract. -/
@[legal_model] def gpr45Covers (technical service safety documented : List Nat) : Bool :=
  allIn (technical ++ service ++ safety) documented

/-- 第二句: a public-service project invites service users, has their opinion, and
publishes the result. -/
@[legal_model] def publicServiceOK (publicService invited opinion published : Bool) : Bool :=
  !publicService || (invited && opinion && published)

theorem missing_safety_fails (t s f d : List Nat) (x : Nat) (hx : x ∈ f) (no : x ∉ d) :
    gpr45Covers t s f d = false := by
  cases e : gpr45Covers t s f d with
  | false => rfl
  | true => exact absurd ((allIn_iff _ _).mp e x (by simp [hx])) no

/-- GPR-045 covers technical, service and safety standards; 财库〔2026〕2号 三 adds
commercial requirements: an acceptance can pass GPR-045 and fail 2号. 2号 only reaches
acceptances from 2026-02-01 (`acceptanceOKOn`); this theorem has no dates. -/
theorem commercial_gap :
    gpr45Covers [1] [2] [3] [1, 2, 3] = true ∧
    Formal.Tender.acceptanceCovers [1] [4] [1, 2, 3] = false := by decide

/-- 验收覆盖范围的读法：`both` 同时满足条例第45条与财库〔2026〕2号，`gpr45Only` 只看条例第45条。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive AcceptanceReading where
  | both | gpr45Only
  deriving DecidableEq, Repr

-- 建议口径（律师清单第91条，待律师确认）：验收既要覆盖条例第45条的技术、服务、安全标准，也要覆盖财库〔2026〕2号的商务要求（2号是新的专门文件，增加的是同向要求、与条例不冲突，两边都得过）；但只对2026-02-01施行后的项目，带日期的版本见 `acceptanceOKOn`；另一读法：`reading := .gpr45Only`
/-- 带默认口径的验收覆盖检查（不带日期，等于假定2号文已施行；有日期时用 `acceptanceOKOn`）。 -/
@[legal_model] def acceptanceOKD (technical service safety commercial documented : List Nat)
    (reading : AcceptanceReading := .both) : Bool :=
  match reading with
  | .both => gpr45Covers technical service safety documented &&
      Formal.Tender.acceptanceCovers technical commercial documented
  | .gpr45Only => gpr45Covers technical service safety documented

/-- 带施行日的验收覆盖检查（律师清单第91条默认口径用这个）。财库〔2026〕2号末段"本通知自2026年
2月1日起施行"，施行前的验收只适用条例第45条。`announced`、`accepted`：采购公告日、验收日
（`yyyymmdd`），按 `Formal.Tender.noticeApplies` 判断2号文是否适用——两日都在施行日后要求覆盖
商务要求；都在施行日前只看条例第45条；跨施行日或日期缺，商务要求已覆盖则合格，否则待人工。
条例第45条三项缺一，任何日期都不合格。 -/
@[legal_model] def acceptanceOKOn (announced accepted : Option Nat)
    (technical service safety commercial documented : List Nat)
    (reading : AcceptanceReading := .both) : Option Bool :=
  if !gpr45Covers technical service safety documented then some false
  else match reading with
  | .gpr45Only => some true
  | .both =>
    let covers := Formal.Tender.acceptanceCovers technical commercial documented
    let applies : Option Bool := match announced, accepted with
      | some a, some r => Formal.Tender.noticeApplies a r
      | _, _ => none
    match applies with
    | some true => some covers
    | some false => some true
    | none => if covers then some true else none

/-- 施行日前公告、验收的项目：结果只取决于条例第45条（不溯及既往）。 -/
theorem acceptance_before_2026 (a r : Nat) (ha : a < 20260201) (hr : r < 20260201)
    (t s f c d : List Nat) :
    acceptanceOKOn (some a) (some r) t s f c d = some (gpr45Covers t s f d) := by
  have na : ¬ 20260201 ≤ a := by omega
  have nr : ¬ 20260201 ≤ r := by omega
  cases h : gpr45Covers t s f d <;>
    simp [acceptanceOKOn, h, Formal.Tender.noticeApplies, Formal.Tender.effectiveOn, na, nr]

/-- r7 第2节反例：2024年公告、验收，覆盖了技术、服务、安全，没写商务要求：修前默认判不合格，
现判合格；2026-02-01后公告、验收的同一报告不合格；跨施行日待人工。 -/
theorem acceptance_dated_cases :
    acceptanceOKOn (some 20240301) (some 20241001) [1] [2] [3] [4] [1, 2, 3] = some true ∧
    acceptanceOKOn (some 20260301) (some 20261001) [1] [2] [3] [4] [1, 2, 3] = some false ∧
    acceptanceOKOn (some 20260301) (some 20261001) [1] [2] [3] [4] [1, 2, 3, 4] = some true ∧
    acceptanceOKOn (some 20251201) (some 20260301) [1] [2] [3] [4] [1, 2, 3] = none ∧
    acceptanceOKOn (some 20240301) (some 20241001) [1] [2] [3] [4] [1, 2] = some false := by
  decide

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Participant where
  | bidder (id : Nat) | thirdParty (id : Nat)
  deriving DecidableEq, Repr

/-- MOF87-074: invited bidders took part in this project and are not the winner ("其他投标人");
every participant's opinion is filed with the acceptance report. -/
@[legal_model] def mof74OK (bidders : List Nat) (winner : Nat) (ps filed : List Participant) : Bool :=
  ps.all (fun p => match p with
    | .bidder i => bidders.contains i && i != winner
    | .thirdParty _ => true) && ps.all filed.contains

theorem participant_rejections :
    mof74OK [1, 2] 1 [.bidder 1] [.bidder 1] = false ∧
    mof74OK [1, 2] 1 [.bidder 3] [.bidder 3] = false ∧
    mof74OK [1, 2] 1 [.bidder 2, .thirdParty 9] [.bidder 2] = false ∧
    mof74OK [1, 2] 1 [.bidder 2, .thirdParty 9] [.bidder 2, .thirdParty 9] = true := by decide

/-! ## MOF87-069: the result notice and individual notices -/

/-- MOF87-069 by itself (the article does not require publishing an evaluated price or total
score; 财办库〔2023〕243号第二项 adds that from 2023-12-08, see `Fulfil.tenderNotice243`). -/
@[legal_model] def tenderNotice69 (m : Fulfil.Method) (a : Fulfil.Announcement) : Bool :=
  Fulfil.baseNotice a && a.includesDuration && a.durationWorkdays == 1 && a.simultaneous &&
    (!a.recommendedInvitations || a.listAndReasons) && a.excludedInformed &&
    (decide (m = .price) || a.othersScoresAndRanks)

theorem old_notice_implies_69 (m : Fulfil.Method) (a : Fulfil.Announcement)
    (h : Fulfil.tenderNotice m a = true) : tenderNotice69 m a = true := h

/-- Each bidder failing qualification is told why; under comprehensive scoring each loser is
told its own score and rank, as recorded (`scores`: id, score, rank). -/
@[legal_model] def individualOK (comprehensive : Bool) (failedQual reasonsTo losers : List Nat)
    (scores told : List (Nat × Nat × Nat)) : Bool :=
  allIn failedQual reasonsTo &&
    (!comprehensive || losers.all fun l => scores.any fun s => s.1 == l && told.contains s)

/-- MOF87-069 "在公告中标结果的同时…发出中标通知书": same working day. -/
@[legal_model] def sameDay (posted issued : Nat) : Bool := posted == issued

theorem individual_rejections :
    individualOK true [] [] [2] [(2, 70, 2)] [(2, 71, 2)] = false ∧
    individualOK true [] [] [2] [(2, 70, 2)] [] = false ∧
    individualOK false [] [] [2] [(2, 70, 2)] [] = true ∧
    individualOK true [3] [] [] [] [] = false := by decide

/-- 第三轮更正（原名 `extra_disclosure_overreach`，曾把"不要求公告评审报价/总得分"证成正确——
只对87号令第69条本身成立）：`Fulfil.tenderNotice` 与 `tenderNotice69` 都是第69条本身，处处相等；
加上财办库〔2023〕243号第二项后，2023-12-08起发布、未载评审总得分的综合评分法公告不合格。 -/
theorem notice69_vs_243 (m : Fulfil.Method) (a : Fulfil.Announcement) :
    Fulfil.tenderNotice m a = tenderNotice69 m a ∧
    let b : Fulfil.Announcement := ⟨true, true, true, true, true, true, 1, true, false, false,
      true, true, true, false, false⟩
    tenderNotice69 .comprehensive b = true ∧
    Fulfil.tenderNotice243 (some 20240301) .comprehensive b = some false :=
  ⟨rfl, by decide⟩

/-- `ordinaryTimeline` lets posting and issuing fall on different days within the two-day
window; MOF87-069 needs one day. -/
theorem timeline_needs_same_day :
    Fulfil.ordinaryTimeline (.own 0) 1 2 3 = true ∧ sameDay 2 3 = false := by decide

end RuleGauge.Deepen.Contract

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Deepen.Contract

@[legal_model] def negItemTerms : CnLaw.LegalModel (List RuleGauge.Deepen.Contract.NegItem) :=
  ⟨{ source := ⟨⟨.registered "cn_05_032", "2014-08-31", 38, "条文"⟩,
      "第三十八条采用竞争性谈判方式采购的，应当遵循下列程序：（一）成立谈判小组。谈判小组由采购人的代表和有关专家共三人以上的单数组成，其中专家的人数不得少于成员总数的三分之二。（二）制定谈判文件。谈判文件应当明确谈判程序、谈判内容、合同草案的条款以及评定成交的标准等事项。（三）确定邀请参加谈判的供应商名单。谈判小组从符合相应资格条件的供应商名单中确定不少于三家的供应商参加谈判，并向其提供谈判文件。（四）谈判。谈判小组所有成员集中与单一供应商分别进行谈判。在谈判中，谈判的任何一方不得透露与谈判有关的其他供应商的技术资料、价格和其他信息。谈判文件有实质性变动的，谈判小组应当以书面形式通知所有参加谈判的供应商。（五）确定成交供应商。谈判结束后，谈判小组应当要求所有参加谈判的供应商在规定时间内进行最后报价，采购人从谈判小组提出的成交候选人中根据符合采购需求、质量和服务相等且报价最低的原则确定成交供应商，并将结果通知所有参加谈判的未成交的供应商。"⟩
     methods := [.literal, .systematic]
     conclusion := "第二项谈判文件应当明确的四项内容，保留其他要求的可能性。"
     scopeNote := "GPL-038，仅列举下表所对应的原文术语。" },
   [.procedure, .content, .draftTerms, .awardCriteria]⟩

@[legal_model] def negItemTermsMapping : CnLaw.LegalModel.EnumerationMapping negItemTerms where
  entries := [
    ("谈判程序", [.procedure]),
    ("谈判内容", [.content]),
    ("合同草案的条款", [.draftTerms]),
    ("评定成交的标准", [.awardCriteria])]

@[legal_model] def inqItemTerms : CnLaw.LegalModel (List RuleGauge.Deepen.Contract.InqItem) :=
  ⟨{ source := ⟨⟨.registered "cn_05_032", "2014-08-31", 40, "条文"⟩,
      "第四十条采取询价方式采购的，应当遵循下列程序：（一）成立询价小组。询价小组由采购人的代表和有关专家共三人以上的单数组成，其中专家的人数不得少于成员总数的三分之二。询价小组应当对采购项目的价格构成和评定成交的标准等事项作出规定。（二）确定被询价的供应商名单。询价小组根据采购需求，从符合相应资格条件的供应商名单中确定不少于三家的供应商，并向其发出询价通知书让其报价。（三）询价。询价小组要求被询价的供应商一次报出不得更改的价格。（四）确定成交供应商。采购人根据符合采购需求、质量和服务相等且报价最低的原则确定成交供应商，并将结果通知所有被询价的未成交的供应商。"⟩
     methods := [.literal, .systematic]
     conclusion := "询价小组成立后要对这两项作出规定。"
     scopeNote := "GPL-040，仅列举下表所对应的原文术语。" },
   [.priceComposition, .awardCriteria]⟩

@[legal_model] def inqItemTermsMapping : CnLaw.LegalModel.EnumerationMapping inqItemTerms where
  entries := [
    ("价格构成", [.priceComposition]),
    ("评定成交的标准", [.awardCriteria])]

@[legal_model] def docPartTerms : CnLaw.LegalModel (List RuleGauge.Deepen.Contract.DocPart) :=
  ⟨{ source := ⟨⟨.registered "cn_05_032", "2014-08-31", 42, "条文"⟩,
      "第四十二条采购人、采购代理机构对政府采购项目每项采购活动的采购文件应当妥善保存，不得伪造、变造、隐匿或者销毁。采购文件的保存期限为从采购结束之日起至少保存十五年。采购文件包括采购活动记录、采购预算、招标文件、投标文件、评标标准、评估报告、定标文件、合同文本、验收证明、质疑答复、投诉处理决定及其他有关文件、资料。采购活动记录至少应当包括下列内容：（一）采购项目类别、名称；（二）采购项目预算、资金构成和合同价格；（三）采购方式，采用公开招标以外的采购方式的，应当载明原因；（四）邀请和选择供应商的条件及原因；（五）评标标准及确定中标人的原因；（六）废标的原因；（七）采用招标以外采购方式的相应记载。"⟩
     methods := [.literal, .systematic]
     conclusion := "只列原文明列文件。逐项判断在具体程序中是否产生，其他资料仍须审查。"
     scopeNote := "GPL-042，仅列举下表所对应的原文术语。" },
   [.record, .budget, .tenderDoc, .bids, .criteria, .evalReport, .awardDoc, .contract, .acceptanceProof, .challengeReply, .complaintDecision]⟩

@[legal_model] def docPartTermsMapping : CnLaw.LegalModel.EnumerationMapping docPartTerms where
  entries := [
    ("采购活动记录", [.record]),
    ("采购预算", [.budget]),
    ("招标文件", [.tenderDoc]),
    ("投标文件", [.bids]),
    ("评标标准", [.criteria]),
    ("评估报告", [.evalReport]),
    ("定标文件", [.awardDoc]),
    ("合同文本", [.contract]),
    ("验收证明", [.acceptanceProof]),
    ("质疑答复", [.challengeReply]),
    ("投诉处理决定", [.complaintDecision])]

@[legal_model] def ruleGPL038 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 38, "条文"⟩,
      "采用竞争性谈判方式采购的，应当遵循下列程序：（一）成立谈判小组。谈判小组由采购人的代表和有关专家共三人以上的单数组成，其中专家的人数不得少于成员总数的三分之二。（二）制定谈判文件。谈判文件应当明确谈判程序、谈判内容、合同草案的条款以及评定成交的标准等事项。（三）确定邀请参加谈判的供应商名单。谈判小组从符合相应资格条件的供应商名单中确定不少于三家的供应商参加谈判，并向其提供谈判文件。（四）谈判。谈判小组所有成员集中与单一供应商分别进行谈判。在谈判中，谈判的任何一方不得透露与谈判有关的其他供应商的技术资料、价格和其他信息。谈判文件有实质性变动的，谈判小组应当以书面形式通知所有参加谈判的供应商。（五）确定成交供应商。谈判结束后，谈判小组应当要求所有参加谈判的供应商在规定时间内进行最后报价，采购人从谈判小组提出的成交候选人中根据符合采购需求、质量和服务相等且报价最低的原则确定成交供应商，并将结果通知所有参加谈判的未成交的供应商。"⟩
    methods := [.literal, .systematic]
    conclusion := "普通谈判组成、邀请、保密与合格最低价；谈判文件四项内容、从合格名单邀请不少于三家并提供文件、实质变动书面通知全部参加者、成交须在候选人中报价最低、未成交者全部通知"
    scopeNote := "仅剩判断：供应商是否符合相应资格条件、成交候选人是否“符合采购需求、质量和服务相等”、谈判中是否透露他人信息、谈判文件变动是否“实质性”；提高人数及转谈判两家见Route；原价预算须先筛"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 40, "条文"⟩,
      "采取询价方式采购的，应当遵循下列程序：（一）成立询价小组。询价小组由采购人的代表和有关专家共三人以上的单数组成，其中专家的人数不得少于成员总数的三分之二。询价小组应当对采购项目的价格构成和评定成交的标准等事项作出规定。（二）确定被询价的供应商名单。询价小组根据采购需求，从符合相应资格条件的供应商名单中确定不少于三家的供应商，并向其发出询价通知书让其报价。（三）询价。询价小组要求被询价的供应商一次报出不得更改的价格。（四）确定成交供应商。采购人根据符合采购需求、质量和服务相等且报价最低的原则确定成交供应商，并将结果通知所有被询价的未成交的供应商。"⟩, .relatedProvision, "普通询价组成、邀请、一次报价及最低价；询价小组规定价格构成和成交标准、报价只来自已发通知的被询价人且每家至多一次、被询价未成交者全部通知（含未报价者）"⟩] }
  (
    @RuleGauge.Deepen.Contract.allIn,
    @RuleGauge.Deepen.Contract.negDocOK,
    @RuleGauge.Deepen.Contract.invitedFromList,
    @RuleGauge.Deepen.Contract.changeNoticeOK,
    @RuleGauge.Deepen.Contract.losersNotified,
    @RuleGauge.Deepen.Contract.negAwardOK)

@[legal_model] def ruleGPL033 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 33, "条文"⟩,
      "负有编制部门预算职责的部门在编制下一财政年度部门预算时，应当将该财政年度政府采购的项目及资金预算列出，报本级财政部门汇总。部门预算的审批，按预算管理权限和程序进行。"⟩
    methods := [.literal, .systematic]
    conclusion := "负有编制部门预算职责的部门在编下一财政年度部门预算时列出该年度采购项目及资金预算并报同级财政部门汇总；须列出的项目按第2条确定：财政性资金且在集中采购目录内或达到限额标准（含本数）"
    scopeNote := "仅剩判断：采购是否使用财政性资金、是否属集中采购目录品目（目录与限额标准外部给出）、编制主体是否负有部门预算职责；第二句部门预算审批转致预算法，本项目未收录" }
  (
    @RuleGauge.Deepen.Contract.isGovProcurement,
    @RuleGauge.Deepen.Contract.mustList,
    @RuleGauge.Deepen.Contract.budgetCovers)

@[legal_model] def ruleGPR029 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 29, "条文"⟩,
      "采购人应当根据集中采购目录、采购限额标准和已批复的部门预算编制政府采购实施计划，报本级人民政府财政部门备案。"⟩
    methods := [.literal, .systematic]
    conclusion := "实施计划逐项对应已批复预算行且同一行合计不超批复额、目录内项目集中采购、报同级财政部门备案；实施计划须覆盖按法第2条属于政府采购的全部项目且如实标注是否目录内"
    scopeNote := "仅剩判断：项目是否属集中采购目录品目、是否使用财政性资金（目录与限额标准外部给出）" }
  (
    @RuleGauge.Deepen.Contract.planCovers,
    @RuleGauge.Deepen.Contract.planFullOK)

@[legal_model] def ruleGPL040 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 40, "条文"⟩,
      "采取询价方式采购的，应当遵循下列程序：（一）成立询价小组。询价小组由采购人的代表和有关专家共三人以上的单数组成，其中专家的人数不得少于成员总数的三分之二。询价小组应当对采购项目的价格构成和评定成交的标准等事项作出规定。（二）确定被询价的供应商名单。询价小组根据采购需求，从符合相应资格条件的供应商名单中确定不少于三家的供应商，并向其发出询价通知书让其报价。（三）询价。询价小组要求被询价的供应商一次报出不得更改的价格。（四）确定成交供应商。采购人根据符合采购需求、质量和服务相等且报价最低的原则确定成交供应商，并将结果通知所有被询价的未成交的供应商。"⟩
    methods := [.literal, .systematic]
    conclusion := "普通询价组成、邀请、一次报价及最低价；询价小组规定价格构成和成交标准、报价只来自已发通知的被询价人且每家至多一次、被询价未成交者全部通知（含未报价者）"
    scopeNote := "仅剩判断：供应商是否符合相应资格条件、是否“符合采购需求、质量和服务相等”、价格构成和评定成交标准的具体内容；预算须先筛" }
  (
    @RuleGauge.Deepen.Contract.inqRulesOK,
    @RuleGauge.Deepen.Contract.oneQuoteEach)

@[legal_model] def ruleGPL041 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 41, "条文"⟩,
      "采购人或者其委托的采购代理机构应当组织对供应商履约的验收。大型或者复杂的政府采购项目，应当邀请国家认可的质量检测机构参加验收工作。验收方成员应当在验收书上签字，并承担相应的法律责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "组织、质检机构参加、签字和验收书；验收由采购人或代理机构组织、验收方每个成员签字并各自承担责任"
    scopeNote := "仅剩判断：项目是否“大型或者复杂”、质检机构是否“国家认可”、签字人应承担的法律责任内容" }
  (
    @RuleGauge.Deepen.Contract.gpl41OK,
    @RuleGauge.Deepen.Contract.liableMembers)

@[legal_model] def ruleGPL042 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 42, "条文"⟩,
      "采购人、采购代理机构对政府采购项目每项采购活动的采购文件应当妥善保存，不得伪造、变造、隐匿或者销毁。采购文件的保存期限为从采购结束之日起至少保存十五年。采购文件包括采购活动记录、采购预算、招标文件、投标文件、评标标准、评估报告、定标文件、合同文本、验收证明、质疑答复、投诉处理决定及其他有关文件、资料。采购活动记录至少应当包括下列内容：（一）采购项目类别、名称；（二）采购项目预算、资金构成和合同价格；（三）采购方式，采用公开招标以外的采购方式的，应当载明原因；（四）邀请和选择供应商的条件及原因；（五）评标标准及确定中标人的原因；（六）废标的原因；（七）采用招标以外采购方式的相应记载。"⟩
    methods := [.literal, .systematic]
    conclusion := "采购结束起15年与记录类别、资料完整保护；十五年按日期计算，期满当日及以前销毁即违反；采购文件按实际发生的文件逐项保存"
    scopeNote := "仅剩判断：保存是否“妥善”、有无伪造变造隐匿销毁（事实认定）、“其他有关文件、资料”的范围；十五年按民法典第201、202条算到对应日（无对应日取月末）为解释选择"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 76, "条文"⟩,
      "采购人、采购代理机构应当建立真实完整的招标采购档案，妥善保存每项采购活动的采购文件。"⟩, .companionNorm, "真实完整档案及妥善保存；每项采购活动都有档案，保存期按法第42条十五年计"⟩] }
  (
    @RuleGauge.Deepen.Contract.leap,
    @RuleGauge.Deepen.Contract.monthDays,
    @RuleGauge.Deepen.Contract.yearsLastDay,
    @RuleGauge.Deepen.Contract.retentionOK,
    @RuleGauge.Deepen.Contract.docsRequired,
    @RuleGauge.Deepen.Contract.gpl42OK)

@[legal_model] def ruleMOF87076 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 76, "条文"⟩,
      "采购人、采购代理机构应当建立真实完整的招标采购档案，妥善保存每项采购活动的采购文件。"⟩
    methods := [.literal, .systematic]
    conclusion := "真实完整档案及妥善保存；每项采购活动都有档案，保存期按法第42条十五年计"
    scopeNote := "仅剩判断：档案是否“真实完整”、保存是否“妥善”" }
  @RuleGauge.Deepen.Contract.everyActivityArchived

@[legal_model] def ruleGPL043 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 43, "条文"⟩,
      "政府采购合同适用合同法。采购人和供应商之间的权利和义务，应当按照平等、自愿的原则以合同方式约定。采购人可以委托采购代理机构代表其与供应商签订政府采购合同。由采购代理机构以采购人名义签订合同的，应当提交采购人的授权委托书，作为合同附件。"⟩
    methods := [.literal, .systematic]
    conclusion := "平等自愿及代理签约附授权；所引合同法按事实日期分段：2003-01-01前不适用，2020-12-31前合同法（跨2021-01-01的持续事实走民法典时间效力，待人工），2021-01-01起按民法典（gpl43Law，与87号令第73条的mof73Law一致）"
    scopeNote := "仅剩判断：是否平等自愿；跨2021-01-01持续的事实适用哪部法（民法典时间效力规定）返回待人工；旧读法gpl43Referral在2021年后仍返回未解决，默认以gpl43Law为准；代理机构以自己名义签约原文未规定，返回 none" }
  (
    @RuleGauge.Deepen.Contract.gpl43Referral,
    @RuleGauge.Deepen.Contract.signingOK)

@[legal_model] def ruleGPL046 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 46, "条文"⟩,
      "采购人与中标、成交供应商应当在中标、成交通知书发出之日起三十日内，按照采购文件确定的事项签订政府采购合同。中标、成交通知书对采购人和中标、成交供应商均具有法律效力。中标、成交通知书发出后，采购人改变中标、成交结果的，或者中标、成交供应商放弃中标、成交项目的，应当依法承担法律责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "通知发出后30日（首日不计、末日法定休假日顺延）及依采购文件签约；与财办库〔2023〕243号第四项衔接：2023-12-08起消除的不可抗力致迟延签约的，消除后7日内签约按时（第7日逢休假日顺延），施行前消除的不适用，消除日期缺时待核；按采购文件确定事项签约；通知发出后改变结果或放弃的一方担责"
    scopeNote := "仅剩判断：合同与采购文件不同处是否实质性、是否确因不可抗力迟延、法律责任的具体内容；法定休假日日历外部给出；243号第四项的适用以不可抗力消除日判断（原文未写以哪个日期为准，解释选择）；本条对改变结果、放弃中标未加“违法”“无正当理由”限定，与87号令第70条宽窄不一（gpl46_vs_mof70）"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 71, "条文"⟩,
      "采购人应当自中标通知书发出之日起30日内，按照招标文件和中标人投标文件的规定，与中标人签订书面合同。所签订的合同不得对招标文件确定的事项和中标人投标文件作实质性修改。采购人不得向中标人提出任何不合理的要求作为签订合同的条件。"⟩, .companionNorm, "书面、通知起30日（末日按85条顺延）、实质不变和无不合理条件；招标文件和投标文件确定的事项逐项照搬或经认定非实质改动；2023-12-08起另有财办库〔2023〕243号第四项不可抗力消除后7日签约窗口"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 70, "条文"⟩,
      "中标通知书发出后，采购人不得违法改变中标结果，中标人无正当理由不得放弃中标。"⟩, .companionNorm, "违法改判或无正当理由放弃；与法第46条对照：本条加了“违法”“无正当理由”限定"⟩] }
  (
    @RuleGauge.Deepen.Contract.signingOn,
    @RuleGauge.Deepen.Contract.toOld,
    @RuleGauge.Deepen.Contract.termsKept,
    @RuleGauge.Deepen.Contract.gpl46Liable,
    @RuleGauge.Deepen.Contract.liable46D)

@[legal_model] def ruleGPL048 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 48, "条文"⟩,
      "经采购人同意，中标、成交供应商可以依法采取分包方式履行合同。政府采购合同分包履行的，中标、成交供应商就采购项目和分包项目向采购人负责，分包供应商就分包项目承担责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "采购人同意、依法分包及双层责任；中标供应商对全部项目（含分包部分）向采购人负责，分包供应商只对其分包部分负责"
    scopeNote := "仅剩判断：分包是否“依法”（分包范围、资质等）、责任的具体内容" }
  (
    @RuleGauge.Deepen.Contract.subcontractUseOK,
    @RuleGauge.Deepen.Contract.answerable)

@[legal_model] def ruleGPL050 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 50, "条文"⟩,
      "政府采购合同的双方当事人不得擅自变更、中止或者终止合同。政府采购合同继续履行将损害国家利益和社会公共利益的，双方当事人应当变更、中止或者终止合同。有过错的一方应当承担赔偿责任，双方都有过错的，各自承担相应的责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "禁止擅自处理及公共利益危险、各自过错；有损公共利益时不得继续履行，双方变更中止终止合规；无损害时单方变更违法"
    scopeNote := "仅剩判断：继续履行是否损害国家利益和社会公共利益、过错认定、赔偿数额；两种情形原文未定、返回 none：一方单方变更有损公共利益的合同（介于“不得擅自”与“应当变更”之间，默认口径见gpl50D），双方协商变更中止终止无害合同（是否“擅自”要看有无政府采购法上的依据，如第49条补充合同；财办库〔2023〕243号第一项“依照政府采购法确需变更”）" }
  (
    @RuleGauge.Deepen.Contract.gpl50,
    @RuleGauge.Deepen.Contract.gpl50D)

@[legal_model] def ruleGPR033 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 33, "条文"⟩,
      "招标文件要求投标人提交投标保证金的，投标保证金不得超过采购项目预算金额的2%。投标保证金应当以支票、汇票、本票或者金融机构、担保机构出具的保函等非现金形式提交。投标人未按照招标文件要求提交投标保证金的，投标无效。采购人或者采购代理机构应当自中标通知书发出之日起5个工作日内退还未中标供应商的投标保证金，自政府采购合同签订之日起5个工作日内退还中标供应商的投标保证金。竞争性谈判或者询价采购中要求参加谈判或者询价的供应商提交保证金的，参照前两款的规定执行。"⟩
    methods := [.literal, .systematic]
    conclusion := "非现金、预算2%、无效触发、分类退还五工作日；逐家退还：未中标者自通知书发出、中标者自合同签订起5个工作日"
    scopeNote := "仅剩判断：提交形式是否属非现金形式（“等”字开放）、谈判询价中“参照”前两款时的对应；是否按招标文件要求提交为事实" }
  (
    @RuleGauge.Deepen.Contract.refundDue,
    @RuleGauge.Deepen.Contract.refundsOK)

@[legal_model] def ruleGPR034 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 34, "条文"⟩,
      "政府采购招标评标方法分为最低评标价法和综合评分法。最低评标价法，是指投标文件满足招标文件全部实质性要求且投标报价最低的供应商为中标候选人的评标方法。综合评分法，是指投标文件满足招标文件全部实质性要求且按照评审因素的量化指标评审得分最高的供应商为中标候选人的评标方法。技术、服务等标准统一的货物和服务项目，应当采用最低评标价法。采用综合评分法的，评审标准中的分值设置应当与评审因素的量化指标相对应。招标文件中没有规定的评标标准不得作为评审的依据。"⟩
    methods := [.literal, .systematic]
    conclusion := "标准统一适用最低价及公布、量化对应；两种方法的中标候选人定义、招标文件未规定的评标标准不得使用"
    scopeNote := "仅剩判断：技术、服务等标准是否“统一”、分值设置是否与量化指标“相对应”、投标是否满足全部实质性要求；排序和同分见Tender" }
  (
    @RuleGauge.Deepen.Contract.lowestPriceCandidate,
    @RuleGauge.Deepen.Contract.topScoreCandidate,
    @RuleGauge.Deepen.Contract.criteriaUsedOK)

@[legal_model] def ruleGPR038 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 38, "条文"⟩,
      "达到公开招标数额标准，符合政府采购法第三十一条第一项规定情形，只能从唯一供应商处采购的，采购人应当将采购项目信息和唯一供应商名称在省级以上人民政府财政部门指定的媒体上公示，公示期不得少于5个工作日。"⟩
    methods := [.literal, .systematic]
    conclusion := "达公开招标标准且唯一来源时指定媒体至少五工作日；达到公开招标数额标准（含本数）时，在省级以上财政部门指定媒体公示项目信息和供应商名称不少于5个工作日"
    scopeNote := "仅剩判断：是否属政府采购法第31条第1项“只能从唯一供应商处采购”；公示内容是否真实" }
  @RuleGauge.Deepen.Contract.gpr38OK

@[legal_model] def ruleGPR041 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 41, "条文"⟩,
      "评标委员会、竞争性谈判小组或者询价小组成员应当按照客观、公正、审慎的原则，根据采购文件规定的评审程序、评审方法和评审标准进行独立评审。采购文件内容违反国家有关强制性规定的，评标委员会、竞争性谈判小组或者询价小组应当停止评审并向采购人或者采购代理机构说明情况。评标委员会、竞争性谈判小组或者询价小组成员应当在评审报告上签字，对自己的评审意见承担法律责任。对评审报告有异议的，应当在评审报告上签署不同意见，并说明理由，否则视为同意评审报告。"⟩
    methods := [.literal, .systematic]
    conclusion := "独立、强制停止、签字及理由；不同意见未说明理由视为同意、全体签字、停止评审须向采购人或代理机构说明"
    scopeNote := "仅剩判断：是否客观公正审慎独立评审、采购文件是否违反国家强制性规定、法律责任内容" }
  (
    @RuleGauge.Deepen.Contract.stance,
    @RuleGauge.Deepen.Contract.allSigned,
    @RuleGauge.Deepen.Contract.stopOK)

@[legal_model] def ruleGPR043 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 43, "条文"⟩,
      "采购代理机构应当自评审结束之日起2个工作日内将评审报告送交采购人。采购人应当自收到评审报告之日起5个工作日内在评审报告推荐的中标或者成交候选人中按顺序确定中标或者成交供应商。采购人或者采购代理机构应当自中标、成交供应商确定之日起2个工作日内，发出中标、成交通知书，并在省级以上人民政府财政部门指定的媒体上公告中标、成交结果，招标文件、竞争性谈判文件、询价通知书随中标、成交结果同时公告。中标、成交结果公告内容应当包括采购人和采购代理机构的名称、地址、联系方式，项目名称和项目编号，中标或者成交供应商名称、地址和中标或者成交金额，主要中标或者成交标的的名称、规格型号、数量、单价、服务要求以及评审专家名单。"⟩
    methods := [.literal, .systematic]
    conclusion := "报告发出与收到分离、依序确定、通知和公告内容；按顺序即取报告排序第一位；随结果公告的文件按采购方式对应"
    scopeNote := "仅剩判断：“送交”指发出还是送达（原文未明，模型分开记录）" }
  (
    @RuleGauge.Deepen.Contract.inOrder,
    @RuleGauge.Deepen.Contract.docWithResult)

@[legal_model] def ruleMOF87068 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 68, "条文"⟩,
      "采购代理机构应当在评标结束后2个工作日内将评标报告送采购人。采购人应当自收到评标报告之日起５个工作日内，在评标报告确定的中标候选人名单中按顺序确定中标人。中标候选人并列的，由采购人或者采购人委托评标委员会按照招标文件规定的方式确定中标人；招标文件未规定的，采取随机抽取的方式确定。采购人自行组织招标的，应当在评标结束后5个工作日内确定中标人。采购人在收到评标报告5个工作日内未按评标报告推荐的中标候选人顺序确定中标人，又不能说明合法理由的，视同按评标报告推荐的顺序确定排名第一的中标候选人为中标人。"⟩
    methods := [.literal, .systematic]
    conclusion := "自办及委托分轨、并列、逾期无理由视同首名；按排名取最高名次者，并列按文件方式或随机"
    scopeNote := "仅剩判断：未按顺序定标能否说明合法理由；自行组织招标时视同规则的起算点原文未明（原文以收到评标报告起算），转人工" }
  (
    @RuleGauge.Deepen.Contract.topRanked,
    @RuleGauge.Deepen.Contract.mof68Choice)

@[legal_model] def ruleGPR044 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 44, "条文"⟩,
      "除国务院财政部门规定的情形外，采购人、采购代理机构不得以任何理由组织重新评审。采购人、采购代理机构按照国务院财政部门的规定组织重新评审的，应当书面报告本级人民政府财政部门。采购人或者采购代理机构不得通过对样品进行检测、对供应商进行考察等方式改变评审结果。"⟩
    methods := [.literal, .systematic]
    conclusion := "例外重评须书面报告和禁止借考察改判；只在财政部规定的情形重评、向本级财政部门书面报告、不得以检测考察改变结果"
    scopeNote := "仅剩判断：是否属87号令第64条所列情形（如“评分畸高、畸低”）；本条要求凡组织重新评审都书面报告本级财政部门，87号令第64条只要求改变结果的报告（report_duty_differs）" }
  (
    @RuleGauge.Deepen.Contract.gpr44OK,
    @RuleGauge.Deepen.Contract.mof64ReportDue,
    @RuleGauge.Deepen.Contract.reportDue44D)

@[legal_model] def ruleGPR045 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 45, "条文"⟩,
      "采购人或者采购代理机构应当按照政府采购合同规定的技术、服务、安全标准组织对供应商履约情况进行验收，并出具验收书。验收书应当包括每一项技术、服务、安全标准的履约情况。政府向社会公众提供的公共服务项目，验收时应当邀请服务对象参与并出具意见，验收结果应当向社会公告。"⟩
    methods := [.literal, .systematic]
    conclusion := "逐项验收、公共服务邀请意见及公告；验收书须覆盖每项技术、服务、安全标准；与2号文比，本条不含商务要求；2号文2026-02-01施行，施行前公告、验收的项目只按本条（acceptanceOKOn）"
    scopeNote := "仅剩判断：是否属“政府向社会公众提供的公共服务项目”；采购公告与验收跨2号文施行日时返回待人工；清单上游覆盖见Demand"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 3, "三第1段"⟩,
      "采购人应当落实履约验收责任，依法组织履约验收工作，验收内容要包括每一项技术和商务要求的履约情况。对报价触发异常低价投标（响应）审查程序后仍中标（成交）的供应商，采购人要重点关注其履约承诺、实际履约情况等。对可以分期实施的采购项目，实行分期考核、分期验收、分期支付，及时掌握供应商履约进展。如供应商中标（成交）后无正当理由拒不签订政府采购合同的，依法予以处理；如供应商不履行合同或者未按合同约定履行合同导致验收不合格的，采购人应当依法追究其违约责任。"⟩, .companionNorm, "验收须逐项覆盖全部技术和商务要求；触发审查后仍中标的供应商列入重点关注名单；可分期实施的项目至少分两期，每期付款须有该期验收，且逐期支付（已验收的前一期未付而后一期已付即为一次性支付，不合规）；每期须考核；无正当理由拒签须处理；供应商原因验收不合格须追责"⟩] }
  (
    @RuleGauge.Deepen.Contract.gpr45Covers,
    @RuleGauge.Deepen.Contract.publicServiceOK,
    @RuleGauge.Deepen.Contract.acceptanceOKD,
    @RuleGauge.Deepen.Contract.acceptanceOKOn)

@[legal_model] def ruleMOF87074 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 74, "条文"⟩,
      "采购人应当及时对采购项目进行验收。采购人可以邀请参加本项目的其他投标人或者第三方机构参与验收。参与验收的投标人或者第三方机构的意见作为验收书的参考资料一并存档。"⟩
    methods := [.literal, .systematic]
    conclusion := "及时验收及参与投标人或第三方意见存档；受邀投标人须参加本项目且不是中标人，参与者意见全部随验收书存档"
    scopeNote := "仅剩判断：验收是否“及时”、参与者是否实质参与" }
  @RuleGauge.Deepen.Contract.mof74OK

@[legal_model] def ruleMOF87069 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 69, "条文"⟩,
      "采购人或者采购代理机构应当自中标人确定之日起2个工作日内，在省级以上财政部门指定的媒体上公告中标结果，招标文件应当随中标结果同时公告。中标结果公告内容应当包括采购人及其委托的采购代理机构的名称、地址、联系方式，项目名称和项目编号，中标人名称、地址和中标金额，主要中标标的的名称、规格型号、数量、单价、服务要求，中标公告期限以及评审专家名单。中标公告期限为1个工作日。邀请招标采购人采用书面推荐方式产生符合资格条件的潜在投标人的，还应当将所有被推荐供应商名单和推荐理由随中标结果同时公告。在公告中标结果的同时，采购人或者采购代理机构应当向中标人发出中标通知书；对未通过资格审查的投标人，应当告知其未通过的原因；采用综合评分法评审的，还应当告知未中标人本人的评审得分与排序。"⟩
    methods := [.literal, .systematic]
    conclusion := "两工作日内公告、期限一天、同时发书和个别告知；公告与通知书同日、未通过资格审查者告知原因、综合评分法逐个告知未中标人本人得分排序；与财办库〔2023〕243号第二项衔接：2023-12-08起发布的结果公告，最低评标价法须载价格扣除后的评审报价，综合评分法须载中标人评审总得分，施行前发布的只按本条"
    scopeNote := "无（公告各项内容与发布日为事实输入；发布日缺且公告未载评审报价/总得分时返回待核）" }
  (
    @RuleGauge.Deepen.Contract.tenderNotice69,
    @RuleGauge.Deepen.Contract.individualOK,
    @RuleGauge.Deepen.Contract.sameDay)

end RuleGauge.Sources.Deepen.Contract

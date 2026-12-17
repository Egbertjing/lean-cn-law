-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.Tender
import CnLaw.Semantics.Economic.GovernmentProcurement.Abandon.Ground

/-!
Second-layer deepening for Order 87 (财政部令第87号) rows that were `partial`.

Each section adds the parts of one article that the text fixes and that were not yet in
code: day and working-day counting, who must be notified or paid, who may be present,
ordering of steps, boundaries of the quantity words of art. 86, and links between
articles. Words that call for judgment ("合理""及时""重大""明显""影响""醒目") stay Bool
inputs; a missing fact gives `none`, never a guessed default.

Day coordinates are day ordinals. Working days are supplied as a calendar of flags.
-/
namespace RuleGauge.Deepen.Tender

open RuleGauge.Tender
open RuleGauge.Formal.Tender (both both_true_iff both_false_left both_false_right basedOn basedOn_iff
  salePriceOK)

/-! ## Shared: working-day counting (MOF87-085 with the "N个工作日" periods) -/

/-- MOF87-085 sentence 1 applied to working-day periods: the start day is not counted.
    `flags[i]` says whether day `start + 1 + i` is a working day. Returns the day of the
    `n`-th working day after `start`; `none` when the calendar runs out (never guessed). -/
@[legal_model] def addWorkdays (start n : Nat) (flags : List Bool) : Option Nat :=
  match n, flags with
  | 0, _ => some start
  | _ + 1, [] => none
  | k + 1, true :: rest => addWorkdays (start + 1) k rest
  | k + 1, false :: rest => addWorkdays (start + 1) (k + 1) rest

/-- `n` working days never end before `n` calendar days have passed. -/
theorem addWorkdays_ge (start n : Nat) (flags : List Bool) (d : Nat)
    (h : addWorkdays start n flags = some d) : start + n ≤ d := by
  induction flags generalizing start n with
  | nil =>
    cases n with
    | zero => simp [addWorkdays] at h; omega
    | succ k => simp [addWorkdays] at h
  | cons f rest ih =>
    cases n with
    | zero => simp [addWorkdays] at h; omega
    | succ k =>
      cases f with
      | true => have := ih (start + 1) k h; omega
      | false => have := ih (start + 1) (k + 1) h; omega

theorem allWorkdays (start n : Nat) :
    addWorkdays start n (List.replicate n true) = some (start + n) := by
  induction n generalizing start with
  | zero => simp [addWorkdays]
  | succ k ih =>
    simp only [List.replicate_succ, addWorkdays, ih]
    congr 1; omega

theorem calendarRunsOut (start k : Nat) : addWorkdays start (k + 1) [] = none := by
  simp [addWorkdays]

/-- A non-working day inside the period pushes the end one day later. -/
theorem restDayPushes (start : Nat) :
    addWorkdays start 1 [false, true] = some (start + 2) := by
  simp [addWorkdays]

/-! ## MOF87-002, MOF87-003, MOF87-088: scope, the two tender forms, effective date -/

/-- MOF87-002 with MOF87-088: exact content of `Tender.applies`. -/
theorem applies_iff (d g : Bool) (o : Object) (c : Channel) (date : Nat) :
    applies d g o c date = true ↔ d = true ∧ g = true ∧ (o = .goods ∨ o = .services) ∧
      (c = .publicCall ∨ c = .invitation) ∧ 20171001 ≤ date := by
  cases o <;> cases c <;> simp [applies, and_assoc]

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive TenderForm where
  | byNotice | byLetter
  deriving DecidableEq, Repr

/-- MOF87-003: public tender invites non-specific suppliers by notice; invitation tender
    invites drawn suppliers by letter. Any other channel is not an Order 87 tender. -/
@[legal_model] def tenderForm : Channel → Option TenderForm
  | .publicCall => some .byNotice
  | .invitation => some .byLetter
  | .other => none

/-- Every procedure inside Order 87 has exactly one of the two forms. -/
theorem formsExhaustive (d g : Bool) (o : Object) (c : Channel) (date : Nat)
    (h : applies d g o c date = true) : ∃ f, tenderForm c = some f := by
  rcases ((applies_iff d g o c date).mp h).2.2.2.1 with e | e <;> subst e <;> simp [tenderForm]

/-- MOF87-003 sentence 3 with art. 86: "3家以上" includes three; drawn suppliers come from
    the qualified list. -/
theorem invitationThreeOrMore (x : Draw) (h : invitation x = true) :
    3 ≤ x.drawn.length ∧ ∀ n ∈ x.drawn, n ∈ x.candidates := by
  simp only [invitation, Bool.and_eq_true, decide_eq_true_eq, fieldsComplete] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, sub⟩, _⟩, lo⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  exact ⟨lo, sub⟩

/-- Boundary: exactly three drawn from six in the finance department's library is enough;
    two drawn is not. -/
theorem threeDrawnBoundary :
    invitation ⟨.fiscalLibrary, [1,2,3,4,5,6], [1,2,3], true, true, true, true, 2, true, true⟩ = true ∧
    invitation ⟨.fiscalLibrary, [1,2,3,4,5,6], [1,2], true, true, true, true, 2, true, true⟩ = false := by
  decide

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Regime where
  | order18 | order87
  deriving DecidableEq, Repr

/-- MOF87-088: Order 87 from 2017-10-01 (YYYYMMDD); Order 18 repealed the same day. -/
@[legal_model] def regime (ymd : Nat) : Regime := if 20171001 ≤ ymd then .order87 else .order18

/-- The article names no transition rule for a procedure that straddles the date:
    same side gives that regime, straddling gives `none`. -/
@[legal_model] def regimeFor (started acted : Nat) : Option Regime :=
  if regime started = regime acted then some (regime acted) else none

theorem appliesOnlyUnder87 (d g : Bool) (o : Object) (c : Channel) (date : Nat)
    (h : applies d g o c date = true) : regime date = .order87 := by
  simp [regime, ((applies_iff d g o c date).mp h).2.2.2.2]

theorem regimeBoundary : regime 20170930 = .order18 ∧ regime 20171001 = .order87 := by decide

/-- 律师清单第86条引用的定理。注意：这只是本项目 `regimeFor`（跨施行日返回 `none`）的计算结果，
    不证明第88条有空档；第88条未写过渡安排是条文文义的观察。默认口径见 `regimeForD`。 -/
theorem straddleUndecided88 (s a : Nat) (hs : s < 20171001) (ha : 20171001 ≤ a) :
    regimeFor s a = none := by
  simp [regimeFor, regime, Nat.not_le.mpr hs, ha]

/-- 跨施行日程序的读法：`actDate` 按行为发生日，`startDate` 按程序启动日，`undecided` 保留原来的待定。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive StraddleReading where
  | actDate | startDate | undecided
  deriving DecidableEq, Repr

-- 建议口径（律师清单第86条，待律师确认）：跨2017-10-01的程序，每个行为按行为发生日适用的办法（第88条：18号令同日废止，此后的行为已无旧令可依；新法优于旧法，已完成的行为不溯及）；另一读法：`reading := .startDate` / `.undecided`
/-- 带默认口径的适用版本。 -/
@[legal_model] def regimeForD (started acted : Nat) (reading : StraddleReading := .actDate) : Option Regime :=
  match reading with
  | .actDate => some (regime acted)
  | .startDate => some (regime started)
  | .undecided => regimeFor started acted

/-! ## MOF87-004 with MOF87-043 and MOF87-086: the standard amount itself is "以上" -/

/-- Art. 43 speaks of projects "公开招标数额标准以上"; art. 86 counts the amount itself. -/
theorem dueAtStandard (s : Nat) :
    RuleGauge.Formal.Tender.publicTenderDue (some s) s = some true := by
  simp [RuleGauge.Formal.Tender.publicTenderDue]

theorem belowStandardNotDue (s a : Nat) (h : a < s) :
    RuleGauge.Formal.Tender.publicTenderDue (some s) a = some false := by
  simp [RuleGauge.Formal.Tender.publicTenderDue]; omega

/-! ## MOF87-007: catalogue first, principle only when the catalogue is silent -/

theorem classification_cases (c fb : Option Object) (r : Bool) (o : Object)
    (h : classification c fb r = some o) :
    c = some o ∨ (c = none ∧ r = true ∧ fb = some o) := by
  cases c with
  | some x => simp [classification] at h; exact .inl (by rw [h])
  | none => cases r <;> simp [classification] at h; exact .inr ⟨rfl, rfl, h⟩

/-- Reverse check: without a catalogue entry and without a reasoned choice nothing is
    classified. -/
theorem noCatalogueNoReason (fb : Option Object) : classification none fb false = none := rfl

/-- MOF87-007 with MOF87-002: an item the catalogue puts under works is outside Order 87,
    whatever the fallback reasoning would say. -/
theorem worksByCatalogueOutside (fb : Option Object) (r d g : Bool) (c : Channel) (date : Nat) :
    ((classification (some .works) fb r).map (fun o => applies d g o c date)) = some false := by
  simp [classification, noWorks]

/-! ## MOF87-008 sentence 2: agency and its branches -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Actor where
  | agency | branch | other
  deriving DecidableEq, Repr

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive AgencyRole where
  | bids | representsBidder
  /-- consulting a supplier; `clientBidsHere` = the client is a bidder in this project -/
  | consults (clientBidsHere : Bool)
  | otherRole
  deriving DecidableEq, Repr

@[legal_model] structure AgentAct where
  actor : Actor
  project : Nat
  role : AgencyRole
  deriving DecidableEq, Repr

/-- MOF87-008 sentence 2: in the project it is acting for, neither the agency nor any of its
    branches may bid, represent a bidder, or give bid consulting to a bidder of the project. -/
@[legal_model] def agencyConflict (agentProject : Nat) (a : AgentAct) : Bool :=
  (a.actor == .agency || a.actor == .branch) && a.project == agentProject &&
  match a.role with
  | .bids | .representsBidder => true
  | .consults c => c
  | .otherRole => false

theorem branchCountsAsAgency (p : Nat) (a : AgentAct) (h : a.actor = .agency) :
    agencyConflict p { a with actor := .branch } = agencyConflict p a := by
  simp [agencyConflict, h]

theorem otherProjectOutside8 (p : Nat) (a : AgentAct) (h : a.project ≠ p) :
    agencyConflict p a = false := by
  simp [agencyConflict, h]

theorem consultingNonBidderOutside (p : Nat) (x : Actor) :
    agencyConflict p ⟨x, p, .consults false⟩ = false := by
  simp [agencyConflict]

/-- Reverse check: a branch bidding in the project the head office is acting for. -/
theorem branchBidFails (p : Nat) : agencyConflict p ⟨.branch, p, .bids⟩ = true := by
  simp [agencyConflict]

/-- The old checklist `Tender.delegated` also fails on any conflicting act. -/
theorem conflictAgreesChecklist (p : Nat) (a : AgentAct) (m : Bool)
    (h : agencyConflict p a = true) :
    delegated m (a.role == .bids) (a.role == .representsBidder)
      (match a.role with | .consults c => c | _ => false) = false := by
  simp only [agencyConflict, Bool.and_eq_true] at h
  obtain ⟨_, r⟩ := h
  cases e : a.role <;> simp_all [delegated]

/-! ## MOF87-012 with MOF87-010, MOF87-063, MOF87-086 -/

/-- MOF87-012: a ceiling, if any, is set "根据价格测算情况" (so not before the estimate of
    art. 10) and within the budget ("内" includes the amount, art. 86); never a floor. -/
@[legal_model] def ceilingOK (budget : Nat) (estimatedAt setAt : Option Nat) (ceiling floor : Option Nat) : Bool :=
  priceLimits budget ceiling floor && (ceiling.isNone || basedOn estimatedAt setAt)

theorem ceilingAtBudgetOK (b e s : Nat) (h : e ≤ s) :
    ceilingOK b (some e) (some s) (some b) none = true := by
  simp [ceilingOK, priceLimits, basedOn, h]

/-- Reverse check: a ceiling fixed before the price estimate fails even within budget. -/
theorem ceilingBeforeEstimateFails (b c e s : Nat) (early : s < e) :
    ceilingOK b (some e) (some s) (some c) none = false := by
  simp [ceilingOK, basedOn, Nat.not_le.mpr early]

theorem ceilingWithoutEstimateFails (b c : Nat) (s : Option Nat) :
    ceilingOK b none s (some c) none = false := by
  simp [ceilingOK, basedOn]

theorem floorNeverOK (b f : Nat) (e s c : Option Nat) : ceilingOK b e s c (some f) = false := by
  simp [ceilingOK, priceLimits]

/-- Link with MOF87-063 item 4: a lawful ceiling binds bids strictly above it. -/
theorem ceilingBindsBids (b c p : Nat) (h : priceLimits b (some c) none = true) :
    invalid ⟨false, false, false, p, b, some c, false, false⟩ = true ↔ c < p := by
  simp [priceLimits] at h
  exact capStrict p b c h

/-! ## MOF87-013 with MOF87-016 and MOF87-024 -/

/-- Items 5 and 6 of the notice must match arts. 24 and 16: the stated notice period is
    5 working days and the stated file price does not exceed making plus mailing cost. -/
@[legal_model] def noticeTermsOK (statedPeriodWorkdays fileFee making mailing : Nat) : Bool :=
  statedPeriodWorkdays == 5 && salePriceOK making mailing fileFee

theorem noticeTerms_iff (p f m l : Nat) :
    noticeTermsOK p f m l = true ↔ p = 5 ∧ f ≤ m + l := by
  simp [noticeTermsOK, salePriceOK]

/-- Reverse check: a notice announcing 3 working days fails whatever the price. -/
theorem shortStatedPeriodFails (f m l : Nat) : noticeTermsOK 3 f m l = false := by
  simp [noticeTermsOK]

/-- MOF87-013 with MOF87-015: the prequalification notice repeats items 1-4, 6, 8 only. -/
theorem preNoticeSkipsSaleAndOpening (c : Option Nat) :
    preNotice [1,2,3,4,6,8] c c true true = true ∧
    publicNotice [1,2,3,4,6,8] c c true = false := by
  have h5 : hasFields (fieldsThrough 8) [1,2,3,4,6,8] = false := by decide
  constructor
  · simp [preNotice, hasFields]
  · simp [publicNotice, h5]

theorem preNotice_iff (f : List Nat) (c p : Option Nat) (a s : Bool) :
    preNotice f c p a s = true ↔ (∀ i ∈ [1,2,3,4,6,8], i ∈ f) ∧ c = p ∧ a = true ∧ s = true := by
  simp only [preNotice, Bool.and_eq_true, fieldsComplete, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-! ## MOF87-014: invitation tender draw -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Staff where
  | purchaser | agency | other
  deriving DecidableEq, Repr

/-- MOF87-014 para. 4: at least two of the *purchaser's* staff supervise the draw. -/
@[legal_model] def supervisorsOK (present : List Staff) : Bool :=
  decide (2 ≤ (present.filter (· == .purchaser)).length)

/-- MOF87-014 last sentence: all invitation letters go out at the same time. -/
@[legal_model] def lettersSimultaneous : List Nat → Bool
  | [] => false
  | d :: ds => ds.all (· == d)

theorem lettersSimultaneous_iff (d : Nat) (ds : List Nat) :
    lettersSimultaneous (d :: ds) = true ↔ ∀ x ∈ ds, x = d := by
  simp [lettersSimultaneous]

/-- Reverse check: one late letter fails. -/
theorem staggeredLettersFail (d e : Nat) (ds : List Nat) (h : e ≠ d) :
    lettersSimultaneous (d :: e :: ds) = false := by
  simp [lettersSimultaneous, h]

/-- Agency staff do not count towards the two supervisors. -/
theorem agencyStaffDontCount (xs : List Staff) :
    supervisorsOK (xs ++ [.agency, .agency]) = supervisorsOK xs := by
  simp [supervisorsOK, List.filter_append]

theorem onePurchaserFails : supervisorsOK [.purchaser, .agency, .agency] = false := by decide

/-- MOF87-014 para. 3 with art. 86: twice the number drawn is enough ("不得少于两倍"). -/
theorem poolTwice (s d : Nat) (b : Bool) :
    poolOK .writtenRecommendation s d b true = true ↔ 2 * d ≤ s := by
  simp [poolOK]

theorem libraryNeedsLevel (s d : Nat) (b : Bool) : poolOK .fiscalLibrary s d b false = false := by
  simp [poolOK]

/-- Link with MOF87-069: a written-recommendation pool obliges publication of all
    recommended suppliers and the reasons together with the result. -/
@[legal_model] def mustPublishRecommendations (p : Pool) : Bool := p == .writtenRecommendation

theorem onlyRecommendationPublishes (p : Pool) :
    mustPublishRecommendations p = true ↔ p = .writtenRecommendation := by
  cases p <;> simp [mustPublishRecommendations]

/-! ## MOF87-016: notice period from the first designated publication -/

@[legal_model] structure Publication where
  day : Nat
  designated : Bool
  deriving DecidableEq, Repr

@[legal_model] def designatedDays (ps : List Publication) : List Nat :=
  (ps.filter (·.designated)).map (·.day)

/-- MOF87-016 sentence 3: the period starts from the earliest publication in a medium
    designated by a provincial-or-higher finance department. -/
@[legal_model] def periodStart (ps : List Publication) : Option Nat := firstPublication (designatedDays ps)

/-- MOF87-016 sentences 1 and 3 with art. 85: last day of the 5-working-day period.
    `flags` start the day after the first designated publication. -/
@[legal_model] def noticeEnd (ps : List Publication) (flags : List Bool) : Option Nat :=
  (periodStart ps).bind (fun s => addWorkdays s 5 flags)

/-- A publication outside the designated media never moves the start, even if earlier. -/
theorem nonDesignatedIgnored (ps : List Publication) (p : Publication) (h : p.designated = false) :
    periodStart (p :: ps) = periodStart ps := by
  simp [periodStart, designatedDays, h]

theorem noticeEnd_ge (ps : List Publication) (fl : List Bool) (e : Nat)
    (h : noticeEnd ps fl = some e) : ∃ s, periodStart ps = some s ∧ s + 5 ≤ e := by
  unfold noticeEnd at h
  cases hs : periodStart ps with
  | none => simp [hs] at h
  | some s =>
    simp [hs] at h
    exact ⟨s, rfl, addWorkdays_ge s 5 fl e h⟩

/-- Agreement with `Tender.noticeDays` on the designated media. -/
theorem noticeDaysAgrees (ps : List Publication) (s : Nat) :
    noticeDays (designatedDays ps) s 5 = true ↔ periodStart ps = some s := by
  simp [noticeDays, periodStart]

theorem noDesignatedNoPeriod (ps : List Publication) (fl : List Bool)
    (h : ∀ p ∈ ps, p.designated = false) : noticeEnd ps fl = none := by
  have : designatedDays ps = [] := by
    simp [designatedDays, List.filter_eq_nil_iff]
    intro p hp; simp [h p hp]
  simp [noticeEnd, periodStart, this, firstPublication]

/-- All-working-days example: first designated publication on day 10 ends on day 15. -/
theorem noticeEndExample :
    noticeEnd [⟨8, false⟩, ⟨10, true⟩, ⟨12, true⟩] (List.replicate 5 true) = some 15 := by
  decide

/-- One published copy of a notice: whether the medium is designated by a provincial-or-higher
    finance department, and a code for its text (equal codes = same content). -/
@[legal_model] structure NoticeCopy where
  designated : Bool
  content : Nat
  deriving DecidableEq, Repr

/-- MOF87-016 sentence 2 "公告内容应当以省级以上财政部门指定媒体发布的公告为准": the content of
    the designated-media copies governs; other copies never do. No designated copy, or
    designated copies that differ from each other (the article does not say which one then
    prevails), give `none`. -/
@[legal_model] def governing16 (cs : List NoticeCopy) : Option Nat :=
  match (cs.filter (·.designated)).map (·.content) with
  | [] => none
  | c :: rest => if rest.all (· == c) then some c else none

/-- A copy outside the designated media never changes which content governs, whatever it says. -/
theorem nonDesignatedNeverGoverns (c : Nat) (cs : List NoticeCopy) :
    governing16 (⟨false, c⟩ :: cs) = governing16 cs := by
  simp [governing16]

/-- Whatever governs is the content of some designated copy. -/
theorem governing16_designated (cs : List NoticeCopy) (c : Nat) (h : governing16 cs = some c) :
    ∃ p ∈ cs, p.designated = true ∧ p.content = c := by
  unfold governing16 at h
  split at h
  · simp at h
  · rename_i c0 rest e
    have hc : c0 = c := by split at h <;> simp_all
    have : c0 ∈ (cs.filter (·.designated)).map (·.content) := by rw [e]; simp
    obtain ⟨p, hp, hpc⟩ := List.mem_map.mp this
    exact ⟨p, (List.mem_filter.mp hp).1, by simpa using (List.mem_filter.mp hp).2, hpc ▸ hc⟩

/-- Examples: a differing local-website copy (not designated) loses to the designated copy;
    two designated copies that differ leave the content undecided. -/
theorem governing16Examples :
    governing16 [⟨false, 1⟩, ⟨true, 2⟩, ⟨true, 2⟩] = some 2 ∧
    governing16 [⟨true, 1⟩, ⟨true, 2⟩] = none ∧ governing16 [⟨false, 1⟩] = none := by
  decide

/-! ## MOF87-017: scale conditions and manufacturer documents -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive ScaleKind where
  | registeredCapital | totalAssets | revenue | headcount | profit | tax | otherScale
  deriving DecidableEq, Repr

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Condition where
  | scale (k : ScaleKind)
  /-- manufacturer authorisation, undertaking, certificate, endorsement and the like -/
  | manufacturerDoc
  | otherCondition
  deriving DecidableEq, Repr

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Use where
  | qualification | scoring
  deriving DecidableEq, Repr

/-- MOF87-017: scale conditions are barred as qualification and as scoring factor;
    manufacturer documents are barred as qualification, except for imported goods.
    The article says nothing about manufacturer documents as scoring factors. -/
@[legal_model] def barred17 (imported : Bool) : Condition → Use → Bool
  | .scale _, _ => true
  | .manufacturerDoc, .qualification => !imported
  | .manufacturerDoc, .scoring => false
  | .otherCondition, _ => false

theorem scaleAlwaysBarred (i : Bool) (k : ScaleKind) (u : Use) : barred17 i (.scale k) u = true := by
  cases u <;> rfl

theorem importedManufacturerAllowed (u : Use) : barred17 true .manufacturerDoc u = false := by
  cases u <;> rfl

/-- 律师清单第84条引用的定理。注意：这只是本项目 `barred17` 表格（厂家授权作评分因素一格写了
    `false`）的计算结果，不证明原文有空档；第17条只写"作为资格要求"是条文文义，作评分因素是否构成
    差别待遇另按条例第20条认定。 -/
theorem manufacturerScoringNotReached (i : Bool) : barred17 i .manufacturerDoc .scoring = false := rfl

@[legal_model] def isScale : Condition → Bool
  | .scale _ => true
  | _ => false

/-- Agreement with the older checklist `Tender.biased`. -/
theorem barredAgreesBiased (i : Bool) (c : Condition) (u : Use) :
    barred17 i c u = biased (isScale c && u == .qualification) (isScale c && u == .scoring)
      (c == .manufacturerDoc && u == .qualification) i := by
  cases c <;> cases u <;> cases i <;> rfl

/-! ## MOF87-018: file supply period -/

/-- MOF87-018 sentence 1 with art. 85: the supply period, counted from the day after the
    notice is published, lasts at least 5 working days. -/
@[legal_model] def supplyPeriodOK (published lastSupplyDay : Nat) (flags : List Bool) : Option Bool :=
  (addWorkdays published 5 flags).map (fun d => decide (d ≤ lastSupplyDay))

/-- Reverse check: fewer than five calendar days can never be five working days. -/
theorem shortSupplyFails (p l : Nat) (fl : List Bool) (h : l < p + 5) :
    supplyPeriodOK p l fl ≠ some true := by
  unfold supplyPeriodOK
  cases e : addWorkdays p 5 fl with
  | none => simp
  | some d =>
    have := addWorkdays_ge p 5 fl d e
    simp; omega

theorem supplyAllWorkdays (p : Nat) : supplyPeriodOK p (p + 5) (List.replicate 5 true) = some true := by
  simp only [supplyPeriodOK, allWorkdays]
  simp

theorem supplyWeekendPushes (p : Nat) :
    supplyPeriodOK p (p + 5) [true, true, false, false, true, true, true] = some false ∧
    supplyPeriodOK p (p + 7) [true, true, false, false, true, true, true] = some true := by
  constructor <;> simp [supplyPeriodOK, addWorkdays] <;> omega

/-- MOF87-018 last sentence: with prequalification, the file goes to every supplier that
    passed. -/
@[legal_model] def servedAllPassed (passed served : List Nat) : Bool := hasFields passed served

theorem missedPassedFails (passed served : List Nat) (x : Nat) (hx : x ∈ passed) (hs : x ∉ served) :
    servedAllPassed passed served = false := by
  cases e : servedAllPassed passed served with
  | false => rfl
  | true => exact absurd ((fieldsComplete _ _).mp e x hx) hs

/-- Extension is open only below three obtainers (art. 86: "不足" excludes three). -/
theorem extensionOnlyBelowThree (d n : Nat) (a b c : Bool) (h : supply d n a true b c = true) :
    n < 3 ∧ b = true := by
  simp [supply] at h
  exact ⟨h.1.2.1, h.1.2.2⟩

/-! ## MOF87-019: consortium statement -/

/-- MOF87-019: refusal needs a "not accepted" statement in the notice, prequalification
    notice or invitation letter. A statement only in the tender file is not one of these. -/
@[legal_model] def mayRefuse19 (callDocument _tenderFile : Option Bool) : Bool := callDocument == some false

/-- 律师清单第88条引用的定理。注意：这只是本项目 `mayRefuse19`（不读招标文件）的计算结果；
    "只在招标文件写拒绝联合体无效"的依据是第19条文义只列招标公告、资格预审公告、投标邀请书。 -/
theorem fileOnlyRefusalNoEffect (f : Option Bool) : mayRefuse19 none f = false := rfl

theorem refusal_iff (c f : Option Bool) : mayRefuse19 c f = true ↔ c = some false := by
  simp [mayRefuse19]

theorem refusalAgrees (c f : Option Bool) : mayRefuse19 c f = mayRefuseConsortium c := rfl

/-! ## MOF87-020: substantive requirements in the file and conspicuously marked -/

/-- MOF87-020 last sentence: every requirement treated as substantive is stated in the file
    and marked (whether the mark is "醒目" is external). -/
@[legal_model] def substantiveMarked (substantive inFile marked : List Nat) : Bool :=
  hasFields substantive inFile && hasFields substantive marked

theorem substantiveMarked_iff (s f m : List Nat) :
    substantiveMarked s f m = true ↔ ∀ r ∈ s, r ∈ f ∧ r ∈ m := by
  simp [substantiveMarked, fieldsComplete]
  constructor
  · rintro ⟨a, b⟩ r hr; exact ⟨a r hr, b r hr⟩
  · intro h; exact ⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩

theorem unmarkedSubstantiveFails (s f m : List Nat) (r : Nat) (hr : r ∈ s) (hm : r ∉ m) :
    substantiveMarked s f m = false := by
  cases e : substantiveMarked s f m with
  | false => rfl
  | true => exact absurd (((substantiveMarked_iff s f m).mp e r hr).2) hm

/-! ## MOF87-021: prequalification file free of charge -/

theorem prequalAnyFeeFails (f : List Nat) (fee : Nat) (h : 0 < fee) : preFile f fee = false := by
  simp [preFile]; omega

/-- MOF87-021 with MOF87-024: the tender file may be sold at cost; the prequalification
    file may not be sold at all. -/
theorem prequalStricterThanFile (m l : Nat) (h : 0 < m + l) :
    salePriceOK m l (m + l) = true ∧ preFile (fieldsThrough 8) (m + l) = false := by
  refine ⟨by simp [salePriceOK], prequalAnyFeeFails _ _ h⟩

/-! ## MOF87-027: who must be notified, and the extended deadline -/

/-- MOF87-027: written notice goes to every supplier that obtained the file. -/
@[legal_model] def notifiedAll (obtained notified : List Nat) : Bool := hasFields obtained notified

/-- MOF87-027: the extended deadline when the written notice is late: not earlier than the
    old deadline and at least the lead time (15 days for bids, 3 for prequalification)
    after the notice. -/
@[legal_model] def extendedDeadline (k : Document) (close notice : Nat) : Nat := max close (notice + lead k)

theorem extendedDeadlineSuffices (k : Document) (close notice : Nat) :
    close ≤ extendedDeadline k close notice ∧ notice + lead k ≤ extendedDeadline k close notice := by
  simp [extendedDeadline]; omega

/-- On-time notice: no extension needed. -/
theorem onTimeKeepsDeadline (k : Document) (close notice : Nat) (h : notice + lead k ≤ close) :
    extendedDeadline k close notice = close := by
  simp [extendedDeadline]; omega

/-- The extended deadline is the least one that keeps the lead time. -/
theorem extendedDeadlineLeast (k : Document) (close notice d : Nat) (h1 : close ≤ d)
    (h2 : notice + lead k ≤ d) : extendedDeadline k close notice ≤ d := by
  simp [extendedDeadline]; omega

theorem omittedObtainerFails27 (o n : List Nat) (x : Nat) (hx : x ∈ o) (hn : x ∉ n) :
    notifiedAll o n = false := by
  cases e : notifiedAll o n with
  | false => rfl
  | true => exact absurd ((fieldsComplete _ _).mp e x hx) hn

/-! ## MOF87-029: termination -/

@[legal_model] structure Termination where
  /-- external: a major change cancelled the procurement task -/
  majorChangeCancelled : Bool
  noticeInOriginalMedia : Bool
  /-- suppliers that obtained the file or prequalification file, or were invited -/
  holders : List Nat
  notified : List Nat
  reportedWithReason : Bool
  terminatedOn : Nat
  /-- a tender-file fee was collected -/
  feeCollected : Bool
  /-- a bid bond was collected -/
  bondCollected : Bool
  /-- day the fees were refunded in full, if done -/
  feeRefundedOn : Option Nat
  /-- day the bond principal was refunded, if done -/
  bondRefundedOn : Option Nat
  /-- the bank interest on the bond was refunded (amount is external) -/
  interestRefunded : Bool
  deriving Repr

/-- One collected sum refunded on or before day `d`. -/
@[legal_model] def refundedBy (collected : Bool) (on : Option Nat) (d : Nat) : Bool :=
  !collected || (match on with | none => false | some r => decide (r ≤ d))

/-- MOF87-029 sentence 3 with art. 85: within 5 working days after termination, refund the
    fees collected and the bond collected "及其在银行产生的孳息" — the interest goes with the
    bond, so it is owed only when a bond was collected. `flags` start the day after termination.
    A collected sum never refunded, or a bond refunded without its interest, fails without
    needing the calendar; otherwise a short calendar gives `none`.
    修正（review3 r2 第2条）：此前一个 `collected` 同时代表文件费和保证金，只收文件费、按期退还
    也因"未退孳息"判不合格。 -/
@[legal_model] def refundOK29 (t : Termination) (flags : List Bool) : Option Bool :=
  if !t.feeCollected && !t.bondCollected then some true
  else if (t.feeCollected && t.feeRefundedOn.isNone) ||
      (t.bondCollected && (t.bondRefundedOn.isNone || !t.interestRefunded)) then some false
  else (addWorkdays t.terminatedOn 5 flags).map (fun d =>
    refundedBy t.feeCollected t.feeRefundedOn d && refundedBy t.bondCollected t.bondRefundedOn d)

/-- MOF87-029: only a cancelled task may be terminated; then notice in the original media,
    written notice to every holder, report to the finance department, refunds on time. -/
@[legal_model] def terminationOK (t : Termination) (flags : List Bool) : Option Bool :=
  both (some (t.majorChangeCancelled && t.noticeInOriginalMedia && hasFields t.holders t.notified &&
    t.reportedWithReason)) (refundOK29 t flags)

theorem unauthorisedTerminationFails (t : Termination) (fl : List Bool)
    (h : t.majorChangeCancelled = false) : terminationOK t fl = some false := by
  simp [terminationOK, h, both_false_left]

theorem omittedHolderFails (t : Termination) (fl : List Bool) (x : Nat) (hx : x ∈ t.holders)
    (hn : x ∉ t.notified) : terminationOK t fl = some false := by
  have : hasFields t.holders t.notified = false := by
    cases e : hasFields t.holders t.notified with
    | false => rfl
    | true => exact absurd ((fieldsComplete _ _).mp e x hx) hn
  simp [terminationOK, this, both_false_left]

/-- A collected bond refunded without its bank interest always fails. -/
theorem principalWithoutInterestFails (t : Termination) (fl : List Bool) (h : t.bondCollected = true)
    (hi : t.interestRefunded = false) : refundOK29 t fl = some false := by
  simp [refundOK29, h, hi]

/-- Interest only matters when a bond was collected: without a bond the interest flag never
    changes the answer. -/
theorem interestOnlyWithBond (t : Termination) (fl : List Bool) (b : Bool)
    (h : t.bondCollected = false) :
    refundOK29 { t with interestRefunded := b } fl = refundOK29 t fl := by
  simp [refundOK29, h]

/-- review3 r2 第2条反例（修前 `some false`）：只收了文件费、没收保证金，第2个工作日全额退还，
    没有孳息可退：合规。 -/
theorem feeOnlyNoInterestOK (s : Nat) :
    refundOK29 ⟨true, true, [], [], true, s, true, false, some (s + 2), none, false⟩
      (List.replicate 5 true) = some true := by
  have e : addWorkdays s 5 [true, true, true, true, true] = some (s + 5) := allWorkdays s 5
  simp [refundOK29, refundedBy, e]

theorem refundOnFifthWorkday (t : Termination) (hf : t.feeCollected = false)
    (h : t.bondCollected = true)
    (hr : t.bondRefundedOn = some (t.terminatedOn + 5)) (hi : t.interestRefunded = true) :
    refundOK29 t (List.replicate 5 true) = some true := by
  have e : addWorkdays t.terminatedOn 5 [true, true, true, true, true] = some (t.terminatedOn + 5) :=
    allWorkdays _ 5
  simp [refundOK29, refundedBy, hf, h, hr, hi, e]

theorem refundOnSixthWorkdayFails (t : Termination) (h : t.bondCollected = true)
    (hr : t.bondRefundedOn = some (t.terminatedOn + 6)) (hi : t.interestRefunded = true) :
    refundOK29 t (List.replicate 5 true) = some false := by
  have e : addWorkdays t.terminatedOn 5 [true, true, true, true, true] = some (t.terminatedOn + 5) :=
    allWorkdays _ 5
  cases hf : t.feeCollected <;> cases ho : t.feeRefundedOn <;>
    simp [refundOK29, refundedBy, hf, h, hr, hi, e, ho]

/-- A fee collected but refunded late fails even when the bond was refunded on time. -/
theorem lateFeeFails (s : Nat) :
    refundOK29 ⟨true, true, [], [], true, s, true, true, some (s + 6), some (s + 1), true⟩
      (List.replicate 5 true) = some false := by
  have e : addWorkdays s 5 [true, true, true, true, true] = some (s + 5) := allWorkdays s 5
  simp [refundOK29, refundedBy, e]

theorem nothingCollectedNothingOwed (t : Termination) (fl : List Bool)
    (hf : t.feeCollected = false) (hb : t.bondCollected = false) :
    refundOK29 t fl = some true := by
  simp [refundOK29, hf, hb]

/-! ## MOF87-031 para. 3: the core product decides brand identity -/

/-- Brand that a bid offers for product `k`; offers are (product, brand) pairs. -/
@[legal_model] def brandOf (k : Nat) (offer : List (Nat × Nat)) : Option Nat :=
  (offer.find? (·.1 == k)).map (·.2)

/-- MOF87-031 para. 3: for a multi-product project the same-brand rules apply through the
    core product named in the file. No named core product, or a bid not offering it:
    `none` (the rules cannot be applied mechanically). -/
@[legal_model] def sameBrand31 (core : Option Nat) (a b : List (Nat × Nat)) : Option Bool :=
  match core with
  | none => none
  | some k =>
    match brandOf k a, brandOf k b with
    | some x, some y => some (x == y)
    | _, _ => none

theorem noCoreUndetermined (a b : List (Nat × Nat)) : sameBrand31 none a b = none := rfl

/-- Brands of non-core products never matter. -/
theorem nonCoreIgnored (k j z : Nat) (a b : List (Nat × Nat)) (h : j ≠ k) :
    sameBrand31 (some k) ((j, z) :: a) b = sameBrand31 (some k) a b := by
  have hb : (j == k) = false := by simp [h]
  simp [sameBrand31, brandOf, List.find?, hb]

theorem sameCoreBrand (k x : Nat) (a b : List (Nat × Nat)) :
    sameBrand31 (some k) ((k, x) :: a) ((k, x) :: b) = some true := by
  simp [sameBrand31, brandOf, List.find?]

/-! ## MOF87-033: no opening before the opening -/

/-- MOF87-033 sentence 3: opening a bid before the opening time breaches. -/
@[legal_model] def prematureOpening (openedAt : Option Nat) (openingTime : Nat) : Bool :=
  match openedAt with
  | some t => decide (t < openingTime)
  | none => false

/-- With MOF87-039: the opening coincides with the deadline, so unsealing at the deadline
    is never premature and any earlier unsealing is. -/
theorem openingAtDeadline (close t : Nat) :
    prematureOpening (some t) close = true ↔ t < close := by
  simp [prematureOpening]

theorem unopenedNeverPremature (c : Nat) : prematureOpening none c = false := rfl

/-! ## MOF87-034: supplements and withdrawals before the deadline -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive BidChange where
  /-- a supplement or modification; `formOK` = signed, stamped and sealed as the file
      requires, with written notice -/
  | supplement (part : Nat) (formOK : Bool)
  /-- withdrawal; `written` = written notice given -/
  | withdraw (written : Bool)
  deriving DecidableEq, Repr

/-- MOF87-034: only changes made before the deadline count. A conforming supplement becomes
    part of the bid; a written withdrawal removes the bid (`none`). Changes at or after the
    deadline, or not in the required form, have no effect. -/
@[legal_model] def applyChanges (deadline : Nat) : Option (List Nat) → List (Nat × BidChange) → Option (List Nat)
  | acc, [] => acc
  | acc, (t, c) :: rest =>
    if t < deadline then
      match c with
      | .withdraw true => applyChanges deadline none rest
      | .supplement p true => applyChanges deadline (acc.map (· ++ [p])) rest
      | _ => applyChanges deadline acc rest
    else applyChanges deadline acc rest

theorem withdrawnStaysWithdrawn (d : Nat) (cs : List (Nat × BidChange)) :
    applyChanges d none cs = none := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    obtain ⟨t, c⟩ := c
    simp only [applyChanges]
    split
    · split <;> simp [ih]
    · exact ih

/-- Changes at or after the deadline leave the bid as it was. -/
theorem lateChangesIgnored (d : Nat) (acc : Option (List Nat)) (cs : List (Nat × BidChange))
    (h : ∀ c ∈ cs, d ≤ c.1) : applyChanges d acc cs = acc := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c rest ih =>
    obtain ⟨t, c⟩ := c
    have ht : ¬ t < d := Nat.not_lt.mpr (h (t, c) (by simp))
    simp only [applyChanges, ht, ite_false]
    exact ih acc (fun x hx => h x (by simp [hx]))

/-- A written withdrawal before the deadline removes the bid, whatever else follows. -/
theorem earlyWithdrawalRemoves (d t : Nat) (acc : Option (List Nat)) (pre post : List (Nat × BidChange))
    (ht : t < d) : applyChanges d acc (pre ++ (t, .withdraw true) :: post) = none := by
  induction pre generalizing acc with
  | nil => simp [applyChanges, ht, withdrawnStaysWithdrawn]
  | cons c rest ih =>
    obtain ⟨s, c⟩ := c
    simp only [List.cons_append, applyChanges]
    split
    · split <;> exact ih _
    · exact ih _

/-- Reverse check: an unsealed supplement before the deadline is not part of the bid. -/
theorem nonconformingSupplementIgnored (d t p : Nat) (acc : Option (List Nat)) (ht : t < d) :
    applyChanges d acc [(t, .supplement p false)] = acc := by
  simp [applyChanges, ht]

theorem supplementJoins (d t p : Nat) (bid : List Nat) (ht : t < d) :
    applyChanges d (some bid) [(t, .supplement p true)] = some (bid ++ [p]) := by
  simp [applyChanges, ht]

/-- Link with MOF87-023 and MOF87-038: a withdrawal before the deadline day never lets the
    bond be kept. -/
theorem earlyWithdrawalRefunded (d t dur : Nat) (hs : List Bool) (o : Option Bool) (ht : t < d) :
    mayRetain d t dur hs o = some false := noEarlyRetention d t dur hs o ht

/-! ## MOF87-036: who decides, per supplier -/

@[legal_model] structure Found36 where
  supplier : Nat
  foundAt : Nat
  deriving DecidableEq, Repr

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Route36 where
  | panelInvalidatesAndReports | outsideArt36
  deriving DecidableEq, Repr

/-- MOF87-036 sentence 2, per supplier: found during evaluation → the panel finds the bid
    invalid and reports in writing; found otherwise → not decided by this article. -/
@[legal_model] def route36 (evalStart evalEnd : Nat) (f : Found36) : Route36 :=
  if evalStart ≤ f.foundAt ∧ f.foundAt ≤ evalEnd then .panelInvalidatesAndReports else .outsideArt36

@[legal_model] def panelMustInvalidate (evalStart evalEnd : Nat) (fs : List Found36) : List Nat :=
  (fs.filter (fun f => route36 evalStart evalEnd f == .panelInvalidatesAndReports)).map (·.supplier)

theorem panelMustInvalidate_iff (s e : Nat) (fs : List Found36) (n : Nat) :
    n ∈ panelMustInvalidate s e fs ↔ ∃ f ∈ fs, s ≤ f.foundAt ∧ f.foundAt ≤ e ∧ f.supplier = n := by
  simp only [panelMustInvalidate, List.mem_map, List.mem_filter, route36]
  constructor
  · rintro ⟨f, ⟨hf, hr⟩, rfl⟩
    by_cases w : s ≤ f.foundAt ∧ f.foundAt ≤ e
    · exact ⟨f, hf, w.1, w.2, rfl⟩
    · simp [w] at hr
  · rintro ⟨f, hf, a, b, rfl⟩
    exact ⟨f, ⟨hf, by simp [a, b]⟩, rfl⟩

/-- Two suppliers of one case can fall on different sides of the evaluation window. -/
theorem perSupplierRoutes :
    panelMustInvalidate 10 20 [⟨1, 15⟩, ⟨2, 25⟩] = [1] := by decide

/-! ## MOF87-038: overdue-refund fee -/

/-- MOF87-038 sentence 3: fee = principal × (base rate × 1.2) × overdue days / days-in-year.
    Base rate in basis points; the day-count base is not stated in the article and is an
    input. Returned as an exact fraction (numerator, denominator). -/
@[legal_model] def usageFee (principal baseBp overdueDays daysInYear : Nat) : Nat × Nat :=
  (principal * baseBp * overdueDays * 120, 10000 * 100 * daysInYear)

theorem feeIsBasePlusTwenty (p b d y : Nat) :
    5 * (usageFee p b d y).1 = 6 * (p * b * d * 100) := by
  simp only [usageFee]
  generalize p * b * d = a
  omega

theorem noOverdueNoFee (p b y : Nat) : (usageFee p b 0 y).1 = 0 := by simp [usageFee]

theorem feeMonotone (p b y d d' : Nat) (h : d ≤ d') :
    (usageFee p b d y).1 ≤ (usageFee p b d' y).1 := by
  simp only [usageFee]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

/-- Link with `Tender.owesUsageFee`: the bidder's own cause removes the fee entirely. -/
theorem bidderCauseNoFee (e : BondEvents) (r : Refund) (a : Nat) (x : Bool)
    (h : owesUsageFee e r a true = some x) : x = false := by
  unfold owesUsageFee at h
  cases hd : returnDeadline e r with
  | none => simp [hd] at h
  | some due =>
    simp only [hd, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · simp at h
    · simp at h; exact h

/-! ## MOF87-039: full recording -/

@[legal_model] def coveredAt (segs : List (Nat × Nat)) (t : Nat) : Bool := segs.any (fun p => decide (p.1 ≤ t ∧ t ≤ p.2))

/-- MOF87-039 sentence 3: recordings cover every instant from the start of the opening to
    the end of the evaluation. Segments are inclusive intervals. -/
@[legal_model] def recordingCovers (start finish : Nat) (segs : List (Nat × Nat)) : Bool :=
  (List.range' start (finish + 1 - start)).all (coveredAt segs)

theorem recordingCovers_iff (s e : Nat) (segs : List (Nat × Nat)) :
    recordingCovers s e segs = true ↔ ∀ t, s ≤ t → t ≤ e → coveredAt segs t = true := by
  simp only [recordingCovers, List.all_eq_true, List.mem_range'_1]
  constructor
  · intro h t a b; exact h t ⟨a, by omega⟩
  · intro h t ⟨a, b⟩; exact h t a (by omega)

/-- Reverse check: one unrecorded instant inside the span fails. -/
theorem recordingGapFails (s e t : Nat) (segs : List (Nat × Nat)) (a : s ≤ t) (b : t ≤ e)
    (gap : ∀ p ∈ segs, t < p.1 ∨ p.2 < t) : recordingCovers s e segs = false := by
  cases h : recordingCovers s e segs with
  | false => rfl
  | true =>
    have := (recordingCovers_iff s e segs).mp h t a b
    simp only [coveredAt, List.any_eq_true, decide_eq_true_eq] at this
    obtain ⟨p, hp, l, r⟩ := this
    rcases gap p hp with g | g <;> omega

theorem oneSegmentCovers (s e a b : Nat) (ha : a ≤ s) (hb : e ≤ b) :
    recordingCovers s e [(a, b)] = true := by
  rw [recordingCovers_iff]
  intro t h1 h2
  simp [coveredAt]; omega

theorem adjacentSegmentsCover :
    recordingCovers 0 9 [(0, 4), (5, 9)] = true ∧ recordingCovers 0 9 [(0, 4), (6, 9)] = false := by
  decide

/-! ## MOF87-040 and MOF87-041: opening -/

/-- MOF87-040 sentence 2: no panel member attends the opening. -/
@[legal_model] def noPanelAtOpening (attendees panel : List Nat) : Bool := attendees.all (fun a => !panel.contains a)

theorem noPanelAtOpening_iff (a p : List Nat) :
    noPanelAtOpening a p = true ↔ ∀ x ∈ a, x ∉ p := by
  simp [noPanelAtOpening]

theorem panelistAtOpeningFails (a p : List Nat) (x : Nat) (ha : x ∈ a) (hp : x ∈ p) :
    noPanelAtOpening a p = false := by
  cases e : noPanelAtOpening a p with
  | false => rfl
  | true => exact absurd hp ((noPanelAtOpening_iff a p).mp e x ha)

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Host where
  | purchaser | agency | otherHost
  deriving DecidableEq, Repr

/-- MOF87-040 sentence 1: the purchaser or the agency hosts. -/
@[legal_model] def hostOK : Host → Bool
  | .purchaser | .agency => true
  | .otherHost => false

/-- Item codes announced at the opening: 0 = bidder name, 1 = bid price, others from the file. -/
@[legal_model] structure OpeningSteps where
  bidders : Nat
  sealsCheckedAt : Option Nat
  unsealedAt : Nat
  announced : List Nat
  deriving Repr

/-- MOF87-041: at least three bidders ("不足3家" excludes three, art. 86); seals checked by
    bidders or their representatives before staff unseal; names, prices and the items the
    file requires are announced. -/
@[legal_model] def openingSteps (fileItems : List Nat) (o : OpeningSteps) : Bool :=
  decide (3 ≤ o.bidders) && basedOn o.sealsCheckedAt (some o.unsealedAt) &&
    hasFields ([0, 1] ++ fileItems) o.announced

theorem twoBiddersNoOpening (f : List Nat) (o : OpeningSteps) (h : o.bidders < 3) :
    openingSteps f o = false := by
  simp [openingSteps]; omega

theorem unsealBeforeCheckFails (f : List Nat) (o : OpeningSteps) (c : Nat)
    (hc : o.sealsCheckedAt = some c) (h : o.unsealedAt < c) : openingSteps f o = false := by
  simp [openingSteps, basedOn, hc]; omega

theorem priceUnannouncedFails (f : List Nat) (o : OpeningSteps) (h : 1 ∉ o.announced) :
    openingSteps f o = false := by
  cases e : openingSteps f o with
  | false => rfl
  | true =>
    simp only [openingSteps, Bool.and_eq_true, fieldsComplete] at e
    exact absurd (e.2 1 (by simp)) h

theorem threeBiddersOpen :
    openingSteps [7] ⟨3, some 5, 5, [0, 1, 7]⟩ = true := by decide

/-! ## MOF87-044 with MOF87-043 -/

/-- MOF87-044 with GPL-036(1): evaluation only with at least three qualified bidders.
    Public tender: art. 44 "合格投标人不足3家的，不得评标". Invitation tender: art. 44 is silent,
    but GPL-036 "在招标采购中……符合专业条件的供应商……不足三家的，应予废标" covers every tender, so
    a shortfall stops it too (as `Abandon.fires … .fewQualified .opening` already does). Who
    conducts the post-opening review in an invitation tender is not written (律师清单第85条
    残留问题) and is not computed here.
    修正（review3 r2 第4条）：此前邀请招标一律返回 `none`（待定），与法第36条（一）和
    `Abandon` 的结论（停止）矛盾。 -/
@[legal_model] def evaluate44 (_publicTender : Bool) (qualifiedCount : Nat) : Option Bool :=
  some (decide (3 ≤ qualifiedCount))

theorem threeQualifiedEvaluate : evaluate44 true 3 = some true ∧ evaluate44 true 2 = some false := by
  decide

/-- 律师清单第85条（旧名 `invitationNotReached44`，原为"邀请招标返回待定"的 `rfl`）：邀请招标
    合格投标人不足3家同样不得评标（法第36条（一））。修前 `evaluate44 false 2 = none`。 -/
theorem invitationShortfallStops44 (q : Nat) (h : q < 3) : evaluate44 false q = some false := by
  simp [evaluate44]; omega

/-- Public and invitation tenders face the same gate. -/
theorem evaluate44FormIrrelevant (p : Bool) (q : Nat) : evaluate44 p q = evaluate44 true q := rfl

/-- Agreement with `Abandon` (GPL 36 / MOF87 43-44 model): the evaluation gate refuses exactly
    when `Abandon` records a qualification shortfall after opening, for either tender form. -/
theorem evaluate44AgreesAbandon (p : Bool) (x : Abandon.Facts) :
    evaluate44 p x.qualifiedCount = some false ↔
      Abandon.fires x .fewQualified .opening = true := by
  simp [evaluate44, Abandon.fires]

/-- 原第85条开关。法第36条（一）已回答邀请招标合格不足3家怎么办，`undecided` 不再是成立的读法；
    开关保留只为不破坏调用，两种取值结果相同。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive InvitationReading where
  | gpl36 | undecided
  deriving DecidableEq, Repr

/-- 第44条评标闸门的旧入口，等于 `evaluate44`（开关已无作用，见 `InvitationReading`）。 -/
@[legal_model] def evaluate44D (publicTender : Bool) (qualifiedCount : Nat)
    (_reading : InvitationReading := .gpl36) : Option Bool :=
  evaluate44 publicTender qualifiedCount

/-- Link with MOF87-043: a qualification shortfall never proceeds to evaluation. -/
theorem shortfallNeverProceeds (n q c : Nat) (h : q < 3) (a cn f s : Bool) :
    evaluate44 true q = some false ∧ routeShortage n q c a cn f s ≠ .proceed := by
  refine ⟨by simp [evaluate44]; omega, ?_⟩
  have : shortfall n q c = true := by simp [shortfall]; omega
  simp only [routeShortage, this, Bool.not_true, Bool.false_eq_true, ite_false]
  split <;> (try split) <;> (try split) <;> (try split) <;> simp

theorem evaluate44AgreesChecklist (q : Nat) :
    evaluate44 true q = some (qualifyAfterOpening true true q) := by
  simp [evaluate44, qualifyAfterOpening]

/-! ## MOF87-045 item 9 with MOF87-062: who is paid -/

/-- Experts that lose fee and travel under art. 62 (items 1-5). -/
@[legal_model] def barredExperts (conduct : List (Nat × List Conduct)) : List Nat :=
  (conduct.filter (fun c => noHonorariumOrTravel c.2)).map (·.1)

/-- MOF87-045 item 9 with MOF87-062: pay goes only to experts, and not to experts barred by
    art. 62 para. 2. -/
@[legal_model] def payeesOK (payees experts : List Nat) (conduct : List (Nat × List Conduct)) : Bool :=
  payees.all (fun p => experts.contains p && !(barredExperts conduct).contains p)

theorem nonExpertPaidFails (ps es : List Nat) (cs : List (Nat × List Conduct)) (x : Nat)
    (hp : x ∈ ps) (he : x ∉ es) : payeesOK ps es cs = false := by
  cases e : payeesOK ps es cs with
  | false => rfl
  | true =>
    simp only [payeesOK, List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at e
    exact absurd (by simpa using (e x hp).1) he

theorem barredExpertPaidFails (ps es : List Nat) (cs : List (Nat × List Conduct)) (x : Nat)
    (acts : List Conduct) (hp : x ∈ ps) (hc : (x, acts) ∈ cs) (hb : noHonorariumOrTravel acts = true) :
    payeesOK ps es cs = false := by
  have hx : x ∈ barredExperts cs := by
    simp only [barredExperts, List.mem_map, List.mem_filter]
    exact ⟨(x, acts), ⟨hc, hb⟩, rfl⟩
  cases e : payeesOK ps es cs with
  | false => rfl
  | true =>
    simp only [payeesOK, List.all_eq_true, Bool.and_eq_true] at e
    have := (e x hp).2
    simp [hx] at this

/-- Copying records (art. 62 item 6) alone does not stop pay under art. 62. -/
theorem copyingStillPaid (x : Nat) : payeesOK [x] [x] [(x, [.copyRecords])] = true := by
  simp [payeesOK, barredExperts, noHonorariumOrTravel, voidsOpinion]

/-! ## MOF87-047: panel list secrecy -/

/-- MOF87-047 last sentence: disclosure of the member list before the result announcement. -/
@[legal_model] def listLeak (disclosedAt : Option Nat) (resultAnnounced : Nat) : Bool :=
  match disclosedAt with
  | some t => decide (t < resultAnnounced)
  | none => false

/-- With MOF87-069: the result announcement itself lists the experts; that is no leak. -/
theorem resultListingNoLeak (a : Nat) : listLeak (some a) a = false := by simp [listLeak]

theorem earlyListLeaks (t a : Nat) (h : t < a) : listLeak (some t) a = true := by simp [listLeak, h]

/-! ## MOF87-048: expert library level -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive LibraryLevel where
  | central | provincial | city | county
  deriving DecidableEq, Repr

/-- MOF87-048 sentence 1 with art. 86: a library of a provincial or higher finance department. -/
@[legal_model] def libraryOK : LibraryLevel → Bool
  | .central | .provincial => true
  | .city | .county => false

@[legal_model] def drawnFromLibrary (l : LibraryLevel) (random : Bool) : Bool := libraryOK l && random

theorem cityLibraryFails (r : Bool) : drawnFromLibrary .city r = false := rfl

theorem provincialRandomOK : drawnFromLibrary .provincial true = true := rfl

/-- Link with MOF87-047: an expert from the own unit without the art. 48 exception is not a
    valid panel member even if drawn at random. -/
theorem ownUnitDrawnFails (r : Risk) (m : Member) (e : m.expert = true) (l : m.localUnit = true)
    (s : m.selection = none) : memberOK r m = false := by
  simp [memberOK, e, l, s]

/-! ## MOF87-049: whose opinions survive -/

/-- MOF87-049: after replacement the replaced members' opinions are void; after rebuilding
    all opinions of the original panel are void. -/
@[legal_model] def survivingOpinions (a : PanelAction) (members replaced : List Nat) : List Nat :=
  match a with
  | .continueEvaluation => members
  | .replaceAndRecord => members.filter (fun m => !replaced.contains m)
  | .stopSealAndRebuild => []

theorem replacedNeverSurvives (a : PanelAction) (ms rs : List Nat) (x : Nat) (hx : x ∈ rs)
    (ha : a ≠ .continueEvaluation) : x ∉ survivingOpinions a ms rs := by
  cases a with
  | continueEvaluation => exact absurd rfl ha
  | replaceAndRecord => simp [survivingOpinions, hx]
  | stopSealAndRebuild => simp [survivingOpinions]

theorem keptMemberSurvives (ms rs : List Nat) (x : Nat) (hm : x ∈ ms) (hr : x ∉ rs) :
    x ∈ survivingOpinions .replaceAndRecord ms rs := by
  simp [survivingOpinions, hm, hr]

theorem rebuildVoidsAll (ms rs : List Nat) : survivingOpinions (interruption true false) ms rs = [] := rfl

/-- Agreement with `Tender.retainOldOpinion`. -/
theorem survivingAgrees (a : PanelAction) (ms rs : List Nat) (x : Nat) (hm : x ∈ ms) :
    x ∈ survivingOpinions a ms rs ↔ retainOldOpinion a (rs.contains x) = true := by
  cases a <;> simp [survivingOpinions, retainOldOpinion, hm]

/-! ## MOF87-051 with MOF87-062 item 2 -/

/-- MOF87-051: where a ground exists the panel asks *in writing*; the answer is written,
    stamped or signed by the legal or authorised representative, within the bid and without
    changing its substance (the last two are external findings). -/
@[legal_model] def clarification51 (ground writtenRequest : Bool) (written stamped representative inScope unchanged : Bool) :
    Bool :=
  !ground || (writtenRequest && responseOK written stamped representative inScope unchanged)

theorem oralRequestFails (w s r i u : Bool) : clarification51 true false w s r i u = false := by
  simp [clarification51]

theorem unsignedAnswerFails (i u : Bool) : clarification51 true true true false false i u = false := by
  simp [clarification51, responseOK]

/-- Link with MOF87-062 item 2: a panel that accepts an answer outside art. 51 commits a
    conduct that voids its opinion and fee. -/
theorem outOfScopeAcceptanceVoids :
    voidsOpinion .inconsistentOutside51 = true ∧ noHonorariumOrTravel [.inconsistentOutside51] = true := by
  decide

/-! ## MOF87-054: lowest-price candidates -/

@[legal_model] structure PricedBid where
  id : Nat
  conforming : Bool
  price : Nat
  deriving DecidableEq, Repr

/-- MOF87-054 sentence 1: candidates meet every substantive requirement and have the lowest
    price among such bids (price after arithmetic correction and policy deduction only). -/
@[legal_model] def lowestCandidates (bs : List PricedBid) : List Nat :=
  let ok := bs.filter (·.conforming)
  (ok.filter (fun b => ok.all (fun c => decide (b.price ≤ c.price)))).map (·.id)

theorem lowestCandidates_iff (bs : List PricedBid) (b : PricedBid) (hb : b ∈ bs)
    (uniq : ∀ c ∈ bs, c.id = b.id → c = b) :
    b.id ∈ lowestCandidates bs ↔ b.conforming = true ∧
      ∀ c ∈ bs, c.conforming = true → b.price ≤ c.price := by
  simp only [lowestCandidates, List.mem_map, List.mem_filter, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨c, ⟨⟨hc, cc⟩, all⟩, e⟩
    have := uniq c hc e
    subst this
    exact ⟨cc, fun d hd dc => all d ⟨hd, dc⟩⟩
  · rintro ⟨cc, all⟩
    exact ⟨b, ⟨⟨hb, cc⟩, fun d ⟨hd, dc⟩ => all d hd dc⟩, rfl⟩

/-- Reverse check: a cheaper bid that fails conformity is never a candidate. -/
theorem nonconformingNeverCandidate (bs : List PricedBid) (b : PricedBid)
    (uniq : ∀ c ∈ bs, c.id = b.id → c = b) (h : b.conforming = false) :
    b.id ∉ lowestCandidates bs := by
  simp only [lowestCandidates, List.mem_map, List.mem_filter]
  rintro ⟨c, ⟨⟨hc, cc⟩, _⟩, e⟩
  have := uniq c hc e
  subst this
  simp [h] at cc

/-! ## MOF87-055: weights and interval scores -/

@[legal_auxiliary "列表、计数或整数比较的推导，命题本身不作个案判断。"]
theorem mem_le_sum (l : List Nat) (x : Nat) (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rcases List.mem_cons.mp h with e | e
    · subst e; simp
    · have := ih e; simp; omega

/-- MOF87-055: the weights A1..An add up to 1 (scaled to `scale`). -/
@[legal_model] def weightsSumToOne (scale : Nat) (ws : List Nat) : Bool := ws.sum == scale

/-- MOF87-055 sentence 6: where a requirement is given in ranges, each range has its own,
    different score. -/
@[legal_model] def intervalScoresDistinct (ranges : Nat) (scores : List Nat) : Bool :=
  scores.length == ranges && decide scores.Nodup

theorem weightBounded (s : Nat) (ws : List Nat) (h : weightsSumToOne s ws = true) (w : Nat)
    (hw : w ∈ ws) : w ≤ s := by
  simp [weightsSumToOne] at h
  subst h
  exact mem_le_sum ws w hw

theorem missingWeightFails : weightsSumToOne 100 [30, 60] = false ∧ weightsSumToOne 100 [30, 70] = true := by
  decide

theorem sharedScoreFails (r a : Nat) (pre mid post : List Nat) :
    intervalScoresDistinct r (pre ++ a :: mid ++ a :: post) = false := by
  simp [intervalScoresDistinct, List.nodup_append, List.nodup_cons]

/-- Link with `Tender.weightOK`: in a goods tender with weights summing to 100, the price
    weight leaves at most 70 for all other factors. -/
theorem otherFactorsCapped (wp : Nat) (others : List Nat) (h1 : weightOK true false wp = true)
    (h2 : weightsSumToOne 100 (wp :: others) = true) : others.sum ≤ 70 := by
  simp [weightOK] at h1
  simp [weightsSumToOne] at h2
  omega

/-! ## MOF87-056: rank follows price -/

@[legal_auxiliary "列表、计数或整数比较的推导，命题本身不作个案判断。"]
theorem filter_length_mono {α : Type} (p q : α → Bool) (h : ∀ a, p a = true → q a = true)
    (l : List α) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp
    all_goals first | omega | (have := h a hp; simp_all)

/-- MOF87-056: a lower price never ranks behind a higher one. -/
theorem lowerPriceRanksAhead (basis : PriceBasis) (d : Nat) (ys : List Bid) (x y : Bid)
    (h : amount basis d x ≤ amount basis d y) : lowRank basis d ys x ≤ lowRank basis d ys y := by
  unfold lowRank
  have := filter_length_mono (fun z => decide (amount basis d z < amount basis d x))
    (fun z => decide (amount basis d z < amount basis d y)) (by
      intro z hz; simp at hz ⊢; omega) ys
  omega

/-- The cheapest bid (on the chosen basis) is ranked first. -/
theorem cheapestFirst (basis : PriceBasis) (d : Nat) (ys : List Bid) (x : Bid)
    (h : ∀ y ∈ ys, amount basis d x ≤ amount basis d y) : lowRank basis d ys x = 1 := by
  unfold lowRank
  have : ys.filter (fun y => decide (amount basis d y < amount basis d x)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro y hy; have := h y hy; simp; omega
  simp [this]

/-! ## MOF87-058: report lists match the record -/

@[legal_model] structure Report58 where
  bidders : List Nat
  panel : List Nat
  invalid : List (Nat × Nat)
  replacements : List Nat
  deriving Repr

/-- MOF87-058 items 2, 4, 6: the report names exactly the bidders and the panel, every
    invalid bid with a reason, and every member replacement (art. 49). -/
@[legal_model] def report58OK (bidders panel invalidated replaced : List Nat) (r : Report58) : Bool :=
  hasFields bidders r.bidders && hasFields r.bidders bidders &&
  hasFields panel r.panel && hasFields r.panel panel &&
  hasFields invalidated (r.invalid.map (·.1)) && hasFields replaced r.replacements

theorem omittedInvalidFails (b p i rp : List Nat) (r : Report58) (x : Nat) (hx : x ∈ i)
    (hr : ∀ e ∈ r.invalid, e.1 ≠ x) : report58OK b p i rp r = false := by
  cases e : report58OK b p i rp r with
  | false => rfl
  | true =>
    simp only [report58OK, Bool.and_eq_true, fieldsComplete] at e
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (e.1.2 x hx)
    exact absurd rfl (hr y hy)

theorem omittedReplacementFails (b p i rp : List Nat) (r : Report58) (x : Nat) (hx : x ∈ rp)
    (hr : x ∉ r.replacements) : report58OK b p i rp r = false := by
  cases e : report58OK b p i rp r with
  | false => rfl
  | true =>
    simp only [report58OK, Bool.and_eq_true, fieldsComplete] at e
    exact absurd (e.2 x hx) hr

/-! ## MOF87-059 item 4 for several lines -/

@[legal_model] def lineSum (lines : List (Nat × Nat)) : Nat := (lines.map (fun l => l.1 * l.2)).sum

/-- MOF87-059 item 4 for a quote of several lines (quantity, unit price): the total follows
    the unit prices. A different rule in the file prevails (`none`, rule not modelled). -/
@[legal_model] def multiLineTotal (fileRule : Bool) (_statedTotal : Nat) (lines : List (Nat × Nat)) : Option Nat :=
  if fileRule || lines.isEmpty then none else some (lineSum lines)

theorem statedTotalIgnored (a b : Nat) (ls : List (Nat × Nat)) :
    multiLineTotal false a ls = multiLineTotal false b ls := rfl

theorem fileRulePrevails59 (s : Nat) (ls : List (Nat × Nat)) : multiLineTotal true s ls = none := rfl

theorem lineSum_append (a b : List (Nat × Nat)) : lineSum (a ++ b) = lineSum a + lineSum b := by
  unfold lineSum
  generalize (fun l : Nat × Nat => l.1 * l.2) = f
  induction a with
  | nil => simp
  | cons x t ih =>
    simp only [List.cons_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; omega

theorem multiLineExample : multiLineTotal false 1000 [(2, 300), (1, 450)] = some 1050 := by decide

/-! ## MOF87-061 with MOF87-047 -/

/-- With every member of a lawful panel voting, the majority is always decided (art. 47
    makes the panel odd). -/
theorem fullPanelDecides (r : Risk) (n e yes no : Nat) (h : panelArithmetic r n e = true)
    (all : yes + no = n) : majority yes no n ≠ none := by
  simp [panelArithmetic] at h
  have ne : yes ≠ no := by omega
  simp [majority, all, ne]

/-- With an abstention or missing vote, the project's `Tender.majority` (which requires every
    member to vote) gives `none`. 注意：这只是本项目 `majority` 定义的计算结果，不证明第61条有空档；
    第61条没写弃权、缺票怎么计，是条文文义的观察（律师清单第87条）。 -/
theorem missingVoteUndecided (yes no : Nat) : majority yes no (yes + no + 1) = none := by
  simp [majority]

/-- 弃权或缺票时的计票读法：`votesCast` 比较表达意见的赞成票和反对票，多者胜、相等待定；
    `fullPanel` 赞成须超过全体成员半数、否则不通过（结论随问题的问法而变，见
    `fullPanelWordingDependent`）；`undecided` 保留原来的待定。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive VoteReading where
  | votesCast | fullPanel | undecided
  deriving DecidableEq, Repr

-- 建议口径（律师清单第87条，待律师确认）：需共同认定的事项按表达意见的委员"少数服从多数"，赞成多于反对即成立、反对多于赞成即不成立，弃权、缺票不算任何一方，两边票数相等待人工核（第61条只说少数服从多数，弃权者不是"少数"也不是"多数"；这样问"有效吗"和问"无效吗"结论一致）；另一读法：`reading := .fullPanel`（全体过半数）/ `.undecided`
/-- 带默认口径的第61条表决：`some true` 为认定成立。
    修正（review3 r2 第8条）：此前默认 `fullPanel`，7人评委3票认为无效、2票认为有效、2人弃权，
    问"无效？"和问"有效？"都答"不成立"，结论取决于谁来措辞。 -/
@[legal_model] def majorityD (yes no total : Nat) (reading : VoteReading := .votesCast) : Option Bool :=
  match reading with
  | .votesCast => if yes = no then none else some (decide (no < yes))
  | .fullPanel => some (decide (total < 2 * yes))
  | .undecided => majority yes no total

/-- Under the default the answer does not depend on how the question is put: asking the
    opposite question swaps the votes and negates the result. -/
theorem majorityD_wordingInvariant (yes no total : Nat) :
    majorityD no yes total = (majorityD yes no total).map (!·) := by
  by_cases h : yes = no
  · subst h; simp [majorityD]
  · have h' : ¬ no = yes := fun e => h e.symm
    simp only [majorityD, h, h', ite_false, Option.map_some]
    congr 1
    by_cases l : no < yes
    · simp [l, Nat.not_lt.mpr (Nat.le_of_lt l)]
    · have : yes < no := by omega
      simp [l, this]

/-- review3 r2 第8条反例：7人，3人认为无效、2人认为有效、2人弃权。默认：投标无效成立、有效不成立；
    `fullPanel` 下两种问法都"不成立"。 -/
theorem fullPanelWordingDependent :
    majorityD 3 2 7 = some true ∧ majorityD 2 3 7 = some false ∧
    majorityD 3 2 7 .fullPanel = some false ∧ majorityD 2 3 7 .fullPanel = some false := by
  decide

/-- With every member of a lawful (odd) panel voting, the default agrees with `Tender.majority`. -/
theorem majorityDAgreesFullVote (yes no : Nat) (odd : (yes + no) % 2 = 1) :
    majorityD yes no (yes + no) = majority yes no (yes + no) := by
  have : yes ≠ no := by omega
  simp [majorityD, majority, this]

/-- Deemed assent: a dissenter who does not sign the dissent with reasons assents. -/
theorem silentDissenterAssents (s r : Bool) (h : s = false ∨ r = false) :
    assentsToReport true s r = true := by
  rcases h with h | h <;> simp [assentsToReport, h]

/-! ## MOF87-062: window of item 1 -/

/-- MOF87-062 item 1: private contact from being chosen to sit until the end of evaluation. -/
@[legal_model] def contactInWindow (chosen ended contact : Nat) : Bool := decide (chosen ≤ contact ∧ contact < ended)

theorem contactBeforeChosenOutside (c e t : Nat) (h : t < c) : contactInWindow c e t = false := by
  simp [contactInWindow]; omega

theorem contactAfterEndOutside (c e t : Nat) (h : e ≤ t) : contactInWindow c e t = false := by
  simp [contactInWindow]; omega

/-- Item 1 contact voids the opinion and the fee; item 6 alone does neither. -/
theorem item1VersusItem6 :
    voidsOpinion .privateContact = true ∧ voidsOpinion .copyRecords = false := by decide

/-! ## MOF87-063: budget boundary -/

theorem budgetStrict (p b : Nat) :
    invalid ⟨false, false, false, p, b, none, false, false⟩ = true ↔ b < p := by
  simp [invalid]

theorem priceAtBudgetValid (b : Nat) : invalid ⟨false, false, false, b, b, none, false, false⟩ = false := by
  simp [invalid]

/-! ## MOF87-067: reconstitution needs a written report and clean members -/

/-- MOF87-067: a new panel only on an art. 67 ground that voided the result, before
    performance, with a written report, and without violating former members. -/
@[legal_model] def reconstitution67 (ground invalidated performed reported : Bool) (violators incoming : List Nat) :
    Bool :=
  mayReconstitute ground invalidated performed && reported && cleanReplacements violators incoming

theorem unreportedFails (g i p : Bool) (v n : List Nat) : reconstitution67 g i p false v n = false := by
  simp [reconstitution67]

theorem violatorReturnsFails (g i p r : Bool) (v n : List Nat) (x : Nat) (hv : x ∈ v) (hn : x ∈ n) :
    reconstitution67 g i p r v n = false := by
  cases e : reconstitution67 g i p r v n with
  | false => rfl
  | true =>
    simp only [reconstitution67, Bool.and_eq_true] at e
    exact absurd hv ((barOnReentry v n).mp e.2 x hn)

theorem reconstitution_iff (g i p r : Bool) (v n : List Nat) :
    reconstitution67 g i p r v n = true ↔
      g = true ∧ i = true ∧ p = false ∧ r = true ∧ ∀ x ∈ n, x ∉ v := by
  rw [← barOnReentry]
  cases g <;> cases i <;> cases p <;> cases r <;> simp [reconstitution67, mayReconstitute]

/-! ## MOF87-086: the quantity words -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Bound where
  | above | below | within | short
  deriving DecidableEq, Repr

/-- MOF87-086: "以上""以下""内""以内" include the number itself; "不足" excludes it. -/
@[legal_model] def holds86 : Bound → Nat → Nat → Bool
  | .above, n, k => decide (k ≤ n)
  | .below, n, k => decide (n ≤ k)
  | .within, n, k => decide (n ≤ k)
  | .short, n, k => decide (n < k)

/-- "以上" and "不足" split every count with no gap and no overlap. -/
theorem aboveShortComplement (n k : Nat) : holds86 .above n k = !holds86 .short n k := by
  by_cases h : k ≤ n
  · simp [holds86, h]
  · simp [holds86, h]; omega

/-- "以上" and "以下" overlap exactly at the number itself. -/
theorem aboveBelowOverlap (n k : Nat) : (holds86 .above n k && holds86 .below n k) = true ↔ n = k := by
  simp [holds86]; omega

theorem withinIsBelow (n k : Nat) : holds86 .within n k = holds86 .below n k := rfl

/-- Uses in Order 87 agree: art. 18 extension needs "不足3家", art. 3/14 draw needs "3家以上",
    art. 47 large projects start at the amount itself. -/
theorem usesAgree86 (d n : Nat) (a b c : Bool) (x : Draw)
    (hs : supply d n a true b c = true) (hi : invitation x = true) :
    holds86 .short n 3 = true ∧ holds86 .above x.drawn.length 3 = true ∧
    panelMin ⟨10000000, false, false⟩ = 7 := by
  refine ⟨?_, ?_, by decide⟩
  · simp [holds86, (extensionOnlyBelowThree d n a b c hs).1]
  · simp [holds86, (invitationThreeOrMore x hi).1]

end RuleGauge.Deepen.Tender

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Deepen.Tender

@[legal_model] def ruleMOF87016 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 16, "条文"⟩,
      "招标公告、资格预审公告的公告期限为5个工作日。公告内容应当以省级以上财政部门指定媒体发布的公告为准。公告期限自省级以上财政部门指定媒体最先发布公告之日起算。"⟩
    methods := [.literal, .systematic]
    conclusion := "指定媒体最早日与五工作日；公告内容以指定媒体的公告为准，非指定媒体的不同内容不起作用"
    scopeNote := "仅剩判断：媒体是否为省级以上财政部门指定（外部输入）；工作日日历外部给出，日历不足返回待定；多家指定媒体内容互相不一致时以哪份为准原文未写，返回待定"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 85, "条文"⟩,
      "本办法规定按日计算期间的，开始当天不计入，从次日开始计算。期限的最后一日是国家法定节假日的，顺延到节假日后的次日为期限的最后一日。"⟩, .relatedProvision, "开始日不计末日法定假日顺延"⟩] }
  (
    @RuleGauge.Deepen.Tender.addWorkdays,
    @RuleGauge.Deepen.Tender.designatedDays,
    @RuleGauge.Deepen.Tender.periodStart,
    @RuleGauge.Deepen.Tender.noticeEnd,
    @RuleGauge.Deepen.Tender.governing16)

@[legal_model] def ruleMOF87003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 3, "条文"⟩,
      "货物服务招标分为公开招标和邀请招标。公开招标，是指采购人依法以招标公告的方式邀请非特定的供应商参加投标的采购方式。邀请招标，是指采购人依法从符合相应资格条件的供应商中随机抽取3家以上供应商，并以投标邀请书的方式邀请其参加投标的采购方式。"⟩
    methods := [.literal, .systematic]
    conclusion := "公开不特定与随机邀请"
    scopeNote := "仅剩判断：无；供应商是否符合资格条件为事实输入，抽取方式是否保证\"机会均等\"归第14条" }
  @RuleGauge.Deepen.Tender.tenderForm

@[legal_model] def ruleMOF87088 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 88, "条文"⟩,
      "本办法自2017年10月1日起施行。财政部2004年8月11日发布的《政府采购货物和服务招标投标管理办法》（财政部令第18号）同时废止。"⟩
    methods := [.literal, .systematic]
    conclusion := "新办法施行日入口"
    scopeNote := "仅剩判断：无；跨2017-10-01的项目适用哪部办法本条未写，返回待定；第18号令内容不重建" }
  (
    @RuleGauge.Deepen.Tender.regime,
    @RuleGauge.Deepen.Tender.regimeFor,
    @RuleGauge.Deepen.Tender.regimeForD)

@[legal_model] def ruleMOF87008 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 8, "条文"⟩,
      "采购人委托采购代理机构代理招标的，采购代理机构应当在采购人委托的范围内依法开展采购活动。采购代理机构及其分支机构不得在所代理的采购项目中投标或者代理投标，不得为所代理的采购项目的投标人参加本项目提供投标咨询。"⟩
    methods := [.literal, .systematic]
    conclusion := "委托越权和代理兼任"
    scopeNote := "仅剩判断：代理行为是否\"依法\"开展（由其他条文判断）、所提供服务是否属于\"投标咨询\"" }
  @RuleGauge.Deepen.Tender.agencyConflict

@[legal_model] def ruleMOF87012 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 12, "条文"⟩,
      "采购人根据价格测算情况，可以在采购预算额度内合理设定最高限价，但不得设定最低限价。"⟩
    methods := [.literal, .systematic]
    conclusion := "上限不超预算且无最低限价"
    scopeNote := "仅剩判断：最高限价数额是否\"合理\"" }
  @RuleGauge.Deepen.Tender.ceilingOK

@[legal_model] def ruleMOF87013 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 13, "条文"⟩,
      "公开招标公告应当包括以下主要内容：（一）采购人及其委托的采购代理机构的名称、地址和联系方法；（二）采购项目的名称、预算金额，设定最高限价的，还应当公开最高限价；（三）采购人的采购需求；（四）投标人的资格要求；（五）获取招标文件的时间期限、地点、方式及招标文件售价；（六）公告期限；（七）投标截止时间、开标时间及地点；（八）采购项目联系人姓名和电话。"⟩
    methods := [.literal, .systematic]
    conclusion := "公告八项与最高限价一致"
    scopeNote := "仅剩判断：无；各项内容是否属实为事实输入；\"主要内容\"之外另加内容不禁止" }
  @RuleGauge.Deepen.Tender.noticeTermsOK

@[legal_model] def ruleMOF87014 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 14, "条文"⟩,
      "采用邀请招标方式的，采购人或者采购代理机构应当通过以下方式产生符合资格条件的供应商名单，并从中随机抽取3家以上供应商向其发出投标邀请书：（一）发布资格预审公告征集；（二）从省级以上人民政府财政部门（以下简称财政部门）建立的供应商库中选取；（三）采购人书面推荐。采用前款第一项方式产生符合资格条件供应商名单的，采购人或者采购代理机构应当按照资格预审文件载明的标准和方法，对潜在投标人进行资格预审。采用第一款第二项或者第三项方式产生符合资格条件供应商名单的，备选的符合资格条件供应商总数不得少于拟随机抽取供应商总数的两倍。随机抽取是指通过抽签等能够保证所有符合资格条件供应商机会均等的方式选定供应商。随机抽取供应商时，应当有不少于两名采购人工作人员在场监督，并形成书面记录，随采购文件一并存档。投标邀请书应当同时向所有受邀请的供应商发出。"⟩
    methods := [.literal, .systematic]
    conclusion := "三种来源与抽取人数双倍池和去重等"
    scopeNote := "仅剩判断：抽签等方式是否保证所有供应商\"机会均等\"；资格预审按资格预审文件标准的结论为外部输入" }
  (
    @RuleGauge.Deepen.Tender.supervisorsOK,
    @RuleGauge.Deepen.Tender.lettersSimultaneous,
    @RuleGauge.Deepen.Tender.mustPublishRecommendations)

@[legal_model] def ruleMOF87017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 17, "条文"⟩,
      "采购人、采购代理机构不得将投标人的注册资本、资产总额、营业收入、从业人员、利润、纳税额等规模条件作为资格要求或者评审因素，也不得通过将除进口货物以外的生产厂家授权、承诺、证明、背书等作为资格要求，对投标人实行差别待遇或者歧视待遇。"⟩
    methods := [.literal, .systematic]
    conclusion := "规模条件及生产厂家证明"
    scopeNote := "仅剩判断：\"等\"字未列明的条件是否属规模条件或厂家授权类、是否构成\"差别待遇或歧视待遇\"；空档：厂家授权作评审因素本条未禁止（manufacturerScoringNotReached）" }
  (
    @RuleGauge.Deepen.Tender.barred17,
    @RuleGauge.Deepen.Tender.isScale)

@[legal_model] def ruleMOF87018 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 18, "条文"⟩,
      "采购人或者采购代理机构应当按照招标公告、资格预审公告或者投标邀请书规定的时间、地点提供招标文件或者资格预审文件，提供期限自招标公告、资格预审公告发布之日起计算不得少于5个工作日。提供期限届满后，获取招标文件或者资格预审文件的潜在投标人不足3家的，可以顺延提供期限，并予公告。公开招标进行资格预审的，招标公告和资格预审公告可以合并发布，招标文件应当向所有通过资格预审的供应商提供。"⟩
    methods := [.literal, .systematic]
    conclusion := "工作日下限与不足三家延长公告"
    scopeNote := "仅剩判断：无；工作日日历外部给出；顺延多久原文未定，模型只要求不足3家且已公告；合并公告为可选" }
  (
    @RuleGauge.Deepen.Tender.supplyPeriodOK,
    @RuleGauge.Deepen.Tender.servedAllPassed)

@[legal_model] def ruleMOF87019 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 19, "条文"⟩,
      "采购人或者采购代理机构应当根据采购项目的实施要求，在招标公告、资格预审公告或者投标邀请书中载明是否接受联合体投标。如未载明，不得拒绝联合体投标。"⟩
    methods := [.literal, .systematic]
    conclusion := "未载明不可拒绝"
    scopeNote := "仅剩判断：是否接受联合体是否\"根据采购项目的实施要求\"" }
  @RuleGauge.Deepen.Tender.mayRefuse19

@[legal_model] def ruleMOF87020 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 20, "条文"⟩,
      "采购人或者采购代理机构应当根据采购项目的特点和采购需求编制招标文件。招标文件应当包括以下主要内容：（一）投标邀请；（二）投标人须知（包括投标文件的密封、签署、盖章要求等）；（三）投标人应当提交的资格、资信证明文件；（四）为落实政府采购政策，采购标的需满足的要求，以及投标人须提供的证明材料；（五）投标文件编制要求、投标报价要求和投标保证金交纳、退还方式以及不予退还投标保证金的情形；（六）采购项目预算金额，设定最高限价的，还应当公开最高限价；（七）采购项目的技术规格、数量、服务标准、验收等要求，包括附件、图纸等；（八）拟签订的合同文本；（九）货物、服务提供的时间、地点、方式；（十）采购资金的支付方式、时间、条件；（十一）评标方法、评标标准和投标无效情形；（十二）投标有效期；（十三）投标截止时间、开标时间及地点；（十四）采购代理机构代理费用的收取标准和方式；（十五）投标人信用信息查询渠道及截止时点、信用信息查询记录和证据留存的具体方式、信用信息的使用规则等；（十六）省级以上财政部门规定的其他事项。对于不允许偏离的实质性要求和条件，采购人或者采购代理机构应当在招标文件中规定，并以醒目的方式标明。"⟩
    methods := [.literal, .systematic]
    conclusion := "十六项及不可偏离条件标明"
    scopeNote := "仅剩判断：是否\"根据项目特点和采购需求\"编制、标示是否\"醒目\"；第16项省级财政部门规定的其他事项为外部输入" }
  @RuleGauge.Deepen.Tender.substantiveMarked

@[legal_model] def ruleMOF87027 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 27, "条文"⟩,
      "采购人或者采购代理机构可以对已发出的招标文件、资格预审文件、投标邀请书进行必要的澄清或者修改，但不得改变采购标的和资格条件。澄清或者修改应当在原公告发布媒体上发布澄清公告。澄清或者修改的内容为招标文件、资格预审文件、投标邀请书的组成部分。澄清或者修改的内容可能影响投标文件编制的，采购人或者采购代理机构应当在投标截止时间至少15日前，以书面形式通知所有获取招标文件的潜在投标人；不足15日的，采购人或者采购代理机构应当顺延提交投标文件的截止时间。澄清或者修改的内容可能影响资格预审申请文件编制的，采购人或者采购代理机构应当在提交资格预审申请文件截止时间至少3日前，以书面形式通知所有获取资格预审文件的潜在投标人；不足3日的，采购人或者采购代理机构应当顺延提交资格预审申请文件的截止时间。"⟩
    methods := [.literal, .systematic]
    conclusion := "变更禁区及20/15/3日联合下界"
    scopeNote := "仅剩判断：澄清或修改是否\"必要\"、内容是否\"可能影响\"投标文件或资格预审申请文件编制" }
  (
    @RuleGauge.Deepen.Tender.notifiedAll,
    @RuleGauge.Deepen.Tender.extendedDeadline)

@[legal_model] def ruleMOF87029 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 29, "条文"⟩,
      "采购人、采购代理机构在发布招标公告、资格预审公告或者发出投标邀请书后，除因重大变故采购任务取消情况外，不得擅自终止招标活动。终止招标的，采购人或者采购代理机构应当及时在原公告发布媒体上发布终止公告，以书面形式通知已经获取招标文件、资格预审文件或者被邀请的潜在投标人，并将项目实施情况和采购任务取消原因报告本级财政部门。已经收取招标文件费用或者投标保证金的，采购人或者采购代理机构应当在终止采购活动后5个工作日内，退还所收取的招标文件费用和所收取的投标保证金及其在银行产生的孳息。"⟩
    methods := [.literal, .systematic]
    conclusion := "终止须因重大变故取消任务；原媒体公告、书面通知全部获取文件或被邀请者、报告财政部门；文件费和保证金分别看是否收取、各自在终止后5个工作日内退还，孳息只随保证金退"
    scopeNote := "仅剩判断：是否属\"重大变故\"导致采购任务取消、终止公告是否\"及时\"；孳息数额为外部输入" }
  (
    @RuleGauge.Deepen.Tender.refundedBy,
    @RuleGauge.Deepen.Tender.refundOK29,
    @RuleGauge.Deepen.Tender.terminationOK)

@[legal_model] def ruleMOF87031 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 31, "条文"⟩,
      "采用最低评标价法的采购项目，提供相同品牌产品的不同投标人参加同一合同项下投标的，以其中通过资格审查、符合性审查且报价最低的参加评标；报价相同的，由采购人或者采购人委托评标委员会按照招标文件规定的方式确定一个参加评标的投标人，招标文件未规定的采取随机抽取方式确定，其他投标无效。使用综合评分法的采购项目，提供相同品牌产品且通过资格审查、符合性审查的不同投标人参加同一合同项下投标的，按一家投标人计算，评审后得分最高的同品牌投标人获得中标人推荐资格；评审得分相同的，由采购人或者采购人委托评标委员会按照招标文件规定的方式确定一个投标人获得中标人推荐资格，招标文件未规定的采取随机抽取方式确定，其他同品牌投标人不作为中标候选人。非单一产品采购项目，采购人应当根据采购项目技术构成、产品价格比重等合理确定核心产品，并在招标文件中载明。多家投标人提供的核心产品品牌相同的，按前两款规定处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "最低评标价法同品牌取最低价参评；综合评分法同品牌按评审得分选一人获推荐资格，并列待外部决定，未获资格者仍计入基准价"
    scopeNote := "仅剩判断：核心产品是否按技术构成、价格比重\"合理确定\"，品牌是否相同（事实认定）；招标文件规定的确定方式及随机抽取结果外置；按一家投标人计算能否延伸到财库〔2026〕2号低价审查的均值和次低价原文未明，待律师判断" }
  (
    @RuleGauge.Deepen.Tender.brandOf,
    @RuleGauge.Deepen.Tender.sameBrand31)

@[legal_model] def ruleMOF87033 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 33, "条文"⟩,
      "投标人应当在招标文件要求提交投标文件的截止时间前，将投标文件密封送达投标地点。采购人或者采购代理机构收到投标文件后，应当如实记载投标文件的送达时间和密封情况，签收保存，并向投标人出具签收回执。任何单位和个人不得在开标前开启投标文件。逾期送达或者未按照招标文件要求密封的投标文件，采购人、采购代理机构应当拒收。"⟩
    methods := [.literal, .systematic]
    conclusion := "逾期密封地点收件与保管"
    scopeNote := "仅剩判断：无；送达时刻与截止时刻同一时钟刻度时转证据复核（计时粒度问题，非判断）；记载是否如实为事实输入" }
  @RuleGauge.Deepen.Tender.prematureOpening

@[legal_model] def ruleMOF87034 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 34, "条文"⟩,
      "投标人在投标截止时间前，可以对所递交的投标文件进行补充、修改或者撤回，并书面通知采购人或者采购代理机构。补充、修改的内容应当按照招标文件要求签署、盖章、密封后，作为投标文件的组成部分。"⟩
    methods := [.literal, .systematic]
    conclusion := "截止前书面撤回及更改签章封装"
    scopeNote := "仅剩判断：无；送达时刻、签署盖章密封为事实输入；未书面通知或不合形式的补充修改按不生效处理（解释选择）" }
  @RuleGauge.Deepen.Tender.applyChanges

@[legal_model] def ruleMOF87036 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 36, "条文"⟩,
      "投标人应当遵循公平竞争的原则，不得恶意串通，不得妨碍其他投标人的竞争行为，不得损害采购人或者其他投标人的合法权益。在评标过程中发现投标人有上述情形的，评标委员会应当认定其投标无效，并书面报告本级财政部门。"⟩
    methods := [.literal, .systematic]
    conclusion := "恶意串通（按GPR-074认定）、妨碍竞争、损害合法权益三类事由：招标中投了标且在评标过程中发现的，评标委员会认定投标无效并书面报告财政部门；评标以外发现的不适用本条，转外部认定，处罚不受影响"
    scopeNote := "仅剩判断：是否恶意串通、是否\"妨碍\"其他投标人竞争、是否\"损害\"合法权益；评标以外发现时投标效力由谁认定本条未写，模型转外部认定；发现时点已按供应商分别判断" }
  (
    @RuleGauge.Deepen.Tender.route36,
    @RuleGauge.Deepen.Tender.panelMustInvalidate)

@[legal_model] def ruleMOF87038 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 38, "条文"⟩,
      "投标人在投标截止时间前撤回已提交的投标文件的，采购人或者采购代理机构应当自收到投标人书面撤回通知之日起５个工作日内，退还已收取的投标保证金，但因投标人自身原因导致无法及时退还的除外。采购人或者采购代理机构应当自中标通知书发出之日起5个工作日内退还未中标人的投标保证金，自采购合同签订之日起5个工作日内退还中标人的投标保证金或者转为中标人的履约保证金。采购人或者采购代理机构逾期退还投标保证金的，除应当退还投标保证金本金外，还应当按中国人民银行同期贷款基准利率上浮20％后的利率支付超期资金占用费，但因投标人自身原因导致无法及时退还的除外。"⟩
    methods := [.literal, .systematic]
    conclusion := "三种起算点和逾期费触发"
    scopeNote := "仅剩判断：是否\"因投标人自身原因\"导致无法及时退还；同期贷款基准利率数值与计息年天数为外部输入" }
  @RuleGauge.Deepen.Tender.usageFee

@[legal_model] def ruleMOF87039 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 39, "条文"⟩,
      "开标应当在招标文件确定的提交投标文件截止时间的同一时间进行。开标地点应当为招标文件中预先确定的地点。采购人或者采购代理机构应当对开标、评标现场活动进行全程录音录像。录音录像应当清晰可辨，音像资料作为采购文件一并存档。"⟩
    methods := [.literal, .systematic]
    conclusion := "开标同刻场地与录音录像存档"
    scopeNote := "仅剩判断：录音录像是否\"清晰可辨\"" }
  (
    @RuleGauge.Deepen.Tender.coveredAt,
    @RuleGauge.Deepen.Tender.recordingCovers)

@[legal_model] def ruleMOF87040 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 40, "条文"⟩,
      "开标由采购人或者采购代理机构主持，邀请投标人参加。评标委员会成员不得参加开标活动。"⟩
    methods := [.literal, .systematic]
    conclusion := "主持邀请和评委不得参与"
    scopeNote := "仅剩判断：无；到场人员身份为事实输入" }
  (
    @RuleGauge.Deepen.Tender.noPanelAtOpening,
    @RuleGauge.Deepen.Tender.hostOK)

@[legal_model] def ruleMOF87041 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 41, "条文"⟩,
      "开标时，应当由投标人或者其推选的代表检查投标文件的密封情况；经确认无误后，由采购人或者采购代理机构工作人员当众拆封，宣布投标人名称、投标价格和招标文件规定的需要宣布的其他内容。投标人不足3家的，不得开标。"⟩
    methods := [.literal, .systematic]
    conclusion := "不足三家不得开标与开封宣读"
    scopeNote := "仅剩判断：无；检查人是否为投标人或其推选的代表为事实输入" }
  @RuleGauge.Deepen.Tender.openingSteps

@[legal_model] def ruleMOF87044 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 44, "条文"⟩,
      "公开招标采购项目开标结束后，采购人或者采购代理机构应当依法对投标人的资格进行审查。合格投标人不足3家的，不得评标。"⟩
    methods := [.literal, .systematic]
    conclusion := "开标后资格审查与评标门槛；邀请招标本条未写，但法第36条（一）对一切招标采购要求合格供应商不少于三家，合格不足3家同样不得评标（与 Abandon 一致）"
    scopeNote := "仅剩判断：各投标人资格审查结论为外部输入；邀请招标开标后由谁审查资格本条未写（不影响门槛结论）" }
  (
    @RuleGauge.Deepen.Tender.evaluate44,
    @RuleGauge.Deepen.Tender.evaluate44D)

@[legal_model] def ruleMOF87045 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 45, "条文"⟩,
      "采购人或者采购代理机构负责组织评标工作，并履行下列职责：（一）核对评审专家身份和采购人代表授权函，对评审专家在政府采购活动中的职责履行情况予以记录，并及时将有关违法违规行为向财政部门报告；（二）宣布评标纪律；（三）公布投标人名单，告知评审专家应当回避的情形；（四）组织评标委员会推选评标组长，采购人代表不得担任组长；（五）在评标期间采取必要的通讯管理措施，保证评标活动不受外界干扰；（六）根据评标委员会的要求介绍政府采购相关政策法规、招标文件；（七）维护评标秩序，监督评标委员会依照招标文件规定的评标程序、方法和标准进行独立评审，及时制止和纠正采购人代表、评审专家的倾向性言论或者违法违规行为；（八）核对评标结果，有本办法第六十四条规定情形的，要求评标委员会复核或者书面说明理由，评标委员会拒绝的，应予记录并向本级财政部门报告；（九）评审工作完成后，按照规定向评审专家支付劳务报酬和异地评审差旅费，不得向评审专家以外的其他人员支付评审劳务报酬；（十）处理与评标有关的其他事项。采购人可以在评标前说明项目背景和采购需求，说明内容不得含有歧视性、倾向性意见，不得超出招标文件所述范围。说明应当提交书面材料，并随采购文件一并存档。"⟩
    methods := [.literal, .systematic]
    conclusion := "十项职责与组长说明等"
    scopeNote := "仅剩判断：通讯管理措施是否\"必要\"、违法行为报告与制止是否\"及时\"、背景说明是否含\"歧视性、倾向性\"意见或超出招标文件范围" }
  (
    @RuleGauge.Deepen.Tender.barredExperts,
    @RuleGauge.Deepen.Tender.payeesOK)

@[legal_model] def ruleMOF87047 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 47, "条文"⟩,
      "评标委员会由采购人代表和评审专家组成，成员人数应当为5人以上单数，其中评审专家不得少于成员总数的三分之二。采购项目符合下列情形之一的，评标委员会成员人数应当为7人以上单数：（一）采购预算金额在1000万元以上；（二）技术复杂；（三）社会影响较大。评审专家对本单位的采购项目只能作为采购人代表参与评标，本办法第四十八条第二款规定情形除外。采购代理机构工作人员不得参加由本机构代理的政府采购项目的评标。评标委员会成员名单在评标结果公告前应当保密。"⟩
    methods := [.literal, .systematic]
    conclusion := "金额人数比例角色名单与保密"
    scopeNote := "仅剩判断：项目是否\"技术复杂\"、\"社会影响较大\"" }
  @RuleGauge.Deepen.Tender.listLeak

@[legal_model] def ruleMOF87048 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 48, "条文"⟩,
      "采购人或者采购代理机构应当从省级以上财政部门设立的政府采购评审专家库中，通过随机方式抽取评审专家。对技术复杂、专业性强的采购项目，通过随机方式难以确定合适评审专家的，经主管预算单位同意，采购人可以自行选定相应专业领域的评审专家。"⟩
    methods := [.literal, .systematic]
    conclusion := "抽取与专业例外边界"
    scopeNote := "仅剩判断：项目是否\"技术复杂、专业性强\"、随机方式是否\"难以确定合适\"专家；抽取是否随机为事实输入" }
  (
    @RuleGauge.Deepen.Tender.libraryOK,
    @RuleGauge.Deepen.Tender.drawnFromLibrary)

@[legal_model] def ruleMOF87049 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 49, "条文"⟩,
      "评标中因评标委员会成员缺席、回避或者健康等特殊原因导致评标委员会组成不符合本办法规定的，采购人或者采购代理机构应当依法补足后继续评标。被更换的评标委员会成员所作出的评标意见无效。无法及时补足评标委员会成员的，采购人或者采购代理机构应当停止评标活动，封存所有投标文件和开标、评标资料，依法重新组建评标委员会进行评标。原评标委员会所作出的评标意见无效。采购人或者采购代理机构应当将变更、重新组建评标委员会的情况予以记录，并随采购文件一并存档。"⟩
    methods := [.literal, .systematic]
    conclusion := "及时补足与封存重组旧意见失效"
    scopeNote := "仅剩判断：\"等\"字之外的原因是否属\"特殊原因\"、能否\"及时\"补足" }
  @RuleGauge.Deepen.Tender.survivingOpinions

@[legal_model] def ruleMOF87051 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 51, "条文"⟩,
      "对于投标文件中含义不明确、同类问题表述不一致或者有明显文字和计算错误的内容，评标委员会应当以书面形式要求投标人作出必要的澄清、说明或者补正。投标人的澄清、说明或者补正应当采用书面形式，并加盖公章，或者由法定代表人或其授权的代表签字。投标人的澄清、说明或者补正不得超出投标文件的范围或者改变投标文件的实质性内容。"⟩
    methods := [.literal, .systematic]
    conclusion := "书面澄清授权范围与实质不变"
    scopeNote := "仅剩判断：内容是否\"含义不明确\"、表述是否\"不一致\"、错误是否\"明显\"、澄清是否超出投标文件范围或改变实质性内容" }
  @RuleGauge.Deepen.Tender.clarification51

@[legal_model] def ruleMOF87054 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 54, "条文"⟩,
      "最低评标价法，是指投标文件满足招标文件全部实质性要求，且投标报价最低的投标人为中标候选人的评标方法。技术、服务等标准统一的货物服务项目，应当采用最低评标价法。采用最低评标价法评标时，除了算术修正和落实政府采购政策需进行的价格扣除外，不能对投标人的投标价格进行任何调整。"⟩
    methods := [.literal, .systematic]
    conclusion := "标准统一约束最低评标价和调整种类"
    scopeNote := "仅剩判断：货物服务的技术、服务等\"标准统一\"；价格扣除资格为外部输入" }
  @RuleGauge.Deepen.Tender.lowestCandidates

@[legal_model] def ruleMOF87055 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 55, "条文"⟩,
      "综合评分法，是指投标文件满足招标文件全部实质性要求，且按照评审因素的量化指标评审得分最高的投标人为中标候选人的评标方法。评审因素的设定应当与投标人所提供货物服务的质量相关，包括投标报价、技术或者服务水平、履约能力、售后服务等。资格条件不得作为评审因素。评审因素应当在招标文件中规定。评审因素应当细化和量化，且与相应的商务条件和采购需求对应。商务条件和采购需求指标有区间规定的，评审因素应当量化到相应区间，并设置各区间对应的不同分值。评标时，评标委员会各成员应当独立对每个投标人的投标文件进行评价，并汇总每个投标人的得分。货物项目的价格分值占总分值的比重不得低于30%；服务项目的价格分值占总分值的比重不得低于10%。执行国家统一定价标准和采用固定价格采购的项目，其价格不列为评审因素。价格分应当采用低价优先法计算，即满足招标文件要求且投标价格最低的投标报价为评标基准价，其价格分为满分。其他投标人的价格分统一按照下列公式计算：投标报价得分=(评标基准价／投标报价)×100评标总得分＝F1×A1＋F2×A2＋……＋Fn×AnF1、F2……Fn分别为各项评审因素的得分；A1、A2、……An分别为各项评审因素所占的权重(A1＋A2＋……＋An＝1)。评标过程中，不得去掉报价中的最高报价和最低报价。因落实政府采购政策进行价格调整的，以调整后的价格计算评标基准价和投标报价。"⟩
    methods := [.literal, .systematic]
    conclusion := "价格分=基准价/报价×价格权重，基准价取审查后有效投标中调整后最低价，用政策调整后价格；货物权重不低于30服务不低于10；固定价不计价格分"
    scopeNote := "仅剩判断：评审因素是否\"与质量相关\"、是否\"细化和量化\"、是否与商务条件和采购需求\"对应\"；专家独立评分外置；固定价另轨" }
  (
    @RuleGauge.Deepen.Tender.weightsSumToOne,
    @RuleGauge.Deepen.Tender.intervalScoresDistinct)

@[legal_model] def ruleMOF87058 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 58, "条文"⟩,
      "评标委员会根据全体评标成员签字的原始评标记录和评标结果编写评标报告。评标报告应当包括以下内容：（一）招标公告刊登的媒体名称、开标日期和地点；（二）投标人名单和评标委员会成员名单；（三）评标方法和标准；（四）开标记录和评标情况及说明，包括无效投标人名单及原因；（五）评标结果，确定的中标候选人名单或者经采购人委托直接确定的中标人；（六）其他需要说明的情况，包括评标过程中投标人根据评标委员会要求进行的澄清、说明或者补正，评标委员会成员的更换等。"⟩
    methods := [.literal, .systematic]
    conclusion := "签名及六类信息完整性"
    scopeNote := "仅剩判断：第6项\"其他需要说明的情况\"的范围；原始记录为事实输入" }
  @RuleGauge.Deepen.Tender.report58OK

@[legal_model] def ruleMOF87059 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 59, "条文"⟩,
      "投标文件报价出现前后不一致的，除招标文件另有规定外，按照下列规定修正：（一）投标文件中开标一览表（报价表）内容与投标文件中相应内容不一致的，以开标一览表（报价表）为准；（二）大写金额和小写金额不一致的，以大写金额为准；（三）单价金额小数点或者百分比有明显错位的，以开标一览表的总价为准，并修改单价；（四）总价金额与按单价汇总金额不一致的，以单价金额计算结果为准。同时出现两种以上不一致的，按照前款规定的顺序修正。修正后的报价按照本办法第五十一条第二款的规定经投标人确认后产生约束力，投标人不确认的，其投标无效。"⟩
    methods := [.literal, .systematic]
    conclusion := "单行报价单价修复及确认"
    scopeNote := "仅剩判断：小数点或百分比是否\"明显\"错位；多行时错位单价归属哪一行原文未定，转人工；招标文件另有规定时按其规定（外部）" }
  (
    @RuleGauge.Deepen.Tender.lineSum,
    @RuleGauge.Deepen.Tender.multiLineTotal)

@[legal_model] def ruleMOF87061 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 61, "条文"⟩,
      "评标委员会成员对需要共同认定的事项存在争议的，应当按照少数服从多数的原则作出结论。持不同意见的评标委员会成员应当在评标报告上签署不同意见及理由，否则视为同意评标报告。"⟩
    methods := [.literal, .systematic]
    conclusion := "多数结论与异议签字分离"
    scopeNote := "仅剩判断：无；弃权或缺票怎么计原文未写，默认按表达意见的赞成、反对票比较（相等待定，问法正反结论一致），律师清单第87条，reading 可切全体过半数或待定" }
  @RuleGauge.Deepen.Tender.majorityD

@[legal_model] def ruleMOF87062 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 62, "条文"⟩,
      "评标委员会及其成员不得有下列行为：（一）确定参与评标至评标结束前私自接触投标人；（二）接受投标人提出的与投标文件不一致的澄清或者说明，本办法第五十一条规定的情形除外；（三）违反评标纪律发表倾向性意见或者征询采购人的倾向性意见；（四）对需要专业判断的主观评审因素协商评分；（五）在评标过程中擅离职守，影响评标程序正常进行的；（六）记录、复制或者带走任何评标资料；（七）其他不遵守评标纪律的行为。评标委员会成员有前款第一至五项行为之一的，其评审意见无效，并不得获取评审劳务报酬和报销异地评审差旅费。"⟩
    methods := [.literal, .systematic]
    conclusion := "七类违纪与前五项后果分离"
    scopeNote := "仅剩判断：意见是否\"倾向性\"、评审因素是否属\"需要专业判断的主观评审因素\"、擅离职守是否\"影响评标程序正常进行\"；其他法规的后果另查" }
  @RuleGauge.Deepen.Tender.contactInWindow

@[legal_model] def ruleMOF87067 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 67, "条文"⟩,
      "评标委员会或者其成员存在下列情形导致评标结果无效的，采购人、采购代理机构可以重新组建评标委员会进行评标，并书面报告本级财政部门，但采购合同已经履行的除外：（一）评标委员会组成不符合本办法规定的；（二）有本办法第六十二条第一至五项情形的；（三）评标委员会及其成员独立评标受到非法干预的；（四）有政府采购法实施条例第七十五条规定的违法行为的。有违法违规行为的原评标委员会成员不得参加重新组建的评标委员会。"⟩
    methods := [.literal, .systematic]
    conclusion := "重组许可和人员禁入及冲突筛查"
    scopeNote := "仅剩判断：所列情形是否\"导致\"评标结果无效、独立评标是否受到\"非法干预\"" }
  @RuleGauge.Deepen.Tender.reconstitution67

@[legal_model] def ruleMOF87086 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 86, "条文"⟩,
      "本办法所称的“以上”、“以下”、“内”、“以内”，包括本数；所称的“不足”，不包括本数。"⟩
    methods := [.literal, .systematic]
    conclusion := "含本数与不足边界实例"
    scopeNote := "仅剩判断：无；\"超过\"\"不少于\"\"少于\"等本条未定义的数量词按通常含义逐条处理" }
  @RuleGauge.Deepen.Tender.holds86

end RuleGauge.Sources.Deepen.Tender

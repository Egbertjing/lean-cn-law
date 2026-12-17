-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Oversight
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Records

/-! Core-text liability and procedure rules around challenges and complaints that were
only checklists or descriptions in `Contest/Oversight` and `Contest/Liability`.

Sources: GPL / GPR / MOF87 from `data/government_procurement/articles.csv` (hash-checked).
财政部令第94号《政府采购质疑和投诉办法》 from
https://www.mof.gov.cn/gp/xxgkml/tfs/201801/t20180102_2791702.htm (in force 2018-03-01).

Findings stay Boolean inputs: evidence, "情节严重", "合理说明", "滥用职权、玩忽职守、
徇私舞弊", "其他利益关系", GPR-009(五) "其他可能影响…的关系", "拒不改正".
Dates written `YMD` are yyyymmdd numbers; other days are indices into an externally
verified working-day calendar (`Contest.Calendar`). -/
namespace RuleGauge.Formal.ContestCore
open RuleGauge.Contest

/-! ## Shared: consequences named by a liability article -/

/-- Personnel a liability article names for discipline. `actor`: the staff member who
acted (GPL-080 "工作人员"); `supervisor` / `otherDirect`: "直接负责的主管人员" /
"其他直接责任人员". -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Staff where
  | actor | supervisor | otherDirect
  deriving DecidableEq, Repr

/-- Consequences of one liability article. `warn = true` means the article imposes a
warning with no seriousness condition. `fine` uses `Contest.Fine`: `.optionalCap n` is
"可以…罚款" up to n yuan (0 allowed), `.range b` a mandatory fine inside `b`,
`.consultOtherRules` a fine fixed by other legislation. -/
@[legal_model] structure Liab where
  correct : Bool
  warn : Bool
  fine : Fine
  disciplined : List Staff
  notify : Bool
  criminal : Bool
  deriving DecidableEq, Repr

/-- Whether a fine of `amount` yuan is within what `f` permits; `none` when another
rule fixes the amount. -/
@[legal_model] def fineAllows (f : Fine) (amount : Nat) : Option Bool :=
  match f with
  | .none => some (amount == 0)
  | .optionalCap c => some (decide (amount ≤ c))
  | .range b => some (b.permits amount)
  | .consultOtherRules => none

/-! ## GPL-060: separation of the oversight department, with GPR-012 -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive GovLevel where
  | county | city | province | central
  deriving DecidableEq, Repr

/-- Who set up a centralised procurement agency (集中采购机构). -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Founder where
  | oversight | government (level : GovLevel) | other
  deriving DecidableEq, Repr

/-- GPR-012 para. 1 sent. 2: a centre is set up by a people's government of a city with
districts (设区的市) or above. -/
@[legal_model] def founderLawful : Founder → Bool
  | .government l => decide (l ≠ .county)
  | _ => false

/-- GPL-060 facts. `centreFounder`: none when the record sets up no centre.
`agencySubordinate`: organisational subordination (隶属关系) of an agency to an
administrative organ; `agencyInterest`: "其他利益关系", an external finding. -/
@[legal_model] structure Separation where
  centreFounder : Option Founder
  oversightTookPart : Bool
  agencySubordinate : Bool
  agencyInterest : Bool
  deriving Repr

@[legal_model, legal_non_action] inductive Breach60 where
  | oversightFoundedCentre | oversightTookPart | agencySubordinate | agencyInterest
  deriving DecidableEq, Repr

/-- GPL-060: the oversight department may not set up a centre nor take part in a
procurement; an agency may have no subordination or other interest relation with an
administrative organ. -/
@[legal_model] def breaches60 (s : Separation) : List Breach60 :=
  (if s.centreFounder = some .oversight then [.oversightFoundedCentre] else []) ++
  (if s.oversightTookPart then [.oversightTookPart] else []) ++
  (if s.agencySubordinate then [.agencySubordinate] else []) ++
  (if s.agencyInterest then [.agencyInterest] else [])

/-- A centre set up by the oversight department breaches GPL-060 and also lacks the
founder GPR-012 requires. -/
theorem oversight_founder_both (s : Separation) (h : s.centreFounder = some .oversight) :
    .oversightFoundedCentre ∈ breaches60 s ∧ founderLawful .oversight = false := by
  simp [breaches60, h, founderLawful]

/-- Gap between the two articles: a county government's centre is not a GPL-060 breach,
yet GPR-012 does not allow a county to set one up. -/
theorem county_centre_only_reg12 :
    breaches60 ⟨some (.government .county), false, false, false⟩ = [] ∧
    founderLawful (.government .county) = false := by decide

theorem city_founder_lawful (l : GovLevel) (h : l ≠ .county) :
    founderLawful (.government l) = true := by simp [founderLawful, h]

/-- Agrees with the existing flag `Contest.institutionalConflict`. -/
theorem breaches60_agrees (f : Option Founder) (b c d : Bool) :
    breaches60 ⟨f, b, c, d⟩ ≠ [] ↔
      institutionalConflict (decide (f = some .oversight)) b c d = true := by
  cases b <;> cases c <;> cases d <;> by_cases hf : f = some .oversight <;>
    simp [breaches60, institutionalConflict, hf]

/-! ## GPL-070: reporting is open to anyone; challenge and complaint are not -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Reporter where
  | supplier (allegesOwnHarm : Bool) | otherUnit | individual
  deriving DecidableEq, Repr

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Channel70 where
  | report | challenge | complaint
  deriving DecidableEq, Repr

/-- GPL-070: any unit or individual may accuse and report (控告和检举). GPL-052: only a
supplier who alleges harm to its own rights may challenge. GPL-055 / MOF94-019(一):
a complaint needs a prior challenge. These are necessary conditions only; the rest of
each route is `Contest.challenge` / `Contest.intake`. -/
@[legal_model] def channels (r : Reporter) (challenged : Bool) : List Channel70 :=
  .report :: (if r = .supplier true then
    .challenge :: (if challenged then [.complaint] else []) else [])

theorem report_open_to_all (r : Reporter) (c : Bool) : .report ∈ channels r c := by
  simp [channels]

theorem challenge_needs_harmed_supplier (r : Reporter) (c : Bool)
    (h : .challenge ∈ channels r c) : r = .supplier true := by
  by_cases hr : r = .supplier true
  · exact hr
  · simp [channels, hr] at h

theorem complaint_needs_challenge (r : Reporter) (c : Bool)
    (h : .complaint ∈ channels r c) : r = .supplier true ∧ c = true := by
  by_cases hr : r = .supplier true <;> cases c <;> simp_all [channels]

/-- Reverse check: a bystander, or a supplier not alleging its own harm, has only the
reporting route. -/
theorem bystander_report_only (c : Bool) :
    channels .individual c = [.report] ∧ channels (.supplier false) c = [.report] := by
  simp [channels]

/-! ## GPL-071 with GPR-066 and GPR-068 -/

@[legal_model, legal_non_action] inductive Item71 where
  | unauthorizedMethod | raisedStandard | discrimination | negotiation
  | noContractAfterNotice | refusedInspection
  deriving DecidableEq, Repr

@[legal_model] def Item71.breach : Item71 → Breach
  | .unauthorizedMethod => .unauthorizedMethod
  | .raisedStandard => .raisedStandard
  | .discrimination => .discrimination
  | .negotiation => .negotiation
  | .noContractAfterNotice => .noContractAfterNotice
  | .refusedInspection => .refusedInspection

/-- GPL-071: purchaser or agency → 责令限期改正, 警告, 可以并处罚款, discipline of the
supervisor and other directly responsible staff, 通报. GPR-066: the GPL-071 fine is at
most 10万元. Staff are not the addressee (they are disciplined through the unit).
GPR-068 sends its ten items here, so the same result serves GPR-068. -/
@[legal_model] def liab71 (who : Participant) : Option Liab :=
  if who = .staff then none
  else some ⟨true, true, .optionalCap 100000, [.supervisor, .otherDirect], true, false⟩

theorem liab71_matches_participantFine (who : Participant) (i : Item71) (c : Bool)
    (h : who ≠ .staff) :
    (liab71 who).map Liab.fine = some (participantFine who i.breach c) := by
  cases i <;> cases who <;> simp_all [liab71, participantFine, track, Item71.breach]

theorem fine71_iff (who : Participant) (h : who ≠ .staff) (a : Nat) :
    (liab71 who).bind (fun l => fineAllows l.fine a) = some (decide (a ≤ 100000)) := by
  simp [liab71, h, fineAllows]

/-- Reverse check at the GPR-066 boundary; a zero fine is allowed (可以并处). -/
theorem fine71_boundary :
    fineAllows (.optionalCap 100000) 100000 = some true ∧
    fineAllows (.optionalCap 100000) 100001 = some false ∧
    fineAllows (.optionalCap 100000) 0 = some true := by decide

theorem warn71_unconditional (who : Participant) (h : who ≠ .staff) :
    (liab71 who).map Liab.warn = some true := by simp [liab71, h]

theorem staff_outside71 : liab71 .staff = none := by simp [liab71]

/-! ## GPL-075 with GPL-063: publication of standards and results -/

/-- GPL-063: procurement standards are public; when a method of the Law is used the
purchaser publishes the result after the activity is complete. GPL-075: a purchaser
who does not do so breaches. -/
@[legal_model] def breach75 (standardPublished statutoryMethod completed resultPublished : Bool) : Bool :=
  !standardPublished || (statutoryMethod && completed && !resultPublished)

/-- GPL-075 consequence: 责令改正 and discipline of the 直接负责的主管人员 only.
No warning, no fine, no 通报. -/
@[legal_model] def liab75 : Liab := ⟨true, false, .none, [.supervisor], false, false⟩

theorem result_duty_after_completion (m r : Bool) : breach75 true m false r = false := by
  simp [breach75]

theorem standard_always_due (m c r : Bool) : breach75 false m c r = true := by
  simp [breach75]

theorem missing_result_breaches : breach75 true true true false = true := by decide

/-- The existing `Contest.publicAction` flags a missing result before completion;
GPL-063 attaches the result duty only after completion. -/
theorem existing75_ignores_completion :
    publicAction (.missingPublication true false) false false false = .correctAndDiscipline ∧
    breach75 true true false false = false := by decide

/-- GPL-075 is narrower than GPL-071 in people and sanctions. -/
theorem liab75_narrower (who : Participant) (h : who ≠ .staff) :
    Staff.otherDirect ∉ liab75.disciplined ∧
    (liab71 who).map (fun l => Staff.otherDirect ∈ l.disciplined) = some true ∧
    liab75.warn = false ∧ fineAllows liab75.fine 1 = some false := by
  simp [liab75, liab71, h, fineAllows]

/-! ## GPL-076 with GPL-042: purchase files -/

@[legal_model, legal_non_action] inductive RecordAct where
  | hide | destroy | forge | alter
  deriving DecidableEq, Repr

@[legal_model] def RecordAct.breach : RecordAct → Breach
  | .hide => .hiddenFiles
  | .destroy => .destroyedFiles
  | .forge => .fabricatedFiles
  | .alter => .alteredFiles

/-- GPL-042: files are kept at least fifteen years from the end of the purchase.
`endYMD`, `todayYMD`: valid yyyymmdd dates; adding 150000 moves the year by 15, and the
anniversary day itself is still inside the period. -/
@[legal_model] def keepDuty (endYMD todayYMD : Nat) : Bool := decide (todayYMD ≤ endYMD + 150000)

/-- GPL-076: hiding or destroying a file that must be kept, or forging or altering a
purchase file, by a purchaser or agency. Whether a paper is a "采购文件" under GPL-042
(its list ends with "其他有关文件") is a finding. -/
@[legal_model] def breach76 (who : Participant) (a : RecordAct) (endYMD todayYMD : Nat) : Bool :=
  decide (who ≠ .staff) && match a with
    | .hide | .destroy => keepDuty endYMD todayYMD
    | .forge | .alter => true

/-- GPL-076 consequence: fine 2万–10万 by the oversight department, discipline, and
criminal liability if a crime. The fine is not replaced by criminal liability. -/
@[legal_model] def liab76 (crime : Bool) : Liab :=
  ⟨false, false, .range ⟨20000, 100000⟩, [.supervisor, .otherDirect], false, crime⟩

theorem destroy_after_retention (who : Participant) (e t : Nat) (late : e + 150000 < t) :
    breach76 who .destroy e t = false ∧ breach76 who .hide e t = false := by
  have : ¬ t ≤ e + 150000 := by omega
  simp [breach76, keepDuty, this]

theorem forgery_no_period (who : Participant) (h : who ≠ .staff) (e t : Nat) :
    breach76 who .forge e t = true ∧ breach76 who .alter e t = true := by
  simp [breach76, h]

theorem retention_boundary :
    keepDuty 20180301 20330301 = true ∧ keepDuty 20180301 20330302 = false := by decide

/-- The existing fine for file offences equals the GPL-076 band and does not depend on
crime, unlike GPL-072 (`Contest.integrity_split`, where a crime removes the fine). -/
theorem fine76_survives_crime (who : Participant) (h : who ≠ .staff) (a : RecordAct)
    (c : Bool) : participantFine who a.breach c = (liab76 c).fine ∧
      (liab76 true).fine = (liab76 false).fine := by
  cases a <;> cases who <;> simp_all [participantFine, track, RecordAct.breach, liab76]

theorem fine76_boundary :
    fineAllows (liab76 false).fine 19999 = some false ∧
    fineAllows (liab76 false).fine 20000 = some true ∧
    fineAllows (liab76 false).fine 100000 = some true ∧
    fineAllows (liab76 false).fine 100001 = some false := by decide

/-! ## GPL-078 against GPL-077: agency bar is discretionary, supplier bar is not -/

/-- GPL-078: for an agency's violation in its agency business, a bar of one to three
years may be imposed. `none`: no bar. -/
@[legal_model] def bar78Allows (who : Participant) (inAgencyBusiness : Bool) : Option Nat → Bool
  | none => true
  | some y => decide (who = .agency) && inAgencyBusiness && exclusionYears.permits y

/-- GPL-077: a supplier is barred for one to three years; no bar is not an option. -/
@[legal_model] def bar77Allows : Option Nat → Bool
  | none => false
  | some y => exclusionYears.permits y

/-- GPL-078: the fine is set "按照有关法律规定" (other legislation), criminal liability
if a crime. -/
@[legal_model] def liab78 (crime : Bool) : Liab := ⟨false, false, .consultOtherRules, [], false, crime⟩

theorem bar78_discretionary (w : Participant) (b : Bool) :
    bar78Allows w b none = true ∧ bar77Allows none = false := by
  simp [bar78Allows, bar77Allows]

theorem bar78_iff (w : Participant) (b : Bool) (y : Nat) :
    bar78Allows w b (some y) = true ↔ w = .agency ∧ b = true ∧ 1 ≤ y ∧ y ≤ 3 := by
  simp [bar78Allows, exclusionYears, Band.permits, and_assoc] <;> grind

/-- Reverse check: a purchaser cannot be barred under GPL-078; four years is too long. -/
theorem bar78_reverse :
    bar78Allows .buyer true (some 1) = false ∧ bar78Allows .agency true (some 4) = false ∧
    bar78Allows .agency false (some 2) = false := by decide

theorem bar78_existing (w : Participant) (v : Bool) (b : Band)
    (h : optionalAgencyBar w v = some b) :
    b = exclusionYears ∧ ∀ y, b.permits y = true → bar78Allows w v (some y) = true := by
  unfold optionalAgencyBar at h
  split at h
  · rename_i g
    simp at h
    subst h
    refine ⟨rfl, fun y hy => ?_⟩
    simp [bar78Allows, g.1, g.2, hy]
  · contradiction

theorem fine78_elsewhere (c : Bool) (a : Nat) : fineAllows (liab78 c).fine a = none := rfl

/-! ## GPL-080 and GPR-077: misconduct of oversight staff -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive OversightDuty where
  | inspection | complaintHandling | other
  deriving DecidableEq, Repr

/-- GPL-080: staff of the oversight department, misconduct "在实施监督检查中" →
administrative discipline; criminal liability if a crime. `misconduct` (滥用职权、
玩忽职守、徇私舞弊) is a finding. -/
@[legal_model] def liab80 (d : OversightDuty) (misconduct crime : Bool) : Option Liab :=
  if d = .inspection ∧ misconduct = true then
    some ⟨false, false, .none, [.actor], false, crime⟩
  else none

/-- GPR-077: the finance department (GPL-013: the oversight department) "在履行政府采购
监督管理职责中", any supervisory duty → discipline of the supervisor and other directly
responsible staff; criminal liability for them if a crime. -/
@[legal_model] def liab77 (_ : OversightDuty) (misconduct crime : Bool) : Option Liab :=
  if misconduct then some ⟨false, false, .none, [.supervisor, .otherDirect], false, crime⟩
  else none

theorem liab80_within_77 (d : OversightDuty) (m c : Bool) (l : Liab)
    (h : liab80 d m c = some l) : (liab77 d m c).isSome = true := by
  unfold liab80 at h
  split at h
  · rename_i g; simp [liab77, g.2]
  · contradiction

/-- GPR-077 reaches complaint handling and the supervisor; GPL-080 reaches neither. -/
theorem complaint_only_77 (c : Bool) :
    liab80 .complaintHandling true c = none ∧
    (liab77 .complaintHandling true c).map (fun l => Staff.supervisor ∈ l.disciplined) =
      some true := by
  simp [liab80, liab77]

/-- Criminal liability is added to discipline, never in place of it, and staff are
never fined. -/
theorem staff_route_shape (d : OversightDuty) (m c : Bool) (l : Liab)
    (h : liab80 d m c = some l ∨ liab77 d m c = some l) :
    l.disciplined ≠ [] ∧ l.criminal = c ∧ l.fine = .none := by
  rcases h with h | h
  · unfold liab80 at h; split at h <;> simp_all
    cases h; simp
  · unfold liab77 at h; split at h <;> simp_all
    cases h; simp

/-- GPL-081 overdue complaint handling (`Contest.overdue_action`) is a GPR-077 case
outside GPL-080. -/
theorem overdue_complaint_route (cal : Calendar) (received today d : Nat)
    (sp : List Interval) (h : due cal received .decision sp = some d) (late : d < today) :
    lateComplaintAction cal received today sp none = some .staffDiscipline ∧
    liab80 .complaintHandling true false = none ∧
    (liab77 .complaintHandling true false).isSome = true :=
  ⟨overdue_action cal received today d sp h late, by simp [liab80], by simp [liab77]⟩

/-! ## GPL-082 with GPL-066: assessment of centres -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Assess where
  | falseStatement | noPeriodic | noPublication | centreMisreport
  deriving DecidableEq, Repr

@[legal_model] structure Effect82 where
  correct : Bool
  notifyHead : Bool
  disciplineDirect : Bool
  fine : Option Band
  notifyCentre : Bool
  revoke : Bool
  deriving DecidableEq, Repr

/-- GPL-082 para. 1: the oversight department's false or concealing assessment, or no
periodic assessment / no publication of results (GPL-066) → 及时纠正, its head notified
by the superior or supervisory organ, directly responsible staff disciplined.
Para. 2: a centre misreporting in the assessment → fine 2万–20万 and 通报; if serious,
its agency qualification is withdrawn. -/
@[legal_model] def effect82 : Assess → Bool → Effect82
  | .centreMisreport, serious => ⟨false, false, false, some ⟨20000, 200000⟩, true, serious⟩
  | _, _ => ⟨true, true, true, none, false, false⟩

theorem fine82_only_centre (a : Assess) (s : Bool) :
    (effect82 a s).fine.isSome = true ↔ a = .centreMisreport := by
  cases a <;> simp [effect82]

theorem revoke82_gate (a : Assess) (s : Bool) :
    (effect82 a s).revoke = true ↔ a = .centreMisreport ∧ s = true := by
  cases a <;> simp [effect82]

theorem effect82_existing (r s c : Bool) :
    publicAction .centerMisreport r s c =
      .fineNotify ((effect82 .centreMisreport s).fine.getD ⟨0, 0⟩)
        (effect82 .centreMisreport s).revoke := by
  simp [publicAction, effect82]

theorem fine82_boundary :
    (⟨20000, 200000⟩ : Band).permits 19999 = false ∧ (⟨20000, 200000⟩ : Band).permits 20000 ∧
    (⟨20000, 200000⟩ : Band).permits 200000 ∧ (⟨20000, 200000⟩ : Band).permits 200001 = false := by
  decide

/-! ## GPL-083 with GPL-005: obstructing market entry -/

/-- GPL-083: anyone obstructing or limiting suppliers' entry to a local or sector
market (GPL-005) is ordered to correct within a period; discipline only for refusing to
correct. `deadline`: last day of the ordered period (none: no order yet);
`correctedOn`: day of correction; `refusalFound`: the finding "拒不改正". -/
@[legal_model] def discipline83 (deadline correctedOn : Option Nat) (today : Nat) (refusalFound : Bool) :
    Bool :=
  match deadline with
  | none => false
  | some d => refusalFound && decide (d < today) && correctedOn.all (d < ·)

theorem discipline83_iff (dl c : Option Nat) (t : Nat) (r : Bool) :
    discipline83 dl c t r = true ↔
      ∃ d, dl = some d ∧ r = true ∧ d < t ∧ ∀ x, c = some x → d < x := by
  cases dl <;> cases c <;> simp [discipline83, and_assoc]

theorem timely_correction83 (d x t : Nat) (r : Bool) (h : x ≤ d) :
    discipline83 (some d) (some x) t r = false := by
  have : ¬ d < x := by omega
  simp [discipline83, this]

theorem no_discipline_within_period (d t : Nat) (c : Option Nat) (r : Bool) (h : t ≤ d) :
    discipline83 (some d) c t r = false := by
  have : ¬ d < t := by omega
  simp [discipline83, this]

theorem discipline83_reverse :
    discipline83 (some 10) none 11 true = true ∧ discipline83 none none 11 true = false := by
  decide

/-- Agrees with `Contest.publicAction .marketBarrier` once refusal is established. -/
theorem discipline83_existing (d t : Nat) (h : d < t) :
    publicAction .marketBarrier (discipline83 (some d) none t true) false false =
      .correctAndDiscipline := by
  simp [discipline83, h, publicAction]

/-! ## GPR-068 item (八) with GPR-052 and GPL-053: overdue answers -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Query where
  | inquiry | challenge
  deriving DecidableEq, Repr

/-- GPR-052: an inquiry is answered within 3 working days; GPL-053 / MOF94-013: a
challenge within 7 working days of receipt. -/
@[legal_model] def Query.task : Query → Task
  | .inquiry => .inquiry
  | .challenge => .reply

/-- GPR-068(八) "逾期未作处理". `replied`: day of the answer. An answer after the last
day counts as overdue. `none`: the calendar is too short to know the last day. -/
@[legal_model] def overdue (cal : Calendar) (q : Query) (received today : Nat) (replied : Option Nat) :
    Option Bool :=
  (due cal received q.task).map fun d =>
    match replied with
    | some r => decide (d < r)
    | none => decide (d < today)

theorem reply_on_last_day (cal : Calendar) (q : Query) (rec today d : Nat)
    (h : due cal rec q.task = some d) : overdue cal q rec today (some d) = some false := by
  simp [overdue, h]

theorem silence_after_last_day (cal : Calendar) (q : Query) (rec today d : Nat)
    (h : due cal rec q.task = some d) (late : d < today) :
    overdue cal q rec today none = some true := by
  simp [overdue, h, late]

theorem silence_within_period (cal : Calendar) (q : Query) (rec today d : Nat)
    (h : due cal rec q.task = some d) (early : today ≤ d) :
    overdue cal q rec today none = some false := by
  have : ¬ d < today := by omega
  simp [overdue, h, this]

/-- Worked check on ten working days from day 0: inquiry last day 3, challenge 7. -/
theorem overdue_example :
    overdue (List.replicate 12 true) .inquiry 0 4 none = some true ∧
    overdue (List.replicate 12 true) .challenge 0 4 none = some false ∧
    overdue (List.replicate 12 true) .challenge 0 9 (some 7) = some false := by
  decide

/-- GPR-068 sends its items to GPL-071 (both purchaser and agency) and GPL-078 (agency
only): only an agency can be barred. -/
theorem reg68_bar_agency_only (b : Bool) (y : Nat) :
    bar78Allows .buyer b (some y) = false ∧
    (liab71 .buyer).isSome = true ∧ (liab71 .agency).isSome = true := by
  simp [bar78Allows, liab71]

/-- The existing `Contest.officeEffect` for GPR-068 carries the GPR-066 cap for every
office. -/
theorem reg68_cap_existing (role : Office) (g : Nat) (s c : Bool) :
    (officeEffect role .lateReply g s c).map OfficeEffect.fine = some (.optionalCap 100000) := by
  simp [officeEffect, source]

/-! ## GPR-070 with GPR-009: conflict of interest not recused -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Kin where
  | spouse | lineal | collateral (generations : Nat) | closeInLaw
  deriving DecidableEq, Repr

/-- GPR-009(一)–(五). `ended`: yyyymmdd day the tie ended (none: still in place at the
start of the purchase). `kinOfRepresentative`: kinship with the supplier's legal
representative or person in charge. `other`: the finding under item (五). -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Tie where
  | employment (ended : Option Nat) | officer (ended : Option Nat)
  | controller (ended : Option Nat) | kinOfRepresentative (k : Kin) | other (found : Bool)
  deriving DecidableEq, Repr

/-- "参加采购活动前3年内": the tie existed at some time in the three years before
`startYMD`. -/
@[legal_model] def withinThreeYears (startYMD : Nat) : Option Nat → Bool
  | none => true
  | some e => decide (startYMD ≤ e + 30000)

/-- GPR-009(四): spouse, lineal relatives, collateral relatives within three generations,
close in-laws. -/
@[legal_model] def Kin.listed : Kin → Bool
  | .collateral g => decide (g ≤ 3)
  | _ => true

@[legal_model] def Tie.listed (startYMD : Nat) : Tie → Bool
  | .employment e | .officer e | .controller e => withinThreeYears startYMD e
  | .kinOfRepresentative k => k.listed
  | .other f => f

/-- GPR-070: a purchasing staff member with a GPR-009 tie who does not recuse → warning
and a fine of 2000–20000 yuan ("并处", mandatory). Result: the fine band, or none. -/
@[legal_model] def fine70 (startYMD : Nat) (ties : List Tie) (recused : Bool) : Option Band :=
  if ties.any (Tie.listed startYMD) && !recused then some ⟨2000, 20000⟩ else none

theorem old_tie_not_listed (s e : Nat) (h : e + 30000 < s) :
    Tie.listed s (.employment (some e)) = false ∧ Tie.listed s (.officer (some e)) = false ∧
    Tie.listed s (.controller (some e)) = false := by
  have : ¬ s ≤ e + 30000 := by omega
  simp [Tie.listed, withinThreeYears, this]

theorem three_year_boundary :
    Tie.listed 20260301 (.employment (some 20230301)) = true ∧
    Tie.listed 20260302 (.employment (some 20230301)) = false := by decide

theorem collateral_cutoff (s : Nat) :
    Tie.listed s (.kinOfRepresentative (.collateral 3)) = true ∧
    Tie.listed s (.kinOfRepresentative (.collateral 4)) = false := by
  simp [Tie.listed, Kin.listed]

theorem fine70_iff (s : Nat) (ts : List Tie) (r : Bool) :
    fine70 s ts r = some ⟨2000, 20000⟩ ↔ (∃ t ∈ ts, Tie.listed s t = true) ∧ r = false := by
  simp only [fine70, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true']
  split <;> simp_all
  assumption

theorem recusal_clears (s : Nat) (ts : List Tie) : fine70 s ts true = none := by
  simp [fine70]

/-- The GPR-070 fine is mandatory (zero is outside the band), unlike GPL-071's optional
fine where zero is allowed. -/
theorem fine70_mandatory (s : Nat) (ts : List Tie) (r : Bool) (b : Band)
    (h : fine70 s ts r = some b) :
    b.permits 0 = false ∧ b.permits 2000 = true ∧ b.permits 20000 = true ∧
    b.permits 20001 = false ∧ fineAllows (.optionalCap 100000) 0 = some true := by
  unfold fine70 at h
  split at h <;> simp_all
  subst h; decide

theorem fine70_existing (s : Nat) (ts : List Tie) (r : Bool) (b : Band)
    (h : fine70 s ts r = some b) (x y z : Bool) :
    publicAction (.purchasingConflict false) x y z = .warnFine b := by
  unfold fine70 at h
  split at h <;> simp_all
  subst h; simp [publicAction]

/-! ## MOF87-077 with MOF87-068: purchaser's tender breaches -/

/-- MOF87-068: the purchaser determines the winner within 5 working days of receiving
the evaluation report; a purchaser organising the tender itself, within 5 working days
after evaluation ends. `start`: that receipt / end day. -/
@[legal_model] def awardDue (cal : Calendar) (start : Nat) : Option Nat := (available cal start [] false)[4]?

/-- MOF87-077(三) "未在规定时间内确定中标人". The deemed award of MOF87-068 last sentence
does not cure the lateness. -/
@[legal_model] def lateAward (cal : Calendar) (start today : Nat) (determined : Option Nat) : Option Bool :=
  (awardDue cal start).map fun d =>
    match determined with
    | some r => decide (d < r)
    | none => decide (d < today)

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Item87 where
  | noDemand | gift | late | unreasonableCondition
  deriving DecidableEq, Repr

@[legal_model] def Item87.conduct : Item87 → Conduct
  | .noDemand => .defectiveDemand
  | .gift => .benefit
  | .late => .lateAward
  | .unreasonableCondition => .unreasonableSigning

@[legal_model] structure Gated where
  correct : Bool
  warn : Bool
  discipline : Bool
  notify : Bool
  referral : Bool
  deriving DecidableEq, Repr

/-- MOF87-077: 责令限期改正; if serious, warning, discipline and 通报; if a crime is
suspected, referral to the judicial organs. -/
@[legal_model] def effect87 (serious suspected : Bool) : Gated := ⟨true, serious, serious, serious, suspected⟩

theorem award_due_after (cal : Calendar) (s d : Nat) (h : awardDue cal s = some d) :
    s < d ∧ cal[d]?.getD false = true := by
  have hm := List.mem_of_getElem? h
  obtain ⟨_, b, c, _⟩ := (available_iff ..).mp hm
  exact ⟨b, c⟩

theorem award_on_fifth_day (cal : Calendar) (s t d : Nat) (h : awardDue cal s = some d) :
    lateAward cal s t (some d) = some false := by simp [lateAward, h]

theorem award_example :
    lateAward (List.replicate 9 true) 0 7 none = some true ∧
    lateAward (List.replicate 9 true) 0 5 none = some false ∧
    lateAward ([true, true, false, false] ++ List.replicate 6 true) 0 7 none = some false := by
  decide

theorem warn87_needs_serious (s c : Bool) : (effect87 s c).warn = true ↔ s = true := by
  simp [effect87]

/-- Agrees with `Contest.officeEffect`; only the purchaser is the addressee. -/
theorem effect87_existing (i : Item87) (g : Nat) (s c : Bool) :
    (officeEffect .buyer i.conduct g s c).map (fun e => (e.correct, e.warn, e.referral)) =
      some ((effect87 s c).correct, (effect87 s c).warn, (effect87 s c).referral) ∧
    officeEffect .agent i.conduct g s c = none := by
  cases i <;> simp [officeEffect, source, Item87.conduct, effect87]

/-- Contrast: GPR-067 warns the purchaser unconditionally. -/
theorem reg67_warns_always (g : Nat) (c : Bool) :
    (officeEffect .buyer .noPlan g false c).map OfficeEffect.warn = some true ∧
    (effect87 false c).warn = false := by
  simp [officeEffect, source, effect87]

/-! ## MOF94-036 with MOF94-010/013/042 -/

/-- MOF94-010 / MOF94-042: a challenge letter sent (交邮 counts) inside the 7 working
days counted from `origin` (statutory 应知 day). `_earliest` is kept for callers and no
longer used: a letter sent before the statutory day (e.g. during the notice period) is
within "法定质疑期内" too (same fix as `Contest.Objection.inTime`, review3 r5 #1); before,
it was `some false`, so its refusal looked lawful under MOF94-036(一). -/
@[legal_model] def sentInPeriod (cal : Calendar) (origin _earliest : Nat) (f : Filing) : Option Bool :=
  (due cal origin .challenge).map fun e => postBy 0 e f

/-- MOF94-036 items: (一) refusing a letter sent within the period; (二) no answer, or an
answer plainly contrary to facts, "并不能作出合理说明"; (三) refusing to cooperate with
the complaint handling. Whether the qualifier "并不能作出合理说明" also governs
"不予答复" is unsettled (review report 09-01 #3): by default (律师清单第27条) it does, so an
explained non-answer is outside item (二); see `Qualifier36` for the other readings. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Item36 where
  | refusedLetter (inPeriod : Bool) | noReply (explained : Bool)
  | contraryReply (explained : Bool) | noCooperation
  deriving DecidableEq, Repr

/-- 第36条第（二）项"并不能作出合理说明"管到哪里。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Qualifier36 where
  /-- 管"不予答复"和"答复与事实明显不符"两种情形。 -/
  | both
  /-- 旧做法：能说明理由的不答复交人工核（`none`）。 -/
  | review
  /-- 只管"答复与事实明显不符"，不答复一律触发。 -/
  | contraryOnly
  deriving DecidableEq, Repr

-- 建议口径（律师清单第27条，待律师确认）："并不能作出合理说明"同时管"不予答复"：不答复但能作出合理说明的，不适用第36条第（二）项（限定语在"或者"连接的两种情形之后；不利后果从严解释）；另一读法：`trigger36 … .contraryOnly`（不答复一律适用）或 `.review`（交人工核）
@[legal_model] def trigger36 (i : Item36) (q : Qualifier36 := .both) : Option Bool :=
  match i with
  | .refusedLetter p => some p
  | .noReply e =>
    if e then (match q with | .both => some false | .review => none | .contraryOnly => some true)
    else some true
  | .contraryReply e => some !e
  | .noCooperation => some true

/-- MOF94-036 consequence: 责令限期改正; if serious, warning, discipline and 通报. -/
@[legal_model] def effect36 (serious : Bool) : Gated := ⟨true, serious, serious, serious, false⟩

-- 建议口径（律师清单第27条，待律师确认）：能作出合理说明的不答复不适用第36条第（二）项；另一读法：`unanswered36 … .contraryOnly` / `.review`
/-- "不予答复" from the calendar: no answer by the 7th working day. A late answer is
left to review (whether it is "不予答复" is not settled). -/
@[legal_model] def unanswered36 (cal : Calendar) (received today : Nat) (replied : Option Nat)
    (explained : Bool) (q : Qualifier36 := .both) : Option Bool :=
  match overdue cal .challenge received today replied, replied with
  | none, _ => none
  | some false, _ => some false
  | some true, none => trigger36 (.noReply explained) q
  | some true, some _ => none

theorem late_letter_refusable (cal : Calendar) (o a e : Nat) (f : Filing)
    (h : due cal o .challenge = some e) (late : e < f.day) :
    sentInPeriod cal o a f = some false := by
  have : ¬ f.day ≤ e := by omega
  simp [sentInPeriod, h, postBy, this]

/-- MOF94-042: posted on the last day, arriving later, is in time. -/
theorem posted_last_day (cal : Calendar) (o a e r : Nat) (h : due cal o .challenge = some e)
    (_ha : a ≤ e) (hr : e ≤ r) : sentInPeriod cal o a ⟨r, some e⟩ = some true := by
  simp [sentInPeriod, h, postBy, Filing.day, hr]

/-- A letter sent before the statutory day is inside the period (cannot be refused). -/
theorem early_letter_in_period (cal : Calendar) (o a e : Nat) (f : Filing)
    (h : due cal o .challenge = some e) (early : f.day ≤ o) (post : f.day ≤ f.received) :
    sentInPeriod cal o a f = some true := by
  have := (due_after_start h).1
  have : f.day ≤ e := by omega
  simp [sentInPeriod, h, postBy, this, post]

theorem refusal36_iff (p : Bool) : trigger36 (.refusedLetter p) = some true ↔ p = true := by
  cases p <;> simp [trigger36]

theorem silence_triggers36 (cal : Calendar) (rec today d : Nat)
    (h : due cal rec .reply = some d) (late : d < today) :
    unanswered36 cal rec today none false = some true := by
  have := silence_after_last_day cal .challenge rec today d h late
  simp [unanswered36, this, trigger36]

/-- `Contest.source` has no explanation input: its `.noReply` is a non-answer without a
reasonable explanation and goes to MOF94-036. An explained non-answer is outside item (二)
under the default reading (律师清单第27条) and left to review under `.review`. -/
theorem existing36_ignores_explanation :
    source .noReply = .complaint36 ∧ trigger36 (.noReply true) = some false ∧
      trigger36 (.noReply true) .review = none := by decide

theorem warn36_needs_serious (s : Bool) : (effect36 s).warn = true ↔ s = true := by
  simp [effect36]

/-- Overlap: an unanswered challenge is both GPR-068(八) → GPL-071 (warning without a
seriousness condition) and MOF94-036(二) (warning only if serious). For a non-serious
case the regulation requires a warning that the MOF order withholds. -/
theorem unanswered_two_routes (cal : Calendar) (rec today d : Nat)
    (h : due cal rec .reply = some d) (late : d < today) :
    overdue cal .challenge rec today none = some true ∧
    unanswered36 cal rec today none false = some true ∧
    (liab71 .buyer).map Liab.warn = some true ∧ (effect36 false).warn = false :=
  ⟨silence_after_last_day cal .challenge rec today d h late,
   silence_triggers36 cal rec today d h late, by simp [liab71], rfl⟩

/-- Which route sets the warning for an unanswered challenge (律师核对清单第52条):
`reg68` = GPR-068(八) → GPL-071 (warning whatever the seriousness); `order36` = MOF94-036
(warning only if serious). -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Unanswered52 where
  | reg68 | order36
  deriving DecidableEq, Repr

/-- Whether the purchaser is warned for a challenge not answered in time.
`reg68`: GPR-068(八) "对…质疑逾期未作处理" → GPL-071 warning; the test is `overdue` alone
(no answer by the 7th working day, or an answer after it), with no "合理说明" or seriousness
condition, so `explained` and `serious` are ignored. `order36`: MOF94-036(二) — `unanswered36`
(with its "并不能作出合理说明" qualifier, 律师清单第27条) and a warning only if serious.
`none` when the calendar cannot settle the last day (or, under `order36`, a late answer).
Fix of review3 r5 #2 / r7 #1: the `reg68` route used to go through `unanswered36` first, so an
explained silence (`some false`) and a late answer (`none`) escaped the warning. -/
-- 建议口径（律师清单第52条，待律师确认）：采购人对质疑逾期未作处理（期满不答复，或期满后才答复）一律警告，不问情节、不问能否作出合理说明，走条例第68条（八）转法第71条（上位法：行政法规和法律都没有"情节严重""不能作出合理说明"这类条件，94号令第36条不能把警告收窄）；另一读法：`route := .order36`
@[legal_model] def unansweredWarn (cal : Calendar) (received today : Nat) (replied : Option Nat)
    (explained serious : Bool) (route : Unanswered52 := .reg68) : Option Bool :=
  match route with
  | .reg68 => (overdue cal .challenge received today replied).map fun o =>
      o && ((liab71 .buyer).map Liab.warn).getD false
  | .order36 => (unanswered36 cal received today replied explained).map fun u =>
      u && (effect36 serious).warn

/-- Default route (GPR-068(八)): warned exactly when the challenge is overdue, whatever the
explanation or seriousness. -/
theorem reg68_warn_iff_overdue (cal : Calendar) (rec today : Nat) (r : Option Nat)
    (e s : Bool) : unansweredWarn cal rec today r e s = overdue cal .challenge rec today r := by
  simp only [unansweredWarn, liab71]
  cases overdue cal .challenge rec today r <;> simp

/-- Reverse check (review3 r5 #2, r7 #1), challenge received day 0, last answer day 7 on an
all-working-day calendar: an explained silence and an answer on day 15 are both overdue and
warned under the default route (before the fix: `some false` and `none`); under `order36`
the explained silence is not warned and the late answer is left open. -/
theorem reg68_explained_and_late_warned :
    unansweredWarn (List.replicate 30 true) 0 20 none true false = some true ∧
    unansweredWarn (List.replicate 30 true) 0 20 (some 15) false false = some true ∧
    unansweredWarn (List.replicate 30 true) 0 20 (some 7) false false = some false ∧
    unansweredWarn (List.replicate 30 true) 0 20 none true true .order36 = some false ∧
    unansweredWarn (List.replicate 30 true) 0 20 (some 15) false true .order36 = none := by
  decide

/-! ## MOF94-039: letters in Chinese -/

theorem foreign_letter_incomplete (l : Letter) (h : l.inChinese = false) :
    l.complete = false := by
  simp [Letter.complete, h]

/-- A challenge letter not in Chinese never reaches `.proceed` (it goes to review, not
refusal: MOF94-013 forbids refusing a timely letter). -/
theorem foreign_challenge_not_proceed (cal : Calendar) (x : Objection)
    (h : x.letter.inChinese = false) : challenge cal x ≠ .proceed := by
  intro p
  have := (challenge_gate p).2.2
  obtain ⟨_, _, _, ok⟩ := this
  simp [foreign_letter_incomplete _ h] at ok

/-- A complaint letter not in Chinese is never accepted as it stands. -/
theorem foreign_complaint_not_accepted (z : Complaint) (c : Cure)
    (h : z.letter.inChinese = false) : examine z c ≠ .accept := by
  have paper : z.paper = false := by simp [Complaint.paper, foreign_letter_incomplete _ h]
  unfold examine
  split
  · simp
  · simp only [paper, Bool.not_false, Bool.true_or, ne_eq]
    split <;> (try simp) <;> split <;> (try simp) <;> split <;> simp_all

/-! ## MOF94-002 with MOF94-045: which steps order 94 governs -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Step94 where
  | inquiry | challenge | reply | complaint | handling
  deriving DecidableEq, Repr

/-- MOF94-002: the order governs raising and answering challenges and filing and
handling complaints; inquiries (询问, GPL-051 / GPR-052) are outside it. MOF94-045: in
force from 2018-03-01 (`Contest.order94InForce`). -/
@[legal_model] def under94 (s : Step94) (dateYMD : Nat) : Bool :=
  decide (s ≠ .inquiry) && order94InForce dateYMD

theorem under94_iff (s : Step94) (d : Nat) :
    under94 s d = true ↔ s ≠ .inquiry ∧ 20180301 ≤ d := by
  simp [under94, order94InForce]

/-- An overdue inquiry is a GPR-068(八) case only; MOF94-036 cannot ground it. -/
theorem inquiry_only_reg68 (cal : Calendar) (rec today d date : Nat)
    (h : due cal rec .inquiry = some d) (late : d < today) :
    overdue cal .inquiry rec today none = some true ∧ under94 .inquiry date = false ∧
    (liab71 .buyer).isSome = true :=
  ⟨silence_after_last_day cal .inquiry rec today d h late, by simp [under94],
   by simp [liab71]⟩

end RuleGauge.Formal.ContestCore

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Formal.ContestCore

@[legal_model] def breach60Terms : CnLaw.LegalModel (List RuleGauge.Formal.ContestCore.Breach60) :=
  ⟨{ source := ⟨⟨.registered "cn_05_032", "2014-08-31", 60, "条文"⟩,
      "第六十条政府采购监督管理部门不得设置集中采购机构，不得参与政府采购项目的采购活动。采购代理机构与行政机关不得存在隶属关系或者其他利益关系。"⟩
     methods := [.literal, .systematic]
     conclusion := "区分监督管理部门的设置和参与禁令、代理机构与行政机关的关系。"
     scopeNote := "GPL-060，仅列举下表所对应的原文术语。" },
   [.oversightFoundedCentre, .oversightTookPart, .agencySubordinate, .agencyInterest]⟩

@[legal_model] def breach60TermsMapping : CnLaw.LegalModel.EnumerationMapping breach60Terms where
  entries := [
    ("不得设置集中采购机构", [.oversightFoundedCentre]),
    ("不得参与政府采购项目的采购活动", [.oversightTookPart]),
    ("隶属关系", [.agencySubordinate]),
    ("其他利益关系", [.agencyInterest])]

@[legal_model] def item71Terms : CnLaw.LegalModel (List RuleGauge.Formal.ContestCore.Item71) :=
  ⟨{ source := ⟨⟨.registered "cn_05_032", "2014-08-31", 71, "条文"⟩,
      "第七十一条采购人、采购代理机构有下列情形之一的，责令限期改正，给予警告，可以并处罚款，对直接负责的主管人员和其他直接责任人员，由其行政主管部门或者有关机关给予处分，并予通报：（一）应当采用公开招标方式而擅自采用其他方式采购的；（二）擅自提高采购标准的；（三）以不合理的条件对供应商实行差别待遇或者歧视待遇的；（四）在招标采购过程中与投标人进行协商谈判的；（五）中标、成交通知书发出后不与中标、成交供应商签订采购合同的；（六）拒绝有关部门依法实施监督检查的。"⟩
     methods := [.literal, .systematic]
     conclusion := "六项违法事由以输入事实为前提，具体处分及罚款裁量另行认定。"
     scopeNote := "GPL-071，仅列举下表所对应的原文术语。" },
   [.unauthorizedMethod, .raisedStandard, .discrimination, .negotiation, .noContractAfterNotice, .refusedInspection]⟩

@[legal_model] def item71TermsMapping : CnLaw.LegalModel.EnumerationMapping item71Terms where
  entries := [
    ("擅自采用其他方式", [.unauthorizedMethod]),
    ("擅自提高采购标准", [.raisedStandard]),
    ("差别待遇或者歧视待遇", [.discrimination]),
    ("协商谈判", [.negotiation]),
    ("不与中标、成交供应商签订采购合同", [.noContractAfterNotice]),
    ("拒绝有关部门依法实施监督检查", [.refusedInspection])]

@[legal_model] def recordActTerms : CnLaw.LegalModel (List RuleGauge.Formal.ContestCore.RecordAct) :=
  ⟨{ source := ⟨⟨.registered "cn_05_032", "2014-08-31", 76, "条文"⟩,
      "第七十六条采购人、采购代理机构违反本法规定隐匿、销毁应当保存的采购文件或者伪造、变造采购文件的，由政府采购监督管理部门处以二万元以上十万元以下的罚款，对其直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal, .systematic]
     conclusion := "保存义务与伪造变造分开。类别本身不认定行为、损害或责任。"
     scopeNote := "GPL-076，仅列举下表所对应的原文术语。" },
   [.hide, .destroy, .forge, .alter]⟩

@[legal_model] def recordActTermsMapping : CnLaw.LegalModel.EnumerationMapping recordActTerms where
  entries := [
    ("隐匿", [.hide]),
    ("销毁", [.destroy]),
    ("伪造", [.forge]),
    ("变造", [.alter])]

@[legal_model] def ruleGPL071 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 71, "条文"⟩,
      "采购人、采购代理机构有下列情形之一的，责令限期改正，给予警告，可以并处罚款，对直接负责的主管人员和其他直接责任人员，由其行政主管部门或者有关机关给予处分，并予通报：（一）应当采用公开招标方式而擅自采用其他方式采购的；（二）擅自提高采购标准的；（三）以不合理的条件对供应商实行差别待遇或者歧视待遇的；（四）在招标采购过程中与投标人进行协商谈判的；（五）中标、成交通知书发出后不与中标、成交供应商签订采购合同的；（六）拒绝有关部门依法实施监督检查的。"⟩
    methods := [.literal, .systematic]
    conclusion := "六项情形→限期改正、警告(无情节门槛)、可并处10万元以下罚款(实施条例第66条)、两类责任人员处分、通报"
    scopeNote := "仅剩判断：六项事实、条件是否“不合理”、提高标准是否“擅自”、未签合同由哪一方拒签、哪些日子是法定休假日（外部日历）；处分由行政主管部门决定；影响结果的处理见第73条(Remedy)；第（五）项30日按民法典第201、203、204条（ https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250312_1958939.html ）末日逢法定休假日顺延（unsigned71Rolled）；已有 Deepen/ContestLaw unsigned71 未顺延，见 unsigned71_holiday_fix"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 75, "条文"⟩,
      "采购人未依法公布政府采购项目的采购标准和采购结果的，责令改正，对直接负责的主管人员依法给予处分。"⟩, .relatedProvision, "采购标准始终须公开；结果在采购活动完成后公布(第63条)；后果仅改正和主管人员处分"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 76, "条文"⟩,
      "采购人、采购代理机构违反本法规定隐匿、销毁应当保存的采购文件或者伪造、变造采购文件的，由政府采购监督管理部门处以二万元以上十万元以下的罚款，对其直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪的，依法追究刑事责任。"⟩, .relatedProvision, "隐匿销毁限于15年保存期内(第42条)，伪造变造不限期；2万至10万元罚款不因犯罪而免"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 78, "条文"⟩,
      "采购代理机构在代理政府采购业务中有违法行为的，按照有关法律规定处以罚款，可以在一至三年内禁止其代理政府采购业务，构成犯罪的，依法追究刑事责任。"⟩, .relatedProvision, "代理机构1至3年禁业为可选(对比第77条供应商必禁)；限代理业务中的违法"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 70, "条文"⟩,
      "采购人员与供应商有利害关系而不依法回避的，由财政部门给予警告，并处2000元以上2万元以下的罚款。"⟩, .companionNorm, "第9条前四项利害关系(3年窗口、三代旁系)且未回避→警告并处2000至2万元(必罚)"⟩] }
  (
    @RuleGauge.Formal.ContestCore.fineAllows,
    @RuleGauge.Formal.ContestCore.Item71.breach,
    @RuleGauge.Formal.ContestCore.liab71)

@[legal_model] def ruleGPL060 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 60, "条文"⟩,
      "政府采购监督管理部门不得设置集中采购机构，不得参与政府采购项目的采购活动。采购代理机构与行政机关不得存在隶属关系或者其他利益关系。"⟩
    methods := [.literal, .systematic]
    conclusion := "监管部门不设集中采购机构不参与采购；代理机构不隶属行政机关；与实施条例第12条设立主体(设区的市级以上政府)衔接"
    scopeNote := "仅剩判断：代理机构与行政机关是否存在“其他利益关系”、监管部门的行为是否属“参与采购活动”；县级政府设立中心不触本条但违实施条例第12条(定理county_centre_only_reg12)" }
  (
    @RuleGauge.Formal.ContestCore.founderLawful,
    @RuleGauge.Formal.ContestCore.breaches60)

@[legal_model] def ruleGPL070 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 70, "条文"⟩,
      "任何单位和个人对政府采购活动中的违法行为，有权控告和检举，有关部门、机关应当依照各自职责及时处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "任何单位个人可控告检举；对比质疑须供应商主张自身受损、投诉须先质疑"
    scopeNote := "仅剩判断：“及时处理”（法未定期限）、各部门职责划分（外部输入）" }
  @RuleGauge.Formal.ContestCore.channels

@[legal_model] def ruleGPL063 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 63, "条文"⟩,
      "政府采购项目的采购标准应当公开。采用本法规定的采购方式的，采购人在采购活动完成后，应当将采购结果予以公布。"⟩
    methods := [.literal, .systematic]
    conclusion := "标准公开；结果在采购活动完成后公布，与条例第43条两个工作日公告衔接"
    scopeNote := "仅剩判断：采购活动何时算“完成”（法未定义）、采购标准的范围、是否属第85条不适用本法的采购；条例第43条2个工作日公告期可早于“完成”（result43_before_completion），同一未公布行为另触条例第68条(二)→法第71条（result_two_sanctions63）"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 75, "条文"⟩,
      "采购人未依法公布政府采购项目的采购标准和采购结果的，责令改正，对直接负责的主管人员依法给予处分。"⟩, .relatedProvision, "采购标准始终须公开；结果在采购活动完成后公布(第63条)；后果仅改正和主管人员处分"⟩] }
  @RuleGauge.Formal.ContestCore.breach75

@[legal_model] def ruleGPL075 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 75, "条文"⟩,
      "采购人未依法公布政府采购项目的采购标准和采购结果的，责令改正，对直接负责的主管人员依法给予处分。"⟩
    methods := [.literal, .systematic]
    conclusion := "采购标准始终须公开；结果在采购活动完成后公布(第63条)；后果仅改正和主管人员处分"
    scopeNote := "仅剩判断：采购活动何时“完成”、公布媒体是否为指定媒体；结果公告时限按条例第43条（resultLate43），同一行为另触条例第68条(二)→法第71条，处罚更重（result_two_sanctions63）；现有publicAction未区分活动是否完成(定理existing75_ignores_completion)" }
  @RuleGauge.Formal.ContestCore.liab75

@[legal_model] def ruleGPL076 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 76, "条文"⟩,
      "采购人、采购代理机构违反本法规定隐匿、销毁应当保存的采购文件或者伪造、变造采购文件的，由政府采购监督管理部门处以二万元以上十万元以下的罚款，对其直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪的，依法追究刑事责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "隐匿销毁限于15年保存期内(第42条)，伪造变造不限期；2万至10万元罚款不因犯罪而免"
    scopeNote := "仅剩判断：材料是否属“采购文件”（第42条列举以“其他有关文件、资料”收尾）、是否构成犯罪" }
  (
    @RuleGauge.Formal.ContestCore.RecordAct.breach,
    @RuleGauge.Formal.ContestCore.keepDuty,
    @RuleGauge.Formal.ContestCore.breach76,
    @RuleGauge.Formal.ContestCore.liab76)

@[legal_model] def ruleGPL078 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 78, "条文"⟩,
      "采购代理机构在代理政府采购业务中有违法行为的，按照有关法律规定处以罚款，可以在一至三年内禁止其代理政府采购业务，构成犯罪的，依法追究刑事责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "代理机构1至3年禁业为可选(对比第77条供应商必禁)；限代理业务中的违法"
    scopeNote := "仅剩判断：违法是否发生在代理业务中、是否构成犯罪、是否禁业及年限的裁量；罚款依其他规定：条例第68条事项上限10万、87号令第78条事项上限3万或1万（agency_two_caps78）" }
  (
    @RuleGauge.Formal.ContestCore.bar78Allows,
    @RuleGauge.Formal.ContestCore.bar77Allows,
    @RuleGauge.Formal.ContestCore.liab78)

@[legal_model] def ruleGPL080 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 80, "条文"⟩,
      "政府采购监督管理部门的工作人员在实施监督检查中违反本法规定滥用职权，玩忽职守，徇私舞弊的，依法给予行政处分；构成犯罪的，依法追究刑事责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "监管部门工作人员在监督检查中违法→行政处分，犯罪另加刑责；不罚款；范围窄于实施条例第77条"
    scopeNote := "仅剩判断：滥用职权、玩忽职守、徇私舞弊及是否构成犯罪的认定" }
  @RuleGauge.Formal.ContestCore.liab80

@[legal_model] def ruleGPR077 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 77, "条文"⟩,
      "财政部门在履行政府采购监督管理职责中违反政府采购法和本条例规定，滥用职权、玩忽职守、徇私舞弊的，对直接负责的主管人员和其他直接责任人员依法给予处分；直接负责的主管人员和其他直接责任人员构成犯罪的，依法追究刑事责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "财政部门履行任何监管职责中违法→主管及直接责任人员处分，犯罪另加刑责；含投诉逾期(法第81条)"
    scopeNote := "仅剩判断：是否滥用职权、玩忽职守、徇私舞弊，是否构成犯罪，谁是直接负责的主管人员和其他直接责任人员" }
  @RuleGauge.Formal.ContestCore.liab77

@[legal_model] def ruleGPL082 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 82, "条文"⟩,
      "政府采购监督管理部门对集中采购机构业绩的考核，有虚假陈述，隐瞒真实情况的，或者不作定期考核和公布考核结果的，应当及时纠正，由其上级机关或者监察机关对其负责人进行通报，并对直接负责的人员依法给予行政处分。集中采购机构在政府采购监督管理部门考核中，虚报业绩，隐瞒真实情况的，处以二万元以上二十万元以下的罚款，并予以通报；情节严重的，取消其代理采购的资格。"⟩
    methods := [.literal, .systematic]
    conclusion := "考核机关不实或不定期考核公布→纠正、通报负责人、处分；中心虚报→2万至20万元罚款和通报，严重取消资格"
    scopeNote := "仅剩判断：考核是否虚假或隐瞒、中心是否虚报业绩、情节是否严重、是否“定期”考核（法未定周期，第66条）" }
  @RuleGauge.Formal.ContestCore.effect82

@[legal_model] def ruleGPL083 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 83, "条文"⟩,
      "任何单位或者个人阻挠和限制供应商进入本地区或者本行业政府采购市场的，责令限期改正；拒不改正的，由该单位、个人的上级行政主管部门或者有关机关给予单位责任人或者个人处分。"⟩
    methods := [.literal, .systematic]
    conclusion := "任何单位个人阻挠市场准入(第5条)→限期改正；期满未改且认定拒不改正才处分"
    scopeNote := "仅剩判断：阻挠限制市场准入的事实、是否“拒不改正”（期满后才改正是否算拒不改正交认定）" }
  @RuleGauge.Formal.ContestCore.discipline83

@[legal_model] def ruleGPR068 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 68, "条文"⟩,
      "采购人、采购代理机构有下列情形之一的，依照政府采购法第七十一条、第七十八条的规定追究法律责任：（一）未依照政府采购法和本条例规定的方式实施采购；（二）未依法在指定的媒体上发布政府采购项目信息；（三）未按照规定执行政府采购政策；（四）违反本条例第十五条的规定导致无法组织对供应商履约情况进行验收或者国家财产遭受损失；（五）未依法从政府采购评审专家库中抽取评审专家；（六）非法干预采购评审活动；（七）采用综合评分法时评审标准中的分值设置未与评审因素的量化指标相对应；（八）对供应商的询问、质疑逾期未作处理；（九）通过对样品进行检测、对供应商进行考察等方式改变评审结果；（十）未按照规定组织对供应商履约情况进行验收。"⟩
    methods := [.literal, .systematic]
    conclusion := "十项转第71、78条；第(八)项询问3个工作日(第52条)、质疑7个工作日(法第53条)按日历算逾期；禁业仅代理机构"
    scopeNote := "仅剩判断：第（一）至（七）、（九）、（十）项的事实定性（如“非法干预”“分值设置未与评审因素的量化指标相对应”）；第（八）项逾期后才答复按逾期处理（文义：期满未处理即成立）；对质疑逾期未作处理一律警告，不问情节、不问能否作出合理说明（unansweredWarn 默认路线，律师清单第52条）" }
  (
    @RuleGauge.Formal.ContestCore.Query.task,
    @RuleGauge.Formal.ContestCore.overdue,
    @RuleGauge.Formal.ContestCore.unansweredWarn)

@[legal_model] def ruleGPR070 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 70, "条文"⟩,
      "采购人员与供应商有利害关系而不依法回避的，由财政部门给予警告，并处2000元以上2万元以下的罚款。"⟩
    methods := [.literal, .systematic]
    conclusion := "第9条前四项利害关系(3年窗口、三代旁系)且未回避→警告并处2000至2万元(必罚)"
    scopeNote := "第9条第(五)项兜底关系与“近姻亲”范围为外部认定" }
  (
    @RuleGauge.Formal.ContestCore.withinThreeYears,
    @RuleGauge.Formal.ContestCore.Kin.listed,
    @RuleGauge.Formal.ContestCore.Tie.listed,
    @RuleGauge.Formal.ContestCore.fine70)

@[legal_model] def ruleMOF87077 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 77, "条文"⟩,
      "采购人有下列情形之一的，由财政部门责令限期改正；情节严重的，给予警告，对直接负责的主管人员和其他直接责任人员由其行政主管部门或者有关机关依法给予处分，并予以通报；涉嫌犯罪的，移送司法机关处理：（一）未按照本办法的规定编制采购需求的；（二）违反本办法第六条第二款规定的；（三）未在规定时间内确定中标人的；（四）向中标人提出不合理要求作为签订合同条件的。"⟩
    methods := [.literal, .systematic]
    conclusion := "四项仅对采购人；第(三)项按第68条5个工作日算；警告处分通报以情节严重为门槛，涉嫌犯罪移送"
    scopeNote := "仅剩判断：第（一）（二）（四）项事实（采购需求是否按规定编制、是否索要或接受赠品回扣、合同条件是否不合理）、情节严重、涉嫌犯罪；收到评标报告日为外部输入" }
  (
    @RuleGauge.Formal.ContestCore.awardDue,
    @RuleGauge.Formal.ContestCore.lateAward,
    @RuleGauge.Formal.ContestCore.Item87.conduct,
    @RuleGauge.Formal.ContestCore.effect87)

@[legal_model] def ruleMOF94036 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 36, "条文"⟩,
      "采购人、采购代理机构有下列情形之一的，由财政部门责令限期改正；情节严重的，给予警告，对直接负责的主管人员和其他直接责任人员，由其行政主管部门或者有关机关给予处分，并予通报：（一）拒收质疑供应商在法定质疑期内发出的质疑函；（二）对质疑不予答复或者答复与事实明显不符，并不能作出合理说明；（三）拒绝配合财政部门处理投诉事宜。"⟩
    methods := [.literal, .systematic]
    conclusion := "拒收期内(含期满前交邮)质疑函、7个工作日未答复或答复明显不符、拒不配合→改正，严重才警告处分通报"
    scopeNote := "仅剩判断：情节是否严重、答复是否与事实“明显不符”、能否作出“合理说明”、是否“拒绝配合”；逾期后答复是否属不予答复，交人工；“并不能作出合理说明”默认同时管“不予答复”（律师清单第27条）；与实施条例第68条(八)警告门槛不同见unanswered_two_routes；默认按条例第68条(八)一律警告（unansweredWarn，律师清单第52条）" }
  (
    @RuleGauge.Formal.ContestCore.sentInPeriod,
    @RuleGauge.Formal.ContestCore.trigger36,
    @RuleGauge.Formal.ContestCore.effect36,
    @RuleGauge.Formal.ContestCore.unanswered36)

@[legal_model] def ruleMOF94002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 2, "条文"⟩,
      "本办法适用于政府采购质疑的提出和答复、投诉的提起和处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "本办法管质疑提出答复和投诉提起处理，询问不在内；2018-03-01起施行"
    scopeNote := "仅剩判断：采购行为是否属于政府采购法第2条所称政府采购（Route/Scope 外部输入，衔接见 order94Applies_iff）" }
  @RuleGauge.Formal.ContestCore.under94

end RuleGauge.Sources.Formal.ContestCore

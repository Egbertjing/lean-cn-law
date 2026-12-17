-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.ContestCore
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Organization

/-! Second-layer deepening of the challenge, complaint, oversight and liability articles
GPL-051…083 and MOF87-077…082 (`data/government_procurement/coverage.csv`).

Sources: GPL / GPR / MOF87 from `data/government_procurement/articles.csv` (hash-checked). Findings
("商业秘密", "其他有关供应商", "情节严重", "拒不改正", "构成犯罪", the facts of each
listed act) stay Boolean inputs. Days are indices into an externally verified working-day
calendar (`Contest.Calendar`) unless a definition says calendar days. -/
namespace RuleGauge.Deepen.ContestLaw
open RuleGauge.Contest
open RuleGauge.Formal.ContestCore

/-! ## GPL-051 with GPR-052: inquiries -/

/-- GPL-051: the purchaser answers an inquiry "及时" and the answer may not involve a
trade secret; GPR-052 fixes "及时" at 3 working days. `secret`: the answer discloses a
trade secret (finding). `some true`: breach; `none`: the calendar is too short. -/
@[legal_model] def inquiryBreach51 (cal : Calendar) (received today : Nat) (replied : Option Nat)
    (secret : Bool) : Option Bool :=
  (overdue cal .inquiry received today replied).map (· || (replied.isSome && secret))

theorem inquiry51_last_day (cal : Calendar) (rec today d : Nat)
    (h : due cal rec .inquiry = some d) :
    inquiryBreach51 cal rec today (some d) false = some false := by
  simp [inquiryBreach51, overdue, Query.task, h]

/-- Reverse check: a timely answer that discloses a trade secret still breaches. -/
theorem inquiry51_secret (cal : Calendar) (rec today d r : Nat)
    (h : due cal rec .inquiry = some d) :
    inquiryBreach51 cal rec today (some r) true = some true := by
  simp [inquiryBreach51, overdue, Query.task, h]

/-- Without an answer the breach is exactly "the third working day has passed". -/
theorem inquiry51_silence (cal : Calendar) (rec today d : Nat) (b : Bool)
    (h : due cal rec .inquiry = some d) :
    inquiryBreach51 cal rec today none b = some (decide (d < today)) := by
  simp [inquiryBreach51, overdue, Query.task, h]

/-- An answer on working day 5 is late for an inquiry (GPR-052) but on time for a
challenge (GPL-053). -/
theorem inquiry51_shorter_than_challenge :
    inquiryBreach51 (List.replicate 12 true) 0 9 (some 5) false = some true ∧
    overdue (List.replicate 12 true) .challenge 0 9 (some 5) = some false := by decide

/-! ## GPL-052: the challenge window, reverse check -/

/-- GPL-052: a challenge by a supplier with standing filed after the 7th working day from
the statutory 应知 day is late. Paired with `Contest.statutory_window_not_untimely`. -/
theorem challenge_late52 (cal : Calendar) (x : Objection) (d : Nat)
    (hs : standing x.event.subject x.participant x.obtained = true)
    (ha : x.allegesOwnHarm = true) (hd : due cal x.origin .challenge = some d)
    (late : d < x.filed.day) : challenge cal x = .untimely := by
  have hp : x.inTime d = false := by
    simp only [Objection.inTime, postBy, decide_eq_false_iff_not]
    omega
  simp [challenge, hs, ha, hd, hp]

/-! ## GPL-053: the written answer to a challenge -/

/-- GPL-053 / GPL-056: everyone who must be notified in writing has been served.
`first`: the challenger (complainant); `others`: the other relevant suppliers (parties),
whose identification is a finding. -/
@[legal_model] def servedAll53 (first : Nat) (others served : List Nat) : Bool :=
  (first :: others).all fun n => decide (n ∈ served)

/-- GPL-053: answer within 7 working days of receiving the written challenge, in writing,
to the challenger and the other relevant suppliers, without trade secrets. -/
@[legal_model] def replyBreach53 (cal : Calendar) (received today : Nat) (replied : Option Nat)
    (written : Bool) (challenger : Nat) (others served : List Nat) (secret : Bool) :
    Option Bool :=
  (overdue cal .challenge received today replied).map fun late =>
    late || (replied.isSome && (!written || secret || !servedAll53 challenger others served))

theorem served53_iff (c : Nat) (os ss : List Nat) :
    servedAll53 c os ss = true ↔ c ∈ ss ∧ ∀ n ∈ os, n ∈ ss := by
  simp [servedAll53]

theorem reply53_complete (cal : Calendar) (rec today d r c : Nat) (os ss : List Nat)
    (h : due cal rec .reply = some d) (ontime : r ≤ d) (sv : servedAll53 c os ss = true) :
    replyBreach53 cal rec today (some r) true c os ss false = some false := by
  have : ¬ d < r := by omega
  simp [replyBreach53, overdue, Query.task, h, this, sv]

/-- Reverse check: a timely written answer that is not sent to the challenger breaches. -/
theorem reply53_challenger_missing (cal : Calendar) (rec today d r c : Nat)
    (os ss : List Nat) (h : due cal rec .reply = some d) (miss : c ∉ ss) :
    replyBreach53 cal rec today (some r) true c os ss false = some true := by
  have : servedAll53 c os ss = false := by simp [servedAll53, miss]
  simp [replyBreach53, overdue, Query.task, h, this]

/-! ## GPL-054 with GPR-052: the agency answers within the delegation -/

/-- What the agency owes on an inquiry or challenge submitted to it. Inside the delegation
it answers under GPL-051 / GPL-053 (same clock `Query.task`); outside it GPR-052 para. 1
sent. 2 makes it tell the supplier to go to the purchaser. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Duty54 where
  | answer (q : Query) | tellToAskBuyer | buyerAnswers
  deriving DecidableEq, Repr

@[legal_model] def agencyDuty54 (submittedToAgent delegated inScope : Bool) (q : Query) : Duty54 :=
  match responder submittedToAgent delegated inScope with
  | .delegatedAgent => .answer q
  | .referToBuyer => .tellToAskBuyer
  | .buyer => .buyerAnswers

theorem agency_answers54 (s d i : Bool) (q : Query) :
    agencyDuty54 s d i q = .answer q ↔ s = true ∧ d = true ∧ i = true := by
  cases s <;> cases d <;> cases i <;> simp [agencyDuty54, responder]

/-- Reverse check: outside the mandate, or without any delegation, the agency does not
answer. -/
theorem agency_reverse54 (q : Query) :
    agencyDuty54 true true false q = .tellToAskBuyer ∧
    agencyDuty54 true false true q = .tellToAskBuyer ∧
    agencyDuty54 false true true q = .buyerAnswers := by
  simp [agencyDuty54, responder]

/-! ## GPL-055: ground for a complaint -/

/-- GPL-055: an accepted complaint has a ground: no answer, dissatisfaction, or an answer
given after the reply period `r` ("未在规定的时间内作出答复"). -/
theorem complaint_ground55 {cal : Calendar} {z : Complaint} {c : Cure}
    (h : intake cal z c = .accept) :
    ∃ r, due cal z.prior.filed.received .reply = some r ∧
      (z.hasAnswer = false ∨ z.dissatisfied = true ∨ r < z.response.getD r) := by
  unfold intake at h
  split at h
  · contradiction
  split at h
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · split at h
    · contradiction
    rename_i r hr
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i ground
    refine ⟨r, hr, ?_⟩
    cases ha : z.hasAnswer <;> cases hd : z.dissatisfied <;> simp_all
    all_goals omega
  · contradiction

/-! ## GPL-056 and GPL-081: the complaint decision -/

/-- GPL-056: decision within 30 working days of receipt (GPR-058 intervals `sp` not
counted), written notice to the complainant and the parties related to the complaint. -/
@[legal_model] def decisionBreach56 (cal : Calendar) (received today : Nat) (sp : List Interval)
    (decided : Option Nat) (written : Bool) (complainant : Nat) (parties served : List Nat) :
    Option Bool :=
  (due cal received .decision sp).map fun d =>
    match decided with
    | some x => decide (d < x) || !written || !servedAll53 complainant parties served
    | none => decide (d < today)

/-- GPL-081 "逾期未作处理": no decision by the last day of the GPL-056 period. A decision
issued after that day is still overdue (same reading as `Formal.ContestCore.overdue` for
GPR-068(八)). -/
@[legal_model] def overdue81 (cal : Calendar) (received today : Nat) (sp : List Interval)
    (decided : Option Nat) : Option Bool :=
  (due cal received .decision sp).map fun d =>
    match decided with
    | some x => decide (d < x)
    | none => decide (d < today)

theorem decision56_on_time (cal : Calendar) (rec today d x c : Nat) (sp : List Interval)
    (ps ss : List Nat) (h : due cal rec .decision sp = some d) (ok : x ≤ d)
    (sv : servedAll53 c ps ss = true) :
    decisionBreach56 cal rec today sp (some x) true c ps ss = some false := by
  have : ¬ d < x := by omega
  simp [decisionBreach56, h, this, sv]

/-- Reverse check: a timely decision not notified to the complainant breaches GPL-056. -/
theorem decision56_unserved (cal : Calendar) (rec today d x c : Nat) (sp : List Interval)
    (ps ss : List Nat) (h : due cal rec .decision sp = some d) (miss : c ∉ ss) :
    decisionBreach56 cal rec today sp (some x) true c ps ss = some true := by
  have : servedAll53 c ps ss = false := by simp [servedAll53, miss]
  simp [decisionBreach56, h, this]

/-- With proper written notice the GPL-056 timing breach is exactly GPL-081 lateness. -/
theorem decision56_vs81 (cal : Calendar) (rec today : Nat) (sp : List Interval)
    (dec : Option Nat) (c : Nat) (ps ss : List Nat) (sv : servedAll53 c ps ss = true) :
    decisionBreach56 cal rec today sp dec true c ps ss = overdue81 cal rec today sp dec := by
  cases h : due cal rec .decision sp <;> cases dec <;>
    simp [decisionBreach56, overdue81, h, sv]

/-- A decision issued after the last day is overdue under GPL-081, but the existing
`Contest.lateComplaintAction` only looks at a missing decision and returns `none`. -/
theorem late_decision81 (cal : Calendar) (rec today d x : Nat) (sp : List Interval)
    (h : due cal rec .decision sp = some d) (late : d < x) (seen : x ≤ today) :
    overdue81 cal rec today sp (some x) = some true ∧
    lateComplaintAction cal rec today sp (some x) = none := by
  have hs := (due_after_start h).1
  refine ⟨by simp [overdue81, h, late], ?_⟩
  have a : ¬ x < rec := by omega
  have b : ¬ today < x := by omega
  simp [lateComplaintAction, furtherReview, a, b]

/-- GPL-081 "逾期未作处理" readings (律师核对清单第101条): `lateCounts` = a decision issued after
the last day of the GPL-056 period is also overdue (`overdue81`); `neverDecided` = only a missing
decision counts (`Contest.lateComplaintAction`). -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Late81 where
  | lateCounts | neverDecided
  deriving DecidableEq, Repr

/-- GPL-081 consequence (discipline of the responsible staff) under a reading of "逾期未作处理".
`none`: no GPL-081 action (or the calendar is too short). -/
-- 建议口径（律师清单第101条，待律师确认）：超过30个工作日才作出投诉处理决定也算法第81条"逾期未作处理"（文义：期限届满时没有处理，违法已经成立，事后补作决定不消除；与条例第68条（八）"逾期未作处理"的现有读法一致）；另一读法：`reading := .neverDecided`
@[legal_model] def action81 (cal : Calendar) (received today : Nat) (sp : List Interval)
    (decided : Option Nat) (reading : Late81 := .lateCounts) : Option Action :=
  match reading with
  | .neverDecided => lateComplaintAction cal received today sp decided
  | .lateCounts =>
    if overdue81 cal received today sp decided == some true then
      some (publicAction .unansweredComplaint false false false)
    else none

/-! ## GPL-057: the pause notice is given during complaint handling -/

/-- GPL-057: the oversight department may pause the procurement by written notice "在处理
投诉事项期间", i.e. from receipt of the complaint until the decision. -/
@[legal_model] def pauseNotice57 (written : Bool) (received noticeDay : Nat) (decided : Option Nat) : Bool :=
  written && decide (received ≤ noticeDay) && decided.all (noticeDay ≤ ·)

theorem pause57_iff (w : Bool) (r n : Nat) (dec : Option Nat) :
    pauseNotice57 w r n dec = true ↔ w = true ∧ r ≤ n ∧ ∀ x, dec = some x → n ≤ x := by
  cases dec <;> simp [pauseNotice57, and_assoc]

/-- Reverse check: a notice after the decision, before the complaint, or oral, is not a
GPL-057 pause. -/
theorem pause57_reverse :
    pauseNotice57 true 3 9 (some 8) = false ∧ pauseNotice57 true 3 2 none = false ∧
    pauseNotice57 false 3 5 none = false ∧ pauseNotice57 true 3 8 (some 8) = true := by decide

/-! ## GPL-058: two routes after the decision -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Relief58 where
  | reconsideration | litigation
  deriving DecidableEq, Repr

/-- GPL-058: dissatisfaction with the decision or no decision in time opens 行政复议 or
行政诉讼; "或者" names both, and "依法" leaves which one must come first to the
reconsideration and litigation laws (行政复议法 2023 第23条, 2024-01-01 起; see
`Extern.Contest.relief58Default`). This definition is the text of GPL-058 alone, without
those laws. -/
@[legal_model] def relief58 (cal : Calendar) (received today : Nat) (sp : List Interval)
    (decision : Option Nat) (dispute : Bool) : List Relief58 :=
  if furtherReview cal received today sp decision dispute = .reliefAvailable then
    [.reconsideration, .litigation] else []

theorem relief58_overdue (cal : Calendar) (rec today d : Nat) (sp : List Interval) (b : Bool)
    (h : due cal rec .decision sp = some d) (late : d < today) :
    relief58 cal rec today sp none b = [.reconsideration, .litigation] := by
  simp [relief58, overdue_relief cal rec today d sp h late b]

/-- Reverse check: before the last day, with no decision, neither route is open. -/
theorem relief58_before_expiry (cal : Calendar) (rec today d : Nat) (sp : List Interval)
    (b : Bool) (h : due cal rec .decision sp = some d) (early : today ≤ d) :
    relief58 cal rec today sp none b = [] := by
  have : ¬ d < today := by omega
  simp [relief58, furtherReview, h, this]

/-- A decision the complainant accepts opens no route. -/
theorem relief58_accepted (cal : Calendar) (rec today x : Nat) (sp : List Interval)
    (a : rec ≤ x) (b : x ≤ today) : relief58 cal rec today sp (some x) false = [] := by
  have h1 : ¬ x < rec := by omega
  have h2 : ¬ today < x := by omega
  simp [relief58, furtherReview, h1, h2]

/-! ## GPL-059: the main contents of supervision -/

/-- GPL-059 para. 2: (一) laws, regulations and rules; (二) scope, method and procedure;
(三) professional quality and professional skills of procurement staff. The list is
"主要内容" (not exhaustive). -/
@[legal_model] def items59 : List Control := [.law, .scope, .method, .procedure, .competence, .skills]

@[legal_model] def findings59 (recorded : List Control) : List Control :=
  items59.filter fun i => decide (i ∉ recorded)

theorem findings59_iff (rs : List Control) (i : Control) :
    i ∈ findings59 rs ↔ i ∈ items59 ∧ i ∉ rs := by
  simp [findings59]

/-- 旧版已修正，现与 `items59` 一致: `Contest.required .supervision` now includes
GPL-059(三) "专业技能" (`.skills`), so a record that covers it in full lacks nothing under
GPL-059, and both checklists report the same gaps for every record. -/
theorem supervision59_skills :
    required .supervision = items59 ∧ findings59 (required .supervision) = [] ∧
    ∀ rs, findings .supervision rs = findings59 rs := by
  refine ⟨rfl, by decide, fun _ => rfl⟩

/-! ## GPL-061 with GPR-069(一): separation of posts in a centre -/

/-- GPL-061 sent. 3: a person who handles procurement may not also review the contract or
accept the delivery. A breach is GPR-069(一) "应当分设、分离的岗位、人员未分设、分离". -/
@[legal_model] def conduct61 (handlers examiners acceptors : List Nat) : Option Conduct :=
  if separated handlers examiners acceptors then none else some .noSeparation

theorem conduct61_overlap (hs es as : List Nat) (n : Nat) (m : n ∈ hs)
    (e : n ∈ es ∨ n ∈ as) : conduct61 hs es as = some .noSeparation := by
  have : separated hs es as = false := by
    cases h : separated hs es as
    · rfl
    · have := (handlers_separate hs es as).mp h n m
      cases e <;> simp_all
  simp [conduct61, this]

theorem conduct61_clear (hs es as : List Nat) (h : separated hs es as = true) :
    conduct61 hs es as = none := by simp [conduct61, h]

/-- GPR-069: only a centre is the addressee; the warning has no seriousness condition and
gains are confiscated. -/
theorem centre_route61 (g : Nat) (s c : Bool) :
    (officeEffect .center .noSeparation g s c).map
        (fun e => (e.correct, e.warn, e.disciplineAndNotify, e.confiscate)) =
      some (true, true, true, decide (g > 0)) ∧
    officeEffect .buyer .noSeparation g s c = none := by
  simp [officeEffect, source]

/-! ## GPL-062: staff who failed the assessment -/

/-- GPL-062 sent. 3: assessment items 专业水平、工作实绩、职业道德. -/
@[legal_model] def items62 : List Control := [.skills, .performance, .ethics]

theorem items62_within : ∀ i ∈ items62, i ∈ required .qualification := by decide

/-- GPL-062 last sentence: staff who failed (`failDay`) may not continue; serving on a
later day (`lastServed`) breaches. -/
@[legal_model] def servesAfterFail62 (failDay : Option Nat) (lastServed : Nat) : Bool :=
  failDay.any (· < lastServed)

theorem fail62_iff (f : Option Nat) (l : Nat) :
    servesAfterFail62 f l = true ↔ ∃ d, f = some d ∧ d < l := by
  cases f <;> simp [servesAfterFail62]

theorem fail62_reverse :
    servesAfterFail62 (some 3) 4 = true ∧ servesAfterFail62 (some 3) 3 = false ∧
    servesAfterFail62 none 9 = false := by decide

/-! ## GPL-063 / GPL-075 with GPR-043 and GPR-068(二): publishing the result -/

/-- GPR-043: the result is announced within 2 working days of determining the supplier. -/
@[legal_model] def resultDue43 (cal : Calendar) (determined : Nat) : Option Nat :=
  (available cal determined [] false)[1]?

@[legal_model] def resultLate43 (cal : Calendar) (determined today : Nat) (published : Option Nat) :
    Option Bool :=
  (resultDue43 cal determined).map fun d =>
    match published with
    | some p => decide (d < p)
    | none => decide (d < today)

theorem result43_last_day (cal : Calendar) (s d today : Nat) (h : resultDue43 cal s = some d) :
    resultLate43 cal s today (some d) = some false := by simp [resultLate43, h]

/-- Seam: three working days after determination with no announcement the GPR-043 period is
over, while `breach75` (keyed to GPL-063 "采购活动完成后") finds nothing before completion. -/
theorem result43_before_completion :
    resultLate43 (List.replicate 9 true) 0 5 none = some true ∧
    breach75 true true false false = false := by decide

/-- Overlap: an unpublished result is GPL-075 (correction and discipline only) and also
GPR-068(二) "未依法在指定的媒体上发布政府采购项目信息" → GPL-071 (warning, fine ≤ 10万). -/
theorem result_two_sanctions63 (g : Nat) (s c : Bool) :
    liab75.warn = false ∧ fineAllows liab75.fine 1 = some false ∧
    (officeEffect .buyer .noInfo g s c).map (fun e => (e.warn, e.fine)) =
      some (true, .optionalCap 100000) := by
  simp [liab75, fineAllows, officeEffect, source]

/-- 采购结果未公布时适用哪条后果：`law75` 按法第75条，`reg68` 按条例第68条（二）经法第71条。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive ResultRoute where
  | law75 | reg68
  deriving DecidableEq, Repr

-- 建议口径（律师清单第67条，待律师确认）：采购人未公布采购结果按法第75条处理，只责令改正、处分主管人员，不警告不罚款（法第75条是专门针对"未依法公布采购结果"的法律条文，上位法、特别规定优先，不利后果不扩张）；另一读法：`reading := .reg68`
/-- 采购人未公布采购结果的（警告，罚款）。 -/
@[legal_model] def resultSanction63D (reading : ResultRoute := .law75) : Bool × Fine :=
  match reading with
  | .law75 => (liab75.warn, liab75.fine)
  | .reg68 => ((officeEffect .buyer .noInfo 0 false false).map fun e => (e.warn, e.fine)).getD
      (false, .none)

/-! ## GPL-064: method and procedure; designated suppliers -/

/-- GPL-064 sent. 1 → GPR-068(一) → GPL-071: correction, unconditional warning, fine up to
10万 for every office. -/
theorem method64_reaches71 (who : Office) (g : Nat) (s c : Bool) :
    (officeEffect who .wrongMethod g s c).map (fun e => (e.correct, e.warn, e.fine)) =
      some (true, true, .optionalCap 100000) ∧
    (liab71 .buyer).map Liab.warn = some true := by
  simp [officeEffect, source, liab71]

/-- 本项目定义的计算结果：`Contest.publicAction` 对指定供应商只返回"禁止"，与拒不改正、情节、
犯罪输入无关。它只说明三部规范（法、条例、87/94号令）里没有给 GPL-064 第2句配罚则，不证明
"违反时没有任何处理依据"：行政机关滥用行政权力指定的，还有《反垄断法》（2022）第39、61条
（`designation64D`；review3 r5 #5）。 -/
theorem designation64_no_sanction (r s c : Bool) :
    publicAction .designatedSupplier r s c = .prohibited := rfl

/-- 谁指定的供应商（GPL-064 第2句"任何单位和个人"）。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Designator where
  /-- 行政机关或法律、法规授权的具有管理公共事务职能的组织，以行政权力限定、变相限定
  采购人购买其指定的经营者的商品（反垄断法第39条的事实，外部认定）。 -/
  | adminPower
  /-- 其他单位和个人（含采购人自己、代理机构、个人）。 -/
  | other
  deriving DecidableEq, Repr

/-- 指定供应商的后果。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Designation64 where
  /-- 三部规范只有禁止，没有罚则。 -/
  | prohibitedOnly
  /-- 《反垄断法》（2022修正，2022-08-01施行）第61条第1款：由上级机关责令改正；对直接负责
  的主管人员和其他直接责任人员依法给予处分（反垄断执法机构可向上级机关提出处理建议）。 -/
  | superiorCorrectsDiscipline
  deriving DecidableEq, Repr

/-- GPL-064 第2句的后果。三部规范没有罚则；行政机关或授权组织滥用行政权力指定经营者的，
另有反垄断法第39条（禁止）与第61条（上级机关责令改正、处分责任人员）。条文据 review3 r5
报告的引文与官方转载核对，本次未另取官方原件。采购行为本身的效力（采购方式、程序违法）
仍走 GPL-064 第1句 → 条例第68条（一）→ 法第71条（`method64_reaches71`）。 -/
@[legal_model] def designation64D : Designator → Designation64
  | .adminPower => .superiorCorrectsDiscipline
  | .other => .prohibitedOnly

/-- review3 r5 #5 的反例：县财政局要求采购人向其指定的公司采购——修前清单第68条答"没有处罚"；
按反垄断法第61条由上级机关责令改正并处分责任人员。其他单位、个人指定的，三部规范和反垄断法
第61条都不给罚则。 -/
theorem designation64_admin_power :
    designation64D .adminPower = .superiorCorrectsDiscipline ∧
    designation64D .other = .prohibitedOnly := ⟨rfl, rfl⟩

/-! ## GPL-065: duty to cooperate with inspection, and where a breach goes -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Party65 where
  | buyer | agency | vendor
  deriving DecidableEq, Repr

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Fail65 where
  | refuse | falseInfo
  deriving DecidableEq, Repr

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Route65 where
  | law71 | law72 | law77
  deriving DecidableEq, Repr

/-- GPL-065 "如实反映情况，提供有关材料". Purchaser / agency refusal: GPL-071(六); their
false statements: GPL-072(三); supplier refusal or false statements: GPL-077(六). -/
@[legal_model] def route65 : Party65 → Fail65 → Route65
  | .vendor, _ => .law77
  | _, .refuse => .law71
  | _, .falseInfo => .law72

theorem route65_split :
    (∀ p, p ≠ .vendor → route65 p .refuse ≠ route65 p .falseInfo) ∧
    route65 .vendor .refuse = route65 .vendor .falseInfo := by
  refine ⟨fun p h => ?_, rfl⟩
  cases p <;> simp_all [route65]

/-- The purchaser's refusal carries an optional fine up to 10万, its false statement a
mandatory 5万–25万; the existing tracks agree. -/
theorem route65_buyer_existing :
    track .buyer .refusedInspection = .ordinary ∧
    participantFine .buyer .refusedInspection false = .optionalCap 100000 ∧
    track .buyer .falseInspection = .integrity ∧
    participantFine .buyer .falseInspection false = .range ⟨50000, 250000⟩ := by decide

/-- A supplier who refuses inspection or states false facts is fined, listed and barred,
but its award is not void (GPL-077 para. 2 covers items (一)–(五) only). -/
theorem route65_vendor_existing :
    (supplier [.obstructInspection] {} 0 false false).exclusion = some exclusionYears ∧
    (supplier [.falseInspectionStatement] {} 0 false false).fine = .fiveToTen ∧
    (supplier [.falseInspectionStatement] {} 0 false false).invalid = false := by
  decide +kernel

/-! ## GPL-066 with GPL-082: assessment of centres -/

/-- GPL-066: 采购价格、节约资金效果、服务质量、信誉状况、有无违法行为 ("等"). -/
@[legal_model] def items66 : List Control := [.price, .savings, .quality, .reputation, .misconduct]

theorem items66_within : ∀ i ∈ items66, i ∈ required .centreAssessment := by decide

/-- Which GPL-082 para. 1 failure a GPL-066 record shows. -/
@[legal_model] def assess66 (assessed published truthful : Bool) : Option Assess :=
  if !truthful then some .falseStatement
  else if !assessed then some .noPeriodic
  else if !published then some .noPublication
  else none

/-- Every GPL-066 failure leads to correction, notification of the head and discipline, and
never to a fine (fines are only for the centre's misreport). -/
theorem assess66_route (a p t s : Bool) (k : Assess) (h : assess66 a p t = some k) :
    (effect82 k s).correct = true ∧ (effect82 k s).notifyHead = true ∧
    (effect82 k s).fine = none := by
  cases a <;> cases p <;> cases t <;> simp [assess66] at h <;> subst h <;> simp [effect82]

theorem assess66_clean : assess66 true true true = none := rfl

/-! ## GPL-067 / GPL-068 / GPL-069 with GPR-064 and GPR-065 -/

/-- Departments other than finance (GPL-067 sector departments, GPL-068 audit, GPL-069
supervision organs) inspect within their mandate, have no GPR-064 copying power, and must
notify finance of violations found (GPR-065). Without a mandate they have no power. -/
theorem non_finance67 (who : Inspector) (h : who ≠ .finance) :
    powers who true true = ⟨true, false, true⟩ ∧ powers who false true = ⟨false, false, false⟩ := by
  simp [powers, h]

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Auditee68 where
  | oversightDept | purchaser | agency | vendor | otherBody
  deriving DecidableEq, Repr

/-- GPL-068 sent. 2: the oversight department and every procurement party (GPL-014:
purchaser, supplier, agency "等") accept audit. `otherBody`: not named, `none`. -/
@[legal_model] def auditee68 : Auditee68 → Option Bool
  | .otherBody => none
  | _ => some true

theorem auditee68_named (a : Auditee68) (h : a ≠ .otherBody) : auditee68 a = some true := by
  cases a <;> simp_all [auditee68]

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Person69 where
  | stateOrgan | civilServant | appointedByAdminOrgan | otherPerson
  deriving DecidableEq, Repr

/-- GPL-069: supervision organs monitor state organs, civil servants and other persons
appointed by state administrative organs, insofar as they take part in procurement. -/
@[legal_model] def monitored69 (p : Person69) (participates : Bool) : Bool :=
  participates && decide (p ≠ .otherPerson)

theorem monitored69_iff (p : Person69) (b : Bool) :
    monitored69 p b = true ↔ b = true ∧ p ≠ .otherPerson := by simp [monitored69]

/-! ## GPL-071(五) with GPL-046 -/

/-- GPL-046: the contract is signed within 30 calendar days of issuing the notice (start day
not counted; the end-day holiday roll is not applied). `true`: no contract by `today` after
the period, the point from which GPL-071(五) can be examined; who refused is a finding. -/
-- 不含节假日顺延的版本（第30日为休假日时会提前一天判"未签"）。判定请用 Extern.Contest.unsigned71Rolled
-- （民法典第203条顺延；二者关系见 unsigned71Rolled_agrees、unsigned71_holiday_fix）。本定义无其他调用点。
@[legal_model] def unsigned71 (noticeDay today : Nat) (signed : Option Nat) : Bool :=
  signed.isNone && decide (noticeDay + 30 < today)

theorem unsigned71_boundary (n : Nat) :
    unsigned71 n (n + 30) none = false ∧ unsigned71 n (n + 31) none = true ∧
    unsigned71 n (n + 31) (some (n + 31)) = false := by
  simp [unsigned71]

/-! ## GPL-072: crime or fine, confiscation, discipline -/

@[legal_model] structure Effect72 where
  criminal : Bool
  fine : Option Band
  confiscate : Bool
  discipline : Bool
  deriving DecidableEq, Repr

/-- GPL-072 with GPR-066: a crime → criminal liability; otherwise a fine of 5万–25万,
confiscation of illegal gains if any, administrative discipline for state staff. -/
@[legal_model] def effect72 (crime : Bool) (gain : Nat) (stateStaff : Bool) : Effect72 :=
  if crime then ⟨true, none, false, false⟩
  else ⟨false, some ⟨50000, 250000⟩, decide (0 < gain), stateStaff⟩

theorem crime72 (g : Nat) (st : Bool) : effect72 true g st = ⟨true, none, false, false⟩ := rfl

theorem confiscate72_iff (c : Bool) (g : Nat) (st : Bool) :
    (effect72 c g st).confiscate = true ↔ c = false ∧ 0 < g := by
  cases c <;> simp [effect72]

theorem discipline72_iff (c : Bool) (g : Nat) (st : Bool) :
    (effect72 c g st).discipline = true ↔ c = false ∧ st = true := by
  cases c <;> simp [effect72]

theorem effect72_existing (who : Participant) (a : Breach) (h : track who a = .integrity)
    (c : Bool) (g : Nat) (st : Bool) :
    participantFine who a c = ((effect72 c g st).fine.map Fine.range).getD .none := by
  cases c <;> simp [participantFine, h, effect72]

/-! ## GPL-073 against GPR-071 -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Out73 where
  | terminate | rescindReplace | damages | noLoss
  deriving DecidableEq, Repr

/-- GPL-073 as written: (一) no winner → terminate; (二) winner fixed, contract not performed
→ rescind and choose another qualified candidate; (三) performed, loss → damages. A partly
performed contract is in neither (二) nor (三): `none`. -/
@[legal_model] def law73 (p : Phase) (loss : Bool) : Option Out73 :=
  match p with
  | .beforeAward => some .terminate
  | .named | .signed => some .rescindReplace
  | .partialPerformance => none
  | .performed => some (if loss then .damages else .noLoss)

/-- Gap filled by GPR-071: GPL-073(二) always replaces, with no rule for "no qualified
candidate"; GPR-071(二)(三) restart the procurement then. -/
theorem law73_no_fallback (p : Phase) (h : p = .named ∨ p = .signed) (l : Bool) :
    law73 p l = some .rescindReplace ∧
    (outcome p false l = .invalidateRestart ∨ outcome p false l = .rescindRestart) := by
  rcases h with rfl | rfl <;> simp [law73, outcome]

/-- Gap in both texts: partial performance; the existing `outcome` gives a review state. -/
theorem partial73 (a l : Bool) :
    law73 .partialPerformance l = none ∧ outcome .partialPerformance a l = .assessRemainder := by
  simp [law73, outcome]

theorem law73_agrees (a : Bool) :
    law73 .beforeAward false = some .terminate ∧ outcome .beforeAward a false = .restart ∧
    law73 .performed true = some .damages ∧ outcome .performed a true = .damagesRoute := by
  simp [law73, outcome]

/-! ## GPL-074 with GPL-018 -/

/-- GPL-074 trigger: a general catalogue item (GPL-018 "通用的…应当委托集中采购机构"), not an
approved unit-special self-purchase, not given to the centre. -/
@[legal_model] def trigger74 (cat : Route.Catalogue) (unitSpecial approved : Bool) (p : Route.Practice) :
    Bool :=
  decide (cat = .general) && !(unitSpecial && approved) && decide (p ≠ .center)

theorem trigger74_breaches18 (cat : Route.Catalogue) (u a : Bool) (p : Route.Practice)
    (h : trigger74 cat u a p = true) : Route.organized cat u a p = false := by
  cases cat <;> cases p <;> cases u <;> cases a <;> simp_all [trigger74, Route.organized]

/-- 本项目定义的计算结果，不单独证明原文有空档：`trigger74` 按 GPL-074 文义"不委托集中采购
机构实行集中采购"只取通用目录项目（部门集中采购不由集中采购机构代理，GPL-018），所以对部门
集中采购项目恒为 false；`Route.organized` 判它违反 GPL-018。空档是否成立取决于 GPL-074 的
"应当实行集中采购的政府采购项目"是否包括部门集中采购——那是律师清单第70条要问的，不是本定理
证明的。 -/
theorem departmental_outside74 (u a : Bool) (p : Route.Practice) :
    trigger74 .departmental u a p = false ∧
    Route.organized .departmental false false .self = false := by
  simp [trigger74]; decide

theorem funding74 (cat : Route.Catalogue) (u a : Bool) (p : Route.Practice)
    (h : trigger74 cat u a p = true) (s c : Bool) :
    publicAction (.centralRequired (!trigger74 cat u a p)) true s c = .haltFundingAndDiscipline := by
  simp [h, publicAction]

/-! ## GPL-078: "按照有关法律规定处以罚款" -/

/-- The fine for an agency comes from different texts: GPR-068 items → GPL-071 cap 10万;
MOF87-078 items → at most 3 × gain, capped 3万, or 1万 without gain. -/
theorem agency_two_caps78 :
    (officeEffect .agent .improperExpert 0 false false).map OfficeEffect.fine =
      some (.optionalCap 100000) ∧
    (officeEffect .agent .other87 0 false false).map OfficeEffect.fine = some (.optionalCap 10000) ∧
    (officeEffect .agent .other87 50000 false false).map OfficeEffect.fine =
      some (.optionalCap 30000) := by decide

/-! ## GPL-079 and MOF87-080: civil liability -/

@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive Basis where
  | law (article : Nat) | order87
  deriving DecidableEq, Repr

/-- GPL-079: only violations of GPL-071, 072, 077 that caused loss. -/
@[legal_model] def civil79 : Basis → Bool → Bool → Bool
  | .law a, loss, cause => decide (a = 71 ∨ a = 72 ∨ a = 77) && loss && cause
  | .order87, _, _ => false

/-- MOF87-080: any violation of Order 87 that caused loss. -/
@[legal_model] def civil80 : Basis → Bool → Bool → Bool
  | .order87, loss, cause => loss && cause
  | .law _, _, _ => false

theorem civil79_existing (a : Nat) (l c : Bool) :
    civil79 (.law a) l c = civil (decide (a = 71 ∨ a = 72 ∨ a = 77)) l c := by
  simp [civil79, civil]

/-- GPL-076 (files) and GPL-074 are outside GPL-079. -/
theorem outside79 :
    civil79 (.law 76) true true = false ∧ civil79 (.law 74) true true = false ∧
    civil79 (.law 77) true true = true := by decide

theorem civil80_iff (b : Basis) (l c : Bool) :
    civil80 b l c = true ↔ b = .order87 ∧ l = true ∧ c = true := by
  cases b <;> simp [civil80]

/-- 民事责任范围的读法：`general` 任何违法行为造成损失都承担，`listed` 只按法第79条列名与87号令第80条。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive CivilReading where
  | general | listed
  deriving DecidableEq, Repr

-- 建议口径（律师清单第72条，待律师确认）：违反法第74、76条等未列名条文造成损失的也承担民事责任（法第79条是"并应依照有关民事法律"的提示，不排除民法典第1165条过错侵权的一般规定；对救济从宽）；另一读法：`reading := .listed`
/-- 带默认口径的民事责任判断。 -/
@[legal_model] def civilD (b : Basis) (loss cause : Bool) (reading : CivilReading := .general) : Bool :=
  match reading with
  | .general => loss && cause
  | .listed => civil79 b loss cause || civil80 b loss cause

/-! ## MOF87-078 items (一), (八), (十) -/

/-- MOF87-008 para. 2 (MOF87-078(一)): the agency and its branches (`agencyGroup`) may not
bid, bid as an agent, or advise a bidder in a project they represent. -/
@[legal_model] def conflict8 (agencyGroup bidders bidAgents advisers : List Nat) : Bool :=
  agencyGroup.any fun a => decide (a ∈ bidders ∨ a ∈ bidAgents ∨ a ∈ advisers)

theorem conflict8_iff (g b ba ad : List Nat) :
    conflict8 g b ba ad = true ↔ ∃ a ∈ g, a ∈ b ∨ a ∈ ba ∨ a ∈ ad := by
  simp [conflict8]

theorem branch_bids8 :
    conflict8 [1, 2] [2, 5] [] [] = true ∧ conflict8 [1, 2] [5] [6] [7] = false := by decide

/-- MOF87-038: a bond is refunded within 5 working days of the withdrawal notice, the award
notice (losers) or the contract (winner); `start` is that day. Delay caused by the bidder
itself is no breach. -/
@[legal_model] def depositDue38 (cal : Calendar) (start : Nat) : Option Nat := (available cal start [] false)[4]?

@[legal_model] def depositLate38 (cal : Calendar) (start today : Nat) (refunded : Option Nat)
    (bidderCause : Bool) : Option Bool :=
  if bidderCause then some false
  else (depositDue38 cal start).map fun d =>
    match refunded with
    | some r => decide (d < r)
    | none => decide (d < today)

theorem deposit38_same_count (cal : Calendar) (s : Nat) : depositDue38 cal s = awardDue cal s :=
  rfl

theorem deposit38_cause (cal : Calendar) (s t : Nat) (r : Option Nat) :
    depositLate38 cal s t r true = some false := rfl

theorem deposit38_example :
    depositLate38 (List.replicate 9 true) 0 6 none false = some true ∧
    depositLate38 (List.replicate 9 true) 0 5 none false = some false := by decide

/-- MOF87-078(十) is limited to disclosure before opening (`Tender.disclosureRisk`). -/
theorem leak78_after_opening (r c : Nat) (h : c ≤ r) (n k o : Bool) :
    Tender.disclosureRisk r c n k o = false := by
  have : ¬ r < c := by omega
  simp [Tender.disclosureRisk, this]

/-! ## MOF87-079 with GPR-071 -/

/-- MOF87-079: a corrected Order 87 breach that still (possibly) affects the result follows
GPR-071 para. 1. -/
theorem mof79_route (i : Impact) (hi : i ≠ .none) (p : Phase) (a : Alternatives) (l : Bool) :
    supervise { order87Art77or78 := true, corrected := true, remainingImpact := i } p a l =
      some (outcome p (!a.pool.isEmpty) l) := by
  simp [supervise, Irregularity.triggered, hi]

/-- MOF87-079 has no "依法被认定为中标无效" branch (GPR-071 para. 2 has one for breaches
of the Law or the Regulation). -/
theorem mof79_no_invalidity_route (p : Phase) (a : Alternatives) (l : Bool) :
    supervise { order87Art77or78 := true, corrected := true, invalidBySeparateRule := true }
      p a l = none ∧
    (supervise { otherLawOrRegulation := true, invalidBySeparateRule := true } p a l).isSome =
      true := by
  simp [supervise, Irregularity.triggered]

/-! ## MOF87-081 with MOF87-062 and GPR-075 -/

theorem warn81_iff (a : CommitteeAct) (s : Bool) :
    (committee a s).warning = true ↔ committeeBreach a = true ∧ s = true := by
  simp [committee]

/-- Overlap: joint scoring of subjective factors (MOF87-062(四)) gets a warning only if
serious under MOF87-081, but if read as "未…独立评审" GPR-075 imposes a warning and a fine of
2000–2万 without a seriousness condition. -/
theorem scoring_two_rules81 :
    (committee .jointSubjectiveScoring false).warning = false ∧
    (committee .jointSubjectiveScoring false).correction = true ∧
    (expert { departedFromIndependentReview := true }).lowerBand = true := by decide

/-! ## MOF87-082 with GPR-077 -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Fault82 where
  | idle | abuse | neglect | favouritism | otherBreach
  deriving DecidableEq, Repr

/-- GPR-077 names 滥用职权、玩忽职守、徇私舞弊; MOF87-082 adds 懒政怠政 and "等". -/
@[legal_model] def reg77Names82 : Fault82 → Bool
  | .abuse | .neglect | .favouritism => true
  | _ => false

/-- 懒政怠政 is reached by MOF87-082 but not by the GPR-077 sanction; referral to judicial
organs needs only suspicion of a crime. -/
theorem idle82_outside77 :
    reg77Names82 .idle = false ∧ liab77 .other (reg77Names82 .idle) false = none ∧
    (liab77 .other (reg77Names82 .abuse) false).isSome = true ∧
    oversightReferral true true = true := by decide

end RuleGauge.Deepen.ContestLaw

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Deepen.ContestLaw

@[legal_model] def ruleGPL051 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 51, "条文"⟩,
      "供应商对政府采购活动事项有疑问的，可以向采购人提出询问，采购人应当及时作出答复，但答复的内容不得涉及商业秘密。"⟩
    methods := [.literal, .systematic]
    conclusion := "询问3个工作日内答复(条例第52条)、不得涉商业秘密；超授权转向采购人"
    scopeNote := "仅剩判断：答复内容是否涉及商业秘密、询问事项是否属政府采购活动事项；“及时”按实施条例第52条3个工作日计算（inquiryBreach51）" }
  @RuleGauge.Deepen.ContestLaw.inquiryBreach51

@[legal_model] def ruleGPL053 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 53, "条文"⟩,
      "采购人应当在收到供应商的书面质疑后七个工作日内作出答复，并以书面形式通知质疑供应商和其他有关供应商，但答复的内容不得涉及商业秘密。"⟩
    methods := [.literal, .systematic]
    conclusion := "七个工作日内书面答复并通知质疑供应商和其他有关供应商，不得涉商业秘密"
    scopeNote := "仅剩判断：哪些供应商属“其他有关供应商”、答复内容是否涉及商业秘密" }
  (
    @RuleGauge.Deepen.ContestLaw.servedAll53,
    @RuleGauge.Deepen.ContestLaw.replyBreach53)

@[legal_model] def ruleGPL054 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 54, "条文"⟩,
      "采购人委托采购代理机构采购的，供应商可以向采购代理机构提出询问或者质疑，采购代理机构应当依照本法第五十一条、第五十三条的规定就采购人委托授权范围内的事项作出答复。"⟩
    methods := [.literal, .systematic]
    conclusion := "委托范围内代理机构按第51、53条同一期限答复，范围外告知向采购人提出"
    scopeNote := "仅剩判断：事项是否在委托授权范围内（按委托协议认定）；超范围时告知供应商的期限条文未规定" }
  @RuleGauge.Deepen.ContestLaw.agencyDuty54

@[legal_model] def ruleGPL056 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 56, "条文"⟩,
      "政府采购监督管理部门应当在收到投诉后三十个工作日内，对投诉事项作出处理决定，并以书面形式通知投诉人和与投诉事项有关的当事人。"⟩
    methods := [.literal, .systematic]
    conclusion := "三十个工作日内作出决定(扣除条例第58条时间)并书面通知投诉人和有关当事人"
    scopeNote := "仅剩判断：哪些当事人“与投诉事项有关”；送达方式见94号令，不在本条" }
  @RuleGauge.Deepen.ContestLaw.decisionBreach56

@[legal_model] def ruleGPL081 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 81, "条文"⟩,
      "政府采购监督管理部门对供应商的投诉逾期未作处理的，给予直接负责的主管人员和其他直接责任人员行政处分。"⟩
    methods := [.literal, .systematic]
    conclusion := "三十个工作日期满未作决定(含期满后才作出)→主管人员和直接责任人员处分"
    scopeNote := "仅剩判断：处分种类与幅度（由任免机关依公务员法等裁量）；期满后才作出的决定也算逾期，现有lateComplaintAction只看未作决定（late_decision81）" }
  (
    @RuleGauge.Deepen.ContestLaw.overdue81,
    @RuleGauge.Deepen.ContestLaw.action81)

@[legal_model] def ruleGPL057 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 57, "条文"⟩,
      "政府采购监督管理部门在处理投诉事项期间，可以视具体情况书面通知采购人暂停采购活动，但暂停时间最长不得超过三十日。"⟩
    methods := [.literal, .systematic]
    conclusion := "书面暂停的三十日上限（首日不计、第30日遇节假日按94号令第42条顺延）与恢复"
    scopeNote := "仅剩判断：是否需要暂停（“视具体情况”）、节假日由日历输入（不足时待核）；暂停通知须在收到投诉至作出决定之间书面发出（pauseNotice57）；短于30日的通知期限同样顺延属一种读法" }
  @RuleGauge.Deepen.ContestLaw.pauseNotice57

@[legal_model] def ruleGPL058 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 58, "条文"⟩,
      "投诉人对政府采购监督管理部门的投诉处理决定不服或者政府采购监督管理部门逾期未作处理的，可以依法申请行政复议或者向人民法院提起行政诉讼。"⟩
    methods := [.literal, .systematic]
    conclusion := "不服或逾期未处理→依法申请行政复议或提起行政诉讼；逾期未处理：2024-01-01起申请且属未履行法定职责的先复议（法第58条“依法”接行政复议法第23条第1款(三)），此前任选；日期不全不下结论"
    scopeNote := "仅剩判断：投诉人是否“不服”、知道或者应当知道之日（被申请人能否证明更早知道）、逾期未处理投诉是否属行政复议法第11条“未履行法定职责”情形、是否因不可抗力等正当理由耽误期限、是否本辖区重大复杂案件、哪些日子是法定休假日（外部日历）；已编：复议60日（行政复议法2023修订第20、21、24、25、88条 https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250306_1958905.html ）、起诉6个月与复议后15日、五年上限、一审法院层级（行政诉讼法第14、15、26、45、46条 https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250306_1958903.html ；法释〔2018〕1号第64、66、134条 https://www.court.gov.cn/fabu/xiangqing/80342.html ）、逾期未处理的起算（行政复议法实施条例第16条 https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250306_1958904.html ）、月期间与顺延（民法典第201–203条、民事诉讼法第85条）；2024-01-01前作出的决定按旧法确定复议机关，不在本行（现行法）范围；与行政复议法第23条：本条“依法”把先后交给复议法，默认读作不冲突（relief58Default）；若认为两法冲突，属新的一般规定与旧的特别规定不一致，按立法法第105条第1款由全国人大常委会裁决，不能直接用第103条（Reading58.npcsc105 交人工核）；gpl58_vs_recon23 只作文字对照" }
  @RuleGauge.Deepen.ContestLaw.relief58

@[legal_model] def ruleGPL059 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 59, "条文"⟩,
      "政府采购监督管理部门应当加强对政府采购活动及集中采购机构的监督检查。监督检查的主要内容是：（一）有关政府采购的法律、行政法规和规章的执行情况；（二）采购范围、采购方式和采购程序的执行情况；（三）政府采购人员的职业素质和专业技能。"⟩
    methods := [.literal, .systematic]
    conclusion := "监督检查对象(采购活动及集中采购机构)与三项主要内容"
    scopeNote := "仅剩判断：各项执行情况是否合规、检查是否“加强”" }
  (
    @RuleGauge.Deepen.ContestLaw.items59,
    @RuleGauge.Deepen.ContestLaw.findings59)

@[legal_model] def ruleGPL061 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 61, "条文"⟩,
      "集中采购机构应当建立健全内部监督管理制度。采购活动的决策和执行程序应当明确，并相互监督、相互制约。经办采购的人员与负责采购合同审核、验收人员的职责权限应当明确，并相互分离。"⟩
    methods := [.literal, .systematic]
    conclusion := "经办与审核验收岗位分离；未分离转条例第69条(一)(仅集中采购机构，警告无情节门槛)"
    scopeNote := "仅剩判断：内部监督管理制度是否健全、决策与执行程序是否明确并相互制约、职责权限是否明确" }
  @RuleGauge.Deepen.ContestLaw.conduct61

@[legal_model] def ruleGPL062 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 62, "条文"⟩,
      "集中采购机构的采购人员应当具有相关职业素质和专业技能，符合政府采购监督管理部门规定的专业岗位任职要求。集中采购机构对其工作人员应当加强教育和培训；对采购人员的专业水平、工作实绩和职业道德状况定期进行考核。采购人员经考核不合格的，不得继续任职。"⟩
    methods := [.literal, .systematic]
    conclusion := "考核三项(专业水平、工作实绩、职业道德)；考核不合格后不得继续任职"
    scopeNote := "仅剩判断：职业素质与专业技能是否具备、考核是否合格、教育培训是否“加强”；“定期”周期与岗位任职要求由监管部门规定，三部规范未给" }
  (
    @RuleGauge.Deepen.ContestLaw.items62,
    @RuleGauge.Deepen.ContestLaw.servesAfterFail62)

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
  (
    @RuleGauge.Deepen.ContestLaw.resultDue43,
    @RuleGauge.Deepen.ContestLaw.resultLate43)

@[legal_model] def ruleGPL075 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 75, "条文"⟩,
      "采购人未依法公布政府采购项目的采购标准和采购结果的，责令改正，对直接负责的主管人员依法给予处分。"⟩
    methods := [.literal, .systematic]
    conclusion := "采购标准始终须公开；结果在采购活动完成后公布(第63条)；后果仅改正和主管人员处分"
    scopeNote := "仅剩判断：采购活动何时“完成”、公布媒体是否为指定媒体；结果公告时限按条例第43条（resultLate43），同一行为另触条例第68条(二)→法第71条，处罚更重（result_two_sanctions63）；现有publicAction未区分活动是否完成(定理existing75_ignores_completion)"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 63, "条文"⟩,
      "政府采购项目的采购标准应当公开。采用本法规定的采购方式的，采购人在采购活动完成后，应当将采购结果予以公布。"⟩, .relatedProvision, "标准公开；结果在采购活动完成后公布，与条例第43条两个工作日公告衔接"⟩] }
  @RuleGauge.Deepen.ContestLaw.resultSanction63D

@[legal_model] def ruleGPL064 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 64, "条文"⟩,
      "采购人必须按照本法规定的采购方式和采购程序进行采购。任何单位和个人不得违反本法规定，要求采购人或者采购工作人员向其指定的供应商进行采购。"⟩
    methods := [.literal, .systematic]
    conclusion := "采购方式程序违法经条例第68条(一)转法第71条；指定供应商禁令；行政机关或授权组织滥用行政权力指定的，按反垄断法（2022）第39、61条由上级机关责令改正、处分责任人员"
    scopeNote := "仅剩判断：采购方式与程序是否符合本法、指定供应商的要求是否“违反本法规定”、指定者是否以行政权力限定（反垄断法第39条事实）；第2句在三部规范中无对应罚则（designation64_no_sanction 只是本项目定义的计算结果）；反垄断法条文据复核报告引文与官方转载，未另取官方原件" }
  @RuleGauge.Deepen.ContestLaw.designation64D

@[legal_model] def ruleGPL065 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 65, "条文"⟩,
      "政府采购监督管理部门应当对政府采购项目的采购活动进行检查，政府采购当事人应当如实反映情况，提供有关材料。"⟩
    methods := [.literal, .systematic]
    conclusion := "检查配合义务；采购人代理机构拒绝→第71条、虚假→第72条，供应商两者均→第77条"
    scopeNote := "仅剩判断：所反映情况是否如实、提供的材料是否齐全真实" }
  @RuleGauge.Deepen.ContestLaw.route65

@[legal_model] def ruleGPL066 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 66, "条文"⟩,
      "政府采购监督管理部门应当对集中采购机构的采购价格、节约资金效果、服务质量、信誉状况、有无违法行为等事项进行考核，并定期如实公布考核结果。"⟩
    methods := [.literal, .systematic]
    conclusion := "五项考核事项及定期如实公布；未做转第82条第1款"
    scopeNote := "仅剩判断：考核结果是否“如实”；“定期”周期法未规定" }
  (
    @RuleGauge.Deepen.ContestLaw.items66,
    @RuleGauge.Deepen.ContestLaw.assess66)

@[legal_model] def ruleGPL068 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 68, "条文"⟩,
      "审计机关应当对政府采购进行审计监督。政府采购监督管理部门、政府采购各当事人有关政府采购活动，应当接受审计机关的审计监督。"⟩
    methods := [.literal, .systematic]
    conclusion := "审计对象(监管部门与各当事人)；发现违法通报财政"
    scopeNote := "仅剩判断：其他主体是否属“政府采购当事人”（第14条以“等”收尾）、主体是否国有或国有资本控股主导、审计管辖所依的财政财务隶属关系（审计法第31条）；已编：国家机关和国有企业事业组织接受全部财政财务收支审计，其他当事人只就政府采购活动接受审计（审计法2021修正第2、18、22、27条 https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250306_1958897.html ）；审计机关检查、查询、封存等程序（审计法第34–38条）与本条不直接相关，不编" }
  @RuleGauge.Deepen.ContestLaw.auditee68

@[legal_model] def ruleGPL069 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 69, "条文"⟩,
      "监察机关应当加强对参与政府采购活动的国家机关、国家公务员和国家行政机关任命的其他人员实施监察。"⟩
    methods := [.literal, .systematic]
    conclusion := "监察对象(国家机关、公务员、行政机关任命人员)；发现违法通报财政"
    scopeNote := "仅剩判断：人员是否“参与政府采购活动”、行政机关任命的其他人员及其他人员是否从事公务或依法履行公职（监察法第15条(二)(六)）；已编：2018-03-20前按行政监察法（对象为国家行政机关、其公务员和行政机关任命的其他人员，见 https://www.court.gov.cn/zixun/xiangqing/403.html ），当日起按监察法第3、15条（ https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250310_1958921.html ）；空档：监察法只监察公职人员，本条列名的“国家机关”无对应（organ_gap_2018）；行政监察法只及行政机关，其他国家机关及其公务员2018年前无对应（other_organs_gap_1997）；监察法另及公办单位、国企管理人员（law2018_wider）；监察调查程序与本条不直接相关，不编" }
  @RuleGauge.Deepen.ContestLaw.monitored69

@[legal_model] def ruleGPL071 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 71, "条文"⟩,
      "采购人、采购代理机构有下列情形之一的，责令限期改正，给予警告，可以并处罚款，对直接负责的主管人员和其他直接责任人员，由其行政主管部门或者有关机关给予处分，并予通报：（一）应当采用公开招标方式而擅自采用其他方式采购的；（二）擅自提高采购标准的；（三）以不合理的条件对供应商实行差别待遇或者歧视待遇的；（四）在招标采购过程中与投标人进行协商谈判的；（五）中标、成交通知书发出后不与中标、成交供应商签订采购合同的；（六）拒绝有关部门依法实施监督检查的。"⟩
    methods := [.literal, .systematic]
    conclusion := "六项情形→限期改正、警告(无情节门槛)、可并处10万元以下罚款(实施条例第66条)、两类责任人员处分、通报"
    scopeNote := "仅剩判断：六项事实、条件是否“不合理”、提高标准是否“擅自”、未签合同由哪一方拒签、哪些日子是法定休假日（外部日历）；处分由行政主管部门决定；影响结果的处理见第73条(Remedy)；第（五）项30日按民法典第201、203、204条（ https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250312_1958939.html ）末日逢法定休假日顺延（unsigned71Rolled）；已有 Deepen/ContestLaw unsigned71 未顺延，见 unsigned71_holiday_fix" }
  @RuleGauge.Deepen.ContestLaw.unsigned71

@[legal_model] def ruleGPL072 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 72, "条文"⟩,
      "采购人、采购代理机构及其工作人员有下列情形之一，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，处以罚款，有违法所得的，并处没收违法所得，属于国家机关工作人员的，依法给予行政处分：（一）与供应商或者采购代理机构恶意串通的；（二）在采购过程中接受贿赂或者获取其他不正当利益的；（三）在有关部门依法实施的监督检查中提供虚假情况的；（四）开标前泄露标底的。"⟩
    methods := [.literal, .systematic]
    conclusion := "四类行为：构成犯罪→刑责；否则罚款5万至25万、有所得没收、国家机关工作人员处分"
    scopeNote := "仅剩判断：四项事实（恶意串通、不正当利益、虚假情况、泄露标底）、是否构成犯罪、是否国家机关工作人员；条文构成犯罪一支未写处分，按字面建模" }
  @RuleGauge.Deepen.ContestLaw.effect72

@[legal_model] def ruleGPL073 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 73, "条文"⟩,
      "有前两条违法行为之一影响中标、成交结果或者可能影响中标、成交结果的，按下列情况分别处理：（一）未确定中标、成交供应商的，终止采购活动；（二）中标、成交供应商已经确定但采购合同尚未履行的，撤销合同，从合格的中标、成交候选人中另行确定中标、成交供应商；（三）采购合同已经履行的，给采购人、供应商造成损失的，由责任人承担赔偿责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "影响或可能影响后的三种处理，对照条例第71条"
    scopeNote := "仅剩判断：是否“影响或者可能影响”中标成交结果、损失与责任人；本条第(二)项未规定无合格候选人(条例第71条补为重新采购，law73_no_fallback)；部分履行在本条与条例第71条均无规定（partial73）" }
  @RuleGauge.Deepen.ContestLaw.law73

@[legal_model] def ruleGPL074 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 74, "条文"⟩,
      "采购人对应当实行集中采购的政府采购项目，不委托集中采购机构实行集中采购的，由政府采购监督管理部门责令改正；拒不改正的，停止按预算向其支付资金，由其上级行政主管部门或者有关机关依法给予其直接负责的主管人员和其他直接责任人员处分。"⟩
    methods := [.literal, .systematic]
    conclusion := "通用目录项目不委托集中采购机构→责令改正，拒不改正停拨资金和处分"
    scopeNote := "仅剩判断：项目是否列入集中采购目录、属通用还是部门/本单位特殊要求（按目录认定）、是否“拒不改正”；部门集中采购项目是否属本条“应当实行集中采购的政府采购项目”待律师（律师清单第70条）；departmental_outside74 只是本项目定义（按“不委托集中采购机构”只取通用目录）的计算结果" }
  @RuleGauge.Deepen.ContestLaw.trigger74

@[legal_model] def ruleGPL079 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 79, "条文"⟩,
      "政府采购当事人有本法第七十一条、第七十二条、第七十七条违法行为之一，给他人造成损失的，并应依照有关民事法律规定承担民事责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "限第71、72、77条违法致损"
    scopeNote := "仅剩判断：是否造成损失、因果关系与赔偿数额（依民事法律）；第74、76条违法不在本条（outside79）" }
  (
    @RuleGauge.Deepen.ContestLaw.civil79,
    @RuleGauge.Deepen.ContestLaw.civilD)

@[legal_model] def ruleMOF87080 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 80, "条文"⟩,
      "政府采购当事人违反本办法规定，给他人造成损失的，依法承担民事责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "违反本办法任何规定致损"
    scopeNote := "仅剩判断：是否造成损失、因果关系与赔偿数额；本条覆盖违反87号令的任何行为，宽于法第79条（outside79对照）" }
  @RuleGauge.Deepen.ContestLaw.civil80

@[legal_model] def ruleMOF87078 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 78, "条文"⟩,
      "采购人、采购代理机构有下列情形之一的，由财政部门责令限期改正，情节严重的，给予警告，对直接负责的主管人员和其他直接责任人员，由其行政主管部门或者有关机关给予处分，并予通报；采购代理机构有违法所得的，没收违法所得，并可以处以不超过违法所得3倍、最高不超过3万元的罚款，没有违法所得的，可以处以1万元以下的罚款：（一）违反本办法第八条第二款规定的；（二）设定最低限价的；（三）未按照规定进行资格预审或者资格审查的；（四）违反本办法规定确定招标文件售价的；（五）未按规定对开标、评标活动进行全程录音录像的；（六）擅自终止招标活动的；（七）未按照规定进行开标和组织评标的；（八）未按照规定退还投标保证金的；（九）违反本办法规定进行重新评审或者重新组建评标委员会进行评标的；（十）开标前泄露已获取招标文件的潜在投标人的名称、数量或者其他可能影响公平竞争的有关招标投标情况的；（十一）未妥善保存采购文件的；（十二）其他违反本办法规定的情形。"⟩
    methods := [.literal, .systematic]
    conclusion := "十二项行为；第(一)项代理机构及分支机构投标代理咨询、第(八)项保证金5个工作日退还、第(十)项开标前泄露；仅代理机构罚款上限"
    scopeNote := "仅剩判断：第（三）（五）（六）（七）（九）（十一）（十二）项是否“按规定”、第（四）项售价是否超成本（成本外部输入）、保证金迟退是否因投标人自身原因、情节严重、违法所得数额与罚款裁量" }
  (
    @RuleGauge.Deepen.ContestLaw.conflict8,
    @RuleGauge.Deepen.ContestLaw.depositDue38,
    @RuleGauge.Deepen.ContestLaw.depositLate38)

@[legal_model] def ruleMOF87082 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 82, "条文"⟩,
      "财政部门应当依法履行政府采购监督管理职责。财政部门及其工作人员在履行监督管理职责中存在懒政怠政、滥用职权、玩忽职守、徇私舞弊等违法违纪行为的，依照政府采购法、《中华人民共和国公务员法》、《中华人民共和国行政监察法》、政府采购法实施条例等国家有关规定追究相应责任；涉嫌犯罪的，移送司法机关处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "财政失职(含懒政怠政)追责与涉嫌犯罪移送；对照条例第77条"
    scopeNote := "仅剩判断：懒政怠政、滥用职权、玩忽职守、徇私舞弊的认定、是否涉嫌犯罪；所引《行政监察法》已核实失效：《监察法》2018-03-20通过、主席令第三号公布、自公布之日起施行，《行政监察法》同时废止（现第78条，https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250310_1958921.html ；公布日 https://www.court.gov.cn/zixun/xiangqing/87202.html ）；本办法2017-10-01施行时该法有效，2018-03-20起援引应读作监察法（cited_supervision_law）" }
  @RuleGauge.Deepen.ContestLaw.reg77Names82

end RuleGauge.Sources.Deepen.ContestLaw

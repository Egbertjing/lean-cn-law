-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Calendar
namespace RuleGauge.Contest

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Subject where
  | documents | procedure | result | cancellation
  deriving DecidableEq, Repr, BEq

/-- For a document select the legally relevant event from the file; do
not silently pick whichever of two dates extends the limitation period. -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Event where
  | fileReceived (day : Nat) | fileNoticeEnd (day : Nat)
  | stageEnd (day : Nat) | resultNoticeEnd (day : Nat) | cancellationStageEnd (day : Nat)
  deriving DecidableEq, Repr

@[legal_model] def Event.subject : Event → Subject
  | .fileReceived _ | .fileNoticeEnd _ => .documents
  | .stageEnd _ => .procedure
  | .resultNoticeEnd _ => .result
  | .cancellationStageEnd _ => .cancellation

@[legal_model] def Event.day : Event → Nat
  | .fileReceived d | .fileNoticeEnd d | .stageEnd d | .resultNoticeEnd d
  | .cancellationStageEnd d => d

/-- The earlier of the statutory 应知 day and a recorded day of actual knowledge (GPL-052
"知道或者应知"). Used only to check, under `Knowledge.review` / `.actual`, whether counting
from the earlier actual knowledge would make the challenge late. It is not a lower bound of
a timely filing (see `Objection.inTime`). -/
@[legal_model] def trigger (e : Event) (actual : Option Nat) := min e.day (actual.getD e.day)

theorem trigger_le (e : Event) (actual : Option Nat) : trigger e actual ≤ e.day :=
  Nat.min_le_left _ _

@[legal_model] def standing (s : Subject) (participant obtained : Bool) :=
  participant || (decide (s = .documents) && obtained)

theorem potential_only_file (s : Subject) (obtained : Bool) :
    standing s false obtained = true ↔ s = .documents ∧ obtained = true := by
  simp [standing]

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Responder where
  | buyer | delegatedAgent | referToBuyer
  deriving DecidableEq, Repr

@[legal_model] def responder (submittedToAgent delegated inScope : Bool) : Responder :=
  if !submittedToAgent then .buyer
  else if delegated && inScope then .delegatedAgent else .referToBuyer

theorem outside_mandate (delegated : Bool) :
    responder true delegated false = .referToBuyer := by simp [responder]

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive FilingMode where
  | self | representative (identity matters powers term signed filed : Bool)
  deriving Repr

@[legal_model] def FilingMode.authorized : FilingMode → Bool
  | .self => true
  | .representative i m p t s f => i && m && p && t && s && f

/-- MOF94-012 (challenge letter) / MOF94-018 (complaint letter). `signature`: signed
or personally sealed by the natural person, or by the legal representative, principal
or authorised representative of an entity ("签字或者盖章"), not only a handwritten
signature. `legalGrounds`: legal grounds are stated. Art. 18 requires them in a
complaint; art. 12 asks only for the "necessary" ones in a challenge, so their absence
there is a check (`ChallengeState.verifyLetter`), never a finding. -/
@[legal_model] structure Letter where
  mode : FilingMode
  naturalPerson : Bool
  signature : Bool
  organizationSeal : Bool
  inChinese : Bool
  contact : Bool
  dated : Bool
  request : Bool
  facts : Bool
  legalGrounds : Bool
  evidence : Bool
  deriving Repr

@[legal_model] def Letter.complete (l : Letter) : Bool :=
  l.mode.authorized && l.signature && (l.naturalPerson || l.organizationSeal) &&
    l.inChinese && l.contact && l.dated && l.request && l.facts && l.legalGrounds && l.evidence

theorem entity_requires_seal (l : Letter) (org : l.naturalPerson = false)
    (ok : l.complete = true) : l.organizationSeal = true := by
  simp [Letter.complete,org] at ok
  exact ok.1.1.1.1.1.1.1.2

@[legal_model] structure Objection where
  event : Event
  actualKnowledge : Option Nat
  filed : Filing
  participant : Bool
  obtained : Bool
  allegesOwnHarm : Bool
  projectIdentified : Bool
  letter : Letter
  issues : List Nat
  oneShotClause : Bool := false
  priorSameStage : Bool := false
  deriving Repr

/-- The 7 working days run from the statutory 应知 day only (GPR-053, MOF94-010/011
fix it per subject). Whether earlier actual knowledge advances the clock is not settled
(GPL-052 "知道或者应知"; no official reading found), so it is never used to find
a challenge late; see `ChallengeState.verifyKnowledge`. -/
@[legal_model] def Objection.origin (x : Objection) := x.event.day

/-- Earlier of the statutory 应知 day and a recorded actual-knowledge day (`trigger`). -/
@[legal_model] def Objection.earliest (x : Objection) := trigger x.event x.actualKnowledge

/-- GPL-052 / GPR-053 / MOF94-010: the challenge is in time when it is sent (posting day
counts, MOF94-042) no later than the last day `e`. The texts fix only when the period ends;
nothing makes a challenge filed before the statutory 应知 day (e.g. during the result notice
period) late: filing shows the supplier already knew, and "知道或者应知" both start the
period. Fix of review3 r5 #1: the old test used `earliest` as a lower bound, so a challenge
filed inside the notice period with no recorded actual-knowledge day was `untimely` and the
later complaint `noPrior`. -/
@[legal_model] def Objection.inTime (x : Objection) (e : Nat) : Bool := postBy 0 e x.filed

theorem inTime_iff (x : Objection) (e : Nat) :
    x.inTime e = true ↔ x.filed.day ≤ e ∧ x.filed.day ≤ x.filed.received := by
  simp [Objection.inTime, postBy]

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive ChallengeState where
  | missingCalendar | wrongPerson | untimely | verifyKnowledge | verifyLetter | repeatedStage
  | proceed
  deriving DecidableEq, Repr

/-- 质疑期从哪天起算。GPL-052 写"知道或者应知"；GPR-053 只界定"应知"之日，没有说实际
知道不算。 -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Knowledge where
  /-- 只从 GPR-053 / MOF94-010、011 的法定"应知"节点起算，更早的实际知情不提前起算。
  这是本项目选择不适用"知道"一支，不是条例第53条的规定（review3 r5 #6、r7 #5）。 -/
  | statutory
  /-- 按法定节点不晚、按更早实际知情已晚的，交人工核（`verifyKnowledge`）。 -/
  | review
  /-- 按 GPL-052 文义适用"知道"一支：记载的实际知情日早于应知日时从实际知情日起算，
  按它算已过七个工作日的判逾期（`untimely`）。 -/
  | actual
  deriving DecidableEq, Repr

-- 建议口径（律师清单第25条，待律师确认；第三轮复核后改）：记载了早于法定"应知"日的实际知情日、按它算已过七个工作日的，交人工核（`verifyKnowledge`）。理由：法第52条"知道或者应知"按文义"知道"一支有效，条例第53条只界定"应知"之日；表头排序"按字面读"在"救济从宽"之前，但直接判逾期会剥夺救济，所以交人工而不判。另两种读法：`challenge … .statutory`（只从应知日起算）、`challenge … .actual`（从实际知情日起算，已晚判逾期）
/-- A check for later escalation, never a licence to refuse physical receipt.
`untimely`: sent after the last day counted from the statutory 应知 day, or (only with
`k = .actual`) after the last day counted from an earlier recorded actual-knowledge day.
A challenge sent before the statutory day is never late on that account (`early_not_untimely`).
`verifyKnowledge` (only with `k = .review`): timely when counted from the statutory day,
but late if counted from the earlier day of actual knowledge. `verifyLetter` (only with
`letterCheck`): a field of MOF94-012 is missing or the necessity of legal grounds must be
judged. -/
@[legal_model] def challenge (cal : Calendar) (x : Objection) (k : Knowledge := .review)
    (letterCheck : Bool := true) : ChallengeState :=
  if !(standing x.event.subject x.participant x.obtained && x.allegesOwnHarm) then .wrongPerson
  else match due cal x.origin .challenge with
    | none => .missingCalendar
    | some e =>
      if !x.inTime e then .untimely
      else if k != .statutory && (due cal x.earliest .challenge).all (· < x.filed.day) then
        (if k == .actual then .untimely else .verifyKnowledge)
      else if letterCheck && !(x.projectIdentified && x.letter.complete && !x.issues.isEmpty) then
        .verifyLetter
      else if x.oneShotClause && x.priorSameStage then .repeatedStage
      else .proceed

theorem challenge_gate {cal : Calendar} {x : Objection} {k : Knowledge}
    (h : challenge cal x k = .proceed) :
    standing x.event.subject x.participant x.obtained = true ∧ x.allegesOwnHarm = true ∧
      ∃ d, due cal x.origin .challenge = some d ∧ x.inTime d = true ∧
        x.letter.complete = true := by
  unfold challenge at h
  split at h
  · contradiction
  rename_i person
  simp at person
  split at h
  · contradiction
  rename_i d hd
  split at h
  · contradiction
  rename_i time
  split at h
  · split at h <;> contradiction
  split at h
  · contradiction
  rename_i fields
  simp at time fields
  exact ⟨person.1,person.2,d,hd,time,fields.1.2⟩

theorem trigger_eq_day (e : Event) (actual : Option Nat)
    (h : ¬ ∃ k, actual = some k ∧ k < e.day) : trigger e actual = e.day := by
  cases actual with
  | none => simp [trigger]
  | some k =>
    have : ¬ k < e.day := fun lt => h ⟨k, rfl, lt⟩
    simp [trigger]; omega

/-- `verifyKnowledge` arises only from a recorded actual-knowledge day strictly before
the statutory day. -/
theorem knowledge_review_needs_earlier {cal : Calendar} {x : Objection} {k : Knowledge}
    {lc : Bool} (h : challenge cal x k lc = .verifyKnowledge) :
    ∃ k, x.actualKnowledge = some k ∧ k < x.event.day := by
  refine Classical.byContradiction fun no => ?_
  have same : x.earliest = x.origin := trigger_eq_day _ _ no
  unfold challenge at h
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i d hd
  split at h
  · contradiction
  rename_i time
  split at h
  · rename_i late
    rw [same, hd] at late
    have t := (inTime_iff _ _).mp (by simpa using time)
    have l : d < x.filed.day := by simp at late; exact late.2
    omega
  · repeat' split at h
    all_goals contradiction

/-- A challenge sent within 7 working days of the statutory day is never found late under
the default `.statutory` reading or under `.review`, whatever the earlier actual knowledge
(only the literal `.actual` reading counts from that earlier day). -/
theorem statutory_window_not_untimely {cal : Calendar} {x : Objection} {d : Nat}
    {k : Knowledge} {lc : Bool} (hk : k ≠ .actual)
    (hd : due cal x.origin .challenge = some d) (ok : x.inTime d = true) :
    challenge cal x k lc ≠ .untimely := by
  unfold challenge
  split
  · simp
  · simp only [hd, ok, Bool.not_true]
    repeat' split
    all_goals simp_all

/-- review3 r5 #1: a challenge sent on or before the statutory 应知 day (e.g. inside the
result notice period), with or without a recorded actual-knowledge day, is never `untimely`
under `.statutory` or `.review`: GPL-052 / GPR-053 only fix when the period ends. -/
theorem early_not_untimely {cal : Calendar} {x : Objection} {d : Nat} {k : Knowledge}
    {lc : Bool} (hk : k ≠ .actual) (hd : due cal x.origin .challenge = some d)
    (early : x.filed.day ≤ x.event.day) (post : x.filed.day ≤ x.filed.received) :
    challenge cal x k lc ≠ .untimely := by
  have := (due_after_start hd).1
  have o : x.origin = x.event.day := rfl
  exact statutory_window_not_untimely hk hd ((inTime_iff _ _).mpr ⟨by omega, post⟩)

/-- Reverse check for review3 r5 #1 on an all-working-day calendar: a result notice ends on
day 1, the supplier files on day 0 (inside the notice period) and no actual-knowledge day is
recorded. Before the fix: `untimely` (and the complaint `noPrior`); now `proceed`, the same
as with `actualKnowledge := some 0`. -/
@[legal_model] def earlyObjection : Objection :=
  { event := .resultNoticeEnd 1, actualKnowledge := none, filed := ⟨0, none⟩,
    participant := true, obtained := false, allegesOwnHarm := true, projectIdentified := true,
    letter := ⟨.self, false, true, true, true, true, true, true, true, true, true⟩,
    issues := [1] }

theorem early_objection_proceeds :
    challenge (List.replicate 20 true) earlyObjection = .proceed ∧
    challenge (List.replicate 20 true) { earlyObjection with actualKnowledge := some 0 } =
      .proceed ∧
    challenge (List.replicate 20 true) earlyObjection .review = .proceed ∧
    challenge (List.replicate 20 true) earlyObjection .actual = .proceed := by
  decide +kernel

/-- The `.actual` reading (GPL-052 "知道" literally): actual knowledge on day 0, statutory day
20, filed on day 21 — inside 7 working days of day 20, outside 7 of day 0. Default (`.review`,
律师清单第25条第三轮改): review; `.statutory`: proceed; `.actual`: untimely. -/
@[legal_model] def knewEarlier : Objection :=
  { earlyObjection with event := .resultNoticeEnd 20, actualKnowledge := some 0 }

theorem knowledge_readings :
    challenge (List.replicate 40 true) { knewEarlier with filed := ⟨21, none⟩ } = .verifyKnowledge ∧
    challenge (List.replicate 40 true) { knewEarlier with filed := ⟨21, none⟩ } .statutory =
      .proceed ∧
    challenge (List.replicate 40 true) { knewEarlier with filed := ⟨21, none⟩ } .actual =
      .untimely := by
  decide +kernel

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Region where
  | ordinary (authority : Nat)
  | jointSameLevel (agreed : Option Nat) (firstReceipt : Nat)
  | jointDifferent (first : Nat × Nat) (others : List (Nat × Nat))
  deriving Repr

/-- Higher numeric rank is the higher budget level. Multiple distinct
offices at the highest level require a further jurisdiction check. -/
@[legal_model] def authority : Region → Option Nat
  | .ordinary a => some a
  | .jointSameLevel a first => some (a.getD first)
  | .jointDifferent a rest =>
    let all := a::rest
    let highest := all.foldl (fun n x => max n x.1) 0
    match ((all.filter (fun x => x.1 == highest)).map Prod.snd).eraseDups with
    | [office] => some office
    | _ => none

theorem agreed_first (a f : Nat) :
    authority (.jointSameLevel (some a) f) = some a := rfl

@[legal_model] structure Complaint where
  prior : Objection
  filed : Filing
  response : Option Nat
  dissatisfied : Bool
  letter : Letter
  region : Region
  office : Nat
  members : List Nat
  signers : List Nat
  respondents : Nat
  otherSuppliers : Nat
  copies : Nat
  priorHistory : Bool
  issues : List Nat
  answerIssues : List Nat
  disposed : List Nat
  properChannel : Bool
  otherRequired : Bool
  deriving Repr

@[legal_model] def united (members signers : List Nat) : Bool :=
  !members.isEmpty && (decide members.Nodup && decide (members.Perm signers))

theorem joint_all (ms ss : List Nat) :
    united ms ss = true ↔ ms ≠ [] ∧ ms.Nodup ∧ ms.Perm ss := by
  simp [united]

theorem joint_exact (ms ss : List Nat) (h : united ms ss = true) (i : Nat) :
    i ∈ ms ↔ i ∈ ss := ((joint_all ..).mp h).2.2.mem_iff

theorem unrelated_signer : united [1,2] [1,2,3] = false := by decide +kernel

@[legal_model] def Complaint.paper (z : Complaint) : Bool :=
  z.letter.complete && z.priorHistory && z.respondents > 0 && !z.issues.isEmpty &&
    z.respondents + z.otherSuppliers ≤ z.copies

@[legal_model] def withinScope (prior derived requests : List Nat) : Bool :=
  requests.all (fun i => decide (i ∈ prior ∨ i ∈ derived))

theorem scope_iff (ps ds rs : List Nat) :
    withinScope ps ds rs = true ↔ ∀ i ∈ rs, i ∈ ps ∨ i ∈ ds := by
  simp [withinScope]

@[legal_model] def Complaint.fresh (z : Complaint) : Bool :=
  z.issues.all (fun i => decide (i ∉ z.disposed))

@[legal_model] def Complaint.hasAnswer (z : Complaint) : Bool :=
  match z.response with
  | none => false
  | some d => decide (z.prior.filed.received ≤ d ∧ d ≤ z.filed.day)

@[legal_model] def Complaint.conditions (z : Complaint) : Bool :=
  z.properChannel && z.otherRequired && z.fresh && united z.members z.signers &&
    withinScope z.prior.issues (if z.hasAnswer then z.answerIssues else []) z.issues

/-- `verifyPriorLetter` / `verifyKnowledge` / `verifyRepeated`: whether the prior challenge
was "依法" (MOF94-019(一)) turns on a judgement the code cannot make (a form defect of the
challenge letter, which MOF94-013 forbids refusing; earlier actual knowledge; or a second
challenge to the same stage where the documents asked for one challenge per stage, which
MOF94-010 para. 2 allows but attaches no consequence to). -/
@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive Admission where
  | verifyCalendar | verifyChronology | verifyOffice | checkConflict | noPrior
  | verifyPriorLetter | verifyKnowledge | verifyRepeated | early | expired
  | noGround | correctOnce | reject | redirect | accept
  deriving DecidableEq, Repr

/-- The three correction states distinguish a first notice, a late
or still deficient cure, and a timely resubmission with an updated letter. -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Cure where
  | first | resubmitted (last filed : Nat)
  deriving Repr

@[legal_model] def examine (z : Complaint) (cure : Cure) : Admission :=
  match authority z.region with
  | none => .verifyOffice
  | some office =>
    let incomplete := !z.paper
    let inadmissible := !z.conditions
    if office ≠ z.office ∧ (incomplete || inadmissible) then .checkConflict
    else if office ≠ z.office then .redirect
    else if (match cure with | .resubmitted last day => decide (last < day) | .first => false)
      then .reject
    else if incomplete then match cure with | .first => .correctOnce | .resubmitted .. => .reject
    else if inadmissible then .reject else .accept

@[legal_model] def chronology (z : Complaint) (c : Cure) : Bool :=
  (match z.response with
   | none => true
   | some d => decide (z.prior.filed.received ≤ d)) &&
  (match c with
   | .first => true
   | .resubmitted last day => decide (z.filed.received ≤ day ∧ z.filed.received ≤ last))

/-- First day a complaint may be filed. GPL-055 / MOF94-017 fix the last day at
15 working days after the reply period `r`; a supplier who has already received
the answer and is dissatisfied need not wait for `r` to pass (财政部国库司 2021 年
网民咨询答复: 可在提出质疑后的7个工作日及答复期满后的15个工作日内投诉; 转载
https://ggj.huainan.gov.cn/xxyd/551564087.html ; 指导性案例41号的受理日期与此相符,
该案要点不涉期限). Without an answer the complaint opens after `r`. -/
@[legal_model] def complaintStart (z : Complaint) (r : Nat) : Nat :=
  if z.hasAnswer then min r (z.response.getD r) else r + 1

/-- 质疑函有形式缺陷时，是否仍算 MOF94-019(一)"已依法进行质疑"。 -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive PriorLetter where
  /-- 按期、由有资格的人提出的质疑即"依法"，质疑函缺项不影响投诉受理。 -/
  | lawful
  /-- 旧做法：质疑函缺项交人工核（`verifyPriorLetter`）。 -/
  | review
  deriving DecidableEq, Repr

/-- `.review` 才在受理时复查质疑函字段。 -/
@[legal_model] def PriorLetter.check : PriorLetter → Bool
  | .lawful => false
  | .review => true

-- 建议口径（律师清单第26条，待律师确认）：质疑函形式有缺项（如缺联系方式、"必要的"法律依据）不影响"已依法进行质疑"，投诉照常往下审（94号令第13条不得拒收期内质疑函；受理条件不额外收紧）；另一读法：`intake … (prior := .review)`（交人工核）
-- 建议口径（律师清单第25条）：受理时按 `k`（默认 `.statutory`）判断先前质疑是否逾期
@[legal_model] def intake (cal : Calendar) (z : Complaint) (cure : Cure := .first)
    (k : Knowledge := .review) (prior : PriorLetter := .lawful) : Admission :=
  if !chronology z cure then .verifyChronology else
  match challenge cal z.prior k prior.check with
  | .missingCalendar => .verifyCalendar
  | .verifyLetter => .verifyPriorLetter
  | .verifyKnowledge => .verifyKnowledge
  | .repeatedStage => .verifyRepeated
  | .proceed =>
    match due cal z.prior.filed.received .reply with
    | none => .verifyCalendar
    | some r =>
      match due cal r .complaint with
      | none => .verifyCalendar
      | some endDay =>
        if z.filed.day < complaintStart z r then .early
        else if !postBy (complaintStart z r) endDay z.filed then .expired
        else if z.hasAnswer && !z.dissatisfied && z.response.getD r ≤ r then .noGround
        else examine z cure
  | _ => .noPrior

theorem accepted_paper {z : Complaint} {c : Cure} (h : examine z c = .accept) :
    z.paper = true ∧ z.conditions = true ∧ authority z.region = some z.office := by
  simp only [examine] at h
  split at h
  · contradiction
  rename_i office he
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i eq
  have ho : office = z.office := by simpa using eq
  cases c <;> simp at h
  all_goals repeat' split at h
  all_goals simp_all

theorem intake_gate {cal : Calendar} {z : Complaint} {c : Cure} {k : Knowledge}
    {p : PriorLetter} (h : intake cal z c k p = .accept) :
    challenge cal z.prior k p.check = .proceed ∧ z.paper = true ∧ z.conditions = true ∧
    authority z.region = some z.office ∧
      ∃ r e, due cal z.prior.filed.received .reply = some r ∧
        due cal r .complaint = some e ∧ complaintStart z r ≤ z.filed.day ∧
        postBy (complaintStart z r) e z.filed = true := by
  unfold intake at h
  split at h
  · contradiction
  split at h
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · rename_i hp
    split at h
    · contradiction
    rename_i r hr
    split at h
    · contradiction
    rename_i e he
    split at h
    · contradiction
    rename_i late
    split at h
    · contradiction
    rename_i within
    split at h
    · contradiction
    obtain ⟨a,b,d⟩ := accepted_paper h
    exact ⟨hp,a,b,d,r,e,hr,he,Nat.le_of_not_lt late,by simpa using within⟩
  · contradiction

theorem examine_not_early (z : Complaint) (c : Cure) : examine z c ≠ .early := by
  unfold examine
  split
  · simp
  · simp only
    repeat' split
    all_goals simp

/-- `.early` only arises when the filing day precedes the opening day. -/
theorem early_before {cal : Calendar} {z : Complaint} {c : Cure} {k : Knowledge}
    {p : PriorLetter} (h : intake cal z c k p = .early) : ∃ r, z.filed.day < complaintStart z r := by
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
    rename_i r _
    split at h
    · contradiction
    split at h
    · exact ⟨r, by assumption⟩
    split at h
    · contradiction
    split at h
    · contradiction
    · exact absurd h (examine_not_early z c)
  · contradiction

/-- With an answer in hand the complaint is never premature (国库司 2021 答复). -/
theorem answered_not_early {cal : Calendar} {z : Complaint} {c : Cure} {k : Knowledge}
    {p : PriorLetter} (h : z.hasAnswer = true) : intake cal z c k p ≠ .early := by
  intro e
  obtain ⟨r, lt⟩ := early_before e
  simp only [complaintStart, h, ite_true] at lt
  simp only [Complaint.hasAnswer] at h
  split at h
  · contradiction
  · rename_i d hd
    simp only [hd, Option.getD_some] at lt
    simp at h
    omega

/-- "未依法质疑" (`noPrior`) is concluded only for the wrong person or a late challenge; a
defective challenge letter, earlier actual knowledge, or a repeated challenge of the same
stage goes to review instead (MOF94-013, MOF94-019(一); review3 r5 #3: MOF94-010 para. 2 lets
the documents ask for one challenge per stage but states no consequence, and MOF94-013 forbids
refusing a challenge sent within the period). -/
theorem noPrior_reasons {cal : Calendar} {z : Complaint} {c : Cure} {k : Knowledge}
    {p : PriorLetter} (h : intake cal z c k p = .noPrior) :
    challenge cal z.prior k p.check = .wrongPerson ∨
      challenge cal z.prior k p.check = .untimely := by
  unfold intake at h
  split at h
  · contradiction
  generalize hs : challenge cal z.prior k p.check = s at h
  cases s <;> simp at h ⊢
  all_goals (repeat' split at h) <;> simp_all [examine]
  all_goals (repeat' split at h) <;> simp_all

/-- Under the `.review` reading a letter defect in the prior challenge is passed on as a
review state (before the 09-01 fix it became `noPrior`, complaint not admissible). Under
the default `.lawful` reading the letter fields are not rechecked at intake (律师清单第26条). -/
theorem letter_defect_reviewed {cal : Calendar} {z : Complaint} {c : Cure} {k : Knowledge}
    (ok : chronology z c = true) (h : challenge cal z.prior k = .verifyLetter) :
    intake cal z c k .review = .verifyPriorLetter := by
  simp [intake, ok, PriorLetter.check, h]

/-- review3 r5 #3: a second in-period challenge to the same stage under a one-challenge clause
goes to review at intake (`verifyRepeated`), never `noPrior` (before the fix the complaint
was not admissible). -/
theorem repeated_stage_reviewed {cal : Calendar} {z : Complaint} {c : Cure} {k : Knowledge}
    {p : PriorLetter} (ok : chronology z c = true) (h : challenge cal z.prior k p.check = .repeatedStage) :
    intake cal z c k p = .verifyRepeated := by
  simp [intake, ok, h]

end RuleGauge.Contest

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Contest.Procedure

@[legal_model] def ruleGPL052 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 52, "条文"⟩,
      "供应商认为采购文件、采购过程和中标、成交结果使自己的权益受到损害的，可以在知道或者应知其权益受到损害之日起七个工作日内，以书面形式向采购人提出质疑。"⟩
    methods := [.literal, .systematic]
    conclusion := "七工作日从法定应知节点起算；在应知日当天或之前（如中标公告期内）提出的质疑不判逾期；记载了更早实际知情日、按它算已晚的，默认交人工核（Knowledge.review）；另两种读法 Knowledge.statutory 只从应知节点起算、Knowledge.actual 按法第52条“知道”一支判逾期"
    scopeNote := "仅剩判断：供应商主张的权益受损是否成立（代码只看是否主张）、两种采购文件节点按证据选择、实际知情日的认定；实际知情早于应知节点时是否提前起算无官方口径：默认交人工核（条例第53条只界定“应知”之日，“知道”一支按法第52条文义仍有效），见律师清单第25条"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 10, "条文"⟩,
      "供应商认为采购文件、采购过程、中标或者成交结果使自己的权益受到损害的，可以在知道或者应知其权益受到损害之日起7个工作日内，以书面形式向采购人、采购代理机构提出质疑。采购文件可以要求供应商在法定质疑期内一次性提出针对同一采购程序环节的质疑。"⟩, .companionNorm, "损害主张七工作日（从法定应知节点起算，应知日之前提出的不判逾期）和同环节一次条款（违反时原文无后果，投诉受理时交人工核）"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 53, "条文"⟩,
      "政府采购法第五十二条规定的供应商应知其权益受到损害之日，是指：（一）对可以质疑的采购文件提出质疑的，为收到采购文件之日或者采购文件公告期限届满之日；（二）对采购过程提出质疑的，为各采购程序环节结束之日；（三）对中标或者成交结果提出质疑的，为中标或者成交结果公告期限届满之日。"⟩, .companionNorm, "文件取得公告届满过程结束结果公告届满分别起算；只从这些节点起算"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 12, "条文"⟩,
      "供应商提出质疑应当提交质疑函和必要的证明材料。质疑函应当包括下列内容：（一）供应商的姓名或者名称、地址、邮编、联系人及联系电话；（二）质疑项目的名称、编号；（三）具体、明确的质疑事项和与质疑事项相关的请求；（四）事实依据；（五）必要的法律依据；（六）提出质疑的日期。供应商为自然人的，应当由本人签字；供应商为法人或者其他组织的，应当由法定代表人、主要负责人，或者其授权代表签字或者盖章，并加盖公章。"⟩, .companionNorm, "质疑函字段项目及签字或盖章；缺项只作待核"⟩] }
  (
    @RuleGauge.Contest.Event.subject,
    @RuleGauge.Contest.Event.day,
    @RuleGauge.Contest.trigger,
    @RuleGauge.Contest.Objection.origin,
    @RuleGauge.Contest.Objection.earliest,
    @RuleGauge.Contest.Objection.inTime,
    @RuleGauge.Contest.challenge,
    @RuleGauge.Contest.earlyObjection,
    @RuleGauge.Contest.knewEarlier)

@[legal_model] def ruleMOF94011 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 11, "条文"⟩,
      "提出质疑的供应商（以下简称质疑供应商）应当是参与所质疑项目采购活动的供应商。潜在供应商已依法获取其可质疑的采购文件的，可以对该文件提出质疑。对采购文件提出质疑的，应当在获取采购文件或者采购文件公告期限届满之日起7个工作日内提出。"⟩
    methods := [.literal, .systematic]
    conclusion := "参与者与合法取得文件者资格"
    scopeNote := "仅剩判断：是否参与所质疑项目采购活动、潜在供应商是否“依法获取”采购文件" }
  @RuleGauge.Contest.standing

@[legal_model] def ruleGPL051 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 51, "条文"⟩,
      "供应商对政府采购活动事项有疑问的，可以向采购人提出询问，采购人应当及时作出答复，但答复的内容不得涉及商业秘密。"⟩
    methods := [.literal, .systematic]
    conclusion := "询问3个工作日内答复(条例第52条)、不得涉商业秘密；超授权转向采购人"
    scopeNote := "仅剩判断：答复内容是否涉及商业秘密、询问事项是否属政府采购活动事项；“及时”按实施条例第52条3个工作日计算（inquiryBreach51）"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 54, "条文"⟩,
      "采购人委托采购代理机构采购的，供应商可以向采购代理机构提出询问或者质疑，采购代理机构应当依照本法第五十一条、第五十三条的规定就采购人委托授权范围内的事项作出答复。"⟩, .relatedProvision, "委托范围内代理机构按第51、53条同一期限答复，范围外告知向采购人提出"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 52, "条文"⟩,
      "采购人或者采购代理机构应当在3个工作日内对供应商依法提出的询问作出答复。供应商提出的询问或者质疑超出采购人对采购代理机构委托授权范围的，采购代理机构应当告知供应商向采购人提出。政府采购评审专家应当配合采购人或者采购代理机构答复供应商的询问和质疑。"⟩, .companionNorm, "超授权转向与询问答复主体"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 5, "条文"⟩,
      "采购人负责供应商质疑答复。采购人委托采购代理机构采购的，采购代理机构在委托授权范围内作出答复。县级以上各级人民政府财政部门（以下简称财政部门）负责依法处理供应商投诉。"⟩, .companionNorm, "答复主体与财政部门管辖"⟩] }
  @RuleGauge.Contest.responder

@[legal_model] def ruleMOF94008 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 8, "条文"⟩,
      "供应商可以委托代理人进行质疑和投诉。其授权委托书应当载明代理人的姓名或者名称、代理事项、具体权限、期限和相关事项。供应商为自然人的，应当由本人签字；供应商为法人或者其他组织的，应当由法定代表人、主要负责人签字或者盖章，并加盖公章。代理人提出质疑和投诉，应当提交供应商签署的授权委托书。"⟩
    methods := [.literal, .systematic]
    conclusion := "授权委托材料及签章"
    scopeNote := "仅剩判断：授权委托书是否真实、“相关事项”的范围；授权代表可签质疑函、投诉书，但授权委托书只能由法定代表人或主要负责人签章（rep_signs_letter_not_poa）" }
  @RuleGauge.Contest.FilingMode.authorized

@[legal_model] def ruleGPR055 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 55, "条文"⟩,
      "供应商质疑、投诉应当有明确的请求和必要的证明材料。供应商投诉的事项不得超出已质疑事项的范围。"⟩
    methods := [.literal, .systematic]
    conclusion := "请求证据和议题范围"
    scopeNote := "仅剩判断：请求是否“明确”、证明材料是否“必要”；冲突：94号令第20条允许基于答复内容的新投诉事项，超出本条“不得超出已质疑事项的范围”（reg55_vs_order20）"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 8, "条文"⟩,
      "供应商可以委托代理人进行质疑和投诉。其授权委托书应当载明代理人的姓名或者名称、代理事项、具体权限、期限和相关事项。供应商为自然人的，应当由本人签字；供应商为法人或者其他组织的，应当由法定代表人、主要负责人签字或者盖章，并加盖公章。代理人提出质疑和投诉，应当提交供应商签署的授权委托书。"⟩, .companionNorm, "授权委托材料及签章"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 12, "条文"⟩,
      "供应商提出质疑应当提交质疑函和必要的证明材料。质疑函应当包括下列内容：（一）供应商的姓名或者名称、地址、邮编、联系人及联系电话；（二）质疑项目的名称、编号；（三）具体、明确的质疑事项和与质疑事项相关的请求；（四）事实依据；（五）必要的法律依据；（六）提出质疑的日期。供应商为自然人的，应当由本人签字；供应商为法人或者其他组织的，应当由法定代表人、主要负责人，或者其授权代表签字或者盖章，并加盖公章。"⟩, .companionNorm, "质疑函字段项目及签字或盖章；缺项只作待核"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 18, "条文"⟩,
      "投诉人投诉时,应当提交投诉书和必要的证明材料，并按照被投诉采购人、采购代理机构（以下简称被投诉人）和与投诉事项有关的供应商数量提供投诉书的副本。投诉书应当包括下列内容：（一）投诉人和被投诉人的姓名或者名称、通讯地址、邮编、联系人及联系电话；（二）质疑和质疑答复情况说明及相关证明材料；（三）具体、明确的投诉事项和与投诉事项相关的投诉请求；（四）事实依据；（五）法律依据；（六）提起投诉的日期。投诉人为自然人的，应当由本人签字；投诉人为法人或者其他组织的，应当由法定代表人、主要负责人，或者其授权代表签字或者盖章，并加盖公章。"⟩, .companionNorm, "投诉书副本字段与签章"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 39, "条文"⟩,
      "质疑函和投诉书应当使用中文。质疑函和投诉书的范本，由财政部制定。"⟩, .companionNorm, "非中文质疑函不进入proceed，非中文投诉书不被直接受理"⟩] }
  (
    @RuleGauge.Contest.Letter.complete,
    @RuleGauge.Contest.withinScope)

@[legal_model] def ruleMOF94005 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 5, "条文"⟩,
      "采购人负责供应商质疑答复。采购人委托采购代理机构采购的，采购代理机构在委托授权范围内作出答复。县级以上各级人民政府财政部门（以下简称财政部门）负责依法处理供应商投诉。"⟩
    methods := [.literal, .systematic]
    conclusion := "答复主体与财政部门管辖"
    scopeNote := "仅剩判断：质疑事项是否在委托授权范围内；投诉管辖层级见第6条"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 6, "条文"⟩,
      "供应商投诉按照采购人所属预算级次，由本级财政部门处理。跨区域联合采购项目的投诉，采购人所属预算级次相同的，由采购文件事先约定的财政部门负责处理，事先未约定的，由最先收到投诉的财政部门负责处理；采购人所属预算级次不同的，由预算级次最高的财政部门负责处理。"⟩, .relatedProvision, "跨区同级约定或首收及不同层级最高级"⟩] }
  @RuleGauge.Contest.authority

@[legal_model] def ruleMOF94009 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 9, "条文"⟩,
      "以联合体形式参加政府采购活动的，其投诉应当由组成联合体的所有供应商共同提出。"⟩
    methods := [.literal, .systematic]
    conclusion := "成员不重复且全员共同提出"
    scopeNote := "代理人按授权映射回委托人" }
  @RuleGauge.Contest.united

@[legal_model] def ruleMOF94018 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 18, "条文"⟩,
      "投诉人投诉时,应当提交投诉书和必要的证明材料，并按照被投诉采购人、采购代理机构（以下简称被投诉人）和与投诉事项有关的供应商数量提供投诉书的副本。投诉书应当包括下列内容：（一）投诉人和被投诉人的姓名或者名称、通讯地址、邮编、联系人及联系电话；（二）质疑和质疑答复情况说明及相关证明材料；（三）具体、明确的投诉事项和与投诉事项相关的投诉请求；（四）事实依据；（五）法律依据；（六）提起投诉的日期。投诉人为自然人的，应当由本人签字；投诉人为法人或者其他组织的，应当由法定代表人、主要负责人，或者其授权代表签字或者盖章，并加盖公章。"⟩
    methods := [.literal, .systematic]
    conclusion := "投诉书副本字段与签章"
    scopeNote := "仅剩判断：“与投诉事项有关的供应商”有哪些、投诉事项是否具体明确、证明材料是否必要及真实" }
  @RuleGauge.Contest.Complaint.paper

@[legal_model] def ruleMOF94019 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 19, "条文"⟩,
      "投诉人应当根据本办法第七条第二款规定的信息内容，并按照其规定的方式提起投诉。投诉人提起投诉应当符合下列条件：（一）提起投诉前已依法进行质疑；（二）投诉书内容符合本办法的规定；（三）在投诉有效期限内提起投诉；（四）同一投诉事项未经财政部门投诉处理；（五）财政部规定的其他条件。"⟩
    methods := [.literal, .systematic]
    conclusion := "依法质疑时限同一事项未经处理；未依法质疑只认主体不符、逾期；同环节重复质疑交人工核（verifyRepeated）；第（五）项财政部规定的其他条件作外部条件列表（截至2026-12-13为空）"
    scopeNote := "仅剩判断：质疑函形式缺陷或更早知情是否构成未依法质疑、同一投诉事项是否已经处理、财库〔2007〕1号四（投诉事项处于保密阶段的须提供信息来源或有效证据，否则为无效投诉事项）是否属第94号令第19条（五）所称\"财政部规定的其他条件\"、投诉事项是否处于保密阶段；第（五）项：截至核查日2026-12-13未查到第94号令施行后财政部另行规定的受理条件，编为外部条件列表mofOther94（默认空）；列表为空时第（五）项不增加任何要求，受理条件只剩前四项（empty_list_four_items、empty_list_intake、empty_list_accept_needs_four）；财政部一旦出台规定，把条件填进mofOther94（filled_list_bites）；查过：第94号令 https://www.mof.gov.cn/gp/xxgkml/tfs/201801/t20180102_2791702.htm ；中国政府采购网财政部文件栏全部15页目录 https://www.ccgp.gov.cn/zcfg/mof/index.htm （标题含投诉、质疑的只有财库〔2007〕1号 https://www.ccgp.gov.cn/zcfg/mof/201311/t20131113_3591922.htm ，标\"有效\"）；https://gks.mof.gov.cn/ztztz/zhengfucaigouguanli/ 全部21页目录（只有质疑函与投诉书范本 https://gks.mof.gov.cn/ztztz/zhengfucaigouguanli/201802/t20180201_2804588.htm ，属第（二）项）；财政部令第103号第十三批废止失效目录 https://tfs.mof.gov.cn/caizhengbuling/202002/t20200211_3468472.htm 与第114号第十四批 https://tfs.mof.gov.cn/caizhengbuling/202401/t20240125_3927222.htm 均未列财库〔2007〕1号（第103号列了第20号令与财库〔2007〕2号）；财库〔2007〕1号其余各项（非当事人、被投诉人不是采购人或代理机构、未经质疑、超期、非法定方式提出、超出质疑范围）第94号令第17—21条已有；其第四项按投诉事项逐项剔除，作候选另编（validIssues2007），不进默认列表" }
  (
    @RuleGauge.Contest.Complaint.fresh,
    @RuleGauge.Contest.Complaint.conditions)

@[legal_model] def ruleGPL055 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 55, "条文"⟩,
      "质疑供应商对采购人、采购代理机构的答复不满意或者采购人、采购代理机构未在规定的时间内作出答复的，可以在答复期满后十五个工作日内向同级政府采购监督管理部门投诉。"⟩
    methods := [.literal, .systematic]
    conclusion := "从答复期满后起十五个工作日核不服或逾期"
    scopeNote := "仅剩判断：质疑供应商是否不满意答复（按其主张）；收到答复后可在答复期满前投诉（依据财政部国库司2021年网民咨询答复，淮南市转载 https://ggj.huainan.gov.cn/xxyd/551564087.html ；指导性案例41号日期印证）；未收到答复须等届满"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 17, "条文"⟩,
      "质疑供应商对采购人、采购代理机构的答复不满意，或者采购人、采购代理机构未在规定时间内作出答复的，可以在答复期满后15个工作日内向本办法第六条规定的财政部门提起投诉。"⟩, .companionNorm, "答复期满后十五工作日"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 10, "条文"⟩,
      "供应商认为采购文件、采购过程、中标或者成交结果使自己的权益受到损害的，可以在知道或者应知其权益受到损害之日起7个工作日内，以书面形式向采购人、采购代理机构提出质疑。采购文件可以要求供应商在法定质疑期内一次性提出针对同一采购程序环节的质疑。"⟩, .companionNorm, "损害主张七工作日（从法定应知节点起算，应知日之前提出的不判逾期）和同环节一次条款（违反时原文无后果，投诉受理时交人工核）"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 19, "条文"⟩,
      "投诉人应当根据本办法第七条第二款规定的信息内容，并按照其规定的方式提起投诉。投诉人提起投诉应当符合下列条件：（一）提起投诉前已依法进行质疑；（二）投诉书内容符合本办法的规定；（三）在投诉有效期限内提起投诉；（四）同一投诉事项未经财政部门投诉处理；（五）财政部规定的其他条件。"⟩, .companionNorm, "依法质疑时限同一事项未经处理；未依法质疑只认主体不符、逾期；同环节重复质疑交人工核（verifyRepeated）；第（五）项财政部规定的其他条件作外部条件列表（截至2026-12-13为空）"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 21, "条文"⟩,
      "财政部门收到投诉书后，应当在5个工作日内进行审查，审查后按照下列情况处理：（一）投诉书内容不符合本办法第十八条规定的，应当在收到投诉书5个工作日内一次性书面通知投诉人补正。补正通知应当载明需要补正的事项和合理的补正期限。未按照补正期限进行补正或者补正后仍不符合规定的，不予受理。（二）投诉不符合本办法第十九条规定条件的，应当在3个工作日内书面告知投诉人不予受理，并说明理由。（三）投诉不属于本部门管辖的，应当在3个工作日内书面告知投诉人向有管辖权的部门提起投诉。（四）投诉符合本办法第十八条、第十九条规定的，自收到投诉书之日起即为受理，并在收到投诉后8个工作日内向被投诉人和其他与投诉事项有关的当事人发出投诉答复通知书及投诉书副本。"⟩, .companionNorm, "首次补正逾期拒绝管辖转向和受理"⟩] }
  (
    @RuleGauge.Contest.Complaint.hasAnswer,
    @RuleGauge.Contest.complaintStart,
    @RuleGauge.Contest.PriorLetter.check,
    @RuleGauge.Contest.intake)

@[legal_model] def ruleMOF94021 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 21, "条文"⟩,
      "财政部门收到投诉书后，应当在5个工作日内进行审查，审查后按照下列情况处理：（一）投诉书内容不符合本办法第十八条规定的，应当在收到投诉书5个工作日内一次性书面通知投诉人补正。补正通知应当载明需要补正的事项和合理的补正期限。未按照补正期限进行补正或者补正后仍不符合规定的，不予受理。（二）投诉不符合本办法第十九条规定条件的，应当在3个工作日内书面告知投诉人不予受理，并说明理由。（三）投诉不属于本部门管辖的，应当在3个工作日内书面告知投诉人向有管辖权的部门提起投诉。（四）投诉符合本办法第十八条、第十九条规定的，自收到投诉书之日起即为受理，并在收到投诉后8个工作日内向被投诉人和其他与投诉事项有关的当事人发出投诉答复通知书及投诉书副本。"⟩
    methods := [.literal, .systematic]
    conclusion := "首次补正逾期拒绝管辖转向和受理"
    scopeNote := "仅剩判断：补正期限是否“合理”、多重缺陷并存时的处理（不自行裁决）；第（二）（三）项3个工作日的起算点原文未写，代码按审查完成日（解释选择）" }
  @RuleGauge.Contest.examine

@[legal_model] def ruleMOF94010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 10, "条文"⟩,
      "供应商认为采购文件、采购过程、中标或者成交结果使自己的权益受到损害的，可以在知道或者应知其权益受到损害之日起7个工作日内，以书面形式向采购人、采购代理机构提出质疑。采购文件可以要求供应商在法定质疑期内一次性提出针对同一采购程序环节的质疑。"⟩
    methods := [.literal, .systematic]
    conclusion := "损害主张七工作日（从法定应知节点起算，应知日之前提出的不判逾期）和同环节一次条款（违反时原文无后果，投诉受理时交人工核）"
    scopeNote := "仅剩判断：供应商实际“知道”之日（按更早实际知情算已晚的默认交人工核，律师清单第25条）、权益是否受到损害、两次质疑是否针对“同一采购程序环节”、采购文件一次性质疑要求被违反时第二次质疑是否仍有效（原文未写后果，verifyRepeated）"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 12, "条文"⟩,
      "供应商提出质疑应当提交质疑函和必要的证明材料。质疑函应当包括下列内容：（一）供应商的姓名或者名称、地址、邮编、联系人及联系电话；（二）质疑项目的名称、编号；（三）具体、明确的质疑事项和与质疑事项相关的请求；（四）事实依据；（五）必要的法律依据；（六）提出质疑的日期。供应商为自然人的，应当由本人签字；供应商为法人或者其他组织的，应当由法定代表人、主要负责人，或者其授权代表签字或者盖章，并加盖公章。"⟩, .relatedProvision, "质疑函字段项目及签字或盖章；缺项只作待核"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 19, "条文"⟩,
      "投诉人应当根据本办法第七条第二款规定的信息内容，并按照其规定的方式提起投诉。投诉人提起投诉应当符合下列条件：（一）提起投诉前已依法进行质疑；（二）投诉书内容符合本办法的规定；（三）在投诉有效期限内提起投诉；（四）同一投诉事项未经财政部门投诉处理；（五）财政部规定的其他条件。"⟩, .relatedProvision, "依法质疑时限同一事项未经处理；未依法质疑只认主体不符、逾期；同环节重复质疑交人工核（verifyRepeated）；第（五）项财政部规定的其他条件作外部条件列表（截至2026-12-13为空）"⟩] }
  @RuleGauge.Contest.chronology

end RuleGauge.Sources.Contest.Procedure

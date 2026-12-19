import Impact
import Observation

namespace Review
open Days Fields Impact CnLaw.Semantics.LegacyAcceptance

-- A and B have identical experimental eligibility. Outside is not an unknown answer.
def admissible (_ : Reading) (x : Input) := C x
def alternateDomain (x : Input) := (x.t.q = 140 ∨ x.t.q = 120) ∧ x.n < 77
def sample : Input := ⟨75,140,.accept,false⟩
theorem domains (x : Input) :
    (admissible .caseDeath x ↔ admissible .draftNotice x) ∧
    (admissible .caseDeath x ↔ alternateDomain x) ∧
    ¬(admissible .caseDeath x ∧ ¬admissible .draftNotice x) ∧
    ¬(admissible .draftNotice x ∧ ¬admissible .caseDeath x) := by
  unfold admissible C alternateDomain
  omega

theorem common : admissible .caseDeath sample ∧ admissible .draftNotice sample := by
  simp [admissible,C,sample]
theorem query {x : Input} (h : C x) : 77 ≤ x.t.q := by
  rcases h.2 with e|e <;> omega

def states (r : Reading) (x : Input) : State :=
  let check := fun d => assessAt some r 0 (.beforeDeath (some x.n)) d none
  (check x.t.q,match x.t.kind with | .silent => none | _ => some (check 76))
def composed (r : Reading) (x : Input) := judge x.t (states r x)

theorem links (x : Input) (h : C x) :
    composed .caseDeath x = oldStep x.n x.t ∧
    composed .draftNotice x = out x := by
  constructor
  · have e : states .caseDeath x = prev x.t := prev_exact _ _ (query h)
    unfold composed
    rw [e,base _ _ (query h)]
  · exact (reconstruction x h).symm

-- A' compares the day to a fixed cutoff without using the anchor or the calendar.
def clock (d : Nat) : Window :=
  if d < 60 then .within else if d = 60 then .unestablished else .late
def altStates (x : Input) : State :=
  (clock x.t.q, if let .silent := x.t.kind then none else some (clock 76))
def alt (x : Input) := judge x.t (altStates x)
theorem clock_exact (d n : Nat) :
    clock d = assessAt some .caseDeath 0 (.beforeDeath (some n)) d none := by
  have e : assessAt some .caseDeath 0 (.beforeDeath (some n)) d none =
      assessAt some .draftNotice 0 (.beforeDeath (some 0)) d none := by simp [assessAt,anchor]
  rw [e,window 0 d (by omega)]
  rfl
theorem state_equiv (x : Input) : altStates x = states .caseDeath x := by
  cases h : x.t.kind <;> simp [altStates,states,h,clock_exact _ x.n]
theorem equiv (x : Input) (h : C x) : alt x = oldStep x.n x.t := by
  unfold alt
  rw [state_equiv]
  exact (links x h).1

-- The two downstream requests are actual instructions at this inquiry.
-- A pending inquiry issues neither an order to join nor a final denial on the merits.
def joinNow (s : PartyStep) := decide (s = .joinAsCoPlaintiff)
def pending (s : PartyStep) := decide (s = .needsEvidence)
def retained : PartyStep → Option Bool
  | .needsEvidence => none
  | .exclude => some false
  | _ => some true
def outputs (s : PartyStep) := (s,joinNow s,pending s,retained s)
theorem all_equiv (x : Input) (h : C x) :
    outputs (alt x) = outputs (oldStep x.n x.t) := congrArg outputs (equiv x h)

theorem migrated : alt sample = .exclude := by
  rw [equiv sample common.1]
  exact march_declaration.2.2.2.2.1
theorem migrated_all (x : Input) (h : alternateDomain x) : alt x = .exclude := by
  have hx : C x := (domains x).2.1.mpr h
  exact (equiv x hx).trans (old_ex _ _ (query hx))

theorem local_diff :
    (states .caseDeath sample).2 = some .late ∧
    (states .draftNotice sample).2 = some .within ∧
    composed .caseDeath sample = .exclude ∧ composed .draftNotice sample = .joinAsCoPlaintiff := by
  refine ⟨rfl,rfl,?_,?_⟩
  · exact (links sample common.1).1.trans march_declaration.2.2.2.2.1
  · exact (links sample common.1).2.trans march_declaration.2.2.2.2.2

theorem changed_and_preserved :
    joinNow (composed .caseDeath sample) ≠ joinNow (composed .draftNotice sample) ∧
    pending (composed .caseDeath sample) = pending (composed .draftNotice sample) := by
  rw [local_diff.2.2.1,local_diff.2.2.2]
  decide

theorem pending_iff (x : Input) (h : C x) :
    pending (composed .caseDeath x) ≠ pending (composed .draftNotice x) ↔
      x.n = center x.t := by
  rw [(links x h).1,(links x h).2,old_ex _ _ (query h)]
  unfold out pending
  rw [normal x.t x.n (query h) h.1]
  cases k : x.t.kind <;> simp only [remainingParty] <;> (repeat' split) <;> simp <;> omega

theorem join_iff (x : Input) (h : C x) :
    joinNow (composed .caseDeath x) ≠ joinNow (composed .draftNotice x) ↔
      x.t.kind ≠ .waive ∧ center x.t < x.n ∧ x.t.willing = false := by
  rw [(links x h).1,(links x h).2,old_ex _ _ (query h)]
  unfold out joinNow
  rw [normal x.t x.n (query h) h.1]
  cases k : x.t.kind <;> cases w : x.t.willing <;> simp [remainingParty] <;>
    (repeat' split) <;> simp_all <;> omega

theorem pending_preserved (x : Input) (h : C x) (away : x.n ≠ center x.t) :
    pending (composed .caseDeath x) = pending (composed .draftNotice x) :=
  Classical.byContradiction (fun ne => away ((pending_iff x h).mp ne))

theorem waiver_join_preserved (x : Input) (h : C x) (w : x.t.kind = .waive) :
    joinNow (composed .caseDeath x) = joinNow (composed .draftNotice x) :=
  Classical.byContradiction (fun ne => ((join_iff x h).mp ne).1 w)

-- Keep the inquiry status, declaration kind, ordering and willingness. Omit S.
def keep (x : Input) := (Q x,x.t.kind,O x,x.t.willing)
def early : Input := ⟨10,140,.accept,false⟩
def lateNotice : Input := ⟨75,140,.accept,false⟩
def slice (x : Input) := C x ∧ x.t.q = 140 ∧ x.t.kind = .accept ∧ x.t.willing = false
theorem loss_pair : slice early ∧ slice lateNotice ∧ keep early = keep lateNotice ∧
    S early ≠ S lateNotice ∧ joinNow (out early) ≠ joinNow (out lateNotice) := by
  refine ⟨by simp [slice,C,early],by simp [slice,C,lateNotice],rfl,?_,?_⟩
  · change some Window.late ≠ some Window.within
    decide
  · change joinNow .exclude ≠ joinNow .joinAsCoPlaintiff
    decide

theorem loss : ¬∃ f : (Window × Kind × Option Bool × Bool) → Bool, ∀ x, slice x → f (keep x) = joinNow (out x) :=
  Observation.noDecoder (O := keep) (F := fun x => joinNow (out x))
    loss_pair.1 loss_pair.2.1 loss_pair.2.2.1 loss_pair.2.2.2.2
theorem loss_C : ¬∃ f : (Window × Kind × Option Bool × Bool) → Bool, ∀ x, C x → f (keep x) = joinNow (out x) := by
  rintro ⟨f,h⟩
  exact loss ⟨f,fun x hx => h x hx.1⟩

def opposite (a b : Option Bool) : Prop :=
  ∃ l r, a = some l ∧ b = some r ∧ l ≠ r
def answer (r : Reading) (x : Input) := retained (composed r x)
def inDomain (r : Reading) (x : Input) : Option (Option Bool) :=
  if x.n ≤ 76 ∧ (x.t.q = 120 ∨ x.t.q = 140) then some (answer r x) else none

theorem strong_diff (x : Input) (h : C x) :
    opposite (answer .caseDeath x) (answer .draftNotice x) ↔
      x.t.kind ≠ .waive ∧ center x.t < x.n := by
  unfold answer
  rw [(links x h).1,(links x h).2,old_ex _ _ (query h)]
  unfold out
  rw [normal x.t x.n (query h) h.1]
  cases k : x.t.kind <;> simp only [remainingParty] <;> (repeat' split) <;>
    simp [opposite,retained] <;> omega

theorem partition (x : Input) (h : C x) :
    composed .caseDeath x ≠ composed .draftNotice x ↔
    opposite (answer .caseDeath x) (answer .draftNotice x) ∨ x.n = center x.t := by
  rw [strong_diff x h,(links x h).1,(links x h).2]
  unfold out
  rw [delta _ _ h.1 (query h)]
  cases k : x.t.kind <;> simp [center,k] <;> omega

def edge : Input := ⟨16,140,.waive,false⟩
theorem negative_unknown :
    C edge ∧ answer .caseDeath edge = some false ∧ answer .draftNotice edge = none ∧
    (answer .caseDeath edge == some true) = (answer .draftNotice edge == some true) ∧
    answer .caseDeath edge ≠ answer .draftNotice edge ∧
    ¬opposite (answer .caseDeath edge) (answer .draftNotice edge) ∧
    inDomain .draftNotice edge = some none ∧
    inDomain .draftNotice ⟨77,140,.waive,false⟩ = none := by
  have h : C edge := by simp [C,edge]
  have e : answer .caseDeath edge = some false := rfl
  have f : answer .draftNotice edge = none := rfl
  refine ⟨h,e,f,rfl,?_,?_,rfl,rfl⟩
  · rw [e,f]; decide
  · rw [e,f]; simp [opposite]

theorem disjoint (x : Input) (h : C x) :
    ¬(opposite (answer .caseDeath x) (answer .draftNotice x) ∧
      pending (composed .caseDeath x) ≠ pending (composed .draftNotice x)) := by
  rw [strong_diff x h,pending_iff x h]
  omega

theorem concrete_opposite : opposite (answer .caseDeath sample) (answer .draftNotice sample) :=
  ⟨false,true,rfl,rfl,by decide⟩
end Review

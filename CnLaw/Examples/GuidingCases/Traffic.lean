import CnLaw.Examples.GuidingCases.Observation

/-! 指导案例90号，横道上的停步与明确示意。只检验停车让行这一项。
https://www.court.gov.cn/fabu/xiangqing/74122.html -/

namespace CnLaw.Examples.GuidingCases

/- GC90. Vehicle approaching an unsignalised crossing, pedestrian on the
   crossing. Only the stop-and-yield trigger, not all road safety duties.
   'signal' means an established explicit invitation to pass first. -/
inductive Motion where
  | walking | haltedByCar | waiting
  deriving DecidableEq, Repr
structure Encounter where
  motion : Motion
  signal : Bool
  deriving DecidableEq, Repr

def moving (e : Encounter) : Bool := decide (e.motion = .walking)
def stopDuty (e : Encounter) : Bool :=
  match e.motion with
  | .walking | .haltedByCar | .waiting => !e.signal

def gc90 : Encounter := ⟨.haltedByCar, false⟩
def invited : Encounter := ⟨.waiting, true⟩
def stoppedByApproach (e : Encounter) := {e with motion := .haltedByCar}

theorem case90 : moving gc90 = false ∧ stopDuty gc90 = true ∧
    stopDuty invited = false ∧ stopDuty ⟨.waiting, false⟩ = true := by decide

/-- Hold location and the exception fixed. No inference of intent. -/
theorem forced_stop_preserves_duty (e : Encounter) :
    stopDuty (stoppedByApproach e) = stopDuty e := by
  rcases e with ⟨m, s⟩
  cases m <;> cases s <;> decide

theorem motion_only_impossible :
    ¬ ∃ f : Bool → Bool, ∀ e, f (moving e) = stopDuty e :=
  observation_limit moving stopDuty gc90 invited (by decide) (by decide)

/-- The general criterion for any proposed feature set: no loss of information
    about the exception. We only require correctness on reachable observations. -/
theorem signal_necessary_sufficient {O : Type} (obs : Encounter → O) :
    (∃ f : O → Bool, ∀ e, f (obs e) = stopDuty e) ↔
    (∃ g : O → Bool, ∀ e, g (obs e) = e.signal) := by
  have law (e : Encounter) : stopDuty e = !e.signal := by
    rcases e with ⟨m, s⟩
    cases m <;> rfl
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨fun x => !(f x), fun e => by simp [hf, law]⟩
  · rintro ⟨g, hg⟩
    exact ⟨fun x => !(g x), fun e => by simp [hg, law]⟩

/-- none = exception status unverified. Distinguish from verified absence. -/
def assess90 (s : Option Bool) : Option Bool := s.map (!·)
def matches90 (s : Option Bool) (e : Encounter) : Prop :=
  s = none ∨ s = some e.signal

theorem evidence90_exact (s : Option Bool) (b : Bool) :
    assess90 s = some b ↔ (∀ e, matches90 s e → stopDuty e = b) := by
  constructor
  · intro h e he
    rcases e with ⟨m, signal⟩
    rcases he with h0 | h1
    · simp [h0, assess90] at h
    · rw [h1] at h
      cases m <;> simpa [assess90, stopDuty] using h
  · intro all
    cases s with
    | none =>
      have t := all gc90 (Or.inl rfl)
      have f := all invited (Or.inl rfl)
      exact False.elim ((by decide : stopDuty gc90 ≠ stopDuty invited) (t.trans f.symm))
    | some v =>
      have h := all ⟨.waiting, v⟩ (Or.inr rfl)
      simp [assess90, ← h, stopDuty]

/-- Even a whole sequence of moving/still readings can be identical. The
    two endings share the same stationary posture; only one has a signal.
    The prefix denotes earlier readings in the same encounter. -/
def motionStream (h : List Bool × Encounter) := h.1 ++ [moving h.2]
theorem whole_motion_history_insufficient (history : List Bool) :
    ¬ ∃ f : List Bool → Bool, ∀ e : Encounter,
      f (motionStream (history, e)) = stopDuty e := by
  rintro ⟨predict, correct⟩
  have a := correct gc90
  have b := correct invited
  have eq : motionStream (history, gc90) = motionStream (history, invited) := rfl
  rw [eq, b] at a
  exact (by decide : stopDuty invited ≠ stopDuty gc90) a

/- GC90. Each entry is one relevant pedestrian on this crossing.
   Unknown invitation cannot negate an established duty to another person. -/
def group90 (crossing : Option Bool) (signals : List (Option Bool)) : Option Bool :=
  if crossing != some true || signals.isEmpty then none
  else if some false ∈ signals then some true
  else if none ∈ signals then none else some false

theorem one90 (s : Option Bool) : group90 (some true) [s] = assess90 s := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

theorem any90 (xs : List (Option Bool)) (h : some false ∈ xs) :
    group90 (some true) xs = some true := by
  cases xs with
  | nil => simp at h
  | cons a xs => simp only [group90, h]; rfl

theorem controls90 :
    group90 (some true) [some true, some false] = some true ∧
    group90 (some true) [some true, none] = none ∧
    group90 (some true) [some true, some true] = some false ∧
    group90 none [some false] = none ∧ group90 (some true) [] = none := by decide

end CnLaw.Examples.GuidingCases

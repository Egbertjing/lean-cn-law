import Fields
namespace Impact
open Days CnLaw.Semantics.LegacyAcceptance CnLaw.Interpretation.NodeObservation
def oldStep (n : Nat) (t : Test) :=
  proceduralStep some .caseDeath 0 (.beforeDeath (some n))
    (match t.kind with
     | .accept => .accepted 76 none
     | .waive => .waived 76 none
     | .silent => .noneEstablished) t.q none t.willing

theorem old_ex (n : Nat) (t : Test) (hq : 77 ≤ t.q) : oldStep n t = .exclude := by
  have e (d : Nat) : assessAt some .caseDeath 0 (.beforeDeath (some n)) d none =
      assessAt some .draftNotice 0 (.beforeDeath (some 0)) d none := by simp [assessAt,anchor]
  have z : oldStep n t = result t 0 := by
    rcases t with ⟨q,k,w⟩
    cases k <;> simp only [oldStep,result,proceduralStep,e]
  rw [z,normal t 0 hq (by decide)]
  have l : 0 < center t := by unfold center; split <;> omega
  simp [l]
theorem delta (n : Nat) (t : Test) (hn : n ≤ 76) (hq : 77 ≤ t.q) :
    oldStep n t ≠ result t n ↔
      match t.kind with
      | .accept => 16 ≤ n
      | .waive => n = 16
      | .silent => t.q-60 ≤ n := by
  rw [old_ex n t hq, normal t n hq hn]
  cases h : t.kind <;> simp only [center,h,remainingParty] <;>
    (repeat' split) <;> simp <;> omega


theorem waiver_reuse (n : Nat) (t : Test) (hn : n ≤ 76) (hq : 77 ≤ t.q) (hw : t.kind = .waive) :
    (result t n = .exclude ↔ n ≠ 16) ∧
    result t n ≠ .participating ∧ result t n ≠ .joinAsCoPlaintiff := by
  rw [normal t n hq hn]
  simp only [center, hw]
  (repeat' split) <;> simp <;> omega

abbrev State := Window × Option Window
def source (n : Nat) (t : Test) : State :=
  (Fields.Q ⟨n,t⟩,Fields.S ⟨n,t⟩)
def prev (t : Test) : State :=
  (.late, match t.kind with | .silent => none | _ => some .late)
def judge (t : Test) (s : State) := Fields.recover s.1 s.2 t.kind t.willing

theorem prev_exact (n : Nat) (t : Test) (hq : 77 ≤ t.q) :
    (assessAt some .caseDeath 0 (.beforeDeath (some n)) t.q none,
      match t.kind with
      | .silent => none
      | _ => some (assessAt some .caseDeath 0 (.beforeDeath (some n)) 76 none)) = prev t := by
  have e (d : Nat) (hd : 77 ≤ d) :
      assessAt some .caseDeath 0 (.beforeDeath (some n)) d none = .late := by
    have a : assessAt some .caseDeath 0 (.beforeDeath (some n)) d none =
        assessAt some .draftNotice 0 (.beforeDeath (some 0)) d none := by simp [assessAt,anchor]
    rw [a,window 0 d (by omega)]
    (repeat' split) <;> first | omega | rfl
  rw [e _ hq]
  cases h : t.kind <;> simp only [prev,h] <;> rfl

theorem base (n : Nat) (t : Test) (hq : 77 ≤ t.q) :
    judge t (prev t) = oldStep n t := by
  rw [old_ex n t hq]
  cases h : t.kind <;> simp [judge,prev,h,Fields.recover,legacyParty]

theorem next (n : Nat) (t : Test) (hq : 77 ≤ t.q) :
    judge t (source n t) = result t n := by
  rcases t with ⟨q,k,w⟩
  change 77 ≤ q at hq
  have g : ¬q < 76 := by omega
  cases k <;> simp only [judge,source,Fields.recover,Fields.Q,Fields.S,Fields.atDay,
    result,proceduralStep,Nat.not_lt_zero,g,ite_false] <;> try rfl
  all_goals cases assessAt some .draftNotice 0 (.beforeDeath (some n)) 76 none <;> rfl

theorem state_diff (n : Nat) (t : Test) (hn : n ≤ 76) (hq : 77 ≤ t.q) :
    prev t ≠ source n t ↔ center t ≤ n := by
  rcases t with ⟨q,k,w⟩
  change 77 ≤ q at hq
  cases k <;> simp only [prev,source,Fields.Q,Fields.S,Fields.atDay,center,
    window n q (by omega),window n 76 hn,ne_eq,Prod.mk.injEq,Option.some.injEq] <;>
    (repeat' split) <;> simp <;> omega

theorem absorbed (n : Nat) (t : Test) (hn : n ≤ 76) (hq : 77 ≤ t.q) :
    (prev t ≠ source n t ∧ oldStep n t = result t n) ↔
      t.kind = .waive ∧ 16 < n := by
  rw [state_diff n t hn hq,show oldStep n t = result t n ↔ ¬ (oldStep n t ≠ result t n) from Classical.not_not.symm,delta n t hn hq]
  cases h : t.kind <;> simp [center,h] <;> omega

-- Query day is the instant. Both interpretations receive the same facts.
structure Case where
  notice : Nat
  kind : Kind
  willing : Bool
def test (x : Case) (q : Nat) : Test := ⟨q,x.kind,x.willing⟩
def scope (x : Case) (q : Nat) := x.notice ≤ 76 ∧ 77 ≤ q
def before (x : Case) (q : Nat) := some (prev (test x q))
def after (x : Case) (q : Nat) := some (source x.notice (test x q))
def parent (x : Case) (q : Nat) (s : State) := some (judge (test x q) s)

def witness (x : Case) (q : Nat) (a : scope x q) (h : center (test x q) ≤ x.notice) :
    ApplicableDifferenceAt scope before after x q :=
  ⟨a,⟨_,_,rfl,rfl,(state_diff _ _ a.1 a.2).mpr h⟩⟩

def propagate (x : Case) (q : Nat) (a : scope x q)
    (h : oldStep x.notice (test x q) ≠ result (test x q) x.notice) :
    ApplicableDifferenceAt scope (observeThrough parent before) (observeThrough parent after) x q := by
  let t := test x q
  have b := base x.notice t a.2
  have c := next x.notice t a.2
  have ne : prev t ≠ source x.notice t := fun e => h (b.symm.trans ((congrArg (judge t) e).trans c))
  exact (witness x q a ((state_diff _ _ a.1 a.2).mp ne)).through parent id
    (congrArg some b) (congrArg some c) h

theorem unchanged (x : Case) (q : Nat) (a : scope x q) (hw : x.kind = .waive)
    (hn : 16 < x.notice) :
    observeThrough parent before x q = some .exclude ∧
    observeThrough parent after x q = some .exclude := by
  let t := test x q
  have z := (absorbed x.notice t a.1 a.2).mpr ⟨hw,hn⟩
  let ch := witness x q a ((state_diff _ _ a.1 a.2).mp z.1)
  have e := old_ex x.notice t a.2
  exact ch.difference.sameJudgmentHere parent
    (congrArg some ((base x.notice t a.2).trans e))
    (congrArg some ((next x.notice t a.2).trans (z.2.symm.trans e)))

-- A proved assertion needs rechecking only on the part of its premise where outputs changed.
theorem transfer_iff {X Y : Type} (P : X → Prop) (R : X → Y → Prop)
    (u v : X → Y) (old : ∀ x, P x → R x (u x)) :
    (∀ x, P x → R x (v x)) ↔ (∀ x, P x → u x ≠ v x → R x (v x)) := by
  refine ⟨fun h x p _ => h x p, fun h x p => ?_⟩
  by_cases e : u x = v x
  · rw [← e]; exact old x p
  exact h x p e

theorem reuse_C (R : Fields.Input → PartyStep → Prop)
    (old : ∀ x, Fields.C x → R x .exclude) :
    (∀ x, Fields.C x → R x (Fields.out x)) ↔
      ∀ x, Fields.C x → (match x.t.kind with
        | .accept => 16 ≤ x.n
        | .waive => x.n = 16
        | .silent => x.t.q-60 ≤ x.n) →
        R x (Fields.recover (Fields.Q x) (Fields.S x) x.t.kind x.t.willing) := by
  rw [transfer_iff Fields.C R (fun _ => .exclude) Fields.out old]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  have hq : 77 ≤ x.t.q := by rcases hx.2 with a|a <;> omega
  have h := delta x.n x.t hx.1 hq
  rw [old_ex _ _ hq] at h
  rw [← Fields.reconstruction x hx,← h]
  rfl

theorem waiver_transfer :
    ∀ x : Fields.Input, Fields.C x → x.t.kind = .waive →
      Fields.out x ≠ .participating ∧ Fields.out x ≠ .joinAsCoPlaintiff := by
  let R (x : Fields.Input) (s : PartyStep) :=
    x.t.kind = .waive → s ≠ .participating ∧ s ≠ .joinAsCoPlaintiff
  apply (reuse_C R (by intro x _ _; exact ⟨by decide,by decide⟩)).mpr
  intro x hx changed hw
  rw [← Fields.reconstruction x hx]
  rw [hw] at changed
  have hn : x.n = 16 := changed
  have hq : 77 ≤ x.t.q := by rcases hx.2 with a|a <;> omega
  unfold Fields.out
  rw [normal x.t x.n hq hx.1]
  simp [center,hw,hn]

theorem waiver_counterexample :
    oldStep 16 ⟨140,.waive,false⟩ = .exclude ∧
    result ⟨140,.waive,false⟩ 16 = .needsEvidence ∧
    result ⟨140,.waive,false⟩ 17 = .exclude := by decide
end Impact

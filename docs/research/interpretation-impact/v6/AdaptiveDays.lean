import Days
namespace AdaptiveDays
open Days CnLaw.Semantics.LegacyAcceptance

-- Each query returns one complete PartyStep. No date or hidden state is readable.
inductive Plan (Q : Nat → Prop) where
  | leaf (label : Nat)
  | ask (t : Test) (valid : Allowed Q t) (next : PartyStep → Plan Q)

variable {Q : Nat → Prop}
def run (n : Nat) : Nat → Plan Q → Option Nat
  | _, .leaf k => some k
  | 0, .ask .. => none
  | d+1, .ask t _ f => run n d (f (result t n))

def Solves (d : Nat) (p : Plan Q) := ∀ n : Fin 77, run n.val d p = some (label n.val)
def Segment (lo hi d : Nat) (p : Plan Q) :=
  ∀ n, lo ≤ n → n < hi → run n d p = some (label n)
def upperResult (t : Test) := match t.kind with
  | .waive => PartyStep.exclude
  | _ => remainingParty t.willing

theorem branches {lo hi d} {t : Test} {a : Allowed Q t} {f : PartyStep → Plan Q}
    (cap : hi ≤ 77) (ok : Segment lo hi (d+1) (.ask t a f)) :
    Segment lo (min hi (center t)) d (f .exclude) ∧
    Segment (max lo (center t+1)) hi d (f (upperResult t)) := by
  constructor
  · intro n l u
    have e := ok n l (by omega)
    rw [run,normal t n a.1 (by omega),ite_eq_left (by omega : n < center t)] at e
    exact e
  · intro n l u
    have e := ok n (by omega) u
    rw [run,normal t n a.1 (by omega),ite_eq_right (by omega : ¬ n < center t),
      ite_eq_right (by omega : n ≠ center t)] at e
    exact e

theorem constant {lo hi d k} (l : 15 ≤ lo) (h : Segment lo hi d (Plan.leaf (Q := Q) k)) :
    hi ≤ lo+1 := by
  by_cases a : hi ≤ lo+1
  · exact a
  have x := h lo (by omega) (by omega)
  have y := h (lo+1) (by omega) (by omega)
  simp [run,label] at x y
  omega

theorem capacity {lo hi d} {p : Plan Q} (l : 15 ≤ lo) (u : hi ≤ 77)
    (h : Segment lo hi d p) : hi+1 ≤ lo+2^(d+1) := by
  induction d generalizing lo hi p with
  | zero =>
    cases p with
    | leaf =>
      have := constant l h
      omega
    | ask t a f =>
      by_cases e : lo < hi
      · have := h lo (by omega) e
        simp [run] at this
      · omega
  | succ d ih =>
    cases p with
    | leaf =>
      have := constant l h
      rw [Nat.pow_succ]
      have g := Nat.one_le_two_pow (n := d+1)
      omega
    | ask t a f =>
      obtain ⟨x,y⟩ := branches u h
      have g := ih l (by omega) x
      have k := ih (by omega) u y
      rw [Nat.pow_succ]
      omega

theorem at_least_five {p : Plan Q} {d} (h : Solves d p) : 5 ≤ d := by
  have g : Segment 15 77 d p := fun n _ u => h ⟨n,u⟩
  have k := capacity (by decide) (by decide) g
  by_cases s : d+1 ≤ 5
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) s
    omega
  · omega

theorem forbidden (t : Test) (a : Allowed sparse t) :
    center t ≠ 45 ∧ center t ≠ 30 := by
  obtain ⟨q,k,w⟩ := t
  simp only [Allowed,sparse] at a
  cases k <;> simp only [center] <;> omega

theorem sparse_lower {p : Plan sparse} {d} (h : Solves d p) : 6 ≤ d := by
  have l := at_least_five h
  by_cases g : d = 5
  · subst d
    have z : Segment 15 77 5 p := fun n _ u => h ⟨n,u⟩
    cases p with
    | leaf => have := constant (by decide) z; omega
    | ask t a f =>
      obtain ⟨x,y⟩ := branches (by decide) z
      have g1 := capacity (by decide) (by omega) x
      have g2 := capacity (by omega) (by decide) y
      have r := forbidden t a
      have mid : center t = 46 := by omega
      rw [mid] at x
      change Segment 15 46 4 (f .exclude) at x
      generalize f .exclude = child at x
      cases child with
      | leaf => have := constant (by decide) x; omega
      | ask u b k =>
        obtain ⟨v,w⟩ := branches (by decide) x
        have g3 := capacity (by decide) (by omega) v
        have g4 := capacity (by omega) (by decide) w
        have s := forbidden u b
        omega
  · omega

def build (Q : Nat → Prop) [DecidablePred Q] (skip : Bool) : Nat → Nat → Nat → Plan Q
  | 0, lo, _ => .leaf (label lo)
  | d+1, lo, hi =>
    if hi ≤ lo+1 then .leaf (label lo) else
    let mid := (lo+hi)/2
    let b := if skip && mid % 3 == 0 then mid-1 else mid
    let t : Test := if b = 16 then ⟨140,.accept,false⟩ else ⟨b+60,.silent,false⟩
    if a : 77 ≤ t.q ∧ t.q ≤ 140 ∧ Q t.q then
      .ask t a (fun s => match s with
        | .exclude => build Q skip d lo b
        | .needsEvidence => .leaf (label b)
        | _ => build Q skip d (b+1) hi)
    else .leaf 999

def fullPlan : Plan allDays :=
  letI : DecidablePred allDays := fun _ => isTrue trivial
  build allDays false 5 15 77

def sparsePlan : Plan sparse :=
  letI : DecidablePred sparse := fun q => inferInstanceAs (Decidable (q = 140 ∨ q%3 ≠ 0))
  build sparse true 6 15 77

theorem full_best : Solves 5 fullPlan ∧ ∀ d (p : Plan allDays), Solves d p → 5 ≤ d :=
  ⟨by unfold Solves; decide +kernel,fun _ _ h => at_least_five h⟩

theorem sparse_best : Solves 6 sparsePlan ∧ ∀ d (p : Plan sparse), Solves d p → 6 ≤ d :=
  ⟨by unfold Solves; decide +kernel,fun _ _ h => sparse_lower h⟩
end AdaptiveDays

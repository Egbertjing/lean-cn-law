import AdaptiveCases
namespace Pricing
variable {X Q : Type}
abbrev Score := Nat × Nat
structure Model (X Q : Type) where
  ask : X → Q → Bool
  qs : List Q
  fee : Q → Nat
  weight : X → Nat
variable (m : Model X Q)
def part (s : List X) (q : Q) (b : Bool) := s.filter (fun x => m.ask x q == b)
def join (s : List X) (q : Q) (a b : Score) : Score :=
  (m.fee q + max a.1 b.1, m.fee q * (s.map m.weight).sum + a.2 + b.2)

inductive Ach : List X → Score → Prop where
  | stop {s} : s.length ≤ 1 → Ach s (0,0)
  | ask {s q a b} : q ∈ m.qs →
      (part m s q false).length < s.length →
      (part m s q true).length < s.length →
      Ach (part m s q false) a → Ach (part m s q true) b →
      Ach s (join m s q a b)

def scores : Nat → List X → List Score
  | 0, _ => []
  | d+1, s => if s.length ≤ 1 then [(0,0)] else
    m.qs.flatMap fun q =>
      let l := part m s q false
      let u := part m s q true
      if l.length < s.length ∧ u.length < s.length then
        (scores d l).flatMap fun a => (scores d u).map fun b => join m s q a b
      else []

theorem split_size (s : List X) (q : Q) :
    (part m s q false).length + (part m s q true).length = s.length := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    unfold part at *
    cases e : m.ask x q <;> simp [e] at ih ⊢ <;> omega

theorem sound {d s v} (h : v ∈ scores m d s) : Ach m s v := by
  induction d generalizing s v with
  | zero => simp [scores] at h
  | succ d ih =>
    rw [scores] at h
    split at h
    · simp at h
      subst v
      exact .stop (by assumption)
    obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
    dsimp only at h
    split at h
    · rename_i e
      obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      exact .ask hq e.1 e.2 (ih ha) (ih hb)
    · simp at h

theorem complete {s v} (h : Ach m s v) (d : Nat) (hd : s.length < d) :
    v ∈ scores m d s := by
  induction h generalizing d with
  | stop h =>
    cases d with
    | zero => omega
    | succ d => simp [scores,h]
  | @ask s q a b hq l u _ _ il iu =>
    cases d with
    | zero => omega
    | succ d =>
      have sz := split_size m s q
      have big : ¬s.length ≤ 1 := by omega
      rw [scores,ite_eq_right big]
      apply List.mem_flatMap.mpr
      refine ⟨q,hq,?_⟩
      dsimp only
      rw [ite_eq_left ⟨l,u⟩]
      exact List.mem_flatMap.mpr ⟨a,il d (by omega),List.mem_map.mpr ⟨b,iu d (by omega),rfl⟩⟩

def exactScores (s : List X) := scores m (s.length+1) s
theorem exact_iff (s : List X) (v : Score) : Ach m s v ↔ v ∈ exactScores m s :=
  ⟨fun h => complete m h _ (by omega),fun h => sound m h⟩

open IncidentChecks CnLaw.Semantics.PiplIncident
def incident (c : Fin 3 → Nat) (w : Fin 4 → Nat) : Model (Fin 4) (Fin 3) :=
  ⟨fun i q => answer i ([first,second,third].get q),List.finRange 3,c,w⟩
def fee (i : Fin 3) : Nat := [1,4,2].get i
def prior (i : Fin 4) : Nat := [52,13,13,3].get i
def rows := List.finRange 4

theorem priced : exactScores (incident fee prior) rows =
    [(7,229),(7,243),(6,421),(7,344),(7,539)] := by decide +kernel
theorem uniform : exactScores (incident fee (fun _ => 1)) rows =
    [(7,20),(7,18),(6,22),(7,19),(7,22)] := by decide +kernel
theorem unit : exactScores (incident (fun _ => 1) prior) rows =
    [(3,126),(3,136),(2,162),(3,185),(3,224)] := by decide +kernel

theorem tradeoff : Ach (incident fee prior) rows (6,421) ∧
    Ach (incident fee prior) rows (7,229) ∧
    ∀ v, Ach (incident fee prior) rows v →
      6 ≤ v.1 ∧ 229 ≤ v.2 ∧ (v.1 ≤ 6 → v.2 = 421) := by
  simp only [exact_iff,priced,List.mem_cons,List.not_mem_nil,or_false]
  refine ⟨by simp,by simp,?_⟩
  rintro v (rfl|rfl|rfl|rfl|rfl) <;> decide

def dates : Model (Fin 5) Nat :=
  ⟨Rank.threshold,[1,2,3,4],fun _ => 1,fun i => [16,1,43,1,16].get i⟩
theorem date_bounds :
    Ach dates (List.finRange 5) (3,171) ∧
    ∀ v, Ach dates (List.finRange 5) v → 3 ≤ v.1 ∧ 171 ≤ v.2 := by
  simp only [exact_iff]
  have h : ∀ v ∈ exactScores dates (List.finRange 5), 3 ≤ v.1 ∧ 171 ≤ v.2 := by
    decide +kernel
  exact ⟨by decide +kernel,h⟩
theorem masses : ∀ i : Fin 5, dates.weight i =
    (List.range 77).countP (fun n => Rank.five n == i.val) := by
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  decide +kernel
end Pricing

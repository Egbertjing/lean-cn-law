import Std
namespace Observation
variable {X Y Z T V : Type}
def Sufficient (D : X → Prop) (F : X → Y) (obs : T → X → V) (w : List T) :=
  ∀ x y, D x → D y → (∀ t ∈ w, obs t x = obs t y) → F x = F y

theorem shrink {D E : X → Prop} {F : X → Y} {obs : T → X → V} {w}
    (inc : ∀ x, D x → E x) (h : Sufficient E F obs w) : Sufficient D F obs w :=
  fun x y a b => h x y (inc x a) (inc y b)

def Feasible (D : X → Prop) (F : X → Y) (obs : T → X → V)
    (allowed : T → Prop) (w : List T) :=
  (∀ t ∈ w, allowed t) ∧ Sufficient D F obs w

def Least (P : List T → Prop) (cost : List T → Nat) (k : Nat) :=
  (∃ w, P w ∧ cost w = k) ∧ ∀ w, P w → k ≤ cost w

theorem compare {D E : X → Prop} {F : X → Y} {G : X → Z}
    {obs : T → X → V} {A B : T → Prop} {cost : List T → Nat} {i j}
    (domain : ∀ x, D x → E x) (fine : ∀ x y, D x → D y → G x = G y → F x = F y)
    (extra : ∀ t, B t → A t)
    (a : Least (Feasible D F obs A) cost i) (b : Least (Feasible E G obs B) cost j) :
    i ≤ j := by
  obtain ⟨w,⟨allowed,g⟩,eq⟩ := b.1
  rw [← eq]
  exact a.2 w ⟨fun t m => extra _ (allowed t m),
    fun x y u v h => fine x y u v (shrink domain g x y u v h)⟩

theorem noDecoder {D : X → Prop} {F : X → Y} {O : X → Z} {x y}
    (a : D x) (b : D y) (same : O x = O y) (diff : F x ≠ F y) :
    ¬ ∃ d : Z → Y, ∀ u, D u → d (O u) = F u := by
  rintro ⟨d,h⟩
  apply diff
  rw [← h x a,← h y b,same]

theorem decoder_iff (D : X → Prop) (F : X → Y) (O : X → Z) (base : Y) :
    (∀ x y, D x → D y → O x = O y → F x = F y) ↔
    ∃ d : Z → Y, ∀ u, D u → d (O u) = F u := by
  classical
  constructor
  · intro h
    let d (z : Z) := if p : ∃ x, D x ∧ O x = z then F p.choose else base
    refine ⟨d,?_⟩
    intro u a
    have e : ∃ x, D x ∧ O x = O u := ⟨u,a,rfl⟩
    unfold d
    rw [dite_eq_left e]
    exact h _ _ e.choose_spec.1 a e.choose_spec.2
  · rintro ⟨d,h⟩ x y a b e
    rw [← h x a,← h y b,e]

def Refines (D E : X → Prop) (a b : X → Option Y) :=
  (∀ x, D x → E x) ∧ ∀ x, D x → ∀ v, a x = some v → b x = some v

def before (x : Fin 4) : Option Bool := [some true,some false,none,none].get x
def after (x : Fin 4) : Option Bool := [some true,some false,some true,some false].get x
def needsEvidence (v : Option Bool) := v.isNone

theorem refinement_changes :
    Refines (fun _ => True) (fun _ => True) before after ∧
    needsEvidence (before 2) ≠ needsEvidence (after 2) := by
  unfold Refines
  decide

def removed (x : Fin 4) := if x = 0 then none else before x

theorem intersection_insufficient :
    (∀ x : Fin 4, True → x ≠ 0 → before x = removed x) ∧
    ¬ Refines (fun _ => True) (fun x => x ≠ 0) before removed := by
  unfold Refines
  decide
end Observation

import Rank

namespace Erasure
variable {X I V Y : Type} [DecidableEq V]
def Robust (f : X → Y) (r : X → I → V) (w : List I) (t : Nat) :=
  ∀ lost : List I, lost.length ≤ t → ∀ x y, (∀ i ∈ w, i ∉ lost → r x i = r y i) → f x = f y

def distance (r : X → I → V) (w : List I) (x y : X) :=
  (w.filter fun i => decide (r x i ≠ r y i)).length

theorem criterion (f : X → Y) (r : X → I → V) (w : List I) (nd : w.Nodup) (t : Nat) :
    Robust f r w t ↔ ∀ x y, f x ≠ f y → t < distance r w x y := by
  constructor
  · intro h x y ne
    apply Nat.lt_of_not_ge
    intro l
    apply ne
    apply h (w.filter fun i => decide (r x i ≠ r y i)) l
    intro i m a
    exact Classical.byContradiction fun d => a (List.mem_filter.mpr ⟨m,decide_eq_true d⟩)
  · intro h lost l x y eq
    apply Classical.byContradiction
    intro ne
    let bad := fun i => decide (r x i ≠ r y i)
    have sub : w.filter bad ⊆ lost := by
      intro i m
      obtain ⟨a,b⟩ := List.mem_filter.mp m
      exact Classical.byContradiction fun u => of_decide_eq_true b (eq i a u)
    exact Nat.not_lt_of_ge (Nat.le_trans (List.Nodup.length_le_of_subset (nd.filter bad) sub) l) (h x y ne)

theorem one {n : Nat} (r : X → Fin n → Bool) :
    Robust id r (List.finRange n) 1 ↔
      ∀ x y, x ≠ y → 1 < distance r (List.finRange n) x y :=
  criterion _ _ _ (List.nodup_finRange _) _

theorem binary_lower {n : Nat} (r : Fin 5 → Fin n → Bool)
    (h : Robust id r (List.finRange n) 1) : 4 ≤ n := by
  cases n with
  | zero =>
    have := h [] (by decide) 0 1 (by simp)
    contradiction
  | succ k =>
    let w := (List.finRange (k+1)).erase 0
    have sep : Fixed.Separates r w := by
      intro x y g
      apply h [0] (by simp) x y
      intro i m a
      exact g i ((List.mem_erase_of_ne (by simpa using a : i ≠ 0)).mpr m)
    have l := Rank.three_bits.2 _ _ _ sep
    simp [w,List.length_erase_of_mem (List.mem_finRange (0 : Fin (k+1)))] at l
    omega

def parity (i : Fin 5) : Fin 4 → Bool :=
  let a := decide (i.val % 2 = 1)
  let b := decide (i.val / 2 % 2 = 1)
  let c := decide (i.val ≥ 4)
  [a,b,c,xor (xor a b) c].get

theorem four : Robust id parity (List.finRange 4) 1 := by
  rw [one]
  decide

theorem no_threshold (w : List Nat) : ¬ Robust id Rank.threshold w 1 := by
  intro h
  have := h [1] (by decide) 0 1 (by
    intro i _ ne
    simp at ne
    change decide (0 < i) = decide (1 < i)
    rw [decide_eq_decide]
    omega)
  contradiction

open Intervals

def plan : Fin 5 → Query := [(0,1),(0,2),(1,3),(3,4),(2,4)].get
def signature (x i : Fin 5) := ask x (plan i)

theorem five : Robust id signature (List.finRange 5) 1 := by
  rw [one]
  decide

theorem sum_bound (xs : List Nat) (m k : Nat) (h : ∀ b < m, k ≤ xs.count b) :
    m*k ≤ xs.length := by
  induction m generalizing xs with
  | zero => simp
  | succ m ih =>
    have eq (l : List Nat) :
        (l.filter (fun x => x != m)).length + l.count m = l.length := by
      induction l with
      | nil => simp
      | cons x l ih =>
        by_cases e : x = m <;> simp [e] <;> omega
    have g := ih (xs.filter fun x => x != m) (by
      intro b hb
      rw [List.count_filter (p := fun x => x != m) (a := b) (by simp [Nat.ne_of_lt hb])]
      exact h b (by omega))
    have := h m (by omega)
    rw [Nat.succ_mul]
    have := eq xs
    omega

theorem interval_bound {m n t : Nat} (hm : 2 ≤ m) (q : Fin n → Query)
    (h : Robust id (fun x : Fin m => fun i => ask x (q i)) (List.finRange n) t) :
    m*(t+1) ≤ 2*n := by
  let es := fun i => ends m (q i)
  have size (l : List (Fin n)) : (l.flatMap es).length = 2*l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      simp only [es,ends,List.length_cons,List.length_nil]
      omega
  have sz := size (List.finRange n)
  rw [List.length_finRange] at sz
  rw [← sz]
  apply sum_bound
  intro b hb
  let x : Fin m := ⟨b,hb⟩
  let y : Fin m := ⟨if b = 0 then m-1 else b-1, by split <;> omega⟩
  have ne : x ≠ y := by
    intro e
    have := congrArg Fin.val e
    simp only [x,y] at this
    split at this <;> omega
  have cut (i : Fin n) (d : ask x (q i) ≠ ask y (q i)) : b ∈ es i := by
    simp only [ask,x,y,ne_eq,decide_eq_decide] at d
    by_cases z : b = 0 <;> by_cases l : (q i).2 < m <;>
      simp [es,ends,z,l] at d ⊢ <;> omega
  have g := (criterion _ _ _ (List.nodup_finRange _) _).mp h x y ne
  apply Nat.le_trans g
  generalize List.finRange n = l
  unfold distance
  clear g
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.count_append,List.filter_cons]
    split
    · rename_i e
      have := List.count_pos_iff.mpr (cut i (of_decide_eq_true e))
      rw [List.length_cons]
      omega
    · omega

theorem five_min {n} (q : Fin n → Query)
    (h : Robust id (fun x : Fin 5 => fun i => ask x (q i)) (List.finRange n) 1) : 5 ≤ n := by
  have := interval_bound (by decide) q h
  omega

def singles (m : Nat) (i : Fin m) : Query := (i.val,i.val+1)

theorem singleton_cover (m : Nat) :
    Robust id (fun x : Fin m => fun i => ask x (singles m i)) (List.finRange m) 1 := by
  intro lost l x y eq
  by_cases e : x = y
  · exact e
  have required (a b : Fin m) (ne : a ≠ b)
      (g : ∀ i ∈ List.finRange m, i ∉ lost → ask a (singles m i) = ask b (singles m i)) :
      a ∈ lost := by
    apply Classical.byContradiction
    intro no
    have := g a (List.mem_finRange a) no
    have z := of_decide_eq_true (this.symm.trans (decide_eq_true (show a.val ≤ a.val ∧ a.val < a.val+1 by omega)))
    simp only [singles] at z
    exact ne (Fin.ext (by omega))
  have p := required x y e eq
  have q := required y x (Ne.symm e) (fun i a b => (eq i a b).symm)
  have d : [x,y].Nodup := by simp [e]
  have sub : [x,y] ⊆ lost := by
    intro i hi
    simp at hi
    rcases hi with rfl|rfl <;> assumption
  have := d.length_le_of_subset sub
  simp at this
  omega

theorem single_min {m n} (hm : 2 ≤ m) (q : Fin n → Query)
    (h : Robust id (fun x : Fin m => fun i => ask x (q i)) (List.finRange n) 1) :
    m ≤ n := by
  have := interval_bound hm q h
  omega
end Erasure

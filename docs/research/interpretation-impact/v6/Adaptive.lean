import Fixed

/- Adaptive membership queries. A branch is chosen only after reading its bit.
   Fuel bounds queries on each actual path, not all nodes in the tree. -/
namespace Adaptive
variable {T X : Type} {n : Nat}
inductive Tree (T : Type) where
  | leaf (label : Nat)
  | ask (query : T) (no yes : Tree T)

def run (r : T → Bool) : Nat → Tree T → Option Nat
  | _, .leaf k => some k
  | 0, .ask .. => none
  | d+1, .ask t l u => run r d (if r t then u else l)

def outputs : Nat → Tree T → List Nat
  | _, .leaf k => [k]
  | 0, .ask .. => []
  | d+1, .ask _ l u => outputs d l ++ outputs d u

theorem size (d : Nat) (p : Tree T) : (outputs d p).length ≤ 2^d := by
  induction d generalizing p with
  | zero => cases p <;> simp [outputs]
  | succ d ih =>
    cases p with
    | leaf => simp [outputs,Nat.one_le_two_pow]
    | ask t l u =>
      rw [outputs,List.length_append,Nat.pow_succ]
      have a := ih l
      have b := ih u
      omega

theorem reached (r : T → Bool) (d : Nat) (p : Tree T) (k : Nat)
    (h : run r d p = some k) : k ∈ outputs d p := by
  induction d generalizing p with
  | zero => cases p <;> simp [run,outputs] at h ⊢ <;> exact h.symm
  | succ d ih =>
    cases p with
    | leaf => simp [run,outputs] at h ⊢; exact h.symm
    | ask t l u =>
      rw [run] at h
      rw [outputs,List.mem_append]
      split at h
      · exact Or.inr (ih u h)
      · exact Or.inl (ih l h)

def Solves (r : Fin n → T → Bool) (d : Nat) (p : Tree T) :=
  ∀ i, run (r i) d p = some i.val

def Best (r : Fin n → T → Bool) (d : Nat) :=
  (∃ p, Solves r d p) ∧ ∀ k p, Solves r k p → d ≤ k

theorem capacity {r : Fin n → T → Bool} {d p} (h : Solves r d p) : n ≤ 2^d :=
  Nat.le_trans (Fixed.count Fin.val (outputs d p)
    (fun i => reached (r i) d p _ (h i)) (fun _ _ e => Fin.ext e)) (size d p)

theorem log_iff (n d : Nat) : Fixed.ceilLog n ≤ d ↔ n ≤ 2^d := by
  unfold Fixed.ceilLog
  split
  · have := Nat.one_le_two_pow (n := d)
    omega
  · have := Nat.log2_lt (k := d) (show n-1 ≠ 0 by omega)
    omega

theorem optimum {r : Fin n → T → Bool} {p} (h : Solves r (Fixed.ceilLog n) p) :
    Best r (Fixed.ceilLog n) :=
  ⟨⟨p,h⟩,fun k _ g => (log_iff n k).mpr (capacity g)⟩

def Cuts (r : Fin n → T → Bool) :=
  ∀ b : Nat, 0 < b → b < n → ∃ t, ∀ i, r i t = true ↔ b ≤ i.val

theorem bisect {r : Fin n → T → Bool} (h : Cuts r) (d lo hi : Nat)
    (lim : hi ≤ n) (span : hi ≤ lo + 2^d) :
    ∃ p, ∀ i : Fin n, lo ≤ i.val → i.val < hi → run (r i) d p = some i.val := by
  induction d generalizing lo hi with
  | zero =>
    refine ⟨.leaf lo,?_⟩
    intro i a b
    simp [run]
    omega
  | succ d ih =>
    by_cases small : hi ≤ lo+1
    · refine ⟨.leaf lo,?_⟩
      intro i a b
      simp [run]
      omega
    let mid := (lo+hi)/2
    rw [Nat.pow_succ] at span
    obtain ⟨t,c⟩ := h mid (by unfold mid; omega) (by unfold mid; omega)
    obtain ⟨l,g⟩ := ih lo mid (by unfold mid; omega) (by unfold mid; omega)
    obtain ⟨u,f⟩ := ih mid hi lim (by unfold mid; omega)
    refine ⟨.ask t l u,?_⟩
    intro i a b
    rw [run]
    split
    · rename_i e
      exact f i ((c i).mp e) b
    · rename_i e
      exact g i a (Nat.lt_of_not_ge (fun z => e ((c i).mpr z)))

theorem cuts_optimal {r : Fin n → T → Bool} (g : Cuts r) :
    Best r (Fixed.ceilLog n) := by
  obtain ⟨p,h⟩ := bisect g (Fixed.ceilLog n) 0 n (Nat.le_refl _)
    (by simpa using (log_iff n (Fixed.ceilLog n)).mp (Nat.le_refl _))
  exact optimum (p := p) (fun i => h i (Nat.zero_le _) i.isLt)

theorem chain_cuts {r : X → T → Bool} {k} (c : Fixed.Chain r k) :
    Cuts (fun i => r (c.row i)) := by
  intro b lo hi
  let j : Fin k := ⟨b-1,by omega⟩
  obtain ⟨t,l,u⟩ := c.strict j
  refine ⟨t,?_⟩
  intro i
  constructor
  · intro yes
    by_cases a : b ≤ i.val
    · exact a
    have e : i ≤ j.castSucc := by change i.val ≤ b-1; omega
    have g := c.mono i j.castSucc e t yes
    simp [l] at g
  · intro a
    exact c.mono j.succ i (by change b-1+1 ≤ i.val; omega) t u

theorem chain_min {r : X → T → Bool} {k} (c : Fixed.Chain r k) :
    Best (fun i => r (c.row i)) (Fixed.ceilLog (k+1)) :=
  cuts_optimal (chain_cuts c)

-- An equality-only family shows why the log bound alone need not be tight.
def equality (x : Fin n) (i : Nat) := decide (x.val = i)

def spine : Nat → Tree Nat → List Nat
  | _, .leaf k => [k]
  | 0, .ask .. => []
  | d+1, .ask i l _ => i :: spine d l

theorem spine_size (d) (p : Tree Nat) : (spine d p).length ≤ d+1 := by
  induction d generalizing p with
  | zero => cases p <;> simp [spine]
  | succ d ih =>
    cases p with
    | leaf => simp [spine]
    | ask i l u => simpa [spine] using ih l

theorem along (x : Fin n) (d) (p : Tree Nat)
    (h : run (equality x) d p = some x.val) : x.val ∈ spine d p := by
  induction d generalizing p with
  | zero => cases p <;> simp [run,spine] at h ⊢ <;> exact h.symm
  | succ d ih =>
    cases p with
    | leaf => simp [run,spine] at h ⊢; exact h.symm
    | ask i l u =>
      rw [run] at h
      rw [spine,List.mem_cons]
      split at h
      · rename_i e
        exact Or.inl (of_decide_eq_true e)
      · exact Or.inr (ih l h)

def scan : Nat → Tree Nat
  | 0 => .leaf 0
  | k+1 => .ask (k+1) (scan k) (.leaf (k+1))

theorem scan_ok (x : Fin n) (k) (u : x.val ≤ k) :
    run (equality x) k (scan k) = some x.val := by
  induction k with
  | zero => simp [scan,run]; omega
  | succ k ih =>
    rw [scan,run]
    split
    · rename_i e
      rw [run,of_decide_eq_true e]
    · rename_i e
      simp [equality] at e
      exact ih (by omega)

theorem equality_best (k : Nat) : Best (@equality (k+1)) k := by
  refine ⟨⟨scan k,fun i => scan_ok i k (by omega)⟩,?_⟩
  intro d p h
  have g := Fixed.count Fin.val (spine d p) (fun i => along i d p (h i))
    (fun _ _ e => Fin.ext e)
  have := spine_size d p
  omega

def bank : Tree T → List T
  | .leaf _ => []
  | .ask t l u => t :: (bank l ++ bank u)

theorem same_path (x y : T → Bool) (d : Nat) (p : Tree T)
    (e : ∀ t ∈ bank p, x t = y t) : run x d p = run y d p := by
  induction d generalizing p with
  | zero => cases p <;> rfl
  | succ d ih =>
    cases p with
    | leaf => rfl
    | ask t l u =>
      rw [run,run,e t List.mem_cons_self]
      split
      · exact ih u fun q h => e q (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr h)))
      · exact ih l fun q h => e q (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl h)))

theorem bank_separates {r : Fin n → T → Bool} {d p} (h : Solves r d p)
    (w : List T) (sub : bank p ⊆ w) : Fixed.Separates r w := by
  intro i j eq
  have g := same_path (r i) (r j) d p (fun t m => eq t (sub m))
  rw [h i,h j] at g
  exact Fin.ext (Option.some.inj g)

theorem chain_bank {r : X → T → Bool} {k} (c : Fixed.Chain r k)
    {d p} (h : Solves (fun i => r (c.row i)) d p)
    (w : List T) (sub : bank p ⊆ w) : k ≤ w.length := by
  let indexed : Fixed.Chain (fun i => r (c.row i)) k := ⟨id,c.mono,c.strict⟩
  exact Fixed.chain_lower indexed (bank_separates h w sub)
end Adaptive

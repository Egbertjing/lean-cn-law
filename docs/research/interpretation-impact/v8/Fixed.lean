import Std

namespace Fixed

theorem count {α : Type} {n : Nat} (f : Fin n → α) (xs : List α)
    (mem : ∀ i, f i ∈ xs) (inj : ∀ i j, f i = f j → i = j) : n ≤ xs.length := by
  have nd : ((List.finRange n).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange n).imp fun {i j} h e => h (inj i j e)
  have sub : (List.finRange n).map f ⊆ xs := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact mem i
  simpa using nd.length_le_of_subset sub

variable {T X : Type}

def Separates (r : X → T → Bool) (w : List T) :=
  ∀ x y, (∀ t ∈ w, r x t = r y t) → x = y

def code (a : T → Bool) : List T → Nat
  | [] => 0
  | t :: ts => 2 * code a ts + (a t).toNat

theorem bound (a : T → Bool) (w : List T) : code a w < 2 ^ w.length := by
  induction w with
  | nil => simp [code]
  | cons t ts ih =>
    simp only [code, List.length_cons, Nat.pow_succ]
    cases a t <;> simp <;> omega

theorem decode (a b : T → Bool) (w : List T) (e : code a w = code b w) :
    ∀ t ∈ w, a t = b t := by
  induction w with
  | nil => simp
  | cons t ts ih =>
    simp only [code] at e
    have H : a t = b t ∧ code a ts = code b ts := by
      cases ha : a t <;> cases hb : b t <;> simp [ha,hb] at e ⊢ <;> omega
    simpa [H.1] using ih H.2

structure Chain (r : X → T → Bool) (k : Nat) where
  row : Fin (k+1) → X
  mono : ∀ i j, i ≤ j → ∀ t, r (row i) t = true → r (row j) t = true
  strict : ∀ i : Fin k, ∃ t, r (row i.castSucc) t = false ∧ r (row i.succ) t = true

theorem rises {r : X → T → Bool} {k} (c : Chain r k) (t : T) (i j : Fin k)
    (a : r (c.row i.castSucc) t = false ∧ r (c.row i.succ) t = true)
    (b : r (c.row j.castSucc) t = false ∧ r (c.row j.succ) t = true) : i = j := by
  rcases Nat.lt_trichotomy i.val j.val with h|h|h
  · have := c.mono i.succ j.castSucc (by exact h) t a.2
    simp [b.1] at this
  · exact Fin.ext h
  · have := c.mono j.succ i.castSucc (by exact h) t b.2
    simp [a.1] at this

theorem chain_lower {r : X → T → Bool} {k} (c : Chain r k)
    {w} (sep : Separates r w) : k ≤ w.length := by
  have ex (i : Fin k) : ∃ t ∈ w, r (c.row i.castSucc) t = false ∧ r (c.row i.succ) t = true := by
    apply Classical.byContradiction
    intro no
    obtain ⟨t, h, g⟩ := c.strict i
    have eq := sep (c.row i.castSucc) (c.row i.succ) (by
      intro u hu
      cases a : r (c.row i.castSucc) u
      · cases b : r (c.row i.succ) u
        · rfl
        · exact False.elim (no ⟨u,hu,a,b⟩)
      · exact (c.mono i.castSucc i.succ (Nat.le_succ _) u a).symm)
    simp [eq,g] at h
  let f := fun i => Classical.choose (ex i)
  have hf (i) := Classical.choose_spec (ex i)
  apply count f w (fun i => (hf i).1)
  intro i j e
  apply rises c (f j) i j _ (hf j).2
  rw [← e]
  exact (hf i).2

theorem chain_upper {r : X → T → Bool} {k} (c : Chain r k) :
    ∃ w : List T, w.length = k ∧ Separates (fun i => r (c.row i)) w := by
  let f := fun i => Classical.choose (c.strict i)
  refine ⟨(List.finRange k).map f, by simp, ?_⟩
  have lt (i j : Fin (k+1)) (h : i < j) : ∃ t ∈ (List.finRange k).map f,
      r (c.row i) t ≠ r (c.row j) t := by
    let a : Fin k := ⟨i.val, by omega⟩
    have H : r (c.row a.castSucc) (f a) = false ∧ r (c.row a.succ) (f a) = true :=
      Classical.choose_spec (c.strict a)
    refine ⟨f a, List.mem_map.mpr ⟨a,List.mem_finRange a,rfl⟩, ?_⟩
    have e : a.castSucc = i := rfl
    rw [c.mono a.succ j (by exact h) _ H.2, ← e, H.1]
    decide
  intro i j eq
  rcases Nat.lt_trichotomy i.val j.val with h|h|h
  · obtain ⟨t,m,d⟩ := lt i j h
    exact False.elim (d (eq t m))
  · exact Fin.ext h
  · obtain ⟨t,m,d⟩ := lt j i h
    exact False.elim (d (eq t m).symm)

def ceilLog (n : Nat) := if n ≤ 1 then 0 else (n-1).log2 + 1

theorem capacity {n} {r : Fin n → T → Bool} {w} (sep : Separates r w) :
    n ≤ 2 ^ w.length := by
  have h := count (fun i => code (r i) w) (List.range (2^w.length))
    (fun i => List.mem_range.mpr (bound _ _))
    (fun i j e => sep i j (decode _ _ _ e))
  simpa using h

theorem combined {n k} {r : Fin n → T → Bool} (c : Chain r k) {w}
    (sep : Separates r w) : max (ceilLog n) k ≤ w.length := by
  have h := capacity sep
  apply Nat.max_le.mpr
  refine ⟨?_, chain_lower c sep⟩
  unfold ceilLog
  split
  · omega
  · exact (Nat.log2_lt (by omega : n-1 ≠ 0)).mpr (by omega)

end Fixed

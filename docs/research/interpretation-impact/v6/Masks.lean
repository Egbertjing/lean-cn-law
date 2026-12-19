import Replay
namespace Masks
variable {n m : Nat}
abbrev Matrix (n m : Nat) := Fin n → Fin m → Bool
def Safe (a keep : Matrix n m) := ∀ i j, i ≠ j →
  ∃ t, keep i t = true ∧ keep j t = true ∧ a i t ≠ a j t
def Fits (a keep : Matrix n m) (i : Fin n) (v : Fin m → Bool) :=
  ∀ t, keep i t = true → v t = a i t

theorem iff_disjoint (a keep : Matrix n m) :
    Safe a keep ↔ ∀ i j v, Fits a keep i v → Fits a keep j v → i = j := by
  constructor
  · intro h i j v p q
    apply Classical.byContradiction
    intro ne
    obtain ⟨t,b,c,d⟩ := h i j ne
    exact d ((p t b).symm.trans (q t c))
  · intro h i j ne
    apply Classical.byContradiction
    intro no
    apply ne
    apply h i j (fun t => if keep i t then a i t else a j t)
    · intro t b
      simp [b]
    · intro t c
      dsimp only
      split
      · rename_i b
        exact Classical.byContradiction fun d => no ⟨t,b,c,d⟩
      · rfl

def flip (v : Fin m → Bool) (t j : Fin m) :=
  if j = t then !v j else v j
def pack (a keep : Matrix n m) (i : Fin n) :=
  a i :: ((List.finRange m).filter (fun t => !keep i t)).map (flip (a i))
def cost (keep : Matrix n m) :=
  ((List.finRange n).flatMap (fun i => (List.finRange m).filter (keep i))).length

theorem pack_ok (a keep : Matrix n m) (i : Fin n) :
    (pack a keep i).Nodup ∧ ∀ v ∈ pack a keep i, Fits a keep i v := by
  constructor
  · apply List.pairwise_cons.mpr
    constructor
    · intro v h eq
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
      have := congrFun eq t
      simp [flip] at this
    · apply List.pairwise_map.mpr
      exact ((List.nodup_finRange m).filter _).imp (by
        intro t u d e
        have := congrFun e t
        simp [flip,d] at this)
  · intro v h t ht
    rcases List.mem_cons.mp h with e|e
    · rw [e]
    obtain ⟨u,b,rfl⟩ := List.mem_map.mp e
    have ne : t ≠ u := by
      intro q
      subst u
      simp [ht] at b
    simp [flip,ne]

theorem lower {a keep : Matrix n m} (h : Safe a keep) :
    n*(m+1) ≤ cost keep + 2^m := by
  let ps := (List.finRange n).flatMap (pack a keep)
  have nd : ps.Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => (pack_ok a keep i).1,(List.nodup_finRange n).imp ?_⟩
    intro i j ne x hx y hy e
    subst y
    exact ne ((iff_disjoint a keep).mp h i j x ((pack_ok a keep i).2 _ hx)
      ((pack_ok a keep j).2 _ hy))
  let enc := fun v : Fin m → Bool => Fixed.code v (List.finRange m)
  have nn : (ps.map enc).Nodup := by
    apply List.pairwise_map.mpr
    exact nd.imp fun {x y} ne e =>
      ne (funext fun t => Fixed.decode x y _ e t (List.mem_finRange t))
  have sub : ps.map enc ⊆ List.range (2^m) := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    apply List.mem_range.mpr
    simpa [enc] using Fixed.bound v (List.finRange m)
  have cap := nn.length_le_of_subset sub
  rw [List.length_map,List.length_range] at cap
  have splitCount (p : Fin m → Bool) (ts : List (Fin m)) :
      (ts.filter p).length + (ts.filter (fun t => !p t)).length = ts.length := by
    induction ts with
    | nil => rfl
    | cons t ts ih => cases z : p t <;> simp [z] <;> omega
  have total (is : List (Fin n)) :
      (is.flatMap (fun i => (List.finRange m).filter (keep i))).length +
      (is.flatMap (pack a keep)).length = is.length*(m+1) := by
    induction is with
    | nil => simp
    | cons i l ih =>
      have t := splitCount (keep i) (List.finRange m)
      rw [List.length_finRange] at t
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      simp only [pack,List.length_cons,List.length_map] at ih ⊢
      omega
  have v : cost keep + ps.length = n*(m+1) := by
    simpa [cost,ps] using total (List.finRange n)
  omega

def Optimal (a : Matrix n m) (k : Nat) :=
  (∃ keep, Safe a keep ∧ cost keep = k) ∧ (∀ keep, Safe a keep → k ≤ cost keep)

def chain : Matrix 4 3 := fun i j => decide (j.val < i.val)

def maskHealth : Matrix 3 2 :=
  [[true,true].get, [true,false].get, [true,true].get].get

theorem minHealth : Optimal Replay.Health.bits 5 := by
  refine ⟨⟨maskHealth,?_,by decide⟩,?_⟩
  · unfold Safe
    decide
  · intro keep h
    have := lower h
    omega

def maskScience : Matrix 3 2 :=
  [[true,true].get, [true,true].get, [false,true].get].get

theorem minScience : Optimal Replay.Science.bits 5 := by
  refine ⟨⟨maskScience,?_,by decide⟩,?_⟩
  · unfold Safe
    decide
  · intro keep h
    have := lower h
    omega

def maskFirearms : Matrix 5 3 :=
  [[true,true,true].get, [false,true,true].get, [false,true,true].get, [false,true,true].get, [true,true,true].get].get

theorem minFirearms : Optimal Replay.Firearms.bits 12 := by
  refine ⟨⟨maskFirearms,?_,by decide⟩,?_⟩
  · unfold Safe
    decide
  · intro keep h
    have := lower h
    omega

def maskAssembly : Matrix 6 3 :=
  [[true,true,true].get, [true,true,true].get, [true,true,false].get, [true,true,true].get, [true,true,true].get, [true,true,false].get].get

theorem minAssembly : Optimal Replay.Assembly.bits 16 := by
  refine ⟨⟨maskAssembly,?_,by decide⟩,?_⟩
  · unfold Safe
    decide
  · intro keep h
    have := lower h
    omega

def maskPipl : Matrix 4 3 :=
  [[true,true,false].get, [true,true,false].get, [false,true,true].get, [false,true,true].get].get

theorem minPipl : Optimal chain 8 := by
  refine ⟨⟨maskPipl,?_,by decide⟩,?_⟩
  · unfold Safe
    decide
  · intro keep h
    have := lower h
    omega

end Masks

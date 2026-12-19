import Fixed
namespace Intervals

abbrev Query := Nat × Nat
def ask {m : Nat} (x : Fin m) (t : Query) : Bool := decide (t.1 ≤ x.val ∧ x.val < t.2)
def ends (m : Nat) (t : Query) := [t.1, if t.2 < m then t.2 else 0]

theorem lower {m : Nat} (h : 2 ≤ m) (w : List Query) (s : Fixed.Separates (@ask m) w) :
    (m+1)/2 ≤ w.length := by
  have sub : List.range m ⊆ w.flatMap (ends m) := by
    intro b hb
    rw [List.mem_range] at hb
    let x : Fin m := ⟨b,hb⟩
    let y : Fin m := ⟨if b = 0 then m-1 else b-1, by split <;> omega⟩
    have ne : x ≠ y := by
      intro e
      have := congrArg Fin.val e
      simp only [x,y] at this
      split at this <;> omega
    apply Classical.byContradiction
    intro no
    apply ne
    apply s
    intro t ht
    have a : b ∉ ends m t := fun k => no (List.mem_flatMap.mpr ⟨t,ht,k⟩)
    simp [ends] at a
    simp only [ask,x,y,decide_eq_decide]
    by_cases z : b = 0 <;> by_cases l : t.2 < m <;> simp [z,l] at a ⊢ <;> omega
  have := List.nodup_range.length_le_of_subset sub
  have len : (w.flatMap (ends m)).length = 2*w.length := by
    clear sub s this
    induction w with
    | nil => simp
    | cons t ts ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp only [ends,List.length_cons,List.length_nil]
      omega
  rw [len,List.length_range] at this
  omega

def windows (k : Nat) := (List.range k).map (fun i => (i+1,i+1+k))

theorem upper (m : Nat) : Fixed.Separates (@ask m) (windows ((m+1)/2)) := by
  let k := (m+1)/2
  have diff (x y : Fin m) (h : x.val < y.val) :
      ∃ t ∈ windows k, ask x t ≠ ask y t := by
    by_cases a : x.val < k
    · let i := min (y.val-1) (k-1)
      refine ⟨(i+1,i+1+k),List.mem_map.mpr ⟨i,List.mem_range.mpr (by unfold i k; omega),rfl⟩,?_⟩
      intro eq
      simp only [ask,i,k,decide_eq_decide] at eq
      unfold k at a
      omega
    · let i := x.val-k
      refine ⟨(i+1,i+1+k),List.mem_map.mpr ⟨i,List.mem_range.mpr (by unfold i k; omega),rfl⟩,?_⟩
      intro eq
      simp only [ask,i,k,decide_eq_decide] at eq
      unfold k at a
      omega
  intro x y e
  rcases Nat.lt_trichotomy x.val y.val with a|a|a
  · obtain ⟨t,h,g⟩ := diff x y a
    exact False.elim (g (e t h))
  · exact Fin.ext a
  · obtain ⟨t,h,g⟩ := diff y x a
    exact False.elim (g (e t h).symm)

theorem exact_min {m : Nat} (h : 2 ≤ m) :
    (∃ w, Fixed.Separates (@ask m) w ∧ w.length = (m+1)/2) ∧
    ∀ w, Fixed.Separates (@ask m) w → (m+1)/2 ≤ w.length :=
  ⟨⟨_,upper m,by simp [windows]⟩,lower h⟩
end Intervals

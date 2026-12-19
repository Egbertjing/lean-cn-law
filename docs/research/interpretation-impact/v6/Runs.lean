import Days
namespace Days
variable {Q : Nat → Prop}

theorem run_end (s fuel : Nat) (h : s + fuel = 76) :
    ∃ z, s ≤ z ∧ z ≤ 76 ∧ (∀ b, s ≤ b → b < z → Edge Q b) ∧
      (z < 76 → ¬ Edge Q z) := by
  induction fuel generalizing s with
  | zero =>
    exact ⟨s,by omega,by omega,by intros; omega,by intros; omega⟩
  | succ k ih =>
    by_cases e : Edge Q s
    · obtain ⟨z,l,u,g,c⟩ := ih (s+1) (by omega)
      refine ⟨z,by omega,u,?_,c⟩
      intro b lo hi
      by_cases a : b = s
      · exact a.symm ▸ e
      · exact g b (by omega) hi
    · exact ⟨s,by omega,by omega,by intros; omega,fun _ => e⟩

def Suffix (Q : Nat → Prop) (s : Nat) (xs : List Block) :=
  xs.Pairwise (fun a d => ∀ b, Inside a b → ¬Inside d b) ∧
  (∀ b, s ≤ b ∧ Active Q b ↔ ∃ a ∈ xs, Inside a b) ∧
  (∀ a ∈ xs, ∀ b, Inside a b → Inside a (b+1) → Edge Q b) ∧
  (∀ a ∈ xs, ∀ b, Inside a b → b < 76 → Edge Q b → Inside a (b+1))

theorem suffix_exists (fuel s : Nat) (h : s + fuel = 77) : ∃ xs, Suffix Q s xs := by
  induction fuel using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    by_cases last : s = 77
    · refine ⟨[],by simp,?_,by simp,by simp⟩
      intro b
      simp only [Active]
      constructor
      · rintro ⟨l,_,u,_⟩
        omega
      · simp
    by_cases active : Active Q s
    · obtain ⟨z,l,u,links,closed⟩ := run_end (Q := Q) s (76-s) (by omega)
      obtain ⟨ys,d,dom,ilk,cl⟩ := ih (76-z) (by omega) (z+1) (by omega)
      let a : Block := ⟨s,z+1-s⟩
      have inside (b) : Inside a b ↔ s ≤ b ∧ b ≤ z := by
        simp only [Inside,a]
        omega
      refine ⟨a :: ys, List.pairwise_cons.mpr ⟨?_,d⟩,?_,?_,?_⟩
      · intro w m b i j
        have := ((dom b).mpr ⟨w,m,j⟩).1
        rw [inside] at i
        omega
      · intro b
        constructor
        · rintro ⟨lb,act⟩
          by_cases k : b ≤ z
          · exact ⟨a,by simp,(inside b).mpr ⟨lb,k⟩⟩
          · obtain ⟨v,m,n⟩ := (dom b).mp ⟨by omega,act⟩
            exact ⟨v,List.mem_cons_of_mem _ m,n⟩
        · rintro ⟨v,m,n⟩
          rcases List.mem_cons.mp m with rfl'|m
          · rw [rfl',inside] at n
            by_cases k : b = s
            · subst b
              exact ⟨by omega,active⟩
            obtain ⟨t,ht,c⟩ := links (b-1) (by omega) (by omega)
            have := active.1
            exact ⟨by omega,by omega,by omega,t,ht,Or.inr (by omega)⟩
          · obtain ⟨lb,ac⟩ := (dom b).mpr ⟨v,m,n⟩
            exact ⟨by omega,ac⟩
      · intro v m b i j
        rcases List.mem_cons.mp m with eq|m
        · rw [eq,inside] at i j
          exact links b (by omega) (by omega)
        · exact ilk v m b i j
      · intro v m b i hi e
        rcases List.mem_cons.mp m with eq|m
        · rw [eq,inside] at i ⊢
          by_cases k : b = z
          · subst b
            exact False.elim (closed hi e)
          · omega
        · exact cl v m b i hi e
    · obtain ⟨ys,d,dom,ilk,cl⟩ := ih (fuel-1) (by omega) (s+1) (by omega)
      refine ⟨ys,d,?_,ilk,cl⟩
      intro b
      rw [← dom]
      by_cases e : s = b
      · subst b
        simp [active]
      · constructor <;> rintro ⟨l,g⟩ <;> exact ⟨by omega,g⟩

theorem arbitrary_dates (Q : Nat → Prop) :
    ∃ xs, Runs Q xs ∧ Minimum Q (xs.map (fun a => (a.size+1)/2)).sum := by
  obtain ⟨xs,d,dom,links,cl⟩ := suffix_exists (Q := Q) 77 0 rfl
  have r : Runs Q xs := ⟨d,fun b => by simpa using dom b,links,cl⟩
  exact ⟨xs,r,segment_minimum r⟩

end Days

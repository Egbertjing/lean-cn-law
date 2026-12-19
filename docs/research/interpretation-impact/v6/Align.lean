import AdaptiveDays
namespace Align
open Days AdaptiveDays
def small (q : Nat) := q = 140 ∨ q ≤ 136 ∧ q % 3 ≠ 0
theorem sizes :
    ((List.range 64).map (·+77) |>.filter (fun q => q == 140 || (q ≤ 136 && q%3 != 0))).length = 41 ∧
    ((List.range 64).map (·+77) |>.filter (fun q => q == 140 || q%3 != 0)).length = 43 := by
  decide +kernel

theorem extra (q : Nat) (lo : 77 ≤ q) (hi : q ≤ 140) :
    sparse q ∧ ¬small q ↔ q = 137 ∨ q = 139 := by
  unfold sparse small
  omega

theorem inc (t : Test) (a : Allowed small t) : Allowed sparse t :=
  ⟨a.1,a.2.1,a.2.2.imp_right And.right⟩
def norm (t : Test) := if t.q ≤ 136 then t else {t with q := 140}
theorem allowed (t : Test) (a : Allowed sparse t) : Allowed small (norm t) := by
  unfold norm
  split
  · exact ⟨a.1,a.2.1,a.2.2.imp_right (fun h => ⟨by assumption,h⟩)⟩
  · exact ⟨by simp,by simp,Or.inl rfl⟩

theorem preserve (t : Test) (a : Allowed sparse t) (n : Nat) (hn : n ≤ 76) :
    result (norm t) n = result t n := by
  rw [normal _ _ (allowed t a).1 hn, normal t n a.1 hn]
  unfold norm
  split
  · rfl
  · rcases t with ⟨q,k,w⟩
    cases k <;> simp only [center] at * <;> try rfl
    simp [show n < 140-60 by omega,show n < q-60 by omega]

theorem classes (x y : Nat) (hx : x ≤ 76) (hy : y ≤ 76) :
    (∀ t, Allowed small t → result t x = result t y) ↔ label x = label y := by
  rw [← same_classes (Q := sparse) (fun _ a => a) x y hx hy]
  refine ⟨fun h t a => ?_,fun h t a => h t (inc t a)⟩
  rw [← preserve t a x hx,← preserve t a y hy]
  exact h _ (allowed t a)

theorem fixed41 : Minimum small 41 := by
  obtain ⟨⟨w,ok,len⟩,low⟩ := sparse_min
  constructor
  · refine ⟨w.map norm,⟨?_,?_⟩,by simpa⟩
    · intro u m
      obtain ⟨t,h,rfl⟩ := List.mem_map.mp m
      exact allowed t (ok.1 t h)
    · intro x y hx hy eq t a
      apply ok.2 x y hx hy _ t (inc t a)
      intro u h
      rw [← preserve u (ok.1 u h) x hx,← preserve u (ok.1 u h) y hy]
      exact eq _ (List.mem_map.mpr ⟨u,h,rfl⟩)
  · intro w hw
    refine low w ⟨fun t h => inc t (hw.1 t h),?_⟩
    intro x y hx hy eq t a
    rw [← preserve t a x hx,← preserve t a y hy]
    exact hw.2 x y hx hy eq _ (allowed t a)

def widen : Plan small → Plan sparse
  | .leaf k => .leaf k
  | .ask t a f => .ask t (inc t a) (fun b => widen (f b))
theorem same_run (n d : Nat) (p : Plan small) : run n d (widen p) = run n d p := by
  induction d generalizing p with
  | zero => cases p <;> rfl
  | succ d ih => cases p <;> simp [widen,run,ih]

def smallPlan : Plan small :=
  letI : DecidablePred small := fun q =>
    inferInstanceAs (Decidable (q = 140 ∨ q ≤ 136 ∧ q%3 ≠ 0))
  build small true 6 15 77

theorem adaptive41 : Solves 6 smallPlan ∧ ∀ d (p : Plan small), Solves d p → 6 ≤ d := by
  refine ⟨by unfold Solves; decide +kernel,fun d p hp => sparse_lower (p := widen p) ?_⟩
  intro n
  rw [same_run]
  exact hp n
end Align

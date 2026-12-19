import Days
namespace DayLoss
open Days

def survivor (w : List Test) (d : Nat) := w.filter (fun t => t.q != d)
def Tolerant (w : List Test) := ∀ d, Enough allDays (survivor w d)

def silent (q : Nat) : Test := ⟨q,.silent,false⟩
def accept (q : Nat) : Test := ⟨q,.accept,false⟩
def calendar := (List.range 60).map (fun i => 77+i)
def backup := accept 77 :: accept 136 :: calendar.map silent

theorem calendar_mem (d : Nat) : d ∈ calendar ↔ 77 ≤ d ∧ d ≤ 136 := by
  simp only [calendar,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,h,rfl⟩
    omega
  · intro h
    exact ⟨d-77,by omega,by omega⟩

theorem calendar_nd : calendar.Nodup := by
  apply List.pairwise_map.mpr
  exact List.pairwise_lt_range.imp (by intro i j h; omega)

theorem backup_size : backup.length = 62 ∧ calendar.length = 60 ∧
    (∀ t ∈ backup, t.q ∈ calendar) := by
  refine ⟨rfl,rfl,?_⟩
  intro t h
  rcases List.mem_cons.mp h with e|m
  · rw [e,calendar_mem]
    decide
  rcases List.mem_cons.mp m with e|m
  · rw [e,calendar_mem]
    decide
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
  exact hq

theorem valid (t) (m : t ∈ backup) : Allowed allDays t ∧ t.kind ≠ .waive := by
  have g := (calendar_mem _).mp (backup_size.2.2 t m)
  refine ⟨⟨g.1,by omega,trivial⟩,?_⟩
  rcases List.mem_cons.mp m with e|m
  · simp [e,accept]
  rcases List.mem_cons.mp m with e|m
  · simp [e,accept]
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
  simp [silent]

theorem needed {w} (h : Enough allDays w) (b : Nat) (l : 16 ≤ b) (u : b ≤ 76) :
    ∃ t ∈ w, Hit t b := by
  apply Classical.byContradiction
  intro no
  have a := h.2 (b-1) b (by omega) u (by
    intro t m
    apply Classical.byContradiction
    intro ne
    exact no ⟨t,m,necessary t (h.1 t m).1 b l u ne⟩)
  have e := (same_classes (Q := allDays) (fun _ _ => trivial) _ _ (by omega) u).mp a
  unfold label at e
  omega

theorem only_two (t : Test) (a : Allowed allDays t) (b : Nat)
    (l : 18 ≤ b) (hit : Hit t b) :
    t.kind = .silent ∧ (t.q = b+59 ∨ t.q = b+60) := by
  have := a.1
  cases k : t.kind <;> simp [Hit,center,k] at hit ⊢ <;> omega

theorem every_silent {w} (h : Tolerant w) (q : Nat) (m : q ∈ calendar) :
    ∃ t ∈ w, t.kind = .silent ∧ t.q = q := by
  have g := (calendar_mem _).mp m
  let b := if q = 136 then 76 else q-59
  let d := if q = 136 then 135 else q+1
  have l : 18 ≤ b := by unfold b; split <;> omega
  obtain ⟨t,k,s⟩ := needed (h d) b (by omega) (by unfold b; split <;> omega)
  obtain ⟨z,p⟩ := only_two t ((h d).1 t k) b l s
  obtain ⟨a,ne⟩ := List.mem_filter.mp k
  simp only [bne_iff_ne] at ne
  exact ⟨t,a,z,by unfold b at p; unfold d at ne; split at p <;> split at ne <;> omega⟩

theorem dates_lower {w} (h : Tolerant w) (ds : List Nat)
    (incl : ∀ t ∈ w, t.q ∈ ds) : 60 ≤ ds.length := by
  apply List.Nodup.length_le_of_subset calendar_nd
  intro q m
  obtain ⟨t,a,_,e⟩ := every_silent h q m
  exact e ▸ incl t a

theorem declaration {w} (h : Tolerant w) (d : Nat) :
    ∃ t ∈ w, t.kind ≠ .silent ∧ t.q ≠ d := by
  obtain ⟨t,m,c⟩ := needed (h d) 16 (by decide) (by decide)
  have u := ((h d).1 t m).1
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  refine ⟨t,a,?_,by simpa using b⟩
  intro k
  simp [Hit,center,k] at c
  omega

def tag (t : Test) := match t.kind with
  | .silent => t.q
  | _ => t.q+200

theorem tests_lower {w} (h : Tolerant w) : 62 ≤ w.length := by
  obtain ⟨x,m,g,_⟩ := declaration h 0
  obtain ⟨y,n,f,d⟩ := declaration h x.q
  have nd : ((x.q+200) :: (y.q+200) :: calendar).Nodup := by
    simp [List.nodup_cons,calendar_nd,calendar_mem]
    omega
  have sub : ((x.q+200) :: (y.q+200) :: calendar) ⊆ w.map tag := by
    intro i hi
    rcases List.mem_cons.mp hi with e|hi
    · exact List.mem_map.mpr ⟨x,m,by cases k : x.kind <;> simp [tag,k,e] at g ⊢⟩
    rcases List.mem_cons.mp hi with e|hi
    · exact List.mem_map.mpr ⟨y,n,by cases k : y.kind <;> simp [tag,k,e] at f ⊢⟩
    obtain ⟨t,a,k,r⟩ := every_silent h i hi
    exact List.mem_map.mpr ⟨t,a,by simp [tag,k,r]⟩
  simpa [calendar] using nd.length_le_of_subset sub

theorem two_days_impossible (w : List Test) (b : Nat) (l : 18 ≤ b) (u : b ≤ 76) :
    ¬ Enough allDays (survivor (survivor w (b+59)) (b+60)) := by
  intro h
  obtain ⟨t,m,c⟩ := needed h b (by omega) u
  have p := (only_two t (h.1 t m) b l c).2
  simp [survivor] at m
  omega

def retained (keep : Nat → Bool) := backup.filter (fun t => keep t.q)

theorem exact_failures (keep : Nat → Bool) :
    Enough allDays (retained keep) ↔
    (keep 77 = true ∨ keep 136 = true) ∧
    ∀ q : Nat, 77 ≤ q → q ≤ 135 → keep q = true ∨ keep (q+1) = true := by
  constructor
  · intro h
    constructor
    · obtain ⟨t,m,c⟩ := needed h 16 (by decide) (by decide)
      obtain ⟨a,k⟩ := List.mem_filter.mp m
      rcases List.mem_cons.mp a with rfl|a
      · exact Or.inl k
      rcases List.mem_cons.mp a with rfl|a
      · exact Or.inr k
      obtain ⟨q,g,rfl⟩ := List.mem_map.mp a
      have := (calendar_mem _).mp g
      simp only [Hit,center,silent] at c
      omega
    · intro q lo hi
      obtain ⟨t,m,c⟩ := needed h (q-59) (by omega) (by omega)
      have p := (only_two t (h.1 t m) (q-59) (by omega) c).2
      have g := (List.mem_filter.mp m).2
      change keep t.q = true at g
      rcases (show t.q = q ∨ t.q = q+1 by omega) with e|e
      · exact Or.inl (e ▸ g)
      · exact Or.inr (e ▸ g)
  · rintro ⟨decl,adj⟩
    have find (b : Nat) (lo : 16 ≤ b) (hi : b ≤ 76) :
        ∃ t ∈ retained keep, Hit t b := by
      by_cases a : b ≤ 17
      · rcases decl with e|e
        · exact ⟨accept 77,List.mem_filter.mpr ⟨by simp [backup],e⟩,
            by simp [Hit,accept,center]; omega⟩
        · exact ⟨accept 136,List.mem_filter.mpr ⟨by simp [backup],e⟩,
            by simp [Hit,accept,center]; omega⟩
      have aux (q : Nat) (g : q = b+59 ∨ q = b+60) (k : keep q = true) :
          ∃ t ∈ retained keep, Hit t b := by
        have m : q ∈ calendar := (calendar_mem _).mpr (by omega)
        exact ⟨silent q,List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨q,m,rfl⟩)),k⟩,by simp only [Hit,center,silent]; omega⟩
      rcases adj (b+59) (by omega) (by omega) with e|e
      · exact aux _ (Or.inl rfl) e
      · exact aux _ (Or.inr rfl) e
    have ok (t) (h : t ∈ retained keep) := valid t (List.mem_filter.mp h).1
    refine ⟨fun t m => (ok t m).1,?_⟩
    intro x y hx hy eq
    apply (same_classes (Q := allDays) (fun _ _ => trivial) x y hx hy).mpr
    have fwd (a b : Nat) (hi : b ≤ 76) (l : label a < label b)
        (g : ∀ t ∈ retained keep, result t a = result t b) : False := by
      unfold label at l
      obtain ⟨t,m,h⟩ := find b (by omega) hi
      exact crosses _ (ok t m).1.1 (ok t m).2 a b b (by omega) (by omega) hi h (g t m)
    rcases Nat.lt_trichotomy (label x) (label y) with l|l|l
    · exact False.elim (fwd x y hy l eq)
    · exact l
    · exact False.elim (fwd y x hx l (fun t m => (eq t m).symm))

theorem robust : Tolerant backup := by
  intro d
  change Enough allDays (retained (fun q => q != d))
  apply (exact_failures _).mpr
  simp only [bne_iff_ne]
  constructor
  · omega
  · intro q _ _
    omega
end DayLoss

import Fixed
import CnLaw.Semantics.CivilCommercial.Succession.LegacyAcceptance

namespace Days
open CnLaw.Semantics CnLaw.Semantics.LegacyAcceptance
inductive Kind where | accept | waive | silent
structure Test where
  q : Nat
  kind : Kind
  willing : Bool

def result (t : Test) (n : Nat) :=
  proceduralStep some .draftNotice 0 (.beforeDeath (some n))
    (match t.kind with
     | .accept => .accepted 76 none
     | .waive => .waived 76 none
     | .silent => .noneEstablished) t.q none t.willing

def center (t : Test) := match t.kind with
  | .silent => t.q - 60
  | _ => 16

def Allowed (Q : Nat → Prop) (t : Test) := 77 ≤ t.q ∧ t.q ≤ 140 ∧ Q t.q

def Hit (t : Test) (b : Nat) := center t = b ∨ center t + 1 = b

theorem window (n d : Nat) (h : n ≤ d) :
    assessAt some .draftNotice 0 (.beforeDeath (some n)) d none =
    if d < n+60 then Window.within else if d = n+60 then .unestablished else .late := by
  simp [assessAt, anchor, deadline, CivilTimeLimits.afterCutoff, Nat.not_lt.mpr h,
    Option.filter, Option.any]
  by_cases a : d < n+60
  · simp [a]
  by_cases b : d = n+60
  · simp [b]
  simp [a,b,show ¬ n+60 ≤ n by omega,show n+60 < d by omega]

theorem normal (t : Test) (n : Nat) (hq : 77 ≤ t.q) (hn : n ≤ 76) :
    result t n = if n < center t then .exclude else if n = center t then .needsEvidence
      else match t.kind with
        | .waive => .exclude
        | _ => remainingParty t.willing := by
  rcases t with ⟨q,k,w⟩
  change 77 ≤ q at hq
  have base : ¬ q < 76 := by omega
  have sil : legacyParty .noDeclaration
      (assessAt some .draftNotice 0 (.beforeDeath (some n)) q none) w =
      if n < q-60 then .exclude else if n = q-60 then .needsEvidence else remainingParty w := by
    rw [window n q (by omega)]
    rcases Nat.lt_trichotomy q (n+60) with a|a|a
    · rw [ite_eq_left a, ite_eq_right (by omega : ¬n < q-60), ite_eq_right (by omega : n ≠ q-60)]
      rfl
    · rw [ite_eq_right (by omega : ¬q < n+60), ite_eq_left a, ite_eq_right (by omega : ¬n < q-60),
        ite_eq_left (by omega : n = q-60)]
      rfl
    · rw [ite_eq_right (by omega : ¬q < n+60), ite_eq_right (by omega : q ≠ n+60),
        ite_eq_left (by omega : n < q-60)]
      rfl
  cases k
  case silent => exact sil
  all_goals
    simp only [result, proceduralStep, center, Nat.not_lt_zero, base, ite_false, window n 76 hn]
    rcases Nat.lt_trichotomy n 16 with a|a|a
    · simp [show ¬76 < n+60 by omega, show 76 ≠ n+60 by omega, a]
      rw [ite_eq_left (by omega : n < q-60)] at sil
      exact sil
    · subst n
      rfl
    · simp [show 76 < n+60 by omega, show ¬n < 16 by omega, show n ≠ 16 by omega, legacyParty]

def Enough (Q : Nat → Prop) (w : List Test) :=
  (∀ t ∈ w, Allowed Q t) ∧ ∀ x y : Nat, x ≤ 76 → y ≤ 76 →
    (∀ t ∈ w, result t x = result t y) → ∀ t, Allowed Q t → result t x = result t y

theorem necessary (t : Test) (h : 77 ≤ t.q) (b : Nat) (lo : 16 ≤ b) (hi : b ≤ 76)
    (diff : result t (b-1) ≠ result t b) : Hit t b := by
  rw [normal t _ h (by omega), normal t _ h hi] at diff
  unfold Hit
  (repeat' split at diff) <;> first | contradiction | omega

theorem crosses (t : Test) (h : 77 ≤ t.q) (good : t.kind ≠ .waive)
    (x y b : Nat) (lt : x < b) (le : b ≤ y) (hi : y ≤ 76) (hit : Hit t b) :
    result t x ≠ result t y := by
  rw [normal t _ h (by omega), normal t _ h hi]
  unfold Hit at hit
  cases k : t.kind <;> simp [k] at good ⊢ <;>
    unfold remainingParty <;> (repeat' split) <;> first | omega | decide

variable {Q : Nat → Prop}

def Active (Q : Nat → Prop) (b : Nat) :=
  16 ≤ b ∧ b ≤ 76 ∧ ∃ t, Allowed Q t ∧ Hit t b

def Edge (Q : Nat → Prop) (b : Nat) := ∃ t, Allowed Q t ∧ center t = b

theorem clean (t : Test) (h : Allowed Q t) :
    ∃ u, Allowed Q u ∧ u.kind ≠ .waive ∧ center u = center t := by
  rcases t with ⟨q,k,w⟩
  cases k
  · exact ⟨⟨q,.accept,false⟩,h,by simp,rfl⟩
  · exact ⟨⟨q,.accept,false⟩,h,by simp,rfl⟩
  · exact ⟨⟨q,.silent,false⟩,h,by simp,rfl⟩

theorem between {x y : Nat} (xy : x ≤ y) (hi : y ≤ 76) (t : Test)
    (h : Allowed Q t) (diff : result t x ≠ result t y) :
    ∃ b, Active Q b ∧ x < b ∧ b ≤ y := by
  have low : 16 ≤ center t := by
    have := h.1
    unfold center
    split <;> omega
  rw [normal t x h.1 (by omega), normal t y h.1 hi] at diff
  by_cases a : x < center t ∧ center t ≤ y
  · exact ⟨center t, ⟨low,by omega,t,h,Or.inl rfl⟩,a⟩
  by_cases b : x < center t + 1 ∧ center t + 1 ≤ y
  · exact ⟨center t+1, ⟨by omega,by omega,t,h,Or.inr rfl⟩,b⟩
  (repeat' split at diff) <;> first | contradiction | omega

def Minimum (Q : Nat → Prop) (n : Nat) :=
  (∃ w, Enough Q w ∧ w.length = n) ∧ ∀ w, Enough Q w → n ≤ w.length

/-- Dual certificate. Each marker needs its own observation. A right edge is
preferred whenever it can also cover the following required boundary. -/
theorem optimal (p : List Nat) (nd : p.Nodup)
    (act : ∀ b ∈ p, Active Q b)
    (indep : ∀ b ∈ p, ∀ c ∈ p, ∀ t, Allowed Q t → Hit t b → Hit t c → b = c)
    (cover : ∀ b, Active Q b → b ∈ p ∨ (b-1 ∈ p ∧ Edge Q (b-1))) :
    Minimum Q p.length := by
  classical
  constructor
  · have pick (b : Nat) : ∃ t : Test, b ∈ p →
        Allowed Q t ∧ t.kind ≠ .waive ∧ Hit t b ∧ (Edge Q b → center t = b) := by
      by_cases m : b ∈ p
      · by_cases e : Edge Q b
        · obtain ⟨t,h,c⟩ := e
          obtain ⟨u,g,a,d⟩ := clean t h
          exact ⟨u,fun _ => ⟨g,a,Or.inl (d.trans c),fun _ => d.trans c⟩⟩
        · obtain ⟨t,h,c⟩ := (act b m).2.2
          obtain ⟨u,g,a,d⟩ := clean t h
          exact ⟨u,fun _ => ⟨g,a,by unfold Hit; rw [d]; exact c,fun f => False.elim (e f)⟩⟩
      · exact ⟨⟨140,.accept,false⟩,fun i => False.elim (m i)⟩
    let f := fun b => Classical.choose (pick b)
    have hf (b) (m : b ∈ p) : Allowed Q (f b) ∧ (f b).kind ≠ .waive ∧
        Hit (f b) b ∧ (Edge Q b → center (f b) = b) := Classical.choose_spec (pick b) m
    have forward (x y : Nat) (xy : x ≤ y) (hi : y ≤ 76)
        (eq : ∀ t ∈ p.map f, result t x = result t y) (t : Test) (ht : Allowed Q t) :
        result t x = result t y := by
      apply Classical.byContradiction
      intro diff
      obtain ⟨b,a,l,r⟩ := between xy hi t ht diff
      have reject (i) (m : i ∈ p) (hit : Hit (f i) b) : False :=
        crosses _ (hf i m).1.1 (hf i m).2.1 x y b l r hi hit
          (eq _ (List.mem_map.mpr ⟨i,m,rfl⟩))
      rcases cover b a with m|⟨m,e⟩
      · exact reject b m (hf b m).2.2.1
      · exact reject _ m (Or.inr (by rw [(hf _ m).2.2.2 e]; omega))
    refine ⟨p.map f, ⟨?_,?_⟩,List.length_map f⟩
    · intro t h
      obtain ⟨b,m,rfl⟩ := List.mem_map.mp h
      exact (hf b m).1
    · intro x y hx hy eq t h
      rcases Nat.le_total x y with a|a
      · exact forward x y a hy eq t h
      · exact (forward y x a hx (fun u m => (eq u m).symm) t h).symm
  · intro w hw
    have pick (b : Nat) : ∃ t : Test, b ∈ p → t ∈ w ∧ Hit t b := by
      by_cases m : b ∈ p
      · obtain ⟨lo,hi,t,ht,hb⟩ := act b m
        obtain ⟨u,hu,g,d⟩ := clean t ht
        apply Classical.byContradiction
        intro no
        have eq := hw.2 (b-1) b (by omega) hi (by
          intro v hv
          apply Classical.byContradiction
          intro ne
          exact no ⟨v,fun _ => ⟨hv,necessary v (hw.1 v hv).1 b lo hi ne⟩⟩) u hu
        exact crosses u hu.1 g _ _ b (by omega) (by omega) hi
          (by unfold Hit; rw [d]; exact hb) eq
      · exact ⟨⟨140,.accept,false⟩,fun i => False.elim (m i)⟩
    let f := fun b => Classical.choose (pick b)
    have hf (b) (m : b ∈ p) : f b ∈ w ∧ Hit (f b) b := Classical.choose_spec (pick b) m
    have nodup : (p.map f).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ nd
      intro b c mb mc ne eq
      exact ne (indep b mb c mc (f b) (hw.1 _ (hf b mb).1) (hf b mb).2
        (by rw [eq]; exact (hf c mc).2))
    have sub : p.map f ⊆ w := by
      intro t ht
      obtain ⟨b,m,rfl⟩ := List.mem_map.mp ht
      exact (hf b m).1
    simpa using nodup.length_le_of_subset sub

structure Block where
  start : Nat
  size : Nat

def Inside (a : Block) (b : Nat) := a.start ≤ b ∧ b < a.start + a.size

def marks (a : Block) := (List.range ((a.size+1)/2)).map (fun i => a.start + 2*i)

theorem marked (a : Block) (b : Nat) :
    b ∈ marks a ↔ Inside a b ∧ (b-a.start)%2 = 0 := by
  simp only [marks,List.mem_map,List.mem_range,Inside]
  constructor
  · rintro ⟨i,h,rfl⟩
    omega
  · intro h
    exact ⟨(b-a.start)/2,by omega,by omega⟩

/-- A partition of active boundaries into runs. Each internal link must exist,
and no available link may connect different runs. -/
structure Runs (Q : Nat → Prop) (xs : List Block) : Prop where
  disjoint : xs.Pairwise (fun a d => ∀ b, Inside a b → ¬Inside d b)
  domain : ∀ b, Active Q b ↔ ∃ a ∈ xs, Inside a b
  links : ∀ a ∈ xs, ∀ b, Inside a b → Inside a (b+1) → Edge Q b
  closed : ∀ a ∈ xs, ∀ b, Inside a b → b < 76 → Edge Q b → Inside a (b+1)

theorem distinct (xs : List Block)
    (d : xs.Pairwise (fun a u => ∀ b, Inside a b → ¬Inside u b)) :
    (xs.flatMap marks).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.pairwise_cons] at d
    rw [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr (List.pairwise_lt_range.imp ?_),ih d.2,?_⟩
    · intro i j h
      simp only [ne_eq]
      omega
    · intro b m c k e
      obtain ⟨u,h,n⟩ := List.mem_flatMap.mp k
      subst c
      exact d.1 u h b ((marked _ _).mp m).1 ((marked _ _).mp n).1

theorem segment_minimum {xs} (r : Runs Q xs) :
    Minimum Q (xs.map (fun a => (a.size+1)/2)).sum := by
  have len : (xs.flatMap marks).length = (xs.map (fun a => (a.size+1)/2)).sum := by
    simp [List.length_flatMap,marks]
  rw [← len]
  have noNext (b : Nat) (m : b ∈ xs.flatMap marks) (n : b+1 ∈ xs.flatMap marks)
      (e : Edge Q b) : False := by
    obtain ⟨a,ma,ha⟩ := List.mem_flatMap.mp m
    obtain ⟨u,mu,hu⟩ := List.mem_flatMap.mp n
    rw [marked] at ha hu
    have hi := ((r.domain _).mpr ⟨u,mu,hu.1⟩).2.1
    have h := r.closed a ma b ha.1 (by omega) e
    have unique (ys : List Block)
        (d : ys.Pairwise (fun v w => ∀ z, Inside v z → ¬ Inside w z))
        (i : a ∈ ys) (j : u ∈ ys) : a = u := by
      induction ys with
      | nil => simp at i
      | cons v ys ih =>
        rw [List.pairwise_cons] at d
        rcases List.mem_cons.mp i with rfl|ii <;> rcases List.mem_cons.mp j with q|j
        · exact q.symm
        · exact False.elim (d.1 u j _ h hu.1)
        · subst v
          exact False.elim (d.1 a ii _ hu.1 h)
        · exact ih d.2 ii j
    have := unique xs r.disjoint ma mu
    subst u
    unfold Inside at ha
    omega
  apply optimal _ (distinct xs r.disjoint)
  · intro b h
    obtain ⟨a,m,n⟩ := List.mem_flatMap.mp h
    exact (r.domain b).mpr ⟨a,m,((marked _ _).mp n).1⟩
  · intro b mb c mc t ht x y
    rcases x with x|x <;> rcases y with y|y
    · omega
    · exact False.elim (noNext b mb (by rwa [← x,y]) ⟨t,ht,x⟩)
    · exact False.elim (noNext c mc (by rwa [← y,x]) ⟨t,ht,y⟩)
    · omega
  · intro b h
    obtain ⟨a,m,n⟩ := (r.domain b).mp h
    by_cases e : (b-a.start)%2 = 0
    · exact Or.inl (List.mem_flatMap.mpr ⟨a,m,(marked _ _).mpr ⟨n,e⟩⟩)
    · unfold Inside at n
      right
      constructor
      · exact List.mem_flatMap.mpr ⟨a,m,(marked _ _).mpr (by unfold Inside; omega)⟩
      · apply r.links a m <;> unfold Inside <;> omega

def allDays (_ : Nat) := True
def sparse (q : Nat) := q = 140 ∨ q % 3 ≠ 0

theorem edge16 (h : Q 140) : Edge Q 16 :=
  ⟨⟨140,.accept,false⟩,⟨by decide,by decide,h⟩,rfl⟩

theorem edgeAt (b : Nat) (lo : 17 ≤ b) (hi : b ≤ 76) (h : Q (b+60)) :
    Edge Q b :=
  ⟨⟨b+60,.silent,false⟩,⟨by simp; omega,by simp; omega,h⟩,by simp [center]⟩

theorem active_all (inc : ∀ q, sparse q → Q q) (b : Nat) :
    Active Q b ↔ 16 ≤ b ∧ b ≤ 76 := by
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
  by_cases a : b ≤ 17
  · obtain ⟨t,ht,c⟩ := edge16 (inc 140 (Or.inl rfl))
    exact ⟨t,ht,by unfold Hit; omega⟩
  by_cases e : (b+60)%3 = 0
  · obtain ⟨t,ht,c⟩ := edgeAt (b-1) (by omega) (by omega) (inc _ (Or.inr (by omega)))
    exact ⟨t,ht,Or.inr (by omega)⟩
  · obtain ⟨t,ht,c⟩ := edgeAt b (by omega) h.2 (inc _ (Or.inr e))
    exact ⟨t,ht,Or.inl c⟩

theorem full_min : Minimum allDays 31 := by
  -- Boundary 17 also has an edge to 18 via day 77, hence one full run.
  apply segment_minimum (xs := [⟨16,61⟩])
  constructor
  · simp
  · intro b
    rw [active_all (Q := allDays) (fun _ _ => trivial)]
    simp [Inside]
    omega
  · intro a m b h g
    simp at m
    subst a
    simp [Inside] at h g
    by_cases e : b = 16
    · subst b
      exact edge16 trivial
    · exact edgeAt _ (by omega) (by omega) trivial
  · intro a m b h g _
    simp at m
    subst a
    simp [Inside] at h ⊢
    omega

def triples := (List.range 20).map (fun i => Block.mk (16+3*i) 3) ++ [⟨76,1⟩]

theorem triple_mem (a : Block) :
    a ∈ triples ↔ (∃ i : Nat, i < 20 ∧ a = ⟨16+3*i,3⟩) ∨ a = ⟨76,1⟩ := by
  simp [triples,eq_comm]

theorem sparse_min : Minimum sparse 41 := by
  apply segment_minimum (xs := triples)
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr (List.pairwise_lt_range.imp ?_),by simp,?_⟩
    · intro i j h b
      simp only [Inside]
      omega
    · intro a h d m b
      simp at m
      subst d
      obtain ⟨i,g,rfl⟩ := List.mem_map.mp h
      rw [List.mem_range] at g
      simp only [Inside]
      omega
  · intro b
    rw [active_all (Q := sparse) (fun _ h => h)]
    constructor
    · intro h
      by_cases last : b = 76
      · exact ⟨⟨76,1⟩,(triple_mem _).mpr (Or.inr rfl),by simp [Inside,last]⟩
      · exact ⟨⟨16+3*((b-16)/3),3⟩,
          (triple_mem _).mpr (Or.inl ⟨(b-16)/3,by omega,rfl⟩),by simp only [Inside]; omega⟩
    · rintro ⟨a,m,h⟩
      rcases (triple_mem a).mp m with ⟨i,g,rfl⟩|rfl <;> simp only [Inside] at h <;> omega
  · intro a m b h g
    rcases (triple_mem a).mp m with ⟨i,u,rfl⟩|rfl <;> simp only [Inside] at h g
    · by_cases s : b = 16
      · subst b
        exact edge16 (Or.inl rfl)
      · exact edgeAt b (by omega) (by omega) (Or.inr (by omega))
    · omega
  · rintro a m b h l ⟨⟨q,k,w⟩,ht,hc⟩
    simp only [Allowed,sparse] at ht
    rcases (triple_mem a).mp m with ⟨i,u,rfl⟩|rfl <;> simp only [Inside] at h ⊢
    · cases k <;> simp only [center] at hc <;> omega
    · omega

def label (n : Nat) := n - 15

theorem same_classes (inc : ∀ q, sparse q → Q q) (x y : Nat) (hx : x ≤ 76) (hy : y ≤ 76) :
    (∀ t, Allowed Q t → result t x = result t y) ↔ label x = label y := by
  have fwd (a b : Nat) (hi : b ≤ 76) (diff : label a < label b)
      (e : ∀ t, Allowed Q t → result t a = result t b) : False := by
    unfold label at diff
    obtain ⟨_,_,t,ht,c⟩ := (active_all inc b).mpr ⟨by omega,hi⟩
    obtain ⟨u,hu,g,d⟩ := clean t ht
    exact crosses u hu.1 g a b b (by omega) (by omega) hi
      (by unfold Hit; rw [d]; exact c) (e u hu)
  constructor
  · intro e
    rcases Nat.lt_trichotomy (label x) (label y) with l|l|l
    · exact False.elim (fwd x y hy l e)
    · exact l
    · exact False.elim (fwd y x hx l (fun t h => (e t h).symm))
  · intro e t ht
    unfold label at e
    apply Classical.byContradiction
    intro ne
    rcases Nat.le_total x y with h|h
    · obtain ⟨b,⟨lo,_⟩,l,r⟩ := between h hy t ht ne
      omega
    · obtain ⟨b,⟨lo,_⟩,l,r⟩ := between h hx t ht (Ne.symm ne)
      omega

theorem classes62 : (∀ n, n ≤ 76 → label n < 62) ∧ (∀ i : Fin 62, ∃ n ≤ 76, label n = i.val) := by
  unfold label
  exact ⟨by intros; omega,fun i => ⟨i.val+15,by omega,by omega⟩⟩

def selected : List Test :=
  ⟨140,.accept,false⟩ :: (List.range 30).map (fun i => ⟨78 + 2*i,.silent,false⟩)

theorem selected31 : selected.length = 31 ∧ Enough allDays selected := by
  have valid (t) (h : t ∈ selected) : Allowed allDays t ∧ t.kind ≠ .waive := by
    rcases List.mem_cons.mp h with e|m
    · subst t
      simp [Allowed,allDays]
    · obtain ⟨i,u,rfl⟩ := List.mem_map.mp m
      rw [List.mem_range] at u
      simp [Allowed,allDays]
      omega
  have find (b : Nat) (l : 16 ≤ b) (u : b ≤ 76) : ∃ t ∈ selected, Hit t b := by
    by_cases small : b ≤ 17
    · exact ⟨⟨140,.accept,false⟩,List.mem_cons_self,by simp [Hit,center]; omega⟩
    · let i := (b-18)/2
      refine ⟨⟨78+2*i,.silent,false⟩,List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨i,List.mem_range.mpr (by unfold i; omega),rfl⟩),?_⟩
      simp only [Hit,center,i]
      omega
  refine ⟨by rfl,fun t m => (valid t m).1,?_⟩
  intro x y hx hy eq
  apply (same_classes (Q := allDays) (fun _ _ => trivial) x y hx hy).mpr
  have fwd (a b : Nat) (hi : b ≤ 76) (d : label a < label b)
      (g : ∀ t ∈ selected, result t a = result t b) : False := by
    unfold label at d
    obtain ⟨t,m,h⟩ := find b (by omega) hi
    exact crosses _ (valid t m).1.1 (valid t m).2 a b b (by omega) (by omega) hi h (g t m)
  rcases Nat.lt_trichotomy (label x) (label y) with l|l|l
  · exact False.elim (fwd x y hy l eq)
  · exact l
  · exact False.elim (fwd y x hx l (fun t m => (eq t m).symm))

end Days

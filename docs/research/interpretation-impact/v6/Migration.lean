import Reach
import DayLoss
namespace Migration
open Days Rank Reach DayLoss

def pool (added : Bool) (q : Nat) :=
  q = 140 ∨ (78 ≤ q ∧ q ≤ 134 ∧ (added = true ∨ q ≠ 106))

theorem active (a : Bool) (b : Nat) : Active (pool a) b ↔ 16 ≤ b ∧ b ≤ 75 := by
  rw [formula (Q := pool a) ⟨140,by decide,by decide,Or.inl rfl⟩]
  unfold pool
  constructor
  · rintro ⟨l,u,g|g|⟨q,h,i,m,n⟩⟩ <;> omega
  · intro h
    refine ⟨by omega,by omega,?_⟩
    by_cases z : b ≤ 17
    · omega
    right; right
    by_cases e : b = 46 ∨ b = 75
    · exact ⟨b+59,by omega,by omega,Or.inr ⟨by omega,by omega,Or.inr (by omega)⟩,by omega⟩
    · exact ⟨b+60,by omega,by omega,Or.inr ⟨by omega,by omega,Or.inr (by omega)⟩,by omega⟩

theorem edge (a : Bool) (b : Nat) (l : 16 ≤ b) (u : b ≤ 75) :
    Edge (pool a) b ↔ b = 16 ∨ (18 ≤ b ∧ b ≤ 74 ∧ (a = true ∨ b ≠ 46)) := by
  constructor
  · rintro ⟨⟨q,k,w⟩,⟨g,_,m⟩,h⟩
    change pool a q at m
    unfold pool at m
    cases a <;> cases k <;> simp [center] at h m ⊢ <;> omega
  · rintro (rfl|⟨p,r,z⟩)
    · exact edge16 (Or.inl rfl)
    · exact edgeAt (Q := pool a) b (by omega) (by omega) (Or.inr ⟨by omega,by omega,by cases a <;> simp at z ⊢ <;> omega⟩)

def before := [Block.mk 16 2,⟨18,29⟩,⟨47,29⟩]
def after := [Block.mk 16 2,⟨18,58⟩]

theorem old_runs : Runs (pool false) before := by
  constructor
  · simp [before,Inside,List.pairwise_cons]
    (repeat' first | constructor | intro) <;> omega
  · intro b
    rw [active]
    simp [before,Inside]
    omega
  · intro d m b i j
    simp [before] at m
    rcases m with rfl|rfl|rfl <;> simp only [Inside] at i j <;>
      rw [edge _ _ (by omega) (by omega)] <;> simp <;> omega
  · intro d m b i _ g
    simp [before] at m
    rcases m with rfl|rfl|rfl <;> simp only [Inside] at i ⊢ <;>
      rw [edge _ _ (by omega) (by omega)] at g <;> simp at g <;> omega

theorem new_runs : Runs (pool true) after := by
  constructor
  · simp [after,Inside,List.pairwise_cons]
    intros
    omega
  · intro b
    rw [active]
    simp [after,Inside]
    omega
  · intro d m b i j
    simp [after] at m
    rcases m with rfl|rfl <;> simp only [Inside] at i j <;>
      rw [edge _ _ (by omega) (by omega)] <;> simp <;> omega
  · intro d m b i _ g
    simp [after] at m
    rcases m with rfl|rfl <;> simp only [Inside] at i ⊢ <;>
      rw [edge _ _ (by omega) (by omega)] at g <;> simp at g <;> omega

theorem costs : rank (pool false) 76 = 60 ∧ rank (pool true) 76 = 60 ∧
    Minimum (pool false) 31 ∧ Minimum (pool true) 30 :=
  ⟨total old_runs,total new_runs,segment_minimum old_runs,segment_minimum new_runs⟩

theorem unchanged (x y : Nat) (hx : x ≤ 76) (hy : y ≤ 76) :
    Same (pool false) x y ↔ Same (pool true) x y := by
  have eq (n) : rank (pool false) n = rank (pool true) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [rank,rank,ih]
      by_cases a : 16 ≤ n+1 ∧ n+1 ≤ 75 <;> simp [active,a]
  rw [classes _ hx hy,classes _ hx hy,eq,eq]

theorem preserved (w : List Test) (h : Enough (pool false) w) : Enough (pool true) w := by
  constructor
  · intro t m
    obtain ⟨l,u,g⟩ := h.1 t m
    exact ⟨l,u,by unfold pool at g ⊢; simp; omega⟩
  · intro x y a b e
    exact (unchanged x y a b).mp (h.2 x y a b e)

-- Entry i represents query day 78+i. Two virtual false entries pad the ends.
def Covers (p : Bool) (xs : List Bool) :=
  ∀ i ≤ xs.length, (p::xs).getD i false = true ∨ xs.getD i false = true

theorem cons_cover (p b : Bool) (xs : List Bool) :
    Covers p (b::xs) ↔ (p = true ∨ b = true) ∧ Covers b xs := by
  constructor
  · intro h
    exact ⟨h 0 (Nat.zero_le _),fun i l => by simpa only [List.getD_cons_succ] using h (i+1) (Nat.succ_le_succ l)⟩
  · rintro ⟨a,g⟩ (_|i) l
    · exact a
    · simpa only [List.getD_cons_succ] using g i (Nat.le_of_succ_le_succ l)

theorem weight {p xs} (h : Covers p xs) :
    xs.length + (!p).toNat ≤ 2*xs.count true := by
  induction xs generalizing p with
  | nil =>
    have g := h 0 (by simp)
    cases p <;> simp [List.getD] at g ⊢
  | cons b xs ih =>
    obtain ⟨a,g⟩ := (cons_cover _ _ _).mp h
    have := ih g
    cases p <;> cases b <;> simp at a this ⊢ <;> omega

def enumerate : Nat → Nat → Bool → List (List Bool)
  | 0,k,p => if p && k == 0 then [[]] else []
  | n+1,k,p =>
    if n+1+(!p).toNat > 2*k then [] else
    (if p then (enumerate n k false).map (false :: ·) else []) ++
    (if k = 0 then [] else (enumerate n (k-1) true).map (true :: ·))

theorem complete (n k : Nat) (p : Bool) (xs : List Bool) :
    xs ∈ enumerate n k p ↔ xs.length = n ∧ xs.count true = k ∧ Covers p xs := by
  induction n generalizing p k xs with
  | zero =>
    cases xs with
    | nil =>
      cases p <;> cases k <;> simp [enumerate,Covers,List.getD]
    | cons => simp [enumerate]
  | succ n ih =>
    rw [enumerate]
    split
    · rename_i h
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨e,g,z⟩
      have := weight z
      omega
    · cases xs with
      | nil =>
        cases p <;> cases k <;> simp
      | cons b xs =>
        cases p <;> cases b <;> cases k <;>
          simp [List.mem_append,ih,cons_cover]

def indices (xs : List Bool) := (List.range xs.length).filter (fun i => xs.getD i false)

theorem count_indices (xs : List Bool) : (indices xs).length = xs.count true := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    unfold indices at ih ⊢
    rw [List.length_cons,List.range_succ_eq_map,List.filter_cons,List.filter_map]
    cases b <;> simp [Function.comp_def] at ih ⊢ <;> exact ih

def schedule (xs : List Bool) :=
  accept 140 :: (indices xs).map (fun i => silent (78+i))

theorem size (xs) : (schedule xs).length = xs.count true + 1 := by
  simp [schedule,count_indices]

theorem selected (xs : List Bool) (i : Nat) (g : xs.getD i false = true) :
    i < xs.length ∧ silent (78+i) ∈ schedule xs := by
  have l : i < xs.length := by
    apply Nat.lt_of_not_ge
    intro h
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h] at g
  exact ⟨l,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,
    List.mem_filter.mpr ⟨List.mem_range.mpr l,g⟩,rfl⟩)⟩

theorem enough (a : Bool) (xs : List Bool) (len : xs.length = 57) :
    Enough (pool a) (schedule xs) ↔
      (a = true ∨ xs.getD 28 false = false) ∧ Covers false xs := by
  constructor
  · intro h
    constructor
    · cases a
      · right
        cases e : xs.getD 28 false
        · rfl
        · have g := (h.1 _ (selected xs 28 e).2).2.2
          simp [pool,silent] at g
      · exact Or.inl rfl
    · intro i l
      let b := i+18
      have g : Active (pool a) b := (active _ _).mpr (by unfold b; omega)
      obtain ⟨lo,hi,t,m,c⟩ := g
      obtain ⟨u,v,k,e⟩ := clean t m
      apply Classical.byContradiction
      intro no
      apply crosses u v.1 k (b-1) b b (by omega) (by omega) hi (by unfold Hit; rw [e]; exact c)
      apply h.2 _ _ (by omega) hi _ u v
      intro w hw
      apply Classical.byContradiction
      intro diff
      have f := necessary w (h.1 w hw).1 b lo hi diff
      rcases List.mem_cons.mp hw with s|s
      · subst w
        simp only [Hit,center,accept,b] at f
        omega
      obtain ⟨j,mj,rfl⟩ := List.mem_map.mp s
      have bit := (List.mem_filter.mp mj).2
      simp only [Hit,center,silent,b] at f
      apply no
      rcases (show i = j+1 ∨ i = j by omega) with z|z
      · rw [z,List.getD_cons_succ]
        exact Or.inl bit
      · subst i
        exact Or.inr bit
  · rintro ⟨allowed,g⟩
    have ok (t) (m : t ∈ schedule xs) : Allowed (pool a) t ∧ t.kind ≠ .waive := by
      rcases List.mem_cons.mp m with z|z
      · subst t
        simp [accept,Allowed,pool]
      obtain ⟨i,u,rfl⟩ := List.mem_map.mp z
      obtain ⟨l,d⟩ := List.mem_filter.mp u
      rw [List.mem_range] at l
      change xs.getD i false = true at d
      refine ⟨⟨?_,?_,?_⟩,by simp [silent]⟩
      · simp [silent]; omega
      · simp [silent]; omega
      · refine Or.inr ⟨by simp [silent],by simp [silent]; omega,?_⟩
        rcases allowed with z|z
        · exact Or.inl z
        · right
          intro e
          change 78+i = 106 at e
          have : i = 28 := by omega
          rw [this,z] at d
          contradiction
    have cut (b) (h : Active (pool a) b) : ∃ t ∈ schedule xs, Hit t b := by
      obtain ⟨lo,hi⟩ := (active _ _).mp h
      by_cases small : b ≤ 17
      · exact ⟨accept 140,List.mem_cons_self,by simp [Hit,center,accept]; omega⟩
      rcases g (b-18) (by omega) with p|p
      · cases z : b-18 with
        | zero => rw [z,List.getD_cons_zero] at p; contradiction
        | succ i =>
          rw [z,List.getD_cons_succ] at p
          exact ⟨_,(selected xs i p).2,by simp only [Hit,center,silent]; omega⟩
      · exact ⟨_,(selected xs _ p).2,by simp only [Hit,center,silent]; omega⟩
    refine ⟨fun t m => (ok t m).1,?_⟩
    intro x y hx hy eq t ht
    have forward (i j) (l : i ≤ j) (u : j ≤ 76)
        (e : ∀ w ∈ schedule xs, result w i = result w j) : result t i = result t j := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨b,h,g1,g2⟩ := between l u t ht ne
      obtain ⟨w,m,p⟩ := cut b h
      exact crosses w (ok w m).1.1 (ok w m).2 i j b g1 g2 u p (e w m)
    rcases Nat.le_total x y with l|l
    · exact forward x y l hy eq
    · exact (forward y x l hx (fun w h => (eq w h).symm)).symm

def plans (a : Bool) := (enumerate 57 (if a then 29 else 30) false).filter
    (fun xs => a || !xs.getD 28 false)

theorem exact_plans (a) (xs) :
    xs ∈ plans a ↔ xs.length = 57 ∧ Enough (pool a) (schedule xs) ∧
        (schedule xs).length = (if a then 30 else 31) := by
  rw [plans,List.mem_filter,complete]
  by_cases l : xs.length = 57
  · rw [enough a xs l,size]
    cases a <;> simp [l,and_comm,and_left_comm,and_assoc]
  · simp [l]

def edits (x y : List Bool) :=
  ((List.range 57).filter (fun i => y.getD i false && !x.getD i false)).length

def target := (List.range 57).map (fun i => decide (i%2 = 0))

def changes := (plans false).map fun w => (edits w target,edits target w)


theorem new_unique : plans true = [target] := by decide +kernel
theorem old_count : (plans false).length = 196 := by decide +kernel

theorem unique_words (n k : Nat) (p : Bool) : (enumerate n k p).Nodup := by
  induction n generalizing p k with
  | zero => rw [enumerate]; split <;> simp
  | succ n ih =>
    rw [enumerate]
    split
    · simp
    · apply List.pairwise_append.mpr
      refine ⟨?_,?_,?_⟩
      · split
        · apply List.pairwise_map.mpr
          exact (ih k false).imp (by intro a b d; simp [d])
        · simp
      · split
        · simp
        · apply List.pairwise_map.mpr
          exact (ih (k-1) true).imp (by intro a b d; simp [d])
      · intro x a y b
        split at a <;> split at b <;> simp at a b
        obtain ⟨u,_,rfl⟩ := a
        obtain ⟨v,_,rfl⟩ := b
        simp

theorem distinct_old : (plans false).Nodup := (unique_words 57 30 false).filter _

theorem no_shortening {w : List Test} (h : Enough (pool false) w)
    (u : List Test) (sub : u ⊆ w) (g : Enough (pool true) u) : 31 ≤ u.length := by
  apply costs.2.2.1.2
  exact ⟨fun t m => h.1 t (sub m),fun x y l r e =>
    (unchanged x y l r).mpr (g.2 x y l r e)⟩

def histogram := (List.range 27).map fun i => changes.count (i+1,i+2)
theorem distribution : histogram =
    [1,2,3,4,5,6,7,8,9,10,11,12,13,14,13,12,11,10,9,8,7,6,5,4,3,2,1] := by
  decide +kernel

theorem limits : changes.all (fun p =>
    decide (1 ≤ p.1 ∧ p.1 ≤ 27 ∧ p.2 = p.1+1)) = true := by decide +kernel

theorem unused (a : Bool) (n : Nat) (h : n ≤ 76) :
    result ⟨140,.silent,a⟩ n = .exclude := by
  rw [normal _ n (by simp) h,ite_eq_left (by simp [center]; omega)]

theorem drop_unused (a : Bool) (w : List Test)
    (h : Enough (pool a) (silent 140 :: w)) : Enough (pool a) w := by
  refine ⟨fun t m => h.1 t (List.mem_cons_of_mem _ m),?_⟩
  intro x y hx hy eq
  apply h.2 x y hx hy
  intro t m
  rcases List.mem_cons.mp m with rfl|m
  · exact (unused false x hx).trans (unused false y hy).symm
  · exact eq t m

theorem migration (xs : List Bool) (h : xs ∈ plans false) :
    Enough (pool true) (schedule xs) ∧
    1 ≤ edits xs target ∧ edits xs target ≤ 27 ∧ edits target xs = edits xs target + 1 := by
  have v := ((exact_plans false xs).mp h).2.1
  have g : (edits xs target,edits target xs) ∈ changes := List.mem_map.mpr ⟨xs,h,rfl⟩
  exact ⟨preserved _ v,of_decide_eq_true (List.all_eq_true.mp limits _ g)⟩
end Migration

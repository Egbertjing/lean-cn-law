import Runs
import Rank
namespace Reach
open Days Rank
abbrev DisjointRuns (xs : List Block) :=
  xs.Pairwise (fun a d => ∀ b, Inside a b → ¬Inside d b)
def volume (xs : List Block) := (xs.map Block.size).sum
def price (xs : List Block) := (xs.map fun a => (a.size+1)/2).sum
def points (a : Block) := (List.range a.size).map (fun i => a.start+i)

theorem inside (a : Block) (n) : n ∈ points a ↔ Inside a n := by
  simp only [points,List.mem_map,List.mem_range,Inside]
  constructor
  · rintro ⟨i,h,rfl⟩
    omega
  · intro h
    exact ⟨n-a.start,by omega,by omega⟩

theorem unique {xs} (h : DisjointRuns xs) {a d b} (i : a ∈ xs) (j : d ∈ xs)
    (x : Inside a b) (y : Inside d b) : a = d := by
  induction xs with
  | nil => simp at i
  | cons v ys ih =>
    rw [DisjointRuns,List.pairwise_cons] at h
    rcases List.mem_cons.mp i with e|ii <;> rcases List.mem_cons.mp j with f|jj
    · exact e.trans f.symm
    · subst a
      exact False.elim (h.1 d jj b x y)
    · subst d
      exact False.elim (h.1 a ii b y x)
    · exact ih h.2 ii jj

open Classical in
theorem total {Q xs} (r : Runs Q xs) : rank Q 76 = volume xs := by
  let cuts (n : Nat) := (List.range (n+1)).filter (fun b => decide (Active Q b))
  have card (n) : rank Q n = (cuts n).length := by
    induction n with
    | zero => simp [rank,cuts,List.range_succ,Active]
    | succ n ih =>
      rw [rank,ih]
      unfold cuts
      rw [List.range_succ (n := n+1),List.filter_append,List.length_append]
      by_cases a : Active Q (n+1) <;> simp [a]
  have nd : (xs.flatMap points).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply List.pairwise_map.mpr
      exact List.pairwise_lt_range.imp (by intro i j h; omega)
    · apply r.disjoint.imp
      intro a d h i hi j hj e
      subst j
      exact h i ((inside _ _).mp hi) ((inside _ _).mp hj)
  have both (b : Nat) : b ∈ cuts 76 ↔ b ∈ xs.flatMap points := by
    simp only [cuts,List.mem_filter,List.mem_range,decide_eq_true_eq,List.mem_flatMap,inside]
    rw [← r.domain]
    exact ⟨fun h => h.2,fun h => ⟨Nat.lt_succ_of_le h.2.1,h⟩⟩
  have nc : (cuts 76).Nodup := List.nodup_range.filter _
  have eq := Nat.le_antisymm (nc.length_le_of_subset (fun {b} => (both b).mp))
    (nd.length_le_of_subset (fun {b} => (both b).mpr))
  rw [card,eq]
  simp [volume,points,List.length_flatMap]

theorem singleton {Q xs} (r : Runs Q xs) (a : Block) (m : a ∈ xs) (u : a.size = 1) :
    a.start = 76 := by
  have i : Inside a a.start := by unfold Inside; omega
  obtain ⟨l,h,t,v,e⟩ := (r.domain _).mpr ⟨a,m,i⟩
  by_cases z : a.start = 76
  · exact z
  rcases e with e|e
  · have g := r.closed a m _ i (by omega) ⟨t,v,e⟩
    unfold Inside at g
    omega
  · have lo : 16 ≤ center t := by
      have := v.1
      unfold center
      split <;> omega
    obtain ⟨d,j,k⟩ := (r.domain (center t)).mp ⟨lo,by omega,t,v,Or.inl rfl⟩
    have g := r.closed d j _ k (by omega) ⟨t,v,rfl⟩
    rw [e] at g
    have eq := unique r.disjoint m j i g
    subst d
    unfold Inside at k
    omega

theorem budget (xs : List Block) (d : DisjointRuns xs)
    (short : ∀ a ∈ xs, a.size = 1 → a.start = 76) :
    volume xs ≤ 2*price xs ∧
    3*price xs ≤ 2*volume xs + (if ∃ a ∈ xs, a.size = 1 then 1 else 0) := by
  induction xs with
  | nil => simp [volume,price]
  | cons a xs ih =>
    rw [DisjointRuns,List.pairwise_cons] at d
    obtain ⟨l,h⟩ := ih d.2 fun u m => short u (List.mem_cons_of_mem _ m)
    have v : volume (a::xs) = a.size + volume xs := by simp [volume]
    have p : price (a::xs) = (a.size+1)/2 + price xs := by simp [price]
    rw [v,p]
    by_cases g : a.size = 1
    · have ne : ¬∃ b ∈ xs, b.size = 1 := by
        rintro ⟨b,m,u⟩
        have := short a (by simp) g
        have := short b (by simp [m]) u
        exact d.1 b m 76 (by unfold Inside; omega) (by unfold Inside; omega)
      rw [ite_eq_right ne] at h
      rw [ite_eq_left (show ∃ b ∈ a :: xs, b.size = 1 from ⟨a,by simp,g⟩)]
      omega
    · simp [g] at h ⊢
      omega

def Real (K M : Nat) := ∃ Q : Nat → Prop, (∃ q, 77 ≤ q ∧ q ≤ 140 ∧ Q q) ∧
    rank Q 76 + 1 = K ∧ Minimum Q M

theorem bounds {K M} (h : Real K M) :
    3 ≤ K ∧ K ≤ 62 ∧ K-1 ≤ 2*M ∧ 3*M ≤ 2*K-1 := by
  obtain ⟨Q,ne,rfl,minim⟩ := h
  obtain ⟨xs,r,p⟩ := arbitrary_dates Q
  have e : M = price xs := by
    obtain ⟨u,g,a⟩ := minim.1
    obtain ⟨w,f,b⟩ := p.1
    unfold price
    exact Nat.le_antisymm (Nat.le_trans (minim.2 w f) (Nat.le_of_eq b)) (Nat.le_trans (p.2 u g) (Nat.le_of_eq a))
  have b := budget xs r.disjoint (singleton r)
  have u := total r
  have cap (n) : rank Q n ≤ n - 15 := by
    induction n with
    | zero => simp [rank]
    | succ n ih =>
      rw [rank]
      split
      · rename_i h
        have := h.1
        omega
      · omega
  have l := mono Q (by decide : 17 ≤ 76)
  have a : Active Q 16 := (formula ne 16).mpr ⟨by decide,by decide,Or.inl rfl⟩
  have c : Active Q 17 := (formula ne 17).mpr ⟨by decide,by decide,Or.inr (Or.inl rfl)⟩
  have step (n) (g : Active Q (n+1)) : rank Q (n+1) = rank Q n + 1 := by simp [rank,g]
  have s1 : rank Q 16 = rank Q 15 + 1 := step 15 a
  have s2 : rank Q 17 = rank Q 16 + 1 := step 16 c
  have := cap 76
  split at b <;> omega

def link (xs : List Block) (n : Nat) :=
  ∃ a ∈ xs, Inside a n ∧ (Inside a (n+1) ∨ n = 76)

def query (xs : List Block) (q : Nat) := q = 140 ∨ link xs (q-60)

theorem realize (xs : List Block) (d : DisjointRuns xs) (first : link xs 16)
    (good : ∀ a ∈ xs, 16 ≤ a.start ∧ a.start+a.size ≤ 77 ∧ (2 ≤ a.size ∨ a.start = 76)) :
    Runs (query xs) xs := by
  have right (b) (l : 16 ≤ b) (u : b ≤ 76) (e : link xs b) : Edge (query xs) b := by
    by_cases h : b = 16
    · subst b
      exact edge16 (Or.inl rfl)
    · apply edgeAt _ (by omega) u
      exact Or.inr (by simpa using e)
  have left (b) (u : b ≤ 76) (e : Edge (query xs) b) : link xs b := by
    obtain ⟨⟨q,k,w⟩,⟨l,_,g⟩,rfl⟩ := e
    change query xs q at g
    cases k
    · exact first
    · exact first
    · simp only [center] at u ⊢
      rcases g with h|h
      · omega
      · exact h
  refine ⟨d,?_,?_,?_⟩
  · intro b
    constructor
    · rintro ⟨l,u,t,g,h⟩
      rcases h with e|e
      · obtain ⟨a,m,i,_⟩ := left b u ⟨t,g,e⟩
        exact ⟨a,m,i⟩
      · obtain ⟨a,m,_,i⟩ := left (center t) (by omega) ⟨t,g,rfl⟩
        rcases i with i|i
        · exact ⟨a,m,by rwa [e] at i⟩
        · omega
    · rintro ⟨a,m,i⟩
      obtain ⟨l,u,g⟩ := good a m
      unfold Inside at i
      refine ⟨by omega,by omega,?_⟩
      by_cases last : b+1 < a.start+a.size ∨ b = 76
      · obtain ⟨t,h,c⟩ := right b (by omega) (by omega)
          ⟨a,m,i,by unfold Inside; omega⟩
        exact ⟨t,h,Or.inl c⟩
      · obtain ⟨t,h,c⟩ := right (b-1) (by omega) (by omega)
          ⟨a,m,by unfold Inside; omega,Or.inl (by unfold Inside; omega)⟩
        exact ⟨t,h,Or.inr (by omega)⟩
  · intro a m b i j
    have := good a m
    unfold Inside at i j
    exact right b (by omega) (by omega) ⟨a,m,i,Or.inl j⟩
  · intro a m b i u e
    obtain ⟨c,n,j,z⟩ := left b (by omega) e
    have eq := unique d m n i j
    subst c
    exact z.resolve_right (by omega)

theorem from_blocks {xs} (r : Runs (query xs) xs) : Real (volume xs+1) (price xs) :=
  ⟨query xs,⟨140,by decide,by decide,Or.inl rfl⟩,by rw [total r],segment_minimum r⟩

def stack (l t : Nat) : List Block :=
  ⟨16,l⟩ :: ((List.range t).map (fun i => Block.mk (16+l+3*i) 3) ++ [⟨76,1⟩])

theorem stacks (l t : Nat) (lo : 3 ≤ l) (hi : l+3*t ≤ 60) :
    Real (l+3*t+2) ((l+1)/2+2*t+1) := by
  have dis : DisjointRuns (stack l t) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro a m b i j
      simp only [Inside] at i
      rcases List.mem_append.mp m with m|m
      · obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
        simp only [Inside] at j
        omega
      · simp at m
        subst a
        simp only [Inside] at j
        omega
    · apply List.pairwise_append.mpr
      refine ⟨List.pairwise_map.mpr (List.pairwise_lt_range.imp ?_),by simp,?_⟩
      · intro i j h b
        simp only [Inside]
        omega
      · intro a m c n b
        obtain ⟨k,g,rfl⟩ := List.mem_map.mp m
        rw [List.mem_range] at g
        simp at n
        subst c
        simp only [Inside]
        omega
  have r := realize (stack l t) dis
    ⟨⟨16,l⟩,List.mem_cons_self,by simp [Inside]; omega,Or.inl (by simp [Inside]; omega)⟩ (by
      intro a m
      rcases List.mem_cons.mp m with e|m
      · subst a
        simp only
        omega
      rcases List.mem_append.mp m with m|m
      · obtain ⟨k,g,rfl⟩ := List.mem_map.mp m
        rw [List.mem_range] at g
        simp only
        omega
      · simp at m
        subst a
        decide)
  have v : volume (stack l t) + 1 = l+3*t+2 := by
    simp [volume,stack,Function.comp_def,List.map_const',List.sum_replicate_nat]
    omega
  have p : price (stack l t) = (l+1)/2+2*t+1 := by
    simp [price,stack,Function.comp_def,List.map_const',List.sum_replicate_nat]
    omega
  rw [← v,← p]
  exact from_blocks r

theorem spectrum (v m : Nat) (cap : v ≤ 59) :
    Real (v+3) m ↔ 1+(v+1)/2 ≤ m ∧ m ≤ 1+(2*v+2)/3 := by
  constructor
  · intro h
    have := bounds h
    omega
  · intro h
    by_cases e : m = 1+(v+1)/2
    · let xs := [Block.mk 16 (v+2)]
      have r := realize xs (by simp [DisjointRuns,xs])
        ⟨⟨16,v+2⟩,by simp [xs],by simp [Inside],Or.inl (by simp [Inside]; omega)⟩
        (by intro a g; simp [xs] at g; subst a; simp; omega)
      have k : volume xs + 1 = v+3 := by simp [volume,xs]
      have p : price xs = m := by simp [price,xs]; omega
      rw [← k,← p]
      exact from_blocks r
    · let t := 2*m-v-4
      let l := v+1-3*t
      have g : 3 ≤ l ∧ l+3*t ≤ 60 ∧ l+3*t+2 = v+3 ∧ (l+1)/2+2*t+1 = m := by
        unfold l t
        omega
      rw [← g.2.2.1,← g.2.2.2]
      exact stacks l t g.1 g.2.1

theorem spread (K i j : Nat) (a : Real K i) (b : Real K j) : i ≤ j+10 := by
  have h := bounds a
  have g := bounds b
  omega

theorem sharp : Real 62 41 ∧ Real 62 31 :=
  ⟨(spectrum 59 41 (by decide)).mpr (by decide),(spectrum 59 31 (by decide)).mpr (by decide)⟩

theorem widths (K : Nat) :
    (∃ i : Nat, Real K i ∧ Real K (i+10)) ↔ K = 59 ∨ K = 61 ∨ K = 62 := by
  constructor
  · rintro ⟨i,a,b⟩
    have h := bounds a
    have g := bounds b
    omega
  · rintro (rfl|rfl|rfl)
    · exact ⟨29,(spectrum 56 29 (by decide)).mpr (by decide),
        (spectrum 56 39 (by decide)).mpr (by decide)⟩
    · exact ⟨30,(spectrum 58 30 (by decide)).mpr (by decide),
        (spectrum 58 40 (by decide)).mpr (by decide)⟩
    · exact ⟨31,sharp.2,sharp.1⟩

theorem pair_count :
    ((List.range 60).map (fun v => (2*v+2)/3 + 1 - (v+1)/2)).sum = 360 := by
  decide +kernel
end Reach

import Days
import Intervals
namespace Rank
open Days
variable {Q : Nat → Prop}

theorem formula (nonempty : ∃ q, 77 ≤ q ∧ q ≤ 140 ∧ Q q) (b : Nat) :
    Active Q b ↔ 1 ≤ b ∧ b ≤ 76 ∧ (b = 16 ∨ b = 17 ∨
      ∃ q, 77 ≤ q ∧ q ≤ 140 ∧ Q q ∧ (b = q-60 ∨ b = q-59)) := by
  constructor
  · rintro ⟨l,u,⟨q,k,w⟩,⟨a,d,m⟩,hit⟩
    change 77 ≤ q at a
    refine ⟨by omega,u,?_⟩
    cases k <;> simp only [Hit,center] at hit
    · omega
    · omega
    · exact Or.inr (Or.inr ⟨q,a,d,m,by omega⟩)
  · obtain ⟨q,a,d,m⟩ := nonempty
    rintro ⟨l,u,h⟩
    rcases h with rfl|rfl|⟨p,g,j,v,h⟩
    · exact ⟨by decide,u,⟨q,.accept,false⟩,⟨a,d,m⟩,Or.inl rfl⟩
    · exact ⟨by decide,u,⟨q,.accept,false⟩,⟨a,d,m⟩,Or.inr rfl⟩
    · exact ⟨by omega,u,⟨p,.silent,false⟩,⟨g,j,v⟩,by simp only [Hit,center]; omega⟩

open Classical in
noncomputable def rank (Q : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => rank Q n + if Active Q (n+1) then 1 else 0

theorem mono (Q : Nat → Prop) {x y : Nat} (h : x ≤ y) : rank Q x ≤ rank Q y := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [rank]; omega

theorem onto (Q : Nat → Prop) (n i : Nat) (h : i ≤ rank Q n) :
    ∃ x ≤ n, rank Q x = i := by
  induction n with
  | zero =>
    rw [rank] at h
    exact ⟨0,by omega,by rw [rank]; omega⟩
  | succ n ih =>
    by_cases small : i ≤ rank Q n
    · obtain ⟨x,l,r⟩ := ih small
      exact ⟨x,by omega,r⟩
    · refine ⟨n+1,by omega,?_⟩
      rw [rank] at h ⊢
      split at h <;> split <;> first | contradiction | omega

theorem no_cut (Q : Nat → Prop) (x y : Nat) (l : x ≤ y) :
    rank Q x = rank Q y ↔ ∀ b, x < b → b ≤ y → ¬ Active Q b := by
  constructor
  · intro eq b a d hb
    have := mono Q (show x ≤ b-1 by omega)
    have s := mono Q d
    have g : rank Q b = rank Q (b-1) + 1 := by
      cases b with
      | zero => omega
      | succ b => simp [rank,hb]
    omega
  · intro h
    induction l with
    | refl => rfl
    | @step n le ih =>
      change x ≤ n at le
      rw [rank,ite_eq_right (h (n+1) (by omega) (by omega)), Nat.add_zero]
      exact ih fun b a d => h b a (by omega)

def Same (Q : Nat → Prop) (x y : Nat) :=
  ∀ t, Allowed Q t → result t x = result t y

theorem ordered (Q : Nat → Prop) {x y : Nat} (l : x ≤ y) (hi : y ≤ 76) :
    Same Q x y ↔ rank Q x = rank Q y := by
  rw [no_cut Q x y l]
  constructor
  · rintro eq b a d ⟨_,_,t,ht,c⟩
    obtain ⟨u,hu,g,e⟩ := clean t ht
    exact crosses u hu.1 g x y b a d hi (by unfold Hit; rw [e]; exact c) (eq u hu)
  · intro h t ht
    apply Classical.byContradiction
    intro ne
    obtain ⟨b,w,a,d⟩ := between l hi t ht ne
    exact h b a d w

theorem classes (Q : Nat → Prop) {x y : Nat} (hx : x ≤ 76) (hy : y ≤ 76) :
    Same Q x y ↔ rank Q x = rank Q y := by
  rcases Nat.le_total x y with h|h
  · exact ordered Q h hy
  · rw [eq_comm,← ordered Q h hx]
    exact ⟨fun g t a => (g t a).symm,fun g t a => (g t a).symm⟩

def old (q : Nat) := q = 120 ∨ q = 140
def five (n : Nat) := if n < 16 then 0 else if n = 16 then 1 else
  if n < 60 then 2 else if n = 60 then 3 else 4

theorem old_active (b) : Active old b ↔ b = 16 ∨ b = 17 ∨ b = 60 ∨ b = 61 := by
  rw [formula (Q := old) ⟨120,by decide,by decide,Or.inl rfl⟩]
  unfold old
  constructor
  · rintro ⟨l,h,g|g|⟨q,a,d,v,u⟩⟩ <;> omega
  · intro h
    refine ⟨by omega,by omega,?_⟩
    rcases h with g|g|g
    · exact Or.inl g
    · exact Or.inr (Or.inl g)
    · exact Or.inr (Or.inr ⟨120,by decide,by decide,Or.inl rfl,by omega⟩)

theorem old_rank (n : Nat) : rank old n = five n := by
  induction n with
  | zero => rw [rank]; rfl
  | succ n ih =>
    rw [rank,ih]
    by_cases h : Active old (n+1)
    · rw [ite_eq_left h]
      rw [old_active] at h
      unfold five
      (repeat' split) <;> omega
    · rw [ite_eq_right h]
      rw [old_active] at h
      unfold five
      (repeat' split) <;> omega

theorem failure : Same old 61 62 ∧ ¬ Same (fun q => old q ∨ q = 121) 61 62 := by
  constructor
  · rw [classes old (by decide) (by decide),old_rank,old_rank]
    rfl
  · intro h
    have := h ⟨121,.silent,false⟩ ⟨by decide,by decide,Or.inr rfl⟩
    contradiction
theorem five_onto : ∀ i : Fin 5, ∃ n ≤ 76, five n = i.val := by
  intro i
  have h : i.val ≤ rank old 76 := by
    rw [old_rank]
    exact Nat.le_of_lt_succ i.isLt
  obtain ⟨n,l,g⟩ := onto old 76 i.val h
  exact ⟨n,l,(old_rank n).symm.trans g⟩

def threshold (i : Fin 5) (b : Nat) := decide (i.val < b)
def thresholdChain : Fixed.Chain threshold 4 where
  row i := ⟨4-i.val,by omega⟩
  mono := by
    intro i j h t
    simp [threshold]
    omega
  strict := by
    intro i
    refine ⟨4-i.val,?_⟩
    simp [threshold]
    omega

theorem thresholds : Fixed.Separates threshold [1,2,3,4] ∧
    ∀ w, Fixed.Separates threshold w → 4 ≤ w.length := by
  constructor
  · intro x y g
    have a := g 1 (by simp)
    have b := g 2 (by simp)
    have c := g 3 (by simp)
    have d := g 4 (by simp)
    simp only [threshold,decide_eq_decide] at a b c d
    exact Fin.ext (by omega)
  · intro w h
    exact Fixed.chain_lower thresholdChain h

theorem three_bits :
    Fixed.Separates (@Intervals.ask 5) [(0,2),(1,3),(3,4)] ∧
    ∀ (T : Type) (r : Fin 5 → T → Bool) w, Fixed.Separates r w → 3 ≤ w.length := by
  constructor
  · intro i j h
    have a := h (0,2) (by simp)
    have b := h (1,3) (by simp)
    have c := h (3,4) (by simp)
    simp only [Intervals.ask,decide_eq_decide] at a b c
    exact Fin.ext (by omega)
  · intro T r w h
    have cap := Fixed.capacity h
    by_cases v : w.length ≤ 2
    · have r' := Nat.pow_le_pow_right (by decide : 0 < 2) v
      omega
    · omega
end Rank

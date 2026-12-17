-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Examples.GovernmentProcurement.Spillover

/-!
A higher bid cannot erase an existing strict score deficit against a
fixed rival on an otherwise unchanged admitted pool. The second-quote
screen operates earlier and can invalidate the fixed-pool premise.
-/
namespace RuleGauge
namespace OwnPrice

theorem relative_min (p q k : Nat) (h : p ≤ q) :
    min q k * p ≤ min p k * q := by
  by_cases e : p ≤ k
  · rw [show min p k = p by omega, Nat.mul_comm p q]
    exact Nat.mul_le_mul_right p (by omega)
  · rw [show min p k = k by omega]
    exact Nat.mul_le_mul (by omega) h

/-- Compare the bidder's own price score across the two lists. -/
theorem own_score (w d : Nat) (x y : Bid) (others : List Bid)
    (ne : others ≠ []) (hp : adjusted d x ≤ adjusted d y) (hq : x.quality = y.quality) :
    numerator w d (base d (y::others)) y * adjusted d x ≤
    numerator w d (base d (x::others)) x * adjusted d y := by
  rw [base_insert d ne,base_insert d ne]
  unfold numerator
  rw [hq,Nat.add_mul,Nat.add_mul,Nat.mul_right_comm y.quality]
  apply Nat.add_le_add_left
  rw [Nat.mul_assoc w,Nat.mul_assoc w]
  exact Nat.mul_le_mul_left _ (relative_min _ _ _ hp)

/-- Whenever the higher quote is still at least tied with r, the lower
quote was already at least tied with r. The same weighting, rate, quality
and rival pool must be used. -/
theorem no_new_weak_lead (w d : Nat) (x y r : Bid) (others : List Bid)
    (hr : r ∈ others) (pos : 0 < adjusted d y)
    (hp : adjusted d x ≤ adjusted d y) (hq : x.quality = y.quality)
    (after : NoWorse w d (base d (y::others)) y r) :
    NoWorse w d (base d (x::others)) x r := by
  have ne := List.ne_nil_of_mem hr
  have hbase : base d (x::others) ≤ base d (y::others) := by
    rw [base_insert d ne,base_insert d ne]
    omega
  have inc : numerator w d (base d (x::others)) r ≤
      numerator w d (base d (y::others)) r :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hbase) _
  unfold NoWorse at after ⊢
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ numerator w d (base d (y::others)) r * adjusted d x * adjusted d y :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ inc)
    _ = numerator w d (base d (y::others)) r * adjusted d y * adjusted d x :=
      Nat.mul_right_comm ..
    _ ≤ numerator w d (base d (y::others)) y * adjusted d r * adjusted d x :=
      Nat.mul_le_mul_right _ after
    _ = numerator w d (base d (y::others)) y * adjusted d x * adjusted d r :=
      Nat.mul_right_comm ..
    _ ≤ numerator w d (base d (x::others)) x * adjusted d y * adjusted d r :=
      Nat.mul_le_mul_right _ (own_score w d x y others ne hp hq)
    _ = _ := Nat.mul_right_comm ..

/-- A change in original price alone, with preference fixed. -/
theorem deficit_persists (w d : Nat) (x y r : Bid) (others : List Bid)
    (hr : r ∈ others) (hd : d < 100) (positive : 0 < x.price)
    (higher : x.price ≤ y.price) (status : x.sme = y.sme) (hq : x.quality = y.quality)
    (before : ¬NoWorse w d (base d (x::others)) x r) :
    ¬NoWorse w d (base d (y::others)) y r := by
  have p : adjusted d x ≤ adjusted d y := by
    unfold adjusted
    rw [status]
    exact Nat.mul_le_mul_right _ higher
  exact fun h => before (no_new_weak_lead w d x y r others hr
    (adjusted_pos hd (by omega)) p hq h)

open Audit Audit.Spillover

def counter (p verdict : Nat) : Audit.File :=
  ⟨conf,{budget:=100,limit:=0},[{offered 1 1 45 0 with review:=verdict},
    offered 2 2 p 27,offered 3 3 99 30,offered 4 4 100 0],[]⟩

def order (a : Audit.File) := (assess a).ranks.map Rank.byOriginal

theorem second_changes :
    (assess (counter 90 0)).flags = [(1,0),(2,0),(3,0),(4,0)] ∧
    order (counter 90 0) = [3,2,1,4] ∧
    (assess (counter 91 0)).flags = [(1,2),(2,0),(3,0),(4,0)] ∧
    (assess (counter 91 0)).stage = .review ∧ order (counter 91 0) = [] := by
  decide +kernel

theorem outcome_conditional :
    (assess (counter 91 1)).stage = .ranked ∧
    order (counter 91 1) = [3,2,1,4] ∧
    (assess (counter 91 2)).stage = .ranked ∧
    (assess (counter 91 2)).rejected = [1] ∧
    (assess (counter 91 2)).selected = [2,3,4] ∧
    order (counter 91 2) = [1,2,3] := by
  decide +kernel

/-- This example fixes the recorded external conclusion. It becomes operative
only when required. It is not a prediction of the reviewer's decision. -/
theorem fixed_record_switch :
    (assess (counter 90 2)).selected = [1,2,3,4] ∧
    order (counter 90 2) = [3,2,1,4] ∧
    (assess (counter 91 2)).selected = [2,3,4] ∧
    order (counter 91 2) = [1,2,3] := by
  decide +kernel
def soleLeader (a : Audit.File) (i : Nat) : Bool :=
  let ans := assess a
  let leaders := fun col => (ans.ranks.filter fun k => col k == 1).map Rank.id
  ans.stage == .ranked && leaders Rank.byOriginal == [i] && leaders Rank.byAdjusted == [i]

private def windowAt (p v : Nat) : Bool :=
  soleLeader (counter p v) 2 == (decide (91 ≤ p) && decide (p ≤ 93) && decide (v = 2))

/-- Exact finite window, including endpoints and all three review dispositions.
The comparison is on both reported rank columns, not on rounded display data. -/
theorem winning_window (p v : Nat) (lo : 90 ≤ p) (hi : p ≤ 100) (hv : v ≤ 2) :
    soleLeader (counter p v) 2 = true ↔ 91 ≤ p ∧ p ≤ 93 ∧ v = 2 := by
  have table : (List.range 11).all (fun n => (List.range 3).all
      (fun t => windowAt (90+n) t)) = true := by decide +kernel
  have atP := List.all_eq_true.mp table (p-90) (List.mem_range.mpr (by omega))
  have hit := List.all_eq_true.mp atP v (List.mem_range.mpr (by omega))
  rw [show 90 + (p-90) = p by omega] at hit
  simp only [windowAt,beq_iff_eq] at hit
  rw [hit]
  simp [and_assoc]

end OwnPrice
end RuleGauge

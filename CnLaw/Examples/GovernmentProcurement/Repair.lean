-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Examples.GovernmentProcurement.Cases

/-!
A counterfactual design check. This is NOT the procedure in Order 87.
Calibrated benchmarks and the impossibility result are limited to scores
of form q + W * b / p. Clipping is outside that family.
-/
namespace RuleGauge
open Cases

/-- Nobody earns more than W on price, and somebody earns W. -/
def Calibrated (w d b : Nat) (xs : List Bid) : Prop :=
  (∀ x ∈ xs, w * b ≤ w * adjusted d x) ∧
  (∃ x ∈ xs, w * b = w * adjusted d x)

theorem calibrated_unique {w d b : Nat} (hw : 0 < w) {xs : List Bid} (hn : xs ≠ []) :
    Calibrated w d b xs ↔ b = base d xs := by
  obtain ⟨y,hy,eq⟩ := base_attained d hn
  constructor
  · rintro ⟨cap,x,hx,e⟩
    have ub := Nat.le_of_mul_le_mul_left (cap y hy) hw
    have lb := base_le d hx
    have t := (price_full_iff (d:=d) hw x).mp e
    omega
  · rintro rfl
    exact ⟨fun _ hx => price_part_capped w d hx, y,hy,congrArg _ eq.symm⟩

/-- Even if B depends arbitrarily on the entire input, no common numerator
meets both calibration requirements AND universal cross-brand independence.
One weight and one rate suffice to refute a guarantee for all settings. -/
theorem no_calibrated_invariance (B : List Bid → Nat)
    (norm : ∀ xs, xs ≠ [] → accepted (rules 10) xs = true →
      Calibrated 50 10 (B xs) xs) :
    ¬ (∀ (xs : List Bid) (x z : Bid), x ∈ xs → x.brand ≠ z.brand →
      accepted (rules 10) xs = true → accepted (rules 10) (z::xs) = true →
      leadAt 50 10 (B (z::xs)) true (z::xs) x = leadAt 50 10 (B xs) true xs x) := by
  intro h
  apply not_foreign_invariant
  intro xs x z hx hz old new
  have ne : xs ≠ [] := by intro e; simp [e] at hx
  have nz : z::xs ≠ [] := List.cons_ne_nil _ _
  have a := (calibrated_unique (by decide : 0 < 50) ne).mp (norm xs ne old)
  have b := (calibrated_unique (by decide : 0 < 50) nz).mp (norm (z::xs) nz new)
  unfold qualified
  rw [← a, ← b]
  exact h xs x z hx hz old new

namespace Alternative

/-- K is a fixed reference chosen before any bids. Distinct from the minimum. -/
def cappedNum (w d k : Nat) (x : Bid) : Nat :=
  x.quality * adjusted d x + w * min k (adjusted d x)

def cappedLead (w d k : Nat) (xs : List Bid) (x : Bid) : Bool :=
  xs.all fun y => x.brand != y.brand ||
    decide (cappedNum w d k y * adjusted d x ≤ cappedNum w d k x * adjusted d y)

theorem capped_bound (w d k : Nat) (x : Bid) :
    cappedNum w d k x ≤ (x.quality + w) * adjusted d x := by
  unfold cappedNum
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem capped_independent (w d k : Nat) (xs : List Bid) (x z : Bid)
    (h : x.brand ≠ z.brand) :
    cappedLead w d k (z :: xs) x = cappedLead w d k xs x := by
  simp [cappedLead,h]

/-- Consequence of the trade-off: a low K can leave everyone below full price
marks. A high K can give two distinct prices identical price marks. -/
theorem loses_full_credit :
    (pool.all fun x => decide (50 * min 8000 (adjusted 10 x) < 50 * adjusted 10 x)) = true := by
  decide +kernel

theorem loses_strict_order :
    adjusted 10 ax < adjusted 10 bx ∧
      min 12500 (adjusted 10 ax) = adjusted 10 ax ∧
      min 12500 (adjusted 10 bx) = adjusted 10 bx := by
  decide +kernel

end Alternative
end RuleGauge

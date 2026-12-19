import CnLaw.Semantics.CivilCommercial.Contracts.LiquidatedDamagesAdjustment

/-! 民法典第585条及合同编通则解释第65条的对照。金额单位为分，不倒推原案。 -/

namespace CnLaw.Examples.GuidingCases
open CnLaw.Semantics.LiquidatedDamagesAdjustment

/-- Current upstream direction check. Loss and exclusion clause are arbitrary
    parameters, not reconstructed historical findings. -/
def reduction (amount loss : Nat) (excluded malicious : Bool) (award : Option Nat) :
    LdAdjustmentInput := ⟨some amount, loss, .decrease, excluded, malicious, award⟩

theorem upstream_direction_only (amount loss award : Nat) (excluded bad : Bool) :
    adjustedLdReferenceFen (reduction amount loss excluded bad (some award)) = some award ↔
      award ≤ amount := by
  simpa [reduction] using art585_decrease_award_iff amount loss award award excluded bad

theorem upstream_no_award (a l : Nat) (x b : Bool) :
    adjustedLdReferenceFen (reduction a l x b none) = none := by rfl

theorem ordinary_is_not_a_computed_award (loss : Nat) (x : Bool) :
    ordinarilyDenyReduction (reduction 80000000 loss x true none) = true ∧
    adjustedLdReferenceFen (reduction 80000000 loss x true none) = none ∧
    adjustedLdReferenceFen (reduction 80000000 loss x true (some 80000000)) = some 80000000 ∧
    adjustedLdReferenceFen (reduction 80000000 loss x true (some 79000000)) = some 79000000 := by
  exact ⟨rfl, rfl, (upstream_direction_only ..).2 (by decide),
    (upstream_direction_only ..).2 (by decide)⟩

end CnLaw.Examples.GuidingCases

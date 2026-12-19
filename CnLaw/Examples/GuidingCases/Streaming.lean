import CnLaw.Examples.GuidingCases.Observation
import CnLaw.Examples.GuidingCases.Adjustment

/-! 指导案例189号，排他约定与获益参考的适用范围。金额单位为分。
https://www.court.gov.cn/fabu/xiangqing/382481.html -/

namespace CnLaw.Examples.GuidingCases
open CnLaw.Semantics.LiquidatedDamagesAdjustment

/- GC189. Current-law diagnostic, not a retroactive application. A bounded
   loss interval is optional evidence, not supplied by the actual judgment. -/
def checkRange (a lo hi : Nat) : Option Bool :=
  if lo > hi then none
  else if isExcessiveLd a hi then some true
  else if isExcessiveLd a lo then none else some false

theorem range_exact (a lo hi : Nat) (b : Bool) :
    checkRange a lo hi = some b ↔
      lo ≤ hi ∧ ∀ l, lo ≤ l → l ≤ hi → isExcessiveLd a l = b := by
  constructor
  · intro h
    unfold checkRange at h
    split at h
    · contradiction
    · rename_i valid
      refine ⟨by omega, ?_⟩
      intro l low high
      split at h
      · rename_i hh
        have hh' := (art65_high_reference_iff a hi).mp hh
        have eq := Option.some.inj h
        rw [← eq, art65_high_reference_iff]
        omega
      · split at h
        · contradiction
        · rename_i hl
          rw [art65_high_reference_iff] at hl
          have eq := Option.some.inj h
          rw [← eq, Bool.eq_false_iff]
          intro hBad
          have := (art65_high_reference_iff a l).mp hBad
          omega
  · rintro ⟨valid, h⟩
    have low := h lo (by omega) valid
    have high := h hi valid (by omega)
    cases b <;> simp [checkRange, Nat.not_lt_of_le valid, low, high]

theorem unknown_straddles (a lo hi : Nat) (valid : lo ≤ hi) :
    checkRange a lo hi = none ↔ 13 * lo < 10 * a ∧ 10 * a ≤ 13 * hi := by
  unfold checkRange
  rw [ite_eq_right (Nat.not_lt_of_le valid)]
  simp only [art65_high_reference_iff]
  split
  · simp; omega
  · split <;> simp <;> omega

/-- At every (even zero) loss the first whole fen above 130% changes
    the general reference test. It is not a mandatory award cap. -/
theorem one_fen (l : Nat) :
    isExcessiveLd (baselineCap130Fen l) l = false ∧
    isExcessiveLd (baselineCap130Fen l + 1) l = true := by
  rw [Bool.eq_false_iff, art65_high_reference_iff]
  unfold Ne
  rw [art65_high_reference_iff]
  unfold baselineCap130Fen
  omega

/-- Fixed part of the clause alone: 50 million yuan. The total contains
    additional components. The final claim (3 million) is not the clause. -/
def fixed189 : Nat := 5000000000
def claim189 : Nat := 300000000
def award189 : Nat := 260000000
def fees189 : Nat := 111166100

theorem substituted_fee_error :
    baselineCap130Fen fees189 = 144515930 ∧
    award189 - baselineCap130Fen fees189 = 115484070 ∧
    award189 < claim189 ∧ claim189 < fixed189 := by decide

/-- Two hypothetical completions of the missing loss, same visible fee and
    same contractual amount. They differ even by one fen of the loss. -/
def seen189 (p : Nat × Nat × Nat) := (p.1, p.2.1)
def ref189 (p : Nat × Nat × Nat) := isExcessiveLd p.2.1 p.2.2
theorem fee_and_clause_do_not_identify_threshold :
    ¬ ∃ f : Nat × Nat → Bool, ∀ p, f (seen189 p) = ref189 p :=
  observation_limit seen189 ref189 (fees189, 5200000000, 3999999999)
    (fees189, 5200000000, 4000000000) (by decide) (by decide)

/-- Diagnostic interval only. Not a finding on the amount of the actual loss. -/
theorem interval_controls :
    checkRange 5200000000 3999999999 4000000000 = none ∧
    checkRange 5200000000 0 3999999999 = some true ∧
    checkRange 5200000000 4000000000 4100000000 = some false ∧
    checkRange 5200000000 2 1 = none := by decide

/-- The extra claim check is an experiment on this claim, not part of the
    upstream function. Passing both screens is not a ruling of lawfulness. -/
def passes189 (agreed loss candidate : Nat) (x b : Bool) : Prop :=
  candidate ≤ claim189 ∧
  adjustedLdReferenceFen (reduction agreed loss x b (some candidate)) = some candidate

theorem screening189_exact (a l c : Nat) (x b : Bool) (ha : fixed189 ≤ a) :
    passes189 a l c x b ↔ c ≤ claim189 := by
  rw [passes189, upstream_direction_only]
  unfold fixed189 at ha
  unfold claim189
  omega

theorem nonunique189 (a l : Nat) (x b : Bool) (ha : fixed189 ≤ a) :
    passes189 a l award189 x b ∧ passes189 a l (award189 - 1) x b ∧
    award189 ≠ award189 - 1 ∧ ¬ passes189 a l (claim189 + 1) x b := by
  simp only [screening189_exact _ _ _ _ _ ha]
  decide

/- GC189. Separate breach from permission to consider actual benefit.
   No calculation of loss or award. -/
structure Stream189 where
  activeExclusive : Option Bool
  similarElsewhere : Option Bool
  consent : Option Bool
  reductionRequested : Option Bool
  lossHardToDetermine : Option Bool
  benefitEstablished : Option Bool

inductive Route189 where
  | missing | outside | breachOnly | benefitEvidenceNeeded | mayConsiderBenefit
  deriving DecidableEq, Repr

def route189 (r : Stream189) : Route189 :=
  match r.activeExclusive, r.similarElsewhere, r.consent with
  | some false, _, _ | _, some false, _ | _, _, some true => .outside
  | some true, some true, some false =>
    match r.reductionRequested, r.lossHardToDetermine with
    | some false, _ | _, some false => .breachOnly
    | some true, some true =>
      if r.benefitEstablished = some true then .mayConsiderBenefit else .benefitEvidenceNeeded
    | _, _ => .missing
  | _, _, _ => .missing

theorem benefit_scope (r : Stream189) :
    route189 r = .mayConsiderBenefit ↔
    r.activeExclusive = some true ∧ r.similarElsewhere = some true ∧
    r.consent = some false ∧ r.reductionRequested = some true ∧
    r.lossHardToDetermine = some true ∧ r.benefitEstablished = some true := by
  unfold route189
  split <;> simp_all
  all_goals split <;> simp_all

def sample189 : Stream189 := ⟨some true, some true, some false, some true, some true, some true⟩
theorem controls189 :
    route189 sample189 = .mayConsiderBenefit ∧
    route189 {sample189 with consent := some true} = .outside ∧
    route189 {sample189 with consent := none} = .missing ∧
    route189 {sample189 with lossHardToDetermine := some false} = .breachOnly ∧
    route189 {sample189 with benefitEstablished := none} = .benefitEvidenceNeeded := by decide

/-- Only the benefit-reference experiment. Loss is a hypothetical input. -/
def guarded189 (r : Stream189) (a l c : Nat) (x b : Bool) : Prop :=
  route189 r = .mayConsiderBenefit ∧ passes189 a l c x b

theorem consent_blocks189 (r : Stream189) (a l c : Nat) (x b : Bool) :
    ¬ guarded189 {r with consent := some true} a l c x b := by
  intro h
  have hc := (benefit_scope _).mp h.1
  cases hc.2.2.1

theorem linked_screen189 (a l c : Nat) (x b : Bool) (ha : fixed189 ≤ a) :
    guarded189 sample189 a l c x b ↔ c ≤ claim189 := by
  rw [guarded189, screening189_exact a l c x b ha]
  exact and_iff_right (by decide)

/-- 同一组可参考获益的假设条件，即使加入诉请上限也不能唯一还原判额。 -/
theorem guarded_nonunique189 (a l : Nat) (x b : Bool) (ha : fixed189 ≤ a) :
    guarded189 sample189 a l award189 x b ∧
    guarded189 sample189 a l (award189 - 1) x b ∧
    award189 ≠ award189 - 1 ∧ ¬ guarded189 sample189 a l (claim189 + 1) x b := by
  simp only [linked_screen189 _ _ _ _ _ ha]
  decide

end CnLaw.Examples.GuidingCases

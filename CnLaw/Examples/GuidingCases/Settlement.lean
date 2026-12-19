import CnLaw.Examples.GuidingCases.Observation
import CnLaw.Examples.GuidingCases.Adjustment

/-! 指导案例166号，区分违背诚信的认定与违约金数额核对。金额单位为分。
https://www.court.gov.cn/fabu/xiangqing/331171.html -/

namespace CnLaw.Examples.GuidingCases
open CnLaw.Semantics.LiquidatedDamagesAdjustment

/- GC166: valid debt settlement specifying release and penalty, other party
   obtained release as agreed, debtor did not perform in breach of good faith,
   reduction requested in the settlement penalty litigation.
   None means this precedent alone gives no disposition. -/
structure Settlement where
  scopedAgreement : Bool
  releaseObtained : Bool
  nonperformance : Bool
  badFaithFound : Bool
  reductionRequested : Bool
  deriving DecidableEq

def fits166 (s : Settlement) : Bool :=
  s.scopedAgreement && s.releaseObtained && s.nonperformance &&
    s.badFaithFound && s.reductionRequested

def unchanged166 (s : Settlement) (amount : Nat) : Option Nat :=
  if fits166 s then some amount else none
def gc166 : Settlement := ⟨true, true, true, true, true⟩

theorem scope166_exact (s : Settlement) (amount result : Nat) :
    unchanged166 s amount = some result ↔
    s.scopedAgreement ∧ s.releaseObtained ∧ s.nonperformance ∧
    s.badFaithFound ∧ s.reductionRequested ∧ amount = result := by
  simp [unchanged166, fits166, and_assoc]

theorem case166 : unchanged166 gc166 80000000 = some 80000000 ∧
    unchanged166 {gc166 with badFaithFound := false} 80000000 = none ∧
    unchanged166 {gc166 with releaseObtained := false} 80000000 = none := by decide

/-- Can't infer applicability from contract, release, breach and request alone. -/
def visible166 (s : Settlement) :=
  (s.scopedAgreement, s.releaseObtained, s.nonperformance, s.reductionRequested)
theorem no_automatic_bad_faith :
    ¬ ∃ f : (Bool × Bool × Bool × Bool) → Bool, ∀ s, f (visible166 s) = fits166 s :=
  observation_limit visible166 fits166 gc166 {gc166 with badFaithFound := false}
    (by decide) (by decide)

/- GC166. Confirmation of a matching stipulated amount, never an award. -/
structure Link166 where
  facts : Settlement
  validSettlement : Option Bool
  releaseByAgreedApplication : Option Bool
  breachTriggersClause : Option Bool
  clauseFen : Option Nat
  claimedFen : Option Nat

def confirmed166 (r : Link166) (proposed : Nat) : Option Nat :=
  if r.validSettlement = some true ∧ r.releaseByAgreedApplication = some true ∧
     r.breachTriggersClause = some true ∧ r.clauseFen = some proposed ∧
     r.claimedFen = some proposed then unchanged166 r.facts proposed else none

theorem amount_bound (r : Link166) (p v : Nat) (h : confirmed166 r p = some v) :
    r.clauseFen = some v ∧ r.claimedFen = some v ∧ fits166 r.facts = true := by
  unfold confirmed166 unchanged166 at h
  split at h
  · rename_i ok
    split at h
    · simp only [Option.some.injEq] at h
      subst v
      exact ⟨ok.2.2.2.1, ok.2.2.2.2, by assumption⟩
    · contradiction
  · contradiction

def linked166 : Link166 := ⟨gc166, some true, some true, some true, some 80000000, some 80000000⟩
theorem controls166 :
    confirmed166 linked166 80000000 = some 80000000 ∧
    confirmed166 linked166 80000001 = none ∧
    confirmed166 {linked166 with releaseByAgreedApplication := none} 80000000 = none ∧
    confirmed166 {linked166 with breachTriggersClause := some false} 80000000 = none ∧
    confirmed166 {linked166 with claimedFen := some 79999999} 80000000 = none := by decide

/-- 在原案金额上接入现行模型，区分通常方向和外部认定的金额。 -/
theorem linked_direction166 (loss : Nat) (excluded : Bool) :
    confirmed166 linked166 80000000 = some 80000000 ∧
    ordinarilyDenyReduction (reduction 80000000 loss excluded linked166.facts.badFaithFound none) = true ∧
    adjustedLdReferenceFen (reduction 80000000 loss excluded linked166.facts.badFaithFound none) = none :=
  ⟨controls166.1, rfl, rfl⟩

end CnLaw.Examples.GuidingCases

import CnLaw.Semantics.CivilCommercial.Contracts.PropertyOvercharge
import Observation
namespace Fee
open CnLaw.Semantics.PropertyOvercharge
def D (f : ChargeFacts) := f.kind = .rateIncrease
def witness : ChargeFacts := { unauthorizedIncrease with existingTermImplementation := .yes }
theorem domains (f : ChargeFacts) :
    ((rateCandidate .strict).applies f ↔ D f) ∧
    ((rateCandidate .existingTerm).applies f ↔ D f) ∧
    ¬((rateCandidate .strict).applies f ∧ ¬(rateCandidate .existingTerm).applies f) ∧
    ¬((rateCandidate .existingTerm).applies f ∧ ¬(rateCandidate .strict).applies f) :=
  ⟨Iff.rfl,Iff.rfl,fun h => h.2 h.1,fun h => h.2 h.1⟩
theorem common : (rateCandidate .strict).applies witness ∧
    (rateCandidate .existingTerm).applies witness := ⟨rfl,rfl⟩
theorem local_diff : illegalCharge .strict witness = .yes ∧
    illegalCharge .existingTerm witness = .no :=
  readings_diverge witness rfl rfl rfl rfl rfl

def quantify (s : Evidence) (amount : Option Nat) : Option Nat :=
  match s, amount with
  | .yes, some n => if 0 < n then some n else none
  | _, _ => none
def defenseGate (r : RemedyFacts) := both r.unpaidDemand r.illegalChargeDefenseRaised
def refundGate (r : RemedyFacts) := both r.collected r.refundRequested
def judge (s : Evidence) (r : RemedyFacts) :=
  let v := both s (refundGate r)
  (both s (defenseGate r),v,quantify v r.collectedIllegalFen)
def original (a : AdjustmentReading) (f : ChargeFacts) (r : RemedyFacts) :=
  (defenseSupport a f r, refundSupport a f r, refundFen a f r)
theorem links (a : AdjustmentReading) (f : ChargeFacts) (r : RemedyFacts) :
    judge (illegalCharge a f) r = original a f r := by
  simp only [judge,original,defenseGate,refundGate,defenseSupport,refundFen,refundSupport]
  cases illegalCharge a f <;> cases r.collected <;> cases r.refundRequested <;>
    cases r.collectedIllegalFen <;> rfl

def passes (a b gate : Evidence) :=
  a ≠ b ∧ (gate = .yes ∨ (gate = .unknown ∧ (a = .no ∨ b = .no)))
theorem pass_iff (a b g : Evidence) :
    both a g ≠ both b g ↔ passes a b g := by
  cases a <;> cases b <;> cases g <;> unfold passes <;> decide

def changed (v e req br : Evidence) :=
  (v = .no ∧ e = .yes ∧ req ≠ .no ∧ br ≠ .yes) ∨
  (v = .no ∧ e = .unknown ∧ req ≠ .no ∧ br ≠ .yes) ∨
  (v = .unknown ∧ e = .yes ∧ req = .yes ∧ br = .no)
theorem table (v e req br : Evidence) :
    negate (both (negate br) (both v req)) ≠
    negate (both (negate br) (both (either v e) req)) ↔ changed v e req br := by
  cases v <;> cases e <;> cases req <;> cases br <;> unfold changed <;> decide
theorem region (f : ChargeFacts) (h : D f) :
    illegalCharge .strict f ≠ illegalCharge .existingTerm f ↔
      changed f.collectiveDecision f.existingTermImplementation f.otherAdjustmentRequirements (breach f) := by
  unfold D at h
  simp only [illegalCharge,h,validAdjustment,adjustmentAuthority]
  exact table _ _ _ _
theorem defense (f : ChargeFacts) (r : RemedyFacts) :
    defenseSupport .strict f r ≠ defenseSupport .existingTerm f r ↔
      passes (illegalCharge .strict f) (illegalCharge .existingTerm f) (defenseGate r) :=
  pass_iff _ _ _
theorem refund (f : ChargeFacts) (r : RemedyFacts) :
    refundSupport .strict f r ≠ refundSupport .existingTerm f r ↔
      passes (illegalCharge .strict f) (illegalCharge .existingTerm f) (refundGate r) :=
  pass_iff _ _ _
theorem amount_gate (a b : Evidence) (m : Option Nat) :
    quantify a m ≠ quantify b m ↔
    ((a = .yes ∧ b ≠ .yes) ∨ (a ≠ .yes ∧ b = .yes)) ∧ ∃ n, m = some n ∧ 0 < n := by
  cases m with
  | none => cases a <;> cases b <;> simp [quantify]
  | some n => cases n <;> cases a <;> cases b <;> simp [quantify]
theorem amount (f : ChargeFacts) (r : RemedyFacts) :
    refundFen .strict f r ≠ refundFen .existingTerm f r ↔
    ((refundSupport .strict f r = .yes ∧ refundSupport .existingTerm f r ≠ .yes) ∨
     (refundSupport .strict f r ≠ .yes ∧ refundSupport .existingTerm f r = .yes)) ∧
     ∃ n, r.collectedIllegalFen = some n ∧ 0 < n := by
  have eq (a : AdjustmentReading) :
      refundFen a f r = quantify (refundSupport a f r) r.collectedIllegalFen := by
    unfold refundFen
    cases refundSupport a f r <;> cases r.collectedIllegalFen <;> rfl
  rw [eq,eq,amount_gate]

theorem unpaid (a : AdjustmentReading) (f : ChargeFacts) (r : RemedyFacts)
    (h : r.collected = .no) :
    refundSupport a f r = .no ∧ refundFen a f r = none := by
  have e := unpaid_only_no_refund a f r h
  exact ⟨e,by simp [refundFen,e]⟩
theorem no_demand (a : AdjustmentReading) (f : ChargeFacts) (r : RemedyFacts)
    (h : r.unpaidDemand = .no) : defenseSupport a f r = .no := by
  unfold defenseSupport
  rw [h]
  cases illegalCharge a f <;> rfl
theorem concrete :
    original .strict witness unpaidExample = (.yes,.no,none) ∧
    original .existingTerm witness unpaidExample = (.no,.no,none) ∧
    original .strict witness paidExample = (.no,.yes,some 100) ∧
    original .existingTerm witness paidExample = (.no,.no,none) := by
  simp only [← links,local_diff.1,local_diff.2]
  decide

def altDomain (f : ChargeFacts) := match f.kind with
  | .rateIncrease => True
  | _ => False
theorem alt_domain (f : ChargeFacts) : altDomain f ↔ (rateCandidate .strict).applies f := by
  change altDomain f ↔ f.kind = .rateIncrease
  cases h : f.kind <;> simp [altDomain,h]

def alt (f : ChargeFacts) :=
  either (breach f) (either (negate f.collectiveDecision) (negate f.otherAdjustmentRequirements))
theorem deMorgan (b v o : Evidence) :
    either b (either (negate v) (negate o)) = negate (both (negate b) (both v o)) := by
  cases b <;> cases v <;> cases o <;> rfl
theorem equivalent (f : ChargeFacts) (h : D f) : alt f = illegalCharge .strict f := by
  unfold D at h
  simp only [alt,illegalCharge,h,validAdjustment,adjustmentAuthority,deMorgan]
theorem preserve (f : ChargeFacts) (r : RemedyFacts) (h : D f) :
    judge (alt f) r = original .strict f r := by
  rw [equivalent f h,links]
theorem migrate (f : ChargeFacts) (r : RemedyFacts) (h : D f) (hc : r.collected = .no) :
    (judge (alt f) r).2.1 = .no := by
  rw [preserve f r h]
  exact unpaid_only_no_refund .strict f r hc
theorem migrate_fen (f : ChargeFacts) (r : RemedyFacts) (h : D f) (n : Nat)
    (hs : refundSupport .strict f r = .yes) (ha : r.collectedIllegalFen = some n) (hp : 0 < n) :
    (judge (alt f) r).2.2 = some n := by
  rw [preserve f r h]
  exact refund_exact_fen .strict f r n hs ha hp

-- Same disputed component and fixed unpaid remedy. Omit only the pricing-term evidence.
def keep (f : ChargeFacts) := { f with existingTermImplementation := .unknown }
theorem loss : ¬∃ g : ChargeFacts → Evidence,
    ∀ f, D f → g (keep f) = defenseSupport .existingTerm f unpaidExample := by
  apply Observation.noDecoder (D := D) (x:=unauthorizedIncrease) (y:=witness)
    (O:=keep) (F:=fun f => defenseSupport .existingTerm f unpaidExample) rfl rfl rfl
  change Evidence.yes ≠ Evidence.no
  decide

def bit : Evidence → Option Bool
  | .no => some false
  | .unknown => none
  | .yes => some true
def observe (a : AdjustmentReading) (f : ChargeFacts) :=
  if f.kind = .rateIncrease then some (bit (illegalCharge a f)) else none
def missing := { witness with collectiveDecision := Evidence.unknown }
def supported (m : Option Nat) := { paidExample with collectedIllegalFen := m }
theorem distinctions :
    observe .strict missing = some none ∧
    observe .existingTerm missing = some (some false) ∧
    observe .strict expandedCharge = none ∧
    (rateCandidate .strict).applies missing ∧
    (rateCandidate .existingTerm).applies missing ∧
    ¬ (rateCandidate .strict).holds missing ∧
    ¬ (rateCandidate .existingTerm).holds missing ∧
    ¬ (∃ x y, bit (illegalCharge .strict missing) = some x ∧
       bit (illegalCharge .existingTerm missing) = some y ∧ x ≠ y) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · change Evidence.unknown ≠ Evidence.yes; decide
  · change Evidence.no ≠ Evidence.yes; decide
  · change ¬ (∃ x y : Bool, none = some x ∧ some false = some y ∧ x ≠ y)
    simp
theorem boundaries :
    refundSupport .strict witness (supported none) = .yes ∧
    refundFen .strict witness (supported none) = none ∧
    refundSupport .strict witness (supported (some 0)) = .yes ∧
    refundFen .strict witness (supported (some 0)) = none ∧
    refundFen .strict witness (supported (some 1)) = some 1 ∧
    refundSupport .strict missing paidExample = .unknown ∧
    refundFen .strict missing paidExample = none ∧
    refundSupport .existingTerm missing paidExample = .no ∧
    refundFen .existingTerm missing paidExample = none := by decide
end Fee

import Fixed
import CnLaw.Semantics.Administrative.FirearmsControl.EntryExit
import CnLaw.Semantics.Administrative.MentalHealth.DiagnosisAndAdmission
import CnLaw.Semantics.Social.Science.BenefitRecovery
import CnLaw.Semantics.CivilCommercial.CollectiveEconomy.MemberAssembly

/- Shinyeiceblue, discussion #2534 comment 20479719 and PRs #2560, #2576, #2578.
   Synthetic witnesses, unverified readings. No legal ranking is inferred. -/
namespace Replay
open CnLaw CnLaw.Interpretation
variable {X : Type} {n m : Nat}

def Exact (c : Fin n → Candidate X) (D : X → Prop) (xs : Fin m → X) :=
  (∀ i j, i ≠ j → ∃ k, D (xs k) ∧ (c i).applies (xs k) ∧ (c j).applies (xs k) ∧
    ¬ ((c i).holds (xs k) ↔ (c j).holds (xs k))) ∧
  (∀ (T : Type) (r : Fin n → T → Bool) (w : List T), Fixed.Separates r w → m ≤ w.length)

theorem getNext {α : Type} (x : α) (xs : List α) (i : Fin xs.length) :
    (x :: xs).get i.succ = xs.get i := rfl

theorem certify (c : Fin n → Candidate X) (D : X → Prop) (xs : Fin m → X)
    (b : Fin n → Fin m → Bool)
    (ok : ∀ i j, D (xs j) ∧ (c i).applies (xs j) ∧ ((c i).holds (xs j) ↔ b i j = true))
    (diff : ∀ i j, i ≠ j → ∃ k, b i k ≠ b j k)
    (cost : 2^(m-1) < n) : Exact c D xs := by
  constructor
  · intro i j h
    obtain ⟨k,d⟩ := diff i j h
    refine ⟨k,(ok i k).1,(ok i k).2.1,(ok j k).2.1,?_⟩
    rw [(ok i k).2.2,(ok j k).2.2]
    cases a : b i k <;> cases z : b j k <;> simp [a,z] at d ⊢
  · intro T r w h
    have H := Fixed.capacity h
    by_cases e : m ≤ w.length
    · exact e
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w.length ≤ m-1)
      omega

theorem pairs {c : Fin n → Candidate X} {D : X → Prop} {xs : Fin m → X}
    (h : Exact c D xs) (i j : Fin n) (d : i ≠ j) :
    DisagreeOn (fun x => D x ∧ (c i).applies x ∧ (c j).applies x ∧ ∃ k, xs k = x)
      (c i).holds (c j).holds := by
  obtain ⟨k,a,b,g,ne⟩ := h.1 i j d
  refine ⟨xs k,⟨a,b,g,k,rfl⟩,?_⟩
  by_cases u : (c i).holds (xs k)
  · exact Or.inl ⟨u,fun v => ne ⟨fun _ => v,fun _ => u⟩⟩
  · exact Or.inr ⟨Classical.byContradiction fun v =>
      ne ⟨fun z => False.elim (u z),fun z => False.elim (v z)⟩,u⟩

namespace Health
open CnLaw.Semantics.MentalHealth.Diagnosis

def fact (yes : Bool) : AdmissionCase :=
  ⟨⟨.negated, .negated, .negated, .established, .established, .established⟩,
   ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated⟩,
   .established, .negated, .negated, .negated, if yes then .established else .negated⟩
def base := fact false
def supported := fact true
def rows : Fin 3 → Candidate AdmissionCase := [transferCandidate, onSiteCandidate, consultationCandidate].get
def tests : Fin 2 → AdmissionCase := [base, supported].get
def bits (i : Fin 3) (j : Fin 2) : Bool :=
  ([[false,false].get, [true,true].get, [false,true].get] : List (Fin 2 → Bool)).get i j

theorem checked : ∀ i j, conflictDomain (tests j) ∧ (rows i).applies (tests j) ∧
    ((rows i).holds (tests j) ↔ bits i j = true) := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  simp only [rows, tests, List.get_cons_zero, getNext, transferCandidate, onSiteCandidate, consultationCandidate, conflictDomain]
  repeat' apply And.intro
  all_goals decide

theorem minimum : Exact rows conflictDomain tests :=
  certify rows conflictDomain tests bits checked (by decide) (by decide)

theorem determined : ∀ j, (let x := tests j
    [localDutyTransfer x,localDutyOnSite x,localDutyConsult x]) =
    (List.finRange 3).map (fun i => if bits i j then .established else .negated) := by
  decide
end Health

namespace Science
open CnLaw.Semantics.ScienceBenefitRecovery

def rows : Fin 3 → Candidate RecoveryCase := [transferredOnlyCandidate, includeTaxCandidate, includeAllNonMonetaryCandidate].get
def tests : Fin 2 → RecoveryCase := [taxOnlyCase, qualificationOnlyCase].get
def bits (i : Fin 3) (j : Fin 2) : Bool :=
  ([[false,false].get, [true,false].get, [true,true].get] : List (Fin 2 → Bool)).get i j

theorem checked : ∀ i j, (fun _ => True) (tests j) ∧ (rows i).applies (tests j) ∧
    ((rows i).holds (tests j) ↔ bits i j = true) := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  simp only [rows, tests, List.get_cons_zero, getNext, transferredOnlyCandidate, includeTaxCandidate, includeAllNonMonetaryCandidate]
  repeat' apply And.intro
  all_goals decide

theorem minimum : Exact rows (fun _ => True) tests :=
  certify rows (fun _ => True) tests bits checked (by decide) (by decide)
end Science

namespace Firearms
open CnLaw.Semantics.FirearmsControl

-- Reproduce the private fixtures of #2576.
def allPaths : Art34Case :=
  ⟨.established,.established,.established,.established,.established,.established,
   .established,.established,.established⟩
def special : Art34Case :=
  { allPaths with consignmentOrTransfer := .negated, separateExitPermit := .negated }
def transfer : Art34Case :=
  { allPaths with mfaSpecialArrangement := .negated, separateExitPermit := .negated }
def feasible (c : Art34Case) : Prop :=
  c.missionPersonnel = .established ∧ c.admittedUnderParagraph1 = .established ∧
  c.intendsExport = .established ∧ c.removalNeededForExport = .established ∧
  c.removedFromMission = .established ∧ c.mfaExportNotified = .established
def rows : Fin 5 → Candidate Art34Case := [art34LiteralCandidate, art34DailyCarryCandidate, art34MfaArrangementCandidate, art34ConsignmentCandidate, art34ExitPermitCandidate].get
def tests : Fin 3 → Art34Case := [allPaths, special, transfer].get
def bits (i : Fin 5) (j : Fin 3) : Bool :=
  ([[false,false,false].get, [true,true,true].get, [true,true,false].get, [true,false,true].get, [true,false,false].get] : List (Fin 3 → Bool)).get i j

theorem checked : ∀ i j, feasible (tests j) ∧ (rows i).applies (tests j) ∧
    ((rows i).holds (tests j) ↔ bits i j = true) := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  simp only [rows, tests, List.get_cons_zero, getNext, art34LiteralCandidate, art34DailyCarryCandidate, art34MfaArrangementCandidate, art34ConsignmentCandidate, art34ExitPermitCandidate, feasible]
  repeat' apply And.intro
  all_goals decide

theorem minimum : Exact rows feasible tests :=
  certify rows feasible tests bits checked (by decide) (by decide)
theorem determined : ∀ j, (let x := tests j
    [x.missionPersonnel, x.admittedUnderParagraph1, x.intendsExport, x.mfaExportNotified,
     x.removedFromMission, x.removalNeededForExport, x.mfaSpecialArrangement,
     x.consignmentOrTransfer, x.separateExitPermit, (art34Rule.expected x).literalCompliant,
     (art34Rule.expected x).exportPathCompleted]).all (· != .undetermined) = true := by
  decide
end Firearms

namespace Assembly
open CnLaw.Semantics.CivilCommercial.CollectiveEconomy

def rows : Fin 6 → Candidate RecallCase := [literalCandidate, charterCandidate, supervisoryCandidate, orderedCandidate, selfCandidate, representativeCandidate].get
/- Shinyeiceblue, #2578 (ad609c1e), discussion #2534 comment 20479719.
   The three synthetic inputs are reproduced from the original record updates.
   The common domain checks all six upstream predicates on the same case. -/
def commonDomain (c : RecallCase) : Prop :=
  literalCandidate.applies c ∧ charterCandidate.applies c ∧
  supervisoryCandidate.applies c ∧ orderedCandidate.applies c ∧
  selfCandidate.applies c ∧ representativeCandidate.applies c

private def exampleA : RecallCase :=
  { charterWitness with
    councilConvenes := .established
    charterConvenes := .negated
    membersSelfConvene := .established
    selfConvocationQualified := .established
    representativeAssembly := .established
    charterConfersRecall := .established
    representativesConvene := .established
    representativeCount := 60
    representativeYes := 40 }

private def exampleB : RecallCase :=
  { charterWitness with
    orderedConvenes := .established
    representativeAssembly := .established
    charterConfersRecall := .established
    representativesConvene := .established
    representativeCount := 60
    representativeYes := 40 }

private def exampleC : RecallCase :=
  { charterWitness with
    charterConvenes := .negated
    supervisoryConvenes := .established
    orderedConvenes := .established
    membersSelfConvene := .established
    selfConvocationQualified := .established }

def tests : Fin 3 → RecallCase := [exampleA, exampleB, exampleC].get
def bits (i : Fin 6) (j : Fin 3) : Bool :=
  ([[true,false,false].get, [false,true,false].get, [false,false,true].get, [false,true,true].get, [true,false,true].get, [true,true,false].get] : List (Fin 3 → Bool)).get i j

theorem checked : ∀ i j, commonDomain (tests j) ∧ (rows i).applies (tests j) ∧
    ((rows i).holds (tests j) ↔ bits i j = true) := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  simp only [rows, tests, List.get_cons_zero, getNext, literalCandidate, charterCandidate, supervisoryCandidate, orderedCandidate, selfCandidate, representativeCandidate, commonDomain]
  repeat' apply And.intro
  all_goals decide

theorem minimum : Exact rows commonDomain tests :=
  certify rows commonDomain tests bits checked (by decide) (by decide)

theorem determined : ∀ j, (let x := tests j
    [literalRecall x,alternativeRecall x x.charterConvenes .established,alternativeRecall x x.supervisoryConvenes .established,alternativeRecall x x.orderedConvenes .established,alternativeRecall x x.membersSelfConvene x.selfConvocationQualified,representativeRecall x]) =
    (List.finRange 6).map (fun i => if bits i j then .established else .negated) := by
  decide
end Assembly
end Replay

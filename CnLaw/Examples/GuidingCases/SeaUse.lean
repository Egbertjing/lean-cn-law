import CnLaw.Examples.GuidingCases.Observation

/-! 指导案例178号，先区分行为类别和责任，再检验海域使用管理法第42条的通常倍数。金额单位为分。
https://www.court.gov.cn/fabu/xiangqing/334741.html -/

namespace CnLaw.Examples.GuidingCases

/- GC178. The statutory numerical range is for an established act of illegal
   enclosure/reclamation here. Hold other special regimes outside the test.
   No multiplier or monetary choice is predicted by the model. -/
def band (base fine : Nat) : Prop := 10 * base ≤ fine ∧ fine ≤ 20 * base
instance (base fine : Nat) : Decidable (band base fine) := by unfold band; infer_instance

def fine178 : Nat := 256770000
def base178 : Nat := 17118000

theorem recover_base178 (base : Nat) :
    15 * base = fine178 ↔ base = base178 := by unfold fine178 base178; omega

theorem case178 :
    band base178 fine178 ∧ 10 * base178 = 171180000 ∧
    20 * base178 = 342360000 ∧ 15 * base178 = fine178 ∧
    band base178 (fine178 - 1) ∧ band base178 (fine178 + 1) := by decide

theorem reclamation_boundaries (base : Nat) (positive : 0 < base) :
    ¬ band base (10 * base - 1) ∧ band base (10 * base) ∧
    band base (20 * base) ∧ ¬ band base (20 * base + 1) := by
  unfold band
  omega

/-- One complete enumeration by index, no claim that all amounts are legally
    selectable. Zero base is a degenerate arithmetic case. -/
theorem band_index (base fine : Nat) :
    band base fine ↔ ∃ k : Nat, k ≤ 10 * base ∧ fine = 10 * base + k := by
  unfold band
  constructor
  · intro h
    exact ⟨fine - 10 * base, by omega, by omega⟩
  · rintro ⟨k, hk, h⟩
    omega

theorem band_nonunique_iff (base : Nat) :
    (∃ x y, band base x ∧ band base y ∧ x ≠ y) ↔ 0 < base := by
  unfold band
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    omega
  · intro pos
    exact ⟨10 * base, 20 * base, by omega, by omega, by omega⟩

/-- If only lower/upper bounds on a positive assessment base are available,
    the range test robustly succeeds precisely on this intersection. -/
theorem robust_band (lo hi fine : Nat) (valid : lo ≤ hi) :
    (∀ b, lo ≤ b → b ≤ hi → band b fine) ↔
    10 * hi ≤ fine ∧ fine ≤ 20 * lo := by
  unfold band
  constructor
  · intro h
    exact ⟨(h hi valid (by omega)).1, (h lo (by omega) valid).2⟩
  · intro h b l r
    omega

theorem common_amount_exists (lo hi : Nat) (valid : lo ≤ hi) :
    (∃ fine, ∀ b, lo ≤ b → b ≤ hi → band b fine) ↔ hi ≤ 2 * lo := by
  constructor
  · rintro ⟨fine, h⟩
    have inter := (robust_band lo hi fine valid).mp h
    omega
  · intro h
    exact ⟨10 * hi, (robust_band lo hi _ valid).mpr (by omega)⟩

theorem inverse178 (base : Nat) :
    band base fine178 ↔ 12838500 ≤ base ∧ base ≤ 25677000 := by
  unfold band fine178
  omega

/-- Independent acts as found by the court. No inference of joint liability
    from failure of this test. Earlier activity is not a mitigation ground.
    This checks a recorded response to required mitigation, not its adequacy. -/
structure Record178 where
  base : Nat
  fine : Nat
  earlierActivity : Bool
  noJointIntent : Bool
  separateActs : Bool
  distinctHarm : Bool
  ownReliefGround : Option Bool
  reliefAddressed : Option Bool
  deriving DecidableEq

def gc178 : Record178 :=
  ⟨base178, fine178, true, true, true, true, some false, none⟩

/- All fields represent established facts unless explicitly unknown.
   No inference from mere lack of evidence. Money is in fen. -/
inductive Permit where
  | absent | fraudulent | authorized | unknown
  deriving DecidableEq, Repr
inductive Activity where
  | ordinaryIllegalOccupation | enclosureOrReclamation | other | unknown
  deriving DecidableEq, Repr
inductive Check where
  | missing | outsideScope | reliefOmitted | separateReview | inRange | outOfRange
  deriving DecidableEq, Repr

def range42 (a : Activity) (base fine : Nat) : Check :=
  match a with
  | .unknown => .missing
  | .other => .outsideScope
  | .ordinaryIllegalOccupation =>
    if 5 * base ≤ fine ∧ fine ≤ 15 * base then .inRange else .outOfRange
  | .enclosureOrReclamation => if band base fine then .inRange else .outOfRange

/-- Only use the prior-actor reasoning from GC178 for enclosure/reclamation.
    Ordinary occupation needs its own independent attribution. -/
def check178 (p : Permit) (a : Activity) (attributed liable : Option Bool)
    (r : Record178) : Check :=
  match p, a with
  | .authorized, _ | _, .other => .outsideScope
  | .unknown, _ | _, .unknown => .missing
  | _, _ =>
    match attributed, liable, r.ownReliefGround with
    | some false, _, _ | _, some false, _ => .outsideScope
    | some true, some true, some true =>
      match r.reliefAddressed with
      | none => .missing
      | some false => .reliefOmitted
      | some true => .separateReview
    | some true, some true, some false =>
      if r.base = 0 then .missing
      else if r.earlierActivity && (a == .ordinaryIllegalOccupation ||
              !(r.noJointIntent && r.separateActs && r.distinctHarm))
        then .separateReview
        else range42 a r.base r.fine
    | _, _, _ => .missing

/-- 对照输入，固定未经批准、主体归责及其他可罚前提均已核实。 -/
def screened (a : Activity) (r : Record178) :=
  check178 .absent a (some true) (some true) r

theorem kinds_differ (r : Record178) (pos : 0 < r.base)
    (single : r.earlierActivity = false) (normal : r.ownReliefGround = some false)
    (lo : 15 * r.base < r.fine) (hi : r.fine ≤ 20 * r.base) :
    screened .ordinaryIllegalOccupation r = .outOfRange ∧
    screened .enclosureOrReclamation r = .inRange := by
  simp [screened, check178, single, normal, Nat.ne_of_gt pos, range42, band, hi,
    Nat.not_le_of_lt lo, show 10 * r.base ≤ r.fine by omega]

theorem exact_ordinary (b f : Nat) :
    range42 .ordinaryIllegalOccupation b f = .inRange ↔ 5 * b ≤ f ∧ f ≤ 15 * b := by
  simp [range42]

theorem exact_special (b f : Nat) :
    range42 .enclosureOrReclamation b f = .inRange ↔ band b f := by
  simp [range42]

theorem unknown_kind (r : Record178) :
    screened .unknown r = .missing := by rfl

def single16 := {gc178 with earlierActivity := false, fine := 16 * base178}
theorem controls178 :
    band single16.base single16.fine ∧
    screened .ordinaryIllegalOccupation single16 = .outOfRange ∧
    screened .enclosureOrReclamation single16 = .inRange ∧
    screened .enclosureOrReclamation gc178 = .inRange ∧
    check178 .fraudulent .enclosureOrReclamation (some true) (some true) gc178 = .inRange ∧
    check178 .authorized .enclosureOrReclamation (some true) (some true) gc178 = .outsideScope ∧
    check178 .absent .enclosureOrReclamation (some true) none gc178 = .missing ∧
    screened .enclosureOrReclamation {gc178 with base := 0, fine := 0} = .missing ∧
    screened .enclosureOrReclamation {gc178 with separateActs := false} = .separateReview ∧
    screened .enclosureOrReclamation {gc178 with ownReliefGround := some true} = .missing ∧
    screened .enclosureOrReclamation {gc178 with ownReliefGround := some true, reliefAddressed := some false} = .reliefOmitted ∧
    screened .enclosureOrReclamation {gc178 with ownReliefGround := some true, reliefAddressed := some true} = .separateReview ∧
    screened .ordinaryIllegalOccupation {single16 with fine := 5 * base178} = .inRange ∧
    screened .ordinaryIllegalOccupation {single16 with fine := 5 * base178 - 1} = .outOfRange ∧
    screened .ordinaryIllegalOccupation {single16 with fine := 15 * base178} = .inRange ∧
    screened .ordinaryIllegalOccupation {single16 with fine := 15 * base178 + 1} = .outOfRange := by decide

/-- 在围填海分支，先行者的存在不会改变已认定相互独立的后行者的筛查结果。 -/
theorem independent_prior_actor (r : Record178)
    (hi : r.noJointIntent) (ha : r.separateActs) (hd : r.distinctHarm) :
    screened .enclosureOrReclamation {r with earlierActivity := true} =
    screened .enclosureOrReclamation {r with earlierActivity := false} := by
  simp [screened, check178, hi, ha, hd]

theorem passes178_iff (r : Record178) :
    screened .enclosureOrReclamation r = .inRange ↔
    r.ownReliefGround = some false ∧ r.base ≠ 0 ∧
    (r.earlierActivity = false ∨ (r.noJointIntent ∧ r.separateActs ∧ r.distinctHarm)) ∧
    band r.base r.fine := by
  cases h : r.ownReliefGround with
  | none => simp [screened, check178, h]
  | some present =>
    cases present with
    | true => rcases k : r.reliefAddressed with _ | (_ | _) <;> simp [screened, check178, h, k]
    | false =>
      by_cases z : r.base = 0
      · simp [screened, check178, h, z]
      cases prior : r.earlierActivity <;>
        simp [screened, check178, h, z, prior, range42, and_assoc]
      split <;> simp_all [and_assoc]
      intro hi ha hd
      simp_all

theorem amount_only_impossible :
    ¬ ∃ f : Nat × Nat → Check, ∀ r : Record178,
      f (r.base, r.fine) = screened .enclosureOrReclamation r :=
  observation_limit (fun r : Record178 => (r.base, r.fine))
    (screened .enclosureOrReclamation) gc178
    {gc178 with ownReliefGround := some true, reliefAddressed := some false}
    (by decide) (by decide)

end CnLaw.Examples.GuidingCases

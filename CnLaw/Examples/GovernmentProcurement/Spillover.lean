-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Semantics.Economic.GovernmentProcurement.Pipeline

/-!
A high quote that never attains the best score can change which existing
quote must be reviewed. All figures are synthetic and in a common unit.
These are fixed alternative records, never a mid-tender policy change.
-/
namespace RuleGauge
namespace Audit
namespace Spillover

def rule : Standards := { budget := 1000, limit := 0 }
def conf : Config := ⟨true,50,10,1⟩

def offered (id brand price score : Nat) : Submission :=
  { bid := ⟨id,brand,price,score,false⟩ }

def lowest (v : Nat) : Submission := { offered 1 1 450 0 with review := v }
def cheap := offered 2 2 900 34
def quality := offered 3 2 1000 37
def initial (v : Nat) := [lowest v,cheap,quality,offered 4 3 990 10,
                           offered 5 4 980 10,offered 6 5 985 10]
def extra (z : Nat) := offered 7 4 z 0
def original : File := ⟨conf,rule,initial 0,[]⟩
def expanded (z v : Nat) : File := ⟨conf,rule,initial v ++ [extra z],[]⟩

theorem originalFacts : original.summary = ⟨6,5305,900⟩ ∧
    (flags rule original.summary (lowest 0)).code = 0 ∧
    (assess original).stage = .ranked ∧ (assess original).base = 45000 ∧
    (assess original).selected = [1,3,4,5,6] := by decide +kernel

/-- For any new quote, the arithmetic mean test on bid #1 is an exact cut.
This does not imply that the other tests, or admission, are unchanged. -/
theorem mean_cut (z : Nat) :
    (flags rule (facts rule (z::original.prices)) (lowest 0)).mean = true ↔ 995 < z := by
  rw [mean_entry_iff]
  have n : original.prices.length = 6 := by decide
  have s : original.prices.sum = 5305 := by decide
  rw [n,s]
  change 100 * 450 * 6 + 100 * 450 < 50 * z + 50 * 5305 ↔ _
  omega

/-- Extension to the actual appended input, conditional on the bid being
under the budget. The decision on the explanation comes after this test. -/
theorem file_cut (z v : Nat) (withinLimit : z ≤ 1000) :
    (flags rule (expanded z v).summary (lowest v)).mean = true ↔ 995 < z := by
  have prices : (expanded z v).prices = [450,900,1000,990,980,985,z] := by
    simp [expanded, File.prices, File.reference, File.qualifiedPool, initial, extra,
          lowest,cheap,quality,offered,rule,Standards.ceiling,withinLimit]
  change (flags rule (facts rule (expanded z v).prices) (lowest v)).mean = true ↔ _
  rw [prices]
  simp [facts,flags,lowest,offered,rule]
  omega

theorem equality_is_safe :
    (expanded 995 0).summary = ⟨7,6300,900⟩ ∧
    (flags rule (expanded 995 0).summary (lowest 0)).code = 0 ∧
    (assess (expanded 995 0)).stage = .ranked ∧
    (assess (expanded 995 0)).selected = [1,3,4,5,6] := by decide +kernel

theorem one_unit_stops :
    (expanded 996 0).summary = ⟨7,6301,900⟩ ∧
    (assess (expanded 996 0)).flags = [(1,1),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0)] ∧
    (assess (expanded 996 0)).pending = [1] ∧
    (assess (expanded 996 0)).stage = .review ∧
    (assess (expanded 996 0)).base = 0 ∧ (assess (expanded 996 0)).ranks = [] := by
  decide +kernel

theorem reason_accepted :
    (assess (expanded 996 1)).stage = .ranked ∧
    (assess (expanded 996 1)).base = 45000 ∧
    (assess (expanded 996 1)).selected = [1,3,4,5,6] ∧
    (assess (expanded 996 1)).ranks.map Rank.byOriginal = [2,1,5,3,4] := by
  decide +kernel

theorem reason_failed :
    (assess (expanded 996 2)).stage = .ranked ∧
    (assess (expanded 996 2)).rejected = [1] ∧
    (assess (expanded 996 2)).base = 90000 ∧
    (assess (expanded 996 2)).selected = [2,4,5,6] ∧
    (assess (expanded 996 2)).ranks.map Rank.byOriginal = [1,4,2,3] := by
  decide +kernel

/-- Conditions on the newcomer alone do not lift fixed-pool stability
through the preceding review step. The original lowest bid must fail review. -/
theorem costly_nonrepresentative :
    (extra 996).bid.price > (extra 995).bid.price ∧
    (extra 996).bid.brand ≠ cheap.bid.brand ∧
    adjusted conf.discount (extra 996).bid > (assess original).base ∧
    7 ∉ (assess (expanded 996 1)).selected ∧ 7 ∉ (assess (expanded 996 2)).selected ∧
    3 ∈ (assess (expanded 996 1)).selected ∧ 3 ∉ (assess (expanded 996 2)).selected ∧
    2 ∉ (assess (expanded 996 1)).selected ∧ 2 ∈ (assess (expanded 996 2)).selected := by
  decide +kernel

/-- A low-price exclusion does not start a second round of screening.
A counterfactual re-sampling would newly flag the quote of 46. -/
def noCascade : File :=
  ⟨conf,{budget:=100,limit:=0},[{offered 1 1 20 0 with review:=2},
    offered 2 2 46 10,offered 3 3 94 20,offered 4 4 99 30],[]⟩

theorem resampling_differs :
    (assess noCascade).flags = [(1,7),(2,0),(3,0),(4,0)] ∧
    (assess noCascade).valid = [2,3,4] ∧ (assess noCascade).stage = .ranked ∧
    (flags noCascade.rules (facts noCascade.rules (noCascade.admitted.map Bid.price))
      (offered 2 2 46 10)).code = 2 := by decide +kernel

theorem duplicate_sensitivity :
    let r : Standards := {budget:=100,limit:=0}
    let s := {r with distinct := true}
    let ps := [46,46,99,100]
    let b := offered 1 1 46 0
    (flags r (facts r ps) b).code = 0 ∧ (flags s (facts s ps) b).code = 2 := by
  decide +kernel

end Spillover
end Audit
end RuleGauge

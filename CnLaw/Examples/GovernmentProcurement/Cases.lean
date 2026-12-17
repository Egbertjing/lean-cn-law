-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Semantics.Economic.GovernmentProcurement.Evaluation

/-!
Controlled counterexamples, not findings about a real tender. All submitted
bids are presumed admissible. Each discount specifies a different ex-ante
document. An id labels a bidder, not the position of its bid in the list.
-/
namespace RuleGauge.Cases

def ax : Bid := ⟨1,1,100,35,false⟩
def bx : Bid := ⟨2,1,125,44,false⟩
def cy : Bid := ⟨3,2,110,20,false⟩
def dz : Bid := ⟨4,3,120,20,false⟩
def entrant : Bid := ⟨5,4,88,20,false⟩
def screened : Bid := ⟨5,2,88,0,false⟩
def pool := [ax,bx,cy,dz]
def policy := [ax,{bx with brand := 2},⟨3,3,110,22,true⟩]
def rules (d : Nat) : Config := ⟨true,50,d,1⟩
def accepted (c : Config) (xs : List Bid) : Bool :=
  match check c xs with
  | .ok _ => true
  | .error _ => false

theorem policy_base (d : Nat) (lo : 10 ≤ d) (hi : d ≤ 20) :
    base d policy = 110 * (100 - d) := by
  simp [policy, ax, bx, base, best, adjusted]
  omega

/-- At the precision of an integer percentage the break lies between 18 and 19.
The prices in this theorem use the same exact grid as the executable. -/
theorem policy_crossing (d : Nat) (lo : 10 ≤ d) (hi : d ≤ 20) :
    (NoWorse 50 d (base d policy) ax {bx with brand := 2} ↔ 11*d ≤ 200) ∧
    (NoWorse 50 d (base d policy) {bx with brand := 2} ax ↔ 200 ≤ 11*d) := by
  rw [policy_base d lo hi]
  simp [NoWorse,numerator,adjusted,ax,bx]
  omega

def firstIds (d : Nat) (xs : List Bid) := (xs.filter (top 50 d xs)).map Bid.id

theorem policy_switch :
    accepted (rules 10) policy = true ∧ accepted (rules 20) policy = true ∧
    firstIds 10 policy = [1] ∧ firstIds 20 policy = [2] ∧
    (row (rules 10) policy policy[2]!).num = 72 * (row (rules 10) policy policy[2]!).den ∧
    (row (rules 20) policy policy[2]!).num = 72 * (row (rules 20) policy policy[2]!).den := by
  decide +kernel

def flips (z : Bid) : Prop :=
  accepted (rules 10) pool = true ∧ accepted (rules 10) (z::pool) = true ∧
  z.brand ≠ ax.brand ∧ ax.brand = bx.brand ∧ ax ∈ pool ∧ bx ∈ pool ∧
  qualified 50 10 true pool ax = true ∧ qualified 50 10 true pool bx = false ∧
  qualified 50 10 true (z::pool) ax = false ∧ qualified 50 10 true (z::pool) bx = true ∧
  firstIds 10 pool = [1] ∧ firstIds 10 (z::pool) = [2] ∧ top 50 10 (z::pool) z = false

theorem outsider_switch : flips entrant := by
  unfold flips
  decide +kernel

/-- The stronger example: the new entrant fails to lead even its own brand. -/
theorem nonleader_switch : flips screened ∧ qualified 50 10 true (screened::pool) screened = false := by
  unfold flips
  decide +kernel

theorem not_foreign_invariant :
    ¬ (∀ (xs : List Bid) (x z : Bid), x ∈ xs → x.brand ≠ z.brand →
      accepted (rules 10) xs = true → accepted (rules 10) (z :: xs) = true →
      qualified 50 10 true (z :: xs) x = qualified 50 10 true xs x) := by
  intro h
  have eq := h pool ax entrant (by decide) (by decide) (by decide) (by decide)
  exact (by decide +kernel : qualified 50 10 true (entrant :: pool) ax ≠
    qualified 50 10 true pool ax) eq

def tiePool : List Bid := [ax, {bx with quality := 45},cy,dz]
theorem local_tie : accepted (rules 10) tiePool = true ∧
    rankRows (rules 10) tiePool = none := by decide +kernel

/-- The comparison in foreign_safe must use the adjusted price. -/
def preferredEntry : Bid := ⟨5,4,110,20,true⟩

theorem original_price_insufficient :
    let xs := preferredEntry :: pool
    accepted (rules 20) pool = true ∧ accepted (rules 20) xs = true ∧
    preferredEntry.brand ≠ ax.brand ∧
    base 20 pool ≤ 100 * preferredEntry.price ∧
    adjusted 20 preferredEntry < base 20 pool ∧
    qualified 50 20 true pool ax = true ∧ qualified 50 20 true xs ax = false ∧
    qualified 50 20 true xs bx = true ∧
    firstIds 20 pool = [1] ∧ firstIds 20 xs = [2] ∧ top 50 20 xs preferredEntry = false := by
  decide +kernel

end RuleGauge.Cases

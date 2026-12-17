-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Scoring

/-!
Increasing a single common deduction at fixed bids. "sme" is the externally
verified right to this deduction, not a conclusion based on company size.
-/
namespace RuleGauge

theorem adjusted_antitone {d e : Nat} (h : d ≤ e) (x : Bid) :
    adjusted e x ≤ adjusted d x := by
  unfold adjusted
  apply Nat.mul_le_mul_left
  split <;> omega

theorem base_antitone {d e : Nat} (h : d ≤ e) (xs : List Bid) :
    base e xs ≤ base d xs := by
  by_cases he : xs = []
  · simp [he, base]
  obtain ⟨x,hx,eq⟩ := base_attained d he
  rw [← eq]
  exact Nat.le_trans (base_le e hx) (adjusted_antitone h x)

/-- The new minimum can fall at most in proportion to the SME multiplier. -/
theorem scaled_base {d e : Nat} (h : d ≤ e) (xs : List Bid) :
    base d xs * (100-e) ≤ base e xs * (100-d) := by
  by_cases hn : xs = []
  · simp [hn, base]
  obtain ⟨x,hx,eq⟩ := base_attained e hn
  rw [← eq]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (base_le d hx)) ?_
  cases hs : x.sme with
  | false =>
    simp only [adjusted,hs,Bool.false_eq_true,ite_false]
    exact Nat.mul_le_mul_left _ (by omega)
  | true =>
    simp only [adjusted,hs,ite_true]
    exact Nat.le_of_eq (Nat.mul_right_comm ..)

/-- Compare fractions by cross products. The preferred bidder's own score
cannot fall. Membership is not needed for this inequality. -/
theorem favored_score {d e : Nat} (h : d ≤ e) (w : Nat) (xs : List Bid)
    (x : Bid) (hx : x.sme = true) :
    numerator w d (base d xs) x * adjusted e x ≤
      numerator w e (base e xs) x * adjusted d x := by
  unfold numerator
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_right_comm x.quality]
  apply Nat.add_le_add_left
  simp only [adjusted,hx,ite_true]
  calc
    _ = w * (x.price * (base d xs * (100-e))) := by ac_rfl
    _ ≤ w * (x.price * (base e xs * (100-d))) :=
      Nat.mul_le_mul_left w (Nat.mul_le_mul_left x.price (scaled_base h xs))
    _ = _ := by ac_rfl

/-- A bidder with a common deduction cannot lose a weak lead to one with
no deduction. No claim about two favored bidders or a change of the pool. -/
theorem lead_preserved {d e : Nat} (h : d ≤ e) (he : e < 100)
    (w : Nat) (xs : List Bid) (x y : Bid) (hp : 0 < x.price)
    (hx : x.sme = true) (hy : y.sme = false)
    (win : NoWorse w d (base d xs) x y) :
    NoWorse w e (base e xs) x y := by
  have eq : adjusted e y = adjusted d y := by simp [adjusted,hy]
  have lower : numerator w e (base e xs) y ≤ numerator w d (base d xs) y := by
    unfold numerator
    rw [eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left w (base_antitone h xs)) _
  unfold NoWorse at win ⊢
  rw [eq]
  apply Nat.le_of_mul_le_mul_right _ (adjusted_pos (d:=d) (by omega) hp)
  calc
    _ ≤ numerator w d (base d xs) y * adjusted e x * adjusted d x :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lower)
    _ = numerator w d (base d xs) y * adjusted d x * adjusted e x :=
      Nat.mul_right_comm ..
    _ ≤ numerator w d (base d xs) x * adjusted d y * adjusted e x :=
      Nat.mul_le_mul_right _ win
    _ = numerator w d (base d xs) x * adjusted e x * adjusted d y :=
      Nat.mul_right_comm ..
    _ ≤ numerator w e (base e xs) x * adjusted d x * adjusted d y :=
      Nat.mul_le_mul_right _ (favored_score h w xs x hx)
    _ = _ := Nat.mul_right_comm ..

end RuleGauge

-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Evaluation
namespace RuleGauge
theorem checked_domain (c : Config) (xs : List Bid) (h : check c xs = .ok ()) :
    0 < c.unit ∧ 0 < c.w ∧ c.discount < 100 ∧ xs ≠ [] ∧ ValidPrices xs ∧
    (∀ x ∈ xs, x.quality + c.w ≤ 100 * c.unit) := by
  unfold check at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i hu hw hd _hp ha hq hg
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,List.any_eq_true,not_or] at *
  have wh : 0 < c.weight := by
    cases eg : c.goods <;> simp [floorWeight,eg] at hw <;> omega
  refine ⟨by omega, Nat.mul_pos wh (by omega), by omega, ?_, ?_, ?_⟩
  · intro e
    subst xs
    cases eg : c.goods <;> simp [groupCount,eg] at hg
  · intro x hx
    have he : x.price ≠ 0 := fun e => ha ⟨x,hx,.inl (.inr e)⟩
    omega
  · intro x hx
    have b : x.quality ≤ (100-c.weight)*c.unit := Nat.le_of_not_gt (fun e => hq ⟨x,hx,e⟩)
    unfold Config.w
    have hw' : c.weight ≤ 100 := by omega
    have k := congrArg (fun n => n*c.unit) (Nat.add_sub_of_le hw')
    simp only [Nat.add_mul] at k
    omega

theorem checked_row (c : Config) (xs : List Bid) (h : check c xs = .ok ())
    (x : Bid) (hx : x ∈ xs) :
    0 < base c.discount xs ∧ 0 < (row c xs x).den ∧
      (row c xs x).num ≤ 100 * (row c xs x).den := by
  obtain ⟨hu,_,hd,hn,hp,hq⟩ := checked_domain c xs h
  refine ⟨base_pos hd hn hp, Nat.mul_pos hu (adjusted_pos hd (hp x hx)), ?_⟩
  simp only [row, ← Nat.mul_assoc]
  exact total_capped hx (hq x hx)

end RuleGauge

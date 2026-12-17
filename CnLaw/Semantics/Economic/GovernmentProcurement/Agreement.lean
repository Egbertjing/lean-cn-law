import CnLaw.Semantics.Economic.GovernmentProcurement.Evaluation
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.Contract
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Choice
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Organization
import CnLaw.Semantics.Economic.MarketDuties.Transactions
import CnLaw.Semantics.Economic.MarketRegulation.ProcurementAdditions
import CnLaw.Semantics.Economic.MarketRegulation.ProcurementSameBrand

/-!
# 在共同适用范围内与既有政府采购模型对照

政府采购法（2014 年修正）第 8、31、34、49 条，财政部令第 87 号第 31、55 条。
金额按分输入。添购与补充合同两本台账分别核对，不从一项通过推出另一项通过。
同品牌比较限同一合同项下、已通过前置审查、无政策扣除的单一产品货物。
-/
namespace RuleGauge.Agreement
open CnLaw.Semantics

theorem local_limit_authority (r : Route.Regulator) :
    Route.prescribedBy false false r = true ↔ r = .province ∨ r = .provinceAgent := by
  cases r <;> decide

theorem invitation_iff (ids : List Nat) (random written : Bool) :
    Fulfil.invitedOK ids random written = true ↔
      random = true ∧ written = true ∧ 3 ≤ ids.eraseDups.length := by
  simp [Fulfil.invitedOK, and_assoc]

/-- 货物或服务已核定。Route 另外拒绝零额新增。 -/
theorem topUp_iff (o prev add : Nat) (consistent compatible same : Bool) :
    Route.topUp o prev add consistent compatible same = true ↔
      0 < add ∧ MarketDuties.Procurement.addOn true consistent compatible same o (prev + add) := by
  simp [Route.topUp, MarketDuties.Procurement.addOn]
  grind

/-- 分笔金额与原额均为分。仅对照金额及两模型共用的条件。 -/
theorem supplement_iff (o prev add : Nat) (same unchanged during agreed : Bool) :
    Fulfil.supplementOK o prev add same unchanged during agreed = true ↔
      0 < o ∧ 0 < add ∧
      MarketDuties.Procurement.supplement during same unchanged agreed o prev add := by
  simp [Fulfil.supplementOK, Fulfil.additionOK, MarketDuties.Procurement.supplement]
  grind

theorem supplement_ledger (o add : Nat) (prior : List Nat)
    (ho : 0 < o) (hp : 0 < add) :
    Fulfil.supplementOK o prior.sum add true true true true =
      ProcurementAdditions.withinCap o (prior ++ [add]) := by
  simp [Fulfil.supplementOK, Fulfil.additionOK, ProcurementAdditions.withinCap, ho, hp]
  <;> grind

/-- 只传递已确认的评审事实。原始投标人编号保留，不能用列表下标代替。 -/
@[legal_auxiliary "把已完成审查的同一记录投影为既有模块输入，不决定投标效力。"]
def scored (units : Bid → Nat) (x : Bid) : ProcurementSameBrand.Bid :=
  ⟨x.id, x.brand, true, true, x.price, units x⟩

/-- 由分数恒等式得到比较等价。scale 由调用方取正的公分母，禁止中途取整。 -/
theorem order_iff (w b scale : Nat) (units : Bid → Nat) (x y : Bid)
    (scalePos : 0 < scale) (xp : 0 < x.price) (yp : 0 < y.price)
    (xe : units x * adjusted 0 x = scale * numerator w 0 b x)
    (ye : units y * adjusted 0 y = scale * numerator w 0 b y) :
    ProcurementSameBrand.noWorse .comprehensiveScoring (scored units x) (scored units y) = true ↔
      NoWorse w 0 b x y := by
  have xpos := adjusted_pos (d := 0) (by decide) xp
  have ypos := adjusted_pos (d := 0) (by decide) yp
  have left : units y * (adjusted 0 x * adjusted 0 y) =
      scale * (numerator w 0 b y * adjusted 0 x) := by
    rw [Nat.mul_comm (adjusted 0 x), ← Nat.mul_assoc, ye, Nat.mul_assoc]
  have right : units x * (adjusted 0 x * adjusted 0 y) =
      scale * (numerator w 0 b x * adjusted 0 y) := by
    rw [← Nat.mul_assoc, xe, Nat.mul_assoc]
  change decide (units y ≤ units x) = true ↔ _
  refine Iff.trans (decide_eq_true_iff) ?_
  unfold NoWorse
  rw [← Nat.mul_le_mul_right_iff (Nat.mul_pos xpos ypos), left, right,
    Nat.mul_le_mul_left_iff scalePos]

/-- 同品牌最高分集合一致，含并列者。唯一编号、同分决议及定标仍由后续关口检查。 -/
theorem brand_pool_iff (w scale : Nat) (units : Bid → Nat) (xs : List Bid) (x : Bid)
    (hx : x ∈ xs) (pos : ValidPrices xs) (hs : 0 < scale)
    (exactScore : ∀ b ∈ xs, units b * adjusted 0 b = scale * numerator w 0 (base 0 xs) b) :
    qualified w 0 true xs x = true ↔
      scored units x ∈ ProcurementSameBrand.eligible .comprehensiveScoring
        (xs.map (scored units)) x.brand := by
  rw [brand_iff, ProcurementSameBrand.eligible_iff]
  constructor
  · intro h
    refine ⟨List.mem_map.mpr ⟨x, hx, rfl⟩, rfl, rfl, ?_⟩
    intro r hr _ hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
    exact (order_iff _ _ _ _ _ _ hs (pos x hx) (pos y hy)
      (exactScore x hx) (exactScore y hy)).mpr (h y hy hb.symm)
  · rintro ⟨_, _, _, h⟩ y hy hb
    exact (order_iff _ _ _ _ _ _ hs (pos x hx) (pos y hy)
      (exactScore x hx) (exactScore y hy)).mp (h _ (List.mem_map.mpr ⟨y, hy, rfl⟩) rfl hb.symm)

end RuleGauge.Agreement

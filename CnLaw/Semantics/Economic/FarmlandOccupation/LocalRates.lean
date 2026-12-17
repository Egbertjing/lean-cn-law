import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 耕地占用税的地区税额、调幅与搬迁免征面积
《中华人民共和国耕地占用税法》2018-12-29 通过，2019-09-01 施行
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193037/content.html
-/

namespace CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates
open CnLaw CnLaw.Organization

/-- 实际占用面积为 units / scale 平方米，税额以分为单位保留分子与正分母。 -/
@[legal_model] def ordinaryCharge :
    LegalModel (Nat → Nat → Nat → Option (Nat × Nat)) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2019-09-01", 3, "1"⟩,
        "耕地占用税以纳税人实际占用的耕地面积为计税依据，按照规定的适用税额一次性征收，应纳税额为纳税人实际占用的耕地面积（平方米）乘以适用税额。"⟩
     methods := [.literal]
     conclusion := "按一次实际占用面积与每平方米适用税额相乘，保留精确分值。"
     scopeNote := "限适用一般计税方式的占用，不据此决定免减或加征，也不作征收舍入。"
     externalFacts := ["实际面积的非负分子和正分母、已经依法确定的每平方米正税额（分）。"] },
   fun units scale rate =>
     if scale = 0 ∨ rate = 0 then none else some (units * rate, scale)⟩

theorem charge_unavailable (u s r : Nat) :
    ordinaryCharge.expected u s r = none ↔ s = 0 ∨ r = 0 := by
  by_cases h : s = 0 ∨ r = 0 <;> simp only [ordinaryCharge, h, ite_true, ite_false] <;> simp

theorem exact_charge (u s r : Nat) (hs : 0 < s) (hr : 0 < r) :
    ordinaryCharge.expected u s r = some (u * r, s) := by
  simp [ordinaryCharge, Nat.ne_of_gt hs, Nat.ne_of_gt hr]

theorem proportional_area (u s r k : Nat) (hs : 0 < s) (hr : 0 < r) :
    ordinaryCharge.expected (k * u) s r = some (k * (u * r), s) := by
  rw [exact_charge _ _ _ hs hr, Nat.mul_assoc]

/-- 人均亩数 n / d，返回上下限（分/平方米）。 -/
@[legal_model] def localBand : LegalModel (Nat → Nat → Option (Nat × Nat)) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2019-09-01", 4, "1"⟩,
        "耕地占用税的税额如下："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_05_053", "2019-09-01", 4, "1.1"⟩,
        "（一）人均耕地不超过一亩的地区（以县、自治县、不设区的市、市辖区为单位，下同），每平方米为十元至五十元；"⟩, .relatedProvision, "一亩以内的地区及统计单位。"⟩,
       ⟨⟨⟨.registered "cn_05_053", "2019-09-01", 4, "1.2"⟩,
        "（二）人均耕地超过一亩但不超过二亩的地区，每平方米为八元至四十元；"⟩, .relatedProvision, "超过一亩至二亩。"⟩,
       ⟨⟨⟨.registered "cn_05_053", "2019-09-01", 4, "1.3"⟩,
        "（三）人均耕地超过二亩但不超过三亩的地区，每平方米为六元至三十元；"⟩, .relatedProvision, "超过二亩至三亩。"⟩,
       ⟨⟨⟨.registered "cn_05_053", "2019-09-01", 4, "1.4"⟩,
        "（四）人均耕地超过三亩的地区，每平方米为五元至二十五元。"⟩, .relatedProvision, "超过三亩。"⟩]
     conclusion := "每档上界属于本档，税额幅度以分表示。"
     scopeNote := "按县、自治县、不设区的市、市辖区为单位，不核第二款程序和全省平均值。"
     externalFacts := ["本地区人均耕地亩数的非负分子和正分母。"] },
   fun n d =>
     if d = 0 then none
     else if n ≤ d then some (1000, 5000)
     else if n ≤ 2*d then some (800, 4000)
     else if n ≤ 3*d then some (600, 3000)
     else some (500, 2500)⟩

theorem band_unavailable (n d : Nat) :
    localBand.expected n d = none ↔ d = 0 := by
  simp only [localBand]
  (repeat' split) <;> simp_all

theorem band_boundaries (d : Nat) (hd : 0 < d) :
    localBand.expected d d = some (1000, 5000) ∧
    localBand.expected (2*d) d = some (800, 4000) ∧
    localBand.expected (3*d) d = some (600, 3000) := by
  have h : ¬ 2*d ≤ d := by omega
  have k : ¬ 3*d ≤ 2*d := by omega
  have l : ¬ 3*d ≤ d := by omega
  simp [localBand, Nat.ne_of_gt hd, h, k, l]

theorem above_three (n d : Nat) (hd : 0 < d) (hn : 3*d < n) :
    localBand.expected n d = some (500, 2500) := by
  have h : ¬ n ≤ d := by omega
  have k : ¬ n ≤ 2*d := by omega
  simp [localBand, Nat.ne_of_gt hd, h, k, Nat.not_le_of_gt hn]

/-- delta 为拟增加的税额（分），只检查实际增加的提案。 -/
@[legal_model] def uplift :
    LegalModel (Nat → Nat → Nat → Nat → Option Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2019-09-01", 5, "1"⟩,
        "在人均耕地低于零点五亩的地区，省、自治区、直辖市可以根据当地经济发展情况，适当提高耕地占用税的适用税额，但提高的部分不得超过本法第四条第二款确定的适用税额的百分之五十。具体适用税额按照本法第四条第二款规定的程序确定。"⟩
     methods := [.literal]
     conclusion := "上调要求人均严格低于半亩，增加部分至多为第四条第二款基准的一半。"
     scopeNote := "只检查正增加额，不推定地方必须上调。零分母或缺少正基准时停止。"
     externalFacts := ["人均亩数分子和分母、第四条第二款税额、拟增加额，金额均按每平方米分值输入。"] },
   fun n d base delta =>
     if d = 0 ∨ base = 0 then none
     else some (decide (2*n < d ∧ 0 < delta ∧ 2*delta ≤ base))⟩

theorem uplift_unavailable (n d b x : Nat) :
    uplift.expected n d b x = none ↔ d = 0 ∨ b = 0 := by
  simp only [uplift]
  split <;> simp_all

theorem uplift_iff (n d b x : Nat) (hd : 0 < d) (hb : 0 < b) :
    uplift.expected n d b x = some true ↔
      2*n < d ∧ 0 < x ∧ 2*x ≤ b := by
  simp [uplift, Nat.ne_of_gt hd, Nat.ne_of_gt hb]

theorem half_mu_excluded (n b x : Nat) (hn : 0 < n) (hb : 0 < b) :
    uplift.expected n (2*n) b x = some false := by
  simp [uplift, Nat.ne_of_gt hb]
  omega

theorem uplift_cap (n d x : Nat) (h : 2*n < d) (hx : 0 < x) :
    uplift.expected n d (2*x) x = some true ∧
    uplift.expected n d (2*x) (x+1) = some false := by
  have hd : 0 < d := by omega
  have hl : ¬ 2*(x+1) ≤ 2*x := by omega
  simp [uplift, Nat.ne_of_gt hd, h, hx, hl]
  omega

/-- 仅限农村居民经批准搬迁、标准以内新建自用住宅，无其他全免依据。 -/
@[legal_model] def relocation :
    LegalModel (Nat → Nat → Nat × Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2019-09-01", 7, "3"⟩,
        "农村居民在规定用地标准以内占用耕地新建自用住宅，按照当地适用税额减半征收耕地占用税；其中农村居民经批准搬迁，新建自用住宅占用耕地不超过原宅基地面积的部分，免征耕地占用税。"⟩
     methods := [.literal]
     conclusion := "按原宅基地面积封顶免征，超出部分适用减半规则。"
     scopeNote := "返回免征面积与减半面积。两者同用一项已核实的正面积单位，不计算最终税额。"
     externalFacts := ["批准搬迁、农村居民身份、自用新房、符合用地标准、未适用其他全免。",
                       "本次占用耕地面积、原宅基地面积。"] },
   fun occupied former => (min occupied former, occupied - former)⟩

theorem relocation_partition (a f : Nat) :
    (relocation.expected a f).1 + (relocation.expected a f).2 = a := by
  simp only [relocation]
  omega

theorem relocation_full_iff (a f : Nat) :
    relocation.expected a f = (a, 0) ↔ a ≤ f := by
  simp only [relocation, Prod.mk.injEq]
  omega

theorem relocation_excess (a f : Nat) (h : f < a) :
    relocation.expected a f = (f, a-f) ∧ 0 < (relocation.expected a f).2 := by
  simp [relocation, Nat.min_eq_right (Nat.le_of_lt h), Nat.sub_pos_of_lt h]

example : relocation.expected 101 100 = (100, 1) := rfl

@[legal_model] def supplemental :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2019-09-01", 8, "1"⟩,
        "依照本法第七条第一款、第二款规定免征或者减征耕地占用税后，纳税人改变原占地用途，不再属于免征或者减征耕地占用税情形的，应当按照当地适用税额补缴耕地占用税。"⟩
     methods := [.literal]
     conclusion := "原按第七条前两款获得优惠，改变用途且优惠条件消失，才触发本条补缴。"
     scopeNote := "只判定第八条触发条件，不外推至第三款安置情形，不核差额。"
     externalFacts := ["原按第七条第一款或第二款享受免减、原用途改变、改变后仍属免减情形。"] },
   fun prior changed retained => prior.and (changed.and retained.not)⟩

theorem supplemental_iff (p c r : FactStatus) :
    supplemental.expected p c r = .established ↔
      p = .established ∧ c = .established ∧ r = .negated := by
  cases r <;> simp [supplemental, FactStatus.and_eq_established_iff, FactStatus.not]

theorem changed_use_pending :
    supplemental.expected .established .established .undetermined = .undetermined ∧
    supplemental.expected .established .established .established = .negated := by decide

/-- 其他农用地以第四条第二款为基准，不能把第五条的上调额加入该基准。 -/
@[legal_model] def otherLandReduction : LegalModel (Nat → Nat → Option Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2019-09-01", 12, "2"⟩,
        "占用前款规定的农用地的，适用税额可以适当低于本地区按照本法第四条第二款确定的适用税额，但降低的部分不得超过百分之五十。具体适用税额由省、自治区、直辖市人民政府提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。"⟩
     methods := [.literal]
     conclusion := "其他应税农用地的正降低额不得超过第四条第二款当地适用税额的半数。"
     scopeNote := "只核降幅。限第一款规定的其他农用地，排除第三款不缴税情形，未核地方程序。"
     externalFacts := ["第四条第二款原税额及拟降低额，均以每平方米分值计。"] },
   fun base delta =>
     if base = 0 then none else some (decide (0 < delta ∧ 2*delta ≤ base))⟩

theorem reduction_unavailable (b x : Nat) :
    otherLandReduction.expected b x = none ↔ b = 0 := by
  simp only [otherLandReduction]
  split <;> simp_all

theorem reduction_limits (b x : Nat) (hb : 0 < b) :
    otherLandReduction.expected b x = some true ↔ 0 < x ∧ 2*x ≤ b := by
  simp [otherLandReduction, Nat.ne_of_gt hb]

theorem wrong_basis (x : Nat) (hx : 0 < x) :
    otherLandReduction.expected (4*x) (3*x) = some false ∧
    otherLandReduction.expected (6*x) (3*x) = some true := by
  have h : ¬ 2*(3*x) ≤ 4*x := by omega
  have k : 2*(3*x) ≤ 6*x := by omega
  simp [otherLandReduction, h, k, hx]
  omega

end CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates

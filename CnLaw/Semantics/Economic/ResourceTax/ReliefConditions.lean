import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 资源税的自用例外、矿山界限与减征核算
《中华人民共和国资源税法》2019-08-26 通过，2020-09-01 施行
https://shanghai.chinatax.gov.cn/zcfw/zcfgk/zys/202005/t453526.html
-/

namespace CnLaw.Semantics.Economic.ResourceTax.ReliefConditions
open CnLaw CnLaw.Organization

@[legal_auxiliary "区分在同一减征条款中任一成立与全部不成立"]
private theorem alternative (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

/-- 限本纳税人开采或生产的应税产品自用。输出仅指是否命中不缴税例外。 -/
@[legal_model] def continuousUse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_056", "2020-09-01", 5, "1"⟩,
        "纳税人开采或者生产应税产品自用的，应当依照本法规定缴纳资源税；但是，自用于连续生产应税产品的，不缴纳资源税。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.pending "mof-sta-2025-12" "财政部 税务总局关于明确资源税有关政策执行口径的公告",
        "2025-12-01", 6, "1"⟩,
        "纳税人开采或者生产应税产品并将其自用于连续生产应税产品，是指纳税人将应税产品作为直接材料生产最终应税产品并构成最终应税产品的实体。"⟩,
        .relatedProvision, "第六部分明确直接材料与实体要求。"⟩]
     conclusion := "连续生产的最终产品须应税，自用产品作直接材料并构成最终产品实体。"
     scopeNote := "依财政部、税务总局公告2025年第12号第六部分核对连续生产事实，不追调已处理事项。"
     externalFacts := ["最终应税产品、用作直接材料、构成该产品实体。"] },
   fun taxable direct physical => taxable.and (direct.and physical)⟩

theorem continuous_use_iff (t d p : FactStatus) :
    continuousUse.expected t d p = .established ↔
      t = .established ∧ d = .established ∧ p = .established := by
  simp only [continuousUse, FactStatus.and_eq_established_iff]

theorem physical_input_only (p : FactStatus) :
    continuousUse.expected .established .established p = p := by
  cases p <;> rfl

/-- 同一座矿山的设计开采月数、原设计储量及剩余储量。 -/
@[legal_model] def byReserve :
    LegalModel (Nat → Nat → Nat → Option Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_05_056", "2020-09-01", 16, "1.7"⟩,
        "（七）衰竭期矿山，是指设计开采年限超过十五年，且剩余可开采储量下降到原设计可开采储量的百分之二十以下或者剩余开采年限不超过五年的矿山。衰竭期矿山以开采企业下属的单个矿山为单位确定。"⟩
     methods := [.literal]
     conclusion := "设计年限超过十五年，并且剩余可采储量不超过原设计量的五分之一。"
     scopeNote := "限依法采用储量标准的单矿山。零设计量不能形成有效比例。"
     externalFacts := ["设计开采年限折为整月，原设计与当前可采储量采用同一计量单位。"] },
   fun design initial remaining =>
     if initial = 0 then none else some (decide (180 < design ∧ 5*remaining ≤ initial))⟩

theorem reserves_missing (d i r : Nat) :
    byReserve.expected d i r = none ↔ i = 0 := by
  by_cases h : i = 0 <;> simp [byReserve, h]

theorem reserve_threshold (d i r : Nat) (hi : 0 < i) :
    byReserve.expected d i r = some true ↔ 180 < d ∧ 5*r ≤ i := by
  simp [byReserve, Nat.ne_of_gt hi]

theorem reserve_boundary (d r : Nat) (hd : 180 < d) (hr : 0 < r) :
    byReserve.expected d (5*r) r = some true ∧
    byReserve.expected d (5*r) (r+1) = some false := by
  have k : 5*r ≠ 0 := by omega
  have h : ¬ 5*(r+1) ≤ 5*r := by omega
  simp [byReserve, k, h, hd]

@[legal_model] def byRemainingLife :
    LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_05_056", "2020-09-01", 16, "1.7"⟩,
        "（七）衰竭期矿山，是指设计开采年限超过十五年，且剩余可开采储量下降到原设计可开采储量的百分之二十以下或者剩余开采年限不超过五年的矿山。衰竭期矿山以开采企业下属的单个矿山为单位确定。"⟩
     methods := [.literal]
     conclusion := "年限路径同样要求设计开采年限超过十五年，剩余年限至多五年。"
     scopeNote := "限以年限标准核实的同一座矿山。年限是已核定的期间长度，不计算日期终点。"
     externalFacts := ["设计开采年限与剩余开采年限均精确表示为整月。"] },
   fun design remaining => decide (180 < design ∧ remaining ≤ 60)⟩

theorem life_threshold (d r : Nat) :
    byRemainingLife.expected d r = true ↔ 180 < d ∧ r ≤ 60 := by
  simp [byRemainingLife]

theorem short_design (d r i : Nat) (hd : d ≤ 180) (hi : 0 < i) :
    byRemainingLife.expected d r = false ∧ byReserve.expected d i r = some false := by
  simp [byRemainingLife, byReserve, Nat.not_lt.mpr hd, Nat.ne_of_gt hi]

theorem distinct_measures (d : Nat) (hd : 180 < d) :
    byRemainingLife.expected d 60 = true ∧ byReserve.expected d 100 21 = some false ∧
    byRemainingLife.expected d 61 = false ∧ byReserve.expected d 100 20 = some true := by
  simp [byRemainingLife, byReserve, hd]

/-- 天然气，硫化氢含量单位为毫克每立方米，开采油气田水深为厘米。 -/
@[legal_model] def gasReduction :
    LegalModel (Nat → Nat → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_056", "2020-09-01", 6, "2.2"⟩,
        "（二）高含硫天然气、三次采油和从深水油气田开采的原油、天然气，减征百分之三十资源税；"⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_05_056", "2020-09-01", 16, "1.2"⟩,
        "（二）高含硫天然气，是指硫化氢含量在每立方米三十克以上的天然气。"⟩, .relatedProvision, "三十克包含本数。"⟩,
       ⟨⟨⟨.registered "cn_05_056", "2020-09-01", 16, "1.4"⟩,
        "（四）深水油气田，是指水深超过三百米的油气田。"⟩, .relatedProvision, "三百米不含本数。"⟩]
     conclusion := "高含硫或来自深水油气田任一成立，即入围本项百分之三十减征。"
     scopeNote := "限可按第六条第二款第二项申报的天然气，只核两个门槛和第八条的核算条件，不叠加。"
     externalFacts := ["硫化氢实测浓度、该油气田水深、第八条核算条件是否满足。"] },
   fun sulphur depth accounting =>
     if 30000 ≤ sulphur ∨ 30000 < depth then accounting else .negated⟩

theorem gas_reduction_iff (s d : Nat) (a : FactStatus) :
    gasReduction.expected s d a = .established ↔
      (30000 ≤ s ∨ 30000 < d) ∧ a = .established := by
  by_cases h : 30000 ≤ s ∨ 30000 < d <;> simp [gasReduction, h]

theorem gas_boundaries (a : FactStatus) :
    gasReduction.expected 30000 30000 a = a ∧
    gasReduction.expected 29999 30000 a = .negated ∧
    gasReduction.expected 29999 30001 a = a := by
  cases a <;> decide

@[legal_model] def mineReduction :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_056", "2020-09-01", 6, "2.4"⟩,
        "（四）从衰竭期矿山开采的矿产品，减征百分之三十资源税。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_05_056", "2020-09-01", 16, "1.7"⟩,
        "（七）衰竭期矿山，是指设计开采年限超过十五年，且剩余可开采储量下降到原设计可开采储量的百分之二十以下或者剩余开采年限不超过五年的矿山。衰竭期矿山以开采企业下属的单个矿山为单位确定。"⟩, .relatedProvision, "单座矿山的年限和储量标准。"⟩,
       ⟨⟨⟨.pending "mof-sta-2025-12" "财政部 税务总局关于明确资源税有关政策执行口径的公告",
        "2025-12-01", 8, "3"⟩,
        "矿山可开采储量增加，不再符合衰竭期条件的，纳税人应当停止享受该项优惠政策，且在矿山再次进入衰竭期时，不得重复享受该项优惠政策。"⟩,
        .relatedProvision, "第八部分第（三）项的再进入限制。"⟩]
     conclusion := "矿产品来自已核定的衰竭期矿山，同时通过核算及其他适用条件，命中百分之三十减征。"
     scopeNote := "按实际选定的一项指标判断。申报材料、累计限额与不得重复享受另行核定。"
     externalFacts := ["相应矿产品的衰竭期资格、第八条核算条件、其余申报限制是否满足。"] },
   fun depleted accounting restrictions => depleted.and (accounting.and restrictions)⟩

theorem mine_reduction_iff (d a r : FactStatus) :
    mineReduction.expected d a r = .established ↔
      d = .established ∧ a = .established ∧ r = .established := by
  simp only [mineReduction, FactStatus.and_eq_established_iff]

theorem mine_reentry_blocked (d a : FactStatus) :
    mineReduction.expected d a .negated = .negated := by
  cases d <;> cases a <;> rfl

@[legal_model] def provincialGround :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_056", "2020-09-01", 7, "1"⟩,
        "有下列情形之一的，省、自治区、直辖市可以决定免征或者减征资源税："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_05_056", "2020-09-01", 7, "1.1"⟩,
        "（一）纳税人开采或者生产应税产品过程中，因意外事故或者自然灾害等原因遭受重大损失；"⟩, .relatedProvision, "损失须重大且发生于开采或生产应税产品的过程中。"⟩,
       ⟨⟨⟨.registered "cn_05_056", "2020-09-01", 7, "1.2"⟩,
        "（二）纳税人开采共伴生矿、低品位矿、尾矿。"⟩, .relatedProvision, "三类开采对象分别判断。"⟩]
     conclusion := "重大损失或开采任一列举矿类，可以进入省级决定范围。"
     scopeNote := "仅判定授权范围。还须查具体省级决定及其适用条件。"
     externalFacts := ["开采或生产中因意外事故、自然灾害等遭受重大损失。",
                       "是否开采共伴生矿、低品位矿、尾矿。"] },
   fun loss associated lowGrade tailings => loss.or (associated.or (lowGrade.or tailings))⟩

theorem provincial_ground_iff (x a l t : FactStatus) :
    provincialGround.expected x a l t = .established ↔
      x = .established ∨ a = .established ∨ l = .established ∨ t = .established := by
  simp only [provincialGround, alternative]

theorem tailings_without_loss (x : FactStatus) :
    provincialGround.expected x .negated .negated .established = .established := by
  cases x <;> rfl

@[legal_model] def records : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_056", "2020-09-01", 8, "1"⟩,
        "纳税人的免税、减税项目，应当单独核算销售额或者销售数量；未单独核算或者不能准确提供销售额或者销售数量的，不予免税或者减税。"⟩
     methods := [.literal]
     conclusion := "适用计征口径的销售额或销售数量既须单独核算，也须能准确提供。"
     scopeNote := "只评价第八条核算要求，不因通过核算就认定享受减免。"
     externalFacts := ["依计征方式确定的销售额或数量是否单独核算、能否准确提供。"] },
   fun separate accurate => separate.and accurate⟩

theorem accounting_iff (s a : FactStatus) :
    records.expected s a = .established ↔ s = .established ∧ a = .established :=
  FactStatus.and_eq_established_iff s a

theorem inaccurate_records (s d : Nat) (mode : FactStatus) :
    gasReduction.expected s d (records.expected mode .negated) = .negated := by
  have h : records.expected mode .negated = .negated := by cases mode <;> rfl
  rw [h]
  simp [gasReduction]

theorem reduction_pending (d : Nat) :
    gasReduction.expected 30000 d (records.expected .established .undetermined) = .undetermined := by
  simp [gasReduction, records, FactStatus.established_and]

end CnLaw.Semantics.Economic.ResourceTax.ReliefConditions

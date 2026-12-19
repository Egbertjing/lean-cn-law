import CnLaw.Semantics.Economic.GovernmentProcurement.MethodGrounds
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Methods

/-!
# 政府采购方式的事由对照

《政府采购法》（2014 年修正）第 29 至 32 条、《政府采购法实施条例》第 26、27 条。
在同一货物或服务项目上比较 MethodGrounds 和 Route 的普通事由判断。
前者允许事实未决。以 FactStatus.ofBool 嵌入已查明的事实，比较完整返回值。
本模块不处理工程、公开招标门槛、审批或采购程序，也不推定证据已经充分。
-/

namespace RuleGauge.MethodAgreement

open CnLaw.Organization
open CnLaw.Semantics.Economic.GovernmentProcurement
open RuleGauge.Route

@[legal_auxiliary "已知布尔值的合取在嵌入三值类型后保持。"]
private theorem known_and (a b : Bool) :
    (FactStatus.ofBool a).and (.ofBool b) = .ofBool (a && b) := by
  cases a <;> cases b <;> rfl

@[legal_auxiliary "已知布尔值的析取在嵌入三值类型后保持。"]
private theorem known_or (a b : Bool) :
    (FactStatus.ofBool a).or (.ofBool b) = .ofBool (a || b) := by
  cases a <;> cases b <;> rfl

@[legal_auxiliary "布尔值嵌入三值类型不会合并不同输入。"]
private theorem known_inj (a b : Bool) :
    FactStatus.ofBool a = .ofBool b ↔ a = b := by
  cases a <;> cases b <;> decide

/-- 第 29 条。limited 表示因该特殊性只能从有限范围采购，因果关系由外部核定。 -/
theorem invitation_agrees (g : Grounds) (special limited : Bool)
    (link : g.specialLimited = (special && limited)) :
    MethodGrounds.invitation.expected (.ofBool special) (.ofBool limited)
      (.ofBool g.disproportionateCost) = .ofBool g.invitation := by
  simp only [MethodGrounds.invitation, known_and, known_or, Grounds.invitation, link]

/-- 对应第 30 条的九个输入。保留独立的紧急条件，以便分别检验原始时限事实
和按条例核定的事由。总价无法预估的原因等其他条件在两边按同一口径核定。 -/
@[legal_auxiliary "逐字段转录已核定的事实，紧急条件由调用方传入。"]
def negotiationFacts (g : Grounds) (urgency : Bool) : MethodGrounds.NegotiationFacts where
  noBidders := .ofBool g.noBids
  noQualifiedBid := .ofBool g.noQualifiedObject
  failedRetender := .ofBool g.retenderFailed
  complexTechnology := .ofBool g.demand.complexTech
  specialNature := .ofBool g.demand.specialNature
  specificationsUnclear := .ofBool g.demand.specsIndeterminate
  requirementsUnclear := .ofBool g.demand.requirementsIndeterminate
  tooSlowForUrgency := .ofBool urgency
  totalNotComputable := .ofBool g.totalIndeterminate

/-- 第 30 条第三项与条例第 26 条。以同一组事实审查紧急事由后，两种谈判判断一致。 -/
theorem negotiation_agrees (g : Grounds) :
    MethodGrounds.negotiation.expected (negotiationFacts g
      (g.urgentBeyondTenderTime && (g.unforeseeable || !g.buyerDelay))) =
      .ofBool g.negotiation := by
  simp only [MethodGrounds.negotiation, negotiationFacts, known_or, known_and,
    Grounds.negotiation, Demand.uncertain, Bool.or_assoc]

/-- 若只传入招标时间不足，两个模型何时返回不同结果？
须同时满足可预见、因采购人拖延而紧迫，且不存在其他足以成立的事由。 -/
theorem urgency_gap_iff (g : Grounds) :
    MethodGrounds.negotiation.expected (negotiationFacts g g.urgentBeyondTenderTime) ≠
      .ofBool g.negotiation ↔
    g.urgentBeyondTenderTime = true ∧ g.unforeseeable = false ∧ g.buyerDelay = true ∧
      g.failedTender = false ∧ g.demand.uncertain = false ∧ g.totalIndeterminate = false := by
  simp only [MethodGrounds.negotiation, negotiationFacts, known_or, known_and,
    ne_eq, known_inj, Grounds.negotiation, Grounds.failedTender, Demand.uncertain]
  grind

/-- 只有时限不足。只改变拖延归因，保留时限事实，检查差异何时消失。 -/
theorem delay_pair :
    let delayed := { (default : Grounds) with urgentBeyondTenderTime := true, buyerDelay := true }
    let timely := { delayed with buyerDelay := false }
    MethodGrounds.negotiation.expected
      (negotiationFacts delayed delayed.urgentBeyondTenderTime) = .established ∧
      delayed.negotiation = false ∧
    MethodGrounds.negotiation.expected
      (negotiationFacts timely timely.urgentBeyondTenderTime) = .established ∧
      timely.negotiation = true := by decide

/-- 第 31 条第三项。金额单位为分。只有存在正额添购，才将该项送入单一来源判断。 -/
theorem top_up_agrees (original prior next : Nat) (consistent matched same : Bool) :
    (if 0 < next then
      MethodGrounds.addition.expected (.ofBool consistent) (.ofBool matched) (.ofBool same)
        original prior next
    else .negated) = FactStatus.ofBool (topUp original prior next consistent matched same) := by
  by_cases pos : 0 < next
  · by_cases cap : 10 * (prior + next) ≤ original
    · simp [MethodGrounds.addition, pos, cap, known_or, known_and, topUp]
    · simp [MethodGrounds.addition, pos, cap, topUp, FactStatus.ofBool]
  · simp [topUp, pos, FactStatus.ofBool]

/-- 第 31 条与条例第 27 条。传入已审查的唯一来源、不可预见的紧急情况和
因此不能从其他供应商采购的事实。无添购时仍保留前两条路径。 -/
theorem sole_source_agrees (g : Grounds) :
    MethodGrounds.soleSource.expected (.ofBool g.uniqueSource)
      (.ofBool (g.urgent && g.unforeseeable)) (.ofBool g.othersUnavailable)
      (if 0 < g.increment then
        MethodGrounds.addition.expected (.ofBool g.consistency) (.ofBool g.serviceFit)
          (.ofBool g.originalSupplierRequired) g.original g.previous g.increment
      else .negated) = .ofBool g.single := by
  rw [top_up_agrees]
  simp only [MethodGrounds.soleSource, known_or, known_and, Grounds.single, Bool.or_assoc]

/-- 零额即使符合上限也没有新增交易。上限测试与添购判断的范围不同。 -/
theorem zero_increment (original prior : Nat) (h : 10 * prior ≤ original) :
    MethodGrounds.addition.expected .established .negated .established original prior 0 =
      .established ∧ topUp original prior 0 true false true = false := by
  simp [MethodGrounds.addition, topUp, h]
  rfl

/-- 累计金额恰为一成且一致性已证实。须向原供应商续购这一事实未决时，
布尔判断的两种补全给出相反结果。再多一分，金额条件足以排除该项。 -/
theorem pending_at_cap (prior next : Nat) (pos : 0 < next) :
    let original := 10 * (prior + next)
    MethodGrounds.addition.expected .established .negated .undetermined original prior next =
      .undetermined ∧
    topUp original prior next true false true = true ∧
    topUp original prior next true false false = false ∧
    MethodGrounds.addition.expected .established .negated .undetermined original prior
      (next + 1) = .negated := by
  have over : ¬ 10 * (prior + (next + 1)) ≤ 10 * (prior + next) := by omega
  simp [MethodGrounds.addition, topUp, pos, over]
  rfl

/-- 第 32 条。货物标记和标的种类对应，规格、标准两项合成 uniform。
同一组规格与价格事实不能让服务走询价路径。 -/
theorem inquiry_agrees (g : Grounds) (goods specs standards : Bool)
    (link : g.uniform = (specs && standards)) :
    MethodGrounds.inquiry.expected (.ofBool goods) (.ofBool specs) (.ofBool standards)
      (.ofBool g.ampleStock) (.ofBool g.stablePrice) =
      .ofBool (ordinaryGround (if goods then .goods else .services) g .inquiry) := by
  simp only [MethodGrounds.inquiry, known_and, ordinaryGround, link]
  cases goods <;> simp [Bool.and_assoc] <;> rfl

end RuleGauge.MethodAgreement

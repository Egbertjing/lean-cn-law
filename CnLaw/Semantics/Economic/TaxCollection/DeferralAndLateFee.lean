import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国税收征收管理法》第27条、第31条第2款、
第32条、第33条第2款 · 延期申报与预缴、延期缴纳、
滞纳金与擅自减免决定无效

2015-04-24 修正施行。原文逐字核对仓库固定镜像的逐条
规范层（CnLawNational.N.Economic.S012），全法共94条。

本专题只核四处：第27条纳税人、扣缴义务人不能按期
办理纳税申报或者报送代扣代缴、代收代缴税款报告表
时经税务机关核准延期申报，及经核准延期者应当在
纳税期内按照上期实际缴纳的税额或者税务机关核定的
税额预缴税款；第31条第2款纳税人因有特殊困难不能
按期缴纳税款时经省、自治区、直辖市国家税务局、
地方税务局批准延期缴纳、最长不得超过三个月；
第32条纳税人未按照规定期限缴纳税款、扣缴义务人
未按照规定期限解缴税款时从滞纳税款之日起按日加收
滞纳税款万分之五的滞纳金；第33条第2款地方各级
人民政府、各级人民政府主管部门、单位和个人违反
法律、行政法规规定擅自作出的减税、免税决定无效。

既有登记第35、38、39、40、51、52、88条不重证；
在审专题涉及的核定、保全、强制执行、检查与罚则
条款亦不在本专题内，其余条款不在本专题内。

资格类判断一律三态（强克莱尼语义）：未定只在可能
影响结果时传播，任一合取要件被否定时合取即被否定。
金额与期限月数用有理数表示；预缴只校验被选定的
预缴依据金额，未被选定的另一金额不参与计算，
其取值（含负数）不影响结果。前提不成立时金额类
函数不产生结果，不把本条不适用编码为零金额。
-/

namespace CnLaw.Semantics.Economic.TaxCollection.DeferralAndLateFee
open CnLaw CnLaw.Organization

/-- 第27条第1款延期申报：纳税人、扣缴义务人不能按期
办理纳税申报或者报送代扣代缴、代收代缴税款报告表
的，经税务机关核准，可以延期申报。主体、不能按期
与税务机关核准三要件须同时成立。 -/
@[legal_model] def deferredFilingEligibility :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_012", "2015-04-24", 27, "1"⟩,
        "纳税人、扣缴义务人不能按期办理纳税申报或者报送代扣代缴、代收代缴税款报告表的，经税务机关核准，可以延期申报。"⟩
     methods := [.literal]
     conclusion := "纳税人、扣缴义务人不能按期办理纳税申报或者报送代扣代缴、代收代缴税款报告表且经税务机关核准的，可以延期申报。"
     scopeNote := "只判定依本款延期申报的资格；核准的延长期限长度与申报内容不在本模型内。任一要件被否定即不依本款延期申报，不判断其他法律下的延期安排。"
     externalFacts := ["是否为纳税人或者扣缴义务人",
       "是否不能按期办理纳税申报或者报送代扣代缴、代收代缴税款报告表",
       "是否经税务机关核准延期申报"] },
   fun taxpayerOrWithholdingAgent cannotFileOnTime approved =>
     (taxpayerOrWithholdingAgent.and cannotFileOnTime).and
       approved⟩

theorem deferredFilingEligibility_established_iff
    (a b c : FactStatus) :
    deferredFilingEligibility.expected a b c = .established ↔
      a = .established ∧ b = .established ∧
        c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem deferredFilingEligibility_negated_iff
    (a b c : FactStatus) :
    deferredFilingEligibility.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem deferredFilingEligibility_undetermined_cases :
    deferredFilingEligibility.expected .established .established
        .undetermined = .undetermined ∧
      deferredFilingEligibility.expected .undetermined .established
        .established = .undetermined ∧
      deferredFilingEligibility.expected .negated .undetermined
        .undetermined = .negated := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第27条第2款预缴税款：经核准延期办理申报、报送
事项的，应当在纳税期内按照上期实际缴纳的税额或者
税务机关核定的税额预缴税款，并在核准的延期内办理
税款结算。本模型只给出预缴金额：核准成立时按被
选定的依据（上期实际缴纳税额或税务机关核定税额）
给出该金额，只校验被选定金额非负；核准被否定或
未定时本款预缴义务不成立或未定，不产生金额，
不编码为零。 -/
@[legal_model] def deferredFilingPrepayment :
    LegalModel (FactStatus → Bool → Rat → Rat → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_012", "2015-04-24", 27, "2"⟩,
        "经核准延期办理前款规定的申报、报送事项的，应当在纳税期内按照上期实际缴纳的税额或者税务机关核定的税额预缴税款，并在核准的延期内办理税款结算。"⟩
     methods := [.literal]
     conclusion := "经核准延期办理申报、报送事项的，应当在纳税期内按照上期实际缴纳的税额或者税务机关核定的税额预缴税款。"
     scopeNote := "只给出预缴金额，金额单位与入参税额相同；上期实际缴纳税额与税务机关核定税额二者以何者为预缴依据由外部选定，本模型不决定选择标准；在核准的延期内办理税款结算的结算金额不在本模型内。未被选定的另一金额不参与计算。"
     externalFacts := ["是否经核准延期办理第27条第1款规定的申报、报送事项",
       "预缴依据是否选定为税务机关核定的税额（否则为上期实际缴纳的税额）",
       "上期实际缴纳的税额",
       "税务机关核定的税额"] },
   fun approved useAssessedAmount priorPaidAmount assessedAmount =>
     if approved = .established then
       if useAssessedAmount then
         if 0 ≤ assessedAmount then some assessedAmount else none
       else
         if 0 ≤ priorPaidAmount then some priorPaidAmount else none
     else
       none⟩

theorem deferredFilingPrepayment_prior_paid
    (priorPaidAmount assessedAmount : Rat)
    (h : 0 ≤ priorPaidAmount) :
    deferredFilingPrepayment.expected .established false
        priorPaidAmount assessedAmount =
      some priorPaidAmount := by
  simp [deferredFilingPrepayment, h]

theorem deferredFilingPrepayment_assessed
    (priorPaidAmount assessedAmount : Rat)
    (h : 0 ≤ assessedAmount) :
    deferredFilingPrepayment.expected .established true
        priorPaidAmount assessedAmount =
      some assessedAmount := by
  simp [deferredFilingPrepayment, h]

theorem deferredFilingPrepayment_unchosen_irrelevant
    (priorPaidAmount assessedAmount other : Rat)
    (h : 0 ≤ priorPaidAmount) :
    deferredFilingPrepayment.expected .established false
        priorPaidAmount other =
      deferredFilingPrepayment.expected .established false
        priorPaidAmount assessedAmount ∧
    deferredFilingPrepayment.expected .established true
        other priorPaidAmount =
      deferredFilingPrepayment.expected .established true
        assessedAmount priorPaidAmount := by
  simp [deferredFilingPrepayment, h]

theorem deferredFilingPrepayment_not_approved_none
    (approved : FactStatus) (useAssessedAmount : Bool)
    (priorPaidAmount assessedAmount : Rat)
    (h : approved ≠ .established) :
    deferredFilingPrepayment.expected approved useAssessedAmount
        priorPaidAmount assessedAmount = none := by
  simp [deferredFilingPrepayment, h]

theorem deferredFilingPrepayment_negative_chosen_none
    (priorPaidAmount assessedAmount : Rat) :
    (priorPaidAmount < 0 →
      deferredFilingPrepayment.expected .established false
          priorPaidAmount assessedAmount = none) ∧
    (assessedAmount < 0 →
      deferredFilingPrepayment.expected .established true
          priorPaidAmount assessedAmount = none) := by
  constructor <;> intro h <;>
    simp [deferredFilingPrepayment, Rat.not_le.mpr h]

theorem deferredFilingPrepayment_result_nonneg
    (approved : FactStatus) (useAssessedAmount : Bool)
    (priorPaidAmount assessedAmount result : Rat)
    (h : deferredFilingPrepayment.expected approved
      useAssessedAmount priorPaidAmount assessedAmount =
        some result) :
    approved = .established ∧ 0 ≤ result ∧
      (result = priorPaidAmount ∨ result = assessedAmount) := by
  simp only [deferredFilingPrepayment] at h
  split at h
  · rename_i hApproved
    split at h
    · split at h
      · rename_i hNonneg
        simp only [Option.some.injEq] at h
        exact ⟨hApproved, h ▸ hNonneg, Or.inr h.symm⟩
      · simp at h
    · split at h
      · rename_i hNonneg
        simp only [Option.some.injEq] at h
        exact ⟨hApproved, h ▸ hNonneg, Or.inl h.symm⟩
      · simp at h
  · simp at h

/-- 第31条第2款延期缴纳：纳税人因有特殊困难，不能
按期缴纳税款的，经省、自治区、直辖市国家税务局、
地方税务局批准，可以延期缴纳税款，但是最长不得
超过三个月。本模型给出获准延期的月数：主体为
纳税人、特殊困难、不能按期缴纳与省级税务机关
批准四要件同时成立，且月数大于零、不超过三个月
时给出该月数；恰为三个月在上限之内，超过三个月
（哪怕只超过半个月）不产生结果。 -/
@[legal_model] def deferredPaymentMonths :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FactStatus → Rat → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_012", "2015-04-24", 31, "2"⟩,
        "纳税人因有特殊困难，不能按期缴纳税款的，经省、自治区、直辖市国家税务局、地方税务局批准，可以延期缴纳税款，但是最长不得超过三个月。"⟩
     methods := [.literal]
     conclusion := "纳税人因有特殊困难不能按期缴纳税款且经省、自治区、直辖市国家税务局、地方税务局批准的，可以延期缴纳税款，延期最长不得超过三个月。"
     scopeNote := "只给出获准延期的月数（有理数，可表示半个月等分数月）；三个月的起算日与到期日的历法计算、延期期间滞纳金是否加收不在本模型内。扣缴义务人不在本款主体范围内。"
     externalFacts := ["是否为纳税人",
       "是否因有特殊困难",
       "是否不能按期缴纳税款",
       "是否经省、自治区、直辖市国家税务局、地方税务局批准延期缴纳税款",
       "获准延期的月数"] },
   fun taxpayer specialDifficulty cannotPayOnTime approved months =>
     if taxpayer = .established ∧
         specialDifficulty = .established ∧
         cannotPayOnTime = .established ∧
         approved = .established ∧ 0 < months ∧ months ≤ 3 then
       some months
     else
       none⟩

theorem deferredPaymentMonths_some_iff
    (a b c d : FactStatus) (months : Rat) :
    deferredPaymentMonths.expected a b c d months =
        some months ↔
      a = .established ∧ b = .established ∧
        c = .established ∧ d = .established ∧
        0 < months ∧ months ≤ 3 := by
  simp only [deferredPaymentMonths]
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

theorem deferredPaymentMonths_result_bounds
    (a b c d : FactStatus) (months result : Rat)
    (h : deferredPaymentMonths.expected a b c d months =
      some result) :
    result = months ∧ 0 < result ∧ result ≤ 3 ∧
      a = .established ∧ b = .established ∧
      c = .established ∧ d = .established := by
  simp only [deferredPaymentMonths] at h
  split at h
  · rename_i hv
    simp only [Option.some.injEq] at h
    exact ⟨h.symm, h ▸ hv.2.2.2.2.1, h ▸ hv.2.2.2.2.2,
      hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩
  · simp at h

theorem deferredPaymentMonths_boundary :
    deferredPaymentMonths.expected .established .established
        .established .established 3 = some 3 ∧
      deferredPaymentMonths.expected .established .established
        .established .established (7 / 2) = none ∧
      deferredPaymentMonths.expected .established .established
        .established .established (5 / 2) = some (5 / 2) ∧
      deferredPaymentMonths.expected .established .established
        .established .established 0 = none ∧
      deferredPaymentMonths.expected .established .established
        .established .established (-1) = none := by
  decide +kernel

theorem deferredPaymentMonths_unmet_none
    (a b c d : FactStatus) (months : Rat)
    (h : a ≠ .established ∨ b ≠ .established ∨
      c ≠ .established ∨ d ≠ .established) :
    deferredPaymentMonths.expected a b c d months = none := by
  simp only [deferredPaymentMonths]
  rw [ite_eq_right]
  rintro ⟨ha, hb, hc, hd, -⟩
  rcases h with h | h | h | h
  · exact h ha
  · exact h hb
  · exact h hc
  · exact h hd

/-- 第32条滞纳金：纳税人未按照规定期限缴纳税款的，
扣缴义务人未按照规定期限解缴税款的，税务机关除
责令限期缴纳外，从滞纳税款之日起，按日加收滞纳
税款万分之五的滞纳金。两种逾期情形是并列触发，
各有独立输入；任一成立时滞纳金为滞纳税款乘以
滞纳天数再乘以万分之五。两种情形均被否定或未定
时本条不适用或未定，不产生金额，不编码为零；
滞纳税款为负属非法输入，不产生结果。 -/
@[legal_model] def lateFee :
    LegalModel (FactStatus → FactStatus → Rat → Nat →
      Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_012", "2015-04-24", 32, "1"⟩,
        "纳税人未按照规定期限缴纳税款的，扣缴义务人未按照规定期限解缴税款的，税务机关除责令限期缴纳外，从滞纳税款之日起，按日加收滞纳税款万分之五的滞纳金。"⟩
     methods := [.literal]
     conclusion := "纳税人未按照规定期限缴纳税款或者扣缴义务人未按照规定期限解缴税款的，从滞纳税款之日起按日加收滞纳税款万分之五的滞纳金。"
     scopeNote := "只给出滞纳金金额，单位与滞纳税款相同；滞纳天数以从滞纳税款之日起算的天数编码，起止日的历法认定与责令限期缴纳的期限不在本模型内。延期缴纳获准期间是否加收滞纳金不在本模型内。"
     externalFacts := ["纳税人是否未按照规定期限缴纳税款",
       "扣缴义务人是否未按照规定期限解缴税款",
       "滞纳税款金额",
       "从滞纳税款之日起算的滞纳天数"] },
   fun taxpayerLate withholdingAgentLate overdueAmount days =>
     if (taxpayerLate = .established ∨
           withholdingAgentLate = .established) ∧
         0 ≤ overdueAmount then
       some (overdueAmount * days * (5 / 10000))
     else
       none⟩

theorem lateFee_formula
    (a b : FactStatus) (amount : Rat) (days : Nat)
    (hTrigger : a = .established ∨ b = .established)
    (hAmount : 0 ≤ amount) :
    lateFee.expected a b amount days =
      some (amount * days * (5 / 10000)) := by
  simp [lateFee, hTrigger, hAmount]

theorem lateFee_either_trigger_alone
    (amount : Rat) (days : Nat) (hAmount : 0 ≤ amount) :
    lateFee.expected .established .undetermined amount days =
        some (amount * days * (5 / 10000)) ∧
      lateFee.expected .undetermined .established amount days =
        some (amount * days * (5 / 10000)) ∧
      lateFee.expected .established .negated amount days =
        some (amount * days * (5 / 10000)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [lateFee, hAmount]

theorem lateFee_no_trigger_none
    (a b : FactStatus) (amount : Rat) (days : Nat)
    (h : a ≠ .established ∧ b ≠ .established) :
    lateFee.expected a b amount days = none := by
  simp only [lateFee]
  rw [ite_eq_right]
  rintro ⟨hTrigger, -⟩
  rcases hTrigger with hTrigger | hTrigger
  · exact h.1 hTrigger
  · exact h.2 hTrigger

theorem lateFee_negative_amount_none
    (a b : FactStatus) (amount : Rat) (days : Nat)
    (h : amount < 0) :
    lateFee.expected a b amount days = none := by
  simp only [lateFee]
  rw [ite_eq_right]
  rintro ⟨-, hAmount⟩
  exact absurd hAmount (Rat.not_le.mpr h)

theorem lateFee_result_nonneg
    (a b : FactStatus) (amount : Rat) (days : Nat)
    (result : Rat)
    (h : lateFee.expected a b amount days = some result) :
    0 ≤ result ∧
      result = amount * days * (5 / 10000) := by
  simp only [lateFee] at h
  split at h
  · rename_i hv
    simp only [Option.some.injEq] at h
    refine ⟨?_, h.symm⟩
    rw [← h]
    have hDays : (0 : Rat) ≤ days := by
      exact_mod_cast Nat.zero_le days
    have hRate : (0 : Rat) ≤ 5 / 10000 := by decide +kernel
    exact Rat.mul_nonneg (Rat.mul_nonneg hv.2 hDays) hRate
  · simp at h

theorem lateFee_monotone_days
    (a b : FactStatus) (amount : Rat) (daysA daysB : Nat)
    (feeA feeB : Rat)
    (hAmount : 0 ≤ amount) (hDays : daysA ≤ daysB)
    (hA : lateFee.expected a b amount daysA = some feeA)
    (hB : lateFee.expected a b amount daysB = some feeB) :
    feeA ≤ feeB := by
  have hFeeA := (lateFee_result_nonneg a b amount daysA feeA hA).2
  have hFeeB := (lateFee_result_nonneg a b amount daysB feeB hB).2
  rw [hFeeA, hFeeB]
  have hCast : (daysA : Rat) ≤ daysB := by exact_mod_cast hDays
  have hRate : (0 : Rat) ≤ 5 / 10000 := by decide +kernel
  have h1 : amount * daysA ≤ amount * daysB :=
    Rat.mul_le_mul_of_nonneg_left hCast hAmount
  exact Rat.mul_le_mul_of_nonneg_right h1 hRate

theorem lateFee_boundary_values :
    lateFee.expected .established .negated 20000 1 = some 10 ∧
      lateFee.expected .negated .established 20000 2 = some 20 ∧
      lateFee.expected .established .negated 20000 0 = some 0 ∧
      lateFee.expected .established .negated 0 365 = some 0 ∧
      lateFee.expected .negated .negated 20000 1 = none ∧
      lateFee.expected .undetermined .undetermined 20000 1 =
        none := by
  decide +kernel

/-- 第33条第2款擅自减免决定无效：地方各级人民政府、
各级人民政府主管部门、单位和个人违反法律、行政
法规规定，擅自作出的减税、免税决定无效，税务
机关不得执行，并向上级税务机关报告。本模型判定
决定是否依本款无效：作出决定的主体属于条文列举
范围与违反法律、行政法规规定擅自作出减税、免税
决定两要件同时成立时无效。 -/
@[legal_model] def unauthorizedReliefDecisionVoid :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_012", "2015-04-24", 33, "2"⟩,
        "地方各级人民政府、各级人民政府主管部门、单位和个人违反法律、行政法规规定，擅自作出的减税、免税决定无效"⟩
     methods := [.literal]
     conclusion := "地方各级人民政府、各级人民政府主管部门、单位和个人违反法律、行政法规规定擅自作出的减税、免税决定无效。"
     scopeNote := "只判定决定是否依本款无效；税务机关不得执行并向上级税务机关报告的后续义务不在本模型内。任一要件被否定只表示不依本款无效，不判断该决定是否因其他规定无效或有效。"
     externalFacts :=
       ["作出减税、免税决定的主体是否为地方各级人民政府、各级人民政府主管部门、单位或者个人",
        "该决定是否为违反法律、行政法规规定擅自作出的减税、免税决定"] },
   fun listedActor unauthorizedReliefDecision =>
     listedActor.and unauthorizedReliefDecision⟩

theorem unauthorizedReliefDecisionVoid_established_iff
    (a b : FactStatus) :
    unauthorizedReliefDecisionVoid.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem unauthorizedReliefDecisionVoid_negated_iff
    (a b : FactStatus) :
    unauthorizedReliefDecisionVoid.expected a b = .negated ↔
      a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem unauthorizedReliefDecisionVoid_undetermined_cases :
    unauthorizedReliefDecisionVoid.expected .established
        .undetermined = .undetermined ∧
      unauthorizedReliefDecisionVoid.expected .undetermined
        .established = .undetermined ∧
      unauthorizedReliefDecisionVoid.expected .negated
        .undetermined = .negated := by
  exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.Economic.TaxCollection.DeferralAndLateFee

import CnLaw.Semantics.Economic.Taxation.IncomeTax

/-!
个人所得税专项附加扣除的标准、月数和申报边界回归。以分为单位，期望值取自下列原文，不取自模型。
- 《个人所得税专项附加扣除暂行办法》（国发〔2018〕41号，2019 年起施行）
  第八条（每月 400 元、当年 3600 元）、第十一条（80000 元限额）、第十四条（每月 1000 元）、
  第十七条（每月 1500、1100、800 元）、第二十条（住房贷款利息与住房租金不得同时享受）
- 《关于提高个人所得税有关专项附加扣除标准的通知》（国发〔2023〕13号，2023 年起实施）
  第一、二条（每个婴幼儿、子女每月 2000 元）、第三条（独生子女每月 3000 元，非独生子女每人每月不超过 1500 元）

只核对单个申报人一个纳税年度的算术。扣除资格、城市档位、夫妻约定和跨年累计月数由调用方核定。
-/
namespace CnLaw.Examples.IncomeTaxSpecialDeductions
open CnLaw.Semantics.IncomeTax

/-- 没有任何专项附加扣除的申报。 -/
def noDeductions : SpecialAdditionalDeductions := ⟨[], [], 0, false, 0, 0, .none, 0, false, 0, 0⟩

/-- 第十七条三档租金。十二个月以内按月计算，超过的月数不增加扣除。 -/
theorem rent_by_month (m : Nat) :
    let total (t : RentTier) := specialAdditionalTotalFen { noDeductions with rentTier := t, rentMonths := m }
    (m ≤ 12 → total .tier1500 = m * 150_000 ∧ total .tier1100 = m * 110_000 ∧
      total .tier800 = m * 80_000) ∧
    (12 ≤ m → total .tier1500 = 1_800_000 ∧ total .tier1100 = 1_320_000 ∧
      total .tier800 = 960_000) := by
  simp [specialAdditionalTotalFen, noDeductions, rentDeductionMonthlyFen]
  omega

/-- 第八条学历继续教育与第十四条住房贷款利息，同样以十二个月为限。 -/
theorem degree_and_loan_by_month (m : Nat) :
    let degree := specialAdditionalTotalFen { noDeductions with degreeEduMonths := m }
    let loan := specialAdditionalTotalFen { noDeductions with housingLoanMonths := m }
    (m ≤ 12 → degree = m * 40_000 ∧ loan = m * 100_000) ∧
    (12 ≤ m → degree = 480_000 ∧ loan = 1_200_000) := by
  simp [specialAdditionalTotalFen, noDeductions]
  omega

/-- 第八条职业资格证书是当年一次定额，不按月计算。 -/
theorem certificate_fixed :
    specialAdditionalTotalFen { noDeductions with hasVocationalCert := true } = 360_000 := by decide

/-- 第十一条大病医疗在限额内据实扣除，超过限额按 80000 元。输入已减去 15000 元起付部分。 -/
theorem medical_actual_up_to_limit (x : Nat) :
    let total := specialAdditionalTotalFen { noDeductions with majorMedicalExcessFen := x }
    (x ≤ 8_000_000 → total = x) ∧ (8_000_000 ≤ x → total = 8_000_000) := by
  simp [specialAdditionalTotalFen, noDeductions]
  omega

/-- 2023 年通知第三条。合法申报下，独生子女每月恰为 3000 元，非独生子女按分摊额计算。 -/
theorem elderly_by_month (m x : Nat) (hm : m ≤ 12) :
    specialAdditionalTotalFen
      { noDeductions with elderlyOnlyChild := true, elderlyMonthlyFen := 300_000, elderlyMonths := m } =
        m * 300_000 ∧
    (x ≤ 150_000 → specialAdditionalTotalFen
      { noDeductions with elderlyMonthlyFen := x, elderlyMonths := m } = m * x) := by
  constructor
  · simp [specialAdditionalTotalFen, noDeductions, elderlyMonthlyCapFen, Nat.min_eq_left hm]
  · intro hx
    simp [specialAdditionalTotalFen, noDeductions, elderlyMonthlyCapFen, Nat.min_eq_left hm,
      Nat.min_eq_left hx]

/-- 赡养老人超过十二个月的部分不增加扣除。 -/
theorem elderly_month_cap (m : Nat) (hm : 12 ≤ m) :
    specialAdditionalTotalFen
      { noDeductions with elderlyOnlyChild := true, elderlyMonthlyFen := 300_000, elderlyMonths := m } =
        3_600_000 := by
  simp [specialAdditionalTotalFen, noDeductions, elderlyMonthlyCapFen, Nat.min_eq_right hm]

/-- 局部校验接受的申报恰为下列条件同时成立。末行即第二十条的互斥规则。 -/
theorem valid_iff (d : SpecialAdditionalDeductions) :
    d.valid = true ↔
      (∀ c ∈ d.infantCare, c.eligibleMonths ≤ 12) ∧ (∀ c ∈ d.childEdu, c.eligibleMonths ≤ 12) ∧
      d.degreeEduMonths ≤ 12 ∧ d.housingLoanMonths ≤ 12 ∧ d.rentMonths ≤ 12 ∧
      d.elderlyMonths ≤ 12 ∧
      (d.elderlyOnlyChild = false → d.elderlyMonthlyFen ≤ 150_000) ∧
      (d.elderlyOnlyChild = true → d.elderlyMonthlyFen ≤ 300_000 ∧
        (0 < d.elderlyMonths → d.elderlyMonthlyFen = 300_000)) ∧
      ¬(0 < d.housingLoanMonths ∧ 0 < d.rentMonths ∧ d.rentTier ≠ .none) := by
  cases h : d.elderlyOnlyChild <;>
    simp [SpecialAdditionalDeductions.valid, elderlyMonthlyCapFen, h] <;> grind

/-- 2023 年通知第一、二条。一方全额扣除每月 2000 元，双方各半时每人每月 1000 元。 -/
def childrenFen (cs : List ChildDeduction) : Nat :=
  (cs.map fun c => c.eligibleMonths * (if c.halfShare then 100_000 else 200_000)).sum

private theorem children_total (cs : List ChildDeduction) (h : ∀ c ∈ cs, c.eligibleMonths ≤ 12) :
    (cs.map ChildDeduction.annualFen).sum = childrenFen cs := by
  unfold childrenFen
  congr 1
  apply List.map_congr_left
  intro c hc
  simp [ChildDeduction.annualFen, Nat.min_eq_left (h c hc)]

/-- 任意合法申报的总额恰为各项法定金额之和，任意几项同时申报都不漏计、不重计。
右侧独立列出每项标准，不引用模型的分项函数。 -/
theorem total_of_valid (d : SpecialAdditionalDeductions) (h : d.valid = true) :
    specialAdditionalTotalFen d =
      childrenFen d.infantCare + childrenFen d.childEdu +
      d.degreeEduMonths * 40_000 +
      (if d.hasVocationalCert then 360_000 else 0) +
      (if d.majorMedicalExcessFen ≤ 8_000_000 then d.majorMedicalExcessFen else 8_000_000) +
      d.housingLoanMonths * 100_000 +
      d.rentMonths * (match d.rentTier with
        | .none => 0 | .tier1500 => 150_000 | .tier1100 => 110_000 | .tier800 => 80_000) +
      d.elderlyMonths * (if d.elderlyOnlyChild then 300_000 else d.elderlyMonthlyFen) := by
  obtain ⟨hi, hc, hd, hl, hr, he, hshare, honly, -⟩ := (valid_iff d).mp h
  have hm : min d.majorMedicalExcessFen 8_000_000 =
      if d.majorMedicalExcessFen ≤ 8_000_000 then d.majorMedicalExcessFen else 8_000_000 := by
    split <;> omega
  have hrent : rentDeductionMonthlyFen d.rentTier = (match d.rentTier with
      | .none => 0 | .tier1500 => 150_000 | .tier1100 => 110_000 | .tier800 => 80_000) := by
    cases d.rentTier <;> rfl
  have helder : d.elderlyMonths * min d.elderlyMonthlyFen (elderlyMonthlyCapFen d.elderlyOnlyChild) =
      d.elderlyMonths * (if d.elderlyOnlyChild then 300_000 else d.elderlyMonthlyFen) := by
    cases hb : d.elderlyOnlyChild with
    | false => simp [elderlyMonthlyCapFen, Nat.min_eq_left (hshare hb)]
    | true =>
      rcases Nat.eq_zero_or_pos d.elderlyMonths with hz | hp
      · simp [hz]
      · simp [elderlyMonthlyCapFen, (honly hb).2 hp]
  simp only [specialAdditionalTotalFen, children_total _ hi, children_total _ hc,
    Nat.min_eq_left hd, Nat.min_eq_left hl, Nat.min_eq_left hr, Nat.min_eq_left he, hm, hrent, helder]

/-- 证书与租金同时申报的混合正控：3600 元加一个月 800 元。 -/
theorem certificate_with_rent :
    let d := { noDeductions with hasVocationalCert := true, rentTier := .tier800, rentMonths := 1 }
    d.valid = true ∧ specialAdditionalTotalFen d = 440_000 := by decide

/-- 除住房租金外各项同时申报的算例。住房贷款利息与住房租金只能取其一。 -/
theorem combined_example :
    let d : SpecialAdditionalDeductions :=
      ⟨[⟨12, false⟩], [⟨12, true⟩], 12, true, 8_000_000, 12, .none, 0, true, 300_000, 12⟩
    d.valid = true ∧ specialAdditionalTotalFen d = 17_240_000 ∧
    ({ d with rentTier := .tier800, rentMonths := 1 }).valid = false ∧
    ({ d with rentTier := .tier800, rentMonths := 1, housingLoanMonths := 0 }).valid = true := by
  decide

end CnLaw.Examples.IncomeTaxSpecialDeductions

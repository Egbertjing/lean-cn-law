import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国印花税法》第1条、第8条、第9条、第10条、第11条 ·
纳税人两类、应纳税额、两税目分别计算与从高、两方分别计算、
营业账簿增加部分

2021-06-10 通过，2022-07-01 施行（第20条）。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Economic.S063）。

本专题只核：境内书立应税凭证、进行证券交易者与境外书立在境内
使用应税凭证者两类纳税人；应纳税额按照计税依据乘以适用税率
计算；同一应税凭证载有两个以上税目事项时分别列明金额的分别
计算、未分别列明的从高适用税率，且从高结果不低于分别计算结果；
同一应税凭证由两方以上当事人书立的按照各自涉及的金额分别计算；
已缴纳印花税的营业账簿以后年度合计金额增加的按照增加部分计算。
第3条证券交易出让方已有既有登记，第6、7、12、13、14条已有既有
模块，本专题不重证；附表各税目具体税率数值不在本专题内，适用
税率作为外部核定参数输入。金额与税率用精确有理数；负金额、负
税率等非法输入不产生金额。条文只在前提成立时给出结论的，前提
被否定或者未定时保留未定，不编码为结论否定；纳税人两类为第1条
穷尽列举，两类均被否定时纳税人地位被否定。
-/

namespace CnLaw.Semantics.Economic.StampDuty.TaxpayerAndCalculation
open CnLaw CnLaw.Organization

/-- 纳税人两类（第1条）：在境内书立应税凭证、进行证券交易的单位
和个人为纳税人；在境外书立在境内使用的应税凭证的单位和个人
应当缴纳印花税。两类为本条穷尽列举，任一类成立即为纳税人，
一类成立时另一类未定不影响结论，两类均被否定时地位被否定，
其余组合保留未定。 -/
@[legal_model] def taxpayerStatus :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_063", "2022-07-01", 1, "1"⟩,
        "在中华人民共和国境内书立应税凭证、进行证券交易的单位和个人，为印花税的纳税人，应当依照本法规定缴纳印花税。"⟩
     supporting :=
       [⟨⟨⟨.registered "cn_05_063", "2022-07-01", 1, "2"⟩,
          "在中华人民共和国境外书立在境内使用的应税凭证的单位和个人，应当依照本法规定缴纳印花税。"⟩,
         .relatedProvision, "境外书立在境内使用的应税凭证者亦应缴纳。"⟩]
     methods := [.literal]
     conclusion := "境内书立应税凭证、进行证券交易者与境外书立在境内使用应税凭证者均为印花税纳税人。"
     scopeNote := "应税凭证范围与证券交易定义按第2、3条另核；免征情形按第12条另核，本地位不排除免征。"
     externalFacts := ["是否在境内书立应税凭证或者进行证券交易",
       "是否在境外书立在境内使用的应税凭证"] },
   fun domestic foreignUsed => domestic.or foreignUsed⟩

theorem taxpayerStatus_established_iff
    (domestic foreignUsed : FactStatus) :
    taxpayerStatus.expected domestic foreignUsed = .established ↔
      domestic = .established ∨ foreignUsed = .established := by
  cases domestic <;> cases foreignUsed <;> decide

theorem taxpayerStatus_negated_iff
    (domestic foreignUsed : FactStatus) :
    taxpayerStatus.expected domestic foreignUsed = .negated ↔
      domestic = .negated ∧ foreignUsed = .negated := by
  cases domestic <;> cases foreignUsed <;> decide

theorem taxpayerStatus_undetermined_cases :
    taxpayerStatus.expected .established .undetermined =
        .established ∧
      taxpayerStatus.expected .negated .undetermined =
        .undetermined ∧
      taxpayerStatus.expected .undetermined .undetermined =
        .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 应纳税额（第8条，辅引第4条）：按照计税依据乘以适用税率计算，
税目、税率依照所附税目税率表执行。计税依据或者税率为负时不
产生金额，不编码为零。 -/
@[legal_model] def taxAmount :
    LegalModel (Rat → Rat → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_063", "2022-07-01", 8, "1"⟩,
        "印花税的应纳税额按照计税依据乘以适用税率计算。"⟩
     supporting :=
       [⟨⟨⟨.registered "cn_05_063", "2022-07-01", 4, "1"⟩,
          "印花税的税目、税率，依照本法所附《印花税税目税率表》执行。"⟩,
         .relatedProvision, "适用税率依照所附税目税率表核定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "应纳税额为计税依据乘以依照所附税目税率表核定的适用税率。"
     scopeNote := "计税依据按第5至7条另核，附表各税目具体税率数值不在本模型内；免征情形另核。"
     externalFacts := ["计税依据（人民币元，精确有理数）",
       "依照所附税目税率表核定的适用税率（精确有理数）"] },
   fun basis rate =>
     if 0 ≤ basis ∧ 0 ≤ rate then some (basis * rate) else none⟩

theorem taxAmount_of_nonneg (basis rate : Rat)
    (hb : 0 ≤ basis) (hr : 0 ≤ rate) :
    taxAmount.expected basis rate = some (basis * rate) := by
  simp [taxAmount, hb, hr]

theorem taxAmount_invalid_none (basis rate : Rat)
    (h : basis < 0 ∨ rate < 0) :
    taxAmount.expected basis rate = none := by
  simp only [taxAmount]
  split
  · rename_i hc
    rcases h with h | h <;> grind
  · rfl

theorem taxAmount_monotone_basis (a b rate : Rat)
    (ha : 0 ≤ a) (hab : a ≤ b) (hr : 0 ≤ rate) :
    ∃ x y, taxAmount.expected a rate = some x ∧
      taxAmount.expected b rate = some y ∧ x ≤ y := by
  refine ⟨a * rate, b * rate, taxAmount_of_nonneg a rate ha hr,
    taxAmount_of_nonneg b rate (by grind) hr, ?_⟩
  have h1 : 0 ≤ (b - a) * rate := Rat.mul_nonneg (by grind) hr
  grind

theorem taxAmount_zero_basis (rate : Rat) (hr : 0 ≤ rate) :
    taxAmount.expected 0 rate = some 0 := by
  rw [taxAmount_of_nonneg 0 rate (by grind) hr]
  grind

/-- 同一应税凭证两个税目事项（第9条）：分别列明金额的按照各自
适用的税目税率分别计算应纳税额，未分别列明金额的从高适用税率。
输入为凭证总金额与第一税目金额（第二税目金额为总金额减第一
税目金额），两税率均为依照税目税率表核定的适用税率。是否分别
列明未定、金额越界或者税率为负时不产生金额。 -/
@[legal_model] def twoItemAmount :
    LegalModel (FactStatus → Rat → Rat → Rat → Rat → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_063", "2022-07-01", 9, "1"⟩,
        "同一应税凭证载有两个以上税目事项并分别列明金额的，按照各自适用的税目税率分别计算应纳税额；未分别列明金额的，从高适用税率。"⟩
     methods := [.literal]
     conclusion := "两税目分别列明金额的分别计算应纳税额，未分别列明的按总金额从高适用税率。"
     scopeNote := "本模型只核两个税目事项；三个以上税目事项的从高口径与本条同一规则，待法学复核是否需另建模。"
     externalFacts := ["两个税目事项是否分别列明金额",
       "应税凭证总金额（人民币元，精确有理数）",
       "第一税目事项金额（人民币元，精确有理数）",
       "第一税目适用税率（精确有理数）",
       "第二税目适用税率（精确有理数）"] },
   fun listed total first rate1 rate2 =>
     if 0 ≤ total ∧ 0 ≤ first ∧ first ≤ total ∧
         0 ≤ rate1 ∧ 0 ≤ rate2 then
       match listed with
       | .established => some (first * rate1 + (total - first) * rate2)
       | .negated => some (total * max rate1 rate2)
       | .undetermined => none
     else none⟩

theorem twoItemAmount_listed (total first rate1 rate2 : Rat)
    (ht : 0 ≤ total) (hf : 0 ≤ first) (hft : first ≤ total)
    (h1 : 0 ≤ rate1) (h2 : 0 ≤ rate2) :
    twoItemAmount.expected .established total first rate1 rate2 =
      some (first * rate1 + (total - first) * rate2) := by
  simp [twoItemAmount, ht, hf, hft, h1, h2]

theorem twoItemAmount_unlisted (total first rate1 rate2 : Rat)
    (ht : 0 ≤ total) (hf : 0 ≤ first) (hft : first ≤ total)
    (h1 : 0 ≤ rate1) (h2 : 0 ≤ rate2) :
    twoItemAmount.expected .negated total first rate1 rate2 =
      some (total * max rate1 rate2) := by
  simp [twoItemAmount, ht, hf, hft, h1, h2]

theorem twoItemAmount_undetermined_none
    (total first rate1 rate2 : Rat) :
    twoItemAmount.expected .undetermined total first rate1 rate2 =
      none := by
  simp only [twoItemAmount]
  split
  · rfl
  · rfl

theorem twoItemAmount_invalid_none (listed : FactStatus)
    (total first rate1 rate2 : Rat)
    (h : total < 0 ∨ first < 0 ∨ total < first ∨
      rate1 < 0 ∨ rate2 < 0) :
    twoItemAmount.expected listed total first rate1 rate2 = none := by
  simp only [twoItemAmount]
  split
  · rename_i hc
    rcases h with h | h | h | h | h <;> grind
  · rfl

/-- 从高适用税率的结果不低于分别计算的结果：未分别列明金额的
代价恒非负，两税率相等时两结果相等。 -/
theorem twoItemAmount_unlisted_ge_listed
    (total first rate1 rate2 : Rat)
    (ht : 0 ≤ total) (hf : 0 ≤ first) (hft : first ≤ total)
    (h1 : 0 ≤ rate1) (h2 : 0 ≤ rate2) :
    ∃ x y, twoItemAmount.expected .established total first rate1
        rate2 = some x ∧
      twoItemAmount.expected .negated total first rate1 rate2 =
        some y ∧ x ≤ y := by
  refine ⟨first * rate1 + (total - first) * rate2,
    total * max rate1 rate2,
    twoItemAmount_listed total first rate1 rate2 ht hf hft h1 h2,
    twoItemAmount_unlisted total first rate1 rate2 ht hf hft h1 h2,
    ?_⟩
  have hm1 : rate1 ≤ max rate1 rate2 := by grind
  have hm2 : rate2 ≤ max rate1 rate2 := by grind
  have ha : first * rate1 ≤ first * max rate1 rate2 :=
    Rat.mul_le_mul_of_nonneg_left hm1 hf
  have hb : (total - first) * rate2 ≤
      (total - first) * max rate1 rate2 :=
    Rat.mul_le_mul_of_nonneg_left hm2 (by grind)
  have hc : first * max rate1 rate2 +
        (total - first) * max rate1 rate2 =
      total * max rate1 rate2 := by grind
  grind

theorem twoItemAmount_equal_rates (total first rate : Rat)
    (ht : 0 ≤ total) (hf : 0 ≤ first) (hft : first ≤ total)
    (hr : 0 ≤ rate) :
    twoItemAmount.expected .established total first rate rate =
      twoItemAmount.expected .negated total first rate rate := by
  rw [twoItemAmount_listed total first rate rate ht hf hft hr hr,
    twoItemAmount_unlisted total first rate rate ht hf hft hr hr]
  congr 1
  grind

/-- 同一应税凭证两方当事人（第10条）：按照各自涉及的金额分别
计算应纳税额。两方金额与适用税率均为非负时，两方税额分别为
各自金额乘以适用税率，合计为两方金额之和乘以适用税率；非法
输入不产生金额。 -/
@[legal_model] def twoPartyAmounts :
    LegalModel (Rat → Rat → Rat → Option (Rat × Rat)) :=
  ⟨{ source := ⟨⟨.registered "cn_05_063", "2022-07-01", 10, "1"⟩,
        "同一应税凭证由两方以上当事人书立的，按照各自涉及的金额分别计算应纳税额。"⟩
     methods := [.literal]
     conclusion := "两方当事人按照各自涉及的金额分别计算应纳税额。"
     scopeNote := "本模型只核两方且同一适用税率；三方以上与各方税目不同时的口径待法学复核。"
     externalFacts := ["第一方涉及的金额（人民币元，精确有理数）",
       "第二方涉及的金额（人民币元，精确有理数）",
       "适用税率（精确有理数）"] },
   fun first second rate =>
     if 0 ≤ first ∧ 0 ≤ second ∧ 0 ≤ rate
     then some (first * rate, second * rate) else none⟩

theorem twoPartyAmounts_of_nonneg (first second rate : Rat)
    (hf : 0 ≤ first) (hs : 0 ≤ second) (hr : 0 ≤ rate) :
    twoPartyAmounts.expected first second rate =
      some (first * rate, second * rate) := by
  simp [twoPartyAmounts, hf, hs, hr]

theorem twoPartyAmounts_invalid_none (first second rate : Rat)
    (h : first < 0 ∨ second < 0 ∨ rate < 0) :
    twoPartyAmounts.expected first second rate = none := by
  simp only [twoPartyAmounts]
  split
  · rename_i hc
    rcases h with h | h | h <;> grind
  · rfl

theorem twoPartyAmounts_sum (first second rate : Rat)
    (hf : 0 ≤ first) (hs : 0 ≤ second) (hr : 0 ≤ rate) :
    ∃ x y, twoPartyAmounts.expected first second rate =
        some (x, y) ∧ x + y = (first + second) * rate := by
  refine ⟨first * rate, second * rate,
    twoPartyAmounts_of_nonneg first second rate hf hs hr, by grind⟩

/-- 营业账簿增加部分（第11条）：已缴纳印花税的营业账簿，以后
年度记载的实收资本（股本）、资本公积合计金额比已缴纳印花税的
合计金额增加的，按照增加部分计算应纳税额。未增加时本条不给出
结论，不编码为零税额；负金额或者负税率不产生金额。 -/
@[legal_model] def ledgerIncreaseAmount :
    LegalModel (Rat → Rat → Rat → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_063", "2022-07-01", 11, "1"⟩,
        "已缴纳印花税的营业账簿，以后年度记载的实收资本（股本）、资本公积合计金额比已缴纳印花税的实收资本（股本）、资本公积合计金额增加的，按照增加部分计算应纳税额。"⟩
     methods := [.literal]
     conclusion := "营业账簿以后年度合计金额增加的，按照增加部分乘以适用税率计算应纳税额。"
     scopeNote := "合计金额未增加时本条无结论，不推定退税或者零税额；适用税率依照税目税率表核定。"
     externalFacts := ["已缴纳印花税的实收资本（股本）、资本公积合计金额（人民币元，精确有理数）",
       "以后年度记载的实收资本（股本）、资本公积合计金额（人民币元，精确有理数）",
       "适用税率（精确有理数）"] },
   fun paidBasis currentBasis rate =>
     if 0 ≤ paidBasis ∧ paidBasis < currentBasis ∧ 0 ≤ rate
     then some ((currentBasis - paidBasis) * rate) else none⟩

theorem ledgerIncreaseAmount_of_increase
    (paidBasis currentBasis rate : Rat)
    (hp : 0 ≤ paidBasis) (hi : paidBasis < currentBasis)
    (hr : 0 ≤ rate) :
    ledgerIncreaseAmount.expected paidBasis currentBasis rate =
      some ((currentBasis - paidBasis) * rate) := by
  simp [ledgerIncreaseAmount, hp, hi, hr]

theorem ledgerIncreaseAmount_no_increase_none
    (paidBasis currentBasis rate : Rat)
    (h : currentBasis ≤ paidBasis) :
    ledgerIncreaseAmount.expected paidBasis currentBasis rate =
      none := by
  simp only [ledgerIncreaseAmount]
  split
  · rename_i hc
    grind
  · rfl

theorem ledgerIncreaseAmount_invalid_none
    (paidBasis currentBasis rate : Rat)
    (h : paidBasis < 0 ∨ rate < 0) :
    ledgerIncreaseAmount.expected paidBasis currentBasis rate =
      none := by
  simp only [ledgerIncreaseAmount]
  split
  · rename_i hc
    rcases h with h | h <;> grind
  · rfl

theorem ledgerIncreaseAmount_monotone_current
    (paidBasis a b rate : Rat)
    (hp : 0 ≤ paidBasis) (ha : paidBasis < a) (hab : a ≤ b)
    (hr : 0 ≤ rate) :
    ∃ x y, ledgerIncreaseAmount.expected paidBasis a rate =
        some x ∧
      ledgerIncreaseAmount.expected paidBasis b rate = some y ∧
        x ≤ y := by
  refine ⟨(a - paidBasis) * rate, (b - paidBasis) * rate,
    ledgerIncreaseAmount_of_increase paidBasis a rate hp ha hr,
    ledgerIncreaseAmount_of_increase paidBasis b rate hp
      (by grind) hr, ?_⟩
  have h1 : 0 ≤ (b - a) * rate := Rat.mul_nonneg (by grind) hr
  grind

-- 法源定位回归。仅扰动条号不会改变计算结果，须另查主引与辅引。
example :
    ([taxpayerStatus.reading.source, taxAmount.reading.source,
      twoItemAmount.reading.source, twoPartyAmounts.reading.source,
      ledgerIncreaseAmount.reading.source] ++
      taxpayerStatus.reading.supporting.map (·.source) ++
      taxAmount.reading.supporting.map (·.source)).map
        (fun x => (x.provision.article, x.provision.paragraph)) =
      [(1, "1"), (8, "1"), (9, "1"), (10, "1"), (11, "1"),
       (1, "2"), (4, "1")] := by
  decide

end CnLaw.Semantics.Economic.StampDuty.TaxpayerAndCalculation

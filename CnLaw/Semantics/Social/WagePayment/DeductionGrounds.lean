import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Social.WagePayment.LossDeduction

/-!
《工资支付暂行规定》（劳部发〔1994〕489号，1995-01-01施行）第15、16条及
劳部发〔1995〕226号补充规定第三项。补充规定按落款日标版，办公厅5月18日印发。
https://www.sz.gov.cn/zfgb/2002/gb298/content/post_4969442.html
https://www.bjxch.gov.cn/file/20231121/1700536819294067507.pdf#page=267
https://rst.fujian.gov.cn/zw/zfxxgk/zfxxgkml/flfggfxwj/gfxwj/202210/P020221031792812163705.pdf#page=5
按第2条先核主体和劳动关系。每项分别判断，金额以分计，不推定混合扣款的先后顺序。
-/

namespace CnLaw.Semantics.WagePayment.DeductionGrounds
open CnLaw CnLaw.Organization
open CnLaw.Semantics.WageLossDeduction (cap)

@[legal_source] def art15 : LawSource.SourceText where
  provision := ⟨.registered "wage_payment", "1994-12-06", ArticleId.ordinary 15, "1"⟩
  quotation := "用人单位不得克扣劳动者工资。有下列情况之一的，用人单位可以代扣劳动者工资：（一）用人单位代扣代缴的个人所得税；（二）用人单位代扣代缴的应由劳动者个人负担的各项社会保险费用；（三）法院判决、裁定中要求代扣的抚养费、赡养费；（四）法律、法规规定可以从劳动者工资中扣除的其他费用。"

@[legal_source] def art16 : LawSource.SourceText where
  provision := ⟨.registered "wage_payment", "1994-12-06", ArticleId.ordinary 16, "1"⟩
  quotation := "因劳动者本人原因给用人单位造成经济损失的，用人单位可按照劳动合同的约定要求其赔偿经济损失。经济损失的赔偿，可从劳动者本人的工资中扣除。但每月扣除的部分不得超过劳动者当月工资的20％。若扣除后的剩余工资部分低于当地月最低工资标准，则按最低工资标准支付。"

@[legal_source] def supplement : LawSource.SourceText where
  provision := ⟨.pending "wage_payment_supplement_226" "对《工资支付暂行规定》有关问题的补充规定",
    "1995-05-12", ArticleId.ordinary 3, "1"⟩
  quotation := "《规定》第十五条中所称“克扣”系指用人单位无正当理由扣减劳动者应得工资（即在劳动者已提供正常劳动的前提下用人单位按劳动合同规定的标准应当支付给劳动者的全部劳动报酬）。不包括以下减发工资的情况：（1）国家的法律、法规中有明确规定的；（2）依法签订的劳动合同中有明确规定的；（3）用人单位依法制定并经职代会批准的厂规、厂纪中有明确规定的；（4）企业工资总额与经济效益相联系，经济效益下浮时，工资必须下浮的（但支付给劳动者工资不得低于当地的最低工资标准）；（5）因劳动者请事假等相应减发工资等。"

@[legal_auxiliary "三值析取的真值表，用于展开各项的充分必要条件"]
private theorem or_yes (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_model] structure Withholding where
  taxRemittance : FactStatus
  socialInsuranceRemittance : FactStatus
  personalShare : FactStatus
  childOrParentSupport : FactStatus
  judgmentOrRulingRequires : FactStatus
  otherFeeByLawOrRegulation : FactStatus

@[legal_model] def listed (f : Withholding) : FactStatus :=
  f.taxRemittance.or ((f.socialInsuranceRemittance.and f.personalShare).or
    ((f.childOrParentSupport.and f.judgmentOrRulingRequires).or f.otherFeeByLawOrRegulation))

@[legal_model] def withholding : LegalModel (Withholding → FactStatus) :=
  ⟨{ source := art15
     methods := [.literal]
     conclusion := "个税代缴、个人负担的社保代缴、裁判要求代扣的抚养费或赡养费、法律法规允许扣除的其他费用，任一成立即可命中代扣依据。"
     scopeNote := "仅核单笔代扣的依据，不计算税费或判断足额履行。"
     assumptions := ["各事实针对同一笔费用。"]
     externalFacts := ["税费性质和负担人、裁判要求、其他费用的法律法规依据。"] },
   listed⟩

theorem withholding_iff (f : Withholding) :
    withholding.expected f = .established ↔
      f.taxRemittance = .established ∨
      f.socialInsuranceRemittance = .established ∧ f.personalShare = .established ∨
      f.childOrParentSupport = .established ∧ f.judgmentOrRulingRequires = .established ∨
      f.otherFeeByLawOrRegulation = .established := by
  simp [withholding, listed, or_yes, FactStatus.and_eq_established_iff]

@[legal_model] structure Reduction where
  nationalLawOrRegulationExpress : FactStatus
  lawfulContractExpress : FactStatus
  lawfulExpressFactoryRule : FactStatus
  congressApproved : FactStatus
  payrollLinked : FactStatus
  benefitFell : FactStatus
  payMustFall : FactStatus
  correspondingLeaveOrLikeReduction : FactStatus

/-- 只核明列情形。“等”保留给外部复核。标准未核时不以零元放行。 -/
@[legal_model] def excluded (f : Reduction) (paid minimum : Nat) : FactStatus :=
  let floorMet := if minimum = 0 then FactStatus.undetermined
    else FactStatus.ofBool (decide (minimum ≤ paid))
  f.nationalLawOrRegulationExpress.or (f.lawfulContractExpress.or
    ((f.lawfulExpressFactoryRule.and f.congressApproved).or
      ((f.payrollLinked.and (f.benefitFell.and (f.payMustFall.and floorMet))).or
        f.correspondingLeaveOrLikeReduction)))

@[legal_model] def reduction : LegalModel (Reduction → Nat → Nat → FactStatus) :=
  ⟨{ source := supplement
     methods := [.literal, .systematic]
     supporting := [⟨art15, .relatedProvision, "补充规定解释本条的克扣。"⟩]
     conclusion := "明列减发情形排除克扣，厂规须依法制定且经职代会批准，效益下浮还须核实联动、必须下浮及最低工资。"
     scopeNote := "不反推未命中即属克扣，不判断其他规范的效力。"
     assumptions := ["支付额和当地最低标准口径相同，零标准代表未核。"]
     externalFacts := ["减发原因、依据的合法性及明确内容、批准情况、工资联动及实付额。"] },
   excluded⟩

theorem reduction_iff (f : Reduction) (p m : Nat) :
    reduction.expected f p m = .established ↔
      f.nationalLawOrRegulationExpress = .established ∨ f.lawfulContractExpress = .established ∨
      f.lawfulExpressFactoryRule = .established ∧ f.congressApproved = .established ∨
      (f.payrollLinked = .established ∧ f.benefitFell = .established ∧
        f.payMustFall = .established ∧ m ≠ 0 ∧ m ≤ p) ∨
      f.correspondingLeaveOrLikeReduction = .established := by
  by_cases h : m = 0 <;> by_cases hp : m ≤ p <;>
    simp [reduction, excluded, or_yes, FactStatus.and_eq_established_iff, h, hp, FactStatus.ofBool]

/-- 对同一月份的正额赔偿合计核验。截至核算时，计入月内新增责任并减去工资外清偿。
本月已从工资扣除的部分只计入 prior，不在核定应赔额中重复冲减。
即使不再追加也检查本月已发生的扣款。 -/
@[legal_model] def checkLoss (personalCause actualLoss contractBasis : FactStatus)
    (wage minimum recoverable prior proposed : Nat) : FactStatus :=
  let total := prior + proposed
  let withinBalance := FactStatus.ofBool (decide (total ≤ recoverable))
  let withinShare := FactStatus.ofBool (decide (5 * total ≤ wage))
  let floorMet := if minimum = 0 then FactStatus.undetermined
    else FactStatus.ofBool (decide (minimum + total ≤ wage))
  let amount := withinBalance.and (withinShare.and floorMet)
  personalCause.and (actualLoss.and (contractBasis.and
    ((FactStatus.ofBool (decide (0 < total))).and amount)))

@[legal_model] def compensation : LegalModel
    (FactStatus → FactStatus → FactStatus → Nat → Nat → Nat → Nat → Nat → FactStatus) :=
  ⟨{ source := art16
     methods := [.literal, .systematic]
     supporting := [⟨art15, .relatedProvision, "代扣与本条赔偿分别核验。"⟩]
     conclusion := "本人原因、经济损失和赔偿约定均成立时，月内累计赔偿扣款须同时满足核定应赔额、百分之二十及最低工资保障。"
     scopeNote := "仅判断正额赔偿扣款有无本条支持，零扣款不表示违法，不推断代扣与赔偿之间的计算顺序。"
     assumptions := ["整分核算，零最低标准表示未核。",
       "同一赔偿义务按核算时点结算。核定应赔额计入月内新增责任，扣除工资外清偿，本月已从工资扣除的部分另计。"]
     externalFacts := ["本人原因与实际损失的因果关系、劳动合同赔偿约定、工资口径、当地标准和核定应赔额。"] },
   checkLoss⟩

@[legal_auxiliary "布尔值转三值事实的真值表"]
private theorem bool_yes (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

/-- 无需预设工资达标。正额扣款通过时，金额本身迫使原工资高于最低标准。 -/
theorem compensation_iff (c l a : FactStatus) (w m b d x : Nat) :
    compensation.expected c l a w m b d x = .established ↔
      c = .established ∧ l = .established ∧ a = .established ∧
      0 < d + x ∧ m ≠ 0 ∧ d + x ≤ b ∧ 5 * (d + x) ≤ w ∧ m + d + x ≤ w := by
  by_cases h : m = 0
  · simp [compensation, checkLoss, FactStatus.and_eq_established_iff, h]
  · simp [compensation, checkLoss, FactStatus.and_eq_established_iff, h, bool_yes]
    simp [Nat.add_assoc]

/-- 核算时点的月内对账。正额扣款通过，等价于把其他清偿与工资扣款相加后
不超过期初余额和本月新增责任之和，并满足其余要件。其他清偿超额时也不会通过。 -/
theorem compensation_ledger_iff (c l a : FactStatus)
    (w m opening accrued paidElsewhere prior proposed : Nat) :
    compensation.expected c l a w m (opening + accrued - paidElsewhere) prior proposed =
      .established ↔
      c = .established ∧ l = .established ∧ a = .established ∧
      0 < prior + proposed ∧ m ≠ 0 ∧
      paidElsewhere + prior + proposed ≤ opening + accrued ∧
      5 * (prior + proposed) ≤ w ∧ m + prior + proposed ≤ w := by
  rw [compensation_iff]
  constructor
  · rintro ⟨hc, hl, ha, hp, hm, hb, hs, hf⟩
    exact ⟨hc, hl, ha, hp, hm, by omega, hs, hf⟩
  · rintro ⟨hc, hl, ha, hp, hm, hb, hs, hf⟩
    exact ⟨hc, hl, ha, hp, hm, by omega, hs, hf⟩

/-- 月内已扣额不能用自然数截断减法抹去。累计数越界时，即便追加为零也不通过。 -/
theorem already_excessive (c l a : FactStatus) (w m b d x : Nat)
    (over : b < d ∨ w < 5 * d ∨ w < m + d) :
    compensation.expected c l a w m b d x ≠ .established := by
  intro yes
  have limits := (compensation_iff ..).mp yes
  omega

/-- 只要尚有赔偿余额，工资高出最低标准一分就允许扣这一分，前提是比例也容许。 -/
theorem first_cent (w m b : Nat) :
    compensation.expected .established .established .established w m b 0 1 = .established ↔
      0 < m ∧ 0 < b ∧ 5 ≤ w ∧ m < w := by
  simp [compensation_iff]
  omega

@[legal_auxiliary "三值合取中任一已否定要件决定结果"]
private theorem and_no (x y : FactStatus) :
    x.and y = .negated ↔ x = .negated ∨ y = .negated := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "布尔值转三值事实的否定分支"]
private theorem bool_no (b : Bool) : FactStatus.ofBool b = .negated ↔ b = false := by
  cases b <;> decide

/-- 标准未核只影响保底。任一已知超限或责任要件被否定均足以排除支持。 -/
theorem compensation_negated_iff (c l a : FactStatus) (w m b d x : Nat) :
    compensation.expected c l a w m b d x = .negated ↔
      c = .negated ∨ l = .negated ∨ a = .negated ∨ d + x = 0 ∨
      b < d + x ∨ w < 5 * (d + x) ∨ (m ≠ 0 ∧ w < m + d + x) := by
  by_cases h : m = 0 <;>
    simp [compensation, checkLoss, and_no, bool_no, h, Nat.add_assoc]

/-- 标准待核时，累计额仍须逐项核对余额和比例。 -/
theorem unknown_standard (c l a : FactStatus) (w b d x : Nat) :
    compensation.expected c l a w 0 b d x = .undetermined ↔
      c ≠ .negated ∧ l ≠ .negated ∧ a ≠ .negated ∧
      0 < d + x ∧ d + x ≤ b ∧ 5 * (d + x) ≤ w := by
  have status (v : FactStatus) :
      v = .undetermined ↔ v ≠ .negated ∧ v ≠ .established := by
    cases v <;> decide
  rw [status]
  simp only [ne_eq, compensation_negated_iff, compensation_iff]
  simp [Nat.pos_iff_ne_zero]

theorem excessive_total (c l a : FactStatus) (w m b d x : Nat)
    (over : b < d + x ∨ w < 5 * (d + x)) :
    compensation.expected c l a w m b d x = .negated := by
  rw [compensation_negated_iff]
  exact .inr (.inr (.inr (.inr (over.imp_right Or.inl))))

theorem split_same_month (c l a : FactStatus) (w m b d x : Nat) :
    compensation.expected c l a w m b d x =
      compensation.expected c l a w m b 0 (d + x) := by
  simp [compensation, checkLoss]

theorem no_extra_cent (w m b d : Nat) (h : d ≤ cap w m b) :
    compensation.expected .established .established .established
      w m b d (cap w m b - d + 1) ≠ .established := by
  intro yes
  have limits := (compensation_iff ..).mp yes
  unfold cap at *
  omega

example :
    let f : Withholding := ⟨.negated, .negated, .negated, .established, .negated, .negated⟩
    withholding.expected f = .negated ∧
    withholding.expected { f with judgmentOrRulingRequires := .undetermined } = .undetermined ∧
    withholding.expected { f with judgmentOrRulingRequires := .established } = .established ∧
    withholding.expected { f with socialInsuranceRemittance := .established } = .negated := by decide

/-- 即使另有代扣和减发依据，缺少赔偿约定仍不能支持正额赔偿。 -/
example :
    withholding.expected ⟨.negated, .established, .established, .negated, .negated, .negated⟩ =
      .established ∧
    reduction.expected ⟨.negated, .negated, .established, .established,
      .negated, .negated, .negated, .negated⟩ 300000 260000 = .established ∧
    compensation.expected .established .established .negated 300000 260000 100000 0 1 =
      .negated := by decide

example :
    let f : Reduction := ⟨.negated, .negated, .negated, .negated,
      .established, .established, .established, .negated⟩
    reduction.expected f 260000 260000 = .established ∧
    reduction.expected f 259999 260000 = .negated ∧
    reduction.expected f 260000 0 = .undetermined ∧
    reduction.expected { f with payMustFall := .negated } 260000 260000 = .negated := by decide

example :
    let test := compensation.expected .established .established .established 300000
    test 260000 100000 30000 10000 = .established ∧
    test 260000 100000 30000 10001 = .negated ∧
    test 260000 100000 40001 0 = .negated ∧
    test 200000 100000 0 60000 = .established ∧
    test 200000 100000 0 60001 = .negated ∧
    test 200000 1 0 1 = .established ∧ test 200000 1 1 1 = .negated ∧
    test 300001 100000 0 1 = .negated ∧ test 260000 100000 0 0 = .negated ∧
    compensation.expected .established .established .undetermined 300000 260000 1 0 1 =
      .undetermined := by decide

example :
    let test := compensation.expected .established .established .established 300000 0
    test 100000 60001 0 = .negated ∧ test 100 100 1 = .negated ∧
    test 100000 60000 0 = .undetermined ∧ test 100 99 1 = .undetermined ∧
    compensation.expected .undetermined .undetermined .undetermined 300000 0 100 100 1 =
      .negated := by decide

example :
    let test := compensation.expected .established .established .established 300000 260000
    test (0 + 100000 - 0) 0 10000 = .established ∧
    test (100000 + 0 - 100000) 0 10000 = .negated ∧
    test (100000 + 0 - 100001) 0 1 = .negated ∧
    test (100000 + 0 - 60000) 30000 10000 = .established ∧
    test (100000 + 0 - 60000) 30000 10001 = .negated := by decide

theorem withholding_negated_iff (f : Withholding) :
    withholding.expected f = .negated ↔
      f.taxRemittance = .negated ∧
      (f.socialInsuranceRemittance = .negated ∨ f.personalShare = .negated) ∧
      (f.childOrParentSupport = .negated ∨ f.judgmentOrRulingRequires = .negated) ∧
      f.otherFeeByLawOrRegulation = .negated := by
  simp [withholding, listed, FactStatus.or_eq_negated_iff, and_no]

theorem reduction_negated_iff (f : Reduction) (p m : Nat) :
    reduction.expected f p m = .negated ↔
      f.nationalLawOrRegulationExpress = .negated ∧ f.lawfulContractExpress = .negated ∧
      (f.lawfulExpressFactoryRule = .negated ∨ f.congressApproved = .negated) ∧
      (f.payrollLinked = .negated ∨ f.benefitFell = .negated ∨
        f.payMustFall = .negated ∨ (m ≠ 0 ∧ p < m)) ∧
      f.correspondingLeaveOrLikeReduction = .negated := by
  by_cases h : m = 0 <;>
    simp [reduction, excluded, FactStatus.or_eq_negated_iff, and_no, h, bool_no]

example :
    let f : Withholding := ⟨.negated, .established, .undetermined, .negated, .negated, .negated⟩
    withholding.expected f = .undetermined ∧
    withholding.expected { f with personalShare := .negated } = .negated ∧
    withholding.expected { f with taxRemittance := .established } = .established := by decide

example :
    let f : Reduction := ⟨.negated, .negated, .established, .undetermined,
      .negated, .negated, .negated, .negated⟩
    reduction.expected f 100 100 = .undetermined ∧
    reduction.expected { f with congressApproved := .negated } 100 100 = .negated ∧
    reduction.expected { f with lawfulContractExpress := .established } 100 100 =
      .established := by decide

end CnLaw.Semantics.WagePayment.DeductionGrounds

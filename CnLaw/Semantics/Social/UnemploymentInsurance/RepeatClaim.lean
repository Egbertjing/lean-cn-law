import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Social.UnemploymentInsurance.ContributionRetention

/-!
# 再次失业时核对连续两次待遇记录

《社会保险法》（2018 年修正）第46条、《失业保险条例》（1999 年）第17条、
《失业保险金申领发放办法》（2024 年修订）第15条第（二）项。
沿用 BenefitDuration 和 ContributionRetention 的判断。限已核实前次领金、
重新就业后再次失业且非自愿中断、已登记并有求职要求的普通待遇记录。
金额、支付日期、延长待遇及地方核定依据均不在此核验。数值单位均为月。
-/

namespace CnLaw.Semantics.UnemploymentRepeatClaim

open UnemploymentBenefitDuration UnemploymentContributions

open CnLaw

@[legal_source] def durationProvision : LawSource.SourceText where
  provision := ⟨.registered "social_insurance_law", "2018-12-29", 46, "1"⟩
  quotation := "失业人员失业前用人单位和本人累计缴费满一年不足五年的，领取失业保险金的期限最长为十二个月；累计缴费满五年不足十年的，领取失业保险金的期限最长为十八个月；累计缴费十年以上的，领取失业保险金的期限最长为二十四个月。重新就业后，再次失业的，缴费时间重新计算，领取失业保险金的期限与前次失业应当领取而尚未领取的失业保险金的期限合并计算，最长不超过二十四个月。"

/-- 核验重新就业后的新增待遇，或在短期再就业后续领前次余额。 -/
@[legal_model] def repeatAssessment : LegalModel (Claim → Outcome) :=
  ⟨{ source := durationProvision
     methods := [.literal, .systematic]
     conclusion := "再次失业先重新计算缴费。符合新增条件时合并剩余期限，短期再就业另核续领。"
     scopeNote := "仅核对普通待遇月数，限前次已经领金。续领以领金期间再就业不满一年又失业为前提。"
     supporting := [
       ⟨⟨⟨.registered "unemployment_insurance_regulation", "1999-01-22", 17, "1"⟩,
          "失业人员失业前所在单位和本人按照规定累计缴费时间满1年不足5年的，领取失业保险金的期限最长为12个月；累计缴费时间满5年不足10年的，领取失业保险金的期限最长为18个月；累计缴费时间10年以上的，领取失业保险金的期限最长为24个月。重新就业后，再次失业的，缴费时间重新计算，领取失业保险金的期限可以与前次失业应领取而尚未领取的失业保险金的期限合并计算，但是最长不得超过24个月。"⟩, .relatedProvision, "缴费档位、重新计算与期限合并。"⟩,
       ⟨⟨⟨.registered "unemployment_benefit_measures", "2024-06-14", 15, "1.2"⟩,
          "（二）失业人员在领取失业保险金期间重新就业后再次失业的，缴费时间重新计算，其领取失业保险金的期限可以与前次失业应领取而尚未领取的失业保险金的期限合并计算，但是最长不得超过24个月。失业人员在领取失业保险金期间重新就业后不满一年再次失业的，可以继续申领其前次失业应领取而尚未领取的失业保险金。"⟩, .relatedProvision, "申领发放办法第十五条第（二）项的短期续领条件。"⟩]
     assumptions := ["合并按社会保险法第四十六条处理。续领检验另限新缴不足十二个月且无新增核定。"]
     externalFacts := ["劳动与缴费时间、非本人意愿中断、失业登记与求职要求、地方核定和前次领金记录。"] },
   assess⟩

/-- 先对未领月数与新增月数合计封顶，封顶后的结果才是下次对账的起点。 -/
@[legal_model] def combinedAward : LegalModel (Nat → Nat → Nat) :=
  ⟨{ source := durationProvision
     methods := [.literal]
     conclusion := "合并领取期限最长二十四个月。"
     scopeNote := "只计算已核定的两项月数之和及其上限，不决定新增资格。"
     assumptions := ["封顶截去的部分不再作为已核定未领余额转入下一轮。"] },
   combinedMonths⟩

/-- 前次已领金。用重新就业后的缴费独立核验新增期限，再从前次核定和已领
记录求余额。即使合计会封顶，也不能放行超出本轮档位的新增月数。 -/
theorem combined_record_iff (awarded paid credit added total : Nat) (hc : 12 ≤ credit) :
    repeatAssessment.expected ⟨months .received credit, balanceOnReemployment awarded paid,
      some added, some true, some true, some true, none, none⟩ = .combined added total ↔
      paid ≤ awarded ∧ awarded ≤ 24 ∧ 0 < added ∧ added ≤ nationalCeiling credit ∧
        total = min 24 (awarded - paid + added) := by
  simp only [repeatAssessment]
  by_cases valid : paid ≤ awarded ∧ awarded ≤ 24
  · have hb : awarded - paid ≤ 24 := by omega
    simp only [months, balanceOnReemployment, ite_eq_left valid]
    change assess (verifiedCase credit (awarded - paid) (some added) none none) = _ ↔ _
    rw [new_award_exact _ _ _ _ hc hb]
    split <;> simp_all [combinedMonths, eq_comm] <;> omega
  · simp [assess, months, balanceOnReemployment, valid] <;> omega

/-- 对同一有效余额，误加前次已用缴费后才通过核验，恰好发生在
新增核定超过真实档位上限、却未超过误算档位上限时。覆盖两个跳档点。 -/
theorem reused_credit_iff (credit reused balance added : Nat)
    (hc : 12 ≤ credit) (hb : balance ≤ 24) :
    (repeatAssessment.expected (verifiedCase credit balance (some added) none none) = .needsReview ∧
     repeatAssessment.expected (verifiedCase (credit + reused) balance (some added) none none) =
       .combined added (combinedMonths balance added)) ↔
      nationalCeiling credit < added ∧ added ≤ nationalCeiling (credit + reused) := by
  simp only [repeatAssessment]
  rw [new_award_exact _ _ _ _ hc hb, new_award_exact _ _ _ _ (by omega) hb]
  split <;> split <;> simp_all <;> omega

/-- 上轮经合并核定的总月数是本轮对账基数。扣除其后已领月数后，
恰好能对上的余额唯一。超领记录不能按自然数截断成零余额。 -/
theorem next_balance_iff (old added paid remaining : Nat) :
    balanceOnReemployment (combinedAward.expected old added) paid = some remaining ↔
      paid + remaining = min 24 (old + added) := by
  simp only [combinedAward]
  rw [balanceOnReemployment_some_iff]
  unfold combinedMonths
  omega

theorem overpayment_invalid_iff (old added paid : Nat) :
    balanceOnReemployment (combinedAward.expected old added) paid = none ↔
      24 < paid ∨ old + added < paid := by
  simp only [combinedAward]
  rw [balanceOnReemployment_invalid_iff]
  unfold combinedMonths
  omega

/-- 上轮合并后又在领金期间就业，不满一年再次失业。工作月数与
本轮缴费月数分别核实。没有新增核定时，续领数须与上轮封顶后的记录相符。 -/
theorem short_resume_iff (old added paid credit worked remaining : Nat)
    (hc : credit < 12) (hw : worked < 12) :
    repeatAssessment.expected ⟨months .received credit, balanceOnReemployment (combinedMonths old added) paid,
      none, some true, some true, some true, some worked, some true⟩ =
        .resumePrior remaining ↔
      0 < remaining ∧ paid + remaining = min 24 (old + added) := by
  simp only [repeatAssessment]
  cases h : balanceOnReemployment (combinedMonths old added) paid with
  | none =>
    have invalid := (overpayment_invalid_iff ..).mp h
    simp [months, assess] <;> omega
  | some b =>
    have sum := (next_balance_iff ..).mp h
    have hb : b ≤ 24 := by omega
    change assess (verifiedCase credit b none (some worked) (some true)) = _ ↔ _
    rw [short_reemployment_exact _ _ _ hc hb rfl worked hw]
    split <;> simp <;> omega

/-- 若误把上轮封顶截去的月数带回，即便两份余额各自不超过24个月，
下一轮合计仍可能相同。仅凭合计能识别差错，恰在正确合计尚未封顶时。
这里比较的是算术结果，额外月数不是另一种法定待遇。 -/
theorem excess_visible_iff (balance excess nextAward : Nat) (he : 0 < excess) :
    combinedAward.expected balance nextAward < combinedAward.expected (balance + excess) nextAward ↔
      balance + nextAward < 24 := by
  simp only [combinedAward]
  unfold combinedMonths
  omega

/-- 用上一轮的原始合计减已领数，与使用核定余额相比，本轮多算多少？
差额恰是上一轮超出上限的部分与本轮剩余空间中的较小值。 -/
theorem carried_excess_exact (old added paid remaining nextAward : Nat)
    (record : balanceOnReemployment (combinedAward.expected old added) paid = some remaining) :
    combinedAward.expected (old + added - paid) nextAward =
      combinedAward.expected remaining nextAward +
        min (old + added - 24) (24 - (remaining + nextAward)) := by
  simp only [combinedAward] at record ⊢
  have sum := (next_balance_iff ..).mp record
  unfold combinedMonths
  omega

-- 前次已用的12个月若误加到59个月，13个月的新增核定会被错误放行。
-- 同时检查缴费满十年的另一处跳档。
example :
    assess (verifiedCase 59 14 (some 13) none none) = .needsReview ∧
    assess (verifiedCase (59 + 12) 14 (some 13) none none) = .combined 13 24 ∧
    assess (verifiedCase 60 14 (some 13) none none) = .combined 13 24 ∧
    assess (verifiedCase 119 2 (some 19) none none) = .needsReview ∧
    assess (verifiedCase 120 2 (some 19) none none) = .combined 19 21 := by decide

-- 上轮14加12封顶，领5后再就业。错记21个月在新增4个月时可见，新增5个月时被掩盖。
example :
    balanceOnReemployment (combinedMonths 14 12) 5 = some 19 ∧
    assess (verifiedCase 11 19 none (some 11) (some true)) = .resumePrior 19 ∧
    assess (verifiedCase 11 19 none (some 12) (some true)) = .needsReview ∧
    combinedMonths 19 4 < combinedMonths 21 4 ∧
    combinedMonths 19 5 = combinedMonths 21 5 ∧
    balanceOnReemployment (combinedMonths 14 12) 24 = some 0 ∧
    balanceOnReemployment (combinedMonths 14 12) 25 = none := by decide

end CnLaw.Semantics.UnemploymentRepeatClaim

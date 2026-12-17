import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Generated.CivilCommercial.PrivateFundRegulation

/-!
# 私募基金管理人登记、名称使用与私募基金备案期限

《私募投资基金监督管理条例》（国务院令第 762 号，2023-07-03 公布，2023-09-01 施行）
第 10 条第 4 款、第 14 条第 1 款第（四）（五）项、第 22 条第 1 款。
条例文本：国家法律法规数据库 https://flk.npc.gov.cn/detail?id=ff80818188c8b06b01898afbf07b6a96

是否已经登记、是否属于“法律、行政法规和国家另有规定”的除外情形、
是否使用“基金”或者“基金管理”字样或者近似名称、是否进行投资活动、
是否全部清算完毕以及 12 个月内是否已备案首只或新的私募基金，均以 `FactStatus`
输入，未核定的事实以 `undetermined` 输入并保留未定结果。
第 22 条第 1 款中的募集是否完毕、是否已办理备案以 `Bool` 输入，自募集完毕
之日起经过的工作日数以及第 14 条中的经过月数以 `Nat` 输入。
第 22 条第 1 款的“20 个工作日内”按含第 20 个工作日理解；工作日的计算、
起算日和节假日顺延不在本模块内计算。第 14 条的“12 个月”同样以核定的
经过月数输入，不处理月度期间的日历计算。
第 10 条第 1 款所列登记材料、第 22 条第 1 款所列备案材料是否齐备，本模块不判断。
-/
namespace CnLaw.Semantics.CivilCommercial.PrivateFunds.RegistrationFiling

open CnLaw CnLaw.Organization

/-- 相关条文在骨架中均为现行有效，生效日为 2023-09-01。 -/
@[legal_auxiliary "核对生成骨架中的生效日与条文效力状态，不是法律判断。"]
theorem sources_live :
    CnLaw.Generated.PrivateFundRegulation.statute.effectiveDate = "2023-09-01" ∧
    [CnLaw.Generated.PrivateFundRegulation.sec_10,
     CnLaw.Generated.PrivateFundRegulation.sec_14,
     CnLaw.Generated.PrivateFundRegulation.sec_22].all (fun s => s.status == .inForce) = true := by
  decide

/-! ## 法源 -/

@[legal_source] def reg10p4 : LawSource.SourceText where
  provision := ⟨.pending "private_fund_regulation" "私募投资基金监督管理条例", "2023-09-01", 10, "4"⟩
  quotation := "未经登记，任何单位或者个人不得使用“基金”或者“基金管理”字样或者近似名称进行投资活动，但法律、行政法规和国家另有规定的除外。"

@[legal_source] def reg14p1 : LawSource.SourceText where
  provision := ⟨.pending "private_fund_regulation" "私募投资基金监督管理条例", "2023-09-01", 14, "1"⟩
  quotation := "私募基金管理人有下列情形之一的，登记备案机构应当及时注销私募基金管理人登记并予以公示："

@[legal_source] def reg14p1i4 : LawSource.SourceText where
  provision := ⟨.pending "private_fund_regulation" "私募投资基金监督管理条例", "2023-09-01", 14, "1.4"⟩
  quotation := "（四）登记之日起12个月内未备案首只私募基金；"

@[legal_source] def reg14p1i5 : LawSource.SourceText where
  provision := ⟨.pending "private_fund_regulation" "私募投资基金监督管理条例", "2023-09-01", 14, "1.5"⟩
  quotation := "（五）所管理的私募基金全部清算后，自清算完毕之日起12个月内未备案新的私募基金；"

@[legal_source] def reg22p1 : LawSource.SourceText where
  provision := ⟨.pending "private_fund_regulation" "私募投资基金监督管理条例", "2023-09-01", 22, "1"⟩
  quotation := "私募基金管理人应当自私募基金募集完毕之日起20个工作日内，向登记备案机构报送下列材料，办理备案："

/-! ## 第 10 条第 4 款 -/

/-- 第 10 条第 4 款：未经登记，不得使用“基金”或者“基金管理”字样或者近似名称
进行投资活动，但法律、行政法规和国家另有规定的除外。 -/
@[legal_model] def nameUseProhibited
    (registered exceptionApplies usesFundName conductingInvestmentActivities : FactStatus) :
    FactStatus :=
  usesFundName.and conductingInvestmentActivities |>.and registered.not |>.and exceptionApplies.not

@[legal_model] def nameUseBinding :=
  LegalModel.mk
    { source := reg10p4, methods := [.literal]
      conclusion := "未经登记且无除外规定，使用相关字样或近似名称进行投资活动的，为该款所禁止。"
      externalFacts := ["登记状态、是否属于除外规定、是否使用相关字样或近似名称、是否进行投资活动。"]
      scopeNote := "不判断名称是否近似，也不判断第 44 条的处罚。" }
    nameUseProhibited

theorem name_use_prohibited_iff (r e u inv : FactStatus) :
    nameUseProhibited r e u inv = .established ↔
      u = .established ∧ inv = .established ∧ r = .negated ∧ e = .negated := by
  cases r <;> cases e <;> cases u <;> cases inv <;> decide

/-- 已登记的，使用上述名称不因第 10 条第 4 款被禁止。 -/
theorem registered_name_allowed (e u inv : FactStatus) :
    nameUseProhibited .established e u inv = .negated := by
  cases e <;> cases u <;> cases inv <;> decide

/-- 未进行投资活动的，即使使用相关字样，也不受第 10 条第 4 款禁止。 -/
theorem non_investment_name_allowed (r e u : FactStatus) :
    nameUseProhibited r e u .negated = .negated := by
  cases r <;> cases e <;> cases u <;> decide

/-- 反例见证：未登记且使用“基金”字样，但未进行投资活动时，不触发第 10 条第 4 款禁止。 -/
theorem name_without_investment_not_prohibited :
    nameUseProhibited .negated .negated .established .negated = .negated := by
  decide

/-- 属于法律、行政法规和国家另有规定除外情形的，不受第 10 条第 4 款禁止。 -/
theorem exception_name_allowed (r u inv : FactStatus) :
    nameUseProhibited r .established u inv = .negated := by
  cases r <;> cases u <;> cases inv <;> decide

/-! ## 第 22 条第 1 款 -/

/-- 备案期限状态。这是对期限事实的技术分类，不是法条列举的类型。
区分“已备案但逾期”与“逾期仍未备案”，以保留第 50 条“未……办理备案”的适用边界。 -/
@[legal_auxiliary "对备案期限事实的技术分类，分别表述尚未起算、按期已备案、期内未备案、逾期已备案与逾期未备案。"]
inductive FilingStatus where
  /-- 募集尚未完毕，备案期限尚未起算。 -/
  | notStarted
  /-- 已在 20 个工作日内办理备案。 -/
  | filedInTime
  /-- 募集完毕后尚未备案，仍在 20 个工作日内。 -/
  | withinPeriod
  /-- 募集完毕后已办理备案，但办理时已超过 20 个工作日。 -/
  | overdueFiled
  /-- 募集完毕后超过 20 个工作日仍未办理备案。 -/
  | overdueUnfiled
  deriving DecidableEq, Repr

/-- 第 22 条第 1 款。`elapsed` 为自募集完毕之日起已经过的工作日数；
已备案时为办理备案时经过的工作日数。
若输入存在矛盾（募集尚未完毕却已备案或 `elapsed > 0`），fail-closed 返回 `none`。 -/
@[legal_model] def filingStatus (completed filed : Bool) (elapsed : Nat) :
    Option FilingStatus :=
  if !completed then
    if filed || 0 < elapsed then none else some .notStarted
  else if filed then
    if elapsed ≤ 20 then some .filedInTime else some .overdueFiled
  else
    if elapsed ≤ 20 then some .withinPeriod else some .overdueUnfiled

@[legal_model] def filingBinding :=
  LegalModel.mk
    { source := reg22p1, methods := [.literal]
      conclusion := "募集完毕之日起 20 个工作日内办理备案；含第 20 个工作日，第 21 个工作日起为逾期，并区分逾期已备案与逾期未备案；募集未完毕而出现已备案或正工作日数时返回 none。"
      assumptions := ["“内”含期间末；工作日数由外部核定。"]
      externalFacts := ["募集是否完毕、是否已备案、经过的工作日数。"]
      scopeNote := "不判断第 50 条“未……办理备案”是否包括逾期办理，也不计算罚款。" }
    filingStatus

/-- 第 20 个工作日与第 21 个工作日的精确边界：按期备案与逾期已备案、期内未备案与逾期未备案分别切换。 -/
theorem filing_boundary :
    filingStatus true true 20 = some .filedInTime ∧
    filingStatus true true 21 = some .overdueFiled ∧
    filingStatus true false 20 = some .withinPeriod ∧
    filingStatus true false 21 = some .overdueUnfiled := by
  decide

theorem filing_none_iff (completed filed : Bool) (elapsed : Nat) :
    filingStatus completed filed elapsed = none ↔
      completed = false ∧ (filed = true ∨ 0 < elapsed) := by
  cases completed <;> cases filed <;> by_cases h0 : 0 < elapsed <;> by_cases h20 : elapsed ≤ 20 <;>
    simp [filingStatus, h0, h20]

theorem not_started_iff (completed filed : Bool) (elapsed : Nat) :
    filingStatus completed filed elapsed = some .notStarted ↔
      completed = false ∧ filed = false ∧ elapsed = 0 := by
  cases completed <;> cases filed <;> by_cases h0 : 0 < elapsed <;> by_cases h20 : elapsed ≤ 20 <;>
    simp [filingStatus, h0, h20] <;> omega

theorem filed_in_time_iff (completed filed : Bool) (elapsed : Nat) :
    filingStatus completed filed elapsed = some .filedInTime ↔
      completed = true ∧ filed = true ∧ elapsed ≤ 20 := by
  cases completed <;> cases filed <;> by_cases h0 : 0 < elapsed <;> by_cases h20 : elapsed ≤ 20 <;>
    simp [filingStatus, h0, h20]

theorem within_period_iff (completed filed : Bool) (elapsed : Nat) :
    filingStatus completed filed elapsed = some .withinPeriod ↔
      completed = true ∧ filed = false ∧ elapsed ≤ 20 := by
  cases completed <;> cases filed <;> by_cases h0 : 0 < elapsed <;> by_cases h20 : elapsed ≤ 20 <;>
    simp [filingStatus, h0, h20]

theorem overdue_filed_iff (completed filed : Bool) (elapsed : Nat) :
    filingStatus completed filed elapsed = some .overdueFiled ↔
      completed = true ∧ filed = true ∧ 20 < elapsed := by
  cases completed <;> cases filed <;> by_cases h0 : 0 < elapsed <;> by_cases h20 : elapsed ≤ 20 <;>
    simp [filingStatus, h0, h20] <;> omega

theorem overdue_unfiled_iff (completed filed : Bool) (elapsed : Nat) :
    filingStatus completed filed elapsed = some .overdueUnfiled ↔
      completed = true ∧ filed = false ∧ 20 < elapsed := by
  cases completed <;> cases filed <;> by_cases h0 : 0 < elapsed <;> by_cases h20 : elapsed ≤ 20 <;>
    simp [filingStatus, h0, h20] <;> omega

/-- 矛盾输入见证：募集尚未完毕却传入已备案与正工作日数时，fail-closed 返回 `none`。 -/
theorem contradictory_not_completed_filed :
    filingStatus false true 25 = none := by
  decide

/-! ## 第 14 条第 1 款第（四）、（五）项 -/

/-- 第 14 条第 1 款第（四）项：登记之日起 12 个月内未备案首只私募基金的，应注销登记。
`firstFundFiledWithin12Months` 表示是否在登记之日起 12 个月内完成首只私募基金备案。 -/
@[legal_model] def noFirstFundWithinYear (monthsSinceRegistration : Nat)
    (firstFundFiledWithin12Months : FactStatus) : FactStatus :=
  firstFundFiledWithin12Months.not.and (.ofBool (decide (12 < monthsSinceRegistration)))

/-- 第 14 条第 1 款第（五）项：所管理的私募基金全部清算后，自清算完毕之日起
12 个月内未备案新的私募基金的，应注销登记。
`newFundFiledWithin12Months` 表示是否在清算完毕之日起 12 个月内完成新私募基金备案；
当 `allLiquidated = .undetermined` 时，清算起始事实尚未核定，整体结果保留 `.undetermined`。 -/
@[legal_model] def noNewFundAfterLiquidation (allLiquidated : FactStatus)
    (monthsSinceLiquidation : Nat) (newFundFiledWithin12Months : FactStatus) : FactStatus :=
  match allLiquidated with
  | .negated => .negated
  | .undetermined => .undetermined
  | .established => newFundFiledWithin12Months.not.and (.ofBool (decide (12 < monthsSinceLiquidation)))

@[legal_model] def deregistrationBinding :=
  LegalModel.mk
    { source := reg14p1, methods := [.literal, .systematic]
      supporting := [⟨reg14p1i4, .relatedProvision, "第（四）项：登记之日起 12 个月内未备案首只私募基金。"⟩,
        ⟨reg14p1i5, .relatedProvision, "第（五）项：全部清算后 12 个月内未备案新的私募基金。"⟩]
      conclusion := "超过 12 个月且 12 个月内未备案相应基金的，属于应注销登记的情形；满 12 个月时仍在期间内；全部清算状态未定时保留未定。"
      assumptions := ["“12 个月内”按含第 12 个月末理解；经过月数由外部核定。"]
      externalFacts := ["登记或清算完毕后经过的月数、12 个月内是否备案首只或新基金、是否全部清算。"]
      scopeNote := "只判断第（四）、（五）项情形是否出现，不处理注销前通知清算或转移职责的程序。" }
    (noFirstFundWithinYear, noNewFundAfterLiquidation)

theorem noFirstFundWithinYear_iff (m : Nat) (f : FactStatus) :
    noFirstFundWithinYear m f = .established ↔ 12 < m ∧ f = .negated := by
  unfold noFirstFundWithinYear
  cases f <;> by_cases h : 12 < m <;>
    simp [h, FactStatus.not, FactStatus.and, FactStatus.ofBool]

/-- 满 12 个月时仍在期间之内，超过 12 个月才触发第（四）项。 -/
theorem twelve_month_boundary :
    noFirstFundWithinYear 12 .negated = .negated ∧ noFirstFundWithinYear 13 .negated = .established ∧
    noFirstFundWithinYear 13 .established = .negated := by
  decide

theorem first_fund_unknown (m : Nat) (h : 12 < m) :
    noFirstFundWithinYear m .undetermined = .undetermined := by
  simp [noFirstFundWithinYear, FactStatus.not, FactStatus.and, FactStatus.ofBool, h]

theorem noNewFundAfterLiquidation_iff (allLiq : FactStatus) (m : Nat) (f : FactStatus) :
    noNewFundAfterLiquidation allLiq m f = .established ↔
      allLiq = .established ∧ 12 < m ∧ f = .negated := by
  unfold noNewFundAfterLiquidation
  cases allLiq <;> cases f <;> by_cases h : 12 < m <;>
    simp [h, FactStatus.not, FactStatus.and, FactStatus.ofBool]

/-- 满 12 个月时仍在期间之内，全部清算且超过 12 个月未备案新基金才触发第（五）项。 -/
theorem liquidation_twelve_month_boundary :
    noNewFundAfterLiquidation .established 12 .negated = .negated ∧
    noNewFundAfterLiquidation .established 13 .negated = .established ∧
    noNewFundAfterLiquidation .established 13 .established = .negated := by
  decide

theorem liquidation_requires_all (n : Nat) (b : FactStatus) :
    noNewFundAfterLiquidation .negated n b = .negated := by
  rfl

/-- 全部清算事实未定时，无论经过月数和备案状态如何，整体判断保留未定。 -/
theorem liquidation_unknown_preserved (m : Nat) (b : FactStatus) :
    noNewFundAfterLiquidation .undetermined m b = .undetermined := by
  rfl

/-- 全部清算且超过 12 个月时，若 12 个月内是否备案新基金未定，判断保留未定。 -/
theorem new_fund_unknown_after_liquidation (m : Nat) (h : 12 < m) :
    noNewFundAfterLiquidation .established m .undetermined = .undetermined := by
  simp [noNewFundAfterLiquidation, FactStatus.not, FactStatus.and, FactStatus.ofBool, h]

end CnLaw.Semantics.CivilCommercial.PrivateFunds.RegistrationFiling

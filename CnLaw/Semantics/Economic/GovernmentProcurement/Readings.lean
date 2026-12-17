import CnLaw.Semantics.Economic.GovernmentProcurement.Abandon.Gap
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.ContestCore
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Methods

/-!
# 三项待复核的读法

对照同一输入下的不同解释。DisagreeOn 给出分歧见证，不能凭此认定某一解释有权威性。
编号与政府采购复核清单一致。规范版本、原文与相关规则见所引模块的法源绑定。
三项对照的配套依据依次为财政部令第 87 号第 31 条、第 94 号令第 36 条及财库〔2014〕214号第 3 条。
-/
namespace RuleGauge.Readings
open CnLaw.Interpretation

/-- 《中华人民共和国政府采购法》第三十六条的实质响应家数存在口径分歧。
与财政部令第 87 号的品牌规则衔接时，固定三份通过审查的投标和两种品牌。
仅比较单一产品货物的综合评分法，见复核编号 17。 -/
theorem brand_count :
    DisagreeOn (fun x : Abandon.Facts => x.brand31 = .comprehensive ∧ x.filed.length = 3)
      (fun x => Abandon.primary { x with merge := true } = some .fewResponsive)
      (fun x => Abandon.primary { x with merge := false } = some .fewResponsive) := by
  let x : Abandon.Facts := { Abandon.base with
    filed := [⟨1,1,true,true,50⟩, ⟨2,1,true,true,60⟩, ⟨3,2,true,true,50⟩] }
  refine ⟨x, ⟨rfl, rfl⟩, .inl ⟨Abandon.brand_merge_gap.1, ?_⟩⟩
  intro impossible
  cases Abandon.brand_merge_gap.2.1.symm.trans impossible

open Formal.ContestCore in
/-- 《中华人民共和国政府采购法实施条例》第六十八条第八项的警告条件存在口径分歧。
与财政部令第 94 号的答复规则对照，固定超过答复期、无答复、无合理说明、情节不严重，见复核编号 52。
两条路径均明确给出结果，排除把待查当作不警告。 -/
theorem warning_for_silence :
    let days := List.replicate 30 true
    DisagreeOn (fun d : Nat => 7 < d ∧ d < days.length)
      (fun d => unansweredWarn days 0 d none false false .reg68 = some true)
      (fun d => unansweredWarn days 0 d none false false .order36 = some true) := by
  have noWarning : unansweredWarn (List.replicate 30 true) 0 20 none false false .order36 = some false := by decide
  exact ⟨20, by decide, .inl ⟨by decide, fun h => by cases noWarning.symm.trans h⟩⟩

/-- 《中华人民共和国政府采购法实施条例》第二十五条所列工程采购方式存在口径分歧。
对照财库〔2014〕214号，讨论依法无须招标的工程，见复核编号 124。此处只比较能否列为备选方式，不推定项目满足各项资格条件。 -/
theorem works_consultation (g : Route.Grounds) :
    DisagreeOn (fun d : Nat => Route.gprStart ≤ d)
      (fun _ => Route.worksBasis false .consultation = .consultationMeasure)
      (fun d => Route.worksRoute d false g .consultation = some true) := by
  obtain ⟨h, h'⟩ := Route.works_consultation_conflict Route.gprStart (Nat.le_refl _) g .pending
  exact ⟨Route.gprStart, Nat.le_refl _, .inl ⟨h, fun yes => by cases h'.symm.trans yes⟩⟩

end RuleGauge.Readings

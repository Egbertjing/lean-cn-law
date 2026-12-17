import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 环境保护税的直接排放、集中处理与损害责任
《中华人民共和国环境保护税法》2025-10-28 第二次修正。
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193032/content.html

以一个主体的一笔相应污染物为单位。上游交付和处理场所排出是两笔事实。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDischarge
open CnLaw CnLaw.Organization

@[legal_source] def directSource : LawSource.SourceText :=
  ⟨⟨.registered "cn_05_049", "2025-10-28", 2, "1"⟩,
    "在中华人民共和国领域和中华人民共和国管辖的其他海域，直接向环境排放应税污染物的企业事业单位和其他生产经营者为环境保护税的纳税人，应当依照本法规定缴纳环境保护税。"⟩

@[legal_model] def taxpayer : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := directSource
     methods := [.literal]
     conclusion := "在法定地域直接向环境排放应税污染物的法定主体具有纳税人身份。"
     scopeNote := "限已确定为应税污染物的排放。身份成立后还须另核减免。"
     externalFacts := ["法定地域、企业事业单位或其他生产经营者身份、经第四条等规定核定的直接排放事实。"] },
   fun territory operator direct => territory.and (operator.and direct)⟩

theorem taxpayer_iff (t o d : FactStatus) :
    taxpayer.expected t o d = .established ↔
      t = .established ∧ o = .established ∧ d = .established := by
  simp only [taxpayer, FactStatus.and_eq_established_iff]

theorem directly_discharged_outside (o : FactStatus) :
    taxpayer.expected .negated o .established = .negated := by
  rfl

@[legal_source] def exceptions : LawSource.SourceText :=
  ⟨⟨.registered "cn_05_049", "2025-10-28", 4, "1"⟩,
    "有下列情形之一的，不属于直接向环境排放污染物，不缴纳相应污染物的环境保护税："⟩

@[legal_model] def indirect : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := exceptions
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_05_049", "2025-10-28", 4, "1.1"⟩,
          "（一）企业事业单位和其他生产经营者向依法设立的污水集中处理、生活垃圾集中处理场所排放应税污染物的；"⟩, .relatedProvision, "向法定场所排放的分支。"⟩,
       ⟨⟨⟨.registered "cn_05_049", "2025-10-28", 4, "1.2"⟩,
          "（二）企业事业单位和其他生产经营者在符合国家和地方环境保护标准的设施、场所贮存或者处置固体废物的。"⟩, .relatedProvision, "固体废物贮存或处置的分支。"⟩]
     conclusion := "任一分支成立即不属于直接排放，不缴相应污染物的环境保护税。"
     scopeNote := "限本条主体。未命中这两项时仍须另证直接排放。"
     externalFacts := ["是否向第一项依法设立的场所排放应税污染物。",
       "是否贮存或处置固体废物、设施或场所是否符合国家和地方环境保护标准。"] },
   fun delivered stored facility => delivered.or (stored.and facility)⟩

theorem either_route (d s f : FactStatus) :
    indirect.expected d s f = .established ↔
      d = .established ∨ (s = .established ∧ f = .established) := by
  cases d <;> cases s <;> cases f <;> decide

theorem unresolved_storage_site :
    indirect.expected .negated .established .undetermined = .undetermined := by
  rfl

@[legal_model] def improperHandling : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_049", "2025-10-28", 5, "2"⟩,
       "企业事业单位和其他生产经营者贮存或者处置固体废物不符合国家和地方环境保护标准的，应当缴纳环境保护税。"⟩
     methods := [.literal]
     conclusion := "固体废物贮存或处置不合标准时触发本款缴税规定。"
     scopeNote := "限本款主体。操作是否合规与设施本身是否合标分开举证。"
     externalFacts := ["是否贮存或处置固体废物、该行为是否符合国家和地方环境保护标准。"] },
   fun handling compliant => handling.and compliant.not⟩

theorem improper_iff (h c : FactStatus) :
    improperHandling.expected h c = .established ↔
      h = .established ∧ c = .negated := by
  cases h <;> cases c <;> decide

theorem unresolved_handling :
    improperHandling.expected .established .undetermined = .undetermined := by
  rfl

/-- 仅比较依法设立的城乡污水、生活垃圾集中处理场所排放相应应税污染物的两条路径。 -/
@[legal_model] structure OutletResult where
  excessDuty : FactStatus
  temporaryRelief : FactStatus

@[legal_model] def outlet : LegalModel (FactStatus → FactStatus → Option Ordering → OutletResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_049", "2025-10-28", 5, "1"⟩,
       "依法设立的城乡污水集中处理、生活垃圾集中处理场所超过国家和地方规定的排放标准向环境排放应税污染物的，应当缴纳环境保护税。"⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_05_049", "2025-10-28", 12, "1"⟩,
          "下列情形，暂予免征环境保护税："⟩, .relatedProvision, "暂免的法律效果。"⟩,
       ⟨⟨⟨.registered "cn_05_049", "2025-10-28", 12, "1.3"⟩,
          "（三）依法设立的城乡污水集中处理、生活垃圾集中处理场所排放相应应税污染物，不超过国家和地方规定的排放标准的；"⟩, .relatedProvision, "限相应污染物且不超过标准。"⟩]
     conclusion := "处理场所向环境排放相应应税污染物，超过标准触发第五条第一款，不超过则按第十二条第一款第三项暂免。"
     scopeNote := "限向环境排放相应污染物的比较。其他污染物或其他场所另核一般规则。"
     externalFacts := ["是否依法设立并属于两条所指场所、是否向环境排放相应应税污染物。",
       "按适用国家和地方规定核定的排放比较结果，缺证或未决用 none。"] },
   fun qualified released comparison =>
     let applicable := qualified.and released
     let over : FactStatus := match comparison with
       | some .gt => .established
       | some .lt | some .eq => .negated
       | none => .undetermined
     ⟨applicable.and over, applicable.and over.not⟩⟩

theorem excess_iff (q r : FactStatus) (c : Option Ordering) :
    (outlet.expected q r c).excessDuty = .established ↔
      (q = .established ∧ r = .established) ∧ c = some .gt := by
  simp only [outlet, FactStatus.and_eq_established_iff]
  cases c with
  | none => simp
  | some k => cases k <;> simp

theorem different_operators (s f : FactStatus) :
    indirect.expected .established s f = .established ∧
    (outlet.expected .established .established (some .gt)).excessDuty = .established := by
  exact ⟨rfl, rfl⟩

theorem relief_iff (q r : FactStatus) (c : Option Ordering) :
    (outlet.expected q r c).temporaryRelief = .established ↔
      (q = .established ∧ r = .established) ∧ (c = some .lt ∨ c = some .eq) := by
  simp only [outlet, FactStatus.and_eq_established_iff]
  cases c with
  | none => simp [FactStatus.not]
  | some k => cases k <;> simp [FactStatus.not]

theorem exclusive (q r : FactStatus) (c : Option Ordering)
    (h : (outlet.expected q r c).temporaryRelief = .established) :
    (outlet.expected q r c).excessDuty = .negated := by
  obtain ⟨⟨rfl, rfl⟩, rfl | rfl⟩ := (relief_iff q r c).mp h <;> rfl

theorem at_limit :
    (outlet.expected .established .established (some .eq)).temporaryRelief = .established ∧
    (outlet.expected .established .established (some .eq)).excessDuty = .negated := by
  exact ⟨rfl, rfl⟩

theorem missing_comparison :
    (outlet.expected .established .established none).temporaryRelief = .undetermined ∧
    (outlet.expected .established .established none).excessDuty = .undetermined := by
  exact ⟨rfl, rfl⟩

@[legal_model] def damageDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_049", "2025-10-28", 26, "1"⟩,
       "直接向环境排放应税污染物的企业事业单位和其他生产经营者，除依照本法规定缴纳环境保护税外，应当对所造成的损害依法承担责任。"⟩
     methods := [.literal]
     supporting := [⟨directSource, .relatedProvision, "本法适用地域和直接排放主体。"⟩]
     conclusion := "直接排放人对所造成的损害另负依法承担责任的义务。"
     scopeNote := "只识别本条责任依据。缴税本身不能排除该依据。"
     externalFacts := ["第二条地域、主体和直接排放事实，损害及其因果关系。"] },
   fun t o d caused => (taxpayer.expected t o d).and caused⟩

theorem damage_iff (t o d c : FactStatus) :
    damageDuty.expected t o d c = .established ↔
      (t = .established ∧ o = .established ∧ d = .established) ∧ c = .established := by
  simp only [damageDuty, FactStatus.and_eq_established_iff, taxpayer_iff]

theorem causal_link_pending :
    taxpayer.expected .established .established .established = .established ∧
    damageDuty.expected .established .established .established .undetermined = .undetermined := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDischarge

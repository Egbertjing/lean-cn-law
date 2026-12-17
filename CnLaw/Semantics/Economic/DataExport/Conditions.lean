import CnLaw.Kernel.Basic
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 个人信息出境条件对照：《网络数据安全管理条例》第三十五条与《个人信息保护法》第三十八条

本模块属于数据合规专题，对照两条规定的个人信息出境条件，证明：个保法第三十八条第一款所列
条件在条例第三十五条中都有对应项；条例第三十五条第四至七项是条例新增列出的条件；
在“其他条件”一项不吸收这些新增条件的读法下，两份清单的差别恰好是这四项；
而在将条例第四至七项视为个保法第三十八条第一款第四项“行政法规规定的其他条件”的吸收读法下，
两份清单一致。两种合法候选解释通过 `CnLaw.Interpretation`（`Candidate` / `DisagreeOn`）
与显式 `LegalModel` 并列建模，不预设法学裁断。

规范依据（官方文本逐字核对）：
1. 《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，已入库 `network_data_security_regulation`）第三十五条；
2. 《个人信息保护法》（2021-11-01 施行，`cn_05_064`）第三十八条第一款。

模型范围边界：不处理国际条约（条例第三十六条、个保法第三十八条第二款）、告知和单独同意。

零 sorry、零 native_decide、零自定义公理。
-/

namespace CnLaw.Semantics.DataExport.Conditions

open CnLaw

/-- 一次向境外提供个人信息所具备的条件。各项是否成立由外部认定。 -/
@[legal_model] structure Grounds where
  /-- 通过国家网信部门组织的数据出境安全评估（条例第三十五条第一项、个保法第三十八条第一款第一项）。 -/
  assessment : Bool
  /-- 经专业机构进行个人信息保护认证（条例第二项、个保法第二项）。 -/
  certification : Bool
  /-- 符合个人信息出境标准合同的规定（条例第三项、个保法第三项）。 -/
  standardContract : Bool
  /-- 订立、履行个人作为一方当事人的合同所确需（条例第四项）。 -/
  contractNeeded : Bool
  /-- 跨境人力资源管理所确需（条例第五项）。 -/
  hrNeeded : Bool
  /-- 履行法定职责或者法定义务所确需（条例第六项）。 -/
  legalDuty : Bool
  /-- 紧急情况下保护自然人生命健康和财产安全所确需（条例第七项）。 -/
  emergency : Bool
  /-- 法律、行政法规或者国家网信部门规定的其他条件，按个保法第三十八条第一款第四项本身的范围认定。 -/
  otherCondition : Bool
  deriving DecidableEq, Repr

/-- 个保法第三十八条第一款：四项条件之一（字面清单读法）。 -/
@[legal_model] def piplPermits (g : Grounds) : Bool :=
  g.assessment || g.certification || g.standardContract || g.otherCondition

/-- 条例第三十五条第四至七项所列条件之一。 -/
@[legal_model] def regulationAdded (g : Grounds) : Bool :=
  g.contractNeeded || g.hrNeeded || g.legalDuty || g.emergency

/-- 条例第三十五条：八项条件之一。 -/
@[legal_model] def regulationPermits (g : Grounds) : Bool :=
  piplPermits g || regulationAdded g

/-- 吸收读法：若把条例第四至七项视为个保法第三十八条第一款第四项“行政法规规定的其他条件”，
则个保法清单相应吸收 `regulationAdded`。 -/
@[legal_model] def piplPermitsAbsorbing (g : Grounds) : Bool :=
  piplPermits g || regulationAdded g

/-- 条例第三十五条。 -/
@[legal_source] def srcReg35 : LawSource.SourceText where
  provision := ⟨.registered "network_data_security_regulation", "2024-09-24", ArticleId.ordinary 35, "1"⟩
  quotation := "第三十五条　符合下列条件之一的，网络数据处理者可以向境外提供个人信息：\n（一）通过国家网信部门组织的数据出境安全评估；\n（二）按照国家网信部门的规定经专业机构进行个人信息保护认证；\n（三）符合国家网信部门制定的关于个人信息出境标准合同的规定；\n（四）为订立、履行个人作为一方当事人的合同，确需向境外提供个人信息；\n（五）按照依法制定的劳动规章制度和依法签订的集体合同实施跨境人力资源管理，确需向境外提供员工个人信息；\n（六）为履行法定职责或者法定义务，确需向境外提供个人信息；\n（七）紧急情况下为保护自然人的生命健康和财产安全，确需向境外提供个人信息；\n（八）法律、行政法规或者国家网信部门规定的其他条件。"

/-- 个保法第三十八条第一款。 -/
@[legal_source] def srcPipl38 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_064", "2021-11-01", ArticleId.ordinary 38, "1"⟩
  quotation := "第三十八条 个人信息处理者因业务等需要，确需向中华人民共和国境外提供个人信息的，应当具备下列条件之一：\n（一）依照本法第四十条的规定通过国家网信部门组织的安全评估；\n（二）按照国家网信部门的规定经专业机构进行个人信息保护认证；\n（三）按照国家网信部门制定的标准合同与境外接收方订立合同，约定双方的权利和义务；\n（四）法律、行政法规或者国家网信部门规定的其他条件。"

/-- 条例第三十五条的出境条件清单。 -/
@[legal_model] def regulationRule : LegalModel (Grounds → Bool) :=
  ⟨{ source := srcReg35
     methods := [.literal, .systematic]
     supporting := [⟨srcPipl38, .companionNorm, "个保法第三十八条第一款列出安全评估、认证、标准合同和其他条件四项。"⟩]
     conclusion := "符合八项条件之一的，网络数据处理者可以向境外提供个人信息；第一至三项为评估、认证、标准合同，第四至七项为合同所确需、跨境人力资源管理所确需、履行法定职责或者法定义务所确需、紧急情况，第八项为其他条件。"
     assumptions := ["各项条件是否成立由外部认定。", "第八项“其他条件”是否包含第四至七项所列情形，不在本模型中预先决定。"]
     scopeNote := "只对照出境条件清单，不处理国际条约（条例第三十六条、个保法第三十八条第二款）、告知和单独同意。"
     externalFacts := ["各项出境条件是否成立。"] },
   regulationPermits⟩

/-- 个保法第三十八条第一款的出境条件清单（字面非吸收读法）。 -/
@[legal_model] def piplRule : LegalModel (Grounds → Bool) :=
  ⟨{ source := srcPipl38
     methods := [.literal, .systematic]
     supporting := [⟨srcReg35, .companionNorm, "条例第三十五条在评估、认证、标准合同之外另列四项条件。"⟩]
     conclusion := "确需向境外提供个人信息的，应当具备安全评估、认证、标准合同或者法律、行政法规或者国家网信部门规定的其他条件之一。"
     assumptions := ["各项条件是否成立由外部认定。"]
     scopeNote := "只对照第一款字面四项条件清单。"
     externalFacts := ["各项出境条件是否成立。"] },
   piplPermits⟩

/-- 个保法第三十八条第一款的出境条件清单（吸收条例第四至七项的竞争解释读法）。 -/
@[legal_model] def piplAbsorbingRule : LegalModel (Grounds → Bool) :=
  ⟨{ source := srcPipl38
     methods := [.systematic]
     supporting := [⟨srcReg35, .companionNorm, "条例属于行政法规，其第三十五条第四至七项可被解释为落入个保法第三十八条第一款第四项“行政法规规定的其他条件”。"⟩]
     conclusion := "在把条例第三十五条第四至七项解释为个保法第三十八条第一款第四项所称“行政法规规定的其他条件”时，两份清单对所有情形给出相同判定。"
     assumptions := ["各项条件是否成立由外部认定。", "该吸收读法仅与字面读法并列呈现，是否与 2024 年规定第五条一致交由法学复核。"]
     scopeNote := "对照个保法第三十八条第一款第四项的体系吸收解释。"
     externalFacts := ["各项出境条件是否成立。"] },
   piplPermitsAbsorbing⟩

/-- 字面非吸收候选解释：仅按个保法第三十八条第一款字面四项判定。 -/
@[legal_model] def piplLiteralCandidate : Interpretation.Candidate Grounds where
  id := "pipl-art38-literal"
  provisionId := "cn_05_064:2021-11-01:38.1"
  methods := [.literal]
  basis :=
    { kind := .statutoryText
      sourceTitle := "《中华人民共和国个人信息保护法》第三十八条第一款"
      effectiveDate := some 20211101
      scopeNote := "按第三十八条第一款字面四项清单判定，不预设第四项自动吸收条例第三十五条第四至七项。" }
  status := .admissibleOpen
  applies := fun _ => True
  holds := fun g => piplPermits g = true

/-- 体系吸收候选解释：将条例第三十五条第四至七项纳入个保法第三十八条第一款第四项“行政法规规定的其他条件”。 -/
@[legal_model] def piplAbsorbingCandidate : Interpretation.Candidate Grounds where
  id := "pipl-art38-absorbing-reg35"
  provisionId := "cn_05_064:2021-11-01:38.1"
  methods := [.systematic]
  basis :=
    { kind := .adminRegulation
      sourceTitle := "《网络数据安全管理条例》第三十五条衔接《个人信息保护法》第三十八条第一款第四项"
      documentNumber := "国务院令第790号"
      effectiveDate := some 20250101
      scopeNote := "将条例第三十五条第四至七项解释为个保法第三十八条第一款第四项“行政法规规定的其他条件”。" }
  status := .admissibleOpen
  applies := fun _ => True
  holds := fun g => piplPermitsAbsorbing g = true

/-- 并列呈现的两种合法候选解释。 -/
@[legal_model] def piplReadingCandidates (_ : Grounds) :
    List (Interpretation.Candidate Grounds) :=
  [piplLiteralCandidate, piplAbsorbingCandidate]

/-- 多解释核验绑定模型：并列记录字面清单与吸收读法两项候选解释。 -/
@[legal_model] def piplInterpretationModel :
    LegalModel (Grounds → List (Interpretation.Candidate Grounds)) :=
  ⟨{ source := srcPipl38
     methods := [.literal, .systematic]
     supporting := [⟨srcReg35, .companionNorm, "条例第三十五条在评估、认证、标准合同之外另列四项条件，引发与个保法第三十八条第一款第四项是否吸收的两种合法解释。"⟩]
     conclusion := "字面读法与吸收读法作为两个开放候选解释并列呈现，在仅具备条例第四至七项之一时发生分歧。"
     assumptions := ["两种解释均具成文法理依据，本模型不在两种候选之间预设单一裁断。"]
     scopeNote := "对照个保法第三十八条第一款与条例第三十五条第四至七项的解释分歧。"
     externalFacts := ["各项出境条件是否成立。"] },
   piplReadingCandidates⟩

/-! ## 包含与差别 -/

/-- 包含：满足个保法第三十八条第一款条件的，也满足条例第三十五条的条件。 -/
theorem pipl_subset_regulation (g : Grounds) (h : piplRule.expected g = true) :
    regulationRule.expected g = true := by
  simp only [piplRule, regulationRule] at *
  simp [regulationPermits, h]

/-- 条例新增列出的四项条件之一成立，而个保法四项均不成立时，条例允许而个保法字面清单不允许。 -/
theorem added_ground_only_regulation (g : Grounds) (ha : regulationAdded g = true)
    (hp : piplRule.expected g = false) :
    regulationRule.expected g = true ∧ piplRule.expected g = false := by
  refine ⟨?_, hp⟩
  simp only [regulationRule]
  simp only [regulationPermits, regulationAdded, Bool.or_eq_true] at *
  grind

/-- 差别刻画：条例允许而个保法字面清单不允许，当且仅当条例第四至七项之一成立且个保法四项均不成立。 -/
theorem difference_iff (g : Grounds) :
    (regulationRule.expected g = true ∧ piplRule.expected g = false) ↔
      regulationAdded g = true ∧ piplRule.expected g = false := by
  simp only [regulationRule, piplRule]
  simp only [regulationPermits, piplPermits, regulationAdded, Bool.or_eq_true]
  cases g.assessment <;> cases g.certification <;> cases g.standardContract <;>
    cases g.otherCondition <;> cases g.contractNeeded <;> cases g.hrNeeded <;>
    cases g.legalDuty <;> cases g.emergency <;> simp

/-- 一致性：两份字面清单结论不同的情形，只可能是条例允许而个保法字面清单不允许。 -/
theorem disagreement_one_direction (g : Grounds) (h : regulationRule.expected g ≠ piplRule.expected g) :
    regulationRule.expected g = true ∧ piplRule.expected g = false := by
  have := pipl_subset_regulation g
  cases hr : regulationRule.expected g <;> cases hp : piplRule.expected g <;> simp_all

/-! ## 竞争解释：吸收读法与多解释分歧 -/

/-- 吸收读法下，个保法与条例两份清单对所有输入情形完全一致。 -/
theorem absorbing_reading_agrees (g : Grounds) :
    piplAbsorbingRule.expected g = regulationRule.expected g := by
  simp only [piplAbsorbingRule, regulationRule]
  simp [piplPermitsAbsorbing, regulationPermits, regulationAdded]

/-- 在仅具备条例新增四项条件之一的情形下，字面读法与吸收读法构成可证明的 `DisagreeOn` 分歧。 -/
theorem candidates_disagree_on_added_grounds :
    Interpretation.DisagreeOn
      (fun g => regulationAdded g = true ∧ piplRule.expected g = false)
      piplLiteralCandidate.holds piplAbsorbingCandidate.holds ∧
    piplInterpretationModel.expected ⟨false, false, false, false, false, true, false, false⟩ =
      [piplLiteralCandidate, piplAbsorbingCandidate] := by
  refine ⟨⟨⟨false, false, false, false, false, true, false, false⟩, ?_, Or.inr ⟨?_, ?_⟩⟩, rfl⟩
  · decide
  · simp [piplAbsorbingCandidate, piplPermitsAbsorbing, regulationAdded]
  · simp [piplLiteralCandidate, piplPermits]

/-! ## 算例 -/

@[legal_auxiliary "算例的基准输入，无独立规则。"] private def none_ : Grounds :=
  ⟨false, false, false, false, false, false, false, false⟩

/-- 仅为履行法定职责所确需：条例第六项允许，个保法字面清单本身未列，吸收读法下允许。 -/
example : regulationRule.expected { none_ with legalDuty := true } = true ∧
    piplRule.expected { none_ with legalDuty := true } = false ∧
    piplAbsorbingRule.expected { none_ with legalDuty := true } = true := by decide

/-- 通过安全评估：两份清单都允许。 -/
example : regulationRule.expected { none_ with assessment := true } = true ∧
    piplRule.expected { none_ with assessment := true } = true := by decide

/-- 八项均不具备：两份清单都不允许。 -/
example : regulationRule.expected none_ = false ∧ piplRule.expected none_ = false := by decide

end CnLaw.Semantics.DataExport.Conditions

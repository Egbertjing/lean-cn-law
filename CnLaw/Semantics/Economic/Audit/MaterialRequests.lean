import CnLaw.Semantics.Economic.Audit.Organization
import CnLaw.Kernel.Organization

/-!
# 审计资料重复索取限制、核实配合与责令改正
《中华人民共和国审计法》2021-10-23 修正，2022-01-01 施行。
https://www.audit.gov.cn/n10018889/n10137162/n10137201/c10191187/content.html

审计法第34、35、36、47条。按同一机关、被审计单位、审计需要与资料项核定。审计管辖、程序、资料与审计事项的关联等其余适用条件外部核定。系统检查限信息系统分支。独立的不实、不完整及阻碍事实须另证，不判断警告或拒不改正的责任。
-/

namespace CnLaw.Semantics.Economic.Audit.MaterialRequests
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的条件，供下列法定替代路径使用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "只有反面事实明确成立，才可排除相应例外"]
private theorem absent (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 按拟要求提供的同一项资料和同一审计需要核对，电子载体不改变资料类型。 -/
@[legal_model] structure Material where
  financialOrAccounting : FactStatus
  operationsOrManagement : FactStatus
  linkedToReceiptsOrSpending : FactStatus
  fromPublicSystems : FactStatus
  sufficient : FactStatus
  repeated : FactStatus

@[legal_model] def withinScope :
    LegalModel (Material → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 34 "1"
        "审计机关有权要求被审计单位按照审计机关的规定提供财务、会计资料以及与财政收支、财务收支有关的业务、管理等资料，包括电子数据和有关文档。"
     methods := [.literal]
     conclusion := "财务会计资料纳入本款，业务管理等资料另核与财政收支或财务收支的联系。"
     scopeNote := "只核资料种类。相关电子数据及文档按内容归类，电子形式本身不扩张范围。"
     externalFacts := ["财务或会计资料的认定，业务、管理等资料的性质及其收支关联。"] },
   fun x => x.financialOrAccounting.or (x.operationsOrManagement.and x.linkedToReceiptsOrSpending)⟩

theorem scope_iff (x : Material) :
    withinScope.expected x = .established ↔
    x.financialOrAccounting = .established ∨
    x.operationsOrManagement = .established ∧ x.linkedToReceiptsOrSpending = .established := by
  simp only [withinScope, either, FactStatus.and_eq_established_iff]

theorem management_link (sufficient repeated fromSystem link : FactStatus) :
    withinScope.expected ⟨.negated, .established, link, fromSystem, sufficient, repeated⟩ = link := by
  cases link <;> rfl

@[legal_model] def duplicateBar :
    LegalModel (Material → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 35 "2"
        "审计机关通过政务信息系统和数据共享平台取得的电子数据等资料能够满足需要的，不得要求被审计单位重复提供。"
     methods := [.literal]
     supporting := [⟨auditFamily.source .amended2021 35 "1"
        "国家政务信息系统和数据共享平台应当按照规定向审计机关开放。", .relatedProvision, "开放义务与实际取得资料相区分。"⟩]
     conclusion := "通过法定渠道取得的资料满足需要，且拟要求被审计单位重复提供时，命中本款禁止。"
     scopeNote := "按实际取得资料的范围逐项比对。尚未取得资料不能只凭系统开放认定已经满足需要。"
     externalFacts := ["资料是否通过本款所称政务信息系统和数据共享平台取得，能否满足本次需要，是否要求重复提供同项资料。"] },
   fun x => x.fromPublicSystems.and (x.sufficient.and x.repeated)⟩

theorem bar_iff (x : Material) :
    duplicateBar.expected x = .established ↔
    x.fromPublicSystems = .established ∧ x.sufficient = .established ∧ x.repeated = .established := by
  simp only [duplicateBar, FactStatus.and_eq_established_iff]

theorem access_alone (s r : FactStatus) :
    duplicateBar.expected ⟨.established, .negated, .negated, .negated, s, r⟩ = .negated := rfl

@[legal_model] def requestGround :
    LegalModel (Material → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 34 "1"
        "审计机关有权要求被审计单位按照审计机关的规定提供财务、会计资料以及与财政收支、财务收支有关的业务、管理等资料，包括电子数据和有关文档。被审计单位不得拒绝、拖延、谎报。"
     methods := [.literal, .systematic]
     supporting := [⟨auditFamily.source .amended2021 35 "2"
        "审计机关通过政务信息系统和数据共享平台取得的电子数据等资料能够满足需要的，不得要求被审计单位重复提供。", .relatedProvision, "资料取得后的重复要求限制。"⟩]
     conclusion := "按本款要求提供的资料须在范围内，并排除第三十五条第二款的重复要求禁止。"
     scopeNote := "限审计机关依规定向被审计单位提出的拟议要求。只核列明两项条件，不推断全部程序均合法。"
     externalFacts := ["资料种类、收支关联、法定渠道取得、需求满足及重复要求事实。"] },
   fun x => (withinScope.expected x).and (duplicateBar.expected x).not⟩

theorem request_iff (x : Material) :
    requestGround.expected x = .established ↔
    withinScope.expected x = .established ∧ duplicateBar.expected x = .negated := by
  simp only [requestGround, FactStatus.and_eq_established_iff, absent]

theorem in_scope_repeat (s : FactStatus) :
    requestGround.expected ⟨.established, .negated, .negated, .established, s, .established⟩ =
    s.not := by
  cases s <;> rfl

theorem fresh_material (a b : FactStatus) :
    requestGround.expected ⟨.established, .negated, .negated, a, b, .negated⟩ = .established := by
  cases a <;> cases b <;> rfl

@[legal_model] def cooperation :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 34 "3"
        "审计机关对取得的电子数据等资料进行综合分析，需要向被审计单位核实有关情况的，被审计单位应当予以配合。"
     methods := [.literal]
     conclusion := "综合分析已取得的资料且需向被审计单位核实情况时，该单位须配合。"
     scopeNote := "核对事实与要求重复提供资料分别判断。不得以核实名义绕过重复提供限制。"
     externalFacts := ["是否对所得电子数据等资料进行综合分析，是否需向被审计单位核实有关情况。"] },
   fun analysis needed => analysis.and needed⟩

theorem cooperation_iff (a n : FactStatus) :
    cooperation.expected a n = .established ↔ a = .established ∧ n = .established :=
  FactStatus.and_eq_established_iff _ _

theorem verify_without_resubmission (x : Material) (h : duplicateBar.expected x = .established) :
    requestGround.expected x = .negated ∧
    cooperation.expected .established .established = .established := by
  simp only [requestGround, h]
  cases withinScope.expected x <;> exact ⟨rfl, rfl⟩

/-- 单独核信息系统检查，不将资料提供的规则用于该检查。 -/
@[legal_model] def systemInspection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 36 "1"
        "审计机关进行审计时，有权检查被审计单位的财务、会计资料以及与财政收支、财务收支有关的业务、管理等资料和资产，有权检查被审计单位信息系统的安全性、可靠性、经济性，被审计单位不得拒绝。"
     methods := [.literal]
     conclusion := "进行审计时，对被审计单位信息系统的安全性、可靠性、经济性均有检查权。"
     scopeNote := "仅限信息系统检查分支。输入为本次检查的对象属性，任一项成立即可落入列明范围。"
     externalFacts := ["是否正在进行审计，拟检查是否针对被审计单位系统的安全性、可靠性或经济性。"] },
   fun auditing security reliability economy => auditing.and (security.or (reliability.or economy))⟩

theorem inspection_iff (a s r e : FactStatus) :
    systemInspection.expected a s r e = .established ↔
    a = .established ∧ (s = .established ∨ r = .established ∨ e = .established) := by
  simp only [systemInspection, FactStatus.and_eq_established_iff, either]

theorem economy_alone (a : FactStatus) :
    systemInspection.expected a .negated .negated .established = a := by
  cases a <;> rfl

/-- 仅就已经核实的合法要求考察单位的拒绝或拖延，其他分支独立核验。 -/
@[legal_model] structure Conduct where
  refused : FactStatus
  delayed : FactStatus
  untrue : FactStatus
  incomplete : FactStatus
  obstructed : FactStatus

@[legal_model] def correction :
    LegalModel (Material → Conduct → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 47 "1"
        "被审计单位违反本法规定，拒绝、拖延提供与审计事项有关的资料的，或者提供的资料不真实、不完整的，或者拒绝、阻碍检查、调查、核实有关情况的，由审计机关责令改正，可以通报批评，给予警告；拒不改正的，依法追究法律责任。"
     methods := [.literal, .systematic]
     supporting := [⟨auditFamily.source .amended2021 34 "1"
        "审计机关有权要求被审计单位按照审计机关的规定提供财务、会计资料以及与财政收支、财务收支有关的业务、管理等资料，包括电子数据和有关文档。被审计单位不得拒绝、拖延、谎报。", .relatedProvision, "提供资料义务的范围。"⟩,
       ⟨auditFamily.source .amended2021 35 "2"
        "审计机关通过政务信息系统和数据共享平台取得的电子数据等资料能够满足需要的，不得要求被审计单位重复提供。", .relatedProvision, "禁止重复索取的限制。"⟩]
     conclusion := "拒绝或拖延提供应提供的资料、已提供资料不真实或不完整、拒绝或阻碍法定检查调查核实，任一路成立均应责令改正。"
     scopeNote := "第一路限与审计事项有关的本次要求且其余法定条件已核实。其他路径须分别核实违反本法的事实。仅论责令改正。"
     externalFacts := ["拒绝或拖延本次提供，其他要件按 requestGround 核定。",
       "已实际提供资料不真实或不完整，拒绝或阻碍依法进行的检查、调查、核实有关情况。"] },
   fun x y =>
     ((requestGround.expected x).and (y.refused.or y.delayed)).or
       (y.untrue.or (y.incomplete.or y.obstructed))⟩

theorem correction_iff (x : Material) (y : Conduct) :
    correction.expected x y = .established ↔
    (requestGround.expected x = .established ∧
      (y.refused = .established ∨ y.delayed = .established)) ∨
    y.untrue = .established ∨ y.incomplete = .established ∨ y.obstructed = .established := by
  simp only [correction, FactStatus.and_eq_established_iff, either]

theorem refused_repeat (x : Material) (h : duplicateBar.expected x = .established) :
    correction.expected x ⟨.established, .negated, .negated, .negated, .negated⟩ = .negated := by
  simp only [correction, (verify_without_resubmission x h).1]
  rfl

theorem obstruction_independent (x : Material) (y : Conduct) :
    correction.expected x { y with obstructed := .established } = .established :=
  (correction_iff ..).mpr (.inr (.inr (.inr rfl)))

end CnLaw.Semantics.Economic.Audit.MaterialRequests

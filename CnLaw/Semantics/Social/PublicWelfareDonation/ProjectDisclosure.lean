import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 公益事业捐赠法工程建设、竣工通报与受赠公开
《中华人民共和国公益事业捐赠法》1999-06-28通过，1999-09-01施行。
https://pjzx.mof.gov.cn/zhengceguiding/201212/t20121225_720768.htm
-/

namespace CnLaw.Semantics.Social.PublicWelfareDonation.ProjectDisclosure
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立当且仅当至少一个分支有肯定证据"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_model] structure Project where
  agreement : FactStatus
  fundingTerms : FactStatus
  constructionTerms : FactStatus
  managementTerms : FactStatus
  useTerms : FactStatus
  approvalProcedure : FactStatus
  organizedByRecipient : FactStatus
  organizedJointly : FactStatus
  qualityMeetsStandard : FactStatus

/-- 签约内容与建设环节分别查验。审批手续和施工组织方式不相互替代。 -/
@[legal_model] structure ProjectCheck where
  contract : FactStatus
  execution : FactStatus

@[legal_model] def projectCheck : LegalModel (Project → ProjectCheck) :=
  ⟨{ source := ⟨⟨.registered "cn_06_014", "1999-09-01", 13, "1"⟩,
        "捐赠人捐赠财产兴建公益事业工程项目，应当与受赠人订立捐赠协议，对工程项目的资金、建设、管理和使用作出约定。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_06_014", "1999-09-01", 13, "2"⟩,
        "捐赠的公益事业工程项目由受赠单位按照国家有关规定办理项目审批手续，并组织施工或者由受赠人和捐赠人共同组织施工。工程质量应当符合国家质量标准。"⟩, .relatedProvision, "审批手续、施工组织方式和国家质量标准。"⟩]
     conclusion := "捐建工程必须订立协议且约定四项内容。建设环节核受赠单位办理审批、单独或与捐赠人共同组织施工及工程质量。"
     scopeNote := "限捐赠财产兴建公益事业工程项目。建设环节按已施工项目核验，不从缺项推断协议无效。"
     externalFacts := ["协议及资金、建设、管理、使用条款是否具备。",
       "受赠单位是否按规定办理项目审批手续，施工组织方式和工程质量是否符合要求。"] },
   fun p =>
     ⟨p.agreement.and (p.fundingTerms.and
       (p.constructionTerms.and (p.managementTerms.and p.useTerms))),
      p.approvalProcedure.and
        ((p.organizedByRecipient.or p.organizedJointly).and p.qualityMeetsStandard)⟩⟩

theorem contract_iff (p : Project) :
    (projectCheck.expected p).contract = .established ↔
      p.agreement = .established ∧ p.fundingTerms = .established ∧
      p.constructionTerms = .established ∧ p.managementTerms = .established ∧
      p.useTerms = .established := by
  simp only [projectCheck, FactStatus.and_eq_established_iff]

theorem execution_iff (p : Project) :
    (projectCheck.expected p).execution = .established ↔
      p.approvalProcedure = .established ∧
      (p.organizedByRecipient = .established ∨ p.organizedJointly = .established) ∧
      p.qualityMeetsStandard = .established := by
  simp only [projectCheck, FactStatus.and_eq_established_iff, either]

theorem missing_use_terms (p : Project) :
    (projectCheck.expected { p with agreement := .established, useTerms := .negated }).contract =
      .negated := by
  cases p with
  | mk a f c m u b r j q => cases f <;> cases c <;> cases m <;> rfl

theorem joint_organization (p : Project) :
    (projectCheck.expected { p with organizedByRecipient := .negated, organizedJointly := .established }).execution =
      p.approvalProcedure.and p.qualityMeetsStandard := by
  change p.approvalProcedure.and (FactStatus.established.and p.qualityMeetsStandard) = _
  rw [FactStatus.established_and]

theorem donor_alone (p : Project) :
    (projectCheck.expected { p with organizedByRecipient := .negated, organizedJointly := .negated }).execution = .negated := by
  cases p with
  | mk a f c m u b r j q => cases b <;> rfl

/-- 分别记录工程建设、建设资金使用和工程质量验收情况是否向捐赠人通报。 -/
@[legal_model] structure Notice where
  construction : FactStatus
  spending : FactStatus
  acceptance : FactStatus

@[legal_model] def completionGap : LegalModel (FactStatus → Notice → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_014", "1999-09-01", 13, "3"⟩,
        "捐赠的公益事业工程项目竣工后，受赠单位应当将工程建设、建设资金的使用和工程质量验收情况向捐赠人通报。"⟩
     methods := [.literal]
     conclusion := "项目竣工后受赠单位应向捐赠人通报三项情况，缺少任何一项均有缺口。"
     scopeNote := "只在竣工后检查该项通报，不设原文未载的天数。观察时点缺项不直接认定违法迟延。"
     externalFacts := ["是否竣工，三项情况是否分别向捐赠人通报。"] },
   fun completed n => completed.and (n.construction.and (n.spending.and n.acceptance)).not⟩

@[legal_auxiliary "并列的通报项目中任一缺失即可否定完整性"]
private theorem incomplete (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem notice_gap_iff (d : FactStatus) (n : Notice) :
    completionGap.expected d n = .established ↔
      d = .established ∧ (n.construction = .negated ∨ n.spending = .negated ∨
        n.acceptance = .negated) := by
  have absent (a : FactStatus) : a.not = .established ↔ a = .negated := by
    cases a <;> decide
  simp only [completionGap, FactStatus.and_eq_established_iff, absent, incomplete]

theorem missing_acceptance (d : FactStatus) :
    completionGap.expected d ⟨.established, .established, .negated⟩ = d :=
  FactStatus.and_established d

@[legal_model] def governance :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_014", "1999-09-01", 19, "1"⟩,
        "受赠人应当依照国家有关规定，建立健全财务会计制度和受赠财产的使用制度，加强对受赠财产的管理。"⟩
     methods := [.literal]
     conclusion := "财务会计制度和受赠财产使用制度均须建立健全。"
     scopeNote := "只核两项制度建设，不由制度齐备推断具体财产管理充分。"
     externalFacts := ["两项制度是否依照国家有关规定建立健全。"] },
   fun accounts useRules => accounts.and useRules⟩

theorem governance_iff (a u : FactStatus) :
    governance.expected a u = .established ↔
      a = .established ∧ u = .established :=
  FactStatus.and_eq_established_iff a u

@[legal_model] structure Oversight where
  annualReport : FactStatus
  auditPower : FactStatus

@[legal_model] def oversight :
    LegalModel (FactStatus → FactStatus → FactStatus → Oversight) :=
  ⟨{ source := ⟨⟨.registered "cn_06_014", "1999-09-01", 20, "1"⟩,
        "受赠人每年度应当向政府有关部门报告受赠财产的使用、管理情况，接受监督。必要时，政府有关部门可以对其财务进行审计。"⟩
     methods := [.literal]
     conclusion := "年度报告应向政府有关部门说明使用和管理两方面情况。必要时该部门可以开展财务审计。"
     scopeNote := "核同一年度报告内容和审计权限条件。报告缺项不自动认定审计必要，必要也不表示已审计。"
     externalFacts := ["受赠人是否已向政府有关部门报告当年使用、管理情况，财务审计是否必要。"] },
   fun useReport managementReport necessary =>
     ⟨useReport.and managementReport, necessary⟩⟩

theorem annual_report_iff (u m a : FactStatus) :
    (oversight.expected u m a).annualReport = .established ↔
      u = .established ∧ m = .established :=
  FactStatus.and_eq_established_iff u m

theorem audit_independence :
    (oversight.expected .established .negated .undetermined).annualReport = .negated ∧
    (oversight.expected .established .negated .undetermined).auditPower = .undetermined ∧
    (oversight.expected .established .established .established).annualReport = .established ∧
    (oversight.expected .established .established .established).auditPower = .established :=
  ⟨rfl, rfl, rfl, rfl⟩

@[legal_model] def disclosure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_014", "1999-09-01", 22, "1"⟩,
        "受赠人应当公开接受捐赠的情况和受赠财产的使用、管理情况，接受社会监督。"⟩
     methods := [.literal]
     conclusion := "须向社会公开接受捐赠、使用和管理情况。"
     scopeNote := "只核公开范围。向捐赠人通报、向政府有关部门报告不能直接充当公开事实。"
     externalFacts := ["受赠人是否已分别向社会公开接受捐赠、受赠财产使用及管理情况。"] },
   fun receipt usage management => receipt.and (usage.and management)⟩

theorem disclosure_iff (r u m : FactStatus) :
    disclosure.expected r u m = .established ↔
      r = .established ∧ u = .established ∧ m = .established := by
  simp only [disclosure, FactStatus.and_eq_established_iff]

theorem separate_audiences (r a : FactStatus) :
    completionGap.expected .established ⟨.established, .established, .established⟩ = .negated ∧
    (oversight.expected .established .established a).annualReport = .established ∧
    disclosure.expected r .established .established = r :=
  ⟨rfl, rfl, FactStatus.and_established r⟩

theorem publication_alone (a : FactStatus) :
    disclosure.expected .established .established .established = .established ∧
    (oversight.expected .negated .established a).annualReport = .negated ∧
    completionGap.expected .established ⟨.established, .negated, .established⟩ = .established :=
  ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.Social.PublicWelfareDonation.ProjectDisclosure

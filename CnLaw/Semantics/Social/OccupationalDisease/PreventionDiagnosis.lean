import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 职业病防治责任、诊断鉴定与患者保障

本模块覆盖《中华人民共和国职业病防治法》（`cn_06_015`，2018 年 12 月 29 日修正施行）第 5、6、17、26、33、37、43、44、46、48、52、55、56、58、59、60、61、74、77、80、81 条。
只对条文明文规定的预防责任、告知与应急义务、诊断鉴定程序、患者保障和罚则边界作形式化核验；
职业病分类目录、危害程度评价、医疗技术判断以及国务院卫生行政部门另行制定的具体办法，仍留作外部事实或者未定状态。
金额统一以人民币分为整数单位；比例和倍数直接按条文整数计算，不作浮点换算。

状态约定：`FactStatus.established` 表示本条模型结论（义务、权利、禁止性效果或处罚触发条件等）成立；
`negated` 表示该结论因法定条件确定不成立或未触发；`undetermined` 表示关键事实未核实或者需要有权机关裁量。
所有事实条件使用 `FactStatus`，期间与金额使用 `Option Nat`；未核实的输入按强 Kleene 逻辑传播为 `undetermined`。
-/

namespace CnLaw.Semantics.OccupationalDisease

open CnLaw CnLaw.Organization

@[legal_auxiliary "展开三值析取的成立条件，供各条多要件规则共同使用"]
theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 未核实的事实输入保留未定，不折算成成立或否定。 -/
@[legal_auxiliary "统一未核实期间输入的未定返回"]
def withinDays (limit : Nat) (days : Option Nat) : FactStatus :=
  match days with
  | none => .undetermined
  | some d => if d ≤ limit then .established else .negated

@[legal_auxiliary "暴露三十日期限的全称充要条件"]
theorem withinDays_some_iff (limit d : Nat) :
    withinDays limit (some d) = .established ↔ d ≤ limit := by
  unfold withinDays
  by_cases h : d ≤ limit <;> simp [h]

/-- 金额区间检验：上限和下限都含本数；金额未核实时保留未定。 -/
@[legal_auxiliary "统一未核实金额输入的未定返回"]
def bandStatus (amount : Option Nat) (lo hi : Nat) : FactStatus :=
  match amount with
  | none => .undetermined
  | some n => if lo ≤ n ∧ n ≤ hi then .established else .negated

@[legal_auxiliary "暴露闭区间金额边界的全称充要条件"]
theorem bandStatus_some_iff (lo hi n : Nat) :
    bandStatus (some n) lo hi = .established ↔ lo ≤ n ∧ n ≤ hi := by
  unfold bandStatus
  by_cases h : lo ≤ n ∧ n ≤ hi <;> simp [h]

/-! ## 第5条、第6条：用人单位责任与主要负责人全面负责 -/

@[legal_source] def art5p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 5, "1"⟩
  quotation := "用人单位应当建立、健全职业病防治责任制，加强对职业病防治的管理，提高职业病防治水平，对本单位产生的职业病危害承担责任。"

@[legal_source] def art6p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 6, "1"⟩
  quotation := "用人单位的主要负责人对本单位的职业病防治工作全面负责。"

@[legal_model] def unitOwnHazardLiability : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art5p1
     methods := [.literal]
     conclusion := "用人单位对本单位产生的职业病危害承担责任；职业病危害是否由本单位产生未核实时留作未定。"
     scopeNote := "只核验职业病危害是否由本单位产生，以及本条规定的单位责任是否成立；危害来源有争议时留作外部事实。"
     externalFacts := ["相关职业病危害是否由该用人单位产生。"] },
   fun producedByUnit => producedByUnit⟩

@[legal_model] def principalOverallPreventionDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art6p1
     methods := [.literal]
     conclusion := "用人单位的主要负责人对本单位的职业病防治工作全面负责；其他人员不因主要负责人身份落入本条全面负责表述。"
     scopeNote := "只核验主要负责人这一身份对应的全面负责表述；其他人员的具体职责由本法其他条文和单位分工确定。"
     externalFacts := ["核验对象是否为用人单位主要负责人。"] },
   fun isPrincipal => isPrincipal⟩

theorem unit_responsible_for_own_hazard (producedByUnit : FactStatus) :
    unitOwnHazardLiability.expected producedByUnit = .established ↔
      producedByUnit = .established := Iff.rfl

theorem unit_not_responsible_for_unrelated_hazard (producedByUnit : FactStatus) :
    unitOwnHazardLiability.expected producedByUnit = .negated ↔
      producedByUnit = .negated := Iff.rfl

theorem unit_hazard_unknown_propagates :
    unitOwnHazardLiability.expected .undetermined = .undetermined := rfl

theorem principal_overall_prevention_duty (isPrincipal : FactStatus) :
    principalOverallPreventionDuty.expected isPrincipal = .established ↔
      isPrincipal = .established := Iff.rfl

theorem other_staff_not_principal_under_article6 :
    principalOverallPreventionDuty.expected .negated = .negated := rfl

theorem principal_status_unknown_propagates :
    principalOverallPreventionDuty.expected .undetermined = .undetermined := rfl

/-! ## 第17条：建设项目职业病危害预评价与放射性项目审核 -/

@[legal_source] def art17p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 17, "1"⟩
  quotation := "新建、扩建、改建建设项目和技术改造、技术引进项目（以下统称建设项目）可能产生职业病危害的，建设单位在可行性论证阶段应当进行职业病危害预评价。"

@[legal_source] def art17p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 17, "2"⟩
  quotation := "医疗机构建设项目可能产生放射性职业病危害的，建设单位应当向卫生行政部门提交放射性职业病危害预评价报告。卫生行政部门应当自收到预评价报告之日起三十日内，作出审核决定并书面通知建设单位。未提交预评价报告或者预评价报告未经卫生行政部门审核同意的，不得开工建设。"

@[legal_source] def art17p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 17, "3"⟩
  quotation := "职业病危害预评价报告应当对建设项目可能产生的职业病危害因素及其对工作场所和劳动者健康的影响作出评价，确定危害类别和职业病防护措施。"

@[legal_model] def feasibilityPreEvaluationRequired :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art17p1
     methods := [.literal]
     conclusion := "属于建设项目并且可能产生职业病危害的，建设单位应当在可行性论证阶段进行职业病危害预评价。"
     scopeNote := "只核验建设项目属性与危害可能性两项前提是否同时成立；建设单位是否处于可行性论证阶段留作外部事实。"
     externalFacts := ["项目是否属于建设项目；是否可能产生职业病危害；建设单位是否处于可行性论证阶段。"] },
   fun isConstructionProject mayProduceHazard =>
     isConstructionProject.and mayProduceHazard⟩

@[legal_model] def radioactiveReportSubmissionRequired :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art17p2
     methods := [.literal]
     conclusion := "医疗机构建设项目可能产生放射性职业病危害的，建设单位应当向卫生行政部门提交放射性职业病危害预评价报告；两项法定前提分别核验。"
     scopeNote := "只核验医疗机构建设项目属性与可能产生放射性职业病危害两项前提是否同时成立；危害可能性判断留作外部事实。"
     externalFacts := ["建设项目是否为医疗机构建设项目；是否可能产生放射性职业病危害。"] },
   fun isMedicalInstitutionProject mayProduceRadioactiveHazard =>
     isMedicalInstitutionProject.and mayProduceRadioactiveHazard⟩

@[legal_model] def radioactiveConstructionAllowed :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art17p2
     methods := [.literal]
     conclusion := "提交放射性职业病危害预评价报告并经卫生行政部门审核同意的，方可开工建设。"
     scopeNote := "只核验提交报告和审核同意两个前置条件是否同时具备；审核程序及报告内容留作外部事实。"
     externalFacts := ["是否已提交放射性职业病危害预评价报告；卫生行政部门是否审核同意。"] },
   fun submitted approved => submitted.and approved⟩

@[legal_model] def preEvaluationReviewDeadline : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := art17p2
     methods := [.literal]
     conclusion := "卫生行政部门应当自收到预评价报告之日起三十日内作出审核决定并书面通知建设单位；三十日含本数，用时未知时留作未定。"
     scopeNote := "只核验审核决定期限是否超过三十日；起算日为收到预评价报告之日，期限届满日及书面通知方式留作外部事实。"
     externalFacts := ["自收到预评价报告之日起计算的工作日或自然日数；审核决定作出日期。"] },
   fun days => withinDays 30 days⟩

@[legal_model] def preEvaluationReportContentComplete :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art17p3
     methods := [.literal]
     conclusion := "职业病危害预评价报告应当评价建设项目可能产生的职业病危害因素及其对工作场所和劳动者健康的影响，并确定危害类别和职业病防护措施。"
     scopeNote := "只核验报告是否覆盖影响评价、危害类别和防护措施三项内容；具体评价结论是否科学留作外部事实。"
     externalFacts := ["报告是否评价职业病危害因素及其影响；是否确定危害类别；是否确定职业病防护措施。"] },
   fun evaluatedImpact determinedCategory determinedMeasures =>
     evaluatedImpact.and (determinedCategory.and determinedMeasures)⟩

theorem construction_project_feasibility_pre_evaluation_required
    (isConstructionProject mayProduceHazard : FactStatus) :
    feasibilityPreEvaluationRequired.expected isConstructionProject mayProduceHazard = .established ↔
      isConstructionProject = .established ∧ mayProduceHazard = .established := by
  simp [feasibilityPreEvaluationRequired, FactStatus.and_eq_established_iff]

theorem non_hazard_project_not_trigger_article17p1 (isConstructionProject : FactStatus) :
    feasibilityPreEvaluationRequired.expected isConstructionProject .negated = .negated := by
  cases isConstructionProject <;> rfl

theorem radioactive_medical_project_report_required
    (isMedicalInstitutionProject mayProduceRadioactiveHazard : FactStatus) :
    radioactiveReportSubmissionRequired.expected isMedicalInstitutionProject
        mayProduceRadioactiveHazard = .established ↔
      isMedicalInstitutionProject = .established ∧
        mayProduceRadioactiveHazard = .established := by
  simp [radioactiveReportSubmissionRequired, FactStatus.and_eq_established_iff]

theorem non_radioactive_project_not_trigger_article17p2_submission
    (isMedicalInstitutionProject : FactStatus) :
    radioactiveReportSubmissionRequired.expected isMedicalInstitutionProject .negated =
      .negated := by
  cases isMedicalInstitutionProject <;> rfl

theorem radioactive_construction_requires_submission_and_approval
    (submitted approved : FactStatus) :
    radioactiveConstructionAllowed.expected submitted approved = .established ↔
      submitted = .established ∧ approved = .established := by
  simp [radioactiveConstructionAllowed, FactStatus.and_eq_established_iff]

theorem radioactive_project_unapproved_construction_prohibited :
    radioactiveConstructionAllowed.expected .established .negated = .negated := rfl

theorem radioactive_project_unsubmitted_construction_prohibited :
    radioactiveConstructionAllowed.expected .negated .established = .negated := rfl

theorem radioactive_project_after_approval_may_start :
    radioactiveConstructionAllowed.expected .established .established = .established := rfl

theorem radioactive_construction_unknown_propagates :
    radioactiveConstructionAllowed.expected .undetermined .established = .undetermined := rfl

theorem pre_evaluation_review_deadline_30_days (days : Nat) :
    preEvaluationReviewDeadline.expected (some days) = .established ↔ days ≤ 30 :=
  withinDays_some_iff 30 days

theorem pre_evaluation_review_deadline_unknown :
    preEvaluationReviewDeadline.expected none = .undetermined := rfl

theorem pre_evaluation_report_requires_all_three_contents
    (evaluatedImpact determinedCategory determinedMeasures : FactStatus) :
    preEvaluationReportContentComplete.expected evaluatedImpact determinedCategory
        determinedMeasures = .established ↔
      evaluatedImpact = .established ∧ determinedCategory = .established ∧
        determinedMeasures = .established := by
  simp [preEvaluationReportContentComplete, FactStatus.and_eq_established_iff]

theorem pre_evaluation_report_unknown_propagates :
    preEvaluationReportContentComplete.expected .undetermined .established .established =
      .undetermined := rfl

/-! ## 第26条：日常监测、定期检测评价与超标治理 -/

@[legal_source] def art26p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 26, "1"⟩
  quotation := "用人单位应当实施由专人负责的职业病危害因素日常监测，并确保监测系统处于正常运行状态。"

@[legal_source] def art26p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 26, "2"⟩
  quotation := "用人单位应当按照国务院卫生行政部门的规定，定期对工作场所进行职业病危害因素检测、评价。检测、评价结果存入用人单位职业卫生档案，定期向所在地卫生行政部门报告并向劳动者公布。"

@[legal_source] def art26p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 26, "3"⟩
  quotation := "职业病危害因素检测、评价由依法设立的取得国务院卫生行政部门或者设区的市级以上地方人民政府卫生行政部门按照职责分工给予资质认可的职业卫生技术服务机构进行。职业卫生技术服务机构所作检测、评价应当客观、真实。"

@[legal_source] def art26p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 26, "4"⟩
  quotation := "发现工作场所职业病危害因素不符合国家职业卫生标准和卫生要求时，用人单位应当立即采取相应治理措施，仍然达不到国家职业卫生标准和卫生要求的，必须停止存在职业病危害因素的作业；职业病危害因素经治理后，符合国家职业卫生标准和卫生要求的，方可重新作业。"

@[legal_model] def dailyMonitoringDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art26p1
     methods := [.literal]
     conclusion := "用人单位应当由专人负责职业病危害因素日常监测，并确保监测系统正常运行，两项条件都应当具备。"
     scopeNote := "只核验是否同时安排专人负责并保持监测系统正常运行；监测频次、设备和人员资格留作外部事实。"
     externalFacts := ["是否由专人负责日常监测；监测系统是否处于正常运行状态。"] },
   fun designatedPerson systemNormal => designatedPerson.and systemNormal⟩

@[legal_model] def periodicEvaluationPublicDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art26p2
     methods := [.literal]
     conclusion := "定期检测、评价结果应当存入职业卫生档案、定期向所在地卫生行政部门报告并向劳动者公布。"
     scopeNote := "只核验结果是否同时完成存档、报告和向劳动者公布三项去向；定期检测的具体周期留作外部事实。"
     externalFacts := ["检测评价结果是否存入职业卫生档案；是否定期报告卫生行政部门；是否向劳动者公布。"] },
   fun filed reported published => filed.and (reported.and published)⟩

@[legal_model] def qualifiedEvaluationInstitutionRequired :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art26p3
     methods := [.literal]
     conclusion := "职业病危害因素检测、评价应当由取得相应资质认可的职业卫生技术服务机构进行，并且检测、评价应当客观、真实。"
     scopeNote := "只核验机构取得资质认可且检测评价客观真实两个条件；资质认可的具体范围和真实性判断留作外部事实。"
     externalFacts := ["服务机构是否取得相应资质认可；检测、评价是否客观、真实。"] },
   fun accredited objectiveTrue => accredited.and objectiveTrue⟩

@[legal_model] def immediateHazardTreatmentRequired :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art26p4
     methods := [.literal]
     conclusion := "发现工作场所职业病危害因素不符合国家职业卫生标准和卫生要求时，用人单位应当立即采取相应治理措施；前提与治理措施分别核验，前提不成立时本条不触发。"
     scopeNote := "只核验不符合标准或卫生要求时是否采取治理措施；是否符合标准的专业判断和治理措施是否充分留作外部事实。"
     externalFacts := ["工作场所职业病危害因素是否符合国家职业卫生标准和卫生要求；是否立即采取治理措施。"] },
   fun belowStandard measuresTaken => belowStandard.and measuresTaken⟩

@[legal_model] def stopHazardousWorkRequired :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art26p4
     methods := [.literal]
     conclusion := "采取治理措施后仍然达不到国家职业卫生标准和卫生要求的，必须停止存在职业病危害因素的作业；前提不成立时本条不触发。"
     scopeNote := "只核验治理后仍不达标时是否停止相关作业；达标判断和停止作业的执行范围留作外部事实。"
     externalFacts := ["治理后是否仍达不到国家职业卫生标准和卫生要求；是否停止存在职业病危害因素的作业。"] },
   fun stillBelowStandard stoppedWork => stillBelowStandard.and stoppedWork⟩

@[legal_model] def resumeWorkAllowedAfterCompliance :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art26p4
     methods := [.literal]
     conclusion := "职业病危害因素经治理后符合国家职业卫生标准和卫生要求并重新作业的，符合本条；未达标即重新作业不符合本条。"
     scopeNote := "只核验重新作业是否以治理达标为条件；达标判断和重新作业审批留作外部事实；未发生重新作业时本条不触发。"
     externalFacts := ["治理后是否符合国家职业卫生标准和卫生要求；是否重新开始作业。"] },
   fun compliant resumed => compliant.and resumed⟩

theorem daily_monitoring_requires_person_and_normal_system
    (designatedPerson systemNormal : FactStatus) :
    dailyMonitoringDuty.expected designatedPerson systemNormal = .established ↔
      designatedPerson = .established ∧ systemNormal = .established := by
  simp [dailyMonitoringDuty, FactStatus.and_eq_established_iff]

theorem daily_monitoring_unknown_propagates :
    dailyMonitoringDuty.expected .undetermined .established = .undetermined := rfl

theorem periodic_evaluation_requires_file_report_and_publication
    (filed reported published : FactStatus) :
    periodicEvaluationPublicDuty.expected filed reported published = .established ↔
      filed = .established ∧ reported = .established ∧ published = .established := by
  simp [periodicEvaluationPublicDuty, FactStatus.and_eq_established_iff]

theorem periodic_evaluation_unknown_propagates :
    periodicEvaluationPublicDuty.expected .established .undetermined .established =
      .undetermined := rfl

theorem unaccredited_or_false_evaluator_rejected
    (accredited objectiveTrue : FactStatus) :
    qualifiedEvaluationInstitutionRequired.expected accredited objectiveTrue = .established ↔
      accredited = .established ∧ objectiveTrue = .established := by
  simp [qualifiedEvaluationInstitutionRequired, FactStatus.and_eq_established_iff]

theorem qualified_evaluator_unknown_propagates :
    qualifiedEvaluationInstitutionRequired.expected .undetermined .established = .undetermined := rfl

theorem immediate_treatment_required_on_noncompliance
    (belowStandard measuresTaken : FactStatus) :
    immediateHazardTreatmentRequired.expected belowStandard measuresTaken = .established ↔
      belowStandard = .established ∧ measuresTaken = .established := by
  simp [immediateHazardTreatmentRequired, FactStatus.and_eq_established_iff]

theorem immediate_treatment_precondition_false_not_established (measuresTaken : FactStatus) :
    immediateHazardTreatmentRequired.expected .negated measuresTaken = .negated := by
  cases measuresTaken <;> rfl

theorem immediate_treatment_unknown_propagates :
    immediateHazardTreatmentRequired.expected .undetermined .established = .undetermined := rfl

theorem stop_work_required_when_hazard_persists
    (stillBelowStandard stoppedWork : FactStatus) :
    stopHazardousWorkRequired.expected stillBelowStandard stoppedWork = .established ↔
      stillBelowStandard = .established ∧ stoppedWork = .established := by
  simp [stopHazardousWorkRequired, FactStatus.and_eq_established_iff]

theorem stop_work_precondition_false_not_established (stoppedWork : FactStatus) :
    stopHazardousWorkRequired.expected .negated stoppedWork = .negated := by
  cases stoppedWork <;> rfl

theorem stop_work_unknown_propagates :
    stopHazardousWorkRequired.expected .undetermined .established = .undetermined := rfl

theorem cannot_resume_until_compliant (compliant resumed : FactStatus) :
    resumeWorkAllowedAfterCompliance.expected compliant resumed = .established ↔
      compliant = .established ∧ resumed = .established := by
  simp [resumeWorkAllowedAfterCompliance, FactStatus.and_eq_established_iff]

theorem resume_work_precondition_false_not_established (compliant : FactStatus) :
    resumeWorkAllowedAfterCompliance.expected compliant .negated = .negated := by
  cases compliant <;> rfl

theorem resume_work_unknown_propagates :
    resumeWorkAllowedAfterCompliance.expected .undetermined .established = .undetermined := rfl

/-! ## 第33条：劳动合同告知、岗位变更告知与拒绝作业权 -/

@[legal_source] def art33p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 33, "1"⟩
  quotation := "用人单位与劳动者订立劳动合同（含聘用合同，下同）时，应当将工作过程中可能产生的职业病危害及其后果、职业病防护措施和待遇等如实告知劳动者，并在劳动合同中写明，不得隐瞒或者欺骗。"

@[legal_source] def art33p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 33, "2"⟩
  quotation := "劳动者在已订立劳动合同期间因工作岗位或者工作内容变更，从事与所订立劳动合同中未告知的存在职业病危害的作业时，用人单位应当依照前款规定，向劳动者履行如实告知的义务，并协商变更原劳动合同相关条款。"

@[legal_source] def art33p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 33, "3"⟩
  quotation := "用人单位违反前两款规定的，劳动者有权拒绝从事存在职业病危害的作业，用人单位不得因此解除与劳动者所订立的劳动合同。"

@[legal_model] def contractDisclosureDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art33p1
     methods := [.literal]
     conclusion := "订立劳动合同时，应当如实告知职业病危害及其后果、防护措施和待遇，并在劳动合同中写明，不得隐瞒或者欺骗。"
     scopeNote := "只核验告知是否完整并写入劳动合同，以及是否存在隐瞒、欺骗；告知内容是否充分留作外部事实。"
     externalFacts := ["订立的合同是否属于劳动合同或聘用合同；告知是否完整并以书面写入合同；是否存在隐瞒或者欺骗。"] },
   fun completeWritten concealedOrDeceived =>
     completeWritten.and concealedOrDeceived.not⟩

@[legal_model] def changedJobDisclosureDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art33p2
     methods := [.literal]
     conclusion := "劳动合同期间因岗位或者工作内容变更，从事合同未告知的存在职业病危害作业的，用人单位应当重新如实告知并协商变更合同相关条款。"
     scopeNote := "只核验是否属于岗位或者工作内容变更后从事未告知的危害作业；变更原因和重新协商过程留作外部事实。"
     externalFacts := ["是否发生岗位或者工作内容变更；新从事的作业是否属于合同未告知的存在职业病危害的作业。"] },
   fun changedToUndisclosedHazardousWork => changedToUndisclosedHazardousWork⟩

@[legal_model] def workerRefusalRightOnDisclosureViolation :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art33p3
     methods := [.literal]
     conclusion := "用人单位违反第33条第1款、第2款规定的，劳动者有权拒绝从事存在职业病危害的作业。"
     scopeNote := "只核验解除告知义务违反与拒绝作业权之间的触发关系；劳动者是否实际拒绝以及后果留作外部事实。"
     externalFacts := ["用人单位是否违反第33条第1款、第2款。"] },
   fun disclosureViolation => disclosureViolation⟩

@[legal_model] def terminationForRefusalProhibited : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art33p3
     methods := [.literal]
     conclusion := "用人单位因劳动者拒绝从事存在职业病危害的作业而解除劳动合同的，落入本条禁止范围；非因此原因解除时不触发本条，不等于评价其他解除事由的合法性。"
     scopeNote := "只核验解除劳动合同是否以劳动者拒绝作业为原因；其他合法解除事由和解除程序留作外部事实。"
     externalFacts := ["用人单位解除劳动合同是否以劳动者拒绝从事存在职业病危害的作业为原因。"] },
   fun dueToRefusal => dueToRefusal⟩

theorem complete_written_disclosure_required
    (completeWritten concealedOrDeceived : FactStatus) :
    contractDisclosureDuty.expected completeWritten concealedOrDeceived = .established ↔
      completeWritten = .established ∧ concealedOrDeceived = .negated := by
  cases concealedOrDeceived <;>
    simp [contractDisclosureDuty, FactStatus.and_eq_established_iff, FactStatus.not]

theorem contract_disclosure_unknown_propagates :
    contractDisclosureDuty.expected .undetermined .negated = .undetermined := rfl

theorem oral_only_or_oral_means_insufficient (concealedOrDeceived : FactStatus) :
    contractDisclosureDuty.expected .negated concealedOrDeceived = .negated := by
  cases concealedOrDeceived <;> rfl

theorem concealment_or_false_statement_violates_disclosure :
    contractDisclosureDuty.expected .established .established = .negated := rfl

theorem changed_undisclosed_hazardous_job_repeats_disclosure
    (changedToUndisclosedHazardousWork : FactStatus) :
    changedJobDisclosureDuty.expected changedToUndisclosedHazardousWork = .established ↔
      changedToUndisclosedHazardousWork = .established := Iff.rfl

theorem unchanged_job_does_not_trigger_article33p2 :
    changedJobDisclosureDuty.expected .negated = .negated := rfl

theorem changed_job_disclosure_unknown_propagates :
    changedJobDisclosureDuty.expected .undetermined = .undetermined := rfl

theorem violation_gives_worker_right_to_refuse (disclosureViolation : FactStatus) :
    workerRefusalRightOnDisclosureViolation.expected disclosureViolation = .established ↔
      disclosureViolation = .established := Iff.rfl

theorem refusal_right_not_triggered_without_violation :
    workerRefusalRightOnDisclosureViolation.expected .negated = .negated := rfl

theorem refusal_right_unknown_propagates :
    workerRefusalRightOnDisclosureViolation.expected .undetermined = .undetermined := rfl

theorem termination_due_to_lawful_refusal_prohibited (dueToRefusal : FactStatus) :
    terminationForRefusalProhibited.expected dueToRefusal = .established ↔
      dueToRefusal = .established := Iff.rfl

theorem other_termination_grounds_left_open :
    terminationForRefusalProhibited.expected .undetermined = .undetermined := rfl

theorem termination_due_to_refusal_unknown_propagates :
    terminationForRefusalProhibited.expected .undetermined = .undetermined := rfl

/-! ## 第37条：急性职业病危害事故应急、报告与救治费用 -/

@[legal_source] def art37p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 37, "1"⟩
  quotation := "发生或者可能发生急性职业病危害事故时，用人单位应当立即采取应急救援和控制措施，并及时报告所在地卫生行政部门和有关部门。卫生行政部门接到报告后，应当及时会同有关部门组织调查处理；必要时，可以采取临时控制措施。卫生行政部门应当组织做好医疗救治工作。"

@[legal_source] def art37p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 37, "2"⟩
  quotation := "对遭受或者可能遭受急性职业病危害的劳动者，用人单位应当及时组织救治、进行健康检查和医学观察，所需费用由用人单位承担。"

@[legal_model] def acuteEmployerResponseDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art37p1
     methods := [.literal]
     conclusion := "发生或者可能发生急性职业病危害事故时，用人单位应当立即采取应急救援和控制措施，并及时报告所在地卫生行政部门和有关部门。"
     scopeNote := "只核验事故状态、立即采取应急救援控制措施和及时报告三项条件是否同时成立；事故是否属于急性职业病危害事故留作外部事实。"
     externalFacts := ["是否发生或者可能发生急性职业病危害事故；是否立即采取应急救援和控制措施；是否及时报告。"] },
   fun incident immediateMeasures timelyReport =>
     incident.and (immediateMeasures.and timelyReport)⟩

@[legal_model] def healthDeptAfterAcuteReportDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art37p1
     methods := [.literal]
     conclusion := "卫生行政部门接到急性职业病危害事故报告后，应当及时会同有关部门组织调查处理，必要时可以采取临时控制措施，并组织做好医疗救治工作。"
     scopeNote := "只核验接到报告后是否触发组织调查处理义务；调查处理的具体程序和是否采取临时控制措施留作外部事实。"
     externalFacts := ["卫生行政部门是否接到急性职业病危害事故报告。"] },
   fun reportReceived => reportReceived⟩

@[legal_model] def acuteWorkerCareDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art37p2
     methods := [.literal]
     conclusion := "对遭受或者可能遭受急性职业病危害的劳动者，用人单位应当及时组织救治、进行健康检查和医学观察。"
     scopeNote := "只核验适用对象、救治、健康检查和医学观察四项条件是否同时落实；措施是否充分留作外部事实。"
     externalFacts := ["是否遭受或者可能遭受急性职业病危害；是否组织救治；是否进行健康检查；是否进行医学观察。"] },
   fun affected treated checked observed =>
     affected.and (treated.and (checked.and observed))⟩

@[legal_model] def acuteCareCostBearer :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art37p2
     methods := [.literal]
     conclusion := "遭受或者可能遭受急性职业病危害的劳动者，其救治、健康检查和医学观察所需费用由用人单位承担。"
     scopeNote := "只核验适用对象与费用由用人单位承担两项；费用具体金额和支付方式留作外部事实。"
     externalFacts := ["劳动者是否遭受或者可能遭受急性职业病危害；所需费用是否由用人单位承担。"] },
   fun affected borneByEmployer => affected.and borneByEmployer⟩

theorem acute_incident_requires_immediate_measures_and_report
    (incident immediateMeasures timelyReport : FactStatus) :
    acuteEmployerResponseDuty.expected incident immediateMeasures timelyReport = .established ↔
      incident = .established ∧ immediateMeasures = .established ∧ timelyReport = .established := by
  simp [acuteEmployerResponseDuty, FactStatus.and_eq_established_iff]

theorem acute_incident_unknown_propagates :
    acuteEmployerResponseDuty.expected .established .undetermined .established = .undetermined := rfl

theorem health_dept_required_after_acute_report (reportReceived : FactStatus) :
    healthDeptAfterAcuteReportDuty.expected reportReceived = .established ↔
      reportReceived = .established := Iff.rfl

theorem no_report_does_not_trigger_health_dept_response :
    healthDeptAfterAcuteReportDuty.expected .negated = .negated := rfl

theorem health_dept_after_acute_report_unknown_propagates :
    healthDeptAfterAcuteReportDuty.expected .undetermined = .undetermined := rfl

theorem acute_worker_care_covers_all_three
    (affected treated checked observed : FactStatus) :
    acuteWorkerCareDuty.expected affected treated checked observed = .established ↔
      affected = .established ∧ treated = .established ∧ checked = .established ∧
        observed = .established := by
  simp [acuteWorkerCareDuty, FactStatus.and_eq_established_iff]

theorem acute_worker_care_unknown_propagates :
    acuteWorkerCareDuty.expected .established .undetermined .established .established =
      .undetermined := rfl

theorem acute_care_cost_borne_by_employer (affected borneByEmployer : FactStatus) :
    acuteCareCostBearer.expected affected borneByEmployer = .established ↔
      affected = .established ∧ borneByEmployer = .established := by
  simp [acuteCareCostBearer, FactStatus.and_eq_established_iff]

theorem acute_care_cost_unknown_propagates :
    acuteCareCostBearer.expected .established .undetermined = .undetermined := rfl

theorem acute_care_cost_worker_or_other_rejected (affected : FactStatus) :
    acuteCareCostBearer.expected affected .negated = .negated := by
  cases affected <;> rfl

/-! ## 第43条、第44条：职业病诊断机构条件与诊断地点 -/

@[legal_source] def art43p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 43, "1"⟩
  quotation := "职业病诊断应当由取得《医疗机构执业许可证》的医疗卫生机构承担。卫生行政部门应当加强对职业病诊断工作的规范管理，具体管理办法由国务院卫生行政部门制定。"

@[legal_source] def art43p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 43, "2"⟩
  quotation := "承担职业病诊断的医疗卫生机构还应当具备下列条件：（一）具有与开展职业病诊断相适应的医疗卫生技术人员；（二）具有与开展职业病诊断相适应的仪器、设备；（三）具有健全的职业病诊断质量管理制度。"

@[legal_source] def art43p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 43, "3"⟩
  quotation := "承担职业病诊断的医疗卫生机构不得拒绝劳动者进行职业病诊断的要求。"

@[legal_source] def art44p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 44, "1"⟩
  quotation := "劳动者可以在用人单位所在地、本人户籍所在地或者经常居住地依法承担职业病诊断的医疗卫生机构进行职业病诊断。"

@[legal_model] def diagnosisInstitutionQualified :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art43p1
     methods := [.literal]
     supporting := [⟨art43p2, .relatedProvision, "第2款补充承担职业病诊断的医疗卫生机构应当具备的人员、设备和质量管理制度条件"⟩]
     conclusion := "承担职业病诊断的医疗卫生机构应当取得《医疗机构执业许可证》，并具备相适应的医疗卫生技术人员、仪器设备和健全的职业病诊断质量管理制度。"
     scopeNote := "只核验执业许可、技术人员、仪器设备和质量管理制度四项条件是否同时具备；许可证有效性和人员设备是否相适应留作外部事实。"
     externalFacts := ["是否取得《医疗机构执业许可证》；是否具有相适应的医疗卫生技术人员；是否具有相适应的仪器、设备；是否具有健全的职业病诊断质量管理制度。"] },
   fun licensed personnel equipment qualitySystem =>
     licensed.and (personnel.and (equipment.and qualitySystem))⟩

@[legal_model] def diagnosisRefusalProhibited : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art43p3
     methods := [.literal]
     conclusion := "承担职业病诊断的医疗卫生机构拒绝劳动者进行职业病诊断要求的，落入本条禁止范围。"
     scopeNote := "只核验是否发生拒绝诊断要求的行为；是否符合诊断条件以及是否存在正当程序事由留作外部事实。"
     externalFacts := ["医疗卫生机构是否拒绝劳动者进行职业病诊断的要求。"] },
   fun refused => refused⟩

@[legal_model] def diagnosisVenueAllowed :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art44p1
     methods := [.literal]
     conclusion := "劳动者可以在用人单位所在地、本人户籍所在地或者经常居住地的依法承担职业病诊断的医疗卫生机构进行职业病诊断。"
     scopeNote := "只核验三处法定地点中至少一处是否成立；其他地点是否另有依据以及医疗卫生机构是否依法承担诊断留作外部事实。"
     externalFacts := ["劳动者选择的诊断机构所在地是否属于用人单位所在地、本人户籍所在地或者经常居住地；机构是否依法承担职业病诊断。"] },
   fun employerLocation householdRegistration habitualResidence =>
     employerLocation.or (householdRegistration.or habitualResidence)⟩

theorem diagnosis_institution_requires_license_and_three_conditions
    (licensed personnel equipment qualitySystem : FactStatus) :
    diagnosisInstitutionQualified.expected licensed personnel equipment qualitySystem = .established ↔
      licensed = .established ∧ personnel = .established ∧ equipment = .established ∧
        qualitySystem = .established := by
  simp [diagnosisInstitutionQualified, FactStatus.and_eq_established_iff]

theorem diagnosis_institution_unknown_propagates :
    diagnosisInstitutionQualified.expected .established .undetermined .established .established =
      .undetermined := rfl

theorem diagnosis_institution_may_not_refuse_worker (refused : FactStatus) :
    diagnosisRefusalProhibited.expected refused = .established ↔ refused = .established := Iff.rfl

theorem non_refusal_of_diagnosis_complies :
    diagnosisRefusalProhibited.expected .negated = .negated := rfl

theorem diagnosis_refusal_unknown_propagates :
    diagnosisRefusalProhibited.expected .undetermined = .undetermined := rfl

theorem all_three_statutory_diagnosis_venues_allowed
    (employerLocation householdRegistration habitualResidence : FactStatus) :
    diagnosisVenueAllowed.expected employerLocation householdRegistration habitualResidence =
        .established ↔
      employerLocation = .established ∨ householdRegistration = .established ∨
        habitualResidence = .established := by
  simp [diagnosisVenueAllowed, or_established_iff]

theorem other_diagnosis_venue_not_authorized_by_article44 :
    diagnosisVenueAllowed.expected .negated .negated .negated = .negated := rfl

theorem diagnosis_venue_unknown_propagates :
    diagnosisVenueAllowed.expected .undetermined .negated .negated = .undetermined := rfl

theorem worker_may_diagnose_at_employer_location
    (householdRegistration habitualResidence : FactStatus) :
    diagnosisVenueAllowed.expected .established householdRegistration habitualResidence =
      .established := rfl

theorem worker_may_diagnose_at_household_registration
    (employerLocation habitualResidence : FactStatus) :
    diagnosisVenueAllowed.expected employerLocation .established habitualResidence =
      .established := by
  cases employerLocation <;> rfl

theorem worker_may_diagnose_at_habitual_residence
    (employerLocation householdRegistration : FactStatus) :
    diagnosisVenueAllowed.expected employerLocation householdRegistration .established =
      .established := by
  cases employerLocation <;> cases householdRegistration <;> rfl

/-! ## 第46条：职业病诊断综合因素与无否定证据规则 -/

@[legal_source] def art46p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 46, "1"⟩
  quotation := "职业病诊断，应当综合分析下列因素：（一）病人的职业史；（二）职业病危害接触史和工作场所职业病危害因素情况；（三）临床表现以及辅助检查结果等。"

@[legal_source] def art46p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 46, "2"⟩
  quotation := "没有证据否定职业病危害因素与病人临床表现之间的必然联系的，应当诊断为职业病。"

@[legal_source] def art46p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 46, "3"⟩
  quotation := "职业病诊断证明书应当由参与诊断的取得职业病诊断资格的执业医师签署，并经承担职业病诊断的医疗卫生机构审核盖章。"

@[legal_model] def diagnosticFactorsRequired :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art46p1
     methods := [.literal]
     conclusion := "职业病诊断应当综合分析病人的职业史、职业病危害接触史和工作场所职业病危害因素情况、临床表现以及辅助检查结果等因素。"
     scopeNote := "只核验是否覆盖三类法定综合分析因素；各类证据的证明力和具体诊断结论留作外部事实。"
     externalFacts := ["是否分析病人职业史；是否分析职业病危害接触史和工作场所职业病危害因素情况；是否分析临床表现以及辅助检查结果。"] },
   fun occupationalHistory exposureHistory clinicalAuxiliary =>
     occupationalHistory.and (exposureHistory.and clinicalAuxiliary)⟩

@[legal_model] def diagnoseWithoutNegatingEvidence : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art46p2
     methods := [.literal]
     conclusion := "没有证据否定职业病危害因素与病人临床表现之间的必然联系的，应当诊断为职业病。"
     scopeNote := "只核验否定必然联系的证据状态；证据是否存在及必然联系是否成立的医学判断留作外部事实，证据状态不明时留作未定。"
     externalFacts := ["是否存在否定职业病危害因素与临床表现之间必然联系的证据。"] },
   fun negatingEvidenceExists => negatingEvidenceExists.not⟩

@[legal_model] def diagnosisCertificateRequirements :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art46p3
     methods := [.literal]
     conclusion := "职业病诊断证明书应当由参与诊断的取得职业病诊断资格的执业医师签署，并经承担职业病诊断的医疗卫生机构审核盖章。"
     scopeNote := "只核验签署医师资格和机构审核盖章两项形式要求；参与诊断及审核程序的真实性留作外部事实。"
     externalFacts := ["是否由参与诊断的取得职业病诊断资格的执业医师签署；是否经承担职业病诊断的医疗卫生机构审核盖章。"] },
   fun qualifiedPhysicianSigned institutionSealed =>
     qualifiedPhysicianSigned.and institutionSealed⟩

theorem diagnosis_requires_all_three_factor_groups
    (occupationalHistory exposureHistory clinicalAuxiliary : FactStatus) :
    diagnosticFactorsRequired.expected occupationalHistory exposureHistory clinicalAuxiliary =
        .established ↔
      occupationalHistory = .established ∧ exposureHistory = .established ∧
        clinicalAuxiliary = .established := by
  simp [diagnosticFactorsRequired, FactStatus.and_eq_established_iff]

theorem diagnostic_factors_unknown_propagates :
    diagnosticFactorsRequired.expected .established .undetermined .established = .undetermined := rfl

theorem no_negating_evidence_requires_diagnosis (negatingEvidenceExists : FactStatus) :
    diagnoseWithoutNegatingEvidence.expected negatingEvidenceExists = .established ↔
      negatingEvidenceExists = .negated := by
  cases negatingEvidenceExists <;> decide

theorem negating_evidence_does_not_trigger_mandatory_diagnosis :
    diagnoseWithoutNegatingEvidence.expected .established = .negated := rfl

theorem unknown_negating_evidence_left_open :
    diagnoseWithoutNegatingEvidence.expected .undetermined = .undetermined := rfl

theorem diagnosis_certificate_requires_signature_and_institution_seal
    (qualifiedPhysicianSigned institutionSealed : FactStatus) :
    diagnosisCertificateRequirements.expected qualifiedPhysicianSigned institutionSealed =
        .established ↔
      qualifiedPhysicianSigned = .established ∧ institutionSealed = .established := by
  simp [diagnosisCertificateRequirements, FactStatus.and_eq_established_iff]

theorem diagnosis_certificate_unknown_propagates :
    diagnosisCertificateRequirements.expected .undetermined .established = .undetermined := rfl

/-! ## 第48条：用人单位不提供资料时的诊断路径与卫生部门调查期限 -/

@[legal_source] def art48p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 48, "1"⟩
  quotation := "职业病诊断、鉴定过程中，用人单位不提供工作场所职业病危害因素检测结果等资料的，诊断、鉴定机构应当结合劳动者的临床表现、辅助检查结果和劳动者的职业史、职业病危害接触史，并参考劳动者的自述、卫生行政部门提供的日常监督检查信息等，作出职业病诊断、鉴定结论。"

@[legal_source] def art48p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 48, "2"⟩
  quotation := "劳动者对用人单位提供的工作场所职业病危害因素检测结果等资料有异议，或者因劳动者的用人单位解散、破产，无用人单位提供上述资料的，诊断、鉴定机构应当提请卫生行政部门进行调查，卫生行政部门应当自接到申请之日起三十日内对存在异议的资料或者工作场所职业病危害因素情况作出判定；有关部门应当配合。"

@[legal_model] def missingEmployerDataAlternativePath : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art48p1
     methods := [.literal]
     conclusion := "职业病诊断、鉴定过程中，用人单位不提供工作场所职业病危害因素检测结果等资料的，诊断、鉴定机构应当结合劳动者的临床表现、辅助检查结果、职业史、职业病危害接触史，并参考劳动者自述和卫生行政部门日常监督检查信息等作出结论。"
     scopeNote := "只核验用人单位不提供资料是否触发替代证据路径；替代证据是否充分以及具体诊断鉴定结论留作外部事实。"
     externalFacts := ["用人单位是否提供工作场所职业病危害因素检测结果等资料。"] },
   fun employerDataNotProvided => employerDataNotProvided⟩

@[legal_model] def alternativeDiagnosisEvidenceComplete :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art48p1
     methods := [.literal]
     conclusion := "用人单位不提供资料时，诊断、鉴定机构应当综合临床表现、辅助检查结果、职业史、职业病危害接触史，并参考劳动者自述、卫生行政部门日常监督检查信息等。"
     scopeNote := "只核验替代路径是否覆盖四类证据来源；各项证据的证明力及参考范围留作外部事实。"
     externalFacts := ["是否结合临床表现和辅助检查结果；是否结合职业史；是否结合职业病危害接触史；是否参考劳动者自述或卫生行政部门日常监督检查信息。"] },
   fun clinicalAuxiliary occupationalHistory exposureHistory selfReportOrSupervision =>
     clinicalAuxiliary.and (occupationalHistory.and (exposureHistory.and selfReportOrSupervision))⟩

@[legal_model] def healthDeptInvestigationRequired :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art48p2
     methods := [.literal]
     conclusion := "劳动者对用人单位提供的检测结果等资料有异议，或者因用人单位解散、破产无用人单位提供上述资料的，诊断、鉴定机构应当提请卫生行政部门进行调查。"
     scopeNote := "只核验异议或解散、破产是否触发提请卫生行政部门调查；异议是否成立及解散、破产事实留作外部事实。"
     externalFacts := ["劳动者是否对资料有异议；用人单位是否解散、破产。"] },
   fun workerObjection employerDissolvedOrBankrupt =>
     workerObjection.or employerDissolvedOrBankrupt⟩

@[legal_model] def healthDeptInvestigationDeadline : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := art48p2
     methods := [.literal]
     conclusion := "卫生行政部门应当自接到申请之日起三十日内对存在异议的资料或者工作场所职业病危害因素情况作出判定；三十日含本数，用时未知时留作未定。"
     scopeNote := "只核验作出判定的期限是否超过三十日；接到申请之日和期间计算留作外部事实。"
     externalFacts := ["自接到申请之日起计算的天数；卫生行政部门是否作出判定。"] },
   fun days => withinDays 30 days⟩

theorem employer_non_provision_triggers_alternative_diagnosis_path
    (employerDataNotProvided : FactStatus) :
    missingEmployerDataAlternativePath.expected employerDataNotProvided = .established ↔
      employerDataNotProvided = .established := Iff.rfl

theorem employer_provision_does_not_trigger_alternative_rule :
    missingEmployerDataAlternativePath.expected .negated = .negated := rfl

theorem employment_data_unknown_propagates :
    missingEmployerDataAlternativePath.expected .undetermined = .undetermined := rfl

theorem alternative_diagnosis_requires_all_evidence_categories
    (clinicalAuxiliary occupationalHistory exposureHistory selfReportOrSupervision : FactStatus) :
    alternativeDiagnosisEvidenceComplete.expected clinicalAuxiliary occupationalHistory
        exposureHistory selfReportOrSupervision = .established ↔
      clinicalAuxiliary = .established ∧ occupationalHistory = .established ∧
        exposureHistory = .established ∧ selfReportOrSupervision = .established := by
  simp [alternativeDiagnosisEvidenceComplete, FactStatus.and_eq_established_iff]

theorem alternative_diagnosis_unknown_propagates :
    alternativeDiagnosisEvidenceComplete.expected .established .undetermined .established
        .established = .undetermined := rfl

theorem health_dept_investigation_iff
    (workerObjection employerDissolvedOrBankrupt : FactStatus) :
    healthDeptInvestigationRequired.expected workerObjection employerDissolvedOrBankrupt =
        .established ↔
      workerObjection = .established ∨ employerDissolvedOrBankrupt = .established := by
  simp [healthDeptInvestigationRequired, or_established_iff]

theorem worker_objection_triggers_health_dept_investigation
    (employerDissolvedOrBankrupt : FactStatus) :
    healthDeptInvestigationRequired.expected .established employerDissolvedOrBankrupt =
      .established := by
  cases employerDissolvedOrBankrupt <;> rfl

theorem employer_dissolution_or_bankruptcy_triggers_investigation
    (workerObjection : FactStatus) :
    healthDeptInvestigationRequired.expected workerObjection .established = .established := by
  cases workerObjection <;> rfl

theorem no_objection_no_article48_investigation :
    healthDeptInvestigationRequired.expected .negated .negated = .negated := rfl

theorem health_dept_investigation_unknown_propagates :
    healthDeptInvestigationRequired.expected .undetermined .negated = .undetermined := rfl

theorem health_dept_investigation_deadline_30_days (days : Nat) :
    healthDeptInvestigationDeadline.expected (some days) = .established ↔ days ≤ 30 :=
  withinDays_some_iff 30 days

theorem health_dept_investigation_deadline_unknown :
    healthDeptInvestigationDeadline.expected none = .undetermined := rfl

/-! ## 第52条：职业病诊断异议与鉴定、再鉴定 -/

@[legal_source] def art52p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 52, "1"⟩
  quotation := "当事人对职业病诊断有异议的，可以向作出诊断的医疗卫生机构所在地地方人民政府卫生行政部门申请鉴定。"

@[legal_source] def art52p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 52, "2"⟩
  quotation := "职业病诊断争议由设区的市级以上地方人民政府卫生行政部门根据当事人的申请，组织职业病诊断鉴定委员会进行鉴定。"

@[legal_source] def art52p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 52, "3"⟩
  quotation := "当事人对设区的市级职业病诊断鉴定委员会的鉴定结论不服的，可以向省、自治区、直辖市人民政府卫生行政部门申请再鉴定。"

@[legal_model] def diagnosisObjectionAllowsAppraisalApplication :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art52p1
     methods := [.literal]
     conclusion := "当事人对职业病诊断有异议的，可以向作出诊断的医疗卫生机构所在地地方人民政府卫生行政部门申请鉴定。"
     scopeNote := "只核验对职业病诊断有异议是否产生申请鉴定权；申请期限和具体受理程序留作外部事实。"
     externalFacts := ["当事人是否对职业病诊断有异议。"] },
   fun objection => objection⟩

@[legal_model] def appraisalOrganizedByMunicipalOrAbove :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art52p2
     methods := [.literal]
     conclusion := "职业病诊断争议由设区的市级以上地方人民政府卫生行政部门根据当事人的申请，组织职业病诊断鉴定委员会进行鉴定。"
     scopeNote := "只核验当事人申请与有权组织鉴定的卫生行政部门层级是否为设区的市级以上；具体管辖地和委员会组成留作外部事实。"
     externalFacts := ["当事人是否提出申请；拟组织鉴定的地方人民政府卫生行政部门属于设区的市级以上还是县级以下。"] },
   fun application municipalOrAbove => application.and municipalOrAbove⟩

@[legal_model] def reappraisalAfterMunicipalConclusion : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art52p3
     methods := [.literal]
     conclusion := "当事人对设区的市级职业病诊断鉴定委员会的鉴定结论不服的，可以向省、自治区、直辖市人民政府卫生行政部门申请再鉴定。"
     scopeNote := "只核验对设区的市级鉴定结论不服是否允许申请省级再鉴定；再鉴定申请期限和受理条件留作外部事实。"
     externalFacts := ["当事人是否对设区的市级职业病诊断鉴定委员会的鉴定结论不服。"] },
   fun dissatisfiedWithMunicipal => dissatisfiedWithMunicipal⟩

theorem diagnosis_objection_allows_appraisal_application (objection : FactStatus) :
    diagnosisObjectionAllowsAppraisalApplication.expected objection = .established ↔
      objection = .established := Iff.rfl

theorem no_diagnosis_objection_no_article52_appraisal_application :
    diagnosisObjectionAllowsAppraisalApplication.expected .negated = .negated := rfl

theorem diagnosis_objection_unknown_propagates :
    diagnosisObjectionAllowsAppraisalApplication.expected .undetermined = .undetermined := rfl

theorem appraisal_requires_districted_city_or_above_health_dept
    (application municipalOrAbove : FactStatus) :
    appraisalOrganizedByMunicipalOrAbove.expected application municipalOrAbove = .established ↔
      application = .established ∧ municipalOrAbove = .established := by
  simp [appraisalOrganizedByMunicipalOrAbove, FactStatus.and_eq_established_iff]

theorem county_level_appraisal_body_rejected (application : FactStatus) :
    appraisalOrganizedByMunicipalOrAbove.expected application .negated = .negated := by
  cases application <;> rfl

theorem appraisal_organizer_unknown_propagates :
    appraisalOrganizedByMunicipalOrAbove.expected .established .undetermined = .undetermined := rfl

theorem dissatisfied_with_municipal_appraisal_allows_provincial_reappraisal
    (dissatisfiedWithMunicipal : FactStatus) :
    reappraisalAfterMunicipalConclusion.expected dissatisfiedWithMunicipal = .established ↔
      dissatisfiedWithMunicipal = .established := Iff.rfl

theorem no_dissatisfaction_no_municipal_reappraisal_right :
    reappraisalAfterMunicipalConclusion.expected .negated = .negated := rfl

theorem municipal_reappraisal_unknown_propagates :
    reappraisalAfterMunicipalConclusion.expected .undetermined = .undetermined := rfl

/-! ## 第55条：疑似职业病病人告知、诊断安排与合同保护 -/

@[legal_source] def art55p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 55, "1"⟩
  quotation := "医疗卫生机构发现疑似职业病病人时，应当告知劳动者本人并及时通知用人单位。"

@[legal_source] def art55p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 55, "2"⟩
  quotation := "用人单位应当及时安排对疑似职业病病人进行诊断；在疑似职业病病人诊断或者医学观察期间，不得解除或者终止与其订立的劳动合同。"

@[legal_source] def art55p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 55, "3"⟩
  quotation := "疑似职业病病人在诊断、医学观察期间的费用，由用人单位承担。"

@[legal_model] def suspectedPatientNotificationDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art55p1
     methods := [.literal]
     conclusion := "医疗卫生机构发现疑似职业病病人时，应当告知劳动者本人并及时通知用人单位。"
     scopeNote := "只核验对劳动者本人和用人单位两项通知是否同时完成；发现时间和通知方式留作外部事实。"
     externalFacts := ["是否告知劳动者本人；是否及时通知用人单位。"] },
   fun informedWorker notifiedEmployer => informedWorker.and notifiedEmployer⟩

@[legal_model] def suspectedPeriodContractProtection :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art55p2
     methods := [.literal]
     conclusion := "在疑似职业病病人诊断或者医学观察期间，用人单位不得解除或者终止与其订立的劳动合同；该期间内实施解除或终止的，落入本条禁止范围。"
     scopeNote := "只核验诊断或者医学观察期间与解除、终止合同是否同时成立；期间起止和劳动者是否存在其他法定解除事由留作外部事实。"
     externalFacts := ["是否处于诊断或者医学观察期间；用人单位是否解除或者终止劳动合同。"] },
   fun inSuspectedPeriod terminatedOrDissolved =>
     inSuspectedPeriod.and terminatedOrDissolved⟩

@[legal_model] def suspectedPeriodCostBearer :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art55p3
     methods := [.literal]
     conclusion := "疑似职业病病人在诊断、医学观察期间的费用，由用人单位承担。"
     scopeNote := "只核验疑似期间与费用由用人单位承担两项；费用范围和支付方式留作外部事实。"
     externalFacts := ["是否处于诊断、医学观察期间；实际承担费用的主体。"] },
   fun inSuspectedPeriod borneByEmployer =>
     inSuspectedPeriod.and borneByEmployer⟩

theorem suspected_patient_requires_notice_to_worker_and_employer
    (informedWorker notifiedEmployer : FactStatus) :
    suspectedPatientNotificationDuty.expected informedWorker notifiedEmployer = .established ↔
      informedWorker = .established ∧ notifiedEmployer = .established := by
  simp [suspectedPatientNotificationDuty, FactStatus.and_eq_established_iff]

theorem suspected_notice_unknown_propagates :
    suspectedPatientNotificationDuty.expected .undetermined .established = .undetermined := rfl

theorem suspected_period_termination_prohibited
    (inSuspectedPeriod terminatedOrDissolved : FactStatus) :
    suspectedPeriodContractProtection.expected inSuspectedPeriod terminatedOrDissolved =
        .established ↔
      inSuspectedPeriod = .established ∧ terminatedOrDissolved = .established := by
  simp [suspectedPeriodContractProtection, FactStatus.and_eq_established_iff]

theorem suspected_period_maintaining_contract_complies :
    suspectedPeriodContractProtection.expected .established .negated = .negated := rfl

theorem suspected_period_contract_unknown_propagates :
    suspectedPeriodContractProtection.expected .undetermined .established = .undetermined := rfl

theorem suspected_period_costs_borne_by_employer
    (inSuspectedPeriod borneByEmployer : FactStatus) :
    suspectedPeriodCostBearer.expected inSuspectedPeriod borneByEmployer = .established ↔
      inSuspectedPeriod = .established ∧ borneByEmployer = .established := by
  simp [suspectedPeriodCostBearer, FactStatus.and_eq_established_iff]

theorem suspected_period_cost_unknown_propagates :
    suspectedPeriodCostBearer.expected .established .undetermined = .undetermined := rfl

theorem suspected_period_worker_or_other_cost_bearer_rejected
    (inSuspectedPeriod : FactStatus) :
    suspectedPeriodCostBearer.expected inSuspectedPeriod .negated = .negated := by
  cases inSuspectedPeriod <;> rfl

/-! ## 第56条：职业病病人治疗、康复、调岗与岗位津贴 -/

@[legal_source] def art56p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 56, "1"⟩
  quotation := "用人单位应当保障职业病病人依法享受国家规定的职业病待遇。"

@[legal_source] def art56p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 56, "2"⟩
  quotation := "用人单位应当按照国家有关规定，安排职业病病人进行治疗、康复和定期检查。"

@[legal_source] def art56p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 56, "3"⟩
  quotation := "用人单位对不适宜继续从事原工作的职业病病人，应当调离原岗位，并妥善安置。"

@[legal_source] def art56p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 56, "4"⟩
  quotation := "用人单位对从事接触职业病危害的作业的劳动者，应当给予适当岗位津贴。"

@[legal_model] def patientTreatmentArrangementDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art56p2
     methods := [.literal]
     conclusion := "用人单位应当按照国家有关规定，安排职业病病人进行治疗、康复和定期检查。"
     scopeNote := "只核验治疗、康复和定期检查三项安排是否同时落实；治疗方案和检查周期留作外部事实。"
     externalFacts := ["是否安排治疗；是否安排康复；是否安排定期检查。"] },
   fun treatment rehabilitation periodicCheck =>
     treatment.and (rehabilitation.and periodicCheck)⟩

@[legal_model] def patientBenefitsGuaranteed : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art56p1
     methods := [.literal]
     conclusion := "用人单位应当保障职业病病人依法享受国家规定的职业病待遇。"
     scopeNote := "只核验职业病病人依法享受国家规定待遇是否得到保障；具体待遇项目和标准留作外部事实。"
     externalFacts := ["用人单位是否保障职业病病人依法享受国家规定的职业病待遇。"] },
   fun guaranteed => guaranteed⟩

@[legal_model] def unfitPatientTransferDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art56p3
     methods := [.literal]
     conclusion := "对不适宜继续从事原工作的职业病病人，用人单位应当调离原岗位并妥善安置；前提不成立时本条不触发。"
     scopeNote := "只核验不适宜继续原工作时是否调离并妥善安置；是否适宜继续原工作以及安置是否妥善留作外部事实。"
     externalFacts := ["职业病病人是否不适宜继续从事原工作；是否调离原岗位并妥善安置。"] },
   fun unfit transferredAndResettled => unfit.and transferredAndResettled⟩

@[legal_model] def hazardPostAllowanceDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art56p4
     methods := [.literal]
     conclusion := "用人单位对从事接触职业病危害的作业的劳动者，应当给予适当岗位津贴。"
     scopeNote := "只核验从事接触职业病危害作业是否触发岗位津贴义务；津贴是否适当留作外部事实。"
     externalFacts := ["劳动者是否从事接触职业病危害的作业。"] },
   fun exposed => exposed⟩

theorem patient_treatment_rehab_and_periodic_check_all_required
    (treatment rehabilitation periodicCheck : FactStatus) :
    patientTreatmentArrangementDuty.expected treatment rehabilitation periodicCheck =
        .established ↔
      treatment = .established ∧ rehabilitation = .established ∧ periodicCheck = .established := by
  simp [patientTreatmentArrangementDuty, FactStatus.and_eq_established_iff]

theorem patient_treatment_unknown_propagates :
    patientTreatmentArrangementDuty.expected .undetermined .established .established =
      .undetermined := rfl

theorem patient_benefits_must_be_guaranteed (guaranteed : FactStatus) :
    patientBenefitsGuaranteed.expected guaranteed = .established ↔
      guaranteed = .established := Iff.rfl

theorem patient_benefits_unknown_propagates :
    patientBenefitsGuaranteed.expected .undetermined = .undetermined := rfl

theorem unfit_patient_requires_transfer_and_resettlement
    (unfit transferredAndResettled : FactStatus) :
    unfitPatientTransferDuty.expected unfit transferredAndResettled = .established ↔
      unfit = .established ∧ transferredAndResettled = .established := by
  simp [unfitPatientTransferDuty, FactStatus.and_eq_established_iff]

theorem fit_patient_transfer_rule_not_triggered (transferredAndResettled : FactStatus) :
    unfitPatientTransferDuty.expected .negated transferredAndResettled = .negated := by
  cases transferredAndResettled <;> rfl

theorem unfit_patient_unknown_propagates :
    unfitPatientTransferDuty.expected .undetermined .established = .undetermined := rfl

theorem exposed_worker_post_allowance_duty (exposed : FactStatus) :
    hazardPostAllowanceDuty.expected exposed = .established ↔ exposed = .established := Iff.rfl

theorem post_allowance_unknown_propagates :
    hazardPostAllowanceDuty.expected .undetermined = .undetermined := rfl

/-! ## 第58条至第61条：工伤保险、民事赔偿、单位变动与救助 -/

@[legal_source] def art58p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 58, "1"⟩
  quotation := "职业病病人除依法享有工伤保险外，依照有关民事法律，尚有获得赔偿的权利的，有权向用人单位提出赔偿要求。"

@[legal_source] def art59p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 59, "1"⟩
  quotation := "劳动者被诊断患有职业病，但用人单位没有依法参加工伤保险的，其医疗和生活保障由该用人单位承担。"

@[legal_source] def art60p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 60, "1"⟩
  quotation := "职业病病人变动工作单位，其依法享有的待遇不变。"

@[legal_source] def art60p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 60, "2"⟩
  quotation := "用人单位在发生分立、合并、解散、破产等情形时，应当对从事接触职业病危害的作业的劳动者进行健康检查，并按照国家有关规定妥善安置职业病病人。"

@[legal_source] def art61p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 61, "1"⟩
  quotation := "用人单位已经不存在或者无法确认劳动关系的职业病病人，可以向地方人民政府医疗保障、民政部门申请医疗救助和生活等方面的救助。"

@[legal_source] def art61p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 61, "2"⟩
  quotation := "地方各级人民政府应当根据本地区的实际情况，采取其他措施，使前款规定的职业病病人获得医疗救治。"

@[legal_model] def civilClaimSurvivesWorkInjuryInsurance :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art58p1
     methods := [.literal]
     conclusion := "职业病病人除依法享有工伤保险外，依照有关民事法律尚有获得赔偿权利的，有权向用人单位提出赔偿要求；工伤保险不消灭该项民事赔偿请求权。"
     scopeNote := "只核验工伤保险与民事赔偿请求权是否并存；是否尚有民事赔偿权利以及赔偿范围、金额留作外部事实。"
     externalFacts := ["是否依法享有工伤保险；依照有关民事法律是否尚有获得赔偿的权利。"] },
   fun _hasInsurance hasCivilRight => hasCivilRight⟩

@[legal_model] def employerBearsUninsuredMedicalLivingSecurity :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art59p1
     methods := [.literal]
     conclusion := "劳动者被诊断患有职业病，但用人单位没有依法参加工伤保险的，其医疗和生活保障由该用人单位承担。"
     scopeNote := "只核验未依法参加工伤保险时是否由用人单位承担医疗和生活保障；是否被诊断为职业病及未参保事实留作外部事实。"
     externalFacts := ["劳动者是否被诊断患有职业病；用人单位是否依法参加工伤保险。"] },
   fun insured => insured.not⟩

@[legal_model] def benefitsPreservedAfterJobChange : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art60p1
     methods := [.literal]
     conclusion := "职业病病人变动工作单位，其依法享有的待遇不变；未发生工作单位变动时本条不触发。"
     scopeNote := "只核验变动工作单位是否触发待遇不变规则；未变动工作单位时本条不触发，不等于评价待遇是否已经受损。"
     externalFacts := ["职业病病人是否变动工作单位。"] },
   fun changedJob => changedJob⟩

@[legal_model] def reorganizationHealthCheckAndPlacementDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art60p2
     methods := [.literal]
     conclusion := "用人单位发生分立、合并、解散、破产等情形时，应当对从事接触职业病危害作业的劳动者进行健康检查，并按照国家有关规定妥善安置职业病病人。"
     scopeNote := "只核验四类组织形式变动是否触发健康检查与妥善安置义务；具体安置方式留作外部事实。"
     externalFacts := ["用人单位是否发生分立、合并、解散、破产等情形；是否进行健康检查并妥善安置职业病病人。"] },
   fun split merge dissolve bankrupt =>
     split.or (merge.or (dissolve.or bankrupt))⟩

@[legal_model] def socialAssistanceApplicationEligibility :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art61p1
     methods := [.literal]
     conclusion := "用人单位已经不存在或者无法确认劳动关系的职业病病人，可以向地方人民政府医疗保障、民政部门申请医疗救助和生活等方面的救助。"
     scopeNote := "只核验用人单位不存在或者无法确认劳动关系是否赋予申请救助资格；具体救助标准和审批程序留作外部事实。"
     externalFacts := ["用人单位是否已经不存在；是否无法确认劳动关系。"] },
   fun employerGone relationshipUnconfirmed => employerGone.or relationshipUnconfirmed⟩

@[legal_model] def localGovernmentAdditionalTreatmentMeasuresDuty :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art61p2
     methods := [.literal]
     conclusion := "地方各级人民政府应当根据本地区实际情况采取其他措施，使符合第61条第1款的职业病病人获得医疗救治。"
     scopeNote := "只核验符合第61条第1款的病人是否触发地方政府采取其他措施的义务；措施是否适当留作外部事实。"
     externalFacts := ["是否属于第61条第1款规定的职业病病人。"] },
   fun eligible => eligible⟩

theorem civil_compensation_claim_survives_work_injury_insurance
    (hasInsurance hasCivilRight : FactStatus) :
    civilClaimSurvivesWorkInjuryInsurance.expected hasInsurance hasCivilRight = .established ↔
      hasCivilRight = .established := Iff.rfl

theorem civil_compensation_claim_without_insurance (hasCivilRight : FactStatus) :
    civilClaimSurvivesWorkInjuryInsurance.expected .negated hasCivilRight =
      civilClaimSurvivesWorkInjuryInsurance.expected .established hasCivilRight := rfl

theorem no_civil_right_means_no_article58_claim (hasInsurance : FactStatus) :
    civilClaimSurvivesWorkInjuryInsurance.expected hasInsurance .negated = .negated := rfl

theorem civil_compensation_claim_unknown_propagates :
    civilClaimSurvivesWorkInjuryInsurance.expected .established .undetermined = .undetermined := rfl

theorem uninsured_employer_bears_medical_and_living_security (insured : FactStatus) :
    employerBearsUninsuredMedicalLivingSecurity.expected insured = .established ↔
      insured = .negated := by
  cases insured <;> decide

theorem insured_employer_article59_burden_not_triggered :
    employerBearsUninsuredMedicalLivingSecurity.expected .established = .negated := rfl

theorem uninsured_employer_unknown_propagates :
    employerBearsUninsuredMedicalLivingSecurity.expected .undetermined = .undetermined := rfl

theorem benefits_preserved_after_job_change (changedJob : FactStatus) :
    benefitsPreservedAfterJobChange.expected changedJob = .established ↔
      changedJob = .established := Iff.rfl

theorem no_job_change_article60p1_not_triggered :
    benefitsPreservedAfterJobChange.expected .negated = .negated := rfl

theorem benefits_preserved_unknown_propagates :
    benefitsPreservedAfterJobChange.expected .undetermined = .undetermined := rfl

theorem all_restructuring_events_trigger_health_check_and_placement
    (split merge dissolve bankrupt : FactStatus) :
    reorganizationHealthCheckAndPlacementDuty.expected split merge dissolve bankrupt =
        .established ↔
      split = .established ∨ merge = .established ∨ dissolve = .established ∨
        bankrupt = .established := by
  simp [reorganizationHealthCheckAndPlacementDuty, or_established_iff]

theorem no_restructuring_no_article60p2_duty :
    reorganizationHealthCheckAndPlacementDuty.expected .negated .negated .negated .negated =
      .negated := rfl

theorem restructuring_status_unknown_propagates :
    reorganizationHealthCheckAndPlacementDuty.expected .undetermined .negated .negated .negated =
      .undetermined := rfl

theorem social_assistance_eligibility_iff
    (employerGone relationshipUnconfirmed : FactStatus) :
    socialAssistanceApplicationEligibility.expected employerGone relationshipUnconfirmed =
        .established ↔
      employerGone = .established ∨ relationshipUnconfirmed = .established := by
  simp [socialAssistanceApplicationEligibility, or_established_iff]

theorem employer_gone_patient_eligible_for_social_assistance
    (relationshipUnconfirmed : FactStatus) :
    socialAssistanceApplicationEligibility.expected .established relationshipUnconfirmed =
      .established := by
  cases relationshipUnconfirmed <;> rfl

theorem unconfirmed_relationship_patient_eligible_for_social_assistance
    (employerGone : FactStatus) :
    socialAssistanceApplicationEligibility.expected employerGone .established =
      .established := by
  cases employerGone <;> rfl

theorem ineligible_patient_not_covered_by_article61 :
    socialAssistanceApplicationEligibility.expected .negated .negated = .negated := rfl

theorem social_assistance_unknown_propagates :
    socialAssistanceApplicationEligibility.expected .undetermined .negated = .undetermined := rfl

theorem local_government_must_take_additional_measures (eligible : FactStatus) :
    localGovernmentAdditionalTreatmentMeasuresDuty.expected eligible = .established ↔
      eligible = .established := Iff.rfl

theorem local_government_treatment_unknown_propagates :
    localGovernmentAdditionalTreatmentMeasuresDuty.expected .undetermined = .undetermined := rfl

/-! ## 第74条：未报告或者虚假报告职业病、疑似职业病的处罚 -/

@[legal_source] def art74p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 74, "1"⟩
  quotation := "用人单位和医疗卫生机构未按照规定报告职业病、疑似职业病的，由有关主管部门依据职责分工责令限期改正，给予警告，可以并处一万元以下的罚款；弄虚作假的，并处二万元以上五万元以下的罚款；对直接负责的主管人员和其他直接责任人员，可以依法给予降级或者撤职的处分。"

@[legal_model] def reportViolationPenaltyTriggered :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art74p1
     methods := [.literal]
     conclusion := "用人单位和医疗卫生机构未按照规定报告职业病、疑似职业病，或者弄虚作假的，落入第74条责令限期改正、警告和罚款范围。"
     scopeNote := "只核验未按规定报告和弄虚作假是否触发第74条处罚；报告义务的具体期限和主管机关分工留作外部事实。"
     externalFacts := ["是否未按照规定报告职业病、疑似职业病；是否弄虚作假。"] },
   fun failureToReport falseReport => failureToReport.or falseReport⟩

@[legal_model] def failureToReportFineCeiling : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := art74p1
     methods := [.literal]
     conclusion := "未按照规定报告职业病、疑似职业病的，可以并处一万元以下的罚款；金额以一万元（即一百万分）为上限，含本数。"
     scopeNote := "只核验一般未报告情形罚款是否超过一万元上限；是否实际并处罚款由有权部门裁量，零元罚款不因本模型被排除。"
     externalFacts := ["拟对未报告行为并处的罚款金额（单位：分）。"] },
   fun fineCents => bandStatus fineCents 0 1_000_000⟩

@[legal_model] def falseReportFineBand : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := art74p1
     methods := [.literal]
     conclusion := "弄虚作假的，并处二万元以上五万元以下的罚款；金额以分计，含二万元和五万元本数。"
     scopeNote := "只核验弄虚作假情形罚款是否落入二万元至五万元的闭区间；是否弄虚作假及罚款裁量留作外部事实。"
     externalFacts := ["是否构成弄虚作假；拟并处的罚款金额（单位：分）。"] },
   fun fineCents => bandStatus fineCents 2_000_000 5_000_000⟩

theorem report_violation_penalty_iff (failureToReport falseReport : FactStatus) :
    reportViolationPenaltyTriggered.expected failureToReport falseReport = .established ↔
      failureToReport = .established ∨ falseReport = .established := by
  simp [reportViolationPenaltyTriggered, or_established_iff]

theorem failure_to_report_triggers_article74_penalty (falseReport : FactStatus) :
    reportViolationPenaltyTriggered.expected .established falseReport = .established := by
  cases falseReport <;> rfl

theorem false_report_triggers_article74_penalty (failureToReport : FactStatus) :
    reportViolationPenaltyTriggered.expected failureToReport .established = .established := by
  cases failureToReport <;> rfl

theorem no_report_violation_no_article74_penalty :
    reportViolationPenaltyTriggered.expected .negated .negated = .negated := rfl

theorem report_violation_unknown_propagates :
    reportViolationPenaltyTriggered.expected .undetermined .negated = .undetermined := rfl

theorem failure_to_report_fine_up_to_10k (fineCents : Nat) :
    failureToReportFineCeiling.expected (some fineCents) = .established ↔
      fineCents ≤ 1_000_000 := by
  unfold failureToReportFineCeiling
  exact (bandStatus_some_iff 0 1_000_000 fineCents).trans (by omega)

theorem failure_to_report_fine_unknown :
    failureToReportFineCeiling.expected none = .undetermined := rfl

theorem false_report_fine_band_20k_to_50k_edges (fineCents : Nat) :
    falseReportFineBand.expected (some fineCents) = .established ↔
      2_000_000 ≤ fineCents ∧ fineCents ≤ 5_000_000 := by
  unfold falseReportFineBand
  exact bandStatus_some_iff 2_000_000 5_000_000 fineCents

theorem false_report_fine_unknown :
    falseReportFineBand.expected none = .undetermined := rfl

/-! ## 第77条：严重损害生命健康的停业、关闭与罚款 -/

@[legal_source] def art77p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 77, "1"⟩
  quotation := "用人单位违反本法规定，已经对劳动者生命健康造成严重损害的，由卫生行政部门责令停止产生职业病危害的作业，或者提请有关人民政府按照国务院规定的权限责令关闭，并处十万元以上五十万元以下的罚款。"

@[legal_model] def seriousHealthHarmSanctionTriggered :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art77p1
     methods := [.literal]
     conclusion := "用人单位违反本法规定，已经对劳动者生命健康造成严重损害的，触发责令停止产生职业病危害的作业或者提请政府责令关闭，并处十万元以上五十万元以下罚款。"
     scopeNote := "只核验违反本法规定与严重损害生命健康两项触发条件；停止作业与关闭之间的选择权限及损害程度判断留作外部事实。"
     externalFacts := ["用人单位是否违反本法规定；是否已经对劳动者生命健康造成严重损害。"] },
   fun violatedLaw seriousHarm => violatedLaw.and seriousHarm⟩

@[legal_model] def seriousHarmFineBand : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := art77p1
     methods := [.literal]
     conclusion := "造成严重损害的，并处十万元以上五十万元以下的罚款；金额以分计，含十万元和五十万元本数。"
     scopeNote := "只核验罚款金额是否落入十万元至五十万元的闭区间；严重损害认定和裁量幅度留作外部事实。"
     externalFacts := ["拟并处的罚款金额（单位：分）。"] },
   fun fineCents => bandStatus fineCents 10_000_000 50_000_000⟩

theorem serious_harm_triggers_stop_or_closure_and_fine
    (violatedLaw seriousHarm : FactStatus) :
    seriousHealthHarmSanctionTriggered.expected violatedLaw seriousHarm = .established ↔
      violatedLaw = .established ∧ seriousHarm = .established := by
  simp [seriousHealthHarmSanctionTriggered, FactStatus.and_eq_established_iff]

theorem no_serious_harm_no_article77_sanction (violatedLaw : FactStatus) :
    seriousHealthHarmSanctionTriggered.expected violatedLaw .negated = .negated := by
  cases violatedLaw <;> rfl

theorem serious_harm_unknown_propagates :
    seriousHealthHarmSanctionTriggered.expected .established .undetermined = .undetermined := rfl

theorem serious_harm_fine_band_10w_to_50w_edges (fineCents : Nat) :
    seriousHarmFineBand.expected (some fineCents) = .established ↔
      10_000_000 ≤ fineCents ∧ fineCents ≤ 50_000_000 := by
  unfold seriousHarmFineBand
  exact bandStatus_some_iff 10_000_000 50_000_000 fineCents

theorem serious_harm_fine_unknown :
    seriousHarmFineBand.expected none = .undetermined := rfl

/-! ## 第80条：职业卫生技术服务与职业病诊断机构的违法处罚 -/

@[legal_source] def art80p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 80, "1"⟩
  quotation := "从事职业卫生技术服务的机构和承担职业病诊断的医疗卫生机构违反本法规定，有下列行为之一的，由卫生行政部门责令立即停止违法行为，给予警告，没收违法所得；违法所得五千元以上的，并处违法所得二倍以上五倍以下的罚款；没有违法所得或者违法所得不足五千元的，并处五千元以上二万元以下的罚款；情节严重的，由原认可或者登记机关取消其相应的资格；对直接负责的主管人员和其他直接责任人员，依法给予降级、撤职或者开除的处分；构成犯罪的，依法追究刑事责任：（一）超出资质认可或者诊疗项目登记范围从事职业卫生技术服务或者职业病诊断的；（二）不按照本法规定履行法定职责的；（三）出具虚假证明文件的。"

@[legal_model] def institutionViolationPenaltyTriggered :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art80p1
     methods := [.literal]
     conclusion := "职业卫生技术服务机构或者承担职业病诊断的医疗卫生机构实施超范围服务、不履行法定职责或者出具虚假证明文件行为之一的，落入第80条处罚范围。"
     scopeNote := "只核验三类法定违法行为是否触发第80条处罚；机构主体资格和行为事实留作外部事实。"
     externalFacts := ["机构是否属于职业卫生技术服务机构或者承担职业病诊断的医疗卫生机构；是否实施三类行为之一。"] },
   fun beyondScope failureToPerformDuty falseCertificate =>
     beyondScope.or (failureToPerformDuty.or falseCertificate)⟩

@[legal_model] def institutionFineLawful :
    LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := art80p1
     methods := [.literal]
     conclusion := "违法所得五千元以上的，并处违法所得二倍以上五倍以下罚款；没有违法所得或者违法所得不足五千元的，并处五千元以上二万元以下罚款。金额均以分计，五千元为五十万分。"
     scopeNote := "只核验罚款金额是否符合违法所得倍数区间或者固定区间，五千元含本数；违法所得和罚款金额由外部事实确定，任一金额未核实时留作未定。"
     externalFacts := ["违法所得金额（单位：分）；拟并处的罚款金额（单位：分）。"] },
   fun illegalGainCents fineCents =>
     match illegalGainCents, fineCents with
     | some illegalGain, some fine =>
         if 500_000 ≤ illegalGain then
           if 2 * illegalGain ≤ fine ∧ fine ≤ 5 * illegalGain then .established else .negated
         else
           if 500_000 ≤ fine ∧ fine ≤ 2_000_000 then .established else .negated
     | _, _ => .undetermined⟩

@[legal_model] def seriousInstitutionViolationCancelsQualification :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art80p1
     methods := [.literal]
     conclusion := "职业卫生技术服务机构或者承担职业病诊断的医疗卫生机构违法情节严重的，由原认可或者登记机关取消其相应资格。"
     scopeNote := "只核验情节严重是否触发取消资格；情节是否严重和原认可、登记机关留作外部事实。"
     externalFacts := ["违法行为是否属于情节严重。"] },
   fun serious => serious⟩

theorem institution_violation_penalty_iff
    (beyondScope failureToPerformDuty falseCertificate : FactStatus) :
    institutionViolationPenaltyTriggered.expected beyondScope failureToPerformDuty falseCertificate =
        .established ↔
      beyondScope = .established ∨ failureToPerformDuty = .established ∨
        falseCertificate = .established := by
  simp [institutionViolationPenaltyTriggered, or_established_iff]

theorem all_three_institution_violations_trigger_penalty
    (beyondScope failureToPerformDuty falseCertificate : FactStatus) :
    institutionViolationPenaltyTriggered.expected beyondScope failureToPerformDuty falseCertificate =
        .established ↔
      beyondScope = .established ∨ failureToPerformDuty = .established ∨
        falseCertificate = .established :=
  institution_violation_penalty_iff beyondScope failureToPerformDuty falseCertificate

theorem no_institution_violation_no_article80_penalty :
    institutionViolationPenaltyTriggered.expected .negated .negated .negated = .negated := rfl

theorem institution_violation_unknown_propagates :
    institutionViolationPenaltyTriggered.expected .undetermined .negated .negated =
      .undetermined := rfl

theorem institution_fine_uses_multiplier_at_5000_gain
    (illegalGain fineCents : Nat) (hg : 500_000 ≤ illegalGain) :
    institutionFineLawful.expected (some illegalGain) (some fineCents) = .established ↔
      2 * illegalGain ≤ fineCents ∧ fineCents ≤ 5 * illegalGain := by
  unfold institutionFineLawful
  by_cases h : 2 * illegalGain ≤ fineCents ∧ fineCents ≤ 5 * illegalGain
  · simp [hg, h]
  · simp [hg, h]

theorem institution_fine_uses_fixed_band_below_5000_gain
    (illegalGain fineCents : Nat) (hg : illegalGain < 500_000) :
    institutionFineLawful.expected (some illegalGain) (some fineCents) = .established ↔
      500_000 ≤ fineCents ∧ fineCents ≤ 2_000_000 := by
  have hgn : ¬ 500_000 ≤ illegalGain := by omega
  unfold institutionFineLawful
  by_cases h : 500_000 ≤ fineCents ∧ fineCents ≤ 2_000_000
  · simp [hgn, h]
  · simp [hgn, h]

theorem zero_illegal_gain_uses_fixed_band (fineCents : Nat) :
    institutionFineLawful.expected (some 0) (some fineCents) = .established ↔
      500_000 ≤ fineCents ∧ fineCents ≤ 2_000_000 := by
  exact institution_fine_uses_fixed_band_below_5000_gain 0 fineCents (by decide)

theorem institution_fine_unknown_gain (fineCents : Option Nat) :
    institutionFineLawful.expected none fineCents = .undetermined := by
  cases fineCents <;> rfl

theorem institution_fine_unknown_fine (illegalGain : Option Nat) :
    institutionFineLawful.expected illegalGain none = .undetermined := by
  cases illegalGain <;> rfl

theorem serious_institution_violation_cancels_qualification (serious : FactStatus) :
    seriousInstitutionViolationCancelsQualification.expected serious = .established ↔
      serious = .established := Iff.rfl

theorem ordinary_institution_violation_no_qualification_cancellation_under_serious_clause :
    seriousInstitutionViolationCancelsQualification.expected .negated = .negated := rfl

theorem serious_institution_violation_unknown_propagates :
    seriousInstitutionViolationCancelsQualification.expected .undetermined = .undetermined := rfl

/-! ## 第81条：职业病诊断鉴定委员会成员收受财物的处罚 -/

@[legal_source] def art81p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", 81, "1"⟩
  quotation := "职业病诊断鉴定委员会组成人员收受职业病诊断争议当事人的财物或者其他好处的，给予警告，没收收受的财物，可以并处三千元以上五万元以下的罚款，取消其担任职业病诊断鉴定委员会组成人员的资格，并从省、自治区、直辖市人民政府卫生行政部门设立的专家库中予以除名。"

@[legal_model] def committeeBriberyPenaltyTriggered : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art81p1
     methods := [.literal]
     conclusion := "职业病诊断鉴定委员会组成人员收受职业病诊断争议当事人的财物或者其他好处的，触发第81条警告、没收和罚款等处罚。"
     scopeNote := "只核验是否收受财物或者其他好处；财物范围和其他处分程序留作外部事实。"
     externalFacts := ["是否收受职业病诊断争议当事人的财物或者其他好处。"] },
   fun accepted => accepted⟩

@[legal_model] def committeeBriberyFineBand : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := art81p1
     methods := [.literal]
     conclusion := "收受财物或者其他好处的，可以并处三千元以上五万元以下的罚款；金额以分计，含三千元和五万元本数。"
     scopeNote := "只核验罚款金额是否落入三千元至五万元的闭区间；是否并处罚款以及裁量幅度留作外部事实。"
     externalFacts := ["拟并处的罚款金额（单位：分）。"] },
   fun fineCents => bandStatus fineCents 300_000 5_000_000⟩

@[legal_model] def committeeMemberDisqualificationTriggered :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art81p1
     methods := [.literal]
     conclusion := "职业病诊断鉴定委员会组成人员收受财物或者其他好处的，取消其担任职业病诊断鉴定委员会组成人员的资格，并从省级卫生行政部门设立的专家库中予以除名。"
     scopeNote := "只核验收受财物或者其他好处是否触发取消资格和专家库除名；具体执行程序留作外部事实。"
     externalFacts := ["是否收受职业病诊断争议当事人的财物或者其他好处。"] },
   fun accepted => accepted⟩

theorem committee_member_accepting_benefit_triggers_penalty (accepted : FactStatus) :
    committeeBriberyPenaltyTriggered.expected accepted = .established ↔
      accepted = .established := Iff.rfl

theorem committee_bribery_unknown_propagates :
    committeeBriberyPenaltyTriggered.expected .undetermined = .undetermined := rfl

theorem committee_bribery_fine_band_3000_to_50k_edges (fineCents : Nat) :
    committeeBriberyFineBand.expected (some fineCents) = .established ↔
      300_000 ≤ fineCents ∧ fineCents ≤ 5_000_000 := by
  unfold committeeBriberyFineBand
  exact bandStatus_some_iff 300_000 5_000_000 fineCents

theorem committee_bribery_fine_unknown :
    committeeBriberyFineBand.expected none = .undetermined := rfl

theorem committee_bribery_requires_disqualification_and_removal (accepted : FactStatus) :
    committeeMemberDisqualificationTriggered.expected accepted = .established ↔
      accepted = .established := Iff.rfl

theorem no_bribery_no_article81_disqualification :
    committeeMemberDisqualificationTriggered.expected .negated = .negated := rfl

theorem committee_disqualification_unknown_propagates :
    committeeMemberDisqualificationTriggered.expected .undetermined = .undetermined := rfl

@[legal_auxiliary "核对 43 个法源锚点的条号位置，不构成新的法律判断"]
theorem all_source_article_positions_match :
    art5p1.provision.article = .ordinary 5 ∧
      art6p1.provision.article = .ordinary 6 ∧
      art17p1.provision.article = .ordinary 17 ∧
      art17p2.provision.article = .ordinary 17 ∧
      art17p3.provision.article = .ordinary 17 ∧
      art26p1.provision.article = .ordinary 26 ∧
      art26p2.provision.article = .ordinary 26 ∧
      art26p3.provision.article = .ordinary 26 ∧
      art26p4.provision.article = .ordinary 26 ∧
      art33p1.provision.article = .ordinary 33 ∧
      art33p2.provision.article = .ordinary 33 ∧
      art33p3.provision.article = .ordinary 33 ∧
      art37p1.provision.article = .ordinary 37 ∧
      art37p2.provision.article = .ordinary 37 ∧
      art43p1.provision.article = .ordinary 43 ∧
      art43p2.provision.article = .ordinary 43 ∧
      art43p3.provision.article = .ordinary 43 ∧
      art44p1.provision.article = .ordinary 44 ∧
      art46p1.provision.article = .ordinary 46 ∧
      art46p2.provision.article = .ordinary 46 ∧
      art46p3.provision.article = .ordinary 46 ∧
      art48p1.provision.article = .ordinary 48 ∧
      art48p2.provision.article = .ordinary 48 ∧
      art52p1.provision.article = .ordinary 52 ∧
      art52p2.provision.article = .ordinary 52 ∧
      art52p3.provision.article = .ordinary 52 ∧
      art55p1.provision.article = .ordinary 55 ∧
      art55p2.provision.article = .ordinary 55 ∧
      art55p3.provision.article = .ordinary 55 ∧
      art56p1.provision.article = .ordinary 56 ∧
      art56p2.provision.article = .ordinary 56 ∧
      art56p3.provision.article = .ordinary 56 ∧
      art56p4.provision.article = .ordinary 56 ∧
      art58p1.provision.article = .ordinary 58 ∧
      art59p1.provision.article = .ordinary 59 ∧
      art60p1.provision.article = .ordinary 60 ∧
      art60p2.provision.article = .ordinary 60 ∧
      art61p1.provision.article = .ordinary 61 ∧
      art61p2.provision.article = .ordinary 61 ∧
      art74p1.provision.article = .ordinary 74 ∧
      art77p1.provision.article = .ordinary 77 ∧
      art80p1.provision.article = .ordinary 80 ∧
      art81p1.provision.article = .ordinary 81 := by
  decide

end CnLaw.Semantics.OccupationalDisease

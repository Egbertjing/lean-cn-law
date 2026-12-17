import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国消费者权益保护法实施条例》投诉救济与法律责任

国务院令第778号，版本日期 2024-03-15，施行日期 2024-07-01。
https://www.mee.gov.cn/zcwj/gwywj/202403/t20240320_1068830.shtml

依次核对第44至47、49至51条。投诉、调解、鉴定和处罚中的期限、金额和程序要件
均按原文设定。各模型在 `conclusion` 中说明输出含义：`established` 表示该模型
所问的法定条件、违法行为或合规状态成立，`negated` 表示已有确定事实排除该状态，
其余未核事实保持 `.undetermined`。金额以分为单位；期限日数由外部事实核定。
本模块不评价跨法转致的行政处罚法、治安管理处罚法和消费者权益保护法具体条文，
也不代替个案中的法律适用判断。
-/

namespace CnLaw.Semantics.CivilCommercial.ConsumerProtection.ImplementationRemedies
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值否定与成立之间的等价关系，供各条边界定理化简"]
theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值否定与被否定之间的等价关系，供各条边界定理化简"]
theorem not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三值析取成立当且仅当至少一项成立"]
theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "强 Kleene 合取被否定当且仅当至少一项被否定"]
theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "任意三值事实与确定否定合取均为否定"]
theorem and_negated_right (a : FactStatus) : a.and .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "有限合取末尾加入确定否定项后整体为否定"]
theorem all_append_negated : ∀ (xs : List FactStatus),
    FactStatus.all (xs ++ [.negated]) = .negated
  | [] => by simp [FactStatus.all, FactStatus.and]
  | x :: xs => by
    simp only [List.cons_append, FactStatus.all]
    rw [all_append_negated xs, and_negated_right]

@[legal_auxiliary "三项合取被否定当且仅当至少一项被否定"]
theorem and3_negated_iff (a b c : FactStatus) :
    a.and (b.and c) = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

@[legal_auxiliary "标签瑕疵例外的否定条件等价于欺诈、影响质量或误导事实之一成立"]
theorem label_exception_negated_iff (label affectsQuality misleads : FactStatus) :
    (label.and (affectsQuality.not.and misleads.not)) = .negated ↔
      label = .negated ∨ affectsQuality = .established ∨ misleads = .established := by
  cases label <;> cases affectsQuality <;> cases misleads <;> decide

-- Art 44
/-- 经营者建立便捷高效投诉处理机制并及时解决消费争议的义务。输出为违反条件。 -/
@[legal_model] def complaintMechanismBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 44) "1"
        "经营者应当建立便捷、高效的投诉处理机制，及时解决消费争议。"
     methods := [.literal]
     conclusion := "经营者未建立便捷高效的投诉处理机制或未及时解决消费争议时，违反条件成立。"
     scopeNote := "只核第1款经营者的投诉处理义务；第2款鼓励引导建立首问负责、先行赔付、在线争议解决等制度，不设为强制义务。"
     externalFacts := ["经营者身份、已建立便捷高效的投诉处理机制、及时解决消费争议。"] },
   fun operator mechanism timely =>
     operator.and (mechanism.and timely).not⟩

theorem complaint_mechanism_breach_iff (operator mechanism timely : FactStatus) :
    complaintMechanismBreach.expected operator mechanism timely = .established ↔
      operator = .established ∧ (mechanism = .negated ∨ timely = .negated) := by
  simp [complaintMechanismBreach, FactStatus.and_eq_established_iff,
    not_eq_established_iff, and_eq_negated_iff]

theorem complaint_mechanism_edges :
    complaintMechanismBreach.expected .established .established .established = .negated ∧
    complaintMechanismBreach.expected .established .negated .established = .established ∧
    complaintMechanismBreach.expected .negated .negated .negated = .negated ∧
    complaintMechanismBreach.expected .established .undetermined .established = .undetermined := by
  decide

-- Art 45
/-- 消费者协会或者其他依法成立的调解组织收到调解请求后及时处理的义务。输出为违反条件。 -/
@[legal_model] def mediationOrganizationTimelyBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 45) "1"
        "消费者和经营者发生消费争议，请求消费者协会或者依法成立的其他调解组织进行调解的，相关组织应当及时处理。"
     methods := [.literal]
     conclusion := "相关调解组织收到调解请求但未及时处理时，违反条件成立。"
     scopeNote := "只核相关调解组织的及时处理义务；组织身份限定为消费者协会或者依法成立的其他调解组织。"
     externalFacts := ["属于消费者协会或者依法成立的其他调解组织、收到调解请求、已及时处理。"] },
   fun organization requested timelyHandled =>
     organization.and (requested.and timelyHandled.not)⟩

theorem mediation_organization_timely_breach_iff
    (organization requested timelyHandled : FactStatus) :
    mediationOrganizationTimelyBreach.expected organization requested timelyHandled = .established ↔
      organization = .established ∧ requested = .established ∧ timelyHandled = .negated := by
  simp [mediationOrganizationTimelyBreach, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

theorem mediation_organization_edges :
    mediationOrganizationTimelyBreach.expected .established .established .negated = .established ∧
    mediationOrganizationTimelyBreach.expected .established .negated .negated = .negated ∧
    mediationOrganizationTimelyBreach.expected .established .established .established = .negated ∧
    mediationOrganizationTimelyBreach.expected .established .established .undetermined = .undetermined := by
  decide

-- Art 46
/-- 向行政部门投诉应当具备的四项要件。输出为要件齐备的认定状态。 -/
@[legal_model] def complaintAdmissible :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 46) "1"
        "消费者和经营者发生消费争议向市场监督管理部门或者其他有关行政部门投诉的，应当提供真实身份信息，有明确的被投诉人、具体的投诉请求和事实依据。"
     methods := [.literal]
     conclusion := "真实身份信息、明确被投诉人、具体投诉请求和事实依据四项同时成立时，投诉要件齐备成立；任一项被否定则要件不齐备；未核事实保持不定。"
     scopeNote := "只核第1款投诉要件的形式齐备，不判断投诉实体是否成立，也不代替行政机关对投诉的受理决定。"
     externalFacts := ["提供了真实身份信息、有明确的被投诉人、有具体的投诉请求、有事实依据。"] },
   fun identity respondent request basis =>
     FactStatus.all [identity, respondent, request, basis]⟩

theorem complaint_admissible_iff
    (identity respondent request basis : FactStatus) :
    complaintAdmissible.expected identity respondent request basis = .established ↔
      identity = .established ∧ respondent = .established ∧
      request = .established ∧ basis = .established := by
  simp [complaintAdmissible, FactStatus.all_eq_established_iff, List.mem_cons]

theorem complaint_admissible_missing_basis (identity respondent request : FactStatus) :
    complaintAdmissible.expected identity respondent request .negated = .negated := by
  have h : FactStatus.all [identity, respondent, request, .negated] = .negated := by
    simpa using all_append_negated [identity, respondent, request]
  simpa [complaintAdmissible] using h

theorem complaint_admissible_edges :
    complaintAdmissible.expected .established .established .established .established = .established ∧
    complaintAdmissible.expected .established .negated .established .established = .negated ∧
    complaintAdmissible.expected .established .established .undetermined .established = .undetermined := by
  decide

/-- 行政部门收到投诉后7个工作日内处理并告知消费者的期限要求。输出为按时履行的合规状态。 -/
@[legal_model] def complaintProcessingTimely :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 46) "2"
        "有关行政部门应当自收到投诉之日起7个工作日内，予以处理并告知消费者。"
     methods := [.literal]
     conclusion := "已核工作日数不超过7个工作日且已处理、已告知时 .established；超过7个工作日或未处理、未告知时 .negated；未核工作日数时不定。"
     scopeNote := "只核第2款前段的处理告知期限；工作日数按法定工作日口径由外部事实核定，本模型不展开节假日与调休日历。"
     assumptions := ["起算点为收到投诉之日，期限含第7个工作日；7个工作日的计数须按法定工作日口径填入。"]
     externalFacts := ["自收到投诉之日起经过的工作日数、已予以处理、已告知消费者。"] },
   fun elapsed handled notified =>
     match elapsed with
     | some d => (FactStatus.ofBool (decide (d ≤ 7))).and (handled.and notified)
     | none => .undetermined⟩

theorem complaint_processing_timely_iff
    (d : Nat) (handled notified : FactStatus) :
    complaintProcessingTimely.expected (some d) handled notified = .established ↔
      d ≤ 7 ∧ handled = .established ∧ notified = .established := by
  by_cases h : d ≤ 7
  · simp [complaintProcessingTimely, FactStatus.ofBool, h, FactStatus.and_eq_established_iff]
  · simp [complaintProcessingTimely, FactStatus.ofBool, FactStatus.and, h]

theorem complaint_processing_missing_days (handled notified : FactStatus) :
    complaintProcessingTimely.expected none handled notified = .undetermined := rfl

theorem complaint_processing_edges :
    complaintProcessingTimely.expected (some 7) .established .established = .established ∧
    complaintProcessingTimely.expected (some 8) .established .established = .negated ∧
    complaintProcessingTimely.expected (some 7) .negated .established = .negated ∧
    complaintProcessingTimely.expected (some 7) .established .undetermined = .undetermined := by
  decide

/-- 对不符合规定的投诉决定不予受理时，应当告知理由和其他解决争议途径。输出为违反条件。 -/
@[legal_model] def rejectionNoticeBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 46) "2"
        "对不符合规定的投诉决定不予受理的，应当告知消费者不予受理的理由和其他解决争议的途径。"
     methods := [.literal]
     conclusion := "决定不予受理但未告知理由或未告知其他解决争议途径时，违反条件成立。"
     scopeNote := "只核不予受理时的告知义务；不判断投诉是否符合规定，也不核受理后的处理期限。"
     externalFacts := ["决定不予受理、已告知不予受理的理由、已告知其他解决争议的途径。"] },
   fun rejected reasons routes =>
     rejected.and (reasons.and routes).not⟩

theorem rejection_notice_breach_iff (rejected reasons routes : FactStatus) :
    rejectionNoticeBreach.expected rejected reasons routes = .established ↔
      rejected = .established ∧ (reasons = .negated ∨ routes = .negated) := by
  simp [rejectionNoticeBreach, FactStatus.and_eq_established_iff,
    not_eq_established_iff, and_eq_negated_iff]

theorem rejection_notice_edges :
    rejectionNoticeBreach.expected .established .negated .established = .established ∧
    rejectionNoticeBreach.expected .established .established .negated = .established ∧
    rejectionNoticeBreach.expected .established .established .established = .negated ∧
    rejectionNoticeBreach.expected .negated .negated .negated = .negated ∧
    rejectionNoticeBreach.expected .established .undetermined .established = .undetermined := by
  decide

/-- 同意调解后在受理之日起60日内调解完毕，鉴定检测时间不计入60日。输出为期限内完成的合规状态。 -/
@[legal_model] def mediationDeadlineWithin :
    LegalModel (FactStatus → Option Nat → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 46) "3"
        "有关行政部门受理投诉后，消费者和经营者同意调解的，有关行政部门应当依据职责及时调解，并在受理之日起60日内调解完毕；调解不成的应当终止调解。调解过程中需要鉴定、检测的，鉴定、检测时间不计算在60日内。"
     methods := [.literal]
     conclusion := "同意调解后扣除鉴定检测日数的净日数不超过60日且已调解完毕时 .established；净日数超过60日时 .negated；未同意调解时不适用；日数缺失或鉴定检测日数大于已过日数时不定。"
     scopeNote := "只核第3款60日调解期限及鉴定检测时间扣除；不核是否及时调解、调解不成是否终止调解，也不判断鉴定检测是否确有必要。"
     assumptions := ["已过日数与鉴定检测日数均以自然日计；60日含届至日；鉴定检测日数不得超过已过日数。"]
     externalFacts := ["消费者和经营者同意调解、受理之日起已过日数、调解过程中鉴定检测日数、已调解完毕。"] },
   fun consent elapsed appraisalDays completed =>
     match consent with
     | .established =>
       match elapsed, appraisalDays with
       | some e, some a =>
         if a ≤ e then
           if e - a ≤ 60 then
             match completed with
             | .established => .established
             | _ => .undetermined
           else .negated
         else .undetermined
       | _, _ => .undetermined
     | .negated => .negated
     | .undetermined => .undetermined⟩

theorem mediation_completed_within_iff (e a : Nat) (h : a ≤ e) :
    mediationDeadlineWithin.expected .established (some e) (some a) .established = .established ↔
      e - a ≤ 60 := by
  by_cases hle : e - a ≤ 60
  · simp [mediationDeadlineWithin, h, hle] <;> omega
  · simp [mediationDeadlineWithin, h, hle] <;> omega

theorem mediation_overdue_not_compliant (e a : Nat) (h : a ≤ e) (hgt : 60 < e - a)
    (completed : FactStatus) :
    mediationDeadlineWithin.expected .established (some e) (some a) completed = .negated := by
  have hle : ¬ e - a ≤ 60 := by omega
  have hle' : ¬ e ≤ 60 + a := by omega
  simp [mediationDeadlineWithin, h, hle']

theorem mediation_deadline_edges :
    mediationDeadlineWithin.expected .established (some 70) (some 10) .established = .established ∧
    mediationDeadlineWithin.expected .established (some 71) (some 10) .established = .negated ∧
    mediationDeadlineWithin.expected .established (some 60) (some 0) .negated = .undetermined ∧
    mediationDeadlineWithin.expected .negated (some 10) (some 0) .established = .negated ∧
    mediationDeadlineWithin.expected .established (some 10) (some 20) .established = .undetermined := by
  decide

theorem mediation_deadline_missing :
    mediationDeadlineWithin.expected .established (some 100) none .established = .undetermined ∧
    mediationDeadlineWithin.expected .established none (some 5) .established = .undetermined ∧
    mediationDeadlineWithin.expected .established (some 10) (some 20) .established = .undetermined := by
  decide

/-- 调解不成的应当终止调解。输出为违反条件。 -/
@[legal_model] def mediationFailureTerminationBreach :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 46) "3"
        "调解不成的应当终止调解。"
     methods := [.literal]
     conclusion := "调解不成但未终止调解时，违反条件成立；调解成功或者已终止调解时违反条件被排除。"
     scopeNote := "只核调解不成后的终止义务；不判断调解是否确实不成及终止的具体程序形式。"
     externalFacts := ["调解不成、已终止调解。"] },
   fun failed terminated => failed.and terminated.not⟩

theorem mediation_failure_termination_breach_iff (failed terminated : FactStatus) :
    mediationFailureTerminationBreach.expected failed terminated = .established ↔
      failed = .established ∧ terminated = .negated := by
  simp [mediationFailureTerminationBreach, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

theorem mediation_termination_edges :
    mediationFailureTerminationBreach.expected .established .negated = .established ∧
    mediationFailureTerminationBreach.expected .established .established = .negated ∧
    mediationFailureTerminationBreach.expected .negated .negated = .negated ∧
    mediationFailureTerminationBreach.expected .established .undetermined = .undetermined := by
  decide

/-- 经消费者和经营者同意，行政部门才可以将投诉委托调解组织调解。输出为未经同意委托的违反条件。 -/
@[legal_model] def delegationWithoutConsentBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 46) "4"
        "有关行政部门经消费者和经营者同意，可以依法将投诉委托消费者协会或者依法成立的其他调解组织调解。"
     methods := [.literal, .systematic]
     conclusion := "已将投诉委托调解但消费者或经营者未同意时，违反条件成立。"
     scopeNote := "只核第4款委托调解的双同意前置；不核受托组织是否依法成立及委托的具体行政程序。"
     externalFacts := ["已将投诉委托调解、消费者同意、经营者同意。"] },
   fun delegated consumerConsent operatorConsent =>
     delegated.and (consumerConsent.and operatorConsent).not⟩

theorem delegation_without_consent_breach_iff
    (delegated consumerConsent operatorConsent : FactStatus) :
    delegationWithoutConsentBreach.expected delegated consumerConsent operatorConsent = .established ↔
      delegated = .established ∧
      (consumerConsent = .negated ∨ operatorConsent = .negated) := by
  simp [delegationWithoutConsentBreach, FactStatus.and_eq_established_iff,
    not_eq_established_iff, and_eq_negated_iff]

theorem delegation_without_consent_edges :
    delegationWithoutConsentBreach.expected .established .negated .established = .established ∧
    delegationWithoutConsentBreach.expected .established .established .negated = .established ∧
    delegationWithoutConsentBreach.expected .established .established .established = .negated ∧
    delegationWithoutConsentBreach.expected .negated .negated .negated = .negated ∧
    delegationWithoutConsentBreach.expected .established .undetermined .established = .undetermined := by
  decide

-- Art 47
/-- 鉴定检测机构先由双方协商，无法协商一致时才可由行政部门指定。输出为无前置指定权的违反条件。 -/
@[legal_model] def appraisalDesignationBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 47) "1"
        "因消费争议需要对商品或者服务质量进行鉴定、检测的，消费者和经营者可以协商确定鉴定、检测机构。无法协商一致的，受理消费者投诉的市场监督管理部门或者其他有关行政部门可以指定鉴定、检测机构。"
     methods := [.literal, .systematic]
     conclusion := "需要鉴定检测、已由行政部门指定机构但双方并非无法协商一致时，违反条件成立。"
     scopeNote := "只核第1款行政部门指定机构的前置条件；不核双方协商程序是否充分、指定机构是否具备资质，也不评价双方自行协商确定机构的合意。"
     externalFacts := ["因消费争议需要对商品或者服务质量鉴定检测、双方无法协商一致、已由行政部门指定鉴定检测机构。"] },
   fun need deadlock designated =>
     need.and (designated.and deadlock.not)⟩

theorem appraisal_designation_breach_iff
    (need deadlock designated : FactStatus) :
    appraisalDesignationBreach.expected need deadlock designated = .established ↔
      need = .established ∧ designated = .established ∧ deadlock = .negated := by
  simp [appraisalDesignationBreach, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

theorem appraisal_designation_edges :
    appraisalDesignationBreach.expected .established .negated .established = .established ∧
    appraisalDesignationBreach.expected .established .established .established = .negated ∧
    appraisalDesignationBreach.expected .established .negated .negated = .negated ∧
    appraisalDesignationBreach.expected .established .undetermined .established = .undetermined := by
  decide

/-- 纳入抽查检验程序须属于重大、复杂、涉及众多消费者合法权益的消费争议。输出为违反条件。 -/
@[legal_model] def samplingInspectionEligibilityBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 47) "2"
        "对于重大、复杂、涉及众多消费者合法权益的消费争议，可以由市场监督管理部门或者其他有关行政部门纳入抽查检验程序，委托具备相应资质的机构进行鉴定、检测。"
     methods := [.literal]
     conclusion := "已纳入抽查检验程序但消费争议不属于重大、复杂、涉及众多消费者合法权益三类要件时，违反条件成立。"
     scopeNote := "只核第2款纳入抽查检验的案件范围要件；三项要件由外部事实核定，不评价行政机关的裁量是否适当。"
     externalFacts := ["消费争议重大、复杂、涉及众多消费者合法权益、已纳入抽查检验程序。"] },
   fun major complex many included =>
     included.and (major.and (complex.and many)).not⟩

theorem sampling_inspection_eligibility_breach_iff
    (major complex many included : FactStatus) :
    samplingInspectionEligibilityBreach.expected major complex many included = .established ↔
      included = .established ∧
      (major = .negated ∨ complex = .negated ∨ many = .negated) := by
  simp [samplingInspectionEligibilityBreach, FactStatus.and_eq_established_iff,
    not_eq_established_iff, and3_negated_iff]

theorem sampling_inspection_eligibility_edges :
    samplingInspectionEligibilityBreach.expected .negated .established .established .established = .established ∧
    samplingInspectionEligibilityBreach.expected .established .negated .established .established = .established ∧
    samplingInspectionEligibilityBreach.expected .established .established .negated .established = .established ∧
    samplingInspectionEligibilityBreach.expected .established .established .established .established = .negated ∧
    samplingInspectionEligibilityBreach.expected .undetermined .established .established .established = .undetermined := by
  decide

/-- 抽查检验程序委托的鉴定检测机构须具备相应资质。输出为违反条件。 -/
@[legal_model] def samplingInspectionQualificationBreach :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 47) "2"
        "对于重大、复杂、涉及众多消费者合法权益的消费争议，可以由市场监督管理部门或者其他有关行政部门纳入抽查检验程序，委托具备相应资质的机构进行鉴定、检测。"
     methods := [.literal]
     conclusion := "已纳入抽查检验程序但受托机构不具备相应资质时，违反条件成立。"
     scopeNote := "只核第2款受托机构资质要件；'相应资质'的具体类别与等级由外部事实核定。"
     externalFacts := ["已纳入抽查检验程序、受托机构具备相应资质。"] },
   fun included qualified =>
     included.and qualified.not⟩

theorem sampling_inspection_qualification_breach_iff (included qualified : FactStatus) :
    samplingInspectionQualificationBreach.expected included qualified = .established ↔
      included = .established ∧ qualified = .negated := by
  simp [samplingInspectionQualificationBreach, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

theorem sampling_inspection_qualification_edges :
    samplingInspectionQualificationBreach.expected .established .negated = .established ∧
    samplingInspectionQualificationBreach.expected .established .established = .negated ∧
    samplingInspectionQualificationBreach.expected .negated .negated = .negated ∧
    samplingInspectionQualificationBreach.expected .established .undetermined = .undetermined := by
  decide

theorem sampling_inspection_full_compliance :
    samplingInspectionEligibilityBreach.expected .established .established .established .established = .negated ∧
    samplingInspectionQualificationBreach.expected .established .established = .negated := by
  decide

-- Art 49
/-- 欺诈惩罚性赔偿请求权的成立，扣除不影响质量且不误导的标签标识等瑕疵，并排除恶意索赔。输出为请求权成立状态。 -/
@[legal_model] def fraudPunitiveEligible :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 49) "1"
        "经营者提供商品或者服务有欺诈行为的，消费者有权根据消费者权益保护法第五十五条第一款的规定要求经营者予以赔偿。但是，商品或者服务的标签标识、说明书、宣传材料等存在不影响商品或者服务质量且不会对消费者造成误导的瑕疵的除外。"
     methods := [.literal, .systematic]
     conclusion := "欺诈成立、标签标识等瑕疵例外不成立且不存在恶意索赔时 .established；欺诈不成立、例外成立或恶意索赔成立时 .negated；相关事实未核定时不定。"
     scopeNote := "只核第49条惩罚性赔偿请求权的成立与排除；第2款恶意索赔通过 malicious 输入并入，不评价治安管理处罚或刑事责任，也不计算赔偿倍数与金额。欺诈、误导等由外部事实核定。"
     externalFacts := ["经营者有欺诈行为、标签标识等存在瑕疵、该瑕疵影响商品或服务质量、该瑕疵会对消费者造成误导、存在夹带掉包造假篡改生产日期捏造事实等恶意索赔行为。"] },
   fun fraud labelDefect affectsQuality misleads malicious =>
     (fraud.and (labelDefect.and (affectsQuality.not.and misleads.not)).not).and malicious.not⟩

theorem fraud_punitive_eligible_iff
    (fraud labelDefect affectsQuality misleads malicious : FactStatus) :
    fraudPunitiveEligible.expected fraud labelDefect affectsQuality misleads malicious = .established ↔
      fraud = .established ∧
      (labelDefect = .negated ∨ affectsQuality = .established ∨ misleads = .established) ∧
      malicious = .negated := by
  simp [fraudPunitiveEligible, FactStatus.and_eq_established_iff,
    not_eq_established_iff, label_exception_negated_iff, and_assoc]

theorem malicious_claim_excludes_punitive
    (fraud labelDefect affectsQuality misleads : FactStatus) :
    fraudPunitiveEligible.expected fraud labelDefect affectsQuality misleads .established = .negated := by
  simp [fraudPunitiveEligible, FactStatus.not, and_negated_right]

theorem label_defect_safe_harbor_excludes_punitive (fraud : FactStatus) :
    fraudPunitiveEligible.expected fraud .established .negated .negated .negated = .negated := by
  cases fraud <;> decide

theorem label_defect_affecting_quality_allows_punitive :
    fraudPunitiveEligible.expected .established .established .established .negated .negated = .established := by
  decide

theorem fraud_unknown_misleading_not_established :
    fraudPunitiveEligible.expected .established .established .negated .undetermined .negated = .undetermined := by
  decide

theorem fraud_unknown_quality_affects_not_established :
    fraudPunitiveEligible.expected .established .established .undetermined .negated .negated = .undetermined := by
  decide

-- Art 50
/-- 其他有关法律、法规对处罚机关和处罚方式有规定时优先适用；未作规定时进入本条例兜底处罚。输出为兜底处罚适用状态。 -/
@[legal_model] def fallbackPenaltyApplies : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 50) "1"
        "经营者违反本条例第十条至第十四条、第十六条、第十七条、第十九条至第二十一条规定，其他有关法律、法规对处罚机关和处罚方式有规定的，依照法律、法规的规定执行；法律、法规未作规定的，由市场监督管理部门或者其他有关行政部门责令改正，可以根据情节单处或者并处警告、没收违法所得、处以违法所得1倍以上5倍以下的罚款，没有违法所得的，处以30万元以下的罚款；情节严重的，责令停业整顿、吊销营业执照。"
     methods := [.literal, .systematic]
     conclusion := "其他有关法律、法规未对处罚机关和处罚方式作规定时 .established，进入本条例兜底处罚；已有其他规定时 .negated，应优先适用其他规定；未核定时不定。"
     scopeNote := "只判断是否进入第1款兜底处罚路径；不比较其他法律、法规的具体处罚内容，也不判断违反列举条文之外的其他款处罚路径。"
     externalFacts := ["其他有关法律、法规已对处罚机关和处罚方式作出规定。"] },
   fun otherLawCovers => otherLawCovers.not⟩

theorem fallback_penalty_applies_iff (otherLawCovers : FactStatus) :
    fallbackPenaltyApplies.expected otherLawCovers = .established ↔
      otherLawCovers = .negated := by
  simp [fallbackPenaltyApplies, not_eq_established_iff]

theorem fallback_penalty_edges :
    fallbackPenaltyApplies.expected .negated = .established ∧
    fallbackPenaltyApplies.expected .established = .negated ∧
    fallbackPenaltyApplies.expected .undetermined = .undetermined := by
  decide

/-- 第50条第1款罚款幅度：有违法所得的为违法所得1倍以上5倍以下，没有违法所得的为30万元以下。输出为罚款金额合法的状态。 -/
@[legal_model] def fineTier1Lawful :
    LegalModel (Option Nat → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 50) "1"
        "法律、法规未作规定的，由市场监督管理部门或者其他有关行政部门责令改正，可以根据情节单处或者并处警告、没收违法所得、处以违法所得1倍以上5倍以下的罚款，没有违法所得的，处以30万元以下的罚款；情节严重的，责令停业整顿、吊销营业执照。"
     methods := [.literal]
     conclusion := "有违法所得时罚款金额在违法所得1倍至5倍之间为合法；没有违法所得时罚款金额不超过30万元为合法；金额缺失或事实未定时不定。"
     scopeNote := "金额均以分计，30万元等于30000000分；只核第1款罚款幅度，不核警告、没收违法所得、责令停业整顿或吊销营业执照等其他处罚，也不核是否具有从轻减轻情节。有违法所得但金额为零属于输入矛盾，保持不定。"
     assumptions := ["1倍以上5倍以下及30万元以下均含本数；有违法所得的金额须为正数。"]
     externalFacts := ["是否有违法所得、违法所得金额（分）、罚款金额（分）。"] },
   fun proceeds fine hasProceeds =>
     match hasProceeds with
     | .established =>
       match proceeds, fine with
       | some p, some f =>
         if 0 < p then
           if p ≤ f ∧ f ≤ 5 * p then .established else .negated
         else .undetermined
       | _, _ => .undetermined
     | .negated =>
       match fine with
       | some f => if f ≤ 30000000 then .established else .negated
       | none => .undetermined
     | .undetermined => .undetermined⟩

theorem fine_tier1_lawful_iff (p f : Nat) (hp : 0 < p) :
    fineTier1Lawful.expected (some p) (some f) .established = .established ↔
      p ≤ f ∧ f ≤ 5 * p := by
  by_cases h : p ≤ f ∧ f ≤ 5 * p <;> simp [fineTier1Lawful, hp, h]

theorem fine_tier1_no_proceeds_iff (f : Nat) :
    fineTier1Lawful.expected none (some f) .negated = .established ↔
      f ≤ 30000000 := by
  by_cases h : f ≤ 30000000 <;> simp [fineTier1Lawful, h]

theorem fine_tier1_edges :
    fineTier1Lawful.expected (some 100) (some 100) .established = .established ∧
    fineTier1Lawful.expected (some 100) (some 500) .established = .established ∧
    fineTier1Lawful.expected (some 100) (some 99) .established = .negated ∧
    fineTier1Lawful.expected (some 100) (some 501) .established = .negated ∧
    fineTier1Lawful.expected none (some 30000000) .negated = .established ∧
    fineTier1Lawful.expected none (some 30000001) .negated = .negated := by
  decide

theorem fine_tier1_missing (p f : Option Nat) :
    fineTier1Lawful.expected p f .undetermined = .undetermined ∧
    fineTier1Lawful.expected none f .established = .undetermined ∧
    fineTier1Lawful.expected p none .negated = .undetermined := by
  refine ⟨by simp [fineTier1Lawful], ?_, ?_⟩
  · cases f <;> rfl
  · rfl

theorem fine_tier1_zero_proceeds_undetermined (f : Nat) :
    fineTier1Lawful.expected (some 0) (some f) .established = .undetermined := by
  simp [fineTier1Lawful]

/-- 第50条第2款罚款幅度：有违法所得的为违法所得1倍以上10倍以下，没有违法所得的为50万元以下。输出为罚款金额合法的状态。 -/
@[legal_model] def fineTier2Lawful :
    LegalModel (Option Nat → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 50) "2"
        "经营者违反本条例第二十二条规定的，由有关行政部门责令改正，可以根据情节单处或者并处警告、没收违法所得、处以违法所得1倍以上10倍以下的罚款，没有违法所得的，处以50万元以下的罚款；情节严重的，责令停业整顿、吊销营业执照。"
     methods := [.literal]
     conclusion := "有违法所得时罚款金额在违法所得1倍至10倍之间为合法；没有违法所得时罚款金额不超过50万元为合法；金额缺失或事实未定时不定。"
     scopeNote := "金额均以分计，50万元等于50000000分；只核第2款预付款违法行为的罚款幅度，不核其他处罚种类及情节。有违法所得但金额为零属于输入矛盾，保持不定。"
     assumptions := ["1倍以上10倍以下及50万元以下均含本数；有违法所得的金额须为正数。"]
     externalFacts := ["是否有违法所得、违法所得金额（分）、罚款金额（分）。"] },
   fun proceeds fine hasProceeds =>
     match hasProceeds with
     | .established =>
       match proceeds, fine with
       | some p, some f =>
         if 0 < p then
           if p ≤ f ∧ f ≤ 10 * p then .established else .negated
         else .undetermined
       | _, _ => .undetermined
     | .negated =>
       match fine with
       | some f => if f ≤ 50000000 then .established else .negated
       | none => .undetermined
     | .undetermined => .undetermined⟩

theorem fine_tier2_lawful_iff (p f : Nat) (hp : 0 < p) :
    fineTier2Lawful.expected (some p) (some f) .established = .established ↔
      p ≤ f ∧ f ≤ 10 * p := by
  by_cases h : p ≤ f ∧ f ≤ 10 * p <;> simp [fineTier2Lawful, hp, h]

theorem fine_tier2_no_proceeds_iff (f : Nat) :
    fineTier2Lawful.expected none (some f) .negated = .established ↔
      f ≤ 50000000 := by
  by_cases h : f ≤ 50000000 <;> simp [fineTier2Lawful, h]

theorem fine_tier2_edges :
    fineTier2Lawful.expected (some 100) (some 100) .established = .established ∧
    fineTier2Lawful.expected (some 100) (some 1000) .established = .established ∧
    fineTier2Lawful.expected (some 100) (some 99) .established = .negated ∧
    fineTier2Lawful.expected (some 100) (some 1001) .established = .negated ∧
    fineTier2Lawful.expected none (some 50000000) .negated = .established ∧
    fineTier2Lawful.expected none (some 50000001) .negated = .negated := by
  decide

theorem fine_tier2_zero_proceeds_undetermined (f : Nat) :
    fineTier2Lawful.expected (some 0) (some f) .established = .undetermined := by
  simp [fineTier2Lawful]

theorem fine_tier2_missing (p f : Option Nat) :
    fineTier2Lawful.expected p f .undetermined = .undetermined ∧
    fineTier2Lawful.expected none f .established = .undetermined ∧
    fineTier2Lawful.expected p none .negated = .undetermined := by
  refine ⟨by simp [fineTier2Lawful], ?_, ?_⟩
  · cases f <;> rfl
  · rfl

/-- 两款罚款幅度的差异：同一违法所得和罚款金额在一般条款不合法、在预付款条款合法。 -/
theorem tier2_allows_fine_rejected_by_tier1 :
    fineTier1Lawful.expected (some 100) (some 600) .established = .negated ∧
    fineTier2Lawful.expected (some 100) (some 600) .established = .established := by
  decide

/-- 第50条第1款“无违法所得”上限与“违法所得1分”上限之间的法定断崖。 -/
theorem tier1_no_proceeds_cap_cliff :
    fineTier1Lawful.expected none (some 30000000) .negated = .established ∧
    fineTier1Lawful.expected (some 1) (some 30000000) .established = .negated := by
  decide

/-- 第50条第2款“无违法所得”上限与“违法所得1分”上限之间的法定断崖。 -/
theorem tier2_no_proceeds_cap_cliff :
    fineTier2Lawful.expected none (some 50000000) .negated = .established ∧
    fineTier2Lawful.expected (some 1) (some 50000000) .established = .negated := by
  decide

-- Art 51
/-- 主动消除减轻危害、轻微及时改正无危害后果、初次违法危害轻微及时改正三类从宽情形。输出为法定情形成立状态。 -/
@[legal_model] def leniencyEligible :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 51) "1"
        "经营者主动消除或者减轻违法行为危害后果的，违法行为轻微并及时改正且没有造成危害后果的，或者初次违法且危害后果轻微并及时改正的，依照《中华人民共和国行政处罚法》的规定从轻、减轻或者不予处罚。"
     methods := [.literal, .systematic]
     conclusion := "主动消除或者减轻危害后果，或者违法行为轻微并及时改正且没有造成危害后果，或者初次违法且危害后果轻微并及时改正，三类情形之一成立时 .established；全部被否定时 .negated；其余未核事实保持不定。"
     scopeNote := "只判断第51条所列从轻、减轻或者不予处罚的法定情形是否成立；不评价行政处罚法上的从轻、减轻、不予处罚之间如何选择，也不核处罚机关裁量。"
     externalFacts := ["主动消除或者减轻违法行为危害后果、违法行为轻微、及时改正、没有造成危害后果、初次违法、危害后果轻微。"] },
   fun activeMitigate mild timelyCorrected noHarm firstOffense minorHarm =>
     activeMitigate.or
       (((mild.and timelyCorrected).and noHarm).or
         ((firstOffense.and minorHarm).and timelyCorrected))⟩

theorem leniency_eligible_iff
    (activeMitigate mild timelyCorrected noHarm firstOffense minorHarm : FactStatus) :
    leniencyEligible.expected activeMitigate mild timelyCorrected noHarm firstOffense minorHarm = .established ↔
      activeMitigate = .established ∨
        (((mild = .established ∧ timelyCorrected = .established) ∧ noHarm = .established) ∨
         ((firstOffense = .established ∧ minorHarm = .established) ∧ timelyCorrected = .established)) := by
  simp [leniencyEligible, or_eq_established_iff, FactStatus.and_eq_established_iff]

theorem leniency_active_mitigation_sufficient
    (mild timelyCorrected noHarm firstOffense minorHarm : FactStatus) :
    leniencyEligible.expected .established mild timelyCorrected noHarm firstOffense minorHarm = .established := by
  rfl

theorem leniency_minor_corrected_sufficient
    (activeMitigate firstOffense minorHarm : FactStatus) :
    leniencyEligible.expected activeMitigate .established .established .established firstOffense minorHarm = .established := by
  cases activeMitigate <;> rfl

theorem leniency_first_offense_sufficient
    (activeMitigate mild noHarm : FactStatus) :
    leniencyEligible.expected activeMitigate mild .established noHarm .established .established = .established := by
  cases activeMitigate <;> cases mild <;> cases noHarm <;> decide

theorem leniency_edges :
    leniencyEligible.expected .negated .negated .negated .negated .negated .negated = .negated ∧
    leniencyEligible.expected .negated .established .established .established .negated .negated = .established ∧
    leniencyEligible.expected .negated .negated .established .negated .established .established = .established ∧
    leniencyEligible.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined := by
  decide

-- 回归检查条款定位与引用顺序。
example :
    let location := fun s : CnLaw.LawSource.SourceText =>
      (s.provision.article, s.provision.paragraph)
    [complaintMechanismBreach.reading.source, mediationOrganizationTimelyBreach.reading.source,
     complaintAdmissible.reading.source, complaintProcessingTimely.reading.source,
     rejectionNoticeBreach.reading.source, mediationDeadlineWithin.reading.source,
     mediationFailureTerminationBreach.reading.source, delegationWithoutConsentBreach.reading.source,
     appraisalDesignationBreach.reading.source, samplingInspectionEligibilityBreach.reading.source,
     samplingInspectionQualificationBreach.reading.source, fraudPunitiveEligible.reading.source,
     fallbackPenaltyApplies.reading.source, fineTier1Lawful.reading.source,
     fineTier2Lawful.reading.source, leniencyEligible.reading.source].map location =
    [(44,"1"), (45,"1"), (46,"1"), (46,"2"), (46,"2"), (46,"3"), (46,"3"), (46,"4"),
     (47,"1"), (47,"2"), (47,"2"), (49,"1"), (50,"1"), (50,"1"), (50,"2"), (51,"1")] := by rfl

end CnLaw.Semantics.CivilCommercial.ConsumerProtection.ImplementationRemedies

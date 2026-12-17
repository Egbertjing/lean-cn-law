import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 统计资料同级提供、部门公布主体与保密例外
《中华人民共和国统计法》2024-09-13 修正。
https://www.stats.gov.cn/xxgk/zcfggz/tjfl2020/202410/P020241211632705411409.pdf

统计法第23、25、27、29条。按同一传递方向、机构身份及资料版本核定。同级提供只核义务范围，传递条件、时效和保密措施另核。汇总后仍可推断身份的资料也须核保护状态。其他法定保密事由未明时不得直接认定应公开。
-/

namespace CnLaw.Semantics.Economic.Statistics.Sharing
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的条件，供下列法定替代路径使用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "只有反面事实明确成立，才可排除相应例外"]
private theorem absent (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 一次按一个身份核对两类制度的适用范围。 -/
@[legal_model] structure Duties where
  retention : FactStatus
  sharing : FactStatus

@[legal_model] def institutions :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Duties) :=
  ⟨{ source := ⟨⟨.registered "cn_05_003", "2024-09-13", 23, "1"⟩,
        "县级以上人民政府统计机构和有关部门以及乡、镇人民政府，应当按照国家有关规定建立统计资料的保存、管理制度。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_003", "2024-09-13", 23, "2"⟩,
        "县级以上人民政府统计机构和有关部门建立健全统计信息共享机制，明确统计信息的共享范围、标准和程序。"⟩, .relatedProvision, "共享机制的主体范围。"⟩]
     conclusion := "县级以上政府统计机构和有关部门同时适用两款，乡镇人民政府适用第一款。"
     scopeNote := "县级以上只限定前两类主体。第二款核建立健全机制及明确共享范围、标准和程序的义务，不判断具体移交是否合法。"
     externalFacts := ["政府层级、是否政府统计机构、是否有关部门、是否乡镇人民政府。"] },
   fun countyOrAbove statistics department township =>
     let covered := countyOrAbove.and (statistics.or department)
     ⟨covered.or township, covered⟩⟩

theorem retention_iff (l s d t : FactStatus) :
    (institutions.expected l s d t).retention = .established ↔
    (l = .established ∧ (s = .established ∨ d = .established)) ∨ t = .established := by
  simp only [institutions, either, FactStatus.and_eq_established_iff]

theorem sharing_implies_retention (l s d t : FactStatus)
    (h : (institutions.expected l s d t).sharing = .established) :
    (institutions.expected l s d t).retention = .established := by
  apply (retention_iff ..).mpr
  obtain ⟨hl, hs⟩ := (FactStatus.and_eq_established_iff l (s.or d)).mp h
  exact .inl ⟨hl, (either ..).mp hs⟩

theorem township_only (s d : FactStatus) :
    (institutions.expected .negated s d .established).retention = .established ∧
    (institutions.expected .negated s d .established).sharing = .negated := ⟨rfl, rfl⟩

/-- 县级以上政府有关部门向政府统计机构提供或报送的两类资料。 -/
@[legal_model] structure ToStatistics where
  provide : FactStatus
  report : FactStatus

@[legal_model] def outbound :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → ToStatistics) :=
  ⟨{ source := ⟨⟨.registered "cn_05_003", "2024-09-13", 25, "1"⟩,
        "县级以上人民政府有关部门应当及时向本级人民政府统计机构提供统计所需的行政记录资料和国民经济核算所需的财务资料、财政资料及其他资料，并按照统计调查制度的规定及时向本级人民政府统计机构报送其组织实施统计调查取得的有关资料。"⟩
     methods := [.literal]
     conclusion := "同级关系约束两路。统计所需行政记录、核算所需资料适用及时提供，部门组织实施调查取得的相关资料适用按制度及时报送。"
     scopeNote := "主体资格另核，仅判定本条传递义务范围。两类资料可以重合，不相互抵销。"
     externalFacts := ["收件机构是否同级，是否为统计所需行政记录、国民经济核算所需财务财政等资料、该部门组织实施调查所得有关资料。"] },
   fun sameLevel administrative accounting survey =>
     ⟨sameLevel.and (administrative.or accounting), sameLevel.and survey⟩⟩

theorem provide_iff (l a c s : FactStatus) :
    (outbound.expected l a c s).provide = .established ↔
    l = .established ∧ (a = .established ∨ c = .established) := by
  simp only [outbound, FactStatus.and_eq_established_iff, either]

theorem report_iff (l a c s : FactStatus) :
    (outbound.expected l a c s).report = .established ↔
    l = .established ∧ s = .established := FactStatus.and_eq_established_iff _ _

theorem different_level (a c s : FactStatus) :
    (outbound.expected .negated a c s).provide = .negated ∧
    (outbound.expected .negated a c s).report = .negated := ⟨rfl, rfl⟩

theorem overlapping_material (a : FactStatus) :
    (outbound.expected .established a .established .established).provide = .established ∧
    (outbound.expected .established a .established .established).report = .established :=
  ⟨(provide_iff ..).mpr ⟨rfl, .inr rfl⟩, (report_iff ..).mpr ⟨rfl, rfl⟩⟩

@[legal_model] def inbound :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_003", "2024-09-13", 25, "2"⟩,
        "县级以上人民政府统计机构应当及时向本级人民政府有关部门提供有关统计资料。"⟩
     methods := [.literal]
     conclusion := "县级以上政府统计机构应当及时向本级政府有关部门提供有关统计资料。"
     scopeNote := "反向提供按本款的有关统计资料核对。第一款所列资料类别不作为本款的附加条件。"
     externalFacts := ["接收方是否为本级政府有关部门，统计资料是否为本款有关资料。"] },
   fun matchingDepartment relevant => matchingDepartment.and relevant⟩

theorem inbound_iff (m r : FactStatus) :
    inbound.expected m r = .established ↔ m = .established ∧ r = .established :=
  FactStatus.and_eq_established_iff _ _

/-- 发布者身份与具体资料的公开义务分别核，前者不能自行解除保密约束。 -/
@[legal_model] def departmentPublisher :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_003", "2024-09-13", 27, "1"⟩,
        "县级以上人民政府有关部门统计调查取得的统计资料，由本部门按照国家有关规定公布。"⟩
     methods := [.literal]
     conclusion := "县级以上政府有关部门调查取得的统计资料，法定公布主体指向取得资料的本部门。"
     scopeNote := "只确认本条所称本部门身份，不决定资料可否公布，也不排除其他依据下的发布职权。"
     externalFacts := ["部门行政层级、资料是否由该有关部门统计调查取得、拟议公布主体是否为该部门。"] },
   fun countyOrAbove surveyedByDepartment sameDepartment =>
     countyOrAbove.and (surveyedByDepartment.and sameDepartment)⟩

theorem publisher_iff (l s d : FactStatus) :
    departmentPublisher.expected l s d = .established ↔
    l = .established ∧ s = .established ∧ d = .established := by
  simp only [departmentPublisher, FactStatus.and_eq_established_iff]

theorem report_does_not_transfer (a c : FactStatus) :
    (outbound.expected .established a c .established).report = .established ∧
    departmentPublisher.expected .established .established .negated = .negated := ⟨rfl, rfl⟩

/-- 保密事实按拟公开的同一版本核对，含汇总后仍受保护的资料。 -/
@[legal_model] structure Release where
  countyOrAbove : FactStatus
  statisticsSurvey : FactStatus
  departmentSurvey : FactStatus
  protectedIdentity : FactStatus
  otherConfidential : FactStatus

@[legal_model] def publicDuty :
    LegalModel (Release → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_003", "2024-09-13", 29, "1"⟩,
        "县级以上人民政府统计机构和有关部门统计调查取得的统计资料，除依法应当保密的外，应当及时公开，供社会公众查询。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_05_003", "2024-09-13", 28, "1"⟩,
        "统计调查中获得的能够识别或者推断单个统计调查对象身份的资料，任何单位和个人不得对外提供、泄露，不得用于统计以外的目的。"⟩, .relatedProvision, "能识别或者推断单个调查对象身份的资料不得对外提供。"⟩]
     conclusion := "应及时公开供公众查询，须为县级以上政府统计机构或有关部门调查所得且已排除依法应保密情形。"
     scopeNote := "限本条公开义务，不推出实际公布或所有处理合法。身份保护按第二十八条独立核定，其他保密事由另核。"
     externalFacts := ["取得机构和层级、统计调查来源。",
       "同一公开版本是否受到第二十八条保护，是否有其他法定保密事由。"] },
   fun x =>
     x.countyOrAbove.and ((x.statisticsSurvey.or x.departmentSurvey).and
       (x.protectedIdentity.or x.otherConfidential).not)⟩

theorem public_duty_iff (x : Release) :
    publicDuty.expected x = .established ↔
    x.countyOrAbove = .established ∧
    (x.statisticsSurvey = .established ∨ x.departmentSurvey = .established) ∧
    x.protectedIdentity = .negated ∧ x.otherConfidential = .negated := by
  simp only [publicDuty, FactStatus.and_eq_established_iff, either, absent, FactStatus.or_eq_negated_iff]

theorem confidentiality_pending (s : FactStatus) :
    publicDuty.expected ⟨.established, s, .established, .negated, .undetermined⟩ =
    .undetermined := by
  cases s <;> rfl

theorem protected_department_data (c : FactStatus) :
    departmentPublisher.expected .established .established .established = .established ∧
    publicDuty.expected ⟨.established, .negated, .established, .established, c⟩ = .negated :=
  ⟨rfl, rfl⟩

theorem internal_only (p c : FactStatus) :
    (outbound.expected .established .established .negated .negated).provide = .established ∧
    publicDuty.expected ⟨.established, .negated, .negated, p, c⟩ = .negated := ⟨rfl, rfl⟩

end CnLaw.Semantics.Economic.Statistics.Sharing

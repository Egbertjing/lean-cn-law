import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 预防未成年人犯罪法不良行为干预、学校告知与返校条件
《中华人民共和国预防未成年人犯罪法》2020-12-26修订，2021-06-01施行。
https://tjca.miit.gov.cn/zwgk/zcwj/flfg/art/2021/art_9e4015c0908a45d1ae98d0bc6bc95899.html
-/

namespace CnLaw.Semantics.Social.JuvenileEducation.EarlyIntervention
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取以任一事实确认为成立条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取以任一事实确被排除为否定条件"]
private theorem failed (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "否定要件不能由待定代替"]
private theorem absent (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_model] def guardianGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_013", "2021-06-01", 29, "1"⟩,
        "未成年人的父母或者其他监护人发现未成年人有不良行为的，应当及时制止并加强管教。"⟩
     methods := [.literal]
     conclusion := "监护人发现不良行为后应及时制止并加强管教，缺一即有缺项。"
     scopeNote := "限父母或者其他监护人。发现事实针对第28条意义的不良行为。"
     externalFacts := ["监护人是否发现该未成年人有不良行为、是否及时制止、是否加强管教。"] },
   fun found stopped guidance => found.and (stopped.and guidance).not⟩

theorem guardian_gap_iff (f s g : FactStatus) :
    guardianGap.expected f s g = .established ↔
      f = .established ∧ (s = .negated ∨ g = .negated) := by
  simp only [guardianGap, FactStatus.and_eq_established_iff, absent, failed]

@[legal_model] def localGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_013", "2021-06-01", 30, "1"⟩,
        "公安机关、居民委员会、村民委员会发现本辖区内未成年人有不良行为的，应当及时制止，并督促其父母或者其他监护人依法履行监护职责。"⟩
     methods := [.literal]
     conclusion := "发现本辖区内未成年人有不良行为，须及时制止，并督促监护人依法履责。"
     scopeNote := "限公安机关、居民委员会、村民委员会，只核本条规定的辖区内情形。"
     externalFacts := ["是否属本辖区、该主体是否发现不良行为、是否及时制止、是否督促监护人依法履责。"] },
   fun localCase found stopped urged =>
     (localCase.and found).and (stopped.and urged).not⟩

theorem local_gap_iff (l f s u : FactStatus) :
    localGap.expected l f s u = .established ↔
      (l = .established ∧ f = .established) ∧ (s = .negated ∨ u = .negated) := by
  simp only [localGap, FactStatus.and_eq_established_iff, absent, failed]

theorem separate_follow_up (l : FactStatus) :
    guardianGap.expected .established .established .negated = .established ∧
    localGap.expected l .established .established .negated = l := by
  cases l <;> exact ⟨rfl, rfl⟩

@[legal_model] structure SchoolResponse where
  baselineDuty : FactStatus
  discretion : FactStatus

@[legal_model] def school :
    LegalModel (FactStatus → FactStatus → FactStatus → SchoolResponse) :=
  ⟨{ source := ⟨⟨.registered "cn_06_013", "2021-06-01", 31, "1"⟩,
        "学校对有不良行为的未成年学生，应当加强管理教育，不得歧视；对拒不改正或者情节严重的，学校可以根据情况予以处分或者采取以下管理教育措施："⟩
     methods := [.literal]
     conclusion := "有不良行为的未成年学生，学校应加强管理教育且不得歧视。拒不改正或情节严重时可以视情况处分或采取管理教育措施。"
     scopeNote := "只核第31条本身的权限门槛，不选择具体措施，不排除第33条等其他依据。"
     externalFacts := ["该校未成年学生是否有法定不良行为、是否拒不改正、情节是否严重。"] },
   fun behavior refusal serious =>
     ⟨behavior, behavior.and (refusal.or serious)⟩⟩

theorem discretion_iff (b r s : FactStatus) :
    (school.expected b r s).discretion = .established ↔
      b = .established ∧ (r = .established ∨ s = .established) := by
  simp only [school, FactStatus.and_eq_established_iff, either]

theorem baseline_without_discretion :
    (school.expected .established .negated .negated).baselineDuty = .established ∧
    (school.expected .established .negated .negated).discretion = .negated ∧
    (school.expected .established .negated .established).discretion = .established ∧
    (school.expected .established .established .negated).discretion = .established :=
  ⟨rfl, rfl, rfl, rfl⟩

@[legal_model] def noticeGap :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_013", "2021-06-01", 32, "1"⟩,
        "学校和家庭应当加强沟通，建立家校合作机制。学校决定对未成年学生采取管理教育措施的，应当及时告知其父母或者其他监护人；未成年学生的父母或者其他监护人应当支持、配合学校进行管理教育。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨school.reading.source, .relatedProvision, "第31条的权限不证明已决定采取措施。"⟩]
     conclusion := "学校决定采取管理教育措施而未及时告知父母或者其他监护人的，存在告知缺项。"
     scopeNote := "按实际决定判断，决定依据不限第31条。单独处分是否兼属管理教育措施另核。"
     externalFacts := ["学校是否已决定对未成年学生采取管理教育措施，是否及时告知其父母或者其他监护人。"] },
   fun decided informed => decided.and informed.not⟩

theorem notice_gap_iff (d i : FactStatus) :
    noticeGap.expected d i = .established ↔
      d = .established ∧ i = .negated := by
  simp only [noticeGap, FactStatus.and_eq_established_iff, absent]

theorem discretion_before_decision (d : FactStatus) :
    (school.expected .established .negated .established).discretion = .established ∧
    noticeGap.expected d .negated = d :=
  ⟨rfl, FactStatus.and_established d⟩

@[legal_model] structure Attendance where
  contactAndInquire : FactStatus
  urgeReturn : FactStatus

@[legal_model] def attendance :
    LegalModel (FactStatus → FactStatus → FactStatus → Attendance) :=
  ⟨{ source := ⟨⟨.registered "cn_06_013", "2021-06-01", 34, "1"⟩,
        "未成年学生旷课、逃学的，学校应当及时联系其父母或者其他监护人，了解有关情况；无正当理由的，学校和未成年学生的父母或者其他监护人应当督促其返校学习。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_06_013", "2021-06-01", 28, "1.2"⟩,
        "（二）多次旷课、逃学；"⟩, .relatedProvision, "本条联系义务未照搬第28条的多次表述。"⟩]
     conclusion := "发生旷课或逃学，学校应及时联系监护人并了解情况。无正当理由时学校与监护人应督促返校。"
     scopeNote := "只核第34条义务，既不追加次数门槛，也不从一次普通缺勤推定旷课或逃学。"
     externalFacts := ["未成年学生是否旷课、是否逃学、是否有正当理由。"] },
   fun absentClass truant justified =>
     let event := absentClass.or truant
     ⟨event, event.and justified.not⟩⟩

theorem contact_iff (a t j : FactStatus) :
    (attendance.expected a t j).contactAndInquire = .established ↔
      a = .established ∨ t = .established :=
  either a t

theorem urge_return_iff (a t j : FactStatus) :
    (attendance.expected a t j).urgeReturn = .established ↔
      (a = .established ∨ t = .established) ∧ j = .negated := by
  simp only [attendance, FactStatus.and_eq_established_iff, either, absent]

theorem reason_outstanding :
    (attendance.expected .established .negated .undetermined).contactAndInquire = .established ∧
    (attendance.expected .established .negated .undetermined).urgeReturn = .undetermined ∧
    (attendance.expected .negated .established .negated).urgeReturn = .established :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] structure GroupResponse where
  stopPromptly : FactStatus
  reportImmediately : FactStatus

@[legal_model] def group :
    LegalModel (FactStatus → FactStatus → FactStatus → GroupResponse) :=
  ⟨{ source := ⟨⟨.registered "cn_06_013", "2021-06-01", 37, "1"⟩,
        "未成年人的父母或者其他监护人、学校发现未成年人组织或者参加实施不良行为的团伙，应当及时制止；发现该团伙有违法犯罪嫌疑的，应当立即向公安机关报告。"⟩
     methods := [.literal]
     conclusion := "发现组织或参加团伙须及时制止。发现该团伙有违法犯罪嫌疑还须立即向公安机关报告。"
     scopeNote := "限监护人或学校已发现未成年人组织或参加相关团伙的路径。不裁断单独获知其他团伙线索时的义务。"
     externalFacts := ["同一主体是否发现未成年人组织或参加实施不良行为的团伙，是否发现该团伙有违法犯罪嫌疑。"] },
   fun organized joined suspected =>
     let found := organized.or joined
     ⟨found, found.and suspected⟩⟩

theorem report_iff (o j s : FactStatus) :
    (group.expected o j s).reportImmediately = .established ↔
      (o = .established ∨ j = .established) ∧ s = .established := by
  simp only [group, FactStatus.and_eq_established_iff, either]

theorem same_group (s : FactStatus) :
    (group.expected .negated .established s).stopPromptly = .established ∧
    (group.expected .negated .established s).reportImmediately = s :=
  ⟨rfl, FactStatus.established_and s⟩

end CnLaw.Semantics.Social.JuvenileEducation.EarlyIntervention

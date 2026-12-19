import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国医师法》培训、定期考核与执业保障
2021-08-20 通过，2022-03-01 施行。
https://wjw.beijing.gov.cn/zwgk_20040/zcwj2022/flfg/202304/t20230407_2992842.html

第14、24条核对执业范围与文书禁令，第38、40条分开培训制度与机构义务，
第42条从考核到期满复考，第49条核对执业保护。每次只问同一主体、同一事项。
三值表示成立、否定、待核。各项事实独立核实，互相冲突的证据填待核。
-/

namespace CnLaw.Semantics.Physicians.AssessmentTraining
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "在指定的三值前提确证前暂不评价结果"]
private def within (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

@[legal_auxiliary "归约三值前提与输出同时确证的条件"]
private theorem within_iff (s r : FactStatus) :
    within s r = .established ↔ s = .established ∧ r = .established := by
  cases s <;> simp [within]

@[legal_auxiliary "归约三值析取的确证条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 分开一般通道的培训、考核要件和能否直接援用该通道。 -/
@[legal_model] def expansion : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_076", "2022-03-01"⟩ 14 "3"
       "医师经相关专业培训和考核合格，可以增加执业范围。法律、行政法规对医师从事特定范围执业活动的资质条件有规定的，从其规定。"
     methods := [.literal]
     conclusion := "一般通道须经相关专业培训并考核合格。特定资质规则适用或未查清时留待另核。"
     scopeNote := "仅核医师增加执业范围，不推断已办变更或满足特别规定。"
     externalFacts := ["医师身份、相关专业培训、考核合格、另有适用的法律或行政法规资质规定。"] },
   fun physician training pass special =>
     let ordinary := within physician (training.and pass)
     (ordinary, within special.not ordinary)⟩

theorem physician_expansion_route (p t a s : FactStatus) :
    (expansion.expected p t a s).2 = .established ↔
      s = .negated ∧ p = .established ∧ t = .established ∧ a = .established := by
  cases s <;> simp [expansion, within_iff, FactStatus.and_eq_established_iff, FactStatus.not]

theorem physician_special_reserved (s : FactStatus) (h : s ≠ .negated) :
    expansion.expected .established .established .established s =
      (.established, .undetermined) := by
  cases s <;> first | rfl | contradiction

/-- 同一医师对病历等医学文书及有关资料的行为，销毁单独核对是否擅自。 -/
@[legal_model] structure RecordFacts where
  concealed : FactStatus
  forged : FactStatus
  altered : FactStatus
  destroyed : FactStatus
  lacksAuthorityToDestroy : FactStatus

@[legal_model] def records : LegalModel (FactStatus → RecordFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_076", "2022-03-01"⟩ 24 "1"
       "医师实施医疗、预防、保健措施，签署有关医学证明文件，必须亲自诊查、调查，并按照规定及时填写病历等医学文书，不得隐匿、伪造、篡改或者擅自销毁病历等医学文书及有关资料。"
     methods := [.literal]
     conclusion := "前三种行为分别受禁，销毁还要核实有无擅自性质。"
     scopeNote := "只核医师在本款场景中的文书禁令。"
     externalFacts := ["主体与场景、各行为、销毁权限。"] },
   fun scope f => within scope (f.concealed.or (f.forged.or
     (f.altered.or (f.destroyed.and f.lacksAuthorityToDestroy))))⟩

theorem physician_records_prohibition (p : FactStatus) (f : RecordFacts) :
    records.expected p f = .established ↔ p = .established ∧
      (f.concealed = .established ∨ f.forged = .established ∨ f.altered = .established ∨
       f.destroyed = .established ∧ f.lacksAuthorityToDestroy = .established) := by
  simp only [records, within_iff, either, FactStatus.and_eq_established_iff]

@[legal_model] def certificate : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_076", "2022-03-01"⟩ 24 "2"
       "医师不得出具虚假医学证明文件以及与自己执业范围无关或者与执业类别不相符的医学证明文件。"
     methods := [.literal]
     conclusion := "虚假、与执业范围无关、类别不符各自足以触发禁令。"
     scopeNote := "核对医师出具的同一医学证明文件，不推断处罚。"
     externalFacts := ["医师出具该文件、虚假、范围无关、类别不符。"] },
   fun issued falsehood unrelated mismatch => within issued (falsehood.or (unrelated.or mismatch))⟩

theorem physician_certificate_prohibition (i f u m : FactStatus) :
    certificate.expected i f u m = .established ↔
      i = .established ∧ (f = .established ∨ u = .established ∨ m = .established) := by
  simp only [certificate, within_iff, either]

/-- 就国家住院医师规范化培训制度核对各项保障，不考评个人成绩。 -/
@[legal_model] structure Residency where
  system : FactStatus
  teachingIncentives : FactStatus
  benefitsDuringTraining : FactStatus
  strictProcess : FactStatus
  strictFinalAssessment : FactStatus

@[legal_model] def residencyMeasures : LegalModel (Residency → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_076", "2022-03-01"⟩ 38 "1"
       "国家建立健全住院医师规范化培训制度，健全临床带教激励机制，保障住院医师培训期间待遇，严格培训过程管理和结业考核。"
     methods := [.literal]
     conclusion := "培训期间待遇、过程管理和结业考核均须单查，不能仅凭制度建立和带教激励推定。"
     scopeNote := "仅核国家制度层面的并列要求，不设个人参加条件。"
     externalFacts := ["制度、临床带教激励机制、待遇保障、严格过程管理与严格结业考核的落实情况。"] },
   fun f => f.system.and (f.teachingIncentives.and (f.benefitsDuringTraining.and
     (f.strictProcess.and f.strictFinalAssessment)))⟩

theorem physician_residency_safeguards (f : Residency) :
    residencyMeasures.expected f = .established ↔
      f.system = .established ∧ f.teachingIncentives = .established ∧
      f.benefitsDuringTraining = .established ∧ f.strictProcess = .established ∧
      f.strictFinalAssessment = .established := by
  simp only [residencyMeasures, FactStatus.and_eq_established_iff]

@[legal_model] def ongoingEducation : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_076", "2022-03-01"⟩ 40 "1"
       "医疗卫生机构应当合理调配人力资源，按照规定和计划保证本机构医师接受继续医学教育。"
     methods := [.literal]
     conclusion := "合理调配人力与保证本机构医师按规定和计划接受继续医学教育须同时落实。"
     scopeNote := "按医疗卫生机构核对第1款，不推断个人考核结果。"
     externalFacts := ["医疗卫生机构、合理调配人力、按规定保障教育、按计划保障教育。"] },
   fun institution staff rules plan => within institution (staff.and (rules.and plan))⟩

theorem physician_education_guarantee (i s r p : FactStatus) :
    ongoingEducation.expected i s r p = .established ↔
      i = .established ∧ s = .established ∧ r = .established ∧ p = .established := by
  simp only [ongoingEducation, within_iff, FactStatus.and_eq_established_iff]

/-- 前项问是否有本款考核权限，后项单列受托途径，供第3款核验。 -/
@[legal_model] def assessors : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_076", "2022-03-01"⟩ 42 "2"
       "县级以上人民政府卫生健康主管部门或者其委托的医疗卫生机构、行业组织应当按照医师执业标准，对医师的业务水平、工作业绩和职业道德状况进行考核，考核周期为三年。对具有较长年限执业经历、无不良行为记录的医师，可以简化考核程序。"
     methods := [.literal]
     conclusion := "主管部门可直接考核，医疗卫生机构或行业组织须获对应委托。"
     scopeNote := "同一身份同时核为直接主管部门与受托类别时，两项均待复核。不评价考核质量。"
     externalFacts := ["县级以上人民政府卫生健康主管部门、医疗卫生机构或行业组织、前述主管部门对该主体的委托。"] },
   fun authority eligible delegated =>
     let entrusted := eligible.and delegated
     if authority = .established ∧ eligible = .established then
       (.undetermined, .undetermined)
     else (authority.or entrusted, entrusted)⟩

theorem physician_assessor_authority (a e d : FactStatus) :
    (assessors.expected a e d).1 = .established ↔
      ¬(a = .established ∧ e = .established) ∧
      (a = .established ∨ e = .established ∧ d = .established) := by
  cases a <;> cases e <;> cases d <;> decide

@[legal_model] def simplified : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := assessors.reading.source
     methods := [.literal]
     conclusion := "执业经历较长且无不良行为记录方可依本句简化。"
     scopeNote := "不推定实际简化或免考，不自定年限。"
     externalFacts := ["医师身份、较长年限执业经历、存在不良行为记录。"] },
   fun physician long adverse => within physician (long.and adverse.not)⟩

theorem physician_simplification_conditions (p l a : FactStatus) :
    simplified.expected p l a = .established ↔
      p = .established ∧ l = .established ∧ a = .negated := by
  cases a <;> simp [simplified, within_iff, FactStatus.and_eq_established_iff, FactStatus.not]

/-- 从外部核定的基准日计算周期对应日。第二参数是拟采用的整年数。 -/
@[legal_model] def cycleEnd : LegalModel (Ymd → Nat → Option Ymd) :=
  ⟨{ source := assessors.reading.source
     methods := [.literal]
     conclusion := "周期固定为三个公历年，简化程序不改变周期。"
     scopeNote := "不确定各地的起算日或具体考试日。"
     assumptions := ["计算对应日，无对应日取目标月末。日期无效或年数不符不输出日期。"]
     externalFacts := ["周期基准日、拟定年数。"] },
   fun start years => if years = 3 then start.addMonthsClamped? 36 else none⟩

theorem physician_cycle_exact (d : Ymd) (n : Nat) :
    cycleEnd.expected d n = none ↔ n ≠ 3 ∨ d.valid = false := by
  by_cases h : n = 3 <;> simp [cycleEnd, h, Ymd.addMonthsClamped?]

theorem physician_cycle_neighbors (d : Ymd) :
    cycleEnd.expected d 2 = none ∧ cycleEnd.expected d 3 = d.addMonthsClamped? 36 ∧
    cycleEnd.expected d 4 = none := by
  exact ⟨rfl, rfl, rfl⟩

@[legal_model] def resultFiling : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_076", "2022-03-01"⟩ 42 "3"
       "受委托的机构或者组织应当将医师考核结果报准予注册的卫生健康主管部门备案。"
     supporting := [⟨assessors.reading.source, .relatedProvision, "第2款限定委托来源与受托类别。"⟩]
     methods := [.literal, .systematic]
     conclusion := "受托考核方须将该医师考核结果报准予注册的卫生健康主管部门备案。"
     scopeNote := "只查受托方对既有结果的报备履行，不评价主管部门直接考核时的手续。"
     externalFacts := ["直接主管部门身份、受托类别、相应委托、已报该结果备案、接收方为准予注册的主管部门。"] },
   fun a e d sent recipient =>
     within (assessors.expected a e d).2
       (sent.and recipient)⟩

theorem physician_result_recipient (a e d s r : FactStatus) :
    resultFiling.expected a e d s r = .established ↔
      a ≠ .established ∧ e = .established ∧ d = .established ∧
      s = .established ∧ r = .established := by
  cases a <;> cases e <;>
    simp [resultFiling, assessors, within_iff, FactStatus.and_eq_established_iff]

example (d s r : FactStatus) :
    assessors.expected .established .established d = (.undetermined, .undetermined) ∧
    resultFiling.expected .established .established d s r = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 独立核对拟定的整月数，避免把不合限与起算日缺证混为一谈。 -/
@[legal_model] def suspensionBand : LegalModel (Nat → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_04_076", "2022-03-01"⟩ 42 "4"
       "对考核不合格的医师，县级以上人民政府卫生健康主管部门应当责令其暂停执业活动三个月至六个月，并接受相关专业培训。暂停执业活动期满，再次进行考核，对考核合格的，允许其继续执业。"
     methods := [.literal]
     conclusion := "三个月至六个月包含两端。"
     scopeNote := "只核整月方案，不排除区间内另以具体日期确定的期间。" },
   fun n => decide (3 ≤ n ∧ n ≤ 6)⟩

@[legal_model] def suspensionEnd : LegalModel (Ymd → Nat → Option Ymd) :=
  ⟨{ source := suspensionBand.reading.source
     methods := [.literal]
     conclusion := "仅对在法定范围内的整月方案按公历加月。"
     scopeNote := "只计算期满对应日，不认定命令已经生效。"
     assumptions := ["以核定基准日加月，无对应日取月末。"]
     externalFacts := ["暂停基准日和整月数。"] },
   fun d n => if suspensionBand.expected n then d.addMonthsClamped? n else none⟩

theorem physician_pause_exact (d : Ymd) (n : Nat) :
    suspensionEnd.expected d n = none ↔ n < 3 ∨ 6 < n ∨ d.valid = false := by
  cases h : d.valid <;> simp [suspensionEnd, suspensionBand, Ymd.addMonthsClamped?, h] <;> omega

theorem physician_pause_neighbors (d : Ymd) :
    suspensionEnd.expected d 2 = none ∧
    suspensionEnd.expected d 3 = d.addMonthsClamped? 3 ∧
    suspensionEnd.expected d 4 = d.addMonthsClamped? 4 ∧
    suspensionEnd.expected d 5 = d.addMonthsClamped? 5 ∧
    suspensionEnd.expected d 6 = d.addMonthsClamped? 6 ∧
    suspensionEnd.expected d 7 = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 第一项问是否应责令暂停并接受相关专业培训。第二项问命令是否落实两项要求。 -/
@[legal_model] def correctiveOrder : LegalModel
    (FactStatus → FactStatus → FactStatus → Nat → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := suspensionBand.reading.source
     methods := [.literal]
     conclusion := "医师定期考核不合格即触发两项要求，暂停期合限不能替代培训。"
     scopeNote := "按县级以上人民政府卫生健康主管部门核对。第二项核对给定整月方案。"
     externalFacts := ["医师及主管部门身份吻合、定期考核不合格、责令暂停、所定整月数、要求接受相关专业培训。"] },
   fun scope failed pause n train =>
     let duty := within scope failed
     (duty, within duty ((pause.and (.ofBool (suspensionBand.expected n))).and train))⟩

theorem physician_order_requirements (s f p t : FactStatus) (n : Nat) :
    (correctiveOrder.expected s f p n t).2 = .established ↔
      (s = .established ∧ f = .established) ∧
      (p = .established ∧ (3 ≤ n ∧ n ≤ 6)) ∧ t = .established := by
  simp only [correctiveOrder, within_iff, FactStatus.and_eq_established_iff, suspensionBand]
  cases h : decide (3 ≤ n ∧ n ≤ 6) <;> simp_all [FactStatus.ofBool] <;> omega

theorem physician_training_not_optional (n : Nat) (p : FactStatus) :
    correctiveOrder.expected .established .established p n .negated =
      (.established, .negated) := by
  simp only [correctiveOrder]
  cases p <;> cases h : suspensionBand.expected n <;> rfl

/-- 已核实因本次定期考核不合格实际暂停。按拟复考日核期满，再核该日复考结果。
结果未出或未考填待核，否定仅指复考不合格。 -/
@[legal_model] def reassessment : LegalModel
    (FactStatus → Ymd → Nat → Ymd → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := suspensionBand.reading.source
     methods := [.literal]
     conclusion := "暂停期满应再考核，只有期满再考合格才从本款得到继续执业许可。"
     scopeNote := "两项分别问已到复考阶段、能否据此次复考继续执业。期前结果不作评价，不判注销。"
     assumptions := ["以期满对应日为已届满的首个比较日，不推断日内时刻。"]
     externalFacts := ["该医师因定期考核不合格实际暂停、基准日、整月数、拟复考日、当日复考合格情况。"] },
   fun scope start n day passed =>
     let due := match suspensionEnd.expected start n with
       | none => FactStatus.undetermined
       | some last => within scope (if day.valid then .ofBool (last.le day) else .undetermined)
     (due, within due passed)⟩

theorem physician_retest_sequence (s : FactStatus) (d day : Ymd) (n : Nat) (p : FactStatus) :
    (reassessment.expected s d n day p).2 = .established ↔
      (∃ last, suspensionEnd.expected d n = some last ∧ s = .established ∧
        day.valid = true ∧ last.le day = true) ∧ p = .established := by
  cases h : suspensionEnd.expected d n with
  | none => simp [reassessment, h, within_iff]
  | some last =>
    cases v : day.valid <;> cases l : last.le day <;>
      simp [reassessment, h, within_iff, v, l, FactStatus.ofBool]

theorem physician_retest_invalid (s p : FactStatus) (d day : Ymd) (n : Nat)
    (h : suspensionEnd.expected d n = none ∨ day.valid = false ∨ s ≠ .established) :
    reassessment.expected s d n day p = (.undetermined, .undetermined) := by
  cases e : suspensionEnd.expected d n <;>
    rcases h with h | h | h <;> simp_all [reassessment, within]

theorem physician_retest_timing (d last day : Ymd) (n : Nat)
    (e : suspensionEnd.expected d n = some last) (v : day.valid = true) (p : FactStatus) :
    reassessment.expected .established d n day p =
      if last.le day then (.established, p) else (.negated, .undetermined) := by
  cases h : last.le day <;> simp [reassessment, e, v, h, within, FactStatus.ofBool]

theorem physician_due_on_anniversary (d last : Ymd) (n : Nat)
    (e : suspensionEnd.expected d n = some last) (v : last.valid = true) (p : FactStatus) :
    reassessment.expected .established d n last p = (.established, p) := by
  rw [physician_retest_timing d last last n e v p]
  simp [Ymd.le]

/-- 任一组织或个人。前两项已含依法、正常的限定。手段包括经核定的其他同类方式。 -/
@[legal_model] structure Interference where
  obstructLawfulPractice : FactStatus
  disturbNormalWorkOrLife : FactStatus
  qualifyingMeans : FactStatus
  dignityInfringed : FactStatus
  safetyInfringed : FactStatus

@[legal_model] def practiceProtection : LegalModel (FactStatus → Interference → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_076", "2022-03-01"⟩ 49 "3"
       "禁止任何组织或者个人阻碍医师依法执业，干扰医师正常工作、生活；禁止通过侮辱、诽谤、威胁、殴打等方式，侵犯医师的人格尊严、人身安全。"
     methods := [.literal]
     conclusion := "阻碍依法执业、干扰正常工作生活各自受禁。后段另核手段与侵害。"
     scopeNote := "只问同一行为是否命中本款，不判损害赔偿或治安责任。"
     externalFacts := ["受保护者为医师、阻碍或干扰、侮辱诽谤威胁殴打等手段、人格尊严或人身安全受到侵害。"] },
   fun physician f => within physician (f.obstructLawfulPractice.or (f.disturbNormalWorkOrLife.or
     (f.qualifyingMeans.and (f.dignityInfringed.or f.safetyInfringed))))⟩

theorem physician_interference_routes (p : FactStatus) (f : Interference) :
    practiceProtection.expected p f = .established ↔
      p = .established ∧ (f.obstructLawfulPractice = .established ∨
      f.disturbNormalWorkOrLife = .established ∨ f.qualifyingMeans = .established ∧
      (f.dignityInfringed = .established ∨ f.safetyInfringed = .established)) := by
  simp only [practiceProtection, within_iff, either, FactStatus.and_eq_established_iff]

-- 闰日、月末、早一天、期满未出结果、期满合格、次日不合格。
example : cycleEnd.expected ⟨2024, 2, 29⟩ 3 = some ⟨2027, 2, 28⟩ := by decide
example : suspensionEnd.expected ⟨2024, 11, 31⟩ 3 = none := by decide
example :
    let check := reassessment.expected .established ⟨2023, 11, 30⟩ 3
    check ⟨2024, 2, 28⟩ .established = (.negated, .undetermined) ∧
    check ⟨2024, 2, 29⟩ .undetermined = (.established, .undetermined) ∧
    check ⟨2024, 2, 29⟩ .established = (.established, .established) ∧
    check ⟨2024, 3, 1⟩ .negated = (.established, .negated) := by decide

-- 按原文顺序同时锁定主引和辅引的条款位置。
example :
    let pos := fun p : LawSource.Provision => (p.article, p.paragraph)
    let refs := fun r : Interpretation.Reading LawSource.SourceText =>
      (pos r.source.provision, r.supporting.map fun s => pos s.source.provision)
    [refs expansion.reading,
     refs records.reading,
     refs certificate.reading,
     refs residencyMeasures.reading,
     refs ongoingEducation.reading,
     refs assessors.reading,
     refs simplified.reading,
     refs cycleEnd.reading,
     refs resultFiling.reading,
     refs suspensionBand.reading,
     refs suspensionEnd.reading,
     refs correctiveOrder.reading,
     refs reassessment.reading,
     refs practiceProtection.reading] =
    [((14, "3"), []),
     ((24, "1"), []),
     ((24, "2"), []),
     ((38, "1"), []),
     ((40, "1"), []),
     ((42, "2"), []),
     ((42, "2"), []),
     ((42, "2"), []),
     ((42, "3"), [(42, "2")]),
     ((42, "4"), []),
     ((42, "4"), []),
     ((42, "4"), []),
     ((42, "4"), []),
     ((49, "3"), [])] := by rfl

end CnLaw.Semantics.Physicians.AssessmentTraining

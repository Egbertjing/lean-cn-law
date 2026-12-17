import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国母婴保健法》婚前检查、产前诊断与手术同意
2017-11-04 第二次修正，2017-11-05 施行。
https://wjw.beijing.gov.cn/zwgk_20040/zcwj2022/flfg/202304/t20230407_2992827.html

第8、9条区分检查范围与暂缓事由，第16至18条区分意见、措施与诊断，
第19条第1款另核同意和签署。每次只核同一对象、同一阶段的事实。
疾病依第38条及适用规范由外部核定。否定只针对所问要件，缺证或证据冲突记未定。
-/

namespace CnLaw.Semantics.Social.MaternalInfantHealth.MedicalAdvice
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的确证条件，供不同条文的逻辑证明复用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第8、9条 -/

/-- 婚检所涉疾病类别，不表示检查结果。 -/
@[legal_model, legal_non_action] inductive Disease where
  | hereditary -- 严重遗传性疾病
  | infectious -- 指定传染病
  | mental -- 有关精神病
  deriving DecidableEq

@[legal_model] def diseases : LegalModel (List Disease) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_06_011", "2017-11-05"⟩ 8 "1"
       "婚前医学检查包括对下列疾病的检查:"
     methods := [.literal]
     conclusion := "逐项检查三类疾病，不能用某类结果阴性代替其他项目。"
     scopeNote := "只核明列内容，不排除其他检查。"
     supporting := [
       ⟨LawSource.SourceText.inEdition ⟨"cn_06_011", "2017-11-05"⟩ 8 "1.1"
         "（一）严重遗传性疾病；", .relatedProvision, "第一类。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_06_011", "2017-11-05"⟩ 8 "1.2"
         "（二）指定传染病；", .relatedProvision, "第二类。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_06_011", "2017-11-05"⟩ 8 "1.3"
         "（三）有关精神病。", .relatedProvision, "第三类。"⟩] },
   [.hereditary, .infectious, .mental]⟩

@[legal_model] def diseaseTerms : LegalModel.EnumerationMapping diseases :=
  { entries := [("严重遗传性疾病", [.hereditary]), ("指定传染病", [.infectious]),
                ("有关精神病", [.mental])] }

@[legal_model] def completeExam : LegalModel ((Disease → FactStatus) → FactStatus) :=
  ⟨{ source := diseases.reading.source
     supporting := diseases.reading.supporting
     methods := [.literal]
     conclusion := "明列项目全部已查才确认覆盖。"
     scopeNote := "不判断检查证明效力。"
     externalFacts := ["每类是否实际检查。"] },
   fun checked => FactStatus.all (diseases.expected.map checked)⟩

theorem complete_iff (f : Disease → FactStatus) :
    completeExam.expected f = .established ↔
      f .hereditary = .established ∧ f .infectious = .established ∧ f .mental = .established := by
  simp only [completeExam, diseases, List.map, FactStatus.all,
    FactStatus.and_eq_established_iff, and_true]

/-- 只查机构出具义务已触发而尚未出具的情形。 -/
@[legal_model] def certificateDue : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := diseases.reading.source.atPosition 8 "2"
       "经婚前医学检查，医疗保健机构应当出具婚前医学检查证明。"
     methods := [.literal]
     conclusion := "经婚检即负出具义务，不以发现疾病为条件。"
     scopeNote := "是否已构成婚检独立核定，不用项目核对结果推定。"
     externalFacts := ["经婚检、该机构已出具相应证明。"] },
   fun examined issued => examined.and issued.not⟩

theorem outstanding_iff (e i : FactStatus) :
    certificateDue.expected e i = .established ↔ e = .established ∧ i = .negated := by
  cases e <;> cases i <;> decide

/-- 两项疾病事实各自连同对应病期核定。返回共同触发条件及医师尚未提出意见的状态。 -/
@[legal_model] def deferral :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := diseases.reading.source.atPosition 9 "1"
       "经婚前医学检查，对患指定传染病在传染期内或者有关精神病在发病期内的，医师应当提出医学意见；准备结婚的男女双方应当暂缓结婚。"
     methods := [.literal]
     conclusion := "婚检后任一病期条件成立即触发医师意见和双方暂缓义务，未提意见不推迟暂缓义务。"
     scopeNote := "不判断登记或婚姻效力。"
     externalFacts := ["经婚检、指定传染病在传染期、有关精神病在发病期、医师已提出意见。"] },
   fun examined infectiousPhase mentalEpisode given =>
     let duty := examined.and (infectiousPhase.or mentalEpisode)
     (duty, duty.and given.not)⟩

theorem defer_iff (e i m g : FactStatus) :
    (deferral.expected e i m g).1 = .established ↔
      e = .established ∧ (i = .established ∨ m = .established) := by
  simp only [deferral, FactStatus.and_eq_established_iff, either]

theorem advice_missing (m : FactStatus) :
    deferral.expected .established .established m .negated = (.established, .established) := by
  cases m <;> rfl

example : deferral.expected .established .negated .undetermined .negated =
    (.undetermined, .undetermined) := by decide

/-! ## 第16、17条 -/

/-- 发现或怀疑均针对育龄夫妻患严重遗传性疾病。第二项只查已有意见可供依循。 -/
@[legal_model] def coupleAdvice :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := diseases.reading.source.atPosition 16 "1"
       "医师发现或者怀疑患严重遗传性疾病的育龄夫妻，应当提出医学意见。育龄夫妻应当根据医师的医学意见采取相应的措施。"
     methods := [.literal]
     conclusion := "发现或怀疑即应提出意见。核对夫妻据此采取措施的具体依据时还要查实际意见。"
     scopeNote := "第二项不判夫妻是否履行，不指定措施种类。"
     externalFacts := ["医师发现、怀疑、已向该夫妻提出相应意见。"] },
   fun found suspected given =>
     let duty := found.or suspected
     (duty, duty.and given)⟩

theorem suspicion_and_basis (given : FactStatus) :
    coupleAdvice.expected .negated .established given = (.established, given) := by
  cases given <;> rfl

theorem measures_basis_iff (f s g : FactStatus) :
    (coupleAdvice.expected f s g).2 = .established ↔
      (f = .established ∨ s = .established) ∧ g = .established := by
  simp only [coupleAdvice, FactStatus.and_eq_established_iff, either]

@[legal_model] def diagnosisDue :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := diseases.reading.source.atPosition 17 "1"
       "经产前检查，医师发现或者怀疑胎儿异常的，应当对孕妇进行产前诊断。"
     methods := [.literal]
     conclusion := "检查后怀疑异常即足以触发诊断要求。"
     scopeNote := "不推定已完成诊断，不授权强制实施。"
     externalFacts := ["经产前检查、医师发现异常、医师怀疑异常。"] },
   fun exam found suspected => exam.and (found.or suspected)⟩

theorem diagnosis_iff (e f s : FactStatus) :
    diagnosisDue.expected e f s = .established ↔
      e = .established ∧ (f = .established ∨ s = .established) := by
  simp only [diagnosisDue, FactStatus.and_eq_established_iff, either]

/-! ## 第18条 -/

@[legal_model, legal_non_action] inductive Ground where
  | fetalDisease -- 胎儿严重遗传性疾病
  | fetalDefect -- 胎儿严重缺陷
  | maternalRisk -- 孕妇严重疾病所致的继续妊娠风险
  deriving DecidableEq

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := diseases.reading.source.atPosition 18 "1"
       "经产前诊断，有下列情形之一的，医师应当向夫妻双方说明情况，并提出终止妊娠的医学意见:"
     methods := [.literal]
     conclusion := "三项为择一事由，可以并存。"
     scopeNote := "只列本条事由。"
     supporting := [
       ⟨diseases.reading.source.atPosition 18 "1.1"
         "（一）胎儿患严重遗传性疾病的；", .relatedProvision, "第一项针对胎儿。"⟩,
       ⟨diseases.reading.source.atPosition 18 "1.2"
         "（二）胎儿有严重缺陷的；", .relatedProvision, "缺陷须严重。"⟩,
       ⟨diseases.reading.source.atPosition 18 "1.3"
         "（三）因患严重疾病，继续妊娠可能危及孕妇生命安全或者严重危害孕妇健康的。",
         .relatedProvision, "生命与健康风险择一，均须有严重疾病因果联系。"⟩] },
   [.fetalDisease, .fetalDefect, .maternalRisk]⟩

@[legal_model] def groundTerms : LegalModel.EnumerationMapping grounds :=
  { entries := [("胎儿患严重遗传性疾病的", [.fetalDisease]),
                ("胎儿有严重缺陷的", [.fetalDefect]),
                ("因患严重疾病，继续妊娠可能危及孕妇生命安全或者严重危害孕妇健康的", [.maternalRisk])] }

/-- 风险分别核定与孕妇严重疾病的因果联系，不把并存的其他风险记在该病名下。 -/
@[legal_model] structure Findings where
  fetalDisease : FactStatus
  severeDefect : FactStatus
  lifeRiskFromSevereDisease : FactStatus
  seriousHealthRiskFromSevereDisease : FactStatus

@[legal_model] def groundStatus (f : Findings) : Ground → FactStatus
  | .fetalDisease => f.fetalDisease
  | .fetalDefect => f.severeDefect
  | .maternalRisk => f.lifeRiskFromSevereDisease.or f.seriousHealthRiskFromSevereDisease

/-- 医师向夫妻双方说明情况并提出终止妊娠医学意见的共同触发条件。 -/
@[legal_model] def explanationAndAdvice : LegalModel (FactStatus → Findings → FactStatus) :=
  ⟨{ source := grounds.reading.source
     supporting := grounds.reading.supporting
     methods := [.literal]
     conclusion := "经诊断且至少一项成立，两项义务同时触发。"
     scopeNote := "不从诊断义务推定已经诊断，不推定同意或手术合法。"
     externalFacts := ["产前诊断是否完成、胎儿病情及缺陷、因严重疾病继续妊娠的两种风险。"] },
   fun diagnosed f => diagnosed.and
     ((grounds.expected.map (groundStatus f)).foldr FactStatus.or .negated)⟩

theorem advice_iff (d : FactStatus) (f : Findings) :
    explanationAndAdvice.expected d f = .established ↔
      d = .established ∧ (f.fetalDisease = .established ∨ f.severeDefect = .established ∨
        f.lifeRiskFromSevereDisease = .established ∨
        f.seriousHealthRiskFromSevereDisease = .established) := by
  simp only [explanationAndAdvice, grounds, List.map, List.foldr, groundStatus,
    FactStatus.and_eq_established_iff, either, reduceCtorEq, or_false]

theorem suspicion_before_diagnosis (f : Findings) :
    diagnosisDue.expected .established .negated .established = .established ∧
    explanationAndAdvice.expected .negated f = .negated := by
  exact ⟨rfl, rfl⟩

theorem health_risk_decides (risk : FactStatus) :
    explanationAndAdvice.expected .established ⟨.negated, .negated, .negated, risk⟩ = risk := by
  cases risk <;> rfl

example : explanationAndAdvice.expected .undetermined
    ⟨.negated, .established, .negated, .negated⟩ = .undetermined := by decide

/-! ## 第19条第1款 -/

/-- 接受服务的项目类别。 -/
@[legal_model, legal_non_action] inductive Service where
  | termination -- 终止妊娠
  | ligation -- 结扎手术
  deriving DecidableEq

@[legal_model] def services : LegalModel (List Service) :=
  ⟨{ source := diseases.reading.source.atPosition 19 "1"
       "依照本法规定施行终止妊娠或者结扎手术"
     methods := [.literal]
     conclusion := "两类服务分别核对本人或监护人的意见。"
     scopeNote := "限依本法施行的项目。" },
   [.termination, .ligation]⟩

@[legal_model] def serviceTerms : LegalModel.EnumerationMapping services :=
  { entries := [("终止妊娠", [.termination]), ("结扎手术", [.ligation])] }

/-- 同一人对同一项目的意思和签署事实。签署反对意见也算签署，不算同意。 -/
@[legal_model] structure Response where
  agrees : FactStatus
  signed : FactStatus

/-- 本人和监护人的记录按项目分别取证。无行为能力未核定时不代选主体。 -/
@[legal_model] def consent :
    LegalModel (Service → FactStatus → (Service → Response) → (Service → Response) → FactStatus) :=
  ⟨{ source := diseases.reading.source.atPosition 19 "1"
       "依照本法规定施行终止妊娠或者结扎手术，应当经本人同意，并签署意见。本人无行为能力的，应当经其监护人同意，并签署意见。"
     methods := [.literal]
     conclusion := "本人无行为能力时改核监护人。同意和签署须由同一适格主体就同一项目作出。"
     scopeNote := "仅核本款，不推定近亲属为监护人，不判断其他规范的适用或能否实施。"
     externalFacts := ["本人是否无行为能力、本人及其监护人各自的同意与签署。"] },
   fun service incapable patient guardian =>
     match incapable with
     | .established => (guardian service).agrees.and (guardian service).signed
     | .negated => (patient service).agrees.and (patient service).signed
     | .undetermined => .undetermined⟩

theorem consent_iff (s : Service) (i : FactStatus) (p g : Service → Response) :
    consent.expected s i p g = .established ↔
      (i = .negated ∧ (p s).agrees = .established ∧ (p s).signed = .established) ∨
      (i = .established ∧ (g s).agrees = .established ∧ (g s).signed = .established) := by
  cases i <;> simp [consent, FactStatus.and_eq_established_iff]

theorem capacity_pending (s : Service) (p g : Service → Response) :
    consent.expected s .undetermined p g = .undetermined := by rfl

/-- 医师应说明并提意见时，本人同意仍不能补上缺少的签署。 -/
theorem advice_without_signature (other : FactStatus) (g : Service → Response) :
    explanationAndAdvice.expected .established ⟨other, .established, .negated, .negated⟩ =
      .established ∧
    consent.expected .termination .negated (fun _ => ⟨.established, .negated⟩) g =
      .negated := by
  cases other <;> exact ⟨rfl, rfl⟩

theorem guardian_signature (s : Service) (p : Service → Response) (signed : FactStatus) :
    consent.expected s .established p (fun _ => ⟨.established, signed⟩) = signed := by
  cases signed <;> rfl

example :
    let p : Service → Response
      | .termination => ⟨.established, .established⟩
      | .ligation => ⟨.negated, .established⟩
    consent.expected .termination .negated p p = .established ∧
    consent.expected .ligation .negated p p = .negated := by decide

-- 按原文顺序复核各判断及其子项定位，避免规则不变而条款错移。
example :
    [diseases.reading.source, certificateDue.reading.source, deferral.reading.source,
     coupleAdvice.reading.source, diagnosisDue.reading.source, grounds.reading.source,
     services.reading.source, consent.reading.source].map
       (fun s => (s.provision.article, s.provision.paragraph)) =
    [(8, "1"), (8, "2"), (9, "1"), (16, "1"), (17, "1"), (18, "1"), (19, "1"), (19, "1")] := by
  rfl

example :
    (completeExam.reading.supporting ++ explanationAndAdvice.reading.supporting).map
      (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
    [(8, "1.1"), (8, "1.2"), (8, "1.3"), (18, "1.1"), (18, "1.2"), (18, "1.3")] := by
  rfl

end CnLaw.Semantics.Social.MaternalInfantHealth.MedicalAdvice

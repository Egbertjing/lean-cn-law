import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 测绘法测量标志保护、用后查验与违规致损
《中华人民共和国测绘法》2017-04-27第二次修订，2017-07-01施行。
https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=91395
-/

namespace CnLaw.Semantics.Administrative.SurveyingMapping.MarkerProtection
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取中任一输入确证即可成立"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 对同一测量标志，永久性与临时性互斥。在用时无须先查清属于哪一类。 -/
@[legal_model] def directInterference :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_018", "2017-07-01", 41, "1"⟩,
        "任何单位和个人不得损毁或者擅自移动永久性测量标志和正在使用中的临时性测量标志，不得侵占永久性测量标志用地，不得在永久性测量标志安全控制范围内从事危害测量标志安全和使用效能的活动。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_018", "2017-07-01", 41, "2"⟩,
        "本法所称永久性测量标志，是指各等级的三角点、基线点、导线点、军用控制点、重力点、天文点、水准点和卫星定位点的觇标和标石标志，以及用于地形测图、工程测量和形变测量的固定标志和海底大地点设施。"⟩, .relatedProvision, "永久性测量标志的法定范围。"⟩]
     conclusion := "永久性标志及正在使用的临时性标志均禁止损毁或擅自移动。"
     scopeNote := "对象已确认为两种标志之一。永久性待核但正在使用时，两类标志均受本禁令保护。"
     externalFacts := ["标志是否永久性、行为时是否正在使用，是否损毁、是否擅自移动。"] },
   fun permanent active damaged movedWithoutAuthority =>
     (permanent.or active).and (damaged.or movedWithoutAuthority)⟩

theorem interference_iff (p a d m : FactStatus) :
    directInterference.expected p a d m = .established ↔
      (p = .established ∨ a = .established) ∧
      (d = .established ∨ m = .established) := by
  simp only [directInterference, FactStatus.and_eq_established_iff, either]

theorem active_marker (p : FactStatus) :
    directInterference.expected p .established .negated .established = .established := by
  cases p <;> rfl

theorem idle_marker (p : FactStatus) :
    directInterference.expected p .negated .established .negated = p := by
  cases p <;> rfl

@[legal_model] structure Site where
  occupation : FactStatus
  dangerousActivity : FactStatus

@[legal_model] def protectedSite :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Site) :=
  ⟨{ source := directInterference.reading.source
     methods := [.literal]
     conclusion := "侵占用地与控制范围内从事危险活动分别判断，两项均限永久性标志。"
     scopeNote := "控制范围内的活动须危害测量标志安全和使用效能，不以已造成毁损为要件。"
     externalFacts := ["永久性及用地侵占事实，活动是否在安全控制范围内、是否危害安全和使用效能。"] },
   fun permanent occupied inside dangerous =>
     ⟨permanent.and occupied, permanent.and (inside.and dangerous)⟩⟩

theorem site_iff (p o i d : FactStatus) :
    ((protectedSite.expected p o i d).occupation = .established ↔
      p = .established ∧ o = .established) ∧
    ((protectedSite.expected p o i d).dangerousActivity = .established ↔
      p = .established ∧ i = .established ∧ d = .established) := by
  constructor <;> simp only [protectedSite, FactStatus.and_eq_established_iff]

theorem temporary_scope (o i d : FactStatus) :
    directInterference.expected .negated .established .established .negated = .established ∧
    (protectedSite.expected .negated o i d).occupation = .negated ∧
    (protectedSite.expected .negated o i d).dangerousActivity = .negated := ⟨rfl, rfl, rfl⟩

@[legal_model] def installation :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_018", "2017-07-01", 42, "1"⟩,
        "永久性测量标志的建设单位应当对永久性测量标志设立明显标记，并委托当地有关单位指派专人负责保管。"⟩
     methods := [.literal]
     conclusion := "建设单位既要设立明显标记，也要委托当地有关单位指派专人负责保管。"
     scopeNote := "限永久性测量标志建设单位，委托事实不证明使用后实际查验。"
     externalFacts := ["是否有明显标记、是否完成法定委托。"] },
   fun visible entrusted => visible.and entrusted⟩

theorem installation_iff (v e : FactStatus) :
    installation.expected v e = .established ↔
      v = .established ∧ e = .established :=
  FactStatus.and_eq_established_iff v e

@[legal_model] structure UseReview where
  surveyor : FactStatus
  missedExamination : FactStatus

@[legal_model] def markerUse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → UseReview) :=
  ⟨{ source := ⟨⟨.registered "cn_04_018", "2017-07-01", 44, "1"⟩,
        "测绘人员使用永久性测量标志，应当持有测绘作业证件，并保证测量标志的完好。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_04_018", "2017-07-01", 44, "2"⟩,
        "保管测量标志的人员应当查验测量标志使用后的完好状况。"⟩, .relatedProvision, "保管人员在使用后查验。"⟩]
     conclusion := "测绘人员使用永久性标志须持证并保证完好。使用后另查保管人员是否查验。"
     scopeNote := "限正在或已经使用的永久性标志。查验义务缺项按观察时点记录，不推断法定迟延。"
     externalFacts := ["使用人员是否持有测绘作业证件、是否保证标志完好、使用是否结束、保管人员是否已查验完好状况。"] },
   fun credential intact finished examined =>
     ⟨credential.and intact, finished.and examined.not⟩⟩

theorem surveyor_iff (c i f e : FactStatus) :
    (markerUse.expected c i f e).surveyor = .established ↔
      c = .established ∧ i = .established :=
  FactStatus.and_eq_established_iff c i

theorem after_use (f : FactStatus) :
    (markerUse.expected .established .established f .negated).surveyor = .established ∧
    (markerUse.expected .established .established f .negated).missedExamination = f :=
  ⟨rfl, FactStatus.and_established f⟩

theorem entrusted_but_unchecked :
    installation.expected .established .established = .established ∧
    (markerUse.expected .established .established .established .negated).missedExamination =
      .established ∧
    (markerUse.expected .established .negated .established .established).surveyor = .negated :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] def maintenance :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_018", "2017-07-01", 45, "2"⟩,
        "县级以上人民政府测绘地理信息主管部门应当按照规定检查、维护永久性测量标志。"⟩
     methods := [.literal]
     conclusion := "主管部门按规定检查、维护永久性测量标志，两项均须履行。"
     scopeNote := "限县级以上人民政府测绘地理信息主管部门。保管人员的用后查验不替代本款检查。"
     externalFacts := ["是否按规定检查、是否按规定维护。"] },
   fun inspected maintained => inspected.and maintained⟩

theorem maintenance_iff (i m : FactStatus) :
    maintenance.expected i m = .established ↔
      i = .established ∧ m = .established :=
  FactStatus.and_eq_established_iff i m

theorem different_roles (m : FactStatus) :
    (markerUse.expected .established .established .established .established).missedExamination =
      .negated ∧ maintenance.expected .established m = m :=
  ⟨rfl, FactStatus.established_and m⟩

/-- 只判第六十四条第五项的警告和责令改正路径，不排除同条其他独立事由。 -/
@[legal_model] def improperUse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_018", "2017-07-01", 64, "1.5"⟩,
        "（五）违反操作规程使用永久性测量标志，造成永久性测量标志毁损。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_04_018", "2017-07-01", 64, "1"⟩,
        "违反本法规定，有下列行为之一的，给予警告，责令改正，可以并处二十万元以下的罚款；对直接负责的主管人员和其他直接责任人员，依法给予处分；造成损失的，依法承担赔偿责任；构成犯罪的，依法追究刑事责任："⟩, .relatedProvision, "违反本法规定的列举行为对应警告、责令改正。"⟩,
       ⟨markerUse.reading.source, .relatedProvision, "使用中的完好义务。"⟩]
     conclusion := "违反本法规定，违反操作规程使用永久性标志并因此造成毁损，触发本项的警告和责令改正。"
     scopeNote := "限使用永久性标志。只判第五项，其他各项、罚款、处分、赔偿及刑责另核。"
     externalFacts := ["是否违反本法规定、是否违反操作规程、标志毁损是否由此造成。"] },
   fun unlawful breached causedDamage => unlawful.and (breached.and causedDamage)⟩

theorem improper_use_iff (u b d : FactStatus) :
    improperUse.expected u b d = .established ↔
      u = .established ∧ b = .established ∧ d = .established := by
  simp only [improperUse, FactStatus.and_eq_established_iff]

theorem causation_open (d : FactStatus) :
    (markerUse.expected .established .negated .established .established).surveyor = .negated ∧
    improperUse.expected .established .established d = d := by
  cases d <;> exact ⟨rfl, rfl⟩

end CnLaw.Semantics.Administrative.SurveyingMapping.MarkerProtection

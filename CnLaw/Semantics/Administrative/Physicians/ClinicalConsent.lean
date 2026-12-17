import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 医师法中的分情形告知、紧急救治与用药同意
《中华人民共和国医师法》2021-08-20 通过，2022-03-01 施行。
https://qsy.jinan.gov.cn/colqsy10166/art/2025/art_qsy10166_qsy69124.html
-/

namespace CnLaw.Semantics.Administrative.Physicians.ClinicalConsent
open CnLaw CnLaw.Organization

@[legal_auxiliary "析取确证只需一支确证"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "反面事实未定不能当作已排除"]
private theorem absent (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 每次只检查同一项手术、特殊检查或特殊治疗。 -/
@[legal_model] structure Disclosure where
  impossible : FactStatus
  inappropriate : FactStatus
  toldPatient : FactStatus
  patientAgreed : FactStatus
  toldRelative : FactStatus
  relativeAgreed : FactStatus

@[legal_model] def specificConsent : LegalModel (Disclosure → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2022-03-01", 25, "1"⟩,
        "医师在诊疗活动中应当向患者说明病情、医疗措施和其他需要告知的事项。需要实施手术、特殊检查、特殊治疗的，医师应当及时向患者具体说明医疗风险、替代医疗方案等情况，并取得其明确同意；不能或者不宜向患者说明的，应当向患者的近亲属说明，并取得其明确同意。"⟩
     methods := [.literal]
     conclusion := "以不能或不宜向患者说明为分支条件，说明和明确同意须在适用的同一路径上具备。"
     scopeNote := "仅核第二句的特别程序，不含一般告知、紧急处置或其他规范。"
     assumptions := ["分支事实未核时不代选受告知人，保留该分支待核状态。"]
     externalFacts := ["能否及是否适宜向患者说明、患者和近亲属身份。",
       "是否按各路径要求说明（患者路径含及时具体说明风险和替代方案等），相应主体是否明确同意。"] },
   fun d =>
     let substitute := d.impossible.or d.inappropriate
     (substitute.not.and (d.toldPatient.and d.patientAgreed)).or
       (substitute.and (d.toldRelative.and d.relativeAgreed))⟩

theorem specific_consent_iff (d : Disclosure) :
    specificConsent.expected d = .established ↔
      (d.impossible = .negated ∧ d.inappropriate = .negated) ∧
        d.toldPatient = .established ∧ d.patientAgreed = .established ∨
      (d.impossible = .established ∨ d.inappropriate = .established) ∧
        d.toldRelative = .established ∧ d.relativeAgreed = .established := by
  simp only [specificConsent, either, FactStatus.and_eq_established_iff, absent,
    FactStatus.or_eq_negated_iff]

theorem inappropriate_uses_relative (d : Disclosure) :
    specificConsent.expected { d with inappropriate := .established } =
      d.toldRelative.and d.relativeAgreed := by
  rcases d with ⟨i, _, _, _, r, c⟩
  cases i <;> cases r <;> cases c <;> rfl

theorem relative_cannot_replace_patient (r c : FactStatus) :
    specificConsent.expected ⟨.negated, .negated, .established, .negated, r, c⟩ =
      .negated := by rfl

@[legal_model] def clinicalResearch :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2022-03-01", 26, "1"⟩,
        "医师开展药物、医疗器械临床试验和其他医学临床研究应当符合国家有关规定，遵守医学伦理规范，依法通过伦理审查，取得书面知情同意。"⟩
     methods := [.literal]
     conclusion := "符合国家有关规定、遵守医学伦理规范、依法通过伦理审查、书面知情同意四项并列。"
     scopeNote := "限医师开展本条医学临床研究。普通诊疗中的明确同意未必是书面知情同意。"
     externalFacts := ["同一研究的规定符合性、伦理遵守、审查结果和书面知情同意分别核实。"] },
   fun compliant ethical reviewed written => (compliant.and ethical).and (reviewed.and written)⟩

theorem research_iff (c e r w : FactStatus) :
    clinicalResearch.expected c e r w = .established ↔
      (c = .established ∧ e = .established) ∧ r = .established ∧ w = .established := by
  simp only [clinicalResearch, FactStatus.and_eq_established_iff]

theorem review_cannot_replace_writing (c e r : FactStatus) :
    clinicalResearch.expected c e r .negated = .negated := by
  cases c <;> cases e <;> cases r <;> rfl

/-- 拒绝急救与立即实施相应措施的特别许可是两个独立问题。 -/
@[legal_model] structure RescueCheck where
  refusalBreach : FactStatus
  immediateRoute : FactStatus

@[legal_model] def rescue :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → RescueCheck) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2022-03-01", 27, "2"⟩,
        "因抢救生命垂危的患者等紧急情况，不能取得患者或者其近亲属意见的，经医疗机构负责人或者授权的负责人批准，可以立即实施相应的医疗措施。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_04_076", "2022-03-01", 27, "1"⟩,
        "对需要紧急救治的患者，医师应当采取紧急措施进行诊治，不得拒绝急救处置。"⟩, .relatedProvision,
        "第一款另列不得拒绝急救处置的义务，不能用第二款批准条件限缩。"⟩]
     conclusion := "紧急情况、意见不能取得、两种负责人中有一方批准才具备第二款路径。拒绝急救另核。"
     scopeNote := "仅核相应医疗措施。不评价全部诊治义务、民事责任或其他紧急处置依据。"
     externalFacts := ["急救需要与拒绝处置事实，是否属第二款紧急情况（不限生命垂危）。",
       "依法综合核定不能取得患者或者其近亲属意见，不能以患者未签字代替。",
       "医疗机构负责人批准及授权的负责人批准分别核实。"] },
   fun needs refused urgent unavailable head delegate =>
     ⟨needs.and refused, urgent.and (unavailable.and (head.or delegate))⟩⟩

theorem immediate_route_iff (n r u x h a : FactStatus) :
    (rescue.expected n r u x h a).immediateRoute = .established ↔
      u = .established ∧ x = .established ∧ (h = .established ∨ a = .established) := by
  simp only [rescue, FactStatus.and_eq_established_iff, either]

theorem refusal_independent_of_approval (n r u x h a : FactStatus) :
    (rescue.expected n r u x h a).refusalBreach = .established ↔
      n = .established ∧ r = .established := by
  simp only [rescue, FactStatus.and_eq_established_iff]

theorem delegate_preserves_unknown_opinion (n r h : FactStatus) :
    (rescue.expected n r .established .undetermined h .established).immediateRoute =
      .undetermined := by cases h <;> rfl

theorem refusal_without_immediate_route (u x : FactStatus) :
    let result := rescue.expected .established .established u x .negated .negated
    result.refusalBreach = .established ∧ result.immediateRoute = .negated := by
  cases u <;> cases x <;> exact ⟨rfl, rfl⟩

@[legal_model] def unlistedUse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2022-03-01", 29, "2"⟩,
        "在尚无有效或者更好治疗手段等特殊情况下，医师取得患者明确知情同意后，可以采用药品说明书中未明确但具有循证医学证据的药品用法实施治疗。医疗机构应当建立管理制度，对医师处方、用药医嘱的适宜性进行审核，严格规范医师用药行为。"⟩
     methods := [.literal]
     conclusion := "特殊情况、患者事先明确知情同意、说明书未明确的用法及循证医学证据须同时具备。"
     scopeNote := "仅核第二款首句许可路径。常规用药、机构审核义务及其他限制分开评价。"
     externalFacts := ["特殊情况依法核定，不把列举情形封闭化。",
       "患者本人明确知情同意及时序、说明书记载和对该用法的循证医学证据。"] },
   fun special priorConsent unlisted evidence =>
     (special.and priorConsent).and (unlisted.and evidence)⟩

theorem unlisted_use_iff (s p u e : FactStatus) :
    unlistedUse.expected s p u e = .established ↔
      (s = .established ∧ p = .established) ∧ u = .established ∧ e = .established := by
  simp only [unlistedUse, FactStatus.and_eq_established_iff]

theorem evidence_still_required (s p u : FactStatus) :
    unlistedUse.expected s p u .negated = .negated := by
  cases s <;> cases p <;> cases u <;> rfl

theorem relative_path_does_not_supply_patient_consent (p : FactStatus) :
    specificConsent.expected ⟨.established, .negated, .negated, .negated,
      .established, .established⟩ = .established ∧
    unlistedUse.expected .established p .established .established = p := by
  cases p <;> exact ⟨rfl, rfl⟩

example : specificConsent.expected
    ⟨.negated, .undetermined, .negated, .negated, .established, .established⟩ =
      .undetermined := by rfl

example : clinicalResearch.expected .established .established .undetermined .established =
    .undetermined := by rfl

example : (rescue.expected .established .negated .established .established
    .negated .established).immediateRoute = .established := by rfl

example : unlistedUse.expected .established .negated .established .established =
    .negated := by rfl

end CnLaw.Semantics.Administrative.Physicians.ClinicalConsent

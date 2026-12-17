import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 政府采购四种采购方式的法定事由与累计添购上限
《中华人民共和国政府采购法》2014-08-31 修正。
https://www.sac.gov.cn/xxgk/flfg/art/2015/art_554940d0594a40a6a877dfebf36f9f44.html

政府采购法第29至32条，限货物或服务。按同一项目分别核各项事由。一般适用条件、公开招标门槛、第27条批准及实施条例等程序另核。特殊性、供应唯一性和因果关系由外部查明。未证实的事实保留待定，金额均用已核实的分值。
-/

namespace CnLaw.Semantics.Economic.GovernmentProcurement.MethodGrounds
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的条件，供下列法定替代路径使用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_model] def invitation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_032", "2014-08-31", 29, "1"⟩,
        "符合下列情形之一的货物或者服务，可以依照本法采用邀请招标方式采购："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_032", "2014-08-31", 29, "1.1"⟩,
        "（一）具有特殊性，只能从有限范围的供应商处采购的；"⟩, .relatedProvision, "特殊性与供应商范围的联系。"⟩,
       ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 29, "1.2"⟩,
        "（二）采用公开招标方式的费用占政府采购项目总价值的比例过大的。"⟩, .relatedProvision, "费用比例路径。"⟩]
     conclusion := "特殊性导致仅能向有限范围采购，或者公开招标费用占比过大，可满足邀请招标事由。"
     scopeNote := "限货物或服务。供应商有限须对应项目特殊性。费用分母为项目总价值。"
     externalFacts := ["项目特殊性、由此导致的供应范围限制、公开招标费用占比是否过大。"] },
   fun special restricted costly => (special.and restricted).or costly⟩

theorem invitation_iff (s r c : FactStatus) :
    invitation.expected s r c = .established ↔
    (s = .established ∧ r = .established) ∨ c = .established := by
  simp only [invitation, either, FactStatus.and_eq_established_iff]

theorem limited_alone (s : FactStatus) :
    invitation.expected s .established .negated = s := by
  cases s <;> rfl

/-- 三种招标失败事实分别输入。技术或性质须与无法确定需求的事实相联系。 -/
@[legal_model] structure NegotiationFacts where
  noBidders : FactStatus
  noQualifiedBid : FactStatus
  failedRetender : FactStatus
  complexTechnology : FactStatus
  specialNature : FactStatus
  specificationsUnclear : FactStatus
  requirementsUnclear : FactStatus
  tooSlowForUrgency : FactStatus
  totalNotComputable : FactStatus

@[legal_model] def negotiation :
    LegalModel (NegotiationFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_032", "2014-08-31", 30, "1"⟩,
        "符合下列情形之一的货物或者服务，可以依照本法采用竞争性谈判方式采购："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_032", "2014-08-31", 30, "1.1"⟩,
        "（一）招标后没有供应商投标或者没有合格标的或者重新招标未能成立的；"⟩, .relatedProvision, "招标失败的替代情形。"⟩,
       ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 30, "1.2"⟩,
        "（二）技术复杂或者性质特殊，不能确定详细规格或者具体要求的；"⟩, .relatedProvision, "复杂性或特殊性与无法确定规格或要求。"⟩,
       ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 30, "1.3"⟩,
        "（三）采用招标所需时间不能满足用户紧急需要的；"⟩, .relatedProvision, "招标用时与用户紧急需要。"⟩,
       ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 30, "1.4"⟩,
        "（四）不能事先计算出价格总额的。"⟩, .relatedProvision, "价格总额不能事先计算。"⟩]
     conclusion := "任一项独立成立即可满足竞争性谈判的本条事由。"
     scopeNote := "限货物或服务。第一项前两种失败均指已经招标，尚未招标不算无人投标。"
     externalFacts := ["招标、重新招标及投标情况。",
       "技术复杂或性质特殊所致的规格或要求不能确定。",
       "招标所需时间能否满足用户紧急需要，是否不能预先计算价格总额。"] },
   fun x =>
     (x.noBidders.or (x.noQualifiedBid.or x.failedRetender)).or
       (((x.complexTechnology.or x.specialNature).and
         (x.specificationsUnclear.or x.requirementsUnclear)).or
        (x.tooSlowForUrgency.or x.totalNotComputable))⟩

theorem negotiation_iff (x : NegotiationFacts) :
    negotiation.expected x = .established ↔
    (x.noBidders = .established ∨ x.noQualifiedBid = .established ∨ x.failedRetender = .established) ∨
    ((x.complexTechnology = .established ∨ x.specialNature = .established) ∧
      (x.specificationsUnclear = .established ∨ x.requirementsUnclear = .established)) ∨
    x.tooSlowForUrgency = .established ∨ x.totalNotComputable = .established := by
  simp only [negotiation, either, FactStatus.and_eq_established_iff]

theorem urgency_independent (x : NegotiationFacts) :
    negotiation.expected { x with tooSlowForUrgency := .established } = .established := by
  exact (negotiation_iff _).mpr (.inr (.inr (.inl rfl)))

theorem complexity_alone (special : FactStatus) :
    negotiation.expected ⟨.negated, .negated, .negated, .established, special,
      .negated, .negated, .negated, .negated⟩ = .negated := rfl

/-- original、prior、next 均为分。prior 为同一原合同此前的添购合计，next 为本次添购。 -/
@[legal_model] def addition :
    LegalModel (FactStatus → FactStatus → FactStatus → Nat → Nat → Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_032", "2014-08-31", 31, "1.3"⟩,
        "（三）必须保证原有采购项目一致性或者服务配套的要求，需要继续从原供应商处添购，且添购资金总额不超过原合同采购金额百分之十的。"⟩
     methods := [.literal]
     conclusion := "一致性或服务配套需要、须向原供应商续购、累计金额不超过十分之一须同时满足。"
     scopeNote := "仅第三项。按整数分交叉相乘，原合同金额及各次添购须可核。只作上限测试，不据零金额假定发生交易。"
     externalFacts := ["原项目一致性要求、服务配套要求、因此继续向原供应商添购的必要性。",
       "原合同采购金额、此前累计额和本次拟添购额。"] },
   fun consistent matched same original prior next =>
     if 10 * (prior + next) ≤ original then (consistent.or matched).and same else .negated⟩

theorem addition_iff (c m s : FactStatus) (o p n : Nat) :
    addition.expected c m s o p n = .established ↔
    10 * (p + n) ≤ o ∧ (c = .established ∨ m = .established) ∧ s = .established := by
  by_cases h : 10 * (p + n) ≤ o
  · simp [addition, h, FactStatus.and_eq_established_iff, either]
  · simp [addition, h]

theorem last_fen (p n : Nat) :
    addition.expected .negated .established .established (10 * (p + n)) p n = .established ∧
    addition.expected .negated .established .established (10 * (p + n)) p (n + 1) = .negated := by
  constructor
  · exact (addition_iff ..).mpr ⟨Nat.le_refl _, .inr rfl, rfl⟩
  · have h : ¬ 10 * (p + (n + 1)) ≤ 10 * (p + n) := by omega
    simp [addition, h]

theorem prior_matters (n : Nat) :
    addition.expected .established .negated .established (10 * n + 9) 0 n = .established ∧
    addition.expected .established .negated .established (10 * n + 9) 1 n = .negated := by
  constructor
  · exact (addition_iff ..).mpr ⟨by omega, .inl rfl, rfl⟩
  · have h : ¬ 10 * (1 + n) ≤ 10 * n + 9 := by omega
    simp [addition, h]

@[legal_model] def soleSource :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_032", "2014-08-31", 31, "1"⟩,
        "符合下列情形之一的货物或者服务，可以依照本法采用单一来源方式采购："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_032", "2014-08-31", 31, "1.1"⟩,
        "（一）只能从唯一供应商处采购的；"⟩, .relatedProvision, "唯一供应商路径。"⟩,
       ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 31, "1.2"⟩,
        "（二）发生了不可预见的紧急情况不能从其他供应商处采购的；"⟩, .relatedProvision, "紧急情况与其他供应商不能供货。"⟩,
       ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 31, "1.3"⟩,
        "（三）必须保证原有采购项目一致性或者服务配套的要求，需要继续从原供应商处添购，且添购资金总额不超过原合同采购金额百分之十的。"⟩, .relatedProvision, "添购路径由 addition 核验。"⟩]
     conclusion := "唯一供应商、不可预见的紧急情况导致不能向其他供应商采购、合格添购为三条替代路径。"
     scopeNote := "限货物或服务。最后一项输入取同一项目的 addition 结果，非添购交易该项为否。"
     externalFacts := ["唯一来源、不可预见的紧急情况和因之不能向其他供应商采购的事实。",
       "是否为添购交易以及第三项核验所需资料。"] },
   fun unique emergency blocked supplement => unique.or ((emergency.and blocked).or supplement)⟩

theorem sole_source_iff (u e b a : FactStatus) :
    soleSource.expected u e b a = .established ↔
    u = .established ∨ (e = .established ∧ b = .established) ∨ a = .established := by
  simp only [soleSource, either, FactStatus.and_eq_established_iff]

theorem over_cap (e b c m s : FactStatus) (o p n : Nat) (h : o < 10 * (p + n)) :
    soleSource.expected .negated e b (addition.expected c m s o p n) = e.and b := by
  have h' : ¬ 10 * (p + n) ≤ o := by omega
  simp only [soleSource, addition, ite_eq_right h']
  cases e <;> cases b <;> rfl

theorem urgent_but_alternatives_unknown :
    soleSource.expected .negated .established .undetermined .negated = .undetermined := rfl

@[legal_model] def inquiry :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_032", "2014-08-31", 32, "1"⟩,
        "采购的货物规格、标准统一、现货货源充足且价格变化幅度小的政府采购项目，可以依照本法采用询价方式采购。"⟩
     methods := [.literal]
     conclusion := "限采购货物，规格和标准均须统一，并须同时满足现货货源充足、价格变化幅度小。"
     scopeNote := "对同一拟采购对象核对。混合采购如何定性另核。"
     externalFacts := ["采购对象是否为货物、规格和标准是否统一、现货货源是否充足、价格变化幅度是否小。"] },
   fun goods specs standards stocked stable =>
     goods.and (specs.and (standards.and (stocked.and stable)))⟩

theorem inquiry_iff (g s t a p : FactStatus) :
    inquiry.expected g s t a p = .established ↔
    g = .established ∧ s = .established ∧ t = .established ∧
    a = .established ∧ p = .established := by
  simp only [inquiry, FactStatus.and_eq_established_iff]

theorem services_excluded (s t a p : FactStatus) :
    inquiry.expected .negated s t a p = .negated := rfl

theorem uncertain_stock (p : FactStatus) :
    inquiry.expected .established .established .established .undetermined p = .established ↔ False := by
  simp [inquiry_iff]

end CnLaw.Semantics.Economic.GovernmentProcurement.MethodGrounds

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 城市维护建设税的主体、减免授权和两税对应时序
《中华人民共和国城市维护建设税法》2020-08-11 通过，2021-09-01 施行。
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193055/content.html

同时缴纳由外部按国家税务总局公告2021年第26号第五项核验。
https://fgk.chinatax.gov.cn/zcfgk/c100012/c5194992/content.html
-/

namespace CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的充要条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_model] def taxpayer : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_057", "2021-09-01", 1, "1"⟩,
       "在中华人民共和国境内缴纳增值税、消费税的单位和个人，为城市维护建设税的纳税人，应当依照本法规定缴纳城市维护建设税。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_05_057", "2021-09-01", 3, "1"⟩,
       "对进口货物或者境外单位和个人向境内销售劳务、服务、无形资产缴纳的增值税、消费税税额，不征收城市维护建设税。"⟩, .relatedProvision, "主体判断不决定具体税额是否不征。"⟩]
     conclusion := "单位和个人在境内缴纳增值税或消费税任一种，即满足第一条主体条件。"
     scopeNote := "仅核第一条主体条件，进口等不征税额和减免另行认定。"
     externalFacts := ["同一单位或个人在境内分别缴纳增值税、消费税的事实。"] },
   fun vat consumption => vat.or consumption⟩

theorem taxpayer_iff (v c : FactStatus) :
    taxpayer.expected v c = .established ↔ v = .established ∨ c = .established := by
  exact either v c

theorem either_tax_suffices :
    taxpayer.expected .established .undetermined = .established ∧
    taxpayer.expected .negated .established = .established ∧
    taxpayer.expected .undetermined .negated = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 规范制定权限与国务院实际制定规定后的报备缺口。 -/
@[legal_model] structure ReliefResult where
  mayPrescribe : FactStatus
  reportingGap : FactStatus

@[legal_model] def relief :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → ReliefResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_057", "2021-09-01", 6, "1"⟩,
       "根据国民经济和社会发展的需要，国务院对重大公共基础设施建设、特殊产业和群体以及重大突发事件应对等情形可以规定减征或者免征城市维护建设税，报全国人民代表大会常务委员会备案。"⟩
     methods := [.literal]
     conclusion := "国务院在法定范围内可以规定减免。已作出的本条减免规定须报全国人大常委会备案。"
     scopeNote := "授权与报备分别核对，不推定已有优惠、个案可享受优惠或欠缺报备的效力后果。"
     externalFacts := ["国民经济和社会发展需要、本条列举及其他适用情形。",
       "国务院实际上是否已依本条作出减免规定，是否已报全国人大常委会备案。"] },
   fun need covered issued reported => ⟨need.and covered, issued.and reported.not⟩⟩

theorem discretion_iff (n c i r : FactStatus) :
    (relief.expected n c i r).mayPrescribe = .established ↔
      n = .established ∧ c = .established := by
  exact FactStatus.and_eq_established_iff n c

theorem reporting_iff (n c i r : FactStatus) :
    (relief.expected n c i r).reportingGap = .established ↔
      i = .established ∧ r = .negated := by
  simp only [relief]
  cases i <;> cases r <;> decide

theorem authority_without_measure :
    (relief.expected .established .established .negated .negated).mayPrescribe = .established ∧
    (relief.expected .established .established .negated .negated).reportingGap = .negated := by
  exact ⟨rfl, rfl⟩

theorem uncertain_report :
    (relief.expected .established .established .established .undetermined).reportingGap =
      .undetermined := by
  rfl

/-- 每份事实只针对一项主税及其对应的城建税。 -/
@[legal_model] structure PairEvidence where
  principalAccrual : Option Nat
  localAccrual : Option Nat
  paidTogether : FactStatus

@[legal_source] def timingSource : LawSource.SourceText :=
  ⟨⟨.registered "cn_05_057", "2021-09-01", 7, "1"⟩,
    "城市维护建设税的纳税义务发生时间与增值税、消费税的纳税义务发生时间一致，分别与增值税、消费税同时缴纳。"⟩

@[legal_model] def timing : LegalModel (PairEvidence → FactStatus) :=
  ⟨{ source := timingSource
     methods := [.literal]
     conclusion := "对一项主税，须核验双方纳税义务发生时间一致以及同时缴纳。"
     scopeNote := "仅核普通应税缴纳场景。同时缴纳依征管口径外部核实，免抵税额等特殊申报另核。"
     externalFacts := ["同一时间标尺上主税和对应城建税的纳税义务发生时点。证据不全用 none。",
       "是否按国家税务总局公告2021年第26号第五项，在同一缴纳地点、同一缴纳期限内一并缴纳。"] },
   fun x =>
     let same : FactStatus := match x.principalAccrual, x.localAccrual with
       | some a, some b => if a = b then .established else .negated
       | _, _ => .undetermined
     same.and x.paidTogether⟩

@[legal_model] def bothTaxes : LegalModel (PairEvidence → PairEvidence → FactStatus) :=
  ⟨{ source := timingSource
     methods := [.literal]
     conclusion := "两项主税均适用时，增值税与消费税各自对应的发生和缴纳条件均须满足。"
     scopeNote := "限两项均须缴纳相应城建税。只有一项时单独使用 timing。"
     externalFacts := ["分别对应增值税和消费税的证据，不以另一税种的时点替代。"] },
   fun vat consumption => (timing.expected vat).and (timing.expected consumption)⟩

theorem timing_iff (a b : Nat) (p : FactStatus) :
    timing.expected ⟨some a, some b, p⟩ = .established ↔
      a = b ∧ p = .established := by
  simp only [timing, FactStatus.and_eq_established_iff]
  split <;> simp_all

theorem paired_iff (v w c d : Nat) (vp cp : FactStatus) :
    bothTaxes.expected ⟨some v, some w, vp⟩ ⟨some c, some d, cp⟩ = .established ↔
      (v = w ∧ vp = .established) ∧ (c = d ∧ cp = .established) := by
  simp only [bothTaxes, FactStatus.and_eq_established_iff, timing_iff]

theorem swapped_dates (v c : Nat) (h : v ≠ c) :
    bothTaxes.expected ⟨some v, some c, .established⟩
      ⟨some c, some v, .established⟩ = .negated := by
  simp only [bothTaxes, timing, ite_eq_right h, FactStatus.and_established]
  rfl

theorem separate_dates (v c : Nat) :
    bothTaxes.expected ⟨some v, some v, .established⟩
      ⟨some c, some c, .established⟩ = .established := by
  exact (paired_iff _ _ _ _ _ _).mpr ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem payment_unverified (d : Nat) :
    timing.expected ⟨some d, some d, .undetermined⟩ = .undetermined := by
  simp [timing, FactStatus.established_and]

theorem missing_date (d : Nat) :
    timing.expected ⟨some d, none, .established⟩ = .undetermined ∧
    timing.expected ⟨none, some d, .negated⟩ = .negated := by
  exact ⟨rfl, rfl⟩

/-- 扣缴身份按两税任一义务认定，履行缺口逐项核验。 -/
@[legal_model] structure AgentResult where
  agent : FactStatus
  vatGap : FactStatus
  consumptionGap : FactStatus

@[legal_model] def withholding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → AgentResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_057", "2021-09-01", 8, "1"⟩,
       "城市维护建设税的扣缴义务人为负有增值税、消费税扣缴义务的单位和个人，在扣缴增值税、消费税的同时扣缴城市维护建设税。"⟩
     methods := [.literal]
     conclusion := "负有任一主税扣缴义务即符合扣缴主体条件，按各项主税分别核对同时扣缴缺口。"
     scopeNote := "履行核验限对应主税已发生扣缴且有相应城建税应扣缴的场景。未到核验时点的履行事实留待核实。"
     externalFacts := ["单位或个人的增值税和消费税扣缴义务，扣缴每项主税时是否同时扣缴对应城建税。"] },
   fun v c withVat withConsumption =>
     ⟨v.or c, v.and withVat.not, c.and withConsumption.not⟩⟩

theorem agent_iff (v c x y : FactStatus) :
    (withholding.expected v c x y).agent = .established ↔
      v = .established ∨ c = .established := by
  exact either v c

theorem consumption_gap_iff (v c x y : FactStatus) :
    (withholding.expected v c x y).consumptionGap = .established ↔
      c = .established ∧ y = .negated := by
  simp only [withholding]
  cases c <;> cases y <;> decide

theorem distinct_roles :
    taxpayer.expected .established .negated = .established ∧
    (withholding.expected .negated .negated .undetermined .undetermined).agent = .negated := by
  exact ⟨rfl, rfl⟩

theorem one_gap_only :
    (withholding.expected .established .established .negated .established).vatGap = .established ∧
    (withholding.expected .established .established .negated .established).consumptionGap = .negated := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国个人信息保护法》同意、撤回与敏感信息保护
2021-08-20 通过，2021-11-01 施行。https://www.cac.gov.cn/2021-08/20/c_1631050028355286.htm

第14条第1款、第15、16条及第28至31条。一次核对同一处理者、同一人的一次处理。
同意质量只查以同意为依据的处理。另行判断敏感性、形式要求、告知和儿童专门规则。
输入为经核实的事实状态，证据冲突记未定。每个缺项判断只指向该项义务。
-/

namespace CnLaw.Semantics.PersonalInformation.ConsentSafeguards
open CnLaw CnLaw.Organization

@[legal_model] def consentQuality :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 14, "1"⟩,
        "基于个人同意处理个人信息的，该同意应当由个人在充分知情的前提下自愿、明确作出。法律、行政法规规定处理个人信息应当取得个人单独同意或者书面同意的，从其规定。"⟩
     methods := [.literal]
     conclusion := "充分知情、自愿和明确须同时成立。"
     scopeNote := "限以个人同意为依据的处理。单独、书面等形式另核。"
     externalFacts := ["本人作出同意前是否充分知情、表示是否自愿、明确。"] },
   fun informed voluntary explicit =>
     informed.and (voluntary.and explicit)⟩

theorem quality_iff (i v e : FactStatus) :
    consentQuality.expected i v e = .established ↔
      i = .established ∧ v = .established ∧ e = .established := by
  simp only [consentQuality, FactStatus.and_eq_established_iff]

@[legal_model] def withdrawal :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 15, "1"⟩,
        "基于个人同意处理个人信息的，个人有权撤回其同意。个人信息处理者应当提供便捷的撤回同意的方式。"⟩
     methods := [.literal]
     conclusion := "分别判断撤回权与未提供便捷撤回方式的缺项。撤回权不以已经提供方式为条件。"
     scopeNote := "针对本次处理所依据的同意，不以是否已经行使权利为条件。"
     externalFacts := ["是否基于同意处理、是否已提供便捷撤回方式。"] },
   fun byConsent convenient =>
     (byConsent, byConsent.and convenient.not)⟩

@[legal_model] def priorEffect :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 15, "2"⟩,
        "个人撤回同意，不影响撤回前基于个人同意已进行的个人信息处理活动的效力。"⟩
     methods := [.literal]
     conclusion := "仅判本款不受撤回影响的范围，须已撤回且该活动在撤回前基于该同意进行。"
     scopeNote := "不推定原处理有效，也不评价后续处理。未撤回时不适用本款。"
     externalFacts := ["撤回事实、所查活动是否已在撤回前进行、当时是否基于该同意。"] },
   fun withdrawn prior byConsent =>
     withdrawn.and (prior.and byConsent)⟩

theorem channel_gap (b c : FactStatus) :
    withdrawal.expected b c = (.established, .established) ↔
      b = .established ∧ c = .negated := by
  cases b <;> cases c <;> decide

theorem prior_effect_iff (w p b : FactStatus) :
    priorEffect.expected w p b = .established ↔
      w = .established ∧ p = .established ∧ b = .established := by
  simp only [priorEffect, FactStatus.and_eq_established_iff]

@[legal_model] def refusal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 16, "1"⟩,
        "个人信息处理者不得以个人不同意处理其个人信息或者撤回同意为由，拒绝提供产品或者服务；处理个人信息属于提供产品或者服务所必需的除外。"⟩
     methods := [.literal]
     conclusion := "拒供产品或服务的原因命中任一法定事由且处理并非所必需，才认定违反本条。"
     scopeNote := "必要性只排除此条禁令，不赋予拒供权。两种理由均针对实际拒供。"
     externalFacts := ["拒供事实、是否因不同意、是否因撤回、该处理是否为提供该产品或服务所必需。"] },
   fun denied dueToDissent dueToWithdrawal necessary =>
     denied.and ((dueToDissent.or dueToWithdrawal).and necessary.not)⟩

theorem refusal_iff (d r w n : FactStatus) :
    refusal.expected d r w n = .established ↔
      d = .established ∧ (r = .established ∨ w = .established) ∧ n = .negated := by
  cases d <;> cases r <;> cases w <;> cases n <;> decide

theorem necessity_boundary (r : FactStatus) :
    refusal.expected .established r .established .undetermined = .undetermined ∧
    refusal.expected .established r .established .established = .negated := by
  cases r <;> decide

@[legal_model] def child :
    LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 28, "1"⟩,
        "不满十四周岁未成年人的个人信息"⟩
     methods := [.literal]
     conclusion := "按处理时已满周岁判断年龄项，满十四周岁即不再由这一项认定敏感。"
     scopeNote := "仅判断年龄项，其余敏感事由另核。"
     externalFacts := ["处理时已满周岁，未核定时无数值。"] },
   fun age =>
     match age with
     | none => .undetermined
     | some years => .ofBool (decide (years < 14))⟩

@[legal_model] def sensitiveSafeguards :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 28, "2"⟩,
        "只有在具有特定的目的和充分的必要性，并采取严格保护措施的情形下，个人信息处理者方可处理敏感个人信息。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨child.reading.source, .relatedProvision, "年龄项足以认定敏感。"⟩]
     conclusion := "年龄或其他敏感事由任一成立即属敏感。第二项输出是否缺少至少一项处理条件。"
     scopeNote := "其他事由涵盖第1款风险定义和其余列举，独立于年龄项。"
     externalFacts := ["周岁、其他敏感事由、特定目的、充分必要性、严格保护措施。"] },
   fun age other purpose necessity strict =>
     let sensitive := (child.expected age).or other
     (sensitive, sensitive.and (purpose.and (necessity.and strict)).not)⟩

theorem child_iff (years : Nat) :
    child.expected (some years) = .established ↔ years ≤ 13 := by
  change FactStatus.ofBool (decide (years < 14)) = .established ↔ _
  by_cases h : years < 14
  · simp [h, FactStatus.ofBool]
    omega
  · simp [h, FactStatus.ofBool]
    omega

theorem age_boundary (p n s : FactStatus) :
    (sensitiveSafeguards.expected (some 13) .negated p n s).1 = .established ∧
    (sensitiveSafeguards.expected (some 14) .negated p n s).1 = .negated ∧
    (sensitiveSafeguards.expected (some 15) .negated p n s).1 = .negated ∧
    (sensitiveSafeguards.expected none .negated p n s).1 = .undetermined ∧
    (sensitiveSafeguards.expected none .established p n s).1 = .established := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem protection_iff (age : Option Nat) (p n s : FactStatus) :
    (sensitiveSafeguards.expected age .established p n s).2 = .negated ↔
      p = .established ∧ n = .established ∧ s = .established := by
  simp only [sensitiveSafeguards]
  generalize child.expected age = c
  cases c <;> cases p <;> cases n <;> cases s <;> decide

@[legal_model] def formGaps :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 29, "1"⟩,
        "处理敏感个人信息应当取得个人的单独同意；法律、行政法规规定处理敏感个人信息应当取得书面同意的，从其规定。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_064", "2021-11-01", 13, "2"⟩,
        "依照本法其他有关规定，处理个人信息应当取得个人同意，但是有前款第二项至第七项规定情形的，不需取得个人同意。"⟩, .relatedProvision, "仅在本次处理已核实适用第1款第2至7项之一时免取个人同意。"⟩,
       ⟨consentQuality.reading.source, .relatedProvision, "同意的形式与知情、自愿、明确分别核实。"⟩]
     conclusion := "分别核对单独同意缺项和另有书面要求时的书面同意缺项。"
     scopeNote := "单独同意按本法独立事由分流。书面要求输入为综合适用其他法律、行政法规后仍须书面的结论。"
     externalFacts := ["敏感性、独立事由、单独同意、适用的书面要求与实际书面同意。"] },
   fun sensitive independent separate writtenRequired written =>
     (sensitive.and (independent.not.and separate.not),
      sensitive.and (writtenRequired.and written.not))⟩

theorem separate_gap_iff (s i c r w : FactStatus) :
    (formGaps.expected s i c r w).1 = .established ↔
      s = .established ∧ i = .negated ∧ c = .negated := by
  simp only [formGaps]
  cases s <;> cases i <;> cases c <;> decide

theorem writing_gap_iff (s i c r w : FactStatus) :
    (formGaps.expected s i c r w).2 = .established ↔
      s = .established ∧ r = .established ∧ w = .negated := by
  simp only [formGaps]
  cases s <;> cases r <;> cases w <;> decide

example : formGaps.expected .established .negated .established .established .negated =
    (.negated, .established) := by decide

@[legal_model] def additionalNotice :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 30, "1"⟩,
        "个人信息处理者处理敏感个人信息的，除本法第十七条第一款规定的事项外，还应当向个人告知处理敏感个人信息的必要性以及对个人权益的影响；依照本法规定可以不向个人告知的除外。"⟩
     methods := [.literal]
     conclusion := "分别判断追加告知义务和缺项。未获免告知时须告知必要性及对个人权益的影响。"
     scopeNote := "本法告知例外独立取证。只核追加内容，不核第17条一般事项。"
     externalFacts := ["敏感性、本法免告知情形、已告知必要性、已告知权益影响。"] },
   fun sensitive exempt necessity impact =>
     let duty := sensitive.and exempt.not
     (duty, duty.and (necessity.and impact).not)⟩

theorem notice_gap_iff (s e n i : FactStatus) :
    (additionalNotice.expected s e n i).2 = .established ↔
      s = .established ∧ e = .negated ∧ (n = .negated ∨ i = .negated) := by
  cases s <;> cases e <;> cases n <;> cases i <;> decide

theorem exempt_notice (n i : FactStatus) :
    additionalNotice.expected .established .established n i = (.negated, .negated) := by
  exact rfl

@[legal_model] def guardianGap :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 31, "1"⟩,
        "个人信息处理者处理不满十四周岁未成年人个人信息的，应当取得未成年人的父母或者其他监护人的同意。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨child.reading.source, .relatedProvision, "同一年龄门槛。"⟩,
       ⟨⟨⟨.registered "cn_05_064", "2021-11-01", 13, "2"⟩,
        "依照本法其他有关规定，处理个人信息应当取得个人同意，但是有前款第二项至第七项规定情形的，不需取得个人同意。"⟩, .relatedProvision, "仅在本次处理已核实适用第1款第2至7项之一时免取个人同意。"⟩]
     conclusion := "在须取得同意的路径上，不满十四周岁须取得父母或者其他监护人的同意。"
     scopeNote := "只查同意主体。监护资格、父母一方能否代表等另核。"
     externalFacts := ["周岁、独立事由、父母和其他监护人各自有无合格同意。"] },
   fun age independent parent otherGuardian =>
     (child.expected age).and (independent.not.and (parent.or otherGuardian).not)⟩

@[legal_model] def childGaps :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 31, "2"⟩,
        "个人信息处理者处理不满十四周岁未成年人个人信息的，应当制定专门的个人信息处理规则。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨guardianGap.reading.source, .relatedProvision, "第1款同意与第2款制定规则分别核对。"⟩]
     conclusion := "并列输出监护人同意缺项和专门规则缺项。专门规则不以依赖同意为条件。"
     scopeNote := "限实际处理该未成年人个人信息的处理者，不判断规则内容是否充分。"
     externalFacts := ["处理时周岁、独立事由、父母及其他监护人同意、已制定专门规则。"] },
   fun age independent parent otherGuardian rules =>
     (guardianGap.expected age independent parent otherGuardian,
      (child.expected age).and rules.not)⟩

theorem guardian_gap_iff (y : Nat) (i p g : FactStatus) :
    guardianGap.expected (some y) i p g = .established ↔
      y ≤ 13 ∧ i = .negated ∧ p = .negated ∧ g = .negated := by
  simp only [guardianGap, FactStatus.and_eq_established_iff, child_iff]
  apply and_congr Iff.rfl
  cases i <;> cases p <;> cases g <;> decide

theorem rules_gap_iff (y : Nat) (i p g r : FactStatus) :
    (childGaps.expected (some y) i p g r).2 = .established ↔
      y ≤ 13 ∧ r = .negated := by
  simp only [childGaps, FactStatus.and_eq_established_iff, child_iff]
  cases r <;> simp [FactStatus.not]

theorem independent_still_needs_rules (y : Nat) (h : y ≤ 13) (p g : FactStatus) :
    childGaps.expected (some y) .established p g .negated = (.negated, .established) := by
  simp only [childGaps, guardianGap, (child_iff y).mpr h]
  rfl

theorem unknown_age (p g : FactStatus) :
    childGaps.expected none .negated p g .negated =
      (if p = .established ∨ g = .established then .negated else .undetermined,
       .undetermined) := by
  cases p <;> cases g <;> decide

example : childGaps.expected (some 13) .undetermined .negated .negated .established =
    (.undetermined, .negated) := by decide

/-- 仅有监护人同意不能补足单独同意的形式缺项，更不能替代严格保护措施。 -/
theorem child_consent_limits (y : Nat) (h : y ≤ 13) (other g : FactStatus) :
    let review := sensitiveSafeguards.expected (some y) other .established .established .negated
    guardianGap.expected (some y) .negated .established g = .negated ∧
    (formGaps.expected review.1 .negated .negated .negated .negated).1 = .established ∧
    review.2 = .established := by
  simp only [sensitiveSafeguards, guardianGap, (child_iff y).mpr h]
  cases other <;> cases g <;> decide

-- 对照主引与辅引条款，避免同意主体、形式与专门规则互相错引。
example :
    [consentQuality.reading, withdrawal.reading, priorEffect.reading, refusal.reading,
     child.reading, sensitiveSafeguards.reading, formGaps.reading, additionalNotice.reading,
     guardianGap.reading, childGaps.reading].map (fun r =>
       (r.source :: r.supporting.map (·.source)).map fun t =>
         (t.provision.article, t.provision.paragraph)) =
    [[(14, "1")], [(15, "1")], [(15, "2")], [(16, "1")], [(28, "1")],
     [(28, "2"), (28, "1")], [(29, "1"), (13, "2"), (14, "1")], [(30, "1")],
     [(31, "1"), (28, "1"), (13, "2")], [(31, "2"), (31, "1")]] := by decide

end CnLaw.Semantics.PersonalInformation.ConsentSafeguards

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 律师事务所设立条件与分所人数、年限门槛
《中华人民共和国律师法》2026-08-28 第四次修正，2026-09-01 施行。
https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=107061
-/

namespace CnLaw.Semantics.Administrative.Lawyer.FirmFormation
open CnLaw CnLaw.Organization

@[legal_auxiliary "人数与完整年数共用含端点的下界测试，缺数保留未定"]
private def reaches (k : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => .ofBool (decide (k ≤ n))

@[legal_auxiliary "确证下界要求给出满足下界的数字"]
private theorem reaches_iff (k : Nat) (v : Option Nat) :
    reaches k v = .established ↔ ∃ n, v = some n ∧ k ≤ n := by
  cases v with
  | none => simp [reaches]
  | some n =>
    by_cases h : k ≤ n <;> simp [reaches, h, FactStatus.ofBool]

@[legal_auxiliary "确证未受处罚要求该处罚事实已排除"]
private theorem absent (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 同一申请的共同条件，设立人的正面条件对全体核实，处罚按有无任一人受罚核实。 -/
@[legal_model] structure Application where
  nameAddressCharter : FactStatus
  qualifiedLawyers : FactStatus
  experiencedFounders : FactStatus
  anySuspended : FactStatus
  sufficientAssets : FactStatus

@[legal_model] def common : LegalModel (Application → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_027", "2026-09-01", 17, "1"⟩,
        "律师事务所是律师的执业机构。设立律师事务所应当具备下列条件："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_027", "2026-09-01", 17, "1.1"⟩,
        "（一）有自己的名称、住所和章程；"⟩, .relatedProvision, "三项基础事项均须具备。"⟩,
       ⟨⟨⟨.registered "cn_04_027", "2026-09-01", 17, "1.2"⟩,
        "（二）有符合本法规定的律师；"⟩, .relatedProvision, "律师条件另核。"⟩,
       ⟨⟨⟨.registered "cn_04_027", "2026-09-01", 17, "1.3"⟩,
        "（三）设立人应当是具有一定的执业经历，且三年内未受过停止执业处罚的律师；"⟩, .relatedProvision, "设立人的执业经历与处罚回溯并查。"⟩,
       ⟨⟨⟨.registered "cn_04_027", "2026-09-01", 17, "1.4"⟩,
        "（四）有符合国务院司法行政部门规定数额的资产。"⟩, .relatedProvision, "资产数额按适用规定核对。"⟩]
     conclusion := "四项累计。任一设立人在三年内受过停止执业处罚，即使其他条件具备也不能通过。"
     scopeNote := "仅共同条件，不把一定的执业经历统一量化。"
     externalFacts := ["名称、住所和章程齐备，律师符合法律规定，各设立人均为有一定执业经历的律师。",
       "依法核定三年窗口及其中是否有任一设立人受过停止执业处罚，资产是否符合规定数额。"] },
   fun a => (a.nameAddressCharter.and a.qualifiedLawyers).and
     ((a.experiencedFounders.and a.anySuspended.not).and a.sufficientAssets)⟩

theorem common_iff (a : Application) :
    common.expected a = .established ↔
      (a.nameAddressCharter = .established ∧ a.qualifiedLawyers = .established) ∧
      (a.experiencedFounders = .established ∧ a.anySuspended = .negated) ∧
      a.sufficientAssets = .established := by
  simp only [common, FactStatus.and_eq_established_iff, absent]

theorem unknown_suspension_not_cleared (a : Application) (h : a.anySuspended = .undetermined) :
    common.expected a ≠ .established := by
  intro ok
  have clear := ((common_iff a).mp ok).2.1.2
  rw [h] at clear
  contradiction

@[legal_model] def partnership :
    LegalModel (Application → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_027", "2026-09-01", 18, "1"⟩,
        "设立合伙律师事务所，除应当符合本法第十七条规定的条件外，还应当有三名以上合伙人，设立人应当是具有三年以上执业经历的律师。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨common.reading.source, .relatedProvision, "仍须核第十七条全部条件。"⟩]
     conclusion := "共同条件之外须至少三名合伙人，设立人各须至少三年执业经历。"
     scopeNote := "限合伙所设立条件，未判定申请材料和行政审核结果。"
     assumptions := ["以全体设立人中最短的执业年数检查每人是否达线，资料不全无法核定时用未定。"]
     externalFacts := ["合伙人人数、同一申请设立人的最短完整执业年数及共同条件。"] },
   fun a partners shortest => (common.expected a).and ((reaches 3 partners).and (reaches 3 shortest))⟩

theorem partnership_iff (a : Application) (p y : Option Nat) :
    partnership.expected a p y = .established ↔
      common.expected a = .established ∧ (∃ n, p = some n ∧ 3 ≤ n) ∧
        (∃ n, y = some n ∧ 3 ≤ n) := by
  simp only [partnership, FactStatus.and_eq_established_iff, reaches_iff]

theorem two_partners_insufficient (a : Application) (y : Option Nat) :
    partnership.expected a (some 2) y = .negated := by
  change (common.expected a).and (FactStatus.and .negated (reaches 3 y)) = .negated
  cases common.expected a <;> rfl

theorem partnership_at_minima (a : Application) :
    partnership.expected a (some 3) (some 3) = common.expected a :=
  FactStatus.and_established _

@[legal_model] def individual : LegalModel (Application → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_027", "2026-09-01", 19, "1"⟩,
        "设立个人律师事务所，除应当符合本法第十七条规定的条件外，设立人还应当是具有五年以上执业经历的律师。设立人对律师事务所的债务承担无限责任。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨common.reading.source, .relatedProvision, "个人所同样适用共同条件。"⟩]
     conclusion := "个人所设立人在共同条件外须具有至少五年执业经历。"
     scopeNote := "限首句，不处理债务责任、材料或许可决定。"
     externalFacts := ["设立人的完整执业年数及本次申请的共同条件。"] },
   fun a years => (common.expected a).and (reaches 5 years)⟩

theorem individual_iff (a : Application) (y : Option Nat) :
    individual.expected a y = .established ↔
      common.expected a = .established ∧ ∃ n, y = some n ∧ 5 ≤ n := by
  simp only [individual, FactStatus.and_eq_established_iff, reaches_iff]

theorem four_years_distinguish_forms (a : Application) :
    partnership.expected a (some 3) (some 4) = common.expected a ∧
    individual.expected a (some 4) = .negated := by
  refine ⟨FactStatus.and_established _, ?_⟩
  change (common.expected a).and .negated = .negated
  cases common.expected a <;> rfl

theorem five_years_preserve_common (a : Application) :
    individual.expected a (some 5) = common.expected a :=
  FactStatus.and_established _

theorem suspension_blocks_both (a : Application) (p y : Option Nat)
    (h : a.anySuspended = .established) :
    partnership.expected a p y ≠ .established ∧ individual.expected a y ≠ .established := by
  have no : common.expected a ≠ .established := by
    intro ok
    have clear := ((common_iff a).mp ok).2.1.2
    rw [h] at clear
    contradiction
  exact ⟨fun ok => no ((partnership_iff a p y).mp ok).1,
    fun ok => no ((individual_iff a y).mp ok).1⟩

@[legal_model] def branchThreshold :
    LegalModel (FactStatus → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_027", "2026-09-01", 22, "1"⟩,
        "成立三年以上并具有二十名以上执业律师的合伙律师事务所，可以设立分所。设立分所，须经拟设立分所所在地的省、自治区、直辖市人民政府司法行政部门审核。申请设立分所的，依照本法第二十一条规定的程序办理。"⟩
     methods := [.literal]
     conclusion := "核设立分所的主体门槛。合伙所成立满三年且具有二十名以上执业律师。"
     scopeNote := "首句条件不等于获准设立分所，仍有所在地审核与第二十一条程序。"
     externalFacts := ["申请时事务所的合伙性质、成立完整年数、执业律师人数，不能以合伙人数代替。"] },
   fun isPartnership age lawyers =>
     isPartnership.and ((reaches 3 age).and (reaches 20 lawyers))⟩

theorem branch_threshold_iff (f : FactStatus) (y n : Option Nat) :
    branchThreshold.expected f y n = .established ↔
      f = .established ∧ (∃ t, y = some t ∧ 3 ≤ t) ∧ (∃ k, n = some k ∧ 20 ≤ k) := by
  simp only [branchThreshold, FactStatus.and_eq_established_iff, reaches_iff]

theorem branch_nineteen_twenty (f : FactStatus) :
    branchThreshold.expected f (some 3) (some 19) = .negated ∧
    branchThreshold.expected f (some 3) (some 20) = f := by
  cases f <;> exact ⟨rfl, rfl⟩

theorem branch_age_unknown (n : Nat) (h : 20 ≤ n) :
    branchThreshold.expected .established none (some n) = .undetermined := by
  have yes := (reaches_iff 20 (some n)).mpr ⟨n, rfl, h⟩
  change FactStatus.and .established (FactStatus.and .undetermined (reaches 20 (some n))) = _
  rw [yes]
  rfl

example : partnership.expected ⟨.established, .established, .established, .undetermined,
    .established⟩ (some 4) (some 6) = .undetermined := by rfl

example : individual.expected ⟨.established, .established, .established, .negated,
    .established⟩ (some 5) = .established := by rfl

example : branchThreshold.expected .established (some 2) (some 50) = .negated := by rfl

example : branchThreshold.expected .negated (some 7) (some 25) = .negated := by rfl

end CnLaw.Semantics.Administrative.Lawyer.FirmFormation

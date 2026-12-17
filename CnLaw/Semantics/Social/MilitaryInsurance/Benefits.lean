import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国军人保险法》伤亡给付、旧伤复发与退役年限
2012-04-27 通过，2012-07-01 施行。https://www.nhsa.gov.cn/art/2012/4/27/art_104_6421.html
第7至11条按同一军人同一次伤亡分别审查原因、除外、计付依据和复发。
第16、49条分险种核算。事实未核用未定，时长未核用 none。不给出具体金额。
-/

namespace CnLaw.Semantics.MilitaryInsurance.Benefits
open CnLaw CnLaw.Organization

/-- 原因类别。分别询问因战、因公、因病是否造成所查结果，不要求单选。 -/
@[legal_model, legal_non_action] inductive Cause where
  | war | duty | illness
  deriving DecidableEq

/-- 除外事由。末三类分别指有相应层级规范依据的其他情形。 -/
@[legal_model, legal_non_action] inductive Ground where
  | intentional | drunk | drugs | injury | suicide | statute | administrative | military
  deriving DecidableEq

@[legal_model] def deathCauses : LegalModel (List Cause) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-07-01"⟩ 7 "1"
        "因战、因公"
     methods := [.literal]
     conclusion := "死亡只列两类原因。"
     scopeNote := "只列正面原因，另查第10条。" },
   [.war, .duty]⟩

@[legal_model] def deathCausesTerms : LegalModel.EnumerationMapping deathCauses where
  entries := [("因战", [.war]), ("因公", [.duty])]

@[legal_model] def disabilityCauses : LegalModel (List Cause) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-07-01"⟩ 8 "1"
        "因战、因公、因病"
     methods := [.literal]
     conclusion := "致残另列因病。"
     scopeNote := "只列正面原因，另查第10条。" },
   [.war, .duty, .illness]⟩

@[legal_model] def disabilityCausesTerms : LegalModel.EnumerationMapping disabilityCauses where
  entries := [("因战", [.war]), ("因公", [.duty]), ("因病", [.illness])]

@[legal_model] def crime : LegalModel (List Ground) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-07-01"⟩ 10 "1.1"
        "（一）故意犯罪的；"
     methods := [.literal]
     conclusion := "不能以一般违法代替故意犯罪。"
     scopeNote := "只列本项，须另核与伤亡的因果关系。" },
   [.intentional]⟩

@[legal_model] def crimeTerms : LegalModel.EnumerationMapping crime where
  entries := [("故意犯罪", [.intentional])]

@[legal_model] def substances : LegalModel (List Ground) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-07-01"⟩ 10 "1.2"
        "（二）醉酒或者吸毒的；"
     methods := [.literal]
     conclusion := "两类情形择一。"
     scopeNote := "只列本项，须另核与伤亡的因果关系。" },
   [.drunk, .drugs]⟩

@[legal_model] def substancesTerms : LegalModel.EnumerationMapping substances where
  entries := [("醉酒", [.drunk]), ("吸毒", [.drugs])]

@[legal_model] def selfHarm : LegalModel (List Ground) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-07-01"⟩ 10 "1.3"
        "（三）自残或者自杀的；"
     methods := [.literal]
     conclusion := "自残与自杀分别核实。"
     scopeNote := "只列本项，须另核与伤亡的因果关系。" },
   [.injury, .suicide]⟩

@[legal_model] def selfHarmTerms : LegalModel.EnumerationMapping selfHarm where
  entries := [("自残", [.injury]), ("自杀", [.suicide])]

@[legal_model] def other : LegalModel (List Ground) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-07-01"⟩ 10 "1.4"
        "（四）法律、行政法规和军事法规规定的其他情形。"
     methods := [.literal]
     conclusion := "按规定其他情形的依据分类，各类具体内容由外部核定。"
     scopeNote := "只列本项，须另核与伤亡的因果关系。" },
   [.statute, .administrative, .military]⟩

@[legal_model] def otherTerms : LegalModel.EnumerationMapping other where
  entries := [("法律", [.statute]), ("行政法规", [.administrative]), ("军事法规", [.military])]

/-- 逐项输入“该情形导致本次伤亡”的认定。全部否定才排除第10条的阻却作用。 -/
@[legal_model] def exclusion : LegalModel ((Ground → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-07-01"⟩ 10 "1"
        "军人因下列情形之一死亡或者致残的，不享受军人伤亡保险待遇："
     methods := [.literal]
     supporting := [⟨crime.reading.source, .relatedProvision, "第一项。"⟩,
       ⟨substances.reading.source, .relatedProvision, "第二项。"⟩,
       ⟨selfHarm.reading.source, .relatedProvision, "第三项。"⟩,
       ⟨other.reading.source, .relatedProvision, "第四项的规范依据须另核。"⟩]
     conclusion := "任一因果事由成立即阻却伤亡保险待遇。"
     scopeNote := "单独测试法定事由，不判断主体或其他险种。"
     externalFacts := ["各事由是否导致同一伤亡，含其他适用规范具体规定的情形。"] },
   fun g => (FactStatus.all ((crime.expected ++ substances.expected ++ selfHarm.expected ++
     other.expected).map fun x => (g x).not)).not⟩

theorem exclusion_clear_iff (g : Ground → FactStatus) :
    exclusion.expected g = .negated ↔ ∀ x, g x = .negated := by
  have hn (a : FactStatus) : a.not = .negated ↔ a = .established := by cases a <;> decide
  have hy (a : FactStatus) : a.not = .established ↔ a = .negated := by cases a <;> decide
  simp only [exclusion, hn, FactStatus.all_eq_established_iff, List.forall_mem_map, hy]
  exact ⟨fun h x => h x (by cases x <;> decide), fun h x _ => h x⟩

/-- 只要有一项成立，其他未决项不妨碍除外。 -/
theorem exclusion_of_cause (g : Ground → FactStatus) (x : Ground) (h : g x = .established) :
    exclusion.expected g = .established := by
  have zero (l : List FactStatus) (m : .negated ∈ l) : FactStatus.all l = .negated := by
    induction l with
    | nil => contradiction
    | cons a l ih =>
      rcases List.mem_cons.mp m with rfl | hm
      · rfl
      · rw [FactStatus.all, ih hm]
        cases a <;> rfl
  simp only [exclusion]
  rw [zero _ (List.mem_map.mpr ⟨x, by cases x <;> decide, by rw [h]; rfl⟩)]
  rfl

/-- 分别给出死亡、残疾计付依据是否齐备。性质与标准均指对应个案按规定核定的材料。 -/
@[legal_model] def basis :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-07-01"⟩ 9 "1"
        "军人死亡和残疾的性质认定、残疾等级评定和相应的保险金标准，按照国家和军队有关规定执行。"
     methods := [.systematic]
     supporting := [⟨.inEdition ⟨"cn_06_021", "2012-07-01"⟩ 7 "1"
        "军人因战、因公死亡的，按照认定的死亡性质和相应的保险金标准，给付军人死亡保险金。", .relatedProvision, "死亡按性质及标准。"⟩,
       ⟨.inEdition ⟨"cn_06_021", "2012-07-01"⟩ 8 "1"
        "军人因战、因公、因病致残的，按照评定的残疾等级和相应的保险金标准，给付军人残疾保险金。", .relatedProvision, "残疾还需评定等级。"⟩]
     conclusion := "分别检查按国家和军队规定核定的性质、相应标准及残疾等级。"
     scopeNote := "两种计付场景对照，材料不齐不等于丧失资格。"
     externalFacts := ["对应场景的性质、相应标准、残疾等级是否依规定确定。"] },
   fun nature standard grade =>
     let common := nature.and standard
     (common, common.and grade)⟩

theorem grade_matters (n s g : FactStatus) :
    (basis.expected n s g).1 = .established ∧ (basis.expected n s g).2 ≠ .established ↔
      n = .established ∧ s = .established ∧ g ≠ .established := by
  cases n <;> cases s <;> cases g <;> decide

/-- 只对主体、所查伤亡及记录一致性均已确认的案件给出判断。 -/
@[legal_model] def withinCase (applicable result : FactStatus) : FactStatus :=
  if applicable = .established then result else .undetermined

/-- 在明列原因中至少有一项成立。 -/
@[legal_model] def covered (xs : List Cause) (c : Cause → FactStatus) : FactStatus :=
  (FactStatus.all (xs.map fun x => (c x).not)).not

@[legal_model] def death :
    LegalModel (FactStatus → (Cause → FactStatus) → (Ground → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-07-01"⟩ 7 "1"
        "军人因战、因公死亡的，按照认定的死亡性质和相应的保险金标准，给付军人死亡保险金。"
     methods := [.literal, .systematic]
     supporting := [⟨exclusion.reading.source, .relatedProvision, "第10条适用于本项给付。"⟩]
     conclusion := "所列原因之一导致死亡且除外事由均否定，满足本项给付条件。"
     scopeNote := "仅查死亡给付条件，计付依据见第9条。主体或事件不符、记录冲突均不作判断。"
     externalFacts := ["是否为一致的适格军人死亡个案、各正面原因及除外事由的因果认定。"] },
   fun ok c g => withinCase ok ((covered deathCauses.expected c).and (exclusion.expected g).not)⟩

@[legal_model] def disability :
    LegalModel (FactStatus → (Cause → FactStatus) → (Ground → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-07-01"⟩ 8 "1"
        "军人因战、因公、因病致残的，按照评定的残疾等级和相应的保险金标准，给付军人残疾保险金。"
     methods := [.literal, .systematic]
     supporting := [⟨exclusion.reading.source, .relatedProvision, "第10条适用于本项给付。"⟩]
     conclusion := "所列原因之一导致残疾且除外事由均否定，满足本项给付条件。"
     scopeNote := "仅查致残给付条件，计付依据见第9条。主体或事件不符、记录冲突均不作判断。"
     externalFacts := ["是否为一致的适格军人致残个案、各正面原因及除外事由的因果认定。"] },
   fun ok c g => withinCase ok ((covered disabilityCauses.expected c).and (exclusion.expected g).not)⟩

theorem outside_case (ok : FactStatus) (h : ok ≠ .established) (c g) :
    death.expected ok c g = .undetermined ∧ disability.expected ok c g = .undetermined := by
  simp [death, disability, withinCase, h]

theorem both_blocked (c g) (x : Ground) (h : g x = FactStatus.established) :
    death.expected .established c g = .negated ∧
    disability.expected .established c g = .negated := by
  have stop (a : FactStatus) : a.and FactStatus.established.not = .negated := by cases a <;> rfl
  simp [death, disability, withinCase, exclusion_of_cause g x h, stop]

private theorem war_or_duty (c : Cause → FactStatus) : covered deathCauses.expected c = .established ↔
    c .war = .established ∨ c .duty = .established := by
  change (((c .war).not.and ((c .duty).not.and .established)).not = _) ↔ _
  cases c .war <;> cases c .duty <;> decide

theorem death_iff (c g) :
    death.expected .established c g = .established ↔
      (c .war = .established ∨ c .duty = .established) ∧ ∀ x, g x = .negated := by
  have clear (a : FactStatus) : a.not = .established ↔ a = .negated := by cases a <;> decide
  simp [death, withinCase, FactStatus.and_eq_established_iff, war_or_duty, clear, exclusion_clear_iff]

theorem disability_iff (c g) :
    disability.expected .established c g = .established ↔
      (c .war = .established ∨ c .duty = .established ∨ c .illness = .established) ∧
        ∀ x, g x = .negated := by
  have pos : covered disabilityCauses.expected c = .established ↔
      c .war = .established ∨ c .duty = .established ∨ c .illness = .established := by
    change (((c .war).not.and ((c .duty).not.and ((c .illness).not.and .established))).not = _) ↔ _
    cases c .war <;> cases c .duty <;> cases c .illness <;> decide
  have clear (a : FactStatus) : a.not = .established ↔ a = .negated := by cases a <;> decide
  simp [disability, withinCase, FactStatus.and_eq_established_iff, pos, clear, exclusion_clear_iff]

/-- 仅因病时，死亡不落入第7条，致残仍须审查第10条。 -/
theorem illness_only (c : Cause → FactStatus) (g)
    (w : c .war = .negated) (d : c .duty = .negated) (i : c .illness = .established) :
    death.expected .established c g = .negated ∧
    disability.expected .established c g = (exclusion.expected g).not := by
  have a : covered deathCauses.expected c = .negated := by
    simp [covered, deathCauses, w, d]; rfl
  have b : covered disabilityCauses.expected c = .established := by
    simp [covered, disabilityCauses, w, d, i]; rfl
  simp [death, disability, withinCase, a, b, FactStatus.established_and]
  rfl

/-- 对同一旧伤，分别核实退役、其后参加工作、参加工作后复发的时序。 -/
@[legal_model] def relapse :
    LegalModel (FactStatus → (Cause → FactStatus) → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-07-01"⟩ 11 "1"
        "已经评定残疾等级的因战、因公致残的军人退出现役参加工作后旧伤复发的，依法享受相应的工伤待遇。"
     methods := [.literal]
     conclusion := "已评级的因战或因公致残者退役参加工作后旧伤复发，触发相应工伤待遇。"
     scopeNote := "复用第7条相同的原因范围，因果对象改为原致残事件。不以曾领取伤亡保险金为条件。"
     supporting := [⟨deathCauses.reading.source, .relatedProvision, "两条同列因战、因公。"⟩]
     externalFacts := ["适格且一致的致残记录、致残原因、评级、退役、退役后参加工作、退役参加工作后旧伤复发。"] },
   fun ok c graded released job later =>
     if (released = .negated ∧ (job = .established ∨ later = .established)) ∨
        (job = .negated ∧ later = .established) then .undetermined
     else withinCase ok (FactStatus.all [covered deathCauses.expected c, graded, released, job, later])⟩

theorem relapse_iff (c r a j l) :
    relapse.expected .established c r a j l = .established ↔
      (c .war = .established ∨ c .duty = .established) ∧ r = .established ∧
        a = .established ∧ j = .established ∧ l = .established := by
  cases a <;> cases j <;> cases l <;>
    simp [relapse, withinCase, FactStatus.all, FactStatus.and_eq_established_iff, war_or_duty]

theorem inconsistent_relapse (c r a) :
    relapse.expected .established c r a .negated .established = .undetermined := by
  simp [relapse]

example : disability.expected .established (fun _ => .established)
    (fun x => if x = .military then .undetermined else .negated) = .undetermined := by decide

/-- 第16条第1款。依次输出成套义务触发、已触发且两方均完成。 -/
@[legal_model] def transfer :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-07-01"⟩ 16 "1"
        "军人退出现役后参加职工基本养老保险的，由军队后勤（联勤）机关财务部门将军人退役养老保险关系和相应资金转入地方社会保险经办机构，地方社会保险经办机构办理相应的转移接续手续。"
     methods := [.literal]
     conclusion := "退役后参加职工基本养老保险触发转移接续。军方转入关系和相应资金，地方办理接续。"
     scopeNote := "同时检查两方工作，不从地方已办理倒推资金到账。"
     externalFacts := ["适格且一致的军人记录、退役后参保、军方关系和相应资金分别转入地方、地方接续。"] },
   fun ok joined relation funds localDone =>
     let duty := withinCase ok joined
     (duty, withinCase ok (FactStatus.all [joined, relation, funds, localDone]))⟩

theorem transfer_complete_iff (ok j r f d) :
    (transfer.expected ok j r f d).2 = .established ↔
      ok = .established ∧ j = .established ∧ r = .established ∧ f = .established ∧
        d = .established := by
  cases ok <;> simp [transfer, withinCase, FactStatus.all, FactStatus.and_eq_established_iff]

private theorem missing_funds (d : FactStatus) :
    transfer.expected .established .established .established .negated d =
      (.established, .negated) := by cases d <;> rfl

/-- 同一险种的入伍前缴费、服现役、退役后缴费。已核无该段填零，未核填空。 -/
@[legal_model] structure Periods where
  prior : Option Nat
  service : Option Nat
  later : Option Nat

/-- 各段按同一精确单位录入，不作月份与日数换算。 -/
@[legal_model] def total (p : Periods) : Option Nat := do
  let a ← p.prior
  let b ← p.service
  let c ← p.later
  return a + b + c

@[legal_model] def pension : LegalModel (FactStatus → Periods → Option Nat) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-07-01"⟩ 16 "2"
        "军人服现役年限与入伍前和退出现役后参加职工基本养老保险的缴费年限合并计算。"
     methods := [.literal]
     conclusion := "职工基本养老保险年限计入服现役段，合并入伍前和退役后本险种缴费段。"
     scopeNote := "只核算年限，不判断领取资格，不以转移办结为条件。"
     externalFacts := ["是否为适格且记录一致的军人职工养老年限核算、三段已核时长。"] },
   fun ok p => if ok = .established then total p else none⟩

@[legal_model] def unemployment :
    LegalModel (FactStatus → FactStatus → Periods → FactStatus × Option Nat) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-07-01"⟩ 49 "1"
        "军人退出现役后参加失业保险的，其服现役年限视同失业保险缴费年限，与入伍前和退出现役后参加失业保险的缴费年限合并计算。"
     methods := [.literal]
     conclusion := "退役后参加失业保险才按本条视同缴费，合并前后失业保险缴费段。"
     scopeNote := "分别返回本条触发状态和可核总数，退役后有正缴费时长却否认参保时未决，不反推领取资格。"
     externalFacts := ["适格且记录一致的军人个案、退役后参加失业保险事实、本险种三段时长。"] },
   fun ok joined p =>
     let applies := if joined = .negated ∧ p.later ≠ none ∧ p.later ≠ some 0 then
       FactStatus.undetermined else withinCase ok joined
     (applies, if applies = .established then total p else none)⟩

theorem pension_missing_iff (ok p) :
    pension.expected ok p = none ↔ ok ≠ .established ∨
      p.prior = none ∨ p.service = none ∨ p.later = none := by
  obtain ⟨a,b,c⟩ := p
  cases ok <;> cases a <;> cases b <;> cases c <;> simp [pension, total]

theorem unemployment_missing_iff (ok j p) :
    (unemployment.expected ok j p).2 = none ↔ ok ≠ .established ∨ j ≠ .established ∨
      p.prior = none ∨ p.service = none ∨ p.later = none := by
  cases ok <;> cases j <;> simp [unemployment, withinCase] <;> try split <;> simp_all
  exact pension_missing_iff .established p |>.trans (by simp)

theorem pension_without_completion (a b c : Nat) (d : FactStatus) :
    transfer.expected .established .established .established .negated d =
      (.established, .negated) ∧
    pension.expected .established ⟨some a, some b, some c⟩ = some (a + b + c) :=
  ⟨missing_funds d, rfl⟩

/-- 在相同合成时长下，失业保险的参保事实未核时不能直接套用养老年限。 -/
theorem participation_matters (a b c : Nat) :
    let p : Periods := ⟨some a, some b, some c⟩
    pension.expected .established p = some (a + b + c) ∧
    unemployment.expected .established .undetermined p = (.undetermined, none) ∧
    unemployment.expected .established .negated { p with later := some 0 } = (.negated, none) ∧
    unemployment.expected .established .established p = (.established, some (a + b + c)) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem inconsistent_contributions (a b : Option Nat) (c : Nat) :
    unemployment.expected .established .negated ⟨a, b, some (c + 1)⟩ =
      (.undetermined, none) := by simp [unemployment]

theorem service_omitted_iff (a b c : Nat) :
    (unemployment.expected .established .established ⟨some a, some b, some c⟩).2 =
      some (a + c) ↔ b = 0 := by
  change some (a + b + c) = some (a + c) ↔ _
  simp

example : pension.expected .established ⟨some 0, some 1, some 0⟩ = some 1 ∧
    unemployment.expected .established .established ⟨some 2, none, some 4⟩ =
      (.established, none) := by decide

-- 已否认退役却肯定退役后参加工作，即使没有复发也应先核对记录。
example : relapse.expected .established (fun _ => .established) .established
    .negated .established .negated = .undetermined := by decide

-- 核对条款定位，特别是第10条各项、第16条两款和第9条所依的给付条文。
example :
    ([deathCauses.reading.source, disabilityCauses.reading.source, crime.reading.source,
      substances.reading.source, selfHarm.reading.source, other.reading.source,
      exclusion.reading.source, basis.reading.source, death.reading.source,
      disability.reading.source, relapse.reading.source, transfer.reading.source,
      pension.reading.source, unemployment.reading.source] ++
      basis.reading.supporting.map (·.source)).map
        (fun s => (s.provision.article, s.provision.paragraph)) =
      [(7, "1"), (8, "1"), (10, "1.1"), (10, "1.2"), (10, "1.3"), (10, "1.4"),
       (10, "1"), (9, "1"), (7, "1"), (8, "1"), (11, "1"), (16, "1"), (16, "2"),
       (49, "1"), (7, "1"), (8, "1")] := by decide

end CnLaw.Semantics.MilitaryInsurance.Benefits

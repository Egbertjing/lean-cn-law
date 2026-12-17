import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.ThresholdChange

/-!
[INPUT]: 《专利法》第十五条第一款及两版实施细则。金额以分计。
[OUTPUT]: 区分奖励和报酬，比较同一项专利的默认奖金下限。
[POS]: 知识产权专题。个案适用版本由外部核定。
[PROTOCOL]: Update this header on change, then check AGENTS.md
-/
namespace CnLaw.Semantics.PatentReward
open CnLaw

/-- 两项输出依次表示本款的奖励义务和合理报酬义务是否触发。 -/
@[legal_model] def duties (unitGranted serviceInvention exploited : Bool) : Bool × Bool :=
  let reward := unitGranted && serviceInvention
  (reward, reward && exploited)

@[legal_source] def article15 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_003", "2021-06-01", .ordinary 15, "1"⟩
  quotation := "被授予专利权的单位应当对职务发明创造的发明人或者设计人给予奖励；发明创造专利实施后，根据其推广应用的范围和取得的经济效益，对发明人或者设计人给予合理的报酬。"

@[legal_model] def dutyModel := LegalModel.mk
  { source := article15
    methods := [.literal]
    conclusion := "获授权单位对职务发明创造的发明人或设计人负奖励义务。专利实施后另负合理报酬义务。"
    scopeNote := "仅判断本款两项义务的触发，不计算合理报酬或判断是否已经履行。"
    externalFacts := ["单位获授专利权、职务属性、发明人或设计人身份及实施事实均已核定。"] }
  duties

theorem reward_without_remuneration_iff (g s e : Bool) :
    duties g s e = (true, false) ↔ g = true ∧ s = true ∧ e = false := by
  cases g <;> cases s <;> cases e <;> decide

theorem both_due_iff (g s e : Bool) :
    duties g s e = (true, true) ↔ g = true ∧ s = true ∧ e = true := by
  cases g <;> cases s <;> cases e <;> decide

@[legal_model, legal_non_action] inductive Patent where
  | invention | utilityModel | design
  deriving DecidableEq

@[legal_source] def article77 : LawSource.SourceText where
  provision := ⟨.pending "patent_implementing_rules" "中华人民共和国专利法实施细则",
    "2010-02-01", .ordinary 77, "1"⟩
  quotation := "被授予专利权的单位未与发明人、设计人约定也未在其依法制定的规章制度中规定专利法第十六条规定的奖励的方式和数额的，应当自专利权公告之日起3个月内发给发明人或者设计人奖金。一项发明专利的奖金最低不少于3000元；一项实用新型专利或者外观设计专利的奖金最低不少于1000元。"

@[legal_source] def article93 : LawSource.SourceText where
  provision := ⟨.pending "patent_implementing_rules" "中华人民共和国专利法实施细则",
    "2024-01-20", .ordinary 93, "1"⟩
  quotation := "被授予专利权的单位未与发明人、设计人约定也未在其依法制定的规章制度中规定专利法第十五条规定的奖励的方式和数额的，应当自公告授予专利权之日起3个月内发给发明人或者设计人奖金。一项发明专利的奖金最低不少于4000元；一项实用新型专利或者外观设计专利的奖金最低不少于1500元。"

@[legal_model] def patentKinds : LegalModel (List Patent) where
  reading := {
    source := article93
    supporting := [⟨article77, .historicalText, "两版列举相同三类专利。"⟩]
    methods := [.literal]
    conclusion := "发明单列，实用新型和外观设计共用另一档下限。"
    scopeNote := "限两款奖金标准中的专利种类，不判断专利授权条件。" }
  expected := [.invention, .utilityModel, .design]

@[legal_model] def patentTerms : LegalModel.EnumerationMapping patentKinds where
  entries := [("发明专利", [.invention]), ("实用新型专利", [.utilityModel]), ("外观设计专利", [.design])]

@[legal_model] def minimumFen (invention other : Nat) : Patent → Nat
  | .invention => invention
  | .utilityModel | .design => other

/-- 已确定奖励义务。任一安排覆盖奖励方式和数额时，默认标准不作判断。 -/
@[legal_model] def check (floor : Patent → Nat) (p : Patent) (agreed regulated : Bool)
    (fen : Nat) : Option Bool :=
  if agreed || regulated then none
  else some (ThresholdChange.holds .ge (floor p) fen)

@[legal_model] def oldRule := LegalModel.mk
  { source := article77
    methods := [.literal]
    conclusion := "未约定且依法制定的规章制度也未规定时，每项发明至少3000元，实用新型或外观设计至少1000元。"
    scopeNote := "限2010年版第一款的金额比较，不判断发放期限、从优奖励或实施报酬。"
    assumptions := ["按每项专利以分计，等于下限即达标。"]
    externalFacts := ["已核定奖励义务、专利类型、约定及依法制定的规章制度对奖励方式和数额的覆盖。"] }
  (check (minimumFen 300000 100000))

@[legal_model] def newRule := LegalModel.mk
  { source := article93
    supporting := [⟨article15, .relatedProvision, "奖励与实施后的合理报酬分列。只比较奖励。"⟩,
                   ⟨article77, .historicalText, "旧版仅供金额对照，不据此决定过渡适用。"⟩]
    methods := [.literal, .systematic]
    conclusion := "未约定且依法制定的规章制度也未规定时，每项发明至少4000元，实用新型或外观设计至少1500元。"
    scopeNote := "限2024年施行版第一款的金额比较，不判断发放期限、从优奖励或实施报酬。"
    assumptions := ["按每项专利以分计，等于下限即达标。"]
    externalFacts := ["已核定奖励义务、专利类型、约定及依法制定的规章制度对奖励方式和数额的覆盖。"] }
  (check (minimumFen 400000 150000))

theorem excluded_iff (p : Patent) (a r : Bool) (x : Nat) :
    (oldRule.expected p a r x = none ↔ a = true ∨ r = true) ∧
    (newRule.expected p a r x = none ↔ a = true ∨ r = true) := by
  cases a <;> cases r <;> simp [oldRule, newRule, check]

theorem boundary (p : Patent) :
    let lo := minimumFen 300000 100000 p
    let hi := minimumFen 400000 150000 p
    oldRule.expected p false false 0 = some false ∧
    oldRule.expected p false false (lo - 1) = some false ∧
    oldRule.expected p false false lo = some true ∧
    newRule.expected p false false 0 = some false ∧
    newRule.expected p false false (hi - 1) = some false ∧
    newRule.expected p false false hi = some true := by
  cases p <;> decide

theorem new_implies_old (p : Patent) (a r : Bool) (x : Nat) :
    newRule.expected p a r x = some true → oldRule.expected p a r x = some true := by
  cases a <;> cases r <;> cases p <;> simp [oldRule, newRule, check, ThresholdChange.holds, minimumFen]
  all_goals
    intro h
    have := of_decide_eq_true h
    apply decide_eq_true
    omega

theorem exits_iff (p : Patent) (a r : Bool) (x : Nat) :
    (oldRule.expected p a r x = some true ∧ newRule.expected p a r x = some false) ↔
      a = false ∧ r = false ∧
      match p with
      | .invention => 300000 ≤ x ∧ x < 400000
      | .utilityModel | .design => 100000 ≤ x ∧ x < 150000 := by
  cases a <;> cases r <;> cases p <;> simp [oldRule, newRule, check, ThresholdChange.holds, minimumFen]
  all_goals
    constructor
    · rintro ⟨lo, hi⟩
      exact ⟨of_decide_eq_true lo, Nat.lt_of_not_ge (of_decide_eq_false hi)⟩
    · rintro ⟨lo, hi⟩
      exact ⟨decide_eq_true lo, decide_eq_false (Nat.not_le_of_lt hi)⟩

end CnLaw.Semantics.PatentReward

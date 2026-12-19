import CnLaw.Kernel.LegalModel.Attributes

/-!
# 个人人民币整存整取定期储蓄的一次支取

截至 2026-12-18。开户日即存入日，原存单所定利率与开户日相应挂牌利率一致。
法源、版本和排除产品见 docs/mapping/economic/term-savings.md。
只回答假如按所列本金办理，哪些部分适用哪一天的哪类挂牌利率。
第29条的存单和身份证明、产品办理条件、实际报价、日数与舍入均须另核。
-/
namespace CnLaw.Semantics.TermSavings
open CnLaw

/-- 节假日例外。blocked 表示恰逢法定节假日到期且因此无法按期取款。
first 是对应储蓄机构假期首日的连续日序，不能直接用到期日代替。 -/
@[legal_model] def holiday (day : Nat) (blocked : Option Bool) (first : Option Nat) :
    Option Bool :=
  if blocked = some false then some false
  else match first with
    | none => none
    | some start => if day + 1 = start then blocked else some false

@[legal_model] def holidayRule := LegalModel.mk
  { source := ⟨⟨.pending "pbc-1993-7" "关于执行《储蓄管理条例》的若干规定",
        "1993-01-14", .ordinary 30, "1"⟩,
        "如定期存款恰逢法定节假日到期，造成储户不能按期取款，储户可在储蓄机构节假日前一天办理支取存款，对此，手续上视同提前支取，但利息按到期支取计算。"⟩
    methods := [.literal]
    conclusion := "到期受阻和机构放假前一日办理须同时成立。任一已否定即排除此例外。"
    scopeNote := "限未到期支取的计息判断，保留提前支取手续。"
    externalFacts := ["到期日的法定节假日属性、不能按期取款的因果事实及对应机构假期。"] }
  holiday

/-- 利率的挂牌种类和查价日。定期档次依原存单另核。 -/
@[legal_model, legal_non_action] inductive Rate where
  | demand
  | fixed
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Basis where
  | invalid | missing | early | holidayTerm | term | late | rollover | checkAgreement
  deriving DecidableEq, Repr

attribute [legal_auxiliary "金额越界或日期顺序错误的输入诊断"] Basis.invalid
attribute [legal_auxiliary "缺少日期或节假日事实的待核状态"] Basis.missing
attribute [legal_auxiliary "尚未查明自动转存约定的证据状态"] Basis.checkAgreement

/-- 每个金额均为分。invalid、missing 的零仅占位，不表示已核定金额。余额仅在提前支取时列示，余额利率以存至到期为条件；
余额为零则不计息。late 使用同一笔本金，第二个利率仅指超期期间。
rollover 和 checkAgreement 均保留原存期的开户日定期依据，后续期间另核。 -/
@[legal_model] structure Plan where
  basis : Basis
  drawn : Int
  balance : Int
  primaryRate : Option (Rate × Nat)
  secondaryRate : Option (Rate × Nat)
  deriving DecidableEq, Repr

/-- dates 按开户、到期、支取排列。renewal 只指覆盖本笔到期的自动转存约定。
adjusted 记录原存期内是否调息，升降或未知都不改变选率。 -/
@[legal_model] def selectPlan (principal request : Int) (dates : Option (Nat × Nat × Nat))
    (blocked : Option Bool) (first : Option Nat) (renewal _adjusted : Option Bool) : Plan :=
  if principal ≤ 0 ∨ request ≤ 0 ∨ principal < request then ⟨.invalid, 0, 0, none, none⟩
  else match dates with
    | none => ⟨.missing, 0, 0, none, none⟩
    | some (opened, due, day) =>
      if due ≤ opened ∨ day < opened then ⟨.invalid, 0, 0, none, none⟩
      else if day < due then
        match holiday day blocked first with
        | none => ⟨.missing, 0, 0, none, none⟩
        | some true => ⟨.holidayTerm, request, (principal - request), some (.fixed, opened), some (.fixed, opened)⟩
        | some false => ⟨.early, request, (principal - request), some (.demand, day), some (.fixed, opened)⟩
      else if day = due then ⟨.term, request, 0, some (.fixed, opened), none⟩
      else match renewal with
        | none => ⟨.checkAgreement, request, 0, some (.fixed, opened), none⟩
        | some true => ⟨.rollover, request, 0, some (.fixed, opened), none⟩
        | some false => ⟨.late, request, 0, some (.fixed, opened), some (.demand, day)⟩

@[legal_model] def withdrawalRule := LegalModel.mk
  { source := ⟨⟨.pending "savings-regulation" "储蓄管理条例", "2011-01-08", .ordinary 24, "1"⟩,
      "未到期的定期储蓄存款，全部提前支取的，按支取日挂牌公告的活期储蓄存款利率计付利息；部分提前支取的，提前支取的部分按支取日挂牌公告的活期储蓄存款利率计付利息，其余部分到期时按存单开户日挂牌公告的定期储蓄存款利率计付利息。"⟩
    supporting := [
      ⟨⟨⟨.pending "savings-regulation" "储蓄管理条例", "2011-01-08", .ordinary 25, "1"⟩,
        "逾期支取的定期储蓄存款，其超过原定存期的部分，除约定自动转存的外，按支取日挂牌公告的活期储蓄存款利率计付利息。"⟩,
        .relatedProvision, "late 仅超期期间用支取日活期，约定转存须另核。"⟩,
      ⟨⟨⟨.pending "savings-regulation" "储蓄管理条例", "2011-01-08", .ordinary 26, "1"⟩,
        "定期储蓄存款在存期内遇有利率调整，按存单开户日挂牌公告的相应的定期储蓄存款利率计付利息。"⟩,
        .relatedProvision, "原存期适用开户日定期，提前支取部分另依第二十四条。"⟩,
      ⟨⟨⟨.pending "pbc-1999-77" "人民币利率管理规定", "1999-03-03", .ordinary 11, "2"⟩,
        "定期储蓄存款按存人日挂牌公告的利率计息，利随本清，遇利率调整不分段计息。"⟩,
        .companionNorm, "正常到期按存入日定期。存人日照录人民银行发布本第五页。"⟩,
      ⟨holidayRule.reading.source, .companionNorm, "节前特例按到期计息。"⟩]
    methods := [.literal, .systematic]
    conclusion := "普通提前支取按本金分开，逾期无约定按期间分开。调息不切分原存期。"
    scopeNote := "个人人民币整存整取，同笔本金的原存期与本次支取，不推断转存结果。"
    assumptions := ["整数分与连续日序。金额异常或日期倒置为输入错误，不是拒付事由。"]
    externalFacts := ["产品适用性、存单、日期、节假日事实、自动转存约定及效力。"] }
  selectPlan

@[legal_model] def rates : LegalModel (List Rate) :=
  ⟨{ withdrawalRule.reading with
     conclusion := "区分支取日活期和开户日定期两种挂牌利率依据。" }, [.demand, .fixed]⟩

@[legal_model] def rateTerms : LegalModel.EnumerationMapping rates :=
  { entries := [("支取日挂牌公告的活期储蓄存款利率", [.demand]),
                ("存单开户日挂牌公告的定期储蓄存款利率", [.fixed])] }

@[legal_model] def bases : LegalModel (List Basis) :=
  ⟨{ withdrawalRule.reading with
     conclusion := "区分提前支取、到期、超期及自动转存。到期包括提前支取后余款的到期。" },
    [.early, .term, .late, .rollover]⟩

@[legal_model] def basisTerms : LegalModel.EnumerationMapping bases :=
  { entries := [("提前支取", [.early]), ("到期时", [.term]),
                ("超过原定存期的部分", [.late]), ("约定自动转存", [.rollover])] }

@[legal_model] def specialBasis : LegalModel (List Basis) :=
  ⟨{ holidayRule.reading with
     conclusion := "节假日例外中的到期计息与普通提前支取分列。" }, [.holidayTerm]⟩

@[legal_model] def holidayTerms : LegalModel.EnumerationMapping specialBasis :=
  { entries := [("利息按到期支取计算", [.holidayTerm])] }

theorem holiday_iff (d : Nat) (b : Option Bool) (f : Option Nat) :
    holiday d b f = some true ↔ b = some true ∧ f = some (d + 1) := by
  cases b with
  | none => cases f <;> simp [holiday] <;> split <;> simp
  | some b => cases b <;> cases f <;> simp [holiday, eq_comm]

theorem invalid_amount (p x : Int) (ds b f r a)
    (h : p ≤ 0 ∨ x ≤ 0 ∨ p < x) :
    selectPlan p x ds b f r a = ⟨.invalid, 0, 0, none, none⟩ := by simp [selectPlan, h]

theorem missing_dates (p x : Int) (b f r a) (hx : 0 < x) (hp : x ≤ p) :
    selectPlan p x none b f r a = ⟨.missing, 0, 0, none, none⟩ := by
  unfold selectPlan
  split <;> first | rfl | omega

theorem invalid_dates (p x : Int) (o m d : Nat) (b f r a) (h : m ≤ o ∨ d < o) :
    selectPlan p x (some (o,m,d)) b f r a = ⟨.invalid, 0, 0, none, none⟩ := by
  simp [selectPlan, h]

theorem early_split (p x : Int) (o m d : Nat) (b f r a)
    (hx : 0 < x) (hp : x ≤ p) (ho : o ≤ d) (hd : d < m)
    (h : holiday d b f = some false) :
    selectPlan p x (some (o,m,d)) b f r a = ⟨.early, x, (p - x), some (.demand, d), some (.fixed, o)⟩ ∧
    x + (p - x) = p ∧ (0 < p - x ↔ x < p) ∧ (p - x = 0 ↔ x = p) := by
  simp [selectPlan, h, hd, show ¬ (p ≤ 0 ∨ x ≤ 0 ∨ p < x) by omega,
    show ¬ (m ≤ o ∨ d < o) by omega] <;> omega

theorem holiday_term (p x : Int) (o m d : Nat) (r a)
    (hx : 0 < x) (hp : x ≤ p) (ho : o ≤ d) (hd : d < m) :
    selectPlan p x (some (o,m,d)) (some true) (some (d+1)) r a =
      ⟨.holidayTerm, x, (p - x), some (.fixed, o), some (.fixed, o)⟩ := by
  simp [selectPlan, holiday, hd, show ¬ (p ≤ 0 ∨ x ≤ 0 ∨ p < x) by omega,
    show ¬ (m ≤ o ∨ d < o) by omega]

theorem unresolved_holiday (p x : Int) (o m d : Nat) (b f r a)
    (hx : 0 < x) (hp : x ≤ p) (ho : o ≤ d) (hd : d < m)
    (h : holiday d b f = none) :
    selectPlan p x (some (o,m,d)) b f r a = ⟨.missing, 0, 0, none, none⟩ := by
  simp [selectPlan, h, hd, show ¬ (p ≤ 0 ∨ x ≤ 0 ∨ p < x) by omega,
    show ¬ (m ≤ o ∨ d < o) by omega]

theorem maturity (p x : Int) (o m : Nat) (b f r a)
    (hx : 0 < x) (hp : x ≤ p) (hm : o < m) :
    selectPlan p x (some (o,m,m)) b f r a = ⟨.term, x, 0, some (.fixed, o), none⟩ := by
  simp [selectPlan, show ¬ (p ≤ 0 ∨ x ≤ 0 ∨ p < x) by omega, Nat.not_le.mpr hm,
    show ¬ m < o by omega]

theorem overdue (p x : Int) (o m d : Nat) (b f r a)
    (hx : 0 < x) (hp : x ≤ p) (hm : o < m) (hd : m < d) :
    selectPlan p x (some (o,m,d)) b f r a =
      match r with
      | none => ⟨.checkAgreement, x, 0, some (.fixed, o), none⟩
      | some true => ⟨.rollover, x, 0, some (.fixed, o), none⟩
      | some false => ⟨.late, x, 0, some (.fixed, o), some (.demand, d)⟩ := by
  cases r with
  | none => simp [selectPlan, show ¬ (p ≤ 0 ∨ x ≤ 0 ∨ p < x) by omega,
      show ¬ (m ≤ o ∨ d < o) by omega, show ¬ d < m by omega, show d ≠ m by omega]
  | some r => cases r <;> simp [selectPlan, show ¬ (p ≤ 0 ∨ x ≤ 0 ∨ p < x) by omega,
      show ¬ (m ≤ o ∨ d < o) by omega, show ¬ d < m by omega, show d ≠ m by omega]

theorem adjustment_invariant (p x : Int) (ds b f r a a') :
    selectPlan p x ds b f r a = selectPlan p x ds b f r a' := rfl

/-- 差一分从部分变全部，再多一分超出本金。 -/
theorem cent_boundary (p : Int) (o m d : Nat) (r a)
    (hp : 1 < p) (ho : o ≤ d) (hd : d < m) :
    selectPlan p (p-1) (some (o,m,d)) (some false) none r a =
      ⟨.early, (p-1), 1, some (.demand, d), some (.fixed, o)⟩ ∧
    selectPlan p p (some (o,m,d)) (some false) none r a =
      ⟨.early, p, 0, some (.demand, d), some (.fixed, o)⟩ ∧
    selectPlan p (p+1) (some (o,m,d)) (some false) none r a = ⟨.invalid, 0, 0, none, none⟩ := by
  refine ⟨?_, ?_, invalid_amount _ _ _ _ _ _ _ (by omega)⟩
  · rw [(early_split p (p-1) o m d _ _ r a (by omega) (by omega) ho hd
      (by simp [holiday])).1, show p - (p-1) = 1 by omega]
  · rw [(early_split p p o m d _ _ r a (by omega) (by omega) ho hd
      (by simp [holiday])).1, show p - p = 0 by omega]

/-- 连续三个日序，未约定自动转存，排除节假日例外。 -/
theorem adjacent_days (p : Int) (o d : Nat) (a) (hp : 0 < p) (ho : o ≤ d) :
    selectPlan p p (some (o,d+1,d)) (some false) none (some false) a =
      ⟨.early, p, 0, some (.demand, d), some (.fixed, o)⟩ ∧
    selectPlan p p (some (o,d+1,d+1)) none none (some false) a = ⟨.term, p, 0, some (.fixed, o), none⟩ ∧
    selectPlan p p (some (o,d+1,d+2)) none none (some false) a =
      ⟨.late, p, 0, some (.fixed, o), some (.demand, d+2)⟩ := by
  refine ⟨?_, maturity _ _ _ _ _ _ _ _ hp (by omega) (by omega),
    overdue p p o (d+1) (d+2) none none (some false) a hp (by omega) (by omega) (by omega)⟩
  rw [(early_split p p o (d+1) d _ _ _ a hp (by omega) ho (by omega)
      (by simp [holiday])).1, show p - p = 0 by omega]

-- 具体日序仅用于比较，未用固定天数替代约定月数。
example : selectPlan 10000 9999 (some (10,102,101)) (some false) none none (some true) =
    ⟨.early, 9999, 1, some (.demand, 101), some (.fixed, 10)⟩ := by decide

example : selectPlan 10000 10000 (some (10,102,99)) (some true) (some 100) none none =
    ⟨.holidayTerm, 10000, 0, some (.fixed, 10), some (.fixed, 10)⟩ := by decide

example : selectPlan 10000 10000 (some (10,102,98)) (some true) (some 100) none none =
    ⟨.early, 10000, 0, some (.demand, 98), some (.fixed, 10)⟩ := by decide

example : selectPlan 10000 1 (some (10,102,99)) none (some 100) none none = ⟨.missing, 0, 0, none, none⟩ := by decide

example : selectPlan 10000 10000 (some (10,102,103)) none none none none =
    ⟨.checkAgreement, 10000, 0, some (.fixed, 10), none⟩ := by decide

example : selectPlan 10000 10000 (some (10,102,103)) none none (some true) none =
    ⟨.rollover, 10000, 0, some (.fixed, 10), none⟩ := by decide

example : selectPlan 10000 (-1) none none none none none = ⟨.invalid, 0, 0, none, none⟩ := by decide
example : selectPlan 10000 0 none none none none none = ⟨.invalid, 0, 0, none, none⟩ := by decide

-- 核对两个主条号与配套条号的顺序，避免把条例和配套规定的同号条文混用。
example : holidayRule.provision.article = .ordinary 30 ∧
    withdrawalRule.provision.article = .ordinary 24 ∧
    (withdrawalRule.supporting.map fun s => (s.provision.law, s.provision.article)) =
      [(.pending "savings-regulation" "储蓄管理条例", .ordinary 25),
       (.pending "savings-regulation" "储蓄管理条例", .ordinary 26),
       (.pending "pbc-1999-77" "人民币利率管理规定", .ordinary 11),
       (.pending "pbc-1993-7" "关于执行《储蓄管理条例》的若干规定", .ordinary 30)] := by decide

theorem holiday_missing_iff (d : Nat) (b : Option Bool) (f : Option Nat) :
    holidayRule.expected d b f = none ↔
      (b ≠ some false ∧ f = none) ∨ (b = none ∧ f = some (d + 1)) := by
  change holiday d b f = none ↔ _
  cases b with
  | none =>
    cases f with
    | none => simp [holiday]
    | some n => by_cases h : d + 1 = n <;> simp [holiday, h, eq_comm] <;> omega
  | some b => cases b <;> cases f <;> simp [holiday] <;> split <;> simp

theorem holiday_excluded_iff (d : Nat) (b : Option Bool) (f : Option Nat) :
    holidayRule.expected d b f = some false ↔
      b = some false ∨ ∃ n, f = some n ∧ d + 1 ≠ n := by
  change holiday d b f = some false ↔ _
  cases b with
  | none => cases f <;> simp [holiday] <;> split <;> simp_all
  | some b => cases b <;> cases f <;> simp [holiday] <;> split <;> simp_all

theorem early_missing_iff (p x : Int) (o m d : Nat) (b f r a)
    (hx : 0 < x) (hp : x ≤ p) (ho : o ≤ d) (hd : d < m) :
    (withdrawalRule.expected p x (some (o,m,d)) b f r a).basis = .missing ↔
      (b ≠ some false ∧ f = none) ∨ (b = none ∧ f = some (d + 1)) := by
  rw [← holiday_missing_iff]
  change (selectPlan p x (some (o,m,d)) b f r a).basis = .missing ↔ holiday d b f = none
  cases h : holiday d b f with
  | none => simp [unresolved_holiday p x o m d b f r a hx hp ho hd h]
  | some v =>
    cases v <;> simp [selectPlan, h, hd, show ¬ (p ≤ 0 ∨ x ≤ 0 ∨ p < x) by omega,
      show ¬ (m ≤ o ∨ d < o) by omega]

example : (withdrawalRule.expected 10000 10000 (some (10,102,99)) (some true)
    none none none).basis = .missing ∧
    holidayRule.expected 99 (some true) (some 100) = some true ∧
    holidayRule.expected 99 (some true) (some 101) = some false ∧
    holidayRule.expected 99 (some false) none = some false := by decide

end CnLaw.Semantics.TermSavings

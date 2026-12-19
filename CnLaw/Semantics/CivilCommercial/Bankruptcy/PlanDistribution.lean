import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Allocation
import CnLaw.Kernel.Organization

/-!
# 企业破产法第93条第2、3款：终止计划执行后的债权余额与同顺位补差

2006年8月27日通过，2007年6月1日施行。https://xzfy.moj.gov.cn/c/2021-01-06/487747.shtml
以实际裁定为起点。比例按累计受偿额与调整前核定债权额计算，保留原始分子分母。
比较的是本轮分配前的必要条件，不决定分配额。两种解释均待法学复核。
-/

namespace CnLaw.Semantics.Bankruptcy.PlanDistribution
open CnLaw CnLaw.Allocation CnLaw.Organization

/-- 只判断本款是否使调整承诺失效。请求或执行失败本身不能代替裁定。 -/
@[legal_model] def lapse : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_020", "2007-06-01", 93, "2"⟩,
       "人民法院裁定终止重整计划执行的，债权人在重整计划中作出的债权调整的承诺失去效力。债权人因执行重整计划所受的清偿仍然有效，债权未受清偿的部分作为破产债权。"⟩
     methods := [.literal]
     conclusion := "以法院裁定终止执行为调整承诺失效的条件。"
     scopeNote := "仅及计划内的债权调整承诺，裁定事实未明时保留未定。" },
   fun order => order⟩

/-- 输入裁定事实、调整前债权额和计划执行中已受清偿额（分）。
返回未经约分的受偿比例与破产债权余额。none 不表示余额为零。 -/
@[legal_model] def account :
    LegalModel (FactStatus → Nat → Nat → Option (ExactRat × Nat)) :=
  ⟨{ source := lapse.reading.source
     methods := [.literal]
     conclusion := "已受清偿保留效力，未受清偿部分按原债权扣除已受清偿计算。"
     scopeNote := "原额为零或受偿超过原额时须核账，不推断返还义务。" },
   fun order face paid =>
     if lapse.expected order = .established then
       if h : 0 < face ∧ paid ≤ face then some (⟨paid, face, h.1⟩, face - paid)
       else none
     else none⟩

theorem account_unavailable (order : FactStatus) (face paid : Nat) :
    account.expected order face paid = none ↔
      order ≠ .established ∨ face = 0 ∨ face < paid := by
  by_cases ho : order = .established
  · by_cases h : 0 < face ∧ paid ≤ face
    · simp [account, lapse, ho, h] <;> omega
    · simp [account, lapse, ho, h] <;> omega
  · simp [account, lapse, ho]

theorem payment_preserved (face paid : Nat) (hf : 0 < face) (hp : paid ≤ face) :
    ∃ balance, account.expected .established face paid =
      some (⟨paid, face, hf⟩, balance) ∧ balance + paid = face := by
  exact ⟨face - paid, by simp [account, lapse, hf, hp], by omega⟩

/-- 同顺位全表含本人，自比恒等。未足额者才有继续受偿的余额。 -/
@[legal_model] def equalGate : LegalModel (List ExactRat → ExactRat → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_03_020", "2007-06-01", 93, "3"⟩,
       "前款规定的债权人，只有在其他同顺位债权人同自己所受的清偿达到同一比例时，才能继续接受分配。"⟩
     supporting := [⟨account.reading.source, .relatedProvision, "已受清偿及未偿余额。"⟩]
     methods := [.literal]
     conclusion := "对照假设：把比例相等作为全体同顺位债权人每次受偿的共同门槛。"
     scopeNote := "包括尚未受偿者，检验初筛的双向等待前提，待复核。" },
   fun rank x => x.num < x.den ∧ x ∈ rank ∧ ∀ y ∈ rank, x.eqv y⟩

@[legal_model] def catchUp : LegalModel (List ExactRat → ExactRat → Prop) :=
  ⟨{ source := equalGate.reading.source
     supporting := [⟨account.reading.source, .relatedProvision, "已受清偿有效，余额仍属破产债权。"⟩]
     methods := [.systematic]
     conclusion := "补差假设：其他人均已达到或超过本人比例时，本人不再因比例领先而等待。"
     scopeNote := "对完整同顺位名单内的债权人逐一检查。只检验余额和比例，待复核。" },
   fun rank x => x.num < x.den ∧ x ∈ rank ∧ ∀ y ∈ rank, x.le y⟩

@[legal_auxiliary "登记初筛全员相等假设的解释状态，判定直接引用第3款模型。"]
def equalReading : Interpretation.Candidate (List ExactRat × ExactRat) where
  id := "bankruptcy-93-all-equal"
  provisionId := "cn_03_020#art93.3"
  methods := equalGate.reading.methods
  basis := { kind := .doctrinalOpinion
             sourceTitle := "企业破产法第93条第3款初筛假设 db18654231f3"
             scopeNote := equalGate.reading.scopeNote }
  status := .unverified
  applies := fun p => p.2 ∈ p.1
  holds := fun p => equalGate.expected p.1 p.2

@[legal_auxiliary "登记原帖补差异议的解释状态，判定直接引用第3款模型。"]
def catchUpReading : Interpretation.Candidate (List ExactRat × ExactRat) where
  id := "bankruptcy-93-catch-up"
  provisionId := "cn_03_020#art93.3"
  methods := catchUp.reading.methods
  basis := { kind := .doctrinalOpinion
             sourceTitle := "企业破产法第93条第3款补差异议（民商法复核帖第17项）"
             scopeNote := catchUp.reading.scopeNote }
  status := .unverified
  applies := fun p => p.2 ∈ p.1
  holds := fun p => catchUp.expected p.1 p.2

example : equalReading.isCurrent = false ∧ catchUpReading.isCurrent = false := by decide

/-- 由终止时的原始账目直接检验补差条件，避免按调整后的债权额重算。 -/
theorem account_gate_iff (order : FactStatus) (face paid balance : Nat)
    (x : ExactRat) (others : List ExactRat)
    (h : account.expected order face paid = some (x, balance)) :
    catchUp.expected (x :: others) x ↔
      0 < balance ∧ ∀ y ∈ others, paid * y.den ≤ y.num * face := by
  by_cases ho : order = .established
  · by_cases hv : 0 < face ∧ paid ≤ face
    · simp [account, lapse, ho, hv] at h
      rcases h with ⟨rfl, rfl⟩
      simp [catchUp, ExactRat.le]
      omega
    · simp [account, lapse, ho, hv] at h
  · simp [account, lapse, ho] at h

/-- 任意两人不等足以使全员相等读法阻断整组，包括第三人。 -/
theorem unequal_blocks_all (rank : List ExactRat) (a b : ExactRat)
    (ha : a ∈ rank) (hb : b ∈ rank) (hne : ¬ a.eqv b) :
    ∀ x, ¬ equalGate.expected rank x := by
  intro x hx
  exact hne (ExactRat.eqv_trans (ExactRat.eqv_symm (hx.2.2 a ha)) (hx.2.2 b hb))

@[legal_auxiliary "非空有限有理数列有最小元，用于证明补差条件的可达性。"]
private theorem minimum_exists (rank : List ExactRat) (hne : rank ≠ []) :
    ∃ x ∈ rank, ∀ y ∈ rank, x.le y := by
  induction rank with
  | nil => contradiction
  | cons a tail ih =>
    by_cases h : tail = []
    · subst tail
      exact ⟨a, by simp, by simp [ExactRat.le_refl]⟩
    obtain ⟨b, hb, low⟩ := ih h
    rcases ExactRat.le_total a b with hab | hba
    · refine ⟨a, by simp, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | ht
      · exact ExactRat.le_refl _
      · exact ExactRat.le_trans hab (low y ht)
    · refine ⟨b, List.mem_cons_of_mem _ hb, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | ht
      · exact hba
      · exact low y ht

/-- 补差读法下，有人通过当且仅当仍有余额。包括空表、全额结清与多人并列。 -/
theorem catchUp_exists_iff (rank : List ExactRat) :
    (∃ x ∈ rank, catchUp.expected rank x) ↔ ∃ y ∈ rank, y.num < y.den := by
  constructor
  · rintro ⟨x, hx, gate⟩
    exact ⟨x, hx, gate.1⟩
  rintro ⟨y, hy, unpaid⟩
  obtain ⟨x, hx, low⟩ := minimum_exists rank (by intro h; simp [h] at hy)
  refine ⟨x, hx, ?_, hx, low⟩
  apply Classical.byContradiction
  intro full
  have one : ExactRat.one.le x := by
    simp [ExactRat.le, ExactRat.one]
    omega
  have := ExactRat.le_trans one (low y hy)
  simp [ExactRat.le, ExactRat.one] at this
  omega

theorem tied_minima (rank : List ExactRat) (a b : ExactRat)
    (ga : catchUp.expected rank a) (gb : catchUp.expected rank b) : a.eqv b :=
  ExactRat.le_antisymm_eqv (ga.2.2 b gb.2.1) (gb.2.2 a ga.2.1)

/-- 在仍有余额时，两种解释就“是否有人通过”分歧的充要条件。 -/
theorem disagreement_iff (rank : List ExactRat) (unpaid : ∃ y ∈ rank, y.num < y.den) :
    ((∃ x ∈ rank, catchUp.expected rank x) ∧ (∀ x, ¬ equalGate.expected rank x)) ↔
      ∃ a ∈ rank, ∃ b ∈ rank, ¬ a.eqv b := by
  constructor
  · rintro ⟨_, blocked⟩
    obtain ⟨a, ha, bal⟩ := unpaid
    refine ⟨a, ha, ?_⟩
    apply Classical.byContradiction
    intro same
    apply blocked a
    refine ⟨bal, ha, ?_⟩
    intro b hb
    exact Classical.byContradiction fun h => same ⟨b, hb, h⟩
  · rintro ⟨a, ha, b, hb, hne⟩
    exact ⟨(catchUp_exists_iff rank).2 unpaid, unequal_blocks_all rank a b ha hb hne⟩

-- 裁定待查、已否定、原额为零和超额账目均不能输出一个虚构的零余额。
example : account.expected .undetermined 100 20 = none ∧
    account.expected .negated 100 20 = none ∧ account.expected .established 0 0 = none ∧
    account.expected .established 100 101 = none ∧
    account.expected .established 100 20 = some (⟨20, 100, by decide⟩, 80) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- 第三人未受偿时，第二人虽落后于第一人，也要等待。补到一成后两人并列。
example :
    let a : ExactRat := ⟨20, 100, by decide⟩
    let b : ExactRat := ⟨20, 200, by decide⟩
    let c : ExactRat := ⟨0, 50, by decide⟩
    let d : ExactRat := ⟨5, 50, by decide⟩
    ¬ catchUp.expected [a,b,c] a ∧ ¬ catchUp.expected [a,b,c] b ∧
    catchUp.expected [a,b,c] c ∧ ¬ equalGate.expected [a,b,c] c ∧
    catchUp.expected [a,b,d] b ∧ catchUp.expected [a,b,d] d ∧
    equalGate.expected [b,d] b := by
  simp [catchUp, equalGate, ExactRat.le, ExactRat.eqv]

example : ¬ catchUp.expected [] ExactRat.zero ∧
    ¬ catchUp.expected [ExactRat.one] ExactRat.one ∧
    ¬ equalGate.expected [ExactRat.one] ExactRat.one := by
  simp [catchUp, equalGate, ExactRat.one]

theorem lapse_exact (order : FactStatus) : lapse.expected order = order := rfl

theorem equal_member_iff (rank : List ExactRat) (x : ExactRat) :
    equalGate.expected rank x ↔ x.num < x.den ∧ x ∈ rank ∧
      ∀ y ∈ rank, x.num * y.den = y.num * x.den := Iff.rfl

theorem catch_up_member_iff (rank : List ExactRat) (x : ExactRat) :
    catchUp.expected rank x ↔ x.num < x.den ∧ x ∈ rank ∧
      ∀ y ∈ rank, x.num * y.den ≤ y.num * x.den := Iff.rfl

theorem reading_correspondence (rank : List ExactRat) (x : ExactRat) :
    (equalReading.applies (rank,x) ↔ x ∈ rank) ∧
    (equalReading.holds (rank,x) ↔ equalGate.expected rank x) ∧
    (catchUpReading.applies (rank,x) ↔ x ∈ rank) ∧
    (catchUpReading.holds (rank,x) ↔ catchUp.expected rank x) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem order_invariant (xs ys : List ExactRat) (x : ExactRat) (perm : xs.Perm ys) :
    (equalGate.expected xs x ↔ equalGate.expected ys x) ∧
    (catchUp.expected xs x ↔ catchUp.expected ys x) := by
  simp only [equal_member_iff, catch_up_member_iff, perm.mem_iff, iff_self, and_self]

example :
    let a : ExactRat := ⟨1, 3, by decide⟩
    let b : ExactRat := ⟨2, 6, by decide⟩
    equalGate.expected [a,b] b ∧ equalGate.expected [b,a] b ∧
    catchUp.expected [a,b] b ∧ catchUp.expected [b,a] b := by
  simp [equal_member_iff, catch_up_member_iff]

end CnLaw.Semantics.Bankruptcy.PlanDistribution

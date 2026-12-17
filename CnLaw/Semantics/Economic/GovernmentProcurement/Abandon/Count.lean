-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import Std

/-!
Head counts behind every "不足三家" test in a tender (GPL 36(1), MOF87 31, 41,
43, 44, 63(4)). One list entry per supplier: the caller removes duplicate
submissions before counting. Qualification and conformity are established
facts from the review record, not inferred here.
-/
namespace RuleGauge.Abandon

/-- One tender received before the deadline (MOF87 41). `qualified` is the
    post-opening qualification result (MOF87 44); `conforming` is the
    conformity result and every MOF87 63 ground other than item 4, which is
    computed from `price` against the ceiling. -/
@[legal_model] structure Tenderer where
  id : Nat
  brand : Nat
  qualified : Bool
  conforming : Bool
  price : Nat
  deriving Repr, DecidableEq

/-- MOF87 63(4): a price above the budget or the maximum price voids the bid. -/
@[legal_model] def ceiling (budget : Nat) (cap : Option Nat) : Nat :=
  match cap with
  | none => budget
  | some c => min budget c

theorem ceiling_le_budget (b : Nat) (c : Option Nat) : ceiling b c ≤ b := by
  cases c <;> simp [ceiling]; omega

/-- A bid that survives qualification (MOF87 44), conformity and the
    price ceiling (MOF87 63). -/
@[legal_model] def Tenderer.valid (top : Nat) (x : Tenderer) : Bool :=
  x.qualified && x.conforming && decide (x.price ≤ top)

/-- MOF87 44: bidders passing the qualification review after opening.
    GPL 36(1) calls them "符合专业条件的供应商". -/
@[legal_model] def qualifiedPool (xs : List Tenderer) : List Tenderer := xs.filter Tenderer.qualified

/-- GPL 36(1) "对招标文件作实质响应的供应商"; MOF87 43 "通过符合性审查". -/
@[legal_model] def validPool (top : Nat) (xs : List Tenderer) : List Tenderer := xs.filter (Tenderer.valid top)

/-- Exclusive upper bound for brand codes in the received tenders. -/
@[legal_model] def brandBound (xs : List Tenderer) : Nat := xs.foldr (fun x m => max (x.brand + 1) m) 0

@[legal_model] def present (pool : List Tenderer) (b : Nat) : Bool := pool.any (fun x => x.brand == b)

/-- Number of codes in `U` used by at least one member of `pool`. -/
@[legal_model] def brandGroups (U : List Nat) (pool : List Tenderer) : Nat := (U.filter (present pool)).length

/-- MOF87 31: in a goods tender where the brand rule applies (single
    product, or the core product of a multi-product lot), same-brand bidders
    that passed both reviews count as one under comprehensive scoring; under
    lowest price only one of them takes part and the others are invalid.
    Either way the count after conformity is by brand. `merge` says the brand
    rule applies; it never applies to the two earlier counts. -/
@[legal_model] def effectiveCount (merge : Bool) (top : Nat) (xs : List Tenderer) : Nat :=
  if merge then brandGroups (List.range (brandBound xs)) (validPool top xs)
  else (validPool top xs).length

@[legal_auxiliary "列表、计数或整数比较的推导，命题本身不作个案判断。"]
theorem filter_length_mono {α : Type} (l : List α) {p q : α → Bool}
    (h : ∀ a, p a = true → q a = true) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> try omega
    have := h a hp
    simp [hq] at this

@[legal_auxiliary "列表、计数或整数比较的推导，命题本身不作个案判断。"]
theorem filter_or_length {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun a => p a || q a)).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> omega

@[legal_auxiliary "列表、计数或整数比较的推导，命题本身不作个案判断。"]
theorem nodup_hits_once (U : List Nat) (h : U.Nodup) (c : Nat) :
    (U.filter (fun b => c == b)).length ≤ 1 := by
  induction U with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    by_cases e : c = a
    · subst e
      have none : t.filter (fun b => c == b) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        simp only [beq_iff_eq]
        intro eq
        exact h.1 (eq ▸ hb)
      simp [none]
    · have := ih h.2
      simp [e]
      omega

/-- Pigeonhole: distinct brands never exceed head count. -/
theorem groups_le_length (U : List Nat) (hU : U.Nodup) (pool : List Tenderer) :
    brandGroups U pool ≤ pool.length := by
  induction pool with
  | nil => simp [brandGroups, present]
  | cons y ys ih =>
    have split : U.filter (present (y :: ys)) =
        U.filter (fun b => (y.brand == b) || present ys b) := by
      apply List.filter_congr
      intro b _
      simp [present, List.any_cons]
    have a := filter_or_length U (fun b => y.brand == b) (present ys)
    have b := nodup_hits_once U hU y.brand
    simp only [brandGroups] at ih ⊢
    rw [split]
    simp only [List.length_cons]
    omega

/-- Fewer surviving bidders never yields more brands. -/
theorem groups_mono (U : List Nat) {small big : List Tenderer}
    (sub : ∀ x ∈ small, x ∈ big) : brandGroups U small ≤ brandGroups U big := by
  apply filter_length_mono
  intro b hb
  simp only [present, List.any_eq_true] at hb ⊢
  obtain ⟨x, hx, e⟩ := hb
  exact ⟨x, sub x hx, e⟩

theorem brand_lt_bound (xs : List Tenderer) (x : Tenderer) (h : x ∈ xs) :
    x.brand < brandBound xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [brandBound, List.foldr_cons] at *
    rcases List.mem_cons.mp h with e | e
    · subst e; omega
    · have := ih e; omega

/-- The brand count is exact: it counts precisely the brands of surviving bids. -/
theorem mem_groups (xs pool : List Tenderer) (sub : ∀ x ∈ pool, x ∈ xs) (b : Nat) :
    b ∈ (List.range (brandBound xs)).filter (present pool) ↔ ∃ x ∈ pool, x.brand = b := by
  simp only [List.mem_filter, List.mem_range, present, List.any_eq_true, beq_iff_eq]
  constructor
  · exact fun h => h.2
  · rintro ⟨x, hx, e⟩
    exact ⟨e ▸ brand_lt_bound xs x (sub x hx), x, hx, e⟩

theorem valid_le_qualified (top : Nat) (xs : List Tenderer) :
    (validPool top xs).length ≤ (qualifiedPool xs).length := by
  apply filter_length_mono
  intro x h
  simp only [Tenderer.valid, Bool.and_eq_true] at h
  exact h.1.1

/-- The three counts of MOF87 43 only fall: received ≥ qualified ≥
    conforming ≥ brand-merged conforming. -/
theorem count_chain (merge : Bool) (top : Nat) (xs : List Tenderer) :
    effectiveCount merge top xs ≤ (validPool top xs).length ∧
    (validPool top xs).length ≤ (qualifiedPool xs).length ∧
    (qualifiedPool xs).length ≤ xs.length := by
  refine ⟨?_, valid_le_qualified top xs, List.length_filter_le _ _⟩
  cases merge
  · simp [effectiveCount]
  · simp only [effectiveCount, ite_true]
    exact groups_le_length _ List.nodup_range _

/-- A shortage at an earlier count is never cured at a later one. -/
theorem shortage_propagates (merge : Bool) (top : Nat) (xs : List Tenderer) :
    (xs.length < 3 → (qualifiedPool xs).length < 3) ∧
    ((qualifiedPool xs).length < 3 → effectiveCount merge top xs < 3) := by
  have := count_chain merge top xs
  omega

/-- Withdrawals or later disqualifications (a sub-list of survivors) never
    raise the merged count. -/
theorem merged_mono (U : List Nat) (top : Nat) {small big : List Tenderer}
    (sub : ∀ x ∈ small, x ∈ big) :
    brandGroups U (validPool top small) ≤ brandGroups U (validPool top big) := by
  apply groups_mono
  intro x hx
  simp only [validPool, List.mem_filter] at hx ⊢
  exact ⟨sub x hx.1, hx.2⟩

/-- Under MOF87 63(4) bids above the ceiling drop out, so when every bid is
    above it nothing survives. -/
theorem all_over_empty (top : Nat) (xs : List Tenderer)
    (h : ∀ x ∈ xs, top < x.price) (merge : Bool) : effectiveCount merge top xs = 0 := by
  have empty : validPool top xs = [] := by
    rw [validPool, List.filter_eq_nil_iff]
    intro x hx
    have := h x hx
    simp [Tenderer.valid]
    intro _ _
    omega
  cases merge <;> simp [effectiveCount, empty, brandGroups, present]

end RuleGauge.Abandon

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Abandon.Count

@[legal_model] def ruleMOF87031 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 31, "条文"⟩,
      "采用最低评标价法的采购项目，提供相同品牌产品的不同投标人参加同一合同项下投标的，以其中通过资格审查、符合性审查且报价最低的参加评标；报价相同的，由采购人或者采购人委托评标委员会按照招标文件规定的方式确定一个参加评标的投标人，招标文件未规定的采取随机抽取方式确定，其他投标无效。使用综合评分法的采购项目，提供相同品牌产品且通过资格审查、符合性审查的不同投标人参加同一合同项下投标的，按一家投标人计算，评审后得分最高的同品牌投标人获得中标人推荐资格；评审得分相同的，由采购人或者采购人委托评标委员会按照招标文件规定的方式确定一个投标人获得中标人推荐资格，招标文件未规定的采取随机抽取方式确定，其他同品牌投标人不作为中标候选人。非单一产品采购项目，采购人应当根据采购项目技术构成、产品价格比重等合理确定核心产品，并在招标文件中载明。多家投标人提供的核心产品品牌相同的，按前两款规定处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "最低评标价法同品牌取最低价参评；综合评分法同品牌按评审得分选一人获推荐资格，并列待外部决定，未获资格者仍计入基准价"
    scopeNote := "仅剩判断：核心产品是否按技术构成、价格比重\"合理确定\"，品牌是否相同（事实认定）；招标文件规定的确定方式及随机抽取结果外置；按一家投标人计算能否延伸到财库〔2026〕2号低价审查的均值和次低价原文未明，待律师判断"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 63, "条文"⟩,
      "投标人存在下列情况之一的，投标无效:（一）未按照招标文件的规定提交投标保证金的；（二）投标文件未按招标文件要求签署、盖章的；（三）不具备招标文件中规定的资格要求的；（四）报价超过招标文件中规定的预算金额或者最高限价的；（五）投标文件含有采购人不能接受的附加条件的;（六）法律、法规和招标文件规定的其他无效情形。"⟩, .relatedProvision, "六类无效条件及上限严格超出"⟩] }
  (
    @RuleGauge.Abandon.ceiling,
    @RuleGauge.Abandon.Tenderer.valid,
    @RuleGauge.Abandon.brandBound,
    @RuleGauge.Abandon.present,
    @RuleGauge.Abandon.brandGroups)

@[legal_model] def ruleMOF87043 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 43, "条文"⟩,
      "公开招标数额标准以上的采购项目，投标截止后投标人不足3家或者通过资格审查或符合性审查的投标人不足3家的，除采购任务取消情形外，按照以下方式处理：（一）招标文件存在不合理条款或者招标程序不符合规定的，采购人、采购代理机构改正后依法重新招标；（二）招标文件没有不合理条款、招标程序符合规定，需要采用其他采购方式采购的，采购人应当依法报财政部门批准。"⟩
    methods := [.literal, .systematic]
    conclusion := "公开招标数额标准以上的采购项目（不论公开招标还是邀请招标）截止、资格审查、符合性审查三种不足3家；任务取消除外；文件或程序有错改正后重招，否则报财政部门批准转方式；改正义务看停止检查点上所有成立的事由，不只看排第一的主事由"
    scopeNote := "是否达公开招标数额标准、条款是否不合理、程序是否合规为外部认定；综合评分法下同品牌按一家计是否适用本条计数待官方解释" }
  (
    @RuleGauge.Abandon.qualifiedPool,
    @RuleGauge.Abandon.validPool,
    @RuleGauge.Abandon.effectiveCount)

end RuleGauge.Sources.Abandon.Count

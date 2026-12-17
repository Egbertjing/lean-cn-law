-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import Std

/-!
The input is a single admitted pool after factual and legal screening. Prices
are in one integer unit. Quality and W use the same score unit. A rate of d
means d percent. The common factor 100 cancels in every price ratio.
This module covers one price preference only. See the procurement mapping for the policy scope.
-/
namespace RuleGauge

@[legal_model] structure Bid where
  id : Nat
  brand : Nat
  price : Nat
  quality : Nat
  sme : Bool
  deriving DecidableEq, Repr, Inhabited

@[legal_model] def adjusted (d : Nat) (x : Bid) : Nat :=
  x.price * (if x.sme then 100 - d else 100)

@[legal_model] def ValidPrices (xs : List Bid) : Prop := ∀ x ∈ xs, 0 < x.price

theorem adjusted_pos {d : Nat} (hd : d < 100) {x : Bid} (hp : 0 < x.price) :
    0 < adjusted d x := by
  apply Nat.mul_pos hp
  split <;> omega

/-- Exact minimum on a nonempty pool, avoiding a sentinel in comparisons. -/
@[legal_model] def best (d : Nat) (x : Bid) : List Bid → Nat
  | [] => adjusted d x
  | y :: ys => min (adjusted d x) (best d y ys)

@[legal_model] def base (d : Nat) : List Bid → Nat
  | [] => 0
  | x :: xs => best d x xs

theorem best_spec (d : Nat) (x : Bid) (xs : List Bid) :
    (∃ y ∈ x :: xs, adjusted d y = best d x xs) ∧
    (∀ y ∈ x :: xs, best d x xs ≤ adjusted d y) := by
  induction xs generalizing x with
  | nil => simp [best]
  | cons y ys ih =>
    obtain ⟨⟨z,hz,he⟩,lower⟩ := ih y
    simp only [best]
    constructor
    · by_cases h : adjusted d x ≤ best d y ys
      · exact ⟨x, List.mem_cons_self, by omega⟩
      · exact ⟨z, List.mem_cons_of_mem x hz, by omega⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · omega
      · have t₁ := lower t h
        omega

theorem base_attained (d : Nat) {xs : List Bid} (hne : xs ≠ []) :
    ∃ x ∈ xs, adjusted d x = base d xs := by
  cases xs with
  | nil => contradiction
  | cons x xs => exact (best_spec d x xs).1

theorem base_le (d : Nat) {xs : List Bid} {x : Bid} (hx : x ∈ xs) :
    base d xs ≤ adjusted d x := by
  cases xs with
  | nil => contradiction
  | cons y ys => exact (best_spec d y ys).2 x hx

theorem base_pos {d : Nat} {xs : List Bid} (hd : d < 100)
    (hne : xs ≠ []) (hp : ValidPrices xs) : 0 < base d xs := by
  obtain ⟨x,hx,e⟩ := base_attained d hne
  rw [← e]
  exact adjusted_pos hd (hp x hx)

theorem base_perm (d : Nat) {xs ys : List Bid} (h : xs.Perm ys) :
    base d xs = base d ys := by
  by_cases hx : xs = []
  · subst xs
    have hy : ys = [] := List.eq_nil_of_length_eq_zero h.length_eq.symm
    simp [hy]
  have hy : ys ≠ [] := by
    intro hnil
    subst ys
    exact hx (List.eq_nil_of_length_eq_zero h.length_eq)
  obtain ⟨a,ha,e⟩ := base_attained d hx
  obtain ⟨b,hb,f⟩ := base_attained d hy
  have u := base_le d (h.mem_iff.mpr hb)
  have v := base_le d (h.mem_iff.mp ha)
  omega

theorem base_insert (d : Nat) {xs : List Bid} (hne : xs ≠ []) (x : Bid) :
    base d (x :: xs) = min (adjusted d x) (base d xs) := by
  cases xs with
  | nil => contradiction
  | cons y ys => rfl

/-- Score = numerator / adjusted. The domain wrapper rejects zero denominators. -/
@[legal_model] def numerator (w d b : Nat) (x : Bid) : Nat :=
  x.quality * adjusted d x + w * b

@[legal_model] def NoWorse (w d b : Nat) (x y : Bid) : Prop :=
  numerator w d b y * adjusted d x ≤ numerator w d b x * adjusted d y

instance (w d b : Nat) (x y : Bid) : Decidable (NoWorse w d b x y) :=
  inferInstanceAs (Decidable (_ ≤ _ : Prop))

theorem price_part_capped (w d : Nat) {xs : List Bid} {x : Bid} (hx : x ∈ xs) :
    w * base d xs ≤ w * adjusted d x :=
  Nat.mul_le_mul_left _ (base_le d hx)

theorem total_capped {w cap d : Nat} {xs : List Bid} {x : Bid} (hx : x ∈ xs)
    (hq : x.quality + w ≤ cap) :
    numerator w d (base d xs) x ≤ cap * adjusted d x := by
  calc
    _ ≤ x.quality * adjusted d x + w * adjusted d x :=
      Nat.add_le_add_left (price_part_capped w d hx) _
    _ = (x.quality + w) * adjusted d x := (Nat.add_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hq

theorem price_full_iff {w d b : Nat} (hw : 0 < w) (x : Bid) :
    w * b = w * adjusted d x ↔ b = adjusted d x := by
  constructor
  · intro h
    exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h) hw)
      (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h.symm) hw)
  · exact congrArg _

/-- A price-quality trade-off has a single threshold in the benchmark b. -/
theorem threshold_iff (w d b : Nat) (x y : Bid)
    (hp : adjusted d x ≤ adjusted d y) (hq : x.quality ≤ y.quality) :
    NoWorse w d b x y ↔
      (y.quality - x.quality) * adjusted d x * adjusted d y ≤
      w * b * (adjusted d y - adjusted d x) := by
  have l : numerator w d b y * adjusted d x =
      (x.quality * adjusted d x * adjusted d y + w * b * adjusted d x) +
      (y.quality - x.quality) * adjusted d x * adjusted d y := by
    unfold numerator
    rw [Nat.add_mul, Nat.mul_right_comm y.quality]
    rw [← Nat.add_sub_of_le hq]
    simp only [Nat.add_mul]
    have t := Nat.add_sub_of_le hq
    rw [t]
    omega
  have r : numerator w d b x * adjusted d y =
      (x.quality * adjusted d x * adjusted d y + w * b * adjusted d x) +
      w * b * (adjusted d y - adjusted d x) := by
    unfold numerator
    rw [Nat.add_mul, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hp]
  unfold NoWorse
  rw [l, r]
  omega

end RuleGauge

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Scoring

@[legal_model] def ruleMOF87055 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 55, "条文"⟩,
      "综合评分法，是指投标文件满足招标文件全部实质性要求，且按照评审因素的量化指标评审得分最高的投标人为中标候选人的评标方法。评审因素的设定应当与投标人所提供货物服务的质量相关，包括投标报价、技术或者服务水平、履约能力、售后服务等。资格条件不得作为评审因素。评审因素应当在招标文件中规定。评审因素应当细化和量化，且与相应的商务条件和采购需求对应。商务条件和采购需求指标有区间规定的，评审因素应当量化到相应区间，并设置各区间对应的不同分值。评标时，评标委员会各成员应当独立对每个投标人的投标文件进行评价，并汇总每个投标人的得分。货物项目的价格分值占总分值的比重不得低于30%；服务项目的价格分值占总分值的比重不得低于10%。执行国家统一定价标准和采用固定价格采购的项目，其价格不列为评审因素。价格分应当采用低价优先法计算，即满足招标文件要求且投标价格最低的投标报价为评标基准价，其价格分为满分。其他投标人的价格分统一按照下列公式计算：投标报价得分=(评标基准价／投标报价)×100评标总得分＝F1×A1＋F2×A2＋……＋Fn×AnF1、F2……Fn分别为各项评审因素的得分；A1、A2、……An分别为各项评审因素所占的权重(A1＋A2＋……＋An＝1)。评标过程中，不得去掉报价中的最高报价和最低报价。因落实政府采购政策进行价格调整的，以调整后的价格计算评标基准价和投标报价。"⟩
    methods := [.literal, .systematic]
    conclusion := "价格分=基准价/报价×价格权重，基准价取审查后有效投标中调整后最低价，用政策调整后价格；货物权重不低于30服务不低于10；固定价不计价格分"
    scopeNote := "仅剩判断：评审因素是否\"与质量相关\"、是否\"细化和量化\"、是否与商务条件和采购需求\"对应\"；专家独立评分外置；固定价另轨" }
  (
    @RuleGauge.adjusted,
    @RuleGauge.ValidPrices,
    @RuleGauge.best,
    @RuleGauge.base,
    @RuleGauge.numerator,
    @RuleGauge.NoWorse)

end RuleGauge.Sources.Scoring

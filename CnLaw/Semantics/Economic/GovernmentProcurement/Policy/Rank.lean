-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Policy.Stack

/-!
Raising one bidder's own policy deduction, everything else fixed, cannot
lower that bidder's place. Two evaluation methods of 财政部令第87号:
* 第54条 lowest evaluated price: rank by evaluation price;
* 第55条 comprehensive scoring: price score = w × base / evaluation price,
  base = lowest evaluation price in the pool.
Scores are compared by cross products, as in `Scoring`. The common-rate case
(every SME bidder's rate rises together) is `RuleGauge.lead_preserved`.
-/
namespace RuleGauge.Policy

/-- One evaluated offer. `quality` is the non-price score in the same unit as w. -/
@[legal_model] structure Entry where
  id : Nat
  quality : Nat
  price : Nat
  profile : Profile
  deriving DecidableEq, Repr

@[legal_model] def Entry.ev (e : Entry) : Nat := evalScaled e.price e.profile

/-- Lowest evaluation price over `es`, starting from `b`. For the pool
    `x :: others` the 第55条 base is `minEv x.ev others`. -/
@[legal_model] def minEv (b : Nat) : List Entry → Nat
  | [] => b
  | e :: es => min e.ev (minEv b es)

theorem minEv_le (b : Nat) (es : List Entry) : minEv b es ≤ b := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih => simp only [minEv]; omega

theorem minEv_min (b c : Nat) (es : List Entry) :
    minEv (min b c) es = min b (minEv c es) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [minEv, ih]; omega

/-- Score numerator over denominator `e.ev`. -/
@[legal_model] def num (w base : Nat) (e : Entry) : Nat := e.quality * e.ev + w * base

/-- `y` strictly ahead of `x` (score y > score x). -/
@[legal_model] def ahead (w base : Nat) (y x : Entry) : Bool :=
  decide (num w base x * y.ev < num w base y * x.ev)

/-- Place of `x`: one plus the rivals strictly ahead (87号令第55条 ranking). -/
@[legal_model] def place (w : Nat) (x : Entry) (others : List Entry) : Nat :=
  1 + others.countP (fun y => ahead w (minEv x.ev others) y x)

@[legal_auxiliary "列表、计数或整数比较的推导，命题本身不作个案判断。"]
theorem countP_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = true → q a = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    have r := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    have ha := h a List.mem_cons_self
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

/-- The bidder's own base-to-price ratio cannot fall when its price falls. -/
theorem ratio_up (x x' : Entry) (others : List Entry) (h : x'.ev ≤ x.ev) :
    minEv x.ev others * x'.ev ≤ minEv x'.ev others * x.ev := by
  have e : minEv x'.ev others = min x'.ev (minEv x.ev others) := by
    rw [← minEv_min, Nat.min_eq_left h]
  have b := minEv_le x.ev others
  rw [e]
  by_cases c : x'.ev ≤ minEv x.ev others
  · rw [Nat.min_eq_left c, Nat.mul_comm x'.ev]
    exact Nat.mul_le_mul_right _ b
  · rw [Nat.min_eq_right (by omega)]
    exact Nat.mul_le_mul_left _ h

/-- Main step: if `x` was no worse than `y`, the improved `x'` is no worse
    than `y` either. -/
theorem lead_kept (w : Nat) (x x' y : Entry) (others : List Entry)
    (hq : x'.quality = x.quality) (h : x'.ev ≤ x.ev) (hx : 0 < x.ev)
    (before : ahead w (minEv x.ev others) y x = false) :
    ahead w (minEv x'.ev others) y x' = false := by
  simp only [ahead, decide_eq_false_iff_not, Nat.not_lt] at before ⊢
  have r := ratio_up x x' others h
  have base : minEv x'.ev others ≤ minEv x.ev others := by
    rw [show minEv x'.ev others = min x'.ev (minEv x.ev others) by
      rw [← minEv_min, Nat.min_eq_left h]]
    exact Nat.min_le_right _ _
  -- own score rises: num x(B) * x'.ev ≤ num x'(B') * x.ev
  have own : num w (minEv x.ev others) x * x'.ev ≤ num w (minEv x'.ev others) x' * x.ev := by
    unfold num
    rw [hq, Nat.add_mul, Nat.add_mul, Nat.mul_right_comm x.quality x.ev x'.ev,
      Nat.mul_assoc w, Nat.mul_assoc w]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left w r) _
  -- rival's score falls with the base
  have rival : num w (minEv x'.ev others) y ≤ num w (minEv x.ev others) y := by
    unfold num
    exact Nat.add_le_add_left (Nat.mul_le_mul_left w base) _
  apply Nat.le_of_mul_le_mul_right _ hx
  calc num w (minEv x'.ev others) y * x'.ev * x.ev
      ≤ num w (minEv x.ev others) y * x'.ev * x.ev :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ rival)
    _ = num w (minEv x.ev others) y * x.ev * x'.ev := Nat.mul_right_comm ..
    _ ≤ num w (minEv x.ev others) x * y.ev * x'.ev := Nat.mul_le_mul_right _ before
    _ = num w (minEv x.ev others) x * x'.ev * y.ev := Nat.mul_right_comm ..
    _ ≤ num w (minEv x'.ev others) x' * x.ev * y.ev := Nat.mul_le_mul_right _ own
    _ = num w (minEv x'.ev others) x' * y.ev * x.ev := Nat.mul_right_comm ..

/-- Comprehensive scoring (87号令第55条): a larger own deduction (measured on
    the bidder's own quote and domestic base), same quote and same non-price
    score, never lowers the bidder's place. -/
theorem place_monotone (w : Nat) (x : Entry) (p : Profile) (others : List Entry)
    (more : x.profile.cut x.price ≤ p.cut x.price)
    (hx : x.profile.cut x.price < x.price * 10000) :
    place w { x with profile := p } others ≤ place w x others := by
  unfold place
  have h : ({ x with profile := p } : Entry).ev ≤ x.ev := eval_antitone x.price more
  have pos : 0 < x.ev := by unfold Entry.ev evalScaled; omega
  apply Nat.add_le_add_left
  apply countP_imp
  intro y _ hy
  cases e : ahead w (minEv x.ev others) y x
  · have := lead_kept w x { x with profile := p } y others rfl h pos e
    rw [this] at hy
    exact absurd hy (by decide)
  · rfl

/-- Lowest evaluated price (87号令第54条): rivals with a strictly lower
    evaluation price can only become fewer. -/
theorem lowest_price_monotone (x : Entry) (p : Profile) (others : List Entry)
    (more : x.profile.cut x.price ≤ p.cut x.price) :
    others.countP (fun y => decide (y.ev < ({ x with profile := p } : Entry).ev)) ≤
      others.countP (fun y => decide (y.ev < x.ev)) := by
  have h : ({ x with profile := p } : Entry).ev ≤ x.ev := eval_antitone x.price more
  apply countP_imp
  intro y _ hy
  simp only [decide_eq_true_eq] at hy ⊢
  omega

end RuleGauge.Policy

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Policy.Rank

@[legal_model] def ruleMOF87055 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 55, "条文"⟩,
      "综合评分法，是指投标文件满足招标文件全部实质性要求，且按照评审因素的量化指标评审得分最高的投标人为中标候选人的评标方法。评审因素的设定应当与投标人所提供货物服务的质量相关，包括投标报价、技术或者服务水平、履约能力、售后服务等。资格条件不得作为评审因素。评审因素应当在招标文件中规定。评审因素应当细化和量化，且与相应的商务条件和采购需求对应。商务条件和采购需求指标有区间规定的，评审因素应当量化到相应区间，并设置各区间对应的不同分值。评标时，评标委员会各成员应当独立对每个投标人的投标文件进行评价，并汇总每个投标人的得分。货物项目的价格分值占总分值的比重不得低于30%；服务项目的价格分值占总分值的比重不得低于10%。执行国家统一定价标准和采用固定价格采购的项目，其价格不列为评审因素。价格分应当采用低价优先法计算，即满足招标文件要求且投标价格最低的投标报价为评标基准价，其价格分为满分。其他投标人的价格分统一按照下列公式计算：投标报价得分=(评标基准价／投标报价)×100评标总得分＝F1×A1＋F2×A2＋……＋Fn×AnF1、F2……Fn分别为各项评审因素的得分；A1、A2、……An分别为各项评审因素所占的权重(A1＋A2＋……＋An＝1)。评标过程中，不得去掉报价中的最高报价和最低报价。因落实政府采购政策进行价格调整的，以调整后的价格计算评标基准价和投标报价。"⟩
    methods := [.literal, .systematic]
    conclusion := "价格分=基准价/报价×价格权重，基准价取审查后有效投标中调整后最低价，用政策调整后价格；货物权重不低于30服务不低于10；固定价不计价格分"
    scopeNote := "仅剩判断：评审因素是否\"与质量相关\"、是否\"细化和量化\"、是否与商务条件和采购需求\"对应\"；专家独立评分外置；固定价另轨"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 57, "条文"⟩,
      "采用综合评分法的，评标结果按评审后得分由高到低顺序排列。得分相同的，按投标报价由低到高顺序排列。得分且投标报价相同的并列。投标文件满足招标文件全部实质性要求，且按照评审因素的量化指标评审得分最高的投标人为排名第一的中标候选人。"⟩, .relatedProvision, "先比总分、再比报价、都相同则并列；原报价和评审价两列都给出"⟩] }
  (
    @RuleGauge.Policy.Entry.ev,
    @RuleGauge.Policy.minEv,
    @RuleGauge.Policy.num,
    @RuleGauge.Policy.ahead,
    @RuleGauge.Policy.place)

end RuleGauge.Sources.Policy.Rank

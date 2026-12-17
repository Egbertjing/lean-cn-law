-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Preference

/-!
Article 55 produces scores. Article 31 acts inside each brand for a
single-product goods tender. Article 57 does not resolve an Art. 31 tie.
Price is one positive monetary unit throughout. The input supplies the
(non-price) quality subtotal already weighted in integer units per point.
-/
namespace RuleGauge

@[legal_model] def sameGroup (goods : Bool) (x y : Bid) : Bool :=
  if goods then x.brand == y.brand else x.id == y.id

@[legal_model] def leadAt (w d b : Nat) (goods : Bool) (xs : List Bid) (x : Bid) : Bool :=
  xs.all fun y => !(sameGroup goods x y) || decide (NoWorse w d b x y)

@[legal_model] def qualified (w d : Nat) (goods : Bool) (xs : List Bid) (x : Bid) : Bool :=
  leadAt w d (base d xs) goods xs x

@[legal_model] def top (w d : Nat) (xs : List Bid) (x : Bid) : Bool :=
  xs.all fun y => decide (NoWorse w d (base d xs) x y)

theorem leadAt_iff (w d b : Nat) (goods : Bool) (xs : List Bid) (x : Bid) :
    leadAt w d b goods xs x = true ↔
    ∀ y ∈ xs, sameGroup goods x y = true → NoWorse w d b x y := by
  simp only [leadAt, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · intro h y hy e
    exact (h y hy).resolve_left (by simp [e])
  · intro h y hy
    cases e : sameGroup goods x y with
    | false => exact .inl rfl
    | true => exact .inr (h y hy e)

theorem brand_iff (w d : Nat) (xs : List Bid) (x : Bid) :
    qualified w d true xs x = true ↔
      ∀ y ∈ xs, x.brand = y.brand → NoWorse w d (base d xs) x y := by
  simp [qualified,leadAt_iff,sameGroup]

theorem top_iff (w d : Nat) (xs : List Bid) (x : Bid) :
    top w d xs x = true ↔ ∀ y ∈ xs, NoWorse w d (base d xs) x y := by
  simp [top]

theorem top_qualifies (w d : Nat) (goods : Bool) (xs : List Bid) (x : Bid)
    (h : top w d xs x = true) : qualified w d goods xs x = true := by
  apply (leadAt_iff ..).mpr
  intro y hy _
  exact (top_iff ..).mp h y hy

theorem qualification_perm (w d : Nat) (goods : Bool) (x : Bid)
    {xs ys : List Bid} (perm : xs.Perm ys) :
    qualified w d goods xs x = qualified w d goods ys x := by
  apply Bool.eq_iff_iff.mpr
  simp only [qualified, leadAt_iff, base_perm d perm, perm.mem_iff]

/-- With a fixed benchmark, an outside brand cannot alter local scores. -/
theorem foreign_fixed (w d b : Nat) (xs : List Bid) (x z : Bid)
    (other : x.brand ≠ z.brand) :
    leadAt w d b true (z::xs) x = leadAt w d b true xs x := by
  simp [leadAt, sameGroup, other]

/-- Recomputing the statutory benchmark preserves this guarantee if the
new bidder does not lower it. Cases.lean refutes unconditional invariance. -/
theorem foreign_safe (w d : Nat) (xs : List Bid) (x z : Bid)
    (hne : xs ≠ []) (other : x.brand ≠ z.brand) (h : base d xs ≤ adjusted d z) :
    qualified w d true (z::xs) x = qualified w d true xs x := by
  unfold qualified
  rw [base_insert d hne, show min (adjusted d z) (base d xs) = base d xs by omega]
  exact foreign_fixed w d _ xs x z other

@[legal_model] structure Config where
  goods : Bool
  weight : Nat
  discount : Nat
  unit : Nat := 1
  deriving Repr

@[legal_model] def Config.w (c : Config) := c.weight * c.unit

@[legal_model] def floorWeight (c : Config) : Nat := if c.goods then 30 else 10

@[legal_model] def groupCount (c : Config) (xs : List Bid) :=
  if c.goods then (xs.map Bid.brand).eraseDups.length else xs.length

/-- These checks concern the numeric domain and pool only. Legal admission,
eligibility, choice of procedure and abnormal-low-price review are external. -/
@[legal_model] def check (c : Config) (xs : List Bid) : Except String Unit :=
  if c.unit == 0 then .error "unit must be positive" else
  if c.weight > 100 || c.weight < floorWeight c then
    .error "weight outside scope" else
  if c.discount < 10 || c.discount > 20 then .error "discount outside 10..20" else
  if (xs.map Bid.id).eraseDups.length != xs.length then .error "duplicate bidder" else
  if xs.any (fun x => x.id == 0 || x.price == 0 || (c.goods && x.brand == 0)) then
    .error "id, price and goods brand must be positive" else
  if xs.any (fun x => x.quality > (100-c.weight)*c.unit) then
    .error "quality exceeds non-price budget" else
  if groupCount c xs < 3 then
    .error "fewer than three admitted groups in this model" else
  .ok ()

@[legal_model] structure Row where
  id : Nat
  adjusted : Nat
  num : Nat
  den : Nat
  brandTop : Bool
  globalTop : Bool
  deriving Repr, BEq, DecidableEq

@[legal_model] def row (c : Config) (xs : List Bid) (x : Bid) : Row :=
  let d := c.discount
  ⟨x.id, adjusted d x, numerator c.w d (base d xs) x, c.unit * adjusted d x,
    qualified c.w d c.goods xs x, top c.w d xs x⟩

theorem row_exact (c : Config) (xs : List Bid) (x : Bid) :
    (row c xs x).num = x.quality * adjusted c.discount x + c.w * base c.discount xs ∧
    (row c xs x).den = c.unit * adjusted c.discount x ∧
    ((row c xs x).brandTop = true ↔ ∀ y ∈ xs, sameGroup c.goods x y = true →
        NoWorse c.w c.discount (base c.discount xs) x y) ∧
    ((row c xs x).globalTop = true ↔ ∀ y ∈ xs, NoWorse c.w c.discount (base c.discount xs) x y) :=
  ⟨rfl,rfl,leadAt_iff ..,top_iff ..⟩

/-- Exact fraction comparison for published row fields, even if a scale
other than one is used for non-price points. -/
theorem compare_rows (c : Config) (hu : 0 < c.unit) (xs : List Bid) (x y : Bid) :
    (row c xs y).num * (row c xs x).den ≤ (row c xs x).num * (row c xs y).den ↔
      NoWorse c.w c.discount (base c.discount xs) x y := by
  simp only [row, NoWorse]
  rw [Nat.mul_left_comm _ c.unit, Nat.mul_left_comm (numerator _ _ _ x) c.unit]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h hu, Nat.mul_le_mul_left _⟩

/-- Produce two sensitivity columns for price ties. Neither settles a brand tie. -/
@[legal_model] structure Rank where
  id : Nat
  byOriginal : Nat
  byAdjusted : Nat
  deriving Repr, BEq, DecidableEq

@[legal_model] def precedes (w d b : Nat) (p : Bid → Nat) (x y : Bid) : Bool :=
  !(decide (NoWorse w d b y x)) ||
    (decide (NoWorse w d b x y) && decide (p x < p y))

theorem precedes_iff (w d b : Nat) (p : Bid → Nat) (x y : Bid) :
    precedes w d b p x y = true ↔
    ¬ NoWorse w d b y x ∨
      (NoWorse w d b x y ∧ NoWorse w d b y x ∧ p x < p y) := by
  simp only [precedes,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    decide_eq_false_iff_not]
  by_cases h : NoWorse w d b y x <;> simp [h]

@[legal_model] def leaders (c : Config) (xs : List Bid) : List Bid :=
  xs.filter (qualified c.w c.discount c.goods xs)

@[legal_model] def rankRows (c : Config) (xs : List Bid) : Option (List Rank) :=
  let pool := leaders c xs
  let keys := pool.map Bid.brand
  if c.goods && keys.eraseDups.length != keys.length then none
  else
    let rank := fun p x =>
      (pool.filter (fun y => precedes c.w c.discount (base c.discount xs) p y x)).length + 1
    some (pool.map fun x => ⟨x.id, rank Bid.price x, rank (adjusted c.discount) x⟩)

theorem brand_tie_blocks (c : Config) (xs : List Bid) (goods : c.goods = true)
    (h : ((leaders c xs).map Bid.brand).eraseDups.length ≠ (leaders c xs).length) :
    rankRows c xs = none := by
  simp [rankRows,goods,h]

end RuleGauge

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Evaluation

@[legal_model] def ruleMOF87031 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 31, "条文"⟩,
      "采用最低评标价法的采购项目，提供相同品牌产品的不同投标人参加同一合同项下投标的，以其中通过资格审查、符合性审查且报价最低的参加评标；报价相同的，由采购人或者采购人委托评标委员会按照招标文件规定的方式确定一个参加评标的投标人，招标文件未规定的采取随机抽取方式确定，其他投标无效。使用综合评分法的采购项目，提供相同品牌产品且通过资格审查、符合性审查的不同投标人参加同一合同项下投标的，按一家投标人计算，评审后得分最高的同品牌投标人获得中标人推荐资格；评审得分相同的，由采购人或者采购人委托评标委员会按照招标文件规定的方式确定一个投标人获得中标人推荐资格，招标文件未规定的采取随机抽取方式确定，其他同品牌投标人不作为中标候选人。非单一产品采购项目，采购人应当根据采购项目技术构成、产品价格比重等合理确定核心产品，并在招标文件中载明。多家投标人提供的核心产品品牌相同的，按前两款规定处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "最低评标价法同品牌取最低价参评；综合评分法同品牌按评审得分选一人获推荐资格，并列待外部决定，未获资格者仍计入基准价"
    scopeNote := "仅剩判断：核心产品是否按技术构成、价格比重\"合理确定\"，品牌是否相同（事实认定）；招标文件规定的确定方式及随机抽取结果外置；按一家投标人计算能否延伸到财库〔2026〕2号低价审查的均值和次低价原文未明，待律师判断" }
  (
    @RuleGauge.sameGroup,
    @RuleGauge.leadAt,
    @RuleGauge.qualified,
    @RuleGauge.groupCount,
    @RuleGauge.leaders)

@[legal_model] def ruleMOF87057 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 57, "条文"⟩,
      "采用综合评分法的，评标结果按评审后得分由高到低顺序排列。得分相同的，按投标报价由低到高顺序排列。得分且投标报价相同的并列。投标文件满足招标文件全部实质性要求，且按照评审因素的量化指标评审得分最高的投标人为排名第一的中标候选人。"⟩
    methods := [.literal, .systematic]
    conclusion := "先比总分、再比报价、都相同则并列；原报价和评审价两列都给出"
    scopeNote := "仅剩判断：无；同分时比原报价还是评审价原文未明，两列并列不择一（条文空档，非判断）；与第31条同品牌得分相同抽签的边界不一致只记录" }
  (
    @RuleGauge.top,
    @RuleGauge.precedes,
    @RuleGauge.rankRows)

@[legal_model] def ruleMOF87055 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 55, "条文"⟩,
      "综合评分法，是指投标文件满足招标文件全部实质性要求，且按照评审因素的量化指标评审得分最高的投标人为中标候选人的评标方法。评审因素的设定应当与投标人所提供货物服务的质量相关，包括投标报价、技术或者服务水平、履约能力、售后服务等。资格条件不得作为评审因素。评审因素应当在招标文件中规定。评审因素应当细化和量化，且与相应的商务条件和采购需求对应。商务条件和采购需求指标有区间规定的，评审因素应当量化到相应区间，并设置各区间对应的不同分值。评标时，评标委员会各成员应当独立对每个投标人的投标文件进行评价，并汇总每个投标人的得分。货物项目的价格分值占总分值的比重不得低于30%；服务项目的价格分值占总分值的比重不得低于10%。执行国家统一定价标准和采用固定价格采购的项目，其价格不列为评审因素。价格分应当采用低价优先法计算，即满足招标文件要求且投标价格最低的投标报价为评标基准价，其价格分为满分。其他投标人的价格分统一按照下列公式计算：投标报价得分=(评标基准价／投标报价)×100评标总得分＝F1×A1＋F2×A2＋……＋Fn×AnF1、F2……Fn分别为各项评审因素的得分；A1、A2、……An分别为各项评审因素所占的权重(A1＋A2＋……＋An＝1)。评标过程中，不得去掉报价中的最高报价和最低报价。因落实政府采购政策进行价格调整的，以调整后的价格计算评标基准价和投标报价。"⟩
    methods := [.literal, .systematic]
    conclusion := "价格分=基准价/报价×价格权重，基准价取审查后有效投标中调整后最低价，用政策调整后价格；货物权重不低于30服务不低于10；固定价不计价格分"
    scopeNote := "仅剩判断：评审因素是否\"与质量相关\"、是否\"细化和量化\"、是否与商务条件和采购需求\"对应\"；专家独立评分外置；固定价另轨"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 31, "条文"⟩,
      "采用最低评标价法的采购项目，提供相同品牌产品的不同投标人参加同一合同项下投标的，以其中通过资格审查、符合性审查且报价最低的参加评标；报价相同的，由采购人或者采购人委托评标委员会按照招标文件规定的方式确定一个参加评标的投标人，招标文件未规定的采取随机抽取方式确定，其他投标无效。使用综合评分法的采购项目，提供相同品牌产品且通过资格审查、符合性审查的不同投标人参加同一合同项下投标的，按一家投标人计算，评审后得分最高的同品牌投标人获得中标人推荐资格；评审得分相同的，由采购人或者采购人委托评标委员会按照招标文件规定的方式确定一个投标人获得中标人推荐资格，招标文件未规定的采取随机抽取方式确定，其他同品牌投标人不作为中标候选人。非单一产品采购项目，采购人应当根据采购项目技术构成、产品价格比重等合理确定核心产品，并在招标文件中载明。多家投标人提供的核心产品品牌相同的，按前两款规定处理。"⟩, .relatedProvision, "最低评标价法同品牌取最低价参评；综合评分法同品牌按评审得分选一人获推荐资格，并列待外部决定，未获资格者仍计入基准价"⟩] }
  (
    @RuleGauge.Config.w,
    @RuleGauge.floorWeight,
    @RuleGauge.check,
    @RuleGauge.row)

end RuleGauge.Sources.Evaluation

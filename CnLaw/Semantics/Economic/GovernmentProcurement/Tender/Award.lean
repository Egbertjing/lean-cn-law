-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender.Call
import CnLaw.Semantics.Economic.GovernmentProcurement.Selection
import CnLaw.Semantics.Economic.GovernmentProcurement.LowPrice

namespace RuleGauge.Tender

@[legal_model, legal_non_action] inductive Method where | lowest | comprehensive
  deriving DecidableEq, Repr

@[legal_model] def methodOK (standardized : Bool) (m : Method) :=
  !standardized || m == .lowest

@[legal_model] def weightOK (goods fixedPrice : Bool) (w : Nat) : Bool :=
  if fixedPrice then w == 0
  else (if goods then 30 else 10) ≤ w && w ≤ 100

@[legal_model] def factors (quality disclosed measured matched intervals independentScoring
    qualificationPoints trimExtremes : Bool) :=
  quality && disclosed && measured && matched && intervals && independentScoring &&
    !qualificationPoints && !trimExtremes

@[legal_model] def permittedPricing (extraAdjustment : Bool) := !extraAdjustment

theorem standardizedLowest (m : Method) : methodOK true m = true ↔ m = .lowest := by
  simp [methodOK]

theorem fixedNotWeighted (g : Bool) (w : Nat) (h : w > 0) : weightOK g true w = false := by
  simp [weightOK, Nat.ne_of_gt h]

@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive PriceBasis where | original | discounted
  deriving DecidableEq, Repr

@[legal_model] def amount (basis : PriceBasis) (d : Nat) (x : Bid) : Nat :=
  match basis with
  | .original => x.price * 100
  | .discounted => adjusted d x

/-- One lot, single product or previously identified core brand. The chosen
    interpretation of "quote" for the brand step is auditable. -/
@[legal_model] def lowestInGroup (basis : PriceBasis) (d : Nat) (goods : Bool) (xs : List Bid) (x : Bid) :=
  xs.all (fun y => !sameGroup goods x y || decide (amount basis d x ≤ amount basis d y))

@[legal_model] def contenders (basis : PriceBasis) (d : Nat) (goods : Bool) (xs : List Bid) :=
  xs.filter (lowestInGroup basis d goods xs)

@[legal_model] def equalBrandTie (goods : Bool) (ys : List Bid) (x : Bid) :=
  ys.any (fun y => sameGroup goods x y && x.id != y.id)

@[legal_model] def selectedLow (goods : Bool) (ys : List Bid) (decisions : List Nat) :=
  ys.filter (fun x => !equalBrandTie goods ys x || decisions.contains x.id)

@[legal_model] def uniquePerGroup (goods : Bool) (pool kept : List Bid) :=
  pool.all fun x => (kept.filter (sameGroup goods x)).length == 1

/-- Positive prices and unique ids have already been screened. A missing or
    spurious tie selection cannot create a ranking. -/
@[legal_model] def lowestPool (basis : PriceBasis) (d : Nat) (goods : Bool) (xs : List Bid) (ids : List Nat) :
    Option (List Bid) :=
  let ys := contenders basis d goods xs
  let kept := selectedLow goods ys ids
  if !xs.isEmpty && decide (xs.map Bid.id).Nodup && decide ids.Nodup &&
      ids.all (fun i => ys.any (fun y => y.id == i && equalBrandTie goods ys y)) &&
      uniquePerGroup goods xs kept then some kept
  else none

/-- The ranking column is separate from the brand-admission basis. -/
@[legal_model] def lowRank (basis : PriceBasis) (d : Nat) (ys : List Bid) (x : Bid) : Nat :=
  1 + (ys.filter (fun y => amount basis d y < amount basis d x)).length

theorem minBrandIff (basis : PriceBasis) (d : Nat) (xs : List Bid) (x : Bid) :
    x ∈ contenders basis d true xs ↔ x ∈ xs ∧
      ∀ y ∈ xs, x.brand = y.brand → amount basis d x ≤ amount basis d y := by
  simp [contenders, lowestInGroup, sameGroup]
  intro _
  constructor
  · intro h y hy e
    exact (h y hy).resolve_left (fun neg => neg e)
  · intro h y hy
    by_cases e : x.brand = y.brand
    · exact .inr (h y hy e)
    · exact .inl e

theorem keptMin (basis : PriceBasis) (d : Nat) (xs ys : List Bid) (ids : List Nat)
    (ok : lowestPool basis d true xs ids = some ys) (x : Bid) (hx : x ∈ ys) :
    x ∈ xs ∧ ∀ y ∈ xs, x.brand = y.brand → amount basis d x ≤ amount basis d y := by
  unfold lowestPool at ok
  dsimp only at ok
  split at ok
  · simp only [Option.some.injEq] at ok
    subst ys
    exact (minBrandIff _ _ _ _).mp (List.mem_filter.mp hx).1
  · contradiction

theorem equalPricesTie (basis : PriceBasis) (d : Nat) (xs : List Bid) (a b : Bid)
    (eq : amount basis d a = amount basis d b) : lowRank basis d xs a = lowRank basis d xs b := by
  simp [lowRank, eq]

theorem policyReorders :
    let a : Bid := ⟨1,1,99,0,false⟩
    let b : Bid := ⟨2,2,100,0,true⟩
    lowRank .original 10 [a,b] a = 1 ∧ lowRank .discounted 10 [a,b] a = 2 := by
  decide +kernel

theorem noPriceInferenceFromScore :
    let x : Bid := ⟨1,1,90,0,false⟩
    let y : Bid := ⟨2,1,100,50,false⟩
    contenders .original 10 true [x,y] = [x] ∧
    qualified 50 10 true [x,y] x = false ∧ qualified 50 10 true [x,y] y = true := by
  decide +kernel

theorem lowTieNeedsChoice :
    let a : Bid := ⟨1,1,100,0,false⟩
    let b : Bid := ⟨2,1,100,0,false⟩
    lowestPool .original 10 true [a,b] [] = none ∧
    lowestPool .original 10 true [a,b] [1,2] = none ∧
    lowestPool .original 10 true [a,b] [2] = some [b] := by
  decide +kernel

/-- Sensitivity only. Eligibility to receive deductions is a separate legal
    question and is not derived from a shared manufacturer. -/
theorem brandBasisSensitivity :
    let a : Bid := ⟨1,1,99,0,false⟩
    let b : Bid := ⟨2,1,100,0,true⟩
    contenders .original 10 true [a,b] = [a] ∧
    contenders .discounted 10 true [a,b] = [b] := by decide +kernel

@[legal_model] def comprehensive (c : Config) (xs : List Bid) (ids : List Nat) : Selection :=
  selectCandidates c xs ids

@[legal_model] def lowReview (r : Audit.Standards) (prices : List Nat) (x : Audit.Submission) :=
  Audit.classify r (Audit.facts r prices) x

theorem noMechanicalExclusion (r : Audit.Standards) (prices : List Nat) (x : Audit.Submission)
    (pending : x.review = 0) : lowReview r prices x ≠ .excluded := by
  simp [lowReview, Audit.excluded_iff, pending]

end RuleGauge.Tender

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Tender.Award

@[legal_model] def methodTerms : CnLaw.LegalModel (List RuleGauge.Tender.Method) :=
  ⟨{ source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 34, "条文"⟩,
      "第三十四条政府采购招标评标方法分为最低评标价法和综合评分法。最低评标价法，是指投标文件满足招标文件全部实质性要求且投标报价最低的供应商为中标候选人的评标方法。综合评分法，是指投标文件满足招标文件全部实质性要求且按照评审因素的量化指标评审得分最高的供应商为中标候选人的评标方法。技术、服务等标准统一的货物和服务项目，应当采用最低评标价法。采用综合评分法的，评审标准中的分值设置应当与评审因素的量化指标相对应。招标文件中没有规定的评标标准不得作为评审的依据。"⟩
     methods := [.literal, .systematic]
     conclusion := "仅区分招标评标方法，不代替具体项目适用条件的审查。"
     scopeNote := "GPR-034，仅列举下表所对应的原文术语。" },
   [.lowest, .comprehensive]⟩

@[legal_model] def methodTermsMapping : CnLaw.LegalModel.EnumerationMapping methodTerms where
  entries := [
    ("最低评标价法", [.lowest]),
    ("综合评分法", [.comprehensive])]

@[legal_model] def ruleMOF87053 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 53, "条文"⟩,
      "评标方法分为最低评标价法和综合评分法。"⟩
    methods := [.literal, .systematic]
    conclusion := "两种方法枚举"
    scopeNote := "仅方法分类"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 54, "条文"⟩,
      "最低评标价法，是指投标文件满足招标文件全部实质性要求，且投标报价最低的投标人为中标候选人的评标方法。技术、服务等标准统一的货物服务项目，应当采用最低评标价法。采用最低评标价法评标时，除了算术修正和落实政府采购政策需进行的价格扣除外，不能对投标人的投标价格进行任何调整。"⟩, .relatedProvision, "标准统一约束最低评标价和调整种类"⟩] }
  @RuleGauge.Tender.methodOK

@[legal_model] def ruleMOF87055 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 55, "条文"⟩,
      "综合评分法，是指投标文件满足招标文件全部实质性要求，且按照评审因素的量化指标评审得分最高的投标人为中标候选人的评标方法。评审因素的设定应当与投标人所提供货物服务的质量相关，包括投标报价、技术或者服务水平、履约能力、售后服务等。资格条件不得作为评审因素。评审因素应当在招标文件中规定。评审因素应当细化和量化，且与相应的商务条件和采购需求对应。商务条件和采购需求指标有区间规定的，评审因素应当量化到相应区间，并设置各区间对应的不同分值。评标时，评标委员会各成员应当独立对每个投标人的投标文件进行评价，并汇总每个投标人的得分。货物项目的价格分值占总分值的比重不得低于30%；服务项目的价格分值占总分值的比重不得低于10%。执行国家统一定价标准和采用固定价格采购的项目，其价格不列为评审因素。价格分应当采用低价优先法计算，即满足招标文件要求且投标价格最低的投标报价为评标基准价，其价格分为满分。其他投标人的价格分统一按照下列公式计算：投标报价得分=(评标基准价／投标报价)×100评标总得分＝F1×A1＋F2×A2＋……＋Fn×AnF1、F2……Fn分别为各项评审因素的得分；A1、A2、……An分别为各项评审因素所占的权重(A1＋A2＋……＋An＝1)。评标过程中，不得去掉报价中的最高报价和最低报价。因落实政府采购政策进行价格调整的，以调整后的价格计算评标基准价和投标报价。"⟩
    methods := [.literal, .systematic]
    conclusion := "价格分=基准价/报价×价格权重，基准价取审查后有效投标中调整后最低价，用政策调整后价格；货物权重不低于30服务不低于10；固定价不计价格分"
    scopeNote := "仅剩判断：评审因素是否\"与质量相关\"、是否\"细化和量化\"、是否与商务条件和采购需求\"对应\"；专家独立评分外置；固定价另轨" }
  (
    @RuleGauge.Tender.weightOK,
    @RuleGauge.Tender.factors)

@[legal_model] def ruleMOF87054 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 54, "条文"⟩,
      "最低评标价法，是指投标文件满足招标文件全部实质性要求，且投标报价最低的投标人为中标候选人的评标方法。技术、服务等标准统一的货物服务项目，应当采用最低评标价法。采用最低评标价法评标时，除了算术修正和落实政府采购政策需进行的价格扣除外，不能对投标人的投标价格进行任何调整。"⟩
    methods := [.literal, .systematic]
    conclusion := "标准统一约束最低评标价和调整种类"
    scopeNote := "仅剩判断：货物服务的技术、服务等\"标准统一\"；价格扣除资格为外部输入"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 56, "条文"⟩,
      "采用最低评标价法的，评标结果按投标报价由低到高顺序排列。投标报价相同的并列。投标文件满足招标文件全部实质性要求且投标报价最低的投标人为排名第一的中标候选人"⟩, .relatedProvision, "低价法按选定报价口径排序并列"⟩] }
  (
    @RuleGauge.Tender.permittedPricing,
    @RuleGauge.Tender.lowRank)

@[legal_model] def ruleMOF87031 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 31, "条文"⟩,
      "采用最低评标价法的采购项目，提供相同品牌产品的不同投标人参加同一合同项下投标的，以其中通过资格审查、符合性审查且报价最低的参加评标；报价相同的，由采购人或者采购人委托评标委员会按照招标文件规定的方式确定一个参加评标的投标人，招标文件未规定的采取随机抽取方式确定，其他投标无效。使用综合评分法的采购项目，提供相同品牌产品且通过资格审查、符合性审查的不同投标人参加同一合同项下投标的，按一家投标人计算，评审后得分最高的同品牌投标人获得中标人推荐资格；评审得分相同的，由采购人或者采购人委托评标委员会按照招标文件规定的方式确定一个投标人获得中标人推荐资格，招标文件未规定的采取随机抽取方式确定，其他同品牌投标人不作为中标候选人。非单一产品采购项目，采购人应当根据采购项目技术构成、产品价格比重等合理确定核心产品，并在招标文件中载明。多家投标人提供的核心产品品牌相同的，按前两款规定处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "最低评标价法同品牌取最低价参评；综合评分法同品牌按评审得分选一人获推荐资格，并列待外部决定，未获资格者仍计入基准价"
    scopeNote := "仅剩判断：核心产品是否按技术构成、价格比重\"合理确定\"，品牌是否相同（事实认定）；招标文件规定的确定方式及随机抽取结果外置；按一家投标人计算能否延伸到财库〔2026〕2号低价审查的均值和次低价原文未明，待律师判断"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 56, "条文"⟩,
      "采用最低评标价法的，评标结果按投标报价由低到高顺序排列。投标报价相同的并列。投标文件满足招标文件全部实质性要求且投标报价最低的投标人为排名第一的中标候选人"⟩, .relatedProvision, "低价法按选定报价口径排序并列"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 55, "条文"⟩,
      "综合评分法，是指投标文件满足招标文件全部实质性要求，且按照评审因素的量化指标评审得分最高的投标人为中标候选人的评标方法。评审因素的设定应当与投标人所提供货物服务的质量相关，包括投标报价、技术或者服务水平、履约能力、售后服务等。资格条件不得作为评审因素。评审因素应当在招标文件中规定。评审因素应当细化和量化，且与相应的商务条件和采购需求对应。商务条件和采购需求指标有区间规定的，评审因素应当量化到相应区间，并设置各区间对应的不同分值。评标时，评标委员会各成员应当独立对每个投标人的投标文件进行评价，并汇总每个投标人的得分。货物项目的价格分值占总分值的比重不得低于30%；服务项目的价格分值占总分值的比重不得低于10%。执行国家统一定价标准和采用固定价格采购的项目，其价格不列为评审因素。价格分应当采用低价优先法计算，即满足招标文件要求且投标价格最低的投标报价为评标基准价，其价格分为满分。其他投标人的价格分统一按照下列公式计算：投标报价得分=(评标基准价／投标报价)×100评标总得分＝F1×A1＋F2×A2＋……＋Fn×AnF1、F2……Fn分别为各项评审因素的得分；A1、A2、……An分别为各项评审因素所占的权重(A1＋A2＋……＋An＝1)。评标过程中，不得去掉报价中的最高报价和最低报价。因落实政府采购政策进行价格调整的，以调整后的价格计算评标基准价和投标报价。"⟩, .relatedProvision, "价格分=基准价/报价×价格权重，基准价取审查后有效投标中调整后最低价，用政策调整后价格；货物权重不低于30服务不低于10；固定价不计价格分"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 57, "条文"⟩,
      "采用综合评分法的，评标结果按评审后得分由高到低顺序排列。得分相同的，按投标报价由低到高顺序排列。得分且投标报价相同的并列。投标文件满足招标文件全部实质性要求，且按照评审因素的量化指标评审得分最高的投标人为排名第一的中标候选人。"⟩, .relatedProvision, "先比总分、再比报价、都相同则并列；原报价和评审价两列都给出"⟩] }
  (
    @RuleGauge.Tender.amount,
    @RuleGauge.Tender.lowestInGroup,
    @RuleGauge.Tender.contenders,
    @RuleGauge.Tender.equalBrandTie,
    @RuleGauge.Tender.selectedLow,
    @RuleGauge.Tender.uniquePerGroup,
    @RuleGauge.Tender.lowestPool,
    @RuleGauge.Tender.comprehensive)

@[legal_model] def ruleCK26002012 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(二)第1段"⟩,
      "（二）评审委员会启动异常低价投标（响应）审查后，属于前述第1项至第4项情形的，应当要求相关供应商在评审现场合理的时间内对投标（响应）价格作出解释，提供项目具体成本测算等与报价合理性相关的书面说明及必要的证明材料，包括但不限于原材料成本、人工成本、制造费用等，给予相关供应商的合理时间一般不少于30分钟。其中，属于第3项情形，供应商已随投标（响应）文件一并提交相关书面说明及必要的证明材料的，在评审现场可不再重复提交。"⟩
    methods := [.literal, .systematic]
    conclusion := "触发后先给说明机会；未审结不认定无效、不出排名；每个触发者都须被要求说明；30分钟及以上必合规，少于30分钟须有例外认定；免重复提交只适用第3项"
    scopeNote := "仅剩判断：给予时间是否“合理”（少于30分钟时是否属“一般”之外的例外）、随投标文件提交的材料是否“相关”“必要”；同时命中第3项和别项时免重复提交按宽窄两读法并列（exemption_readings_split），原文未定"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 60, "条文"⟩,
      "评标委员会认为投标人的报价明显低于其他通过符合性审查投标人的报价，有可能影响产品质量或者不能诚信履约的，应当要求其在评标现场合理的时间内提供书面说明，必要时提交相关证明材料；投标人不能证明其报价合理性的，评标委员会应当将其作为无效投标处理。"⟩, .companionNorm, "委员会认为明显低价时先要求说明，不能证明合理才作无效投标；与财库〔2026〕2号第4项一并作外部专业判断输入"⟩] }
  @RuleGauge.Tender.lowReview

end RuleGauge.Sources.Tender.Award

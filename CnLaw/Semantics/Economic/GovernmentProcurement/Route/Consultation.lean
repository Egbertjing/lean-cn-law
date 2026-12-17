-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Negotiation

namespace RuleGauge.Route

@[legal_model] def consultationPanel (n e : Nat) (research special hard random consent complexProfessional
    lawyer : Bool) : Bool :=
  panelSize false n e && (random || (consent && (research || (special && hard)))) &&
    (!complexProfessional || lawyer)

theorem consult_no_automatic_selection (n e : Nat) (r s h c l : Bool) :
    consultationPanel n e r s h false false c l = false := by simp [consultationPanel]

/-- The first two dates and amendment use calendar days, the sale period uses workdays. -/
@[legal_model] def consultationWindow (issued deadline saleWD : Nat) (material : Option Nat)
    (allInWriting : Bool) : Bool :=
  5 ≤ saleWD && responseWindow issued deadline 10 5 material allInWriting

theorem amendment_and_sale (i d s c : Nat) (w : Bool) :
    consultationWindow i d s (some c) w = true ↔
    5 ≤ s ∧ i+10 ≤ d ∧ w = true ∧ i ≤ c ∧ c+5 ≤ d := by
  simp [consultationWindow, responseWindow, and_assoc]

/-- 财库〔2015〕124号 allows continuation at two for government purchase
    of services: "符合要求的供应商（社会资本）只有2家的，竞争性磋商采购活动
    可以继续进行"; one qualifying supplier terminates. It does not rewrite the
    number initially invited. `servicePair` means the procedure may go on with
    the two, not that it needs a further review. -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive ConsultStep where
  | terminate | ordinaryNumbers | researchPair | servicePair
  deriving Repr, DecidableEq

@[legal_model] def consultCount (required affordable : Nat) (research buyingServices : Bool) : ConsultStep :=
  if required < 2 || affordable < 2 then .terminate
  else if 3 ≤ required && 3 ≤ affordable then .ordinaryNumbers
  else if research then .researchPair
  else if buyingServices && required == 2 then .servicePair
  else .terminate

theorem one_cannot_continue (b : Nat) (r g : Bool) :
    consultCount 1 b r g = .terminate := rfl

theorem two_service_continue : consultCount 2 2 false true = .servicePair ∧
    consultCount 2 2 false false = .terminate ∧
    consultCount 2 2 true false = .researchPair := by decide

/-- 214号文第25条: recommend 3 or more, or 2 in the art.21(3) research case.
    财库〔2015〕124号: a government purchase of services that continued with
    two qualifying suppliers may also end with those two recommended. The
    service-pair case is recomputed from the same counts (`consultCount`), so a
    caller cannot unlock the lower floor by a label. `required`/`affordable`
    are the qualifying suppliers and those within budget during the procedure. -/
@[legal_model] def consultationFinal (research buyingServices : Bool)
    (required affordable finalCount recommended : Nat) : Bool :=
  (if research || consultCount required affordable research buyingServices == .servicePair
    then 2 else 3) ≤ recommended && recommended ≤ finalCount

/-- Recommending only two needs the research case or the 124号 service pair. -/
theorem two_recommended (r g : Bool) (q b f : Nat)
    (h : consultationFinal r g q b f 2 = true) :
    (r = true ∨ consultCount q b r g = .servicePair) ∧ 2 ≤ f := by
  cases r <;> cases hc : consultCount q b false g <;> simp_all [consultationFinal]

/-- The 124号 pair reaches the end: two qualifying suppliers in a service
    purchase may be recommended as the two candidates (before the fix every
    non-research recommendation of two was refused). -/
theorem service_pair_recommends (b f : Nat) (hb : 2 ≤ b) (hf : 2 ≤ f) :
    consultationFinal false true 2 b f 2 = true := by
  have : consultCount 2 b false true = .servicePair := by
    unfold consultCount; split <;> simp_all <;> omega
  simp [consultationFinal, this, hf]

/-- The lower floor does not leak: goods, or services with three or more
    qualifying suppliers, still need three recommended. -/
theorem no_pair_otherwise : consultationFinal false false 2 2 2 2 = false ∧
    consultationFinal false true 3 3 3 2 = false ∧
    consultationFinal false true 3 3 3 3 = true := by decide

/-- Highest funding share, with exact ties referred for classification. -/
@[legal_model] def dominant (goods services works : Nat) : Option Subject :=
  if services < goods && works < goods then some .goods
  else if goods < services && works < services then some .services
  else if goods < works && services < works then some .works
  else none

theorem no_majority_needed : dominant 40 35 25 = some .goods ∧ dominant 40 40 20 = none := by
  decide

/-- Weight in basis points. An exceptional weight still requires special
    circumstances plus finance review. No inferred range for works. -/
@[legal_model] def priceWeight (kind : Subject) (unknownTotal uniformPrice special finance : Bool)
    (bp : Nat) : Option Bool :=
  if unknownTotal || uniformPrice then some (bp == 0)
  else
    let allowed := fun low high => 0 < bp && bp ≤ 10000 &&
      ((low ≤ bp && bp ≤ high) || (special && finance))
    match kind with
    | .goods => some (allowed 3000 6000)
    | .services => some (allowed 1000 3000)
    | .works => none

theorem excluded_price (s : Subject) (unknown fixed exceptionOK approved : Bool)
    (h : unknown = true ∨ fixed = true) (bp : Nat) :
    priceWeight s unknown fixed exceptionOK approved bp = some true ↔ bp = 0 := by
  rcases h with h|h <;> simp [priceWeight, h]

theorem outside_range (w : Nat) (h : w < 1000 ∨ 3000 < w)
    (s a : Bool) (ok : priceWeight .services false false s a w = some true) :
    s = true ∧ a = true := by
  simp [priceWeight] at ok
  grind

/-- Price points in the same units as maxPoints; an exact numerator and
    denominator keeps rounding out of the ranking. Zero-price cases escalate. -/
@[legal_model] def priceFraction (base quote maxPoints : Nat) : Option (Nat × Nat) :=
  if 0 < base && base ≤ quote then some (base * maxPoints, quote) else none

theorem base_full (b w : Nat) (h : 0 < b) :
    priceFraction b b w = some (b*w,b) := by simp [priceFraction, h]

@[legal_auxiliary "列表、计数或整数比较的推导，命题本身不作个案判断。"]
theorem price_points_monotone (b w x y : Nat) (h : x ≤ y) :
    b*w*x ≤ b*w*y := Nat.mul_le_mul_left (b*w) h

@[legal_model] structure ConsultRank where
  score : Nat
  finalPrice : Nat
  technical : Nat
  deriving Repr, Inhabited, DecidableEq

/-- Higher score and technical rating are better; lower price is better.
    Scores must already use a common denominator. -/
@[legal_model] def outranks (x y : ConsultRank) : Bool :=
  y.score < x.score ||
  (x.score == y.score && (x.finalPrice < y.finalPrice ||
    (x.finalPrice == y.finalPrice && y.technical < x.technical)))

theorem rank_trans (x y z : ConsultRank) (xy : outranks x y = true)
    (yz : outranks y z = true) : outranks x z = true := by
  simp [outranks] at *
  grind

theorem rank_tie (x y : ConsultRank) :
    outranks x y = false ∧ outranks y x = false ↔ x = y := by
  cases x
  cases y
  simp [outranks]
  grind

/-- A failure to apply published criteria must trigger restart/report;
    a listed error merely removes the bar to reevaluation. -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Correction where
  | restartAndReport | mayReview | barred
  deriving Repr, DecidableEq

@[legal_model] def correction (ignoredCriteria qualification priceMath sumMath outsideScale
    objectiveMismatch unanimousOutlier consultation : Bool) : Correction :=
  if ignoredCriteria then .restartAndReport
  else if qualification || (if consultation then
    sumMath || outsideScale || objectiveMismatch || unanimousOutlier else priceMath)
  then .mayReview else .barred

theorem objective_difference :
    correction false false false false false true false true = .mayReview ∧
    correction false false false false false true false false = .barred := by decide

end RuleGauge.Route

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Route.Consultation

@[legal_model] def ruleCO014 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-co" "政府采购竞争性磋商采购方式管理暂行办法", "2014-12-31", 14, "条文"⟩,
      "磋商小组由采购人代表和评审专家共3人以上单数组成，其中评审专家人数不得少于磋商小组成员总数的2/3。采购人代表不得以评审专家身份参加本部门或本单位采购项目的评审。采购代理机构人员不得参加本机构代理的采购项目的评审。采用竞争性磋商方式的政府采购项目，评审专家应当从政府采购评审专家库内相关专业的专家名单中随机抽取。符合本办法第三条第四项规定情形的项目，以及情况特殊、通过随机方式难以确定合适的评审专家的项目，经主管预算单位同意，可以自行选定评审专家。技术复杂、专业性强的采购项目，评审专家中应当包含1名法律专家。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2014〕214号第14条为依据，核对竞争性磋商中本组函数列明的条件。"
    scopeNote := "竞争性磋商分别检查小组构成、期限、供应商家数、权重和排序。" }
  @RuleGauge.Route.consultationPanel

@[legal_model] def ruleCO010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-co" "政府采购竞争性磋商采购方式管理暂行办法", "2014-12-31", 10, "条文"⟩,
      "从磋商文件发出之日起至供应商提交首次响应文件截止之日止不得少于10日。磋商文件售价应当按照弥补磋商文件制作成本费用的原则确定，不得以营利为目的，不得以项目预算金额作为确定磋商文件售价依据。磋商文件的发售期限自开始之日起不得少于5个工作日。提交首次响应文件截止之日前，采购人、采购代理机构或者磋商小组可以对已发出的磋商文件进行必要的澄清或者修改，澄清或者修改的内容作为磋商文件的组成部分。澄清或者修改的内容可能影响响应文件编制的，采购人、采购代理机构应当在提交首次响应文件截止时间至少5日前，以书面形式通知所有获取磋商文件的供应商；不足5日的，采购人、采购代理机构应当顺延提交首次响应文件截止时间。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2014〕214号第10条为依据，核对竞争性磋商中本组函数列明的条件。"
    scopeNote := "竞争性磋商分别检查小组构成、期限、供应商家数、权重和排序。" }
  @RuleGauge.Route.consultationWindow

@[legal_model] def ruleCO021 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-co" "政府采购竞争性磋商采购方式管理暂行办法", "2014-12-31", 21, "条文"⟩,
      "磋商文件能够详细列明采购标的的技术、服务要求的，磋商结束后，磋商小组应当要求所有实质性响应的供应商在规定时间内提交最后报价，提交最后报价的供应商不得少于3家。磋商文件不能详细列明采购标的的技术、服务要求，需经磋商由供应商提供最终设计方案或解决方案的，磋商结束后，磋商小组应当按照少数服从多数的原则投票推荐3家以上供应商的设计方案或者解决方案，并要求其在规定时间内提交最后报价。最后报价是供应商响应文件的有效组成部分。符合本办法第三条第四项情形的，提交最后报价的供应商可以为2家。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2014〕214号第21条为依据，核对竞争性磋商中本组函数列明的条件。"
    scopeNote := "竞争性磋商分别检查小组构成、期限、供应商家数、权重和排序。"
    supporting := [
      ⟨⟨⟨.pending "procurement-co" "政府采购竞争性磋商采购方式管理暂行办法", "2014-12-31", 34, "条文"⟩,
      "出现下列情形之一的，采购人或者采购代理机构应当终止竞争性磋商采购活动，发布项目终止公告并说明原因，重新开展采购活动：（一）因情况变化，不再符合规定的竞争性磋商采购方式适用情形的；（二）出现影响采购公正的违法、违规行为的；（三）除本办法第二十一条第三款规定的情形外，在采购过程中符合要求的供应商或者报价未超过采购预算的供应商不足3家的。"⟩, .relatedProvision, "竞争性磋商分别检查小组构成、期限、供应商家数、权重和排序。"⟩] }
  @RuleGauge.Route.consultCount

@[legal_model] def ruleCO025 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-co" "政府采购竞争性磋商采购方式管理暂行办法", "2014-12-31", 25, "条文"⟩,
      "磋商小组应当根据综合评分情况，按照评审得分由高到低顺序推荐3名以上成交候选供应商，并编写评审报告。符合本办法第二十一条第三款情形的，可以推荐2家成交候选供应商。评审得分相同的，按照最后报价由低到高的顺序推荐。评审得分且最后报价相同的，按照技术指标优劣顺序推荐。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2014〕214号第25条为依据，核对竞争性磋商中本组函数列明的条件。"
    scopeNote := "竞争性磋商分别检查小组构成、期限、供应商家数、权重和排序。" }
  (
    @RuleGauge.Route.consultationFinal,
    @RuleGauge.Route.outranks)

@[legal_model] def ruleCO024 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-co" "政府采购竞争性磋商采购方式管理暂行办法", "2014-12-31", 24, "条文"⟩,
      "综合评分法评审标准中的分值设置应当与评审因素的量化指标相对应。磋商文件中没有规定的评审标准不得作为评审依据。评审时，磋商小组各成员应当独立对每个有效响应的文件进行评价、打分，然后汇总每个供应商每项评分因素的得分。综合评分法货物项目的价格分值占总分值的比重(即权值)为30％至60％，服务项目的价格分值占总分值的比重(即权值)为10％至30％。采购项目中含不同采购对象的，以占项目资金比例最高的采购对象确定其项目属性。符合本办法第三条第三项的规定和执行统一价格标准的项目，其价格不列为评分因素。有特殊情况需要在上述规定范围外设定价格分权重的，应当经本级人民政府财政部门审核同意。综合评分法中的价格分统一采用低价优先法计算，即满足磋商文件要求且最后报价最低的供应商的价格为磋商基准价，其价格分为满分。其他供应商的价格分统一按照下列公式计算：磋商报价得分=（磋商基准价/最后磋商报价）×价格权值×100项目评审过程中，不得去掉最后报价中的最高报价和最低报价。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2014〕214号第24条为依据，核对竞争性磋商中本组函数列明的条件。"
    scopeNote := "竞争性磋商分别检查小组构成、期限、供应商家数、权重和排序。" }
  (
    @RuleGauge.Route.dominant,
    @RuleGauge.Route.priceWeight,
    @RuleGauge.Route.priceFraction)

@[legal_model] def ruleCO032 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-co" "政府采购竞争性磋商采购方式管理暂行办法", "2014-12-31", 32, "条文"⟩,
      "除资格性检查认定错误、分值汇总计算错误、分项评分超出评分标准范围、客观分评分不一致、经磋商小组一致认定评分畸高、畸低的情形外，采购人或者采购代理机构不得以任何理由组织重新评审。采购人、采购代理机构发现磋商小组未按照磋商文件规定的评审标准进行评审的，应当重新开展采购活动，并同时书面报告本级财政部门。采购人或者采购代理机构不得通过对样品进行检测、对供应商进行考察等方式改变评审结果。"⟩
    methods := [.literal, .systematic]
    conclusion := "以财库〔2014〕214号第32条为依据，核对竞争性磋商中本组函数列明的条件。"
    scopeNote := "竞争性磋商分别检查小组构成、期限、供应商家数、权重和排序。" }
  @RuleGauge.Route.correction

end RuleGauge.Sources.Route.Consultation

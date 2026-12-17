-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Semantics.Economic.GovernmentProcurement.Policy
import CnLaw.Semantics.Economic.GovernmentProcurement.Abandon
import CnLaw.Semantics.Economic.GovernmentProcurement.Route
import CnLaw.Semantics.Economic.GovernmentProcurement.Selection
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender
import CnLaw.Semantics.Economic.GovernmentProcurement.Collusion
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.Tender

/-!
第三轮改动规则的真实案例回放（cb）：小微企业价格扣除的联合体/分包档、同品牌按一家计、
不足三家停止、政府采购工程的采购方式、评审专家的处罚与解聘。

只编码文书写明的事实。文书没写、又影响结论的事实写成定理参数；文书没写、但不影响结论的
数（报价、预算）在定义处注明“文书未载”，并说明结论为什么与它无关。
-/
namespace RuleGauge.Real.Round3B
open RuleGauge

/-! ## N3cb-01 金湖县财政局 金财投处〔2024〕第7号（2024-08-20）
增补城区交安设施采购及安装项目。招标文件：非预留份额项目，只对小微企业报价扣除；
“本项目不接受联合体及分包，提供联合体或分包意向协议的投标单位不享受价格扣除”。
投诉人请求对投标文件中“对联合体或者大中型企业的报价给予4%的扣除”一并复评；
财政局不予支持。 -/

/-- 采购文件不接受联合体、不允许分包（`accepted = false`）时，任何报价都拿不到
46号第9条第二款的联合体/分包档。与财政局“不享受4%扣除”一致。 -/
theorem n3cb01_no_partner_when_not_accepted (o : Policy.Offer) (h : o.accepted = false) :
    Policy.channel o ≠ .partner := by
  have np : o.partnerOK = false := by simp [Policy.Offer.partnerOK, h]
  unfold Policy.channel
  split
  · simp
  · split
    · simp
    · simp [np]

/-- 反向检验（份额 70/30 是示意数，文书未载各家协议份额）：大型企业投标、向小型企业分包
30%，文件不允许分包时无扣除档；改成允许分包，同一报价才进联合体/分包档。可见结论取决于
文件是否接受，与份额无关。 -/
theorem n3cb01_acceptance_decides :
    let o : Policy.Offer :=
      { form := .sub, declared := true, accepted := false, agreement := true,
        parts := [{ maker := { size := .large }, amount := 70 },
          { maker := { size := .small }, amount := 30 }] }
    Policy.channel o = .none ∧ Policy.channel { o with accepted := true } = .partner := by
  decide

/-! ## N3cb-02 宁波市财政局 甬采购处字〔2017〕第006号（2017-12-21）
执法车载监控3G升4G项目（货物）。招标文件写“同一家原生产厂商参加的，取通过资格审查后
报价最低一家为有效供应商”；5 家投标人核心产品同一品牌，投诉人报价最低但落标。评标委员会
按财政部令第87号第三十一条处理；财政局：87号令施行后同品牌一律按第31条认定和处理，
驳回投诉。 -/

/-- 综合评分法下，同品牌中只要有一家得分高于 x，x 就拿不到推荐资格，与 x 报价是否最低无关
（`qualified` 只看分数比较 `NoWorse`）。各家得分文书未载，写成参数。 -/
theorem n3cb02_comprehensive_by_score (w d : Nat) (xs : List Bid) (x y : Bid) (hy : y ∈ xs)
    (hb : x.brand = y.brand) (worse : ¬ NoWorse w d (base d xs) x y) :
    qualified w d true xs x = false := by
  cases h : qualified w d true xs x with
  | false => rfl
  | true =>
    exact absurd ((leadAt_iff w d (base d xs) true xs x).mp h y hy (by simp [sameGroup, hb]))
      worse

/-- 招标文件那条“取报价最低一家”就是第31条第一款（最低评标价法）的规则：同品牌中报价最低者
一定入选。模型只在最低评标价法下这样选，综合评分法下按上一条定理按分数选。 -/
theorem n3cb02_lowest_price_rule (d : Nat) (xs : List Bid) (x : Bid) (hx : x ∈ xs)
    (low : ∀ y ∈ xs, x.brand = y.brand → x.price ≤ y.price) :
    x ∈ Tender.contenders .original d true xs := by
  refine (Tender.minBrandIff .original d xs x).mpr ⟨hx, fun y hy e => ?_⟩
  simp only [Tender.amount]
  exact Nat.mul_le_mul_right 100 (low y hy e)

/-! ## N3cb-03 汶川县人民政府 汶府复决〔2022〕10号（维持 汶财采〔2022〕96号）
环保公厕建设项目，询价。通过资格审查和有效性审查的供应商 3 家，其中甲、乙两家核心产品
部分为同一品牌；评审小组参照87号令第三十一条第一款，取报价低的甲获推荐资格，推荐候选
不足 3 家，终止采购。财政局驳回投诉，县政府复议维持。

模型的 `Abandon` 写的是招标；本案是询价，财政局与复议机关也是“参照”87号令第31条，
这里按同样的参照方式回放。文书未载各家报价和预算，下面的 `wc` 把预算设为三家报价之和，
只为让“报价不超预算”成立；结论与报价具体数值无关（同品牌内谁更低不影响按品牌计数）。 -/

def wc (p1 p2 p3 : Nat) (b : Abandon.Brand31) (merge : Bool) : Abandon.Facts :=
  { filed := [⟨1, 1, true, true, p1⟩, ⟨2, 1, true, true, p2⟩, ⟨3, 2, true, true, p3⟩]
    budget := p1 + p2 + p3, cap := none, brand31 := b, merge := merge
    cancelledAt := none, illegalAt := none, cannotPay := false
    file := ⟨false, false, false, false⟩ }

/-- 最低评标价法口径（第31条第一款）：按品牌计只剩 2 家，停止（不足三家）。第三轮改的
`merge` 开关在最低评标价法下不起作用（`lowestPriceIgnoresMerge`），两种取值结论相同，
与复议机关一致。对照：同样三家若按综合评分法且 `merge := false`、或不适用第31条，继续。 -/
theorem n3cb03_stop :
    Abandon.primary (wc 1 2 3 .lowestPrice true) = some .fewResponsive ∧
    Abandon.primary (wc 1 2 3 .lowestPrice false) = some .fewResponsive ∧
    Abandon.primary (wc 1 2 3 .comprehensive false) = none ∧
    Abandon.primary (wc 1 2 3 .notApplicable true) = none := by
  decide +kernel

/-- 不论报价多少（只要不超预算），最低评标价法下有效家数都是 2（按品牌），`merge` 两种取值相同；
不适用第31条时是 3。 -/
theorem n3cb03_any_prices (p1 p2 p3 : Nat) (m : Bool) :
    (wc p1 p2 p3 .lowestPrice m).effective = 2 ∧ (wc p1 p2 p3 .notApplicable m).effective = 3 := by
  have h1 : p1 ≤ p1 + p2 + p3 := by omega
  have h2 : p2 ≤ p1 + p2 + p3 := by omega
  have h3 : p3 ≤ p1 + p2 + p3 := by omega
  constructor <;>
    simp [Abandon.Facts.effective, Abandon.Facts.byBrand, Abandon.effectiveCount,
      Abandon.validPool, Abandon.Tenderer.valid, Abandon.Facts.top, Abandon.ceiling, wc, h1, h2, h3,
      Abandon.brandGroups, Abandon.brandBound, Abandon.present, List.range_succ]

/-! ## N3cb-04 宁波市财政局 甬采购处字〔2020〕第003号（2020-03-16）
体育中心网球馆场地维修改造项目：“其他建筑物、构筑物修缮”工程，预算 1031262 元，未达
依法必须招标标准，采用竞争性磋商（公告 2020-01-10）。投诉称不能用磋商；财政局：依法可以
不招标，“应当依照条例第二十五条和214号第三条第（五）项……按竞争性谈判或者单一来源或者
竞争性磋商采购方式组织采购”，磋商合法，驳回。 -/

/-- 模型：条例第25条把不招标的工程限定为谈判、单一来源，判磋商不可（不看情形，所以对任何
`g` 都一样）；214号作为磋商来源被识别（`consultationMeasure`），但被条例压下。
与宁波市财政局相反：不一致。是否依法必须招标按财政局认定输入（`mandatoryTender = false`）。 -/
theorem n3cb04_consultation_refused (g : Route.Grounds) (r : Route.WorksSoleReading) :
    Route.worksBasis false .consultation = .consultationMeasure ∧
    Route.worksRoute 20200110 false g .consultation r = some false := by
  have := Route.works_consultation_conflict 20200110 (by decide) g r
  exact this

/-- 同一工程走竞争性谈判时，模型要求74号令第27条第1款情形；财政局没有审查情形。
没有任何情形的输入下谈判也被拒，所以模型下这个修缮工程只剩招标可走。 -/
theorem n3cb04_negotiation_needs_ground :
    Route.worksRoute 20200110 false default .negotiation = some false ∧
    Route.worksRoute 20200110 false default .publicTender = some true := by
  decide

/-! ## N3cb-05 湖南省财政厅关于湖南省政府采购评审专家违法违规行为及处理情况的通报
（2024年第一批，2024-03-14） -/

/-- 评审中收受红包（不构成犯罪）：评审意见无效、不得收评审费、适用2万至5万元档、禁止参加
评审；通报中的处罚是罚款2万元、禁止参加评审活动，在档内。与通报一致。 -/
theorem n3cb05_bribe :
    let e := Contest.expert { tookBenefit := true }
    e.invalidOpinion = true ∧ e.mayCollectFee = false ∧ e.upperBand = true ∧
      e.prohibitReview = true ∧ e.criminal = false ∧
      (Contest.expertBand e.upperBand).permits 20000 = true := by
  decide

/-- 收受红包同时构成198号第11条（三）的解聘情形，与申请材料、本人是否申请无关。 -/
theorem n3cb05_bribe_dismissal (a : Contest.ExpertApplication) (q c : Bool) :
    Contest.dismissExpert a { review := { tookBenefit := true } } q c = true :=
  Contest.adverse_dismissal a _ q c (by decide)

/-- 与供应商存在利害关系未申请回避：2万至5万元档、不得获取评审劳务报酬、禁止参加评审。
通报：罚款2万元、不得获取评审劳务报酬、禁止参加评审活动、解聘。一致。 -/
theorem n3cb05_conflict (a : Contest.ExpertApplication) (q c : Bool) :
    let e := Contest.expert { conflict := true, recused := false }
    e.upperBand = true ∧ e.mayCollectFee = false ∧ e.prohibitReview = true ∧
      (Contest.expertBand e.upperBand).permits 20000 = true ∧
      Contest.dismissExpert a { review := { conflict := true, recused := false } } q c = true := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  exact Contest.adverse_dismissal a _ q c (by decide)

/-- 被法院以串通投标罪判刑：198号第11条（四）受到刑事处罚，解聘。一致。 -/
theorem n3cb05_criminal (a : Contest.ExpertApplication) (r : Contest.ExpertRecord) (q : Bool) :
    Contest.dismissExpert a r q true = true := by
  simp [Contest.dismissExpert]

/-- 2018–2020 年收受红包或接受吃请的 5 人、2021 年帮他人向评审专家打招呼并收受红包的 1 人，
只被解聘、没有罚款。模型对收受红包只给出2万至5万元
罚款档，没有行政处罚时效等“不予处罚”的规则；文书也没说明为何不罚款。记未覆盖。 -/
theorem n3cb05_old_bribe_still_fined_in_model :
    (Contest.expert { tookBenefit := true }).upperBand = true := by decide

/-! ## N3cb-06 湖南省5名评审专家违法违规行为通报（中国政府采购网 2025-03-07 转载） -/

/-- 未按采购文件要求进行评审，处罚：罚款2万元、禁止参加评审活动。模型：只有“影响中标、成交
结果”才进2万至5万元档并禁止评审；否则是2000至2万元档、不禁止。是否影响结果文书未载，
写成参数 `influenced`：取 `true` 与通报一致，取 `false` 时“禁止参加评审”与通报冲突。 -/
theorem n3cb06_departure_input (influenced : Bool) :
    let e := Contest.expert { departedFromIndependentReview := true, influencedResult := influenced }
    e.prohibitReview = influenced ∧ e.lowerBand = !influenced ∧ e.invalidOpinion = true ∧
      (Contest.expertBand e.upperBand).permits 20000 = true := by
  cases influenced <;> decide

/-- 入库时提供虚假资料：解聘（198号第11条（三）经第29条记录）。一致。 -/
theorem n3cb06_false_application (a : Contest.ExpertApplication) (q c : Bool) :
    Contest.dismissExpert a { falseApplication := true } q c = true :=
  Contest.adverse_dismissal a _ q c (by decide)

/-! ## N3cb-07 宁波市鄞州区财政局 鄞采购处字〔2022〕第001号（2022-01-13）
医院智能安防系统项目，公开招标、综合评分法，4 家投标，至少 2 家使用同一品牌；系统集成，
招标文件未定义核心产品。投诉称同品牌即联合串标；财政局：未定义核心产品，不限制同品牌，
使用同一品牌不属于串标，驳回。 -/

def yz : Collusion.Case where
  method := .publicTender
  inReview := true
  bidders := [1, 2, 3, 4]
  sameBrand := [(1, 2)]

/-- 只有同品牌、没有第37条事实和第74条行为：不视为串通，投标有效，不报告。一致。 -/
theorem n3cb07_same_brand_not_collusion (s : Nat) :
    Collusion.effect yz none s = ⟨false, false, false, false, false, false⟩ :=
  Collusion.same_brand_alone _ _ _ _ _ _ _

/-- 品牌规则：`Abandon.Brand31` 的说明把“多产品项目文件未载明核心产品”放在第31条之外
（`notApplicable`），按供应商计 4 家，继续，与财政局一致；但 `Deepen.Tender.sameBrand31` 对
同一情形返回 `none`（交人工核，不下结论）。两处口径不同，此处记“一致（输入决定）”。 -/
theorem n3cb07_no_core_product (a b : List (Nat × Nat)) :
    Deepen.Tender.sameBrand31 none a b = none ∧
    Abandon.primary { (wc 1 2 3 .notApplicable true) with
      filed := [⟨1, 1, true, true, 1⟩, ⟨2, 1, true, true, 1⟩, ⟨3, 2, true, true, 1⟩,
        ⟨4, 3, true, true, 1⟩] } = none := by
  refine ⟨rfl, by decide +kernel⟩

/-! ## N3cb-08 宁波市财政局 甬采购监督〔2019〕第005号（监督意见书，2019-10-11）
妇女儿童医院影像云租赁服务招标项目：综合评分法，采购需求含云资源、平台软件、对接、售后、
培训，招标文件未载明核心产品；3 家投标（电信、移动、联通），电信与移动的影像云平台软件
为同一品牌。举报称应按一家计或废标；财政局：未载明核心产品，允许同品牌响应；并且第31条
是评审规范、不是无效投标条款，同品牌竞争“并不会减少实质响应供应商的数量”，不予支持。
文书未载报价与预算，沿用 `wc`（结论与报价无关，见 `n3cb03_any_prices`）。 -/

/-- 服务项目、未载明核心产品：不适用第31条，按供应商计 3 家，继续；`merge` 两种取值相同。
这正是第三轮修正（`services_not_merged`）要覆盖的情形，与财政局一致。 -/
theorem n3cb08_no_core_services :
    Abandon.primary (wc 1 2 3 .notApplicable true) = none ∧
    Abandon.primary (wc 1 2 3 .notApplicable false) = none := by
  decide +kernel

/-- 财政局的第二条理由是一般性的：同品牌竞争不减少实质响应家数。模型默认读法（律师清单第17条，
`merge := true`）在货物综合评分法下按品牌计，同样三家会判不足三家停止；只有另一读法
`merge := false` 与财政局的说法相合。 -/
theorem n3cb08_merge_reading :
    Abandon.primary (wc 1 2 3 .comprehensive true) = some .fewResponsive ∧
    Abandon.primary (wc 1 2 3 .comprehensive false) = none := by
  decide +kernel

/-! ## N3cb-09 象山县财政局 象采购处字〔2021〕第06号（2021-06-18）
镇区保洁及绿化养护服务，公开招标。评标委员会 7 人协助答复质疑：5 人到会，2 人书面委托
到会专家出具意见；4 人认为中标人报价合理、3 人认为不合理，“按照少数服从多数原则”认定
质疑不成立。财政局对该投诉事项不予支持（另因合同文本为草案责令废标，与表决无关）。 -/

/-- 问“报价合理吗”：赞成 4、反对 3、全体 7。默认读法（表达意见的票数比较）、全体过半数、
旧的全员投票读法都判“成立”，与评标委员会和财政局一致。问法反过来结论随之取反。 -/
theorem n3cb09_vote :
    Deepen.Tender.majorityD 4 3 7 = some true ∧
    Deepen.Tender.majorityD 4 3 7 .fullPanel = some true ∧
    Deepen.Tender.majorityD 4 3 7 .undecided = some true ∧
    Deepen.Tender.majorityD 3 4 7 = some false := by
  decide

end RuleGauge.Real.Round3B

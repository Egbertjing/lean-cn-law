-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Policy.Green
import CnLaw.Semantics.Economic.GovernmentProcurement.Scoring

/-!
Combining the price preferences of one offer into an evaluation price.
* small/micro channel: 财库〔2020〕46号第9条, 财库〔2022〕19号第二部分
  (on the whole quote of the offer, consortium included)
* domestic product: 国办发〔2025〕34号第三部分 (on "本国产品的报价" only: the
  domestic product's own quote, or, when domestic cost reaches 80%, the total
  quote of all the supplier's products; never the service part of a services
  project that includes goods, 34号第二部分)
Both deductions are taken on the original quote and added, per the
2026-01-21 reply of the 国库司 (ccgp.gov.cn, 留言编号 7110259-6Bid), an
execution answer rather than a normative text. The green "priority treatment"
has no national size or stacking rule and is kept out of the profile.
Prices are in one integer unit; evaluation prices are scaled by 10000.
-/
namespace RuleGauge.Policy

/-- Deductions in basis points. `domesticBase` is the amount the domestic
    deduction applies to (34号第三部分 "本国产品的报价"): `none` means the whole
    quote, which is right only for a pure goods offer whose products are all
    covered (one domestic product, or several reaching the 80% cost test);
    otherwise it is `some b`, b the quote of the domestic product(s) (a goods
    item inside a services quote, the domestic item of a multi-item quote).
    A base above the quote is capped at the quote. -/
@[legal_model] structure Profile where
  sme : Nat := 0
  domestic : Nat := 0
  domesticBase : Option Nat := none
  deriving DecidableEq, Repr

@[legal_model] def Profile.total (p : Profile) : Nat := p.sme + p.domestic

/-- The part of the quote the domestic 20% is taken on. -/
@[legal_model] def Profile.base (price : Nat) (p : Profile) : Nat := min (p.domesticBase.getD price) price

/-- Total deduction × 10000: the small/micro rate on the whole quote plus the
    domestic rate on its base, both on original figures. -/
@[legal_model] def Profile.cut (price : Nat) (p : Profile) : Nat := p.sme * price + p.domestic * p.base price

/-- 46号第9条 / 34号第三部分 "用扣除后的价格参加评审": evaluation price × 10000. -/
@[legal_model] def evalScaled (price : Nat) (p : Profile) : Nat := price * 10000 - p.cut price

/-- With the whole quote as domestic base the evaluation price is the quote
    times (1 − total rate). -/
theorem evalScaled_whole (price : Nat) (p : Profile) (h : p.domesticBase = none) :
    evalScaled price p = price * (10000 - p.total) := by
  unfold evalScaled Profile.cut Profile.base Profile.total
  rw [h, Option.getD_none, Nat.min_self, Nat.mul_sub, ← Nat.add_mul,
    Nat.mul_comm (p.sme + p.domestic)]

/-- The sequential reading (multiply one discount after the other), × 10^8,
    on a whole-quote profile. Not adopted; kept to show the two readings differ. -/
@[legal_model] def sequential (price : Nat) (p : Profile) : Nat :=
  price * (10000 - p.sme) * (10000 - p.domestic)

@[legal_model] structure Result where
  evaluation : Nat
  contract : Nat
  deriving DecidableEq, Repr

/-- The deduction enters only the evaluation; the award and contract price is
    the quote (46号第9条 "用扣除后的价格参加评审"; 34号第三部分 同). -/
@[legal_model] def settle (price : Nat) (p : Profile) : Result := ⟨evalScaled price p, price⟩

theorem contract_unchanged (price : Nat) (p q : Profile) :
    (settle price p).contract = price ∧
      (settle price p).contract = (settle price q).contract := ⟨rfl, rfl⟩

theorem eval_le_quote (price : Nat) (p : Profile) : evalScaled price p ≤ price * 10000 :=
  Nat.sub_le _ _

/-- A larger total deduction never raises the evaluation price. -/
theorem eval_antitone (price : Nat) {p q : Profile} (h : p.cut price ≤ q.cut price) :
    evalScaled price q ≤ evalScaled price p := by
  unfold evalScaled; omega

theorem base_le_price (price : Nat) (p : Profile) : p.base price ≤ price :=
  Nat.min_le_right _ _

/-- The domestic deduction on a part of the quote is never larger than on the
    whole quote: the whole-quote reading always gives the lower evaluation
    price, so applying it to a mixed quote favours the bidder unlawfully. -/
theorem part_base_ge_whole (price : Nat) (p : Profile) :
    evalScaled price { p with domesticBase := none } ≤ evalScaled price p := by
  apply eval_antitone
  unfold Profile.cut Profile.base
  simp only [Option.getD_none, Nat.min_self]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.min_le_right _ _)) _

/-- Mixed contract example with a fixed services classification. a services quote of 100 whose
    domestic goods are priced 30. Domestic 20% on the goods gives 94; the
    whole-quote reading (the old model) gave 80. With 10% small/micro as well:
    100 − 10 − 6 = 84. -/
theorem domestic_part_only :
    evalScaled 100 { domestic := 2000, domesticBase := some 30 } = 94 * 10000 ∧
    evalScaled 100 { domestic := 2000 } = 80 * 10000 ∧
    evalScaled 100 { sme := 1000, domestic := 2000, domesticBase := some 30 } = 84 * 10000 := by
  decide

/-- The additive reading is never kinder to the bidder than sequential
    multiplication: it gives the lower evaluation price (whole-quote profiles). -/
theorem additive_le_sequential (price : Nat) (p : Profile) (hw : p.domesticBase = none) :
    evalScaled price p * 10000 ≤ sequential price p := by
  rw [evalScaled_whole price p hw]
  unfold sequential Profile.total
  by_cases h : p.sme + p.domestic ≤ 10000
  · obtain ⟨u, hu⟩ : ∃ u, 10000 = u + p.sme + p.domestic := ⟨10000 - p.sme - p.domestic, by omega⟩
    have e1 : 10000 - (p.sme + p.domestic) = u := by omega
    have e2 : 10000 - p.sme = u + p.domestic := by omega
    have e3 : 10000 - p.domestic = u + p.sme := by omega
    rw [e1, e2, e3, hu]
    grind
  · have : 10000 - (p.sme + p.domestic) = 0 := by omega
    simp [this]

theorem additive_lt_sequential (price : Nat) (p : Profile) (hw : p.domesticBase = none)
    (hp : 0 < price) (a : 0 < p.sme) (b : 0 < p.domestic) (h : p.total ≤ 10000) :
    evalScaled price p * 10000 < sequential price p := by
  rw [evalScaled_whole price p hw]
  unfold sequential
  unfold Profile.total at h ⊢
  obtain ⟨u, hu⟩ : ∃ u, 10000 = u + p.sme + p.domestic := ⟨10000 - p.sme - p.domestic, by omega⟩
  have e1 : 10000 - (p.sme + p.domestic) = u := by omega
  have e2 : 10000 - p.sme = u + p.domestic := by omega
  have e3 : 10000 - p.domestic = u + p.sme := by omega
  rw [e1, e2, e3, hu]
  have k : 0 < price * (p.domestic * p.sme) := Nat.mul_pos hp (Nat.mul_pos b a)
  have l : price * (u + p.domestic) * (u + p.sme) =
      price * u * (u + p.sme + p.domestic) + price * (p.domestic * p.sme) := by grind
  omega

/-- A quote of 100, small/micro 10%, domestic 20%: 70, not 72. -/
theorem seventy_not_seventy_two :
    evalScaled 100 { sme := 1000, domestic := 2000 } = 70 * 10000 ∧
    sequential 100 { sme := 1000, domestic := 2000 } = 72 * 100000000 := by decide

/-- The small/micro component of an offer under the solicitation's schedule. -/
@[legal_model] def smeComponent (sc : Schedule) (o : Offer) : Nat := grant sc (channel o)

/-- Non-duplication: whatever identities a self-supplying bidder holds, its
    small/micro deduction equals that of a plain small firm with one declaration
    (46号第9条 grants one rate; 141号第三条末句). -/
theorem multi_identity_single (sc : Schedule) (m : Marks) (p : Papers) (a : Nat)
    (h : entitled m p = true) :
    smeComponent sc (soloOffer m p a) =
      smeComponent sc (soloOffer { size := .small } { smeDeclaration := true } a) := by
  have l := (solo_full_iff m p a).mpr h
  have r := (solo_full_iff { size := .small } { smeDeclaration := true } a).mpr (by decide)
  simp [smeComponent, l, r]

/-- No offer, however many identities or partners, gets more than the full rate. -/
theorem sme_le_full (sc : Schedule) (s : RuleGauge.Fulfil.Sector) (d : Nat)
    (h : sc.valid s d = true) (o : Offer) : smeComponent sc o ≤ sc.full := by
  have lt := partner_lt_full sc s d h
  unfold smeComponent
  cases channel o <;> simp only [grant] at lt ⊢ <;> omega

/-- Counting each route would double the deduction for a small prison
    enterprise; the model gives it once. -/
theorem naive_count_doubles :
    let m : Marks := { size := .small, prison := true }
    let p : Papers := { smeDeclaration := true, prisonCertificate := true }
    (bases m p).length * 1000 = 2000 ∧
      smeComponent { full := 1000 } (soloOffer m p 1) = 1000 := by decide

/-- A lawful profile deducts at most 40% (20% small/micro + 20% domestic), so
    a positive quote keeps a positive evaluation price, whatever the domestic base. -/
theorem stack_cap (sc : Schedule) (s : RuleGauge.Fulfil.Sector) (d : Nat)
    (h : sc.valid s d = true) (o : Offer) (b : Nat) (hb : b = 0 ∨ b = 2000)
    (base : Option Nat) (price : Nat) (hp : 0 < price) :
    (Profile.total { sme := smeComponent sc o, domestic := b }) ≤ 4000 ∧
      0 < evalScaled price { sme := smeComponent sc o, domestic := b, domesticBase := base } := by
  have c := grant_le_cap sc s d h (channel o)
  have t : (Profile.total { sme := smeComponent sc o, domestic := b }) ≤ 4000 := by
    simp only [Profile.total, smeComponent]
    omega
  refine ⟨t, ?_⟩
  let p : Profile := { sme := smeComponent sc o, domestic := b, domesticBase := base }
  have hb' : b ≤ 2000 := by omega
  have h1 : p.domestic * p.base price ≤ 2000 * price :=
    Nat.le_trans (Nat.mul_le_mul_left _ (base_le_price price p)) (Nat.mul_le_mul_right _ hb')
  have h2 : p.sme * price ≤ 2000 * price := Nat.mul_le_mul_right _ c
  show 0 < price * 10000 - (p.sme * price + p.domestic * p.base price)
  omega

/-- The scaled evaluation price agrees with `Scoring.adjusted` (which stores
    the percentage-scaled price) on a single integer-percent SME deduction. -/
theorem scaled_matches_adjusted (d : Nat) (x : RuleGauge.Bid) (hd : d ≤ 100) :
    evalScaled x.price { sme := if x.sme then 100 * d else 0 } =
      100 * RuleGauge.adjusted d x := by
  rw [evalScaled_whole _ _ rfl]
  unfold Profile.total RuleGauge.adjusted
  cases x.sme
  · simp only [Bool.false_eq_true, ite_false, Nat.add_zero, Nat.sub_zero]
    rw [show (10000 : Nat) = 100 * 100 from rfl, Nat.mul_left_comm]
  · simp only [ite_true, Nat.add_zero]
    rw [show 10000 - 100 * d = 100 * (100 - d) by omega, Nat.mul_left_comm]

end RuleGauge.Policy

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Policy.Stack

@[legal_model] def ruleGB2534003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gb2534" "国务院办公厅关于在政府采购中实施本国产品标准及相关政策的通知", "2026-01-01", 3, "第三部分"⟩,
      "三、对本国产品的支持政策政府采购活动中既有本国产品又有非本国产品参与竞争的，依法对本国产品给予价格评审优惠，对本国产品的报价给予20%的价格扣除，用扣除后的价格参与评审。当采购项目或者采购包中含有多种产品，供应商为该采购项目或者采购包提供的符合本国产品标准的产品成本之和占该供应商提供的全部产品成本之和的比例达到80%以上时，依法对该供应商提供的全部产品给予价格评审优惠，即对该供应商提供的全部产品的总报价给予20%的价格扣除，用扣除后的价格参与评审。"⟩
    methods := [.literal, .systematic]
    conclusion := "混合竞争时对本国产品报价扣20%、无本国产品不扣、多产品成本80%以上对全部产品总报价扣、服务项目只扣其中本国货物部分、与小微叠加按原始报价相加"
    scopeNote := "仅剩判断：各产品是否属本国产品（见GB2534-001）、产品成本数据；有本国产品但成本未达80%时第二款未规定(第一款可读作逐项扣)，默认不扣除（律师清单第34条），Below80.undecided 记未规定；叠加口径依2026-01-21国库司答复(非规范性文件)"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 9, "条文"⟩,
      "对于经主管预算单位统筹后未预留份额专门面向中小企业采购的采购项目，以及预留份额项目中的非预留部分采购包，采购人、采购代理机构应当对符合本办法规定的小微企业报价给予6%—10%（工程项目为3%—5%）的扣除，用扣除后的价格参加评审。适用招标投标法的政府采购工程建设项目，采用综合评估法但未采用低价优先法计算价格分的，评标时应当在采用原报价进行评分的基础上增加其价格得分的3%—5%作为其价格分。接受大中型企业与小微企业组成联合体或者允许大中型企业向一家或者多家小微企业分包的采购项目，对于联合协议或者分包意向协议约定小微企业的合同份额占到合同总金额30%以上的，采购人、采购代理机构应当对联合体或者大中型企业的报价给予2%-3%（工程项目为1%—2%）的扣除，用扣除后的价格参加评审。适用招标投标法的政府采购工程建设项目，采用综合评估法但未采用低价优先法计算价格分的，评标时应当在采用原报价进行评分的基础上增加其价格得分的1%—2%作为其价格分。组成联合体或者接受分包的小微企业与联合体内其他企业、分包企业之间存在直接控股、管理关系的，不享受价格扣除优惠政策。价格扣除比例或者价格分加分比例对小型企业和微型企业同等对待，不作区分。具体采购项目的价格扣除比例或者价格分加分比例，由采购人根据采购标的相关行业平均利润率、市场竞争状况等，在本办法规定的幅度内确定。"⟩, .companionNorm, "非预留价格扣除两档、联合档须有大中型企业一方（联合体有大中型成员；分包须由大中型企业作为投标人向小微企业分包，小微企业向上分包或全小微成员联合体不得联合档）、联合体分包30%份额门槛、控股管理排除、小型微型同等(第三款)、采购人在幅度内定比例、扣后价只用于评审；2021-01-01施行日前公告的不适用"⟩] }
  (
    @RuleGauge.Policy.Profile.total,
    @RuleGauge.Policy.Profile.base,
    @RuleGauge.Policy.Profile.cut,
    @RuleGauge.Policy.sequential)

@[legal_model] def ruleCK2046009 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 9, "条文"⟩,
      "对于经主管预算单位统筹后未预留份额专门面向中小企业采购的采购项目，以及预留份额项目中的非预留部分采购包，采购人、采购代理机构应当对符合本办法规定的小微企业报价给予6%—10%（工程项目为3%—5%）的扣除，用扣除后的价格参加评审。适用招标投标法的政府采购工程建设项目，采用综合评估法但未采用低价优先法计算价格分的，评标时应当在采用原报价进行评分的基础上增加其价格得分的3%—5%作为其价格分。接受大中型企业与小微企业组成联合体或者允许大中型企业向一家或者多家小微企业分包的采购项目，对于联合协议或者分包意向协议约定小微企业的合同份额占到合同总金额30%以上的，采购人、采购代理机构应当对联合体或者大中型企业的报价给予2%-3%（工程项目为1%—2%）的扣除，用扣除后的价格参加评审。适用招标投标法的政府采购工程建设项目，采用综合评估法但未采用低价优先法计算价格分的，评标时应当在采用原报价进行评分的基础上增加其价格得分的1%—2%作为其价格分。组成联合体或者接受分包的小微企业与联合体内其他企业、分包企业之间存在直接控股、管理关系的，不享受价格扣除优惠政策。价格扣除比例或者价格分加分比例对小型企业和微型企业同等对待，不作区分。具体采购项目的价格扣除比例或者价格分加分比例，由采购人根据采购标的相关行业平均利润率、市场竞争状况等，在本办法规定的幅度内确定。"⟩
    methods := [.literal, .systematic]
    conclusion := "非预留价格扣除两档、联合档须有大中型企业一方（联合体有大中型成员；分包须由大中型企业作为投标人向小微企业分包，小微企业向上分包或全小微成员联合体不得联合档）、联合体分包30%份额门槛、控股管理排除、小型微型同等(第三款)、采购人在幅度内定比例、扣后价只用于评审；2021-01-01施行日前公告的不适用"
    scopeNote := "仅剩判断：成员是否属“大中型企业”（境外设立或落入第2条但书的企业模型一并按非小微处理，未单列）、分包报价中谁是投标人（模型约定 parts 第一项为投标人）；具体比例依行业平均利润率、市场竞争状况在幅度内确定（裁量）；工程价格分加分后可超过价格分满分，原文未设上限(points_can_exceed_full)"
    supporting := [
      ⟨⟨⟨.pending "procurement-gb2534" "国务院办公厅关于在政府采购中实施本国产品标准及相关政策的通知", "2026-01-01", 3, "第三部分"⟩,
      "三、对本国产品的支持政策政府采购活动中既有本国产品又有非本国产品参与竞争的，依法对本国产品给予价格评审优惠，对本国产品的报价给予20%的价格扣除，用扣除后的价格参与评审。当采购项目或者采购包中含有多种产品，供应商为该采购项目或者采购包提供的符合本国产品标准的产品成本之和占该供应商提供的全部产品成本之和的比例达到80%以上时，依法对该供应商提供的全部产品给予价格评审优惠，即对该供应商提供的全部产品的总报价给予20%的价格扣除，用扣除后的价格参与评审。"⟩, .companionNorm, "混合竞争时对本国产品报价扣20%、无本国产品不扣、多产品成本80%以上对全部产品总报价扣、服务项目只扣其中本国货物部分、与小微叠加按原始报价相加"⟩] }
  (
    @RuleGauge.Policy.evalScaled,
    @RuleGauge.Policy.settle)

@[legal_model] def ruleCK1468002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck1468" "财政部司法部关于政府采购支持监狱企业发展有关问题的通知", "2014-06-10", 2, "第二部分"⟩,
      "二、在政府采购活动中，监狱企业视同小型、微型企业，享受预留份额、评审中价格扣除等政府采购促进中小企业发展的政府采购政策。向监狱企业采购的金额，计入面向中小企业采购的统计数据。"⟩
    methods := [.literal, .systematic]
    conclusion := "监狱企业视同小微享受价格扣除；模型只扣一次(类推141号第三条)；采购金额计入面向中小企业统计且一份合同只计一次"
    scopeNote := "仅剩判断：是否属监狱企业（见CK1468-001）；68号本条没有不重复享受的规定(141号有)，模型只扣一次(prison_overlap_silent)"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck17141" "关于促进残疾人就业政府采购政策的通知", "2017-10-01", 3, "第三部分"⟩,
      "三、在政府采购活动中，残疾人福利性单位视同小型、微型企业，享受预留份额、评审中价格扣除等促进中小企业发展的政府采购政策。向残疾人福利性单位采购的金额，计入面向中小企业采购的统计数据。残疾人福利性单位属于小型、微型企业的，不重复享受政策。"⟩, .companionNorm, "视同小微享受价格扣除且属小微的不重复享受；采购金额计入面向中小企业统计且一份合同只计一次"⟩] }
  @RuleGauge.Policy.smeComponent

end RuleGauge.Sources.Policy.Stack

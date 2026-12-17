-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Policy.Rank
import CnLaw.Semantics.Economic.GovernmentProcurement.LowPrice

/-!
Joint between the price preferences and the abnormally-low-price review of
财库〔2026〕2号 as modelled in `LowPrice` (which reads original quotes).
The 2号 text speaks of "投标（响应）报价" and says nothing about policy
deductions; 46号第9条 says the deducted price "参加评审". Which price the review
uses is therefore not settled by the national texts; the project follows the
original-quote reading. This file proves that reading is
stable under every policy profile and shows that the other reading gives a
different verdict.
-/
namespace RuleGauge.Policy

open RuleGauge.Audit

/-- The review sees the original quote. `sme` is carried only as a label. -/
@[legal_model] def Entry.toSubmission (e : Entry) (expert : Bool := false) (review : Nat := 0) : Submission :=
  { bid := ⟨e.id, 0, e.price, e.quality, decide (0 < e.profile.sme)⟩,
    expert := expert, review := review }

@[legal_model] def quotes (pool : List Entry) : List Nat := pool.map (·.price)

@[legal_model] def reprofile (g : Entry → Profile) (e : Entry) : Entry := { e with profile := g e }

theorem quotes_reprofile (g : Entry → Profile) (pool : List Entry) :
    quotes (pool.map (reprofile g)) = quotes pool := by
  simp [quotes, reprofile, Function.comp_def]

/-- Any change of anyone's deductions leaves the review flags unchanged. -/
theorem flags_ignore_profiles (r : Standards) (g : Entry → Profile) (pool : List Entry)
    (e : Entry) (ex : Bool) (rv : Nat) :
    flags r (facts r (quotes (pool.map (reprofile g)))) ((reprofile g e).toSubmission ex rv) =
      flags r (facts r (quotes pool)) (e.toSubmission ex rv) := by
  rw [quotes_reprofile]
  exact flag_depends_only_on_price_and_expert _ _ _ _ rfl rfl

/-- So the verdict (cleared / pending / excluded) is unchanged as well. -/
theorem verdict_ignores_profiles (r : Standards) (g : Entry → Profile) (pool : List Entry)
    (e : Entry) (ex : Bool) (rv : Nat) :
    classify r (facts r (quotes (pool.map (reprofile g)))) ((reprofile g e).toSubmission ex rv) =
      classify r (facts r (quotes pool)) (e.toSubmission ex rv) := by
  have f := flags_ignore_profiles r g pool e ex rv
  unfold classify
  rw [f]
  rfl

/-- A deduction never changes the contract price, and the review never sees
    the deduction: the two price columns stay separate end to end. -/
theorem two_columns (r : Standards) (pool : List Entry) (e : Entry) (p : Profile) (ex : Bool) :
    (settle e.price p).contract = e.price ∧
    flags r (facts r (quotes pool)) ((reprofile (fun _ => p) e).toSubmission ex) =
      flags r (facts r (quotes pool)) (e.toSubmission ex) :=
  ⟨rfl, flag_depends_only_on_price_and_expert _ _ _ _ rfl rfl⟩

/-- The other reading is not harmless. Quotes 100, 130, 200 with budget 200;
    the first bidder holds 20% small/micro + 20% domestic (evaluation 60).
    On original quotes no numeric test fires; on evaluation prices the
    second-lowest test (60 < 50% × 130) fires. -/
theorem deducted_reading_flags :
    let r : Standards := { budget := 200, limit := 0 }
    let x : Entry := ⟨1, 0, 100, { sme := 2000, domestic := 2000 }⟩
    x.ev = 60 * 10000 ∧
    (flags r (facts r [100, 130, 200]) (x.toSubmission)).code = 0 ∧
    (flags r (facts r [60, 130, 200]) { bid := ⟨1, 0, 60, 0, true⟩ }).code ≠ 0 := by
  decide

end RuleGauge.Policy

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Policy.Bridge

@[legal_model] def ruleMOF87055 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 55, "条文"⟩,
      "综合评分法，是指投标文件满足招标文件全部实质性要求，且按照评审因素的量化指标评审得分最高的投标人为中标候选人的评标方法。评审因素的设定应当与投标人所提供货物服务的质量相关，包括投标报价、技术或者服务水平、履约能力、售后服务等。资格条件不得作为评审因素。评审因素应当在招标文件中规定。评审因素应当细化和量化，且与相应的商务条件和采购需求对应。商务条件和采购需求指标有区间规定的，评审因素应当量化到相应区间，并设置各区间对应的不同分值。评标时，评标委员会各成员应当独立对每个投标人的投标文件进行评价，并汇总每个投标人的得分。货物项目的价格分值占总分值的比重不得低于30%；服务项目的价格分值占总分值的比重不得低于10%。执行国家统一定价标准和采用固定价格采购的项目，其价格不列为评审因素。价格分应当采用低价优先法计算，即满足招标文件要求且投标价格最低的投标报价为评标基准价，其价格分为满分。其他投标人的价格分统一按照下列公式计算：投标报价得分=(评标基准价／投标报价)×100评标总得分＝F1×A1＋F2×A2＋……＋Fn×AnF1、F2……Fn分别为各项评审因素的得分；A1、A2、……An分别为各项评审因素所占的权重(A1＋A2＋……＋An＝1)。评标过程中，不得去掉报价中的最高报价和最低报价。因落实政府采购政策进行价格调整的，以调整后的价格计算评标基准价和投标报价。"⟩
    methods := [.literal, .systematic]
    conclusion := "价格分=基准价/报价×价格权重，基准价取审查后有效投标中调整后最低价，用政策调整后价格；货物权重不低于30服务不低于10；固定价不计价格分"
    scopeNote := "仅剩判断：评审因素是否\"与质量相关\"、是否\"细化和量化\"、是否与商务条件和采购需求\"对应\"；专家独立评分外置；固定价另轨"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 9, "条文"⟩,
      "对于经主管预算单位统筹后未预留份额专门面向中小企业采购的采购项目，以及预留份额项目中的非预留部分采购包，采购人、采购代理机构应当对符合本办法规定的小微企业报价给予6%—10%（工程项目为3%—5%）的扣除，用扣除后的价格参加评审。适用招标投标法的政府采购工程建设项目，采用综合评估法但未采用低价优先法计算价格分的，评标时应当在采用原报价进行评分的基础上增加其价格得分的3%—5%作为其价格分。接受大中型企业与小微企业组成联合体或者允许大中型企业向一家或者多家小微企业分包的采购项目，对于联合协议或者分包意向协议约定小微企业的合同份额占到合同总金额30%以上的，采购人、采购代理机构应当对联合体或者大中型企业的报价给予2%-3%（工程项目为1%—2%）的扣除，用扣除后的价格参加评审。适用招标投标法的政府采购工程建设项目，采用综合评估法但未采用低价优先法计算价格分的，评标时应当在采用原报价进行评分的基础上增加其价格得分的1%—2%作为其价格分。组成联合体或者接受分包的小微企业与联合体内其他企业、分包企业之间存在直接控股、管理关系的，不享受价格扣除优惠政策。价格扣除比例或者价格分加分比例对小型企业和微型企业同等对待，不作区分。具体采购项目的价格扣除比例或者价格分加分比例，由采购人根据采购标的相关行业平均利润率、市场竞争状况等，在本办法规定的幅度内确定。"⟩, .companionNorm, "非预留价格扣除两档、联合档须有大中型企业一方（联合体有大中型成员；分包须由大中型企业作为投标人向小微企业分包，小微企业向上分包或全小微成员联合体不得联合档）、联合体分包30%份额门槛、控股管理排除、小型微型同等(第三款)、采购人在幅度内定比例、扣后价只用于评审；2021-01-01施行日前公告的不适用"⟩] }
  (
    @RuleGauge.Policy.Entry.toSubmission,
    @RuleGauge.Policy.quotes,
    @RuleGauge.Policy.reprofile)

end RuleGauge.Sources.Policy.Bridge

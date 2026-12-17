-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Policy.Identity

/-!
Price-deduction bands for the small/micro channels, in basis points
(100 = 1%), so that a solicitation may fix a non-integer percentage.
Sources: 财库〔2020〕46号第9条、第12条第三项; 财库〔2022〕19号第二部分及末段.
The engineering price-points variant of 第9条 (招标投标法 projects scored by
综合评估法) adds to the price score and is not an evaluation price; it stays
in `Fulfil.benefitRange` as `pricePoints`.
-/
namespace RuleGauge.Policy

open RuleGauge.Fulfil (Sector)

@[legal_model] structure Band where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Version where | y2020 | y2022
  deriving DecidableEq, Repr

/-- 19号第二部分末句：货物服务项目自2022年7月1日（执行日，见末段）起发布采购公告
    或发出采购邀请的，适用新幅度；工程仍按46号。`announced` is yyyymmdd of the
    announcement or invitation, not of evaluation. -/
@[legal_model] def version (s : Sector) (announced : Nat) : Version :=
  if s != .works && 20220701 ≤ announced then .y2022 else .y2020

/-- 46号第9条第一、二款（y2020）与19号第二部分（y2022）的幅度。 -/
@[legal_model] def band : Version → Sector → Channel → Option Band
  | _, _, .none => none
  | _, .works, .full => some ⟨300, 500⟩
  | _, .works, .partner => some ⟨100, 200⟩
  | .y2020, _, .full => some ⟨600, 1000⟩
  | .y2020, _, .partner => some ⟨200, 300⟩
  | .y2022, _, .full => some ⟨1000, 2000⟩
  | .y2022, _, .partner => some ⟨400, 600⟩

@[legal_model] def inBand : Option Band → Nat → Bool
  | some b, r => decide (b.lo ≤ r ∧ r ≤ b.hi)
  | none, _ => false

/-- 46号第9条末款、第12条第三项：采购人在幅度内确定具体比例并写入采购文件。
    One rate per channel; small and micro are not distinguished (第9条第三款),
    which is why no `Size` appears here. `partnerUsed` is false when the
    solicitation neither accepts consortia nor allows subcontracting. -/
@[legal_model] structure Schedule where
  full : Nat
  partner : Nat := 0
  partnerUsed : Bool := false
  deriving DecidableEq, Repr

/-- Lawful rates for a solicitation announced on `announced` (yyyymmdd).
    46号 applies from its 施行日 2021-01-01 (第25条, which also repealed 181号);
    earlier announcements fall under the old 办法, not modelled here, so no
    schedule is valid for them (the same dates give `versionReview` in
    `Fulfil.benefitRange`). -/
@[legal_model] def Schedule.valid (sc : Schedule) (s : Sector) (announced : Nat) : Bool :=
  let v := version s announced
  decide (20210101 ≤ announced) && inBand (band v s .full) sc.full &&
    (if sc.partnerUsed then inBand (band v s .partner) sc.partner else sc.partner == 0)

/-- The deduction an offer receives: the document's rate for its channel. -/
@[legal_model] def grant (sc : Schedule) : Channel → Nat
  | .full => sc.full
  | .partner => sc.partner
  | .none => 0

/-- Only 10% is lawful under both the 2020 and the 2022 band for goods or
    services. Any other rate drafted under one version is out of range under
    the other. -/
theorem overlap_only_at_ten (s : Sector) (hs : s ≠ .works) (r : Nat) :
    (inBand (band .y2020 s .full) r = true ∧ inBand (band .y2022 s .full) r = true) ↔
      r = 1000 := by
  cases s <;> simp_all [band, inBand] <;> omega

theorem partner_versions_disjoint (s : Sector) (hs : s ≠ .works) (r : Nat) :
    ¬ (inBand (band .y2020 s .partner) r = true ∧ inBand (band .y2022 s .partner) r = true) := by
  cases s <;> simp_all [band, inBand] <;> omega

/-- Before 46号 took effect no schedule is valid: the 2020 bands are not
    applied to announcements under the repealed 181号. -/
theorem pre_effective_invalid (sc : Schedule) (s : Sector) (d : Nat) (h : d < 20210101) :
    sc.valid s d = false := by
  simp [Schedule.valid, Nat.not_le.mpr h]

/-- Counter-check of the lower bound: before the fix a 4% works rate announced
    on 2020-12-31 was accepted under 46号; now only from 2021-01-01. -/
theorem effective_boundary :
    Schedule.valid { full := 400 } .works 20201231 = false ∧
    Schedule.valid { full := 400 } .works 20210101 = true ∧
    Schedule.valid { full := 800 } .goods 20201231 = false := by decide

/-- A stale 8% clause is lawful one day and unlawful the next. -/
theorem stale_rate :
    Schedule.valid { full := 800 } .goods 20220630 = true ∧
    Schedule.valid { full := 800 } .goods 20220701 = false ∧
    Schedule.valid { full := 800 } .works 20220701 = false ∧
    Schedule.valid { full := 400 } .works 20250101 = true := by decide

theorem works_unchanged (d : Nat) (c : Channel) :
    band (version .works d) .works c = band .y2020 .works c := by
  cases c <;> simp [band]

theorem bands_separated (v : Version) (s : Sector) :
    ∃ f q, band v s .full = some f ∧ band v s .partner = some q ∧
      q.hi < f.lo ∧ f.hi ≤ 2000 := by
  cases v <;> cases s <;> exact ⟨_, _, rfl, rfl, by decide, by decide⟩

/-- Within every version and sector the partner rate is strictly below the
    full rate. Replacing the last large partner by a small one is a jump,
    not a continuous change in share. -/
theorem partner_lt_full (sc : Schedule) (s : Sector) (d : Nat)
    (h : sc.valid s d = true) : grant sc .partner < grant sc .full := by
  simp only [Schedule.valid, Bool.and_eq_true] at h
  obtain ⟨⟨_, f⟩, p⟩ := h
  generalize version s d = v at f p
  obtain ⟨F, Q, hF, hQ, sep, _⟩ := bands_separated v s
  rw [hF] at f
  simp only [inBand, decide_eq_true_eq] at f
  cases hp : sc.partnerUsed <;> simp only [hp, ite_true, ite_false, Bool.false_eq_true] at p
  · simp only [beq_iff_eq] at p
    simp only [grant, p]
    omega
  · rw [hQ] at p
    simp only [inBand, decide_eq_true_eq] at p
    simp only [grant]
    omega

/-- Every valid rate is at most 20%, so a single SME deduction never exceeds
    2000 bp. -/
theorem grant_le_cap (sc : Schedule) (s : Sector) (d : Nat)
    (h : sc.valid s d = true) (c : Channel) : grant sc c ≤ 2000 := by
  simp only [Schedule.valid, Bool.and_eq_true] at h
  obtain ⟨⟨_, f⟩, p⟩ := h
  generalize version s d = v at f p
  obtain ⟨F, Q, hF, hQ, sep, cap⟩ := bands_separated v s
  rw [hF] at f
  simp only [inBand, decide_eq_true_eq] at f
  cases c
  · simp [grant]
  · simp only [grant]; omega
  · cases hp : sc.partnerUsed <;> simp only [hp, ite_true, ite_false, Bool.false_eq_true] at p
    · simp only [beq_iff_eq] at p
      simp [grant, p]
    · rw [hQ] at p
      simp only [inBand, decide_eq_true_eq] at p
      simp only [grant]
      omega

set_option linter.unusedSimpArgs false in
/-- Agreement with the percentage table of `Fulfil.benefitRange` on the dates
    that module resolves, for goods and services, both channels.
    The shared simp list serves both date branches, so some entries are unused in one. -/
theorem band_matches_fulfil (s : Sector) (hs : s ≠ .works) (d : Nat)
    (lo : 20210101 ≤ d) (hi : d ≤ 20261231) (p : Bool) :
    ∃ a b, RuleGauge.Fulfil.benefitRange s d false true p false =
        .priceDeduction a b ∧
      band (version s d) s (if p then .partner else .full) = some ⟨100 * a, 100 * b⟩ := by
  have l1 : ¬ d < 20210101 := by omega
  have l2 : ¬ d > 20261231 := by omega
  by_cases n : d < 20220701
  · have n' : ¬ 20220701 ≤ d := by omega
    cases s <;> cases p <;>
      simp only [RuleGauge.Fulfil.benefitRange, version, band, l1, l2, n, n', Bool.or_eq_true,
        decide_eq_true_eq, or_self, ite_false, ite_true, Bool.false_eq_true] <;>
      first | exact absurd rfl hs | exact ⟨_, _, rfl, rfl⟩
  · have n' : 20220701 ≤ d := by omega
    cases s <;> cases p <;>
      simp only [RuleGauge.Fulfil.benefitRange, version, band, l1, l2, n, n', Bool.or_eq_true,
        decide_eq_true_eq, or_self, ite_false, ite_true, Bool.false_eq_true] <;>
      first | exact absurd rfl hs | exact ⟨_, _, rfl, rfl⟩

end RuleGauge.Policy

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Policy.Rate

@[legal_model] def ruleCK2046025 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 25, "条文"⟩,
      "本办法自2021年1月1日起施行。"⟩
    methods := [.literal, .systematic]
    conclusion := "2021-01-01施行并废止181号；46号与19号价格扣除幅度均无截止日；2012-01-01至2020-12-31公告项目按181号第五条6%-10%（应当）、第六条联合体2%-3%（“可给予”，接受联合体而不给联合体扣除也合法；46号第9条第二款改为“应当”）"
    scopeNote := "仅剩判断：按哪一日期划分新旧办法（46号第二十五条、181号第十八条只写施行日，模型取公告或邀请日）、181号第五条“对小型和微型企业产品的价格”扣除是否只及报价中的小微产品部分（模型按整份报价、全部小微时扣除）、第六条第三款投资关系的认定、货物所用商标是否属大型企业；181号原文 https://www.ccgp.gov.cn/zcfg/mof/201310/t20131029_3587673.shtml 2012-01-01施行，46号第二十五条自2021-01-01废止；2012-01-01前公告返回待核（不属本行）"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck2219" "财政部关于进一步加大政府采购支持中小企业力度的通知", "2022-07-01", 2, "第二部分"⟩,
      "二、调整对小微企业的价格评审优惠幅度。货物服务采购项目给予小微企业的价格扣除优惠，由财库〔2020〕46号文件规定的6%—10%提高至10%—20%。大中型企业与小微企业组成联合体或者大中型企业向小微企业分包的，评审优惠幅度由2%—3%提高至4%—6%。政府采购工程的价格评审优惠按照财库〔2020〕46号文件的规定执行。自本通知执行之日起发布采购公告或者发出采购邀请的货物服务采购项目，按照本通知规定的评审优惠幅度执行。"⟩, .companionNorm, "货物服务扣除提至10%-20%和4%-6%、工程仍按46号、按公告或邀请日适用"⟩,
      ⟨⟨⟨.pending "procurement-ck2219" "财政部关于进一步加大政府采购支持中小企业力度的通知", "2022-07-01", 4, "施行段"⟩,
      "本通知自2022年7月1日起执行。"⟩, .companionNorm, "2022-07-01起执行"⟩] }
  @RuleGauge.Policy.version

@[legal_model] def ruleCK2046009 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 9, "条文"⟩,
      "对于经主管预算单位统筹后未预留份额专门面向中小企业采购的采购项目，以及预留份额项目中的非预留部分采购包，采购人、采购代理机构应当对符合本办法规定的小微企业报价给予6%—10%（工程项目为3%—5%）的扣除，用扣除后的价格参加评审。适用招标投标法的政府采购工程建设项目，采用综合评估法但未采用低价优先法计算价格分的，评标时应当在采用原报价进行评分的基础上增加其价格得分的3%—5%作为其价格分。接受大中型企业与小微企业组成联合体或者允许大中型企业向一家或者多家小微企业分包的采购项目，对于联合协议或者分包意向协议约定小微企业的合同份额占到合同总金额30%以上的，采购人、采购代理机构应当对联合体或者大中型企业的报价给予2%-3%（工程项目为1%—2%）的扣除，用扣除后的价格参加评审。适用招标投标法的政府采购工程建设项目，采用综合评估法但未采用低价优先法计算价格分的，评标时应当在采用原报价进行评分的基础上增加其价格得分的1%—2%作为其价格分。组成联合体或者接受分包的小微企业与联合体内其他企业、分包企业之间存在直接控股、管理关系的，不享受价格扣除优惠政策。价格扣除比例或者价格分加分比例对小型企业和微型企业同等对待，不作区分。具体采购项目的价格扣除比例或者价格分加分比例，由采购人根据采购标的相关行业平均利润率、市场竞争状况等，在本办法规定的幅度内确定。"⟩
    methods := [.literal, .systematic]
    conclusion := "非预留价格扣除两档、联合档须有大中型企业一方（联合体有大中型成员；分包须由大中型企业作为投标人向小微企业分包，小微企业向上分包或全小微成员联合体不得联合档）、联合体分包30%份额门槛、控股管理排除、小型微型同等(第三款)、采购人在幅度内定比例、扣后价只用于评审；2021-01-01施行日前公告的不适用"
    scopeNote := "仅剩判断：成员是否属“大中型企业”（境外设立或落入第2条但书的企业模型一并按非小微处理，未单列）、分包报价中谁是投标人（模型约定 parts 第一项为投标人）；具体比例依行业平均利润率、市场竞争状况在幅度内确定（裁量）；工程价格分加分后可超过价格分满分，原文未设上限(points_can_exceed_full)"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck2219" "财政部关于进一步加大政府采购支持中小企业力度的通知", "2022-07-01", 2, "第二部分"⟩,
      "二、调整对小微企业的价格评审优惠幅度。货物服务采购项目给予小微企业的价格扣除优惠，由财库〔2020〕46号文件规定的6%—10%提高至10%—20%。大中型企业与小微企业组成联合体或者大中型企业向小微企业分包的，评审优惠幅度由2%—3%提高至4%—6%。政府采购工程的价格评审优惠按照财库〔2020〕46号文件的规定执行。自本通知执行之日起发布采购公告或者发出采购邀请的货物服务采购项目，按照本通知规定的评审优惠幅度执行。"⟩, .companionNorm, "货物服务扣除提至10%-20%和4%-6%、工程仍按46号、按公告或邀请日适用"⟩] }
  (
    @RuleGauge.Policy.band,
    @RuleGauge.Policy.grant)

@[legal_model] def ruleCK2219002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2219" "财政部关于进一步加大政府采购支持中小企业力度的通知", "2022-07-01", 2, "第二部分"⟩,
      "二、调整对小微企业的价格评审优惠幅度。货物服务采购项目给予小微企业的价格扣除优惠，由财库〔2020〕46号文件规定的6%—10%提高至10%—20%。大中型企业与小微企业组成联合体或者大中型企业向小微企业分包的，评审优惠幅度由2%—3%提高至4%—6%。政府采购工程的价格评审优惠按照财库〔2020〕46号文件的规定执行。自本通知执行之日起发布采购公告或者发出采购邀请的货物服务采购项目，按照本通知规定的评审优惠幅度执行。"⟩
    methods := [.literal, .systematic]
    conclusion := "货物服务扣除提至10%-20%和4%-6%、工程仍按46号、按公告或邀请日适用"
    scopeNote := "全条。适用范围及事实输入按本模块的前提核定。" }
  @RuleGauge.Policy.inBand

@[legal_model] def ruleCK2046012 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 12, "条文"⟩,
      "采购项目涉及中小企业采购的，采购文件应当明确以下内容：（一）预留份额的采购项目或者采购包，明确该项目或相关采购包专门面向中小企业采购，以及相关标的及预算金额；（二）要求以联合体形式参加或者合同分包的，明确联合协议或者分包意向协议中中小企业合同金额应当达到的比例，并作为供应商资格条件；（三）非预留份额的采购项目或者采购包，明确有关价格扣除比例或者价格分加分比例；（四）规定依据本办法规定享受扶持政策获得政府采购合同的，小微企业不得将合同分包给大中型企业，中型企业不得将合同分包给大型企业；（五）采购人认为具备相关条件的，明确对中小企业在资金支付期限、预付款比例等方面的优惠措施；（六）明确采购标的对应的中小企业划分标准所属行业；（七）法律法规和省级以上人民政府财政部门规定的其他事项。"⟩
    methods := [.literal, .systematic]
    conclusion := "文件须写明预留、份额比例、扣除比例、禁止向上分包与所属行业"
    scopeNote := "仅剩判断：第五项采购人是否认为具备在资金支付期限、预付款比例等方面给予优惠的条件；第七项为法律法规和省级以上财政部门规定的其他事项，内容不在本文"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck2219" "财政部关于进一步加大政府采购支持中小企业力度的通知", "2022-07-01", 2, "第二部分"⟩,
      "二、调整对小微企业的价格评审优惠幅度。货物服务采购项目给予小微企业的价格扣除优惠，由财库〔2020〕46号文件规定的6%—10%提高至10%—20%。大中型企业与小微企业组成联合体或者大中型企业向小微企业分包的，评审优惠幅度由2%—3%提高至4%—6%。政府采购工程的价格评审优惠按照财库〔2020〕46号文件的规定执行。自本通知执行之日起发布采购公告或者发出采购邀请的货物服务采购项目，按照本通知规定的评审优惠幅度执行。"⟩, .companionNorm, "货物服务扣除提至10%-20%和4%-6%、工程仍按46号、按公告或邀请日适用"⟩] }
  @RuleGauge.Policy.Schedule.valid

end RuleGauge.Sources.Policy.Rate

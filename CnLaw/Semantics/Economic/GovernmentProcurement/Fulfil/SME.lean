-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.Contract

/-! National SME baseline: 财库〔2020〕46号 (2021-01-01 施行), 财库〔2022〕19号
    (2022-07-01 执行), and for the works reservation the extensions in
    发改体改〔2023〕1054号第8条 and 国办发〔2024〕33号四(二)1 (`worksFloor`).
    Absolute thresholds use fen, not yuan. Inputs resolve the applicable law and
    time period before percentages are combined. Only the works 40% is
    time-limited; the goods/services reservation and all price ranges have no
    end date. -/
namespace RuleGauge.Fulfil

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Size where | large | medium | small | micro
  deriving DecidableEq, Repr, BEq
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Sector where | goods | services | works
  deriving DecidableEq, Repr, BEq

@[legal_model] def smallOrMicro : Size → Bool
  | .small | .micro => true
  | _ => false

@[legal_model] def eligibleSize (size : Size) (domestic sameHead controlledByLarge : Bool) :=
  domestic && size != .large && !sameHead && !controlledByLarge

@[legal_model] def policyApplies (foreignAid specialQualification : Bool)
    (dateKey : Nat) := !foreignAid && !specialQualification && decide (20210101 ≤ dateKey)

@[legal_model] structure Supply where
  sector : Sector
  size : Size
  eligible : Bool
  makerAndMark : Bool
  contractor : Bool
  employeesUnderContract : Bool
  deriving Repr, DecidableEq

@[legal_model] def Supply.qualifies (t : Supply) :=
  t.eligible && t.size != .large &&
  match t.sector with
  | .goods => t.makerAndMark
  | .works => t.contractor
  | .services => t.employeesUnderContract

@[legal_model] def eligibleBundle (items : List Supply) (microTier : Bool) :=
  !items.isEmpty && items.all (fun i => i.qualifies && (!microTier || smallOrMicro i.size))

theorem mixed_goods_no_micro (items : List Supply) (item : Supply)
    (member : item ∈ items) (medium : item.size = .medium) :
    eligibleBundle items true = false := by
  cases e : eligibleBundle items true with
  | false => rfl
  | true =>
    simp only [eligibleBundle, Bool.and_eq_true, List.all_eq_true] at e
    have h := (e.2 item member).2
    simp [smallOrMicro,medium] at h

@[legal_model] def teamTier (members : List Size) (allEligible : Bool) : Option Size :=
  if !allEligible || members.isEmpty || members.contains .large then none
  else if members.all smallOrMicro then some .small else some .medium

@[legal_model] def neutralSME (scaleGate scaleScoring ownershipBias yearsBias : Bool) :=
  !(scaleGate || scaleScoring || ownershipBias || yearsBias)

@[legal_model] def reservationException (nonEnterprise irreplaceable supplyRisk framework provincial : Bool) :=
  nonEnterprise || irreplaceable || supplyRisk || framework || provincial

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Reservation where
  | outside | exempt | exclusive | aggregate (floorPct : Nat) | checkVersion
  deriving DecidableEq, Repr, BEq

@[legal_model] def exclusiveCapFen : Sector → Nat
  | .works => 400000000
  | _ => 200000000

/-- 2024-01-01 至 2024-07-03 工程项目预留比例（未找到全国文件；国办发〔2024〕33号 2024-06-29 成文、07-04 发布）。 -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Gap2024 where
  /-- 回到46号第8条的30%（该条没有截止日）。 -/
  | baseline
  /-- 待核（默认；复核 r4 第5节：33号写的是"延续"，按30%衡量理由不足）。 -/
  | review
  deriving DecidableEq, Repr

-- 建议口径（律师清单第36条，待律师确认；第三轮复核后改）：这半年发公告的工程项目待核——33号说40%"延续"至2026年底，可能意味着中间没有断档，也可能只是重新起算；另一读法：`worksFloor … .baseline`（按46号第8条的30%）
/-- National floor for the reserved share of works projects over 400万元.
    - 46号第8条: 30%, no end date (baseline at every date).
    - 财库〔2022〕19号第三项: 40% "阶段性", 2022年下半年 (from 2022-07-01), all works.
    - 发改体改〔2023〕1054号第8条, citing 工信部企业函〔2023〕4号 (original not
      obtained): 40% extended "至2023年底", all works.
    - 2024-01-01 … 2024-07-03: no national document in force → `none` (review) by
      default (`gap = .review`); 46号's 30% with `gap = .baseline`.
    - 国办发〔2024〕33号 (成文 2024-06-29, 发布 2024-07-04; counted from publication) 四(二)1: 40% "延续至2026年底", only for
      "适用招标投标法的政府采购工程项目"; other works fall back to 46号's 30%.
    - From 2027-01-01: 46号's 30% (the extension has lapsed). -/
@[legal_model] def worksFloor (dateKey : Nat) (tenderLaw : Bool) (gap : Gap2024 := .review) : Option Nat :=
  if dateKey < 20220701 then some 30
  else if dateKey ≤ 20231231 then some 40
  else if dateKey < 20240704 then (match gap with | .baseline => some 30 | .review => none)
  else if dateKey ≤ 20261231 then some (if tenderLaw then 40 else 30)
  else some 30

-- 建议口径（律师清单第36条，待律师确认）：2024上半年空档的工程待核；另一读法：`classifyReserve … .baseline`（按30%）
/-- 46号第7、8条 with the works schedule of `worksFloor`. Goods and services:
    the 30% reservation has no end date. `tenderLaw`: the works project falls
    under 招标投标法 (only matters for works from 2024-07-04). Projects with
    stricter local rules or a pre-46号 date go to review; the undocumented 2024
    first-half works period goes to review by default (`gap = .baseline` gives 30%). Use the
    announcement/invitation date of the project. -/
@[legal_model] def classifyReserve (sector : Sector) (threshold projectBudget dateKey : Nat)
    (exceptional localOverride tenderLaw : Bool) (gap : Gap2024 := .review) : Reservation :=
  if localOverride || dateKey < 20210101 then .checkVersion
  else if projectBudget < threshold then .outside
  else if exceptional then .exempt
  else if projectBudget ≤ exclusiveCapFen sector then .exclusive
  else match sector with
    | .works => match worksFloor dateKey tenderLaw gap with
      | some f => .aggregate f
      | none => .checkVersion
    | _ => .aggregate 30

/-- The denominator is the appropriate eligible aggregate, not one arbitrary lot.
    The second percentage applies to the ACTUAL reserved amount. -/
@[legal_model] def reserveOK (suitable reserved micro floorPct : Nat) : Bool :=
  decide (0 < suitable ∧ micro ≤ reserved ∧ reserved ≤ suitable ∧
    (floorPct = 30 ∨ floorPct = 40) ∧
    floorPct*suitable ≤ 100*reserved ∧ 60*reserved ≤ 100*micro)

theorem reserve_micro_floor (s r m p : Nat) (ok : reserveOK s r m p = true) :
    3*r ≤ 5*m := by
  simp only [reserveOK, decide_eq_true_eq] at ok
  omega

theorem reservation_30_implies_18 (s r m : Nat) (ok : reserveOK s r m 30 = true) :
    18*s ≤ 100*m := by
  simp only [reserveOK, decide_eq_true_eq] at ok
  omega

theorem reservation_40_implies_24 (s r m : Nat) (ok : reserveOK s r m 40 = true) :
    24*s ≤ 100*m := by
  simp only [reserveOK, decide_eq_true_eq] at ok
  omega

theorem arithmetic_shortcut_fails (u : Nat) (hu : 0 < u) :
    reserveOK (100*u) (30*u) (18*u) 30 = true ∧
    reserveOK (100*u) (40*u) (18*u) 30 = false := by
  simp [reserveOK]
  omega

theorem higher_general_floor (s r m : Nat) (ok : reserveOK s r m 40 = true) :
    reserveOK s r m 30 = true := by
  simp [reserveOK] at *
  omega

theorem exclusive_boundary :
    classifyReserve .services 1000000 200000000 20260101 false false false = .exclusive ∧
    classifyReserve .goods 1000000 200000001 20260101 false false false = .aggregate 30 ∧
    classifyReserve .works 1000000 400000000 20260101 false false true = .exclusive ∧
    classifyReserve .works 1000000 400000001 20260101 false false true = .aggregate 40 ∧
    classifyReserve .works 1000000 400000001 20270101 false false true = .aggregate 30 := by
  decide +kernel

/-- Goods and services never go to review for the date once 46号 is in force:
    the 30% reservation has no sunset (old model refused every date after 2026). -/
theorem goods_services_no_sunset (s : Sector) (hs : s ≠ .works) (t b d : Nat)
    (hd : 20210101 ≤ d) (e tl : Bool) :
    classifyReserve s t b d e false tl ≠ .checkVersion := by
  have nd : ¬ d < 20210101 := by omega
  cases s <;> first
    | exact absurd rfl hs
    | (simp only [classifyReserve, Bool.false_or, decide_eq_true_eq, nd, ite_false]
       split <;> (try split) <;> (try split) <;> simp)

/-- Works over 400万元 by period: 40% only for 招标投标法 works up to 2026; the
    2024 first-half gap (to 2024-07-03) goes to review by default (律师清单第36条) and is at
    46号's 30% with `.baseline`; non-tender works from 2024-07-04 and all works after 2026 are at
    46号's 30%. -/
theorem works_schedule (t b d : Nat) (hb : 400000000 < b) (ht : t ≤ b) (tl : Bool) :
    (20240704 ≤ d → d ≤ 20261231 →
      classifyReserve .works t b d false false tl = .aggregate (if tl then 40 else 30)) ∧
    (20240101 ≤ d → d < 20240704 → classifyReserve .works t b d false false tl = .checkVersion ∧
      classifyReserve .works t b d false false tl .baseline = .aggregate 30) ∧
    (20261231 < d → classifyReserve .works t b d false false tl = .aggregate 30) ∧
    (20220701 ≤ d → d ≤ 20231231 → classifyReserve .works t b d false false tl = .aggregate 40) := by
  have nb : ¬ b < t := by omega
  have nc : ¬ b ≤ 400000000 := by omega
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_, fun h1 h2 => ?_⟩
  · have a0 : ¬ d < 20210101 := by omega
    have a1 : ¬ d < 20220701 := by omega
    have a2 : ¬ d ≤ 20231231 := by omega
    have a3 : ¬ d < 20240704 := by omega
    simp [classifyReserve, worksFloor, exclusiveCapFen, nb, nc, a0, a1, a2, a3, h2]
  · have a0 : ¬ d < 20210101 := by omega
    have a1 : ¬ d < 20220701 := by omega
    have a2 : ¬ d ≤ 20231231 := by omega
    simp [classifyReserve, worksFloor, exclusiveCapFen, nb, nc, a0, a1, a2, h2]
  · have a0 : ¬ d < 20210101 := by omega
    have a1 : ¬ d < 20220701 := by omega
    have a2 : ¬ d ≤ 20231231 := by omega
    have a3 : ¬ d < 20240704 := by omega
    have a4 : ¬ d ≤ 20261231 := by omega
    simp [classifyReserve, worksFloor, exclusiveCapFen, nb, nc, a0, a1, a2, a3, a4]
  · have a0 : ¬ d < 20210101 := by omega
    have a1 : ¬ d < 20220701 := by omega
    simp [classifyReserve, worksFloor, exclusiveCapFen, nb, nc, a0, a1, h2]

theorem works_gap_and_tender :
    classifyReserve .works 1000000 400000001 20240315 false false true = .checkVersion ∧
    classifyReserve .works 1000000 400000001 20240315 false false true .baseline = .aggregate 30 ∧
    classifyReserve .works 1000000 400000001 20240701 false false true = .checkVersion ∧
    classifyReserve .works 1000000 400000001 20240704 false false true = .aggregate 40 ∧
    classifyReserve .works 1000000 400000001 20250315 false false false = .aggregate 30 ∧
    classifyReserve .works 1000000 400000001 20250315 false false true = .aggregate 40 ∧
    classifyReserve .goods 1000000 200000001 20270101 false false false = .aggregate 30 := by
  decide +kernel

@[legal_model] def reservedArrangement (jointOrSub hasAgreement noControl shareMet : Bool) :=
  !jointOrSub || (hasAgreement && noControl && shareMet)

@[legal_model] def restartRequired (reserved publiclyInvited : Bool) (qualifiedSMEs : List Nat) :=
  reserved && publiclyInvited && decide (qualifiedSMEs.eraseDups.length < 3)

theorem two_restart : restartRequired true true [1,2,1] = true ∧
    restartRequired true true [1,2,3] = false := by decide

@[legal_model] def declarationOK (filed truthful extraProofDemanded : Bool) :=
  filed && truthful && !extraProofDemanded

@[legal_model] def partnershipShare (total qualifying : Nat) (agreement independent : Bool) :=
  agreement && independent && decide (0 < total ∧ qualifying ≤ total ∧
    30*total ≤ 100*qualifying)

theorem partnership_iff (t q : Nat) :
    partnershipShare t q true true = true ↔ 0 < t ∧ q ≤ t ∧ 3*t ≤ 10*q := by
  simp [partnershipShare]
  omega

@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive Treatment where
  | unavailable | versionReview | priceDeduction (lo hi : Nat) | pricePoints (lo hi : Nat)
  deriving DecidableEq, Repr

/-- Price channel alone (46号第9条 as amended by 财库〔2022〕19号第二项). Small and
    micro firms always have the same range. For eligible engineering contracts the
    add-on applies to price POINTS (46号第9条第3款). Date denotes announcement or
    invitation, not the date of evaluation. Neither 46号 nor 19号 sets an end
    date, so only a pre-46号 date (before 2021-01-01) goes to review. -/
@[legal_model] def benefitRange (sector : Sector) (dateKey : Nat)
    (reserved eligible partnership worksScoreOnly : Bool) : Treatment :=
  if dateKey < 20210101 then .versionReview
  else if reserved || !eligible then .unavailable
  else match sector with
    | .works =>
      let lo := if partnership then 1 else 3
      let hi := if partnership then 2 else 5
      if worksScoreOnly then .pricePoints lo hi else .priceDeduction lo hi
    | _ =>
      if dateKey < 20220701 then
        if partnership then .priceDeduction 2 3 else .priceDeduction 6 10
      else if partnership then .priceDeduction 4 6 else .priceDeduction 10 20

theorem rates_change_at_invitation :
    benefitRange .goods 20220630 false true false false = .priceDeduction 6 10 ∧
    benefitRange .goods 20220701 false true false false = .priceDeduction 10 20 ∧
    benefitRange .services 20220701 false true true false = .priceDeduction 4 6 ∧
    benefitRange .works 20220701 false true true true = .pricePoints 1 2 := by decide +kernel

theorem reserved_has_no_price_channel (s : Sector) (d : Nat)
    (lo : 20210101 ≤ d) (e p w : Bool) :
    benefitRange s d true e p w = .unavailable := by
  simp [benefitRange, Nat.not_lt.mpr lo]

/-- No sunset: from 2021-01-01 on, every date gets a range (or "unavailable"),
    never `versionReview`; after 2026 the 2022 rates continue. -/
theorem benefit_no_sunset (s : Sector) (d : Nat) (lo : 20210101 ≤ d) (r e p w : Bool) :
    benefitRange s d r e p w ≠ .versionReview := by
  simp only [benefitRange, Nat.not_lt.mpr lo, ite_false]
  split
  · simp
  · cases s <;> simp only <;> (try split) <;> (try split) <;> simp

theorem rates_after_2026 :
    benefitRange .goods 20270101 false true false false = .priceDeduction 10 20 ∧
    benefitRange .services 20270101 false true true false = .priceDeduction 4 6 ∧
    benefitRange .works 20270101 false true false true = .pricePoints 3 5 := by decide +kernel

/-- Avoid passing on reserved work to a larger tier (SME art. 12(4)). -/
@[legal_model] def downwardOK (prime recipient : Size) : Bool :=
  if smallOrMicro prime then smallOrMicro recipient
  else if prime == .medium then recipient != .large else true

@[legal_model] def supportedSubcontract (prime recipient : Size) (buyerAgrees lawful primeFull subScope : Bool) :=
  subcontractOK true buyerAgrees lawful primeFull subScope && downwardOK prime recipient

theorem approval_not_enough :
    subcontractOK true true true true true = true ∧
    supportedSubcontract .small .medium true true true true = false := by decide

@[legal_model] def declarationPublication (supported tenderWorks atFinal atShortlist : Bool) :=
  if tenderWorks then atShortlist else !supported || atFinal

@[legal_model] def reservationContractOK (reserved marked jointOrSub agreementAttached : Bool) :=
  !reserved || (marked && (!jointOrSub || agreementAttached))

@[legal_model] def assistanceReplyOK (receivedWD repliedWD : Nat) (localOfficer written : Bool) :=
  localOfficer && written && onTime receivedWD repliedWD 10

@[legal_model] def executionDisclosure (year : Nat) (reported published floorMet explained : Bool) :=
  decide (year < 2022) || (reported && published && (floorMet || explained))

theorem shortfall_explanation (year : Nat) (h : 2022 ≤ year) :
    executionDisclosure year true true false false = false := by
  simp [executionDisclosure, Nat.not_lt.mpr h]

end RuleGauge.Fulfil

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Fulfil.SME

@[legal_model] def ruleCK2046004 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 4, "条文"⟩,
      "在政府采购活动中，供应商提供的货物、工程或者服务符合下列情形的，享受本办法规定的中小企业扶持政策：（一）在货物采购项目中，货物由中小企业制造，即货物由中小企业生产且使用该中小企业商号或者注册商标；（二）在工程采购项目中，工程由中小企业承建，即工程施工单位为中小企业；（三）在服务采购项目中，服务由中小企业承接，即提供服务的人员为中小企业依照《中华人民共和国劳动合同法》订立劳动合同的从业人员。在货物采购项目中，供应商提供的货物既有中小企业制造货物，也有大型企业制造货物的，不享受本办法规定的中小企业扶持政策。以联合体形式参加政府采购活动，联合体各方均为中小企业的，联合体视同中小企业。其中，联合体各方均为小微企业的，联合体视同小微企业。"⟩
    methods := [.literal, .systematic]
    conclusion := "货物看制造工程看施工服务看劳动合同人员；混供不享受；全小微联合体视同小微"
    scopeNote := "仅剩判断：货物是否由该企业生产并使用其商号或注册商标、工程施工单位是否为该企业、服务人员是否为其依劳动合同法订立劳动合同的从业人员；第二款字面（混供不享受）与第9条第二款在大企业+小微企业货物联合体上的张力已由财政部2021-02-20政策问答按第9条解决，模型按第9条处理，literalGoodsBar 只记字面读法(goods_joint_tension)；附1声明函列明“含联合体中的中小企业、签订分包意向协议的中小企业”，由小微成员就自己那一份签，不挡联合档(partner_ignores_form_wording)；formDeclarable 是本项目对“全部”的整份报价读法，只用于预留包准入" }
  (
    @RuleGauge.Fulfil.smallOrMicro,
    @RuleGauge.Fulfil.eligibleSize,
    @RuleGauge.Fulfil.Supply.qualifies,
    @RuleGauge.Fulfil.eligibleBundle)

@[legal_model] def ruleCK2046022 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 22, "条文"⟩,
      "对外援助项目、国家相关资格或者资质管理制度另有规定的项目，不适用本办法。"⟩
    methods := [.literal, .systematic]
    conclusion := "对外援助及另有资格资质规定的项目既不预留也无价格扣除；施行日闸门与benefitRange一致"
    scopeNote := "仅剩判断：项目是否属对外援助、国家相关资格或资质管理制度是否另有规定" }
  @RuleGauge.Fulfil.policyApplies

@[legal_model] def ruleCK2046008 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 8, "条文"⟩,
      "超过200万元的货物和服务采购项目、超过400万元的工程采购项目中适宜由中小企业提供的，预留该部分采购项目预算总额的30%以上专门面向中小企业采购，其中预留给小微企业的比例不低于60%。预留份额通过下列措施进行：（一）将采购项目整体或者设置采购包专门面向中小企业采购；（二）要求供应商以联合体形式参加采购活动，且联合体中中小企业承担的部分达到一定比例；（三）要求获得采购合同的供应商将采购项目中的一定比例分包给一家或者多家中小企业。组成联合体或者接受分包合同的中小企业与联合体内其他企业、分包企业之间不得存在直接控股、管理关系。"⟩
    methods := [.literal, .systematic]
    conclusion := "预留30%以上且小微不低于60%及三种预留方式和控股管理排除"
    scopeNote := "仅剩判断：项目是否适宜由中小企业提供、中小企业与联合体内其他企业或分包企业是否存在直接控股管理关系；预留方式与比例的选择属采购人裁量；（二）（三）项“一定比例”无下限(measure_ratio_no_floor)"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 9, "条文"⟩,
      "对于经主管预算单位统筹后未预留份额专门面向中小企业采购的采购项目，以及预留份额项目中的非预留部分采购包，采购人、采购代理机构应当对符合本办法规定的小微企业报价给予6%—10%（工程项目为3%—5%）的扣除，用扣除后的价格参加评审。适用招标投标法的政府采购工程建设项目，采用综合评估法但未采用低价优先法计算价格分的，评标时应当在采用原报价进行评分的基础上增加其价格得分的3%—5%作为其价格分。接受大中型企业与小微企业组成联合体或者允许大中型企业向一家或者多家小微企业分包的采购项目，对于联合协议或者分包意向协议约定小微企业的合同份额占到合同总金额30%以上的，采购人、采购代理机构应当对联合体或者大中型企业的报价给予2%-3%（工程项目为1%—2%）的扣除，用扣除后的价格参加评审。适用招标投标法的政府采购工程建设项目，采用综合评估法但未采用低价优先法计算价格分的，评标时应当在采用原报价进行评分的基础上增加其价格得分的1%—2%作为其价格分。组成联合体或者接受分包的小微企业与联合体内其他企业、分包企业之间存在直接控股、管理关系的，不享受价格扣除优惠政策。价格扣除比例或者价格分加分比例对小型企业和微型企业同等对待，不作区分。具体采购项目的价格扣除比例或者价格分加分比例，由采购人根据采购标的相关行业平均利润率、市场竞争状况等，在本办法规定的幅度内确定。"⟩, .relatedProvision, "非预留价格扣除两档、联合档须有大中型企业一方（联合体有大中型成员；分包须由大中型企业作为投标人向小微企业分包，小微企业向上分包或全小微成员联合体不得联合档）、联合体分包30%份额门槛、控股管理排除、小型微型同等(第三款)、采购人在幅度内定比例、扣后价只用于评审；2021-01-01施行日前公告的不适用"⟩] }
  (
    @RuleGauge.Fulfil.teamTier,
    @RuleGauge.Fulfil.reserveOK,
    @RuleGauge.Fulfil.reservedArrangement)

@[legal_model] def ruleCK2046005 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 5, "条文"⟩,
      "采购人在政府采购活动中应当合理确定采购项目的采购需求，不得以企业注册资本、资产总额、营业收入、从业人员、利润、纳税额等规模条件和财务指标作为供应商的资格要求或者评审因素，不得在企业股权结构、经营年限等方面对中小企业实行差别待遇或者歧视待遇。"⟩
    methods := [.literal, .systematic]
    conclusion := "六项规模指标作资格要求或评审因素一律禁止且与门槛数值无关；用于声明函等其他用途不受本条限制；与87号令第17条同答；股权结构经营年限差别待遇禁止"
    scopeNote := "仅剩判断：“等”字之外的指标是否属规模条件和财务指标、某条款是否构成对中小企业的差别待遇或歧视待遇、采购需求是否合理确定" }
  @RuleGauge.Fulfil.neutralSME

@[legal_model] def ruleCK2046006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 6, "条文"⟩,
      "主管预算单位应当组织评估本部门及所属单位政府采购项目，统筹制定面向中小企业预留采购份额的具体方案，对适宜由中小企业提供的采购项目和采购包，预留采购份额专门面向中小企业采购，并在政府采购预算中单独列示。符合下列情形之一的，可不专门面向中小企业预留采购份额：（一）法律法规和国家有关政策明确规定优先或者应当面向事业单位、社会组织等非企业主体采购的；（二）因确需使用不可替代的专利、专有技术，基础设施限制，或者提供特定公共服务等原因，只能从中小企业之外的供应商处采购的；（三）按照本办法规定预留采购份额无法确保充分供应、充分竞争，或者存在可能影响政府采购目标实现的情形；（四）框架协议采购项目；（五）省级以上人民政府财政部门规定的其他情形。除上述情形外，其他均为适宜由中小企业提供的情形。"⟩
    methods := [.literal, .systematic]
    conclusion := "五种可不预留情形与“适宜由中小企业提供”互补且穷尽；达限项目有任一情形即不预留，无情形则必入预留或待核"
    scopeNote := "仅剩判断：第二款（一）至（四）项事实（政策明定面向非企业主体、确需不可替代专利专有技术等、预留无法确保充分供应充分竞争、框架协议）、省级以上财政部门规定的其他情形的内容、项目是否适宜由中小企业提供；主管预算单位统筹方案的具体安排属裁量；（五）项须省级以上财政部门规定，市县规定不构成例外(city_rule_not_exception)" }
  @RuleGauge.Fulfil.reservationException

@[legal_model] def ruleCK2046007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 7, "条文"⟩,
      "采购限额标准以上，200万元以下的货物和服务采购项目、400万元以下的工程采购项目，适宜由中小企业提供的，采购人应当专门面向中小企业采购。"⟩
    methods := [.literal, .systematic]
    conclusion := "200万/400万以下适宜项目专门面向中小企业"
    scopeNote := "仅剩判断：项目是否适宜由中小企业提供；采购限额标准数值由集中采购目录及标准另定，作输入"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck2219" "财政部关于进一步加大政府采购支持中小企业力度的通知", "2022-07-01", 3, "第三部分"⟩,
      "三、提高政府采购工程面向中小企业预留份额。400万元以下的工程采购项目适宜由中小企业提供的，采购人应当专门面向中小企业采购。超过400万元的工程采购项目中适宜由中小企业提供的，在坚持公开公正、公平竞争原则和统一质量标准的前提下，2022年下半年面向中小企业的预留份额由30%以上阶段性提高至40%以上。发展改革委会同相关工程招投标行政监督部门完善工程招投标领域落实政府采购支持中小企业政策相关措施。省级财政部门要积极协调发展改革、工业和信息化、住房和城乡建设、交通、水利、商务、铁路、民航等部门调整完善工程招投标领域有关标准文本、评标制度等规定和做法，并于2022年6月30日前将落实情况汇总报财政部。"⟩, .companionNorm, "工程400万以下专门面向中小企业及超过部分预留40%(2022年下半年)及其后延续：至2023年底全部工程，2024-07-04至2026年底限适用招标投标法工程，其后回落46号30%"⟩,
      ⟨⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 8, "条文"⟩,
      "超过200万元的货物和服务采购项目、超过400万元的工程采购项目中适宜由中小企业提供的，预留该部分采购项目预算总额的30%以上专门面向中小企业采购，其中预留给小微企业的比例不低于60%。预留份额通过下列措施进行：（一）将采购项目整体或者设置采购包专门面向中小企业采购；（二）要求供应商以联合体形式参加采购活动，且联合体中中小企业承担的部分达到一定比例；（三）要求获得采购合同的供应商将采购项目中的一定比例分包给一家或者多家中小企业。组成联合体或者接受分包合同的中小企业与联合体内其他企业、分包企业之间不得存在直接控股、管理关系。"⟩, .relatedProvision, "预留30%以上且小微不低于60%及三种预留方式和控股管理排除"⟩] }
  (
    @RuleGauge.Fulfil.exclusiveCapFen,
    @RuleGauge.Fulfil.classifyReserve)

@[legal_model] def ruleCK2219003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2219" "财政部关于进一步加大政府采购支持中小企业力度的通知", "2022-07-01", 3, "第三部分"⟩,
      "三、提高政府采购工程面向中小企业预留份额。400万元以下的工程采购项目适宜由中小企业提供的，采购人应当专门面向中小企业采购。超过400万元的工程采购项目中适宜由中小企业提供的，在坚持公开公正、公平竞争原则和统一质量标准的前提下，2022年下半年面向中小企业的预留份额由30%以上阶段性提高至40%以上。发展改革委会同相关工程招投标行政监督部门完善工程招投标领域落实政府采购支持中小企业政策相关措施。省级财政部门要积极协调发展改革、工业和信息化、住房和城乡建设、交通、水利、商务、铁路、民航等部门调整完善工程招投标领域有关标准文本、评标制度等规定和做法，并于2022年6月30日前将落实情况汇总报财政部。"⟩
    methods := [.literal, .systematic]
    conclusion := "工程400万以下专门面向中小企业及超过部分预留40%(2022年下半年)及其后延续：至2023年底全部工程，2024-07-04至2026年底限适用招标投标法工程，其后回落46号30%"
    scopeNote := "仅剩判断：是否“在坚持公开公正、公平竞争原则和统一质量标准的前提下”、项目是否适宜由中小企业提供；2023年后延续依发改体改〔2023〕1054号第8条转述工信部企业函〔2023〕4号(原文未取得)及国办发〔2024〕33号，非本文；2024-01-01至07-03无已发布的全国文件，代码默认待核（律师清单第36条；33号四(二)1用“延续至2026年底”，按30%理由不足），Gap2024.baseline 按46号30%；33号成文2024-06-29、发布2024-07-04，模型从发布日起按40%；非招标工程2024-07-04后按46号30%系推定；省级报告“6月30日前”按含当日" }
  @RuleGauge.Fulfil.worksFloor

@[legal_model] def ruleCK2046010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 10, "条文"⟩,
      "采购人应当严格按照本办法规定和主管预算单位制定的预留采购份额具体方案开展采购活动。预留份额的采购项目或者采购包，通过发布公告方式邀请供应商后，符合资格条件的中小企业数量不足3家的，应当中止采购活动，视同未预留份额的采购项目或者采购包，按照本办法第九条有关规定重新组织采购活动。"⟩
    methods := [.literal, .systematic]
    conclusion := "预留包符合条件中小企业不足3家中止并按非预留重组"
    scopeNote := "仅剩判断：各供应商是否符合资格条件、是否为中小企业；非以公告方式邀请的预留包不足3家时原文未规定(uninvited_silent)" }
  @RuleGauge.Fulfil.restartRequired

@[legal_model] def ruleCK2046011 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 11, "条文"⟩,
      "中小企业参加政府采购活动，应当出具本办法规定的《中小企业声明函》（附1），否则不得享受相关中小企业扶持政策。任何单位和个人不得要求供应商提供《中小企业声明函》之外的中小企业身份证明文件。"⟩
    methods := [.literal, .systematic]
    conclusion := "未出具声明函不得享受且不得另要身份证明"
    scopeNote := "仅剩判断：声明函内容是否真实" }
  @RuleGauge.Fulfil.declarationOK

@[legal_model] def ruleCK2046012 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 12, "条文"⟩,
      "采购项目涉及中小企业采购的，采购文件应当明确以下内容：（一）预留份额的采购项目或者采购包，明确该项目或相关采购包专门面向中小企业采购，以及相关标的及预算金额；（二）要求以联合体形式参加或者合同分包的，明确联合协议或者分包意向协议中中小企业合同金额应当达到的比例，并作为供应商资格条件；（三）非预留份额的采购项目或者采购包，明确有关价格扣除比例或者价格分加分比例；（四）规定依据本办法规定享受扶持政策获得政府采购合同的，小微企业不得将合同分包给大中型企业，中型企业不得将合同分包给大型企业；（五）采购人认为具备相关条件的，明确对中小企业在资金支付期限、预付款比例等方面的优惠措施；（六）明确采购标的对应的中小企业划分标准所属行业；（七）法律法规和省级以上人民政府财政部门规定的其他事项。"⟩
    methods := [.literal, .systematic]
    conclusion := "文件须写明预留、份额比例、扣除比例、禁止向上分包与所属行业"
    scopeNote := "仅剩判断：第五项采购人是否认为具备在资金支付期限、预付款比例等方面给予优惠的条件；第七项为法律法规和省级以上财政部门规定的其他事项，内容不在本文" }
  (
    @RuleGauge.Fulfil.partnershipShare,
    @RuleGauge.Fulfil.downwardOK,
    @RuleGauge.Fulfil.supportedSubcontract)

@[legal_model] def ruleCK2046025 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 25, "条文"⟩,
      "本办法自2021年1月1日起施行。"⟩
    methods := [.literal, .systematic]
    conclusion := "2021-01-01施行并废止181号；46号与19号价格扣除幅度均无截止日；2012-01-01至2020-12-31公告项目按181号第五条6%-10%（应当）、第六条联合体2%-3%（“可给予”，接受联合体而不给联合体扣除也合法；46号第9条第二款改为“应当”）"
    scopeNote := "仅剩判断：按哪一日期划分新旧办法（46号第二十五条、181号第十八条只写施行日，模型取公告或邀请日）、181号第五条“对小型和微型企业产品的价格”扣除是否只及报价中的小微产品部分（模型按整份报价、全部小微时扣除）、第六条第三款投资关系的认定、货物所用商标是否属大型企业；181号原文 https://www.ccgp.gov.cn/zcfg/mof/201310/t20131029_3587673.shtml 2012-01-01施行，46号第二十五条自2021-01-01废止；2012-01-01前公告返回待核（不属本行）" }
  @RuleGauge.Fulfil.benefitRange

@[legal_model] def ruleCK2046013 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 13, "条文"⟩,
      "中标、成交供应商享受本办法规定的中小企业扶持政策的，采购人、采购代理机构应当随中标、成交结果公开中标、成交供应商的《中小企业声明函》。适用招标投标法的政府采购工程建设项目，应当在公示中标候选人时公开中标候选人的《中小企业声明函》。"⟩
    methods := [.literal, .systematic]
    conclusion := "享受扶持的中标成交供应商声明函随结果公开；招投标工程在候选人公示时公开(早于结果)；与141号、34号同为随结果公告，68号证明文件无公开规定"
    scopeNote := "仅剩判断：实际公开时点（外部核验）；招投标工程是否同时适用第1款原文未明，模型只按第2款；“享受扶持政策”读作中预留项目或取得价格扣除渠道" }
  @RuleGauge.Fulfil.declarationPublication

@[legal_model] def ruleCK2046014 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 14, "条文"⟩,
      "对于通过预留采购项目、预留专门采购包、要求以联合体形式参加或者合同分包等措施签订的采购合同，应当明确标注本合同为中小企业预留合同。其中，要求以联合体形式参加采购活动或者合同分包的，应当将联合协议或者分包意向协议作为采购合同的组成部分。"⟩
    methods := [.literal, .systematic]
    conclusion := "四种预留措施签订的合同须标注预留合同，要求联合体或分包的另须把协议作为合同组成部分；非预留包的价格扣除联合体两项都不需要"
    scopeNote := "无（合同文本是否确有标注与附协议为事实输入）" }
  @RuleGauge.Fulfil.reservationContractOK

@[legal_model] def ruleCK2046016 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 16, "条文"⟩,
      "政府采购监督检查、投诉处理及政府采购行政处罚中对中小企业的认定，由货物制造商或者工程、服务供应商注册登记所在地的县级以上人民政府中小企业主管部门负责。中小企业主管部门应当在收到财政部门或者有关招标投标行政监督部门关于协助开展中小企业认定函后10个工作日内做出书面答复。"⟩
    methods := [.literal, .systematic]
    conclusion := "监督检查投诉处理行政处罚中由货物制造商或工程服务供应商注册地县级以上中小企业主管部门认定，收函后10个工作日内书面答复；评审中不适用"
    scopeNote := "仅剩判断：认定结论本身；工作日历由外部核定后输入(Contest.Calendar)" }
  @RuleGauge.Fulfil.assistanceReplyOK

@[legal_model] def ruleCK2046018 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 18, "条文"⟩,
      "主管预算单位应当自2022年起向同级财政部门报告本部门上一年度面向中小企业预留份额和采购的具体情况，并在中国政府采购网公开预留项目执行情况(附2)。未达到本办法规定的预留份额比例的，应当作出说明。"⟩
    methods := [.literal, .systematic]
    conclusion := "2022年起报告公开预留执行并对未达比例作说明"
    scopeNote := "仅剩判断：公开内容是否完整真实、说明是否充分；说明义务按第18条文义“本办法规定的预留份额比例”以46号30%衡量（默认，律师清单第98条），2022年下半年与2023年按40%预留的工程预留35%未达40%也不需说明(forty_shortfall_unexplained、floor18_years_consistent)；另一读法 .raisedBy19 对所有40%期间的工程按40%衡量" }
  @RuleGauge.Fulfil.executionDisclosure

end RuleGauge.Sources.Fulfil.SME

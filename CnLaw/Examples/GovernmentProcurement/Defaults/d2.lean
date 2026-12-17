-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender.Time
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender.Review
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.Procedure
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.SME
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.Payment
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.Settlement
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.Contract
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.ContestCore
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Procedure
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Oversight
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.Contract
import CnLaw.Semantics.Economic.GovernmentProcurement.Extern.Contest
import CnLaw.Examples.GovernmentProcurement.Real.Timing
import CnLaw.Semantics.Economic.GovernmentProcurement.Pipeline
import CnLaw.Semantics.Economic.GovernmentProcurement.Selection
import CnLaw.Semantics.Economic.GovernmentProcurement.Policy.Domestic
import CnLaw.Semantics.Economic.GovernmentProcurement.Policy.Green
import CnLaw.Semantics.Economic.GovernmentProcurement.Cross.Amounts
import CnLaw.Semantics.Economic.GovernmentProcurement.Party.Qualification
import CnLaw.Semantics.Economic.GovernmentProcurement.Collusion.Scope

/-!
律师核对清单第 21–46 条：律师确认前代码采用的建议口径。每条至少一个定理钉住默认口径下的
结论（尽量用清单里的例子）；代码里新增了开关的（第21、25、26、27、34、36条），再证明切到
另一读法后结论不同。没有新增开关的条目，模型原来就只给一种结论，这里只把它写成定理。
-/
namespace RuleGauge.Defaults.d2

open RuleGauge

/-! ## 第21条：末日顺延的"节假日"是否含普通周末 -/

/-- 名义最后一日是周六：默认读法（休息日含普通周末，与民法典第203条"法定休假日"的通常理解
    一致；是读法选择，不是上位法的要求）顺延到周一；87号令第85条字面"国家法定节假日"只算放假日
    的读法不顺延。调休上班的周六不顺延。对保证金的影响见 `Tender.weekendValidityDiverges`。 -/
theorem c21_weekend_rolls (s n : Nat) :
    let sat := (true, false, false)
    let sun := (true, false, false)
    let mon := (false, false, false)
    Tender.expiry s n (Tender.restFlags [sat, sun, mon]) = some (s + n + 2) ∧
    Tender.expiry s n (Tender.restFlags [sat, sun, mon] .holidaysOnly) = some (s + n) ∧
    Tender.expiry s n (Tender.restFlags [(true, false, true), sun, mon]) = some (s + n) := by
  simp [Tender.expiry, Tender.restFlags, Tender.restDay, Tender.roll]

/-- 默认口径标记的休息日包含另一读法的全部休息日：默认下的期限从不比另一读法短。 -/
theorem c21_default_covers (w p m : Bool) (h : Tender.restDay w p m .holidaysOnly = true) :
    Tender.restDay w p m = true := by
  simp_all [Tender.restDay]

/-! ## 第22条：重新评审后结果未变，仍须书面报告（条例第44条） -/

theorem c22_unchanged_reported :
    Tender.reportAfter .requireOriginal true false = true ∧
    Tender.explicitReport64 .requireOriginal true false = false := by decide

/-! ## 第23条：评标中发现行贿、串通等，只报告采购人不算履行条例第40条 -/

theorem c23_buyer_only_insufficient :
    Formal.Contract.offenceReportOK .tenderCommittee true [.buyer] true = false ∧
    Formal.Contract.offenceReportOK .tenderCommittee true [.buyer, .finance] true = true ∧
    Formal.Contract.mof87ReportOK true [.buyer] = true := by decide

/-! ## 第24条：已收到答复的，答复期满前也可投诉 -/

theorem c24_answer_opens (cal : Contest.Calendar) (z : Contest.Complaint) (c : Contest.Cure)
    (h : z.hasAnswer = true) : Contest.intake cal z c ≠ .early :=
  Contest.answered_not_early h

/-! ## 第25条：质疑期只从法定"应知"之日起算（本项目取舍，不是条例第53条的规定） -/

/-- 默认口径下从不出现"实际知情更早、交人工核"。这是选择不适用法第52条"知道"一支的结果；
条例第53条只界定"应知"之日（review3 r5 #6、r7 #5）。另两种读法 `.review`、`.actual` 见
`Contest.knowledge_readings`。 -/
theorem c25_no_knowledge_review (cal : Contest.Calendar) (x : Contest.Objection) (lc : Bool) :
    Contest.challenge cal x .statutory lc ≠ .verifyKnowledge := by
  unfold Contest.challenge
  repeat' split
  all_goals simp_all

/-- 清单例子（指导性案例35号日期，假设 7 月 15 日已实际知道、7 月 26 日公告、7 月 27 日质疑）：
    默认（第三轮复核后改）交人工核；只从应知日起算的读法受理。 -/
theorem c25_example :
    Contest.intake Real.y2022.cal
        {Real.g35 with prior := {Real.g35.prior with actualKnowledge := some (Real.ord 2022 7 15)}} =
      .verifyKnowledge ∧
    Contest.intake Real.y2022.cal
        {Real.g35 with prior := {Real.g35.prior with actualKnowledge := some (Real.ord 2022 7 15)}}
        .first .statutory = .accept :=
  Real.g35_earlier_knowledge_reviewed

/-- 不论哪种读法的"实际知情"，在法定应知日当天或之前（如中标公告期内）提出的质疑都不判逾期；
默认与 `.review` 下没有任何附加条件（`.actual` 只在记载的实际知情日更早且按它算已过七个工作日时
才判逾期）。修前：没填实际知情日、公告期内提出的质疑判逾期，后续投诉"未依法质疑"（review3 r5 #1）。 -/
theorem c25_notice_period_not_late {cal : Contest.Calendar} {x : Contest.Objection} {d : Nat}
    {lc : Bool} (hd : Contest.due cal x.origin .challenge = some d)
    (early : x.filed.day ≤ x.event.day) (post : x.filed.day ≤ x.filed.received) :
    Contest.challenge cal x .statutory lc ≠ .untimely ∧
      Contest.challenge cal x .review lc ≠ .untimely :=
  ⟨Contest.early_not_untimely (by decide) hd early post,
   Contest.early_not_untimely (by decide) hd early post⟩

/-! ## 第26条：质疑函有形式缺陷，仍算"已依法进行质疑" -/

/-- 默认口径下投诉受理从不停在"质疑函待核"。 -/
theorem c26_no_letter_review (cal : Contest.Calendar) (z : Contest.Complaint) (c : Contest.Cure)
    (k : Contest.Knowledge) : Contest.intake cal z c k .lawful ≠ .verifyPriorLetter := by
  intro h
  unfold Contest.intake at h
  split at h
  · contradiction
  generalize hs : Contest.challenge cal z.prior k Contest.PriorLetter.lawful.check = s at h
  have nl : s ≠ .verifyLetter := by
    rw [← hs]
    simp only [Contest.PriorLetter.check]
    unfold Contest.challenge
    repeat' split
    all_goals simp_all
  cases s <;> simp at h nl
  all_goals (repeat' split at h) <;> simp_all [Contest.examine]
  all_goals (repeat' split at h) <;> simp_all

/-- 清单例子（指导性案例21号日期，假设质疑函没写法律依据）：默认受理，另一读法交人工核。 -/
theorem c26_example :
    Contest.intake Real.y2018.cal
        {Real.g21 with prior := {Real.g21.prior with
          letter := {Real.fullLetter with legalGrounds := false}}} = .accept ∧
    Contest.intake Real.y2018.cal
        {Real.g21 with prior := {Real.g21.prior with
          letter := {Real.fullLetter with legalGrounds := false}}}
        .first .statutory .review = .verifyPriorLetter :=
  Real.g21_letter_without_grounds

/-! ## 第27条："并不能作出合理说明"同时管"不予答复" -/

theorem c27_explained_silence :
    Formal.ContestCore.trigger36 (.noReply true) = some false ∧
    Formal.ContestCore.trigger36 (.noReply false) = some true ∧
    Formal.ContestCore.trigger36 (.noReply true) .contraryOnly = some true ∧
    Formal.ContestCore.trigger36 (.noReply true) .review = none := by decide

/-- 默认口径下，不答复是否适用第（二）项正好取决于能否作出合理说明，与"答复与事实明显不符"
    同一标准。 -/
theorem c27_same_test (e : Bool) :
    Formal.ContestCore.trigger36 (.noReply e) = Formal.ContestCore.trigger36 (.contraryReply e) := by
  cases e <;> rfl

/-! ## 第28条：暂停不顺延30日签约期，但依法暂停后的晚签不触发"不签"的罚则 -/

theorem c28_late_signing (n d : Nat) (hol : List Bool) :
    Deepen.Contract.signingOn 0 40 [false] = .late ∧
    Extern.Contest.unsigned71Rolled n (n + 60) (some d) hol = some false := by
  constructor
  · decide
  · simp [Extern.Contest.unsigned71Rolled]

/-! ## 第29条：异常低价审查用扣除前的报价 -/

/-- 流水线进入审查的价格就是投标原报价 `bid.price`；10% 扣除后 460 → 414 才会触发的例子，
    按原报价不触发。 -/
theorem c29_original_price (a : Audit.File) :
    a.prices = a.reference.map (·.bid.price) ∧
    (Audit.flags { budget := 1000, limit := 0 } (Audit.facts { budget := 1000, limit := 0 }
      [460, 900, 900]) { bid := ⟨1, 1, 460, 0, true⟩ }).code = 0 :=
  ⟨rfl, by decide⟩

/-! ## 第30条：同品牌不在2号文均值、次低价里合并 -/

/-- 清单例子：最低两份同品牌同为46，另两份99、100。逐家算（默认）46不触发第2项；
    若按一家算（池子 46、99、100）则触发。 -/
theorem c30_brand_not_merged :
    let r : Audit.Standards := { budget := 100, limit := 0 }
    let x : Audit.Submission := { bid := ⟨1, 1, 46, 0, false⟩ }
    (Audit.flags r (Audit.facts r [46, 46, 99, 100]) x).next = false ∧
    (Audit.flags r (Audit.facts r [46, 99, 100]) x).next = true := by decide

/-! ## 第31条：一份投标审查后无效，不用剩下的名单重算谁要审查 -/

/-- 清单例子 20/46/94/99：不重算（默认）46不触发；去掉20后重算则触发。 -/
theorem c31_no_recompute :
    let r : Audit.Standards := { budget := 100, limit := 0 }
    let x : Audit.Submission := { bid := ⟨2, 2, 46, 0, false⟩ }
    (Audit.flags r (Audit.facts r [20, 46, 94, 99]) x).code = 0 ∧
    (Audit.flags r (Audit.facts r [46, 94, 99]) x).code ≠ 0 := by decide

/-! ## 第32条：同品牌得分相同，按第31条抽签或按文件规定方式定一家，不按报价 -/

/-- 同品牌两家得分都是70，一家报价100、一家200：模型不按报价挑，先停在"待采购人确定"；
    按第57条排序报价低的本会在前。 -/
theorem c32_lottery_not_price :
    let c : Config := { goods := true, weight := 30, discount := 10 }
    let a : Bid := ⟨1, 1, 100, 40, false⟩
    let b : Bid := ⟨2, 1, 200, 55, false⟩
    let z : Bid := ⟨3, 2, 100, 10, false⟩
    selectCandidates c [a, b, z] [] = .pending ∧
    (tiedLeaders c [a, b, z]).map Bid.id = [1, 2] ∧
    precedes c.w c.discount (base c.discount [a, b, z]) Bid.price a b = true := by decide

/-! ## 第33条：2号文均值含本人（87号令第60条另作裁量输入） -/

theorem c33_mean_includes_self :
    let r : Audit.Standards := { budget := 1000, limit := 0 }
    (Audit.flags r (Audit.facts r [10, 30]) { bid := ⟨1, 1, 10, 0, false⟩ }).mean = false ∧
    100 * 10 * [30].length < r.meanPct * [30].sum := by decide

/-! ## 第34条：多产品、本国产品成本占比不到80%不扣除 -/

theorem c34_below_eighty :
    let o : Policy.DomOffer :=
      { products := [{ domestic := true, cost := 79 }, { domestic := false, cost := 21 }],
        declared := true }
    Policy.domesticTreatment true o = .none ∧
    Policy.domesticBp (Policy.domesticTreatment true o) = some 0 ∧
    Policy.domesticTreatment true o .undecided = .unspecified ∧
    Policy.domesticBp (Policy.domesticTreatment true o .undecided) = none := by decide

/-- 默认口径下从不返回"不定"。 -/
theorem c34_always_decided (c : Bool) (o : Policy.DomOffer) :
    Policy.domesticTreatment c o ≠ .unspecified := by
  unfold Policy.domesticTreatment
  cases c <;> cases o.declared <;> simp only [Bool.not_false, Bool.not_true, Bool.or_true,
    Bool.or_false, ite_true, ite_false, Bool.false_eq_true]
  all_goals (try simp)
  all_goals (split <;> (try split) <;> (try split) <;> simp)

/-! ## 第35条：节能环保"优先采购"的幅度按采购文件 -/

theorem c35_file_decides :
    Policy.greenGrant (.points 2) ⟨.priority, true⟩ = .points 2 ∧
    Policy.greenGrant (.deduction 300) ⟨.priority, true⟩ = .deduction 300 ∧
    Policy.greenGrant (.points 2) ⟨.priority, false⟩ = .nothing := by decide

/-! ## 第36条：2024-01-01 至 07-03 发公告的工程项目预留比例待核（第三轮复核后改） -/

/-- 默认待核；切 `.baseline` 按46号第8条的30%。国办发〔2024〕33号 2024-06-29 成文、07-04 发布，
从发布日起按40%（复核 r4 第5节）。 -/
theorem c36_gap_review :
    Fulfil.classifyReserve .works 1000000 400000001 20240315 false false true = .checkVersion ∧
    Fulfil.classifyReserve .works 1000000 400000001 20240315 false false true .baseline =
      .aggregate 30 ∧
    Fulfil.classifyReserve .works 1000000 400000001 20240701 false false true = .checkVersion := by
  decide

theorem c36_gap_general (d : Nat) (tl : Bool) (h1 : 20240101 ≤ d) (h2 : d < 20240704) :
    Fulfil.worksFloor d tl = none ∧ Fulfil.worksFloor d tl .baseline = some 30 := by
  have a1 : ¬ d < 20220701 := by omega
  have a2 : ¬ d ≤ 20231231 := by omega
  simp [Fulfil.worksFloor, a1, a2, h2]

/-! ## 第37条：2024-07-04 起不适用招标投标法的工程回落30% -/

theorem c37_non_tender_thirty :
    Fulfil.classifyReserve .works 1000000 400000001 20250315 false false false = .aggregate 30 ∧
    Fulfil.classifyReserve .works 1000000 400000001 20250315 false false true = .aggregate 40 := by
  decide

/-! ## 第38条：发票晚到不推迟条例的付款期限 -/

/-- 两个时钟在不同的日轴上，各自检查、互不推迟（r3 第8节更正：上一版把两者写成同一日轴上的
    "第40日、第45日"）。条例（802号第9条）按自然日：交付日为第0日，到期日是第0日后第30日。
    243号第五项按工作日序数另算：满足支付条件后第40个工作日才收到发票、第45个工作日付款，
    仍在"原则上…10个工作日内"。发票晚到不推迟条例的到期日。 -/
theorem c38_statute_governs :
    Fulfil.paymentDue .agency true .ord802 [] (Fulfil.ordinary none) (.delivery 0) = .date 30 ∧
    Fulfil.invoiceWindow (some 0) (some 40) 45 = .ordinaryWindow := by decide

/-! ## 第39条：802号施行前签约的合同，按签约日适用728号 -/

/-- 2025-05-01 签约、未约定期限的大型企业付款：按728号没有默认期限（待定），不套802号的60日；
    2025-06-01 起签约的才是60日。 -/
theorem c39_signing_date :
    Fulfil.paymentVersion 20250501 = .ord728 ∧
    Fulfil.paymentDue .privateLarge true (Fulfil.paymentVersion 20250501) []
      (Fulfil.ordinary none) (.delivery 0) = .unresolved ∧
    Fulfil.paymentDue .privateLarge true (Fulfil.paymentVersion 20250601) []
      (Fulfil.ordinary none) (.delivery 0) = .date 60 := by decide

/-! ## 第40条：单一来源添购10%与补充合同10%各算各的 -/

theorem c40_separate_caps :
    Route.topUp 1000000 0 100000 true false true = true ∧
    Fulfil.supplementOK 1000000 0 100000 true true true true = true := by decide

/-! ## 第41条：禁入期满只解除禁入，三年内的大额罚款仍使供应商不合格 -/

theorem c41_not_amnesty :
    let s : Route.Supplier := ⟨1, 1, [], false, true, true, true, true, true, true, true, true,
      some 20250101, []⟩
    Party.qualifiedAt s 20260601 [⟨20240601, true, .fine 3000000 0⟩] = some false :=
  Party.expiry_readings_diverge.1

/-! ## 第42条：起算日2月29日，三年前同日不存在时2月28日不计入 -/

theorem c42_leap_anchor :
    Party.inWindow 20240229 20210228 = false ∧ Party.inWindow 20240229 20210301 = true := by
  decide

/-! ## 第43条：2022-02-08前的"较大数额"按处罚领域标准 -/

/-- 领域标准10万元、罚款50万元：不合格；领域标准未提供时缺的是事实输入，不定。 -/
theorem c43_sector_standard :
    Party.recordStatus 20210601 [⟨20200101, true, .fine 500000 100000⟩] = some false ∧
    Party.recordStatus 20210601 [⟨20200101, true, .fine 500000 0⟩] = none := by decide

/-! ## 第44条：本国产品"混合竞争"看产品实际属性，不看是否交了声明函 -/

theorem c44_actual_attribute :
    let d : Policy.DomOffer := { products := [{ domestic := true }], declared := true }
    let u : Policy.DomOffer := { products := [{ domestic := true }], declared := false }
    Policy.competing [d, u] = false ∧ Policy.domesticTreatment (Policy.competing [d, u]) d = .none := by
  decide

/-! ## 第45条：供应商间接从采购人处获得信息并修改投标，采购人一方按法第72条处理 -/

theorem c45_buyer_side (s : Nat) :
    Collusion.buyerSideBreaches (Collusion.buyerCase s) =
      [.colluded (.access true true), .colluded (.instructed true)] :=
  (Collusion.buyer_items s .buyer).1

/-! ## 第46条：87号令第36条只管评标中发现的 -/

theorem c46_found_after_award :
    let c : Collusion.Case := { method := .publicTender, inReview := false, bidders := [1, 2, 3],
                                acts := [.concertedContent [1, 2] true] }
    (Collusion.effect c (some 1) 1).bidInvalid = false ∧
    (Collusion.effect { c with inReview := true } (some 1) 1).bidInvalid = true := by
  decide +kernel

end RuleGauge.Defaults.d2

-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Semantics.Economic.GovernmentProcurement.Party.Joint
import CnLaw.Semantics.Economic.GovernmentProcurement.Cross.Timeline
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Ledger
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Methods
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Emergency
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Consultation
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Framework
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Innovation
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.Basics
import CnLaw.Semantics.Economic.GovernmentProcurement.Collusion.Shortage
import CnLaw.Semantics.Economic.GovernmentProcurement.Abandon.Gap
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender.Time

/-! 律师核对清单第1–20条：律师确认前代码采用的建议口径（默认结论），每条一组定理。
乙、丙类同时证明切到另一读法后得到另一结论。条文依据见各定理注释和
`docs/topics/economic/government-procurement-review.md`。 -/
namespace RuleGauge.Defaults.d1

open RuleGauge

/-! ## 第1条（甲）设计单位控股的子公司可以投标 -/

/-- 默认：GPR-018 第2款只排除提供设计等服务的供应商本人；丁控股戊，丁不投标时，
戊与他人的投标通过同一合同项下的全部闸门。 -/
theorem d1_designer_subsidiary_may_bid :
    Route.related (Party.sample 5 50 [6] true) (Party.sample 6 60 [] false) = true ∧
      Party.priorBarred false (.single (Party.sample 5 50 [6] true)) = true ∧
      Party.priorBarred false (.single (Party.sample 6 60 [] false)) = false ∧
      Party.contractClear false
        [.single (Party.sample 6 60 [] false), .single (Party.sample 7 70 [] false)] = true := by
  decide

/-! ## 第2条（甲）投诉期内按期签约是合法签约 -/

/-- 默认：法律没有签约等待期，第30日签约是按期签约；之后第42日的投诉照常受理，
只能按合同已签处理。 -/
theorem d2_signing_in_complaint_period_lawful :
    Fulfil.signingWindow 0 30 none = .timely ∧
      Contest.intake Cross.demoCal (Cross.demoComplaint 42) .first = .accept := by
  refine ⟨by decide, by decide +kernel⟩

/-- 一般形式：任何按期签约日都不晚于用足期限时的最后投诉日。 -/
theorem d2_timely_signing_precedes_last_complaint (cal : Contest.Calendar) (issued z d : Nat)
    (h : Cross.lastComplaintDay cal issued = some z)
    (signed : Fulfil.signingWindow issued d none = .timely) : d ≤ z :=
  Cross.every_timely_signing_precedes cal issued z d h signed

/-! ## 第3条（甲）暂停期第30日遇节假日顺延 -/

/-- 默认：MOF94-042 的末日顺延适用于 MOF94-028 的30日暂停；第30日是节假日时，节假日后
第一日仍在暂停期内，再后一日恢复。 -/
theorem d3_pause_rolls (r : Nat) :
    Contest.suspended ⟨r, 30, none, [true, false]⟩ (r + 30) = some true ∧
      Contest.suspended ⟨r, 30, none, [true, false]⟩ (r + 31) = some true ∧
      Contest.suspended ⟨r, 30, none, [true, false]⟩ (r + 32) = some false :=
  ⟨Contest.last_day_suspended r _, Contest.holiday_last_day_rolls r⟩

/-! ## 第4条（甲）合法的单一来源添购仍计入化整为零推定 -/

/-- 默认：原合同1000，两次各添购50（各不超过10%，单次低于数额标准99），合计超标准即推定
化整为零；取得批准则不推定。 -/
theorem d4_lawful_topups_still_presumed :
    Route.topUp 1000 0 50 true false true = true ∧
      Route.topUp 1000 50 50 true false true = true ∧
      Route.approvalDue .goods 50 99 .sole = false ∧
      Route.splitFlag 99 false false [50, 50] = true ∧
      Route.splitFlag 99 false true [50, 50] = false := by
  decide

/-! ## 第5条（甲）"以上"含本数，"超过"不含 -/

/-- 默认：单笔恰好等于数额标准要审批；两笔合计恰好等于标准不推定。 -/
theorem d5_equal_amount (x y : Nat) :
    Route.approvalDue .goods (x + y) (x + y) .inquiry = true ∧
      Route.splitFlag (x + y) false false [x, y] = false :=
  Route.equality_boundary x y

/-! ## 第6条（乙）政府购买服务达标后走磋商，按 GPR 23 特殊情况批准 -/

/-- 默认：服务项目只有"政府购买服务"这一事由、经设区的市级以上财政部门事先批准，
达标后可以用竞争性磋商；切到 `.listedOnly` 则不放行。 -/
theorem d6_service_purchase_consultation (b t : Nat) (g : Route.Grounds) (a : Route.Approval)
    (hb : t ≤ b) (gp : g.governmentServicePurchase = true)
    (none29 : Route.statutoryCircumstance .services g = false)
    (ha : a.prior true = true) :
    Route.aboveThresholdRouteDefault .services b t g false a .consultation = true ∧
      Route.aboveThresholdRouteDefault .services b t g false a .consultation .listedOnly
        = false := by
  simp only [Route.Approval.prior, Bool.and_eq_true, Bool.not_true, Bool.false_or] at ha
  constructor
  · simp [Route.aboveThresholdRouteDefault, Route.aboveThresholdRoute, Route.gpr23Permits,
      Route.ordinaryGround, Route.Grounds.consult, gp, hb, ha, Route.Approval.prior,
      Route.Method.nonTender]
  · simp [Route.aboveThresholdRouteDefault, Route.aboveThresholdRoute, Route.gpr23Permits,
      none29]

/-! ## 第7条（乙）非不可抗力的紧急采购仍受10%上限和批准约束 -/

/-- 默认：原合同100、已添购6、再添购5（合计11%）：非不可抗力事件超过法定10%；不可抗力
事件或切到 `.measureForAll` 按12号文"原则上30%"放行。再添购25（合计31%）：默认超法定
上限，12号文口径交例外审查。 -/
theorem d7_emergency_topup :
    Route.emergencyAddDefault false .emergency true true true true 100 6 5 = .overStatuteCap ∧
      Route.emergencyAddDefault true .emergency true true true true 100 6 5 = .allowed ∧
      Route.emergencyAddDefault false .emergency true true true true 100 6 5 .measureForAll
        = .allowed ∧
      Route.emergencyAddDefault false .emergency true true true true 100 6 4 = .allowed ∧
      Route.emergencyAddDefault false .emergency true true true true 100 6 25 = .overStatuteCap ∧
      Route.emergencyAddDefault false .emergency true true true true 100 6 25 .measureForAll
        = .exceptionReview := by
  decide

/-- 一般形式：默认口径下，非不可抗力的紧急采购添购被放行，必然在法定10%以内。 -/
theorem d7_allowed_within_statute (lp ins os sm : Bool) (o a x : Nat)
    (h : Route.emergencyAddDefault false .emergency lp ins os sm o a x = .allowed) :
    Route.topUp o a x true false true = true := by
  unfold Route.emergencyAddDefault at h
  split at h
  · cases h
  · revert h
    cases e : Route.topUp o a x true false true <;> simp [Route.statuteBinds]
  · revert h
    simp [Route.statuteBinds]

/-- 默认：非不可抗力的紧急采购、达到数额标准改用竞争性谈判、没有批准：不放行；
切到 `.measureForAll` 免批准。 -/
theorem d7_emergency_approval :
    Route.financeGateDefault false .emergency .goods 500 100 .negotiation
        ⟨.other, false, false⟩ = some false ∧
      Route.financeGateDefault true .emergency .goods 500 100 .negotiation
        ⟨.other, false, false⟩ = some true ∧
      Route.financeGateDefault false .emergency .goods 500 100 .negotiation
        ⟨.other, false, false⟩ .measureForAll = some true := by
  decide

/-! ## 第8条（甲）县级项目剩两家转谈判，须设区的市级以上财政部门批准 -/

/-- 默认：上位法 GPL-027、GPR-023 要求设区的市级以上财政部门；一般县级财政部门的批准
不足，省直管县经省级批准行使市级权限的除外（GPR-078）。 -/
theorem d8_county_approval_insufficient :
    Route.approvalGate .goods 500 100 .negotiation ⟨.county false true true, true, true⟩ = false ∧
      Route.approvalGate .goods 500 100 .negotiation ⟨.county true true true, true, true⟩ = true ∧
      Route.approvalGate .goods 500 100 .negotiation ⟨.cityOrHigher, true, true⟩ = true ∧
      ({ Abandon.baseReq with
          wantsOther := true, approver := .county false false, approvedAt := some 1 } :
        Abandon.Request).switchApproved = false := by
  decide

/-! ## 第9条（甲）政府购买服务磋商剩两家，最后报价和推荐都按两家 -/

/-- 默认：124号"可以继续进行"及于最后报价和推荐，两家报价、推荐两家即可；货物项目不放宽。 -/
theorem d9_service_pair_to_end :
    Route.consultCount 2 2 false true = .servicePair ∧
      Route.consultationFinal false true 2 2 2 2 = true ∧
      Route.consultationFinal false false 2 2 2 2 = false := by
  decide

/-! ## 第10条（甲）淘汰比例按合格家数算 -/

/-- 默认：10家提交、5家合格、入围4家：淘汰1家即合格家数的20%，成立。 -/
theorem d10_qualified_denominator :
    Route.elimination false 10 5 4 = some true ∧ Route.elimination false 10 10 9 = none := by
  decide

/-- 一般形式：提交家数只作上限校验，不进入比例。 -/
theorem d10_submitted_irrelevant (s : Bool) (n n' q k : Nat) (h : q ≤ n) (h' : q ≤ n') :
    Route.elimination s n q k = Route.elimination s n' q k := by
  simp [Route.elimination, h, h']

/-! ## 第11条（甲）合作创新采购只有一家也可以走完 -/

/-- 默认：13号文没有最低家数，不另设单一来源式的成本定价程序。 -/
theorem d11_single_applicant : Route.innovationNumbers 1 1 1 = true :=
  Route.singleton_allowed

/-! ## 第12条（改）两个起算点结论不一致时交人工核 -/

/-- 默认（复核 r7 第3节后改）：投标截止 2026-05-20、资格审查 2026-06-10，2026-06-01 的刑事处罚——
截止日口径合格、审查日口径不合格，交人工核（旧默认判合格）；固定截止日或审查日的开关各给一种结论。
处罚在截止日前三年内的，两个口径一致，照判不合格。 -/
theorem d12_split_pending :
    Party.qualifiedFor (Party.sample 1 10 [] false) 20260520 20260610
        [⟨20260601, true, .criminal⟩] = none ∧
      Party.qualifiedFor (Party.sample 1 10 [] false) 20260520 20260610
        [⟨20260601, true, .criminal⟩] (.pick .submission) = some true ∧
      Party.qualifiedFor (Party.sample 1 10 [] false) 20260520 20260610
        [⟨20260601, true, .criminal⟩] (.pick .review) = some false ∧
      Party.qualifiedFor (Party.sample 1 10 [] false) 20260520 20260610
        [⟨20250601, true, .criminal⟩] = some false := by
  decide

/-- 一般形式：固定截止日的开关等于以截止日为起算点的 `qualifiedAt`。 -/
theorem d12_pick_submission (s : Route.Supplier) (sub rev : Nat) (rs : List Party.Record) :
    Party.qualifiedFor s sub rev rs (.pick .submission) = Party.qualifiedAt s sub rs := rfl

/-! ## 第13条（甲）联合体无该类资质的成员不拉低等级 -/

/-- 默认：同一分工上，A类3级成员与无A类资质的成员组合，等级仍是3级。 -/
theorem d13_no_credential_invisible :
    Party.teamGrade 1 7 [⟨1, 1, 7, some 3⟩, ⟨2, 1, 7, none⟩] = some 3 ∧
      Party.teamGrade 1 7 [⟨1, 1, 7, some 3⟩, ⟨2, 1, 7, some 1⟩] = some 1 := by
  decide

/-! ## 第14条（丙，补）向磋商小组的评审专家行贿没有行政处罚明文；向其中的采购人代表行贿照罚 -/

/-- 默认：向磋商小组的评审专家行贿不依 GPL-077 处罚；切到 `.pending` 交人工核。列名对象照罚；
受贿人是采购人代表的（复核 r7 第10节），属 GPL-077(四)"向采购人行贿"，照罚。 -/
theorem d14_consultation_bribery :
    Deepen.Basics.supplierBriberyPunishable .consultationPanel = some false ∧
      Deepen.Basics.supplierBriberyPunishable .consultationPanel .pending = none ∧
      Deepen.Basics.supplierBriberyPunishable .consultationPanel .listedOnly true = some true ∧
      Deepen.Basics.supplierBriberyPunishable .tenderPanel = some true ∧
      Deepen.Basics.supplierBriberyPunishable .buyer = some true := by
  decide

theorem d14_named_always (t : Party.Target) (r : Deepen.Basics.BriberyPenaltyReading) (b : Bool)
    (h : t.named = true) : Deepen.Basics.supplierBriberyPunishable t r b = some true := by
  simp [Deepen.Basics.supplierBriberyPunishable, h]

/-! ## 第15条（甲）只查到视为串通：投标无效，不处罚 -/

/-- 默认：1、2保证金从同一账户转出，两家投标无效，但没有第74条事实即不罚、
中标也不依 GPL-077 第二款无效。 -/
theorem d15_deemed_no_penalty :
    let c : Collusion.Case := { method := .publicTender, inReview := true, bidders := [1, 2, 3],
                                links := [⟨.sameBondAccount, [1, 2], true⟩] }
    (Collusion.effect c none 1).bidInvalid = true ∧ (Collusion.effect c none 1).penalty = false ∧
      (Collusion.effect c (some 1) 1).awardVoid = false := by
  decide +kernel

/-! ## 第16条（丙）中标人投标视为串通无效时中标结果的效力 -/

/-- 两个读法各自的结论（显式写出读法，不依赖 `Collusion.winnerAwardVoid` 的默认值）：`.viaGPR71`
判中标无效，`.pending` 交人工核；未涉串通的中标人不受影响。复核 r7 第8节：GPR-071 第2款只接"违反政府采购法
或者本条例规定的行为"，"视为串通"只出自87号令第37条（规章），又不是第74条的恶意串通（第15条默认不罚），
`.viaGPR71` 的依据不成立；建议默认改 `.pending`（定义在 Collusion/Effect.lean，不在本组修改范围）。 -/
theorem d16_winner_award_void :
    let c : Collusion.Case := { method := .publicTender, inReview := true, bidders := [1, 2, 3],
                                links := [⟨.sameBondAccount, [1, 2], true⟩] }
    Collusion.winnerAwardVoid c 1 .viaGPR71 = some true ∧ Collusion.winnerAwardVoid c 1 .pending = none ∧
      Collusion.winnerAwardVoid c 3 .viaGPR71 = some false ∧
      Collusion.winnerAwardVoid c 3 .pending = some false := by
  decide +kernel

/-! ## 第17条（乙）货物项目综合评分法下同品牌按一家计入"不足三家" -/

/-- 未写 `merge` 的事实记录：货物项目、综合评分法，三家通过两审，1、2同品牌。 -/
def d17Facts : Abandon.Facts :=
  { filed := [⟨1, 1, true, true, 50⟩, ⟨2, 1, true, true, 60⟩, ⟨3, 2, true, true, 50⟩]
    budget := 100, cap := none, brand31 := .comprehensive
    cancelledAt := none, illegalAt := none, cannotPay := false
    file := ⟨false, false, false, false⟩ }

/-- 默认：按一家计算，只剩两家，停止评标；切到 `merge := false` 按供应商计三家，继续。
服务项目（`brand31 := .notApplicable`）不适用第31条，默认下也按供应商计三家，继续。 -/
theorem d17_brand_counts_once :
    d17Facts.merge = true ∧ Abandon.primary d17Facts = some .fewResponsive ∧
      Abandon.primary { d17Facts with merge := false } = none ∧
      Abandon.primary { d17Facts with brand31 := .notApplicable } = none := by
  decide +kernel

/-! ## 第18条（甲）数额以下自愿招标废标后换方式也要批准 -/

/-- 默认：GPL-037 没有数额门槛，未达数额标准（`mof43 := false`）也须事先批准。 -/
theorem d18_switch_needs_approval :
    ({ Abandon.baseReq with mof43 := false, wantsOther := true } : Abandon.Request).switchApproved
        = false ∧
      ({ Abandon.baseReq with mof43 := false, wantsOther := true, approvedAt := some 1 } :
        Abandon.Request).switchApproved = true := by
  decide

/-! ## 第19条（甲）数额以上只认财政部门批准，数额以下其他部门批准也有效 -/

theorem d19_finance_above_threshold :
    ({ Abandon.baseReq with wantsOther := true, approver := .deptCity, approvedAt := some 1 } :
        Abandon.Request).switchApproved = false ∧
      ({ Abandon.baseReq with
          mof43 := false, wantsOther := true, approver := .deptCity, approvedAt := some 1 } :
        Abandon.Request).switchApproved = true := by
  decide

/-! ## 第20条（丙）截止当天截止后撤回，不扣保证金 -/

/-- 默认：截止日（第10日）截止时刻后或时刻不明的撤回都不得扣；切到 `.pending` 交人工核；
次日起在有效期内撤销可以扣。 -/
theorem d20_deadline_day_refund :
    Tender.mayRetain 10 10 60 [] (some true) = some false ∧
      Tender.mayRetain 10 10 60 [] none = some false ∧
      Tender.mayRetain 10 10 60 [] (some true) .pending = none ∧
      Tender.mayRetain 10 11 60 [] none = some true := by
  decide

/-- 一般形式：默认口径下截止当天的撤回一律不得扣。 -/
theorem d20_deadline_day_never_retained (cut dur : Nat) (hs : List Bool) (t : Option Bool) :
    Tender.mayRetain cut cut dur hs t = some false := by
  cases t with
  | none => simp [Tender.mayRetain]
  | some b => cases b <;> simp [Tender.mayRetain]

end RuleGauge.Defaults.d1

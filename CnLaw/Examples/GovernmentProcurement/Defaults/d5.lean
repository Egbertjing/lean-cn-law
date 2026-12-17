-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.LowPrice
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.Policy
import CnLaw.Semantics.Economic.GovernmentProcurement.Extern.Policy
import CnLaw.Semantics.Economic.GovernmentProcurement.Extern.Contract
import CnLaw.Semantics.Economic.GovernmentProcurement.Extern.Last

/-! 律师核对清单第93–100条、第109–123条：律师确认前代码采用的建议口径。

每条一个定理，证明默认口径下的结论（例子取自清单）；默认口径是新加的开关的（乙、丙类），
另证切到另一读法后结论改变。甲、丁类只钉住代码已有的唯一结论。各条的理由见
`docs/topics/economic/government-procurement-review.md`。 -/
namespace RuleGauge.Defaults.d5

open RuleGauge.Audit (Standards Submission)

/-! ## 第93条 财库〔2026〕2号：报价口径与最低价并列（甲） -/

/-- 报价按政策扣除前的投标报价比较：小微企业报价460（扣除10%后为414）、其余900、900，
扣除前报价不触发任何一项。 -/
theorem d93_quoted_price :
    let r : Standards := { budget := 1000, limit := 0 }
    (Audit.flags r (Audit.facts r [460, 900, 900]) { bid := ⟨1, 1, 460, 0, true⟩ }).code = 0 :=
  Deepen.LowPrice.price_basis_diverges.1

/-- 最低价并列按供应商计次（`Standards.distinct` 默认 false）：46、46、99、100 中两个46都不触发
第2项；切到按不同价格去重（`distinct := true`）则触发。 -/
theorem d93_tie_by_supplier :
    let r : Standards := { budget := 100, limit := 0 }
    let x : Submission := { bid := ⟨1, 1, 46, 0, false⟩ }
    r.distinct = false ∧
    (Audit.flags r (Audit.facts r [46, 46, 99, 100]) x).next = false ∧
    (Audit.flags { r with distinct := true }
      (Audit.facts { r with distinct := true } [46, 46, 99, 100]) x).next = true :=
  ⟨rfl, Deepen.LowPrice.tie_readings_diverge⟩

/-! ## 第94–100条 46号等 -/

/-- 第94条（甲）：大型企业与小微企业联合体，小微企业份额40%（≥30%），已出具声明函，即享受
第9条第二款的联合体扣除；附1"全部由…制造"的字样不挡这条路。 -/
theorem d94_partner_channel :
    let o : Policy.Offer :=
      { form := .joint, declared := true, accepted := true, agreement := true,
        parts := [{ maker := { size := .large }, amount := 60 },
        { maker := { size := .small }, amount := 40 }] }
    Policy.channel o = .partner := by decide

/-- 第95条（甲）：预留"一定比例"不设下限，1% 的采购文件合法。 -/
theorem d95_no_floor :
    Deepen.Policy.art12OK .reservedByJointOrSub .works 20250101
      { noUpwardSub := true, industry := true, shareRatio := some 1, ratioIsQualification := true }
      = true := by decide

/-- 第96条（甲）：工程价格分加分不以满分为限：30分价格项、加5%，最低价者得31.5分。 -/
theorem d96_no_cap :
    Deepen.Policy.worksScore .points 30 [(100, 500), (110, 0)] (100, 500) = 315000 := by decide

/-- 第97条（甲）：非公告方式邀请的预留包，合格中小企业不足三家，第10条不适用，仍是预留包。 -/
theorem d97_uninvited_stays_reserved :
    Deepen.Policy.reservedAfterInvite true false [1] = true := by decide

/-- 第98条（乙）：2022年下半年工程预留35%，默认按46号第18条文义"本办法规定的"30%衡量，未说明
也合格；2023年同样。切到19号40%的读法（`.raisedBy19`）则两年都须说明。
（review3 r7 第7点改默认；旧名 `d98_forty_needs_explanation`。） -/
theorem d98_text_thirty :
    Deepen.Policy.execReportOK19 ⟨2023, 2022, true, true, 1000, 350, 210, false⟩ true = true ∧
    Deepen.Policy.execReportOK19 ⟨2024, 2023, true, true, 1000, 350, 210, false⟩ true = true ∧
    Deepen.Policy.execReportOK19 ⟨2023, 2022, true, true, 1000, 350, 210, false⟩ true .raisedBy19 = false ∧
    Deepen.Policy.execReportOK19 ⟨2023, 2022, true, true, 1000, 350, 210, true⟩ true .raisedBy19 = true := by
  decide

/-- 第99条（甲）：各按各的转致：招标投标法工程中虚假中小企业声明走招标投标法，虚假福利单位
声明走政府采购法第77条。 -/
theorem d99_own_routes (g : Nat) (s c : Bool) :
    Formal.Policy.art20 true true g s c = .tenderLaw ∧
    Deepen.Policy.welfareFalseRoute true g s c ≠ .tenderLaw :=
  ⟨(Deepen.Policy.welfare_works_route_differs g s c).1,
    (Deepen.Policy.welfare_works_route_differs g s c).2.1⟩

/-- 第100条（乙）：默认按二级组件核算：境内组装、含60进口件的一级组件计40；认定一级组件
"能够满足判定需求"时计100。 -/
theorem d100_level2_default :
    let a : Deepen.Policy.Level1 := ⟨100, true, [⟨60, false⟩, ⟨40, true⟩]⟩
    Deepen.Policy.levelDomestic [a] = 40 ∧ Deepen.Policy.levelDomestic [a] true = 100 := by decide

/-! ## 第109–113条 采购方式与公告 -/

/-- 第109条（改）：中央单位120万–400万元的工程不必招标（条例第25条给谈判或单一来源）。谈判须有财政部令
第74号第27条第1款的情形之一（复核 r1 第1节：该款不限货物、服务）；单一来源对工程无成文情形，默认交人工核，
`sole := .noGround` 不另核情形放行，`.gpl31Analogy` 按法第31条情形核。磋商（214号第3条(五)）被条例第25条排除。 -/
theorem d109_band_negotiation (p : Extern.Route.Project) (e : Nat) (x : Extern.Route.Exemption)
    (lo : Extern.Route.centralLimit .works ≤ e) (hi : e < 4000000) (g : Route.Grounds) :
    Route.worksAllowed (Extern.Route.mustTender p .construction e [] x) .negotiation = true ∧
    (Route.worksRoute 20260601 (Extern.Route.mustTender p .construction e [] x) g .negotiation =
      some true ↔ g.negotiation = true) ∧
    Route.worksRoute 20260601 (Extern.Route.mustTender p .construction e [] x) g .sole = none ∧
    Route.worksRoute 20260601 (Extern.Route.mustTender p .construction e [] x) g .sole .noGround =
      some true ∧
    Route.worksRoute 20260601 (Extern.Route.mustTender p .construction e [] x) g .consultation =
      some false := by
  have hm := (Extern.Route.central_works_band p e x lo hi).1
  rw [hm]
  refine ⟨rfl, Route.works_negotiation_iff _ (by decide) g .pending, ?_, ?_, ?_⟩ <;> rfl

/-- 第110条（丙）：按34号竞争、扣除后非本国产品仍胜出：默认不违反第10条；另行判断为"合理的
商业条件"时则违反。 -/
theorem d110_competed_foreign :
    let fgn : Formal.Policy.ProductFacts := { transformed := false }
    Extern.Route.art10Competed 20260101 true false false true (.goods .goods .otherGoods fgn) = some true ∧
    Extern.Route.art10Competed 20260101 true false false true (.goods .goods .otherGoods fgn)
      (.judgeSeparately true) = some false := by decide

/-- 第111条（甲）：本国产品声明函随结果公告公布（34号）；50号结果公告格式没有这一栏，缺栏不因此
判格式不合格。 -/
theorem d111_with_result :
    Formal.Policy.pubTime .domesticDeclaration false = .withResult ∧
    Extern.Route.paperItem .domesticDeclaration = none := by decide

/-- 第112、123条（丙）：2020-06-15 发布、其他各项合格的招标公告，默认编制合格；切回原来的
无结论；按135号内容核对时随核对结果。 -/
theorem d112_window_no_defect :
    Extern.Last.preparedAt 20200615 .tender {} [] true true true false false = some true ∧
    Extern.Last.preparedAt 20200615 .tender {} [] true true true false false .undetermined = none ∧
    Extern.Last.preparedAt 20200615 .tender {} [] true true true false false (.ck135 false) =
      some false := by decide

/-- 第113条（甲）：地方500万元以上项目推送中央主网是分网的事，不是采购人的。 -/
theorem d113_subsite_pushes :
    Extern.Route.nationalPoster .local 5000000 = some .subsite := by decide

/-! ## 第114–116条 救济与监察 -/

/-- 第114条（乙）：逾期未处理，按法第58条"依法"：2024-01-01 起申请、属未履行法定职责的先复议，
不属的任选；此前任选。切 `.specialLaw58` 任何时候任选，切 `.npcsc105` 交人工核；日期不全不下结论。 -/
theorem d114_choice :
    Extern.Contest.relief58Default 20250601 true true = some [.reconsideration] ∧
    Extern.Contest.relief58Default 20250601 true false = some [.reconsideration, .litigation] ∧
    Extern.Contest.relief58Default 20230601 true true = some [.reconsideration, .litigation] ∧
    Extern.Contest.relief58Default 20250601 true true .specialLaw58 =
      some [.reconsideration, .litigation] ∧
    Extern.Contest.relief58Default 20250601 true true .npcsc105 = none ∧
    Extern.Contest.relief58Default 0 true true = none := by decide

/-- 第115条（乙）：默认按监察法：机关不是监察对象，国企管理人员是；切到法第69条列名则相反。 -/
theorem d115_supervision_law :
    Extern.Contest.supervised69 20250101 .adminOrgan = some false ∧
    Extern.Contest.supervised69 20250101 .soeManager = some true ∧
    Extern.Contest.supervised69 20250101 .adminOrgan .gpl69Text = some true ∧
    Extern.Contest.supervised69 20250101 .soeManager .gpl69Text = some false := by decide

/-- 第116条（甲）：2018-03-20 起，94号令、87号令援引的《行政监察法》读作监察法。 -/
theorem d116_cites_new_law (d : Nat) (h : 20180320 ≤ d) :
    Extern.Contest.supLawAt d = .law2018 :=
  Extern.Contest.cited_supervision_law.2.2 d h

/-! ## 第117–120条 -/

/-- 第117条（甲）：按公告日判断适用181号还是46号：2020-12-31 公告的工程6%合法，2021-01-01
公告的不合法；181号不给分包扣除。 -/
theorem d117_by_announcement :
    Extern.Policy.validAt { full := 600 } .works 20201231 = some true ∧
    Extern.Policy.validAt { full := 600 } .works 20210101 = some false ∧
    Extern.Policy.channel181
      { declared := true,
        parts := [{ supplier := .large, maker := .large, amount := 70 },
          { supplier := .smallMicro, maker := .smallMicro, amount := 30 }] } = .none := by decide

/-- 第118条（丙）：2019-03-20 开展、2019-04-10 评审的节能产品采购，默认按采购文件依据的第24期
清单；切到按评审日则用品目清单，切回原样则无结论。 -/
theorem d118_solicitation_list :
    Extern.Policy.greenBasisD .energy 20190320 20190410 none = some (.lists [.energy24]) ∧
    Extern.Policy.greenBasisD .energy 20190320 20190410 none .catalogue = some .catalogue ∧
    Extern.Policy.greenBasisD .energy 20190320 20190410 none .undetermined = none := by decide

/-- 第119条（甲）：按300号字面，营收7亿元、资产299万元的建筑企业为微型。 -/
theorem d119_literal_micro :
    Extern.Policy.classify .construction { revenue := 700000000, assets := 2990000 } = .micro := by
  decide

/-- 第120条（甲）：登记合同的收款人错了，财政放给他人的款不算向中标供应商付款，采购人仍欠款。 -/
theorem d120_wrong_payee_unpaid :
    Extern.Contract.gate5 .centralPilot true (some ⟨2, 100⟩) ⟨2, 100, 30⟩ true = .release ∧
    Extern.Contract.paid51 1 [⟨⟨30, 100⟩, .outside⟩] [⟨2, 30, 100⟩] 31 = some false := by decide

/-! ## 第121–123条 -/

/-- 第121条（丙）：工业项目中的进口机电设备采购，默认由外经贸部门负责；切回原样无结论。 -/
theorem d121_import_specific :
    Extern.Last.lead34D [.industry, .importedMachinery] = some .foreignTrade ∧
    Extern.Last.lead34D [.building, .importedMachinery] = some .foreignTrade ∧
    Extern.Last.lead34D [.industry, .importedMachinery] .undetermined = none := by decide

/-- 第123条（丙）：135号只列"内容"、没有格式附件，默认不算第7条的"格式"：同一份空档期公告即使
没载全135号所列内容，格式一项也不判不合格；把135号当格式时则判不合格。 -/
theorem d123_ck135_not_format :
    Extern.Last.preparedAt 20200615 .result {} [] true true true false false = some true ∧
    Extern.Last.preparedAt 20200615 .result {} [] true true true false false (.ck135 false) =
      some false ∧
    Extern.Last.preparedAt 20200615 .result {} [] true true true false false (.ck135 true) =
      some true := by decide

/-- 第122条（甲）：财库〔2007〕1号不算94号令第19条（五）的"其他条件"，第（五）项不加要求。 -/
theorem d122_no_extra_condition (z : Contest.Complaint) :
    Extern.Last.mofOther94 = [] ∧ Extern.Last.item5 Extern.Last.mofOther94 z = true :=
  ⟨rfl, rfl⟩

end RuleGauge.Defaults.d5

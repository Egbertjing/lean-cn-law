import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 数据出境办理路径：豁免情形优先与《个人信息保护法》第三十八条至第四十条的衔接

本模块属于数据合规专题，建模《促进和规范数据跨境流动规定》（2024 年规定）第三条、第四条、
第五条第一至三项、第六条的豁免情形，以及这些豁免与第五条第四项、第七条、第八条人数分支
之间的优先关系。人数分支口径：非关键信息基础设施运营者（非 CIIO）且无上述豁免情形、未触发
第七条评估时，仅当敏感个人信息 = 0 且非敏感个人信息 < 100,000 人适用第五条第四项免予办理；
1 至 9,999 人敏感个人信息或 100,000 以上不满 1,000,000 人非敏感个人信息适用第八条订立
标准合同或者通过认证（关于第五条第四项与第八条对敏感个人信息的理解分歧留待法学复核）。

规范依据（官方文本逐字核对）：

1. 《个人信息保护法》（2021-08-20 通过，2021-11-01 施行）第十三条、第三十八条、第三十九条、第四十条；
2. 《促进和规范数据跨境流动规定》（国家互联网信息办公室令第 16 号，2024-03-22 公布并施行）
   第三条至第八条、第十条；
3. 《网络数据安全管理条例》（国务院令第 790 号，2025-01-01 施行）第三十五条。

计数一律为自然数（人）。注意区分“本次出境数据属性”（`personalInfo`、`importantData`）与
“自当年 1 月 1 日起累计人数”（`nonSensitive`、`sensitive`）：本次出境不含个人信息时，当年
此前批次累计的 `nonSensitive` 或 `sensitive` 仍可能大于 0；模型仅在适用人数门槛的分支
（`personalInfo = true` 且无豁免）才读取累计人数，不因历史累计人数非零而拒绝本次不含个人信息的
豁免出境或重要数据出境。对无豁免情形且本次既不含个人信息也不含重要数据的出境，不落入第五条
第四项、第七条或第八条范围，判定函数 fail-closed 返回 `none`。
零 sorry、零 native_decide、零自定义公理。
-/

namespace CnLaw.Semantics.DataExport.Routes

/-- 出境办理路径。exempt 指免予申报安全评估、订立标准合同、通过认证。 -/
@[legal_model, legal_non_action] inductive Route where
  | exempt
  | contractOrCert
  | assessment
  deriving DecidableEq, Repr

/-- 一次向境外提供数据的情形。豁免情形是否成立由外部认定，模型只接收结论。
注意：`importantData`、`personalInfo` 及各豁免前提描述“本次”出境数据；
`nonSensitive`、`sensitive` 为“自当年 1 月 1 日起”累计出境人数（含此前批次）。 -/
@[legal_model] structure Facts where
  /-- 是否关键信息基础设施运营者。 -/
  ciio : Bool
  /-- 本次出境数据是否属于已被告知或者公开发布的重要数据（2024 年规定第二条）。 -/
  importantData : Bool
  /-- 本次出境数据是否包含个人信息。 -/
  personalInfo : Bool
  /-- 第三条：所列活动中收集和产生的数据向境外提供。 -/
  tradeActivity : Bool
  /-- 第四条：境外收集和产生的个人信息传输至境内处理后向境外提供，未引入境内个人信息或者重要数据。 -/
  overseasCollected : Bool
  /-- 第五条第一项：订立、履行个人作为一方当事人的合同所确需。 -/
  contractNeeded : Bool
  /-- 第五条第二项：跨境人力资源管理所确需。 -/
  hrNeeded : Bool
  /-- 第五条第三项：紧急情况下保护自然人生命健康和财产安全所确需。 -/
  emergency : Bool
  /-- 第六条第二款：自贸试验区内数据处理者向境外提供负面清单外的数据。 -/
  ftzOutsideList : Bool
  /-- 自当年 1 月 1 日起累计出境的非敏感个人信息人数（含此前批次，与本次是否含个人信息独立）。 -/
  nonSensitive : Nat
  /-- 自当年 1 月 1 日起累计出境的敏感个人信息人数（含此前批次，与本次是否含个人信息独立）。 -/
  sensitive : Nat
  deriving DecidableEq, Repr

/-- 第三条：所列活动中收集和产生的数据，不包含个人信息或者重要数据。 -/
@[legal_model] def art3 (f : Facts) : Bool := f.tradeActivity && !f.personalInfo && !f.importantData

/-- 第四条：境外收集和产生的个人信息传输至境内处理后向境外提供，未引入境内个人信息或者重要数据，
故须本次出境数据包含个人信息且不含重要数据时适用。 -/
@[legal_model] def art4 (f : Facts) : Bool :=
  f.overseasCollected && f.personalInfo && !f.importantData

/-- 第五条第一至三项：针对向境外提供个人信息；末句规定所称个人信息“不包括重要数据”，
故本次出境数据含重要数据时这三项不适用。 -/
@[legal_model] def art5Items123 (f : Facts) : Bool :=
  f.personalInfo && !f.importantData && (f.contractNeeded || f.hrNeeded || f.emergency)

/-- 第六条第二款：自贸试验区负面清单外数据，是否含重要数据由负面清单及外部认定，模型不作推断。 -/
@[legal_model] def art6 (f : Facts) : Bool := f.ftzOutsideList

/-- 第三条、第四条、第五条第一至三项、第六条的豁免。第五条第四项的人数豁免并入人数分支。 -/
@[legal_model] def exemptGround (f : Facts) : Bool := art3 f || art4 f || art5Items123 f || art6 f

/-- 第七条的评估触发：第一项 CIIO 出境个人信息或者重要数据；第二项非 CIIO 出境重要数据，
或者在本次向境外提供个人信息（`f.personalInfo = true`）时，自当年 1 月 1 日起累计提供
100 万人以上个人信息（不含敏感）或者 1 万人以上敏感个人信息。 -/
@[legal_model] def assessmentTrigger (f : Facts) : Bool :=
  (f.ciio && (f.personalInfo || f.importantData)) ||
  (!f.ciio &&
    (f.importantData ||
      (f.personalInfo && (decide (1000000 ≤ f.nonSensitive) || decide (10000 ≤ f.sensitive)))))

/-- 非豁免情形的办理路径分支：满足第七条评估触发条件时返回 `some .assessment`；
仅当非 CIIO 且本次包含个人信息（`!f.ciio && f.personalInfo`）时，才读取当年累计人数：
敏感个人信息为 0 且非敏感个人信息不满 10 万人适用第五条第四项返回 `some .exempt`，
其余（1 至 9,999 人敏感个人信息或 10 万以上不满 100 万人非敏感个人信息）落入第八条返回 `some .contractOrCert`；
无豁免且本次既不含个人信息也不含重要数据时不适用第五条第四项、第七条与第八条，fail-closed 返回 `none`。 -/
@[legal_model] def volumeRoute (f : Facts) : Option Route :=
  if assessmentTrigger f then some .assessment
  else if !f.ciio && f.personalInfo then
    if f.sensitive == 0 && f.nonSensitive < 100000 then some .exempt
    else some .contractOrCert
  else none

/-- 完整判定：第七条、第八条末句“属于本规定第三条、第四条、第五条、第六条规定情形的，从其规定”，
故本次出境豁免情形优先于人数分支；无豁免时按 `volumeRoute` 判定（不含个人信息的历史累计人数
不阻塞第三条豁免或重要数据安全评估路径）。 -/
@[legal_model] def route (f : Facts) : Option Route :=
  if exemptGround f then some .exempt
  else volumeRoute f

open CnLaw

/-- 2024 年规定第三条：贸易等活动非个人非重要数据豁免。 -/
@[legal_source] def srcArt3 : LawSource.SourceText where
  provision := ⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定", "2024-03-22", ArticleId.ordinary 3, "1"⟩
  quotation := "第三条 国际贸易、跨境运输、学术合作、跨国生产制造和市场营销等活动中收集和产生的数据向境外提供，不包含个人信息或者重要数据的，免予申报数据出境安全评估、订立个人信息出境标准合同、通过个人信息保护认证。"

/-- 2024 年规定第四条：境外收集个人信息过境处理豁免。 -/
@[legal_source] def srcArt4 : LawSource.SourceText where
  provision := ⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定", "2024-03-22", ArticleId.ordinary 4, "1"⟩
  quotation := "第四条 数据处理者在境外收集和产生的个人信息传输至境内处理后向境外提供，处理过程中没有引入境内个人信息或者重要数据的，免予申报数据出境安全评估、订立个人信息出境标准合同、通过个人信息保护认证。"

/-- 2024 年规定第五条：免予办理的情形（含第（一）至（四）项及末句排除重要数据）。 -/
@[legal_source] def srcArt5 : LawSource.SourceText where
  provision := ⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定", "2024-03-22", ArticleId.ordinary 5, "0"⟩
  quotation := "第五条 数据处理者向境外提供个人信息，符合下列条件之一的，免予申报数据出境安全评估、订立个人信息出境标准合同、通过个人信息保护认证：\n（一）为订立、履行个人作为一方当事人的合同，如跨境购物、跨境寄递、跨境汇款、跨境支付、跨境开户、机票酒店预订、签证办理、考试服务等，确需向境外提供个人信息的；\n（二）按照依法制定的劳动规章制度和依法签订的集体合同实施跨境人力资源管理，确需向境外提供员工个人信息的；\n（三）紧急情况下为保护自然人的生命健康和财产安全，确需向境外提供个人信息的；\n（四）关键信息基础设施运营者以外的数据处理者自当年1月1日起累计向境外提供不满10万人个人信息（不含敏感个人信息）的。\n前款所称向境外提供的个人信息，不包括重要数据。"

/-- 2024 年规定第六条：自贸试验区负面清单外数据豁免。 -/
@[legal_source] def srcArt6 : LawSource.SourceText where
  provision := ⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定", "2024-03-22", ArticleId.ordinary 6, "0"⟩
  quotation := "第六条 自由贸易试验区在国家数据分类分级保护制度框架下，可以自行制定区内需要纳入数据出境安全评估、个人信息出境标准合同、个人信息保护认证管理范围的数据清单（以下简称负面清单），经省级网络安全和信息化委员会批准后，报国家网信部门、国家数据管理部门备案。\n自由贸易试验区内数据处理者向境外提供负面清单外的数据，可以免予申报数据出境安全评估、订立个人信息出境标准合同、通过个人信息保护认证。"

/-- 2024 年规定第七条：评估触发条件。 -/
@[legal_source] def srcArt7 : LawSource.SourceText where
  provision := ⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定", "2024-03-22", ArticleId.ordinary 7, "0"⟩
  quotation := "第七条 数据处理者向境外提供数据，符合下列条件之一的，应当通过所在地省级网信部门向国家网信部门申报数据出境安全评估：\n（一）关键信息基础设施运营者向境外提供个人信息或者重要数据；\n（二）关键信息基础设施运营者以外的数据处理者向境外提供重要数据，或者自当年1月1日起累计向境外提供100万人以上个人信息（不含敏感个人信息）或者1万人以上敏感个人信息。\n属于本规定第三条、第四条、第五条、第六条规定情形的，从其规定。"

/-- 2024 年规定第八条：标准合同或者认证。 -/
@[legal_source] def srcArt8 : LawSource.SourceText where
  provision := ⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定", "2024-03-22", ArticleId.ordinary 8, "0"⟩
  quotation := "第八条 关键信息基础设施运营者以外的数据处理者自当年1月1日起累计向境外提供10万人以上、不满100万人个人信息（不含敏感个人信息）或者不满1万人敏感个人信息的，应当依法与境外接收方订立个人信息出境标准合同或者通过个人信息保护认证。\n属于本规定第三条、第四条、第五条、第六条规定情形的，从其规定。"

/-- 办理路径判定模型：豁免情形优先，仅在适用人数门槛的分支读取当年累计人数，否则按规则分流（fail-closed）。 -/
@[legal_model] def routeRule : LegalModel (Facts → Option Route) :=
  ⟨{ source := srcArt7
     methods := [.literal, .systematic]
     supporting := [⟨srcArt8, .relatedProvision, "同规定第八条规定标准合同或者认证的人数区间，仅适用于关键信息基础设施运营者以外的数据处理者向境外提供个人信息的情形，末句同样让位于第三条至第六条。"⟩,
       ⟨srcArt5, .relatedProvision, "同规定第五条列出免予办理的四项情形（前三项为特定业务豁免、第四项为非 CIIO 且敏感个人信息为 0、非敏感不满十万人），末句明确所称个人信息不包括重要数据。"⟩,
       ⟨srcArt3, .relatedProvision, "同规定第三条规定所列活动中不含个人信息或者重要数据向境外提供的免予办理情形。"⟩,
       ⟨srcArt4, .relatedProvision, "同规定第四条规定境外收集个人信息传输至境内处理后向境外提供、未引入境内个人信息或者重要数据的免予办理情形。"⟩,
       ⟨srcArt6, .relatedProvision, "同规定第六条规定自贸试验区内数据处理者向境外提供负面清单外数据的免予办理情形。"⟩]
     conclusion := "属于第三条、第四条、第五条第一至三项、第六条规定情形的免予办理；否则触发第七条评估条件的申报安全评估（其中非 CIIO 的累计人数门槛仅在本次出境包含个人信息时适用）；仅当非 CIIO 且本次包含个人信息时，敏感个人信息为 0 且非敏感累计不满十万人的按第五条第四项免予办理，其余（1 至 9,999 人敏感个人信息或 10 万以上不满 100 万人非敏感个人信息）落入第八条订立标准合同或者通过认证；无豁免且本次既不含个人信息也不含重要数据返回 none（不适用第五条第四项、第七条与第八条）。"
     assumptions := ["豁免情形是否成立、是否属于已告知或公开发布的重要数据，由外部认定。",
       "personalInfo 与 importantData 描述本次出境数据属性，nonSensitive 与 sensitive 为自当年 1 月 1 日起累计出境人数；本次不含个人信息时历史累计人数不影响第三条豁免或重要数据安全评估路径。",
       "非 CIIO 且无豁免情形、未触发安全评估时，仅敏感个人信息 = 0 且非敏感个人信息 < 100,000 人适用第五条第四项免予办理，1 至 9,999 人敏感个人信息适用第八条标准合同或认证；若存在两种读法解释分歧留待法学复核。"]
     scopeNote := "只判定申报评估、订立标准合同或认证、免予办理三道手续，不判定告知、单独同意和影响评估义务。"
     externalFacts := ["关键信息基础设施运营者身份、本次是否含重要数据与个人信息、各项豁免情形、当年累计出境人数。"] },
   route⟩


/-- 三条办理路径的原文词项与构造子映射。 -/
@[legal_model] def routeScope : LegalModel (List Route) :=
  ⟨routeRule.reading, [.exempt, .contractOrCert, .assessment]⟩

@[legal_model] def routeMapping : LegalModel.EnumerationMapping routeScope :=
  { entries := [("免予申报数据出境安全评估、订立个人信息出境标准合同、通过个人信息保护认证", [.exempt]),
                ("订立个人信息出境标准合同或者通过个人信息保护认证", [.contractOrCert]),
                ("申报数据出境安全评估", [.assessment])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-! ## 全称性质与边界定理 -/

/-- 判定在全部输入下覆尽三条路径与 `none`（无豁免的非个人非重要数据 fail-closed）。 -/
theorem route_total (f : Facts) :
    routeRule.expected f = some .exempt ∨ routeRule.expected f = some .contractOrCert ∨
      routeRule.expected f = some .assessment ∨ routeRule.expected f = none := by
  cases h : routeRule.expected f with
  | none => exact Or.inr (Or.inr (Or.inr rfl))
  | some r =>
    cases r
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))

/-- 豁免情形成立时，无论当年累计人数、是否 CIIO、是否含重要数据，路径都是免予办理。 -/
theorem exempt_ground_wins (f : Facts) (h : exemptGround f = true) :
    routeRule.expected f = some .exempt := by
  simp [routeRule, route, h]

/-- 没有豁免情形时，路径就是人数/数据类型分支。 -/
theorem no_ground_volume (f : Facts) (h : exemptGround f = false) :
    routeRule.expected f = volumeRoute f := by
  simp [routeRule, route, h]

/-- 第八条仅适用于关键信息基础设施运营者以外的数据处理者：CIIO 在人数分支及完整判定中均绝不会落入 `.contractOrCert`。 -/
theorem ciio_never_contract_or_cert (f : Facts) (hciio : f.ciio = true) :
    volumeRoute f ≠ some .contractOrCert ∧ routeRule.expected f ≠ some .contractOrCert := by
  simp only [routeRule, route, volumeRoute, hciio]
  cases exemptGround f <;> cases assessmentTrigger f <;> simp

/-- 第八条仅适用于向境外提供个人信息的情形：本次不含个人信息时在人数分支及完整判定中均绝不会落入 `.contractOrCert`。 -/
theorem non_personal_never_contract_or_cert (f : Facts) (hnp : f.personalInfo = false) :
    volumeRoute f ≠ some .contractOrCert ∧ routeRule.expected f ≠ some .contractOrCert := by
  simp only [routeRule, route, volumeRoute, hnp]
  cases exemptGround f <;> cases assessmentTrigger f <;> simp

/-- 本次不含个人信息时，当年此前累计出境人数（`nonSensitive`、`sensitive`）不影响路径判定，
不会导致第三条豁免或重要数据安全评估被拒绝或改道。 -/
theorem non_personal_route_independent_of_counts (f : Facts) (hnp : f.personalInfo = false)
    (ns s : Nat) :
    routeRule.expected { f with nonSensitive := ns, sensitive := s } = routeRule.expected f := by
  simp only [routeRule, route, exemptGround, art3, art4, art5Items123, art6,
    volumeRoute, assessmentTrigger, hnp]
  simp

/-- 人数分支返回 `none` 的充要条件：本次出境数据既不含个人信息也不含重要数据。 -/
theorem volume_none_iff (f : Facts) :
    volumeRoute f = none ↔ f.personalInfo = false ∧ f.importantData = false := by
  unfold volumeRoute assessmentTrigger
  cases hpi : f.personalInfo <;> cases hid : f.importantData <;>
    cases hciio : f.ciio <;> simp_all <;> repeat (split <;> simp_all)

/-- 完整判定返回 `none` 的充要条件：无第三至六条豁免情形，且本次出境数据既不含个人信息也不含重要数据。 -/
theorem route_none_iff (f : Facts) :
    routeRule.expected f = none ↔
      exemptGround f = false ∧ f.personalInfo = false ∧ f.importantData = false := by
  simp only [routeRule, route]
  cases hg : exemptGround f
  · simpa using volume_none_iff f
  · simp

theorem route_assessment_iff (f : Facts) :
    routeRule.expected f = some .assessment ↔
      exemptGround f = false ∧ assessmentTrigger f = true := by
  simp only [routeRule, route, volumeRoute]
  cases hg : exemptGround f <;> cases ht : assessmentTrigger f <;>
    simp <;> split <;> simp_all

theorem route_contract_iff (f : Facts) :
    routeRule.expected f = some .contractOrCert ↔
      exemptGround f = false ∧ assessmentTrigger f = false ∧
        f.ciio = false ∧ f.personalInfo = true ∧ (100000 ≤ f.nonSensitive ∨ 1 ≤ f.sensitive) := by
  simp only [routeRule, route, volumeRoute]
  cases hg : exemptGround f <;> cases ht : assessmentTrigger f <;>
    cases hciio : f.ciio <;> cases hpi : f.personalInfo <;> simp
  constructor
  · intro h
    by_cases hs : f.sensitive = 0
    · exact Or.inl (h hs)
    · exact Or.inr (by omega)
  · intro h hs
    rcases h with h1 | h2
    · exact h1
    · omega

theorem route_exempt_iff (f : Facts) :
    routeRule.expected f = some .exempt ↔
      exemptGround f = true ∨
        (assessmentTrigger f = false ∧ f.ciio = false ∧ f.personalInfo = true ∧
          f.sensitive = 0 ∧ f.nonSensitive < 100000) := by
  simp only [routeRule, route, volumeRoute]
  cases hg : exemptGround f <;> cases ht : assessmentTrigger f <;>
    cases hciio : f.ciio <;> cases hpi : f.personalInfo <;> simp

/-- 豁免优先的判定与人数分支不同时，只可能是豁免情形成立并改判为免予办理。 -/
theorem route_changes_only_to_exempt (f : Facts) (h : routeRule.expected f ≠ volumeRoute f) :
    exemptGround f = true ∧ routeRule.expected f = some .exempt := by
  cases hg : exemptGround f
  · exact absurd (no_ground_volume f hg) h
  · exact ⟨rfl, exempt_ground_wins f hg⟩

/-! ## 边界算例 -/

@[legal_auxiliary "边界算例的基准输入，无独立规则。"] private def base : Facts :=
  { ciio := false, importantData := false, personalInfo := true, tradeActivity := false,
    overseasCollected := false, contractNeeded := false, hrNeeded := false, emergency := false,
    ftzOutsideList := false, nonSensitive := 0, sensitive := 0 }

/-- 回归对照（2x2 表）：非 CIIO、敏感 0 人、无其他豁免时，年内此前已累计 0 人或 1 人非敏感个人信息，
不影响本次国际贸易（不含个人/重要数据）免予办理，也不影响本次仅含重要数据申报安全评估。 -/
theorem batch_vs_ytd_regression_table :
    routeRule.expected { base with tradeActivity := true, personalInfo := false, nonSensitive := 0 } = some .exempt ∧
    routeRule.expected { base with tradeActivity := true, personalInfo := false, nonSensitive := 1 } = some .exempt ∧
    routeRule.expected { base with importantData := true, personalInfo := false, nonSensitive := 0 } = some .assessment ∧
    routeRule.expected { base with importantData := true, personalInfo := false, nonSensitive := 1 } = some .assessment := by
  decide

/-- CIIO 出境 200 万人，但属于跨境人力资源管理所确需：按第七条末句免予办理。 -/
example : routeRule.expected { base with ciio := true, hrNeeded := true, nonSensitive := 2000000 } = some .exempt := by
  decide

/-- 同一情形没有豁免：CIIO 申报评估。 -/
example : routeRule.expected { base with ciio := true, nonSensitive := 2000000 } = some .assessment := by decide

/-- 合同所确需，但出境数据含重要数据：第五条末句下该项不适用，重要数据出境仍须评估。 -/
example : routeRule.expected { base with contractNeeded := true, importantData := true } = some .assessment := by
  decide

/-- 第三条：贸易活动数据不含个人信息、不含重要数据，无论当年此前是否累计出境过个人信息，均免予办理。 -/
example : routeRule.expected { base with tradeActivity := true, personalInfo := false, nonSensitive := 0 } = some .exempt := by decide
example : routeRule.expected { base with tradeActivity := true, personalInfo := false, nonSensitive := 1 } = some .exempt := by decide

/-- 仅含重要数据、不含个人信息、无豁免：无论当年此前是否累计出境过个人信息，均申报评估。 -/
example : routeRule.expected { base with importantData := true, personalInfo := false, nonSensitive := 0 } = some .assessment := by decide
example : routeRule.expected { base with importantData := true, personalInfo := false, nonSensitive := 1 } = some .assessment := by decide

/-- 非 CIIO，50 万人，无豁免：标准合同或认证。 -/
example : routeRule.expected { base with nonSensitive := 500000 } = some .contractOrCert := by decide

/-- 非 CIIO，敏感 5000 人、非敏感 0 人，无豁免：不满 1 万敏感个人信息仍须标准合同或认证（第八条）。 -/
example : routeRule.expected { base with sensitive := 5000 } = some .contractOrCert := by decide

/-- 第四条与重要数据：境外收集数据若包含重要数据，则不适用第四条豁免，仍须评估。 -/
example : routeRule.expected { base with overseasCollected := true, importantData := true } = some .assessment := by
  decide

/-- 非 CIIO，敏感 1 万人，无豁免：评估。 -/
example : routeRule.expected { base with sensitive := 10000 } = some .assessment := by decide

/-- CIIO 且不含个人信息与重要数据、无豁免：不适用第八条标准合同/认证，fail-closed 返回 `none`。 -/
example : routeRule.expected { base with ciio := true, personalInfo := false } = none := by decide

/-- 非 CIIO 且不含个人信息与重要数据、无豁免（即便此前累计出境过非敏感个人信息）：不适用第五条第四项、第七条与第八条，fail-closed 返回 `none`。 -/
example : routeRule.expected { base with personalInfo := false, nonSensitive := 500000 } = none := by decide

end CnLaw.Semantics.DataExport.Routes

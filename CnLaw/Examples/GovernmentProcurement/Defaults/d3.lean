-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.Basics
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.ContestCore
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.ContestSpecial
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.Contract
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.Tender
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.Policy
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.Basics
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.ContestLaw
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.Experts
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.Contract
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.Policy
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.LowPrice
import CnLaw.Semantics.Economic.GovernmentProcurement.Extern.Contract

/-! 律师核对清单第47–62条、第101–108条：律师确认前代码采用的建议口径。

每条至少一个定理证明默认口径下的结论（用清单里的例子）；有开关的（乙、丙、丁类）再证明切到
另一读法后结论变化。定义旁的注释写了理由和开关名。 -/
namespace RuleGauge.Defaults.d3

open RuleGauge.Formal.Basics (Tier Outlet sanctioner17 warnAuthority infoSupervisor
  agentSigning46 responsible)

/-! ## 第47条：总网擅改的版本不"为准"（改） -/

/-- 默认（复核 r1 第6节后改）：101号第11条第2款处理的是发布主体自己在不同媒体发的版本，以发布主体提交
给总网的版本为准；总网擅改后显示的版本不是发布主体"发布的信息"，擅改归媒体负责（第14、17条）。
切 `.displayed` 回到字面读法（以总网显示的版本为准）。 -/
theorem item47_submitted_prevails :
    let n : Formal.Basics.Delivery := ⟨.national, 1, true, [], [], 5, some 5, [some 2], false⟩
    Formal.Basics.prevailing (some n) none = some 1 ∧
    Formal.Basics.prevailing (some n) none .displayed = some 2 ∧
    responsible n = [.media] := by
  decide

/-! ## 第48条：乡镇财政不能责令改正、警告（甲） -/

/-- 建议口径：101号第16条第2款只授权县级以上财政部门，乡级预算单位的第5条监管部门没有这项权力。 -/
theorem item48_township_no_warning :
    warnAuthority (infoSupervisor .township) = false ∧
    warnAuthority (infoSupervisor .county) = true := by decide

/-! ## 第49条：总网、省级分网违规由谁处理（撤回：135号已写明） -/

/-- 财库〔2015〕135号二（三）：总网由财政部指定，地方分网由省级（含计划单列市）财政部门指定；第17条
"实施指定行为的"财政部门即此。原"条文未写"的开关撤去。 -/
theorem item49_platform_sanctioner :
    sanctioner17 ⟨.national, none⟩ = some .central ∧
    sanctioner17 ⟨.provincial, none⟩ = some .province ∧
    sanctioner17 ⟨.provincial, none⟩ true = some .planCity ∧
    sanctioner17 ⟨.otherDesignated, some .planCity⟩ = some .planCity := by decide

/-- 凡总网或省级分网都有第17条处理机关。 -/
theorem item49_platforms_always_handled (o : Outlet) (p : Bool) (h : o.medium ≠ .otherDesignated) :
    (sanctioner17 o p).isSome = true :=
  Formal.Basics.platforms_always_handled o p h

/-! ## 第50条：条例第13条"规定的时间"就是法第46条的30日，逢节假日顺延（改；"冲突"撤回） -/

/-- 第50条默认口径的判定（第三轮起用这个）。默认 `.statutory`（复核 r1 第5节）：条例第13条"规定的
时间"就是法定签约末日——通知书发出后第30日，逢节假日按87号令第85条顺延（`Fulfil.signingDeadline`，
与 `Fulfil.signingWindowOn` 同一算法；复核 r3 第6节、r7 第6节：旧 `Formal.Basics.agentSigning46`
卡死第30日不顺延）。日历没给全时：第30日内签约的判按时，否则待人工。另两种读法：
`.capped46` 协议约定、但不超过法定末日；`.asStipulated` 只看协议。 -/
def agentSigning46On (sent : Nat) (entrusted : Bool) (stipulated signed : Option Nat)
    (today : Nat) (hs : List Bool) (reading : Formal.Basics.Mandate46 := .statutory) :
    Option Bool :=
  match reading with
  | .asStipulated => Formal.Basics.agentSigning entrusted stipulated signed today
  | .statutory => match Fulfil.signingDeadline sent hs with
    | some l => Formal.Basics.agentSigning entrusted (some l) signed today
    | none => match signed with
      | some s => if s ≤ sent + 30 then Formal.Basics.agentSigning entrusted (some (sent + 30)) signed today
                  else if entrusted then none else some true
      | none => if entrusted then none else some true
  | .capped46 => match stipulated with
    | none => Formal.Basics.agentSigning entrusted none signed today
    | some d => match Fulfil.cap46 sent d hs with
      | some c => Formal.Basics.agentSigning entrusted (some c) signed today
      | none => Formal.Basics.agentSigning entrusted none signed today

/-- 默认口径下，判为按时签约就一定不晚于法定签约末日（第30日或顺延后的末日）。 -/
theorem item50_capped (sent s today : Nat) (st : Option Nat) (hs : List Bool)
    (h : agentSigning46On sent true st (some s) today hs = some true) :
    s ≤ sent + 30 ∨ ∃ l, Fulfil.signingDeadline sent hs = some l ∧ s ≤ l := by
  simp only [agentSigning46On] at h
  cases e : Fulfil.signingDeadline sent hs with
  | some l => simp [e, Formal.Basics.agentSigning] at h; exact .inr ⟨l, rfl, h⟩
  | none =>
    by_cases a : s ≤ sent + 30
    · exact .inl a
    · simp [e, a] at h

/-- 不带日历的旧入口（`Formal.Basics.agentSigning46`，默认 `.statutory`）：判为按时签约就一定在第30日内。 -/
theorem item50_capped_noCalendar (sent s today : Nat) (st : Option Nat)
    (h : Formal.Basics.agentSigning46 sent true st (some s) today = some true) : s ≤ sent + 30 := by
  simp [Formal.Basics.agentSigning46, Formal.Basics.agentSigning] at h
  omega

/-- 清单例子：协议约定第31日、第31日签约，第30日是工作日：默认判违反；切 `.asStipulated` 判按协议按时。
r7 反例：第30日周六、第31日周日，第32日（周一）签约——旧 `agentSigning46` 判违反，现判按时
（与 `Deepen.Contract.signingOn` 一致）。协议没写期限的照法定期限判；`.capped46` 下待人工。 -/
theorem item50_example :
    agentSigning46On 0 true (some 31) (some 31) 40 [false] = some false ∧
    agentSigning46On 0 true (some 31) (some 31) 40 [false] .asStipulated = some true ∧
    agentSigning46On 0 true (some 31) (some 30) 40 [false] = some true ∧
    agentSigning46On 0 true (some 32) (some 32) 40 [true, true, false] = some true ∧
    Formal.Basics.agentSigning46 0 true (some 32) (some 32) 40 = some false ∧
    Deepen.Contract.signingOn 0 32 [true, true, false] = .timely ∧
    agentSigning46On 0 true none (some 30) 40 [false] = some true ∧
    agentSigning46On 0 true none (some 30) 40 [false] .capped46 = none ∧
    agentSigning46On 0 true (some 31) (some 31) 40 [] = none := by decide

/-! ## 第51条：评审专家拒绝延伸检查的处罚依据（原"不处罚"已撤回，review3 r6 第1条） -/

/-- 27号文第27条第三款和政府采购法第71、77条不管评审专家；但27号文第1条列为制定依据的
《财政部门监督办法》（财政部令第69号）第25条（一）可责令限期改正并警告。69号令是否覆盖政府采购
监督检查未经律师确认前，代码交人工（`refusalLaw … none = none`）；确认后进财政部门处罚。
原 `item51_expert_no_penalty`（"法无明文不处罚"）已撤回。 -/
theorem item51_expert_refusal_basis :
    Formal.ContestSpecial.extensionAllowed .expert true true = true ∧
    Formal.ContestSpecial.refusalBasis .expert = none ∧
    Formal.ContestSpecial.refusalLaw .expert none = none ∧
    Formal.ContestSpecial.refusalLaw .expert (some true) = some .mof69_25_1 := by decide

/-! ## 第52条：采购人不答复质疑一律警告（乙） -/

open RuleGauge.Formal.ContestCore in
/-- 建议口径：期满未答复即警告，不问情节，也不问能否作出合理说明（`explained` 任取）；
切 `.order36` 后不严重的不警告。 -/
theorem item52_warning (cal : Contest.Calendar) (rec today d : Nat) (e : Bool)
    (h : Contest.due cal rec .reply = some d) (late : d < today) :
    unansweredWarn cal rec today none e false = some true ∧
    unansweredWarn cal rec today none false false .order36 = some false ∧
    unansweredWarn cal rec today none false true .order36 = some true := by
  have := silence_triggers36 cal rec today d h late
  have o := silence_after_last_day cal .challenge rec today d h late
  refine ⟨?_, ?_, ?_⟩
  · rw [reg68_warn_iff_overdue]; exact o
  · simp [unansweredWarn, this, effect36]
  · simp [unansweredWarn, this, effect36]

open RuleGauge.Formal.ContestCore in
/-- 默认口径下，期满后才答复也是"逾期未作处理"，同样警告（与第101条对法第81条的读法一致）。
修前：迟答复返回 `none`，能说明理由的不答复返回 `some false`（review3 r5 #2、r7 #1）。 -/
theorem item52_late_answer_warned (cal : Contest.Calendar) (rec today d r : Nat) (e s : Bool)
    (h : Contest.due cal rec .reply = some d) (late : d < r) :
    unansweredWarn cal rec today (some r) e s = some true := by
  rw [reg68_warn_iff_overdue]
  simp [overdue, Query.task, h, late]

/-! ## 第53条：87号令第72条不算法第45条的清单（丙） -/

open RuleGauge.Formal.Contract in
/-- 建议口径：财政部单独定的清单按法第45条不产生义务（`some true`），第72条按87号令本身约束；
切 `.countsAs45` 按清单核对，切 `.pending` 回到待人工。 -/
theorem item53_finance_alone :
    clauses45 (some (⟨.national, .finance, false⟩, [1, 2])) [1] = some true ∧
    clauses45 (some (⟨.national, .finance, false⟩, [1, 2])) [1] .countsAs45 = some false ∧
    clauses45 (some (⟨.national, .finance, false⟩, [1, 2])) [1] .pending = none ∧
    clauses45 (some (⟨.national, .finance, true⟩, [1, 2])) [1] = some false := by decide

/-! ## 第54条：最后报价要请所有参加谈判的供应商（乙） -/

open RuleGauge.Formal.Contract in
/-- 清单例子（4家谈判、3家被推荐、只请3家报价）：建议口径判不合规；切 `.recommendedOnly` 合规；
4家都请则建议口径合规。 -/
theorem item54_all_participants :
    let r : DesignRound := ⟨5, [1,2,3,4], 0, 1, [(1,3),(2,3),(3,4),(4,1)], [1,2,3]⟩
    let r' : DesignRound := ⟨5, [1,2,3,4], 0, 1, [(1,3),(2,3),(3,4),(4,1)], [1,2,3,4]⟩
    designRound38 true r = false ∧ designRound38 true r .recommendedOnly = true ∧
    designRound38 true r' = true := by decide

open RuleGauge.Formal.Contract in
/-- 建议口径下，合规就意味着每个参加谈判的供应商都被请去报价。 -/
theorem item54_everyone_asked (r : DesignRound) (h : designRound38 true r = true)
    (x : Nat) (hx : x ∈ r.participants) : x ∈ r.asked := by
  simp only [designRound38, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem] at h
  exact h.2 x hx

/-! ## 第55条：87号令第73条2021年起按民法典读（甲） -/

/-- 现有默认 `Extern.Contract.mof73Law` 已按民法典给结论；旧 `mof73Referral` 是"未解决"读法。 -/
theorem item55_civil_code :
    Extern.Contract.mof73Law 20230101 false = .civilCode ∧
    Formal.Contract.mof73Referral 20230101 = .unresolved := by decide

/-! ## 第56条：评标中发现违反强制性规定，停止评标、确认后重来，不问影响（乙） -/

open RuleGauge.Formal.Tender in
/-- 参数顺序：评标中发现、违反强制性规定、违反第25条第1款、影响投标、采购人确认。
默认：评标中发现强制性规定违规、经确认，不影响投标也重来；未确认不重来（停评沟通）；
只违反四项原则等、不是强制性规定的，不影响投标就不重来；切 `.impactGate` 则都要有影响。 -/
theorem item56_art65_special :
    defectRestart true true true false true = true ∧
    defectRestart true true true false false = false ∧
    defectRestart true false true false true = false ∧
    defectRestart true true true false true .impactGate = false ∧
    defectRestart false true true false true = false ∧
    defectRestart false true true true false = true := by decide

/-! ## 第57条：顺延公告不算透露获取人数（丁） -/

open RuleGauge.Formal.Tender in
/-- 建议口径：任何时点的顺延公告都不构成第28条违规；切 `.impliedCount` 则截止前的公告构成。 -/
theorem item57_notice_not_leak (deadline moment : Nat) :
    extensionNoticeBreach deadline moment = false ∧
    (moment < deadline → extensionNoticeBreach deadline moment .impliedCount = true) := by
  refine ⟨rfl, fun h => ?_⟩
  simp [extensionNoticeBreach, Formal.Tender.disclosureBreach, h]

/-! ## 第58条：本国产品政策按公告日判断（乙） -/

open RuleGauge.Formal.Policy in
/-- 清单例子：2025-12-20公告、2026-01-05评审。建议口径不适用34号；切按评审日则整单享受。 -/
theorem item58_announcement_date :
    let d : RuleGauge.Policy.DomOffer := { products := [{ domestic := true }], declared := true }
    gatedDomestic (domesticInForce 20251220 20260105) true d = .none ∧
    gatedDomestic (domesticInForce 20251220 20260105 false) true d = .whole := by decide

/-! ## 第59条：工程项目中的货物不适用34号（丙） -/

open RuleGauge.Formal.Policy in
theorem item59_works_outside :
    standardApplies .works .otherGoods = some false ∧
    standardApplies .works .otherGoods .covered = some true ∧
    standardApplies .works .otherGoods .pending = none ∧
    (toProduct .works .otherGoods { transformed := true }).inScope = false := by decide

/-! ## 第60条：整单80%按本国产品整件成本计（甲） -/

open RuleGauge.Formal.Policy in
/-- 建议口径：第三部分第二款的80%按本国产品的整件成本计，不再按组件折算；清单例子里国产组件
成本只占一半，整单仍享受20%。 -/
theorem item60_whole_product_cost :
    let a : ProductFacts := ⟨true, [⟨50, true⟩, ⟨30, false⟩], 80, some 60, none⟩
    let b : ProductFacts := ⟨false, [⟨20, false⟩], 20, none, none⟩
    let o : RuleGauge.Policy.DomOffer :=
      { products := [toProduct .goods .otherGoods a, toProduct .goods .otherGoods b],
        declared := true }
    RuleGauge.Policy.domesticTreatment true o = .whole ∧
    domesticPartCost (a.parts ++ b.parts) * 2 = allPartCost (a.parts ++ b.parts) := by decide

/-! ## 第61条：监狱企业证明不另补规定（甲） -/

open RuleGauge.Formal.Policy in
/-- 建议口径：68号没有专门责任条款，虚假证明直接适用法第77条第1款（一）（`Contest.supplier`
的 `falseBid`，罚5‰–10‰）；市级监狱不能出证明（68号第一条"省级以上"）。 -/
theorem item61_prison_general_route :
    expressLiability .prisonCertificate = false ∧
    (Contest.supplier [.falseBid true] {} 0 false false).fine = .fiveToTen ∧
    prisonQualifies true [(.cityPrison, 100)] (some .cityPrison) = false := by
  refine ⟨rfl, ?_, by decide⟩
  simp [Contest.supplier, Contest.attractsBand, Contest.directInvalid, Contest.failedNotice]

/-! ## 第62条：141号第四条之外仍须有法定方式情形（甲） -/

open RuleGauge.Route in
theorem item62_needs_method_ground :
    let a : Approval := ⟨.cityOrHigher, true, true⟩
    Formal.Policy.welfareMethodOK .goods 5000000 1000000 true a .negotiation = true ∧
    aboveThresholdRoute .goods 5000000 1000000 default true a .negotiation = false :=
  Formal.Policy.welfare_method_needs_ground

/-! ## 第101条：逾期后才作出投诉处理决定也算"逾期未作处理"（乙） -/

open RuleGauge.Deepen.ContestLaw in
theorem item101_late_decision (cal : Contest.Calendar) (rec today d x : Nat)
    (sp : List Contest.Interval) (h : Contest.due cal rec .decision sp = some d) (late : d < x)
    (seen : x ≤ today) :
    action81 cal rec today sp (some x) = some .staffDiscipline ∧
    action81 cal rec today sp (some x) .neverDecided = none := by
  obtain ⟨h1, h2⟩ := late_decision81 cal rec today d x sp h late seen
  simp [action81, h1, h2, Contest.publicAction]

/-! ## 第102条：抽取时间锚点为评审日前第2个工作日（甲） -/

open RuleGauge.Deepen.Experts in
/-- 评审日为周六（下标3）时，周四抽取合规、周三提前。 -/
theorem item102_anchor :
    drawTimeV2 [true, true, true, false] 1 3 false false false = .ordinary ∧
    drawTimeV2 [true, true, true, false] 0 3 false false false = .checkEarly := by decide

/-! ## 第103条：按年计算的期间算到对应日（丙，专家模块；其余甲） -/

open RuleGauge.Deepen.Experts in
/-- 建议口径：70岁生日当天还"不满70周岁"、记录恰满三年那天仍在"三年内"、离职恰满三年那天仍须回避；
切 `.pending` 回到待核。十五年保存期已按对应日算（2月29日起算取2月28日）。 -/
theorem item103_anniversary :
    reached 19560315 20260315 70 = some false ∧ reached 19560315 20260315 70 .pending = none ∧
    cleanWindow [20230601] 20260601 = some false ∧
    cleanWindow [20230601] 20260601 .pending = none ∧
    cleanWindow [20230601] 20260602 = some true ∧
    tieWithin (.ended 20230601) 20260601 = some true ∧
    tieWithin (.ended 20230601) 20260601 .pending = none ∧
    Deepen.Contract.yearsLastDay 20240229 15 = 20390228 := by decide

open RuleGauge.Deepen.Experts in
/-- 建议口径下，起算日之后任何一天"满 k 年"都有确定答案。 -/
theorem item103_reached_decided (s o k : Nat) (h : s ≤ o) : (reached s o k).isSome = true := by
  unfold reached
  rw [ite_eq_right (by omega)]
  split
  · rfl
  · split <;> rfl

/-! ## 第104条：19号"6月30日前"含当日（甲） -/

theorem item104_june30_inclusive :
    Deepen.Policy.provincialReport19OK (some 20220630) = true ∧
    Deepen.Policy.provincialReport19OK (some 20220701) = false := by decide

/-! ## 第105条："一般不少于30分钟"短于30分钟要有例外认定（甲） -/

theorem item105_general_thirty :
    Deepen.LowPrice.timeGivenOK 20 false = false ∧ Deepen.LowPrice.timeGivenOK 20 true = true ∧
    Deepen.LowPrice.timeGivenOK 30 false = true := by decide

/-! ## 第106条：法第59条监督检查只列六项（甲） -/

theorem item106_six_items :
    Deepen.ContestLaw.items59 = [.law, .scope, .method, .procedure, .competence, .skills] ∧
    Contest.Control.ethics ∉ Deepen.ContestLaw.items59 ∧
    Contest.Control.performance ∉ Deepen.ContestLaw.items59 := by decide

/-! ## 第107条：计划单列市政府不是"省级以上人民政府"（甲） -/

theorem item107_plan_city_not_provincial :
    Route.organized .general true (Deepen.Basics.selfApprovalOK (some .planCity)) .self = false ∧
    Route.organized .general true (Deepen.Basics.selfApprovalOK (some .province)) .self = true := by
  decide

/-! ## 第108条："境内依法设立"也约束中型企业（甲） -/

theorem item108_foreign_medium_large :
    Policy.Marks.tier { size := .medium, domestic := false } = .large ∧
    Policy.Marks.tier { size := .medium } = .medium := by decide

end RuleGauge.Defaults.d3

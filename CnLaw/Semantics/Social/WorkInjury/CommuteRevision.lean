import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Social.WorkInjury.FortyEightHours

/-!
《工伤保险条例》第十四条第（六）项与第十六条的双版本回归。
国务院令第375号（2004-01-01施行，历史文本）与第586号修改决定
（第七、八项及末段，2011-01-01施行）。来源及对照见双语映射 work-injury-commute-revision。
只检验本项。仅欠缺通勤要件时可另查第十四条其他项或第十五条。
第十六条排除事由一经认定，同一伤亡不得认定为工伤或视同工伤。
-/

namespace CnLaw.Semantics.WorkInjuryCommuteRevision

open CnLaw
open CnLaw.Semantics.WorkInjuryFortyEightHours

/-- 事故伤害的法定分类可重叠。机动车事故指事故性质，不要求职工驾驶机动车。 -/
@[legal_model] structure Accident where
  motorVehicle : Bool
  traffic : Bool
  urbanRail : Bool
  passengerFerry : Bool
  train : Bool
  deriving Repr

/-- 旧文的致伤亡因果关系和新文的法定排除事实分别由外部认定。
允许多个事由并存。各位代表本案排除事由已依法成立，不能由前科或吸毒史直接置真。
按人社部2025年意见（三）处理时，须在输入端核实本人法定原因导致伤亡。 -/
@[legal_model] structure Bars where
  causedByCrime : Bool
  causedByPublicSecurityViolation : Bool
  causedByDrunkenness : Bool
  intentionalCrime : Bool
  drunk : Bool
  drugUse : Bool
  selfHarm : Bool
  suicide : Bool
  deriving Repr

@[legal_model] def barred2003 (b : Bars) : Bool :=
  b.causedByCrime || b.causedByPublicSecurityViolation || b.causedByDrunkenness ||
    b.selfHarm || b.suicide

@[legal_model] def barred2010 (b : Bars) : Bool :=
  b.intentionalCrime || b.drunk || b.drugUse || b.selfHarm || b.suicide

@[legal_model] def listed2010 (a : Accident) : Bool :=
  a.traffic || a.urbanRail || a.passengerFerry || a.train

/-- 为比较固定同一通勤事实，不将2014年司法解释倒用于旧版。
责任输入限已作出判断的事实，未决情形另见 pendingFault。 -/
@[legal_model] structure Facts where
  onWay : Bool
  injury : Accident
  nonPrimary : Bool
  bars : Bars
  deriving Repr

/-- 司法部国家行政法规库 LawID 610，版别键用施行日。
目录见 corpus/catalog/admin_regulations_lock.json。历史提交号不充当正文摘要。 -/
inductive Revision where
  | original | amended
  deriving DecidableEq

@[legal_edition_family] def family : Edition.Family Revision :=
  ⟨"610", [(.original, ⟨⟨"610", "2004-01-01"⟩, "工伤保险条例"⟩),
           (.amended, ⟨⟨"610", "2011-01-01"⟩, "工伤保险条例"⟩)],
    by decide, by decide, by decide, by decide, []⟩

@[legal_versioned_model] def commuteRules :=
  LegalModel.Versioned.fromEditions family
    (fun (tests : (Facts → Bool) × (Bars → Bool)) (c : Facts) =>
      c.onWay && tests.1 c && !tests.2 c.bars) [
    .at .original 14 "1.6" "（六）在上下班途中，受到机动车事故伤害的；"
      (fun source => { source := source
                       methods := [.literal, .systematic, .historical]
                       supporting := [⟨family.source .original 16 "1"
                         "职工有下列情形之一的，不得认定为工伤或者视同工伤：（一）因犯罪或者违反治安管理伤亡的；（二）醉酒导致伤亡的；（三）自残或者自杀的。",
                         .relatedProvision, "历史文本第十六条全部排除事由。"⟩]
                       conclusion := "通勤机动车事故伤害须过旧版排除审查，不另查主责。"
                       scopeNote := "历史回归，限第十四条第六项。"
                       externalFacts := ["通勤、事故类型及各排除原因依法认定。"] })
      (fun c => c.injury.motorVehicle, barred2003),
    .at .amended 14 "1.6" "（六）在上下班途中，受到非本人主要责任的交通事故或者城市轨道交通、客运轮渡、火车事故伤害的；"
      (fun source => { source := source
                       methods := [.literal, .systematic]
                       supporting := [⟨family.source .amended 16 "1"
                         "职工符合本条例第十四条、第十五条的规定，但是有下列情形之一的，不得认定为工伤或者视同工伤：（一）故意犯罪的；（二）醉酒或者吸毒的；（三）自残或者自杀的。",
                         .relatedProvision, "修改决定第八项改写的排除事由。"⟩]
                       conclusion := "责任限定适用于全部列举事故，犯罪排除限故意犯罪。"
                       scopeNote := "限本项，不推定责任不明时的结果。"
                       externalFacts := ["通勤、事故类型、责任和排除事由均须核定。"] })
      (fun c => listed2010 c.injury && c.nonPrimary, barred2010)
  ]

@[legal_model] def under2003 := commuteRules.expectedAt (Edition.select .original)
@[legal_model] def under2010 := commuteRules.expectedAt (Edition.select .amended)

theorem original_formula (c : Facts) :
    under2003 c = (c.onWay && c.injury.motorVehicle && !barred2003 c.bars) := rfl

theorem amended_formula (c : Facts) :
    under2010 c = (c.onWay && listed2010 c.injury && c.nonPrimary && !barred2010 c.bars) := by
  change (c.onWay && (listed2010 c.injury && c.nonPrimary) && !barred2010 c.bars) = _
  rw [Bool.and_assoc c.onWay (listed2010 c.injury) c.nonPrimary]

/-- 新增路径的全部来源。即使是机动车事故，旧版排除也可能使两版分流。 -/
theorem gained_iff (c : Facts) :
    (under2003 c = false ∧ under2010 c = true) ↔
      c.onWay = true ∧ listed2010 c.injury = true ∧ c.nonPrimary = true ∧
      barred2010 c.bars = false ∧
      (c.injury.motorVehicle = false ∨ barred2003 c.bars = true) := by
  simp only [original_formula, amended_formula, Bool.and_eq_true, Bool.and_eq_false_iff,
    Bool.not_eq_true', Bool.not_eq_false']
  grind

/-- 退出路径的全部来源，不预设机动车事故必为交通事故。 -/
theorem lost_iff (c : Facts) :
    (under2003 c = true ∧ under2010 c = false) ↔
      c.onWay = true ∧ c.injury.motorVehicle = true ∧ barred2003 c.bars = false ∧
      (listed2010 c.injury = false ∨ c.nonPrimary = false ∨ barred2010 c.bars = true) := by
  simp only [original_formula, amended_formula, Bool.and_eq_true, Bool.and_eq_false_iff,
    Bool.not_eq_true', Bool.not_eq_false']
  grind

theorem historical_bar_iff (b : Bars) :
    barred2003 b = true ↔ b.causedByCrime = true ∨
      b.causedByPublicSecurityViolation = true ∨ b.causedByDrunkenness = true ∨
      b.selfHarm = true ∨ b.suicide = true := by
  simp [barred2003, or_assoc]

theorem revised_bar_iff (b : Bars) :
    barred2010 b = true ↔ b.intentionalCrime = true ∨ b.drunk = true ∨
      b.drugUse = true ∨ b.selfHarm = true ∨ b.suicide = true := by
  simp [barred2010, or_assoc]

/-- 在列举的每一类事故上，非本人主要责任都是必要条件。 -/
theorem revised_iff (c : Facts) :
    under2010 c = true ↔ c.onWay = true ∧
      (c.injury.traffic = true ∨ c.injury.urbanRail = true ∨
       c.injury.passengerFerry = true ∨ c.injury.train = true) ∧
      c.nonPrimary = true ∧ barred2010 c.bars = false := by
  simp [amended_formula, listed2010, and_assoc, or_assoc]

/-- 法释〔2014〕9号第六条的四类行政认定支持场景。
沿用原模块的情形细分，统一事故位承载修订版完整列举。只接入修订版。 -/
@[legal_model] def fromSupportedPattern (p : CommutePattern) (time route : Bool)
    (a : Accident) (nonPrimary : Bool) (b : Bars) : Facts :=
  ⟨commuteOnWay p time route, a, nonPrimary, b⟩

theorem existing_model_bridge (p : CommutePattern) (time route : Bool)
    (a : Accident) (nonPrimary : Bool) (b : Bars) :
    under2010 (fromSupportedPattern p time route a nonPrimary b) =
      (recognizedCommuteAccident .commuteAccident ⟨p, time, route, listed2010 a, nonPrimary⟩ &&
       !barred2010 b) := by
  rw [amended_formula]
  rfl

/-- 法释〔2014〕9号第一条第二款所涉文书缺失或不明确、行政部门已作认定而
法院尚需审查证据时，分别给出两种责任认定的后果，不将缺文书当成无责。 -/
@[legal_model] def pendingFault (way : Bool) (a : Accident) (b : Bars) : Bool × Bool :=
  (under2010 ⟨way, a, false, b⟩, under2010 ⟨way, a, true, b⟩)

theorem fault_decisive_iff (way : Bool) (a : Accident) (b : Bars) :
    (pendingFault way a b).1 ≠ (pendingFault way a b).2 ↔
      way = true ∧ listed2010 a = true ∧ barred2010 b = false := by
  simp [pendingFault, amended_formula]

/-- 限于条例施行以来的事故。以2011年1月1日为界，完成指工伤认定已经完成。 -/
@[legal_model] structure Timing where
  injuredBeforeRevision : Bool
  completedBeforeRevision : Bool

@[legal_model] def applyRevision (t : Timing) (c : Facts) : Bool :=
  if t.injuredBeforeRevision && t.completedBeforeRevision then under2003 c else under2010 c

@[legal_model] def routeModel :
    LegalModel (CommutePattern → Bool → Bool → Accident → Bool → Bars → Facts) :=
  ⟨{ source := ⟨⟨.registered "work_injury_admin_interp", "2014-06-18", 6, "1"⟩,
       "对社会保险行政部门认定下列情形为“上下班途中”的，人民法院应予支持：（一）在合理时间内往返于工作地与住所地、经常居住地、单位宿舍的合理路线的上下班途中；（二）在合理时间内往返于工作地与配偶、父母、子女居住地的合理路线的上下班途中；（三）从事属于日常工作生活所需要的活动，且在合理时间和合理路线的上下班途中；（四）在合理时间内其他合理路线的上下班途中。"⟩
     methods := [.literal, .systematic]
     conclusion := "四类行政认定在相应时间、路线条件下支持通勤事实，其余要件分别输入。"
     scopeNote := "法释〔2014〕9号自2014年9月1日施行。未命中不推出法院必须否定。"
     externalFacts := ["行政认定所属情形、出行目的、时间与路线合理性。"] },
   fromSupportedPattern⟩

@[legal_model] def evidenceModel : LegalModel (Bool → Accident → Bars → Bool × Bool) :=
  ⟨{ source := ⟨⟨.registered "work_injury_admin_interp", "2014-06-18", 1, "2"⟩,
       "前述法律文书不存在或者内容不明确，社会保险行政部门就前款事实作出认定的，人民法院应当结合其提供的相关证据依法进行审查。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "work_injury_admin_interp", "2014-06-18", 1, "1"⟩,
       "人民法院审理工伤认定行政案件，在认定是否存在《工伤保险条例》第十四条第（六）项“本人主要责任”、第十六条第（二）项“醉酒或者吸毒”和第十六条第（三）项“自残或者自杀”等情形时，应当以有权机构出具的事故责任认定书、结论性意见和人民法院生效裁判等法律文书为依据，但有相反证据足以推翻事故责任认定书和结论性意见的除外。"⟩,
       .relatedProvision, "第一款区分文书依据及相反证据足以推翻的例外。"⟩,
       ⟨⟨⟨.registered "work_injury_admin_interp", "2014-06-18", 1, "3"⟩,
       "《工伤保险条例》第十六条第（一）项“故意犯罪”的认定，应当以刑事侦查机关、检察机关和审判机关的生效法律文书或者结论性意见为依据。"⟩,
       .relatedProvision, "故意犯罪另依第三款认定。"⟩,
       ⟨(commuteRules.ruleAt (Edition.select .amended)).reading.source,
       .relatedProvision, "仅修订版通勤条款要求非本人主要责任。"⟩]
     conclusion := "责任仍待证据审查时并列计算本人主责与非本人主责的效果。"
     assumptions := ["成对输出服务于敏感性分析，条文未要求双重裁判。"]
     scopeNote := "限2014年司法解释适用场景，不由缺件推出责任比例。" },
   pendingFault⟩

@[legal_model] def transitionModel : LegalModel (Timing → Facts → Bool) :=
  ⟨{ source := ⟨⟨.pending "state-council-order-586" "国务院关于修改《工伤保险条例》的决定",
       "2010-12-20", .body, "末段"⟩,
       "本条例施行后本决定施行前受到事故伤害或者患职业病的职工尚未完成工伤认定的，依照本决定的规定执行。"⟩
     methods := [.literal, .historical]
     supporting := [⟨(commuteRules.ruleAt (Edition.select .original)).reading.source,
       .historicalText, "修改前的通勤条款。"⟩,
       ⟨(commuteRules.ruleAt (Edition.select .amended)).reading.source,
       .relatedProvision, "修改后的通勤条款。"⟩]
     conclusion := "修订施行时旧事故尚未完成认定的也按修订版计算。"
     scopeNote := "第586号令末段，仅比较事故伤害，不处理再审或撤销。"
     externalFacts := ["事故发生阶段及2011年1月1日认定完成状态。"] },
   applyRevision⟩

theorem transition (c : Facts) (completed : Bool) :
    applyRevision ⟨true, false⟩ c = under2010 c ∧
    applyRevision ⟨false, completed⟩ c = under2010 c ∧
    (applyRevision ⟨true, false⟩ c ≠ applyRevision ⟨true, true⟩ c ↔
      under2010 c ≠ under2003 c) := by
  exact ⟨rfl, rfl, Iff.rfl⟩

/-- 当新排除在本案也触发旧排除，且满足新事故及责任要件时，旧版通过蕴含新版通过。
不把吸毒与违反治安管理等事实在所有案件中强制绑定。 -/
theorem retained_when_bars_overlap (c : Facts)
    (accident : listed2010 c.injury = true) (responsibility : c.nonPrimary = true)
    (overlap : barred2010 c.bars = true → barred2003 c.bars = true)
    (old : under2003 c = true) : under2010 c = true := by
  simp [original_formula] at old
  simp [amended_formula, accident, responsibility, old.1.1]
  grind

@[legal_auxiliary "仅供回归测试的合成输入或成对输出，不增加法定判断"]
private def road : Accident := ⟨true, true, false, false, false⟩
@[legal_auxiliary "仅供回归测试的合成输入或成对输出，不增加法定判断"]
private def clearBars : Bars := ⟨false, false, false, false, false, false, false, false⟩

/-- 无其他排除的通勤伤害。机动车交通事故本人主责与纯自行车交通事故非主责
分别反驳两个包含方向。 -/
theorem incomparable :
    (∃ c, under2003 c = true ∧ under2010 c = false) ∧
    (∃ c, under2003 c = false ∧ under2010 c = true) := by
  exact ⟨⟨⟨true, road, false, clearBars⟩, rfl, rfl⟩,
    ⟨⟨true, { road with motorVehicle := false }, true, clearBars⟩, rfl, rfl⟩⟩

/-- 测试按历史、修订顺序输出。 -/
@[legal_auxiliary "仅供回归测试的合成输入或成对输出，不增加法定判断"]
private def compareEditions (a : Accident) (b : Bars) (nonPrimary := true)
    (onWay := true) : Bool × Bool :=
  let c : Facts := ⟨onWay, a, nonPrimary, b⟩
  (under2003 c, under2010 c)

example : compareEditions road clearBars = (true, true) := rfl
example : compareEditions road clearBars true false = (false, false) := rfl
example : compareEditions ⟨false, false, false, false, false⟩ clearBars =
    (false, false) := rfl
example : compareEditions ⟨false, false, true, false, false⟩ clearBars =
    (false, true) := rfl
example : compareEditions ⟨false, false, false, true, false⟩ clearBars =
    (false, true) := rfl
example : compareEditions ⟨false, false, false, false, true⟩ clearBars =
    (false, true) := rfl
example : compareEditions ⟨false, false, false, false, true⟩ clearBars false =
    (false, false) := rfl

-- 仅因过失犯罪伤亡，随后对照故意犯罪。责任比例与犯罪事实独立给定。
example : compareEditions road { clearBars with causedByCrime := true } =
    (false, true) := rfl
example : compareEditions road { clearBars with causedByCrime := true, intentionalCrime := true } =
    (false, false) := rfl
example : compareEditions road { clearBars with causedByPublicSecurityViolation := true } =
    (false, true) := rfl
example : compareEditions road { clearBars with causedByDrunkenness := true, drunk := true } =
    (false, false) := rfl
-- 单独翻转新版吸毒排除位只作分支测试，不断言实际案件必能排除旧版治安事由。
example : compareEditions road { clearBars with drugUse := true } = (true, false) := rfl
example : compareEditions road
    { clearBars with drugUse := true, causedByPublicSecurityViolation := true } =
    (false, false) := rfl
example : compareEditions road { clearBars with selfHarm := true } = (false, false) := rfl
example : compareEditions road { clearBars with suicide := true } = (false, false) := rfl

example : pendingFault true road clearBars = (false, true) := rfl
example : pendingFault false road clearBars = (false, false) := rfl
example : applyRevision ⟨true, false⟩ ⟨true, road, false, clearBars⟩ = false := rfl
example : applyRevision ⟨true, true⟩ ⟨true, road, false, clearBars⟩ = true := rfl

theorem evidence_exact (way : Bool) (a : Accident) (b : Bars) :
    evidenceModel.expected way a b =
      (false, way && listed2010 a && !barred2010 b) := by
  simp [evidenceModel, pendingFault, amended_formula]

theorem route_exact (p : CommutePattern) (time route : Bool) (a : Accident)
    (nonPrimary : Bool) (b : Bars) :
    routeModel.expected p time route a nonPrimary b =
      fromSupportedPattern p time route a nonPrimary b := rfl

theorem transition_exact (t : Timing) (c : Facts) :
    transitionModel.expected t c = applyRevision t c := rfl

example :
    let ferry : Accident := ⟨false, false, false, true, false⟩
    evidenceModel.expected true ferry clearBars = (false, true) ∧
    evidenceModel.expected false ferry clearBars = (false, false) ∧
    evidenceModel.expected true ferry { clearBars with drugUse := true } =
      (false, false) := by decide

end CnLaw.Semantics.WorkInjuryCommuteRevision

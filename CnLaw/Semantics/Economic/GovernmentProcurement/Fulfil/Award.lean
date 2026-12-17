-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.Procedure
namespace RuleGauge.Fulfil

/-! Award-stage audit, one workday ordinal per externally checked event. -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Source where
  | own (finished : Nat)
  | viaAgency (finished sent received : Nat)
  deriving Repr, DecidableEq

@[legal_model] def reportOK : Source → Bool
  | .own _ => true
  | .viaAgency f s r => onTime f s 2 && decide (s ≤ r)

@[legal_model] def chronology : Source → Bool
  | .own _ => true
  | .viaAgency f s r => decide (f ≤ s ∧ s ≤ r)

@[legal_model] def decisionAnchor : Source → Nat
  | .own finished => finished
  | .viaAgency _ _ received => received

@[legal_model] def awardOnTime (source : Source) (decided : Nat) :=
  onTime (decisionAnchor source) decided 5

@[legal_model] def ordinaryTimeline (source : Source) (decided posted issued : Nat) :=
  reportOK source && awardOnTime source decided &&
  onTime decided posted 2 && onTime decided issued 2

/-- Sending and receipt are distinct events. An arbitrary upper bound from
    completion cannot be derived without a delivery bound. -/
theorem no_end_to_end_limit (bound : Nat) :
    ∃ receipt notice, ordinaryTimeline (.viaAgency 0 2 receipt)
      (receipt+5) notice notice = true ∧ bound < notice := by
  refine ⟨bound+2, bound+9, ?_, by omega⟩
  simp [ordinaryTimeline, reportOK, awardOnTime, onTime, decisionAnchor]
  <;> omega

theorem same_day_receipt_limit (f r a p n : Nat)
    (ok : ordinaryTimeline (.viaAgency f r r) a p n = true) : p ≤ f+9 ∧ n ≤ f+9 := by
  simp only [ordinaryTimeline, reportOK, awardOnTime, decisionAnchor, Bool.and_eq_true,
    onTime_iff, decide_eq_true_eq] at ok
  omega

@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive Outcome where
  | waiting | selected (id : Nat) | presumed (id : Nat)
  | pendingTie | reasonReview | badChoice | inconsistent
  deriving Repr, DecidableEq, BEq

/-- Only top-ranked candidates enter this list. Flags denote the chosen lawful
    tie mechanism. No source of randomness is supplied by this function. -/
@[legal_model] def choose (leaders : List Nat) (choice : Nat) (specified usedSpecified random : Bool) : Outcome :=
  if !leaders.contains choice then .badChoice
  else if leaders.eraseDups.length == 1 then .selected choice
  else if (if specified then usedSpecified else random) then .selected choice
  else .pendingTie

/-- The agency branch is the case with an observed report receipt under MOF87-68.
    An unanswered own-procurement deadline is flagged for human review. -/
@[legal_model] def overdue (source : Source) (now : Nat) (leaders : List Nat) (lawfulReason : Bool) : Outcome :=
  if !chronology source || now < decisionAnchor source || leaders.isEmpty then .inconsistent
  else if now ≤ decisionAnchor source + 5 then .waiting
  else if lawfulReason then .reasonReview
  else match source, leaders.eraseDups with
    | .viaAgency .., [x] => .presumed x
    | .viaAgency .., _ => .pendingTie
    | .own _, _ => .reasonReview

theorem no_default_at_deadline (f s r id : Nat) (hf : f ≤ s) (hs : s ≤ r) :
    overdue (.viaAgency f s r) (r+5) [id] false = .waiting := by
  simp [overdue, decisionAnchor, chronology, hf, hs] <;> grind

theorem unique_after_deadline (f s r id now : Nat) (hf : f ≤ s) (hs : s ≤ r) (late : r+5 < now) :
    overdue (.viaAgency f s r) now [id] false = .presumed id := by
  have hn : ¬ now < r := by omega
  have hd : ¬ now ≤ r+5 := by omega
  have justOne : [id].eraseDups = [id] := by rfl
  simp [overdue, decisionAnchor, chronology, hf, hs, hn, hd, justOne]

theorem no_backward_presumption :
    overdue (.viaAgency 1 4 2) 9 [7] false = .inconsistent := by decide

theorem no_tie_autopick :
    overdue (.viaAgency 0 1 1) 7 [7,9] false = .pendingTie ∧
    choose [7,9] 7 true false true = .pendingTie ∧
    choose [7,9] 7 false false true = .selected 7 := by decide

@[legal_model] structure Announcement where
  designated : Bool
  contactAndProject : Bool
  supplierAndAmount : Bool
  itemDetails : Bool
  experts : Bool
  docsPublishedTogether : Bool
  durationWorkdays : Nat
  includesDuration : Bool
  recommendedInvitations : Bool
  listAndReasons : Bool
  simultaneous : Bool
  excludedInformed : Bool
  othersScoresAndRanks : Bool
  publicEvaluatedPrice : Bool
  publicTotalScore : Bool
  deriving Repr

@[legal_model] def baseNotice (a : Announcement) :=
  a.designated && a.contactAndProject && a.supplierAndAmount && a.itemDetails &&
  a.experts && a.docsPublishedTogether

/-- Whether the result notice also published, under the lowest evaluated price method, the
winner's evaluated price after policy deductions ("因落实政府采购政策等原因进行价格扣除后中标、
成交供应商的评审报价"), or under comprehensive scoring the winner's total score ("中标、成交供应商
的评审总得分") — 财办库〔2023〕243号第二项. -/
@[legal_model] def extraDisclosure (m : Method) (a : Announcement) :=
  match m with
  | .price => a.publicEvaluatedPrice
  | .comprehensive => a.publicTotalScore

/-- MOF87-069 by itself: notice contents, one-workday period, issued with the notice letter,
recommended list and reasons for invitations, reasons to excluded bidders, and under
comprehensive scoring each loser told its own score and rank. 87号令第69条、条例第43条本身
不要求公告评审报价或评审总得分；该要求来自财办库〔2023〕243号第二项，见 `tenderNotice243`。 -/
@[legal_model] def tenderNotice (m : Method) (a : Announcement) :=
  baseNotice a && a.includesDuration && a.durationWorkdays == 1 && a.simultaneous &&
    (!a.recommendedInvitations || a.listAndReasons) && a.excludedInformed &&
    (decide (m = .price) || a.othersScoresAndRanks)

/-- Under comprehensive scoring the MOF87-069 check needs each loser told its own score and
rank (MOF87-069 last sentence). -/
theorem comprehensive_notice (a : Announcement)
    (ok : tenderNotice .comprehensive a = true) : a.othersScoresAndRanks = true := by
  simp [tenderNotice] at ok
  exact ok.2

/-- 87号令第69条 joined with 财办库〔2023〕243号第二项. `postedKey`: date the result notice was
published (`yyyymmdd`). Published before 2023-12-08: MOF87-069 alone. From that day the
notice must also carry the evaluated price after deductions (lowest evaluated price) or the
winner's total score (comprehensive scoring). No date: a notice failing MOF87-069 or one
carrying the extra item is decided; otherwise `none` (施行日待核). 第三轮更正：上一轮以
"87号令第69条、条例第43条、50号格式均无此要求"为由去掉了这一项，理由不成立。 -/
@[legal_model] def tenderNotice243 (postedKey : Option Nat) (m : Method) (a : Announcement) : Option Bool :=
  if !tenderNotice m a then some false
  else match postedKey with
    | some k => some (decide (k < effective243) || extraDisclosure m a)
    | none => if extraDisclosure m a then some true else none

/-- 2023-12-08起：通过的公告一定载明评审报价（最低评标价法）或评审总得分（综合评分法），
且满足87号令第69条。 -/
theorem score_needed_after_243 (k : Nat) (m : Method) (a : Announcement)
    (hk : effective243 ≤ k) (ok : tenderNotice243 (some k) m a = some true) :
    tenderNotice m a = true ∧ extraDisclosure m a = true := by
  have nk : ¬ k < effective243 := by omega
  unfold tenderNotice243 at ok
  cases h : tenderNotice m a <;> simp_all

/-- 施行日前发布的公告只按87号令第69条。 -/
theorem mof69_alone_before_243 (k : Nat) (m : Method) (a : Announcement)
    (hk : k < effective243) : tenderNotice243 (some k) m a = some (tenderNotice m a) := by
  unfold tenderNotice243
  cases h : tenderNotice m a <;> simp [hk]

/-- r3 第2节反例：综合评分法、满足第69条各项、公告未载中标人评审总得分。修前（以及施行日前）
判合格；2024年发布判不合格；补上总得分合格；日期缺时待核。最低价法未载扣除后评审报价同理。 -/
theorem notice_243_cases :
    let b : Announcement := ⟨true, true, true, true, true, true, 1, true, false, false,
      true, true, true, false, false⟩
    tenderNotice .comprehensive b = true ∧
    tenderNotice243 (some 20231201) .comprehensive b = some true ∧
    tenderNotice243 (some 20240301) .comprehensive b = some false ∧
    tenderNotice243 (some 20240301) .comprehensive { b with publicTotalScore := true } = some true ∧
    tenderNotice243 none .comprehensive b = none ∧
    tenderNotice243 (some 20240301) .price b = some false ∧
    tenderNotice243 (some 20240301) .price { b with publicEvaluatedPrice := true } = some true := by
  decide

theorem simultaneous_required (a : Announcement) (m : Method) (h : a.simultaneous = false) :
    tenderNotice m a = false := by simp [tenderNotice, h]

@[legal_model] def bindingRisk (noticeSent unlawfulChange withdrew justified : Bool) :=
  noticeSent && (unlawfulChange || (withdrew && !justified))

theorem unjustified_withdrawal (change : Bool) :
    bindingRisk true change true false = true := by simp [bindingRisk]

end RuleGauge.Fulfil

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Fulfil.Award

@[legal_model] def ruleGPR043 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 43, "条文"⟩,
      "采购代理机构应当自评审结束之日起2个工作日内将评审报告送交采购人。采购人应当自收到评审报告之日起5个工作日内在评审报告推荐的中标或者成交候选人中按顺序确定中标或者成交供应商。采购人或者采购代理机构应当自中标、成交供应商确定之日起2个工作日内，发出中标、成交通知书，并在省级以上人民政府财政部门指定的媒体上公告中标、成交结果，招标文件、竞争性谈判文件、询价通知书随中标、成交结果同时公告。中标、成交结果公告内容应当包括采购人和采购代理机构的名称、地址、联系方式，项目名称和项目编号，中标或者成交供应商名称、地址和中标或者成交金额，主要中标或者成交标的的名称、规格型号、数量、单价、服务要求以及评审专家名单。"⟩
    methods := [.literal, .systematic]
    conclusion := "报告发出与收到分离、依序确定、通知和公告内容；按顺序即取报告排序第一位；随结果公告的文件按采购方式对应"
    scopeNote := "仅剩判断：“送交”指发出还是送达（原文未明，模型分开记录）"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 68, "条文"⟩,
      "采购代理机构应当在评标结束后2个工作日内将评标报告送采购人。采购人应当自收到评标报告之日起５个工作日内，在评标报告确定的中标候选人名单中按顺序确定中标人。中标候选人并列的，由采购人或者采购人委托评标委员会按照招标文件规定的方式确定中标人；招标文件未规定的，采取随机抽取的方式确定。采购人自行组织招标的，应当在评标结束后5个工作日内确定中标人。采购人在收到评标报告5个工作日内未按评标报告推荐的中标候选人顺序确定中标人，又不能说明合法理由的，视同按评标报告推荐的顺序确定排名第一的中标候选人为中标人。"⟩, .companionNorm, "自办及委托分轨、并列、逾期无理由视同首名；按排名取最高名次者，并列按文件方式或随机"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 69, "条文"⟩,
      "采购人或者采购代理机构应当自中标人确定之日起2个工作日内，在省级以上财政部门指定的媒体上公告中标结果，招标文件应当随中标结果同时公告。中标结果公告内容应当包括采购人及其委托的采购代理机构的名称、地址、联系方式，项目名称和项目编号，中标人名称、地址和中标金额，主要中标标的的名称、规格型号、数量、单价、服务要求，中标公告期限以及评审专家名单。中标公告期限为1个工作日。邀请招标采购人采用书面推荐方式产生符合资格条件的潜在投标人的，还应当将所有被推荐供应商名单和推荐理由随中标结果同时公告。在公告中标结果的同时，采购人或者采购代理机构应当向中标人发出中标通知书；对未通过资格审查的投标人，应当告知其未通过的原因；采用综合评分法评审的，还应当告知未中标人本人的评审得分与排序。"⟩, .companionNorm, "两工作日内公告、期限一天、同时发书和个别告知；公告与通知书同日、未通过资格审查者告知原因、综合评分法逐个告知未中标人本人得分排序；与财办库〔2023〕243号第二项衔接：2023-12-08起发布的结果公告，最低评标价法须载价格扣除后的评审报价，综合评分法须载中标人评审总得分，施行前发布的只按本条"⟩] }
  (
    @RuleGauge.Fulfil.reportOK,
    @RuleGauge.Fulfil.chronology,
    @RuleGauge.Fulfil.decisionAnchor,
    @RuleGauge.Fulfil.awardOnTime,
    @RuleGauge.Fulfil.ordinaryTimeline,
    @RuleGauge.Fulfil.choose,
    @RuleGauge.Fulfil.baseNotice)

@[legal_model] def ruleMOF87068 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 68, "条文"⟩,
      "采购代理机构应当在评标结束后2个工作日内将评标报告送采购人。采购人应当自收到评标报告之日起５个工作日内，在评标报告确定的中标候选人名单中按顺序确定中标人。中标候选人并列的，由采购人或者采购人委托评标委员会按照招标文件规定的方式确定中标人；招标文件未规定的，采取随机抽取的方式确定。采购人自行组织招标的，应当在评标结束后5个工作日内确定中标人。采购人在收到评标报告5个工作日内未按评标报告推荐的中标候选人顺序确定中标人，又不能说明合法理由的，视同按评标报告推荐的顺序确定排名第一的中标候选人为中标人。"⟩
    methods := [.literal, .systematic]
    conclusion := "自办及委托分轨、并列、逾期无理由视同首名；按排名取最高名次者，并列按文件方式或随机"
    scopeNote := "仅剩判断：未按顺序定标能否说明合法理由；自行组织招标时视同规则的起算点原文未明（原文以收到评标报告起算），转人工" }
  @RuleGauge.Fulfil.overdue

@[legal_model] def ruleMOF87069 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 69, "条文"⟩,
      "采购人或者采购代理机构应当自中标人确定之日起2个工作日内，在省级以上财政部门指定的媒体上公告中标结果，招标文件应当随中标结果同时公告。中标结果公告内容应当包括采购人及其委托的采购代理机构的名称、地址、联系方式，项目名称和项目编号，中标人名称、地址和中标金额，主要中标标的的名称、规格型号、数量、单价、服务要求，中标公告期限以及评审专家名单。中标公告期限为1个工作日。邀请招标采购人采用书面推荐方式产生符合资格条件的潜在投标人的，还应当将所有被推荐供应商名单和推荐理由随中标结果同时公告。在公告中标结果的同时，采购人或者采购代理机构应当向中标人发出中标通知书；对未通过资格审查的投标人，应当告知其未通过的原因；采用综合评分法评审的，还应当告知未中标人本人的评审得分与排序。"⟩
    methods := [.literal, .systematic]
    conclusion := "两工作日内公告、期限一天、同时发书和个别告知；公告与通知书同日、未通过资格审查者告知原因、综合评分法逐个告知未中标人本人得分排序；与财办库〔2023〕243号第二项衔接：2023-12-08起发布的结果公告，最低评标价法须载价格扣除后的评审报价，综合评分法须载中标人评审总得分，施行前发布的只按本条"
    scopeNote := "无（公告各项内容与发布日为事实输入；发布日缺且公告未载评审报价/总得分时返回待核）" }
  (
    @RuleGauge.Fulfil.extraDisclosure,
    @RuleGauge.Fulfil.tenderNotice,
    @RuleGauge.Fulfil.tenderNotice243)

@[legal_model] def ruleMOF87070 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 70, "条文"⟩,
      "中标通知书发出后，采购人不得违法改变中标结果，中标人无正当理由不得放弃中标。"⟩
    methods := [.literal, .systematic]
    conclusion := "违法改判或无正当理由放弃；与法第46条对照：本条加了“违法”“无正当理由”限定"
    scopeNote := "仅剩判断：改变中标结果是否“违法”、放弃中标有无“正当理由”、法律责任内容" }
  @RuleGauge.Fulfil.bindingRisk

end RuleGauge.Sources.Fulfil.Award

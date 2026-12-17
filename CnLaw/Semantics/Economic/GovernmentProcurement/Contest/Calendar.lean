-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender.Time

/-! Days are zero-based indices into an externally verified calendar.
Working-day deadlines exclude the initiating date. An absent closing
date means the horizon is too short, never an automatic extension. -/
namespace RuleGauge.Contest

@[legal_model] abbrev Calendar := List Bool

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Task where
  | inquiry | challenge | reply | complaint | inspect | supplement | decline
  | forward | defence | decision
  deriving DecidableEq, Repr

@[legal_model] def Task.days : Task → Nat
  | .inquiry | .decline => 3
  | .challenge | .reply => 7
  | .complaint => 15
  | .inspect | .supplement | .defence => 5
  | .forward => 8
  | .decision => 30

@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive Delay where
  | inspect | test | appraise | expert | supplement
  deriving DecidableEq, Repr

@[legal_model] structure Interval where
  kind : Delay
  sent : Nat
  feedback : Nat
  deriving DecidableEq, Repr

/-- Explicit convention for Art. 27. Count (sent, feedback], or include
the dispatch day for sensitivity analysis. Invalid spans are rejected. -/
@[legal_model] def Interval.covers (inc : Bool) (d : Nat) (i : Interval) : Bool :=
  decide ((if inc then i.sent ≤ d else i.sent < d) ∧ d ≤ i.feedback)

@[legal_model] def available (cal : Calendar) (start : Nat) (stops : List Interval) (inc : Bool) : List Nat :=
  (List.range cal.length).filter fun d =>
    decide (start < d) && cal[d]?.getD false && !stops.any (Interval.covers inc d)

@[legal_model] def due (cal : Calendar) (start : Nat) (task : Task)
    (stops : List Interval := []) (inc : Bool := false) : Option Nat :=
  let used := if task = .decision then stops else []
  if used.any (fun i => decide (i.feedback < i.sent ∨ i.sent < start)) then none
  else (available cal start used inc)[task.days - 1]?

theorem available_iff (cal : Calendar) (s d : Nat) (sp : List Interval) (inc : Bool) :
    d ∈ available cal s sp inc ↔ d < cal.length ∧ s < d ∧
    cal[d]?.getD false = true ∧ ∀ i ∈ sp, Interval.covers inc d i = false := by
  simp [available,and_assoc]

theorem due_after_start {cal : Calendar} {s d : Nat} {t : Task} {sp : List Interval}
    {inc : Bool} (h : due cal s t sp inc = some d) :
    s < d ∧ d < cal.length ∧ cal[d]?.getD false = true := by
  simp only [due] at h
  generalize (if t = Task.decision then sp else []) = used at h
  split at h
  · contradiction
  · have hm := List.mem_of_getElem? h
    obtain ⟨a,b,c,_⟩ := (available_iff ..).mp hm
    exact ⟨b,a,c⟩

theorem no_double_count (cal : Calendar) (s : Nat) (i : Interval)
    (rest : List Interval) (inc : Bool) :
    due cal s .decision (i::i::rest) inc = due cal s .decision (i::rest) inc := by
  simp only [due,ite_true,available,List.any_cons,← Bool.or_assoc,Bool.or_self]

theorem extra_exclusion (cal : Calendar) (s d : Nat) (i : Interval)
    (rest : List Interval) (inc : Bool) (h : d ∈ available cal s (i::rest) inc) :
    d ∈ available cal s rest inc := by
  simp only [available_iff,List.forall_mem_cons] at *
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩

theorem decision_only (cal : Calendar) (s : Nat) (t : Task) (sp : List Interval)
    (inc : Bool) (h : t ≠ .decision) :
    due cal s t sp inc = due cal s t [] inc := by
  simp [due,h]

@[legal_model] structure Filing where
  received : Nat
  mailed : Option Nat := none
  deriving Repr

@[legal_model] def Filing.day (f : Filing) := f.mailed.getD f.received

@[legal_model] def postBy (start last : Nat) (f : Filing) : Bool :=
  decide (start ≤ f.day ∧ f.day ≤ last ∧ f.day ≤ f.received)

theorem postBy_iff (s e : Nat) (f : Filing) :
    postBy s e f = true ↔ s ≤ f.day ∧ f.day ≤ e ∧ f.day ≤ f.received := by
  simp [postBy]

theorem transit_irrelevant (s e p a b : Nat) (ha : p ≤ a) (hb : p ≤ b) :
    postBy s e ⟨a,some p⟩ = postBy s e ⟨b,some p⟩ := by
  simp [postBy,Filing.day,ha,hb]

/-- A written suspension notice has its own calendar-day cap. No review
clock stoppage is inferred. Day zero here is receipt, with immediate effect.
`holidaysFromLast` flags each date from the nominal last day `receipt + min days 30`
in the sense of MOF94-042 "节假日" (externally verified; not the Order 87 wording
"国家法定节假日"). The default `[]` means no calendar was supplied. -/
@[legal_model] structure Pause where
  receipt : Nat
  days : Nat
  resumed : Option Nat := none
  holidaysFromLast : List Bool := []
  deriving Repr

@[legal_model] def Pause.nominalEnd (p : Pause) : Nat := p.receipt + min p.days 30

/-- MOF94-042: the last day of a period of this Order that is a holiday moves to the
first day after the holiday. Applied to the art. 28 maximum. -/
@[legal_model] def Pause.lastDay (p : Pause) : Option Nat := Tender.roll p.nominalEnd p.holidaysFromLast

/-- 暂停期末日，按与87号令各期限同一张日历算（律师清单第21条）：`days` 是自名义末日
`receipt + min days 30` 起逐日的 (周末, 放假日, 调休上班) 事实，`r` 同 `Tender.restDay`
（默认含普通周末，调休上班日除外）。94号令第42条写"节假日"，与87号令第85条共用这一读法开关。 -/
@[legal_model] def Pause.lastDayOn (p : Pause) (days : List (Bool × Bool × Bool))
    (r : Tender.RestReading := .civilCode) : Option Nat :=
  Tender.roll p.nominalEnd (Tender.restFlags days r)

/-- 日历版与给顺延标记的版本是同一个算法：把日历事实换成标记后结果相同。 -/
theorem lastDayOn_eq (p : Pause) (days : List (Bool × Bool × Bool)) (r : Tender.RestReading) :
    p.lastDayOn days r = { p with holidaysFromLast := Tender.restFlags days r }.lastDay := rfl

/-- 例：第0日收到暂停通知、暂停30日，第30日周六、第31日周日、第32日周一：默认读法末日顺延到
第32日；只算放假日的读法末日仍是第30日；第30日是调休上班的周六则不顺延。 -/
theorem lastDayOn_weekend :
    ({ receipt := 0, days := 30 } : Pause).lastDayOn
      [(true, false, false), (true, false, false), (false, false, false)] = some 32 ∧
    ({ receipt := 0, days := 30 } : Pause).lastDayOn
      [(true, false, false), (true, false, false), (false, false, false)] .holidaysOnly = some 30 ∧
    ({ receipt := 0, days := 30 } : Pause).lastDayOn [(true, false, true)] = some 30 := by decide

/-- GPL-057 / MOF94-028: at most 30 days. MOF94-042: the starting day is not counted
(a pause received on day `r` still covers day `r + 30`), and a holiday last day rolls to
the first day after the holiday, which is still inside the pause (art. 28 para. 2: no
procurement "before the statutory pause ends"). Past the nominal last day with the
holiday flags exhausted the answer is `none`, never a guess. A resumption notice
(`resumed`) ends the pause on its day. -/
@[legal_model] def suspended (p : Pause) (today : Nat) : Option Bool :=
  if today < p.receipt then some false
  else if p.resumed.any (· ≤ today) then some false
  else if today ≤ p.nominalEnd then some true
  else p.lastDay.map (fun l => decide (today ≤ l))

theorem pause_lastDay_bound (p : Pause) (l : Nat) (h : p.lastDay = some l) :
    p.nominalEnd ≤ l ∧ l < p.nominalEnd + p.holidaysFromLast.length := by
  obtain ⟨le, fin, _⟩ := Tender.roll_between _ _ _ h
  have := (List.getElem?_eq_some_iff.mp fin).1
  omega

/-- The pause never outlasts day 30 plus the supplied run of holiday flags. -/
theorem suspension_capped (p : Pause) (d : Nat) (h : suspended p d = some true) :
    d ≤ p.receipt + 30 + p.holidaysFromLast.length := by
  unfold suspended at h
  have m : p.nominalEnd ≤ p.receipt + 30 := by
    simp only [Pause.nominalEnd]; have := Nat.min_le_right p.days 30; omega
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · omega
  cases e : p.lastDay with
  | none => simp [e] at h
  | some l =>
    simp [e] at h
    have := pause_lastDay_bound p l e
    omega

/-- Without a resumption notice, every day from receipt to the rolled last day is
suspended. -/
theorem suspended_through (p : Pause) (l d : Nat) (none : p.resumed = Option.none)
    (hl : p.lastDay = some l) (a : p.receipt ≤ d) (b : d ≤ l) : suspended p d = some true := by
  simp [suspended, none, hl, Nat.not_lt.mpr a, b]

theorem resumption_ends (s n d r : Nat) (hs : List Bool) (h : r ≤ d) :
    suspended ⟨s,n,some r,hs⟩ d = some false := by
  unfold suspended
  by_cases a : d < s
  · simp [a]
  · simp [a, h]

/-- The 30th day after receipt is still inside a full pause (MOF94-042). -/
theorem last_day_suspended (r : Nat) (hs : List Bool) :
    suspended ⟨r,30,none,hs⟩ (r + 30) = some true := by
  simp [suspended, Pause.nominalEnd]

/-- Under the reading that MOF94-042's last-day roll applies to the MOF94-028 / GPL-057
"最长不得超过三十日" cap (律师清单第3条; one reading, not a settled rule): a holiday 30th day
rolls; the first day after the holiday is still suspended and the day after that is free.
The no-roll reading is `holidaysFromLast := [false]` (day `r + 31` free). -/
theorem holiday_last_day_rolls (r : Nat) :
    suspended ⟨r,30,none,[true,false]⟩ (r + 31) = some true ∧
    suspended ⟨r,30,none,[true,false]⟩ (r + 32) = some false := by
  simp [suspended, Pause.nominalEnd, Pause.lastDay, Tender.roll]

/-- The other reading of 律师清单第3条 (no roll for the 30-day cap): flag the day after the
nominal last day as not a holiday; day `r + 31` is then free. -/
theorem no_roll_reading (r : Nat) : suspended ⟨r,30,none,[false]⟩ (r + 31) = some false := by
  simp [suspended, Pause.nominalEnd, Pause.lastDay, Tender.roll]

/-- No calendar, no conclusion past the nominal last day. -/
theorem pause_needs_calendar (r : Nat) : suspended ⟨r,30,none,[]⟩ (r + 31) = none := by
  simp [suspended, Pause.nominalEnd, Pause.lastDay, Tender.roll]

@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive ReviewRoute where
  | awaitingEvidence | beforeExpiry | reliefAvailable | noDispute
  deriving DecidableEq, Repr

@[legal_model] def furtherReview (cal : Calendar) (received today : Nat) (sp : List Interval)
    (decision : Option Nat) (dispute : Bool) : ReviewRoute :=
  match decision with
  | some d => if d < received || today < d then .awaitingEvidence
    else if dispute then .reliefAvailable else .noDispute
  | none => match due cal received .decision sp with
    | none => .awaitingEvidence
    | some d => if d < today then .reliefAvailable else .beforeExpiry

theorem overdue_relief (cal : Calendar) (received today d : Nat) (sp : List Interval)
    (h : due cal received .decision sp = some d) (late : d < today) (b : Bool) :
    furtherReview cal received today sp none b = .reliefAvailable := by
  simp [furtherReview,h,late]

end RuleGauge.Contest

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Contest.Calendar

@[legal_model] def ruleMOF94042 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 42, "条文"⟩,
      "本办法规定的期间开始之日，不计算在期间内。期间届满的最后一日是节假日的，以节假日后的第一日为期间届满的日期。期间不包括在途时间，质疑和投诉文书在期满前交邮的，不算过期。本办法规定的“以上”“以下”均含本数。"⟩
    methods := [.literal, .systematic]
    conclusion := "首日不计邮寄时点及含本数"
    scopeNote := "仅剩判断：无；交邮日、送达日与节假日日历作为外部事实输入；“以上”含本数见 listed37_examples 与 provincial_iff" }
  (
    @RuleGauge.Contest.Task.days,
    @RuleGauge.Contest.Filing.day,
    @RuleGauge.Contest.postBy)

@[legal_model] def ruleMOF94027 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 27, "条文"⟩,
      "财政部门处理投诉事项，需要检验、检测、鉴定、专家评审以及需要投诉人补正材料的，所需时间不计算在投诉处理期限内。前款所称所需时间，是指财政部门向相关单位、第三方、投诉人发出相关文书、补正通知之日至收到相关反馈文书或材料之日。财政部门向相关单位、第三方开展检验、检测、鉴定、专家评审的，应当将所需时间告知投诉人。"⟩
    methods := [.literal, .systematic]
    conclusion := "五类时段去重及发文日敏感性"
    scopeNote := "仅剩判断：是否“需要”检验、检测、鉴定、专家评审或补正；“发出之日至收到之日”端点是否计入原文未定，两种口径并列（Interval.covers）" }
  @RuleGauge.Contest.Interval.covers

@[legal_model] def ruleGPR058 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 58, "条文"⟩,
      "财政部门处理投诉事项，需要检验、检测、鉴定、专家评审以及需要投诉人补正材料的，所需时间不计算在投诉处理期限内。财政部门对投诉事项作出的处理决定，应当在省级以上人民政府财政部门指定的媒体上公告。"⟩
    methods := [.literal, .systematic]
    conclusion := "五类法定扣除合并"
    scopeNote := "仅剩判断：是否“需要”检验、检测、鉴定、专家评审或补正；扣除时段发文日是否计入原文未定，两种口径并列（Interval.covers）；省级以上含省级（provincial_iff）"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 26, "条文"⟩,
      "财政部门应当自收到投诉之日起30个工作日内，对投诉事项作出处理决定。"⟩, .companionNorm, "收到投诉起三十个工作日"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 27, "条文"⟩,
      "财政部门处理投诉事项，需要检验、检测、鉴定、专家评审以及需要投诉人补正材料的，所需时间不计算在投诉处理期限内。前款所称所需时间，是指财政部门向相关单位、第三方、投诉人发出相关文书、补正通知之日至收到相关反馈文书或材料之日。财政部门向相关单位、第三方开展检验、检测、鉴定、专家评审的，应当将所需时间告知投诉人。"⟩, .companionNorm, "五类时段去重及发文日敏感性"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 42, "条文"⟩,
      "本办法规定的期间开始之日，不计算在期间内。期间届满的最后一日是节假日的，以节假日后的第一日为期间届满的日期。期间不包括在途时间，质疑和投诉文书在期满前交邮的，不算过期。本办法规定的“以上”“以下”均含本数。"⟩, .companionNorm, "首日不计邮寄时点及含本数"⟩] }
  (
    @RuleGauge.Contest.available,
    @RuleGauge.Contest.due)

@[legal_model] def ruleGPL057 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 57, "条文"⟩,
      "政府采购监督管理部门在处理投诉事项期间，可以视具体情况书面通知采购人暂停采购活动，但暂停时间最长不得超过三十日。"⟩
    methods := [.literal, .systematic]
    conclusion := "书面暂停的三十日上限（首日不计、第30日遇节假日按94号令第42条顺延）与恢复"
    scopeNote := "仅剩判断：是否需要暂停（“视具体情况”）、节假日由日历输入（不足时待核）；暂停通知须在收到投诉至作出决定之间书面发出（pauseNotice57）；短于30日的通知期限同样顺延属一种读法"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 28, "条文"⟩,
      "财政部门在处理投诉事项期间，可以视具体情况书面通知采购人和采购代理机构暂停采购活动，暂停采购活动时间最长不得超过30日。采购人和采购代理机构收到暂停采购活动通知后应当立即中止采购活动，在法定的暂停期限结束前或者财政部门发出恢复采购活动通知前，不得进行该项采购活动。"⟩, .companionNorm, "暂停书面通知期限和提前恢复；首日不计、第30日遇节假日顺延（94号令第42条）"⟩] }
  (
    @RuleGauge.Contest.Pause.nominalEnd,
    @RuleGauge.Contest.Pause.lastDay,
    @RuleGauge.Contest.suspended)

@[legal_model] def ruleMOF94028 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 28, "条文"⟩,
      "财政部门在处理投诉事项期间，可以视具体情况书面通知采购人和采购代理机构暂停采购活动，暂停采购活动时间最长不得超过30日。采购人和采购代理机构收到暂停采购活动通知后应当立即中止采购活动，在法定的暂停期限结束前或者财政部门发出恢复采购活动通知前，不得进行该项采购活动。"⟩
    methods := [.literal, .systematic]
    conclusion := "暂停书面通知期限和提前恢复；首日不计、第30日遇节假日顺延（94号令第42条）"
    scopeNote := "仅剩判断：是否暂停（“视具体情况”）；第42条末日顺延是否适用第28条“最长不得超过三十日”是一种读法（律师清单第3条），不顺延读法见 no_roll_reading；节假日日历外部给出，不足时待核；通知超过30日的部分不延长暂停（excess_notice_capped）" }
  @RuleGauge.Contest.Pause.lastDayOn

@[legal_model] def ruleGPL058 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 58, "条文"⟩,
      "投诉人对政府采购监督管理部门的投诉处理决定不服或者政府采购监督管理部门逾期未作处理的，可以依法申请行政复议或者向人民法院提起行政诉讼。"⟩
    methods := [.literal, .systematic]
    conclusion := "不服或逾期未处理→依法申请行政复议或提起行政诉讼；逾期未处理：2024-01-01起申请且属未履行法定职责的先复议（法第58条“依法”接行政复议法第23条第1款(三)），此前任选；日期不全不下结论"
    scopeNote := "仅剩判断：投诉人是否“不服”、知道或者应当知道之日（被申请人能否证明更早知道）、逾期未处理投诉是否属行政复议法第11条“未履行法定职责”情形、是否因不可抗力等正当理由耽误期限、是否本辖区重大复杂案件、哪些日子是法定休假日（外部日历）；已编：复议60日（行政复议法2023修订第20、21、24、25、88条 https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250306_1958905.html ）、起诉6个月与复议后15日、五年上限、一审法院层级（行政诉讼法第14、15、26、45、46条 https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250306_1958903.html ；法释〔2018〕1号第64、66、134条 https://www.court.gov.cn/fabu/xiangqing/80342.html ）、逾期未处理的起算（行政复议法实施条例第16条 https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250306_1958904.html ）、月期间与顺延（民法典第201–203条、民事诉讼法第85条）；2024-01-01前作出的决定按旧法确定复议机关，不在本行（现行法）范围；与行政复议法第23条：本条“依法”把先后交给复议法，默认读作不冲突（relief58Default）；若认为两法冲突，属新的一般规定与旧的特别规定不一致，按立法法第105条第1款由全国人大常委会裁决，不能直接用第103条（Reading58.npcsc105 交人工核）；gpl58_vs_recon23 只作文字对照" }
  @RuleGauge.Contest.furtherReview

end RuleGauge.Sources.Contest.Calendar

-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.System

/-! 跨文件时间线。所有日期都是同一条自然日轴上的下标；`Calendar` 标出哪些下标是
工作日（外部核定）。合同签订期限按自然日（GPL-046、MOF87-071），质疑、答复、投诉、
处理期限按工作日（GPL-052/053/055/056、MOF94-017/026），暂停按自然日（GPL-057、
MOF94-028）。三套口径在这里放到同一条轴上比较。 -/
namespace RuleGauge.Cross

open RuleGauge.Contest (Calendar Task)

/-- 第 k 个（k ≥ 1）严格晚于 s 的工作日。MOF87-069 中标公告期限 1 个工作日、
MOF87-085 / MOF94-042 首日不计都按这个口径。 -/
@[legal_model] def workAfter (cal : Calendar) (s k : Nat) : Option Nat :=
  (Contest.available cal s [] false)[k-1]?

theorem due_eq_workAfter (cal : Calendar) (s : Nat) (t : Task) :
    Contest.due cal s t = workAfter cal s t.days := by
  simp [Contest.due, workAfter]

/-- 严格递增且都大于 s 的表，第 i 项至少是 s+i+1。 -/
@[legal_auxiliary "列表、计数或整数比较的推导，命题本身不作个案判断。"]
theorem pairwise_index_bound : ∀ (l : List Nat) (s i d : Nat), l.Pairwise (· < ·) →
    (∀ x ∈ l, s < x) → l[i]? = some d → s + i + 1 ≤ d
  | [], _, _, _, _, _, h => by simp at h
  | a :: t, s, 0, d, _, hs, h => by
    simp at h
    subst h
    have := hs a (by simp)
    omega
  | a :: t, s, i+1, d, hp, hs, h => by
    simp at h
    have hp' := List.pairwise_cons.mp hp
    have := pairwise_index_bound t a i d hp'.2 hp'.1 h
    have := hs a (by simp)
    omega

theorem available_sorted (cal : Calendar) (s : Nat) (sp : List Contest.Interval) (inc : Bool) :
    (Contest.available cal s sp inc).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

/-- 任何"第 k 个工作日"至少在 k 个自然日之后：工作日期限换成自然日只会更长。
带 MOF94-027 扣除时段也成立。 -/
theorem available_index_bound (cal : Calendar) (s : Nat) (sp : List Contest.Interval)
    (inc : Bool) (k d : Nat) (hk : 1 ≤ k)
    (h : (Contest.available cal s sp inc)[k-1]? = some d) : s + k ≤ d := by
  have b := pairwise_index_bound _ s (k-1) d (available_sorted cal s sp inc)
    (fun x hx => ((Contest.available_iff ..).mp hx).2.1) h
  omega

theorem workAfter_bound {cal : Calendar} {s k d : Nat} (hk : 1 ≤ k)
    (h : workAfter cal s k = some d) : s + k ≤ d :=
  available_index_bound cal s [] false k d hk h

theorem due_bound {cal : Calendar} {s d : Nat} {t : Task} {sp : List Contest.Interval}
    {inc : Bool} (h : Contest.due cal s t sp inc = some d) : s + t.days ≤ d := by
  simp only [Contest.due] at h
  generalize (if t = Task.decision then sp else []) = used at h
  split at h
  · contradiction
  · exact available_index_bound cal s used inc t.days d (by cases t <;> decide) h

/-! ## 发现 1　投诉期必然跨过合同签订截止日

中标通知书与中标公告同时发出（MOF87-069），合同 30 日起算于通知书发出日
（GPL-046、MOF87-071）；结果质疑从公告期满起算（GPR-053(3)、GPL-052），答复 7 个
工作日（GPL-053），投诉在答复期满后 15 个工作日内（GPL-055、MOF94-017）。
GPR-054 只让"询问或者质疑事项"暂停签约，没有对投诉期设等待期。 -/

/-- 供应商用足每一段法定期限时，最后一个可以合法提起投诉的日子。
公告期满 → 质疑期最后一天提交并当日收到 → 采购人用足答复期 → 投诉期最后一天。 -/
@[legal_model] def lastComplaintDay (cal : Calendar) (issued : Nat) : Option Nat := do
  let e ← workAfter cal issued 1
  let c ← Contest.due cal e .challenge
  let r ← Contest.due cal c .reply
  Contest.due cal r .complaint

/-- 不论日历如何，供应商最后的投诉日都不早于合同签订截止日（通知书发出后第 30 日）。
1 + 7 + 7 + 15 = 30 个工作日，每个工作日至少占一个自然日。 -/
theorem complaint_outlasts_signing (cal : Calendar) (issued z : Nat)
    (h : lastComplaintDay cal issued = some z) : issued + 30 ≤ z := by
  simp only [lastComplaintDay, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨e,he,c,hc,r,hr,hz⟩ := h
  have := workAfter_bound (by decide) he
  have := due_bound hc
  have := due_bound hr
  have := due_bound hz
  simp [Task.days] at *
  omega

/-- 合法签约日一律不晚于最后投诉日：采购人守法签约，投诉仍可在签约后才提出。 -/
theorem every_timely_signing_precedes (cal : Calendar) (issued z d : Nat)
    (h : lastComplaintDay cal issued = some z)
    (signed : Fulfil.signingWindow issued d none = .timely) : d ≤ z := by
  have := (Fulfil.ordinary_signing issued d).mp signed
  have := complaint_outlasts_signing cal issued z h
  omega

/-- 同一结论在签约期末日节假日顺延（MOF87-085）之后仍成立：只要签约期顺延用的节假日
标记不把工作日标成节假日（`consistent`）。顺延到的签约末日是第 30 日之后第一个
非节假日，而最后投诉日本身是工作日、不早于第 30 日，所以不会被越过。 -/
theorem every_timely_signing_precedes_rolled (cal : Calendar) (hs : List Bool)
    (issued z d : Nat) (h : lastComplaintDay cal issued = some z)
    (consistent : ∀ j, issued + 30 ≤ j → cal[j]?.getD false = true →
      hs[j - (issued + 30)]? ≠ some true)
    (signed : Fulfil.signingWindowOn issued d hs none = .timely) : d ≤ z := by
  have outlast := complaint_outlasts_signing cal issued z h
  obtain ⟨_, w⟩ := (Fulfil.signing_on_timely issued d hs).mp signed
  rcases w with w | ⟨l, hl, w⟩
  · omega
  · refine Nat.le_trans w (Nat.le_of_not_lt fun zl => ?_)
    simp only [lastComplaintDay, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,hz⟩ := h
    have work := (Contest.due_after_start hz).2.2
    obtain ⟨_, _, mid⟩ := Tender.roll_between hs (issued + 30) l hl
    exact consistent z outlast work (mid z outlast zl)

/-- 签约也不必等质疑期开始：通知书发出当天签约就是按期签约，而结果质疑的起算日
（公告期满）严格在其后。 -/
theorem signing_before_challenge_opens (cal : Calendar) (issued e : Nat)
    (h : workAfter cal issued 1 = some e) :
    Fulfil.signingWindow issued issued none = .timely ∧ issued < e := by
  refine ⟨(Fulfil.ordinary_signing issued issued).mpr ⟨Nat.le_refl _, by omega⟩, ?_⟩
  have := workAfter_bound (by decide) h
  omega

/-- 周一至周五上班、无节假日的日历；下标 0 是周一。只作算例，真实日历须外部核定。 -/
@[legal_model] def weekdays (n : Nat) : Calendar := (List.range n).map (fun d => decide (d % 7 < 5))

@[legal_model] def demoCal : Calendar := weekdays 160

/-- 周一（第 0 日）发出通知书：公告期满第 1 日，质疑期最后一天第 10 日，答复期满第 21 日，
投诉期最后一天第 42 日；合同签订截止日是第 30 日。 -/
theorem demo_dates :
    workAfter demoCal 0 1 = some 1 ∧ Contest.due demoCal 1 .challenge = some 10 ∧
    Contest.due demoCal 10 .reply = some 21 ∧ lastComplaintDay demoCal 0 = some 42 := by
  decide +kernel

@[legal_model] def demoLetter : Contest.Letter :=
  ⟨.self,false,true,true,true,true,true,true,true,true,true⟩

/-- 对中标结果的质疑：第 10 日（质疑期最后一天）提交并收到。 -/
@[legal_model] def demoObjection : Contest.Objection :=
  { event := .resultNoticeEnd 1, actualKnowledge := none, filed := ⟨10,none⟩,
    participant := true, obtained := false, allegesOwnHarm := true,
    projectIdentified := true, letter := demoLetter, issues := [1] }

/-- 采购人第 21 日答复，供应商不满意，在 `day` 日投诉。 -/
@[legal_model] def demoComplaint (day : Nat) : Contest.Complaint :=
  { prior := demoObjection, filed := ⟨day,none⟩, response := some 21, dissatisfied := true,
    letter := demoLetter, region := .ordinary 1, office := 1, members := [1], signers := [1],
    respondents := 1, otherSuppliers := 0, copies := 1, priorHistory := true, issues := [1],
    answerIssues := [], disposed := [], properChannel := true, otherRequired := true }

/-- 现有模块直接串起来的反例：第 30 日签约是按期签约（Fulfil），第 42 日的投诉被受理
（Contest），这时合同已签，投诉成立也只能中止履行、撤销合同；若已履行完毕只剩赔偿。 -/
theorem late_complaint_after_lawful_signing (a : Contest.Alternatives) (ha : a.replace = true) :
    Fulfil.signingWindow 0 30 none = .timely ∧
    Contest.intake demoCal (demoComplaint 42) .first = .accept ∧
    Contest.hold true .signed = .stopPerformance ∧
    Contest.resolve .result .signed .possible a false = .rescindReplace ∧
    Contest.resolve .result .performed .possible a true = .damagesRoute := by
  refine ⟨by decide, by decide +kernel, rfl, ?_, ?_⟩
  · simp [Contest.resolve, Contest.outcome, ha]
  · simp [Contest.resolve, Contest.outcome]

/-! ## 发现 2　暂停签约 / 暂停采购活动 与 30 日签约期限没有衔接

GPR-054：质疑事项可能影响结果的，采购人应当暂停签订合同。GPL-057、MOF94-028：
财政部门可以书面通知暂停采购活动，最长 30 日，期间不得进行该项采购活动。
GPL-046、MOF87-071 的 30 日签约期限在这几部规范里都没有"暂停期间不计入"的规定。 -/

/-- 某日能否合法签约：在 30 日期限内（末日按 `signFlags` 节假日顺延，MOF87-085），
不在 GPR-054 的暂停签约区间（外部认定的 [开始, 结束]，含两端），也确定不在财政部门的
暂停期内（暂停期末日按 MOF94-042 顺延；日历不足、无法确定的日子不算可以签约）。 -/
@[legal_model] def maySign (issued : Nat) (signFlags : List Bool) (challengeHold : Option (Nat × Nat))
    (pause : Option Contest.Pause) (d : Nat) : Bool :=
  decide (Fulfil.signingWindowOn issued d signFlags none = .timely) &&
  !(challengeHold.any fun ab => decide (ab.1 ≤ d ∧ d ≤ ab.2)) &&
  !(pause.any fun q => Contest.suspended q d != some false)

/-- 暂停签约从 a 开始，财政部门的暂停紧接着（不晚于 b+1）开始，其未顺延的末日
（`nominalEnd`）晚于签约期末日（含签约期的节假日顺延）：能合法签约的日子只剩 a 之前。
没在质疑到来之前签约的采购人，守 30 日期限就违反暂停，守暂停就超过 30 日。 -/
theorem holds_exhaust_window (issued a b : Nat) (hs : List Bool) (q : Contest.Pause)
    (hq : q.receipt ≤ b + 1) (none : q.resumed = Option.none)
    (cover : issued + 30 < q.nominalEnd)
    (coverRolled : ∀ l, Fulfil.signingDeadline issued hs = some l → l < q.nominalEnd) (d : Nat)
    (h : maySign issued hs (some (a,b)) (some q) d = true) : d < a := by
  simp only [maySign, Bool.and_eq_true, decide_eq_true_eq, Option.any_some, Bool.not_eq_true',
    decide_eq_false_iff_not, bne_eq_false_iff_eq] at h
  obtain ⟨⟨t,hold⟩,sus⟩ := h
  obtain ⟨_, w⟩ := (Fulfil.signing_on_timely issued d hs).mp t
  have inside : d ≤ q.nominalEnd := by
    rcases w with w | ⟨l, hl, w⟩
    · omega
    · have := coverRolled l hl; omega
  refine Nat.lt_of_not_le fun ge => ?_
  have : b < d := Nat.lt_of_not_le fun le => hold ⟨ge, le⟩
  have : Contest.suspended q d = some true := by
    simp [Contest.suspended, none, inside, Nat.not_lt.mpr (show q.receipt ≤ d by omega)]
  rw [this] at sus
  simp at sus

/-- 算例：质疑第 10 日收到、第 21 日答复（期间暂停签约）；第 22 日投诉被受理，
财政部门当日暂停 30 日。第 10 日起到签约截止日没有一天能合法签约。
（周一下标 0；签约期第 30 日是周三，不顺延。） -/
theorem demo_no_lawful_signing :
    Contest.intake demoCal (demoComplaint 22) .first = .accept ∧
    (∀ d, 10 ≤ d → maySign 0 [false] (some (10,21)) (some ⟨22,30,none,[]⟩) d = false) ∧
    maySign 0 [false] (some (10,21)) (some ⟨22,30,none,[]⟩) 9 = true := by
  refine ⟨by decide +kernel, fun d hd => ?_, by decide⟩
  cases h : maySign 0 [false] (some (10,21)) (some ⟨22,30,none,[]⟩) d
  · rfl
  · have := holds_exhaust_window 0 10 21 [false] ⟨22,30,none,[]⟩ (by decide) rfl
      (by decide) (fun l hl => by
        simp [Fulfil.signingDeadline, Tender.expiry, Tender.roll] at hl
        simp [Contest.Pause.nominalEnd]; omega) d h
    omega

/-! ## 发现 3　30 日暂停盖不住 30 个工作日的处理期

GPL-056 / MOF94-026：收到投诉后 30 个工作日内作出决定，GPR-058 / MOF94-027 的检验、
鉴定、专家评审、补正时间另不计入；GPL-057 / MOF94-028：暂停最长 30 日（自然日）。 -/

/-- 处理期限至少是收到后第 30 日，扣除时段只会往后推。 -/
theorem decision_not_before (cal : Calendar) (received d : Nat) (sp : List Contest.Interval)
    (inc : Bool) (h : Contest.due cal received .decision sp inc = some d) :
    received + 30 ≤ d := by
  have := due_bound h
  simpa [Task.days] using this

/-- 只要处理期限比收到日晚 31 天以上（中间有一个周末或有扣除时段就会如此），
任何一次暂停（只能在受理后发出）都会在处理期内留下没有暂停的日子。前提：暂停的
第 30 日（未顺延的末日）不是节假日；是节假日的按 MOF94-042 顺延，见下一条算例。 -/
theorem pause_cannot_span (cal : Calendar) (received d : Nat) (sp : List Contest.Interval)
    (inc : Bool) (_h : Contest.due cal received .decision sp inc = some d)
    (longer : received + 31 < d) (q : Contest.Pause) (after : received ≤ q.receipt)
    (plain : q.holidaysFromLast.head? = some false) :
    ∃ x, received < x ∧ x ≤ d ∧ Contest.suspended q x = some false := by
  have last : q.lastDay = some q.nominalEnd := by
    cases e : q.holidaysFromLast with
    | nil => simp [e] at plain
    | cons f rest =>
      simp [e] at plain
      simp [Contest.Pause.lastDay, e, plain, Tender.roll]
  by_cases early : q.receipt ≤ received + 1
  · refine ⟨d, by omega, Nat.le_refl _, ?_⟩
    have m := Nat.min_le_right q.days 30
    have a : ¬ d < q.receipt := by omega
    have b : ¬ d ≤ q.nominalEnd := by simp only [Contest.Pause.nominalEnd]; omega
    unfold Contest.suspended
    simp only [a, b, last, ite_false]
    split
    · rfl
    · simp; simp only [Contest.Pause.nominalEnd] at *; omega
  · refine ⟨received + 1, by omega, by omega, ?_⟩
    simp [Contest.suspended, show received + 1 < q.receipt by omega]

/-- 算例：第 42 日收到投诉，处理期限第 84 日；即使当天暂停满 30 日，第 73 日起就恢复。
第 45 日（周四）暂停的，第 30 日是第 75 日（周六），按 MOF94-042 顺延到第 77 日
（周一，假定周末算节假日），第 78 日起仍在处理期内恢复。 -/
theorem demo_pause_gap :
    Contest.due demoCal 42 .decision = some 84 ∧
    Contest.suspended ⟨42,30,none,[false]⟩ 72 = some true ∧
    Contest.suspended ⟨42,30,none,[false]⟩ 73 = some false ∧
    Contest.suspended ⟨45,30,none,[true,true,false]⟩ 77 = some true ∧
    Contest.suspended ⟨45,30,none,[true,true,false]⟩ 78 = some false := by
  decide +kernel

end RuleGauge.Cross

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Cross.Timeline

@[legal_model] def ruleGPL046 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 46, "条文"⟩,
      "采购人与中标、成交供应商应当在中标、成交通知书发出之日起三十日内，按照采购文件确定的事项签订政府采购合同。中标、成交通知书对采购人和中标、成交供应商均具有法律效力。中标、成交通知书发出后，采购人改变中标、成交结果的，或者中标、成交供应商放弃中标、成交项目的，应当依法承担法律责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "通知发出后30日（首日不计、末日法定休假日顺延）及依采购文件签约；与财办库〔2023〕243号第四项衔接：2023-12-08起消除的不可抗力致迟延签约的，消除后7日内签约按时（第7日逢休假日顺延），施行前消除的不适用，消除日期缺时待核；按采购文件确定事项签约；通知发出后改变结果或放弃的一方担责"
    scopeNote := "各规则共用同一记录和时间轴。对照结果取决于列明的解释及外部事实。"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 52, "条文"⟩,
      "供应商认为采购文件、采购过程和中标、成交结果使自己的权益受到损害的，可以在知道或者应知其权益受到损害之日起七个工作日内，以书面形式向采购人提出质疑。"⟩, .relatedProvision, "七工作日从法定应知节点起算；在应知日当天或之前（如中标公告期内）提出的质疑不判逾期；记载了更早实际知情日、按它算已晚的，默认交人工核（Knowledge.review）；另两种读法 Knowledge.statutory 只从应知节点起算、Knowledge.actual 按法第52条“知道”一支判逾期"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 53, "条文"⟩,
      "采购人应当在收到供应商的书面质疑后七个工作日内作出答复，并以书面形式通知质疑供应商和其他有关供应商，但答复的内容不得涉及商业秘密。"⟩, .relatedProvision, "七个工作日内书面答复并通知质疑供应商和其他有关供应商，不得涉商业秘密"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 55, "条文"⟩,
      "质疑供应商对采购人、采购代理机构的答复不满意或者采购人、采购代理机构未在规定的时间内作出答复的，可以在答复期满后十五个工作日内向同级政府采购监督管理部门投诉。"⟩, .relatedProvision, "从答复期满后起十五个工作日核不服或逾期"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 56, "条文"⟩,
      "政府采购监督管理部门应当在收到投诉后三十个工作日内，对投诉事项作出处理决定，并以书面形式通知投诉人和与投诉事项有关的当事人。"⟩, .relatedProvision, "三十个工作日内作出决定(扣除条例第58条时间)并书面通知投诉人和有关当事人"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 57, "条文"⟩,
      "政府采购监督管理部门在处理投诉事项期间，可以视具体情况书面通知采购人暂停采购活动，但暂停时间最长不得超过三十日。"⟩, .relatedProvision, "书面暂停的三十日上限（首日不计、第30日遇节假日按94号令第42条顺延）与恢复"⟩] }
  (
    @RuleGauge.Cross.workAfter,
    @RuleGauge.Cross.lastComplaintDay,
    @RuleGauge.Cross.weekdays,
    @RuleGauge.Cross.demoCal,
    @RuleGauge.Cross.demoLetter,
    @RuleGauge.Cross.demoObjection,
    @RuleGauge.Cross.demoComplaint,
    @RuleGauge.Cross.maySign)

end RuleGauge.Sources.Cross.Timeline

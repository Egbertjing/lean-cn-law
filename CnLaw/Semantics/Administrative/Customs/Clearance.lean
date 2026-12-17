import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国海关法》通关监管和查缉权限
2021-04-29 第六次修正并施行。第6条查缉，第24条申报，第27、28条取样和查验，
第30、31条超期处理与复运，第37条处分。每次核同一主体、同批货物或同一次扣留。
时间按精确秒差或公历日比较，未核实的事实用三值表示。只核所引条款的要件。
https://www.mfa.gov.cn/web/wjb_673085/zzjg_673183/bjhysws_674671/bhflfg/ldbjglxgfl/202303/P020230313589081879122.pdf
-/
namespace CnLaw.Semantics.Customs.Clearance
open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-- 第6条第1款第4项。批准者的法定身份，隶属海关关长的授权须另核。 -/
@[legal_model, legal_non_action] inductive Director where
  | direct
  | subordinate
  deriving DecidableEq, Repr

@[legal_model] def directors : LegalModel (List Director) :=
  ⟨{ source := .inEdition ⟨"cn_04_010", "2021-04-29"⟩ 6 "1.4"
       "经直属海关关长或者其授权的隶属海关关长批准，可以扣留"
     methods := [.literal]
     conclusion := "直属海关关长可直接批准，隶属海关关长须获其授权。"
     scopeNote := "仅列本项区域内扣留的批准人职务。" },
   [.direct, .subordinate]⟩

@[legal_model] def directorTerms : LegalModel.EnumerationMapping directors :=
  { entries := [("直属海关关长", [.direct]), ("其授权的隶属海关关长", [.subordinate])] }

/-- 输入为各关长对本次扣留的批准事实及直属关长对隶属关长的授权。 -/
@[legal_model] def approval :
    LegalModel ((Director → FactStatus) → FactStatus → FactStatus) :=
  ⟨directors.reading, fun approves delegated =>
    (approves .direct).or (delegated.and (approves .subordinate))⟩

theorem approval_routes (a : Director → FactStatus) (d : FactStatus) :
    approval.expected a d = .established ↔
      a .direct = .established ∨ d = .established ∧ a .subordinate = .established := by
  change ((a .direct).or (d.and (a .subordinate))) = _ ↔ _
  cases a .direct <;> cases a .subordinate <;> cases d <;> decide

/-- 事实分别表示区域、走私嫌疑、犯罪嫌疑。二者矛盾时不作人身权限判断。 -/
@[legal_model] def personalPowers : LegalModel (FactStatus → FactStatus → FactStatus →
    (Director → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := directors.reading.source.atPosition 6 "1.4"
       "在海关监管区和海关附近沿海沿边规定地区，检查有走私嫌疑的运输工具和有藏匿走私货物、物品嫌疑的场所，检查走私嫌疑人的身体；对有走私嫌疑的运输工具、货物、物品和走私犯罪嫌疑人，经直属海关关长或者其授权的隶属海关关长批准，可以扣留"
     methods := [.literal]
     conclusion := "区域内检查身体以走私嫌疑为限。扣留人另须走私犯罪嫌疑及法定批准。"
     scopeNote := "依次输出检查身体、扣留人的本项依据，不判断区域外其他职权。"
     externalFacts := ["是否位于所列任一区域、同一人的两种嫌疑、批准和授权。"] },
   fun area suspect criminal a d =>
     if suspect = .negated ∧ criminal = .established then (.undetermined, .undetermined)
     else (area.and suspect, area.and (criminal.and (approval.expected a d)))⟩

theorem inspection_without_detention (a : Director → FactStatus) (d : FactStatus) :
    personalPowers.expected .established .established .negated a d =
      (.established, .negated) ∧
    personalPowers.expected .established .negated .established a d =
      (.undetermined, .undetermined) := by constructor <;> rfl

theorem detention_requires_approval (area d : FactStatus) (a : Director → FactStatus) :
    (personalPowers.expected area .established .established a d).2 = .established ↔
      area = .established ∧ approval.expected a d = .established := by
  change area.and (FactStatus.established.and (approval.expected a d)) = _ ↔ _
  rw [FactStatus.established_and, FactStatus.and_eq_established_iff]

/-- 仅判拟扣留总时长是否在可用上限内。特殊情况允许延长，不推定已经延长。 -/
@[legal_model] def duration : LegalModel (Nat → FactStatus → FactStatus) :=
  ⟨{ source := directors.reading.source.atPosition 6 "1.4"
       "对走私犯罪嫌疑人，扣留时间不超过二十四小时，在特殊情况下可以延长至四十八小时。"
     methods := [.literal]
     conclusion := "不超过与延长至均含端点，延长后合计最多四十八小时。"
     scopeNote := "仅限走私犯罪嫌疑人，不能用时长代替扣留批准。"
     externalFacts := ["自扣留开始的总秒数、特殊情况是否成立。"] },
   fun seconds special =>
     if seconds ≤ 24 * 3600 then .established
     else if seconds ≤ 48 * 3600 then special else .negated⟩

theorem duration_bands (s : Nat) (x : FactStatus) :
    (s ≤ 86400 → duration.expected s x = .established) ∧
    (86401 ≤ s → s ≤ 172800 → duration.expected s x = x) ∧
    (172801 ≤ s → duration.expected s x = .negated) := by
  simp only [duration]
  split <;> simp_all <;> try omega

/-- 第24条。普通进口实际申报的法定日序从1起，0不表示逾期。 -/
@[legal_model] def importLate : LegalModel (Nat → FactStatus) :=
  ⟨{ source := directors.reading.source.atPosition 24 "3"
       "进口货物的收货人超过前款规定期限向海关申报的，由海关征收滞报金。"
     supporting := [⟨directors.reading.source.atPosition 24 "2"
       "进口货物的收货人应当自运输工具申报进境之日起十四日内", .relatedProvision, "前款进口期限。"⟩]
     methods := [.literal, .systematic]
     conclusion := "十四日内含第十四日，实际申报在第十五日起满足滞报金时间条件。"
     scopeNote := "普通进口收货人已申报。未申报另查第30条，不计算实征金额。"
     externalFacts := ["从运输工具申报进境起核定的申报日序，顺延、特殊申报和减免另核。"] },
   fun day => if day = 0 then .undetermined else .ofBool (decide (day > 14))⟩

theorem late_days (d : Nat) :
    (importLate.expected d = .established ↔ 15 ≤ d) ∧
    (importLate.expected d = .negated ↔ 1 ≤ d ∧ d ≤ 14) ∧
    (importLate.expected d = .undetermined ↔ d = 0) := by
  simp only [importLate]
  split <;> simp_all [FactStatus.ofBool] <;> split <;> simp_all <;> omega

/-- 特准排除普通时序审查。含端点与严格早于两种读法共享其余事实。 -/
@[legal_model] def exportWindow :
    LegalModel (Bool → FactStatus → FactStatus → Int → FactStatus) :=
  ⟨{ source := directors.reading.source.atPosition 24 "2"
       "出口货物的发货人除海关特准的外应当在货物运抵海关监管区后、装货的二十四小时以前，向海关申报。"
     methods := [.literal]
     conclusion := "运抵后和足够提前量须同时满足。比较届满二十四小时即可与须严格早于该时点两种口径。"
     scopeNote := "仅普通出口发货人的申报窗口，特准或特准未明时不判断个案合规。"
     assumptions := ["首参数为真表示含等号，未裁定哪种读法适用。"]
     externalFacts := ["海关特准、是否已在运抵之后、装货时刻减申报时刻的有符号秒差。"] },
   fun inclusive exception arrived lead =>
     if exception = .negated then
       arrived.and (.ofBool (decide (lead > 24 * 3600 ∨ inclusive = true ∧ lead = 24 * 3600)))
     else .undetermined⟩

theorem export_difference (s : Int) :
    exportWindow.expected true .negated .established s ≠
      exportWindow.expected false .negated .established s ↔ s = 86400 := by
  by_cases h : 86400 < s
  · simp [exportWindow, h, show s ≠ 86400 by omega]
  · by_cases e : s = 86400 <;> simp [exportWindow, h, e] <;> decide

theorem export_sequence (b : Bool) (s : Int) (a : FactStatus) :
    exportWindow.expected b .negated .negated s = .negated ∧
    exportWindow.expected b .established a s = .undetermined ∧
    exportWindow.expected b .undetermined a s = .undetermined ∧
    (s ≥ 86401 → exportWindow.expected b .negated a s = a) ∧
    (s ≤ 86399 → exportWindow.expected b .negated a s = .negated) := by
  simp [exportWindow]
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    cases a <;> simp [show 86400 < s by omega] <;> rfl
  · intro h
    cases a <;> simp [show ¬86400 < s by omega, show s ≠ 86400 by omega] <;> rfl

/-- 第27条。进口收货人在申报前查看和取样的条件，第二项额外核对检疫顺序。 -/
@[legal_model] def beforeDeclaration :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := directors.reading.source.atPosition 27 "1"
       "进口货物的收货人经海关同意，可以在申报前查看货物或者提取货样。需要依法检疫的货物，应当在检疫合格后提取货样。"
     methods := [.literal]
     conclusion := "同意是共同条件，依法须检疫时只有取样另受先检疫合格的约束。"
     scopeNote := "以进口收货人申报前的请求为对象，分别核查看、取样。"
     externalFacts := ["海关同意、依法需要检疫、取样前已检疫合格。"] },
   fun consent required passed => (consent, consent.and (required.not.or passed))⟩

theorem sample_only (c q p : FactStatus) :
    (beforeDeclaration.expected c q p).2 = .established ↔
      c = .established ∧ (q = .negated ∨ p = .established) := by
  cases c <;> cases q <;> cases p <;> decide

/-- 第28条第1款。每种措施分别核定必要性。 -/
@[legal_model, legal_action] inductive Measure where
  | openGoods | recheck | sample
  deriving DecidableEq, Repr

@[legal_model] def measures : LegalModel (List Measure) :=
  ⟨{ source := directors.reading.source.atPosition 28 "1"
       "海关认为必要时，可以径行开验、复验或者提取货样。"
     methods := [.literal]
     conclusion := "三种措施并列，对一项认为必要不推定另一项也必要。"
     scopeNote := "限查验时的海关措施，不包含收货人申报前取样。" },
   [.openGoods, .recheck, .sample]⟩

@[legal_model] def measureTerms : LegalModel.EnumerationMapping measures :=
  { entries := [("径行开验", [.openGoods]), ("复验", [.recheck]), ("提取货样", [.sample])] }

@[legal_model] def measureActions : LegalModel (Measure → List Shared.ActionVocabulary.Action) :=
  ⟨measures.reading, fun
    | .openGoods | .recheck => [.examine]
    | .sample => [.takeMeasure]⟩

/-- 前项是查验时的到场义务，后项是海关选定措施的必要性依据。 -/
@[legal_model] def inspection : LegalModel (FactStatus → FactStatus →
    (Measure → FactStatus) → Measure → FactStatus × FactStatus) :=
  ⟨{ source := directors.reading.source.atPosition 28 "1"
       "海关查验货物时，进口货物的收货人、出口货物的发货人应当到场，并负责搬移货物，开拆和重封货物的包装。"
     supporting := [⟨measures.reading.source, .relatedProvision, "同款另列海关可选措施。"⟩]
     methods := [.literal]
     conclusion := "查验触发相应收发货人的到场义务，采取具体措施另看海关是否认为必要。"
     scopeNote := "限进出口货物查验。义务人身份未核准时不判其义务。不推断见证等程序已履行。"
     externalFacts := ["本次查验、是否为该方向的法定收货人或发货人、各措施必要性及所选措施。"] },
   fun inspecting party necessary act =>
     (if party = .established then inspecting else .undetermined, inspecting.and (necessary act))⟩

theorem attendance_independent (n : Measure → FactStatus) (m : Measure) (p : FactStatus) :
    inspection.expected .established .established n m = (.established, n m) ∧
    (p ≠ .established → inspection.expected .established p n m = (.undetermined, n m)) := by
  cases p <;> simp [inspection, FactStatus.established_and]

example : inspection.expected .established .established
    (fun m => if m = .recheck then .established else .undetermined) .openGoods =
    (.established, .undetermined) := by decide

example : beforeDeclaration.expected .established .established .undetermined =
    (.established, .undetermined) := by decide

/-- 比较有效公历日。早于起算事件、无效日期或终点计算失败均不进入期限判断。 -/
@[legal_auxiliary "三个期限共用的日期校验和闭区间比较，不选取法定起点或期间长度"]
private def withinDates (start event : Ymd) (last : Option Ymd) : FactStatus :=
  match last with
  | none => .undetermined
  | some stop =>
    if start.valid && event.valid && stop.valid && start.le event then .ofBool (event.le stop)
    else .undetermined

/-- 第30条第1款普通超期未报路径，不涉及误卸、溢卸、提前处理及放弃。 -/
@[legal_model] def sale : LegalModel (Ymd → Ymd → FactStatus → FactStatus) :=
  ⟨{ source := directors.reading.source.atPosition 30 "1"
       "进口货物的收货人自运输工具申报进境之日起超过三个月未向海关申报的，其进口货物由海关提取依法变卖处理"
     methods := [.literal]
     conclusion := "超过不含届满日，核查时仍未申报才触发普通提取变卖。"
     scopeNote := "仅核普通路径的触发，不判定已经变卖。"
     assumptions := ["公历对应日，无对应日取月末。日期不含另行顺延。"]
     externalFacts := ["运输工具申报进境日、核查日、截至核查日收货人是否已申报。"] },
   fun entry check declared =>
     match withinDates entry check (entry.addMonthsClamped? 3) with
     | .undetermined => .undetermined
     | .established => .negated
     | .negated => declared.not⟩

theorem sale_after_expiry (e c last : Ymd) (d : FactStatus)
    (h : e.addMonthsClamped? 3 = some last)
    (v : e.valid && c.valid && last.valid && e.le c) :
    sale.expected e c d = (if c.le last then .negated else d.not) := by
  simp at v
  cases t : c.le last <;> simp [sale, withinDates, h, v, t, FactStatus.ofBool]

/-- 价款已扣费用、税款后有余款的案件。核算日为首次申请日，未申请则为核查日。 -/
@[legal_model] structure Balance where
  sold : Ymd
  asOf : Ymd
  applied : FactStatus
  restricted : FactStatus
  licenceDue : FactStatus
  /-- 仅指本次申请经海关审核同意后，在应提交许可证件环节已核定不能提供。尚待核验时取未明。 -/
  unable : FactStatus

/-- 输出发还、上缴国库两项依据。申请事实限收货人，逾期首申表示期内无人申请。 -/
@[legal_model] def proceeds : LegalModel (Balance → FactStatus × FactStatus) :=
  ⟨{ source := directors.reading.source.atPosition 30 "1"
       "所得价款在扣除运输、装卸、储存等费用和税款后，尚有余款的，自货物依法变卖之日起一年内，经收货人申请，予以发还；其中属于国家对进口有限制性规定，应当提交许可证件而不能提供的，不予发还。逾期无人申请或者不予发还的，上缴国库。"
     methods := [.literal]
     conclusion := "期间从依法变卖起算。收货人已申请，且限制进口、应提交证件和本次申请在应提交环节不能提供均已核实，才据此不予发还，逾期无人申请或不予发还转国库。"
     scopeNote := "限第一款已有净余款。申请记录未明时不能从核查日过期推断无人申请。"
     assumptions := ["公历周年日计入，无对应日取月末。"]
     externalFacts := ["依法变卖日、首次申请或核查日、收货人申请记录及三个许可事实。"] },
   fun b =>
     let bar := b.restricted.and (b.licenceDue.and b.unable)
     match withinDates b.sold b.asOf (b.sold.addYearsClamped? 1) with
     | .undetermined => (.undetermined, .undetermined)
     | .established => (b.applied.and bar.not, b.applied.and bar)
     | .negated =>
       if b.applied = .undetermined then (FactStatus.undetermined.and bar.not, .undetermined)
       else (.negated, .established)⟩

theorem timely_refund (b : Balance) (last : Ymd)
    (h : b.sold.addYearsClamped? 1 = some last)
    (v : b.sold.valid && b.asOf.valid && last.valid && b.sold.le b.asOf)
    (t : b.asOf.le last) :
    (proceeds.expected b).1 = .established ↔ b.applied = .established ∧
      (b.restricted = .negated ∨ b.licenceDue = .negated ∨ b.unable = .negated) := by
  simp only [proceeds, withinDates, h, v, t, ite_true, FactStatus.ofBool]
  rw [FactStatus.and_eq_established_iff]
  apply and_congr_right
  intro _
  cases b.restricted <;> cases b.licenceDue <;> cases b.unable <;> decide

theorem treasury_within_year (b : Balance) (last : Ymd)
    (h : b.sold.addYearsClamped? 1 = some last)
    (v : b.sold.valid && b.asOf.valid && last.valid && b.sold.le b.asOf)
    (t : b.asOf.le last) :
    (proceeds.expected b).2 = .established ↔ b.applied = .established ∧
      b.restricted = .established ∧ b.licenceDue = .established ∧ b.unable = .established := by
  simp only [proceeds, withinDates, h, v, t, ite_true, FactStatus.ofBool,
    FactStatus.and_eq_established_iff]

theorem no_treasury_without_application (b : Balance) (last : Ymd)
    (h : b.sold.addYearsClamped? 1 = some last)
    (v : b.sold.valid && b.asOf.valid && last.valid && b.sold.le b.asOf)
    (t : b.asOf.le last) (a : b.applied ≠ .established) :
    (proceeds.expected b).2 ≠ .established :=
  fun e => a ((treasury_within_year b last h v t).mp e).1

/-- 逾期确认无人申请或首次申请已逾期，均不依赖许可证件情况。 -/
theorem treasury_after_year (b : Balance) (last : Ymd)
    (h : b.sold.addYearsClamped? 1 = some last)
    (v : b.sold.valid && b.asOf.valid && last.valid && b.sold.le b.asOf)
    (t : b.asOf.le last = false) (known : b.applied ≠ .undetermined) :
    proceeds.expected b = (.negated, .established) := by
  simp at v
  simp [proceeds, withinDates, h, v, t, FactStatus.ofBool, known]

/-- 申请记录未明时，无论是否已过周年日，都不能确认上缴依据成立。 -/
theorem unknown_application (b : Balance) (last : Ymd)
    (h : b.sold.addYearsClamped? 1 = some last)
    (v : b.sold.valid && b.asOf.valid && last.valid && b.sold.le b.asOf)
    (u : b.applied = .undetermined) :
    (proceeds.expected b).2 ≠ .established := by
  cases t : b.asOf.le last
  · simp at v
    simp [proceeds, withinDates, h, v, t, FactStatus.ofBool, u]
  · exact no_treasury_without_application b last h v t (by simp [u])

/-- 第31条只核原期限内是否反向复运，以及是否须办延期手续。 -/
@[legal_model] def temporary :
    LegalModel (Ymd → Ymd → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := directors.reading.source.atPosition 31 "1"
       "按照法律、行政法规、国务院或者海关总署规定暂时进口或者暂时出口的货物，应当在六个月内复运出境或者复运进境；需要延长复运出境或者复运进境期限的，应当根据海关总署的规定办理延期手续。"
     methods := [.literal]
     conclusion := "暂进须复出，暂出须复进，六个月届满日仍在原期内。需要延长即须另办手续。"
     scopeNote := "限符合本条规定的暂时进出口货物，不据需要延期推定获准。"
     assumptions := ["公历对应日，无对应日取月末。"]
     externalFacts := ["暂时进出境起算日、复运日、是否反向复运、是否需要延期。"] },
   fun start event reverse need =>
     match withinDates start event (start.addMonthsClamped? 6) with
     | .undetermined => (.undetermined, need)
     | t => (t.and reverse, need)⟩

theorem return_window (s e last : Ymd) (r n : FactStatus)
    (h : s.addMonthsClamped? 6 = some last)
    (v : s.valid && e.valid && last.valid && s.le e) :
    temporary.expected s e r n = (if e.le last then r else .negated, n) := by
  simp at v
  cases t : e.le last <;> simp [temporary, withinDates, h, v, t, FactStatus.ofBool, FactStatus.established_and] <;> rfl

theorem missing_end (b : Balance) (d n : FactStatus) :
    (b.sold.addMonthsClamped? 3 = none → sale.expected b.sold b.asOf d = .undetermined) ∧
    (b.sold.addYearsClamped? 1 = none → proceeds.expected b = (.undetermined, .undetermined)) ∧
    (b.sold.addMonthsClamped? 6 = none →
      temporary.expected b.sold b.asOf d n = (.undetermined, n)) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp [sale, proceeds, temporary, h, withinDates]

theorem invalid_chronology (b : Balance) (d n : FactStatus)
    (bad : (b.sold.valid && b.asOf.valid && b.sold.le b.asOf) = false) :
    sale.expected b.sold b.asOf d = .undetermined ∧
    proceeds.expected b = (.undetermined, .undetermined) ∧
    temporary.expected b.sold b.asOf d n = (.undetermined, n) := by
  have aux (last : Option Ymd) : withinDates b.sold b.asOf last = .undetermined := by
    cases last <;> simp [withinDates] at *
    grind
  simp [sale, proceeds, temporary, aux]

example : sale.expected ⟨2024, 1, 31⟩ ⟨2024, 4, 30⟩ .negated = .negated ∧
    sale.expected ⟨2024, 1, 31⟩ ⟨2024, 5, 1⟩ .negated = .established := by decide
example : proceeds.expected ⟨⟨2024, 2, 29⟩, ⟨2025, 2, 28⟩, .established,
    .negated, .undetermined, .undetermined⟩ = (.established, .negated) := by decide
example : temporary.expected ⟨2024, 8, 31⟩ ⟨2025, 2, 28⟩ .established .established =
    (.established, .established) ∧
    temporary.expected ⟨2024, 8, 31⟩ ⟨2025, 3, 1⟩ .established .established =
    (.negated, .established) := by decide
example : temporary.expected ⟨2024, 8, 31⟩ ⟨2025, 2, 29⟩ .established .negated =
    (.undetermined, .negated) := by decide


/-- 第37条第1款。最后一项只表示待核的其他处置，不把所有未列行为都归入禁令。 -/
@[legal_model, legal_action] inductive Disposal where
  | unpack | withdraw | deliver | ship | exchange | remodel
  | mortgage | pledge | lien | transfer | relabel | divert | other
  deriving DecidableEq, Repr

@[legal_model] def dispositions : LegalModel (List Disposal) :=
  ⟨{ source := directors.reading.source.atPosition 37 "1"
       "海关监管货物，未经海关许可，不得开拆、提取、交付、发运、调换、改装、抵押、质押、留置、转让、更换标记、移作他用或者进行其他处置。"
     methods := [.literal]
     conclusion := "列明十二类行为，其他处置保留独立的定性要求。"
     scopeNote := "只判断本款未经许可的处置禁令，不断定合同效力。" },
   [.unpack, .withdraw, .deliver, .ship, .exchange, .remodel, .mortgage, .pledge,
    .lien, .transfer, .relabel, .divert, .other]⟩

@[legal_model] def dispositionTerms : LegalModel.EnumerationMapping dispositions :=
  { entries := [("开拆", [.unpack]), ("提取", [.withdraw]), ("交付", [.deliver]),
     ("发运", [.ship]), ("调换", [.exchange]), ("改装", [.remodel]), ("抵押", [.mortgage]),
     ("质押", [.pledge]), ("留置", [.lien]), ("转让", [.transfer]), ("更换标记", [.relabel]),
     ("移作他用", [.divert]), ("进行其他处置", [.other])] }

/-- 仅提取共享动作成分，具体处置类别仍由原枚举区分。 -/
@[legal_model] def disposalActions :
    LegalModel (Disposal → List Shared.ActionVocabulary.Action) :=
  ⟨dispositions.reading, fun
    | .unpack | .withdraw | .other => [.conduct]
    | .deliver | .transfer => [.convey]
    | .ship => [.dispatch]
    | .exchange | .remodel | .relabel => [.change]
    | .mortgage | .pledge => [.guarantee]
    | .lien => [.withhold]
    | .divert => [.divert]⟩

@[legal_model] def prohibited :
    LegalModel (Disposal → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ dispositions.reading with
     externalFacts := ["货物是否受海关监管、海关许可、未列行为是否构成其他处置。"] },
   fun act supervised permit qualifies =>
     (supervised.and permit.not).and (if act = .other then qualifies else .established)⟩

theorem disposal_scope (act : Disposal) (s p q : FactStatus) :
    prohibited.expected act s p q = .established ↔
      (s = .established ∧ p = .negated) ∧ (act = .other → q = .established) := by
  simp only [prohibited, FactStatus.and_eq_established_iff]
  by_cases h : act = .other <;> cases p <;> simp [h, FactStatus.not]

example : prohibited.expected .other .established .negated .undetermined = .undetermined ∧
    prohibited.expected .pledge .established .negated .undetermined = .established := by decide

example : importLate.reading.supporting.map (fun x => x.source.provision.article) = [24] := by rfl

-- 绑定位置回归。即使条号错移不改变计算，仍须拦截。
example :
    [directors.reading.source, personalPowers.reading.source, duration.reading.source,
     importLate.reading.source, exportWindow.reading.source, beforeDeclaration.reading.source,
     measures.reading.source, inspection.reading.source, sale.reading.source, proceeds.reading.source,
     temporary.reading.source, dispositions.reading.source].map
      (fun src => (src.provision.article, src.provision.paragraph)) =
    [(6, "1.4"), (6, "1.4"), (6, "1.4"), (24, "3"), (24, "2"), (27, "1"),
     (28, "1"), (28, "1"), (30, "1"), (30, "1"), (31, "1"), (37, "1")] := by rfl

end CnLaw.Semantics.Customs.Clearance

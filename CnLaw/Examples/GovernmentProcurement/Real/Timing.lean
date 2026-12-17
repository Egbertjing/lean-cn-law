-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Examples.GovernmentProcurement.Real.Dates
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Procedure

/-!
质疑、答复、投诉期限的真实案例回放（模型：`Contest.challenge`、`Contest.intake`，
财政部令第94号第十条、第十三条、第十七条；政府采购法第五十二条）。

只有日期来自文书。文书未提及的形式要件（签字盖章、份数、请求与证据齐全、
管辖正确）一律按“齐全”输入：文书没有指出形式缺陷，这样输入使结果只取决于日期
与主体资格。凡是文书没写、却又影响结论的输入，在案例定理里显式写成参数。
-/
namespace RuleGauge.Real
open Contest

/-- 形式齐全的质疑函/投诉书（文书未指出形式缺陷）。 -/
def fullLetter : Letter :=
  ⟨.self, false, true, true, true, true, true, true, true, true, true⟩

/-- 一份质疑。`event` 是法定起算事件（7 个工作日只从它起算），`known` 是文书能确定的
最早知情日（可无，只作“不早于知情日才能提出”的下限；比法定日早且按它算会逾期的，
模型交人工核，不判逾期），`filed` 是质疑提出日（按当日送达输入）。 -/
def objection (event : Event) (known : Option Nat) (filed : Nat)
    (participant obtained ownHarm : Bool) : Objection :=
  ⟨event, known, ⟨filed, none⟩, participant, obtained, ownHarm, true, fullLetter, [1],
    false, false⟩

/-- 一份投诉：前置质疑、投诉提交日、实际答复日（无答复为 none）。 -/
def complaint (prior : Objection) (filed : Nat) (reply : Option Nat) : Complaint :=
  ⟨prior, ⟨filed, none⟩, reply, true, fullLetter, .ordinary 0, 0, [1], [1], 1, 0, 1, true,
    [1], [1], [], true, true⟩

/-- 对采购文件的质疑：文书只写了公告日，没写供应商何时拿到文件。起算按
财政部令第87号第十八条的 5 个工作日提供期届满日，但不晚于质疑当天（交质疑时
必然已拿到文件）。这是对质疑人最有利的合法读法，只为让日期争点落到投诉期限上。
`known` 取质疑当天，只用来让早于公告期届满的质疑不被当成“提前提出”，不提前起算。 -/
def docObjection (Y : Year) (notice filed : Nat) (participant ownHarm : Bool) : Objection :=
  objection (.fileNoticeEnd ((Y.after notice 5).getD notice)) (some filed) filed participant
    true ownHarm

/-- 对中标结果的质疑：按最严的读法，从中标公告当天起算。 -/
def resultObjection (notice filed : Nat) (participant ownHarm : Bool) : Objection :=
  objection (.resultNoticeEnd notice) none filed participant true ownHarm

/-! ### 模型的结构：未收到答复时，答复期届满之前的投诉判“过早”

财政部令第94号第十七条的字面是“答复期满后十五个工作日内”；财政部国库司 2021 年
答复网民咨询：答复期满前已答复、供应商不满的，“在提出质疑后的7个工作日及答复期满后
的15个工作日内均可以提起投诉”（淮南市转载 https://ggj.huainan.gov.cn/xxyd/551564087.html）。
模型据此改为：收到答复后即可投诉（`Contest.complaintStart`），未收到答复的仍须等答复期
届满。指导性案例41号在答复期届满前受理了已收到答复的投诉，只在日期上印证这一点，
该案要点讲的是资格条件，不是期限。 -/
theorem early_needs_no_answer {cal : Calendar} {z : Complaint} {c : Cure}
    (h : intake cal z c = .early) : z.hasAnswer = false := by
  cases hz : z.hasAnswer
  · rfl
  · exact absurd h (Contest.answered_not_early hz)

/-! ### 指导性案例21号（2018，J大学车辆识别系统）
9 月 4 日公告，9 月 7 日质疑，9 月 18 日答复，10 月 15 日投诉，财政部受理。 -/

def g21 : Complaint :=
  complaint (docObjection y2018 (ord 2018 9 4) (ord 2018 9 7) false true) (ord 2018 10 15)
    (some (ord 2018 9 18))

/-- 答复期届满日是 9 月 18 日；投诉期最后一天正是 10 月 15 日（中秋 9 月 24 日放假，
9 月 29、30 日调休上班，国庆 10 月 1–7 日放假）；模型判受理，与财政部一致。 -/
theorem g21_accept :
    due y2018.cal (ord 2018 9 7) .reply = some (ord 2018 9 18) ∧
    due y2018.cal (ord 2018 9 18) .complaint = some (ord 2018 10 15) ∧
    intake y2018.cal g21 = .accept := by decide +kernel

/-- 对抗检验：日历若只按周一至周五计、不认法定假日，期限会提前到 10 月 9 日，
同一份投诉被判逾期；漏掉两个调休上班日则期限推后到 10 月 17 日。 -/
theorem g21_calendar_matters :
    intake ({y2018 with off := [], on := []} : Year).cal g21 = .expired ∧
    due ({y2018 with on := []} : Year).cal (ord 2018 9 18) .complaint = some (ord 2018 10 17) := by
  decide +kernel

/-! ### 指导性案例22号（2019，C大学游泳馆泳池设备）
4 月 10 日公告，4 月 15 日质疑，4 月 19 日答复，5 月 17 日投诉，财政部受理并认定成立。 -/

def g22 (challengeReceived : Nat) : Complaint :=
  complaint (docObjection y2019 (ord 2019 4 10) challengeReceived false true) (ord 2019 5 17)
    (some (ord 2019 4 19))

/-- 按文书日期：答复期届满 4 月 24 日，投诉期最后一天 5 月 16 日（劳动节 5 月 1–4 日
放假，4 月 28 日、5 月 5 日调休上班），5 月 17 日投诉被模型判逾期。与财政部不一致。 -/
theorem g22_expired :
    due y2019.cal (ord 2019 4 15) .reply = some (ord 2019 4 24) ∧
    due y2019.cal (ord 2019 4 24) .complaint = some (ord 2019 5 16) ∧
    intake y2019.cal (g22 (ord 2019 4 15)) = .expired := by decide +kernel

/-- 若质疑函在 4 月 16 日才送达（文书只写“提出”日），模型即判受理。 -/
theorem g22_if_received_next_day :
    intake y2019.cal (g22 (ord 2019 4 16)) = .accept := by decide +kernel

/-! ### 指导性案例25号（2019，L研究所研究仪器设备）
6 月 4 日公告，6 月 20 日质疑，6 月 26 日答复，7 月 23 日投诉，财政部受理并认定第 2 项成立。 -/

def g25 (challengeReceived : Nat) : Complaint :=
  complaint (docObjection y2019 (ord 2019 6 4) challengeReceived false true) (ord 2019 7 23)
    (some (ord 2019 6 26))

/-- 按文书日期：答复期届满 7 月 1 日，投诉期最后一天 7 月 22 日，7 月 23 日投诉逾期一天。 -/
theorem g25_expired :
    due y2019.cal (ord 2019 6 20) .reply = some (ord 2019 7 1) ∧
    due y2019.cal (ord 2019 7 1) .complaint = some (ord 2019 7 22) ∧
    intake y2019.cal (g25 (ord 2019 6 20)) = .expired := by decide +kernel

theorem g25_if_received_next_day :
    intake y2019.cal (g25 (ord 2019 6 21)) = .accept := by decide +kernel

/-! ### 指导性案例41号（2020，G单位办公家具）
9 月 17 日公告，10 月 7 日质疑，10 月 8 日答复，10 月 15 日投诉，财政部受理并认定成立。 -/

def g41 : Complaint :=
  complaint (docObjection y2020 (ord 2020 9 17) (ord 2020 10 7) false true) (ord 2020 10 15)
    (some (ord 2020 10 8))

/-- 答复期（7 个工作日）到 10 月 16 日才届满（国庆中秋 10 月 1–8 日放假，10 月 10 日
调休上班）。投诉人 10 月 8 日已收到答复、10 月 15 日投诉，模型判受理，与财政部一致
（依据是国库司 2021 年答复，本案只是日期印证）。
（2026-12-13 修正前模型判“过早”，是本库对第十七条字面读得过死。） -/
theorem g41_accept :
    due y2020.cal (ord 2020 10 7) .reply = some (ord 2020 10 16) ∧
    intake y2020.cal g41 = .accept := by decide +kernel

/-- 对抗检验：同一份投诉若未收到答复（答复日不写），10 月 15 日仍在答复期内，判“过早”。 -/
theorem g41_early_if_unanswered :
    intake y2020.cal {g41 with response := none} = .early := by decide +kernel

/-! ### 指导性案例35号（2022，Y单位主副食品）
7 月 26 日中标公告，7 月 27 日质疑，8 月 10 日答复（已过 7 个工作日），8 月 26 日投诉。 -/

def g35 : Complaint :=
  complaint (resultObjection (ord 2022 7 26) (ord 2022 7 27) true true) (ord 2022 8 26)
    (some (ord 2022 8 10))

/-- 答复期届满 8 月 5 日（实际 8 月 10 日才答复），投诉期最后一天恰是 8 月 26 日。 -/
theorem g35_accept_on_last_day :
    due y2022.cal (ord 2022 7 27) .reply = some (ord 2022 8 5) ∧
    due y2022.cal (ord 2022 8 5) .complaint = some (ord 2022 8 26) ∧
    intake y2022.cal g35 = .accept := by decide +kernel

/-! ### 指导性案例31号（2019，S局智能安检系统）
3 月 29 日开标，4 月 10 日质疑，代理机构未答复，5 月 7 日投诉。 -/

def g31 : Complaint :=
  complaint (objection (.stageEnd (ord 2019 3 29)) none (ord 2019 4 10) true true true)
    (ord 2019 5 7) none

/-- 质疑期最后一天正是 4 月 10 日（清明 4 月 5 日放假）；无答复时投诉期从
4 月 19 日答复期届满后起算，到 5 月 13 日（劳动节 5 月 1–4 日放假，4 月 28 日、
5 月 5 日调休上班）；5 月 7 日投诉受理。 -/
theorem g31_accept :
    due y2019.cal (ord 2019 3 29) .challenge = some (ord 2019 4 10) ∧
    due y2019.cal (ord 2019 4 10) .reply = some (ord 2019 4 19) ∧
    due y2019.cal (ord 2019 4 19) .complaint = some (ord 2019 5 13) ∧
    intake y2019.cal g31 = .accept := by decide +kernel

/-! ### 指导性案例32号（2019，X局监管系统）
5 月 5 日（调休上班的星期日）中标公告，5 月 6 日质疑，5 月 16 日答复，5 月 31 日投诉。 -/

def g32 : Complaint :=
  complaint (resultObjection (ord 2019 5 5) (ord 2019 5 6) true true) (ord 2019 5 31)
    (some (ord 2019 5 16))

/-- 答复期 5 月 15 日届满，实际答复晚一天；投诉在期限内，模型判受理。 -/
theorem g32_accept :
    due y2019.cal (ord 2019 5 6) .reply = some (ord 2019 5 15) ∧
    intake y2019.cal g32 = .accept := by decide +kernel

/-! ### 指导性案例26号（2018，M研究院空调及电力改造）
投标人 B 公司质疑、投诉“自己的投标不应通过符合性审查”。财政部：不涉及 B 公司
自身权益受损，不具备质疑投诉资格，驳回投诉。 -/

def g26 (ownHarm : Bool) : Complaint :=
  complaint (resultObjection (ord 2018 8 13) (ord 2018 8 14) true ownHarm) (ord 2018 8 30)
    (some (ord 2018 8 20))

/-- 把“主张的是自己权益受损”输入为否（这正是财政部的认定），模型判无有效质疑；
输入为是，同样的日期就会受理。结论完全取决于这个外部输入。 -/
theorem g26_standing_is_input :
    intake y2018.cal (g26 false) = .noPrior ∧ intake y2018.cal (g26 true) = .accept := by
  decide +kernel

/-! ### 指导性案例29号（2018，X厅信息应用平台）
T 公司经营范围为印刷，对招标文件质疑（12 月 8 日）、投诉（12 月 19 日）。财政部：
T 公司明显不具备履约所需设备和专业技术能力，不是潜在供应商，受理后驳回。 -/

def g29 (obtained : Bool) : Complaint :=
  complaint (objection (.fileNoticeEnd ((y2018.after (ord 2018 12 5) 5).getD 0))
      (some (ord 2018 12 8)) (ord 2018 12 8) false obtained true)
    (ord 2018 12 19) (some (ord 2018 12 14))

/-- 模型的资格检查只看“是否获取采购文件”，不看是否具备政府采购法第二十二条的
履约能力。若 T 公司已获取文件（案例要点的前提），模型判受理，与财政部不一致；
若未获取，模型判无有效质疑——结论碰巧相同，理由不同。 -/
theorem g29_no_capacity_screen :
    intake cal2018to19 (g29 true) = .accept ∧ intake cal2018to19 (g29 false) = .noPrior := by
  decide +kernel

/-! ### 指导性案例28号（2018，Z研究所修缮购置实验仪器，举报案） -/

/-- 7 月 4 日公告，7 月 20 日质疑，7 月 31 日答复。质疑在 5 日提供期届满（7 月 11 日）
后第 7 个工作日提出，答复在收到质疑后第 7 个工作日作出，两者都卡在期限最后一天。
财政部：答复未超期。 -/
theorem g28_reply_on_time :
    y2018.after (ord 2018 7 4) 5 = some (ord 2018 7 11) ∧
    due y2018.cal (ord 2018 7 11) .challenge = some (ord 2018 7 20) ∧
    due y2018.cal (ord 2018 7 20) .reply = some (ord 2018 7 31) := by decide +kernel

/-- 只购买文件、未投标的举报人，对中标结果没有质疑资格（模型）；财政部同此意见。 -/
theorem g28_nonbidder_result : standing .result false true = false := rfl

/-! ### 吉林省财政厅 吉财采购〔2025〕576号
8 月 1 日中标公告，8 月 5 日受理质疑，8 月 6 日答复，8 月 25 日受理投诉。 -/

def jl576 : Complaint :=
  complaint (resultObjection (ord 2025 8 1) (ord 2025 8 5) true true) (ord 2025 8 25)
    (some (ord 2025 8 6))

theorem jl576_accept :
    due y2025.cal (ord 2025 8 5) .reply = some (ord 2025 8 14) ∧
    intake y2025.cal jl576 = .accept := by decide +kernel

/-! ### 福建省财政厅投诉处理决定（2025-10-31，彩超分包五）
8 月 28 日成交公告，9 月 1 日质疑，9 月 8 日答复，9 月 18 日收到投诉。 -/

def fjUltrasound : Complaint :=
  complaint (resultObjection (ord 2025 8 28) (ord 2025 9 1) true true) (ord 2025 9 18)
    (some (ord 2025 9 8))

theorem fj_accept : intake y2025.cal fjUltrasound = .accept := by decide +kernel

/-! ### 青海省财政厅投诉处理决定书（2025-11-11，生态环境监测专用设备）
8 月 13 日公告，8 月 26 日质疑，9 月 2 日答复，9 月 15 日送达投诉书，9 月 18 日通知补正，
9 月 24 日收到补正后的投诉书并受理。 -/

def qhMonitor : Complaint :=
  complaint (docObjection y2025 (ord 2025 8 13) (ord 2025 8 26) false true) (ord 2025 9 15)
    (some (ord 2025 9 2))

/-- 原投诉书在期限内。补正期限文书未写明：期限不早于 9 月 24 日则受理，
早于则驳回。财政部门受理了，模型与其相容。 -/
theorem qh_cure :
    intake y2025.cal qhMonitor (.resubmitted (ord 2025 9 24) (ord 2025 9 24)) = .accept ∧
    intake y2025.cal qhMonitor (.resubmitted (ord 2025 9 23) (ord 2025 9 24)) = .reject := by
  decide +kernel

/-! ### 质疑函形式缺陷与实际知情日（2026-12-13 修正的两处，用真实案例日期做反向检验） -/

/-- 指导性案例21号的日期，若质疑函没写法律依据：财政部令第94号第十二条只要“必要的
法律依据”，第十三条不得拒收。按律师清单第26条建议口径，质疑函缺项不影响“已依法进行
质疑”，与原案一样受理；另一读法（`.review`）交人工核（`verifyPriorLetter`）；09-01
修正前直接判“未依法质疑”（`noPrior`）。 -/
theorem g21_letter_without_grounds :
    intake y2018.cal
      {g21 with prior := {g21.prior with letter := {fullLetter with legalGrounds := false}}} =
      .accept ∧
    intake y2018.cal
      {g21 with prior := {g21.prior with letter := {fullLetter with legalGrounds := false}}}
      .first .statutory .review = .verifyPriorLetter := by decide +kernel

/-- 指导性案例35号的日期，若文书记载投诉人在 7 月 15 日就已知道结果（早于 7 月 26 日
公告）：7 月 27 日提出的质疑从公告起算在期限内，只是按更早的知情日算会逾期。这是假设的
日期，不是原案事实（原案没有更早的知情记载，照常受理）。按律师清单第25条建议口径（第三轮
复核后改）交人工核（`verifyKnowledge`）；只从法定应知日起算的读法（`.statutory`）受理；
09-01 修正前直接判逾期（`noPrior`）。 -/
theorem g35_earlier_knowledge_reviewed :
    intake y2022.cal {g35 with prior := {g35.prior with actualKnowledge := some (ord 2022 7 15)}} =
      .verifyKnowledge ∧
    intake y2022.cal {g35 with prior := {g35.prior with actualKnowledge := some (ord 2022 7 15)}}
      .first .statutory = .accept := by decide +kernel

end RuleGauge.Real

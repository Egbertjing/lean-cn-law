-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Examples.GovernmentProcurement.Real.Timing
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.ContestCore
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.Tender
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Remedy

/-!
第三轮改动规则的真实案例回放（ca 组，编号 N3ca-01…07，条目见
`data/government_procurement/cases.json`）。

覆盖的改动：公告期内或公告当天提出的质疑不算逾期（`Contest.early_not_untimely`）；
质疑逾期未处理一律警告（`Formal.ContestCore.unansweredWarn` 默认 `.reg68`，律师清单第52条）；
签约 30 日期限按 87 号令同一张日历（`Fulfil.signingDeadlineOn`、`signingWindow243`）；
评标中发现文件问题须停止、修改后重新采购（`Tender.next`、`Formal.Tender.defectRestart`）。

只有日期与处理结果来自文书；文书未写、却影响结论的输入写成参数，或在定理注释里说明。
形式要件按“齐全”输入（同 `Timing.lean`）。
-/
namespace RuleGauge.Real
open Contest

/-- 国办发明电〔2020〕27号（2021 年安排，gov.cn 原文已核对）。2021-01-01 是星期五。 -/
def y2021 : Year :=
  ⟨2021, 4,
    spanMD 1 1 3 ++ spanMD 2 11 17 ++ spanMD 4 3 5 ++ spanMD 5 1 5 ++ spanMD 6 12 14 ++
      spanMD 9 19 21 ++ spanMD 10 1 7,
    [(2,7),(2,20),(4,25),(5,8),(9,18),(9,26),(10,9)]⟩

/-- 国办发明电〔2022〕16号（2023 年安排，gov.cn 原文已核对）。2023-01-01 是星期日；
元旦 2022-12-31 至 2023-01-02 放假，2023 年内只记 1 月 1、2 日。 -/
def y2023 : Year :=
  ⟨2023, 6,
    spanMD 1 1 2 ++ spanMD 1 21 27 ++ [(4,5)] ++ spanMD 4 29 30 ++ spanMD 5 1 3 ++
      spanMD 6 22 24 ++ spanMD 9 29 30 ++ spanMD 10 1 6,
    [(1,28),(1,29),(4,23),(5,6),(6,25),(10,7),(10,8)]⟩

/-- 跨年回放：2022 年接 2023 年，下标从 2022 年 1 月 1 日连续计。 -/
def cal2022to23 : Calendar := y2022.cal ++ y2023.cal

theorem weekday_spot_round3 :
    (y2021.jan1 + ord 2021 9 26) % 7 = 6 ∧ (y2023.jan1 + ord 2023 2 26) % 7 = 6 ∧
    (y2022.jan1 + ord 2022 9 17) % 7 = 5 ∧ (y2022.jan1 + ord 2022 9 21) % 7 = 2 ∧
    y2021.workday (ord 2021 9 26) = true ∧ y2023.workday (ord 2023 2 26) = false := by
  decide

/-- 某日的 (周末, 放假日, 调休上班) 事实，供 87 号令期限的日历版（`Tender.restFlags`）使用。 -/
def Year.facts (Y : Year) (n : Nat) : Bool × Bool × Bool :=
  (decide ((Y.jan1 + n) % 7 ≥ 5), Y.off.any (fun md => Y.at md == n),
    Y.on.any (fun md => Y.at md == n))

/-- 自 `start` 起连续 `k` 天的日历事实。 -/
def Year.factsFrom (Y : Year) (start k : Nat) : List (Bool × Bool × Bool) :=
  (List.range k).map fun i => Y.facts (start + i)

/-! ## N3ca-01 粤财采决〔2021〕18号（广东省财政厅，劳动人事争议调解公共服务及仲裁辅助服务项目）
2021 年 9 月 26 日（星期日，国庆调休上班日）发布中标公告，投诉人同日质疑；10 月 11 日答复；
10 月 18 日投诉，财政厅当日受理，按实体审查（事项 1、3 不成立，事项 2 不属质疑范围）。
87 号令第六十九条公告期 1 个工作日：按字面，公告期 9 月 27 日届满；按最严读法从公告当天起算。
质疑提出在公告期届满之前。 -/

def gd18 (noticeEnd : Nat) : Complaint :=
  complaint (objection (.resultNoticeEnd noticeEnd) none (ord 2021 9 26) true true true)
    (ord 2021 10 18) (some (ord 2021 10 11))

/-- 公告期届满日按字面是 9 月 27 日；质疑早于届满日提出，第三轮改后的规则不判逾期
（`early_not_untimely` 的前提成立：提出日 ≤ 法定应知日）；投诉受理。按最严读法
（届满日取公告当天）结论相同。 -/
theorem n3ca01_gd18_early_challenge :
    y2021.after (ord 2021 9 26) 1 = some (ord 2021 9 27) ∧
    (gd18 (ord 2021 9 27)).prior.filed.day ≤ (gd18 (ord 2021 9 27)).prior.event.day ∧
    challenge y2021.cal (gd18 (ord 2021 9 27)).prior = .proceed ∧
    challenge y2021.cal (gd18 (ord 2021 9 27)).prior .statutory = .proceed ∧
    intake y2021.cal (gd18 (ord 2021 9 27)) = .accept ∧
    intake y2021.cal (gd18 (ord 2021 9 26)) = .accept := by decide +kernel

/-- 同一案件的定理形式：任何默认/`.statutory` 读法下都不会判这份质疑逾期。 -/
theorem n3ca01_gd18_not_untimely :
    challenge y2021.cal (gd18 (ord 2021 9 27)).prior ≠ .untimely :=
  early_not_untimely (cal := y2021.cal) (x := (gd18 (ord 2021 9 27)).prior)
    (d := ord 2021 10 12) (k := .review) (lc := true) (by decide) (by decide +kernel)
    (by decide) (by decide)

open RuleGauge.Formal.ContestCore in
/-- 答复期 7 个工作日到 10 月 11 日（国庆 10 月 1–7 日放假，10 月 9 日调休上班），当天答复，
不逾期，默认口径不警告。财政厅只就答复未写法律依据“另行处理”，没有就答复时间处理。 -/
theorem n3ca01_gd18_reply_on_time :
    due y2021.cal (ord 2021 9 26) .reply = some (ord 2021 10 11) ∧
    unansweredWarn y2021.cal (ord 2021 9 26) (ord 2021 10 18) (some (ord 2021 10 11))
      false false = some false := by decide +kernel

/-! ## N3ca-02 甬高新采处字〔2023〕第01号（宁波高新区财政局）
2022 年 12 月 5 日 EMS 寄出质疑，12 月 6 日采购人、代理机构签收；12 月 14 日答复寄出、
12 月 15 日送达；2023 年 1 月 3 日投诉并受理。投诉事项 1（未在法定期限内答复）：财政局认定
7 个工作日内已答复，不成立，驳回。 -/

open RuleGauge.Formal.ContestCore in
/-- 答复期届满 12 月 15 日，12 月 14 日已答复：不逾期，默认口径不警告。投诉期从答复期届满起
15 个工作日到 2023 年 1 月 6 日（1 月 2 日元旦放假），1 月 3 日投诉在期内。与财政局一致。 -/
theorem n3ca02_ningbo_reply_on_time :
    due y2022.cal (ord 2022 12 6) .reply = some (ord 2022 12 15) ∧
    overdue y2022.cal .challenge (ord 2022 12 6) (ord 2023 1 3 + 365) (some (ord 2022 12 14)) =
      some false ∧
    unansweredWarn cal2022to23 (ord 2022 12 6) (ord 2023 1 3 + 365) (some (ord 2022 12 14))
      false false = some false ∧
    due cal2022to23 (ord 2022 12 15) .complaint = some (ord 2023 1 6 + 365) := by
  decide +kernel

/-! ## N3ca-03 广州市财政局 行政处理决定书（广东秤风采购招标有限公司，2022-12-08 公布）
“新冠病毒感染疫情常态化防控垃圾桶采购”（GDCFCG-GDGZ-20220153）。代理机构 2022 年 9 月 21 日
收到质疑函，10 月 8 日才答复。财政局认定“质疑答复超过法定时限”，违反法第五十三条、94 号令
第十三条，处理是责令整改、15 个工作日内报送整改情况；没有警告。 -/

open RuleGauge.Formal.ContestCore in
/-- 答复期届满 9 月 30 日（与财政局所算相同），10 月 8 日（国庆后调休上班的星期六）答复，逾期。
模型默认口径（条例第六十八条（八）→ 法第七十一条，律师清单第52条）判应当警告；财政局只责令
整改。**不一致。** 改用 `.order36`（94 号令第三十六条）时，迟答复不在第（二）项“不予答复”之内，
模型不下结论（`none`）。 -/
theorem n3ca03_gz_late_reply_warned :
    due y2022.cal (ord 2022 9 21) .reply = some (ord 2022 9 30) ∧
    y2022.workday (ord 2022 10 8) = true ∧
    overdue y2022.cal .challenge (ord 2022 9 21) (ord 2022 12 8) (some (ord 2022 10 8)) =
      some true ∧
    unansweredWarn y2022.cal (ord 2022 9 21) (ord 2022 12 8) (some (ord 2022 10 8))
      false false = some true ∧
    unansweredWarn y2022.cal (ord 2022 9 21) (ord 2022 12 8) (some (ord 2022 10 8))
      false false .order36 = none := by decide +kernel

/-! ## N3ca-04 江财采决〔2023〕7号（江门市财政局，江门市人民医院云桌面虚拟化工作站及相关硬件采购，
JM2023-A003）
2023 年 2 月 20 日采购公告；2 月 25 日提出质疑，2 月 26 日（星期日）快递放到采购人无人值守的临时
存放点；3 月 13 日投诉，财政局当日受理；3 月 14 日采购人经财政局电话告知找到质疑函，当日答复。
财政局：存放点期间按 94 号令第四十二条、《快递暂行条例》第二十五条算“在途时间”，暂无证据
证明有不答复或延迟答复的主观故意，没有就答复时间作任何处理；投诉按实体审查，部分成立。 -/

/-- 对采购文件的质疑；送达日是参数（文书的两种读法：2 月 26 日放到存放点，或 3 月 14 日找到）。 -/
def jm7 (received : Nat) : Complaint :=
  let o := docObjection y2023 (ord 2023 2 20) (ord 2023 2 25) false true
  complaint { o with filed := ⟨received, some (ord 2023 2 25)⟩ } (ord 2023 3 13) none

open RuleGauge.Formal.ContestCore in
/-- 按放到存放点之日（2 月 26 日）送达：答复期 3 月 7 日届满，3 月 13 日投诉受理（与财政局一致），
但 3 月 14 日答复逾期，默认口径应警告（财政局未处理，**不一致**）。
按财政局“在途”的读法（3 月 14 日才收到）：当天答复不逾期、不警告（一致），但 3 月 13 日的
投诉早于答复期届满，模型判“过早”，与财政局当日受理相反。没有哪一个送达日能同时复现财政局的
两个结论。 -/
theorem n3ca04_jm_receipt_split :
    due y2023.cal (ord 2023 2 26) .reply = some (ord 2023 3 7) ∧
    intake y2023.cal (jm7 (ord 2023 2 26)) = .accept ∧
    unansweredWarn y2023.cal (ord 2023 2 26) (ord 2023 4 28) (some (ord 2023 3 14))
      false false = some true ∧
    intake y2023.cal (jm7 (ord 2023 3 14)) = .early ∧
    unansweredWarn y2023.cal (ord 2023 3 14) (ord 2023 4 28) (some (ord 2023 3 14))
      false false = some false := by decide +kernel

/-! ## N3ca-05 陕西省财政厅 政府采购行政裁决典型案例汇编（第一批）案例九（2023-01 通报）
“xx 县乡镇集中式饮用水水源保护区标识牌采购与围网施工采购项目”：2022 年 3 月 2 日公布中标结果，
代理机构 3 月 3 日收到质疑函，至 3 月 15 日仍未答复；3 月 17 日投诉。当地财政部门：投诉事项 2
（不答复质疑）成立，依 94 号令第三十六条责令代理机构限期整改；没有警告。 -/

def sx9 : Complaint :=
  complaint (resultObjection (ord 2022 3 2) (ord 2022 3 3) true true) (ord 2022 3 17) none

open RuleGauge.Formal.ContestCore in
/-- 答复期 3 月 14 日届满；无答复，3 月 17 日投诉受理（一致）。默认口径判警告，财政部门只责令
限期整改（**不一致**）；切 `.order36` 且按“情节不严重”输入，模型不警告（与官方一致，但情节轻重
是外部输入）。 -/
theorem n3ca05_sx_unanswered :
    due y2022.cal (ord 2022 3 3) .reply = some (ord 2022 3 14) ∧
    intake y2022.cal sx9 = .accept ∧
    unansweredWarn y2022.cal (ord 2022 3 3) (ord 2022 3 17) none false false = some true ∧
    unansweredWarn y2022.cal (ord 2022 3 3) (ord 2022 3 17) none false false .order36 =
      some false := by decide +kernel

/-! ## N3ca-06 广州市财政局 行政处理决定书（广州市妇女儿童医疗中心，2024-02-01 公布）
专项检查 2022 年度采购。日用品采购项目（CZ2022-8170）2022 年 8 月 18 日发中标通知书、9 月 22 日
签合同；医疗设备采购项目（CLF0122GZ07ZC58）8 月 22 日发通知书，包一 9 月 29 日、包二包三
10 月 8 日签合同。财政局：未在 30 日内签约，违反法第四十六条第一款、87 号令第七十一条，责令整改。
文书没有提到不可抗力。 -/

/-- 日用品项目：第 30 日 9 月 17 日是星期六，默认读法顺延到 9 月 19 日；只算放假日的读法是
9 月 17 日。两种读法下 9 月 22 日签约都逾期。医疗设备项目：第 30 日 9 月 21 日（星期三），
9 月 29 日、10 月 8 日签约都逾期。不可抗力输入为无，243 号第四项不介入。与财政局一致。 -/
theorem n3ca06_gz_signing_late :
    Fulfil.signingDeadlineOn (ord 2022 8 18) (y2022.factsFrom (ord 2022 9 17) 10) =
      some (ord 2022 9 19) ∧
    Fulfil.signingDeadlineOn (ord 2022 8 18) (y2022.factsFrom (ord 2022 9 17) 10)
      .holidaysOnly = some (ord 2022 9 17) ∧
    Fulfil.signingWindow243 (some 20220818) (ord 2022 8 18) (ord 2022 9 22)
      (Tender.restFlags (y2022.factsFrom (ord 2022 9 17) 10)) none = .late ∧
    Fulfil.signingDeadlineOn (ord 2022 8 22) (y2022.factsFrom (ord 2022 9 21) 10) =
      some (ord 2022 9 21) ∧
    Fulfil.signingWindow243 (some 20220822) (ord 2022 8 22) (ord 2022 9 29)
      (Tender.restFlags (y2022.factsFrom (ord 2022 9 21) 10)) none = .late ∧
    Fulfil.signingWindow243 (some 20220822) (ord 2022 8 22) (ord 2022 10 8)
      (Tender.restFlags (y2022.factsFrom (ord 2022 9 21) 10)) none = .late := by
  decide +kernel

/-! ## N3ca-07 指导性案例37号（W 单位大数据平台采购项目投诉案，2019）
招标文件评分项“投标人结合项目建设方案进行现场阐述”未规定形式；评标中评标委员会讨论后自行决定
“所有投标人现场书写，限定在 25 分钟内”。11 月 21 日中标公告，11 月 22 日质疑，11 月 29 日答复，
12 月 4 日投诉。财政部门：评标委员会实质修改了招标文件，违反 87 号令第五十二条、第六十五条，
影响采购公平公正；中标结果无效，责令重新开展采购活动（未签合同）。湖南省财政厅“以案释法”
同一案件写明：评审标准不细化导致评审无法进行的，应停止评标，确认后修改文件重新组织采购。 -/

def g37 : Complaint :=
  complaint (resultObjection (ord 2019 11 21) (ord 2019 11 22) true true) (ord 2019 12 4)
    (some (ord 2019 11 29))

/-- 期限：答复期 12 月 3 日届满，11 月 29 日已答复，12 月 4 日投诉受理。一致。 -/
theorem n3ca07_g37_accept :
    due y2019.cal (ord 2019 11 22) .reply = some (ord 2019 12 3) ∧
    intake y2019.cal g37 = .accept := by decide +kernel

/-- 评标委员会不得自行补定评审方式：文件“未规定形式”按第六十五条“歧义/重大缺陷导致评标无法
进行”输入（`blocks` 是外部认定），模型就不许继续打分，只能停止、沟通记录；采购人确认后修改文件
重新采购。 -/
theorem n3ca07_g37_must_stop (x : Tender.ReviewFacts)
    (h : x.fileBlock = Tender.stopForFile true false true false) :
    (∀ a, Tender.next x ≠ .checkScores a) ∧
    (x.fileConfirmed = false → Tender.next x = .stopCommunicateRecord) ∧
    (x.fileConfirmed = true → Tender.next x = .amendAndRestart) := by
  have hb : x.fileBlock = true := by simpa [Tender.stopForFile] using h
  refine ⟨Tender.hardStop x hb, fun c => ?_, fun c => ?_⟩ <;> simp [Tender.next, hb, c]

/-- 处理结果：缺陷不属“违反强制性规定”，走第二十五条那支——违规（输入真）且影响（输入真，
财政部门认定“影响了采购公平公正”）才重新采购；投诉成立、未签合同、不能另行确定（评分本身失真，
输入 `a.replace = false`）时，模型给出“中标无效、重新开展采购”。与官方一致（输入决定）。 -/
theorem n3ca07_g37_restart (a : Contest.Alternatives) (h : a.replace = false) :
    Formal.Tender.defectRestart true false true true false = true ∧
    Formal.Tender.defectRestart true false true false false = false ∧
    Contest.resolve .procedure .named .established a false = .invalidateRestart := by
  refine ⟨by decide, by decide, ?_⟩
  simp [Contest.resolve, Contest.outcome, h]

end RuleGauge.Real

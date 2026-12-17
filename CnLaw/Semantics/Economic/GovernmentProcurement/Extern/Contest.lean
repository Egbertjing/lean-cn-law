-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.ContestLaw
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.ContestSpecial

/-! 质疑与投诉目录下援引外部法律的可计算内容（期限、送达日、复议机关与法院层级、监督分工）。

取到的官方原文（2026-12-13 读取）：
* 《行政复议法》（2023-09-01修订，2024-01-01施行）第20、21、23、24、25、27、88条：
  https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250306_1958905.html
* 《行政复议法实施条例》（国务院令第499号，2007-08-01施行）第15、16条：
  https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250306_1958904.html
  （该条例仍按2009年版行政复议法的条号援引，2023年修订后未见修订；这里按其文字适用。）
* 《行政诉讼法》（2017-06-27第二次修正）第14、15、18、26、45、46、48、101条：
  https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250306_1958903.html
* 最高人民法院《关于适用〈中华人民共和国行政诉讼法〉的解释》（法释〔2018〕1号，2018-02-08施行）
  第64、66、134条：https://www.court.gov.cn/fabu/xiangqing/80342.html
* 《民事诉讼法》（2023-09-01第五次修正）第85、87–91、94、95条：
  https://ipc.court.gov.cn/zh-cn/news/view-6231.html （最高人民法院知识产权法庭刊载全文）
* 《民法典》第200–204条：https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250312_1958939.html
* 《招标投标法实施条例》（2019-03-02第三次修订）第4条：
  https://www.gov.cn/gongbao/content/2019/content_5468831.htm
* 《审计法》（2021-10-23第二次修正）第2、18、22、27条：
  https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250306_1958897.html
* 《监察法》（2018-03-20通过、主席令第三号公布、自公布之日起施行；2024-12-25修正，2025-06-01施行）
  第3、15条，现第78条“本法自公布之日起施行。《中华人民共和国行政监察法》同时废止。”：
  https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250310_1958921.html ；
  公布日见 https://www.court.gov.cn/zixun/xiangqing/87202.html ；修正施行日见
  https://www.spp.gov.cn/spp/tt/202505/t20250528_696838.shtml 。
  原《行政监察法》（1997，2010修正）的监察对象“国家行政机关、国家公务员和国家行政机关任命的
  其他人员”见 https://www.court.gov.cn/zixun/xiangqing/403.html （全文未取到官方页）。
* 财库〔2024〕27号通知正文：
  https://gks.mof.gov.cn/ztztz/zhengfucaigouguanli/202412/t20241202_3948728.htm

日期一律是公历日序号（`Ymd.serial`，0 = 公元0年3月1日）。“法定休假日”逐日标记由外部日历核定，
从名义最后一日开始列；列表用完仍未找到工作日时结论为 `none`，不猜。
“不服”“知道之日”“是否属未履行法定职责”“是否从事公务”等认定是外部输入。 -/
namespace RuleGauge.Extern.Contest

open RuleGauge.Contest
open RuleGauge.Formal.ContestCore (GovLevel)
open RuleGauge.Deepen.ContestLaw (Relief58 relief58 relief58_overdue Person69 monitored69
  Auditee68 unsigned71)
open RuleGauge.Formal.ContestSpecial (agencyInstrumentsAt AgencyInstrument)

/-! ## 1. 公历日期与期间（民法典第200–203条，民事诉讼法第85条） -/

/-- 民法典第200条：期间按公历年、月、日计算。 -/
@[legal_model] structure Ymd where
  y : Nat
  m : Nat
  d : Nat
  deriving DecidableEq, Repr

@[legal_model] def leap (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

@[legal_model] def monthLen (y m : Nat) : Nat :=
  if m = 2 then (if leap y then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

@[legal_model] def Ymd.valid (x : Ymd) : Prop :=
  1 ≤ x.y ∧ 1 ≤ x.m ∧ x.m ≤ 12 ∧ 1 ≤ x.d ∧ x.d ≤ monthLen x.y x.m

/-- 公历日序号（以公元0年3月1日为0）。 -/
@[legal_model] def Ymd.serial (x : Ymd) : Nat :=
  let y' := if x.m ≤ 2 then x.y - 1 else x.y
  let era := y' / 400
  let yoe := y' % 400
  let mp := (x.m + 9) % 12
  let doy := (153 * mp + 2) / 5 + x.d - 1
  era * 146097 + yoe * 365 + yoe / 4 - yoe / 100 + doy  -- time-period-approx-ok: 公历每 400 年共 146097 日，周期内按 4 年和 100 年规则增减闰日，365 仅为平年天数。

/-- 日序号还原为年月日（与 `Ymd.serial` 互逆，下面用算例核对，未作一般证明）。 -/
@[legal_model] def ofSerial (z : Nat) : Ymd :=
  let era := z / 146097
  let doe := z % 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  ⟨yoe + era * 400 + (if m ≤ 2 then 1 else 0), m, d⟩

/-- 民法典第202条：按月计算的期间，到期月的对应日为最后一日；没有对应日的，月末日为最后一日。 -/
@[legal_model] def Ymd.addMonths (x : Ymd) (k : Nat) : Ymd :=
  let t := x.y * 12 + (x.m - 1) + k
  ⟨t / 12, t % 12 + 1, min x.d (monthLen (t / 12) (t % 12 + 1))⟩

@[legal_model] def ymd (y m d : Nat) : Nat := (Ymd.mk y m d).serial

theorem monthLen_ge (y m : Nat) : 28 ≤ monthLen y m := by
  unfold monthLen; split
  · split <;> omega
  · split <;> omega

/-- 同月内后一日的序号恰好加一。 -/
theorem serial_next_day (x : Ymd) (h : 1 ≤ x.d) :
    (Ymd.mk x.y x.m (x.d + 1)).serial = x.serial + 1 := by
  simp only [Ymd.serial]; split <;> omega

/-- 跨月、跨年、闰年二月的相邻两日（反向检验：序号没有漏日或重日）。 -/
theorem serial_boundaries :
    ymd 2024 3 1 = ymd 2024 2 29 + 1 ∧ ymd 2023 3 1 = ymd 2023 2 28 + 1 ∧
    ymd 2025 1 1 = ymd 2024 12 31 + 1 ∧ ymd 2100 3 1 = ymd 2100 2 28 + 1 ∧
    ymd 2000 3 1 = ymd 2000 2 29 + 1 ∧ ymd 2024 5 1 = ymd 2024 4 30 + 1 := by decide

theorem ofSerial_examples :
    ofSerial (ymd 2024 2 29) = ⟨2024, 2, 29⟩ ∧ ofSerial (ymd 2024 12 31) = ⟨2024, 12, 31⟩ ∧
    ofSerial (ymd 2025 1 1) = ⟨2025, 1, 1⟩ ∧ ofSerial (ymd 2026 3 1) = ⟨2026, 3, 1⟩ ∧
    ofSerial (ymd 2000 2 29) = ⟨2000, 2, 29⟩ := by decide

/-- 按月加期间后仍是合法日期。 -/
theorem addMonths_valid (x : Ymd) (k : Nat) (h : x.valid) : (x.addMonths k).valid := by
  obtain ⟨hy, hm1, hm2, hd1, _⟩ := h
  have := monthLen_ge ((x.y * 12 + (x.m - 1) + k) / 12) ((x.y * 12 + (x.m - 1) + k) % 12 + 1)
  simp only [Ymd.valid, Ymd.addMonths]
  refine ⟨by omega, by omega, by omega, ?_, Nat.min_le_right _ _⟩
  simp only [Nat.le_min]; omega

/-- 月份恰好前进 `k` 个；日不超过起算日，到期月有对应日时等于起算日。 -/
theorem addMonths_shape (x : Ymd) (k : Nat) :
    (x.addMonths k).y * 12 + ((x.addMonths k).m - 1) = x.y * 12 + (x.m - 1) + k ∧
    (x.addMonths k).d ≤ x.d ∧
    (x.d ≤ monthLen (x.addMonths k).y (x.addMonths k).m → (x.addMonths k).d = x.d) := by
  simp only [Ymd.addMonths]
  refine ⟨by omega, Nat.min_le_left _ _, fun hl => Nat.min_eq_left hl⟩

/-- 民法典第202条算例：8月31日起6个月，到期月无31日取月末（平年28日、闰年29日）。 -/
theorem month_end_examples :
    (Ymd.mk 2024 8 31).addMonths 6 = ⟨2025, 2, 28⟩ ∧ (Ymd.mk 2023 8 31).addMonths 6 = ⟨2024, 2, 29⟩ ∧
    (Ymd.mk 2024 1 15).addMonths 6 = ⟨2024, 7, 15⟩ ∧ (Ymd.mk 2024 9 30).addMonths 6 = ⟨2025, 3, 30⟩ := by
  decide

/-- 按日计算的 `n` 日期间（民法典第201、203条；民事诉讼法第85条第2款，经行政复议法第88条、
行政诉讼法第101条适用）：开始之日不计入，名义最后一日为 `start + n`；最后一日是法定休假日的，
以休假日后的第一日为最后一日。`hol` 自名义最后一日起逐日标记法定休假日。 -/
@[legal_model] def dayPeriodEnd (start n : Nat) (hol : List Bool) : Option Nat :=
  Tender.roll (start + n) hol

/-- 按月计算的 `k` 个月期间（民法典第202、203条；民事诉讼法第85条）。 -/
@[legal_model] def monthPeriodEnd (start : Nat) (k : Nat) (hol : List Bool) : Option Nat :=
  Tender.roll ((ofSerial start).addMonths k).serial hol

theorem dayPeriod_bounds (s n e : Nat) (hol : List Bool) (h : dayPeriodEnd s n hol = some e) :
    s + n ≤ e ∧ e < s + n + hol.length := by
  obtain ⟨le, fin, _⟩ := Tender.roll_between _ _ _ h
  have := (List.getElem?_eq_some_iff.mp fin).1
  omega

/-- 名义最后一日不是休假日时不顺延；是休假日时移到其后第一个非休假日。 -/
theorem dayPeriod_roll (s n : Nat) (r : List Bool) :
    dayPeriodEnd s n (false :: r) = some (s + n) ∧
    dayPeriodEnd s n (true :: true :: false :: r) = some (s + n + 2) := by
  simp [dayPeriodEnd, Tender.roll]

/-! ## 2. GPL-058、MOF94-033：行政复议与行政诉讼的期限、复议机关、法院层级 -/

/-- 行政复议法第20条第1款：60日（法律规定超过60日的除外；政府采购法未规定更长期限）。 -/
@[legal_model] def reconDays : Nat := 60
/-- 行政诉讼法第46条第1款：直接起诉6个月。 -/
@[legal_model] def suitMonths : Nat := 6
/-- 行政诉讼法第45条：不服复议决定或复议逾期，15日。 -/
@[legal_model] def afterReconDays : Nat := 15

/-! ### 送达（MOF94-034：参照民事诉讼法） -/

/-- 投诉处理决定书的送达方式（民事诉讼法第87–95条）。 -/
@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Service where
  /-- 第87、88、94条：受送达人或其同住成年家属、负责收件人、代理人、代收人、转交后本人签收。 -/
  | signed (day : Nat)
  /-- 第89条：拒收后留置；`recorded`：已由见证人到场记明，或拍照、录像记录。 -/
  | leftAfterRefusal (day : Nat) (recorded : Bool)
  /-- 第90条：经受送达人同意的电子送达，以到达特定系统之日为送达日。 -/
  | electronic (consented : Bool) (arrived : Nat)
  /-- 第91条：邮寄送达，以回执上注明的收件日期为送达日；交邮日不影响。 -/
  | post (sent receipt : Nat)
  /-- 第95条：下落不明或其他方式无法送达的公告送达，自发出公告之日起经过30日视为送达。 -/
  | notice (published : Nat) (otherMeansFailed : Bool)
  deriving DecidableEq, Repr

/-- 送达日；前提不满足（未记录的留置、未经同意的电子送达、未穷尽其他方式的公告）为 `none`。
公告期满日不作休假日顺延（第95条“经过三十日”，未见顺延规定）。 -/
@[legal_model] def servedOn : Service → Option Nat
  | .signed d => some d
  | .leftAfterRefusal d r => if r then some d else none
  | .electronic c a => if c then some a else none
  | .post _ r => some r
  | .notice p f => if f then some (p + 30) else none

theorem post_sent_irrelevant (a b r : Nat) : servedOn (.post a r) = servedOn (.post b r) := rfl

theorem electronic_needs_consent (a : Nat) : servedOn (.electronic false a) = none := rfl

theorem notice_needs_failure (p : Nat) : servedOn (.notice p false) = none := rfl

/-- 公告送达的送达日比发出公告晚整30日，任何其他方式的送达日都等于其记载日。 -/
theorem notice_thirty (p : Nat) : servedOn (.notice p true) = some (p + 30) := rfl

/-- 行政复议法实施条例第15条第1款(二)(三)(四)、(六)与第2款：直接送达自签收之日、邮寄自签收之日、
公告自公告期满之日起算；被申请人能证明更早知道的，自证明之日起算（`provenKnown`）；应当送达而未
送达的，视为不知道（`none`）。 -/
@[legal_model] def knownDay (s : Option Service) (provenKnown : Option Nat) : Option Nat :=
  match provenKnown with
  | some k => some k
  | none => s.bind servedOn

theorem unserved_unknown : knownDay none none = none := rfl

/-- 复议申请期限最后一日（行政复议法第20条第1款、第88条）。 -/
@[legal_model] def reconLastDay (known : Nat) (hol : List Bool) : Option Nat := dayPeriodEnd known reconDays hol

/-- 直接起诉期限最后一日（行政诉讼法第46条第1款、第101条）。 -/
@[legal_model] def suitLastDay (known : Nat) (hol : List Bool) : Option Nat := monthPeriodEnd known suitMonths hol

/-- 复议后起诉期限最后一日：收到复议决定书之日或复议期满之日起15日（行政诉讼法第45条）。 -/
@[legal_model] def afterReconLastDay (received : Nat) (hol : List Bool) : Option Nat :=
  dayPeriodEnd received afterReconDays hol

/-- 公告送达的决定：复议期限从发出公告之日起整90日才名义届满（30日公告期 + 60日）。 -/
theorem notice_recon (p : Nat) (r : List Bool) :
    ((some (Service.notice p true)).bind servedOn).bind (fun k => reconLastDay k (false :: r)) =
      some (p + 90) := by
  simp [servedOn, reconLastDay, reconDays, dayPeriodEnd, Tender.roll]

/-- 算例：2024-08-31 签收，复议最后一日 2024-10-30；起诉最后一日为 2025-02-28（无对应日取月末）。 -/
theorem relief_periods_example :
    reconLastDay (ymd 2024 8 31) [false] = some (ymd 2024 10 30) ∧
    suitLastDay (ymd 2024 8 31) [false] = some (ymd 2025 2 28) ∧
    afterReconLastDay (ymd 2024 12 20) [false] = some (ymd 2025 1 4) := by decide

/-- 起诉期限永远不短于复议期限（6个月对应日至少晚于60日）——以 2024 年每月末为例逐一核对。 -/
theorem suit_after_recon_examples :
    ∀ m ∈ [1,2,3,4,5,6,7,8,9,10,11,12],
      (reconLastDay (ymd 2024 m (monthLen 2024 m)) [false]).getD 0 <
      (suitLastDay (ymd 2024 m (monthLen 2024 m)) [false]).getD 0 := by decide

/-- 行政复议法第20条第3款（行政诉讼法解释第64条同构）：未告知权利、复议机关或期限的，自知道这些
之日（`learned`）起算60日，但自知道行为内容之日（`known`）起最长不超过一年。 -/
@[legal_model] def reconLastDayUninformed (known learned : Nat) (hol capHol : List Bool) : Option Nat :=
  match dayPeriodEnd learned reconDays hol, monthPeriodEnd known 12 capHol with
  | some a, some b => some (min a b)
  | _, _ => none

/-- 行政诉讼法解释第64条：未告知起诉期限的，自知道起诉期限之日起算6个月，最长一年。 -/
@[legal_model] def suitLastDayUninformed (known learned : Nat) (hol capHol : List Bool) : Option Nat :=
  match monthPeriodEnd learned suitMonths hol, monthPeriodEnd known 12 capHol with
  | some a, some b => some (min a b)
  | _, _ => none

theorem uninformed_capped (k l e : Nat) (h c : List Bool)
    (hr : reconLastDayUninformed k l h c = some e) :
    ∃ cap, monthPeriodEnd k 12 c = some cap ∧ e ≤ cap := by
  unfold reconLastDayUninformed at hr
  split at hr
  · rename_i a b _ hb
    simp at hr; subst hr
    exact ⟨b, hb, Nat.min_le_right _ _⟩
  · simp at hr

/-- 反向检验：知道期限比知道内容晚了 11 个月时，一年上限截断了 60 日期间。 -/
theorem uninformed_cap_bites :
    reconLastDayUninformed (ymd 2024 1 10) (ymd 2024 12 10) [false] [false] = some (ymd 2025 1 10) ∧
    reconLastDay (ymd 2024 12 10) [false] = some (ymd 2025 2 8) := by decide +kernel

/-- 行政复议法第21条、行政诉讼法第46条第2款：非不动产案件自行为作出之日起超过五年不予受理。 -/
@[legal_model] def withinOuterLimit (act filed : Nat) (hol : List Bool) : Option Bool :=
  (monthPeriodEnd act 60 hol).map (fun e => decide (filed ≤ e))

theorem outer_limit_example :
    withinOuterLimit (ymd 2020 2 29) (ymd 2025 2 28) [false] = some true ∧
    withinOuterLimit (ymd 2020 2 29) (ymd 2025 3 1) [false] = some false := by decide

/-! ### 逾期未处理（GPL-058 第二种情形） -/

/-- 行政复议法实施条例第16条第1款(一)：申请履行法定职责而未履行，有履行期限规定的，复议期限自
履行期限届满之日起算；行政诉讼法解释第66条：起诉期限为届满之日起6个月。履行期限为投诉处理的
30个工作日（GPL-056、MOF94-026，`Contest.due`）。 -/
@[legal_model] def overdueReconLast (cal : Calendar) (received : Nat) (sp : List Interval) (hol : List Bool) :
    Option Nat :=
  (due cal received .decision sp).bind (fun d => dayPeriodEnd d reconDays hol)

@[legal_model] def overdueSuitLast (cal : Calendar) (received : Nat) (sp : List Interval) (hol : List Bool) :
    Option Nat :=
  (due cal received .decision sp).bind (fun d => monthPeriodEnd d suitMonths hol)

theorem overdue_recon_from_due (cal : Calendar) (rec d : Nat) (sp : List Interval) (r : List Bool)
    (h : due cal rec .decision sp = some d) :
    overdueReconLast cal rec sp (false :: r) = some (d + 60) := by
  simp [overdueReconLast, h, dayPeriodEnd, reconDays, Tender.roll]

/-- 行政复议法第23条第1款(三)、第2款（2024-01-01起）：认为行政机关存在第11条规定的未履行法定职责
情形的，应当先申请行政复议。`nonPerformance11`：逾期未处理投诉是否属第11条未履行法定职责情形
（外部认定）。属于时只剩复议一条路；GPL-058 的“或者”任选在此被复议前置取代。 -/
@[legal_model] def relief58Now (overdue nonPerformance11 : Bool) : List Relief58 :=
  if overdue then (if nonPerformance11 then [.reconsideration] else [.reconsideration, .litigation])
  else []

/-- 只就文字对照：单看 GPL-058（`relief58`，不看其他法律）给出两条路；现行行政复议法第23条在
被认定为未履行法定职责时只许先复议。这不当然是两法冲突：GPL-058 写的是"可以**依法**申请行政
复议或者…提起行政诉讼"，"依法"把先后顺序交给复议、诉讼的法律（行政诉讼法第44条也让"法律、
法规规定应当先申请复议的"先复议），按这一读法两条并不矛盾（review3 r5 #4、r7 #4）。 -/
theorem gpl58_vs_recon23 (cal : Calendar) (rec today d : Nat) (sp : List Interval) (b : Bool)
    (h : due cal rec .decision sp = some d) (late : d < today) :
    Relief58.litigation ∈ relief58 cal rec today sp none b ∧
    Relief58.litigation ∉ relief58Now true true ∧ relief58Now true false = [.reconsideration, .litigation] := by
  rw [relief58_overdue cal rec today d sp b h late]; decide

/-- 逾期未处理投诉时选哪条救济规则。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive Reading58 where
  /-- 法第58条"依法"：先后顺序按申请时施行的复议法办。2024-01-01 起行政复议法（2023修订）
  第23条第1款(三)：属第11条未履行法定职责情形的，先复议（`relief58Now`）；此前的行政复议法
  没有这一前置，任选。 -/
  | byLaw58
  /-- 把法第58条读成排除复议前置的特别规定：任何时候都任选。注意：法第58条（2002/2014）是旧的
  特别规定、行政复议法（2023）是新的一般规定，若两者真不一致，立法法第105条第1款要求不能确定
  如何适用时由全国人大常委会裁决，不能直接用第103条"特别规定优先"得出这一结论。 -/
  | specialLaw58
  /-- 认为两法冲突且不能确定如何适用（立法法第105条第1款，由全国人大常委会裁决）：2024-01-01
  起属未履行法定职责的不下结论（`none`）。 -/
  | npcsc105
  deriving DecidableEq, Repr

/-- YYYYMMDD 形式的日期是否填全（年份 1900–9999，月 1–12，日 1–31）。 -/
@[legal_model] def ymdGiven (d : Nat) : Bool :=
  decide (19000101 ≤ d ∧ d ≤ 99991231 ∧ 1 ≤ d / 100 % 100 ∧ d / 100 % 100 ≤ 12 ∧
    1 ≤ d % 100 ∧ d % 100 ≤ 31)

/-- 行政复议法（2023修订）施行日。 -/
@[legal_model] def recon2023From : Nat := 20240101

-- 建议口径（律师清单第114条，待律师确认）：投诉逾期未处理，按法第58条"依法"申请复议或起诉：2024-01-01 起申请的，属行政复议法第23条第1款(三)未履行法定职责情形的先复议，不属的任选；此前任选（法第58条"依法"把先后交给复议法、诉讼法，两法不冲突，不必援引立法法第103条）；另一读法：`r := .specialLaw58`（任何时候任选）、`r := .npcsc105`（认为两法冲突，交人工核）
/-- 逾期未处理时可走的救济。`appliedYmd`：申请复议或起诉之日（YYYYMMDD，程序按行为时施行的法律）；
没填全时 `none`（待核）。`nonPerformance11`：逾期未处理投诉是否属行政复议法第11条未履行法定职责
情形（外部认定）。 -/
@[legal_model] def relief58Default (appliedYmd : Nat) (overdue nonPerformance11 : Bool)
    (r : Reading58 := .byLaw58) : Option (List Relief58) :=
  if !ymdGiven appliedYmd then none
  else if appliedYmd < recon2023From then
    some (if overdue then [.reconsideration, .litigation] else [])
  else match r with
    | .byLaw58 => some (relief58Now overdue nonPerformance11)
    | .specialLaw58 => some (if overdue then [.reconsideration, .litigation] else [])
    | .npcsc105 => if overdue && nonPerformance11 then none else some (relief58Now overdue nonPerformance11)

/-- 2024-01-01 前申请的：各读法都与 `relief58` 的逾期分支一致，两条路都开着。 -/
theorem relief58Default_before2024 (cal : Calendar) (rec today d : Nat) (sp : List Interval)
    (b n : Bool) (r : Reading58) (y : Nat) (g : ymdGiven y = true) (old : y < recon2023From)
    (h : due cal rec .decision sp = some d) (late : d < today) :
    relief58Default y true n r = some (relief58 cal rec today sp none b) := by
  rw [relief58_overdue cal rec today d sp b h late]
  simp [relief58Default, g, old]

/-- 默认口径下，2024-01-01 起申请且属未履行法定职责的，诉讼不再直接开放，只能先复议；
不属的仍任选。 -/
theorem relief58Default_after2024 (y : Nat) (g : ymdGiven y = true) (now : recon2023From ≤ y) :
    relief58Default y true true = some [.reconsideration] ∧
    relief58Default y true false = some [.reconsideration, .litigation] := by
  have : ¬ y < recon2023From := by omega
  simp [relief58Default, g, this, relief58Now]

/-- 日期没填全不下结论（FIX3：施行日之前的事实不适用新法，日期不全返回待核）。 -/
theorem relief58Default_needs_date (d : Nat) (h : ymdGiven d = false) (o n : Bool)
    (r : Reading58) : relief58Default d o n r = none := by
  simp [relief58Default, h]

theorem ymdGiven_examples :
    ymdGiven 0 = false ∧ ymdGiven 2025 = false ∧ ymdGiven 20241301 = false ∧
    ymdGiven 20240101 = true := by decide

/-- review3 r7 #4 的反例：2025年财政部门逾期没处理投诉，投诉人 2025-06-01 直接起诉。修前默认
（不看日期、特别规定优先）判可以直接起诉；现默认（属未履行法定职责时）只能先复议；旧读法
`.specialLaw58` 仍任选，`.npcsc105` 交人工核。 -/
theorem relief58_2025_example :
    relief58Default 20250601 true true = some [.reconsideration] ∧
    relief58Default 20250601 true true .specialLaw58 = some [.reconsideration, .litigation] ∧
    relief58Default 20250601 true true .npcsc105 = none ∧
    relief58Default 20230601 true true = some [.reconsideration, .litigation] := by decide

theorem relief58Now_needs_overdue (n : Bool) : relief58Now false n = [] := rfl

/-! ### 复议机关与法院层级 -/

@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive ReconOrgan where
  /-- 行政复议法第24条第1款(一)：本级人民政府。 -/
  | sameLevelGov
  /-- 第25条(一)：国务院部门管辖对本部门行为的复议。 -/
  | ministry
  /-- 2023年修订前可选的“上一级主管部门”；现行法只对第27条垂直领导机关保留。 -/
  | upperDepartment
  deriving DecidableEq, Repr

/-- 财政部门作出投诉处理决定后的复议机关。财政部门不属第27条所列垂直领导机关。决定日在
2024-01-01 前的（旧法可选上一级主管部门）不在此计算：`none`。`decidedYmd` 为 YYYYMMDD。 -/
@[legal_model] def reconOrgan (decider : GovLevel) (decidedYmd : Nat) : Option ReconOrgan :=
  if decidedYmd < 20240101 then none
  else some (if decider = .central then .ministry else .sameLevelGov)

theorem reconOrgan_never_upper (g : GovLevel) (d : Nat) : reconOrgan g d ≠ some .upperDepartment := by
  unfold reconOrgan; split
  · simp
  · split <;> simp

@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive ReconOutcome where
  | none | upheld | changed
  deriving DecidableEq, Repr

@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive CourtLevel where
  | basic | intermediate
  deriving DecidableEq, Repr

/-- 第一审法院层级（行政诉讼法第14、15条，第26条第2款，解释第134条第3款）。未经复议或复议维持：
以作出原行为的财政部门定级——财政部（国务院部门）中级，地方财政部门基层；复议改变：复议机关
（县级以上地方人民政府或财政部）是被告，中级。`major`：本辖区重大、复杂（第15条(三)，判断）。 -/
@[legal_model] def courtLevel58 (decider : GovLevel) (o : ReconOutcome) (major : Bool) : CourtLevel :=
  if major then .intermediate
  else match o with
    | .changed => .intermediate
    | _ => if decider = .central then .intermediate else .basic

theorem court_by_original (g : GovLevel) (o : ReconOutcome) (h : o ≠ .changed) :
    courtLevel58 g o false = if g = .central then .intermediate else .basic := by
  cases o <;> simp_all [courtLevel58]

/-- 反向检验：县级财政部门的决定，复议维持后仍在基层法院（不因政府作共同被告上调）。 -/
theorem upheld_stays_basic :
    courtLevel58 .county .upheld false = .basic ∧ courtLevel58 .county .changed false = .intermediate := by
  decide

/-! ### MOF94-033(三)：决定书告知的期限与复议机关 -/

@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Item33 where
  | reconPeriod | organ | suitPeriod
  deriving DecidableEq, Repr

/-- 决定书写明的告知内容。`none` = 未告知。 -/
@[legal_model] structure Notice33 where
  reconDays : Option Nat
  organ : Option ReconOrgan
  suitMonths : Option Nat
  deriving DecidableEq, Repr

/-- 告知有误或缺失的项目：复议期限须为60日，起诉期限须为6个月，复议机关须与 `reconOrgan` 一致。
决定日在2024-01-01前：`none`（不按旧法判断）。 -/
@[legal_model] def notice33Errors (decider : GovLevel) (decidedYmd : Nat) (n : Notice33) : Option (List Item33) :=
  (reconOrgan decider decidedYmd).map fun o =>
    (if n.reconDays = some reconDays then [] else [.reconPeriod]) ++
    (if n.organ = some o then [] else [.organ]) ++
    (if n.suitMonths = some suitMonths then [] else [.suitPeriod])

theorem notice33_clean_iff (g : GovLevel) (d : Nat) (n : Notice33) (o : ReconOrgan)
    (h : reconOrgan g d = some o) :
    notice33Errors g d n = some [] ↔
      n.reconDays = some 60 ∧ n.organ = some o ∧ n.suitMonths = some 6 := by
  simp only [notice33Errors, h, Option.map_some, Option.some.injEq, reconDays, suitMonths]
  constructor
  · intro e
    by_cases a : n.reconDays = some 60 <;> by_cases b : n.organ = some o <;>
      by_cases c : n.suitMonths = some 6 <;> simp_all
  · rintro ⟨a, b, c⟩; simp [a, b, c]

/-- 反向检验：地方财政部门2024年后的决定书仍写“向上一级财政部门申请复议、15日内起诉”，被查出两项错。 -/
theorem notice33_old_wording :
    notice33Errors .city 20240315 ⟨some 60, some .upperDepartment, some 0⟩ =
      some [.organ, .suitPeriod] ∧
    notice33Errors .central 20240315 ⟨some 60, some .ministry, some 6⟩ = some [] ∧
    notice33Errors .city 20231231 ⟨none, none, none⟩ = none := by decide

/-! ## 3. GPL-071(五)：三十日签约期末逢法定休假日顺延 -/

/-- GPL-046 的30日由民法典第201、203条计算（第204条：政府采购法未另行规定）：自通知书发出次日
起算，最后一日是法定休假日的，以休假日结束的次日为最后一日。 -/
@[legal_model] def signLastDay71 (noticeDay : Nat) (hol : List Bool) : Option Nat := dayPeriodEnd noticeDay 30 hol

/-- `some true`：期满仍未签合同，可进入 GPL-071(五) 审查；名义第30日之后而休假日标记不足：`none`。 -/
@[legal_model] def unsigned71Rolled (noticeDay today : Nat) (signed : Option Nat) (hol : List Bool) : Option Bool :=
  if signed.isSome then some false
  else if today ≤ noticeDay + 30 then some false
  else (signLastDay71 noticeDay hol).map (fun l => decide (l < today))

/-- 第30日不是休假日时，与现有 `unsigned71` 一致。 -/
theorem unsigned71Rolled_agrees (n t : Nat) (s : Option Nat) (r : List Bool) :
    unsigned71Rolled n t s (false :: r) = some (unsigned71 n t s) := by
  unfold unsigned71Rolled unsigned71
  cases s with
  | some x => simp
  | none =>
    by_cases a : t ≤ n + 30
    · simp [a]
    · simp [a, signLastDay71, dayPeriodEnd, Tender.roll]

/-- 顺延后从不比旧判定更严：新判定为违约时旧判定也为违约。 -/
theorem unsigned71Rolled_implies_old (n t : Nat) (s : Option Nat) (h : List Bool)
    (e : unsigned71Rolled n t s h = some true) : unsigned71 n t s = true := by
  unfold unsigned71Rolled at e
  unfold unsigned71
  cases s with
  | some x => simp at e
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at e
    split at e
    · simp at e
    · cases hl : signLastDay71 n h with
      | none => simp [hl] at e
      | some l =>
        simp [hl] at e
        have := (dayPeriod_bounds n 30 l h hl).1
        simp; omega

/-- 反向检验（已有定义有误）：第30日是休假日、次日上班。旧 `unsigned71` 在第31日即判未签约，
顺延后第31日仍在签约期内，第32日才算期满未签。 -/
theorem unsigned71_holiday_fix (n : Nat) :
    unsigned71 n (n + 31) none = true ∧
    unsigned71Rolled n (n + 31) none [true, false] = some false ∧
    unsigned71Rolled n (n + 32) none [true, false] = some true := by
  simp [unsigned71, unsigned71Rolled, signLastDay71, dayPeriodEnd, Tender.roll]

theorem unsigned71Rolled_needs_calendar (n : Nat) : unsigned71Rolled n (n + 31) none [] = none := by
  simp [unsigned71Rolled, signLastDay71, dayPeriodEnd, Tender.roll]

/-! ## 4. GPL-067：政府采购工程招标的监督分工（招标投标法实施条例第4条，实施条例第7条） -/

/-- 实施条例第7条：政府采购工程及与工程建设有关的货物、服务采用招标方式的，适用招标投标法及其
实施条例（`tenderWorks`）；其他情形适用政府采购法（`other`）。 -/
@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Route67 where
  | tenderWorks | other
  deriving DecidableEq, Repr

@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Matter67 where
  /-- 指导和协调招标投标工作。 -/
  | coordination
  /-- 对招标投标活动实施监督、查处违法行为。 -/
  | conduct
  /-- 政府采购政策执行情况。 -/
  | policy
  /-- 对相关人员实施监察。 -/
  | persons
  deriving DecidableEq, Repr

@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Body67 where
  | development | sector | finance | supervision
  deriving DecidableEq, Repr

/-- 招标投标法实施条例第4条（2019修订）：发展改革部门指导协调；有关行业部门按职责分工监督招标投标
活动并查处违法；财政部门监督政府采购政策执行；监察机关监察监察对象。其他情形：政府采购法第13条，
财政部门是监督管理部门（采购活动与政策），无“指导协调”角色（`none`）。 -/
@[legal_model] def supervisor67 : Route67 → Matter67 → Option Body67
  | _, .persons => some .supervision
  | .tenderWorks, .coordination => some .development
  | .tenderWorks, .conduct => some .sector
  | .tenderWorks, .policy => some .finance
  | .other, .coordination => none
  | .other, .conduct => some .finance
  | .other, .policy => some .finance

/-- 招标的政府采购工程里，财政部门只管政策执行，不监督招标投标活动本身。 -/
theorem finance_tender_policy_only (m : Matter67) :
    supervisor67 .tenderWorks m = some .finance ↔ m = .policy := by
  cases m <;> simp [supervisor67]

/-- 行业部门只出现在招标的工程里。 -/
theorem sector_only_tender (r : Route67) (m : Matter67) (h : supervisor67 r m = some .sector) :
    r = .tenderWorks ∧ m = .conduct := by
  cases r <;> cases m <;> simp_all [supervisor67]

/-- 反向检验：把招标工程的投标违法交给财政部门查处是错的；非招标方式则正是财政部门。 -/
theorem conduct_by_route :
    supervisor67 .tenderWorks .conduct ≠ some .finance ∧ supervisor67 .other .conduct = some .finance := by
  decide

/-! ## 5. GPL-068：审计对象与审计范围（审计法第2、18、22、27条） -/

/-- 被审计主体的所有制属性（外部认定）。 -/
@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Owner68 where
  /-- 国务院各部门、地方各级人民政府及其各部门。 -/
  | stateOrgan
  /-- 国有事业组织。 -/
  | stateInstitution
  /-- 国有企业、国有资本控股或主导的企业（第22条）。 -/
  | stateEnterprise
  /-- 其他（民营供应商、社会代理机构、非国有团体等）。 -/
  | other
  deriving DecidableEq, Repr

@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive AuditScope where
  /-- 审计法第2条第3款：全部财政收支或财务收支。 -/
  | wholeFinances
  /-- 只因政府采购法第68条（审计法第27条“其他法律规定应当由审计机关审计的事项”）就其政府采购活动
  接受审计。 -/
  | procurementOnly
  deriving DecidableEq, Repr

/-- 审计范围。政府采购监督管理部门是政府部门，恒为全部财政收支；未列名的其他主体 `none`
（是否属“政府采购当事人”是判断，见 `auditee68`）。 -/
@[legal_model] def auditScope68 : Auditee68 → Owner68 → Option AuditScope
  | .otherBody, _ => none
  | .oversightDept, _ => some .wholeFinances
  | _, .other => some .procurementOnly
  | _, _ => some .wholeFinances

/-- 民营供应商或社会代理机构只就政府采购活动接受审计，不因第68条接受全部财务审计。 -/
theorem private_procurement_only (a : Auditee68) (h : a ≠ .otherBody) (h2 : a ≠ .oversightDept) :
    auditScope68 a .other = some .procurementOnly := by
  cases a <;> simp_all [auditScope68]

theorem state_whole (a : Auditee68) (o : Owner68) (h : a ≠ .otherBody) (ho : o ≠ .other) :
    auditScope68 a o = some .wholeFinances := by
  cases a <;> cases o <;> simp_all [auditScope68]

/-- 反向检验：同为供应商，国有企业与民营企业的审计范围不同。 -/
theorem vendor_scope_split :
    auditScope68 .vendor .stateEnterprise = some .wholeFinances ∧
    auditScope68 .vendor .other = some .procurementOnly := by decide

/-! ## 6. GPL-069：监察对象（原行政监察法 → 监察法） -/

/-- 适用的监察法律：2018-03-20 前为《行政监察法》，当日起为《监察法》（公布即施行，行政监察法同时
废止）。`ymd` 为 YYYYMMDD。 -/
@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive SupLaw where
  | admin1997 | law2018
  deriving DecidableEq, Repr

@[legal_model] def supLawAt (ymd : Nat) : SupLaw := if ymd < 20180320 then .admin1997 else .law2018

/-- 与政府采购有关的主体或人员。 -/
@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Holder69 where
  /-- 国家行政机关（作为机关）。 -/
  | adminOrgan
  /-- 其他国家机关（人大、法院、检察院等，作为机关）。 -/
  | otherStateOrgan
  /-- 行政机关的公务员。 -/
  | adminServant
  /-- 其他国家机关的公务员及参照公务员法管理的人员。 -/
  | otherServant
  /-- 国家行政机关任命的其他人员。 -/
  | appointedByAdmin
  /-- 公办教育、科研、文化、医疗卫生、体育等单位中从事管理的人员（监察法第15条(四)）。 -/
  | publicInstManager
  /-- 国有企业管理人员（第15条(三)）。 -/
  | soeManager
  /-- 法律法规授权或受委托管理公共事务的组织中从事公务的人员（第15条(二)）。 -/
  | mandatedStaff
  /-- 其他人员。 -/
  | otherPerson
  deriving DecidableEq, Repr

/-- GPL-069 列名的对象：国家机关、国家公务员、国家行政机关任命的其他人员。 -/
@[legal_model] def gpl69Named : Holder69 → Bool
  | .adminOrgan | .otherStateOrgan | .adminServant | .otherServant | .appointedByAdmin => true
  | _ => false

/-- 原行政监察法：国家行政机关、其公务员和国家行政机关任命的其他人员。 -/
@[legal_model] def object1997 : Holder69 → Bool
  | .adminOrgan | .adminServant | .appointedByAdmin => true
  | _ => false

/-- 监察法第3、15条：只监察公职人员，不以机关为对象。行政机关任命的其他人员、其他人员是否“从事
公务/依法履行公职”（第15条(二)(六)）是判断：`none`。 -/
@[legal_model] def object2018 : Holder69 → Option Bool
  | .adminOrgan | .otherStateOrgan => some false
  | .adminServant | .otherServant | .publicInstManager | .soeManager => some true
  | .mandatedStaff => some true
  | .appointedByAdmin | .otherPerson => none

@[legal_model] def supervisedAt (ymd : Nat) (h : Holder69) : Option Bool :=
  match supLawAt ymd with
  | .admin1997 => some (object1997 h)
  | .law2018 => object2018 h

theorem supLaw_boundary : supLawAt 20180319 = .admin1997 ∧ supLawAt 20180320 = .law2018 := by decide

/-- 空档：GPL-069 仍把“国家机关”列为监察对象，2018-03-20 起监察法只监察人员。 -/
theorem organ_gap_2018 (ymd : Nat) (h : 20180320 ≤ ymd) :
    gpl69Named .adminOrgan = true ∧ supervisedAt ymd .adminOrgan = some false ∧
    monitored69 .stateOrgan true = true := by
  have : ¬ ymd < 20180320 := by omega
  simp [gpl69Named, supervisedAt, supLawAt, this, object2018, monitored69]

/-- 空档：原行政监察法只及于行政机关，GPL-069 列名的其他国家机关及其公务员在 2018 年前没有对应
的行政监察对象。 -/
theorem other_organs_gap_1997 (ymd : Nat) (h : ymd < 20180320) :
    gpl69Named .otherServant = true ∧ supervisedAt ymd .otherServant = some false ∧
    gpl69Named .otherStateOrgan = true ∧ supervisedAt ymd .otherStateOrgan = some false := by
  simp [gpl69Named, supervisedAt, supLawAt, h, object1997]

/-- 监察法覆盖面宽于 GPL-069：公办事业单位、国有企业的管理人员不在 GPL-069 列名范围内，但属监察对象。 -/
theorem law2018_wider (ymd : Nat) (h : 20180320 ≤ ymd) :
    gpl69Named .publicInstManager = false ∧ supervisedAt ymd .publicInstManager = some true ∧
    gpl69Named .soeManager = false ∧ supervisedAt ymd .soeManager = some true := by
  have : ¬ ymd < 20180320 := by omega
  simp [gpl69Named, supervisedAt, supLawAt, this, object2018]

/-- 公务员在两部法律下都可监察的部分：行政机关公务员恒为对象。 -/
theorem admin_servant_always (ymd : Nat) : supervisedAt ymd .adminServant = some true := by
  unfold supervisedAt supLawAt; split <;> simp_all [object1997, object2018]

/-- 监察对象以哪部法为准。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive Reading69 where
  /-- 按行为日施行的监察法律（2018-03-20 起为监察法）：`supervisedAt`。 -/
  | supervisionLaw
  /-- 按政府采购法第69条列名（国家机关、国家公务员、国家行政机关任命的其他人员）：`gpl69Named`。 -/
  | gpl69Text
  deriving DecidableEq, Repr

-- 建议口径（律师清单第115条，待律师确认）：监察对象按监察法（2018-03-20起只监察公职人员，含国企、公办事业单位管理人员，不以机关为对象）；另一读法：`r := .gpl69Text`
@[legal_model] def supervised69 (ymd : Nat) (h : Holder69) (r : Reading69 := .supervisionLaw) : Option Bool :=
  match r with
  | .supervisionLaw => supervisedAt ymd h
  | .gpl69Text => some (gpl69Named h)

/-! ### MOF94-038、MOF87-082 援引的《行政监察法》 -/

/-- 第94号令 2018-03-01 施行时援引的《行政监察法》仍有效，19 日后即被监察法废止；第87号令
（2017-10-01 施行）同。此后援引应读作监察法（或政务处分法），这里只确定日期。 -/
theorem cited_supervision_law :
    supLawAt 20171001 = .admin1997 ∧ supLawAt 20180301 = .admin1997 ∧
    ∀ d, 20180320 ≤ d → supLawAt d = .law2018 := by
  refine ⟨by decide, by decide, fun d h => ?_⟩
  have : ¬ d < 20180320 := by omega
  simp [supLawAt, this]

/-! ## 7. 财库〔2024〕27号通知正文：未废止、未调整财库〔2018〕2号 -/

/-- 通知正文只“印发《政府采购代理机构监督检查暂行办法》”，附件第37条只规定施行日，均无废止或
修改2号文的表述；2025-01-01 起两文并行。 -/
theorem ck2_survives_ck27 (ymd : Nat) (h : 20250101 ≤ ymd) :
    agencyInstrumentsAt ymd = [.caiku2018_2, .caiku2024_27] := by
  have : 20180301 ≤ ymd := by omega
  simp [agencyInstrumentsAt, agencyRulesFrom, inspectionRulesFrom, h, this]

end RuleGauge.Extern.Contest

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Extern.Contest

@[legal_model] def ruleGPL058 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 58, "条文"⟩,
      "投诉人对政府采购监督管理部门的投诉处理决定不服或者政府采购监督管理部门逾期未作处理的，可以依法申请行政复议或者向人民法院提起行政诉讼。"⟩
    methods := [.literal, .systematic]
    conclusion := "不服或逾期未处理→依法申请行政复议或提起行政诉讼；逾期未处理：2024-01-01起申请且属未履行法定职责的先复议（法第58条“依法”接行政复议法第23条第1款(三)），此前任选；日期不全不下结论"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 71, "条文"⟩,
      "采购人、采购代理机构有下列情形之一的，责令限期改正，给予警告，可以并处罚款，对直接负责的主管人员和其他直接责任人员，由其行政主管部门或者有关机关给予处分，并予通报：（一）应当采用公开招标方式而擅自采用其他方式采购的；（二）擅自提高采购标准的；（三）以不合理的条件对供应商实行差别待遇或者歧视待遇的；（四）在招标采购过程中与投标人进行协商谈判的；（五）中标、成交通知书发出后不与中标、成交供应商签订采购合同的；（六）拒绝有关部门依法实施监督检查的。"⟩, .relatedProvision, "六项情形→限期改正、警告(无情节门槛)、可并处10万元以下罚款(实施条例第66条)、两类责任人员处分、通报"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 33, "条文"⟩,
      "财政部门作出处理决定，应当制作投诉处理决定书，并加盖公章。投诉处理决定书应当包括下列内容：（一）投诉人和被投诉人的姓名或者名称、通讯地址等；（二）处理决定查明的事实和相关依据，具体处理决定和法律依据；（三）告知相关当事人申请行政复议的权利、行政复议机关和行政复议申请期限，以及提起行政诉讼的权利和起诉期限；（四）作出处理决定的日期。"⟩, .companionNorm, "公章当事人事实结论和救济告知"⟩] }
  (
    @RuleGauge.Extern.Contest.leap,
    @RuleGauge.Extern.Contest.monthLen,
    @RuleGauge.Extern.Contest.Ymd.valid,
    @RuleGauge.Extern.Contest.Ymd.serial,
    @RuleGauge.Extern.Contest.ofSerial,
    @RuleGauge.Extern.Contest.Ymd.addMonths,
    @RuleGauge.Extern.Contest.ymd,
    @RuleGauge.Extern.Contest.dayPeriodEnd,
    @RuleGauge.Extern.Contest.monthPeriodEnd,
    @RuleGauge.Extern.Contest.reconDays,
    @RuleGauge.Extern.Contest.suitMonths,
    @RuleGauge.Extern.Contest.afterReconDays,
    @RuleGauge.Extern.Contest.reconLastDay,
    @RuleGauge.Extern.Contest.suitLastDay,
    @RuleGauge.Extern.Contest.afterReconLastDay,
    @RuleGauge.Extern.Contest.reconLastDayUninformed,
    @RuleGauge.Extern.Contest.suitLastDayUninformed,
    @RuleGauge.Extern.Contest.withinOuterLimit,
    @RuleGauge.Extern.Contest.overdueReconLast,
    @RuleGauge.Extern.Contest.overdueSuitLast,
    @RuleGauge.Extern.Contest.relief58Now,
    @RuleGauge.Extern.Contest.ymdGiven,
    @RuleGauge.Extern.Contest.recon2023From,
    @RuleGauge.Extern.Contest.relief58Default,
    @RuleGauge.Extern.Contest.reconOrgan,
    @RuleGauge.Extern.Contest.courtLevel58)

@[legal_model] def ruleMOF94034 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 34, "条文"⟩,
      "财政部门应当将投诉处理决定书送达投诉人和与投诉事项有关的当事人，并及时将投诉处理结果在省级以上财政部门指定的政府采购信息发布媒体上公告。投诉处理决定书的送达，参照《中华人民共和国民事诉讼法》关于送达的规定执行。"⟩
    methods := [.literal, .systematic]
    conclusion := "处理决定送达和结果公告"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。" }
  (
    @RuleGauge.Extern.Contest.servedOn,
    @RuleGauge.Extern.Contest.knownDay)

@[legal_model] def ruleMOF94033 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 33, "条文"⟩,
      "财政部门作出处理决定，应当制作投诉处理决定书，并加盖公章。投诉处理决定书应当包括下列内容：（一）投诉人和被投诉人的姓名或者名称、通讯地址等；（二）处理决定查明的事实和相关依据，具体处理决定和法律依据；（三）告知相关当事人申请行政复议的权利、行政复议机关和行政复议申请期限，以及提起行政诉讼的权利和起诉期限；（四）作出处理决定的日期。"⟩
    methods := [.literal, .systematic]
    conclusion := "公章当事人事实结论和救济告知"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。" }
  @RuleGauge.Extern.Contest.notice33Errors

@[legal_model] def ruleGPL071 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 71, "条文"⟩,
      "采购人、采购代理机构有下列情形之一的，责令限期改正，给予警告，可以并处罚款，对直接负责的主管人员和其他直接责任人员，由其行政主管部门或者有关机关给予处分，并予通报：（一）应当采用公开招标方式而擅自采用其他方式采购的；（二）擅自提高采购标准的；（三）以不合理的条件对供应商实行差别待遇或者歧视待遇的；（四）在招标采购过程中与投标人进行协商谈判的；（五）中标、成交通知书发出后不与中标、成交供应商签订采购合同的；（六）拒绝有关部门依法实施监督检查的。"⟩
    methods := [.literal, .systematic]
    conclusion := "六项情形→限期改正、警告(无情节门槛)、可并处10万元以下罚款(实施条例第66条)、两类责任人员处分、通报"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。" }
  (
    @RuleGauge.Extern.Contest.signLastDay71,
    @RuleGauge.Extern.Contest.unsigned71Rolled)

@[legal_model] def ruleGPL067 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 67, "条文"⟩,
      "依照法律、行政法规的规定对政府采购负有行政监督职责的政府有关部门，应当按照其职责分工，加强对政府采购活动的监督。"⟩
    methods := [.literal, .systematic]
    conclusion := "有职责的行政监督与财政职权分开；发现违法通报财政(条例第65条)；国办发〔2000〕34号三按行业和项目类别分配违法活动的监督执法（2000年部门名称）及一、二、五的指导协调、核准招标方式、暂停项目或资金、重大项目稽察"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。" }
  @RuleGauge.Extern.Contest.supervisor67

@[legal_model] def ruleGPL068 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 68, "条文"⟩,
      "审计机关应当对政府采购进行审计监督。政府采购监督管理部门、政府采购各当事人有关政府采购活动，应当接受审计机关的审计监督。"⟩
    methods := [.literal, .systematic]
    conclusion := "审计对象(监管部门与各当事人)；发现违法通报财政"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。" }
  @RuleGauge.Extern.Contest.auditScope68

@[legal_model] def ruleGPL069 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 69, "条文"⟩,
      "监察机关应当加强对参与政府采购活动的国家机关、国家公务员和国家行政机关任命的其他人员实施监察。"⟩
    methods := [.literal, .systematic]
    conclusion := "监察对象(国家机关、公务员、行政机关任命人员)；发现违法通报财政"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 82, "条文"⟩,
      "财政部门应当依法履行政府采购监督管理职责。财政部门及其工作人员在履行监督管理职责中存在懒政怠政、滥用职权、玩忽职守、徇私舞弊等违法违纪行为的，依照政府采购法、《中华人民共和国公务员法》、《中华人民共和国行政监察法》、政府采购法实施条例等国家有关规定追究相应责任；涉嫌犯罪的，移送司法机关处理。"⟩, .companionNorm, "财政失职(含懒政怠政)追责与涉嫌犯罪移送；对照条例第77条"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 38, "条文"⟩,
      "财政部门及其工作人员在履行投诉处理职责中违反本办法规定及存在其他滥用职权、玩忽职守、徇私舞弊等违法违纪行为的，依照《中华人民共和国政府采购法》《中华人民共和国公务员法》《中华人民共和国行政监察法》《中华人民共和国政府采购法实施条例》等国家有关规定追究相应责任；涉嫌犯罪的，依法移送司法机关处理。"⟩, .companionNorm, "涉嫌犯罪另行移送"⟩] }
  (
    @RuleGauge.Extern.Contest.supLawAt,
    @RuleGauge.Extern.Contest.gpl69Named,
    @RuleGauge.Extern.Contest.object1997,
    @RuleGauge.Extern.Contest.object2018,
    @RuleGauge.Extern.Contest.supervisedAt,
    @RuleGauge.Extern.Contest.supervised69)

end RuleGauge.Sources.Extern.Contest

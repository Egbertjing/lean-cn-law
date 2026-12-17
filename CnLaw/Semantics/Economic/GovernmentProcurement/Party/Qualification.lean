-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Eligibility
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Experts
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender.Submission

/-! 《中华人民共和国政府采购法实施条例》第十九条与《中华人民共和国政府采购法》第二十二条。
供应商一般资格、证明材料、重大违法记录回看窗口与资格预审
（GPL 22 第1款、GPL 23，GPR 17、19、21；衔接 MOF87 44）。
罚款门槛复用 `Route.largeFine`/`Route.Penalty.major`，六项条件复用 `Route.Supplier.basic`。
本文件日期一律 yyyymmdd 自然数（合法日期的字典序即时间序）；预审工作日用
`Contest.Calendar` 日下标。"违法经营""直接控股"等事实为外部输入。 -/
namespace RuleGauge.Party

open RuleGauge.Route (Penalty Supplier Evidence)

/-- 财库〔2022〕3号（https://m.mof.gov.cn/czxw/202201/t20220113_3782267.htm，
2026-12-13 取得原文）：GPR 19 第1款"较大数额罚款"认定为200万元以上，领域标准更高的
从其规定；自 2022-02-08 施行。施行前的门槛本库不代填。 -/
@[legal_model] def fineOpinionFrom (ymd : Nat) : Bool := decide (20220208 ≤ ymd)

@[legal_model] def penaltyIsFine : Penalty → Bool
  | .fine _ _ => true
  | _ => false

/-- GPR 19 第1款：一条处罚记录。`decided` 为处罚决定日；`business` = 因违法经营
（外部认定，非经营活动中的违法不计）。 -/
@[legal_model] structure Record where
  decided : Nat
  business : Bool
  penalty : Penalty
  deriving Repr

/-- GPL 22 第1款第5项、GPR 17(4)、19"参加政府采购活动前三年内"：
[anchor 三年前同日, anchor)。yyyymmdd 减 30000 即三年前同日。起算日为2月29日时
三年前没有对应日，下界落在 xxxx0229（2月28日与3月1日之间），2月28日不计入，见
`leap_anchor_window`（若类推民法典第202条取月末日，2月28日应计入；本库未采）。
起算点 `anchor` 由调用方选定，见 `anchor_shift_in`/`anchor_shift_out`。 -/
@[legal_model] def inWindow (anchor day : Nat) : Bool := decide (anchor - 30000 ≤ day ∧ day < anchor)

theorem window_iff (a d : Nat) : inWindow a d = true ↔ a - 30000 ≤ d ∧ d < a := by
  simp [inWindow]

/-- 起算日 2024-02-29：2021-02-28 不在窗口内，2021-03-01 在。 -/
theorem leap_anchor_window :
    inWindow 20240229 20210228 = false ∧ inWindow 20240229 20210301 = true := by decide

@[legal_model] def Record.counts (anchor : Nat) (r : Record) : Bool :=
  inWindow anchor r.decided && r.business && r.penalty.major

/-- GPL 22 第1款第5项：窗口内无重大违法记录。 -/
@[legal_model] def cleanRecord (anchor : Nat) (rs : List Record) : Bool := !rs.any (Record.counts anchor)

/-- 财库〔2022〕3号施行前没有全国统一数额。按作出处罚的部门所适用的"较大数额"标准
认定（例如该领域行政处罚听证的较大数额标准；财政部指导性案例32号即按建设行政处罚
口径认定 10 万元为较大数额）。该标准是外部输入，放在 `Penalty.fine` 的 `sector` 位；
`sector = 0` 表示未提供，结论不定（none）。 -/
@[legal_model] def preOpinionMajor : Penalty → Option Bool
  | .fine yuan sector => if sector = 0 then none else some (decide (sector ≤ yuan))
  | p => some p.major

/-- 三值结论：施行日前，窗口内违法经营罚款按处罚领域的较大数额标准判断，
有一笔达到即不合格；未达到的都已知、且没有未提供标准的，才判无重大违法记录；
否则不定（none）。刑事处罚、停产停业、吊销等非罚款重大记录在任何时候都直接给出 some false。 -/
@[legal_model] def recordStatus (anchor : Nat) (rs : List Record) : Option Bool :=
  if rs.any (fun r => inWindow anchor r.decided && r.business && !penaltyIsFine r.penalty &&
      r.penalty.major) then some false
  else if !fineOpinionFrom anchor then
    let fs := rs.filter (fun r => inWindow anchor r.decided && r.business && penaltyIsFine r.penalty)
    if fs.any (fun r => preOpinionMajor r.penalty == some true) then some false
    else if fs.any (fun r => (preOpinionMajor r.penalty).isNone) then none
    else some true
  else some (cleanRecord anchor rs)

/-- 施行日前，达到处罚领域较大数额标准的一笔违法经营罚款即使远低于 200 万元也使供应商
不合格。 -/
theorem pre_opinion_sector_fine (a d yuan sector : Nat) (era : fineOpinionFrom a = false)
    (w : inWindow a d = true) (pos : 0 < sector) (reach : sector ≤ yuan) :
    recordStatus a [⟨d, true, .fine yuan sector⟩] = some false := by
  have : sector ≠ 0 := by omega
  simp [recordStatus, era, w, penaltyIsFine, preOpinionMajor, this, reach]

theorem opinion_era (a : Nat) (rs : List Record) (h : fineOpinionFrom a = true) :
    recordStatus a rs = some (cleanRecord a rs) := by
  unfold recordStatus
  split
  · rename_i hard
    obtain ⟨r, m, hr⟩ := List.any_eq_true.mp hard
    have c : rs.any (Record.counts a) = true :=
      List.any_eq_true.mpr ⟨r, m, by simp_all [Record.counts]⟩
    simp [cleanRecord, c]
  · simp [h]

/-- 起算点后移（如从投标截止日移到开标后资格审查日，MOF87 44）时，参加之后、
审查之前作出的处罚从"不计"变为"计入"。 -/
theorem anchor_shift_in (a b d : Nat) (near : b ≤ a + 30000) (h1 : a ≤ d) (h2 : d < b) :
    inWindow a d = false ∧ inWindow b d = true := by
  simp [inWindow]
  omega

/-- 同一后移又使接近三年边界的老处罚从"计入"变为"不计"。两方向都可能翻转结论。 -/
theorem anchor_shift_out (a b d : Nat) (near : b ≤ a + 30000) (h1 : a - 30000 ≤ d)
    (h2 : d < b - 30000) : inWindow a d = true ∧ inWindow b d = false := by
  simp [inWindow]
  omega

/-- 算例：投标截止 2026-05-20、资格审查 2026-06-10，一条 2023-06-01 的刑事处罚记录
在前一起算点下使供应商不合格，在后一起算点下不影响。 -/
theorem anchor_matters :
    cleanRecord 20260520 [⟨20230601, true, .criminal⟩] = false ∧
      cleanRecord 20260610 [⟨20230601, true, .criminal⟩] = true := by decide

/-- 200万元整的经营罚款计入，199万元不计（无更高领域标准时）。 -/
theorem fine_boundary :
    cleanRecord 20260601 [⟨20250101, true, .fine 2000000 0⟩] = false ∧
      cleanRecord 20260601 [⟨20250101, true, .fine 1990000 0⟩] = true := by decide

/-- 施行日前起算的罚款记录：结论为待定。 -/
theorem pre_opinion_fine_open :
    recordStatus 20220101 [⟨20210601, true, .fine 3000000 0⟩] = none := by decide

/-- GPR 19 第2款：禁止参加政府采购活动的期限至 `stop`（不含）为止。 -/
@[legal_model] def barredAt (anchor : Nat) (stop : Option Nat) : Bool := stop.any (anchor < ·)

/-- 禁入期在投标截止与资格审查之间届满：两种起算点结论相反。 -/
theorem ban_flips (a b s : Nat) (h1 : a < s) (h2 : s ≤ b) :
    barredAt a (some s) = true ∧ barredAt b (some s) = false := by
  simp [barredAt]
  omega

/-- GPL 22 第1款第(1)–(4)(6)项与 GPR 19 第2款禁入状态：不依赖罚款口径的部分。
`s.barredUntil` 须用 yyyymmdd；`s.independentPenalties3y` 被带日期的 `rs` 取代。 -/
@[legal_model] def baseQualified (s : Supplier) (anchor : Nat) : Bool :=
  ({s with independentPenalties3y := [], barredUntil := none}).basic anchor &&
    !barredAt anchor s.barredUntil

/-- GPL 22 第1款六项 + GPR 19 两款，在选定起算点 `anchor` 计算。第(5)项按 `recordStatus`
随起算点切换罚款口径：2022-02-08 起按财库〔2022〕3号（200万元或更高的领域标准），
此前按处罚领域的较大数额标准，未提供则不定（none）。其余条件不具备即 `some false`。 -/
@[legal_model] def qualifiedAt (s : Supplier) (anchor : Nat) (rs : List Record) : Option Bool :=
  if baseQualified s anchor then recordStatus anchor rs else some false

/-- 律师清单第12条："参加政府采购活动前三年内"的起算点两种读法。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive AnchorReading where
  /-- 提交投标（响应）文件或资格预审申请文件的截止日：GPR 17(4) 的书面声明随投标提交。 -/
  | submission
  /-- 资格审查日（如 MOF87 44 开标后审查）。 -/
  | review
  deriving DecidableEq, Repr

/-- 按选定读法取起算点。 -/
@[legal_model] def participationAnchor (submission review : Nat) (reading : AnchorReading := .submission) : Nat :=
  match reading with
  | .submission => submission
  | .review => review

/-- `qualifiedFor` 的读法：`agreeOrPending` = 两个起算点结论一致才给结论，不一致交人工核（none）；
`pick r` = 固定用一种起算点。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive AnchorChoice where
  | agreeOrPending
  | pick (r : AnchorReading)
  deriving DecidableEq, Repr

-- 口径（律师清单第12条，复核 r7 第3节后改，待律师确认）：截止日与资格审查日两个起算点结论一致时照判；不一致时（处罚落在截止日后、审查前，或老处罚在两日之间满三年）交人工核。理由：GPL-022(五)"参加政府采购活动前"、GPR-017(四) 书面声明随投标提交，指向截止日；GPR-021 第3句"资格预审合格的供应商在评审阶段资格发生变化的，应当通知"与 GPR-072 第2款（未通知的中标、成交无效）说明评审阶段资格仍须具备，指向审查日；两边都有条文，不替原文选。另一读法：`reading := .pick .submission` / `.pick .review`
/-- `qualifiedAt` 按两个起算点计算（日期均为 yyyymmdd）。
（修正：旧默认固定取截止日，截止日后、审查前受的刑事处罚一律不计；没有讨论 GPR-021、072。） -/
@[legal_model] def qualifiedFor (s : Supplier) (submission review : Nat) (rs : List Record)
    (reading : AnchorChoice := .agreeOrPending) : Option Bool :=
  match reading with
  | .pick r => qualifiedAt s (participationAnchor submission review r) rs
  | .agreeOrPending =>
    let a := qualifiedAt s submission rs
    if a == qualifiedAt s review rs then a else none

/-- 默认读法给出的结论，两种起算点都给出同一结论（全称量化）。 -/
theorem qualifiedFor_sound (s : Supplier) (sub rev : Nat) (rs : List Record) (b : Bool)
    (h : qualifiedFor s sub rev rs = some b) :
    qualifiedAt s sub rs = some b ∧ qualifiedAt s rev rs = some b := by
  simp only [qualifiedFor] at h
  split at h
  · rename_i e
    have e' := eq_of_beq e
    exact ⟨h, e' ▸ h⟩
  · simp at h

/-- 起算点相同（截止日即审查日）时默认读法就是 `qualifiedAt`。 -/
theorem qualifiedFor_same_day (s : Supplier) (d : Nat) (rs : List Record) :
    qualifiedFor s d d rs = qualifiedAt s d rs := by
  simp [qualifiedFor]

theorem qualified_iff (s : Supplier) (a : Nat) (rs : List Record) :
    qualifiedAt s a rs = some true ↔
      s.civil = true ∧ s.credit = true ∧ s.accounting = true ∧ s.equipment = true ∧
      s.skills = true ∧ s.tax = true ∧ s.insurance = true ∧ s.otherLegal = true ∧
      barredAt a s.barredUntil = false ∧ recordStatus a rs = some true := by
  unfold qualifiedAt
  split
  · rename_i h
    simp [baseQualified, Supplier.basic, and_assoc] at h ⊢
    simp [h]
  · rename_i h
    simp [baseQualified, Supplier.basic, and_assoc] at h ⊢
    grind

/-- 财库〔2022〕3号施行后起算：结论总是确定的，第(5)项即 `cleanRecord`（200万元口径）。
这只是把 `qualifiedAt` 的定义按施行日换个写法，与"前三年"从哪天起算（律师清单第12条）无关；
起算点的分歧见 `anchor_shift_in`、`anchor_shift_out`、`qualifiedFor`。 -/
theorem qualified_opinion_era (s : Supplier) (a : Nat) (rs : List Record)
    (h : fineOpinionFrom a = true) :
    qualifiedAt s a rs = some (baseQualified s a && cleanRecord a rs) := by
  unfold qualifiedAt
  cases hb : baseQualified s a <;> simp [opinion_era a rs h]

/-- 施行日前起算时，达到处罚领域较大数额标准的一笔违法经营罚款使供应商不合格，
不论其余条件如何（修复前 `qualifiedAt` 只用 200 万元口径，会判合格）。 -/
theorem qualified_pre_opinion_sector (s : Supplier) (a d yuan sector : Nat)
    (era : fineOpinionFrom a = false) (w : inWindow a d = true) (pos : 0 < sector)
    (reach : sector ≤ yuan) : qualifiedAt s a [⟨d, true, .fine yuan sector⟩] = some false := by
  unfold qualifiedAt
  split
  · exact pre_opinion_sector_fine a d yuan sector era w pos reach
  · rfl

/-- 反向检验（复核报告反例）：起算日 2021-06-01，2020 年一笔 50 万元经营罚款、领域标准
10 万元。按 200 万元口径 `cleanRecord` 判无重大违法记录；接上日期口径后判不合格。
领域标准未提供时不定。 -/
theorem pre_opinion_counterexample :
    cleanRecord 20210601 [⟨20200101, true, .fine 500000 100000⟩] = true ∧
      qualifiedAt ⟨1, 1, [], false, true, true, true, true, true, true, true, true, none, []⟩
        20210601 [⟨20200101, true, .fine 500000 100000⟩] = some false ∧
      qualifiedAt ⟨1, 1, [], false, true, true, true, true, true, true, true, true, none, []⟩
        20210601 [⟨20200101, true, .fine 500000 0⟩] = none := by decide

/-- GPR 19 第2款的本库读法："期限届满的，可以参加"只解除禁入本身，不是赦免：
同一违法若另有窗口内的重大处罚（如施行后起算的200万元以上罚款），禁入期满后仍不合格。
另一读法见 `expiryForgives`。 -/
theorem ban_expiry_not_amnesty (s : Supplier) (a stop : Nat) (rs : List Record)
    (era : fineOpinionFrom a = true) (expired : stop ≤ a) (r : Record) (m : r ∈ rs)
    (h : r.counts a = true) :
    barredAt a (some stop) = false ∧ qualifiedAt s a rs = some false := by
  have c : rs.any (Record.counts a) = true := List.any_eq_true.mpr ⟨r, m, h⟩
  refine ⟨by simp [barredAt]; omega, ?_⟩
  rw [qualified_opinion_era s a rs era]
  simp [cleanRecord, c]

/-- GPR 19 第2款另一读法（存疑，两种都列出）："期限届满的，可以参加政府采购活动"
不附条件，与禁入出自同一违法行为的处罚记录（`sameConduct`，外部认定）随期满一并不计。
禁入未届满或无禁入时记录不变。 -/
@[legal_model] def expiryForgives (anchor : Nat) (stop : Option Nat) (sameConduct : Record → Bool)
    (rs : List Record) : List Record :=
  if stop.any (· ≤ anchor) then rs.filter (fun r => !sameConduct r) else rs

/-- 第十九条第二款的禁入期满与重大违法记录回看。禁入至 2025-01-01、2024 年同一违法另处 300 万元罚款，
2026-06-01 起算时，本库读法判不合格，期满即可参加的读法判合格。 -/
theorem expiry_readings_diverge :
    let s : Supplier := ⟨1, 1, [], false, true, true, true, true, true, true, true, true,
      some 20250101, []⟩
    let rs : List Record := [⟨20240601, true, .fine 3000000 0⟩]
    qualifiedAt s 20260601 rs = some false ∧
      qualifiedAt s 20260601 (expiryForgives 20260601 s.barredUntil (fun _ => true) rs) =
        some true := by decide

/-- 未届满时另一读法不改变任何记录。 -/
theorem forgives_only_after_expiry (a stop : Nat) (f : Record → Bool) (rs : List Record)
    (h : a < stop) : expiryForgives a (some stop) f rs = rs := by
  simp [expiryForgives]
  omega

/-- GPR 17(1)：主体身份证明的种类。 -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive IdDoc where
  | licence | personalId
  deriving DecidableEq, Repr

@[legal_model] def idDocFor : Tender.Person → Option IdDoc
  | .legalEntity | .otherOrganization => some .licence
  | .natural => some .personalId
  | .outside => none

/-- GPR 17 + GPL 22–23：证明材料（`Route.Evidence.present`）只是形式要件；
第(4)项只要求书面声明，实质条件仍按 `qualifiedAt`（含按起算日切换的罚款口径）另行核实。
材料或特定条件不齐即 `some false`；齐备时结论随 `qualifiedAt`，可能不定。 -/
@[legal_model] def admittedAt (s : Supplier) (anchor : Nat) (rs : List Record) (e : Evidence)
    (special meetsSpecial : Bool) : Option Bool :=
  if e.present special && (!special || meetsSpecial) then qualifiedAt s anchor rs else some false

/-- 声明不替代实质条件：窗口内有重大违法记录（按起算日口径）时，材料再齐也不准入。 -/
theorem declaration_not_proof (s : Supplier) (a : Nat) (rs : List Record) (e : Evidence)
    (sp ms : Bool) (h : recordStatus a rs = some false) :
    admittedAt s a rs e sp ms = some false := by
  unfold admittedAt qualifiedAt
  split
  · split
    · exact h
    · rfl
  · rfl

theorem special_needs_both (s : Supplier) (a : Nat) (rs : List Record) (e : Evidence)
    (ms : Bool) (h : admittedAt s a rs e true ms = some true) :
    e.specialProofOrExplanation = true ∧ ms = true := by
  unfold admittedAt at h
  split at h
  · rename_i c
    simp [Evidence.present] at c
    exact ⟨c.1.2, c.2⟩
  · simp at h

/-- 反向检验：施行日前起算、领域标准 10 万元、一笔 50 万元经营罚款，材料齐备也判不准入
（修复前判准入）；领域标准未提供时不定。 -/
theorem admitted_pre_opinion :
    let s : Supplier := ⟨1, 1, [], false, true, true, true, true, true, true, true, true, none, []⟩
    let e : Evidence := ⟨true, true, true, true, true, true, true, false⟩
    admittedAt s 20210601 [⟨20200101, true, .fine 500000 100000⟩] e false false = some false ∧
      admittedAt s 20210601 [⟨20200101, true, .fine 500000 0⟩] e false false = none := by
  decide

/-- GPL 23：资格审查只依据法定条件与文件载明的特定要求；`used` 为实际适用的
审查项编号，`announced` 为文件载明的编号。 -/
@[legal_model] def basisOK (announced used : List Nat) : Bool := used.all (announced.contains ·)

theorem basis_iff (a u : List Nat) : basisOK a u = true ↔ ∀ x ∈ u, x ∈ a := by
  simp [basisOK]

/-- GPR 21 第1、4款：资格预审公告。`published`/`deadline` 为日历下标。 -/
@[legal_model] structure PrequalNotice where
  designatedMedia : Bool
  buyerAndProject : Bool
  demand : Bool
  requirements : Bool
  timeAndPlace : Bool
  published : Nat
  deadline : Nat
  deriving Repr

/-- GPR 21 第4款末句：提交申请文件的时间自公告发布之日起不少于5个工作日
（发布当日不计，`Contest.elapsedWork`）；日历不够长时不判定为合格。 -/
@[legal_model] def PrequalNotice.ok (cal : Contest.Calendar) (n : PrequalNotice) : Bool :=
  n.designatedMedia && n.buyerAndProject && n.demand && n.requirements && n.timeAndPlace &&
    (Contest.elapsedWork cal n.published n.deadline).any (5 ≤ ·)

theorem prequal_five (cal : Contest.Calendar) (n : PrequalNotice) (h : n.ok cal = true) :
    ∃ k, Contest.elapsedWork cal n.published n.deadline = some k ∧ 5 ≤ k := by
  simp only [PrequalNotice.ok, Bool.and_eq_true] at h
  cases e : Contest.elapsedWork cal n.published n.deadline with
  | none => simp [e] at h
  | some k => exact ⟨k, rfl, by simpa [e] using h.2⟩

/-- 评审阶段是否审查资格。 -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive ReviewMode where
  | atOpening | skipped
  deriving DecidableEq, Repr

/-- GPR 21 第2款：已资格预审的，评审阶段可以不再审查。 -/
@[legal_model] def gpr21Permits (prequalified : Bool) : ReviewMode → Bool
  | .atOpening => true
  | .skipped => prequalified

/-- MOF87 44 字面：公开招标开标结束后"应当"审查投标人资格，未设预审例外
（MOF87 18 却明文允许公开招标进行资格预审）。 -/
@[legal_model] def mof87Requires (publicTender : Bool) : ReviewMode → Bool
  | .atOpening => true
  | .skipped => !publicTender

/-- 衔接张力：公开招标已预审时，条例允许跳过、87号令字面仍要求审查。 -/
theorem prequal_review_tension :
    gpr21Permits true .skipped = true ∧ mof87Requires true .skipped = false := by decide

/-- 资格实际被认定的时点：跳过评审阶段审查时冻结在预审日。 -/
@[legal_model] def verdictDate (prequal : Option Nat) (review : Nat) : ReviewMode → Nat
  | .skipped => prequal.getD review
  | .atOpening => review

/-- 预审合格后、评审前资格丧失的，跳过审查时只能靠供应商自行通知（GPR 21 第3款）
才会被发现；结论停留在预审日。 -/
theorem skipped_freezes (q : Nat → Bool) (p r : Nat) (h1 : q p = true) (h2 : q r = false) :
    q (verdictDate (some p) r .skipped) = true ∧ q (verdictDate (some p) r .atOpening) = false :=
  ⟨h1, h2⟩

end RuleGauge.Party

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Party.Qualification

@[legal_model] def ruleGPL022 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 22, "条文"⟩,
      "供应商参加政府采购活动应当具备下列条件：（一）具有独立承担民事责任的能力；（二）具有良好的商业信誉和健全的财务会计制度；（三）具有履行合同所必需的设备和专业技术能力；（四）有依法缴纳税收和社会保障资金的良好记录；（五）参加政府采购活动前三年内，在经营活动中没有重大违法记录；（六）法律、行政法规规定的其他条件。采购人可以根据采购项目的特殊要求，规定供应商的特定条件，但不得以不合理的条件对供应商实行差别待遇或者歧视待遇。"⟩
    methods := [.literal, .systematic]
    conclusion := "六项一般条件及特定条件不得差别或歧视待遇"
    scopeNote := "仅剩判断：民事责任能力、商业信誉、财务会计制度是否健全、设备与专业技术能力、纳税和社保记录是否良好（事实认定）、特定条件是否出于项目特殊要求及是否“不合理”；“参加前三年”起算点原文未定：GPL-022(五)/GPR-017(四)指向投标截止日，GPR-021第3句与GPR-072第2款（评审阶段资格变化须通知、未通知中标无效）指向评审阶段；qualifiedFor 默认两个起算点结论一致才判、不一致交人工核（律师清单第12条，reading := .pick .submission / .pick .review 固定一种）；财库〔2022〕3号施行日前按处罚领域较大数额标准（外部输入），未提供则结论不定"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 19, "条文"⟩,
      "政府采购法第二十二条第一款第五项所称重大违法记录，是指供应商因违法经营受到刑事处罚或者责令停产停业、吊销许可证或者执照、较大数额罚款等行政处罚。供应商在参加政府采购活动前3年内因违法经营被禁止在一定期限内参加政府采购活动，期限届满的，可以参加政府采购活动。"⟩, .companionNorm, "重大违法记录类型、较大数额罚款200万元门槛、三年窗口与禁入期满"⟩] }
  (
    @RuleGauge.Party.fineOpinionFrom,
    @RuleGauge.Party.inWindow,
    @RuleGauge.Party.cleanRecord,
    @RuleGauge.Party.recordStatus,
    @RuleGauge.Party.baseQualified,
    @RuleGauge.Party.qualifiedAt,
    @RuleGauge.Party.qualifiedFor)

@[legal_model] def ruleGPR019 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 19, "条文"⟩,
      "政府采购法第二十二条第一款第五项所称重大违法记录，是指供应商因违法经营受到刑事处罚或者责令停产停业、吊销许可证或者执照、较大数额罚款等行政处罚。供应商在参加政府采购活动前3年内因违法经营被禁止在一定期限内参加政府采购活动，期限届满的，可以参加政府采购活动。"⟩
    methods := [.literal, .systematic]
    conclusion := "重大违法记录类型、较大数额罚款200万元门槛、三年窗口与禁入期满"
    scopeNote := "仅剩判断：是否“因违法经营”受罚（事实认定）、“等行政处罚”下列举外处罚是否属重大违法记录；“参加前”起算点、第2款“期限届满的可以参加”两读、起算日为2月29日时的下界属解释（均已以定理列出，qualifiedAt取只解除禁入读法）；施行日前按处罚领域较大数额标准（外部输入），未提供则不定"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 22, "条文"⟩,
      "供应商参加政府采购活动应当具备下列条件：（一）具有独立承担民事责任的能力；（二）具有良好的商业信誉和健全的财务会计制度；（三）具有履行合同所必需的设备和专业技术能力；（四）有依法缴纳税收和社会保障资金的良好记录；（五）参加政府采购活动前三年内，在经营活动中没有重大违法记录；（六）法律、行政法规规定的其他条件。采购人可以根据采购项目的特殊要求，规定供应商的特定条件，但不得以不合理的条件对供应商实行差别待遇或者歧视待遇。"⟩, .companionNorm, "六项一般条件及特定条件不得差别或歧视待遇"⟩] }
  (
    @RuleGauge.Party.penaltyIsFine,
    @RuleGauge.Party.Record.counts,
    @RuleGauge.Party.preOpinionMajor,
    @RuleGauge.Party.barredAt,
    @RuleGauge.Party.participationAnchor,
    @RuleGauge.Party.expiryForgives)

@[legal_model] def ruleGPR017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 17, "条文"⟩,
      "参加政府采购活动的供应商应当具备政府采购法第二十二条第一款规定的条件，提供下列材料：（一）法人或者其他组织的营业执照等证明文件，自然人的身份证明；（二）财务状况报告，依法缴纳税收和社会保障资金的相关材料；（三）具备履行合同所必需的设备和专业技术能力的证明材料；（四）参加政府采购活动前3年内在经营活动中没有重大违法记录的书面声明；（五）具备法律、行政法规规定的其他条件的证明材料。采购项目有特殊要求的，供应商还应当提供其符合特殊要求的证明材料或者情况说明。"⟩
    methods := [.literal, .systematic]
    conclusion := "五类证明材料与特殊要求证明，声明不替代实质条件，实质条件按起算日切换罚款口径"
    scopeNote := "仅剩判断：材料是否真实（事实认定）、特殊要求的证明材料或情况说明是否充分；联合体成员是否各自提交材料条文未明示（解释）" }
  @RuleGauge.Party.idDocFor

@[legal_model] def ruleGPL023 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 23, "条文"⟩,
      "采购人可以要求参加政府采购的供应商提供有关资质证明文件和业绩情况，并根据本法规定的供应商条件和采购项目对供应商的特定要求，对供应商的资格进行审查。"⟩
    methods := [.literal, .systematic]
    conclusion := "审查依据限法定条件与文件载明的特定要求"
    scopeNote := "仅剩判断：资质证明文件与业绩情况是否真实（事实认定）"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 17, "条文"⟩,
      "参加政府采购活动的供应商应当具备政府采购法第二十二条第一款规定的条件，提供下列材料：（一）法人或者其他组织的营业执照等证明文件，自然人的身份证明；（二）财务状况报告，依法缴纳税收和社会保障资金的相关材料；（三）具备履行合同所必需的设备和专业技术能力的证明材料；（四）参加政府采购活动前3年内在经营活动中没有重大违法记录的书面声明；（五）具备法律、行政法规规定的其他条件的证明材料。采购项目有特殊要求的，供应商还应当提供其符合特殊要求的证明材料或者情况说明。"⟩, .companionNorm, "五类证明材料与特殊要求证明，声明不替代实质条件，实质条件按起算日切换罚款口径"⟩] }
  (
    @RuleGauge.Party.admittedAt,
    @RuleGauge.Party.basisOK)

@[legal_model] def ruleGPR021 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 21, "条文"⟩,
      "采购人或者采购代理机构对供应商进行资格预审的，资格预审公告应当在省级以上人民政府财政部门指定的媒体上发布。已进行资格预审的，评审阶段可以不再对供应商资格进行审查。资格预审合格的供应商在评审阶段资格发生变化的，应当通知采购人和采购代理机构。资格预审公告应当包括采购人和采购项目名称、采购需求、对供应商的资格要求以及供应商提交资格预审申请文件的时间和地点。提交资格预审申请文件的时间自公告发布之日起不得少于5个工作日。"⟩
    methods := [.literal, .systematic]
    conclusion := "预审公告媒体内容与5个工作日、预审后可免审及资格变化通知（采购人自行预审没有代理机构时通知采购人即可）"
    scopeNote := "与MOF87-044开标后应当审查的字面冲突待解释；媒体是否为指定媒体外验" }
  (
    @RuleGauge.Party.PrequalNotice.ok,
    @RuleGauge.Party.gpr21Permits,
    @RuleGauge.Party.mof87Requires,
    @RuleGauge.Party.verdictDate)

end RuleGauge.Sources.Party.Qualification

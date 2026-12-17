-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.ContestSpecial
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.ContestCore
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Choice

/-! 财库〔2016〕198号《政府采购评审专家管理办法》第二层深挖：把 `Contest/Experts` 和
`Formal/ContestSpecial` 里仍作为布尔输入、但原文给出了可计算内容的部分算出来。

原文：财政部、中国政府采购网未取到原文页，用深圳市政府转载
http://www.sz.gov.cn/cn/xxgk/zfxxgj/zcfg/content/post_8965302.html （2026-12-13 重新取得核对）。
2026-10-27 修订征求意见稿未定稿，不参与计算。

约定：
* 日期是 YYYYMMDD 编码的自然数；加 30000 即"同月同日后三年"。
* 周年（满 N 周岁、满 N 年、前三年内）恰落在对应日当天时，原文未定当天算不算"满"；默认按民法典
  第201、202条（对应日当天未满、仍在"三年内"），`onDay := .pending` 返回 `none`（律师核对清单第103条）。
* 工作日按外部核定的 `Calendar`（下标为日序号，true 为工作日）。
* "合理""及时""有损公信力"、事实真伪等一律是外部输入或 `none`。 -/
namespace RuleGauge.Deepen.Experts

open RuleGauge.Contest
open RuleGauge.Formal.ContestSpecial

/-! ## 三值逻辑 -/

/-- 三值"且"：任一确定为假即假。 -/
@[legal_model] def kand : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- 三值"或"：任一确定为真即真。 -/
@[legal_model] def kor : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

@[simp] theorem kand_some (a b : Bool) : kand (some a) (some b) = some (a && b) := by
  cases a <;> cases b <;> rfl

@[simp] theorem kor_some (a b : Bool) : kor (some a) (some b) = some (a || b) := by
  cases a <;> cases b <;> rfl

@[simp] theorem kand_false_right (x : Option Bool) : kand x (some false) = some false := by
  rcases x with _ | _ | _ <;> rfl

@[simp] theorem kand_false_left (x : Option Bool) : kand (some false) x = some false := by
  rcases x with _ | _ | _ <;> rfl

@[simp] theorem kor_true_right (x : Option Bool) : kor x (some true) = some true := by
  rcases x with _ | _ | _ <;> rfl

/-! ## 第3、4、12条：管用分离与专家库层级 -/

/-- 198号涉及的主体。`centre` 为集中采购机构（法第16条：属采购代理机构），
`budgetSupervisor` 为采购人的主管预算单位。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Actor where
  | mof | provincialFinance | lowerFinance | buyer | socialAgency | centre
  | budgetSupervisor | expert
  deriving Repr, DecidableEq

/-- 管理方：各级财政部门。 -/
@[legal_model] def Actor.manages : Actor → Bool
  | .mof | .provincialFinance | .lowerFinance => true
  | _ => false

/-- 198号逐条点名的职责。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive ExpertTask where
  /-- 第4条第一款：专业分类标准、库建设标准。 -/
  | standards
  /-- 第4条第一款：国家评审专家库。 -/
  | nationalPool
  /-- 第4条第二款：本地区评审专家库及动态管理。 -/
  | localPool
  /-- 第4条第三款：监督管理。 -/
  | supervise
  /-- 第5、9条：选聘。 -/
  | appoint
  /-- 第11条：解聘。 -/
  | dismiss
  /-- 第12条：随机抽取。 -/
  | draw
  /-- 第13条：自行选定（仅采购人）。 -/
  | selfSelect
  /-- 第17条：经同意自行选定补足。 -/
  | fillBySelection
  /-- 第13、17条：同意自行选定。 -/
  | consentSelection
  /-- 第20条：公告专家名单。 -/
  | announceNames
  /-- 第21条：记录专家履职。 -/
  | recordExpert
  /-- 第22条：记录采购人、代理机构履职。 -/
  | recordBuyer
  deriving Repr, DecidableEq

/-- 198号第4、5、9、11、12、13、17、20、21、22条的法定义务主体。 -/
@[legal_model] def assigned : ExpertTask → Actor → Bool
  | .standards, a | .nationalPool, a => decide (a = .mof)
  | .localPool, a => decide (a = .provincialFinance)
  | .supervise, a => a.manages
  | .appoint, a | .dismiss, a => decide (a = .mof ∨ a = .provincialFinance)
  | .draw, a | .fillBySelection, a | .announceNames, a | .recordExpert, a =>
      decide (a = .buyer ∨ a = .socialAgency ∨ a = .centre)
  | .selfSelect, a => decide (a = .buyer)
  | .consentSelection, a => decide (a = .budgetSupervisor)
  | .recordBuyer, a => decide (a = .expert)

/-- 第3条"管用分离"由第5、9、11条与第12、13、17条的主体分配实现：
选聘、解聘的主体从不承担抽取、选定。 -/
theorem manage_use_separated (a : Actor) (t : ExpertTask)
    (use : t = .draw ∨ t = .selfSelect ∨ t = .fillBySelection)
    (h : assigned t a = true) : assigned .appoint a = false ∧ assigned .dismiss a = false := by
  rcases use with rfl | rfl | rfl <;> cases a <;> simp_all [assigned]

/-- 财政部门（任何层级）都不是第12条抽取专家的主体。反向检验：省级财政部门自行抽取不合第12条。 -/
theorem finance_never_draws (a : Actor) (m : a.manages = true) : assigned .draw a = false := by
  cases a <;> simp_all [Actor.manages, assigned]

/-- 第13条写"采购人可以自行选定"，第17条补足时写"采购人或者采购代理机构"。**这只是本项目
`assigned` 表的计算结果，不证明两条冲突**：代理机构受采购人委托（政府采购法第19条）以采购人名义
办理第13条选定，是否可行取决于委托范围，原文两条并不矛盾。 -/
theorem art13_vs_art17_actor :
    assigned .selfSelect .socialAgency = false ∧ assigned .fillBySelection .socialAgency = true ∧
    assigned .selfSelect .centre = false ∧ assigned .fillBySelection .centre = true := by decide

/-- 第4条两类库。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive PoolKind where
  | national | provincial
  deriving Repr, DecidableEq

/-- 第4条：国家库由财政部建、地方库由省级财政部门建。 -/
@[legal_model] def poolBuilderOk : PoolKind → GovLevel → Bool
  | .national, l => decide (l = .central)
  | .provincial, l => decide (l = .provincial)

/-- 第12条第一款：从省级以上财政部门设立的库中、由采购人或代理机构、随机抽取。 -/
@[legal_model] def poolDrawOk (drawer : Actor) (builder : GovLevel) (random : Bool) : Bool :=
  assigned .draw drawer && provincialOrAbove builder && random

/-- 第4条合法建的库都满足第12条的层级要求。 -/
theorem lawful_pool_drawable (k : PoolKind) (l : GovLevel) (h : poolBuilderOk k l = true) :
    provincialOrAbove l = true := by
  cases k <;> cases l <;> simp_all [poolBuilderOk, provincialOrAbove, GovLevel.rank]

/-- 反向检验：从市、县财政部门自建的库里抽取，随机也不合第12条。 -/
theorem lower_pool_not_drawable (d : Actor) (l : GovLevel) (r : Bool) (low : 2 ≤ l.rank) :
    poolDrawOk d l r = false := by
  have : ¬ l.rank ≤ 1 := by omega
  simp [poolDrawOk, provincialOrAbove, this]

/-- 第12条第二款前提：库内相关专家少于需要人数时，一定"不能保证随机抽取需要"；
人数够时是否仍不能保证（如恰好等于需要人数）交外部判断 `judgedShort`。 -/
@[legal_model] def shortage (available needed : Nat) (judgedShort : Bool) : Bool :=
  decide (available < needed) || judgedShort

theorem fewer_than_needed_short (a n : Nat) (j : Bool) (h : a < n) : shortage a n j = true := by
  simp [shortage, h]

/-- 第12条第二款：库内不足 → 推荐人员须先经省级以上财政部门审核选聘入库（第2条定义），
入库在先、随机抽取在后。时间点为同一轴上的外部核定时刻。 -/
@[legal_model] def recommendedDrawOk (available needed : Nat) (judgedShort : Bool) (appt : ExpertAppointment)
    (enrolledAt drawnAt : Nat) (random : Bool) : Bool :=
  shortage available needed judgedShort && isReviewExpert appt &&
    decide (enrolledAt < drawnAt) && random

/-- 反向检验：先抽后入库不合第12条第二款。 -/
theorem draw_before_enrolment_fails (a n : Nat) (j : Bool) (appt : ExpertAppointment)
    (e d : Nat) (r : Bool) (h : d ≤ e) : recommendedDrawOk a n j appt e d r = false := by
  have : ¬ e < d := by omega
  simp [recommendedDrawOk, this]

/-- 反向检验：被推荐人由市级财政部门"入库"的，仍不能作为第12条第二款的抽取对象。 -/
theorem city_recommendee_fails (a n : Nat) (j : Bool) (appt : ExpertAppointment)
    (e d : Nat) (r : Bool) (h : appt.appointer = .city) :
    recommendedDrawOk a n j appt e d r = false := by
  simp [recommendedDrawOk, city_appointment_not_expert appt (Or.inl h)]

/-- 与已有勾选表衔接：本定义为真时，已有 `properDraw (.recommended …)` 也为真。 -/
theorem recommended_matches_properDraw (a n : Nat) (j : Bool) (appt : ExpertAppointment)
    (e d : Nat) (r : Bool) (h : recommendedDrawOk a n j appt e d r = true) :
    properDraw (.recommended (shortage a n j) (isReviewExpert appt) r) = true := by
  simp [recommendedDrawOk] at h
  simp [properDraw, h]

/-! ## 第6、9、11、29条：年龄、年限、三年窗口 -/

@[legal_model] def ymdMD (ymd : Nat) : Nat := ymd % 10000
@[legal_model] def ymdY (ymd : Nat) : Nat := ymd / 10000

/-- 从 `start` 到 `on` 的整年数可能取值（下界、上界）。只有对应日当天（及 2 月 29 日
起算遇平年 2 月 28 日）两者不同。 -/
@[legal_model] def yearsBounds (start on : Nat) : Nat × Nat :=
  let d := ymdY on - ymdY start
  if ymdMD start = 229 ∧ ymdMD on = 228 then (d - 1, d)
  else if ymdMD on < ymdMD start then (d - 1, d - 1)
  else if ymdMD on = ymdMD start then (d - 1, d)
  else (d, d)

/-- 对应日当天的读法（律师核对清单第103条）。`civil202` = 按民法典第201、202条，起算日不计入、
期间到对应日（无对应日取月末）届满，对应日当天仍在期间内（未"满"、仍在"三年内"）；
`pending` = 原来的 `none`（待核）。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Anniv where
  | civil202 | pending
  deriving DecidableEq, Repr

/-- 是否已满 `k` 年（周岁）。对应日当天两种算法结论不同，按 `onDay` 取值。 -/
-- 建议口径（律师清单第103条，待律师确认）：对应日当天还没"满"，次日起才满（民法典第201条起算日不计入、第202条到对应日届满）；另一读法：`onDay := .pending`（返回 none）
@[legal_model] def reached (start on k : Nat) (onDay : Anniv := .civil202) : Option Bool :=
  if on < start then none
  else if k ≤ (yearsBounds start on).1 then some true
  else if (yearsBounds start on).2 < k then some false
  else match onDay with
    | .civil202 => some false
    | .pending => none

theorem reached_lower (s o k j : Nat) (h : reached s o k = some true) (le : j ≤ k) :
    reached s o j = some true := by
  unfold reached at *
  by_cases h1 : o < s
  · rw [ite_eq_left h1] at h; simp at h
  · by_cases h2 : k ≤ (yearsBounds s o).1
    · rw [ite_eq_right h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1, ite_eq_right h2] at h; split at h <;> simp at h

/-- 第6条（五）"不满70周岁"、第6条（二）"满8年"的边界：生日前一天未满、
生日当天按建议口径未满（`.pending` 下待核）、生日次日已满。 -/
theorem seventy_boundary :
    reached 19560315 20260314 70 = some false ∧ reached 19560315 20260315 70 = some false ∧
    reached 19560315 20260315 70 .pending = none ∧
    reached 19560315 20260316 70 = some true ∧ reached 20180901 20260901 8 = some false ∧
    reached 20180901 20260901 8 .pending = none ∧
    reached 20180901 20260831 8 = some false := by decide

/-- 第6条（六）"申请成为评审专家前三年内，无第29条不良行为记录"。`records` 为
不良行为记录的记入日期。恰满三年那天的记录是否在"三年内"原文未定，按 `onDay` 取值。 -/
-- 建议口径（律师清单第103条，待律师确认）：恰满三年那天的记录仍在"三年内"（民法典第201、202条：从申请日往前数，期间到三年前对应日届满，对应日在期间内）；另一读法：`onDay := .pending`（返回 none）
@[legal_model] def cleanWindow (records : List Nat) (applied : Nat) (onDay : Anniv := .civil202) : Option Bool :=
  if records.any (fun r => decide (r ≤ applied ∧ applied < r + 30000)) then some false
  else if records.any (fun r => decide (applied = r + 30000)) then
    (match onDay with
      | .civil202 => some false
      | .pending => none)
  else some true

/-- 第29条（五）衔接第6条（六）：因提供虚假申请材料被记录后，三年内再申请必不合格。 -/
theorem false_application_bars_three_years (rs : List Nat) (r applied : Nat) (mem : r ∈ rs)
    (after : r ≤ applied) (within : applied < r + 30000) : cleanWindow rs applied = some false := by
  have : rs.any (fun r => decide (r ≤ applied ∧ applied < r + 30000)) = true := by
    rw [List.any_eq_true]; exact ⟨r, mem, by simp [after, within]⟩
  rw [cleanWindow, ite_eq_left this]

/-- 第6条按日期算出年龄、年限、三年窗口后的资格判定（与已有 `appointable` 同构）。 -/
@[legal_model] def appointableWith (a : ExpertApplication) (under70 eightYears clean : Bool) : Bool :=
  a.integrity && a.knowsRules && a.citizenUndertaking && clean &&
  ((a.senior || (a.intermediate && eightYears)) ||
    (a.scarceField && a.acceptedQualificationException)) &&
  ((under70 && a.healthyAndAble) || (a.scarceField && a.acceptedAgeHealthException))

theorem appointableWith_matches (a : ExpertApplication) :
    appointableWith a (decide (a.age < 70)) (decide (8 ≤ a.years)) a.cleanPriorThreeYears =
      appointable a := rfl

/-- 第6条日期输入：出生日、从事相关领域工作起始日、判定日、不良行为记录日期。 -/
@[legal_model] structure ExpertDates where
  birth : Nat
  fieldStart : Nat
  on : Nat
  records : List Nat
  deriving Repr

/-- 第6条（二）：高级职称，或中级（含同等水平）且满8年，或稀缺专业经核准放宽。 -/
@[legal_model] def profOn (a : ExpertApplication) (d : ExpertDates) : Option Bool :=
  kor (some a.senior) (kor (kand (some a.intermediate) (reached d.fieldStart d.on 8))
    (some (a.scarceField && a.acceptedQualificationException)))

/-- 第6条（五）：不满70周岁且身体健康，或稀缺专业经核准放宽。 -/
@[legal_model] def ageOn (a : ExpertApplication) (d : ExpertDates) : Option Bool :=
  kor (kand ((reached d.birth d.on 70).map (!·)) (some a.healthyAndAble))
    (some (a.scarceField && a.acceptedAgeHealthException))

/-- 第6、9条：申请日 `d.on` 时的资格；第（六）项按 `cleanWindow` 计算。 -/
@[legal_model] def appointableOn (a : ExpertApplication) (d : ExpertDates) : Option Bool :=
  kand (some (a.integrity && a.knowsRules && a.citizenUndertaking))
    (kand (cleanWindow d.records d.on) (kand (profOn a d) (ageOn a d)))

/-- 三个日期项都能确定时，结论与按布尔输入的判定一致。 -/
theorem appointableOn_known (a : ExpertApplication) (d : ExpertDates) (b70 b8 c : Bool)
    (h70 : reached d.birth d.on 70 = some b70) (h8 : reached d.fieldStart d.on 8 = some b8)
    (hc : cleanWindow d.records d.on = some c) :
    appointableOn a d = some (appointableWith a (!b70) b8 c) := by
  simp only [appointableOn, profOn, ageOn, h70, h8, hc, Option.map_some, kand_some, kor_some,
    appointableWith]
  congr 1
  cases a.integrity <;> cases a.knowsRules <;> cases a.citizenUndertaking <;> cases c <;>
    simp [Bool.or_assoc]

/-- 反向检验：非稀缺专业、申请日已满70周岁，其他条件再好也不合格（第6条第二款
只许稀缺专业放宽）。 -/
theorem aged_out_ordinary (a : ExpertApplication) (d : ExpertDates) (ord : a.scarceField = false)
    (old : reached d.birth d.on 70 = some true) : appointableOn a d = some false := by
  simp [appointableOn, ageOn, old, ord]

/-- 第11条（一）用的"现时仍符合第6条"：第（六）项是申请时点条件，取申请时结论 `cleanAtApply`。 -/
@[legal_model] def meetsArt6Now (a : ExpertApplication) (d : ExpertDates) (cleanAtApply : Bool) : Option Bool :=
  kand (some (a.integrity && a.knowsRules && a.citizenUndertaking))
    (kand (some cleanAtApply) (kand (profOn a d) (ageOn a d)))

/-- 第11条四种解聘情形。`records` 为第29条不良行为记录（无时间限制）。 -/
@[legal_model] def dismissalGround (meetsArt6 : Option Bool) (requested : Bool) (records : List Nat)
    (criminal : Bool) : Option Bool :=
  kor (meetsArt6.map (!·)) (some (requested || !records.isEmpty || criminal))

/-- 第11条：有解聘情形时"应当"由省级以上财政部门解聘。没有第11条情形而解聘的，
第11条未写是否穷尽，返回 `none`。 -/
@[legal_model] def dismissalCheck (ground : Option Bool) (dismissed : Bool) (office : GovLevel) : Option Bool :=
  match ground with
  | some true => some (dismissed && provincialOrAbove office)
  | some false => if dismissed then none else some true
  | none => none

/-- 第6条（五）衔接第11条（一）：非稀缺专业的专家年满70周岁即出现解聘情形。 -/
theorem seventy_dismissal (a : ExpertApplication) (d : ExpertDates) (c q cr : Bool)
    (rs : List Nat) (ord : a.scarceField = false) (old : reached d.birth d.on 70 = some true) :
    dismissalGround (meetsArt6Now a d c) q rs cr = some true := by
  have : meetsArt6Now a d c = some false := by simp [meetsArt6Now, ageOn, old, ord]
  simp [dismissalGround, this]

/-- 反向检验：有解聘情形却只由市级财政部门解聘，或未解聘，都不合第11条。 -/
theorem dismissal_needs_provincial (g : Option Bool) (h : g = some true) :
    dismissalCheck g true .city = some false ∧ dismissalCheck g false .provincial = some false := by
  subst h; simp [dismissalCheck, provincialOrAbove, GovLevel.rank]

/-- 三年回看期之前的记录，第6条（六）不计。 -/
theorem old_records_clean (rs : List Nat) (applied : Nat) (old : ∀ r ∈ rs, r + 30000 < applied) :
    cleanWindow rs applied = some true := by
  have h1 : rs.any (fun r => decide (r ≤ applied ∧ applied < r + 30000)) = false := by
    rw [List.any_eq_false]; intro r hr; have := old r hr; simp; omega
  have h2 : rs.any (fun r => decide (applied = r + 30000)) = false := by
    rw [List.any_eq_false]; intro r hr; have := old r hr; simp; omega
  simp only [cleanWindow, h1, h2, Bool.false_eq_true, ite_false]

/-- **条文衔接问题（范围已收窄）**：第6条（六）只回看申请前三年，第11条（三）的"存在不良行为记录"
不设期限。三年多以前有第29条记录、**其他第6条条件全部满足**（含第（一）项"无行贿、受贿、欺诈等
不良信用记录"，即 `a.integrity = true`）的人，能合格选聘；按第11条（三）字面（`dismissalGround`）
一经选聘即出现解聘情形。
范围：只对不属第6条（一）"不良信用记录"的旧记录成立。旧记录若是受贿、提供虚假材料等同时构成
"不良信用记录"的，第6条（一）不设期限，本人根本不能选聘（`credit_record_blocks_appointment`），
不存在"选聘后立即解聘"。修前本定理只证三年窗口干净、没证能选聘（review3 r6 第2条）。 -/
theorem old_record_appoint_then_dismiss (a : ExpertApplication) (d : ExpertDates) (ne : d.records ≠ [])
    (old : ∀ r ∈ d.records, r + 30000 < d.on)
    (basic : (a.integrity && a.knowsRules && a.citizenUndertaking) = true)
    (rest : kand (profOn a d) (ageOn a d) = some true) (m : Option Bool) (q c : Bool) :
    appointableOn a d = some true ∧ dismissalGround m q d.records c = some true := by
  have hc := old_records_clean d.records d.on old
  have h3 : d.records.isEmpty = false := by
    cases h : d.records <;> simp_all
  refine ⟨?_, by simp [dismissalGround, h3]⟩
  simp only [appointableOn, basic, hc, rest, kand_some, Bool.and_self]

/-- 第6条（一）不设期限：有"行贿、受贿、欺诈等不良信用记录"（`integrity = false`）的，无论记录多旧、
三年窗口是否干净，都不能选聘（review3 r6 第2条反例：5年前受贿记录，三年窗口干净但不能选聘）。 -/
theorem credit_record_blocks_appointment (a : ExpertApplication) (d : ExpertDates)
    (h : a.integrity = false) : appointableOn a d = some false := by
  simp [appointableOn, h]

/-- 已在库的专家，有不良信用记录（不满足第6条（一））的，按第11条（一）解聘，与记录新旧无关；
默认读法 `dismissalGroundD` 也一样。 -/
theorem credit_record_dismissal (a : ExpertApplication) (d : ExpertDates) (cl : Bool)
    (h : a.integrity = false) (q cr : Bool) (rs : List Nat) :
    meetsArt6Now a d cl = some false ∧
    dismissalGround (meetsArt6Now a d cl) q rs cr = some true := by
  have : meetsArt6Now a d cl = some false := by simp [meetsArt6Now, h]
  exact ⟨this, by simp [dismissalGround, this]⟩

/-- 第11条（三）"存在不良行为记录"的读法：`clearedByArt6` 不计申请时已超出第6条（六）三年回看期的旧记录，
`anyRecord` 按字面计全部记录（即 `dismissalGround`）。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive RecordReading where
  | clearedByArt6 | anyRecord
  deriving DecidableEq, Repr

-- 建议口径（律师清单第80条，待律师确认）：申请时已满三年的旧记录不再构成第11条（三）解聘情形（第6条（六）专门规定旧记录对资格的影响，按字面一选聘就解聘会使三年回看落空；解聘是不利后果，从严解释）；另一读法：`reading := .anyRecord`
/-- 带默认口径的第11条解聘情形。`applied` 为申请日（YYYYMMDD）。 -/
@[legal_model] def dismissalGroundD (meetsArt6 : Option Bool) (requested : Bool) (records : List Nat)
    (criminal : Bool) (applied : Nat) (reading : RecordReading := .clearedByArt6) : Option Bool :=
  match reading with
  | .clearedByArt6 =>
    dismissalGround meetsArt6 requested (records.filter fun r => !decide (r + 30000 < applied))
      criminal
  | .anyRecord => dismissalGround meetsArt6 requested records criminal

/-- 默认读法下，申请日之后（含当天）记入的不良行为记录一律构成第11条（三）解聘情形。 -/
theorem dismissalGroundD_recent (m : Option Bool) (q c : Bool) (r applied : Nat)
    (h : applied ≤ r) : dismissalGroundD m q [r] c applied = some true := by
  have : ¬ r + 30000 < applied := by omega
  simp [dismissalGroundD, dismissalGround, this]

/-- 第29条（六）→ 第11条（三）：选聘后因拒不配合答复质疑投诉被记录的专家必须解聘。
用带日期的默认读法 `dismissalGroundD`；与未带日期的 `dismissExpert`（调用方只把仍计入的记录报为
`adverseRecord`）结论一致。修前只用 `dismissExpert`，对申请时已满三年的旧记录与 `dismissalGroundD`
结论相反（review3 r6 第3条）。 -/
theorem refusal_leads_to_dismissal (a : ExpertApplication) (q c : Bool) (m : Option Bool)
    (recorded applied : Nat) (after : applied ≤ recorded) :
    dismissExpert a {refusedAssistance := true} q c = true ∧
    dismissalGroundD m q [recorded] c applied = some true :=
  ⟨adverse_dismissal a _ q c (by decide), dismissalGroundD_recent m q c recorded applied after⟩

/-- review3 r6 第3条的例子：申请日 2025-01-01、记录日 2021-01-01（虚假申请材料）。默认读法不计
（`some false`），字面读法计（`some true`）。按默认读法调用 `dismissExpert` 时，这条旧记录不得报为
`adverseRecord`。 -/
theorem old_record_two_readings :
    dismissalGroundD (some true) false [20210101] false 20250101 = some false ∧
    dismissalGroundD (some true) false [20210101] false 20250101 .anyRecord = some true := by decide

/-- 第29条各项。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Art29Item where
  | notIndependent | disclosure | conflict | bribe | falseApplication | refusedAssistance
  | impairedTrust
  deriving Repr, DecidableEq

/-- 可能同时是第6条（一）"行贿、受贿、欺诈等不良信用记录"（不设期限）的两项：第29条（四）收受贿赂、
（五）提供虚假申请材料。是否真的构成"不良信用记录"由律师认定。 -/
@[legal_model] def Art29Item.creditLike : Art29Item → Bool
  | .bribe | .falseApplication => true
  | _ => false

/-- 带记录类别的第11条解聘情形。默认读法下申请时已满三年的旧记录不计入第11条（三）；
但旧记录属第29条（四）（五）的，可能构成第6条（一）不设期限的"不良信用记录"，经第11条（一）
仍应解聘，故在没有其他确定解聘情形时返回 `none`（待核），不返回"不解聘"。 -/
@[legal_model] def dismissalGroundK (meetsArt6 : Option Bool) (requested : Bool) (records : List (Nat × Art29Item))
    (criminal : Bool) (applied : Nat) (reading : RecordReading := .clearedByArt6) : Option Bool :=
  match reading with
  | .anyRecord => dismissalGround meetsArt6 requested (records.map (·.1)) criminal
  | .clearedByArt6 =>
    kor (dismissalGroundD meetsArt6 requested (records.map (·.1)) criminal applied)
      (if records.any (fun r => decide (r.1 + 30000 < applied) && r.2.creditLike) then none
       else some false)

/-- review3 r6 第2条：5年前的受贿记录，其他情况无解聘情形——默认读法不再说"不解聘"，而是待核；
5年前的未回避记录（不属不良信用类）仍按默认读法不解聘。 -/
theorem old_credit_record_pending :
    dismissalGroundK (some true) false [(20210101, .bribe)] false 20260101 = none ∧
    dismissalGroundK (some true) false [(20210101, .conflict)] false 20260101 = some false ∧
    dismissalGroundK (some false) false [(20210101, .bribe)] false 20260101 = some true := by
  decide

/-- 没有不良信用类旧记录时，`dismissalGroundK` 与 `dismissalGroundD` 结论相同。 -/
theorem dismissalGroundK_no_credit (m : Option Bool) (q c : Bool) (rs : List (Nat × Art29Item))
    (applied : Nat) (h : ∀ r ∈ rs, r.2.creditLike = false) :
    dismissalGroundK m q rs c applied =
      kor (dismissalGroundD m q (rs.map (·.1)) c applied) (some false) := by
  have : rs.any (fun r => decide (r.1 + 30000 < applied) && r.2.creditLike) = false := by
    rw [List.any_eq_false]; intro r hr; simp [h r hr]
  simp [dismissalGroundK, this]

/-! ## 第13、17、30条：自行选定 -/

/-- 第13条：采购人在第13条情形下经主管预算单位同意自行选定，且合适的本单位以外人选
可得时不得选本单位人员（"优先选择本单位以外"）。`outsideAvailable` 为外部判断。 -/
@[legal_model] def selfSelectionOk (d : Draw) (selector consentBy : Actor) (chosenInternal outsideAvailable : Bool) :
    Bool :=
  selfSelection d && assigned .selfSelect selector && assigned .consentSelection consentBy &&
    !(chosenInternal && outsideAvailable)

theorem selfSelectionOk_needs_art13 (d : Draw) (s c : Actor) (i o : Bool)
    (h : selfSelectionOk d s c i o = true) : selfSelection d = true ∧ s = .buyer := by
  simp [selfSelectionOk, assigned] at h
  exact ⟨h.1.1.1, h.1.1.2⟩

/-- 反向检验：有合适的外单位专家却选本单位人员，不合第13条第二款。 -/
theorem internal_when_outside_available (d : Draw) (s c : Actor) :
    selfSelectionOk d s c true true = false := by simp [selfSelectionOk]

/-- 第17条补足时的自行选定：现场人数不足，采购人或代理机构经采购人主管预算单位同意。
不要求第13条的"技术复杂、专业性强"。 -/
@[legal_model] def fillSelectionOk (short : Bool) (selector consentBy : Actor) : Bool :=
  short && assigned .fillBySelection selector && assigned .consentSelection consentBy

/-- 第17条"依法重新组建"的组织形式按采购方式确定。单一来源不在第17条列举之内。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Panel where
  | bidCommittee | negotiationGroup | inquiryGroup | consultationGroup
  deriving Repr, DecidableEq

@[legal_model] def rebuildPanel : RuleGauge.Route.Method → Option Panel
  | .publicTender | .invitation => some .bidCommittee
  | .negotiation => some .negotiationGroup
  | .inquiry => some .inquiryGroup
  | .consultation => some .consultationGroup
  | .sole => none

theorem rebuild_matches_method (m : RuleGauge.Route.Method) :
    rebuildPanel m = none ↔ m = .sole := by cases m <;> decide

/-- 未经抽取而由人选定的依据。 -/
@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive Selection where
  | none
  | art13 (lawful : Bool)
  | art17 (lawful : Bool)
  deriving Repr, DecidableEq

/-- 第30条对接条例第68条（五）的完整版：第13条、第17条两条合法选定路径都不是
"未依法从库中抽取"。 -/
@[legal_model] def art30BasisFull (drawnFromPool : Bool) (s : Selection) : Option Source :=
  if drawnFromPool then none
  else match s with
  | .art13 true | .art17 true => none
  | _ => some .reg68

/-- 本版选定情形在 `Formal.ContestSpecial.ExpertUseBreach` 里的对应录入。 -/
@[legal_model] def Selection.asBreach : Selection → ExpertUseBreach
  | .none => .notDrawnFromPool false false false
  | .art13 b => .notDrawnFromPool true b false
  | .art17 b => .notDrawnFromPool true false b

/-- 旧版 `art30Basis` 已修正（增加第17条补足选定），现与本版在全部未抽取情形上一致；
第17条经主管预算单位同意的补足两版都不套条例第68条。 -/
theorem art17_fill_not_reg68 :
    (∀ s, art30BasisFull false s = art30Basis s.asBreach) ∧
    art30Basis (.notDrawnFromPool true false true) = none ∧
    art30BasisFull false (.art17 (fillSelectionOk true .socialAgency .budgetSupervisor)) = none := by
  refine ⟨?_, rfl, by decide⟩
  intro s; rcases s with _ | ⟨_ | _⟩ | ⟨_ | _⟩ <;> rfl

theorem art30BasisFull_reg68_iff (p : Bool) (s : Selection) :
    art30BasisFull p s = some .reg68 ↔
      p = false ∧ s ≠ .art13 true ∧ s ≠ .art17 true := by
  cases p <;> rcases s with _ | ⟨_ | _⟩ | ⟨_ | _⟩ <;> simp [art30BasisFull]

/-! ## 第14条：抽取时间 -/

/-- `day` 之前（不含当日）的工作日，按日序号升序。 -/
@[legal_model] def workdaysBefore (cal : Calendar) (day : Nat) : List Nat :=
  (List.range day).filter fun d => cal[d]?.getD false

/-- 第14条：抽取开始日不早于评审日之前的第2个工作日。评审日是否为工作日不影响锚点。
旧版 `drawTime` 已按同一锚点修正，与本版逐输入相等（`weekend_review_draw`）。 -/
@[legal_model] def drawTimeV2 (cal : Calendar) (draw review : Nat) (negotiation consultation offsite : Bool) :
    DrawTime :=
  if review < draw ∨ cal.length ≤ review then .unknown
  else if negotiation || consultation || offsite then .exempt
  else match (workdaysBefore cal review).reverse[1]? with
  | some a => if a ≤ draw then .ordinary else .checkEarly
  | none => .unknown

/-- 单调：越晚抽取越不会"提前"。 -/
theorem later_draw_stays_ordinary (cal : Calendar) (d1 d2 r : Nat) (n c o : Bool)
    (h : drawTimeV2 cal d1 r n c o = .ordinary) (le : d1 ≤ d2) (le2 : d2 ≤ r) :
    drawTimeV2 cal d2 r n c o = .ordinary := by
  unfold drawTimeV2 at *
  have hr : ¬ (r < d1 ∨ cal.length ≤ r) := by intro hc; rw [ite_eq_left hc] at h; simp at h
  rw [ite_eq_right hr] at h
  rw [ite_eq_right (by omega)]
  have hx : ¬ ((n || c || o) = true) := by intro hc; rw [ite_eq_left hc] at h; simp at h
  rw [ite_eq_right hx] at h ⊢
  cases ha : (workdaysBefore cal r).reverse[1]? with
  | none => rw [ha] at h; simp at h
  | some a =>
    rw [ha] at h
    simp only at h ⊢
    by_cases h3 : a ≤ d1
    · rw [ite_eq_left (by omega)]
    · rw [ite_eq_right h3] at h; simp at h

/-- 旧版 `drawTime` 已修正，现与本版在全部输入上相等：评审日为周六时两版都把周三
（评审前第3个工作日）抽取判为提前；评审日为工作日时沿用已有算例。 -/
theorem weekend_review_draw :
    drawTime = drawTimeV2 ∧
    drawTime [true, true, true, false] 0 3 false false false = .checkEarly ∧
    drawTimeV2 [true, true, true, false] 0 3 false false false = .checkEarly ∧
    drawTimeV2 [true, true, true, false] 1 3 false false false = .ordinary ∧
    drawTimeV2 [true, true, false, false, true, true] 1 5 false false false = .ordinary ∧
    drawTimeV2 [true, true, false, false, true, true] 0 5 false false false = .checkEarly ∧
    drawTimeV2 [true, true, false, false, true, true] 0 5 false false true = .exempt := by
  exact ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## 第15条：纪律文件存档 -/

/-- 第15条把纪律书面文件"作为采购文件一并存档"，于是适用法第42条的15年保存期；
期内销毁即落入法第76条。 -/
theorem discipline_doc_kept (who : Participant) (h : who ≠ .staff) (endYMD today : Nat)
    (within : today ≤ endYMD + 150000) :
    RuleGauge.Formal.ContestCore.breach76 who .destroy endYMD today = true := by
  simp [RuleGauge.Formal.ContestCore.breach76, RuleGauge.Formal.ContestCore.keepDuty, h, within]

/-! ## 第16条：回避的三年窗口与发现人义务 -/

/-- 与供应商的劳动、董监事、控股或实际控制关系。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Tie where
  | never | ongoing | ended (day : Nat)
  deriving Repr, DecidableEq

/-- 第16条第一款（一）"参加采购活动前三年内"：关系结束日在参加日前三年内。
恰满三年那天按 `onDay` 取值。 -/
-- 建议口径（律师清单第103条，待律师确认）：关系恰好在参加日三年前同日结束的，仍在"前三年内"、须回避（民法典第201、202条，理由同 `cleanWindow`）；另一读法：`onDay := .pending`（返回 none）
@[legal_model] def tieWithin (t : Tie) (joined : Nat) (onDay : Anniv := .civil202) : Option Bool :=
  match t with
  | .never => some false
  | .ongoing => some true
  | .ended e =>
    if joined < e + 30000 then some true
    else if joined = e + 30000 then
      (match onDay with
        | .civil202 => some true
        | .pending => none)
    else some false

@[legal_model] structure DatedRelations where
  employment : Tie := .never
  boardOrSupervisor : Tie := .never
  controller : Tie := .never
  /-- （二）（三）项：亲属关系与其他关系；其中三项带时间的字段不用。 -/
  family : Relationship := {}
  deriving Repr

/-- 把（一）项三个带时间的字段换成算出的结论。 -/
@[legal_model] def withTies (r : Relationship) (e b c : Bool) : Relationship :=
  { r with employeeLastThreeYears := e, boardOrSupervisorLastThreeYears := b,
           controllerLastThreeYears := c }

/-- 第16条第一款：由日期算出（一）项，再与（二）（三）项合并。 -/
@[legal_model] def recusalOn (x : DatedRelations) (joined : Nat) : Option Bool :=
  kor (tieWithin x.employment joined) (kor (tieWithin x.boardOrSupervisor joined)
    (kor (tieWithin x.controller joined)
      (some (recusalRequired (withTies x.family false false false)))))

theorem recusalOn_known (x : DatedRelations) (j : Nat) (e b c : Bool)
    (he : tieWithin x.employment j = some e) (hb : tieWithin x.boardOrSupervisor j = some b)
    (hc : tieWithin x.controller j = some c) :
    recusalOn x j = some (recusalRequired (withTies x.family e b c)) := by
  simp only [recusalOn, he, hb, hc, kor_some, recusalRequired, withTies]
  congr 1
  cases e <;> cases b <;> cases c <;> simp [Bool.or_assoc]

/-- 离职满三年以上、无其他关系的，不须回避；离职不满三年的须回避；恰满三年那天按建议口径
仍须回避（`.pending` 下待核）。 -/
theorem employment_window :
    recusalOn {employment := .ended 20230601} 20260531 = some true ∧
    recusalOn {employment := .ended 20230601} 20260601 = some true ∧
    tieWithin (.ended 20230601) 20260601 .pending = none ∧
    recusalOn {employment := .ended 20230601} 20260602 = some false := by decide

/-- 反向检验：离职不满三年未回避的，评审意见无效、禁止参加评审（第27条第二款）。 -/
theorem recent_employment_penalty (e j : Nat) (within : j < e + 30000) (f : ExpertFacts)
    (miss : f.recused = false) :
    recusalOn {employment := .ended e} j = some true ∧
    (expertAssessment {employeeLastThreeYears := true} f).prohibitReview = true := by
  refine ⟨?_, (recusal_penalty _ f (by decide) miss).1⟩
  simp [recusalOn, tieWithin, within]

/-- 第16条第二款：专家本人与采购人、代理机构各自的义务，分别判定（主体不同）。 -/
@[legal_model] def recusalDuties (required expertKnew expertRaised buyerKnew buyerDemanded : Bool) :
    Bool × Bool :=
  (!required || !expertKnew || expertRaised, !required || !buyerKnew || buyerDemanded)

/-- 专家不知情不免除采购人、代理机构已发现时"要求其回避"的义务。 -/
theorem buyer_duty_separate (k r : Bool) :
    (recusalDuties true k r true false).2 = false ∧ (recusalDuties true false false true true).1 =
      true := by
  cases k <;> cases r <;> decide

/-! ## 第18条：停止评审与报告对象 -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Recipient where
  | finance (l : GovLevel) | supervisionDept | buyerOrAgency | other
  deriving Repr, DecidableEq

@[legal_model] def Recipient.isFinance : Recipient → Bool
  | .finance _ => true
  | _ => false

/-- 第18条第二款：应停止评审，并向采购人或代理机构书面说明。 -/
@[legal_model] def stopDutyMet (trigger stopped written : Bool) (to : List Recipient) : Bool :=
  !trigger || (stopped && written && to.contains .buyerOrAgency)

/-- 第18条第四款：发现供应商行贿、虚假材料、串通，向财政部门（不限层级）报告。 -/
@[legal_model] def supplierMisconductReported (found : Bool) (to : List Recipient) : Bool :=
  !found || to.any Recipient.isFinance

/-- 第18条第五款：受到非法干预，向财政、监察"等"部门举报；只报了其他部门的交人工核。 -/
@[legal_model] def interferenceReported (suffered : Bool) (to : List Recipient) : Option Bool :=
  if !suffered then some true
  else if to.any (fun r => r.isFinance || decide (r = .supervisionDept)) then some true
  else if to.contains .other then none
  else some false

/-- 第四款只认财政部门，第五款财政、监察都可：只报监察部门，对前者不够、对后者够。 -/
theorem art18_4_vs_5 :
    supplierMisconductReported true [.supervisionDept] = false ∧
    interferenceReported true [.supervisionDept] = some true := by decide

theorem any_finance_level (l : GovLevel) : supplierMisconductReported true [.finance l] = true := by
  simp [supplierMisconductReported, Recipient.isFinance]

/-- 反向检验：停止了评审但只向财政部门说明，或未书面说明，都不满足第二款。 -/
theorem stop_needs_written_to_buyer (l : GovLevel) :
    stopDutyMet true true true [.finance l] = false ∧
    stopDutyMet true true false [.buyerOrAgency] = false := by
  constructor <;> simp [stopDutyMet]

/-! ## 第20条：名单公告时点与标注 -/

@[legal_model] structure ListedExpert where
  selfSelected : Bool
  marked : Bool
  deriving Repr

/-- 第20条第一款：结果公告前不得公开名单；随中标、成交结果"一并"公告名单，
并标注自行选定的专家（含第13、17条选定）。`none` 表示尚未公告。 -/
@[legal_model] def namesAnnouncement (resultAt namesAt : Option Nat) (panel : List ListedExpert) : Bool :=
  match resultAt, namesAt with
  | none, none => true
  | none, some _ => false
  | some _, none => false
  | some r, some n => decide (n = r) && panel.all (fun e => !e.selfSelected || e.marked)

theorem names_iff (r n : Nat) (p : List ListedExpert) :
    namesAnnouncement (some r) (some n) p = true ↔
      n = r ∧ ∀ e ∈ p, e.selfSelected = true → e.marked = true := by
  simp [namesAnnouncement]
  intro _
  constructor
  · intro h e m s; have := h e m; simp_all
  · intro h e m; cases hs : e.selfSelected <;> simp_all

/-- 反向检验：结果公告前先公开名单、结果公告后另行补发名单、自选专家未标注，都不合规。 -/
theorem names_counterexamples (r : Nat) :
    namesAnnouncement none (some r) [] = false ∧
    namesAnnouncement (some r) (some (r + 1)) [] = false ∧
    namesAnnouncement (some r) (some r) [⟨true, false⟩] = false := by
  simp [namesAnnouncement]

/-! ## 第21、22条：5个工作日内互评记录 -/

/-- `start` 之后（不含当日）的工作日，升序。 -/
@[legal_model] def workdaysAfter (cal : Calendar) (start : Nat) : List Nat :=
  (List.range cal.length).filter fun d => decide (start < d) && cal[d]?.getD false

/-- 第21、22条：评审结束后5个工作日内记录。期限末日为结束后第5个工作日；
第5个工作日之后的非工作日已逾期。日历不足5个工作日但记录日在日历内的，必在期限内。 -/
@[legal_model] def recordedOnTime (cal : Calendar) (reviewEnd at_ : Nat) : Option Bool :=
  if at_ < reviewEnd then none
  else match (workdaysAfter cal reviewEnd)[4]? with
  | some d => some (decide (at_ ≤ d))
  | none => if at_ < cal.length then some true else none

theorem recorded_iff (cal : Calendar) (e t d : Nat) (hd : (workdaysAfter cal e)[4]? = some d)
    (le : e ≤ t) : recordedOnTime cal e t = some true ↔ t ≤ d := by
  have : ¬ t < e := by omega
  simp [recordedOnTime, this, hd]

/-- 单调：提前记录不会变成逾期。 -/
theorem earlier_record_ok (cal : Calendar) (e t t' : Nat) (h : recordedOnTime cal e t = some true)
    (le1 : e ≤ t') (le2 : t' ≤ t) : recordedOnTime cal e t' = some true := by
  unfold recordedOnTime at *
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)] at h
  cases hd : (workdaysAfter cal e)[4]? with
  | some d => rw [hd] at h; simp at h ⊢; omega
  | none =>
    rw [hd] at h
    simp only at h ⊢
    by_cases h3 : t < cal.length
    · rw [ite_eq_left (by omega)]
    · rw [ite_eq_right h3] at h; simp at h

/-- 旧版 `mutualRecord` 已修正，现与本版一致：两项都等于 `recordedOnTime`。
周五结束评审：下周五（第5个工作日）记录按时，其后的周六已逾期，两版相同。 -/
theorem weekend_after_deadline :
    (∀ cal e b x, mutualRecord cal e b x = (recordedOnTime cal e b, recordedOnTime cal e x)) ∧
    recordedOnTime [true, false, false, true, true, true, true, true, false, false, true] 0 7 =
      some true ∧
    recordedOnTime [true, false, false, true, true, true, true, true, false, false, true] 0 8 =
      some false ∧
    mutualRecord [true, false, false, true, true, true, true, true, false, false, true] 0 7 8 =
      (some true, some false) :=
  ⟨fun _ _ _ _ => rfl, by decide, by decide, by decide⟩

/-- 第21、22条义务主体相反：采购人、代理机构记专家，专家记采购人、代理机构。 -/
theorem record_subjects (a : Actor) :
    assigned .recordExpert a = true → assigned .recordBuyer a = false := by
  cases a <;> simp [assigned]

/-! ## 第24、25条：劳务报酬标准与差旅报销 -/

/-- 第24条：任一所在地省级标准未取得时，中央预算单位的标准无法核对。 -/
theorem missing_standard_pending (rate : Nat → Option RateBand) (u r used : Nat)
    (h : rate u = none ∨ rate r = none) : centralRateChoice rate true u r used = none := by
  rcases h with h | h <;> simp [centralRateChoice, h] <;> split <;> simp_all

@[legal_model] structure TravelItem where
  actual : Nat
  documented : Bool
  /-- 采购人执行的差旅费管理办法对应标准；`none` 为未取得。 -/
  cap : Option Nat
  deriving Repr

/-- 第25、26条：异地评审、未违规的专家，凭据报销城市间交通、住宿等实际费用，
不超过采购人差旅标准；无凭据项不报。标准未取得返回 `none`。 -/
@[legal_model] def reimbursable (eligible : Bool) (items : List TravelItem) : Option Nat :=
  if !eligible then some 0
  else items.foldr (fun i acc => match i.cap, acc with
    | some c, some s => some ((if i.documented then min i.actual c else 0) + s)
    | _, _ => none) (some 0)

@[legal_model] def totalActual (items : List TravelItem) : Nat := (items.map TravelItem.actual).sum

/-- 报销额不超过实际发生额。 -/
theorem reimbursable_le_actual (items : List TravelItem) (s : Nat)
    (h : reimbursable true items = some s) : s ≤ totalActual items := by
  simp only [reimbursable, Bool.not_true, Bool.false_eq_true, ite_false] at h
  induction items generalizing s with
  | nil => simp at h; simp [totalActual, h]
  | cons i rest ih =>
    simp only [List.foldr_cons] at h
    split at h
    · rename_i c t hc ht
      simp at h
      have := ih t ht
      simp [totalActual] at this ⊢
      split at h <;> omega
    · simp at h

/-- 第26条衔接：违规或擅离的专家（`remuneration` 为假）差旅报销为零。 -/
theorem violation_zero_travel (s : ServiceFacts) (items : List TravelItem)
    (h : remuneration s = false) : reimbursable (remuneration s && s.offsite) items = some 0 := by
  simp [reimbursable, h]

/-- 第25条的报销对象：采购人或集中采购机构（不随第23条的目录划分）。 -/
@[legal_model] def travelReimburserOk (p : FeePayerParty) : Bool := decide (p = .buyer ∨ p = .centre)

/-- 对照（**不是冲突**）：目录内项目，劳务报酬由集中采购机构付（第23条），异地差旅可向采购人或
集中采购机构报（第25条）。两条管的是两笔不同的钱，第25条自己写明两个报销对象。这只是本项目
`expertFeePayerOk`、`travelReimburserOk` 两张表的计算结果，不证明原文有冲突。 -/
theorem art23_vs_art25_payer :
    expertFeePayerOk true .buyer = false ∧ travelReimburserOk .buyer = true ∧
    travelReimburserOk .agency = false := by decide

/-! ## 第27条：处罚档次与警告 -/

@[legal_model] structure Penalty27 where
  /-- 警告：第一款基本情形给；影响结果时是否仍并给警告原文未明（`none`）；第二、三款未规定。 -/
  warning : Option Bool
  fine : Option Band
  ban : Bool
  criminal : Bool
  deriving Repr, DecidableEq

/-- 第27条第一至三款（与条例第75条同）。同一行为多款竞合时只取一个罚款档（较高档）。 -/
@[legal_model] def penalty27 (x : ExpertFacts) : Penalty27 :=
  let e := expert x
  let departure := x.departedFromIndependentReview || x.disclosure
  { warning := if departure && !x.influencedResult then some true
      else if departure then none else some false
    fine := if e.upperBand then some (expertBand true)
      else if e.lowerBand then some (expertBand false) else none
    ban := e.prohibitReview
    criminal := e.criminal }

/-- 第27条罚款数额是否在法定幅度内；没有罚款依据时只有 0 合规。 -/
@[legal_model] def fineLawful (x : ExpertFacts) (amount : Nat) : Bool :=
  match (penalty27 x).fine with
  | some b => b.permits amount
  | none => decide (amount = 0)

/-- 禁止参加评审当且仅当适用 2万–5万档。 -/
theorem ban_iff_upper (x : ExpertFacts) :
    (penalty27 x).ban = true ↔ (penalty27 x).fine = some ⟨20000, 50000⟩ := by
  simp [penalty27, expert, expertBand] <;> grind

/-- 未独立评审、未影响结果：警告 + 2000–2万；反向检验：1999 元、2.5 万元都不合规。 -/
theorem lower_case :
    let x : ExpertFacts := {departedFromIndependentReview := true}
    (penalty27 x).warning = some true ∧ (penalty27 x).ban = false ∧
    fineLawful x 2000 = true ∧ fineLawful x 1999 = false ∧ fineLawful x 25000 = false := by
  decide

/-- 构成犯罪的受贿：不再适用第三款罚款档，转刑事责任；其评审意见仍无效。 -/
theorem criminal_bribe :
    let x : ExpertFacts := {tookBenefit := true, criminalBenefit := true}
    (penalty27 x).fine = none ∧ (penalty27 x).criminal = true ∧ (expert x).invalidOpinion = true ∧
    fineLawful x 30000 = false := by
  decide

end RuleGauge.Deepen.Experts

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Deepen.Experts

@[legal_model] def ruleCK198011 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 11, "条文"⟩,
      "评审专家存在以下情形之一的，省级以上人民政府财政部门应当将其解聘：（一）不符合本办法第六条规定条件；（二）本人申请不再担任评审专家；（三）存在本办法第二十九条规定的不良行为记录；（四）受到刑事处罚。"⟩
    methods := [.literal, .systematic]
    conclusion := "资格消失申请退出不良记录刑罚；须由省级以上财政部门解聘；年满70周岁（非稀缺专业）即出现解聘情形"
    scopeNote := "仅剩判断：各解聘情形的事实认定（如是否仍身体健康、是否受到刑事处罚）；没有第11条情形而解聘的，第11条未写是否穷尽，返回待人工；与第6条（六）的衔接问题见 old_record_appoint_then_dismiss：只对不属第6条（一）“不良信用记录”的旧记录成立；申请时已满三年的旧记录默认不计入第11条（三）（律师清单第80条待确认），但第29条（四）（五）类旧记录是否构成第6条（一）不设期限的“不良信用记录”由律师认定，代码返回待核（dismissalGroundK）；无日期的 dismissExpert 只接收仍计入的记录" }
  (
    @RuleGauge.Deepen.Experts.kand,
    @RuleGauge.Deepen.Experts.kor,
    @RuleGauge.Deepen.Experts.meetsArt6Now,
    @RuleGauge.Deepen.Experts.dismissalGround,
    @RuleGauge.Deepen.Experts.dismissalCheck,
    @RuleGauge.Deepen.Experts.dismissalGroundD,
    @RuleGauge.Deepen.Experts.Art29Item.creditLike,
    @RuleGauge.Deepen.Experts.dismissalGroundK)

@[legal_model] def ruleCK198003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 3, "条文"⟩,
      "评审专家实行统一标准、管用分离、随机抽取的管理原则。"⟩
    methods := [.literal, .systematic]
    conclusion := "随机抽取与例外分支；管用分离由选聘解聘（财政）与抽取选定（采购人、代理机构）的主体分配体现"
    scopeNote := "仅剩判断：统一标准的具体内容（由财政部另定，未导入）、抽取是否真正随机" }
  (
    @RuleGauge.Deepen.Experts.Actor.manages,
    @RuleGauge.Deepen.Experts.assigned)

@[legal_model] def ruleCK198004 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 4, "条文"⟩,
      "财政部负责制定全国统一的评审专家专业分类标准和评审专家库建设标准，建设管理国家评审专家库。省级人民政府财政部门负责建设本地区评审专家库并实行动态管理，与国家评审专家库互联互通、资源共享。各级人民政府财政部门依法履行对评审专家的监督管理职责。"⟩
    methods := [.literal, .systematic]
    conclusion := "动态管理检查项；国家库由财政部、地方库由省级财政建，只有省级以上所建库可供第12条抽取"
    scopeNote := "仅剩判断：动态管理是否到位、与国家库是否互联互通资源共享、各级财政部门是否依法履行监督职责"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 12, "条文"⟩,
      "采购人或者采购代理机构应当从省级以上人民政府财政部门设立的评审专家库中随机抽取评审专家。评审专家库中相关专家数量不能保证随机抽取需要的，采购人或者采购代理机构可以推荐符合条件的人员，经审核选聘入库后再随机抽取使用。"⟩, .relatedProvision, "库内随机与不足时先审核入库再抽取；抽取主体、库的层级、入库先于抽取；库内人数少于需要人数必属不足"⟩] }
  (
    @RuleGauge.Deepen.Experts.poolBuilderOk,
    @RuleGauge.Deepen.Experts.poolDrawOk)

@[legal_model] def ruleCK198012 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 12, "条文"⟩,
      "采购人或者采购代理机构应当从省级以上人民政府财政部门设立的评审专家库中随机抽取评审专家。评审专家库中相关专家数量不能保证随机抽取需要的，采购人或者采购代理机构可以推荐符合条件的人员，经审核选聘入库后再随机抽取使用。"⟩
    methods := [.literal, .systematic]
    conclusion := "库内随机与不足时先审核入库再抽取；抽取主体、库的层级、入库先于抽取；库内人数少于需要人数必属不足"
    scopeNote := "仅剩判断：抽取是否真正随机、库内人数不少于需要人数时是否仍“不能保证随机抽取需要”、被推荐人是否“符合条件”" }
  (
    @RuleGauge.Deepen.Experts.shortage,
    @RuleGauge.Deepen.Experts.recommendedDrawOk)

@[legal_model] def ruleCK198006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 6, "条文"⟩,
      "评审专家应当具备以下条件：（一）具有良好的职业道德，廉洁自律，遵纪守法，无行贿、受贿、欺诈等不良信用记录；（二）具有中级专业技术职称或同等专业水平且从事相关领域工作满８年，或者具有高级专业技术职称或同等专业水平；（三）熟悉政府采购相关政策法规；（四）承诺以独立身份参加评审工作，依法履行评审专家工作职责并承担相应法律责任的中国公民；（五）不满７０周岁，身体健康，能够承担评审工作；（六）申请成为评审专家前三年内，无本办法第二十九条规定的不良行为记录。对评审专家数量较少的专业，前款第（二）项、第（五）项所列条件可以适当放宽。"⟩
    methods := [.literal, .systematic]
    conclusion := "资历年数年龄信用及仅二五项可放宽；按出生日、从业起始日、申请日和不良记录日期算出是否满8年、不满70周岁、前三年内无记录"
    scopeNote := "仅剩判断：是否具有“同等专业水平”、是否“相关领域”、职业道德与廉洁、熟悉政策法规、身体健康能承担工作、“数量较少的专业”及“适当放宽”的核定；生日或周年当天是否已满、恰满三年当天的记录是否在“三年内”原文未定：默认按民法典第201、202条给确定结论（当天未满、仍在“三年内”，律师清单第103条待确认），`onDay := .pending` 时返回待人工"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 9, "条文"⟩,
      "省级以上人民政府财政部门对申请人提交的申请材料、申报的评审专业和信用信息进行审核，符合条件的选聘为评审专家，纳入评审专家库管理。"⟩, .relatedProvision, "材料专业信用审核后选聘；信用审核按第6条（六）三年窗口计算"⟩,
      ⟨⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 29, "条文"⟩,
      "申请人或评审专家有下列情形的，列入不良行为记录：（一）未按照采购文件规定的评审程序、评审方法和评审标准进行独立评审；（二）泄露评审文件、评审情况；（三）与供应商存在利害关系未回避；（四）收受采购人、采购代理机构、供应商贿赂或者获取其他不正当利益；（五）提供虚假申请材料；（六）拒不履行配合答复供应商询问、质疑、投诉等法定义务；（七）以评审专家身份从事有损政府采购公信力的活动。"⟩, .relatedProvision, "七项不良行为与解聘联动；提供虚假申请材料的记录三年内阻却再次申请"⟩] }
  (
    @RuleGauge.Deepen.Experts.ymdMD,
    @RuleGauge.Deepen.Experts.ymdY,
    @RuleGauge.Deepen.Experts.yearsBounds,
    @RuleGauge.Deepen.Experts.reached,
    @RuleGauge.Deepen.Experts.cleanWindow,
    @RuleGauge.Deepen.Experts.appointableWith,
    @RuleGauge.Deepen.Experts.profOn,
    @RuleGauge.Deepen.Experts.ageOn,
    @RuleGauge.Deepen.Experts.appointableOn)

@[legal_model] def ruleCK198013 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 13, "条文"⟩,
      "技术复杂、专业性强的采购项目，通过随机方式难以确定合适评审专家的，经主管预算单位同意，采购人可以自行选定相应专业领域的评审专家。自行选定评审专家的，应当优先选择本单位以外的评审专家。"⟩
    methods := [.literal, .systematic]
    conclusion := "复杂专业难抽审批和领域；只有采购人可自行选定，须主管预算单位同意，有合适外单位人选时不得选本单位人员"
    scopeNote := "仅剩判断：是否技术复杂、专业性强，随机方式是否难以确定合适专家，本单位以外是否有合适人选" }
  @RuleGauge.Deepen.Experts.selfSelectionOk

@[legal_model] def ruleCK198017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 17, "条文"⟩,
      "出现评审专家缺席、回避等情形导致评审现场专家数量不符合规定的，采购人或者采购代理机构应当及时补抽评审专家，或者经采购人主管预算单位同意自行选定补足评审专家。无法及时补足评审专家的，采购人或者采购代理机构应当立即停止评审工作，妥善保存采购文件，依法重新组建评标委员会、谈判小组、询价小组、磋商小组进行评审。"⟩
    methods := [.literal, .systematic]
    conclusion := "不足时补抽或获批选定及停止保存重组；补足选定不需第13条条件、代理机构也可；按采购方式确定重组的小组"
    scopeNote := "仅剩判断：能否“及时”补抽或补足、是否“妥善”保存；两种补足方式同时可行时原文无先后（已有 fillVacancy 只展示补抽）"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 30, "条文"⟩,
      "采购人或者采购代理机构未按照本办法规定抽取和使用评审专家的，依照《政府采购法》及有关法律法规追究法律责任。"⟩, .relatedProvision, "仅“未依法从库中抽取”对上条例68条（五）；第13条、第17条合法选定都不在此列"⟩] }
  (
    @RuleGauge.Deepen.Experts.fillSelectionOk,
    @RuleGauge.Deepen.Experts.rebuildPanel,
    @RuleGauge.Deepen.Experts.Selection.asBreach)

@[legal_model] def ruleCK198030 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 30, "条文"⟩,
      "采购人或者采购代理机构未按照本办法规定抽取和使用评审专家的，依照《政府采购法》及有关法律法规追究法律责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "仅“未依法从库中抽取”对上条例68条（五）；第13条、第17条合法选定都不在此列"
    scopeNote := "仅剩判断：除“未依法从库中抽取”外其他违规适用哪条法律（第30条只写“依照…有关法律法规”）" }
  @RuleGauge.Deepen.Experts.art30BasisFull

@[legal_model] def ruleCK198014 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 14, "条文"⟩,
      "除采用竞争性谈判、竞争性磋商方式采购，以及异地评审的项目外，采购人或者采购代理机构抽取评审专家的开始时间原则上不得早于评审活动开始前２个工作日。"⟩
    methods := [.literal, .systematic]
    conclusion := "通常提前不超两工作日及三例外；锚点为评审日前第2个工作日，越晚抽取越不会提前"
    scopeNote := "仅剩判断：“原则上”之外的正当例外、是否属异地评审；同日内先后按日不分（时刻另核）" }
  (
    @RuleGauge.Deepen.Experts.workdaysBefore,
    @RuleGauge.Deepen.Experts.drawTimeV2)

@[legal_model] def ruleCK198016 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 16, "条文"⟩,
      "评审专家与参加采购活动的供应商存在下列利害关系之一的，应当回避：（一）参加采购活动前三年内，与供应商存在劳动关系，或者担任过供应商的董事、监事，或者是供应商的控股股东或实际控制人；（二）与供应商的法定代表人或者负责人有夫妻、直系血亲、三代以内旁系血亲或者近姻亲关系；（三）与供应商有其他可能影响政府采购活动公平、公正进行的关系。评审专家发现本人与参加采购活动的供应商有利害关系的，应当主动提出回避。采购人或者采购代理机构发现评审专家与参加采购活动的供应商有利害关系的，应当要求其回避。除本办法第十三条规定的情形外，评审专家对本单位的政府采购项目只能作为采购人代表参与评审活动。各级财政部门政府采购监督管理工作人员，不得作为评审专家参与政府采购项目的评审活动。"⟩
    methods := [.literal, .systematic]
    conclusion := "回避本单位例外与财政监督人员限制；（一）项三年窗口按关系结束日与参加日计算；专家与采购人、代理机构的回避义务分别判定"
    scopeNote := "仅剩判断：（三）项“其他可能影响公平、公正的关系”、近姻亲范围、专家或采购人是否“发现”利害关系；关系恰满三年当日原文未定：默认按民法典第201、202条仍在“前三年内”须回避（律师清单第103条待确认），`onDay := .pending` 时返回待人工" }
  (
    @RuleGauge.Deepen.Experts.tieWithin,
    @RuleGauge.Deepen.Experts.withTies,
    @RuleGauge.Deepen.Experts.recusalOn,
    @RuleGauge.Deepen.Experts.recusalDuties)

@[legal_model] def ruleCK198018 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 18, "条文"⟩,
      "评审专家应当严格遵守评审工作纪律，按照客观、公正、审慎的原则，根据采购文件规定的评审程序、评审方法和评审标准进行独立评审。评审专家发现采购文件内容违反国家有关强制性规定或者采购文件存在歧义、重大缺陷导致评审工作无法进行时，应当停止评审并向采购人或者采购代理机构书面说明情况。评审专家应当配合答复供应商的询问、质疑和投诉等事项，不得泄露评审文件、评审情况和在评审过程中获悉的商业秘密。评审专家发现供应商具有行贿、提供虚假材料或者串通等违法行为的，应当及时向财政部门报告。评审专家在评审过程中受到非法干预的，应当及时向财政、监察等部门举报。"⟩
    methods := [.literal, .systematic]
    conclusion := "停止报告与拒绝配合的影响；停止须向采购人或代理机构书面说明，供应商违法向财政部门（不限层级）报告，非法干预向财政、监察等部门举报"
    scopeNote := "仅剩判断：是否客观、公正、审慎独立评审，采购文件是否违反强制性规定或存在歧义、重大缺陷并导致无法进行，供应商违法与非法干预的事实，是否“及时”；“等”部门以外的举报对象返回待人工" }
  (
    @RuleGauge.Deepen.Experts.Recipient.isFinance,
    @RuleGauge.Deepen.Experts.stopDutyMet,
    @RuleGauge.Deepen.Experts.supplierMisconductReported,
    @RuleGauge.Deepen.Experts.interferenceReported)

@[legal_model] def ruleCK198020 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 20, "条文"⟩,
      "评审专家名单在评审结果公告前应当保密。评审活动完成后，采购人或者采购代理机构应当随中标、成交结果一并公告评审专家名单，并对自行选定的评审专家做出标注。各级财政部门、采购人和采购代理机构有关工作人员不得泄露评审专家的个人情况。"⟩
    methods := [.literal, .systematic]
    conclusion := "公告前保密及自选标注；名单须与结果同一时点公告，先公开或事后补发都不合规"
    scopeNote := "仅剩判断：哪些属专家“个人情况”、是否泄露的事实" }
  @RuleGauge.Deepen.Experts.namesAnnouncement

@[legal_model] def ruleCK198021 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 21, "条文"⟩,
      "采购人或者采购代理机构应当于评审活动结束后５个工作日内，在政府采购信用评价系统中记录评审专家的职责履行情况。评审专家可以在政府采购信用评价系统中查询本人职责履行情况记录，并就有关情况作出说明。省级以上人民政府财政部门可根据评审专家履职情况等因素设置阶梯抽取概率。"⟩
    methods := [.literal, .systematic]
    conclusion := "五工作日履职记录；期限末日为结束后第5个工作日"
    scopeNote := "仅剩判断：履职记录内容是否真实客观；阶梯抽取概率是否设置、如何设置属省级财政“可以”裁量"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 22, "条文"⟩,
      "评审专家应当于评审活动结束后５个工作日内，在政府采购信用评价系统中记录采购人或者采购代理机构的职责履行情况。"⟩, .relatedProvision, "专家对采购人或代理的记录；期限末日为结束后第5个工作日，义务主体与第21条相反"⟩] }
  (
    @RuleGauge.Deepen.Experts.workdaysAfter,
    @RuleGauge.Deepen.Experts.recordedOnTime)

@[legal_model] def ruleCK198025 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 25, "条文"⟩,
      "评审专家参加异地评审的，其往返的城市间交通费、住宿费等实际发生的费用，可参照采购人执行的差旅费管理办法相应标准向采购人或集中采购机构凭据报销。"⟩
    methods := [.literal, .systematic]
    conclusion := "异地凭据与消极要件；报销额为有凭据各项在采购人差旅标准内的实际额之和，向采购人或集中采购机构报销"
    scopeNote := "仅剩判断：费用是否“实际发生”、“等”字之外的其他费用可否报销、采购人差旅标准数额（外部表）" }
  (
    @RuleGauge.Deepen.Experts.reimbursable,
    @RuleGauge.Deepen.Experts.totalActual,
    @RuleGauge.Deepen.Experts.travelReimburserOk)

@[legal_model] def ruleCK198027 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 27, "条文"⟩,
      "评审专家未按照采购文件规定的评审程序、评审方法和评审标准进行独立评审或者泄露评审文件、评审情况的，由财政部门给予警告，并处２０００元以上２万元以下的罚款；影响中标、成交结果的，处２万元以上５万元以下的罚款，禁止其参加政府采购评审活动。评审专家与供应商存在利害关系未回避的，处２万元以上５万元以下的罚款，禁止其参加政府采购评审活动。评审专家收受采购人、采购代理机构、供应商贿赂或者获取其他不正当利益，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，处２万元以上５万元以下的罚款，禁止其参加政府采购评审活动。评审专家有上述违法行为的，其评审意见无效；有违法所得的，没收违法所得；给他人造成损失的，依法承担民事责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "衔接条例75意见无效没收与致损；警告、罚款档次与禁止评审联动，罚款须在法定幅度内"
    scopeNote := "仅剩判断：是否未独立评审或泄露、是否“影响中标、成交结果”、是否构成犯罪、幅度内的具体罚款数额；影响结果时是否并处警告原文未明（返回待人工）；多款竞合是否分别处罚原文未写，沿用已有模型只取较高一档" }
  (
    @RuleGauge.Deepen.Experts.penalty27,
    @RuleGauge.Deepen.Experts.fineLawful)

end RuleGauge.Sources.Deepen.Experts

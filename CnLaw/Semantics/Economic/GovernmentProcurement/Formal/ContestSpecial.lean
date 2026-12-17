-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Inspection

/-! 质疑与投诉目录下三份财政部规范性文件里尚未形式化的可计算内容。

* 财库〔2016〕198号《政府采购评审专家管理办法》，2017-01-01 起施行。
  https://www.mof.gov.cn/zcsjtsgb/gfxwj/201611/t20161118_3583457.htm 。
  2026-10-27 的修订征求意见稿（拟 2027-01-01 施行并废止 198 号）尚未定稿，不参与计算。
* 财库〔2018〕2号《政府采购代理机构管理暂行办法》，2018-03-01 起施行。
  http://www.ccgp.gov.cn/zcfg/mof/201801/t20180111_9468265.htm
* 财库〔2024〕27号附件《政府采购代理机构监督检查暂行办法》，2025-01-01 起施行。
  https://gks.mof.gov.cn/ztztz/zhengfucaigouguanli/202412/P020241202534037623819.pdf

"及时""必要时""合理""妥善"等裁量和证据真伪一律是外部输入，这里不替它们定数字。
时间点是外部核定的同一时间轴上的自然数（分钟、日序号或 YYYYMMDD 编码的日期）。 -/
namespace RuleGauge.Formal.ContestSpecial

open RuleGauge.Contest

/-! ## 行政层级 -/

/-- 财政部门所在层级。198号第2、5、9、10、11条的"省级以上"，27号第2条的"县级以上"。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive GovLevel where
  | central | provincial | city | county | township
  deriving Repr, DecidableEq

@[legal_model] def GovLevel.rank : GovLevel → Nat
  | .central => 0 | .provincial => 1 | .city => 2 | .county => 3 | .township => 4

/-- "省级以上"：财政部或省级财政部门（含本级）。 -/
@[legal_model] def provincialOrAbove (l : GovLevel) : Bool := decide (l.rank ≤ 1)

/-- "县级以上"：含县级。 -/
@[legal_model] def countyOrAbove (l : GovLevel) : Bool := decide (l.rank ≤ 3)

theorem provincialOrAbove_iff (l : GovLevel) :
    provincialOrAbove l = true ↔ l = .central ∨ l = .provincial := by
  cases l <;> decide

theorem provincial_implies_county (l : GovLevel) (h : provincialOrAbove l = true) :
    countyOrAbove l = true := by
  cases l <;> simp_all [provincialOrAbove, countyOrAbove, GovLevel.rank]

/-! ## 财库〔2016〕198号 -/

/-- 198号第5条：公开征集、单位推荐、自我推荐三种来源；其他来源不在列。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive ExpertChannel where
  | publicCall | unitRecommendation | selfRecommendation | other
  deriving Repr, DecidableEq

/-- 198号第2、5、9条：选聘机关须为省级以上财政部门，来源须为第5条三种之一，
经第9条审核并纳入专家库。 -/
@[legal_model] structure ExpertAppointment where
  appointer : GovLevel
  channel : ExpertChannel
  reviewedArt9 : Bool
  inPool : Bool
  independent : Bool
  deriving Repr

@[legal_model] def appointmentValid (a : ExpertAppointment) : Bool :=
  provincialOrAbove a.appointer && decide (a.channel ≠ .other) && a.reviewedArt9 && a.inPool

/-- 198号第2条"评审专家"的定义：经省级以上财政部门选聘、以独立身份参加评审、纳入库管理。 -/
@[legal_model] def isReviewExpert (a : ExpertAppointment) : Bool := appointmentValid a && a.independent

theorem expert_needs_provincial (a : ExpertAppointment) (h : isReviewExpert a = true) :
    (a.appointer = .central ∨ a.appointer = .provincial) ∧ a.channel ≠ .other ∧
    a.reviewedArt9 = true ∧ a.inPool = true ∧ a.independent = true := by
  simp [isReviewExpert, appointmentValid] at h
  exact ⟨(provincialOrAbove_iff _).mp h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- 反向检验：市、县财政部门选聘的人员，不论其他条件如何，都不是第2条意义上的评审专家。 -/
theorem city_appointment_not_expert (a : ExpertAppointment)
    (h : a.appointer = .city ∨ a.appointer = .county ∨ a.appointer = .township) :
    isReviewExpert a = false := by
  rcases h with h | h | h <;> simp [isReviewExpert, appointmentValid, provincialOrAbove, h,
    GovLevel.rank]

/-- 与已有分流函数衔接：没有特别规定、不是采购人代表、也不是依法自行选定时，
走直接适用分支当且仅当满足第2条定义。 -/
theorem direct_route_iff_expert (a : ExpertAppointment) :
    expertRoute (appointmentValid a) a.independent false false false = .direct ↔
      isReviewExpert a = true := by
  cases h1 : appointmentValid a <;> cases h2 : a.independent <;>
    simp [expertRoute, isReviewExpert, h1, h2]

/-- 198号第32、33条的分流优先次序：另有规定（第33条）压过一切。 -/
theorem special_rule_overrides (pool indep rep chosen : Bool) :
    expertRoute pool indep rep chosen true = .specialSelection := by
  simp [expertRoute]

/-- 第32条：采购人代表和依法自行选定的专家参照执行，与是否在库、是否独立无关。 -/
theorem reference_route_iff (pool indep rep chosen : Bool) :
    expertRoute pool indep rep chosen false = .byReference ↔ (rep = true ∨ chosen = true) := by
  cases rep <;> cases chosen <;> cases pool <;> cases indep <;> simp [expertRoute]

/-- 四个分支互斥且穷尽：库外、非独立、非代表、非自选且无特别规定的人员落入 outside。 -/
theorem outside_iff (pool indep rep chosen special : Bool) :
    expertRoute pool indep rep chosen special = .outside ↔
      special = false ∧ rep = false ∧ chosen = false ∧ (pool && indep) = false := by
  cases pool <;> cases indep <;> cases rep <;> cases chosen <;> cases special <;>
    simp [expertRoute]

/-- 198号第10条列名的变更事项；"等"字表明不穷尽，其他事项交人工核。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive ExpertDetail where
  | employer | contact | title | recusalInfo | other
  deriving Repr, DecidableEq

/-- 198号第10条：列名事项变化须向省级以上财政部门申请变更。
`none`：只有未列名事项变化，是否属于"等"交人工核。"及时"不设天数。 -/
@[legal_model] def detailChangeFiled (changed : List ExpertDetail) (applied : Bool) (to : GovLevel) :
    Option Bool :=
  if changed.any (fun d => decide (d ≠ .other)) then some (applied && provincialOrAbove to)
  else if changed.isEmpty then some true else none

theorem no_change_no_duty (a : Bool) (to : GovLevel) : detailChangeFiled [] a to = some true := by
  simp [detailChangeFiled]

/-- 反向检验：职称变化后只向市级财政部门申请，不满足第10条。 -/
theorem change_filed_with_city_fails (rest : List ExpertDetail) (d : ExpertDetail)
    (named : d ≠ .other) : detailChangeFiled (d :: rest) true .city = some false := by
  simp [detailChangeFiled, named, provincialOrAbove, GovLevel.rank]

theorem named_change_needs_application (xs : List ExpertDetail) (d : ExpertDetail)
    (mem : d ∈ xs) (named : d ≠ .other) (to : GovLevel) :
    detailChangeFiled xs false to = some false := by
  simp [detailChangeFiled]
  exact ⟨d, mem, named⟩

/-- 198号第15条：评审活动开始前宣布纪律（严格先于开始时点），书面文件随采购文件存档。 -/
@[legal_model] def disciplineTimed (announcedAt reviewStart : Nat) (writtenArchived : Bool) : Bool :=
  decide (announcedAt < reviewStart) && writtenArchived

theorem discipline_timed_iff (a s : Nat) (w : Bool) :
    disciplineTimed a s w = true ↔ a < s ∧ w = true := by simp [disciplineTimed]

/-- 反向检验：评审开始后才宣布纪律，书面文件再齐也不合规。 -/
theorem late_announcement_fails (a s : Nat) (late : s ≤ a) (w : Bool) :
    disciplineTimed a s w = false := by
  simp [disciplineTimed]; omega

/-- 与已有勾选表一致：把"开始前"由时点算出后，两者给出相同结论。 -/
theorem discipline_matches_checklist (a s : Nat) (w : Bool) :
    disciplineTimed a s w = disciplineRecorded (decide (a < s)) w w := by
  cases w <;> simp [disciplineTimed, disciplineRecorded]

/-- 198号第19条（与87号令第61条相同）：需共同认定事项按少数服从多数；
票数相等时条文没有给出结论，返回 `none`。 -/
@[legal_model] def majorityView (yes no : Nat) : Option Bool :=
  if no < yes then some true else if yes < no then some false else none

/-- 全员表态且人数为奇数（评审小组为三人以上单数）时不会出现平票。 -/
theorem odd_panel_decides (yes no : Nat) (odd : (yes + no) % 2 = 1) :
    majorityView yes no ≠ none := by
  unfold majorityView
  split
  · simp
  · split
    · simp
    · omega

theorem majority_monotone (yes no : Nat) (h : majorityView yes no = some true) :
    majorityView (yes + 1) no = some true := by
  unfold majorityView at *
  split at h
  · simp; omega
  · split at h <;> simp at h

theorem majority_symmetric (yes no : Nat) :
    majorityView no yes = (majorityView yes no).map (!·) := by
  unfold majorityView
  by_cases a : no < yes <;> by_cases b : yes < no <;> simp [a, b] <;> omega

/-- 198号第19条：每名专家都须签字；有异议者只有"签署不同意见并说明理由"才不视为同意。 -/
@[legal_model] structure MemberStance where
  signed : Bool
  disagrees : Bool
  wroteDissent : Bool
  gaveReason : Bool
  deriving Repr

@[legal_model] def recordedDissent (m : MemberStance) : Bool := !assents m.disagrees m.wroteDissent m.gaveReason

@[legal_model] def reportSigned (ms : List MemberStance) : Bool := ms.all (·.signed)

/-- 有效异议的必要条件：三项同时具备。 -/
theorem dissent_needs_reason (m : MemberStance) (h : recordedDissent m = true) :
    m.disagrees = true ∧ m.wroteDissent = true ∧ m.gaveReason = true := by
  cases a : m.disagrees <;> cases b : m.wroteDissent <;> cases c : m.gaveReason <;>
    simp_all [recordedDissent, assents]

/-- 反向检验：写了不同意见但没说理由，视为同意报告。 -/
theorem dissent_without_reason_assents (s : Bool) :
    recordedDissent ⟨s, true, true, false⟩ = false := by cases s <;> decide

/-- 有异议并不免除签字义务：任何一人未签，报告签字不全。 -/
theorem dissent_does_not_excuse_signature (ms : List MemberStance) (m : MemberStance)
    (mem : m ∈ ms) (unsigned : m.signed = false) : reportSigned ms = false := by
  cases h : reportSigned ms
  · rfl
  · simp [reportSigned, List.all_eq_true] at h
    simp [h m mem] at unsigned

/-- 198号第23条的实际付款方；代理机构、供应商都不是劳务报酬的法定支付主体。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive FeePayerParty where
  | centre | buyer | agency | supplier
  deriving Repr, DecidableEq

@[legal_model] def expertFeePayerOk (catalogue : Bool) (actual : FeePayerParty) : Bool :=
  match expertPayer catalogue, actual with
  | .centre, .centre => true
  | .buyer, .buyer => true
  | _, _ => false

theorem fee_payer_unique (c : Bool) (p : FeePayerParty) :
    expertFeePayerOk c p = true ↔ (c = true ∧ p = .centre) ∨ (c = false ∧ p = .buyer) := by
  cases c <;> cases p <;> decide

/-- 反向检验：由供应商或代理机构支付评审专家劳务报酬，目录内外都不合规。 -/
theorem supplier_or_agency_never_pays (c : Bool) :
    expertFeePayerOk c .supplier = false ∧ expertFeePayerOk c .agency = false := by
  cases c <;> decide

/-- 一地评审专家劳务报酬标准允许的金额范围 `[lo, hi]`（同一计酬口径下）。各省标准的形式由外部核定后
填入：定额标准 `lo = hi`；上限标准 `lo = 0`；区间标准取其上下限。198号第24条第一句只要求省级财政部门
"制定本地区评审专家劳务报酬标准"，没有规定标准是定额还是上限，本项目不替原文假定。 -/
@[legal_model] abbrev RateBand := Nat × Nat

@[legal_model] def RateBand.covers (b : RateBand) (used : Nat) : Bool := decide (b.1 ≤ used ∧ used ≤ b.2)

/-- 198号第24条第二句："中央预算单位参照本单位所在地或评审活动所在地标准支付"。
本项目读法：实付额落在两地之一标准允许的范围内为合规，两地范围都不含的（如按第三地标准）不合规。
`rate` 是外部核定的各省标准表；`none` 表示标准未取得或非中央单位（地方单位适用哪地标准原文未明）。
修订前曾要求实付额恰好等于某地标准数（把"参照"当成"等于"，上限式标准下少付也判不合规），已改。 -/
@[legal_model] def centralRateChoice (rate : Nat → Option RateBand) (central : Bool)
    (unitProvince reviewProvince : Nat) (used : Nat) : Option Bool :=
  if !central then none else
  match rate unitProvince, rate reviewProvince with
  | some a, some b => some (a.covers used || b.covers used)
  | _, _ => none

theorem central_rate_options (rate : Nat → Option RateBand) (u r used : Nat) (a b : RateBand)
    (ha : rate u = some a) (hb : rate r = some b) :
    centralRateChoice rate true u r used = some true ↔
      (a.1 ≤ used ∧ used ≤ a.2) ∨ (b.1 ≤ used ∧ used ≤ b.2) := by
  simp [centralRateChoice, ha, hb, RateBand.covers]

/-- 反向检验：实付额落在两地标准范围之外（例如按第三地更高的标准付）不合规。 -/
theorem third_place_rate_rejected (rate : Nat → Option RateBand) (u r used : Nat) (a b : RateBand)
    (ha : rate u = some a) (hb : rate r = some b) (na : a.covers used = false)
    (nb : b.covers used = false) :
    centralRateChoice rate true u r used = some false := by
  simp [centralRateChoice, ha, hb, na, nb]

theorem same_place_single_rate (rate : Nat → Option RateBand) (u used : Nat) (a : RateBand)
    (ha : rate u = some a) :
    centralRateChoice rate true u u used = some (a.covers used) := by
  simp [centralRateChoice, ha]

/-- 定额标准（`lo = hi`）下与原先"必须等于标准数"的判法一致。 -/
theorem fixed_rate_exact (rate : Nat → Option RateBand) (u used x : Nat)
    (ha : rate u = some (x, x)) :
    centralRateChoice rate true u u used = some (decide (used = x)) := by
  simp only [centralRateChoice, ha, RateBand.covers, Bool.not_true, Bool.false_eq_true, ite_false,
    Bool.or_self]
  congr 1
  by_cases h : used = x <;> simp [h] <;> omega

/-- 修前判错的例子（review3 r6 第8条）：两地都是 500 元上限，实付 400 元——修前判不合规，现判合规；
两地都是 500 元定额时仍判不合规；超过上限的 600 元不合规。 -/
theorem cap_rate_underpay_ok :
    centralRateChoice (fun _ => some (0, 500)) true 1 2 400 = some true ∧
    centralRateChoice (fun _ => some (500, 500)) true 1 2 400 = some false ∧
    centralRateChoice (fun _ => some (0, 500)) true 1 2 600 = some false := by decide

/-- 财政部门的辖区：层级加区划编号。 -/
@[legal_model] structure Jurisdiction where
  level : GovLevel
  region : Nat
  deriving Repr, DecidableEq

/-- 198号第28条：采购人、代理机构发现专家违法违规，应向**采购人本级**财政部门报告。
"及时"另核。 -/
@[legal_model] def expertMisconductReported (discovered reported : Bool) (buyerFinance recipient : Jurisdiction) :
    Bool :=
  !discovered || (reported && decide (recipient = buyerFinance))

/-- 反向检验：代理机构向自己注册地或上级财政部门报告，不满足第28条。 -/
theorem wrong_finance_office (b r : Jurisdiction) (h : r ≠ b) :
    expertMisconductReported true true b r = false := by
  simp [expertMisconductReported, h]

/-- 与已有判定衔接：把"向采购人本级财政报告"由辖区比对算出。 -/
theorem report_matches_checklist (b r : Jurisdiction) :
    expertMisconductReported true true b r =
      expertReports false false true false false (decide (r = b)) := by
  simp [expertMisconductReported, expertReports]

/-- 对照：第18条第四款专家发现供应商违法时只说"向财政部门报告"，不限层级；
第28条则限定采购人本级。同一个上级财政部门，对前者够、对后者不够。 -/
theorem art18_vs_art28 (b r : Jurisdiction) (h : r ≠ b) :
    expertReports true false false true false false = true ∧
    expertMisconductReported true true b r = false := by
  simp [expertReports, expertMisconductReported, h]

/-- 198号第30条所说"未按本办法规定抽取和使用评审专家"的具体情形。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive ExpertUseBreach where
  /-- 未从库中随机抽取。`selfSelected`：由人选定；`exceptionMet`：具备第13条自行选定条件；
  `fillApproved`：属第17条现场人数不足、经采购人主管预算单位同意的补足选定（均为外部认定）。 -/
  | notDrawnFromPool (selfSelected exceptionMet : Bool) (fillApproved : Bool := false)
  | earlyDraw | noDiscipline | namesLeaked | noPerformanceRecord | wrongPayer | other
  deriving Repr

/-- 198号第30条只写"依照《政府采购法》及有关法律法规追究"。能直接对上条例第68条的只有
第（五）项"未依法从政府采购评审专家库中抽取评审专家"；其余情形返回 `none`，交人工定条款。
已修正：原先只认第13条自行选定，第17条经主管预算单位同意的补足选定被判成条例第68条；
现第13条、第17条两条合法选定路径都不算"未依法抽取"。 -/
@[legal_model] def art30Basis : ExpertUseBreach → Option Source
  | .notDrawnFromPool selfSelected met fill =>
    if selfSelected && (met || fill) then none else some .reg68
  | _ => none

theorem art30_reg68_only (b : ExpertUseBreach) (h : art30Basis b = some .reg68) :
    ∃ s m f, b = .notDrawnFromPool s m f ∧ (s && (m || f)) = false := by
  cases b with
  | notDrawnFromPool s m f =>
    refine ⟨s, m, f, rfl, ?_⟩
    cases s <;> cases m <;> cases f <;> simp_all [art30Basis]
  | _ => simp [art30Basis] at h

/-- 第17条经主管预算单位同意的补足选定不套条例第68条。反向检验：同一选定若既不具备第13条
条件、也不是第17条补足，仍套第68条（修正前补足选定只能这样录入）。 -/
theorem art17_fill_no_basis :
    art30Basis (.notDrawnFromPool true false true) = none ∧
    art30Basis (.notDrawnFromPool true false false) = some .reg68 := ⟨rfl, rfl⟩

/-- 反向检验：抽取时间早于两个工作日（第14条）不自动套用条例第68条。 -/
theorem early_draw_not_reg68 : art30Basis .earlyDraw = none := rfl

/-- 符合第13条的自行选定不是违规抽取。 -/
theorem lawful_self_selection_no_basis : art30Basis (.notDrawnFromPool true true) = none := rfl

/-- 走条例第68条时，后果与已有模型一致：采购人和代理机构都可并处 10 万元以下罚款。 -/
theorem reg68_effect (role : Office) (g : Nat) (s c : Bool) :
    (officeEffect role .improperExpert g s c).map OfficeEffect.fine = some (.optionalCap 100000) := by
  cases role <;> simp [officeEffect, source]

/-- 198号第36条：2017-01-01 起适用 198 号，同日废止财库〔2003〕119号。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive ExpertRegime where
  | caiku2003_119 | caiku2016_198
  deriving Repr, DecidableEq

@[legal_model] def expertRegimeAt (ymd : Nat) : ExpertRegime :=
  if 20170101 ≤ ymd then .caiku2016_198 else .caiku2003_119

theorem regime_matches_start (ymd : Nat) :
    expertRegimeAt ymd = .caiku2016_198 ↔ expertRulesFrom ymd = true := by
  unfold expertRegimeAt expertRulesFrom; split <;> simp_all

theorem regime_monotone (a b : Nat) (le : a ≤ b) (h : expertRegimeAt a = .caiku2016_198) :
    expertRegimeAt b = .caiku2016_198 := by
  unfold expertRegimeAt at *
  split at h
  · rw [ite_eq_left (by omega)]
  · simp at h

theorem regime_boundary :
    expertRegimeAt 20161231 = .caiku2003_119 ∧ expertRegimeAt 20170101 = .caiku2016_198 := by
  decide

/-! ## 财库〔2018〕2号 -/

/-- 2号文第10条：注销时向每一个相关采购人移交档案，并向注册地省级财政部门办理名录注销。
"及时"另核。 -/
@[legal_model] def agencyCloseout (buyersWithFiles handedTo : List Nat) (exitFiled : Bool)
    (exitProvince registrationProvince : Nat) : Bool :=
  buyersWithFiles.all (fun b => decide (b ∈ handedTo)) && exitFiled &&
    decide (exitProvince = registrationProvince)

/-- 反向检验：漏了一个采购人的档案，注销手续再全也不合规。 -/
theorem closeout_missing_buyer (bs hs : List Nat) (b : Nat) (mem : b ∈ bs) (miss : b ∉ hs)
    (e : Bool) (p q : Nat) : agencyCloseout bs hs e p q = false := by
  cases h : agencyCloseout bs hs e p q
  · rfl
  · simp [agencyCloseout, List.all_eq_true] at h
    exact absurd (h.1.1 b mem) miss

theorem closeout_wrong_province (bs hs : List Nat) (e : Bool) (p q : Nat) (h : p ≠ q) :
    agencyCloseout bs hs e p q = false := by
  simp [agencyCloseout, h]

theorem closeout_monotone (bs hs extra : List Nat) (e : Bool) (p q : Nat)
    (h : agencyCloseout bs hs e p q = true) : agencyCloseout bs (hs ++ extra) e p q = true := by
  simp [agencyCloseout, List.all_eq_true] at *
  exact ⟨⟨fun b m => Or.inl (h.1.1 b m), h.1.2⟩, h.2⟩

theorem closeout_matches_checklist (bs hs : List Nat) (e : Bool) (p q : Nat) :
    agencyCloseout bs hs e p q =
      agencyClose (bs.all (fun b => decide (b ∈ hs))) (e && decide (p = q)) := by
  simp [agencyCloseout, agencyClose, Bool.and_assoc]

/-- 2号文第12条第二款列举的外部干预方式；"等"字表明不穷尽，`otherImposed` 也算干预。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive AgencyImposition where
  | lottery | drawLots | shortlist | otherImposed
  deriving Repr, DecidableEq

/-- 2号文第12条：只能从名录中选，且不得被摇号、抽签、遴选等方式干预。
"择优"本身（项目特点、专业领域、信用评价的权衡）是外部判断，不在此计算。 -/
@[legal_model] def agencyChoiceLawful (registry : List Nat) (chosen : Nat) (imposed : Option AgencyImposition) :
    Bool :=
  decide (chosen ∈ registry) && imposed.isNone

/-- 反向检验：名录外的机构，或主管部门以摇号确定的机构，一律不合规。 -/
theorem choice_off_registry (reg : List Nat) (c : Nat) (h : c ∉ reg) (i : Option AgencyImposition) :
    agencyChoiceLawful reg c i = false := by
  simp [agencyChoiceLawful, h]

theorem choice_imposed (reg : List Nat) (c : Nat) (m : AgencyImposition) :
    agencyChoiceLawful reg c (some m) = false := by
  simp [agencyChoiceLawful]

theorem choice_matches_checklist (reg : List Nat) (c : Nat) (i : Option AgencyImposition)
    (fit expertise credit : Bool) :
    selectAgency (decide (c ∈ reg)) fit expertise credit i.isSome =
      (agencyChoiceLawful reg c i && fit && expertise && credit) := by
  cases i <;> cases fit <;> cases expertise <;> cases credit <;> simp [selectAgency, agencyChoiceLawful]

/-- 一段时间 [start, stop)，单位由调用方统一（如分钟）。 -/
@[legal_model] structure Span where
  start : Nat
  stop : Nat
  deriving Repr

@[legal_model] def Span.covers (r : Span) (t : Nat) : Bool := decide (r.start ≤ t ∧ t < r.stop)

/-- 2号文第14条"全程录音录像"：开标或评审时段内每一个时间单位都落在某段录像里。 -/
@[legal_model] def fullyRecorded (recs : List Span) (session : Span) : Bool :=
  (List.range' session.start (session.stop - session.start)).all
    (fun t => recs.any (·.covers t))

theorem fullyRecorded_iff (recs : List Span) (s : Span) :
    fullyRecorded recs s = true ↔
      ∀ t, s.start ≤ t → t < s.stop → ∃ r ∈ recs, r.covers t = true := by
  simp only [fullyRecorded, List.all_eq_true, List.mem_range'_1, List.any_eq_true]
  constructor
  · intro h t a b; exact h t ⟨a, by omega⟩
  · intro h t ⟨a, b⟩; exact h t a (by omega)

/-- 反向检验：时段内有一分钟没有任何录像覆盖，就不是全程。 -/
theorem recording_gap_fails (recs : List Span) (s : Span) (t : Nat) (a : s.start ≤ t) (b : t < s.stop)
    (gap : ∀ r ∈ recs, r.covers t = false) : fullyRecorded recs s = false := by
  cases h : fullyRecorded recs s
  · rfl
  · obtain ⟨r, m, c⟩ := (fullyRecorded_iff recs s).mp h t a b
    simp [gap r m] at c

theorem recording_monotone (recs : List Span) (r : Span) (s : Span)
    (h : fullyRecorded recs s = true) : fullyRecorded (r :: recs) s = true := by
  rw [fullyRecorded_iff] at *
  intro t a b
  obtain ⟨q, m, c⟩ := h t a b
  exact ⟨q, List.mem_cons_of_mem _ m, c⟩

theorem single_recording_suffices (r s : Span) (a : r.start ≤ s.start) (b : s.stop ≤ r.stop) :
    fullyRecorded [r] s = true := by
  rw [fullyRecorded_iff]
  intro t x y
  exact ⟨r, by simp, by simp [Span.covers]; omega⟩

/-- 2号文第14条：开标、评审各时段都全程录制；"清晰可辨"、随采购文件存档为外部事实。 -/
@[legal_model] def agencySessionsRecorded (sessions recs : List Span) (clear archived : Bool) : Bool :=
  sessions.all (fullyRecorded recs) && clear && archived

theorem sessions_recorded_matches (sessions recs : List Span) (within clear archived : Bool) :
    agencyExecution within (sessions.all (fullyRecorded recs)) (sessions.all (fullyRecorded recs))
      clear archived = (within && agencySessionsRecorded sessions recs clear archived) := by
  unfold agencyExecution agencySessionsRecorded
  generalize sessions.all (fullyRecorded recs) = x
  cases within <;> cases x <;> cases clear <;> cases archived <;> rfl

/-- 2号文第19条：有违法违规线索的项目走定向检查，随机与否不影响；日常事项须对象和人员双随机。 -/
theorem lead_ignores_randomness (t a b c d : Bool) : spotCheck true t a b = spotCheck true t c d := by
  simp [spotCheck]

theorem routine_needs_double_random (t ra ri : Bool) :
    spotCheck false t ra ri = true ↔ ra = true ∧ ri = true := by
  simp [spotCheck]

/-- 2号文第21条、27号文第28条：公开须在**省级以上**财政部门指定的媒体上。 -/
@[legal_model] def publishedOnDesignatedMedia (designatedBy : Option GovLevel) (published : Bool) : Bool :=
  published && designatedBy.any provincialOrAbove

/-- 反向检验：只在市级财政部门指定的媒体、或未经指定的媒体上公开，不满足。 -/
theorem city_media_insufficient (p : Bool) :
    publishedOnDesignatedMedia (some .city) p = false ∧ publishedOnDesignatedMedia none p = false := by
  cases p <;> decide

theorem media_iff (d : Option GovLevel) (p : Bool) :
    publishedOnDesignatedMedia d p = true ↔
      p = true ∧ (d = some .central ∨ d = some .provincial) := by
  cases p <;> rcases d with _ | l <;> try cases l
  all_goals decide

theorem media_matches_checklist (d : Option GovLevel) (p : Bool) :
    publishedOnDesignatedMedia d p = resultsPublic (d.any provincialOrAbove) p := by
  cases p <;> simp [publishedOnDesignatedMedia, resultsPublic]

/-- 2号文第27条（2018-03-01）与27号文第37条（2025-01-01）。27号文附件没有废止2号文的条款，
两者并行：2025 年起两份清单都要看。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive AgencyInstrument where
  | caiku2018_2 | caiku2024_27
  deriving Repr, DecidableEq

@[legal_model] def agencyInstrumentsAt (ymd : Nat) : List AgencyInstrument :=
  (if agencyRulesFrom ymd then [.caiku2018_2] else []) ++
  (if inspectionRulesFrom ymd then [.caiku2024_27] else [])

/-- 按日期应核对的检查清单：2号文第20条八项，27号文第13条十类。 -/
@[legal_model] def inspectionListsAt (ymd : Nat) : List InspectionPart :=
  (agencyInstrumentsAt ymd).map fun
    | .caiku2018_2 => .agency2018
    | .caiku2024_27 => .scope

theorem ck27_never_alone (ymd : Nat) (h : AgencyInstrument.caiku2024_27 ∈ agencyInstrumentsAt ymd) :
    AgencyInstrument.caiku2018_2 ∈ agencyInstrumentsAt ymd := by
  simp only [agencyInstrumentsAt, agencyRulesFrom, inspectionRulesFrom] at *
  by_cases a : 20250101 ≤ ymd
  · simp [show 20180301 ≤ ymd by omega]
  · simp [a] at h

theorem instrument_boundaries :
    agencyInstrumentsAt 20180228 = [] ∧ agencyInstrumentsAt 20180301 = [.caiku2018_2] ∧
    agencyInstrumentsAt 20241231 = [.caiku2018_2] ∧
    agencyInstrumentsAt 20250101 = [.caiku2018_2, .caiku2024_27] := by decide

/-- 2024 年的检查只按2号文第20条清单核，不会因27号文独有的"采购方式""收费"被报漏查；
2025 年起两份清单都要核，第20条清单完整也会被报出这两类缺项。 -/
theorem lists_by_year :
    inspectionListsAt 20241231 = [.agency2018] ∧
    (inspectionListsAt 20241231).flatMap (fun p => missedInspection p (inspectionItems .agency2018)) = [] ∧
    inspectionListsAt 20250101 = [.agency2018, .scope] ∧
    (inspectionListsAt 20250101).flatMap (fun p => missedInspection p (inspectionItems .agency2018)) =
      [.mode, .fees] := by decide

/-! ## 财库〔2024〕27号 -/

/-- 27号文第2、3条：县级以上财政部门检查开展**本级**政府采购业务的代理机构；财政部检查中央业务。 -/
@[legal_model] def mayInspectBusiness (inspector business : GovLevel) : Bool :=
  countyOrAbove inspector && decide (inspector = business)

theorem township_cannot_inspect (b : GovLevel) : mayInspectBusiness .township b = false := by
  cases b <;> decide

/-- 反向检验：市级财政部门检查代理机构的省级业务，不在其权限内。 -/
theorem cross_level_denied (i b : GovLevel) (h : i ≠ b) : mayInspectBusiness i b = false := by
  simp [mayInspectBusiness, h]

theorem inspect_matches_level (i b : GovLevel) (h : mayInspectBusiness i b = true) :
    inspectionLevel i.rank b.rank = true ∧ annualScope false true (countyOrAbove i) true = true := by
  simp [mayInspectBusiness] at h
  obtain ⟨c, rfl⟩ := h
  simp [inspectionLevel, annualScope, c]

/-- 同一家代理机构在多个层级都有业务时，各层级财政部门各查本级业务。 -/
@[legal_model] def inspectorsFor (businessLevels : List GovLevel) : List GovLevel :=
  businessLevels.filter countyOrAbove

theorem inspectorsFor_iff (bs : List GovLevel) (l : GovLevel) :
    l ∈ inspectorsFor bs ↔ l ∈ bs ∧ countyOrAbove l = true := by
  simp [inspectorsFor, List.mem_filter]

/-- 27号文第5条"双随机、一公开"，与第9条重点检查对象衔接：
重点对象（第9条）不经随机抽取即列入；其余对象须随机抽取。执法人员一律随机选派，
抽查情况和结果须公开（"及时"另核）。 -/
@[legal_model] def ck27Selection (priority randomObject randomInspectors published : Bool) : Bool :=
  (priority || randomObject) && randomInspectors && published

/-- 反向检验：非重点对象被点名检查（非随机），不满足第5条。 -/
theorem handpicked_routine_fails (ri p : Bool) : ck27Selection false false ri p = false := by
  simp [ck27Selection]

theorem priority_needs_no_draw (ri p : Bool) :
    ck27Selection true false ri p = (ri && p) := by simp [ck27Selection]

/-- 与2号文第19条的日常不定向抽查一致（27号文另加"一公开"）。 -/
theorem routine_matches_2018 (t ro ri p : Bool) :
    ck27Selection false ro ri p = (spotCheck false t ro ri && p) := by
  cases ro <;> cases ri <;> cases p <;> simp [ck27Selection, spotCheck]

/-- 27号文第9条 → 年度频次表中的重点检查：第9条成立时不随机也合规。 -/
theorem priority_evidence_selection (f : PriorityEvidence) (h : priorityTest f = true) (ri p : Bool) :
    ck27Selection (priorityTest f) false ri p = (ri && p) := by
  simp [ck27Selection, h]

/-- 27号文第6条：只有具有独立法人资格的代理机构纳入，由工商登记注册地省级财政部门归口统计。 -/
@[legal_model] def statsProvince (registeredProvince : Nat) (independent : Bool) : Option Nat :=
  if independent then some registeredProvince else none

theorem stats_unique_collector (r c : Nat) :
    registrationStats r c true true = true ↔ statsProvince r true = some c := by
  simp [registrationStats, statsProvince, eq_comm]

/-- 反向检验：分支机构（非独立法人）不由任何省归口统计；非注册地省份统计不合规。 -/
theorem stats_branch_excluded (r c : Nat) (n : Bool) :
    registrationStats r c false n = false ∧ statsProvince r false = none := by
  simp [registrationStats, statsProvince]

/-- 27号文第21条：检查实施前对检查组人员开展业务培训和工作纪律培训，两类都须先于检查开始。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive TrainingKind where
  | business | discipline
  deriving Repr, DecidableEq

@[legal_model] def trainedBefore (sessions : List (TrainingKind × Nat)) (inspectionStart : Nat) : Bool :=
  [TrainingKind.business, .discipline].all fun k =>
    sessions.any fun s => decide (s.1 = k ∧ s.2 < inspectionStart)

/-- 反向检验：纪律培训放在检查开始当日或之后，不满足第21条。 -/
theorem late_discipline_training (b s : Nat) (d : Nat) (late : s ≤ d) :
    trainedBefore [(.business, b), (.discipline, d)] s = false := by
  simp [trainedBefore]; omega

theorem training_monotone (xs : List (TrainingKind × Nat)) (x : TrainingKind × Nat) (s : Nat)
    (h : trainedBefore xs s = true) : trainedBefore (x :: xs) s = true := by
  simp only [trainedBefore, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    List.any_cons, Bool.or_eq_true] at *
  exact ⟨Or.inr h.1, Or.inr h.2⟩

theorem training_matches_checklist (xs : List (TrainingKind × Nat)) (s : Nat)
    (h : trainedBefore xs s = true) (pr st rq : Bool) :
    inspectionTraining (xs.any fun x => decide (x.1 = .business ∧ x.2 < s))
      (xs.any fun x => decide (x.1 = .discipline ∧ x.2 < s)) pr st rq = (pr && st && rq) := by
  simp only [trainedBefore, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  rw [h.1, h.2]; simp [inspectionTraining]

/-- 27号文第22至25条的先后：送达通知 → 报送项目清单 → 随机选项目并书面通知 →
自查报告 → 书面审查 → 现场检查（"结合书面审查发现的问题"）→ 现场确认工作底稿。 -/
@[legal_model] structure InspectionSteps where
  notice : Nat
  projectList : Nat
  selection : Nat
  selfReport : Nat
  deskReview : Nat
  onsite : Nat
  confirmPapers : Nat
  deriving Repr

@[legal_model] def stepsOrdered (s : InspectionSteps) : Bool :=
  decide (s.notice ≤ s.projectList ∧ s.projectList ≤ s.selection ∧ s.selection ≤ s.selfReport ∧
    s.selfReport ≤ s.deskReview ∧ s.deskReview ≤ s.onsite ∧ s.onsite ≤ s.confirmPapers)

theorem ordered_onsite_after_notice (s : InspectionSteps) (h : stepsOrdered s = true) :
    s.notice ≤ s.onsite ∧ s.selfReport ≤ s.onsite := by
  simp [stepsOrdered] at h; omega

/-- 反向检验：未经书面审查先去现场，不满足第25条的先后。 -/
theorem onsite_before_desk_fails (s : InspectionSteps) (h : s.onsite < s.deskReview) :
    stepsOrdered s = false := by
  simp [stepsOrdered]; omega

/-- 27号文第24条：底稿记载的每一项问题都附有证明材料。 -/
@[legal_model] def papersBacked (findings attachments : List Nat) : Bool :=
  findings.all fun f => decide (f ∈ attachments)

theorem unbacked_finding (fs as : List Nat) (f : Nat) (m : f ∈ fs) (n : f ∉ as) :
    papersBacked fs as = false := by
  cases h : papersBacked fs as
  · rfl
  · simp [papersBacked, List.all_eq_true] at h
    exact absurd (h f m) n

theorem papers_monotone (fs as extra : List Nat) (h : papersBacked fs as = true) :
    papersBacked fs (as ++ extra) = true := by
  simp [papersBacked, List.all_eq_true] at *
  exact fun f m => Or.inl (h f m)

/-- 27号文第24、25条合并：顺序正确且底稿有附件。 -/
@[legal_model] def deskAndOnsite (s : InspectionSteps) (findings attachments : List Nat) : Bool :=
  stepsOrdered s && papersBacked findings attachments

theorem deskAndOnsite_matches (s : InspectionSteps) (fs as : List Nat) (h : deskAndOnsite s fs as = true) :
    workingPapers true true (papersBacked fs as) true true true (stepsOrdered s) = true := by
  simp [deskAndOnsite] at h
  simp [workingPapers, h.1, h.2]

/-- 27号文第26条与第27条第三款涉及的主体。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive InspectedParty where
  | buyer | expert | supplier | agency | other
  deriving Repr, DecidableEq

/-- 第26条第一款前半句的"延伸检查"：对象限于检查项目涉及的采购人、评审专家、供应商；
"必要时"为外部判断。同一款后半句另有"向相关单位和个人调查、核实有关情况"的权力，见 `inquiryAllowed`。 -/
@[legal_model] def extensionAllowed (p : InspectedParty) (involvedInProject necessary : Bool) : Bool :=
  decide (p = .buyer ∨ p = .expert ∨ p = .supplier) && involvedInProject && necessary

/-- 反向检验：对与项目无关的单位，或对三类之外的单位（如银行、主管预算单位）作"延伸检查"，
不在第26条第一款前半句授权内；但对后者"调查、核实有关情况"另有授权（`inquiry_reaches_others`）。 -/
theorem extension_limits (p : InspectedParty) (n : Bool) :
    extensionAllowed p false n = false ∧ extensionAllowed .other true n = false := by
  cases p <;> cases n <;> decide

/-- 第26条第一款后半句：必要时"向相关单位和个人调查、核实有关情况"。不限于采购人、评审专家、
供应商三类；是否"相关"、是否"必要"为外部判断。 -/
@[legal_model] def inquiryAllowed (_p : InspectedParty) (related necessary : Bool) : Bool :=
  related && necessary

/-- 第26条第一款两种权力合起来：延伸检查或调查核实，任一成立即在授权内。 -/
@[legal_model] def art26Reach (p : InspectedParty) (involvedInProject related necessary : Bool) : Bool :=
  extensionAllowed p involvedInProject necessary || inquiryAllowed p related necessary

/-- 修前判错的例子（review3 r6 第9条）：向与项目相关的银行或主管预算单位（`.other`）核实情况，
修前一律判不在授权内；现按第26条第一款后半句在授权内。任何相关单位或个人都同理。 -/
theorem inquiry_reaches_others (p : InspectedParty) :
    art26Reach p false true true = true ∧ art26Reach .other true true true = true ∧
    art26Reach p true true false = false := by
  cases p <;> decide

/-- 第26条第二款的配合义务主体是"前款规定的单位和个人"：被延伸检查的三类和被调查核实的相关
单位、个人都负配合义务。 -/
@[legal_model] def cooperationDuty (p : InspectedParty) (involvedInProject related necessary : Bool) : Bool :=
  art26Reach p involvedInProject related necessary

/-- 第27条第三款转引的政府采购法依据。采购人、代理机构 → 政府采购法第71条第（六）项；
供应商 → 第77条第（六）项。评审专家和其他单位、个人不在第27条第三款之列，返回 `none`——
这只说明第27条第三款不管他们，不说明没有处罚依据（见 `refusalLaw`）。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive RefusalBasis where
  | gpl71_6 | gpl77_6
  deriving Repr, DecidableEq

@[legal_model] def refusalBasis : InspectedParty → Option RefusalBasis
  | .buyer | .agency => some .gpl71_6
  | .supplier => some .gpl77_6
  | _ => none

/-- 拒绝检查的处罚依据来源。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive RefusalLaw where
  /-- 27号文第27条第三款 → 政府采购法第71条（六）或第77条（六）。 -/
  | gpl (b : RefusalBasis)
  /-- 《财政部门监督办法》（财政部令第69号，27号文第1条列为制定依据）第25条第（一）项：监督对象
  "拒绝、阻挠、拖延财政部门依法实施的监督的"，由县级以上财政部门责令限期改正，并给予警告。 -/
  | mof69_25_1
  deriving Repr, DecidableEq

/-- 拒绝检查的处罚依据。采购人、代理机构、供应商按27号文第27条第三款（特别规定优先）；
评审专家和第26条"相关单位和个人"不在该款之列，候选依据是69号令第25条（一）。
69号令第2条的适用范围是财政部门对单位和个人"涉及财政、财务、会计等事项实施监督"，
政府采购监督检查是否在内由 `mof69Covers` 外部核定（`none` = 待律师核，返回 `none`）。
另：评审专家拒绝检查是否构成198号第29条（七）"有损政府采购公信力的活动"（进而列入不良行为记录、
第11条（三）解聘），属裁量认定，不在此自动判。 -/
@[legal_model] def refusalLaw (p : InspectedParty) (mof69Covers : Option Bool) : Option RefusalLaw :=
  match refusalBasis p with
  | some b => some (.gpl b)
  | none => if mof69Covers = some true then some .mof69_25_1 else none

/-- 第27条第三款没有列评审专家；这**不是**处罚空档：69号令适用时，专家拒绝延伸检查按69号令第25条（一）
责令限期改正并警告；69号令是否适用未核定时返回待核。（替代原 `expert_refusal_gap`：那条只是对
本项目自填表的 `decide`，并据此宣称"没有处罚依据"，漏看了69号令。） -/
theorem expert_refusal_not_in_art27 :
    extensionAllowed .expert true true = true ∧ refusalBasis .expert = none ∧
    refusalLaw .expert (some true) = some .mof69_25_1 ∧ refusalLaw .expert none = none := by decide

/-- 69号令适用于政府采购监督检查时，第26条第一款所及的每一方拒绝检查都有处罚依据。 -/
theorem refusal_law_total (p : InspectedParty) : (refusalLaw p (some true)).isSome = true := by
  cases p <;> decide

/-- 第27条第三款点名的三方，始终按政府采购法处理，不因69号令是否适用而改变。 -/
theorem refusal_law_prefers_gpl (p : InspectedParty) (b : RefusalBasis) (m : Option Bool)
    (h : refusalBasis p = some b) : refusalLaw p m = some (.gpl b) := by
  simp [refusalLaw, h]

theorem refusal_basis_iff (p : InspectedParty) :
    (refusalBasis p).isSome = true ↔ p = .buyer ∨ p = .agency ∨ p = .supplier := by
  cases p <;> decide

/-- 第27条各款的去向。几个去向可以并存（同一事实既罚款又移送），不互相排斥。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive FindingRoute where
  /-- 财政部门处理处罚（含按69号令第25条责令改正、警告）。 -/
  | financePenalty
  | discipline | judicial
  /-- 待人工：拒绝检查一方的处罚依据是否适用未核定（目前只有69号令是否覆盖政府采购监督检查一问）。 -/
  | manual
  deriving Repr, DecidableEq

@[legal_model] structure InspectionFinding where
  agencyBreach : Bool
  extendedBreach : Bool
  officialSuspected : Bool
  crimeSuspected : Bool
  refusedBy : Option InspectedParty
  /-- 69号令是否覆盖本次政府采购监督检查；`none` 为未核定。 -/
  mof69Covers : Option Bool := none
  deriving Repr

@[legal_model] def findingRoutes (f : InspectionFinding) : List FindingRoute :=
  (if f.agencyBreach || f.extendedBreach then [.financePenalty] else []) ++
  (if f.officialSuspected then [.discipline] else []) ++
  (if f.crimeSuspected then [.judicial] else []) ++
  (match f.refusedBy with
   | none => []
   | some p => if (refusalLaw p f.mof69Covers).isSome then [.financePenalty] else [.manual])

theorem routes_match_referrals (f : InspectionFinding) :
    (FindingRoute.discipline ∈ findingRoutes f ↔
        (inspectionReferrals f.officialSuspected f.crimeSuspected).1 = true) ∧
    (FindingRoute.judicial ∈ findingRoutes f ↔
        (inspectionReferrals f.officialSuspected f.crimeSuspected).2 = true) := by
  rcases f with ⟨a, e, o, c, r, m⟩
  rcases r with _ | p
  · cases a <;> cases e <;> cases o <;> cases c <;> simp [findingRoutes, inspectionReferrals]
  · cases p <;> cases a <;> cases e <;> cases o <;> cases c <;>
      simp [findingRoutes, inspectionReferrals, refusalLaw, refusalBasis] <;> split <;> simp

/-- 处罚与移送并存：代理机构违法且涉嫌犯罪时两个去向都在。 -/
theorem penalty_and_referral_coexist :
    findingRoutes ⟨true, false, false, true, none, none⟩ = [.financePenalty, .judicial] := by decide

/-- 评审专家拒绝检查：不套法71或法77；69号令适用已核定时进财政部门处罚（责令改正、警告），
未核定时交人工待核。修前一律交人工并称"无依据"（review3 r6 第1条）。 -/
theorem expert_refusal_manual :
    findingRoutes ⟨false, false, false, false, some .expert, none⟩ = [.manual] ∧
    findingRoutes ⟨false, false, false, false, some .expert, some true⟩ = [.financePenalty] ∧
    findingRoutes ⟨false, false, false, false, some .other, some true⟩ = [.financePenalty] := by
  decide

end RuleGauge.Formal.ContestSpecial

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Formal.ContestSpecial

@[legal_model] def ruleCK27002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 2, "条文"⟩,
      "本办法所称代理机构是指集中采购机构以外的从事政府采购代理业务的社会中介机构。县级以上人民政府财政部门开展年度代理机构监督检查工作适用本办法。"⟩
    methods := [.literal, .systematic]
    conclusion := "县级以上财政部门对集中采购机构以外的社会中介年度检查"
    scopeNote := "仅剩判断：是否属社会中介机构、是否属\"年度\"检查"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 3, "条文"⟩,
      "财政部负责组织、指导、统筹全国代理机构监督检查工作，建立健全部门协同、央地联动、社会参与的代理机构监督检查工作机制，并对开展中央政府采购业务的代理机构实施检查。省级财政部门按照统一部署，统筹负责本地区的代理机构监督检查工作，省级、市级、县级财政部门分别对开展本级政府采购业务的代理机构实施检查。"⟩, .relatedProvision, "各级财政部门只查本级业务，多层级业务由各级分别检查"⟩] }
  (
    @RuleGauge.Formal.ContestSpecial.GovLevel.rank,
    @RuleGauge.Formal.ContestSpecial.countyOrAbove,
    @RuleGauge.Formal.ContestSpecial.mayInspectBusiness)

@[legal_model] def ruleCK2021 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 21, "条文"⟩,
      "对代理机构的监督检查结果应当在省级以上财政部门指定的政府采购信息发布媒体向社会公开。"⟩
    methods := [.literal, .systematic]
    conclusion := "须在省级以上财政部门指定媒体公开"
    scopeNote := "仅剩判断：哪些属于\"监督检查结果\"、媒体是否经省级以上财政部门指定（事实）"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 28, "条文"⟩,
      "依法应予公开的处理处罚信息应当在省级以上财政部门指定的媒体上发布。"⟩, .companionNorm, "应公开的处理处罚信息须在省级以上财政部门指定媒体发布"⟩] }
  (
    @RuleGauge.Formal.ContestSpecial.provincialOrAbove,
    @RuleGauge.Formal.ContestSpecial.publishedOnDesignatedMedia)

@[legal_model] def ruleCK198002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 2, "条文"⟩,
      "本办法所称评审专家，是指经省级以上人民政府财政部门选聘，以独立身份参加政府采购评审，纳入评审专家库管理的人员。评审专家选聘、解聘、抽取、使用、监督管理适用本办法。"⟩
    methods := [.literal, .systematic]
    conclusion := "省级以上财政选聘、第5条来源、第9条审核入库并以独立身份评审；与分流函数衔接"
    scopeNote := "仅剩判断：是否以独立身份参加评审、是否已经审核纳入评审专家库（事实认定）"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 5, "条文"⟩,
      "省级以上人民政府财政部门通过公开征集、单位推荐和自我推荐相结合的方式选聘评审专家。"⟩, .relatedProvision, "选聘机关须为省级以上财政部门且来源为三种方式之一"⟩] }
  (
    @RuleGauge.Formal.ContestSpecial.appointmentValid,
    @RuleGauge.Formal.ContestSpecial.isReviewExpert)

@[legal_model] def ruleCK198010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 10, "条文"⟩,
      "评审专家工作单位、联系方式、专业技术职称、需要回避的信息等发生变化的，应当及时向相关省级以上人民政府财政部门申请变更相关信息。"⟩
    methods := [.literal, .systematic]
    conclusion := "列名事项变化须向省级以上财政部门申请变更"
    scopeNote := "仅剩判断：是否“及时”申请、“等”字之外的其他事项是否须变更、“相关”财政部门在专家入多个库时指哪一个" }
  @RuleGauge.Formal.ContestSpecial.detailChangeFiled

@[legal_model] def ruleCK198015 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 15, "条文"⟩,
      "采购人或者采购代理机构应当在评审活动开始前宣布评审工作纪律，并将记载评审工作纪律的书面文件作为采购文件一并存档。"⟩
    methods := [.literal, .systematic]
    conclusion := "评审开始前宣布纪律（严格先于开始时点）及书面存档；纪律文件作为采购文件适用法第42条15年保存、期内销毁落入法第76条"
    scopeNote := "仅剩判断：书面文件是否完整记载评审工作纪律、宣布与存档的事实" }
  @RuleGauge.Formal.ContestSpecial.disciplineTimed

@[legal_model] def ruleCK198019 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 19, "条文"⟩,
      "评审专家应当在评审报告上签字，对自己的评审意见承担法律责任。对需要共同认定的事项存在争议的，按照少数服从多数的原则做出结论。对评审报告有异议的，应当在评审报告上签署不同意见并说明理由，否则视为同意评审报告。"⟩
    methods := [.literal, .systematic]
    conclusion := "全员签字、少数服从多数、签署不同意见并说明理由否则视为同意"
    scopeNote := "仅剩判断：哪些属“需要共同认定的事项”；平票时原文无结论（条文空档，返回待人工）" }
  (
    @RuleGauge.Formal.ContestSpecial.majorityView,
    @RuleGauge.Formal.ContestSpecial.recordedDissent,
    @RuleGauge.Formal.ContestSpecial.reportSigned)

@[legal_model] def ruleCK198023 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 23, "条文"⟩,
      "集中采购目录内的项目，由集中采购机构支付评审专家劳务报酬；集中采购目录外的项目，由采购人支付评审专家劳务报酬。"⟩
    methods := [.literal, .systematic]
    conclusion := "目录内集中采购机构、目录外采购人支付，其他主体不得支付"
    scopeNote := "仅剩判断：项目是否属集中采购目录（品目归属认定）" }
  @RuleGauge.Formal.ContestSpecial.expertFeePayerOk

@[legal_model] def ruleCK198024 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 24, "条文"⟩,
      "省级人民政府财政部门应当根据实际情况，制定本地区评审专家劳务报酬标准。中央预算单位参照本单位所在地或评审活动所在地标准支付评审专家劳务报酬。"⟩
    methods := [.literal, .systematic]
    conclusion := "中央预算单位参照本单位所在地或评审所在地标准：实付额落在两地之一标准允许的范围内（定额、上限、区间由外部表给出）为合规"
    scopeNote := "仅剩判断：各省标准的形式与数额（定额/上限/区间，未导入）及是否“根据实际情况”制定、按评审时长等计算的实际应付额；“参照”是否允许超出两地标准范围原文未明，本项目读作不允许；地方预算单位适用哪地标准原文未明（条文空档，返回待人工）" }
  (
    @RuleGauge.Formal.ContestSpecial.RateBand.covers,
    @RuleGauge.Formal.ContestSpecial.centralRateChoice)

@[legal_model] def ruleCK198028 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 28, "条文"⟩,
      "采购人、采购代理机构发现评审专家有违法违规行为的，应当及时向采购人本级财政部门报告。"⟩
    methods := [.literal, .systematic]
    conclusion := "发现专家违法违规须向采购人本级财政部门报告；与第18条不限层级对照"
    scopeNote := "仅剩判断：是否“及时”报告、专家违法违规的事实" }
  @RuleGauge.Formal.ContestSpecial.expertMisconductReported

@[legal_model] def ruleCK198030 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 30, "条文"⟩,
      "采购人或者采购代理机构未按照本办法规定抽取和使用评审专家的，依照《政府采购法》及有关法律法规追究法律责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "仅“未依法从库中抽取”对上条例68条（五）；第13条、第17条合法选定都不在此列"
    scopeNote := "仅剩判断：除“未依法从库中抽取”外其他违规适用哪条法律（第30条只写“依照…有关法律法规”）" }
  @RuleGauge.Formal.ContestSpecial.art30Basis

@[legal_model] def ruleCK198036 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck198" "政府采购评审专家管理办法", "2017-01-01", 36, "条文"⟩,
      "本办法自２０１７年１月１日起施行。"⟩
    methods := [.literal, .systematic]
    conclusion := "2017年1月1日起适用并同日废止119号"
    scopeNote := "仅剩判断：以哪个日期（评审日或采购启动日）取 ymd，原文无过渡条款，由调用方确定；2026-10 修订稿未定稿，不设终止日" }
  @RuleGauge.Formal.ContestSpecial.expertRegimeAt

@[legal_model] def ruleCK2010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 10, "条文"⟩,
      "代理机构注销时，应当向相关采购人移交档案，并及时向注册地所在省级财政部门办理名录注销手续。"⟩
    methods := [.literal, .systematic]
    conclusion := "向每个相关采购人移交档案并在注册地省级财政注销名录"
    scopeNote := "仅剩判断：移交与注销是否\"及时\"、哪些采购人持有其档案（事实）" }
  @RuleGauge.Formal.ContestSpecial.agencyCloseout

@[legal_model] def ruleCK2012 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 12, "条文"⟩,
      "采购人应当根据项目特点、代理机构专业领域和综合信用评价结果，从名录中自主择优选择代理机构。任何单位和个人不得以摇号、抽签、遴选等方式干预采购人自行选择代理机构。"⟩
    methods := [.literal, .systematic]
    conclusion := "只能从名录中选且不得被摇号抽签遴选等外部干预"
    scopeNote := "仅剩判断：\"择优\"的权衡（项目特点、专业领域、信用评价）、采购人自行摇号是否属第二款的\"干预\"（原文未明）" }
  @RuleGauge.Formal.ContestSpecial.agencyChoiceLawful

@[legal_model] def ruleCK2014 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 14, "条文"⟩,
      "代理机构应当严格按照委托代理协议的约定依法依规开展政府采购代理业务，相关开标及评审活动应当全程录音录像，录音录像应当清晰可辨，音像资料作为采购文件一并存档。"⟩
    methods := [.literal, .systematic]
    conclusion := "开标评审各时段逐时间单位均有录像覆盖并存档"
    scopeNote := "仅剩判断：录音录像是否\"清晰可辨\"、是否\"严格按照\"协议依法依规开展" }
  (
    @RuleGauge.Formal.ContestSpecial.Span.covers,
    @RuleGauge.Formal.ContestSpecial.fullyRecorded,
    @RuleGauge.Formal.ContestSpecial.agencySessionsRecorded)

@[legal_model] def ruleCK2027 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 27, "条文"⟩,
      "本办法自2018年3月1日施行。"⟩
    methods := [.literal, .systematic]
    conclusion := "2018年3月1日施行；与27号文按日期并行适用"
    scopeNote := "仅剩判断：无；财库〔2024〕27号通知正文（2024-11-21印发，https://gks.mof.gov.cn/ztztz/zhengfucaigouguanli/202412/t20241202_3948728.htm ）只印发监督检查暂行办法，附件第37条只规定施行日，均未废止或调整本办法；2025-01-01起两文并行（ck2_survives_ck27）"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 37, "条文"⟩,
      "本办法自2025年1月1日起施行。"⟩, .companionNorm, "2025年1月1日施行；与2号文按日期并行适用"⟩] }
  (
    @RuleGauge.Formal.ContestSpecial.agencyInstrumentsAt,
    @RuleGauge.Formal.ContestSpecial.inspectionListsAt)

@[legal_model] def ruleCK27003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 3, "条文"⟩,
      "财政部负责组织、指导、统筹全国代理机构监督检查工作，建立健全部门协同、央地联动、社会参与的代理机构监督检查工作机制，并对开展中央政府采购业务的代理机构实施检查。省级财政部门按照统一部署，统筹负责本地区的代理机构监督检查工作，省级、市级、县级财政部门分别对开展本级政府采购业务的代理机构实施检查。"⟩
    methods := [.literal, .systematic]
    conclusion := "各级财政部门只查本级业务，多层级业务由各级分别检查"
    scopeNote := "仅剩判断：业务属于哪一级（事实）、省级\"统筹\"的具体分工；空档：财政部检查后只免注册地省级，外省和注册地市县是否仍各查本级业务原文未说（ck27_ministry_check_leaves_others）" }
  @RuleGauge.Formal.ContestSpecial.inspectorsFor

@[legal_model] def ruleCK27005 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 5, "条文"⟩,
      "代理机构监督检查应落实“双随机、一公开”要求，随机抽取检查对象，随机选派执法检查人员，及时公开抽查情况和查处结果。"⟩
    methods := [.literal, .systematic]
    conclusion := "双随机一公开；第9条重点对象免随机抽取但人员仍随机"
    scopeNote := "仅剩判断：抽查情况和结果公开是否\"及时\"、抽取是否真正随机（事实）；第9条重点对象免随机抽取是衔接解读" }
  @RuleGauge.Formal.ContestSpecial.ck27Selection

@[legal_model] def ruleCK27006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 6, "条文"⟩,
      "省级财政部门对在本省（区、市）进行工商登记注册且具有独立法人资格的代理机构，归口统计其在全国范围内的执业数据信息。"⟩
    methods := [.literal, .systematic]
    conclusion := "独立法人由注册地省级财政唯一归口统计全国数据"
    scopeNote := "仅剩判断：是否具有独立法人资格、执业数据是否真实" }
  @RuleGauge.Formal.ContestSpecial.statsProvince

@[legal_model] def ruleCK27021 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 21, "条文"⟩,
      "检查实施前，财政部门对检查组人员开展集中业务培训和工作纪律培训，明确检查重点、检查标准及工作要求等。"⟩
    methods := [.literal, .systematic]
    conclusion := "业务与纪律两类培训均须先于检查开始"
    scopeNote := "仅剩判断：培训是否\"集中\"开展、是否明确了检查重点、检查标准及工作要求" }
  @RuleGauge.Formal.ContestSpecial.trainedBefore

@[legal_model] def ruleCK27025 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 25, "条文"⟩,
      "结合书面审查发现的问题，检查组对代理机构实施现场检查，进一步查阅相关资料，沟通并确认工作底稿。"⟩
    methods := [.literal, .systematic]
    conclusion := "通知、清单、选项目、自查、书面审查、现场检查、确认底稿的先后"
    scopeNote := "仅剩判断：现场检查是否\"结合\"书面审查发现的问题、底稿是否经沟通确认（事实）；自查报告先于书面审查是按第24条审查对象推出的顺序" }
  @RuleGauge.Formal.ContestSpecial.stepsOrdered

@[legal_model] def ruleCK27024 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 24, "条文"⟩,
      "检查组对代理机构提供的文件、数据和资料进行书面审查，如实记录和编制工作底稿，并将相关证明材料作为工作底稿附件。"⟩
    methods := [.literal, .systematic]
    conclusion := "书面审查底稿每项问题均附证明材料"
    scopeNote := "仅剩判断：是否\"如实\"记录、证明材料是否真实"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 25, "条文"⟩,
      "结合书面审查发现的问题，检查组对代理机构实施现场检查，进一步查阅相关资料，沟通并确认工作底稿。"⟩, .relatedProvision, "通知、清单、选项目、自查、书面审查、现场检查、确认底稿的先后"⟩] }
  (
    @RuleGauge.Formal.ContestSpecial.papersBacked,
    @RuleGauge.Formal.ContestSpecial.deskAndOnsite)

@[legal_model] def ruleCK27026 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 26, "条文"⟩,
      "财政部门在实施检查过程中，有权要求代理机构说明情况，调阅项目资料，必要时可延伸检查项目涉及的采购人、评审专家、供应商，向相关单位和个人调查、核实有关情况。前款规定的单位和个人应当积极配合监督检查，如实提供相关资料，不得拒绝、拖延、阻挠、逃避检查，不得转移、隐匿、销毁相关证据材料。"⟩
    methods := [.literal, .systematic]
    conclusion := "延伸检查限于项目涉及的采购人专家供应商；必要时另可向相关单位和个人调查核实；被延伸检查和被调查核实的单位、个人均负配合义务"
    scopeNote := "仅剩判断：“必要时”、是否“相关”、配合是否“积极”“如实”、有无拒绝拖延阻挠逃避检查或转移隐匿销毁证据（事实）；评审专家及其他相关单位、个人拒绝检查不在第27条第三款之列，候选依据为财政部令第69号第25条（一），69号令是否覆盖政府采购监督检查待律师核（refusalLaw 未核定时返回待核）"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 27, "条文"⟩,
      "检查中发现代理机构存在违法违规行为的，由财政部门按照《中华人民共和国政府采购法》及其实施条例等有关规定作出处理处罚。同时，延伸检查中发现采购人、评审专家、供应商存在违法违规行为的，由财政部门依法作出处理处罚。检查中发现国家公职人员涉嫌违法违规的，移送纪检监察机关处理。检查中发现涉嫌犯罪的，依法移送有关机关处理。采购人、代理机构、供应商拒绝监督检查的，由财政部门按照《中华人民共和国政府采购法》有关规定作出处理处罚。"⟩, .relatedProvision, "财政处罚、纪检监察、司法移送并存及拒检处罚依据"⟩] }
  (
    @RuleGauge.Formal.ContestSpecial.extensionAllowed,
    @RuleGauge.Formal.ContestSpecial.inquiryAllowed,
    @RuleGauge.Formal.ContestSpecial.art26Reach,
    @RuleGauge.Formal.ContestSpecial.cooperationDuty,
    @RuleGauge.Formal.ContestSpecial.refusalBasis,
    @RuleGauge.Formal.ContestSpecial.refusalLaw)

@[legal_model] def ruleCK27027 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck27" "政府采购代理机构监督检查暂行办法", "2025-01-01", 27, "条文"⟩,
      "检查中发现代理机构存在违法违规行为的，由财政部门按照《中华人民共和国政府采购法》及其实施条例等有关规定作出处理处罚。同时，延伸检查中发现采购人、评审专家、供应商存在违法违规行为的，由财政部门依法作出处理处罚。检查中发现国家公职人员涉嫌违法违规的，移送纪检监察机关处理。检查中发现涉嫌犯罪的，依法移送有关机关处理。采购人、代理机构、供应商拒绝监督检查的，由财政部门按照《中华人民共和国政府采购法》有关规定作出处理处罚。"⟩
    methods := [.literal, .systematic]
    conclusion := "财政处罚、纪检监察、司法移送并存及拒检处罚依据"
    scopeNote := "仅剩判断：是否构成\"拒绝\"检查、是否涉嫌违法犯罪、罚款在法第71条（条例第66条10万元以下）或法第77条档内的具体数额；评审专家等拒绝检查：69号令第25条（一）是否适用未核定时交人工，核定适用后进财政部门处罚（责令限期改正、警告）" }
  @RuleGauge.Formal.ContestSpecial.findingRoutes

end RuleGauge.Sources.Formal.ContestSpecial
